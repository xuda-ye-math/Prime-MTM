import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.RollingOverlapBuffer

/-!
# `H₃` Dyadic Stage 1 & Node-Major Table Builder

Builds and bounds the Stage-1 front-end `tmH3DyadicStage1 M` for the `H₃` near-diagonal
off-diagonal machine (`OffDiagonalEvaluation.lean`):
1. `tmH3NearUs M` & `tmH3NearVs M`: generates the `h = 2^e` shifted square lists `us_σ`, `vs_σ`
   matching `h3_interval_partition`!
2. `tmDyadicS1ZipOne` & `tmDyadicS1HalfBuild M`: executes `tmConvStage1Half M` on each of the `h`
   blocks, zips tags with each node row, transposes `(h, J) ↦ (J, h)` via `tmFloydTransposeTyped`,
   and chunks into `J` node tables `List (List NodePairs)`.
3. `tmDyadicCollectAlphas`: collects and deduplicates all occupied `α = tag / Q < W1` via
   `tmSortDedupNat`.
4. `tmH3DyadicStage1 M`: runs all 4 Stage-1 builds (weighted/unweighted `us`/`vs`) and returns
   `((alphas, (uByNodeW, vByNodeW)), (uByNodeU, vByNodeU))`.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields
open Computability

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmNatShiftL tmRange
  tmListScanMap tmListFlatten tmReplicate tmListSlice tmListRev tmZipList
  tmFloydTransposeTyped tmListFoldl tmListMap

/-! ## Local Helpers -/

private lemma fst_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).timeOf p ≤ 4 * L + 10 := by
  rw [tm2Spec_fst_timeOf, pairBitEnc_length] at *; omega

private lemma fst_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).spaceOf p ≤ 3 * L + 6 := by
  rw [tm2Spec_fst_spaceOf, pairBitEnc_length] at *; omega

private lemma snd_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).timeOf p ≤ 4 * L + 10 := by
  rw [tm2Spec_snd_timeOf, pairBitEnc_length] at *; omega

private lemma snd_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).spaceOf p ≤ 3 * L + 6 := by
  rw [tm2Spec_snd_spaceOf, pairBitEnc_length] at *; omega

private lemma listBitEnc_bound_le {α : Type} (ea : α → List Bool) {xs : List α} {W : ℕ}
    (h : ∀ x ∈ xs, (ea x).length ≤ W) :
    (listBitEnc ea xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    nlinarith only [hx, hr]

private lemma natSqrt_add_le (a b : ℕ) : Nat.sqrt (a + b) ≤ Nat.sqrt a + Nat.sqrt b + 1 := by
  have h1 : a < (Nat.sqrt a + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt a
  have h2 : b < (Nat.sqrt b + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt b
  have hlt : a + b < (Nat.sqrt a + Nat.sqrt b + 2) ^ 2 := by
    have : (Nat.sqrt a + Nat.sqrt b + 2) ^ 2 =
        (Nat.sqrt a + 1) ^ 2 + (Nat.sqrt b + 1) ^ 2 + 2 * (Nat.sqrt a + 1) * (Nat.sqrt b + 1) := by ring
    omega
  have hle : Nat.sqrt (a + b) < Nat.sqrt a + Nat.sqrt b + 2 :=
    Nat.sqrt_lt.mpr (by rw [sq] at hlt; exact hlt)
  omega

/-! ## Section 1: Pure Specifications for `H₃` Near-Diagonal Stage 1 -/

/-- Shifted odd squares for block `σ`: `a² - (yI + σ L2)` for `a² ∈ [yI + σ L2, min(yI + (σ+1) L2, 2 X + 2 L))`. -/
def h3NearUsStepFn (ctx : (ℕ × ℕ) × (ℕ × ℕ)) (σ : ℕ) : List ℕ :=
  let yI := ctx.1.1; let L2 := ctx.1.2; let X := ctx.2.1; let L := ctx.2.2
  let lo := yI + σ * L2
  let hi := min (lo + L2) (2 * X + 2 * L)
  oddSquaresShifted lo hi

def h3NearUsFn (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : List (List ℕ) :=
  (List.range q.2).map (h3NearUsStepFn q.1)

/-- Reversed scaled squares for block `σ`: `(yI + (σ+1) L2)/2 - 2 b²` for `4 b² ∈ [yI + σ L2, yI + (σ+1) L2)`. -/
def h3NearVsStepFn (ctx : ℕ × ℕ) (σ : ℕ) : List ℕ :=
  let yI := ctx.1; let L2 := ctx.2
  let lo := yI + σ * L2
  h3ReversedSquares lo (lo + L2)

def h3NearVsFn (q : (ℕ × ℕ) × ℕ) : List (List ℕ) :=
  (List.range q.2).map (h3NearVsStepFn q.1)

/-- Zip `(tags, rows)` from one Stage-1 half into `J` node-lists of `(tag, val)` pairs. -/
def dyadicS1ZipOneFn (s : Stage1HalfOut) : List NodePairs :=
  s.2.map (s.1.zip ·)

abbrev DyadicS1HalfCfg := (ConvParams × (Bool × Bool)) × (FxComplex × ℕ)
abbrev dyadicS1HalfCfgEnc : DyadicS1HalfCfg → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) (pairBitEnc fxComplexEnc natEnc)

abbrev DyadicS1HalfIn := DyadicS1HalfCfg × List (List ℕ)
abbrev dyadicS1HalfInEnc : DyadicS1HalfIn → List Bool :=
  pairBitEnc dyadicS1HalfCfgEnc (listBitEnc (listBitEnc natEnc))

abbrev DyadicS1HalfOut := List (List ℕ) × List (List NodePairs)
abbrev dyadicS1HalfOutEnc : DyadicS1HalfOut → List Bool :=
  pairBitEnc (listBitEnc (listBitEnc natEnc)) (listBitEnc (listBitEnc nodePairsEnc))

/-- Run Stage 1 on `h` blocks, zip tags with rows, transpose `(h, J) ↦ (J, h)`, and chunk into `J` nodes. -/
def dyadicS1HalfBuildFn (q : DyadicS1HalfIn) : DyadicS1HalfOut :=
  let cp := q.1.1.1; let flg := q.1.1.2; let ω := q.1.2.1; let h := q.1.2.2
  let s1 := q.2.map fun xs => stage1HalfFastFn ((cp, flg), (ω, xs))
  let tagsList := s1.map Prod.fst
  let z := s1.map dyadicS1ZipOneFn
  let byNode := chunkExactFast (cpJ cp) h (matTransposeD [] h (cpJ cp) z.flatten)
  (tagsList, byNode)

/-- Collect and deduplicate all occupied residue classes `α = tag / Q` in ascending order. -/
def dyadicCollectAlphasFn (q : ℕ × List (List ℕ)) : List ℕ :=
  sortDedupNat (q.2.flatten.map (· / q.1))

abbrev DyadicS1In := (ConvParams × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × FxComplex))
abbrev dyadicS1InEnc : DyadicS1In → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))

abbrev DyadicS1Out :=
  (List ℕ × (List (List NodePairs) × List (List NodePairs))) ×
  (List (List NodePairs) × List (List NodePairs))
abbrev dyadicS1OutEnc : DyadicS1Out → List Bool :=
  pairBitEnc
    (pairBitEnc (listBitEnc natEnc)
      (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc))))
    (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)))

/-- Full dyadic Stage-1 front-end returning `((alphas, (uByNodeW, vByNodeW)), (uByNodeU, vByNodeU))`. -/
def h3DyadicStage1Fn (inp : DyadicS1In) : DyadicS1Out :=
  let cp := inp.1.1
  let X := inp.1.2.1; let L := inp.1.2.2.1; let yI := inp.1.2.2.2
  let e := inp.2.1; let L2 := inp.2.2.1; let ω := inp.2.2.2
  let h := 2 ^ e
  let us := h3NearUsFn (((yI, L2), (X, L)), h)
  let vs := h3NearVsFn ((yI, L2), h)
  let uW := dyadicS1HalfBuildFn (((cp, (true, true)), (ω, h)), us)
  let vW := dyadicS1HalfBuildFn (((cp, (false, true)), (ω, h)), vs)
  let uU := dyadicS1HalfBuildFn (((cp, (true, false)), (ω, h)), us)
  let vU := dyadicS1HalfBuildFn (((cp, (false, false)), (ω, h)), vs)
  let alphas := dyadicCollectAlphasFn (cpQ cp, uW.1 ++ uU.1)
  ((alphas, (uW.2, vW.2)), (uU.2, vU.2))

/-! ### Pure Properties of `h3NearUsFn`, `h3NearVsFn`, and `dyadicCollectAlphasFn` -/

lemma h3NearUsFn_length (ctx : (ℕ × ℕ) × (ℕ × ℕ)) (h : ℕ) :
    (h3NearUsFn (ctx, h)).length = h := by
  simp [h3NearUsFn]

lemma h3NearVsFn_length (ctx : ℕ × ℕ) (h : ℕ) :
    (h3NearVsFn (ctx, h)).length = h := by
  simp [h3NearVsFn]

lemma h3NearUsFn_getD (X L yI h L2 σ : ℕ) (hσ : σ < h) :
    (h3NearUsFn (((yI, L2), (X, L)), h)).getD σ [] =
      oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)) := by
  unfold h3NearUsFn h3NearUsStepFn
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hσ]
  simp only [Option.map_some, Option.getD_some]
  congr 1; congr 1; ring

lemma h3NearVsFn_getD (yI h L2 σ : ℕ) (hσ : σ < h) :
    (h3NearVsFn ((yI, L2), h)).getD σ [] =
      h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2) := by
  unfold h3NearVsFn h3NearVsStepFn
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hσ]
  simp only [Option.map_some, Option.getD_some]
  congr 1; ring

lemma h3NearUs_mem_lt (X L yI h L2 σ : ℕ) (hσ : σ < h) :
    ∀ a ∈ (h3NearUsFn (((yI, L2), (X, L)), h)).getD σ [], a < L2 := by
  rw [h3NearUsFn_getD X L yI h L2 σ hσ]
  intro a ha
  rcases (oddSquaresShifted_mem_iff _ _ a).mp ha with ⟨k, _, hlo, hhi, rfl⟩
  have : yI + (σ + 1) * L2 = yI + σ * L2 + L2 := by ring
  omega

lemma h3NearVs_mem_lt (yI h L2 σ : ℕ) (hσ : σ < h) (hyI : 2 ∣ yI) (hL2 : 2 ∣ L2) :
    ∀ b ∈ (h3NearVsFn ((yI, L2), h)).getD σ [], b < L2 := by
  rw [h3NearVsFn_getD yI h L2 σ hσ]
  intro b hb
  have hdvd : 2 ∣ yI + (σ + 1) * L2 := dvd_add hyI (dvd_mul_of_dvd_right hL2 _)
  rcases (h3ReversedSquares_mem_iff hdvd b).mp hb with ⟨k, _, hlo, hhi, rfl⟩
  have h1 : yI + (σ + 1) * L2 = yI + σ * L2 + L2 := by ring
  have h2 : 2 * k ^ 2 ≥ (yI + σ * L2) / 2 := by omega
  omega

lemma dyadicCollectAlphas_spec (Q W1 : ℕ) (_hQ : 1 ≤ Q) (tagsList : List (List ℕ))
    (hlt : ∀ tl ∈ tagsList, ∀ tag ∈ tl, tag < Q * W1) :
    let alphas := dyadicCollectAlphasFn (Q, tagsList)
    alphas.Pairwise (· < ·) ∧
    (∀ α ∈ alphas, α < W1) ∧
    (∀ tl ∈ tagsList, ∀ tag ∈ tl, tag / Q ∈ alphas) := by
  dsimp only [dyadicCollectAlphasFn]
  refine ⟨sortDedupNat_strict _, ?_, ?_⟩
  · intro α hα
    have hmem := (sortDedupNat_mem _ α).mp hα
    rcases List.mem_map.mp hmem with ⟨tag, htag, rfl⟩
    rcases List.mem_flatten.mp htag with ⟨tl, htl, htag'⟩
    exact Nat.div_lt_of_lt_mul (hlt tl htl tag htag')
  · intro tl htl tag htag
    exact (sortDedupNat_mem _ (tag / Q)).mpr
      (List.mem_map.mpr ⟨tag, List.mem_flatten.mpr ⟨tl, htl, htag⟩, rfl⟩)

/-! ## Section 2: TM2 Machines & Bounds for `tmH3NearUs`, `tmH3NearVs`, `tmDyadicS1ZipOne` -/

private noncomputable def tmH3NearUsStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc)
      (pairBitEnc (pairBitEnc nat2Enc nat2Enc) (listBitEnc natEnc))
      (fun q => (q.1, h3NearUsStepFn q.1 q.2)) :=
  let mCtx := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc
  let mSig := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc
  let mYL := TM2Spec.comp mCtx (TM2Spec.fst nat2Enc nat2Enc)
  let mXL := TM2Spec.comp mCtx (TM2Spec.snd nat2Enc nat2Enc)
  let mYI := TM2Spec.comp mYL (TM2Spec.fst natEnc natEnc)
  let mL2 := TM2Spec.comp mYL (TM2Spec.snd natEnc natEnc)
  let mX := TM2Spec.comp mXL (TM2Spec.fst natEnc natEnc)
  let mL := TM2Spec.comp mXL (TM2Spec.snd natEnc natEnc)
  let mProd := TM2Spec.comp (TM2Spec.pair mSig mL2) (tmNatMul M)
  let mLo := TM2Spec.comp (TM2Spec.pair mYI mProd) tmNatAdd
  let mHiB := TM2Spec.comp (TM2Spec.pair mLo mL2) tmNatAdd
  let m2X := TM2Spec.comp (TM2Spec.pair mX mX) tmNatAdd
  let m2L := TM2Spec.comp (TM2Spec.pair mL mL) tmNatAdd
  let m2XL := TM2Spec.comp (TM2Spec.pair m2X m2L) tmNatAdd
  let mHi := TM2Spec.comp (TM2Spec.pair mHiB m2XL) tmMinNat
  let mOut := TM2Spec.comp (TM2Spec.pair mLo mHi) (tmOddSquaresShifted M)
  tmSpecCongr (TM2Spec.pair mCtx mOut) (fun q => by
    dsimp only [h3NearUsStepFn]
    have h2 : q.1.2.1 + q.1.2.1 + (q.1.2.2 + q.1.2.2) = 2 * q.1.2.1 + 2 * q.1.2.2 := by ring
    rw [h2])

attribute [irreducible] tmH3NearUsStep

noncomputable def tmH3NearUs
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc) (listBitEnc (listBitEnc natEnc)) h3NearUsFn :=
  let mCtx := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc
  let mH := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc
  let mRng := TM2Spec.comp mH tmRange
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap (pairBitEnc nat2Enc nat2Enc) natEnc (listBitEnc natEnc)
      (fun q => (q.1, h3NearUsStepFn q.1 q.2)) (tmH3NearUsStep M)))
    (fun q => by dsimp only [h3NearUsFn]; rw [listScanMap_constState_eq])

attribute [irreducible] tmH3NearUs

private noncomputable def tmH3NearVsStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc nat2Enc (listBitEnc natEnc))
      (fun q => (q.1, h3NearVsStepFn q.1 q.2)) :=
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mSig := TM2Spec.snd nat2Enc natEnc
  let mYI := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mL2 := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let mProd := TM2Spec.comp (TM2Spec.pair mSig mL2) (tmNatMul M)
  let mLo := TM2Spec.comp (TM2Spec.pair mYI mProd) tmNatAdd
  let mHi := TM2Spec.comp (TM2Spec.pair mLo mL2) tmNatAdd
  let mOut := TM2Spec.comp (TM2Spec.pair mLo mHi) (tmH3ReversedSquares M)
  tmSpecCongr (TM2Spec.pair mCtx mOut) (fun _ => rfl)

attribute [irreducible] tmH3NearVsStep

noncomputable def tmH3NearVs
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (listBitEnc (listBitEnc natEnc)) h3NearVsFn :=
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mH := TM2Spec.snd nat2Enc natEnc
  let mRng := TM2Spec.comp mH tmRange
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat2Enc natEnc (listBitEnc natEnc)
      (fun q => (q.1, h3NearVsStepFn q.1 q.2)) (tmH3NearVsStep M)))
    (fun q => by dsimp only [h3NearVsFn]; rw [listScanMap_constState_eq])

attribute [irreducible] tmH3NearVs

/-- TM2 machine zipping `(tags, rows) ↦ rows.map (tags.zip ·)`. -/
noncomputable def tmDyadicS1ZipOne :
    TM2Spec stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn :=
  let mStep : TM2Spec (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
      (pairBitEnc (listBitEnc natEnc) nodePairsEnc)
      (fun q => (q.1, q.1.zip q.2)) :=
    TM2Spec.pair (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc))
      (tmZipList natEnc fxComplexEnc)
  tmSpecCongr (tmListScanMap (listBitEnc natEnc) (listBitEnc fxComplexEnc) nodePairsEnc
    (fun q => (q.1, q.1.zip q.2)) mStep)
    (fun s => by dsimp only [dyadicS1ZipOneFn]; rw [listScanMap_constState_eq])

attribute [irreducible] tmDyadicS1ZipOne

set_option maxHeartbeats 600000 in
lemma tmH3NearUs_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (yI L2 X L h W : ℕ),
      1 ≤ W → 1 ≤ h →
      (natEnc yI).length ≤ W → (natEnc L2).length ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc h).length ≤ W →
      (natEnc (yI + h * L2)).length ≤ W → (natEnc (2 * X + 2 * L)).length ≤ W →
      let q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ := (((yI, L2), (X, L)), h)
      let Nblk := Nat.sqrt L2 + 3
      (tmH3NearUs M).timeOf q ≤ C * (h * (Nblk * (mulTimeBound M (4 * W) + W) + W ^ 2)) ∧
      (tmH3NearUs M).spaceOf q ≤ C * (h * Nblk * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (listBitEnc (listBitEnc natEnc) (h3NearUsFn q)).length ≤ 10 * (h * Nblk * W) := by
  obtain ⟨Cos, hCos⟩ := tmOddSquaresShifted_bounds M
  obtain ⟨Cmn, hCmn⟩ := isLinM_tmMinNat
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cmul, hCmul⟩ := hasTSO_tmNatMul M
  set C0 := Cos + Cmn + Crng + Cmul + 20
  have hCos_le : Cos ≤ C0 := by dsimp only [C0]; omega
  have hCmn_le : Cmn ≤ C0 := by dsimp only [C0]; omega
  have hCrng_le : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCmul_le : Cmul ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 10 * C0, fun yI L2 X L h W hW hh hyI hL2 hX hL hhL hyhL h2XLL => ?_⟩
  set ctx : (ℕ × ℕ) × (ℕ × ℕ) := ((yI, L2), (X, L))
  set q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ := (ctx, h)
  set Nblk := Nat.sqrt L2 + 3
  set Tm := mulTimeBound M (4 * W)
  set Sm := Tm * maxPushCount M.tm
  set Ttot := h * (Nblk * (Tm + W) + W ^ 2)
  set Stot := h * Nblk * W + Sm
  have hNblk_pos : 3 ≤ Nblk := by dsimp only [Nblk]; omega
  have hW_St : W ≤ Stot := by
    have : 1 ≤ h * Nblk := Nat.mul_pos hh (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Nblk) * W := Nat.mul_le_mul_right W this
      _ ≤ Stot := by dsimp only [Stot]; omega
  have hW2_T : W ^ 2 ≤ Ttot := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hh)
  have hW_sq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW
  have hW_T : W ≤ Ttot := le_trans hW_sq hW2_T
  have hhNW_T : h * Nblk * W ≤ Ttot := by
    have h1 : Nblk * W ≤ Nblk * (Tm + W) + W ^ 2 := le_trans (Nat.mul_le_mul_left Nblk (Nat.le_add_left W Tm)) (Nat.le_add_right _ _)
    have h2 := Nat.mul_le_mul_left h h1
    rw [← mul_assoc] at h2; exact h2
  have hhW_St : h * W ≤ Stot := by
    have : h * W ≤ h * Nblk * W := Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right h (by omega))
    dsimp only [Stot]; omega
  have hhW_T : h * W ≤ Ttot := le_trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right h (by omega))) hhNW_T
  have hCtxL : (pairBitEnc nat2Enc nat2Enc ctx).length ≤ 30 * W := by
    dsimp only [ctx, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hInL : (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc q).length ≤ 70 * W := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only; omega
  -- Step bound for `σ < h`:
  have hStep : ∀ σ < h,
      (tmH3NearUsStep M).timeOf (ctx, σ) ≤ 10 ^ 8 * (C0 * (Nblk * (Tm + W) + W ^ 2)) ∧
      (tmH3NearUsStep M).spaceOf (ctx, σ) ≤ 10 ^ 8 * (C0 * (Nblk * W + Sm)) ∧
      (listBitEnc natEnc (h3NearUsStepFn ctx σ)).length ≤ 4 * (Nblk * W) := fun σ hσ => by
    set sIn := (ctx, σ)
    set T1 := Nblk * (Tm + W) + W ^ 2
    set S1 := Nblk * W + Sm
    have hW_T1 : W ≤ T1 := le_trans hW_sq (Nat.le_add_left _ _)
    have hW_S1 : W ≤ S1 := le_trans (Nat.le_mul_of_pos_left W (by omega)) (Nat.le_add_right _ _)
    have hNW_T1 : Nblk * W ≤ T1 := le_trans (Nat.mul_le_mul_left Nblk (Nat.le_add_left W Tm)) (Nat.le_add_right _ _)
    have hNW_S1 : Nblk * W ≤ S1 := Nat.le_add_right _ _
    have hT1_C : T1 ≤ C0 * T1 := Nat.le_mul_of_pos_left T1 h1_C0
    have hS1_C : S1 ≤ C0 * S1 := Nat.le_mul_of_pos_left S1 h1_C0
    have hσL : (natEnc σ).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hσ)) hhL
    have hsInL : (pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc sIn).length ≤ 70 * W := by
      dsimp only [sIn]; rw [pairBitEnc_length]; dsimp only; omega
    have hprod_le : σ * L2 ≤ yI + h * L2 := le_trans (Nat.mul_le_mul_right L2 (le_of_lt hσ)) (Nat.le_add_left _ _)
    have hlo_le : yI + σ * L2 ≤ yI + h * L2 := Nat.add_le_add_left (Nat.mul_le_mul_right L2 (le_of_lt hσ)) yI
    have hhiB_le : (yI + σ * L2) + L2 ≤ yI + h * L2 := by
      have : (yI + σ * L2) + L2 = yI + (σ + 1) * L2 := by ring
      rw [this]; exact Nat.add_le_add_left (Nat.mul_le_mul_right L2 hσ) yI
    have hProdL : (natEnc (σ * L2)).length ≤ W := le_trans (natEnc_length_mono hprod_le) hyhL
    have hLoL : (natEnc (yI + σ * L2)).length ≤ W := le_trans (natEnc_length_mono hlo_le) hyhL
    have hHiBL : (natEnc ((yI + σ * L2) + L2)).length ≤ W := le_trans (natEnc_length_mono hhiB_le) hyhL
    have h2XL : (natEnc (X + X)).length ≤ W := le_trans (natEnc_length_mono (by omega : X + X ≤ 2 * X + 2 * L)) h2XLL
    have h2LL : (natEnc (L + L)).length ≤ W := le_trans (natEnc_length_mono (by omega : L + L ≤ 2 * X + 2 * L)) h2XLL
    have h2XLL' : (natEnc (X + X + (L + L))).length ≤ W := by
      rw [show X + X + (L + L) = 2 * X + 2 * L by ring]; exact h2XLL
    have hHiL : (natEnc (min ((yI + σ * L2) + L2) (X + X + (L + L)))).length ≤ W :=
      le_trans (natEnc_length_mono (Nat.min_le_left _ _)) hHiBL
    have hcnt_le : Nat.sqrt (min ((yI + σ * L2) + L2) (X + X + (L + L))) - Nat.sqrt (yI + σ * L2) + 2 ≤ Nblk := by
      have h1 : Nat.sqrt (min ((yI + σ * L2) + L2) (X + X + (L + L))) ≤ Nat.sqrt ((yI + σ * L2) + L2) :=
        Nat.sqrt_le_sqrt (Nat.min_le_left _ _)
      have h2 := natSqrt_add_le (yI + σ * L2) L2
      dsimp only [Nblk]; omega
    have hos := hCos (yI + σ * L2) (min ((yI + σ * L2) + L2) (X + X + (L + L))) W hW hLoL hHiL
    dsimp only at hos
    have hos_t : (tmOddSquaresShifted M).timeOf (yI + σ * L2, min ((yI + σ * L2) + L2) (X + X + (L + L))) ≤ C0 * T1 := by
      refine le_trans hos.1 (Nat.mul_le_mul hCos_le ?_)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcnt_le) _
    have hos_s : (tmOddSquaresShifted M).spaceOf (yI + σ * L2, min ((yI + σ * L2) + L2) (X + X + (L + L))) ≤ C0 * S1 := by
      refine le_trans hos.2.1 (Nat.mul_le_mul hCos_le ?_)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right W hcnt_le) _
    have hos_o : (listBitEnc natEnc (oddSquaresShifted (yI + σ * L2) (min ((yI + σ * L2) + L2) (X + X + (L + L))))).length ≤ 4 * (Nblk * W) :=
      le_trans hos.2.2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right W hcnt_le))
    have hOut_eq : h3NearUsStepFn ctx σ = oddSquaresShifted (yI + σ * L2) (min ((yI + σ * L2) + L2) (X + X + (L + L))) := by
      dsimp only [h3NearUsStepFn, ctx]; congr 1; congr 1; ring
    -- Submachines matching `tmH3NearUsStep M`:
    let mCtx := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc
    let mSig := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc
    let mYL := TM2Spec.comp mCtx (TM2Spec.fst nat2Enc nat2Enc)
    let mXL := TM2Spec.comp mCtx (TM2Spec.snd nat2Enc nat2Enc)
    let mYI := TM2Spec.comp mYL (TM2Spec.fst natEnc natEnc)
    let mL2 := TM2Spec.comp mYL (TM2Spec.snd natEnc natEnc)
    let mX := TM2Spec.comp mXL (TM2Spec.fst natEnc natEnc)
    let mL := TM2Spec.comp mXL (TM2Spec.snd natEnc natEnc)
    let mProd := TM2Spec.comp (TM2Spec.pair mSig mL2) (tmNatMul M)
    let mLo := TM2Spec.comp (TM2Spec.pair mYI mProd) tmNatAdd
    let mHiB := TM2Spec.comp (TM2Spec.pair mLo mL2) tmNatAdd
    let m2X := TM2Spec.comp (TM2Spec.pair mX mX) tmNatAdd
    let m2L := TM2Spec.comp (TM2Spec.pair mL mL) tmNatAdd
    let m2XL := TM2Spec.comp (TM2Spec.pair m2X m2L) tmNatAdd
    let mHi := TM2Spec.comp (TM2Spec.pair mHiB m2XL) tmMinNat
    let mOut := TM2Spec.comp (TM2Spec.pair mLo mHi) (tmOddSquaresShifted M)
    have hYLL : (nat2Enc (yI, L2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have hXLL : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have hCtx_t : mCtx.timeOf sIn ≤ 300 * W := le_trans (fst_t hsInL) (by omega)
    have hCtx_s : mCtx.spaceOf sIn ≤ 220 * W := le_trans (fst_s hsInL) (by omega)
    have hSig_t : mSig.timeOf sIn ≤ 300 * W := le_trans (snd_t hsInL) (by omega)
    have hSig_s : mSig.spaceOf sIn ≤ 220 * W := le_trans (snd_s hsInL) (by omega)
    have ⟨hYL_t0, hYL_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst nat2Enc nat2Enc) sIn hCtx_t hCtx_s
      (le_trans (fst_t hCtxL) (by omega) : _ ≤ 140 * W) (le_trans (fst_s hCtxL) (by omega) : _ ≤ 100 * W) hsInL hCtxL hYLL
    have ⟨hXL_t0, hXL_s0⟩ := tm_comp_ts mCtx (TM2Spec.snd nat2Enc nat2Enc) sIn hCtx_t hCtx_s
      (le_trans (snd_t hCtxL) (by omega) : _ ≤ 140 * W) (le_trans (snd_s hCtxL) (by omega) : _ ≤ 100 * W) hsInL hCtxL hXLL
    have hYL_t : mYL.timeOf sIn ≤ 1600 * W := le_trans hYL_t0 (by omega)
    have hYL_s : mYL.spaceOf sIn ≤ 700 * W := le_trans hYL_s0 (by omega)
    have hXL_t : mXL.timeOf sIn ≤ 1600 * W := le_trans hXL_t0 (by omega)
    have hXL_s : mXL.spaceOf sIn ≤ 700 * W := le_trans hXL_s0 (by omega)
    have ⟨hYI_t0, hYI_s0⟩ := tm_comp_ts mYL (TM2Spec.fst natEnc natEnc) sIn hYL_t hYL_s
      (le_trans (fst_t hYLL) (by omega) : _ ≤ 30 * W) (le_trans (fst_s hYLL) (by omega) : _ ≤ 25 * W) hsInL hYLL hyI
    have ⟨hL2_t0, hL2_s0⟩ := tm_comp_ts mYL (TM2Spec.snd natEnc natEnc) sIn hYL_t hYL_s
      (le_trans (snd_t hYLL) (by omega) : _ ≤ 30 * W) (le_trans (snd_s hYLL) (by omega) : _ ≤ 25 * W) hsInL hYLL hL2
    have ⟨hX_t0, hX_s0⟩ := tm_comp_ts mXL (TM2Spec.fst natEnc natEnc) sIn hXL_t hXL_s
      (le_trans (fst_t hXLL) (by omega) : _ ≤ 30 * W) (le_trans (fst_s hXLL) (by omega) : _ ≤ 25 * W) hsInL hXLL hX
    have ⟨hL_t0, hL_s0⟩ := tm_comp_ts mXL (TM2Spec.snd natEnc natEnc) sIn hXL_t hXL_s
      (le_trans (snd_t hXLL) (by omega) : _ ≤ 30 * W) (le_trans (snd_s hXLL) (by omega) : _ ≤ 25 * W) hsInL hXLL hL
    have hYI_t : mYI.timeOf sIn ≤ 5000 * W := le_trans hYI_t0 (by omega)
    have hYI_s : mYI.spaceOf sIn ≤ 1200 * W := le_trans hYI_s0 (by omega)
    have hL2_t : mL2.timeOf sIn ≤ 5000 * W := le_trans hL2_t0 (by omega)
    have hL2_s : mL2.spaceOf sIn ≤ 1200 * W := le_trans hL2_s0 (by omega)
    have hX_t : mX.timeOf sIn ≤ 5000 * W := le_trans hX_t0 (by omega)
    have hX_s : mX.spaceOf sIn ≤ 1200 * W := le_trans hX_s0 (by omega)
    have hL_t : mL.timeOf sIn ≤ 5000 * W := le_trans hL_t0 (by omega)
    have hL_s : mL.spaceOf sIn ≤ 1200 * W := le_trans hL_s0 (by omega)
    have hMul_ts : (tmNatMul M).timeOf (σ, L2) ≤ 3 * (C0 * T1) ∧ (tmNatMul M).spaceOf (σ, L2) ≤ 3 * (C0 * S1) := by
      have h0 := hCmul (σ, L2) trivial; dsimp only at h0
      have hmle : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) ≤ Tm := mulTimeBound_mono M (by omega)
      have h3W_NW : 3 * W ≤ Nblk * W := Nat.mul_le_mul_right W hNblk_pos
      have hT : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) + (natEnc σ).length + (natEnc L2).length + 1 ≤ 3 * T1 := by
        have : Tm ≤ T1 := le_trans (Nat.le_add_right Tm W) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ Nblk)) (Nat.le_add_right _ _))
        omega
      have hS : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) * maxPushCount M.tm + (natEnc σ).length + (natEnc L2).length + 1 ≤ 3 * S1 := by
        have : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hmle
        dsimp only [S1]; omega
      have h1 : Cmul * (3 * T1) ≤ 3 * (C0 * T1) := by
        calc Cmul * (3 * T1) = 3 * (Cmul * T1) := by ring
          _ ≤ 3 * (C0 * T1) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right T1 hCmul_le)
      have h2 : Cmul * (3 * S1) ≤ 3 * (C0 * S1) := by
        calc Cmul * (3 * S1) = 3 * (Cmul * S1) := by ring
          _ ≤ 3 * (C0 * S1) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right S1 hCmul_le)
      exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cmul hT) h1),
        le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cmul hS) h2)⟩
    have ⟨hPrP_t, hPrP_s, hPrP_o⟩ := tm_pair_ts mSig mL2 sIn hSig_t hSig_s hL2_t hL2_s hsInL hσL hL2
    have ⟨hPr_t0, hPr_s0⟩ := tm_comp_ts (TM2Spec.pair mSig mL2) (tmNatMul M) sIn hPrP_t hPrP_s hMul_ts.1 hMul_ts.2 hsInL hPrP_o hProdL
    have hPr_t : mProd.timeOf sIn ≤ 30000 * (C0 * T1) := le_trans hPr_t0 (by omega)
    have hPr_s : mProd.spaceOf sIn ≤ 5000 * (C0 * S1) := le_trans hPr_s0 (by omega)
    have ⟨hLoP_t, hLoP_s, hLoP_o⟩ := tm_pair_ts mYI mProd sIn hYI_t hYI_s hPr_t hPr_s hsInL hyI hProdL
    have ⟨hLo_t0, hLo_s0⟩ := tm_comp_ts (TM2Spec.pair mYI mProd) tmNatAdd sIn hLoP_t hLoP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mYI, mProd, mYL, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mYI, mProd, mYL, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL hLoP_o hLoL
    have hLo_t : mLo.timeOf sIn ≤ 160000 * (C0 * T1) := le_trans hLo_t0 (by omega)
    have hLo_s : mLo.spaceOf sIn ≤ 15000 * (C0 * S1) := le_trans hLo_s0 (by omega)
    have ⟨hHBP_t, hHBP_s, hHBP_o⟩ := tm_pair_ts mLo mL2 sIn hLo_t hLo_s hL2_t hL2_s hsInL hLoL hL2
    have ⟨hHB_t0, hHB_s0⟩ := tm_comp_ts (TM2Spec.pair mLo mL2) tmNatAdd sIn hHBP_t hHBP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mLo, mYI, mProd, mYL, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mLo, mYI, mProd, mYL, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL hHBP_o hHiBL
    have hHB_t : mHiB.timeOf sIn ≤ 7 * 10 ^ 5 * (C0 * T1) := le_trans hHB_t0 (by omega)
    have hHB_s : mHiB.spaceOf sIn ≤ 4 * 10 ^ 4 * (C0 * S1) := le_trans hHB_s0 (by omega)
    have ⟨h2XP_t, h2XP_s, h2XP_o⟩ := tm_pair_ts mX mX sIn hX_t hX_s hX_t hX_s hsInL hX hX
    have ⟨h2X_t0, h2X_s0⟩ := tm_comp_ts (TM2Spec.pair mX mX) tmNatAdd sIn h2XP_t h2XP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mX, mXL, mCtx, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mX, mXL, mCtx, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL h2XP_o h2XL
    have ⟨h2LP_t, h2LP_s, h2LP_o⟩ := tm_pair_ts mL mL sIn hL_t hL_s hL_t hL_s hsInL hL hL
    have ⟨h2L_t0, h2L_s0⟩ := tm_comp_ts (TM2Spec.pair mL mL) tmNatAdd sIn h2LP_t h2LP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mL, mXL, mCtx, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mL, mXL, mCtx, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL h2LP_o h2LL
    have h2X_t : m2X.timeOf sIn ≤ 50000 * W := le_trans h2X_t0 (by omega)
    have h2X_s : m2X.spaceOf sIn ≤ 5000 * W := le_trans h2X_s0 (by omega)
    have h2L_t : m2L.timeOf sIn ≤ 50000 * W := le_trans h2L_t0 (by omega)
    have h2L_s : m2L.spaceOf sIn ≤ 5000 * W := le_trans h2L_s0 (by omega)
    have ⟨h2XLP_t, h2XLP_s, h2XLP_o⟩ := tm_pair_ts m2X m2L sIn h2X_t h2X_s h2L_t h2L_s hsInL h2XL h2LL
    have ⟨h2XL_t0, h2XL_s0⟩ := tm_comp_ts (TM2Spec.pair m2X m2L) tmNatAdd sIn h2XLP_t h2XLP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [m2X, m2L, mX, mL, mXL, mCtx, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [m2X, m2L, mX, mL, mXL, mCtx, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL h2XLP_o h2XLL'
    have h2XL_t : m2XL.timeOf sIn ≤ 5 * 10 ^ 5 * W := le_trans h2XL_t0 (by omega)
    have h2XL_s : m2XL.spaceOf sIn ≤ 2 * 10 ^ 4 * W := le_trans h2XL_s0 (by omega)
    have hMin_ts : tmMinNat.timeOf ((yI + σ * L2) + L2, X + X + (L + L)) ≤ 10 * (C0 * T1) ∧
        tmMinNat.spaceOf ((yI + σ * L2) + L2, X + X + (L + L)) ≤ 10 * (C0 * S1) := by
      have h0 := hCmn ((yI + σ * L2) + L2, X + X + (L + L)) trivial; dsimp only at h0
      have hL' : (nat2Enc ((yI + σ * L2) + L2, X + X + (L + L))).length + 1 ≤ 10 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have h1 : Cmn * (10 * W) ≤ 10 * (C0 * W) := by
        calc Cmn * (10 * W) = 10 * (Cmn * W) := by ring
          _ ≤ 10 * (C0 * W) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right W hCmn_le)
      exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cmn hL') (le_trans h1 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 hW_T1)))),
        le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cmn hL') (le_trans h1 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 hW_S1))))⟩
    have ⟨hHiP_t, hHiP_s, hHiP_o⟩ := tm_pair_ts mHiB m2XL sIn hHB_t hHB_s h2XL_t h2XL_s hsInL hHiBL h2XLL'
    have ⟨hHi_t0, hHi_s0⟩ := tm_comp_ts (TM2Spec.pair mHiB m2XL) tmMinNat sIn hHiP_t hHiP_s hMin_ts.1 hMin_ts.2 hsInL hHiP_o hHiL
    have hHi_t : mHi.timeOf sIn ≤ 5 * 10 ^ 6 * (C0 * T1) := le_trans hHi_t0 (by omega)
    have hHi_s : mHi.spaceOf sIn ≤ 2 * 10 ^ 5 * (C0 * S1) := le_trans hHi_s0 (by omega)
    have ⟨hOutP_t, hOutP_s, hOutP_o⟩ := tm_pair_ts mLo mHi sIn hLo_t hLo_s hHi_t hHi_s hsInL hLoL hHiL
    have ⟨hOut_t0, hOut_s0⟩ := tm_comp_ts (TM2Spec.pair mLo mHi) (tmOddSquaresShifted M) sIn hOutP_t hOutP_s hos_t hos_s hsInL hOutP_o hos_o
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mOut sIn hCtx_t hCtx_s hOut_t0 hOut_s0 hsInL hCtxL hos_o
    have hEqT : (tmH3NearUsStep M).timeOf sIn = (TM2Spec.pair mCtx mOut).timeOf sIn := by
      unfold tmH3NearUsStep; exact tmSpecCongr_timeOf _ _ sIn
    have hEqS : (tmH3NearUsStep M).spaceOf sIn = (TM2Spec.pair mCtx mOut).spaceOf sIn := by
      unfold tmH3NearUsStep; exact tmSpecCongr_spaceOf _ _ sIn
    rw [hEqT, hEqS, hOut_eq]
    have hFt : (TM2Spec.pair mCtx mOut).timeOf sIn ≤ 10 ^ 8 * (C0 * T1) := by
      linarith only [hAll_t, hW, hW_T1, hNW_T1, hT1_C]
    have hFs : (TM2Spec.pair mCtx mOut).spaceOf sIn ≤ 10 ^ 8 * (C0 * S1) := by
      linarith only [hAll_s, hW, hW_S1, hNW_S1, hS1_C]
    exact ⟨hFt, hFs, hos_o⟩
  -- Output encoding length of `h3NearUsFn q`:
  have hOutL : (listBitEnc (listBitEnc natEnc) (h3NearUsFn q)).length ≤ 10 * (h * Nblk * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc natEnc) (xs := h3NearUsFn q) (W := 4 * (Nblk * W)) fun xs hxs => by
      rcases List.mem_map.mp hxs with ⟨σ, hσ, rfl⟩
      exact (hStep σ (List.mem_range.mp hσ)).2.2
    rw [h3NearUsFn_length] at h0
    have h1 : 2 ≤ Nblk * W := by nlinarith only [hNblk_pos, hW]
    calc _ ≤ h * (10 * (Nblk * W)) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 10 * (h * Nblk * W) := by ring
  -- Scan over `List.range h`:
  have hSc := tmListScanMap_const_bounds (g := fun c' σ => h3NearUsStepFn c' σ)
    (tmH3NearUsStep M) ctx (List.range h) (30 * W) W
    (10 ^ 8 * (C0 * (Nblk * (Tm + W) + W ^ 2))) (10 ^ 8 * (C0 * (Nblk * W + Sm))) (4 * (Nblk * W)) hCtxL
    (fun σ hσ => by
      have hσ' := List.mem_range.mp hσ
      have hs := hStep σ hσ'
      exact ⟨le_trans (natEnc_length_mono (le_of_lt hσ')) hhL, hs.1, hs.2.1, hs.2.2⟩)
  dsimp only at hSc
  have hRngL : (listBitEnc natEnc (List.range h)).length ≤ 4 * (h * W) := by
    have h0 := listBitEnc_bound_le natEnc (xs := List.range h) (W := W) fun σ hσ =>
      le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hσ))) hhL
    rw [List.length_range] at h0
    calc _ ≤ h * (4 * W) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 4 * (h * W) := by ring
  have hT_C : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left Ttot h1_C0
  have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  have hSc_t : (tmListScanMap (pairBitEnc nat2Enc nat2Enc) natEnc (listBitEnc natEnc)
      (fun p => (p.1, h3NearUsStepFn p.1 p.2)) (tmH3NearUsStep M)).timeOf (ctx, List.range h) ≤ 10 ^ 9 * (C0 * Ttot) := by
    have h0 := hSc.1; rw [List.length_range, hSc.2.2.1] at h0
    have h1 : 2 * (10 ^ 8 * (C0 * (Nblk * (Tm + W) + W ^ 2))) + 24 * (30 * W) + 10 * W + 8 * (4 * (Nblk * W)) + 60 ≤
        3 * 10 ^ 8 * (C0 * (Nblk * (Tm + W) + W ^ 2)) := by
      have ha : W ≤ C0 * (Nblk * (Tm + W) + W ^ 2) := le_trans (le_trans hW_sq (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ h1_C0)
      have hb : Nblk * W ≤ C0 * (Nblk * (Tm + W) + W ^ 2) :=
        le_trans (le_trans (Nat.mul_le_mul_left Nblk (Nat.le_add_left W Tm)) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ h1_C0)
      omega
    have h2 : h * (3 * 10 ^ 8 * (C0 * (Nblk * (Tm + W) + W ^ 2))) = 3 * 10 ^ 8 * (C0 * Ttot) := by dsimp only [Ttot]; ring
    have h3 := Nat.mul_le_mul_left h h1; rw [h2] at h3
    have hOL : (listBitEnc (listBitEnc natEnc) ((List.range h).map fun x => h3NearUsStepFn ctx x)).length ≤ 10 * (h * Nblk * W) := hOutL
    exact le_trans h0 (by omega)
  have hSc_s : (tmListScanMap (pairBitEnc nat2Enc nat2Enc) natEnc (listBitEnc natEnc)
      (fun p => (p.1, h3NearUsStepFn p.1 p.2)) (tmH3NearUsStep M)).spaceOf (ctx, List.range h) ≤ 10 ^ 9 * (C0 * Stot) := by
    have h0 := hSc.2.1; rw [hSc.2.2.1] at h0
    have h1 : Nblk * W + Sm ≤ Stot := by
      have : Nblk * W ≤ h * Nblk * W := by
        calc Nblk * W = 1 * (Nblk * W) := (one_mul _).symm
          _ ≤ h * (Nblk * W) := Nat.mul_le_mul_right _ hh
          _ = h * Nblk * W := by ring
      dsimp only [Stot]; omega
    have h2 : 10 ^ 8 * (C0 * (Nblk * W + Sm)) ≤ 10 ^ 8 * (C0 * Stot) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 h1)
    have hOL : (listBitEnc (listBitEnc natEnc) ((List.range h).map fun x => h3NearUsStepFn ctx x)).length ≤ 10 * (h * Nblk * W) := hOutL
    have hNW_St : Nblk * W ≤ Stot := le_trans (Nat.le_add_right _ _) h1
    have hhNW_St : h * Nblk * W ≤ Stot := by dsimp only [Stot]; omega
    exact le_trans h0 (by omega)
  -- Top-level submachines matching `tmH3NearUs M`:
  let mCtx := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc
  let mH := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc
  let mRng := TM2Spec.comp mH tmRange
  have hCtx_t : mCtx.timeOf q ≤ 300 * W := le_trans (fst_t hInL) (by omega)
  have hCtx_s : mCtx.spaceOf q ≤ 220 * W := le_trans (fst_s hInL) (by omega)
  have hH_t : mH.timeOf q ≤ 300 * W := le_trans (snd_t hInL) (by omega)
  have hH_s : mH.spaceOf q ≤ 220 * W := le_trans (snd_s hInL) (by omega)
  have hRng_ts : tmRange.timeOf h ≤ 4 * (C0 * Ttot) ∧ tmRange.spaceOf h ≤ 4 * (C0 * Stot) := by
    have h0 := hCrng h trivial; dsimp only at h0
    have h1 : (h + 1) * ((natEnc h).length + 1) ≤ 4 * (h * W) := by
      calc _ ≤ (2 * h) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (h * W) := by ring
    have h2 : Crng * (4 * (h * W)) ≤ 4 * (C0 * (h * W)) := by
      calc Crng * (4 * (h * W)) = 4 * (Crng * (h * W)) := by ring
        _ ≤ 4 * (C0 * (h * W)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hCrng_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Crng h1) (le_trans h2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhW_T)))),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Crng h1) (le_trans h2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhW_St))))⟩
  have ⟨hRM_t, hRM_s⟩ := tm_comp_ts mH tmRange q hH_t hH_s hRng_ts.1 hRng_ts.2 hInL hhL hRngL
  have ⟨hSP_t, hSP_s, hSP_o⟩ := tm_pair_ts mCtx mRng q hCtx_t hCtx_s hRM_t hRM_s hInL hCtxL hRngL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mCtx mRng)
    (tmListScanMap (pairBitEnc nat2Enc nat2Enc) natEnc (listBitEnc natEnc)
      (fun p => (p.1, h3NearUsStepFn p.1 p.2)) (tmH3NearUsStep M)) q
    hSP_t hSP_s hSc_t hSc_s hInL hSP_o (by rw [hSc.2.2.1]; exact hOutL : _ ≤ 10 * (h * Nblk * W))
  have hEqT : (tmH3NearUs M).timeOf q = (TM2Spec.comp (TM2Spec.pair mCtx mRng)
      (tmListScanMap (pairBitEnc nat2Enc nat2Enc) natEnc (listBitEnc natEnc)
        (fun p => (p.1, h3NearUsStepFn p.1 p.2)) (tmH3NearUsStep M))).timeOf q := by
    unfold tmH3NearUs; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3NearUs M).spaceOf q = (TM2Spec.comp (TM2Spec.pair mCtx mRng)
      (tmListScanMap (pairBitEnc nat2Enc nat2Enc) natEnc (listBitEnc natEnc)
        (fun p => (p.1, h3NearUsStepFn p.1 p.2)) (tmH3NearUsStep M))).spaceOf q := by
    unfold tmH3NearUs; exact tmSpecCongr_spaceOf _ _ q
  have hE1 : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
  have hhNW_St : h * Nblk * W ≤ Stot := by dsimp only [Stot]; omega
  dsimp only; rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 10 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 10 * C0 * Stot; omega), hOutL⟩

set_option maxHeartbeats 600000 in
lemma tmH3NearVs_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (yI L2 h W : ℕ),
      1 ≤ W → 1 ≤ h →
      (natEnc yI).length ≤ W → (natEnc L2).length ≤ W → (natEnc h).length ≤ W →
      (natEnc (yI + h * L2)).length ≤ W →
      let q : (ℕ × ℕ) × ℕ := ((yI, L2), h)
      let Nblk := Nat.sqrt L2 + 3
      (tmH3NearVs M).timeOf q ≤ C * (h * (Nblk * (mulTimeBound M (4 * W) + W) + W ^ 2)) ∧
      (tmH3NearVs M).spaceOf q ≤ C * (h * Nblk * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (listBitEnc (listBitEnc natEnc) (h3NearVsFn q)).length ≤ 10 * (h * Nblk * W) := by
  obtain ⟨Chr, hChr⟩ := tmH3ReversedSquares_bounds M
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cmul, hCmul⟩ := hasTSO_tmNatMul M
  set C0 := Chr + Crng + Cmul + 20
  have hChr_le : Chr ≤ C0 := by dsimp only [C0]; omega
  have hCrng_le : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCmul_le : Cmul ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 10 * C0, fun yI L2 h W hW hh hyI hL2 hhL hyhL => ?_⟩
  set ctx : ℕ × ℕ := (yI, L2)
  set q : (ℕ × ℕ) × ℕ := (ctx, h)
  set Nblk := Nat.sqrt L2 + 3
  set Tm := mulTimeBound M (4 * W)
  set Sm := Tm * maxPushCount M.tm
  set Ttot := h * (Nblk * (Tm + W) + W ^ 2)
  set Stot := h * Nblk * W + Sm
  have hNblk_pos : 3 ≤ Nblk := by dsimp only [Nblk]; omega
  have hW_St : W ≤ Stot := by
    have : 1 ≤ h * Nblk := Nat.mul_pos hh (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Nblk) * W := Nat.mul_le_mul_right W this
      _ ≤ Stot := by dsimp only [Stot]; omega
  have hW_sq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW
  have hW2_T : W ^ 2 ≤ Ttot := le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hh)
  have hW_T : W ≤ Ttot := le_trans hW_sq hW2_T
  have hhNW_T : h * Nblk * W ≤ Ttot := by
    have h1 : Nblk * W ≤ Nblk * (Tm + W) + W ^ 2 := le_trans (Nat.mul_le_mul_left Nblk (Nat.le_add_left W Tm)) (Nat.le_add_right _ _)
    have h2 := Nat.mul_le_mul_left h h1
    rw [← mul_assoc] at h2; exact h2
  have hhW_St : h * W ≤ Stot := by
    have : h * W ≤ h * Nblk * W := Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right h (by omega))
    dsimp only [Stot]; omega
  have hhW_T : h * W ≤ Ttot := le_trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right h (by omega))) hhNW_T
  have hCtxL : (nat2Enc ctx).length ≤ 5 * W := by dsimp only [ctx, nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat2Enc natEnc q).length ≤ 14 * W := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only; omega
  have hStep : ∀ σ < h,
      (tmH3NearVsStep M).timeOf (ctx, σ) ≤ 10 ^ 7 * (C0 * (Nblk * (Tm + W) + W ^ 2)) ∧
      (tmH3NearVsStep M).spaceOf (ctx, σ) ≤ 10 ^ 7 * (C0 * (Nblk * W + Sm)) ∧
      (listBitEnc natEnc (h3NearVsStepFn ctx σ)).length ≤ 4 * (Nblk * W) := fun σ hσ => by
    set sIn := (ctx, σ)
    set T1 := Nblk * (Tm + W) + W ^ 2
    set S1 := Nblk * W + Sm
    have hW_T1 : W ≤ T1 := le_trans hW_sq (Nat.le_add_left _ _)
    have hW_S1 : W ≤ S1 := le_trans (Nat.le_mul_of_pos_left W (by omega)) (Nat.le_add_right _ _)
    have hNW_T1 : Nblk * W ≤ T1 := le_trans (Nat.mul_le_mul_left Nblk (Nat.le_add_left W Tm)) (Nat.le_add_right _ _)
    have hNW_S1 : Nblk * W ≤ S1 := Nat.le_add_right _ _
    have hT1_C : T1 ≤ C0 * T1 := Nat.le_mul_of_pos_left T1 h1_C0
    have hS1_C : S1 ≤ C0 * S1 := Nat.le_mul_of_pos_left S1 h1_C0
    have hσL : (natEnc σ).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hσ)) hhL
    have hsInL : (pairBitEnc nat2Enc natEnc sIn).length ≤ 14 * W := by
      dsimp only [sIn]; rw [pairBitEnc_length]; dsimp only; omega
    have hprod_le : σ * L2 ≤ yI + h * L2 := le_trans (Nat.mul_le_mul_right L2 (le_of_lt hσ)) (Nat.le_add_left _ _)
    have hlo_le : yI + σ * L2 ≤ yI + h * L2 := Nat.add_le_add_left (Nat.mul_le_mul_right L2 (le_of_lt hσ)) yI
    have hhi_le : (yI + σ * L2) + L2 ≤ yI + h * L2 := by
      have : (yI + σ * L2) + L2 = yI + (σ + 1) * L2 := by ring
      rw [this]; exact Nat.add_le_add_left (Nat.mul_le_mul_right L2 hσ) yI
    have hProdL : (natEnc (σ * L2)).length ≤ W := le_trans (natEnc_length_mono hprod_le) hyhL
    have hLoL : (natEnc (yI + σ * L2)).length ≤ W := le_trans (natEnc_length_mono hlo_le) hyhL
    have hHiL : (natEnc ((yI + σ * L2) + L2)).length ≤ W := le_trans (natEnc_length_mono hhi_le) hyhL
    have hcnt_le : Nat.sqrt (((yI + σ * L2) + L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2 ≤ Nblk := by
      have hdiv : ((yI + σ * L2) + L2) / 4 ≤ (yI + σ * L2) / 4 + L2 := by omega
      have h1 : Nat.sqrt (((yI + σ * L2) + L2) / 4) ≤ Nat.sqrt ((yI + σ * L2) / 4 + L2) := Nat.sqrt_le_sqrt hdiv
      have h2 := natSqrt_add_le ((yI + σ * L2) / 4) L2
      dsimp only [Nblk]; omega
    have hhr := hChr (yI + σ * L2) ((yI + σ * L2) + L2) W hW hLoL hHiL
    dsimp only at hhr
    have hhr_t : (tmH3ReversedSquares M).timeOf (yI + σ * L2, (yI + σ * L2) + L2) ≤ C0 * T1 :=
      le_trans hhr.1 (Nat.mul_le_mul hChr_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcnt_le) _))
    have hhr_s : (tmH3ReversedSquares M).spaceOf (yI + σ * L2, (yI + σ * L2) + L2) ≤ C0 * S1 :=
      le_trans hhr.2.1 (Nat.mul_le_mul hChr_le (Nat.add_le_add_right (Nat.mul_le_mul_right W hcnt_le) _))
    have hhr_o : (listBitEnc natEnc (h3ReversedSquares (yI + σ * L2) ((yI + σ * L2) + L2))).length ≤ 4 * (Nblk * W) :=
      le_trans hhr.2.2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right W hcnt_le))
    let mCtx := TM2Spec.fst nat2Enc natEnc
    let mSig := TM2Spec.snd nat2Enc natEnc
    let mYI := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
    let mL2 := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
    let mProd := TM2Spec.comp (TM2Spec.pair mSig mL2) (tmNatMul M)
    let mLo := TM2Spec.comp (TM2Spec.pair mYI mProd) tmNatAdd
    let mHi := TM2Spec.comp (TM2Spec.pair mLo mL2) tmNatAdd
    let mOut := TM2Spec.comp (TM2Spec.pair mLo mHi) (tmH3ReversedSquares M)
    have hCtx_t : mCtx.timeOf sIn ≤ 80 * W := le_trans (fst_t hsInL) (by omega)
    have hCtx_s : mCtx.spaceOf sIn ≤ 60 * W := le_trans (fst_s hsInL) (by omega)
    have hSig_t : mSig.timeOf sIn ≤ 80 * W := le_trans (snd_t hsInL) (by omega)
    have hSig_s : mSig.spaceOf sIn ≤ 60 * W := le_trans (snd_s hsInL) (by omega)
    have ⟨hYI_t0, hYI_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst natEnc natEnc) sIn hCtx_t hCtx_s
      (le_trans (fst_t hCtxL) (by omega) : _ ≤ 30 * W) (le_trans (fst_s hCtxL) (by omega) : _ ≤ 25 * W) hsInL hCtxL hyI
    have ⟨hL2_t0, hL2_s0⟩ := tm_comp_ts mCtx (TM2Spec.snd natEnc natEnc) sIn hCtx_t hCtx_s
      (le_trans (snd_t hCtxL) (by omega) : _ ≤ 30 * W) (le_trans (snd_s hCtxL) (by omega) : _ ≤ 25 * W) hsInL hCtxL hL2
    have hYI_t : mYI.timeOf sIn ≤ 500 * W := le_trans hYI_t0 (by omega)
    have hYI_s : mYI.spaceOf sIn ≤ 200 * W := le_trans hYI_s0 (by omega)
    have hL2_t : mL2.timeOf sIn ≤ 500 * W := le_trans hL2_t0 (by omega)
    have hL2_s : mL2.spaceOf sIn ≤ 200 * W := le_trans hL2_s0 (by omega)
    have hMul_ts : (tmNatMul M).timeOf (σ, L2) ≤ 3 * (C0 * T1) ∧ (tmNatMul M).spaceOf (σ, L2) ≤ 3 * (C0 * S1) := by
      have h0 := hCmul (σ, L2) trivial; dsimp only at h0
      have hmle : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) ≤ Tm := mulTimeBound_mono M (by omega)
      have h3W_NW : 3 * W ≤ Nblk * W := Nat.mul_le_mul_right W hNblk_pos
      have hT : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) + (natEnc σ).length + (natEnc L2).length + 1 ≤ 3 * T1 := by
        have : Tm ≤ T1 := le_trans (Nat.le_add_right Tm W) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ Nblk)) (Nat.le_add_right _ _))
        omega
      have hS : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) * maxPushCount M.tm + (natEnc σ).length + (natEnc L2).length + 1 ≤ 3 * S1 := by
        have : mulTimeBound M ((natEnc σ).length + (natEnc L2).length) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hmle
        dsimp only [S1]; omega
      have h1 : Cmul * (3 * T1) ≤ 3 * (C0 * T1) := by
        calc Cmul * (3 * T1) = 3 * (Cmul * T1) := by ring
          _ ≤ 3 * (C0 * T1) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right T1 hCmul_le)
      have h2 : Cmul * (3 * S1) ≤ 3 * (C0 * S1) := by
        calc Cmul * (3 * S1) = 3 * (Cmul * S1) := by ring
          _ ≤ 3 * (C0 * S1) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right S1 hCmul_le)
      exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cmul hT) h1),
        le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cmul hS) h2)⟩
    have ⟨hPrP_t, hPrP_s, hPrP_o⟩ := tm_pair_ts mSig mL2 sIn hSig_t hSig_s hL2_t hL2_s hsInL hσL hL2
    have ⟨hPr_t0, hPr_s0⟩ := tm_comp_ts (TM2Spec.pair mSig mL2) (tmNatMul M) sIn hPrP_t hPrP_s hMul_ts.1 hMul_ts.2 hsInL hPrP_o hProdL
    have hPr_t : mProd.timeOf sIn ≤ 5000 * (C0 * T1) := le_trans hPr_t0 (by omega)
    have hPr_s : mProd.spaceOf sIn ≤ 1000 * (C0 * S1) := le_trans hPr_s0 (by omega)
    have ⟨hLoP_t, hLoP_s, hLoP_o⟩ := tm_pair_ts mYI mProd sIn hYI_t hYI_s hPr_t hPr_s hsInL hyI hProdL
    have ⟨hLo_t0, hLo_s0⟩ := tm_comp_ts (TM2Spec.pair mYI mProd) tmNatAdd sIn hLoP_t hLoP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mYI, mProd, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mYI, mProd, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL hLoP_o hLoL
    have hLo_t : mLo.timeOf sIn ≤ 30000 * (C0 * T1) := le_trans hLo_t0 (by omega)
    have hLo_s : mLo.spaceOf sIn ≤ 3000 * (C0 * S1) := le_trans hLo_s0 (by omega)
    have ⟨hHiP_t, hHiP_s, hHiP_o⟩ := tm_pair_ts mLo mL2 sIn hLo_t hLo_s hL2_t hL2_s hsInL hLoL hL2
    have ⟨hHi_t0, hHi_s0⟩ := tm_comp_ts (TM2Spec.pair mLo mL2) tmNatAdd sIn hHiP_t hHiP_s
      (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mLo, mYI, mProd, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mLo, mYI, mProd, mCtx, mSig, mL2, sIn, ctx]; omega) : _ ≤ 100 * W)
      hsInL hHiP_o hHiL
    have hHi_t : mHi.timeOf sIn ≤ 160000 * (C0 * T1) := le_trans hHi_t0 (by omega)
    have hHi_s : mHi.spaceOf sIn ≤ 10000 * (C0 * S1) := le_trans hHi_s0 (by omega)
    have ⟨hOutP_t, hOutP_s, hOutP_o⟩ := tm_pair_ts mLo mHi sIn hLo_t hLo_s hHi_t hHi_s hsInL hLoL hHiL
    have ⟨hOut_t0, hOut_s0⟩ := tm_comp_ts (TM2Spec.pair mLo mHi) (tmH3ReversedSquares M) sIn hOutP_t hOutP_s hhr_t hhr_s hsInL hOutP_o hhr_o
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mOut sIn hCtx_t hCtx_s hOut_t0 hOut_s0 hsInL hCtxL hhr_o
    have hEqT : (tmH3NearVsStep M).timeOf sIn = (TM2Spec.pair mCtx mOut).timeOf sIn := by
      unfold tmH3NearVsStep; exact tmSpecCongr_timeOf _ _ sIn
    have hEqS : (tmH3NearVsStep M).spaceOf sIn = (TM2Spec.pair mCtx mOut).spaceOf sIn := by
      unfold tmH3NearVsStep; exact tmSpecCongr_spaceOf _ _ sIn
    rw [hEqT, hEqS]
    exact ⟨le_trans hAll_t (by omega), le_trans hAll_s (by omega), hhr_o⟩
  have hOutL : (listBitEnc (listBitEnc natEnc) (h3NearVsFn q)).length ≤ 10 * (h * Nblk * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc natEnc) (xs := h3NearVsFn q) (W := 4 * (Nblk * W)) fun xs hxs => by
      rcases List.mem_map.mp hxs with ⟨σ, hσ, rfl⟩
      exact (hStep σ (List.mem_range.mp hσ)).2.2
    rw [h3NearVsFn_length] at h0
    have h1 : 2 ≤ Nblk * W := by nlinarith only [hNblk_pos, hW]
    calc _ ≤ h * (10 * (Nblk * W)) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 10 * (h * Nblk * W) := by ring
  have hSc := tmListScanMap_const_bounds (g := fun c' σ => h3NearVsStepFn c' σ)
    (tmH3NearVsStep M) ctx (List.range h) (5 * W) W
    (10 ^ 7 * (C0 * (Nblk * (Tm + W) + W ^ 2))) (10 ^ 7 * (C0 * (Nblk * W + Sm))) (4 * (Nblk * W)) hCtxL
    (fun σ hσ => by
      have hσ' := List.mem_range.mp hσ
      have hs := hStep σ hσ'
      exact ⟨le_trans (natEnc_length_mono (le_of_lt hσ')) hhL, hs.1, hs.2.1, hs.2.2⟩)
  dsimp only at hSc
  have hRngL : (listBitEnc natEnc (List.range h)).length ≤ 4 * (h * W) := by
    have h0 := listBitEnc_bound_le natEnc (xs := List.range h) (W := W) fun σ hσ =>
      le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hσ))) hhL
    rw [List.length_range] at h0
    calc _ ≤ h * (4 * W) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 4 * (h * W) := by ring
  have hT_C : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left Ttot h1_C0
  have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  have hSc_t : (tmListScanMap nat2Enc natEnc (listBitEnc natEnc)
      (fun p => (p.1, h3NearVsStepFn p.1 p.2)) (tmH3NearVsStep M)).timeOf (ctx, List.range h) ≤ 10 ^ 8 * (C0 * Ttot) := by
    have h0 := hSc.1; rw [List.length_range, hSc.2.2.1] at h0
    have h1 : 2 * (10 ^ 7 * (C0 * (Nblk * (Tm + W) + W ^ 2))) + 24 * (5 * W) + 10 * W + 8 * (4 * (Nblk * W)) + 60 ≤
        3 * 10 ^ 7 * (C0 * (Nblk * (Tm + W) + W ^ 2)) := by
      have ha : W ≤ C0 * (Nblk * (Tm + W) + W ^ 2) := le_trans (le_trans hW_sq (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ h1_C0)
      have hb : Nblk * W ≤ C0 * (Nblk * (Tm + W) + W ^ 2) :=
        le_trans (le_trans (Nat.mul_le_mul_left Nblk (Nat.le_add_left W Tm)) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ h1_C0)
      omega
    have h2 : h * (3 * 10 ^ 7 * (C0 * (Nblk * (Tm + W) + W ^ 2))) = 3 * 10 ^ 7 * (C0 * Ttot) := by dsimp only [Ttot]; ring
    have h3 := Nat.mul_le_mul_left h h1; rw [h2] at h3
    have hOL : (listBitEnc (listBitEnc natEnc) ((List.range h).map fun x => h3NearVsStepFn ctx x)).length ≤ 10 * (h * Nblk * W) := hOutL
    exact le_trans h0 (by omega)
  have hSc_s : (tmListScanMap nat2Enc natEnc (listBitEnc natEnc)
      (fun p => (p.1, h3NearVsStepFn p.1 p.2)) (tmH3NearVsStep M)).spaceOf (ctx, List.range h) ≤ 10 ^ 8 * (C0 * Stot) := by
    have h0 := hSc.2.1; rw [hSc.2.2.1] at h0
    have h1 : Nblk * W + Sm ≤ Stot := by
      have : Nblk * W ≤ h * Nblk * W := by
        calc Nblk * W = 1 * (Nblk * W) := (one_mul _).symm
          _ ≤ h * (Nblk * W) := Nat.mul_le_mul_right _ hh
          _ = h * Nblk * W := by ring
      dsimp only [Stot]; omega
    have h2 : 10 ^ 7 * (C0 * (Nblk * W + Sm)) ≤ 10 ^ 7 * (C0 * Stot) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 h1)
    have hOL : (listBitEnc (listBitEnc natEnc) ((List.range h).map fun x => h3NearVsStepFn ctx x)).length ≤ 10 * (h * Nblk * W) := hOutL
    have hNW_St : Nblk * W ≤ Stot := le_trans (Nat.le_add_right _ _) h1
    have hhNW_St : h * Nblk * W ≤ Stot := by dsimp only [Stot]; omega
    exact le_trans h0 (by omega)
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mH := TM2Spec.snd nat2Enc natEnc
  let mRng := TM2Spec.comp mH tmRange
  have hCtx_t : mCtx.timeOf q ≤ 80 * W := le_trans (fst_t hInL) (by omega)
  have hCtx_s : mCtx.spaceOf q ≤ 60 * W := le_trans (fst_s hInL) (by omega)
  have hH_t : mH.timeOf q ≤ 80 * W := le_trans (snd_t hInL) (by omega)
  have hH_s : mH.spaceOf q ≤ 60 * W := le_trans (snd_s hInL) (by omega)
  have hRng_ts : tmRange.timeOf h ≤ 4 * (C0 * Ttot) ∧ tmRange.spaceOf h ≤ 4 * (C0 * Stot) := by
    have h0 := hCrng h trivial; dsimp only at h0
    have h1 : (h + 1) * ((natEnc h).length + 1) ≤ 4 * (h * W) := by
      calc _ ≤ (2 * h) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (h * W) := by ring
    have h2 : Crng * (4 * (h * W)) ≤ 4 * (C0 * (h * W)) := by
      calc Crng * (4 * (h * W)) = 4 * (Crng * (h * W)) := by ring
        _ ≤ 4 * (C0 * (h * W)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hCrng_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Crng h1) (le_trans h2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhW_T)))),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Crng h1) (le_trans h2 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhW_St))))⟩
  have ⟨hRM_t, hRM_s⟩ := tm_comp_ts mH tmRange q hH_t hH_s hRng_ts.1 hRng_ts.2 hInL hhL hRngL
  have ⟨hSP_t, hSP_s, hSP_o⟩ := tm_pair_ts mCtx mRng q hCtx_t hCtx_s hRM_t hRM_s hInL hCtxL hRngL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat2Enc natEnc (listBitEnc natEnc)
      (fun p => (p.1, h3NearVsStepFn p.1 p.2)) (tmH3NearVsStep M)) q
    hSP_t hSP_s hSc_t hSc_s hInL hSP_o (by rw [hSc.2.2.1]; exact hOutL : _ ≤ 10 * (h * Nblk * W))
  have hEqT : (tmH3NearVs M).timeOf q = (TM2Spec.comp (TM2Spec.pair mCtx mRng)
      (tmListScanMap nat2Enc natEnc (listBitEnc natEnc)
        (fun p => (p.1, h3NearVsStepFn p.1 p.2)) (tmH3NearVsStep M))).timeOf q := by
    unfold tmH3NearVs; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3NearVs M).spaceOf q = (TM2Spec.comp (TM2Spec.pair mCtx mRng)
      (tmListScanMap nat2Enc natEnc (listBitEnc natEnc)
        (fun p => (p.1, h3NearVsStepFn p.1 p.2)) (tmH3NearVsStep M))).spaceOf q := by
    unfold tmH3NearVs; exact tmSpecCongr_spaceOf _ _ q
  have hE1 : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
  have hhNW_St : h * Nblk * W ≤ Stot := by dsimp only [Stot]; omega
  dsimp only; rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 10 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 10 * C0 * Stot; omega), hOutL⟩

lemma tmDyadicS1ZipOne_bounds :
    ∃ C : ℕ, ∀ (s : Stage1HalfOut) (J rho3 W : ℕ),
      1 ≤ J → 1 ≤ W →
      s.1.length ≤ rho3 → s.2.length = J →
      (∀ t ∈ s.1, (natEnc t).length ≤ W) →
      (∀ r ∈ s.2, r.length = s.1.length ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W) →
      tmDyadicS1ZipOne.timeOf s ≤ C * (J * (rho3 + 1) * W) ∧
      tmDyadicS1ZipOne.spaceOf s ≤ C * (J * (rho3 + 1) * W) ∧
      (listBitEnc nodePairsEnc (dyadicS1ZipOneFn s)).length ≤ 30 * (J * (rho3 + 1) * W) := by
  refine ⟨10 ^ 5, fun s J rho3 W hJ hW hrL hs2L ht_ok hr_ok => ?_⟩
  set R := (rho3 + 1) * W
  have h1_R : 1 ≤ R := Nat.mul_pos (Nat.succ_pos rho3) hW
  have htagsL : (listBitEnc natEnc s.1).length ≤ 4 * R := by
    have h0 := listBitEnc_bound_le natEnc (xs := s.1) (W := W) ht_ok
    calc _ ≤ s.1.length * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (rho3 + 1) * (4 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * R := by dsimp only [R]; ring
  have hrowL : ∀ r ∈ s.2, (listBitEnc fxComplexEnc r).length ≤ 4 * R := fun r hr => by
    have h0 := listBitEnc_bound_le fxComplexEnc (xs := r) (W := W) (hr_ok r hr).2
    rw [(hr_ok r hr).1] at h0
    calc _ ≤ s.1.length * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (rho3 + 1) * (4 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * R := by dsimp only [R]; ring
  have hzipL : ∀ r ∈ s.2, (nodePairsEnc (s.1.zip r)).length ≤ 12 * R := fun r hr => by
    have h0 := listBitEnc_bound_le (pairBitEnc natEnc fxComplexEnc) (xs := s.1.zip r) (W := 5 * W) fun p hp => by
      have hm := List.of_mem_zip hp
      rw [pairBitEnc_length]; have := ht_ok p.1 hm.1; have := (hr_ok r hr).2 p.2 hm.2; omega
    have hzl : (s.1.zip r).length = s.1.length := by simp [(hr_ok r hr).1]
    rw [hzl] at h0
    calc _ ≤ s.1.length * (12 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (rho3 + 1) * (12 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 * R := by dsimp only [R]; ring
  have hOutL : (listBitEnc nodePairsEnc (dyadicS1ZipOneFn s)).length ≤ 30 * (J * (rho3 + 1) * W) := by
    have h0 := listBitEnc_bound_le nodePairsEnc (xs := dyadicS1ZipOneFn s) (W := 12 * R) fun np hnp => by
      rcases List.mem_map.mp hnp with ⟨r, hr, rfl⟩
      exact hzipL r hr
    rw [show (dyadicS1ZipOneFn s).length = J by simp [dyadicS1ZipOneFn, hs2L]] at h0
    have hR1 : 1 ≤ R := Nat.mul_pos (Nat.succ_pos rho3) hW
    calc _ ≤ J * (30 * R) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
      _ = 30 * (J * (rho3 + 1) * W) := by dsimp only [R]; ring
  have hs2Enc : (listBitEnc (listBitEnc fxComplexEnc) s.2).length ≤ 10 * (J * (rho3 + 1) * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := s.2) (W := 4 * R) hrowL
    rw [hs2L] at h0
    have hR1 : 1 ≤ R := Nat.mul_pos (Nat.succ_pos rho3) hW
    calc _ ≤ J * (10 * R) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
      _ = 10 * (J * (rho3 + 1) * W) := by dsimp only [R]; ring
  let mStep : TM2Spec (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc))
      (pairBitEnc (listBitEnc natEnc) nodePairsEnc) (fun q => (q.1, q.1.zip q.2)) :=
    TM2Spec.pair (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc)) (tmZipList natEnc fxComplexEnc)
  have hSc := tmListScanMap_const_bounds (g := fun t r => t.zip r) mStep s.1 s.2
    (4 * R) (4 * R) (2000 * R) (1000 * R) (12 * R) htagsL
    (fun r hr => by
      have hrE := hrowL r hr; have hzE := hzipL r hr
      have hPL : (pairBitEnc (listBitEnc natEnc) (listBitEnc fxComplexEnc) (s.1, r)).length ≤ 14 * R := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hFt : (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc)).timeOf (s.1, r) ≤ 70 * R := le_trans (fst_t hPL) (by omega)
      have hFs : (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc)).spaceOf (s.1, r) ≤ 50 * R := le_trans (fst_s hPL) (by omega)
      have hZt : (tmZipList natEnc fxComplexEnc).timeOf (s.1, r) ≤ 400 * R := by
        have := tmZipList_timeOf_le natEnc fxComplexEnc (s.1, r); dsimp only at this; omega
      have hZs : (tmZipList natEnc fxComplexEnc).spaceOf (s.1, r) ≤ 200 * R := by
        have := tmZipList_spaceOf_le natEnc fxComplexEnc (s.1, r); dsimp only at this; omega
      have ⟨ht, hs, _⟩ := tm_pair_ts (TM2Spec.fst (listBitEnc natEnc) (listBitEnc fxComplexEnc))
        (tmZipList natEnc fxComplexEnc) (s.1, r) hFt hFs hZt hZs hPL htagsL hzE
      exact ⟨hrE, le_trans ht (by omega), le_trans hs (by omega), hzE⟩)
  dsimp only at hSc
  have hEqT : tmDyadicS1ZipOne.timeOf s = (tmListScanMap (listBitEnc natEnc) (listBitEnc fxComplexEnc) nodePairsEnc
      (fun q => (q.1, q.1.zip q.2)) mStep).timeOf s := by
    unfold tmDyadicS1ZipOne; exact tmSpecCongr_timeOf _ _ s
  have hEqS : tmDyadicS1ZipOne.spaceOf s = (tmListScanMap (listBitEnc natEnc) (listBitEnc fxComplexEnc) nodePairsEnc
      (fun q => (q.1, q.1.zip q.2)) mStep).spaceOf s := by
    unfold tmDyadicS1ZipOne; exact tmSpecCongr_spaceOf _ _ s
  have hJR : J * R = J * (rho3 + 1) * W := by dsimp only [R]; ring
  have hR_JR : R ≤ J * (rho3 + 1) * W := by rw [← hJR]; exact Nat.le_mul_of_pos_left R hJ
  have h0t := hSc.1; rw [hs2L, hSc.2.2.1] at h0t
  have h0s := hSc.2.1; rw [hSc.2.2.1] at h0s
  have h1 : J * (2 * (2000 * R) + 24 * (4 * R) + 10 * (4 * R) + 8 * (12 * R) + 60) ≤ 5000 * (J * (rho3 + 1) * W) := by
    have ha : 2 * (2000 * R) + 24 * (4 * R) + 10 * (4 * R) + 8 * (12 * R) + 60 ≤ 5000 * R := by omega
    calc _ ≤ J * (5000 * R) := Nat.mul_le_mul_left J ha
      _ = 5000 * (J * (rho3 + 1) * W) := by rw [← hJR]; ring
  have hOL : (listBitEnc nodePairsEnc (s.2.map fun r => s.1.zip r)).length ≤ 30 * (J * (rho3 + 1) * W) := hOutL
  rw [hEqT, hEqS]
  exact ⟨le_trans h0t (by omega), le_trans h0s (by omega), hOutL⟩

/-! ## Section 3: `tmDyadicS1HalfBuild`, `tmDyadicCollectAlphas`, and `tmH3DyadicStage1` -/

private noncomputable def tmDyadicS1OneStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc (pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc) (listBitEnc natEnc))
      (pairBitEnc (pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc) stage1HalfOutEnc)
      (fun q => (q.1, stage1HalfFastFn (q.1.1, (q.1.2, q.2)))) :=
  let eCtx := pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc
  let mCtx := TM2Spec.fst eCtx (listBitEnc natEnc)
  let mXs := TM2Spec.snd eCtx (listBitEnc natEnc)
  let mCf := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc)
  let mOm := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc)
  let mOut := TM2Spec.comp (TM2Spec.pair mCf (TM2Spec.pair mOm mXs)) (tmConvStage1Half M)
  TM2Spec.pair mCtx mOut

attribute [irreducible] tmDyadicS1OneStep

noncomputable def tmDyadicS1HalfBuild
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicS1HalfInEnc dyadicS1HalfOutEnc dyadicS1HalfBuildFn :=
  let mCfg := TM2Spec.fst dyadicS1HalfCfgEnc (listBitEnc (listBitEnc natEnc))
  let mXss := TM2Spec.snd dyadicS1HalfCfgEnc (listBitEnc (listBitEnc natEnc))
  let mCf := TM2Spec.comp mCfg (TM2Spec.fst (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) (pairBitEnc fxComplexEnc natEnc))
  let mOmH := TM2Spec.comp mCfg (TM2Spec.snd (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) (pairBitEnc fxComplexEnc natEnc))
  let mOm := TM2Spec.comp mOmH (TM2Spec.fst fxComplexEnc natEnc)
  let mH := TM2Spec.comp mOmH (TM2Spec.snd fxComplexEnc natEnc)
  let mCp := TM2Spec.comp mCf (TM2Spec.fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mJ := TM2Spec.comp mCp tmCpJ
  let eCtx := pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc
  let mS1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCf mOm) mXss)
    (tmListScanMap eCtx (listBitEnc natEnc) stage1HalfOutEnc
      (fun q => (q.1, stage1HalfFastFn (q.1.1, (q.1.2, q.2)))) (tmDyadicS1OneStep M))
  let mTags := TM2Spec.comp mS1 (tmListMap stage1HalfOutEnc (listBitEnc natEnc) Prod.fst
    (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc))))
  let mZip := TM2Spec.comp mS1 (tmListMap stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne)
  let mFlat := TM2Spec.comp mZip (tmListFlatten nodePairsEnc)
  let mTr := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mH mJ) mFlat)
    (tmFloydTransposeTyped nodePairsEnc [] M)
  let mByNode := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ mH) mTr)
    (tmListChunkFast nodePairsEnc M)
  tmSpecCongr (TM2Spec.pair mTags mByNode) (fun q => by
    dsimp only [dyadicS1HalfBuildFn]
    rw [listScanMap_constState_eq (g := fun (c : (ConvParams × (Bool × Bool)) × FxComplex) (xs : List ℕ) =>
      stage1HalfFastFn (c.1, (c.2, xs)))])

attribute [irreducible] tmDyadicS1HalfBuild

private noncomputable def tmDivQStep :
    TM2Spec nat2Enc nat2Enc (fun q : ℕ × ℕ => (q.1, q.2 / q.1)) :=
  TM2Spec.pair (TM2Spec.fst natEnc natEnc)
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatDiv)

attribute [irreducible] tmDivQStep

noncomputable def tmDyadicCollectAlphas :
    TM2Spec (pairBitEnc natEnc (listBitEnc (listBitEnc natEnc))) (listBitEnc natEnc) dyadicCollectAlphasFn :=
  let mQ := TM2Spec.fst natEnc (listBitEnc (listBitEnc natEnc))
  let mTL := TM2Spec.snd natEnc (listBitEnc (listBitEnc natEnc))
  let mFlat := TM2Spec.comp mTL (tmListFlatten natEnc)
  let mDivs := TM2Spec.comp (TM2Spec.pair mQ mFlat)
    (tmListScanMap natEnc natEnc natEnc (fun q : ℕ × ℕ => (q.1, q.2 / q.1)) tmDivQStep)
  tmSpecCongr (TM2Spec.comp mDivs tmSortDedupNat) (fun q => by
    dsimp only [dyadicCollectAlphasFn]
    rw [listScanMap_constState_eq (g := fun (Q x : ℕ) => x / Q)])

attribute [irreducible] tmDyadicCollectAlphas

private noncomputable def tmH3S1One
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (bb : Bool × Bool) :
    TM2Spec dyadicS1InEnc dyadicS1HalfOutEnc
      (fun inp =>
        let cp := inp.1.1; let X := inp.1.2.1; let L := inp.1.2.2.1; let yI := inp.1.2.2.2
        let e := inp.2.1; let L2 := inp.2.2.1; let ω := inp.2.2.2; let h := 2 ^ e
        let xs := if bb.1 then h3NearUsFn (((yI, L2), (X, L)), h) else h3NearVsFn ((yI, L2), h)
        dyadicS1HalfBuildFn (((cp, bb), (ω, h)), xs)) :=
  let mL := TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))
  let mR := TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))
  let mCp := TM2Spec.comp mL (TM2Spec.fst convParamsEnc nat3Enc)
  let mXLY := TM2Spec.comp mL (TM2Spec.snd convParamsEnc nat3Enc)
  let mX := TM2Spec.comp mXLY (TM2Spec.fst natEnc nat2Enc)
  let mLY := TM2Spec.comp mXLY (TM2Spec.snd natEnc nat2Enc)
  let mL' := TM2Spec.comp mLY (TM2Spec.fst natEnc natEnc)
  let mYI := TM2Spec.comp mLY (TM2Spec.snd natEnc natEnc)
  let mE := TM2Spec.comp mR (TM2Spec.fst natEnc (pairBitEnc natEnc fxComplexEnc))
  let mL2Om := TM2Spec.comp mR (TM2Spec.snd natEnc (pairBitEnc natEnc fxComplexEnc))
  let mL2 := TM2Spec.comp mL2Om (TM2Spec.fst natEnc fxComplexEnc)
  let mOm := TM2Spec.comp mL2Om (TM2Spec.snd natEnc fxComplexEnc)
  let mOne := TM2Spec.const dyadicS1InEnc natEnc 1
  let mH : TM2Spec dyadicS1InEnc natEnc (fun inp => 2 ^ inp.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mE mOne) tmNatShiftL) (fun inp => by dsimp only; ring)
  let mOmH := TM2Spec.pair mOm mH
  let mBB := TM2Spec.const dyadicS1InEnc (pairBitEnc boolBitEnc boolBitEnc) bb
  let mXS : TM2Spec dyadicS1InEnc (listBitEnc (listBitEnc natEnc))
      (fun inp => if bb.1 then h3NearUsFn (((inp.1.2.2.2, inp.2.2.1), (inp.1.2.1, inp.1.2.2.1)), 2 ^ inp.2.1)
                  else h3NearVsFn ((inp.1.2.2.2, inp.2.2.1), 2 ^ inp.2.1)) :=
    if h1 : bb.1 = true then
      tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mYI mL2) (TM2Spec.pair mX mL')) mH) (tmH3NearUs M))
        (fun _ => by simp [h1])
    else
      tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mYI mL2) mH) (tmH3NearVs M))
        (fun _ => by simp [h1])
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp mBB) mOmH) mXS) (tmDyadicS1HalfBuild M))
    (fun _ => rfl)

attribute [irreducible] tmH3S1One

noncomputable def tmH3DyadicStage1
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicS1InEnc dyadicS1OutEnc h3DyadicStage1Fn :=
  let mL := TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))
  let mCp := TM2Spec.comp mL (TM2Spec.fst convParamsEnc nat3Enc)
  let mUW := tmH3S1One M (true, true)
  let mVW := tmH3S1One M (false, true)
  let mUU := tmH3S1One M (true, false)
  let mVU := tmH3S1One M (false, false)
  let eTags := listBitEnc (listBitEnc natEnc)
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  let mUTW := TM2Spec.comp mUW (TM2Spec.fst eTags eBN)
  let mUBW := TM2Spec.comp mUW (TM2Spec.snd eTags eBN)
  let mVBW := TM2Spec.comp mVW (TM2Spec.snd eTags eBN)
  let mUTU := TM2Spec.comp mUU (TM2Spec.fst eTags eBN)
  let mUBU := TM2Spec.comp mUU (TM2Spec.snd eTags eBN)
  let mVBU := TM2Spec.comp mVU (TM2Spec.snd eTags eBN)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mAllTags := TM2Spec.comp (TM2Spec.pair mUTW mUTU) (tmListAppend (listBitEnc natEnc))
  let mAlphas := TM2Spec.comp (TM2Spec.pair mQ mAllTags) tmDyadicCollectAlphas
  tmSpecCongr (TM2Spec.pair (TM2Spec.pair mAlphas (TM2Spec.pair mUBW mVBW)) (TM2Spec.pair mUBU mVBU)) (fun _ => rfl)

attribute [irreducible] tmH3DyadicStage1

/-! ## Section 4: Time, Space & Output Bounds for `tmDyadicS1HalfBuild`, `tmDyadicCollectAlphas`, `tmH3DyadicStage1` -/

set_option maxHeartbeats 800000 in
lemma tmDyadicS1HalfBuild_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (isX isW : Bool) (ω : FxComplex) (h : ℕ) (xss : List (List ℕ))
      (rho3 Nblk W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpP cp → cpP cp ≤ cpJ cp →
      1 ≤ h → xss.length = h →
      (convParamsEnc cp).length + cpB cp + cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 100 ≤ W →
      3 * cpB3 cp + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W → (natEnc h).length ≤ W →
      (∀ xs ∈ xss, xs.length ≤ Nblk ∧ (∀ x ∈ xs, (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp) ∧
        2 * (cpB cp + (natEnc (if isW then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W ∧
        (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.length ≤ rho3) →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
        (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W) →
      let q : DyadicS1HalfIn := (((cp, (isX, isW)), (ω, h)), xss)
      let J := cpJ cp; let B3 := cpB3 cp
      let L_N := Nat.log 2 (Nblk + 1) + 2
      let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (rho3 + 1) + 2
      let L_hJ := Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3
      let TmS1 := mulTimeBound M (3 * J * B3)
      let TmW := mulTimeBound M (48 * W)
      let out := dyadicS1HalfBuildFn q
      (tmDyadicS1HalfBuild M).timeOf q ≤
        C * (h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) +
          (Nblk + 1) * (L_N * W ^ 2 + TmW)) + (J + 1) * L_hJ * TmW) ∧
      (tmDyadicS1HalfBuild M).spaceOf q ≤
        C * (h * ((rho3 + 1) * J + Nblk + 1) * W + (TmS1 + TmW) * maxPushCount M.tm) ∧
      out.1.length = h ∧
      (∀ tl ∈ out.1, tl.length ≤ rho3 ∧ ∀ tag ∈ tl, (natEnc tag).length ≤ 24 * W) ∧
      out.2.length = J ∧
      (∀ nd ∈ out.2, nd.length = h ∧ ∀ u ∈ nd, u.length ≤ rho3 ∧
        ∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18) ∧
      (dyadicS1HalfOutEnc out).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
  obtain ⟨Cs1, hCs1⟩ := tmConvStage1Half_bounds M
  obtain ⟨Czip, hCzip⟩ := tmDyadicS1ZipOne_bounds
  obtain ⟨Cj, hCj⟩ := hasTSO_tmCpJ
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten nodePairsEnc
  obtain ⟨Ctr, hCtr⟩ := hasTSOOn_tmFloydTransposeTyped nodePairsEnc [] M
  obtain ⟨Cch, hCch⟩ := hasTSOOn_tmListChunkFast nodePairsEnc M
  set C0 := Cs1 + Czip + Cj + Cfl + Ctr + Cch + 100
  have hCs1_le : Cs1 ≤ C0 := by dsimp only [C0]; omega
  have hCzip_le : Czip ≤ C0 := by dsimp only [C0]; omega
  have hCj_le : Cj ≤ C0 := by dsimp only [C0]; omega
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hCtr_le : Ctr ≤ C0 := by dsimp only [C0]; omega
  have hCch_le : Cch ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 10 * C0, fun cp isX isW ω h xss rho3 Nblk W hW1 hQ hB2 hP hPJ hh hxssL hW hB3W hω hhL hxss hch => ?_⟩
  set J := cpJ cp; set B3 := cpB3 cp
  set L_N := Nat.log 2 (Nblk + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (rho3 + 1) + 2
  set L_hJ := Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmW := mulTimeBound M (48 * W)
  set SmAll := (TmS1 + TmW) * maxPushCount M.tm
  set Ttot := h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) + (J + 1) * L_hJ * TmW
  set Stot := h * ((rho3 + 1) * J + Nblk + 1) * W + SmAll
  set cfg : DyadicS1HalfCfg := ((cp, (isX, isW)), (ω, h))
  set q : DyadicS1HalfIn := (cfg, xss)
  set s1 := xss.map fun xs => stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))
  set tagsList := s1.map Prod.fst
  set z := s1.map dyadicS1ZipOneFn
  set flat := z.flatten
  set tr := matTransposeD ([] : NodePairs) h J flat
  set byNode := chunkExactFast J h tr
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hJL : (natEnc J).length ≤ W := by
    dsimp only [J, cpJ]; rw [natEnc_length, Nat.size_pow]; omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW100]
  have hR1 : 1 ≤ (rho3 + 1) * J := Nat.mul_pos (Nat.succ_pos rho3) hJ1
  have hW_St : W ≤ Stot := by
    have : 1 ≤ h * ((rho3 + 1) * J + Nblk + 1) := Nat.mul_pos hh (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * ((rho3 + 1) * J + Nblk + 1)) * W := Nat.mul_le_mul_right W this
      _ ≤ Stot := by dsimp only [Stot]; omega
  have hhJW_St : h * (rho3 + 1) * J * W ≤ Stot := by
    have : h * ((rho3 + 1) * J) * W ≤ h * ((rho3 + 1) * J + Nblk + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (by omega))
    have hrew : h * (rho3 + 1) * J * W = h * ((rho3 + 1) * J) * W := by ring
    dsimp only [Stot]; omega
  have hhNW_St : h * (Nblk + 1) * W ≤ Stot := by
    have : h * (Nblk + 1) * W ≤ h * ((rho3 + 1) * J + Nblk + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (by omega))
    dsimp only [Stot]; omega
  have hW_T : W ≤ Ttot := by
    have h1 : W ≤ (Nblk + 1) * (L_N * W ^ 2 + TmW) :=
      le_trans hW_sq (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
        (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos Nblk))))
    exact le_trans h1 (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_mul_of_pos_left _ hh) (Nat.le_add_right _ _)))
  have hhJW_T : h * (rho3 + 1) * J * W ≤ Ttot := by
    have h1 : J * W ≤ J * (TmW + W) * (L_rJ + L_hJ) :=
      le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ, L_hJ]; omega))
    have h2 : (rho3 + 1) * (J * W) ≤ (rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) :=
      Nat.mul_le_mul_left _ (le_trans h1 (Nat.le_add_left _ _))
    have h3 : h * ((rho3 + 1) * (J * W)) ≤
        h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) :=
      Nat.mul_le_mul_left h (le_trans h2 (Nat.le_add_right _ _))
    have hrew : h * ((rho3 + 1) * (J * W)) = h * (rho3 + 1) * J * W := by ring
    dsimp only [Ttot]; omega
  have hhNW_T : h * (Nblk + 1) * W ≤ Ttot := by
    have h1 : W ≤ L_N * W ^ 2 + TmW :=
      le_trans hW_sq (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega)) (Nat.le_add_right _ _))
    have h2 : h * ((Nblk + 1) * W) ≤
        h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) :=
      Nat.mul_le_mul_left h (le_trans (Nat.mul_le_mul_left (Nblk + 1) h1) (Nat.le_add_left _ _))
    have hrew : h * ((Nblk + 1) * W) = h * (Nblk + 1) * W := by ring
    dsimp only [Ttot]; omega
  have hT_C : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left Ttot h1_C0
  have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  -- Per-element Stage-1 output properties:
  have hs1_el : ∀ xs ∈ xss,
      let res := stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))
      (tmConvStage1Half M).timeOf ((cp, (isX, isW)), (ω, xs)) ≤
        C0 * ((rho3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) ∧
      (tmConvStage1Half M).spaceOf ((cp, (isX, isW)), (ω, xs)) ≤
        C0 * ((rho3 + 1) * J * W + SmAll + (Nblk + 1) * W) ∧
      res.1.length ≤ rho3 ∧ res.2.length = J ∧
      (∀ sl ∈ res.2, sl.length = res.1.length ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ 12 * W + 18) ∧
      (∀ t ∈ res.1, (natEnc t).length ≤ 24 * W) ∧
      (stage1HalfOutEnc res).length ≤ C0 * ((rho3 + 1) * J * W) := fun xs hxs => by
    have hx := hxss xs hxs
    have hb := hCs1 cp isX isW ω xs W hW1 hQ hB2 hP hPJ hW hB3W hω (fun x h => (hx.2.1 x h).1) (fun x h => (hx.2.1 x h).2) hx.2.2.1 hch
    dsimp only at hb
    set r := (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.length
    have hr_le : r ≤ rho3 := hx.2.2.2
    have hLN_le : Nat.log 2 (xs.length + 1) + 2 ≤ L_N := by
      dsimp only [L_N]; have := Nat.log_mono_right (b := 2) (show xs.length + 1 ≤ Nblk + 1 by omega); omega
    have hLrJ_le : Nat.log 2 (J + 1) + Nat.log 2 (r + 1) + 2 ≤ L_rJ := by
      dsimp only [L_rJ]; have := Nat.log_mono_right (b := 2) (show r + 1 ≤ rho3 + 1 by omega); omega
    have h2W_48 : mulTimeBound M (2 * W) ≤ TmW := mulTimeBound_mono M (by omega)
    refine ⟨le_trans hb.1 (Nat.mul_le_mul hCs1_le (Nat.add_le_add
        (Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left J (by omega)) hLrJ_le) _))
        (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLN_le) _)))),
      le_trans hb.2.1 (Nat.mul_le_mul hCs1_le (by
        have h1 : (r + 1) * J * W ≤ (rho3 + 1) * J * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega))
        have h2 : (xs.length + 1) * W ≤ (Nblk + 1) * W := Nat.mul_le_mul_right W (by omega)
        have hSm : SmAll = TmS1 * maxPushCount M.tm + TmW * maxPushCount M.tm := Nat.add_mul _ _ _
        rw [hSm]; dsimp only [TmS1, TmW, J, B3, r] at h1 ⊢; omega)),
      hr_le, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      le_trans hb.2.2.2.2.2.2 (Nat.mul_le_mul hCs1_le (Nat.mul_le_mul_right W (Nat.mul_le_mul_right J (by omega))))⟩
  -- Output structural properties of `tagsList`, `z`, `flat`, `tr`, `byNode`:
  have hs1L : s1.length = h := by simp [s1, hxssL]
  have htagsLen : tagsList.length = h := by simp [tagsList, hs1L]
  have htags_ok : ∀ tl ∈ tagsList, tl.length ≤ rho3 ∧ ∀ tag ∈ tl, (natEnc tag).length ≤ 24 * W := by
    intro tl htl; rcases List.mem_map.mp htl with ⟨s, hs, rfl⟩
    rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
    exact ⟨(hs1_el xs hxs).2.2.1, (hs1_el xs hxs).2.2.2.2.2.1⟩
  have hzLen : z.length = h := by simp [z, hs1L]
  have hz_ok : ∀ r ∈ z, r.length = J ∧ ∀ u ∈ r, u.length ≤ rho3 ∧
      ∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18 := by
    intro r hr; rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
    rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
    have he := hs1_el xs hxs
    refine ⟨by simp [dyadicS1ZipOneFn, he.2.2.2.1], fun u hu => ?_⟩
    rcases List.mem_map.mp hu with ⟨sl, hsl, rfl⟩
    have hsl' := he.2.2.2.2.1 sl hsl
    refine ⟨by simp [hsl'.1, he.2.2.1], fun p hp => ?_⟩
    have hm := List.of_mem_zip hp
    exact ⟨he.2.2.2.2.2.1 p.1 hm.1, hsl'.2 p.2 hm.2⟩
  have hflatLen : flat.length = h * J := by
    have hmap : z.map List.length = List.replicate h J := by
      refine List.ext_getElem (by simp [hzLen]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact (hz_ok _ (List.getElem_mem _)).1
    rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]
  have htrLen : tr.length = J * h := matTransposeD_length _ _ _ _
  have hBN_eq : byNode = chunkExact J h tr := chunkExactFast_eq_chunkExact _ htrLen
  have hBN_len : byNode.length = J := by rw [hBN_eq]; simp [chunkExact]
  have hBN_ok : ∀ nd ∈ byNode, nd.length = h ∧ ∀ u ∈ nd, u.length ≤ rho3 ∧
      ∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18 := by
    intro nd hnd; rw [hBN_eq] at hnd; unfold chunkExact at hnd
    rcases List.mem_map.mp hnd with ⟨k, hk, rfl⟩
    have hk_lt := List.mem_range.mp hk
    have h1 : (k + 1) * h ≤ J * h := Nat.mul_le_mul_right h hk_lt
    have h2 : (k + 1) * h = k * h + h := by ring
    refine ⟨by rw [List.length_take, List.length_drop, htrLen]; omega, fun u hu => ?_⟩
    have hu_tr : u ∈ tr := List.mem_of_mem_drop (List.mem_of_mem_take hu)
    rcases List.mem_iff_getElem.mp hu_tr with ⟨idx, hidx, rfl⟩
    have hidx' : idx < J * h := by rw [← htrLen]; exact hidx
    set k0 := idx / h; set σ0 := idx % h
    have hk0 : k0 < J := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
    have hσ0 : σ0 < h := Nat.mod_lt idx hh
    have hidx_eq : idx = k0 * h + σ0 := by rw [mul_comm, Nat.div_add_mod]
    have hget_tr : tr[idx]'hidx = flat.getD (σ0 * J + k0) [] := by
      have hg : tr.getD idx [] = tr[idx]'hidx := by simp [List.getD_eq_getElem?_getD, hidx]
      rw [← hg, hidx_eq]; exact matTransposeD_getD ([] : NodePairs) h J flat hk0 hσ0
    rw [hget_tr]
    have hlt_fl : σ0 * J + k0 < flat.length := by
      rw [hflatLen]
      have : (σ0 + 1) * J ≤ h * J := Nat.mul_le_mul_right J hσ0
      have : (σ0 + 1) * J = σ0 * J + J := by ring
      omega
    have hu_fl : flat.getD (σ0 * J + k0) [] ∈ flat := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_fl]; exact List.getElem_mem hlt_fl
    rcases List.mem_flatten.mp hu_fl with ⟨r, hr, hru⟩
    exact (hz_ok r hr).2 _ hru
  -- Encoding bounds on `tagsList`, `byNode`, `out`:
  have hNpEnc : ∀ u : NodePairs, u.length ≤ rho3 →
      (∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18) →
      (nodePairsEnc u).length ≤ 130 * ((rho3 + 1) * W) := fun u huL hu => by
    have h0 := listBitEnc_bound_le (pairBitEnc natEnc fxComplexEnc) (xs := u) (W := 62 * W) fun p hp => by
      rw [pairBitEnc_length]; have := hu p hp; omega
    calc _ ≤ u.length * (130 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (rho3 + 1) * (130 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 130 * ((rho3 + 1) * W) := by ring
  have hTagsEnc : (listBitEnc (listBitEnc natEnc) tagsList).length ≤ 110 * (h * (rho3 + 1) * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc natEnc) (xs := tagsList) (W := 50 * ((rho3 + 1) * W)) fun tl htl => by
      have h1 := listBitEnc_bound_le natEnc (xs := tl) (W := 24 * W) (htags_ok tl htl).2
      have htlL := (htags_ok tl htl).1
      calc _ ≤ tl.length * (50 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (50 * W) := Nat.mul_le_mul_right _ (by omega)
        _ = 50 * ((rho3 + 1) * W) := by ring
    rw [htagsLen] at h0
    have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW100]
    calc _ ≤ h * (110 * ((rho3 + 1) * W)) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 110 * (h * (rho3 + 1) * W) := by ring
  have hBNEnc : (listBitEnc (listBitEnc nodePairsEnc) byNode).length ≤ 600 * (h * (rho3 + 1) * J * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc nodePairsEnc) (xs := byNode) (W := 270 * (h * (rho3 + 1) * W)) fun nd hnd => by
      have h1 := listBitEnc_bound_le nodePairsEnc (xs := nd) (W := 130 * ((rho3 + 1) * W)) fun u hu =>
        hNpEnc u ((hBN_ok nd hnd).2 u hu).1 ((hBN_ok nd hnd).2 u hu).2
      rw [(hBN_ok nd hnd).1] at h1
      have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW100]
      calc _ ≤ h * (270 * ((rho3 + 1) * W)) := le_trans h1 (Nat.mul_le_mul_left h (by omega))
        _ = 270 * (h * (rho3 + 1) * W) := by ring
    rw [hBN_len] at h0
    have : 2 ≤ h * (rho3 + 1) * W := by have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh (Nat.succ_pos _); nlinarith only [this, hW100]
    calc _ ≤ J * (600 * (h * (rho3 + 1) * W)) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
      _ = 600 * (h * (rho3 + 1) * J * W) := by ring
  have hOutEnc : (dyadicS1HalfOutEnc (tagsList, byNode)).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    dsimp only [dyadicS1HalfOutEnc]; rw [pairBitEnc_length]; dsimp only
    have : h * (rho3 + 1) * W ≤ h * (rho3 + 1) * J * W := by
      have : h * (rho3 + 1) ≤ h * (rho3 + 1) * J := Nat.le_mul_of_pos_right _ hJ1
      exact Nat.mul_le_mul_right W this
    have : 2 ≤ h * (rho3 + 1) * J * W := by have : 1 ≤ h * (rho3 + 1) * J := Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1; nlinarith only [this, hW100]
    omega
  -- Input & intermediate encoding bounds:
  have hCfL : (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc) (cp, (isX, isW))).length ≤ 3 * W := by
    have h1 : (pairBitEnc boolBitEnc boolBitEnc (isX, isW)).length = 5 := by rw [pairBitEnc_length]; rfl
    rw [pairBitEnc_length]; dsimp only; rw [h1]; omega
  have hOmHL : (pairBitEnc fxComplexEnc natEnc (ω, h)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hCfgL : (dyadicS1HalfCfgEnc cfg).length ≤ 14 * W := by
    dsimp only [dyadicS1HalfCfgEnc, cfg]; rw [pairBitEnc_length]; dsimp only; omega
  have hXssL : (listBitEnc (listBitEnc natEnc) xss).length ≤ 10 * (h * (Nblk + 1) * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc natEnc) (xs := xss) (W := 4 * ((Nblk + 1) * W)) fun xs hxs => by
      have h1 := listBitEnc_bound_le natEnc (xs := xs) (W := W) (fun x hx => ((hxss xs hxs).2.1 x hx).1)
      have hxsL' := (hxss xs hxs).1
      calc _ ≤ xs.length * (4 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (Nblk + 1) * (4 * W) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * ((Nblk + 1) * W) := by ring
    rw [hxssL] at h0
    have : 2 ≤ (Nblk + 1) * W := by nlinarith only [hW100]
    calc _ ≤ h * (10 * ((Nblk + 1) * W)) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 10 * (h * (Nblk + 1) * W) := by ring
  have hInL : (dyadicS1HalfInEnc q).length ≤ 40 * Stot := by
    dsimp only [dyadicS1HalfInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have hCtxL : (pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc ((cp, (isX, isW)), ω)).length ≤ 10 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hS1Enc : (listBitEnc stage1HalfOutEnc s1).length ≤ 4 * (C0 * (h * (rho3 + 1) * J * W)) := by
    have h0 := listBitEnc_bound_le stage1HalfOutEnc (xs := s1) (W := C0 * ((rho3 + 1) * J * W)) fun s hs => by
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      exact (hs1_el xs hxs).2.2.2.2.2.2
    rw [hs1L] at h0
    have hpos : 2 ≤ C0 * ((rho3 + 1) * J * W) := by
      have h1 : 100 ≤ (rho3 + 1) * J * W := by nlinarith only [hR1, hW100]
      nlinarith only [h1_C0, h1]
    calc _ ≤ h * (4 * (C0 * ((rho3 + 1) * J * W))) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 4 * (C0 * (h * (rho3 + 1) * J * W)) := by ring
  have hzEnc : (listBitEnc (listBitEnc nodePairsEnc) z).length ≤ 600 * (h * (rho3 + 1) * J * W) := by
    have h0 := listBitEnc_bound_le (listBitEnc nodePairsEnc) (xs := z) (W := 270 * ((rho3 + 1) * J * W)) fun r hr => by
      have h1 := listBitEnc_bound_le nodePairsEnc (xs := r) (W := 130 * ((rho3 + 1) * W)) fun u hu =>
        hNpEnc u ((hz_ok r hr).2 u hu).1 ((hz_ok r hr).2 u hu).2
      rw [(hz_ok r hr).1] at h1
      have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW100]
      calc _ ≤ J * (270 * ((rho3 + 1) * W)) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 270 * ((rho3 + 1) * J * W) := by ring
    rw [hzLen] at h0
    have : 2 ≤ (rho3 + 1) * J * W := by nlinarith only [hR1, hW100]
    calc _ ≤ h * (600 * ((rho3 + 1) * J * W)) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 600 * (h * (rho3 + 1) * J * W) := by ring
  have hFlatEnc : (listBitEnc nodePairsEnc flat).length ≤ 600 * (h * (rho3 + 1) * J * W) :=
    le_trans (listBitEnc_flatten_le nodePairsEnc z) hzEnc
  have hTrEnc : (listBitEnc nodePairsEnc tr).length ≤ 600 * (h * (rho3 + 1) * J * W) := by
    rw [listBitEnc_matTransposeD_eq _ _ _ _ _ hflatLen]; exact hFlatEnc
  -- Submachines matching `tmDyadicS1HalfBuild M`:
  let eCtx := pairBitEnc (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc
  let mCfg := TM2Spec.fst dyadicS1HalfCfgEnc (listBitEnc (listBitEnc natEnc))
  let mXss := TM2Spec.snd dyadicS1HalfCfgEnc (listBitEnc (listBitEnc natEnc))
  let mCf := TM2Spec.comp mCfg (TM2Spec.fst (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) (pairBitEnc fxComplexEnc natEnc))
  let mOmH := TM2Spec.comp mCfg (TM2Spec.snd (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) (pairBitEnc fxComplexEnc natEnc))
  let mOm := TM2Spec.comp mOmH (TM2Spec.fst fxComplexEnc natEnc)
  let mH := TM2Spec.comp mOmH (TM2Spec.snd fxComplexEnc natEnc)
  let mCp := TM2Spec.comp mCf (TM2Spec.fst convParamsEnc (pairBitEnc boolBitEnc boolBitEnc))
  let mJ := TM2Spec.comp mCp tmCpJ
  let mS1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCf mOm) mXss)
    (tmListScanMap eCtx (listBitEnc natEnc) stage1HalfOutEnc
      (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) (tmDyadicS1OneStep M))
  let mTags := TM2Spec.comp mS1 (tmListMap stage1HalfOutEnc (listBitEnc natEnc) Prod.fst
    (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc))))
  let mZip := TM2Spec.comp mS1 (tmListMap stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne)
  let mFlat := TM2Spec.comp mZip (tmListFlatten nodePairsEnc)
  let mTr := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mH mJ) mFlat)
    (tmFloydTransposeTyped nodePairsEnc [] M)
  let mByNode := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ mH) mTr)
    (tmListChunkFast nodePairsEnc M)
  have hSt_T : Stot ≤ 2 * Ttot + SmAll := by
    have : h * ((rho3 + 1) * J + Nblk + 1) * W = h * (rho3 + 1) * J * W + h * (Nblk + 1) * W := by ring
    dsimp only [Stot]; omega
  have hCfg_t : mCfg.timeOf q ≤ 200 * Stot := le_trans (fst_t hInL) (by omega)
  have hCfg_s : mCfg.spaceOf q ≤ 150 * Stot := le_trans (fst_s hInL) (by omega)
  have hXss_t : mXss.timeOf q ≤ 200 * Stot := le_trans (snd_t hInL) (by omega)
  have hXss_s : mXss.spaceOf q ≤ 150 * Stot := le_trans (snd_s hInL) (by omega)
  have ⟨hCf_t0, hCf_s0⟩ := tm_comp_ts mCfg (TM2Spec.fst _ _) q hCfg_t hCfg_s
    (le_trans (fst_t hCfgL) (by omega) : _ ≤ 70 * W) (le_trans (fst_s hCfgL) (by omega) : _ ≤ 50 * W) hInL hCfgL hCfL
  have ⟨hOmH_t0, hOmH_s0⟩ := tm_comp_ts mCfg (TM2Spec.snd _ _) q hCfg_t hCfg_s
    (le_trans (snd_t hCfgL) (by omega) : _ ≤ 70 * W) (le_trans (snd_s hCfgL) (by omega) : _ ≤ 50 * W) hInL hCfgL hOmHL
  have hCf_t : mCf.timeOf q ≤ 1000 * Stot := le_trans hCf_t0 (by omega)
  have hCf_s : mCf.spaceOf q ≤ 500 * Stot := le_trans hCf_s0 (by omega)
  have hOmH_t : mOmH.timeOf q ≤ 1000 * Stot := le_trans hOmH_t0 (by omega)
  have hOmH_s : mOmH.spaceOf q ≤ 500 * Stot := le_trans hOmH_s0 (by omega)
  have ⟨hOm_t0, hOm_s0⟩ := tm_comp_ts mOmH (TM2Spec.fst _ _) q hOmH_t hOmH_s
    (le_trans (fst_t hOmHL) (by omega) : _ ≤ 30 * W) (le_trans (fst_s hOmHL) (by omega) : _ ≤ 20 * W) hInL hOmHL hω
  have ⟨hH_t0, hH_s0⟩ := tm_comp_ts mOmH (TM2Spec.snd _ _) q hOmH_t hOmH_s
    (le_trans (snd_t hOmHL) (by omega) : _ ≤ 30 * W) (le_trans (snd_s hOmHL) (by omega) : _ ≤ 20 * W) hInL hOmHL hhL
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mCf (TM2Spec.fst _ _) q hCf_t hCf_s
    (le_trans (fst_t hCfL) (by omega) : _ ≤ 25 * W) (le_trans (fst_s hCfL) (by omega) : _ ≤ 20 * W) hInL hCfL hCpL
  have hOm_t : mOm.timeOf q ≤ 4000 * Stot := le_trans hOm_t0 (by omega)
  have hOm_s : mOm.spaceOf q ≤ 1500 * Stot := le_trans hOm_s0 (by omega)
  have hH_t : mH.timeOf q ≤ 4000 * Stot := le_trans hH_t0 (by omega)
  have hH_s : mH.spaceOf q ≤ 1500 * Stot := le_trans hH_s0 (by omega)
  have hCp_t : mCp.timeOf q ≤ 4000 * Stot := le_trans hCp_t0 (by omega)
  have hCp_s : mCp.spaceOf q ≤ 1500 * Stot := le_trans hCp_s0 (by omega)
  have hCpJ_ts : tmCpJ.timeOf cp ≤ 4 * (C0 * W) ∧ tmCpJ.spaceOf cp ≤ 4 * (C0 * W) := by
    have h0 := hCj cp trivial; dsimp only at h0
    have h1 : (convParamsEnc cp).length + cpS cp + 1 ≤ 4 * W := by omega
    have h2 : Cj * (4 * W) ≤ 4 * (C0 * W) := by
      calc Cj * (4 * W) = 4 * (Cj * W) := by ring
        _ ≤ 4 * (C0 * W) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right W hCj_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cj h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cj h1) h2)⟩
  have ⟨hJ_t0, hJ_s0⟩ := tm_comp_ts mCp tmCpJ q hCp_t hCp_s hCpJ_ts.1 hCpJ_ts.2 hInL hCpL hJL
  have hJ_t : mJ.timeOf q ≤ 20000 * (C0 * Stot) := by
    have : C0 * W ≤ C0 * Stot := Nat.mul_le_mul_left C0 hW_St
    exact le_trans hJ_t0 (by omega)
  have hJ_s : mJ.spaceOf q ≤ 5000 * (C0 * Stot) := by
    have : C0 * W ≤ C0 * Stot := Nat.mul_le_mul_left C0 hW_St
    exact le_trans hJ_s0 (by omega)
  -- `mS1` via `tmListScanMap_const_bounds`:
  set ctx1 := ((cp, (isX, isW)), ω)
  set T1 := (rho3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) + (Nblk + 1) * (L_N * W ^ 2 + TmW)
  set S1 := (rho3 + 1) * J * W + SmAll + (Nblk + 1) * W
  have hSc := tmListScanMap_const_bounds (g := fun c' xs => stage1HalfFastFn (c'.1, (c'.2, xs)))
    (tmDyadicS1OneStep M) ctx1 xss (10 * W) (4 * ((Nblk + 1) * W))
    (500 * (C0 * T1)) (200 * (C0 * S1)) (C0 * ((rho3 + 1) * J * W)) hCtxL
    (fun xs hxs => by
      have he := hs1_el xs hxs
      have hxsE : (listBitEnc natEnc xs).length ≤ 4 * ((Nblk + 1) * W) := by
        have h1 := listBitEnc_bound_le natEnc (xs := xs) (W := W) (fun x hx => ((hxss xs hxs).2.1 x hx).1)
        have hxsL' := (hxss xs hxs).1
        calc _ ≤ xs.length * (4 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ ≤ (Nblk + 1) * (4 * W) := Nat.mul_le_mul_right _ (by omega)
          _ = 4 * ((Nblk + 1) * W) := by ring
      have hCtxL' : (eCtx ctx1).length ≤ 10 * W := hCtxL
      have hPL : (pairBitEnc eCtx (listBitEnc natEnc) (ctx1, xs)).length ≤ 30 * ((Nblk + 1) * W) := by
        rw [pairBitEnc_length]; dsimp only
        have : W ≤ (Nblk + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos Nblk)
        omega
      let aCtx := TM2Spec.fst eCtx (listBitEnc natEnc)
      let aXs := TM2Spec.snd eCtx (listBitEnc natEnc)
      let aCf := TM2Spec.comp aCtx (TM2Spec.fst (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc)
      let aOm := TM2Spec.comp aCtx (TM2Spec.snd (pairBitEnc convParamsEnc (pairBitEnc boolBitEnc boolBitEnc)) fxComplexEnc)
      let aOut := TM2Spec.comp (TM2Spec.pair aCf (TM2Spec.pair aOm aXs)) (tmConvStage1Half M)
      have haCtx_t : aCtx.timeOf (ctx1, xs) ≤ 150 * ((Nblk + 1) * W) := le_trans (fst_t hPL) (by have : W ≤ (Nblk + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos Nblk); omega)
      have haCtx_s : aCtx.spaceOf (ctx1, xs) ≤ 100 * ((Nblk + 1) * W) := le_trans (fst_s hPL) (by have : W ≤ (Nblk + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos Nblk); omega)
      have haXs_t : aXs.timeOf (ctx1, xs) ≤ 150 * ((Nblk + 1) * W) := le_trans (snd_t hPL) (by have : W ≤ (Nblk + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos Nblk); omega)
      have haXs_s : aXs.spaceOf (ctx1, xs) ≤ 100 * ((Nblk + 1) * W) := le_trans (snd_s hPL) (by have : W ≤ (Nblk + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos Nblk); omega)
      have ⟨haCf_t, haCf_s⟩ := tm_comp_ts aCtx (TM2Spec.fst _ _) (ctx1, xs) haCtx_t haCtx_s
        (le_trans (fst_t hCtxL) (by omega) : _ ≤ 50 * W) (le_trans (fst_s hCtxL) (by omega) : _ ≤ 40 * W) hPL hCtxL hCfL
      have ⟨haOm_t, haOm_s⟩ := tm_comp_ts aCtx (TM2Spec.snd _ _) (ctx1, xs) haCtx_t haCtx_s
        (le_trans (snd_t hCtxL) (by omega) : _ ≤ 50 * W) (le_trans (snd_s hCtxL) (by omega) : _ ≤ 40 * W) hPL hCtxL hω
      have ⟨hOX_t, hOX_s, hOX_o⟩ := tm_pair_ts aOm aXs (ctx1, xs) haOm_t haOm_s haXs_t haXs_s hPL hω hxsE
      have ⟨hS1P_t, hS1P_s, hS1P_o⟩ := tm_pair_ts aCf (TM2Spec.pair aOm aXs) (ctx1, xs) haCf_t haCf_s hOX_t hOX_s hPL hCfL hOX_o
      have ⟨hOut_t, hOut_s⟩ := tm_comp_ts (TM2Spec.pair aCf (TM2Spec.pair aOm aXs)) (tmConvStage1Half M) (ctx1, xs)
        hS1P_t hS1P_s he.1 he.2.1 hPL hS1P_o he.2.2.2.2.2.2
      have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts aCtx aOut (ctx1, xs) haCtx_t haCtx_s hOut_t hOut_s hPL hCtxL he.2.2.2.2.2.2
      have hNW_T1 : (Nblk + 1) * W ≤ T1 := by
        have : W ≤ L_N * W ^ 2 + TmW := le_trans hW_sq (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega)) (Nat.le_add_right _ _))
        exact le_trans (Nat.mul_le_mul_left _ this) (Nat.le_add_left _ _)
      have hNW_S1 : (Nblk + 1) * W ≤ S1 := by dsimp only [S1]; omega
      have hW_NW : W ≤ (Nblk + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos Nblk)
      have hRJW_T1 : (rho3 + 1) * J * W ≤ T1 := by
        have ha : J * W ≤ J * (TmW + W) * L_rJ := le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
        have hb : (rho3 + 1) * (J * W) ≤ (rho3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) :=
          Nat.mul_le_mul_left (rho3 + 1) (le_trans ha (Nat.le_add_left _ TmS1))
        have hc : (rho3 + 1) * (J * W) = (rho3 + 1) * J * W := by ring
        dsimp only [T1]; omega
      have hRJW_S1 : (rho3 + 1) * J * W ≤ S1 := by dsimp only [S1]; omega
      have hC_RJW_T : C0 * ((rho3 + 1) * J * W) ≤ C0 * T1 := Nat.mul_le_mul_left C0 hRJW_T1
      have hC_RJW_S : C0 * ((rho3 + 1) * J * W) ≤ C0 * S1 := Nat.mul_le_mul_left C0 hRJW_S1
      have hT1_C : T1 ≤ C0 * T1 := Nat.le_mul_of_pos_left T1 h1_C0
      have hS1_C : S1 ≤ C0 * S1 := Nat.le_mul_of_pos_left S1 h1_C0
      have h100_C0 : 100 ≤ C0 := by dsimp only [C0]; omega
      have hT1_100 : 100 * T1 ≤ C0 * T1 := Nat.mul_le_mul_right T1 h100_C0
      have hS1_100 : 100 * S1 ≤ C0 * S1 := Nat.mul_le_mul_right S1 h100_C0
      have hEqT : (tmDyadicS1OneStep M).timeOf (ctx1, xs) = (TM2Spec.pair aCtx aOut).timeOf (ctx1, xs) := by
        unfold tmDyadicS1OneStep; rfl
      have hEqS : (tmDyadicS1OneStep M).spaceOf (ctx1, xs) = (TM2Spec.pair aCtx aOut).spaceOf (ctx1, xs) := by
        unfold tmDyadicS1OneStep; rfl
      rw [hEqT, hEqS]
      have hT_fin : (TM2Spec.pair aCtx aOut).timeOf (ctx1, xs) ≤ 500 * (C0 * T1) := by
        linarith only [hAll_t, hNW_T1, hW_NW, hC_RJW_T, hT1_100, hW100]
      exact ⟨hxsE, hT_fin, le_trans hAll_s (by omega), he.2.2.2.2.2.2⟩)
  dsimp only at hSc
  have hS1_T1 : h * T1 ≤ Ttot := by
    have : T1 ≤ (rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) + (Nblk + 1) * (L_N * W ^ 2 + TmW) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)) _
    exact le_trans (Nat.mul_le_mul_left h this) (Nat.le_add_right _ _)
  have hS1_S1 : S1 ≤ Stot := by
    have : (rho3 + 1) * J * W + (Nblk + 1) * W ≤ h * ((rho3 + 1) * J + Nblk + 1) * W := by
      have ha : (rho3 + 1) * J * W + (Nblk + 1) * W = ((rho3 + 1) * J + Nblk + 1) * W := by ring
      rw [ha]; exact Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left _ hh)
    dsimp only [S1, Stot]; omega
  have hSc_t : (tmListScanMap eCtx (listBitEnc natEnc) stage1HalfOutEnc
      (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) (tmDyadicS1OneStep M)).timeOf (ctx1, xss) ≤ 2000 * (C0 * Ttot) := by
    have h0 := hSc.1; rw [hxssL, hSc.2.2.1] at h0
    have h1 : 2 * (500 * (C0 * T1)) + 24 * (10 * W) + 10 * (4 * ((Nblk + 1) * W)) + 8 * (C0 * ((rho3 + 1) * J * W)) + 60 ≤
        1500 * (C0 * T1) := by
      have ha : W ≤ C0 * T1 := le_trans (le_trans hW_sq (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos Nblk)) (Nat.le_add_left _ _))))) (Nat.le_mul_of_pos_left _ h1_C0)
      have hb : (Nblk + 1) * W ≤ C0 * T1 := le_trans (le_trans (Nat.mul_le_mul_left _ (le_trans hW_sq
        (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega)) (Nat.le_add_right _ _)))) (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ h1_C0)
      have hc : (rho3 + 1) * J * W ≤ T1 := by
        have hx : J * W ≤ J * (TmW + W) * L_rJ := le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
        have hy : (rho3 + 1) * (J * W) ≤ (rho3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) :=
          Nat.mul_le_mul_left (rho3 + 1) (le_trans hx (Nat.le_add_left _ TmS1))
        have hz : (rho3 + 1) * (J * W) = (rho3 + 1) * J * W := by ring
        dsimp only [T1]; omega
      have hd : C0 * ((rho3 + 1) * J * W) ≤ C0 * T1 := Nat.mul_le_mul_left C0 hc
      omega
    have h2 : h * (1500 * (C0 * T1)) ≤ 1500 * (C0 * Ttot) := by
      calc h * (1500 * (C0 * T1)) = 1500 * (C0 * (h * T1)) := by ring
        _ ≤ 1500 * (C0 * Ttot) := Nat.mul_le_mul_left 1500 (Nat.mul_le_mul_left C0 hS1_T1)
    have h3 := le_trans (Nat.mul_le_mul_left h h1) h2
    have hSE : (listBitEnc stage1HalfOutEnc (xss.map fun xs => stage1HalfFastFn (ctx1.1, (ctx1.2, xs)))).length ≤ 4 * (C0 * Ttot) :=
      le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_T))
    exact le_trans h0 (by omega)
  have hSc_s : (tmListScanMap eCtx (listBitEnc natEnc) stage1HalfOutEnc
      (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) (tmDyadicS1OneStep M)).spaceOf (ctx1, xss) ≤ 1000 * (C0 * Stot) := by
    have h0 := hSc.2.1; rw [hSc.2.2.1] at h0
    have h1 : 200 * (C0 * S1) ≤ 200 * (C0 * Stot) := Nat.mul_le_mul_left 200 (Nat.mul_le_mul_left C0 hS1_S1)
    have hSE : (listBitEnc stage1HalfOutEnc (xss.map fun xs => stage1HalfFastFn (ctx1.1, (ctx1.2, xs)))).length ≤ 4 * (C0 * Stot) :=
      le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_St))
    have h2 : C0 * ((rho3 + 1) * J * W) ≤ C0 * Stot :=
      Nat.mul_le_mul_left C0 (le_trans (Nat.le_mul_of_pos_left _ hh) (by
        have : h * ((rho3 + 1) * J * W) = h * (rho3 + 1) * J * W := by ring
        omega))
    have h3 : (Nblk + 1) * W ≤ Stot := le_trans (Nat.le_mul_of_pos_left _ hh) (by
      have : h * ((Nblk + 1) * W) = h * (Nblk + 1) * W := by ring
      omega)
    exact le_trans h0 (by omega)
  have ⟨hCO_t, hCO_s, hCO_o⟩ := tm_pair_ts mCf mOm q hCf_t hCf_s hOm_t hOm_s hInL hCfL hω
  have ⟨hS1In_t, hS1In_s, hS1In_o⟩ := tm_pair_ts (TM2Spec.pair mCf mOm) mXss q hCO_t hCO_s hXss_t hXss_s hInL hCO_o hXssL
  -- Note: `mS1` time depends on `Stot` only through `hInL` & `hCO_t` (`h * ((rho3+1)*J + Nblk+1) * W` + `SmAll`).
  -- WAIT: `hInL` is `40 * (h * (Nblk+1) * W + W)` which is `≤ 40 * Ttot` (NO `SmAll`!)!
  -- Let's bound `mCfg`, `mXss`, `mCf`, `mOm`, `mH`, `mJ` directly in `T_in := h * (Nblk + 1) * W + W` (which is `≤ 2 * Ttot` AND `≤ 2 * Stot`)!
  have hTin_le_T : h * (Nblk + 1) * W + W ≤ 2 * Ttot := by omega
  have hTin_le_S : h * (Nblk + 1) * W + W ≤ 2 * Stot := by omega
  have hInL' : (dyadicS1HalfInEnc q).length ≤ 40 * (h * (Nblk + 1) * W + W) := by
    dsimp only [dyadicS1HalfInEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have hCfg_t' : mCfg.timeOf q ≤ 200 * (h * (Nblk + 1) * W + W) := le_trans (fst_t hInL') (by omega)
  have hXss_t' : mXss.timeOf q ≤ 200 * (h * (Nblk + 1) * W + W) := le_trans (snd_t hInL') (by omega)
  have ⟨hCf_t0', _⟩ := tm_comp_ts mCfg (TM2Spec.fst _ _) q hCfg_t' hCfg_s
    (le_trans (fst_t hCfgL) (by omega) : _ ≤ 70 * W) (le_trans (fst_s hCfgL) (by omega) : _ ≤ 50 * W) hInL' hCfgL hCfL
  have ⟨hOmH_t0', _⟩ := tm_comp_ts mCfg (TM2Spec.snd _ _) q hCfg_t' hCfg_s
    (le_trans (snd_t hCfgL) (by omega) : _ ≤ 70 * W) (le_trans (snd_s hCfgL) (by omega) : _ ≤ 50 * W) hInL' hCfgL hOmHL
  have hCf_t' : mCf.timeOf q ≤ 1000 * (h * (Nblk + 1) * W + W) := le_trans hCf_t0' (by omega)
  have hOmH_t' : mOmH.timeOf q ≤ 1000 * (h * (Nblk + 1) * W + W) := le_trans hOmH_t0' (by omega)
  have ⟨hOm_t0', _⟩ := tm_comp_ts mOmH (TM2Spec.fst _ _) q hOmH_t' hOmH_s
    (le_trans (fst_t hOmHL) (by omega) : _ ≤ 30 * W) (le_trans (fst_s hOmHL) (by omega) : _ ≤ 20 * W) hInL' hOmHL hω
  have ⟨hH_t0', _⟩ := tm_comp_ts mOmH (TM2Spec.snd _ _) q hOmH_t' hOmH_s
    (le_trans (snd_t hOmHL) (by omega) : _ ≤ 30 * W) (le_trans (snd_s hOmHL) (by omega) : _ ≤ 20 * W) hInL' hOmHL hhL
  have ⟨hCp_t0', _⟩ := tm_comp_ts mCf (TM2Spec.fst _ _) q hCf_t' hCf_s
    (le_trans (fst_t hCfL) (by omega) : _ ≤ 25 * W) (le_trans (fst_s hCfL) (by omega) : _ ≤ 20 * W) hInL' hCfL hCpL
  have hOm_t' : mOm.timeOf q ≤ 4000 * (h * (Nblk + 1) * W + W) := le_trans hOm_t0' (by omega)
  have hH_t' : mH.timeOf q ≤ 4000 * (h * (Nblk + 1) * W + W) := le_trans hH_t0' (by omega)
  have hCp_t' : mCp.timeOf q ≤ 4000 * (h * (Nblk + 1) * W + W) := le_trans hCp_t0' (by omega)
  have ⟨hJ_t0', _⟩ := tm_comp_ts mCp tmCpJ q hCp_t' hCp_s hCpJ_ts.1 hCpJ_ts.2 hInL' hCpL hJL
  have hJ_t' : mJ.timeOf q ≤ 40000 * (C0 * Ttot) := by
    have : C0 * W ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hW_T
    exact le_trans hJ_t0' (by omega)
  have ⟨hCO_t', _, hCO_o'⟩ := tm_pair_ts mCf mOm q hCf_t' hCf_s hOm_t' hOm_s hInL' hCfL hω
  have ⟨hS1In_t', _, hS1In_o'⟩ := tm_pair_ts (TM2Spec.pair mCf mOm) mXss q hCO_t' hCO_s hXss_t' hXss_s hInL' hCO_o' hXssL
  have hS1Enc_T : (listBitEnc stage1HalfOutEnc (listScanMap (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) ctx1 xss)).length ≤ 4 * (C0 * Ttot) := by
    rw [hSc.2.2.1]; exact le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_T))
  have hS1Enc_S : (listBitEnc stage1HalfOutEnc (listScanMap (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) ctx1 xss)).length ≤ 4 * (C0 * Stot) := by
    rw [hSc.2.2.1]; exact le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_St))
  have ⟨hS1_t0, _⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mCf mOm) mXss)
    (tmListScanMap eCtx (listBitEnc natEnc) stage1HalfOutEnc
      (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) (tmDyadicS1OneStep M)) q
    hS1In_t' hS1In_s hSc_t hSc_s hInL' hS1In_o' hS1Enc_T
  have ⟨_, hS1_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mCf mOm) mXss)
    (tmListScanMap eCtx (listBitEnc natEnc) stage1HalfOutEnc
      (fun p => (p.1, stage1HalfFastFn (p.1.1, (p.1.2, p.2)))) (tmDyadicS1OneStep M)) q
    hS1In_t' hS1In_s hSc_t hSc_s hInL' hS1In_o' hS1Enc_S
  have hS1_t : mS1.timeOf q ≤ 2 * 10 ^ 5 * (C0 * Ttot) := le_trans hS1_t0 (by omega)
  have hS1_s : mS1.spaceOf q ≤ 5 * 10 ^ 4 * (C0 * Stot) := le_trans hS1_s0 (by omega)
  -- `mTags`:
  have hTagsEnc_T : (listBitEnc (listBitEnc natEnc) tagsList).length ≤ 110 * Ttot := by
    have : h * (rho3 + 1) * W ≤ h * (rho3 + 1) * J * W :=
      Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hJ1)
    exact le_trans hTagsEnc (Nat.mul_le_mul_left 110 (le_trans this hhJW_T))
  have hTagsEnc_S : (listBitEnc (listBitEnc natEnc) tagsList).length ≤ 110 * Stot := by
    have : h * (rho3 + 1) * W ≤ h * (rho3 + 1) * J * W :=
      Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hJ1)
    exact le_trans hTagsEnc (Nat.mul_le_mul_left 110 (le_trans this hhJW_St))
  have hMapTags_ts : (tmListMap stage1HalfOutEnc (listBitEnc natEnc) Prod.fst
        (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))).timeOf s1 ≤ 10 ^ 5 * (C0 * Ttot) ∧
      (tmListMap stage1HalfOutEnc (listBitEnc natEnc) Prod.fst
        (TM2Spec.fst (listBitEnc natEnc) (listBitEnc (listBitEnc fxComplexEnc)))).spaceOf s1 ≤ 10 ^ 5 * (C0 * Stot) := by
    have ht := tmListMap_timeOf_le stage1HalfOutEnc (listBitEnc natEnc) Prod.fst (TM2Spec.fst _ _) s1
      (7 * (C0 * ((rho3 + 1) * J * W))) fun s hs => by
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        have he := (hs1_el xs hxs).2.2.2.2.2.2
        have hft := fst_t he
        have htl : (listBitEnc natEnc (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1).length ≤ 50 * ((rho3 + 1) * W) := by
          have h1 := listBitEnc_bound_le natEnc (xs := (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1) (W := 24 * W) (hs1_el xs hxs).2.2.2.2.2.1
          calc _ ≤ (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.length * (50 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ ≤ (rho3 + 1) * (50 * W) := Nat.mul_le_mul_right _ (by have := (hs1_el xs hxs).2.2.1; omega)
            _ = 50 * ((rho3 + 1) * W) := by ring
        have h50 : 50 * ((rho3 + 1) * W) ≤ C0 * ((rho3 + 1) * J * W) := by
          have ha : (rho3 + 1) * W ≤ (rho3 + 1) * J * W := by
            calc (rho3 + 1) * W = (rho3 + 1) * 1 * W := by ring
              _ ≤ (rho3 + 1) * J * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hJ1)
          have hb : 50 ≤ C0 := by dsimp only [C0]; omega
          exact Nat.mul_le_mul hb ha
        have hpos : 20 ≤ C0 * ((rho3 + 1) * J * W) := by
          have h1 : 100 ≤ (rho3 + 1) * J * W := by nlinarith only [hR1, hW100]
          nlinarith only [h1_C0, h1]
        omega
    have hs := tmListMap_spaceOf_le stage1HalfOutEnc (listBitEnc natEnc) Prod.fst (TM2Spec.fst _ _) s1
      (7 * (C0 * ((rho3 + 1) * J * W))) fun s hs => by
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        have he := (hs1_el xs hxs).2.2.2.2.2.2
        have hfs := fst_s he
        have htl : (listBitEnc natEnc (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1).length ≤ 50 * ((rho3 + 1) * W) := by
          have h1 := listBitEnc_bound_le natEnc (xs := (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1) (W := 24 * W) (hs1_el xs hxs).2.2.2.2.2.1
          calc _ ≤ (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.length * (50 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ ≤ (rho3 + 1) * (50 * W) := Nat.mul_le_mul_right _ (by have := (hs1_el xs hxs).2.2.1; omega)
            _ = 50 * ((rho3 + 1) * W) := by ring
        have h50 : 50 * ((rho3 + 1) * W) ≤ C0 * ((rho3 + 1) * J * W) := by
          have ha : (rho3 + 1) * W ≤ (rho3 + 1) * J * W := by
            calc (rho3 + 1) * W = (rho3 + 1) * 1 * W := by ring
              _ ≤ (rho3 + 1) * J * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ hJ1)
          have hb : 50 ≤ C0 := by dsimp only [C0]; omega
          exact Nat.mul_le_mul hb ha
        have hpos : 20 ≤ C0 * ((rho3 + 1) * J * W) := by
          have h1 : 100 ≤ (rho3 + 1) * J * W := by nlinarith only [hR1, hW100]
          nlinarith only [h1_C0, h1]
        omega
    rw [hs1L] at ht
    have hmul : 1100 * h * (7 * (C0 * ((rho3 + 1) * J * W)) + 1) ≤ 10000 * (C0 * Ttot) := by
      have hpos : 1 ≤ C0 * ((rho3 + 1) * J * W) := Nat.mul_pos h1_C0 (Nat.mul_pos hR1 (by omega))
      calc _ ≤ 1100 * h * (8 * (C0 * ((rho3 + 1) * J * W))) := Nat.mul_le_mul_left _ (by omega)
        _ = 8800 * (C0 * (h * (rho3 + 1) * J * W)) := by ring
        _ ≤ 10000 * (C0 * Ttot) := le_trans (Nat.mul_le_mul_left 8800 (Nat.mul_le_mul_left C0 hhJW_T)) (by omega)
    have hS1_T' : (listBitEnc stage1HalfOutEnc s1).length ≤ 4 * (C0 * Ttot) :=
      le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_T))
    have hS1_S' : (listBitEnc stage1HalfOutEnc s1).length ≤ 4 * (C0 * Stot) :=
      le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_St))
    have hTL_T : (listBitEnc (listBitEnc natEnc) (s1.map Prod.fst)).length ≤ 110 * Ttot := hTagsEnc_T
    have hTL_S : (listBitEnc (listBitEnc natEnc) (s1.map Prod.fst)).length ≤ 110 * Stot := hTagsEnc_S
    have hM_S : 7 * (C0 * ((rho3 + 1) * J * W)) ≤ 7 * (C0 * Stot) := by
      have : (rho3 + 1) * J * W ≤ h * (rho3 + 1) * J * W := by
        have := Nat.le_mul_of_pos_left ((rho3 + 1) * J * W) hh
        have hrew : h * ((rho3 + 1) * J * W) = h * (rho3 + 1) * J * W := by ring
        omega
      exact Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left C0 (le_trans this hhJW_St))
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have ⟨hTags_t0, _⟩ := tm_comp_ts mS1 (tmListMap stage1HalfOutEnc (listBitEnc natEnc) Prod.fst (TM2Spec.fst _ _)) q
    hS1_t hS1_s (by rw [hSc.2.2.1]; exact hMapTags_ts.1 : _ ≤ 10 ^ 5 * (C0 * Ttot))
    (by rw [hSc.2.2.1]; exact hMapTags_ts.2 : _ ≤ 10 ^ 5 * (C0 * Stot))
    hInL' hS1Enc_T (by rw [hSc.2.2.1]; exact hTagsEnc_T : _ ≤ 110 * Ttot)
  have ⟨_, hTags_s0⟩ := tm_comp_ts mS1 (tmListMap stage1HalfOutEnc (listBitEnc natEnc) Prod.fst (TM2Spec.fst _ _)) q
    hS1_t hS1_s (by rw [hSc.2.2.1]; exact hMapTags_ts.1 : _ ≤ 10 ^ 5 * (C0 * Ttot))
    (by rw [hSc.2.2.1]; exact hMapTags_ts.2 : _ ≤ 10 ^ 5 * (C0 * Stot))
    hInL' hS1Enc_S (by rw [hSc.2.2.1]; exact hTagsEnc_S : _ ≤ 110 * Stot)
  have hTags_t : mTags.timeOf q ≤ 10 ^ 6 * (C0 * Ttot) := le_trans hTags_t0 (by omega)
  have hTags_s : mTags.spaceOf q ≤ 5 * 10 ^ 5 * (C0 * Stot) := le_trans hTags_s0 (by omega)
  -- `mZip`:
  have hMapZip_ts : (tmListMap stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne).timeOf s1 ≤ 10 ^ 6 * (C0 * Ttot) ∧
      (tmListMap stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne).spaceOf s1 ≤ 10 ^ 5 * (C0 * Stot) := by
    have hZ_el : ∀ s ∈ s1,
        tmDyadicS1ZipOne.timeOf s ≤ 25 * (C0 * ((rho3 + 1) * J * W)) ∧
        tmDyadicS1ZipOne.spaceOf s ≤ 25 * (C0 * ((rho3 + 1) * J * W)) ∧
        (listBitEnc nodePairsEnc (dyadicS1ZipOneFn s)).length ≤ 800 * ((rho3 + 1) * J * W) := fun s hs => by
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      have he := hs1_el xs hxs
      have hzb := hCzip (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))) J rho3 (24 * W) hJ1 (by omega)
        he.2.2.1 he.2.2.2.1 he.2.2.2.2.2.1 (fun sl hsl => ⟨(he.2.2.2.2.1 sl hsl).1, fun z hz => by have := (he.2.2.2.2.1 sl hsl).2 z hz; omega⟩)
      have h1 : Czip * (J * (rho3 + 1) * (24 * W)) ≤ 25 * (C0 * ((rho3 + 1) * J * W)) := by
        calc _ = 24 * (Czip * ((rho3 + 1) * J * W)) := by ring
          _ ≤ 25 * (C0 * ((rho3 + 1) * J * W)) := by
              have := Nat.mul_le_mul_right ((rho3 + 1) * J * W) hCzip_le; omega
      have h2 : 30 * (J * (rho3 + 1) * (24 * W)) = 720 * ((rho3 + 1) * J * W) := by ring
      exact ⟨le_trans hzb.1 h1, le_trans hzb.2.1 h1, le_trans hzb.2.2 (by omega)⟩
    have ht := tmListMap_timeOf_le stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne s1
      (40 * (C0 * ((rho3 + 1) * J * W))) fun s hs => by
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        have h1 := hZ_el _ hs; have h2 := (hs1_el xs hxs).2.2.2.2.2.2
        have h800 : 800 * ((rho3 + 1) * J * W) ≤ 8 * (C0 * ((rho3 + 1) * J * W)) := by
          have h100 : 100 ≤ C0 := by dsimp only [C0]; omega
          calc 800 * ((rho3 + 1) * J * W) = 8 * (100 * ((rho3 + 1) * J * W)) := by ring
            _ ≤ 8 * (C0 * ((rho3 + 1) * J * W)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ h100)
        omega
    have hs := tmListMap_spaceOf_le stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne s1
      (40 * (C0 * ((rho3 + 1) * J * W))) fun s hs => by
        rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
        have h1 := hZ_el _ hs; have h2 := (hs1_el xs hxs).2.2.2.2.2.2
        have h800 : 800 * ((rho3 + 1) * J * W) ≤ 8 * (C0 * ((rho3 + 1) * J * W)) := by
          have h100 : 100 ≤ C0 := by dsimp only [C0]; omega
          calc 800 * ((rho3 + 1) * J * W) = 8 * (100 * ((rho3 + 1) * J * W)) := by ring
            _ ≤ 8 * (C0 * ((rho3 + 1) * J * W)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ h100)
        omega
    rw [hs1L] at ht
    have hmul : 1100 * h * (40 * (C0 * ((rho3 + 1) * J * W)) + 1) ≤ 10 ^ 5 * (C0 * Ttot) := by
      have hpos : 1 ≤ C0 * ((rho3 + 1) * J * W) := Nat.mul_pos h1_C0 (Nat.mul_pos hR1 (by omega))
      calc _ ≤ 1100 * h * (41 * (C0 * ((rho3 + 1) * J * W))) := Nat.mul_le_mul_left _ (by omega)
        _ = 45100 * (C0 * (h * (rho3 + 1) * J * W)) := by ring
        _ ≤ 10 ^ 5 * (C0 * Ttot) := le_trans (Nat.mul_le_mul_left 45100 (Nat.mul_le_mul_left C0 hhJW_T)) (by omega)
    have hS1_T' : (listBitEnc stage1HalfOutEnc s1).length ≤ 4 * (C0 * Ttot) :=
      le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_T))
    have hS1_S' : (listBitEnc stage1HalfOutEnc s1).length ≤ 4 * (C0 * Stot) :=
      le_trans hS1Enc (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C0 hhJW_St))
    have hz_T : (listBitEnc (listBitEnc nodePairsEnc) (s1.map dyadicS1ZipOneFn)).length ≤ 600 * Ttot :=
      le_trans hzEnc (Nat.mul_le_mul_left 600 hhJW_T)
    have hz_S : (listBitEnc (listBitEnc nodePairsEnc) (s1.map dyadicS1ZipOneFn)).length ≤ 600 * Stot :=
      le_trans hzEnc (Nat.mul_le_mul_left 600 hhJW_St)
    have hM_S : 40 * (C0 * ((rho3 + 1) * J * W)) ≤ 40 * (C0 * Stot) := by
      have : (rho3 + 1) * J * W ≤ h * (rho3 + 1) * J * W := by
        have := Nat.le_mul_of_pos_left ((rho3 + 1) * J * W) hh
        have hrew : h * ((rho3 + 1) * J * W) = h * (rho3 + 1) * J * W := by ring
        omega
      exact Nat.mul_le_mul_left 40 (Nat.mul_le_mul_left C0 (le_trans this hhJW_St))
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have ⟨hZip_t0, _⟩ := tm_comp_ts mS1 (tmListMap stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne) q
    hS1_t hS1_s (by rw [hSc.2.2.1]; exact hMapZip_ts.1 : _ ≤ 10 ^ 6 * (C0 * Ttot))
    (by rw [hSc.2.2.1]; exact hMapZip_ts.2 : _ ≤ 10 ^ 5 * (C0 * Stot))
    hInL' hS1Enc_T (by rw [hSc.2.2.1]; exact le_trans hzEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hZip_s0⟩ := tm_comp_ts mS1 (tmListMap stage1HalfOutEnc (listBitEnc nodePairsEnc) dyadicS1ZipOneFn tmDyadicS1ZipOne) q
    hS1_t hS1_s (by rw [hSc.2.2.1]; exact hMapZip_ts.1 : _ ≤ 10 ^ 6 * (C0 * Ttot))
    (by rw [hSc.2.2.1]; exact hMapZip_ts.2 : _ ≤ 10 ^ 5 * (C0 * Stot))
    hInL' hS1Enc_S (by rw [hSc.2.2.1]; exact le_trans hzEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have hZip_t : mZip.timeOf q ≤ 4 * 10 ^ 6 * (C0 * Ttot) := le_trans hZip_t0 (by omega)
  have hZip_s : mZip.spaceOf q ≤ 5 * 10 ^ 5 * (C0 * Stot) := le_trans hZip_s0 (by omega)
  -- `mFlat`:
  have hFl_ts : (tmListFlatten nodePairsEnc).timeOf z ≤ 610 * (C0 * Ttot) ∧
      (tmListFlatten nodePairsEnc).spaceOf z ≤ 610 * (C0 * Stot) := by
    have h0 := hCfl z trivial
    have h1 : Cfl * ((listBitEnc (listBitEnc nodePairsEnc) z).length + 1) ≤ 610 * (C0 * (h * (rho3 + 1) * J * W)) := by
      have : 1 ≤ h * (rho3 + 1) * J * W := by have := Nat.mul_pos hh hR1; nlinarith only [this, hW100]
      calc _ ≤ C0 * (610 * (h * (rho3 + 1) * J * W)) := Nat.mul_le_mul hCfl_le (by omega)
        _ = 610 * (C0 * (h * (rho3 + 1) * J * W)) := by ring
    exact ⟨le_trans h0.1 (le_trans h1 (Nat.mul_le_mul_left 610 (Nat.mul_le_mul_left C0 hhJW_T))),
      le_trans h0.2.1 (le_trans h1 (Nat.mul_le_mul_left 610 (Nat.mul_le_mul_left C0 hhJW_St)))⟩
  have ⟨hFl_t0, _⟩ := tm_comp_ts mZip (tmListFlatten nodePairsEnc) q hZip_t hZip_s
    (by rw [hSc.2.2.1]; exact hFl_ts.1 : _ ≤ 610 * (C0 * Ttot))
    (by rw [hSc.2.2.1]; exact hFl_ts.2 : _ ≤ 610 * (C0 * Stot))
    hInL' (by rw [hSc.2.2.1]; exact le_trans hzEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
    (by rw [hSc.2.2.1]; exact le_trans hFlatEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hFl_s0⟩ := tm_comp_ts mZip (tmListFlatten nodePairsEnc) q hZip_t hZip_s
    (by rw [hSc.2.2.1]; exact hFl_ts.1 : _ ≤ 610 * (C0 * Ttot))
    (by rw [hSc.2.2.1]; exact hFl_ts.2 : _ ≤ 610 * (C0 * Stot))
    hInL' (by rw [hSc.2.2.1]; exact le_trans hzEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
    (by rw [hSc.2.2.1]; exact le_trans hFlatEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have hFl_t : mFlat.timeOf q ≤ 10 ^ 7 * (C0 * Ttot) := le_trans hFl_t0 (by omega)
  have hFl_s : mFlat.spaceOf q ≤ 10 ^ 6 * (C0 * Stot) := le_trans hFl_s0 (by omega)
  -- `mTr` & `mByNode`:
  have hL_hJ_pos : 3 ≤ L_hJ := by dsimp only [L_hJ]; omega
  have hTmW_T : TmW ≤ Ttot := by
    have : TmW ≤ (J + 1) * L_hJ * TmW := Nat.le_mul_of_pos_left TmW (Nat.mul_pos (Nat.succ_pos J) (by omega))
    dsimp only [Ttot]; omega
  have hhJWL_T : h * (rho3 + 1) * J * W * L_hJ ≤ Ttot := by
    have ha : J * W * L_hJ ≤ J * (TmW + W) * (L_rJ + L_hJ) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (by omega)
    have hb : (rho3 + 1) * (J * W * L_hJ) ≤ (rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) :=
      Nat.mul_le_mul_left (rho3 + 1) (le_trans ha (Nat.le_add_left _ TmS1))
    have hc : h * ((rho3 + 1) * (J * W * L_hJ)) ≤
        h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) :=
      Nat.mul_le_mul_left h (le_trans hb (Nat.le_add_right _ _))
    have hd : h * ((rho3 + 1) * (J * W * L_hJ)) = h * (rho3 + 1) * J * W * L_hJ := by ring
    dsimp only [Ttot]; omega
  have hTr_ts : (tmFloydTransposeTyped nodePairsEnc [] M).timeOf ((h, J), flat) ≤ 1000 * (C0 * Ttot) ∧
      (tmFloydTransposeTyped nodePairsEnc [] M).spaceOf ((h, J), flat) ≤ 1000 * (C0 * Stot) := by
    have h0 := hCtr ((h, J), flat) ⟨hh, hJ1, hflatLen⟩; dsimp only at h0
    have hlog : min (Nat.log 2 h) (Nat.log 2 J) + 2 ≤ L_hJ := by
      have : min (Nat.log 2 h) (Nat.log 2 J) ≤ Nat.log 2 h := min_le_left _ _
      have : Nat.log 2 h ≤ Nat.log 2 (h + 1) := Nat.log_mono_right (b := 2) (Nat.le_succ h)
      dsimp only [L_hJ]; omega
    have hmle : mulTimeBound M ((natEnc h).length + (natEnc J).length) ≤ TmW := mulTimeBound_mono M (by omega)
    have hhJ_le : h * J ≤ h * (rho3 + 1) * J * W := by
      have : h * J ≤ h * ((rho3 + 1) * J * W) := by
        calc h * J = h * (1 * J * 1) := by ring
          _ ≤ h * ((rho3 + 1) * J * W) := Nat.mul_le_mul_left h (Nat.mul_le_mul (Nat.mul_le_mul_right J (Nat.succ_pos _)) (by omega))
      have hrew : h * ((rho3 + 1) * J * W) = h * (rho3 + 1) * J * W := by ring
      omega
    have hW_le : W ≤ h * (rho3 + 1) * J * W := by
      have : 1 ≤ h * (rho3 + 1) * J := Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1) * J) * W := Nat.mul_le_mul_right W this
    have hT1 : ((listBitEnc nodePairsEnc flat).length + h * J + (natEnc h).length + (natEnc J).length + 1) *
        (min (Nat.log 2 h) (Nat.log 2 J) + 2) + mulTimeBound M ((natEnc h).length + (natEnc J).length) ≤ 1000 * Ttot := by
      have ha : (listBitEnc nodePairsEnc flat).length + h * J + (natEnc h).length + (natEnc J).length + 1 ≤ 700 * (h * (rho3 + 1) * J * W) := by omega
      have hb := Nat.mul_le_mul ha hlog
      have hc : 700 * (h * (rho3 + 1) * J * W) * L_hJ = 700 * (h * (rho3 + 1) * J * W * L_hJ) := by ring
      rw [hc] at hb; omega
    have hS1 : (listBitEnc nodePairsEnc flat).length + h * J + (natEnc h).length + (natEnc J).length + 1 +
        mulTimeBound M ((natEnc h).length + (natEnc J).length) * maxPushCount M.tm ≤ 1000 * Stot := by
      have hMW : mulTimeBound M ((natEnc h).length + (natEnc J).length) * maxPushCount M.tm ≤ SmAll := by
        have := Nat.mul_le_mul_right (maxPushCount M.tm) hmle
        dsimp only [SmAll]; rw [Nat.add_mul]; omega
      dsimp only [Stot] at hhJW_St ⊢; omega
    have h1 : Ctr * (1000 * Ttot) ≤ 1000 * (C0 * Ttot) := by
      calc Ctr * (1000 * Ttot) = 1000 * (Ctr * Ttot) := by ring
        _ ≤ 1000 * (C0 * Ttot) := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_right Ttot hCtr_le)
    have h2 : Ctr * (1000 * Stot) ≤ 1000 * (C0 * Stot) := by
      calc Ctr * (1000 * Stot) = 1000 * (Ctr * Stot) := by ring
        _ ≤ 1000 * (C0 * Stot) := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_right Stot hCtr_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Ctr hT1) h1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Ctr hS1) h2)⟩
  have hCh_ts : (tmListChunkFast nodePairsEnc M).timeOf ((J, h), tr) ≤ 5000 * (C0 * Ttot) ∧
      (tmListChunkFast nodePairsEnc M).spaceOf ((J, h), tr) ≤ 1000 * (C0 * Stot) := by
    have h0 := hCch ((J, h), tr) htrLen; dsimp only at h0
    have hJsz : (natEnc J).length + 1 ≤ L_hJ := by
      rw [natEnc_length]; dsimp only [J, cpJ, L_hJ]
      rw [Nat.size_pow]
      have : cpS cp ≤ Nat.log 2 (2 ^ cpS cp + 1) := by
        have := Nat.log_mono_right (b := 2) (show 2 ^ cpS cp ≤ 2 ^ cpS cp + 1 by omega)
        rw [Nat.log_pow (by decide)] at this; exact this
      omega
    have hmle : mulTimeBound M ((natEnc J).length + (natEnc h).length) ≤ TmW := mulTimeBound_mono M (by omega)
    have hJ1W : (J + 1) * ((natEnc J).length + (natEnc h).length + 1) ≤ 6 * (h * (rho3 + 1) * J * W) := by
      have ha : J + 1 ≤ 2 * J := by omega
      have hb : (natEnc J).length + (natEnc h).length + 1 ≤ 3 * W := by omega
      calc _ ≤ (2 * J) * (3 * W) := Nat.mul_le_mul ha hb
        _ = 6 * (J * W) := by ring
        _ ≤ 6 * (h * (rho3 + 1) * J * W) := Nat.mul_le_mul_left 6 (by
            have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh (Nat.succ_pos _)
            calc J * W = 1 * (J * W) := (one_mul _).symm
              _ ≤ (h * (rho3 + 1)) * (J * W) := Nat.mul_le_mul_right _ this
              _ = h * (rho3 + 1) * J * W := by ring)
    have hT1 : ((natEnc J).length + 1) * ((listBitEnc nodePairsEnc tr).length + (J + 1) *
        ((natEnc J).length + (natEnc h).length + 1 + mulTimeBound M ((natEnc J).length + (natEnc h).length))) ≤ 5000 * Ttot := by
      have ha : (listBitEnc nodePairsEnc tr).length + (J + 1) * ((natEnc J).length + (natEnc h).length + 1 +
          mulTimeBound M ((natEnc J).length + (natEnc h).length)) ≤ 610 * (h * (rho3 + 1) * J * W) + (J + 1) * TmW := by
        rw [Nat.mul_add]; have := Nat.mul_le_mul_left (J + 1) hmle; omega
      have hb := Nat.mul_le_mul hJsz ha
      have hc : L_hJ * (610 * (h * (rho3 + 1) * J * W) + (J + 1) * TmW) =
          610 * (h * (rho3 + 1) * J * W * L_hJ) + (J + 1) * L_hJ * TmW := by ring
      rw [hc] at hb; dsimp only [Ttot] at hhJWL_T ⊢; omega
    have hS1 : (listBitEnc nodePairsEnc tr).length + (J + 1) * ((natEnc J).length + (natEnc h).length + 1) +
        mulTimeBound M ((natEnc J).length + (natEnc h).length) * maxPushCount M.tm ≤ 1000 * Stot := by
      have hMW : mulTimeBound M ((natEnc J).length + (natEnc h).length) * maxPushCount M.tm ≤ SmAll := by
        have := Nat.mul_le_mul_right (maxPushCount M.tm) hmle
        dsimp only [SmAll]; rw [Nat.add_mul]; omega
      dsimp only [Stot] at hhJW_St ⊢; omega
    have h1 : Cch * (5000 * Ttot) ≤ 5000 * (C0 * Ttot) := by
      calc Cch * (5000 * Ttot) = 5000 * (Cch * Ttot) := by ring
        _ ≤ 5000 * (C0 * Ttot) := Nat.mul_le_mul_left 5000 (Nat.mul_le_mul_right Ttot hCch_le)
    have h2 : Cch * (1000 * Stot) ≤ 1000 * (C0 * Stot) := by
      calc Cch * (1000 * Stot) = 1000 * (Cch * Stot) := by ring
        _ ≤ 1000 * (C0 * Stot) := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul_right Stot hCch_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cch hT1) h1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cch hS1) h2)⟩
  have ⟨hHJ_t, _, hHJ_o⟩ := tm_pair_ts mH mJ q hH_t' hH_s hJ_t' hJ_s hInL' hhL hJL
  have ⟨_, hHJ_s, _⟩ := tm_pair_ts mH mJ q hH_t' hH_s hJ_t' hJ_s hInL' hhL hJL
  have ⟨hTrP_t, _, hTrP_oT⟩ := tm_pair_ts (TM2Spec.pair mH mJ) mFlat q hHJ_t hHJ_s hFl_t hFl_s hInL' hHJ_o
    (by dsimp only; rw [hSc.2.2.1]; exact le_trans hFlatEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hTrP_s, hTrP_oS⟩ := tm_pair_ts (TM2Spec.pair mH mJ) mFlat q hHJ_t hHJ_s hFl_t hFl_s hInL' hHJ_o
    (by dsimp only; rw [hSc.2.2.1]; exact le_trans hFlatEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have ⟨hTr_t0, _⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mH mJ) mFlat) (tmFloydTransposeTyped nodePairsEnc [] M) q
    hTrP_t hTrP_s (by dsimp only; rw [hSc.2.2.1]; exact hTr_ts.1 : _ ≤ 1000 * (C0 * Ttot))
    (by dsimp only; rw [hSc.2.2.1]; exact hTr_ts.2 : _ ≤ 1000 * (C0 * Stot))
    hInL' hTrP_oT (by dsimp only; rw [hSc.2.2.1]; exact le_trans hTrEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hTr_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mH mJ) mFlat) (tmFloydTransposeTyped nodePairsEnc [] M) q
    hTrP_t hTrP_s (by dsimp only; rw [hSc.2.2.1]; exact hTr_ts.1 : _ ≤ 1000 * (C0 * Ttot))
    (by dsimp only; rw [hSc.2.2.1]; exact hTr_ts.2 : _ ≤ 1000 * (C0 * Stot))
    hInL' hTrP_oS (by dsimp only; rw [hSc.2.2.1]; exact le_trans hTrEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have hTr_t : mTr.timeOf q ≤ 10 ^ 8 * (C0 * Ttot) := le_trans hTr_t0 (by omega)
  have hTr_s : mTr.spaceOf q ≤ 10 ^ 7 * (C0 * Stot) := le_trans hTr_s0 (by omega)
  have ⟨hJH_t, _, hJH_o⟩ := tm_pair_ts mJ mH q hJ_t' hJ_s hH_t' hH_s hInL' hJL hhL
  have ⟨_, hJH_s, _⟩ := tm_pair_ts mJ mH q hJ_t' hJ_s hH_t' hH_s hInL' hJL hhL
  have ⟨hChP_t, _, hChP_oT⟩ := tm_pair_ts (TM2Spec.pair mJ mH) mTr q hJH_t hJH_s hTr_t hTr_s hInL' hJH_o
    (by dsimp only; rw [hSc.2.2.1]; exact le_trans hTrEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hChP_s, hChP_oS⟩ := tm_pair_ts (TM2Spec.pair mJ mH) mTr q hJH_t hJH_s hTr_t hTr_s hInL' hJH_o
    (by dsimp only; rw [hSc.2.2.1]; exact le_trans hTrEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have ⟨hBN_t0, _⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mJ mH) mTr) (tmListChunkFast nodePairsEnc M) q
    hChP_t hChP_s (by dsimp only; rw [hSc.2.2.1]; exact hCh_ts.1 : _ ≤ 5000 * (C0 * Ttot))
    (by dsimp only; rw [hSc.2.2.1]; exact hCh_ts.2 : _ ≤ 1000 * (C0 * Stot))
    hInL' hChP_oT (by dsimp only; rw [hSc.2.2.1]; exact le_trans hBNEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hBN_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mJ mH) mTr) (tmListChunkFast nodePairsEnc M) q
    hChP_t hChP_s (by dsimp only; rw [hSc.2.2.1]; exact hCh_ts.1 : _ ≤ 5000 * (C0 * Ttot))
    (by dsimp only; rw [hSc.2.2.1]; exact hCh_ts.2 : _ ≤ 1000 * (C0 * Stot))
    hInL' hChP_oS (by dsimp only; rw [hSc.2.2.1]; exact le_trans hBNEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have hBN_t : mByNode.timeOf q ≤ 10 ^ 9 * (C0 * Ttot) := le_trans hBN_t0 (by omega)
  have hBN_s : mByNode.spaceOf q ≤ 5 * 10 ^ 7 * (C0 * Stot) := le_trans hBN_s0 (by omega)
  have ⟨hAll_t, _, _⟩ := tm_pair_ts mTags mByNode q hTags_t hTags_s hBN_t hBN_s hInL'
    (by rw [hSc.2.2.1]; exact hTagsEnc_T : _ ≤ 110 * Ttot)
    (by dsimp only; rw [hSc.2.2.1]; exact le_trans hBNEnc (Nat.mul_le_mul_left 600 hhJW_T) : _ ≤ 600 * Ttot)
  have ⟨_, hAll_s, _⟩ := tm_pair_ts mTags mByNode q hTags_t hTags_s hBN_t hBN_s hInL'
    (by rw [hSc.2.2.1]; exact hTagsEnc_S : _ ≤ 110 * Stot)
    (by dsimp only; rw [hSc.2.2.1]; exact le_trans hBNEnc (Nat.mul_le_mul_left 600 hhJW_St) : _ ≤ 600 * Stot)
  have hEqT : (tmDyadicS1HalfBuild M).timeOf q = (TM2Spec.pair mTags mByNode).timeOf q := by
    unfold tmDyadicS1HalfBuild; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmDyadicS1HalfBuild M).spaceOf q = (TM2Spec.pair mTags mByNode).spaceOf q := by
    unfold tmDyadicS1HalfBuild; exact tmSpecCongr_spaceOf _ _ q
  have hE1 : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
  exact ⟨by change (tmDyadicS1HalfBuild M).timeOf q ≤ 10 ^ 10 * C0 * Ttot; rw [hEqT]; omega,
    by change (tmDyadicS1HalfBuild M).spaceOf q ≤ 10 ^ 10 * C0 * Stot; rw [hEqS]; omega,
    htagsLen, htags_ok, hBN_len, hBN_ok, hOutEnc⟩

set_option maxHeartbeats 600000 in
lemma tmDyadicCollectAlphas_bounds :
    ∃ C : ℕ, ∀ (Q : ℕ) (tagsList : List (List ℕ)) (Ntags W : ℕ),
      1 ≤ Q → 1 ≤ W → (natEnc Q).length ≤ W →
      tagsList.length ≤ Ntags → tagsList.flatten.length ≤ Ntags →
      (∀ tl ∈ tagsList, ∀ tag ∈ tl, (natEnc tag).length ≤ W) →
      let q : ℕ × List (List ℕ) := (Q, tagsList)
      tmDyadicCollectAlphas.timeOf q ≤
        C * ((Ntags + 1) * (W ^ 2 + W * (Nat.log 2 (Ntags + 1) + 2))) ∧
      tmDyadicCollectAlphas.spaceOf q ≤ C * ((Ntags + 1) * W) ∧
      (listBitEnc natEnc (dyadicCollectAlphasFn q)).length ≤ 4 * ((Ntags + 1) * W) := by
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  obtain ⟨Csd, hCsd⟩ := tmSortDedupNat_bounds
  set C0 := Cfl + Csd + 20
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hCsd_le : Csd ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 12 * C0, fun Q tagsList Ntags W hQ hW hQL hTL hFL htagW => ?_⟩
  set q : ℕ × List (List ℕ) := (Q, tagsList)
  set flat := tagsList.flatten
  set divs := flat.map (· / Q)
  set L_N := Nat.log 2 (Ntags + 1) + 2
  set Ttot := (Ntags + 1) * (W ^ 2 + W * L_N)
  set Stot := (Ntags + 1) * W
  have hW_sq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W hW
  have hS_T : Stot ≤ Ttot := Nat.mul_le_mul_left _ (le_trans hW_sq (Nat.le_add_right _ _))
  have hW_St : W ≤ Stot := Nat.le_mul_of_pos_left W (Nat.succ_pos Ntags)
  have hT_C : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left Ttot h1_C0
  have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  have hFlatW : ∀ tag ∈ flat, (natEnc tag).length ≤ W := fun tag ht => by
    rcases List.mem_flatten.mp ht with ⟨tl, htl, ht'⟩; exact htagW tl htl tag ht'
  have hTLL : (listBitEnc (listBitEnc natEnc) tagsList).length ≤ 12 * Stot := by
    have hgen : ∀ ls : List (List ℕ), (∀ tl ∈ ls, ∀ x ∈ tl, (natEnc x).length ≤ W) →
        (listBitEnc (listBitEnc natEnc) ls).length ≤ 8 * ls.flatten.length * W + 2 * ls.length := by
      intro ls; induction ls with
      | nil => intro _; simp [listBitEnc]
      | cons hd tl ih =>
        intro hall
        have hhd : (listBitEnc natEnc hd).length ≤ hd.length * (4 * W) :=
          le_trans (listBitEnc_bound_le natEnc (xs := hd) (W := W) (hall hd List.mem_cons_self))
            (Nat.mul_le_mul_left _ (by omega))
        have htl := ih (fun u hu => hall u (List.mem_cons_of_mem hd hu))
        simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil, List.flatten_cons]
        have : 2 * (hd.length * (4 * W)) = 8 * hd.length * W := by ring
        have : 8 * (hd.length + tl.flatten.length) * W = 8 * hd.length * W + 8 * tl.flatten.length * W := by ring
        omega
    have h0 := hgen tagsList htagW
    have h1 : 8 * tagsList.flatten.length * W ≤ 8 * (Ntags * W) := by
      calc 8 * tagsList.flatten.length * W = 8 * (tagsList.flatten.length * W) := by ring
        _ ≤ 8 * (Ntags * W) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right W hFL)
    have h2 : Ntags * W ≤ Stot := Nat.mul_le_mul_right W (Nat.le_succ Ntags)
    have h3 : 2 * tagsList.length ≤ 2 * Stot := by
      have : tagsList.length ≤ Ntags * W := le_trans hTL (Nat.le_mul_of_pos_right Ntags hW)
      omega
    omega
  have hFlatL : (listBitEnc natEnc flat).length ≤ 4 * Stot := by
    have h0 := listBitEnc_bound_le natEnc (xs := flat) (W := W) hFlatW
    calc _ ≤ flat.length * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (Ntags + 1) * (4 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * Stot := by dsimp only [Stot]; ring
  have hDivW : ∀ x ∈ divs, (natEnc x).length ≤ W := fun x hx => by
    rcases List.mem_map.mp hx with ⟨tag, htag, rfl⟩
    exact le_trans (natEnc_length_div_le tag Q) (hFlatW tag htag)
  have hDivsL : (listBitEnc natEnc divs).length ≤ 4 * Stot := by
    have h0 := listBitEnc_bound_le natEnc (xs := divs) (W := W) hDivW
    rw [show divs.length = flat.length by simp [divs]] at h0
    calc _ ≤ flat.length * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (Ntags + 1) * (4 * W) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * Stot := by dsimp only [Stot]; ring
  have hOutL : (listBitEnc natEnc (dyadicCollectAlphasFn q)).length ≤ 4 * Stot := by
    have hsd := hCsd divs W hW hDivW
    have hlen : (sortDedupNat divs).length ≤ divs.length := sortDedupNat_length_le divs
    have hmem : ∀ x ∈ sortDedupNat divs, (natEnc x).length ≤ W := fun x hx =>
      hDivW x ((sortDedupNat_mem divs x).mp hx)
    have h0 := listBitEnc_bound_le natEnc (xs := sortDedupNat divs) (W := W) hmem
    have hlen' : (sortDedupNat divs).length ≤ Ntags + 1 := by
      have : divs.length = flat.length := by simp [divs]
      omega
    calc _ ≤ (sortDedupNat divs).length * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (Ntags + 1) * (4 * W) := Nat.mul_le_mul_right _ hlen'
      _ = 4 * Stot := by dsimp only [Stot]; ring
  have hInL : (pairBitEnc natEnc (listBitEnc (listBitEnc natEnc)) q).length ≤ 20 * Stot := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only; omega
  -- `tmDivQStep` scan over `flat`:
  have hSc := tmListScanMap_const_bounds (g := fun Q' tag => tag / Q') tmDivQStep Q flat
    W W (2 * 10 ^ 10 * W ^ 2) (10 ^ 6 * W) W hQL
    (fun tag htag => by
      have htgW := hFlatW tag htag
      have hdivW := le_trans (natEnc_length_div_le tag Q) htgW
      have hPL : (nat2Enc (Q, tag)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have hPL' : (nat2Enc (tag, Q)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
      have hFt : (TM2Spec.fst natEnc natEnc).timeOf (Q, tag) ≤ 30 * W := le_trans (fst_t hPL) (by omega)
      have hFs : (TM2Spec.fst natEnc natEnc).spaceOf (Q, tag) ≤ 25 * W := le_trans (fst_s hPL) (by omega)
      have hSt : (TM2Spec.snd natEnc natEnc).timeOf (Q, tag) ≤ 30 * W := le_trans (snd_t hPL) (by omega)
      have hSs : (TM2Spec.snd natEnc natEnc).spaceOf (Q, tag) ≤ 25 * W := le_trans (snd_s hPL) (by omega)
      have ⟨hSw_t, hSw_s, hSw_o⟩ := tm_pair_ts (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) (Q, tag) hSt hSs hFt hFs hPL htgW hQL
      have hDt : tmNatDiv.timeOf (tag, Q) ≤ 3 * 10 ^ 9 * W ^ 2 := by
        have h0 := tmNatDiv_timeOf_le (tag, Q); dsimp only at h0
        have hsq : ((natEnc tag).length + (natEnc Q).length + 1) ^ 2 ≤ 9 * W ^ 2 := by
          have : (natEnc tag).length + (natEnc Q).length + 1 ≤ 3 * W := by omega
          have := Nat.pow_le_pow_left this 2
          have hrew : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
          omega
        nlinarith only [h0, hsq, hW_sq, hW]
      have hDs : tmNatDiv.spaceOf (tag, Q) ≤ 2 * 10 ^ 5 * W := by
        have h0 := tmNatDiv_spaceOf_le (tag, Q); dsimp only at h0; omega
      have ⟨hDv_t, hDv_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatDiv
        (Q, tag) hSw_t hSw_s hDt hDs hPL hSw_o hdivW
      have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts (TM2Spec.fst natEnc natEnc)
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatDiv)
        (Q, tag) hFt hFs hDv_t hDv_s hPL hQL hdivW
      have hEqT : tmDivQStep.timeOf (Q, tag) =
          (TM2Spec.pair (TM2Spec.fst natEnc natEnc)
            (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatDiv)).timeOf (Q, tag) := by
        unfold tmDivQStep; rfl
      have hEqS : tmDivQStep.spaceOf (Q, tag) =
          (TM2Spec.pair (TM2Spec.fst natEnc natEnc)
            (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)) tmNatDiv)).spaceOf (Q, tag) := by
        unfold tmDivQStep; rfl
      rw [hEqT, hEqS]; exact ⟨htgW, le_trans hAll_t (by omega), le_trans hAll_s (by omega), hdivW⟩)
  dsimp only at hSc
  have hSc_t : (tmListScanMap natEnc natEnc natEnc (fun p : ℕ × ℕ => (p.1, p.2 / p.1)) tmDivQStep).timeOf (Q, flat) ≤ 10 ^ 11 * Ttot := by
    have h0 := hSc.1; rw [hSc.2.2.1] at h0
    have h1 : flat.length * (2 * (2 * 10 ^ 10 * W ^ 2) + 24 * W + 10 * W + 8 * W + 60) ≤ 5 * 10 ^ 10 * Ttot := by
      have ha : 2 * (2 * 10 ^ 10 * W ^ 2) + 24 * W + 10 * W + 8 * W + 60 ≤ 5 * 10 ^ 10 * W ^ 2 := by omega
      calc _ ≤ (Ntags + 1) * (5 * 10 ^ 10 * W ^ 2) := Nat.mul_le_mul (by omega) ha
        _ = 5 * 10 ^ 10 * ((Ntags + 1) * W ^ 2) := by ring
        _ ≤ 5 * 10 ^ 10 * Ttot := Nat.mul_le_mul_left (5 * 10 ^ 10) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have hDL : (listBitEnc natEnc (flat.map (· / Q))).length ≤ 4 * Stot := hDivsL
    exact le_trans h0 (by omega)
  have hSc_s : (tmListScanMap natEnc natEnc natEnc (fun p : ℕ × ℕ => (p.1, p.2 / p.1)) tmDivQStep).spaceOf (Q, flat) ≤ 10 ^ 7 * Stot := by
    have h0 := hSc.2.1; rw [hSc.2.2.1] at h0
    have hDL : (listBitEnc natEnc (flat.map (· / Q))).length ≤ 4 * Stot := hDivsL
    exact le_trans h0 (by omega)
  have hSD_ts : tmSortDedupNat.timeOf divs ≤ C0 * Ttot ∧ tmSortDedupNat.spaceOf divs ≤ C0 * Stot := by
    have h0 := hCsd divs W hW hDivW; dsimp only at h0
    have hlen : divs.length ≤ Ntags := by simp [divs]; exact hFL
    have hlog : Nat.log 2 (divs.length + 1) + 2 ≤ L_N := by
      dsimp only [L_N]; have := Nat.log_mono_right (b := 2) (show divs.length + 1 ≤ Ntags + 1 by omega); omega
    have hT1 : (divs.length + 1) * W * (Nat.log 2 (divs.length + 1) + 2) ≤ Ttot := by
      calc _ ≤ (Ntags + 1) * W * L_N := Nat.mul_le_mul (Nat.mul_le_mul_right W (by omega)) hlog
        _ = (Ntags + 1) * (W * L_N) := by ring
        _ ≤ Ttot := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have hS1 : (divs.length + 1) * W ≤ Stot := Nat.mul_le_mul_right W (by omega)
    exact ⟨le_trans h0.1 (Nat.mul_le_mul hCsd_le hT1), le_trans h0.2.1 (Nat.mul_le_mul hCsd_le hS1)⟩
  let mQ := TM2Spec.fst natEnc (listBitEnc (listBitEnc natEnc))
  let mTL := TM2Spec.snd natEnc (listBitEnc (listBitEnc natEnc))
  let mFlat := TM2Spec.comp mTL (tmListFlatten natEnc)
  let mDivs := TM2Spec.comp (TM2Spec.pair mQ mFlat)
    (tmListScanMap natEnc natEnc natEnc (fun p : ℕ × ℕ => (p.1, p.2 / p.1)) tmDivQStep)
  have hQ_t : mQ.timeOf q ≤ 100 * Stot := le_trans (fst_t hInL) (by omega)
  have hQ_s : mQ.spaceOf q ≤ 70 * Stot := le_trans (fst_s hInL) (by omega)
  have hTL_t : mTL.timeOf q ≤ 100 * Stot := le_trans (snd_t hInL) (by omega)
  have hTL_s : mTL.spaceOf q ≤ 70 * Stot := le_trans (snd_s hInL) (by omega)
  have hFl_ts : (tmListFlatten natEnc).timeOf tagsList ≤ 15 * (C0 * Stot) ∧ (tmListFlatten natEnc).spaceOf tagsList ≤ 15 * (C0 * Stot) := by
    have h0 := hCfl tagsList trivial
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) tagsList).length + 1) ≤ 15 * (C0 * Stot) := by
      calc _ ≤ C0 * (15 * Stot) := Nat.mul_le_mul hCfl_le (by omega)
        _ = 15 * (C0 * Stot) := by ring
    exact ⟨le_trans h0.1 h1, le_trans h0.2.1 h1⟩
  have ⟨hFl_t0, hFl_s0⟩ := tm_comp_ts mTL (tmListFlatten natEnc) q hTL_t hTL_s hFl_ts.1 hFl_ts.2 hInL hTLL hFlatL
  have ⟨hDP_t, hDP_s, hDP_o⟩ := tm_pair_ts mQ mFlat q hQ_t hQ_s hFl_t0 hFl_s0 hInL hQL hFlatL
  have ⟨hDv_t0, hDv_s0⟩ := tm_comp_ts (TM2Spec.pair mQ mFlat)
    (tmListScanMap natEnc natEnc natEnc (fun p : ℕ × ℕ => (p.1, p.2 / p.1)) tmDivQStep) q
    hDP_t hDP_s hSc_t hSc_s hInL hDP_o (by rw [hSc.2.2.1]; exact hDivsL : _ ≤ 4 * Stot)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mDivs tmSortDedupNat q hDv_t0 hDv_s0
    (by rw [hSc.2.2.1]; exact hSD_ts.1 : _ ≤ C0 * Ttot) (by rw [hSc.2.2.1]; exact hSD_ts.2 : _ ≤ C0 * Stot)
    hInL (by rw [hSc.2.2.1]; exact hDivsL : _ ≤ 4 * Stot) (by rw [hSc.2.2.1]; exact hOutL : _ ≤ 4 * Stot)
  have hEqT : tmDyadicCollectAlphas.timeOf q = (TM2Spec.comp mDivs tmSortDedupNat).timeOf q := by
    unfold tmDyadicCollectAlphas; exact tmSpecCongr_timeOf _ _ q
  have hEqS : tmDyadicCollectAlphas.spaceOf q = (TM2Spec.comp mDivs tmSortDedupNat).spaceOf q := by
    unfold tmDyadicCollectAlphas; exact tmSpecCongr_spaceOf _ _ q
  have hC0ST : C0 * Stot ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hS_T
  have hE1 : 10 ^ 12 * C0 * Ttot = 10 ^ 12 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 12 * C0 * Stot = 10 ^ 12 * (C0 * Stot) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · rw [hEqT]; omega
  · rw [hEqS]; omega

lemma stage1HalfFastFn_tags_lt (cp : ConvParams) (isX isW : Bool) (ω : FxComplex) (xs : List ℕ)
    (hW1 : 1 ≤ cpW1 cp) (hQ : 1 ≤ cpQ cp) (_hB2 : 1 ≤ cpB2 cp) (hP : 1 ≤ cpP cp) (hPJ : cpP cp ≤ cpJ cp)
    (hxs : ∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp) :
    ∀ t ∈ (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1, t < cpQ cp * cpW1 cp := by
  rw [stage1HalfFastFn_eq_stage1HalfFn cp isX isW ω xs hP hPJ]
  dsimp only [stage1HalfFn]
  set W1 := cpW1 cp; set Q := cpQ cp; set W3 := cpW3 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set P := cpP cp
  set recs := xs.map (stage1MakeRec W1 Q B2 R4 P isX isW)
  set sorted := mergeSortNatPair recs
  set kv := stage1Collapse sorted
  have hperm : sorted.Perm recs := mergeSortNatPair_perm recs
  have hsort : sorted.Pairwise (fun a b => a.1 ≤ b.1) := mergeSortNatPair_sorted recs
  obtain ⟨hkv_pw, hkv_mem, _⟩ := stage1Collapse_spec sorted hsort
  obtain ⟨_, htags_mem, _, _, _⟩ := stage1Pack_spec hP kv hkv_pw
  intro t ht
  rcases htags_mem t ht with ⟨p, hp_kv, rfl⟩
  rcases hkv_mem p hp_kv with ⟨q, hq_sort, hq1⟩
  have hq_recs : q ∈ recs := hperm.subset hq_sort
  rcases List.mem_map.mp hq_recs with ⟨x, hx, rfl⟩
  have hx_lt := hxs x hx
  dsimp only [stage1MakeRec] at hq1
  have hW3_def : Q * W1 = W3 := rfl
  have hq1_lt : x / W3 < P * B2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hk_lt : (x / W3) / B2 < P := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hu_lt : x % W3 < W3 := Nat.mod_lt x (Nat.mul_pos hQ hW1)
  have hdiv : p.1 / P = stage1Tag isX W1 Q (x % W3) := by
    rw [← hq1, hW3_def, Nat.mul_comm _ P, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk_lt, add_zero]
  rw [hdiv]
  exact stage1Tag_lt hW1 hu_lt

set_option maxHeartbeats 1200000 in
theorem tmH3DyadicStage1_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L yI e L2 : ℕ) (ω : FxComplex) (rho3 W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpP cp → cpP cp ≤ cpJ cp →
      1 ≤ e → 2 ∣ yI → 2 ∣ L2 → L2 = cpP cp * cpB2 cp * cpW3 cp →
      (convParamsEnc cp).length + cpB cp + cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 100 ≤ W →
      3 * cpB3 cp + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc yI).length ≤ W →
      (natEnc e).length ≤ W → (natEnc (2 ^ e)).length ≤ W → (natEnc L2).length ≤ W →
      (natEnc (yI + 2 ^ e * L2)).length ≤ W → (natEnc (2 * X + 2 * L)).length ≤ W →
      (∀ (isX isW : Bool) (σ : ℕ), σ < 2 ^ e →
        let xs := if isX then oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))
          else h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2)
        2 * (cpB cp + (natEnc (if isW then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W ∧
        (stage1HalfFastFn ((cp, (isX, isW)), (ω, xs))).1.length ≤ rho3) →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
        (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W) →
      let inp : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
      let h := 2 ^ e; let J := cpJ cp; let B3 := cpB3 cp
      let Nblk := Nat.sqrt L2 + 3
      let L_N := Nat.log 2 (Nblk + 1) + 2
      let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (rho3 + 1) + 2
      let L_hJ := Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3
      let L_hr := Nat.log 2 (2 * h * (rho3 + 1) + 1) + 2
      let TmS1 := mulTimeBound M (3 * J * B3)
      let TmW := mulTimeBound M (48 * W)
      let out := h3DyadicStage1Fn inp
      (tmH3DyadicStage1 M).timeOf inp ≤
        C * (h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) +
          (Nblk + 1) * (L_N * W ^ 2 + TmW)) + (J + 1) * L_hJ * TmW) ∧
      (tmH3DyadicStage1 M).spaceOf inp ≤
        C * (h * ((rho3 + 1) * J + Nblk + 1) * W + (TmS1 + TmW) * maxPushCount M.tm) ∧
      out.1.1.Pairwise (· < ·) ∧
      (∀ α ∈ out.1.1, α < cpW1 cp) ∧
      (∀ (isW : Bool) (σ : ℕ), σ < h →
        ∀ tag ∈ (stage1HalfFastFn ((cp, (true, isW)), (ω, (h3NearUsFn (((yI, L2), (X, L)), h)).getD σ []))).1,
          tag / cpQ cp ∈ out.1.1) ∧
      out.1.2.1.length = J ∧ out.1.2.2.length = J ∧ out.2.1.length = J ∧ out.2.2.length = J ∧
      (∀ nd ∈ out.1.2.1 ++ out.1.2.2 ++ out.2.1 ++ out.2.2, nd.length = h ∧ ∀ u ∈ nd, u.length ≤ rho3 ∧
        ∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18) ∧
      (dyadicS1OutEnc out).length ≤ 10 ^ 4 * (h * (rho3 + 1) * J * W) := by
  obtain ⟨Cus, hCus⟩ := tmH3NearUs_bounds M
  obtain ⟨Cvs, hCvs⟩ := tmH3NearVs_bounds M
  obtain ⟨Chb, hChb⟩ := tmDyadicS1HalfBuild_bounds M
  obtain ⟨Cal, hCal⟩ := tmDyadicCollectAlphas_bounds
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend (listBitEnc natEnc)
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  set C0 := Cus + Cvs + Chb + Cal + Capp + Cq + 100
  have hCus_le : Cus ≤ C0 := by dsimp only [C0]; omega
  have hCvs_le : Cvs ≤ C0 := by dsimp only [C0]; omega
  have hChb_le : Chb ≤ C0 := by dsimp only [C0]; omega
  have hCal_le : Cal ≤ C0 := by dsimp only [C0]; omega
  have hCapp_le : Capp ≤ C0 := by dsimp only [C0]; omega
  have hCq_le : Cq ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 10 * C0, fun cp X L yI e L2 ω rho3 W hW1 hQ hB2 hP hPJ he hyI_ev hL2_ev hL2_eq hW hB3W hω hX hL hyI heL hhL hL2 hyhL h2XLL hblk hch => ?_⟩
  set h := 2 ^ e; set J := cpJ cp; set B3 := cpB3 cp
  set Nblk := Nat.sqrt L2 + 3
  set L_N := Nat.log 2 (Nblk + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (rho3 + 1) + 2
  set L_hJ := Nat.log 2 (h + 1) + Nat.log 2 (J + 1) + 3
  set L_hr := Nat.log 2 (2 * h * (rho3 + 1) + 1) + 2
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmW := mulTimeBound M (48 * W)
  set SmAll := (TmS1 + TmW) * maxPushCount M.tm
  set Ttot := h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) +
    (Nblk + 1) * (L_N * W ^ 2 + TmW)) + (J + 1) * L_hJ * TmW
  set Stot := h * ((rho3 + 1) * J + Nblk + 1) * W + SmAll
  set inp : DyadicS1In := ((cp, (X, (L, yI))), (e, (L2, ω)))
  have hh : 1 ≤ h := Nat.one_le_two_pow
  have hJ1 : 1 ≤ J := Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW100]
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hQL : (natEnc (cpQ cp)).length ≤ W := by
    have : (natEnc (cpQ cp)).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpQ]; simp only [pairBitEnc_length]; omega
    omega
  have h1L : (natEnc 1).length ≤ W := by rw [natEnc_length]; have : (1 : ℕ).size = 1 := rfl; rw [this]; omega
  have hInL : (dyadicS1InEnc inp).length ≤ 100 * W := by
    have h1 : (nat3Enc (X, (L, yI))).length ≤ 15 * W := by dsimp only [nat3Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
    have h2 : (pairBitEnc convParamsEnc nat3Enc (cp, (X, (L, yI)))).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h3 : (pairBitEnc natEnc fxComplexEnc (L2, ω)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h4 : (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc) (e, (L2, ω))).length ≤ 15 * W := by rw [pairBitEnc_length]; dsimp only; omega
    dsimp only [dyadicS1InEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  -- Basic dominance facts:
  have hW_St : W ≤ Stot := by
    have : 1 ≤ h * ((rho3 + 1) * J + Nblk + 1) := Nat.mul_pos hh (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * ((rho3 + 1) * J + Nblk + 1)) * W := Nat.mul_le_mul_right W this
      _ ≤ Stot := by dsimp only [Stot]; omega
  have hhJW_St : h * (rho3 + 1) * J * W ≤ Stot := by
    have : h * ((rho3 + 1) * J) * W ≤ h * ((rho3 + 1) * J + Nblk + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (by omega))
    have hrew : h * (rho3 + 1) * J * W = h * ((rho3 + 1) * J) * W := by ring
    dsimp only [Stot]; omega
  have hhNW_St : h * (Nblk + 1) * W ≤ Stot := by
    have : h * (Nblk + 1) * W ≤ h * ((rho3 + 1) * J + Nblk + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (by omega))
    dsimp only [Stot]; omega
  have hW_T : W ≤ Ttot := by
    have h1 : W ≤ (Nblk + 1) * (L_N * W ^ 2 + TmW) :=
      le_trans hW_sq (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
        (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos Nblk))))
    exact le_trans h1 (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_mul_of_pos_left _ hh) (Nat.le_add_right _ _)))
  have hhJW_T : h * (rho3 + 1) * J * W ≤ Ttot := by
    have h1 : J * W ≤ J * (TmW + W) * (L_rJ + L_hJ) :=
      le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ, L_hJ]; omega))
    have h2 : (rho3 + 1) * (J * W) ≤ (rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : h * ((rho3 + 1) * (J * W)) ≤
        h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) :=
      Nat.mul_le_mul_left h (le_trans h2 (Nat.le_add_right _ _))
    have hrew : h * ((rho3 + 1) * (J * W)) = h * (rho3 + 1) * J * W := by ring
    dsimp only [Ttot]; omega
  have hhNW_T : h * (Nblk + 1) * W ≤ Ttot := by
    have h1 : W ≤ L_N * W ^ 2 + TmW :=
      le_trans hW_sq (le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega)) (Nat.le_add_right _ _))
    have h2 : h * ((Nblk + 1) * W) ≤
        h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) :=
      Nat.mul_le_mul_left h (le_trans (Nat.mul_le_mul_left (Nblk + 1) h1) (Nat.le_add_left _ _))
    have hrew : h * ((Nblk + 1) * W) = h * (Nblk + 1) * W := by ring
    dsimp only [Ttot]; omega
  have hT_C : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left Ttot h1_C0
  have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  set us := h3NearUsFn (((yI, L2), (X, L)), h)
  set vs := h3NearVsFn ((yI, L2), h)
  set uW := dyadicS1HalfBuildFn (((cp, (true, true)), (ω, h)), us)
  set vW := dyadicS1HalfBuildFn (((cp, (false, true)), (ω, h)), vs)
  set uU := dyadicS1HalfBuildFn (((cp, (true, false)), (ω, h)), us)
  set vU := dyadicS1HalfBuildFn (((cp, (false, false)), (ω, h)), vs)
  set alphas := dyadicCollectAlphasFn (cpQ cp, uW.1 ++ uU.1)
  -- Element properties of `us` and `vs` for `tmDyadicS1HalfBuild_bounds`:
  have hus_ok : ∀ (isW : Bool), ∀ xs ∈ us, xs.length ≤ Nblk ∧
      (∀ x ∈ xs, (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp) ∧
      2 * (cpB cp + (natEnc (if isW then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W ∧
      (stage1HalfFastFn ((cp, (true, isW)), (ω, xs))).1.length ≤ rho3 := fun isW xs hxs => by
    rcases List.mem_map.mp hxs with ⟨σ, hσ, rfl⟩
    have hσ' := List.mem_range.mp hσ
    have heq : h3NearUsStepFn ((yI, L2), (X, L)) σ = oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)) := by
      dsimp only [h3NearUsStepFn]; congr 1; congr 1; ring
    rw [heq]
    have hlen : (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))).length ≤ Nblk := by
      have h1 := oddSquaresShifted_length_le (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L))
      have h2 : Nat.sqrt (min (yI + (σ + 1) * L2) (2 * X + 2 * L)) ≤ Nat.sqrt (yI + σ * L2 + L2) :=
        Nat.sqrt_le_sqrt (le_trans (Nat.min_le_left _ _) (le_of_eq (by ring)))
      have h3 := natSqrt_add_le (yI + σ * L2) L2
      dsimp only [Nblk]; omega
    have hmem : ∀ x ∈ oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)),
        (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp := fun x hx => by
      have hxlt : x < L2 := by
        have hget := h3NearUs_mem_lt X L yI h L2 σ hσ' x
        rw [h3NearUsFn_getD X L yI h L2 σ hσ'] at hget; exact hget hx
      exact ⟨le_trans (natEnc_length_mono (le_of_lt hxlt)) hL2, hL2_eq ▸ hxlt⟩
    have hb := hblk true isW σ hσ'; dsimp only at hb
    exact ⟨hlen, hmem, hb.1, hb.2⟩
  have hvs_ok : ∀ (isW : Bool), ∀ xs ∈ vs, xs.length ≤ Nblk ∧
      (∀ x ∈ xs, (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp) ∧
      2 * (cpB cp + (natEnc (if isW then (xs.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else xs.length)).length) + 10 ≤ W ∧
      (stage1HalfFastFn ((cp, (false, isW)), (ω, xs))).1.length ≤ rho3 := fun isW xs hxs => by
    rcases List.mem_map.mp hxs with ⟨σ, hσ, rfl⟩
    have hσ' := List.mem_range.mp hσ
    have heq : h3NearVsStepFn (yI, L2) σ = h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2) := by
      dsimp only [h3NearVsStepFn]; congr 1; ring
    rw [heq]
    have hlen : (h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2)).length ≤ Nblk := by
      have h1 := h3ReversedSquares_length_le (yI + σ * L2) (yI + (σ + 1) * L2)
      have h2 : (yI + (σ + 1) * L2) / 4 ≤ (yI + σ * L2) / 4 + L2 := by
        have : yI + (σ + 1) * L2 = yI + σ * L2 + L2 := by ring
        omega
      have h3 : Nat.sqrt ((yI + (σ + 1) * L2) / 4) ≤ Nat.sqrt ((yI + σ * L2) / 4 + L2) := Nat.sqrt_le_sqrt h2
      have h4 := natSqrt_add_le ((yI + σ * L2) / 4) L2
      dsimp only [Nblk]; omega
    have hmem : ∀ x ∈ h3ReversedSquares (yI + σ * L2) (yI + (σ + 1) * L2),
        (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp := fun x hx => by
      have hxlt : x < L2 := by
        have hget := h3NearVs_mem_lt yI h L2 σ hσ' hyI_ev hL2_ev x
        rw [h3NearVsFn_getD yI h L2 σ hσ'] at hget; exact hget hx
      exact ⟨le_trans (natEnc_length_mono (le_of_lt hxlt)) hL2, hL2_eq ▸ hxlt⟩
    have hb := hblk false isW σ hσ'; dsimp only at hb
    exact ⟨hlen, hmem, hb.1, hb.2⟩
  -- Invoke `hCus`, `hCvs`, `hChb` (×4), `hCal`:
  have hUsB := hCus yI L2 X L h W (by omega) hh hyI hL2 hX hL hhL hyhL h2XLL; dsimp only at hUsB
  have hVsB := hCvs yI L2 h W (by omega) hh hyI hL2 hhL hyhL; dsimp only at hVsB
  have hUWB := hChb cp true true ω h us rho3 Nblk W hW1 hQ hB2 hP hPJ hh (h3NearUsFn_length _ h) hW hB3W hω hhL (hus_ok true) hch; dsimp only at hUWB
  have hVWB := hChb cp false true ω h vs rho3 Nblk W hW1 hQ hB2 hP hPJ hh (h3NearVsFn_length _ h) hW hB3W hω hhL (hvs_ok true) hch; dsimp only at hVWB
  have hUUB := hChb cp true false ω h us rho3 Nblk W hW1 hQ hB2 hP hPJ hh (h3NearUsFn_length _ h) hW hB3W hω hhL (hus_ok false) hch; dsimp only at hUUB
  have hVUB := hChb cp false false ω h vs rho3 Nblk W hW1 hQ hB2 hP hPJ hh (h3NearVsFn_length _ h) hW hB3W hω hhL (hvs_ok false) hch; dsimp only at hVUB
  -- Pure properties of `alphas` and `out`:
  have hallTags_lt : ∀ tl ∈ uW.1 ++ uU.1, ∀ tag ∈ tl, tag < cpQ cp * cpW1 cp := by
    intro tl htl tag htag
    rcases List.mem_append.mp htl with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      exact stage1HalfFastFn_tags_lt cp true true ω xs hW1 hQ hB2 hP hPJ (fun x hx => ((hus_ok true xs hxs).2.1 x hx).2) tag htag
    · rcases List.mem_map.mp h2 with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨xs, hxs, rfl⟩
      exact stage1HalfFastFn_tags_lt cp true false ω xs hW1 hQ hB2 hP hPJ (fun x hx => ((hus_ok false xs hxs).2.1 x hx).2) tag htag
  obtain ⟨halphas_pw, halphas_lt, halphas_all⟩ :=
    dyadicCollectAlphas_spec (cpQ cp) (cpW1 cp) hQ (uW.1 ++ uU.1) hallTags_lt
  have halphas_cov : ∀ (isW : Bool) (σ : ℕ), σ < h →
      ∀ tag ∈ (stage1HalfFastFn ((cp, (true, isW)), (ω, us.getD σ []))).1,
        tag / cpQ cp ∈ alphas := by
    intro isW σ hσ tag htag
    have hget : us.getD σ [] ∈ us := by
      have hlt : σ < us.length := by rw [h3NearUsFn_length]; exact hσ
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    refine halphas_all _ ?_ tag htag
    cases isW
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hget, rfl⟩, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hget, rfl⟩, rfl⟩)
  -- Structural & encoding bounds on `uW, vW, uU, vU, allTags, alphas, out`:
  have hAllTags_len : (uW.1 ++ uU.1).length ≤ 2 * h * (rho3 + 1) := by
    rw [List.length_append, hUWB.2.2.1, hUUB.2.2.1]
    calc h + h = 2 * h * 1 := by ring
      _ ≤ 2 * h * (rho3 + 1) := Nat.mul_le_mul_left (2 * h) (Nat.succ_pos rho3)
  have hAllTags_fl : (uW.1 ++ uU.1).flatten.length ≤ 2 * h * (rho3 + 1) := by
    have hgen : ∀ ls : List (List ℕ), (∀ tl ∈ ls, tl.length ≤ rho3) → ls.flatten.length ≤ ls.length * rho3 := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hok
        have hhd := hok hd List.mem_cons_self
        have htl := ih (fun x hx => hok x (List.mem_cons_of_mem hd hx))
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        have : (tl.length + 1) * rho3 = tl.length * rho3 + rho3 := by ring
        omega
    have h1 := hgen (uW.1 ++ uU.1) (fun tl htl => by
      rcases List.mem_append.mp htl with ha | hb
      · exact (hUWB.2.2.2.1 tl ha).1
      · exact (hUUB.2.2.2.1 tl hb).1)
    rw [List.length_append, hUWB.2.2.1, hUUB.2.2.1] at h1
    have h2 : (h + h) * rho3 ≤ 2 * h * (rho3 + 1) := by
      have : h + h = 2 * h := by ring
      rw [this]; exact Nat.mul_le_mul_left (2 * h) (Nat.le_succ rho3)
    exact le_trans h1 h2
  have hAllTags_W : ∀ tl ∈ uW.1 ++ uU.1, ∀ tag ∈ tl, (natEnc tag).length ≤ 24 * W := by
    intro tl htl tag htag
    rcases List.mem_append.mp htl with ha | hb
    · exact (hUWB.2.2.2.1 tl ha).2 tag htag
    · exact (hUUB.2.2.2.1 tl hb).2 tag htag
  have hAlB := hCal (cpQ cp) (uW.1 ++ uU.1) (2 * h * (rho3 + 1)) (24 * W) hQ (by omega) (by omega)
    hAllTags_len hAllTags_fl hAllTags_W
  dsimp only at hAlB
  have h2hr_le : 2 * h * (rho3 + 1) + 1 ≤ 3 * (h * (rho3 + 1)) := by
    have h1 : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh (Nat.succ_pos rho3)
    have h2 : 2 * h * (rho3 + 1) = 2 * (h * (rho3 + 1)) := by ring
    omega
  have hAl_o : (listBitEnc natEnc alphas).length ≤ 300 * (h * (rho3 + 1) * J * W) := by
    calc (listBitEnc natEnc alphas).length ≤ 4 * ((2 * h * (rho3 + 1) + 1) * (24 * W)) := hAlB.2.2
      _ ≤ 4 * ((3 * (h * (rho3 + 1))) * (24 * W)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h2hr_le)
      _ = 288 * (h * (rho3 + 1) * W) := by ring
      _ ≤ 300 * (h * (rho3 + 1) * J * W) := by
        have h3 : h * (rho3 + 1) * W ≤ h * (rho3 + 1) * J * W :=
          Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hJ1)
        omega
  have hUWT_o : (listBitEnc (listBitEnc natEnc) uW.1).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    have h0 : (dyadicS1HalfOutEnc uW).length ≤ 2000 * (h * (rho3 + 1) * J * W) := hUWB.2.2.2.2.2.2
    dsimp only [dyadicS1HalfOutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hUUT_o : (listBitEnc (listBitEnc natEnc) uU.1).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    have h0 : (dyadicS1HalfOutEnc uU).length ≤ 2000 * (h * (rho3 + 1) * J * W) := hUUB.2.2.2.2.2.2
    dsimp only [dyadicS1HalfOutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hUBW_o : (listBitEnc (listBitEnc nodePairsEnc) uW.2).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    have h0 : (dyadicS1HalfOutEnc uW).length ≤ 2000 * (h * (rho3 + 1) * J * W) := hUWB.2.2.2.2.2.2
    dsimp only [dyadicS1HalfOutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hVBW_o : (listBitEnc (listBitEnc nodePairsEnc) vW.2).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    have h0 : (dyadicS1HalfOutEnc vW).length ≤ 2000 * (h * (rho3 + 1) * J * W) := hVWB.2.2.2.2.2.2
    dsimp only [dyadicS1HalfOutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hUBU_o : (listBitEnc (listBitEnc nodePairsEnc) uU.2).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    have h0 : (dyadicS1HalfOutEnc uU).length ≤ 2000 * (h * (rho3 + 1) * J * W) := hUUB.2.2.2.2.2.2
    dsimp only [dyadicS1HalfOutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hVBU_o : (listBitEnc (listBitEnc nodePairsEnc) vU.2).length ≤ 2000 * (h * (rho3 + 1) * J * W) := by
    have h0 : (dyadicS1HalfOutEnc vU).length ≤ 2000 * (h * (rho3 + 1) * J * W) := hVUB.2.2.2.2.2.2
    dsimp only [dyadicS1HalfOutEnc] at h0; rw [pairBitEnc_length] at h0; omega
  have hAllT_o : (listBitEnc (listBitEnc natEnc) (uW.1 ++ uU.1)).length ≤ 4000 * (h * (rho3 + 1) * J * W) := by
    rw [listBitEnc_append, List.length_append]; omega
  have hOut_o : (dyadicS1OutEnc ((alphas, (uW.2, vW.2)), (uU.2, vU.2))).length ≤ 10 ^ 4 * (h * (rho3 + 1) * J * W) := by
    -- Wait: check exact constants: 2 * (2 * 300 + (2 * 2000 + 2000)) + (2 * 2000 + 2000) = 19200!
    -- Let's tighten `hUBW_o`..`hVBU_o` via `hUWB.2.2.2.2.1` or use exact bound:
    -- Actually `(dyadicS1HalfOutEnc uW).length = 2 * len(uW.1) + len(uW.2) + 2 ≤ 2000 * R` so `len(uW.2) ≤ 2000 * R`,
    -- Wait: let's bound `len(uW.2)` directly as `≤ 600 * (h * (rho3 + 1) * J * W)`!
    have hBN_le : ∀ (bn : List (List NodePairs)), bn.length = J →
        (∀ nd ∈ bn, nd.length = h ∧ ∀ u ∈ nd, u.length ≤ rho3 ∧
          ∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18) →
        (listBitEnc (listBitEnc nodePairsEnc) bn).length ≤ 600 * (h * (rho3 + 1) * J * W) := fun bn hbnL hbn => by
      have h0 := listBitEnc_bound_le (listBitEnc nodePairsEnc) (xs := bn) (W := 270 * (h * (rho3 + 1) * W)) fun nd hnd => by
        have h1 := listBitEnc_bound_le nodePairsEnc (xs := nd) (W := 130 * ((rho3 + 1) * W)) fun u hu => by
          have h2 := listBitEnc_bound_le (pairBitEnc natEnc fxComplexEnc) (xs := u) (W := 62 * W) fun p hp => by
            rw [pairBitEnc_length]; have := ((hbn nd hnd).2 u hu).2 p hp; omega
          calc _ ≤ u.length * (130 * W) := le_trans h2 (Nat.mul_le_mul_left _ (by omega))
            _ ≤ (rho3 + 1) * (130 * W) := Nat.mul_le_mul_right _ (by have := ((hbn nd hnd).2 u hu).1; omega)
            _ = 130 * ((rho3 + 1) * W) := by ring
        rw [(hbn nd hnd).1] at h1
        have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW100]
        calc _ ≤ h * (270 * ((rho3 + 1) * W)) := le_trans h1 (Nat.mul_le_mul_left h (by omega))
          _ = 270 * (h * (rho3 + 1) * W) := by ring
      rw [hbnL] at h0
      have : 2 ≤ h * (rho3 + 1) * W := by
        have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh (Nat.succ_pos _); nlinarith only [this, hW100]
      calc _ ≤ J * (600 * (h * (rho3 + 1) * W)) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
        _ = 600 * (h * (rho3 + 1) * J * W) := by ring
    have h1 := hBN_le uW.2 hUWB.2.2.2.2.1 hUWB.2.2.2.2.2.1
    have h2 := hBN_le vW.2 hVWB.2.2.2.2.1 hVWB.2.2.2.2.2.1
    have h3 := hBN_le uU.2 hUUB.2.2.2.2.1 hUUB.2.2.2.2.2.1
    have h4 := hBN_le vU.2 hVUB.2.2.2.2.1 hVUB.2.2.2.2.2.1
    have hpos : 2 ≤ h * (rho3 + 1) * J * W := by
      have : 1 ≤ h * (rho3 + 1) * J := Nat.mul_pos (Nat.mul_pos hh (Nat.succ_pos _)) hJ1
      nlinarith only [this, hW100]
    dsimp only [dyadicS1OutEnc]; simp only [pairBitEnc_length]; omega
  -- Collapse component time/space bounds into `C0 * Ttot` / `C0 * Stot`:
  have hTm4_48 : mulTimeBound M (4 * W) ≤ TmW := mulTimeBound_mono M (by omega)
  have hSm4_All : mulTimeBound M (4 * W) * maxPushCount M.tm ≤ SmAll := by
    have := Nat.mul_le_mul_right (maxPushCount M.tm) hTm4_48
    dsimp only [SmAll]; rw [Nat.add_mul]; omega
  have hUsVs_T : h * (Nblk * (mulTimeBound M (4 * W) + W) + W ^ 2) ≤ Ttot := by
    have h1 : Nblk * (mulTimeBound M (4 * W) + W) + W ^ 2 ≤ (Nblk + 1) * (L_N * W ^ 2 + TmW) := by
      have ha : Nblk * (mulTimeBound M (4 * W) + W) ≤ Nblk * (L_N * W ^ 2 + TmW) := by
        refine Nat.mul_le_mul_left Nblk ?_
        have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
        omega
      have hb : W ^ 2 ≤ L_N * W ^ 2 + TmW := le_trans (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega)) (Nat.le_add_right _ _)
      have hc : (Nblk + 1) * (L_N * W ^ 2 + TmW) = Nblk * (L_N * W ^ 2 + TmW) + (L_N * W ^ 2 + TmW) := by ring
      omega
    exact le_trans (Nat.mul_le_mul_left h h1) (le_trans (Nat.mul_le_mul_left h (Nat.le_add_left _ _)) (Nat.le_add_right _ _))
  have hUsVs_S : h * Nblk * W + mulTimeBound M (4 * W) * maxPushCount M.tm ≤ Stot := by
    have h1 : h * Nblk * W ≤ h * (Nblk + 1) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (Nat.le_succ Nblk))
    have h2 : h * (Nblk + 1) * W ≤ h * ((rho3 + 1) * J + Nblk + 1) * W :=
      Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (by omega))
    dsimp only [Stot]; omega
  have hUs_t : (tmH3NearUs M).timeOf (((yI, L2), (X, L)), h) ≤ C0 * Ttot :=
    le_trans hUsB.1 (Nat.mul_le_mul hCus_le hUsVs_T)
  have hUs_s : (tmH3NearUs M).spaceOf (((yI, L2), (X, L)), h) ≤ C0 * Stot :=
    le_trans hUsB.2.1 (Nat.mul_le_mul hCus_le hUsVs_S)
  have hUs_o : (listBitEnc (listBitEnc natEnc) us).length ≤ 10 * (h * (Nblk + 1) * W) :=
    le_trans hUsB.2.2 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (Nat.le_succ Nblk))))
  have hVs_t : (tmH3NearVs M).timeOf ((yI, L2), h) ≤ C0 * Ttot :=
    le_trans hVsB.1 (Nat.mul_le_mul hCvs_le hUsVs_T)
  have hVs_s : (tmH3NearVs M).spaceOf ((yI, L2), h) ≤ C0 * Stot :=
    le_trans hVsB.2.1 (Nat.mul_le_mul hCvs_le hUsVs_S)
  have hVs_o : (listBitEnc (listBitEnc natEnc) vs).length ≤ 10 * (h * (Nblk + 1) * W) :=
    le_trans hVsB.2.2 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right W (Nat.mul_le_mul_left h (Nat.le_succ Nblk))))
  have hHB_T : h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ)) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) +
      (J + 1) * L_hJ * TmW ≤ Ttot := by
    refine Nat.add_le_add_right (Nat.mul_le_mul_left h (Nat.add_le_add_right ?_ _)) _
    exact Nat.mul_le_mul_left (rho3 + 1) (by omega)
  have hUW_t : (tmDyadicS1HalfBuild M).timeOf (((cp, (true, true)), (ω, h)), us) ≤ C0 * Ttot :=
    le_trans hUWB.1 (Nat.mul_le_mul hChb_le hHB_T)
  have hUW_s : (tmDyadicS1HalfBuild M).spaceOf (((cp, (true, true)), (ω, h)), us) ≤ C0 * Stot :=
    le_trans hUWB.2.1 (Nat.mul_le_mul_right Stot hChb_le)
  have hVW_t : (tmDyadicS1HalfBuild M).timeOf (((cp, (false, true)), (ω, h)), vs) ≤ C0 * Ttot :=
    le_trans hVWB.1 (Nat.mul_le_mul hChb_le hHB_T)
  have hVW_s : (tmDyadicS1HalfBuild M).spaceOf (((cp, (false, true)), (ω, h)), vs) ≤ C0 * Stot :=
    le_trans hVWB.2.1 (Nat.mul_le_mul_right Stot hChb_le)
  have hUU_t : (tmDyadicS1HalfBuild M).timeOf (((cp, (true, false)), (ω, h)), us) ≤ C0 * Ttot :=
    le_trans hUUB.1 (Nat.mul_le_mul hChb_le hHB_T)
  have hUU_s : (tmDyadicS1HalfBuild M).spaceOf (((cp, (true, false)), (ω, h)), us) ≤ C0 * Stot :=
    le_trans hUUB.2.1 (Nat.mul_le_mul_right Stot hChb_le)
  have hVU_t : (tmDyadicS1HalfBuild M).timeOf (((cp, (false, false)), (ω, h)), vs) ≤ C0 * Ttot :=
    le_trans hVUB.1 (Nat.mul_le_mul hChb_le hHB_T)
  have hVU_s : (tmDyadicS1HalfBuild M).spaceOf (((cp, (false, false)), (ω, h)), vs) ≤ C0 * Stot :=
    le_trans hVUB.2.1 (Nat.mul_le_mul_right Stot hChb_le)
  have hAl_t : tmDyadicCollectAlphas.timeOf (cpQ cp, uW.1 ++ uU.1) ≤ 2000 * (C0 * Ttot) := by
    have h3 : (24 * W) ^ 2 + 24 * W * L_hr ≤ 600 * (W ^ 2 + W * L_hr) := by
      have ha : (24 * W) ^ 2 = 576 * W ^ 2 := by ring
      have hb : 24 * W * L_hr = 24 * (W * L_hr) := by ring
      omega
    have h4 : (2 * h * (rho3 + 1) + 1) * ((24 * W) ^ 2 + 24 * W * L_hr) ≤ 2000 * Ttot := by
      have ha : h * (rho3 + 1) * (W ^ 2 + W * L_hr) ≤ Ttot := by
        have h1' : W ^ 2 + W * L_hr ≤ TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr := by omega
        have h2' : h * ((rho3 + 1) * (W ^ 2 + W * L_hr)) ≤
            h * ((rho3 + 1) * (TmS1 + J * (TmW + W) * (L_rJ + L_hJ) + W ^ 2 + W * L_hr) + (Nblk + 1) * (L_N * W ^ 2 + TmW)) :=
          Nat.mul_le_mul_left h (le_trans (Nat.mul_le_mul_left (rho3 + 1) h1') (Nat.le_add_right _ _))
        have h3' : h * ((rho3 + 1) * (W ^ 2 + W * L_hr)) = h * (rho3 + 1) * (W ^ 2 + W * L_hr) := by ring
        dsimp only [Ttot]; omega
      calc _ ≤ (3 * (h * (rho3 + 1))) * (600 * (W ^ 2 + W * L_hr)) := Nat.mul_le_mul h2hr_le h3
        _ = 1800 * (h * (rho3 + 1) * (W ^ 2 + W * L_hr)) := by ring
        _ ≤ 2000 * Ttot := by omega
    calc _ ≤ Cal * (2000 * Ttot) := le_trans hAlB.1 (Nat.mul_le_mul_left Cal h4)
      _ = 2000 * (Cal * Ttot) := by ring
      _ ≤ 2000 * (C0 * Ttot) := Nat.mul_le_mul_left 2000 (Nat.mul_le_mul_right Ttot hCal_le)
  have hAl_s : tmDyadicCollectAlphas.spaceOf (cpQ cp, uW.1 ++ uU.1) ≤ 100 * (C0 * Stot) := by
    have h2 : (2 * h * (rho3 + 1) + 1) * (24 * W) ≤ 100 * Stot := by
      have h3 : h * (rho3 + 1) * W ≤ h * (rho3 + 1) * J * W := Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ hJ1)
      calc _ ≤ (3 * (h * (rho3 + 1))) * (24 * W) := Nat.mul_le_mul h2hr_le le_rfl
        _ = 72 * (h * (rho3 + 1) * W) := by ring
        _ ≤ 100 * Stot := by omega
    calc _ ≤ Cal * (100 * Stot) := le_trans hAlB.2.1 (Nat.mul_le_mul_left Cal h2)
      _ = 100 * (Cal * Stot) := by ring
      _ ≤ 100 * (C0 * Stot) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right Stot hCal_le)
  -- Submachines matching `tmH3DyadicStage1 M`:
  let mL := TM2Spec.fst (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))
  let mR := TM2Spec.snd (pairBitEnc convParamsEnc nat3Enc) (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc))
  let mCp := TM2Spec.comp mL (TM2Spec.fst convParamsEnc nat3Enc)
  let mXLY := TM2Spec.comp mL (TM2Spec.snd convParamsEnc nat3Enc)
  let mX := TM2Spec.comp mXLY (TM2Spec.fst natEnc nat2Enc)
  let mLY := TM2Spec.comp mXLY (TM2Spec.snd natEnc nat2Enc)
  let mL' := TM2Spec.comp mLY (TM2Spec.fst natEnc natEnc)
  let mYI := TM2Spec.comp mLY (TM2Spec.snd natEnc natEnc)
  let mE := TM2Spec.comp mR (TM2Spec.fst natEnc (pairBitEnc natEnc fxComplexEnc))
  let mL2Om := TM2Spec.comp mR (TM2Spec.snd natEnc (pairBitEnc natEnc fxComplexEnc))
  let mL2 := TM2Spec.comp mL2Om (TM2Spec.fst natEnc fxComplexEnc)
  let mOm := TM2Spec.comp mL2Om (TM2Spec.snd natEnc fxComplexEnc)
  let mOne := TM2Spec.const dyadicS1InEnc natEnc 1
  let mH : TM2Spec dyadicS1InEnc natEnc (fun p => 2 ^ p.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mE mOne) tmNatShiftL) (fun p => by dsimp only; ring)
  let mUs := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mYI mL2) (TM2Spec.pair mX mL')) mH) (tmH3NearUs M)
  let mVs := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mYI mL2) mH) (tmH3NearVs M)
  let mOmH := TM2Spec.pair mOm mH
  let mUW := tmH3S1One M (true, true)
  let mVW := tmH3S1One M (false, true)
  let mUU := tmH3S1One M (true, false)
  let mVU := tmH3S1One M (false, false)
  let eTags := listBitEnc (listBitEnc natEnc)
  let eBN := listBitEnc (listBitEnc nodePairsEnc)
  let mUTW := TM2Spec.comp mUW (TM2Spec.fst eTags eBN)
  let mUBW := TM2Spec.comp mUW (TM2Spec.snd eTags eBN)
  let mVBW := TM2Spec.comp mVW (TM2Spec.snd eTags eBN)
  let mUTU := TM2Spec.comp mUU (TM2Spec.fst eTags eBN)
  let mUBU := TM2Spec.comp mUU (TM2Spec.snd eTags eBN)
  let mVBU := TM2Spec.comp mVU (TM2Spec.snd eTags eBN)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mAllTags := TM2Spec.comp (TM2Spec.pair mUTW mUTU) (tmListAppend (listBitEnc natEnc))
  let mAlphas := TM2Spec.comp (TM2Spec.pair mQ mAllTags) tmDyadicCollectAlphas
  -- Projection bounds (all `O(W)`):
  have hXLYL : (nat3Enc (X, (L, yI))).length ≤ 15 * W := by dsimp only [nat3Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hLYL : (nat2Enc (L, yI)).length ≤ 5 * W := by dsimp only [nat2Enc]; simp only [pairBitEnc_length]; omega
  have hLL : (pairBitEnc convParamsEnc nat3Enc (cp, (X, (L, yI)))).length ≤ 30 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL2OmL : (pairBitEnc natEnc fxComplexEnc (L2, ω)).length ≤ 5 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hRL : (pairBitEnc natEnc (pairBitEnc natEnc fxComplexEnc) (e, (L2, ω))).length ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hL_t : mL.timeOf inp ≤ 500 * W := le_trans (fst_t hInL) (by omega)
  have hL_s : mL.spaceOf inp ≤ 400 * W := le_trans (fst_s hInL) (by omega)
  have hR_t : mR.timeOf inp ≤ 500 * W := le_trans (snd_t hInL) (by omega)
  have hR_s : mR.spaceOf inp ≤ 400 * W := le_trans (snd_s hInL) (by omega)
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mL (TM2Spec.fst _ _) inp hL_t hL_s
    (le_trans (fst_t hLL) (by omega) : _ ≤ 150 * W) (le_trans (fst_s hLL) (by omega) : _ ≤ 100 * W) hInL hLL hCpL
  have ⟨hXLY_t0, hXLY_s0⟩ := tm_comp_ts mL (TM2Spec.snd _ _) inp hL_t hL_s
    (le_trans (snd_t hLL) (by omega) : _ ≤ 150 * W) (le_trans (snd_s hLL) (by omega) : _ ≤ 100 * W) hInL hLL hXLYL
  have ⟨hX_t0, hX_s0⟩ := tm_comp_ts mXLY (TM2Spec.fst _ _) inp hXLY_t0 hXLY_s0
    (le_trans (fst_t hXLYL) (by omega) : _ ≤ 80 * W) (le_trans (fst_s hXLYL) (by omega) : _ ≤ 60 * W) hInL hXLYL hX
  have ⟨hLY_t0, hLY_s0⟩ := tm_comp_ts mXLY (TM2Spec.snd _ _) inp hXLY_t0 hXLY_s0
    (le_trans (snd_t hXLYL) (by omega) : _ ≤ 80 * W) (le_trans (snd_s hXLYL) (by omega) : _ ≤ 60 * W) hInL hXLYL hLYL
  have ⟨hL'_t0, hL'_s0⟩ := tm_comp_ts mLY (TM2Spec.fst _ _) inp hLY_t0 hLY_s0
    (le_trans (fst_t hLYL) (by omega) : _ ≤ 40 * W) (le_trans (fst_s hLYL) (by omega) : _ ≤ 30 * W) hInL hLYL hL
  have ⟨hYI_t0, hYI_s0⟩ := tm_comp_ts mLY (TM2Spec.snd _ _) inp hLY_t0 hLY_s0
    (le_trans (snd_t hLYL) (by omega) : _ ≤ 40 * W) (le_trans (snd_s hLYL) (by omega) : _ ≤ 30 * W) hInL hLYL hyI
  have ⟨hE_t0, hE_s0⟩ := tm_comp_ts mR (TM2Spec.fst _ _) inp hR_t hR_s
    (le_trans (fst_t hRL) (by omega) : _ ≤ 80 * W) (le_trans (fst_s hRL) (by omega) : _ ≤ 60 * W) hInL hRL heL
  have ⟨hL2Om_t0, hL2Om_s0⟩ := tm_comp_ts mR (TM2Spec.snd _ _) inp hR_t hR_s
    (le_trans (snd_t hRL) (by omega) : _ ≤ 80 * W) (le_trans (snd_s hRL) (by omega) : _ ≤ 60 * W) hInL hRL hL2OmL
  have ⟨hL2_t0, hL2_s0⟩ := tm_comp_ts mL2Om (TM2Spec.fst _ _) inp hL2Om_t0 hL2Om_s0
    (le_trans (fst_t hL2OmL) (by omega) : _ ≤ 40 * W) (le_trans (fst_s hL2OmL) (by omega) : _ ≤ 30 * W) hInL hL2OmL hL2
  have ⟨hOm_t0, hOm_s0⟩ := tm_comp_ts mL2Om (TM2Spec.snd _ _) inp hL2Om_t0 hL2Om_s0
    (le_trans (snd_t hL2OmL) (by omega) : _ ≤ 40 * W) (le_trans (snd_s hL2OmL) (by omega) : _ ≤ 30 * W) hInL hL2OmL hω
  -- `mH` (`1 * 2^e = 2^e = h`):
  have ⟨hOne_t, hOne_s⟩ := tm_const_ts dyadicS1InEnc natEnc 1 inp hInL h1L
  have ⟨hE1_t, hE1_s, hE1_o⟩ := tm_pair_ts mE mOne inp hE_t0 hE_s0 hOne_t hOne_s hInL heL h1L
  have he_W : e ≤ W := by
    have h1 : e + 1 = (natEnc h).length := by dsimp only [h]; rw [natEnc_length, Nat.size_pow]
    omega
  have hShL_t : tmNatShiftL.timeOf (e, 1) ≤ 200 * W := by
    have h0 := tmNatShiftL_timeOf_le (e, 1); dsimp only at h0
    omega
  have hShL_s : tmNatShiftL.spaceOf (e, 1) ≤ 200 * W := by
    have h0 := tmNatShiftL_spaceOf_le (e, 1); dsimp only at h0
    omega
  have hShL_o : (natEnc (1 * 2 ^ e)).length ≤ W := by rw [one_mul]; exact hhL
  have ⟨hH_t0, hH_s0⟩ := tm_comp_ts (TM2Spec.pair mE mOne) tmNatShiftL inp hE1_t hE1_s hShL_t hShL_s hInL hE1_o hShL_o
  have hH_t : mH.timeOf inp ≤ 50000 * W := by dsimp only [mH]; rw [tmSpecCongr_timeOf]; omega
  have hH_s : mH.spaceOf inp ≤ 20000 * W := by dsimp only [mH]; rw [tmSpecCongr_spaceOf]; omega
  -- `mUs`, `mVs`, `mOmH`:
  have ⟨hYL_t, hYL_s, hYL_o⟩ := tm_pair_ts mYI mL2 inp hYI_t0 hYI_s0 hL2_t0 hL2_s0 hInL hyI hL2
  have ⟨hXL_t, hXL_s, hXL_o⟩ := tm_pair_ts mX mL' inp hX_t0 hX_s0 hL'_t0 hL'_s0 hInL hX hL
  have ⟨hYLXL_t, hYLXL_s, hYLXL_o⟩ := tm_pair_ts (TM2Spec.pair mYI mL2) (TM2Spec.pair mX mL') inp hYL_t hYL_s hXL_t hXL_s hInL hYL_o hXL_o
  have ⟨hUsP_t, hUsP_s, hUsP_o⟩ := tm_pair_ts _ mH inp hYLXL_t hYLXL_s hH_t hH_s hInL hYLXL_o hhL
  have ⟨hVsP_t, hVsP_s, hVsP_o⟩ := tm_pair_ts (TM2Spec.pair mYI mL2) mH inp hYL_t hYL_s hH_t hH_s hInL hYL_o hhL
  have ⟨hOmH_t, hOmH_s, hOmH_o⟩ := tm_pair_ts mOm mH inp hOm_t0 hOm_s0 hH_t hH_s hInL hω hhL
  have ⟨hUs_t0, _⟩ := tm_comp_ts _ (tmH3NearUs M) inp hUsP_t hUsP_s hUs_t hUs_s hInL hUsP_o (le_trans hUs_o (Nat.mul_le_mul_left 10 hhNW_T) : _ ≤ 10 * Ttot)
  have ⟨_, hUs_s0⟩ := tm_comp_ts _ (tmH3NearUs M) inp hUsP_t hUsP_s hUs_t hUs_s hInL hUsP_o (le_trans hUs_o (Nat.mul_le_mul_left 10 hhNW_St) : _ ≤ 10 * Stot)
  have ⟨hVs_t0, _⟩ := tm_comp_ts _ (tmH3NearVs M) inp hVsP_t hVsP_s hVs_t hVs_s hInL hVsP_o (le_trans hVs_o (Nat.mul_le_mul_left 10 hhNW_T) : _ ≤ 10 * Ttot)
  have ⟨_, hVs_s0⟩ := tm_comp_ts _ (tmH3NearVs M) inp hVsP_t hVsP_s hVs_t hVs_s hInL hVsP_o (le_trans hVs_o (Nat.mul_le_mul_left 10 hhNW_St) : _ ≤ 10 * Stot)
  have hUs_T : mUs.timeOf inp ≤ 10 ^ 6 * (C0 * Ttot) := le_trans hUs_t0 (by omega)
  have hUs_S : mUs.spaceOf inp ≤ 10 ^ 6 * (C0 * Stot) := le_trans hUs_s0 (by omega)
  have hVs_T : mVs.timeOf inp ≤ 10 ^ 6 * (C0 * Ttot) := le_trans hVs_t0 (by omega)
  have hVs_S : mVs.spaceOf inp ≤ 10 ^ 6 * (C0 * Stot) := le_trans hVs_s0 (by omega)
  -- `mUW`, `mVW`, `mUU`, `mVU` via uniform helper:
  have hBoolL : ∀ bb : Bool × Bool, (pairBitEnc boolBitEnc boolBitEnc bb).length ≤ 5 := fun _ => by
    rw [pairBitEnc_length]; simp [boolBitEnc]
  have hBuild : ∀ (bb : Bool × Bool),
      (tmDyadicS1HalfBuild M).timeOf (((cp, bb), (ω, h)), if bb.1 then us else vs) ≤ C0 * Ttot →
      (tmDyadicS1HalfBuild M).spaceOf (((cp, bb), (ω, h)), if bb.1 then us else vs) ≤ C0 * Stot →
      (dyadicS1HalfOutEnc (dyadicS1HalfBuildFn (((cp, bb), (ω, h)), if bb.1 then us else vs))).length ≤ 2000 * (h * (rho3 + 1) * J * W) →
      (tmH3S1One M bb).timeOf inp ≤ 10 ^ 7 * (C0 * Ttot) ∧ (tmH3S1One M bb).spaceOf inp ≤ 10 ^ 7 * (C0 * Stot) := fun bb hBt hBs hBo => by
    let mXS : TM2Spec dyadicS1InEnc (listBitEnc (listBitEnc natEnc))
        (fun p => if bb.1 then h3NearUsFn (((p.1.2.2.2, p.2.2.1), (p.1.2.1, p.1.2.2.1)), 2 ^ p.2.1)
                  else h3NearVsFn ((p.1.2.2.2, p.2.2.1), 2 ^ p.2.1)) :=
      if h1 : bb.1 = true then tmSpecCongr mUs (fun _ => by simp [h1])
      else tmSpecCongr mVs (fun _ => by simp [h1])
    have hXSt : mXS.timeOf inp ≤ 10 ^ 6 * (C0 * Ttot) := by
      dsimp only [mXS]; split_ifs with h1 <;> rw [tmSpecCongr_timeOf]; exact hUs_T; exact hVs_T
    have hXSs : mXS.spaceOf inp ≤ 10 ^ 6 * (C0 * Stot) := by
      dsimp only [mXS]; split_ifs with h1 <;> rw [tmSpecCongr_spaceOf]; exact hUs_S; exact hVs_S
    have hXSo : (listBitEnc (listBitEnc natEnc) (if bb.1 then us else vs)).length ≤ 10 * (h * (Nblk + 1) * W) := by
      cases bb.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]; exact hVs_o; exact hUs_o
    have ⟨hBB_t, hBB_s⟩ := tm_const_ts dyadicS1InEnc (pairBitEnc boolBitEnc boolBitEnc) bb inp hInL (hBoolL bb)
    have ⟨hCB_t, hCB_s, hCB_o⟩ := tm_pair_ts mCp (TM2Spec.const _ _ bb) inp hCp_t0 hCp_s0 hBB_t hBB_s hInL hCpL (hBoolL bb)
    have ⟨hCfg_t, hCfg_s, hCfg_o⟩ := tm_pair_ts _ mOmH inp hCB_t hCB_s hOmH_t hOmH_s hInL hCB_o hOmH_o
    have ⟨hInB_t, _, hInB_oT⟩ := tm_pair_ts _ mXS inp hCfg_t hCfg_s hXSt hXSs hInL hCfg_o (le_trans hXSo (Nat.mul_le_mul_left 10 hhNW_T) : _ ≤ 10 * Ttot)
    have ⟨_, hInB_s, hInB_oS⟩ := tm_pair_ts _ mXS inp hCfg_t hCfg_s hXSt hXSs hInL hCfg_o (le_trans hXSo (Nat.mul_le_mul_left 10 hhNW_St) : _ ≤ 10 * Stot)
    have ⟨hRes_t, _⟩ := tm_comp_ts _ (tmDyadicS1HalfBuild M) inp hInB_t hInB_s hBt hBs hInL hInB_oT (le_trans hBo (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
    have ⟨_, hRes_s⟩ := tm_comp_ts _ (tmDyadicS1HalfBuild M) inp hInB_t hInB_s hBt hBs hInL hInB_oS (le_trans hBo (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
    have hT1 : (tmH3S1One M bb).timeOf inp = (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.const dyadicS1InEnc (pairBitEnc boolBitEnc boolBitEnc) bb)) mOmH) mXS) (tmDyadicS1HalfBuild M)).timeOf inp := by
      unfold tmH3S1One; exact tmSpecCongr_timeOf _ _ inp
    have hS1 : (tmH3S1One M bb).spaceOf inp = (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp (TM2Spec.const dyadicS1InEnc (pairBitEnc boolBitEnc boolBitEnc) bb)) mOmH) mXS) (tmDyadicS1HalfBuild M)).spaceOf inp := by
      unfold tmH3S1One; exact tmSpecCongr_spaceOf _ _ inp
    rw [hT1, hS1]; exact ⟨le_trans hRes_t (by omega), le_trans hRes_s (by omega)⟩
  have hUW_ts := hBuild (true, true) hUW_t hUW_s hUWB.2.2.2.2.2.2
  have hVW_ts := hBuild (false, true) hVW_t hVW_s hVWB.2.2.2.2.2.2
  have hUU_ts := hBuild (true, false) hUU_t hUU_s hUUB.2.2.2.2.2.2
  have hVU_ts := hBuild (false, false) hVU_t hVU_s hVUB.2.2.2.2.2.2
  -- Projections `mUTW, mUBW, mVBW, mUTU, mUBU, mVBU`:
  have hUW_L_T : (dyadicS1HalfOutEnc uW).length ≤ 2000 * Ttot := le_trans hUWB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_T)
  have hUW_L_S : (dyadicS1HalfOutEnc uW).length ≤ 2000 * Stot := le_trans hUWB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_St)
  have hVW_L_T : (dyadicS1HalfOutEnc vW).length ≤ 2000 * Ttot := le_trans hVWB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_T)
  have hVW_L_S : (dyadicS1HalfOutEnc vW).length ≤ 2000 * Stot := le_trans hVWB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_St)
  have hUU_L_T : (dyadicS1HalfOutEnc uU).length ≤ 2000 * Ttot := le_trans hUUB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_T)
  have hUU_L_S : (dyadicS1HalfOutEnc uU).length ≤ 2000 * Stot := le_trans hUUB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_St)
  have hVU_L_T : (dyadicS1HalfOutEnc vU).length ≤ 2000 * Ttot := le_trans hVUB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_T)
  have hVU_L_S : (dyadicS1HalfOutEnc vU).length ≤ 2000 * Stot := le_trans hVUB.2.2.2.2.2.2 (Nat.mul_le_mul_left 2000 hhJW_St)
  have ⟨hUTW_t0, _⟩ := tm_comp_ts mUW (TM2Spec.fst eTags eBN) inp hUW_ts.1 hUW_ts.2 (le_trans (fst_t hUW_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (fst_s hUW_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUW_L_T (le_trans hUWT_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hUTW_s0⟩ := tm_comp_ts mUW (TM2Spec.fst eTags eBN) inp hUW_ts.1 hUW_ts.2 (le_trans (fst_t hUW_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (fst_s hUW_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUW_L_S (le_trans hUWT_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hUBW_t0, _⟩ := tm_comp_ts mUW (TM2Spec.snd eTags eBN) inp hUW_ts.1 hUW_ts.2 (le_trans (snd_t hUW_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hUW_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUW_L_T (le_trans hUBW_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hUBW_s0⟩ := tm_comp_ts mUW (TM2Spec.snd eTags eBN) inp hUW_ts.1 hUW_ts.2 (le_trans (snd_t hUW_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hUW_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUW_L_S (le_trans hUBW_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hVBW_t0, _⟩ := tm_comp_ts mVW (TM2Spec.snd eTags eBN) inp hVW_ts.1 hVW_ts.2 (le_trans (snd_t hVW_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hVW_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hVW_L_T (le_trans hVBW_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hVBW_s0⟩ := tm_comp_ts mVW (TM2Spec.snd eTags eBN) inp hVW_ts.1 hVW_ts.2 (le_trans (snd_t hVW_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hVW_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hVW_L_S (le_trans hVBW_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hUTU_t0, _⟩ := tm_comp_ts mUU (TM2Spec.fst eTags eBN) inp hUU_ts.1 hUU_ts.2 (le_trans (fst_t hUU_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (fst_s hUU_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUU_L_T (le_trans hUUT_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hUTU_s0⟩ := tm_comp_ts mUU (TM2Spec.fst eTags eBN) inp hUU_ts.1 hUU_ts.2 (le_trans (fst_t hUU_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (fst_s hUU_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUU_L_S (le_trans hUUT_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hUBU_t0, _⟩ := tm_comp_ts mUU (TM2Spec.snd eTags eBN) inp hUU_ts.1 hUU_ts.2 (le_trans (snd_t hUU_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hUU_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUU_L_T (le_trans hUBU_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hUBU_s0⟩ := tm_comp_ts mUU (TM2Spec.snd eTags eBN) inp hUU_ts.1 hUU_ts.2 (le_trans (snd_t hUU_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hUU_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hUU_L_S (le_trans hUBU_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hVBU_t0, _⟩ := tm_comp_ts mVU (TM2Spec.snd eTags eBN) inp hVU_ts.1 hVU_ts.2 (le_trans (snd_t hVU_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hVU_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hVU_L_T (le_trans hVBU_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hVBU_s0⟩ := tm_comp_ts mVU (TM2Spec.snd eTags eBN) inp hVU_ts.1 hVU_ts.2 (le_trans (snd_t hVU_L_T) (by omega) : _ ≤ 9000 * Ttot) (le_trans (snd_s hVU_L_S) (by omega) : _ ≤ 7000 * Stot) hInL hVU_L_S (le_trans hVBU_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  -- `mQ`, `mAllTags`, `mAlphas`:
  have hCpQ_ts : tmCpQ.timeOf cp ≤ 2 * (C0 * W) ∧ tmCpQ.spaceOf cp ≤ 2 * (C0 * W) := by
    have h0 := hCq cp trivial; dsimp only at h0
    have h1 : Cq * ((convParamsEnc cp).length + 1) ≤ 2 * (C0 * W) := by
      calc _ ≤ C0 * (2 * W) := Nat.mul_le_mul hCq_le (by omega)
        _ = 2 * (C0 * W) := by ring
    exact ⟨le_trans h0.1 h1, le_trans h0.2.1 h1⟩
  have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts mCp tmCpQ inp hCp_t0 hCp_s0 hCpQ_ts.1 hCpQ_ts.2 hInL hCpL hQL
  have ⟨hATP_t, _, hATP_oT⟩ := tm_pair_ts mUTW mUTU inp hUTW_t0 hUTW_s0 hUTU_t0 hUTU_s0 hInL
    (le_trans hUWT_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
    (le_trans hUUT_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hATP_s, hATP_oS⟩ := tm_pair_ts mUTW mUTU inp hUTW_t0 hUTW_s0 hUTU_t0 hUTU_s0 hInL
    (le_trans hUWT_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
    (le_trans hUUT_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have hApp_ts : (tmListAppend (listBitEnc natEnc)).timeOf (uW.1, uU.1) ≤ 7000 * (C0 * Ttot) ∧
      (tmListAppend (listBitEnc natEnc)).spaceOf (uW.1, uU.1) ≤ 7000 * (C0 * Stot) := by
    have h0 := hCapp (uW.1, uU.1) trivial; dsimp only at h0
    have hlenT : (pairBitEnc (listBitEnc (listBitEnc natEnc)) (listBitEnc (listBitEnc natEnc)) (uW.1, uU.1)).length + 1 ≤ 7000 * Ttot := by
      rw [pairBitEnc_length]; dsimp only
      have : (listBitEnc (listBitEnc natEnc) uW.1).length ≤ 2000 * Ttot := le_trans hUWT_o (Nat.mul_le_mul_left 2000 hhJW_T)
      have : (listBitEnc (listBitEnc natEnc) uU.1).length ≤ 2000 * Ttot := le_trans hUUT_o (Nat.mul_le_mul_left 2000 hhJW_T)
      omega
    have hlenS : (pairBitEnc (listBitEnc (listBitEnc natEnc)) (listBitEnc (listBitEnc natEnc)) (uW.1, uU.1)).length + 1 ≤ 7000 * Stot := by
      rw [pairBitEnc_length]; dsimp only
      have : (listBitEnc (listBitEnc natEnc) uW.1).length ≤ 2000 * Stot := le_trans hUWT_o (Nat.mul_le_mul_left 2000 hhJW_St)
      have : (listBitEnc (listBitEnc natEnc) uU.1).length ≤ 2000 * Stot := le_trans hUUT_o (Nat.mul_le_mul_left 2000 hhJW_St)
      omega
    have h1 : Capp * (7000 * Ttot) ≤ 7000 * (C0 * Ttot) := by
      calc _ = 7000 * (Capp * Ttot) := by ring
        _ ≤ 7000 * (C0 * Ttot) := Nat.mul_le_mul_left 7000 (Nat.mul_le_mul_right Ttot hCapp_le)
    have h2 : Capp * (7000 * Stot) ≤ 7000 * (C0 * Stot) := by
      calc _ = 7000 * (Capp * Stot) := by ring
        _ ≤ 7000 * (C0 * Stot) := Nat.mul_le_mul_left 7000 (Nat.mul_le_mul_right Stot hCapp_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp hlenT) h1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp hlenS) h2)⟩
  have ⟨hAllT_t, _⟩ := tm_comp_ts (TM2Spec.pair mUTW mUTU) (tmListAppend (listBitEnc natEnc)) inp hATP_t hATP_s
    hApp_ts.1 hApp_ts.2 hInL hATP_oT (le_trans hAllT_o (Nat.mul_le_mul_left 4000 hhJW_T) : _ ≤ 4000 * Ttot)
  have ⟨_, hAllT_s⟩ := tm_comp_ts (TM2Spec.pair mUTW mUTU) (tmListAppend (listBitEnc natEnc)) inp hATP_t hATP_s
    hApp_ts.1 hApp_ts.2 hInL hATP_oS (le_trans hAllT_o (Nat.mul_le_mul_left 4000 hhJW_St) : _ ≤ 4000 * Stot)
  have ⟨hQAT_t, _, hQAT_oT⟩ := tm_pair_ts mQ mAllTags inp hQ_t0 hQ_s0 hAllT_t hAllT_s hInL hQL
    (le_trans hAllT_o (Nat.mul_le_mul_left 4000 hhJW_T) : _ ≤ 4000 * Ttot)
  have ⟨_, hQAT_s, hQAT_oS⟩ := tm_pair_ts mQ mAllTags inp hQ_t0 hQ_s0 hAllT_t hAllT_s hInL hQL
    (le_trans hAllT_o (Nat.mul_le_mul_left 4000 hhJW_St) : _ ≤ 4000 * Stot)
  have ⟨hAl_t0, _⟩ := tm_comp_ts (TM2Spec.pair mQ mAllTags) tmDyadicCollectAlphas inp hQAT_t hQAT_s hAl_t hAl_s hInL hQAT_oT
    (le_trans hAl_o (Nat.mul_le_mul_left 300 hhJW_T) : _ ≤ 300 * Ttot)
  have ⟨_, hAl_s0⟩ := tm_comp_ts (TM2Spec.pair mQ mAllTags) tmDyadicCollectAlphas inp hQAT_t hQAT_s hAl_t hAl_s hInL hQAT_oS
    (le_trans hAl_o (Nat.mul_le_mul_left 300 hhJW_St) : _ ≤ 300 * Stot)
  -- Final nested pairs: `((mAlphas, (mUBW, mVBW)), (mUBU, mVBU))`:
  have ⟨hW_t, _, hW_oT⟩ := tm_pair_ts mUBW mVBW inp hUBW_t0 hUBW_s0 hVBW_t0 hVBW_s0 hInL
    (le_trans hUBW_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
    (le_trans hVBW_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hW_s, hW_oS⟩ := tm_pair_ts mUBW mVBW inp hUBW_t0 hUBW_s0 hVBW_t0 hVBW_s0 hInL
    (le_trans hUBW_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
    (le_trans hVBW_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hU_t, _, hU_oT⟩ := tm_pair_ts mUBU mVBU inp hUBU_t0 hUBU_s0 hVBU_t0 hVBU_s0 hInL
    (le_trans hUBU_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
    (le_trans hVBU_o (Nat.mul_le_mul_left 2000 hhJW_T) : _ ≤ 2000 * Ttot)
  have ⟨_, hU_s, hU_oS⟩ := tm_pair_ts mUBU mVBU inp hUBU_t0 hUBU_s0 hVBU_t0 hVBU_s0 hInL
    (le_trans hUBU_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
    (le_trans hVBU_o (Nat.mul_le_mul_left 2000 hhJW_St) : _ ≤ 2000 * Stot)
  have ⟨hAW_t, _, hAW_oT⟩ := tm_pair_ts mAlphas (TM2Spec.pair mUBW mVBW) inp hAl_t0 hAl_s0 hW_t hW_s hInL
    (le_trans hAl_o (Nat.mul_le_mul_left 300 hhJW_T) : _ ≤ 300 * Ttot) hW_oT
  have ⟨_, hAW_s, hAW_oS⟩ := tm_pair_ts mAlphas (TM2Spec.pair mUBW mVBW) inp hAl_t0 hAl_s0 hW_t hW_s hInL
    (le_trans hAl_o (Nat.mul_le_mul_left 300 hhJW_St) : _ ≤ 300 * Stot) hW_oS
  have ⟨hAll_t, _, _⟩ := tm_pair_ts (TM2Spec.pair mAlphas (TM2Spec.pair mUBW mVBW)) (TM2Spec.pair mUBU mVBU) inp
    hAW_t hAW_s hU_t hU_s hInL hAW_oT hU_oT
  have ⟨_, hAll_s, _⟩ := tm_pair_ts (TM2Spec.pair mAlphas (TM2Spec.pair mUBW mVBW)) (TM2Spec.pair mUBU mVBU) inp
    hAW_t hAW_s hU_t hU_s hInL hAW_oS hU_oS
  have hEqT : (tmH3DyadicStage1 M).timeOf inp =
      (TM2Spec.pair (TM2Spec.pair mAlphas (TM2Spec.pair mUBW mVBW)) (TM2Spec.pair mUBU mVBU)).timeOf inp := by
    unfold tmH3DyadicStage1; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmH3DyadicStage1 M).spaceOf inp =
      (TM2Spec.pair (TM2Spec.pair mAlphas (TM2Spec.pair mUBW mVBW)) (TM2Spec.pair mUBU mVBU)).spaceOf inp := by
    unfold tmH3DyadicStage1; exact tmSpecCongr_spaceOf _ _ inp
  have hCW_T : C0 * W ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hW_T
  have hCW_S : C0 * W ≤ C0 * Stot := Nat.mul_le_mul_left C0 hW_St
  have hE1 : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
  have hnd_all : ∀ nd ∈ uW.2 ++ vW.2 ++ uU.2 ++ vU.2, nd.length = h ∧ ∀ u ∈ nd, u.length ≤ rho3 ∧
      ∀ p ∈ u, (natEnc p.1).length ≤ 24 * W ∧ (fxComplexEnc p.2).length ≤ 12 * W + 18 := by
    intro nd hnd
    rcases List.mem_append.mp hnd with h1 | h4
    · rcases List.mem_append.mp h1 with h2 | h3
      · rcases List.mem_append.mp h2 with ha | hb
        · exact hUWB.2.2.2.2.2.1 nd ha
        · exact hVWB.2.2.2.2.2.1 nd hb
      · exact hUUB.2.2.2.2.2.1 nd h3
    · exact hVUB.2.2.2.2.2.1 nd h4
  dsimp only; rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 10 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 10 * C0 * Stot; omega),
    halphas_pw, halphas_lt, halphas_cov,
    hUWB.2.2.2.2.1, hVWB.2.2.2.2.1, hUUB.2.2.2.2.1, hVUB.2.2.2.2.1,
    hnd_all, hOut_o⟩

end PrimeFinTM2.TM2.CompressedConvolution

