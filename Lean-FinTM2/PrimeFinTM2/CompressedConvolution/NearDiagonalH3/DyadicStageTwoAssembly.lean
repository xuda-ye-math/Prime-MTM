import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicStageTwoMachines

/-!
# Top-Level `TM2Spec` Dyadic Stage 2 (`tmDyadicStage2`)

Completes the fast `TM2Spec` implementation of the Harvey–H₃ dyadic Stage 2 transform on top of
`tmDyadicLevelPassFast` (`DyadicStageTwoMachines.lean`):

1. `tmDyadicAlphaLevelsFast M`: folds `tmDyadicLevelPassFast M` across `ℓ ∈ List.range e` via
   `tmListFoldl` + `tmFxAddLists`, in time
   `O(e * dyadicMaxLevelMulTime M Q e B3 + e * (e + 1) * (h * Q * W + h * M(2 * e + 2)))`
   and working space `O(dyadicMaxLevelMulSpace M Q e B3 + h * Q * W + M(2 * e + 2) * maxPushCount)`.
2. `tmDyadicNodeRows M`: folds over `α ∈ alphas` calling `tmStage2BuildUForAlpha`, `tmStage2BuildV01`,
   `tmDyadicAlphaLevelsFast M`, `tmFxAddLists`, then chunks to `2 * h` rows of length `2 * Q`.
3. `tmDyadicStage2 M`: zips `(uByNode, vByNode)`, maps `tmDyadicNodeRows M` across `J` nodes,
   flattens, transposes `(J, 2 * h) ↦ (2 * h, J)` via `tmFloydTransposeTyped`, and chunks to
   `2 * h` matrices of shape `J × (2 * Q)`. Proves `dyadicStage2FastFn_eq : dyadicStage2FastFn = dyadicStage2Fn`,
   connecting directly to `dyadic_stage123_exact` (`DyadicSpecification.lean`)!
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
  tmListScanMap tmListFlatten tmReplicate tmListSlice tmListRev tmZipList tmFxAddLists
  tmFloydTransposeTyped tmListFoldl tmListMap

private lemma fxComplexEnc_zero_len : (fxComplexEnc (0, 0)).length = 5 := by
  dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl

private lemma listBitEnc_cons {α : Type} (ea : α → List Bool) (x : α) (xs : List α) :
    (listBitEnc ea (x :: xs)).length = 2 * (ea x).length + 2 + (listBitEnc ea xs).length := by
  simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]

private lemma fst_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.fst ea eb).timeOf p ≤ 4 * (pairBitEnc ea eb p).length + 10 := by
  rw [tm2Spec_fst_timeOf, pairBitEnc_length]; omega

private lemma fst_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.fst ea eb).spaceOf p ≤ 2 * (pairBitEnc ea eb p).length + 3 := by
  rw [tm2Spec_fst_spaceOf, pairBitEnc_length]; omega

private lemma snd_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.snd ea eb).timeOf p ≤ 4 * (pairBitEnc ea eb p).length + 10 := by
  rw [tm2Spec_snd_timeOf, pairBitEnc_length]; omega

private lemma snd_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.snd ea eb).spaceOf p ≤ 3 * (pairBitEnc ea eb p).length + 3 := by
  rw [tm2Spec_snd_spaceOf, pairBitEnc_length]; omega

private lemma fst_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).timeOf p ≤ 4 * L + 10 := by
  have := fst_timeOf_le ea eb p; omega

private lemma fst_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).spaceOf p ≤ 2 * L + 3 := by
  have := fst_spaceOf_le ea eb p; omega

private lemma snd_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).timeOf p ≤ 4 * L + 10 := by
  have := snd_timeOf_le ea eb p; omega

private lemma snd_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).spaceOf p ≤ 3 * L + 3 := by
  have := snd_spaceOf_le ea eb p; omega

private lemma convParamsEnc_ge_W1_Q (cp : ConvParams) :
    (natEnc (cpW1 cp)).length + (natEnc (cpQ cp)).length ≤ (convParamsEnc cp).length := by
  dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpW1, cpQ]
  simp only [pairBitEnc_length]; omega

private lemma listBitEnc_fxComplex_le {xs : List FxComplex} {W : ℕ}
    (h : ∀ z ∈ xs, (fxComplexEnc z).length ≤ W) :
    (listBitEnc fxComplexEnc xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons z tl ih =>
    have hz := h z List.mem_cons_self
    have htl := ih (fun w hw => h w (List.mem_cons_of_mem z hw))
    simp only [listBitEnc_cons, List.length_cons]
    have : (tl.length + 1) * (2 * W + 2) = tl.length * (2 * W + 2) + (2 * W + 2) := by ring
    omega

private lemma listBitEnc_bound_le {α : Type} (ea : α → List Bool) {xs : List α} {W : ℕ}
    (h : ∀ x ∈ xs, (ea x).length ≤ W) :
    (listBitEnc ea xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x tl ih =>
    have hx := h x List.mem_cons_self
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [listBitEnc_cons, List.length_cons]
    have : (tl.length + 1) * (2 * W + 2) = tl.length * (2 * W + 2) + (2 * W + 2) := by ring
    omega

private lemma fxComplexEnc_len_of_natAbs_le {z : FxComplex} {M : ℕ}
    (h1 : z.1.natAbs ≤ M) (h2 : z.2.natAbs ≤ M) :
    (fxComplexEnc z).length ≤ 3 * (natEnc M).length + 5 := by
  have hs1 : (natEnc z.1.natAbs).length ≤ (natEnc M).length := by
    rw [natEnc_length, natEnc_length]; exact Nat.size_le_size h1
  have hs2 : (natEnc z.2.natAbs).length ≤ (natEnc M).length := by
    rw [natEnc_length, natEnc_length]; exact Nat.size_le_size h2
  dsimp only [fxComplexEnc]
  rw [pairBitEnc_length, intBitEnc_length, intBitEnc_length]
  omega

private lemma fxAddLists_natAbs_le {xs ys : List FxComplex} {M1 M2 : ℕ}
    (h1 : ∀ z ∈ xs, z.1.natAbs ≤ M1 ∧ z.2.natAbs ≤ M1)
    (h2 : ∀ z ∈ ys, z.1.natAbs ≤ M2 ∧ z.2.natAbs ≤ M2) :
    ∀ z ∈ fxAddLists (xs, ys), z.1.natAbs ≤ M1 + M2 ∧ z.2.natAbs ≤ M1 + M2 := by
  intro z hz
  unfold fxAddLists at hz
  rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
  have h1p := h1 p.1 (List.of_mem_zip hp).1
  have h2p := h2 p.2 (List.of_mem_zip hp).2
  exact ⟨le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h1p.1 h2p.1),
         le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h1p.2 h2p.2)⟩

/-! ## Section 1: Max-Level Mul Complexity & Fast Function Equivalence -/

/-- Worst-case per-level Kronecker polynomial multiplication time across `ℓ ∈ Finset.range e`. -/
def dyadicMaxLevelMulTime
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (Q e B3 : ℕ) : ℕ :=
  (Finset.range e).sup (fun ℓ => 2 ^ ℓ * mulTimeBound M (8 * Q * 2 ^ (e - 1 - ℓ) * B3))

/-- Worst-case per-level Kronecker polynomial multiplication space across `ℓ ∈ Finset.range e`. -/
def dyadicMaxLevelMulSpace
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (Q e B3 : ℕ) : ℕ :=
  (Finset.range e).sup (fun ℓ => mulTimeBound M (8 * Q * 2 ^ (e - 1 - ℓ) * B3) * maxPushCount M.tm)

lemma dyadicMaxLevelMulTime_ge
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {Q e B3 ℓ : ℕ} (hℓ : ℓ < e) :
    2 ^ ℓ * mulTimeBound M (8 * Q * 2 ^ (e - 1 - ℓ) * B3) ≤ dyadicMaxLevelMulTime M Q e B3 :=
  Finset.le_sup (f := fun ℓ => 2 ^ ℓ * mulTimeBound M (8 * Q * 2 ^ (e - 1 - ℓ) * B3))
    (Finset.mem_range.mpr hℓ)

lemma dyadicMaxLevelMulSpace_ge
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    {Q e B3 ℓ : ℕ} (hℓ : ℓ < e) :
    mulTimeBound M (8 * Q * 2 ^ (e - 1 - ℓ) * B3) * maxPushCount M.tm ≤
      dyadicMaxLevelMulSpace M Q e B3 :=
  Finset.le_sup (f := fun ℓ => mulTimeBound M (8 * Q * 2 ^ (e - 1 - ℓ) * B3) * maxPushCount M.tm)
    (Finset.mem_range.mpr hℓ)

/-- Fast single-`α` fold across all `e` dyadic levels using `dyadicLevelPassFastFn`. -/
def dyadicAlphaLevelsFastFn (B B3 Q e : ℕ)
    (U_list V0_list V1_list : List (List FxComplex)) : List FxComplex :=
  (List.range e).foldl
    (fun acc ℓ => fxAddLists (acc, dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ))
    (List.replicate (4 * Q * 2 ^ e) (0, 0))

/-- Fast single-node flat Stage 2 accumulator using `dyadicAlphaLevelsFastFn`. -/
def dyadicNodeFlatFastFn (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uNode vNode : List NodePairs) : List FxComplex :=
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp
  let R2 := cpR2 cp; let P_f2 := cpPf2 cp; let B := cpB cp; let B3 := cpB3 cp
  alphas.foldl (fun acc α =>
    let U_list := uNode.map (stage2BuildUForAlpha Q α)
    let vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((P_f2, t), α))
    let V01 := vNode.map (stage2BuildV01 vctx)
    let V0_list := V01.map Prod.fst
    let V1_list := V01.map Prod.snd
    fxAddLists (acc, dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list))
    (List.replicate (4 * Q * 2 ^ e) (0, 0))

def dyadicNodeRowsFastFn (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uNode vNode : List NodePairs) : List (List FxComplex) :=
  chunkExactFast (2 * 2 ^ e) (2 * cpQ cp) (dyadicNodeFlatFastFn cp e t alphas uNode vNode)

/-- Fast full dyadic Stage 2 across all `J` nodes, matching `dyadicStage2Fn`. -/
def dyadicStage2FastFn (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uByNode vByNode : List (List NodePairs)) : List (List (List FxComplex)) :=
  let J := cpJ cp
  let twoH := 2 * 2 ^ e
  let rowsByNode := (uByNode.zip vByNode).map fun uv => dyadicNodeRowsFastFn cp e t alphas uv.1 uv.2
  let transposed := matTransposeD [] J twoH rowsByNode.flatten
  chunkExactFast twoH J transposed

lemma dyadicAlphaLevelsFastFn_eq (B B3 Q e : ℕ)
    (U_list V0_list V1_list : List (List FxComplex))
    (_he : 1 ≤ e) (hUL : U_list.length = 2 ^ e) (hV0L : V0_list.length = 2 ^ e)
    (hV1L : V1_list.length = 2 ^ e) :
    dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list =
      dyadicAlphaLevelsFn B B3 Q e U_list V0_list V1_list := by
  unfold dyadicAlphaLevelsFastFn dyadicAlphaLevelsFn
  have hgen : ∀ (ls : List ℕ) (init : List FxComplex), (∀ ℓ ∈ ls, ℓ < e) →
      ls.foldl (fun acc ℓ => fxAddLists (acc, dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ)) init =
      ls.foldl (fun acc ℓ => fxAddLists (acc, dyadicLevelPassFn B B3 Q e U_list V0_list V1_list ℓ)) init := by
    intro ls; induction ls with
    | nil => intro _ _; rfl
    | cons ℓ rest ih =>
      intro init hls
      simp only [List.foldl_cons]
      rw [dyadicLevelPassFastFn_eq B B3 Q e U_list V0_list V1_list hUL hV0L hV1L ℓ (hls ℓ List.mem_cons_self)]
      exact ih _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
  exact hgen (List.range e) _ (fun ℓ hℓ => List.mem_range.mp hℓ)

lemma dyadicNodeFlatFastFn_eq (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uNode vNode : List NodePairs) (he : 1 ≤ e)
    (huL : uNode.length = 2 ^ e) (hvL : vNode.length = 2 ^ e) :
    dyadicNodeFlatFastFn cp e t alphas uNode vNode =
      dyadicNodeFlatFn cp e t alphas uNode vNode := by
  unfold dyadicNodeFlatFastFn dyadicNodeFlatFn
  have hgen : ∀ (as : List ℕ) (init : List FxComplex),
      as.foldl (fun acc α =>
        let U_list := uNode.map (stage2BuildUForAlpha (cpQ cp) α)
        let vctx : Stage2VCtx := (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))
        let V01 := vNode.map (stage2BuildV01 vctx)
        fxAddLists (acc, dyadicAlphaLevelsFastFn (cpB cp) (cpB3 cp) (cpQ cp) e U_list (V01.map Prod.fst) (V01.map Prod.snd))) init =
      as.foldl (fun acc α =>
        let U_list := uNode.map (stage2BuildUForAlpha (cpQ cp) α)
        let vctx : Stage2VCtx := (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))
        let V01 := vNode.map (stage2BuildV01 vctx)
        fxAddLists (acc, dyadicAlphaLevelsFn (cpB cp) (cpB3 cp) (cpQ cp) e U_list (V01.map Prod.fst) (V01.map Prod.snd))) init := by
    intro as; induction as with
    | nil => intro _; rfl
    | cons α rest ih =>
      intro init; simp only [List.foldl_cons]
      rw [dyadicAlphaLevelsFastFn_eq _ _ _ _ _ _ _ he (by simp [huL]) (by simp [hvL]) (by simp [hvL])]
      exact ih _
  exact hgen alphas _

lemma dyadicNodeRowsFastFn_eq (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uNode vNode : List NodePairs) (he : 1 ≤ e)
    (huL : uNode.length = 2 ^ e) (hvL : vNode.length = 2 ^ e) :
    dyadicNodeRowsFastFn cp e t alphas uNode vNode =
      dyadicNodeRowsFn cp e t alphas uNode vNode := by
  unfold dyadicNodeRowsFastFn dyadicNodeRowsFn
  rw [dyadicNodeFlatFastFn_eq cp e t alphas uNode vNode he huL hvL]

theorem dyadicStage2FastFn_eq (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
    (uByNode vByNode : List (List NodePairs)) (he : 1 ≤ e)
    (huL : ∀ u ∈ uByNode, u.length = 2 ^ e) (hvL : ∀ v ∈ vByNode, v.length = 2 ^ e) :
    dyadicStage2FastFn cp e t alphas uByNode vByNode =
      dyadicStage2Fn cp e t alphas uByNode vByNode := by
  unfold dyadicStage2FastFn dyadicStage2Fn
  dsimp only
  congr 2; congr 1
  refine List.map_congr_left fun uv huv => ?_
  have h1 := List.of_mem_zip huv
  exact dyadicNodeRowsFastFn_eq cp e t alphas uv.1 uv.2 he (huL uv.1 h1.1) (hvL uv.2 h1.2)

/-! ## Section 2: `tmDyadicAlphaLevelsFast` -/

abbrev DalFoldSt := DyadicLevelCtx × List FxComplex
abbrev dalFoldStEnc : DalFoldSt → List Bool :=
  pairBitEnc dyadicLevelCtxEnc (listBitEnc fxComplexEnc)

private def dalStepFn (q : DalFoldSt × ℕ) : DalFoldSt :=
  let ctx := q.1.1; let acc := q.1.2; let ℓ := q.2
  (ctx, fxAddLists (acc, dyadicLevelPassFastFn ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2 ℓ))

private noncomputable def tmDalStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc dalFoldStEnc natEnc) dalFoldStEnc dalStepFn :=
  let mSt := TM2Spec.fst dalFoldStEnc natEnc
  let mL := TM2Spec.snd dalFoldStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicLevelCtxEnc (listBitEnc fxComplexEnc))
  let mAcc := TM2Spec.comp mSt (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc))
  let mPass := TM2Spec.comp (TM2Spec.pair mCtx mL) (tmDyadicLevelPassFast M)
  let mSum := TM2Spec.comp (TM2Spec.pair mAcc mPass) tmFxAddLists
  tmSpecCongr (TM2Spec.pair mCtx mSum) (fun _ => rfl)

attribute [irreducible] tmDalStep

private lemma tmDalStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex))
      (acc : List FxComplex) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (listBitEnc fxComplexEnc acc).length ≤ 30 * (2 ^ e * Q * W) →
      (listBitEnc fxComplexEnc (fxAddLists (acc, dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ))).length ≤
        30 * (2 ^ e * Q * W) →
      let ctx : DyadicLevelCtx := (((B, B3), (Q, e)), (U_list, (V0_list, V1_list)))
      let h := 2 ^ e
      let S := h * Q * W
      (tmDalStep M).timeOf ((ctx, acc), ℓ) ≤
        C * (dyadicMaxLevelMulTime M Q e B3 + (e + 1) * (S + h * mulTimeBound M (2 * e + 2))) ∧
      (tmDalStep M).spaceOf ((ctx, acc), ℓ) ≤
        C * (dyadicMaxLevelMulSpace M Q e B3 + S + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) := by
  obtain ⟨Clp, hClp⟩ := tmDyadicLevelPassFast_bounds M
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmFxAddLists
  set C0 := Clp + Cadd + 20
  have hClp_le : Clp ≤ C0 := by dsimp only [C0]; omega
  have hCadd_le : Cadd ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 6 * C0, fun B B3 Q e ℓ U_list V0_list V1_list acc W hB3 hQ he hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok hAccL hSumL => ?_⟩
  set ctx : DyadicLevelCtx := (((B, B3), (Q, e)), (U_list, (V0_list, V1_list)))
  set st : DalFoldSt := (ctx, acc)
  set inp : DalFoldSt × ℕ := (st, ℓ)
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set S := h * Q * W
  set TmM := dyadicMaxLevelMulTime M Q e B3
  set SmM := dyadicMaxLevelMulSpace M Q e B3
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := TmM + (e + 1) * (S + h * TmE)
  set Stot := SmM + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 10 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := le_trans hW10 hW_S
  have hS_T : S ≤ Ttot := by
    have h1 : S ≤ S + h * TmE := Nat.le_add_right _ _
    have h2 : S + h * TmE ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
    dsimp only [Ttot]; omega
  have hS_St : S ≤ Stot := by dsimp only [Stot]; omega
  have hC0S_T : C0 * S ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hS_T
  have hC0S_St : C0 * S ≤ C0 * Stot := Nat.mul_le_mul_left C0 hS_St
  have hS_C0T : S ≤ C0 * Ttot := le_trans hS_T (Nat.le_mul_of_pos_left _ h1_C0)
  have hS_C0St : S ≤ C0 * Stot := le_trans hS_St (Nat.le_mul_of_pos_left _ h1_C0)
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hQL := hEncLe Q (by nlinarith only [hQ, hh_pos])
  have hEL := hEncLe e (by have : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self; nlinarith only [hQ, hh_pos, this])
  have hLL := hEncLe ℓ (by have : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self; nlinarith only [hQ, hh_pos, hℓ, this])
  have hListEnc : ∀ (ls : List (List FxComplex)), ls.length = h →
      (∀ p ∈ ls, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc ls).length ≤ 9 * S := by
    intro ls hl hok; set QW := Q * W
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := ls) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hl] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    calc _ ≤ h * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S, QW]; ring
  have hUE := hListEnc U_list hUL hU_ok
  have hV0E := hListEnc V0_list hV0L hV0_ok
  have hV1E := hListEnc V1_list hV1L hV1_ok
  have hCtxL : (dyadicLevelCtxEnc ctx).length ≤ 70 * S := by
    dsimp only [dyadicLevelCtxEnc, ctx, dyadicTripleEnc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hStL : (dalFoldStEnc st).length ≤ 200 * S := by
    dsimp only [dalFoldStEnc, st]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc dalFoldStEnc natEnc inp).length ≤ 420 * S := by
    rw [pairBitEnc_length]; dsimp only [inp]; omega
  -- Level pass bounds:
  have hLP := hClp B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  dsimp only at hLP
  set pass := dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ
  have hLP_t : (tmDyadicLevelPassFast M).timeOf (ctx, ℓ) ≤ C0 * Ttot := by
    have h1 : 2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) ≤ TmM := dyadicMaxLevelMulTime_ge M hℓ
    have h2 : 2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) + (e + 1) * (S + h * TmE) ≤ Ttot := by dsimp only [Ttot]; omega
    exact le_trans hLP.1 (Nat.mul_le_mul hClp_le h2)
  have hLP_s : (tmDyadicLevelPassFast M).spaceOf (ctx, ℓ) ≤ C0 * Stot := by
    have h1 : mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm ≤ SmM := dyadicMaxLevelMulSpace_ge M hℓ
    have h2 : mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm + S + SmE ≤ Stot := by dsimp only [Stot]; omega
    exact le_trans hLP.2.1 (Nat.mul_le_mul hClp_le h2)
  have hPassL : (listBitEnc fxComplexEnc pass).length ≤ 30 * S := by
    convert hLP.2.2.2.1 using 1; dsimp only [S, h]; ring
  -- Sub-machine bounds:
  let mSt := TM2Spec.fst dalFoldStEnc natEnc
  let mL := TM2Spec.snd dalFoldStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicLevelCtxEnc (listBitEnc fxComplexEnc))
  let mAcc := TM2Spec.comp mSt (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc))
  let mPass := TM2Spec.comp (TM2Spec.pair mCtx mL) (tmDyadicLevelPassFast M)
  let mSum := TM2Spec.comp (TM2Spec.pair mAcc mPass) tmFxAddLists
  have hSt_t : mSt.timeOf inp ≤ 2000 * S := le_trans (fst_t hInL) (by omega)
  have hSt_s : mSt.spaceOf inp ≤ 1500 * S := le_trans (fst_s hInL) (by omega)
  have hL_t : mL.timeOf inp ≤ 2000 * S := le_trans (snd_t hInL) (by omega)
  have hL_s : mL.spaceOf inp ≤ 1500 * S := le_trans (snd_s hInL) (by omega)
  have ⟨hCtx_t, hCtx_s⟩ := tm_comp_ts mSt (TM2Spec.fst dyadicLevelCtxEnc (listBitEnc fxComplexEnc)) inp hSt_t hSt_s
    (le_trans (fst_t hStL) (by omega) : _ ≤ 1000 * S)
    (le_trans (fst_s hStL) (by omega) : _ ≤ 800 * S) hInL hStL hCtxL
  have ⟨hAcc_t, hAcc_s⟩ := tm_comp_ts mSt (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc)) inp hSt_t hSt_s
    (le_trans (snd_t hStL) (by omega) : _ ≤ 1000 * S)
    (le_trans (snd_s hStL) (by omega) : _ ≤ 800 * S) hInL hStL hAccL
  have hCtx_t' : mCtx.timeOf inp ≤ 10000 * S := le_trans hCtx_t (by omega)
  have hCtx_s' : mCtx.spaceOf inp ≤ 5000 * S := le_trans hCtx_s (by omega)
  have hAcc_t' : mAcc.timeOf inp ≤ 10000 * S := le_trans hAcc_t (by omega)
  have hAcc_s' : mAcc.spaceOf inp ≤ 5000 * S := le_trans hAcc_s (by omega)
  have ⟨hCL_t, hCL_s, hCL_o⟩ := tm_pair_ts mCtx mL inp hCtx_t' hCtx_s' hL_t hL_s hInL hCtxL hLL
  have ⟨hPass_t0, hPass_s0⟩ := tm_comp_ts (TM2Spec.pair mCtx mL) (tmDyadicLevelPassFast M) inp hCL_t hCL_s hLP_t hLP_s hInL hCL_o hPassL
  have hPass_t : mPass.timeOf inp ≤ 10 ^ 5 * C0 * Ttot := by
    have : 10 ^ 5 * C0 * Ttot = 10 ^ 5 * (C0 * Ttot) := by ring
    exact le_trans hPass_t0 (by omega)
  have hPass_s : mPass.spaceOf inp ≤ 10 ^ 5 * C0 * Stot := by
    have : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
    exact le_trans hPass_s0 (by omega)
  have ⟨hAP_t, hAP_s, hAP_o⟩ := tm_pair_ts mAcc mPass inp hAcc_t' hAcc_s' hPass_t hPass_s hInL hAccL hPassL
  have hAdd_ts : tmFxAddLists.timeOf (acc, pass) ≤ 100 * C0 * S ∧ tmFxAddLists.spaceOf (acc, pass) ≤ 100 * C0 * S := by
    have h0 := hCadd (acc, pass) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (acc, pass)).length + 1 ≤ 100 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * (100 * S) ≤ 100 * C0 * S := by
      calc Cadd * (100 * S) = (100 * Cadd) * S := by ring
        _ ≤ (100 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 hCadd_le)
        _ = 100 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2)⟩
  have ⟨hSum_t0, hSum_s0⟩ := tm_comp_ts (TM2Spec.pair mAcc mPass) tmFxAddLists inp hAP_t hAP_s hAdd_ts.1 hAdd_ts.2 hInL hAP_o hSumL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mSum inp hCtx_t' hCtx_s' hSum_t0 hSum_s0 hInL hCtxL hSumL
  have hE1 : 10 ^ 5 * C0 * Ttot = 10 ^ 5 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
  have hE3 : 100 * C0 * S = 100 * (C0 * S) := by ring
  have hE4 : 10 ^ 6 * C0 * Ttot = 10 ^ 6 * (C0 * Ttot) := by ring
  have hE5 : 10 ^ 6 * C0 * Stot = 10 ^ 6 * (C0 * Stot) := by ring
  have hEqT : (tmDalStep M).timeOf inp = (TM2Spec.pair mCtx mSum).timeOf inp := by
    unfold tmDalStep; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmDalStep M).spaceOf inp = (TM2Spec.pair mCtx mSum).spaceOf inp := by
    unfold tmDalStep; exact tmSpecCongr_spaceOf _ _ inp
  dsimp only
  change (tmDalStep M).timeOf inp ≤ _ ∧ (tmDalStep M).spaceOf inp ≤ _
  rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 6 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 6 * C0 * Stot; omega)⟩

/-- `TM2Spec` for `dyadicAlphaLevelsFastFn` (summing all `e` dyadic levels for one `α`). -/
noncomputable def tmDyadicAlphaLevelsFast
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicLevelCtxEnc (listBitEnc fxComplexEnc)
      (fun ctx => dyadicAlphaLevelsFastFn ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2) :=
  let mHdr := TM2Spec.fst nat4Enc dyadicTripleEnc
  let mQe := TM2Spec.comp mHdr (TM2Spec.snd nat2Enc nat2Enc)
  let mQ := TM2Spec.comp mQe (TM2Spec.fst natEnc natEnc)
  let mE := TM2Spec.comp mQe (TM2Spec.snd natEnc natEnc)
  let mTwo := TM2Spec.const dyadicLevelCtxEnc natEnc 2
  let mEp2 := TM2Spec.comp (TM2Spec.pair mE mTwo) tmNatAdd
  let m4QH : TM2Spec dyadicLevelCtxEnc natEnc (fun ctx => 4 * ctx.1.2.1 * 2 ^ ctx.1.2.2) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL) (fun ctx => by
      dsimp only; rw [pow_add]; ring)
  let mZfx := TM2Spec.const dyadicLevelCtxEnc fxComplexEnc (0, 0)
  let mAcc0 := TM2Spec.comp (TM2Spec.pair m4QH mZfx) (tmReplicate fxComplexEnc)
  let mSt0 := TM2Spec.pair (TM2Spec.id dyadicLevelCtxEnc) mAcc0
  let mRng := TM2Spec.comp mE tmRange
  let mFold := TM2Spec.comp (TM2Spec.pair mSt0 mRng) (tmListFoldl dalFoldStEnc natEnc dalStepFn (tmDalStep M))
  tmSpecCongr (TM2Spec.comp mFold (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc))) (fun ctx => by
    have hgen : ∀ (ls : List ℕ) (acc : List FxComplex),
        (ls.foldl (fun s ℓ => dalStepFn (s, ℓ)) (ctx, acc)) =
        (ctx, ls.foldl (fun a ℓ => fxAddLists (a, dyadicLevelPassFastFn ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1 ctx.2.2.1 ctx.2.2.2 ℓ)) acc) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons ℓ rest ih => intro acc; simp only [List.foldl_cons, dalStepFn]; exact ih _
    dsimp only; rw [hgen]; rfl)

attribute [irreducible] tmDyadicAlphaLevelsFast

set_option maxHeartbeats 600000 in
/-- Complexity and exact output/entry bounds for `tmDyadicAlphaLevelsFast M`. -/
theorem tmDyadicAlphaLevelsFast_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + 3 * (natEnc e).length +
        (natEnc (8 * Q * 2 ^ e)).length + 120 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let ctx : DyadicLevelCtx := (((B, B3), (Q, e)), (U_list, (V0_list, V1_list)))
      let h := 2 ^ e
      let out := dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list
      (tmDyadicAlphaLevelsFast M).timeOf ctx ≤
        C * (e * dyadicMaxLevelMulTime M Q e B3 +
             e * (e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (tmDyadicAlphaLevelsFast M).spaceOf ctx ≤
        C * (dyadicMaxLevelMulSpace M Q e B3 +
             h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      out.length = 4 * Q * h ∧
      (listBitEnc fxComplexEnc out).length ≤ 30 * h * Q * W ∧
      (∀ z ∈ out, z.1.natAbs < 2 * e * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 * e * 2 ^ (3 * B3 + 24)) := by
  obtain ⟨Cst, hCst⟩ := tmDalStep_bounds M
  obtain ⟨Clp, hClp⟩ := tmDyadicLevelPassFast_bounds M
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  set C0 := Cst + Crep + Crng + 20
  have hCst_le : Cst ≤ C0 := by dsimp only [C0]; omega
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hCrng_le : Crng ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨3 * 10 ^ 8 * C0, fun B B3 Q e U_list V0_list V1_list W hB3 hQ he hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set ctx : DyadicLevelCtx := (((B, B3), (Q, e)), (U_list, (V0_list, V1_list)))
  set h := 2 ^ e
  set S := h * Q * W
  set TmM := dyadicMaxLevelMulTime M Q e B3
  set SmM := dyadicMaxLevelMulSpace M Q e B3
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Tstep := TmM + (e + 1) * (S + h * TmE)
  set Ttot := e * TmM + e * (e + 1) * (S + h * TmE)
  set Stot := SmM + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 10 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := le_trans hW10 hW_S
  have heTstep : e * Tstep = Ttot := by dsimp only [Tstep, Ttot]; ring
  have hS_Tstep : S ≤ Tstep := by
    have h1 : S ≤ S + h * TmE := Nat.le_add_right _ _
    have h2 : S + h * TmE ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
    dsimp only [Tstep]; omega
  have hS_T : S ≤ Ttot := le_trans hS_Tstep (by rw [← heTstep]; exact Nat.le_mul_of_pos_left _ he)
  have heS_T : e * S ≤ Ttot := by rw [← heTstep]; exact Nat.mul_le_mul_left e hS_Tstep
  have hS_St : S ≤ Stot := by dsimp only [Stot]; omega
  have hC0S_T : C0 * S ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hS_T
  have hC0S_St : C0 * S ≤ C0 * Stot := Nat.mul_le_mul_left C0 hS_St
  have hS_C0T : S ≤ C0 * Ttot := le_trans hS_T (Nat.le_mul_of_pos_left _ h1_C0)
  have hS_C0St : S ≤ C0 * Stot := le_trans hS_St (Nat.le_mul_of_pos_left _ h1_C0)
  have he_le_h : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self
  have he_W : e + 2 ≤ W := by
    have h1 : e + 1 ≤ (natEnc h).length := by
      dsimp only [h]; rw [natEnc_length]; by_contra hlt; exact lt_irrefl (2 ^ e) (Nat.size_le.mp (show (2 ^ e).size ≤ e by omega))
    have h2 : (natEnc h).length ≤ (natEnc (8 * Q * h)).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (by nlinarith only [hQ, hh_pos])
    omega
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hQL := hEncLe Q (by nlinarith only [hQ, hh_pos])
  have hEL := hEncLe e (by nlinarith only [hQ, hh_pos, he_le_h])
  have h2L : (natEnc 2).length ≤ W := by have : (2 : ℕ).size = 2 := rfl; rw [natEnc_length, this]; omega
  have hEp2L : (natEnc (e + 2)).length ≤ W := hEncLe (e + 2) (by nlinarith only [hQ, hh_pos, he_le_h])
  have h4QHL : (natEnc (4 * Q * h)).length ≤ W := hEncLe (4 * Q * h) (by nlinarith only [hQ, hh_pos])
  have hListEnc : ∀ (ls : List (List FxComplex)), ls.length = h →
      (∀ p ∈ ls, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc ls).length ≤ 9 * S := by
    intro ls hl hok; set QW := Q * W
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := ls) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hl] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    calc _ ≤ h * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S, QW]; ring
  have hUE := hListEnc U_list hUL hU_ok
  have hV0E := hListEnc V0_list hV0L hV0_ok
  have hV1E := hListEnc V1_list hV1L hV1_ok
  have hCtxL : (dyadicLevelCtxEnc ctx).length ≤ 70 * S := by
    dsimp only [dyadicLevelCtxEnc, ctx, dyadicTripleEnc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  -- Helper: any `FxComplex` with `natAbs ≤ 2 * e * 2^(3*B3 + 24)` has `fxComplexEnc.length ≤ W`!
  have hFxEncLeW : ∀ z : FxComplex, z.1.natAbs ≤ 2 * e * 2 ^ (3 * B3 + 24) →
      z.2.natAbs ≤ 2 * e * 2 ^ (3 * B3 + 24) → (fxComplexEnc z).length ≤ W := by
    intro z h1 h2
    have hsz : (natEnc (2 * e * 2 ^ (3 * B3 + 24))).length ≤ (natEnc e).length + 3 * B3 + 27 := by
      rw [natEnc_length, natEnc_length]
      have hlt : 2 * e * 2 ^ (3 * B3 + 24) < 2 ^ (e.size + 3 * B3 + 26) := by
        have he_lt : e < 2 ^ e.size := Nat.lt_size_self e
        calc 2 * e * 2 ^ (3 * B3 + 24) < 2 * 2 ^ e.size * 2 ^ (3 * B3 + 24) :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left he_lt (by decide)) (by positivity)
          _ = 2 ^ (e.size + 3 * B3 + 25) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ (e.size + 3 * B3 + 26) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.size_le.mpr hlt; omega
    have hle := fxComplexEnc_len_of_natAbs_le h1 h2
    omega
  -- Fold invariant over `List.range e`:
  set stepF : List FxComplex → ℕ → List FxComplex :=
    fun acc ℓ => fxAddLists (acc, dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ)
  set acc0 : List FxComplex := List.replicate (4 * Q * h) (0, 0)
  have hFoldEq : ∀ (k : ℕ), ((List.range e).take k).foldl (fun s ℓ => dalStepFn (s, ℓ)) (ctx, acc0) =
      (ctx, ((List.range e).take k).foldl stepF acc0) := by
    have hgen : ∀ (ls : List ℕ) (a : List FxComplex),
        ls.foldl (fun s ℓ => dalStepFn (s, ℓ)) (ctx, a) = (ctx, ls.foldl stepF a) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons ℓ rest ih => intro a; simp only [List.foldl_cons, dalStepFn, stepF]; exact ih _
    intro k; exact hgen _ _
  have hFoldInv : ∀ k ≤ e,
      let acc := ((List.range e).take k).foldl stepF acc0
      acc.length = 4 * Q * h ∧
      (∀ z ∈ acc, z.1.natAbs ≤ 2 * k * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs ≤ 2 * k * 2 ^ (3 * B3 + 24)) ∧
      (listBitEnc fxComplexEnc acc).length ≤ 30 * S := by
    intro k hk; induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, acc0, List.length_replicate, zero_mul, mul_zero]
      refine ⟨trivial, fun z hz => by rw [List.eq_of_mem_replicate hz]; simp, ?_⟩
      have h0 := listBitEnc_fxComplex_le (xs := List.replicate (4 * Q * h) (0, 0)) (W := 5)
        (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
      rw [List.length_replicate] at h0
      calc _ ≤ (4 * Q * h) * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
        _ = 16 * S := by dsimp only [S]; ring
        _ ≤ 30 * S := by omega
    | succ k ih =>
      have hk_lt : k < e := by omega
      have hih := ih (by omega)
      have htake : (List.range e).take (k + 1) = (List.range e).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp; exact hk_lt)]; simp
      set prev := ((List.range e).take k).foldl stepF acc0
      have hlp := hClp B B3 Q e k U_list V0_list V1_list W hB3 hQ he hk_lt (by dsimp only [h] at hW; omega) hUL hV0L hV1L hU_ok hV0_ok hV1_ok
      dsimp only at hlp
      have hnext_eq : ((List.range e).take (k + 1)).foldl stepF acc0 = stepF prev k := by
        rw [htake, List.foldl_append]; rfl
      rw [hnext_eq]
      have hlen : (stepF prev k).length = 4 * Q * h := by
        dsimp only [stepF]; rw [fxAddLists_length, hih.1, hlp.2.2.1, min_self]
      have hmem : ∀ z ∈ stepF prev k, z.1.natAbs ≤ 2 * (k + 1) * 2 ^ (3 * B3 + 24) ∧
          z.2.natAbs ≤ 2 * (k + 1) * 2 ^ (3 * B3 + 24) := by
        intro z hz
        have ha := fxAddLists_natAbs_le hih.2.1
          (fun w hw => ⟨le_of_lt (hlp.2.2.2.2 w hw).1, le_of_lt (hlp.2.2.2.2 w hw).2.1⟩) z hz
        have hrew : 2 * k * 2 ^ (3 * B3 + 24) + 2 * 2 ^ (3 * B3 + 24) = 2 * (k + 1) * 2 ^ (3 * B3 + 24) := by ring
        omega
      have henc : (listBitEnc fxComplexEnc (stepF prev k)).length ≤ 30 * S := by
        have h0 := listBitEnc_fxComplex_le (xs := stepF prev k) (W := W) fun z hz => by
          have hm := hmem z hz
          have hle : 2 * (k + 1) * 2 ^ (3 * B3 + 24) ≤ 2 * e * 2 ^ (3 * B3 + 24) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
          exact hFxEncLeW z (le_trans hm.1 hle) (le_trans hm.2 hle)
        rw [hlen] at h0
        calc _ ≤ (4 * Q * h) * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
          _ = 16 * S := by dsimp only [S]; ring
          _ ≤ 30 * S := by omega
      exact ⟨hlen, hmem, henc⟩
  have hOut_strict : ∀ z ∈ dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list,
      z.1.natAbs < 2 * e * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 * e * 2 ^ (3 * B3 + 24) := by
    have hgen : ∀ k ≤ e, 1 ≤ k →
        ∀ z ∈ ((List.range e).take k).foldl stepF acc0,
          z.1.natAbs < 2 * k * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 * k * 2 ^ (3 * B3 + 24) := by
      intro k hk hk1; induction k with
      | zero => omega
      | succ k ih =>
        have htake : (List.range e).take (k + 1) = (List.range e).take k ++ [k] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, List.foldl_append]; dsimp only [List.foldl_cons, List.foldl_nil, stepF]
        have hlp := hClp B B3 Q e k U_list V0_list V1_list W hB3 hQ he (by omega) (by dsimp only [h] at hW; omega) hUL hV0L hV1L hU_ok hV0_ok hV1_ok
        dsimp only at hlp
        have hprev := (hFoldInv k (by omega)).2.1
        intro z hz
        have hpow_pos : 1 ≤ 2 ^ (3 * B3 + 24) := Nat.one_le_two_pow
        have ha := fxAddLists_natAbs_le hprev
          (fun w hw => ⟨Nat.le_sub_one_of_lt (hlp.2.2.2.2 w hw).1, Nat.le_sub_one_of_lt (hlp.2.2.2.2 w hw).2.1⟩) z hz
        have hrew : 2 * k * 2 ^ (3 * B3 + 24) + 2 * 2 ^ (3 * B3 + 24) = 2 * (k + 1) * 2 ^ (3 * B3 + 24) := by ring
        omega
    have hfin := hgen e le_rfl he
    rw [List.take_of_length_le (by simp)] at hfin; exact hfin
  have hOut_fin := hFoldInv e le_rfl
  rw [List.take_of_length_le (by simp)] at hOut_fin
  -- Sub-machine bounds for `tmDyadicAlphaLevelsFast M`:
  let mHdr := TM2Spec.fst nat4Enc dyadicTripleEnc
  let mQe := TM2Spec.comp mHdr (TM2Spec.snd nat2Enc nat2Enc)
  let mQ := TM2Spec.comp mQe (TM2Spec.fst natEnc natEnc)
  let mE := TM2Spec.comp mQe (TM2Spec.snd natEnc natEnc)
  let mTwo := TM2Spec.const dyadicLevelCtxEnc natEnc 2
  let mEp2 := TM2Spec.comp (TM2Spec.pair mE mTwo) tmNatAdd
  let m4QH : TM2Spec dyadicLevelCtxEnc natEnc (fun c => 4 * c.1.2.1 * 2 ^ c.1.2.2) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL) (fun c => by dsimp only; rw [pow_add]; ring)
  let mZfx := TM2Spec.const dyadicLevelCtxEnc fxComplexEnc (0, 0)
  let mAcc0 := TM2Spec.comp (TM2Spec.pair m4QH mZfx) (tmReplicate fxComplexEnc)
  let mSt0 := TM2Spec.pair (TM2Spec.id dyadicLevelCtxEnc) mAcc0
  let mRng := TM2Spec.comp mE tmRange
  let mFold := TM2Spec.comp (TM2Spec.pair mSt0 mRng) (tmListFoldl dalFoldStEnc natEnc dalStepFn (tmDalStep M))
  have hHdrL : (nat4Enc ((B, B3), (Q, e))).length ≤ 14 * W := by
    dsimp only [nat4Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hQeL : (nat2Enc (Q, e)).length ≤ 4 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
  have hHdr_t : mHdr.timeOf ctx ≤ 400 * S := le_trans (fst_t hCtxL) (by omega)
  have hHdr_s : mHdr.spaceOf ctx ≤ 300 * S := le_trans (fst_s hCtxL) (by omega)
  have ⟨hQe_t, hQe_s⟩ := tm_comp_ts mHdr (TM2Spec.snd nat2Enc nat2Enc) ctx hHdr_t hHdr_s
    (le_trans (snd_t hHdrL) (by omega) : _ ≤ 100 * W)
    (le_trans (snd_s hHdrL) (by omega) : _ ≤ 100 * W) hCtxL hHdrL hQeL
  have hQe_t' : mQe.timeOf ctx ≤ 2000 * S := le_trans hQe_t (by omega)
  have hQe_s' : mQe.spaceOf ctx ≤ 1000 * S := le_trans hQe_s (by omega)
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts mQe (TM2Spec.fst natEnc natEnc) ctx hQe_t' hQe_s'
    (le_trans (fst_t hQeL) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hQeL) (by omega) : _ ≤ 40 * W) hCtxL hQeL hQL
  have ⟨hE_t, hE_s⟩ := tm_comp_ts mQe (TM2Spec.snd natEnc natEnc) ctx hQe_t' hQe_s'
    (le_trans (snd_t hQeL) (by omega) : _ ≤ 40 * W)
    (le_trans (snd_s hQeL) (by omega) : _ ≤ 40 * W) hCtxL hQeL hEL
  have hQ_t' : mQ.timeOf ctx ≤ 5000 * S := le_trans hQ_t (by omega)
  have hQ_s' : mQ.spaceOf ctx ≤ 2000 * S := le_trans hQ_s (by omega)
  have hE_t' : mE.timeOf ctx ≤ 5000 * S := le_trans hE_t (by omega)
  have hE_s' : mE.spaceOf ctx ≤ 2000 * S := le_trans hE_s (by omega)
  have hTwo_t : mTwo.timeOf ctx ≤ 200 * S := by have := tm2Spec_const_timeOf dyadicLevelCtxEnc natEnc 2 ctx; dsimp only [mTwo]; omega
  have hTwo_s : mTwo.spaceOf ctx ≤ 100 * S := by have := tm2Spec_const_spaceOf dyadicLevelCtxEnc natEnc 2 ctx; dsimp only [mTwo]; omega
  have ⟨hEp2P_t, hEp2P_s, hEp2P_o⟩ := tm_pair_ts mE mTwo ctx hE_t' hE_s' hTwo_t hTwo_s hCtxL hEL h2L
  have ⟨hEp2_t0, hEp2_s0⟩ := tm_comp_ts (TM2Spec.pair mE mTwo) tmNatAdd ctx hEp2P_t hEp2P_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mE, mQe, mHdr, mTwo, ctx]; omega) : _ ≤ 100 * W)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mE, mQe, mHdr, mTwo, ctx]; omega) : _ ≤ 100 * W) hCtxL hEp2P_o hEp2L
  have hEp2_t : mEp2.timeOf ctx ≤ 30000 * S := le_trans hEp2_t0 (by omega)
  have hEp2_s : mEp2.spaceOf ctx ≤ 10000 * S := le_trans hEp2_s0 (by omega)
  have ⟨h4QHP_t, h4QHP_s, h4QHP_o⟩ := tm_pair_ts mEp2 mQ ctx hEp2_t hEp2_s hQ_t' hQ_s' hCtxL hEp2L hQL
  have h4QHeq : Q * 2 ^ (e + 2) = 4 * Q * h := by rw [pow_add]; dsimp only [h]; ring
  have ⟨h4QH_t0, h4QH_s0⟩ := tm_comp_ts (TM2Spec.pair mEp2 mQ) tmNatShiftL ctx h4QHP_t h4QHP_s
    (le_trans (tmNatShiftL_timeOf_le _) (by dsimp only [mEp2, mE, mQe, mHdr, mTwo, mQ, ctx]; omega) : _ ≤ 200 * W)
    (le_trans (tmNatShiftL_spaceOf_le _) (by dsimp only [mEp2, mE, mQe, mHdr, mTwo, mQ, ctx]; omega) : _ ≤ 200 * W)
    hCtxL h4QHP_o (by dsimp only [mEp2, mE, mQe, mHdr, mTwo, mQ, ctx]; rw [h4QHeq]; exact h4QHL : _ ≤ W)
  have h4QH_t : m4QH.timeOf ctx ≤ 200000 * S := by
    rw [show m4QH.timeOf ctx = (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL).timeOf ctx from tmSpecCongr_timeOf _ _ ctx]
    exact le_trans h4QH_t0 (by omega)
  have h4QH_s : m4QH.spaceOf ctx ≤ 50000 * S := by
    rw [show m4QH.spaceOf ctx = (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL).spaceOf ctx from tmSpecCongr_spaceOf _ _ ctx]
    exact le_trans h4QH_s0 (by omega)
  have hZfx_t : mZfx.timeOf ctx ≤ 200 * S := by have := tm2Spec_const_timeOf dyadicLevelCtxEnc fxComplexEnc (0, 0) ctx; dsimp only [mZfx]; omega
  have hZfx_s : mZfx.spaceOf ctx ≤ 100 * S := by have := tm2Spec_const_spaceOf dyadicLevelCtxEnc fxComplexEnc (0, 0) ctx; dsimp only [mZfx]; rw [fxComplexEnc_zero_len] at this; omega
  have hAcc0L : (listBitEnc fxComplexEnc acc0).length ≤ 30 * S := (hFoldInv 0 (Nat.zero_le _)).2.2
  have hRep_ts : (tmReplicate fxComplexEnc).timeOf (4 * Q * h, (0, 0)) ≤ 10 * C0 * S ∧
      (tmReplicate fxComplexEnc).spaceOf (4 * Q * h, (0, 0)) ≤ 10 * C0 * S := by
    have hr := hCrep (4 * Q * h, (0, 0)) trivial
    have h1 : (4 * Q * h + 1) * ((natEnc (4 * Q * h)).length + (fxComplexEnc (0, 0)).length + 1) ≤ 10 * S := by
      rw [fxComplexEnc_zero_len]
      have ha : 4 * Q * h + 1 ≤ 5 * (h * Q) := by nlinarith only [hQ, hh_pos]
      have hb : (natEnc (4 * Q * h)).length + 5 + 1 ≤ 2 * W := by omega
      calc _ ≤ (5 * (h * Q)) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 10 * S := by dsimp only [S]; ring
    have h2 : Crep * (10 * S) ≤ 10 * C0 * S := by
      calc Crep * (10 * S) = (10 * Crep) * S := by ring
        _ ≤ (10 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hCrep_le)
        _ = 10 * C0 * S := by ring
    exact ⟨le_trans hr.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2),
      le_trans hr.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2)⟩
  have ⟨hAcc0P_t, hAcc0P_s, hAcc0P_o⟩ := tm_pair_ts m4QH mZfx ctx h4QH_t h4QH_s hZfx_t hZfx_s hCtxL h4QHL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have ⟨hAcc0_t0, hAcc0_s0⟩ := tm_comp_ts (TM2Spec.pair m4QH mZfx) (tmReplicate fxComplexEnc) ctx hAcc0P_t hAcc0P_s hRep_ts.1 hRep_ts.2 hCtxL hAcc0P_o hAcc0L
  have hAcc0_t : mAcc0.timeOf ctx ≤ 10 ^ 6 * S + 20 * C0 * S := by
    have : 10 * C0 * S = 10 * (C0 * S) := by ring
    have : 20 * C0 * S = 20 * (C0 * S) := by ring
    exact le_trans hAcc0_t0 (by omega)
  have hAcc0_s : mAcc0.spaceOf ctx ≤ 10 ^ 6 * S + 20 * C0 * S := by
    have : 10 * C0 * S = 10 * (C0 * S) := by ring
    have : 20 * C0 * S = 20 * (C0 * S) := by ring
    exact le_trans hAcc0_s0 (by omega)
  have hId_t : (TM2Spec.id dyadicLevelCtxEnc).timeOf ctx ≤ 300 * S := by
    rw [tm2Spec_id_timeOf]; omega
  have hId_s : (TM2Spec.id dyadicLevelCtxEnc).spaceOf ctx ≤ 250 * S := by
    rw [tm2Spec_id_spaceOf]; omega
  have hSt0L : (dalFoldStEnc (ctx, acc0)).length ≤ 200 * S := by
    dsimp only [dalFoldStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hSt0_t, hSt0_s, _⟩ := tm_pair_ts (TM2Spec.id dyadicLevelCtxEnc) mAcc0 ctx hId_t hId_s hAcc0_t hAcc0_s hCtxL hCtxL hAcc0L
  have hRngL : (listBitEnc natEnc (List.range e)).length ≤ 5 * S := by
    have h0 := listBitEnc_bound_le natEnc (xs := List.range e) (W := W) fun x hx =>
      hEncLe x (by have := List.mem_range.mp hx; nlinarith only [hQ, hh_pos, he_le_h, this])
    rw [List.length_range] at h0
    calc _ ≤ e * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ h * (4 * W) := Nat.mul_le_mul_right _ he_le_h
      _ ≤ h * (Q * (4 * W)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hQ)
      _ = 4 * S := by dsimp only [S]; ring
      _ ≤ 5 * S := by omega
  have hRng_ts : tmRange.timeOf e ≤ 4 * C0 * S ∧ tmRange.spaceOf e ≤ 4 * C0 * S := by
    have hr := hCrng e trivial
    have h1 : (e + 1) * ((natEnc e).length + 1) ≤ 4 * S := by
      have ha : e + 1 ≤ 2 * h := by omega
      have hb : (natEnc e).length + 1 ≤ 2 * W := by omega
      calc _ ≤ (2 * h) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 4 * (h * W) := by ring
        _ ≤ 4 * S := Nat.mul_le_mul_left 4 (by dsimp only [S]; calc h * W = h * (1 * W) := by ring
            _ ≤ h * (Q * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hQ)
            _ = h * Q * W := by ring)
    have h2 : Crng * (4 * S) ≤ 4 * C0 * S := by
      calc Crng * (4 * S) = (4 * Crng) * S := by ring
        _ ≤ (4 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hCrng_le)
        _ = 4 * C0 * S := by ring
    exact ⟨le_trans hr.1 (le_trans (Nat.mul_le_mul_left Crng h1) h2),
      le_trans hr.2.1 (le_trans (Nat.mul_le_mul_left Crng h1) h2)⟩
  have ⟨hRngM_t, hRngM_s⟩ := tm_comp_ts mE tmRange ctx hE_t' hE_s' hRng_ts.1 hRng_ts.2 hCtxL hEL hRngL
  have ⟨hFIn_t, hFIn_s, hFIn_o⟩ := tm_pair_ts mSt0 mRng ctx hSt0_t hSt0_s hRngM_t hRngM_s hCtxL hSt0L hRngL
  -- Fold bounds via `tmListFoldl_timeOf_le` & `tmListFoldl_spaceOf_le`:
  have hFold_t0 := tmListFoldl_timeOf_le dalFoldStEnc natEnc dalStepFn (tmDalStep M)
    (ctx, acc0) (List.range e) (C0 * Tstep) (200 * S) hSt0L
    (fun k s a hk hs ha => by
      have hk_e : k < e := by simpa using hk
      have ha_k : a = k := by simp [ha]
      rw [hFoldEq k] at hs; subst hs; rw [ha_k]
      have hPrev := hFoldInv k (le_of_lt hk_e)
      have hNext := hFoldInv (k + 1) hk_e
      have htake : (List.range e).take (k + 1) = (List.range e).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp; exact hk_e)]; simp
      have hNextL : (listBitEnc fxComplexEnc (stepF (((List.range e).take k).foldl stepF acc0) k)).length ≤ 30 * S := by
        have h0 := hNext.2.2; rw [htake, List.foldl_append] at h0; exact h0
      have hds := hCst B B3 Q e k U_list V0_list V1_list (((List.range e).take k).foldl stepF acc0) W
        hB3 hQ he hk_e (by dsimp only [h] at hW; omega) hUL hV0L hV1L hU_ok hV0_ok hV1_ok hPrev.2.2 hNextL
      dsimp only at hds
      refine ⟨le_trans hds.1 (Nat.mul_le_mul_right _ hCst_le), ?_, ?_⟩
      · dsimp only [dalFoldStEnc]; rw [pairBitEnc_length]; dsimp only; have := hPrev.2.2; omega
      · dsimp only [dalFoldStEnc]; rw [pairBitEnc_length]
        have h1 : (dalStepFn ((ctx, ((List.range e).take k).foldl stepF acc0), k)).1 = ctx := rfl
        have h2 : (listBitEnc fxComplexEnc (dalStepFn ((ctx, ((List.range e).take k).foldl stepF acc0), k)).2).length ≤ 30 * S := hNextL
        rw [h1]; omega)
  have hFold_s0 := tmListFoldl_spaceOf_le dalFoldStEnc natEnc dalStepFn (tmDalStep M)
    (ctx, acc0) (List.range e) (C0 * Stot) (200 * S) W hSt0L
    (fun k s a hk hs ha => by
      have hk_e : k < e := by simpa using hk
      have ha_k : a = k := by simp [ha]
      rw [hFoldEq k] at hs; subst hs; rw [ha_k]
      have hPrev := hFoldInv k (le_of_lt hk_e)
      have hNext := hFoldInv (k + 1) hk_e
      have htake : (List.range e).take (k + 1) = (List.range e).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by simp; exact hk_e)]; simp
      have hNextL : (listBitEnc fxComplexEnc (stepF (((List.range e).take k).foldl stepF acc0) k)).length ≤ 30 * S := by
        have h0 := hNext.2.2; rw [htake, List.foldl_append] at h0; exact h0
      have hds := hCst B B3 Q e k U_list V0_list V1_list (((List.range e).take k).foldl stepF acc0) W
        hB3 hQ he hk_e (by dsimp only [h] at hW; omega) hUL hV0L hV1L hU_ok hV0_ok hV1_ok hPrev.2.2 hNextL
      dsimp only at hds
      refine ⟨le_trans hds.2 (Nat.mul_le_mul_right _ hCst_le), ?_,
        hEncLe k (by nlinarith only [hQ, hh_pos, he_le_h, hk_e]), ?_⟩
      · dsimp only [dalFoldStEnc]; rw [pairBitEnc_length]; dsimp only; have := hPrev.2.2; omega
      · dsimp only [dalFoldStEnc]; rw [pairBitEnc_length]
        have h1 : (dalStepFn ((ctx, ((List.range e).take k).foldl stepF acc0), k)).1 = ctx := rfl
        have h2 : (listBitEnc fxComplexEnc (dalStepFn ((ctx, ((List.range e).take k).foldl stepF acc0), k)).2).length ≤ 30 * S := hNextL
        rw [h1]; omega)
  rw [List.length_range] at hFold_t0
  have hFold_t : (tmListFoldl dalFoldStEnc natEnc dalStepFn (tmDalStep M)).timeOf ((ctx, acc0), List.range e) ≤ 10 ^ 5 * C0 * Ttot := by
    have hmul : 8 * e * (C0 * Tstep + 40 * (200 * S) + 80) ≤ 8 * (C0 * Ttot) + 65000 * (e * S) := by
      have h1 : C0 * Tstep + 40 * (200 * S) + 80 ≤ C0 * Tstep + 8100 * S := by omega
      have h2 : 8 * e * (C0 * Tstep + 8100 * S) = 8 * (C0 * (e * Tstep)) + 64800 * (e * S) := by ring
      have h3 := Nat.mul_le_mul_left (8 * e) h1
      rw [h2, heTstep] at h3; omega
    have h4 : e * S ≤ C0 * Ttot := le_trans heS_T (Nat.le_mul_of_pos_left _ h1_C0)
    have h5 : 10 ^ 5 * C0 * Ttot = 10 ^ 5 * (C0 * Ttot) := by ring
    exact le_trans hFold_t0 (by omega)
  have hFold_s : (tmListFoldl dalFoldStEnc natEnc dalStepFn (tmDalStep M)).spaceOf ((ctx, acc0), List.range e) ≤ 10 ^ 5 * C0 * Stot := by
    have h5 : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
    exact le_trans hFold_s0 (by omega)
  have hFinStEq : (List.range e).foldl (fun s ℓ => dalStepFn (s, ℓ)) (ctx, acc0) =
      (ctx, dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list) := by
    have h0 := hFoldEq e; rw [List.take_of_length_le (by simp)] at h0; exact h0
  have hOutL : (listBitEnc fxComplexEnc (dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list)).length ≤ 30 * S := hOut_fin.2.2
  have hFinStL : (dalFoldStEnc ((List.range e).foldl (fun s ℓ => dalStepFn (s, ℓ)) (ctx, acc0))).length ≤ 200 * S := by
    rw [hFinStEq]; dsimp only [dalFoldStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hF_t, hF_s⟩ := tm_comp_ts (TM2Spec.pair mSt0 mRng) (tmListFoldl dalFoldStEnc natEnc dalStepFn (tmDalStep M)) ctx
    hFIn_t hFIn_s hFold_t hFold_s hCtxL hFIn_o hFinStL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mFold (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc)) ctx hF_t hF_s
    (le_trans (snd_t hFinStL) (by omega) : _ ≤ 1000 * S)
    (le_trans (snd_s hFinStL) (by omega) : _ ≤ 800 * S)
    hCtxL hFinStL (by rw [hFinStEq]; exact hOutL : _ ≤ 30 * S)
  have hEqT : (tmDyadicAlphaLevelsFast M).timeOf ctx =
      (TM2Spec.comp mFold (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc))).timeOf ctx := by
    unfold tmDyadicAlphaLevelsFast; exact tmSpecCongr_timeOf _ _ ctx
  have hEqS : (tmDyadicAlphaLevelsFast M).spaceOf ctx =
      (TM2Spec.comp mFold (TM2Spec.snd dyadicLevelCtxEnc (listBitEnc fxComplexEnc))).spaceOf ctx := by
    unfold tmDyadicAlphaLevelsFast; exact tmSpecCongr_spaceOf _ _ ctx
  have hE1 : 10 ^ 5 * C0 * Ttot = 10 ^ 5 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
  have hE3 : 20 * C0 * S = 20 * (C0 * S) := by ring
  have hE4 : 4 * C0 * S = 4 * (C0 * S) := by ring
  have hE5 : 3 * 10 ^ 8 * C0 * Ttot = 3 * 10 ^ 8 * (C0 * Ttot) := by ring
  have hE6 : 3 * 10 ^ 8 * C0 * Stot = 3 * 10 ^ 8 * (C0 * Stot) := by ring
  dsimp only
  rw [hEqT, hEqS]
  refine ⟨le_trans hAll_t (by change _ ≤ 3 * 10 ^ 8 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 3 * 10 ^ 8 * C0 * Stot; omega),
    hOut_fin.1, by convert hOutL using 1; dsimp only [S, h]; ring, hOut_strict⟩

/-! ## Section 3: `tmDyadicNodeRows` -/

abbrev DyadicNodeCtx := (ConvParams × (ℕ × ℕ)) × (List NodePairs × List NodePairs)
abbrev dyadicNodeCtxEnc : DyadicNodeCtx → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))

abbrev DyadicNodeSt := DyadicNodeCtx × List FxComplex
abbrev dyadicNodeStEnc : DyadicNodeSt → List Bool :=
  pairBitEnc dyadicNodeCtxEnc (listBitEnc fxComplexEnc)

abbrev DyadicNodeIn := ((ConvParams × (ℕ × ℕ)) × List ℕ) × (List NodePairs × List NodePairs)
abbrev dyadicNodeInEnc : DyadicNodeIn → List Bool :=
  pairBitEnc (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
    (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))

private def dnAlphaStepFn (q : DyadicNodeSt × ℕ) : DyadicNodeSt :=
  let ctx := q.1.1; let acc := q.1.2; let α := q.2
  let cp := ctx.1.1; let e := ctx.1.2.1; let t := ctx.1.2.2
  let uNode := ctx.2.1; let vNode := ctx.2.2
  let U_list := uNode.map (stage2BuildUForAlpha (cpQ cp) α)
  let vctx : Stage2VCtx := (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))
  let V01 := vNode.map (stage2BuildV01 vctx)
  let V0_list := V01.map Prod.fst
  let V1_list := V01.map Prod.snd
  (ctx, fxAddLists (acc, dyadicAlphaLevelsFastFn (cpB cp) (cpB3 cp) (cpQ cp) e U_list V0_list V1_list))

private noncomputable def tmDnBuildU :
    TM2Spec (pairBitEnc dyadicNodeStEnc natEnc) fxListListEnc
      (fun q => q.1.1.2.1.map (stage2BuildUForAlpha (cpQ q.1.1.1.1) q.2)) :=
  let mSt := TM2Spec.fst dyadicNodeStEnc natEnc
  let mAl := TM2Spec.snd dyadicNodeStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mCp := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.fst convParamsEnc nat2Enc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mUNode := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.fst (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mStep : TM2Spec (pairBitEnc nat2Enc nodePairsEnc) (pairBitEnc nat2Enc (listBitEnc fxComplexEnc))
      (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) :=
    TM2Spec.pair (TM2Spec.fst nat2Enc nodePairsEnc) tmStage2BuildUForAlpha
  let mScan := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQ mAl) mUNode)
    (tmListScanMap nat2Enc nodePairsEnc (listBitEnc fxComplexEnc)
      (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) mStep)
  tmSpecCongr mScan (fun _ => listScanMap_constState_eq (g := fun (p : ℕ × ℕ) u => stage2BuildUForAlpha p.1 p.2 u) _ _)

private noncomputable def tmDnBuildV01 :
    TM2Spec (pairBitEnc dyadicNodeStEnc natEnc) (pairBitEnc fxListListEnc fxListListEnc)
      (fun q =>
        let cp := q.1.1.1.1; let t := q.1.1.1.2.2; let α := q.2
        let vctx : Stage2VCtx := (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))
        let V01 := q.1.1.2.2.map (stage2BuildV01 vctx)
        (V01.map Prod.fst, V01.map Prod.snd)) :=
  let mSt := TM2Spec.fst dyadicNodeStEnc natEnc
  let mAl := TM2Spec.snd dyadicNodeStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mHdr := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _)
  let mCp := TM2Spec.comp mHdr (TM2Spec.fst convParamsEnc nat2Enc)
  let mT := TM2Spec.comp (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mVCtx : TM2Spec (pairBitEnc dyadicNodeStEnc natEnc) stage2VCtxEnc
      (fun q => (((cpW1 q.1.1.1.1, cpQ q.1.1.1.1), (cpB1 q.1.1.1.1, cpR2 q.1.1.1.1)),
        ((cpPf2 q.1.1.1.1, q.1.1.1.2.2), q.2))) :=
    TM2Spec.pair
      (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpW1) (TM2Spec.comp mCp tmCpQ))
        (TM2Spec.pair (TM2Spec.comp mCp tmCpB1) (TM2Spec.comp mCp tmCpR2)))
      (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpPf2) mT) mAl)
  let mVNode := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.snd (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let eVOut := pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
  let mStep : TM2Spec (pairBitEnc stage2VCtxEnc nodePairsEnc) (pairBitEnc stage2VCtxEnc eVOut)
      (fun p => (p.1, stage2BuildV01 p.1 p.2)) :=
    TM2Spec.pair (TM2Spec.fst stage2VCtxEnc nodePairsEnc) tmStage2BuildV01
  let mV01 := TM2Spec.comp (TM2Spec.pair mVCtx mVNode)
    (tmListScanMap stage2VCtxEnc nodePairsEnc eVOut (fun p => (p.1, stage2BuildV01 p.1 p.2)) mStep)
  let mV0 := TM2Spec.comp mV01 (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _))
  let mV1 := TM2Spec.comp mV01 (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _))
  tmSpecCongr (TM2Spec.pair mV0 mV1) (fun q => by
    dsimp only
    rw [listScanMap_constState_eq (g := stage2BuildV01)])

private noncomputable def tmDnAlphaStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc dyadicNodeStEnc natEnc) dyadicNodeStEnc dnAlphaStepFn :=
  let mSt := TM2Spec.fst dyadicNodeStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mAcc := TM2Spec.comp mSt (TM2Spec.snd dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mHdr := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _)
  let mCp := TM2Spec.comp mHdr (TM2Spec.fst convParamsEnc nat2Enc)
  let mE := TM2Spec.comp (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mDalHdr := TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpB) (TM2Spec.comp mCp tmCpB3))
    (TM2Spec.pair (TM2Spec.comp mCp tmCpQ) mE)
  let mDalCtx := TM2Spec.pair mDalHdr (TM2Spec.pair tmDnBuildU tmDnBuildV01)
  let mLvl := TM2Spec.comp mDalCtx (tmDyadicAlphaLevelsFast M)
  let mSum := TM2Spec.comp (TM2Spec.pair mAcc mLvl) tmFxAddLists
  tmSpecCongr (TM2Spec.pair mCtx mSum) (fun _ => rfl)

attribute [irreducible] tmDnBuildU tmDnBuildV01 tmDnAlphaStep

private lemma tmDnBuildU_bounds :
    ∃ C : ℕ, ∀ (cp : ConvParams) (e t α : ℕ) (uNode vNode : List NodePairs)
      (acc : List FxComplex) (rho3 W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ e → α < cpW1 cp →
      (convParamsEnc cp).length + (natEnc (cpQ cp + 1)).length + (natEnc e).length + (natEnc t).length + 60 ≤ W →
      uNode.length = 2 ^ e → vNode.length = 2 ^ e →
      (∀ u ∈ uNode, u.length ≤ rho3 ∧ (u.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ u, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (∀ v ∈ vNode, v.length ≤ rho3 ∧ ∀ p ∈ v, (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (listBitEnc fxComplexEnc acc).length ≤ 30 * (2 ^ e * cpQ cp * W) →
      let ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
      let h := 2 ^ e
      let res := uNode.map (stage2BuildUForAlpha (cpQ cp) α)
      tmDnBuildU.timeOf ((ctx, acc), α) ≤ C * (h * (rho3 + 1) * W ^ 2 + h * cpQ cp * W) ∧
      tmDnBuildU.spaceOf ((ctx, acc), α) ≤ C * (h * (rho3 + cpQ cp + 1) * W) ∧
      res.length = h ∧ (∀ p ∈ res, p.length = cpQ cp ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
      (fxListListEnc res).length ≤ 9 * (h * cpQ cp * W) := by
  obtain ⟨Cu, hCu⟩ := tmStage2BuildUForAlpha_bounds
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  set C0 := Cu + Cq + 100
  have hCu_le : Cu ≤ C0 := by dsimp only [C0]; omega
  have hCq_le : Cq ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  have h100_C0 : 100 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 7 * C0, fun cp e t α uNode vNode acc rho3 W hW1 hQ he hα hW huL hvL hu_ok hv_ok hAccL => ?_⟩
  set Q := cpQ cp; set W1 := cpW1 cp; set h := 2 ^ e
  set ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
  set inp : DyadicNodeSt × ℕ := ((ctx, acc), α)
  set S := h * Q * W
  set Sr := h * (rho3 + 1) * W
  set Stot := h * (rho3 + Q + 1) * W
  set Ttot := h * (rho3 + 1) * W ^ 2 + S
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 20 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
  have hW_Sr : W ≤ Sr := by
    have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
  have hStot_eq : Stot = Sr + S := by dsimp only [Stot, Sr, S]; ring
  have hSr_sq : Sr ≤ h * (rho3 + 1) * W ^ 2 := by
    have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
    exact Nat.mul_le_mul_left _ hWsq
  have hStot_T : Stot ≤ Ttot := by dsimp only [Ttot]; omega
  have h1_Stot : 20 ≤ Stot := by omega
  -- Encoding lengths:
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hQL : (natEnc Q).length ≤ W := by
    have := natEnc_length_mono (show Q ≤ Q + 1 by omega); omega
  have hW1L : (natEnc W1).length ≤ W := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc] at hCpL; simp only [pairBitEnc_length] at hCpL
    dsimp only [W1, cpW1]; omega
  have hAlL : (natEnc α).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hα)) hW1L
  have hUNL : (listBitEnc nodePairsEnc uNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := uNode) (W := 7 * ((rho3 + 1) * W)) fun u hu => by
      have hu1 := listBitEnc_bound_le natFxEnc (xs := u) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]
        have := (hu_ok u hu).2.2 p hp; omega
      have hle : u.length ≤ rho3 + 1 := by have := (hu_ok u hu).1; omega
      calc _ ≤ u.length * (7 * W) := le_trans hu1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ hle
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [huL] at h0'
    have h1 : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hVNL : (listBitEnc nodePairsEnc vNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := vNode) (W := 7 * ((rho3 + 1) * W)) fun v hv => by
      have hv1 := listBitEnc_bound_le natFxEnc (xs := v) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]
        have := (hv_ok v hv).2 p hp; omega
      have hle : v.length ≤ rho3 + 1 := by have := (hv_ok v hv).1; omega
      calc _ ≤ v.length * (7 * W) := le_trans hv1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ hle
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [hvL] at h0'
    have h1 : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hHdrL : (pairBitEnc convParamsEnc nat2Enc (cp, (e, t))).length ≤ 6 * W := by
    rw [pairBitEnc_length convParamsEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only; omega
  have hUVL : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Sr := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL : (dyadicNodeCtxEnc ctx).length ≤ 70 * Sr := by
    dsimp only [dyadicNodeCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL' : (dyadicNodeCtxEnc ctx).length ≤ 70 * Stot := le_trans hCtxL (by omega)
  have hUVL' : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Stot := le_trans hUVL (by omega)
  have hUNL' : (listBitEnc nodePairsEnc uNode).length ≤ 15 * Stot := le_trans hUNL (by omega)
  have hStL : (dyadicNodeStEnc (ctx, acc)).length ≤ 200 * Stot := by
    dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc dyadicNodeStEnc natEnc inp).length ≤ 420 * Stot := by
    rw [pairBitEnc_length]; dsimp only [inp]; omega
  have hW_u : (natEnc Q).length + (natEnc (Q + 1)).length + (natEnc W1).length + 20 ≤ W := by
    have := convParamsEnc_ge_W1_Q cp; dsimp only [W1, Q] at *; omega
  -- Output properties:
  set res := uNode.map (stage2BuildUForAlpha Q α)
  have hRes_ok : ∀ p ∈ res, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
    intro p hp; rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    have hm := hu_ok u hu
    have hb := hCu W1 Q α u W hW1 hQ hα hW_u hm.2.1 hm.2.2
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  have hRes_len : res.length = h := by simp [res, huL]
  have hRes_enc : (fxListListEnc res).length ≤ 9 * S := by
    set QW := Q * W
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := res) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hRes_ok p hp).2; rw [(hRes_ok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hRes_len] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    calc _ ≤ h * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S, QW]; ring
  -- Sub-machine bounds:
  let mSt := TM2Spec.fst dyadicNodeStEnc natEnc
  let mAl := TM2Spec.snd dyadicNodeStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mCp := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.fst convParamsEnc nat2Enc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mUNode := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.fst (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mStep : TM2Spec (pairBitEnc nat2Enc nodePairsEnc) (pairBitEnc nat2Enc (listBitEnc fxComplexEnc))
      (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) :=
    TM2Spec.pair (TM2Spec.fst nat2Enc nodePairsEnc) tmStage2BuildUForAlpha
  have hSt_t : mSt.timeOf inp ≤ 2000 * Stot := le_trans (fst_t hInL) (by omega)
  have hSt_s : mSt.spaceOf inp ≤ 1500 * Stot := le_trans (fst_s hInL) (by omega)
  have hAl_t : mAl.timeOf inp ≤ 2000 * Stot := le_trans (snd_t hInL) (by omega)
  have hAl_s : mAl.spaceOf inp ≤ 1500 * Stot := le_trans (snd_s hInL) (by omega)
  have ⟨hCtx_t0, hCtx_s0⟩ := tm_comp_ts mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc)) inp hSt_t hSt_s
    (le_trans (fst_t hStL) (by omega) : _ ≤ 1000 * Stot)
    (le_trans (fst_s hStL) (by omega) : _ ≤ 800 * Stot) hInL hStL hCtxL'
  have hCtx_t : mCtx.timeOf inp ≤ 10000 * Stot := le_trans hCtx_t0 (by omega)
  have hCtx_s : mCtx.spaceOf inp ≤ 5000 * Stot := le_trans hCtx_s0 (by omega)
  have ⟨hHdr_t, hHdr_s⟩ := tm_comp_ts mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _) inp hCtx_t hCtx_s
    (le_trans (fst_t hCtxL') (by omega) : _ ≤ 400 * Stot)
    (le_trans (fst_s hCtxL') (by omega) : _ ≤ 300 * Stot) hInL hCtxL' hHdrL
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts (TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _)) (TM2Spec.fst convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (fst_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hCpL
  have hCq_ts : tmCpQ.timeOf cp ≤ 2 * C0 * W ∧ tmCpQ.spaceOf cp ≤ 2 * C0 * W := by
    have h0 := hCq cp trivial
    have h1 : (convParamsEnc cp).length + 1 ≤ 2 * W := by omega
    have h2 : Cq * (2 * W) ≤ 2 * C0 * W := by
      calc Cq * (2 * W) = (2 * Cq) * W := by ring
        _ ≤ (2 * C0) * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hCq_le)
        _ = 2 * C0 * W := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cq h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cq h1) h2)⟩
  have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts mCp tmCpQ inp hCp_t0 hCp_s0 hCq_ts.1 hCq_ts.2 hInL hCpL hQL
  have hQ_t : mQ.timeOf inp ≤ 200000 * C0 * Stot := by
    have : 2 * C0 * W ≤ 2 * (C0 * Stot) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * Stot) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : 200000 * C0 * Stot = 200000 * (C0 * Stot) := by ring
    exact le_trans hQ_t0 (by omega)
  have hQ_s : mQ.spaceOf inp ≤ 200000 * C0 * Stot := by
    have : 2 * C0 * W ≤ 2 * (C0 * Stot) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * Stot) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : 200000 * C0 * Stot = 200000 * (C0 * Stot) := by ring
    exact le_trans hQ_s0 (by omega)
  have ⟨hUV_t, hUV_s⟩ := tm_comp_ts mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _) inp hCtx_t hCtx_s
    (le_trans (snd_t hCtxL') (by omega) : _ ≤ 400 * Stot)
    (le_trans (snd_s hCtxL') (by omega) : _ ≤ 300 * Stot) hInL hCtxL' hUVL'
  have ⟨hUN_t0, hUN_s0⟩ := tm_comp_ts (TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.fst (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)) inp hUV_t hUV_s
    (le_trans (fst_t hUVL') (by omega) : _ ≤ 300 * Stot)
    (le_trans (fst_s hUVL') (by omega) : _ ≤ 200 * Stot) hInL hUVL' hUNL'
  have hQAlL : (nat2Enc (Q, α)).length ≤ 4 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hQAl_t, hQAl_s, _⟩ := tm_pair_ts mQ mAl inp hQ_t hQ_s hAl_t hAl_s hInL hQL hAlL
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := tm_pair_ts (TM2Spec.pair mQ mAl) mUNode inp hQAl_t hQAl_s hUN_t0 hUN_s0 hInL hQAlL hUNL'
  -- `tmListScanMap_const_bounds` over `uNode`:
  have hStepW := tmListScanMap_const_bounds (g := fun (p : ℕ × ℕ) u => stage2BuildUForAlpha p.1 p.2 u)
    mStep (Q, α) uNode (4 * W) (7 * ((rho3 + 1) * W))
    (10 * C0 * ((rho3 + 1) * W ^ 2 + Q * W)) (10 * C0 * ((rho3 + Q + 1) * W)) (4 * (Q * W)) hQAlL
    (fun u hu => by
      have hm := hu_ok u hu
      have hb := hCu W1 Q α u W hW1 hQ hα hW_u hm.2.1 hm.2.2
      dsimp only at hb
      have huE : (nodePairsEnc u).length ≤ 7 * ((rho3 + 1) * W) := by
        have hu1 := listBitEnc_bound_le natFxEnc (xs := u) (W := 3 * W + 2) fun p hp => by
          dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := hm.2.2 p hp; omega
        calc _ ≤ u.length * (7 * W) := le_trans hu1 (Nat.mul_le_mul_left _ (by omega))
          _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by omega)
          _ = 7 * ((rho3 + 1) * W) := by ring
      have hoE : (listBitEnc fxComplexEnc (stage2BuildUForAlpha Q α u)).length ≤ 4 * (Q * W) := by
        have h0 := listBitEnc_fxComplex_le hb.2.2.2; rw [hb.2.2.1] at h0
        calc _ ≤ Q * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * (Q * W) := by ring
      have hW_r : W ≤ (rho3 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have hPairL : (pairBitEnc nat2Enc nodePairsEnc ((Q, α), u)).length ≤ 16 * ((rho3 + 1) * W) := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hW_r2 : (rho3 + 1) * W ≤ (rho3 + 1) * W ^ 2 := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega))
      have hFst_t : (TM2Spec.fst nat2Enc nodePairsEnc).timeOf ((Q, α), u) ≤ 80 * ((rho3 + 1) * W) :=
        le_trans (fst_t hPairL) (by omega)
      have hFst_s : (TM2Spec.fst nat2Enc nodePairsEnc).spaceOf ((Q, α), u) ≤ 60 * ((rho3 + 1) * W) :=
        le_trans (fst_s hPairL) (by omega)
      have hUt : tmStage2BuildUForAlpha.timeOf ((Q, α), u) ≤ C0 * ((rho3 + 1) * W ^ 2 + Q * W) := by
        have h1 : (u.length + 1) * W ^ 2 + Q * W ≤ (rho3 + 1) * W ^ 2 + Q * W :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        exact le_trans hb.1 (Nat.mul_le_mul hCu_le h1)
      have hUs : tmStage2BuildUForAlpha.spaceOf ((Q, α), u) ≤ C0 * ((rho3 + Q + 1) * W) := by
        have h1 : (u.length + Q + 1) * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
        exact le_trans hb.2.1 (Nat.mul_le_mul hCu_le h1)
      have ⟨hmt, hms, _⟩ := tm_pair_ts (TM2Spec.fst nat2Enc nodePairsEnc) tmStage2BuildUForAlpha ((Q, α), u)
        hFst_t hFst_s hUt hUs hPairL hQAlL hoE
      have hQW_le : Q * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
      have hrW_le : (rho3 + 1) * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
      have h10T : 10 * C0 * ((rho3 + 1) * W ^ 2 + Q * W) = 10 * (C0 * ((rho3 + 1) * W ^ 2 + Q * W)) := by ring
      have h10S : 10 * C0 * ((rho3 + Q + 1) * W) = 10 * (C0 * ((rho3 + Q + 1) * W)) := by ring
      have hC1 : 100 * ((rho3 + 1) * W ^ 2 + Q * W) ≤ C0 * ((rho3 + 1) * W ^ 2 + Q * W) := Nat.mul_le_mul_right _ h100_C0
      have hC2 : 100 * ((rho3 + Q + 1) * W) ≤ C0 * ((rho3 + Q + 1) * W) := Nat.mul_le_mul_right _ h100_C0
      have h1_rW : 20 ≤ (rho3 + 1) * W := le_trans hW10 hW_r
      exact ⟨huE, le_trans hmt (by omega), le_trans hms (by omega), hoE⟩)
  dsimp only at hStepW
  have hScan_t : (tmListScanMap nat2Enc nodePairsEnc (listBitEnc fxComplexEnc)
      (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) mStep).timeOf ((Q, α), uNode) ≤ 1000 * C0 * Ttot := by
    have h0 := hStepW.1; rw [huL, hStepW.2.2.1] at h0
    have h1 : 2 * (10 * C0 * ((rho3 + 1) * W ^ 2 + Q * W)) + 24 * (4 * W) + 10 * (7 * ((rho3 + 1) * W)) +
        8 * (4 * (Q * W)) + 60 ≤ 500 * (C0 * ((rho3 + 1) * W ^ 2 + Q * W)) := by
      have ha : 10 * C0 * ((rho3 + 1) * W ^ 2 + Q * W) = 10 * (C0 * ((rho3 + 1) * W ^ 2 + Q * W)) := by ring
      have hb : (rho3 + 1) * W ≤ (rho3 + 1) * W ^ 2 := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega))
      have hc : W ≤ (rho3 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have hd : 100 * ((rho3 + 1) * W ^ 2 + Q * W) ≤ C0 * ((rho3 + 1) * W ^ 2 + Q * W) := Nat.mul_le_mul_right _ h100_C0
      omega
    have h2 : h * (500 * (C0 * ((rho3 + 1) * W ^ 2 + Q * W))) = 500 * (C0 * Ttot) := by dsimp only [Ttot, S]; ring
    have h3 := Nat.mul_le_mul_left h h1; rw [h2] at h3
    have h4 : 1000 * C0 * Ttot = 1000 * (C0 * Ttot) := by ring
    have h5 : 100 * Ttot ≤ C0 * Ttot := Nat.mul_le_mul_right _ h100_C0
    have h6 : (listBitEnc (listBitEnc fxComplexEnc) (uNode.map (fun u => stage2BuildUForAlpha Q α u))).length ≤ 9 * S := hRes_enc
    have h8 : S ≤ Ttot := by dsimp only [Ttot]; omega
    have h9 : Sr ≤ Ttot := by dsimp only [Ttot]; omega
    exact le_trans h0 (by omega)
  have hScan_s : (tmListScanMap nat2Enc nodePairsEnc (listBitEnc fxComplexEnc)
      (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) mStep).spaceOf ((Q, α), uNode) ≤ 1000 * C0 * Stot := by
    have h0 := hStepW.2.1; rw [hStepW.2.2.1] at h0
    have h1 : (rho3 + Q + 1) * W ≤ Stot := by
      dsimp only [Stot]; calc (rho3 + Q + 1) * W = 1 * ((rho3 + Q + 1) * W) := (one_mul _).symm
        _ ≤ h * ((rho3 + Q + 1) * W) := Nat.mul_le_mul_right _ hh_pos
        _ = h * (rho3 + Q + 1) * W := by ring
    have h2 : 10 * C0 * ((rho3 + Q + 1) * W) ≤ 10 * (C0 * Stot) := by
      calc 10 * C0 * ((rho3 + Q + 1) * W) = 10 * (C0 * ((rho3 + Q + 1) * W)) := by ring
        _ ≤ 10 * (C0 * Stot) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 h1)
    have h3 : (rho3 + 1) * W ≤ Stot := by
      calc (rho3 + 1) * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
        _ ≤ Stot := h1
    have h4 : Q * W ≤ Stot := by
      calc Q * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
        _ ≤ Stot := h1
    have h5 : 100 * Stot ≤ C0 * Stot := Nat.mul_le_mul_right _ h100_C0
    have h6 : 1000 * C0 * Stot = 1000 * (C0 * Stot) := by ring
    have h7 : (listBitEnc (listBitEnc fxComplexEnc) (uNode.map (fun u => stage2BuildUForAlpha Q α u))).length ≤ 9 * S := hRes_enc
    exact le_trans h0 (by omega)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mQ mAl) mUNode)
    (tmListScanMap nat2Enc nodePairsEnc (listBitEnc fxComplexEnc)
      (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) mStep) inp
    hScIn_t hScIn_s hScan_t hScan_s hInL hScIn_o (by rw [hStepW.2.2.1]; exact hRes_enc : _ ≤ 9 * S)
  have hEqT : tmDnBuildU.timeOf inp = (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQ mAl) mUNode)
      (tmListScanMap nat2Enc nodePairsEnc (listBitEnc fxComplexEnc)
        (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) mStep)).timeOf inp := by
    unfold tmDnBuildU; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : tmDnBuildU.spaceOf inp = (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQ mAl) mUNode)
      (tmListScanMap nat2Enc nodePairsEnc (listBitEnc fxComplexEnc)
        (fun p => (p.1, stage2BuildUForAlpha p.1.1 p.1.2 p.2)) mStep)).spaceOf inp := by
    unfold tmDnBuildU; exact tmSpecCongr_spaceOf _ _ inp
  have hE1 : 200000 * C0 * Stot = 200000 * (C0 * Stot) := by ring
  have hE2 : 1000 * C0 * Ttot = 1000 * (C0 * Ttot) := by ring
  have hE3 : 1000 * C0 * Stot = 1000 * (C0 * Stot) := by ring
  have hE4 : C0 * Stot ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hStot_T
  have hE5 : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
  have hE6 : 10 ^ 7 * C0 * Ttot = 10 ^ 7 * (C0 * Ttot) := by ring
  have hE7 : 10 ^ 7 * C0 * Stot = 10 ^ 7 * (C0 * Stot) := by ring
  dsimp only
  rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 7 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 7 * C0 * Stot; omega),
    hRes_len, hRes_ok, hRes_enc⟩

set_option maxHeartbeats 600000 in
private lemma tmDnBuildV01_bounds :
    ∃ C : ℕ, ∀ (cp : ConvParams) (e t α : ℕ) (uNode vNode : List NodePairs)
      (acc : List FxComplex) (rho3 A W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ e → α < cpW1 cp →
      (convParamsEnc cp).length + (natEnc e).length + (natEnc t).length + 60 ≤ W →
      (stage2VCtxEnc (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))).length + 20 ≤ W →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      uNode.length = 2 ^ e → vNode.length = 2 ^ e →
      (∀ u ∈ uNode, u.length ≤ rho3 ∧ ∀ p ∈ u, (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (∀ v ∈ vNode, v.length ≤ rho3 ∧ (v.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ v, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W ∧
          p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      (listBitEnc fxComplexEnc acc).length ≤ 30 * (2 ^ e * cpQ cp * W) →
      let ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
      let h := 2 ^ e
      let vctx : Stage2VCtx := (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))
      let V01 := vNode.map (stage2BuildV01 vctx)
      tmDnBuildV01.timeOf ((ctx, acc), α) ≤
        C * (h * (rho3 + 1) * (W ^ 2 + stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t) + h * cpQ cp * W) ∧
      tmDnBuildV01.spaceOf ((ctx, acc), α) ≤ C * (h * (rho3 + cpQ cp + 1) * W) ∧
      (V01.map Prod.fst).length = h ∧ (V01.map Prod.snd).length = h ∧
      (∀ p ∈ V01.map Prod.fst, p.length = cpQ cp ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
      (∀ p ∈ V01.map Prod.snd, p.length = cpQ cp ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
      (fxListListEnc (V01.map Prod.fst)).length ≤ 9 * (h * cpQ cp * W) ∧
      (fxListListEnc (V01.map Prod.snd)).length ≤ 9 * (h * cpQ cp * W) := by
  obtain ⟨Cv, hCv⟩ := tmStage2BuildV01_bounds
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  obtain ⟨Cr2, hCr2⟩ := isLinM_tmCpR2
  obtain ⟨Cpf, hCpf⟩ := isLinM_tmCpPf2
  set C0 := Cv + Cw1 + Cq + Cb1 + Cr2 + Cpf + 100
  have hCv_le : Cv ≤ C0 := by dsimp only [C0]; omega
  have hCw1_le : Cw1 ≤ C0 := by dsimp only [C0]; omega
  have hCq_le : Cq ≤ C0 := by dsimp only [C0]; omega
  have hCb1_le : Cb1 ≤ C0 := by dsimp only [C0]; omega
  have hCr2_le : Cr2 ≤ C0 := by dsimp only [C0]; omega
  have hCpf_le : Cpf ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  have h100_C0 : 100 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 9 * C0, fun cp e t α uNode vNode acc rho3 A W hW1 hQ he hα hW hVCtxW hMW huL hvL hu_ok hv_ok hAccL => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set R2 := cpR2 cp; set Pf2 := cpPf2 cp
  set h := 2 ^ e; set ch := stage2ChCost W1 R2 Pf2 t
  set ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
  set inp : DyadicNodeSt × ℕ := ((ctx, acc), α)
  set vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((Pf2, t), α))
  set S := h * Q * W
  set Sr := h * (rho3 + 1) * W
  set Stot := h * (rho3 + Q + 1) * W
  set Ttot := h * (rho3 + 1) * (W ^ 2 + ch) + S
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 20 ≤ W := by omega
  have hW_Sr : W ≤ Sr := by
    have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
  have hStot_eq : Stot = Sr + S := by dsimp only [Stot, Sr, S]; ring
  have hSr_sq : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) := by
    have hWsq : W ≤ W ^ 2 + ch := by
      have : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
      omega
    exact Nat.mul_le_mul_left _ hWsq
  have hStot_T : Stot ≤ Ttot := by dsimp only [Ttot]; omega
  have h1_Stot : 20 ≤ Stot := by omega
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hVCtxL : (stage2VCtxEnc vctx).length ≤ W := by omega
  have hAlL : (natEnc α).length ≤ W := by
    dsimp only [stage2VCtxEnc, vctx] at hVCtxL; simp only [pairBitEnc_length] at hVCtxL; omega
  have hW1L : (natEnc W1).length ≤ W := by
    dsimp only [stage2VCtxEnc, vctx] at hVCtxL; simp only [pairBitEnc_length] at hVCtxL; omega
  have hQL : (natEnc Q).length ≤ W := by
    dsimp only [stage2VCtxEnc, vctx] at hVCtxL; simp only [pairBitEnc_length] at hVCtxL; omega
  have hB1L : (natEnc B1).length ≤ W := by
    dsimp only [stage2VCtxEnc, vctx] at hVCtxL; simp only [pairBitEnc_length] at hVCtxL; omega
  have hR2L : (natEnc R2).length ≤ W := by
    dsimp only [stage2VCtxEnc, vctx] at hVCtxL; simp only [pairBitEnc_length] at hVCtxL; omega
  have hPfL : (natEnc Pf2).length ≤ W := by
    dsimp only [stage2VCtxEnc, vctx] at hVCtxL; simp only [pairBitEnc_length] at hVCtxL; omega
  have hTL : (natEnc t).length ≤ W := by omega
  have hUNL : (listBitEnc nodePairsEnc uNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := uNode) (W := 7 * ((rho3 + 1) * W)) fun u hu => by
      have hu1 := listBitEnc_bound_le natFxEnc (xs := u) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hu_ok u hu).2 p hp; omega
      calc _ ≤ u.length * (7 * W) := le_trans hu1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hu_ok u hu).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [huL] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hVNL : (listBitEnc nodePairsEnc vNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := vNode) (W := 7 * ((rho3 + 1) * W)) fun v hv => by
      have hv1 := listBitEnc_bound_le natFxEnc (xs := v) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hv_ok v hv).2.2 p hp; omega
      calc _ ≤ v.length * (7 * W) := le_trans hv1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hv_ok v hv).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [hvL] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hHdrL : (pairBitEnc convParamsEnc nat2Enc (cp, (e, t))).length ≤ 6 * W := by
    rw [pairBitEnc_length convParamsEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only; omega
  have hUVL : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Sr := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL : (dyadicNodeCtxEnc ctx).length ≤ 70 * Sr := by
    dsimp only [dyadicNodeCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL' : (dyadicNodeCtxEnc ctx).length ≤ 70 * Stot := le_trans hCtxL (by omega)
  have hUVL' : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Stot := le_trans hUVL (by omega)
  have hVNL' : (listBitEnc nodePairsEnc vNode).length ≤ 15 * Stot := le_trans hVNL (by omega)
  have hStL : (dyadicNodeStEnc (ctx, acc)).length ≤ 200 * Stot := by
    dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc dyadicNodeStEnc natEnc inp).length ≤ 420 * Stot := by
    rw [pairBitEnc_length]; dsimp only [inp]; omega
  -- Output properties:
  set V01 := vNode.map (stage2BuildV01 vctx)
  set eVOut := pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
  have hV01_ok : ∀ q ∈ V01, q.1.length = Q ∧ q.2.length = Q ∧
      (∀ z ∈ q.1, (fxComplexEnc z).length ≤ W) ∧ (∀ z ∈ q.2, (fxComplexEnc z).length ≤ W) ∧
      (eVOut q).length ≤ 14 * (Q * W) := by
    intro q hq; rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    have hm := hv_ok v hv
    have hb := hCv W1 Q B1 R2 Pf2 t α v A W hW1 hQ hα hVCtxW hMW hm.2.1
      (fun p hp => ⟨(hm.2.2 p hp).1, (hm.2.2 p hp).2.1, (hm.2.2 p hp).2.2.2.1, (hm.2.2 p hp).2.2.2.2⟩)
    dsimp only at hb
    have h1 := listBitEnc_fxComplex_le (fun z hz => (hb.2.2.2.2.1 z hz).2.2); rw [hb.2.2.1] at h1
    have h2 := listBitEnc_fxComplex_le (fun z hz => (hb.2.2.2.2.2 z hz).2.2); rw [hb.2.2.2.1] at h2
    have h1' : (listBitEnc fxComplexEnc (stage2BuildV01 vctx v).1).length ≤ 4 * (Q * W) := by
      calc _ ≤ Q * (4 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * (Q * W) := by ring
    have h2' : (listBitEnc fxComplexEnc (stage2BuildV01 vctx v).2).length ≤ 4 * (Q * W) := by
      calc _ ≤ Q * (4 * W) := le_trans h2 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * (Q * W) := by ring
    have h3 : (eVOut (stage2BuildV01 vctx v)).length ≤ 14 * (Q * W) := by
      dsimp only [eVOut]; rw [pairBitEnc_length]
      have : 2 ≤ Q * W := by nlinarith only [hQ, hW10]
      omega
    exact ⟨hb.2.2.1, hb.2.2.2.1, fun z hz => (hb.2.2.2.2.1 z hz).2.2, fun z hz => (hb.2.2.2.2.2 z hz).2.2, h3⟩
  have hV0_ok : ∀ p ∈ V01.map Prod.fst, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ⟨(hV01_ok q hq).1, (hV01_ok q hq).2.2.1⟩
  have hV1_ok : ∀ p ∈ V01.map Prod.snd, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
    intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact ⟨(hV01_ok q hq).2.1, (hV01_ok q hq).2.2.2.1⟩
  have hV0_len : (V01.map Prod.fst).length = h := by simp [V01, hvL]
  have hV1_len : (V01.map Prod.snd).length = h := by simp [V01, hvL]
  have hListEnc : ∀ (ls : List (List FxComplex)), ls.length = h →
      (∀ p ∈ ls, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc ls).length ≤ 9 * S := by
    intro ls hl hok; set QW := Q * W
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := ls) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hl] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    calc _ ≤ h * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S, QW]; ring
  have hV0E := hListEnc (V01.map Prod.fst) hV0_len hV0_ok
  have hV1E := hListEnc (V01.map Prod.snd) hV1_len hV1_ok
  have hV01E : (listBitEnc eVOut V01).length ≤ 30 * S := by
    have h0 := listBitEnc_bound_le eVOut (xs := V01) (W := 14 * (Q * W)) fun q hq => (hV01_ok q hq).2.2.2.2
    rw [show V01.length = h by simp [V01, hvL]] at h0
    have : 2 ≤ Q * W := by nlinarith only [hQ, hW10]
    calc _ ≤ h * (30 * (Q * W)) := le_trans h0 (Nat.mul_le_mul_left h (by omega))
      _ = 30 * S := by dsimp only [S]; ring
  -- Sub-machine bounds matching `tmDnBuildV01`:
  let mSt := TM2Spec.fst dyadicNodeStEnc natEnc
  let mAl := TM2Spec.snd dyadicNodeStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mHdr := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _)
  let mCp := TM2Spec.comp mHdr (TM2Spec.fst convParamsEnc nat2Enc)
  let mT := TM2Spec.comp (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mVCtx : TM2Spec (pairBitEnc dyadicNodeStEnc natEnc) stage2VCtxEnc
      (fun q => (((cpW1 q.1.1.1.1, cpQ q.1.1.1.1), (cpB1 q.1.1.1.1, cpR2 q.1.1.1.1)),
        ((cpPf2 q.1.1.1.1, q.1.1.1.2.2), q.2))) :=
    TM2Spec.pair
      (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpW1) (TM2Spec.comp mCp tmCpQ))
        (TM2Spec.pair (TM2Spec.comp mCp tmCpB1) (TM2Spec.comp mCp tmCpR2)))
      (TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpPf2) mT) mAl)
  let mVNode := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.snd (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mStep : TM2Spec (pairBitEnc stage2VCtxEnc nodePairsEnc) (pairBitEnc stage2VCtxEnc eVOut)
      (fun p => (p.1, stage2BuildV01 p.1 p.2)) :=
    TM2Spec.pair (TM2Spec.fst stage2VCtxEnc nodePairsEnc) tmStage2BuildV01
  let mV01 := TM2Spec.comp (TM2Spec.pair mVCtx mVNode)
    (tmListScanMap stage2VCtxEnc nodePairsEnc eVOut (fun p => (p.1, stage2BuildV01 p.1 p.2)) mStep)
  let mV0 := TM2Spec.comp mV01 (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _))
  let mV1 := TM2Spec.comp mV01 (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _))
  have hSt_t : mSt.timeOf inp ≤ 2000 * Stot := le_trans (fst_t hInL) (by omega)
  have hSt_s : mSt.spaceOf inp ≤ 1500 * Stot := le_trans (fst_s hInL) (by omega)
  have hAl_t : mAl.timeOf inp ≤ 2000 * Stot := le_trans (snd_t hInL) (by omega)
  have hAl_s : mAl.spaceOf inp ≤ 1500 * Stot := le_trans (snd_s hInL) (by omega)
  have ⟨hCtx_t0, hCtx_s0⟩ := tm_comp_ts mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc)) inp hSt_t hSt_s
    (le_trans (fst_t hStL) (by omega) : _ ≤ 1000 * Stot)
    (le_trans (fst_s hStL) (by omega) : _ ≤ 800 * Stot) hInL hStL hCtxL'
  have hCtx_t : mCtx.timeOf inp ≤ 10000 * Stot := le_trans hCtx_t0 (by omega)
  have hCtx_s : mCtx.spaceOf inp ≤ 5000 * Stot := le_trans hCtx_s0 (by omega)
  have ⟨hHdr_t0, hHdr_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _) inp hCtx_t hCtx_s
    (le_trans (fst_t hCtxL') (by omega) : _ ≤ 400 * Stot)
    (le_trans (fst_s hCtxL') (by omega) : _ ≤ 300 * Stot) hInL hCtxL' hHdrL
  have hHdr_t : mHdr.timeOf inp ≤ 30000 * Stot := le_trans hHdr_t0 (by omega)
  have hHdr_s : mHdr.spaceOf inp ≤ 10000 * Stot := le_trans hHdr_s0 (by omega)
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mHdr (TM2Spec.fst convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (fst_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hCpL
  have hCp_t : mCp.timeOf inp ≤ 70000 * Stot := le_trans hCp_t0 (by omega)
  have hCp_s : mCp.spaceOf inp ≤ 20000 * Stot := le_trans hCp_s0 (by omega)
  have hCpProj : ∀ (f : ConvParams → ℕ) (mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ C0 → (∀ x, True → mf.timeOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧
        mf.spaceOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧ (natEnc (f x)).length ≤ Cf * ((convParamsEnc x).length + 1)) →
      (natEnc (f cp)).length ≤ W →
      (TM2Spec.comp mCp mf).timeOf inp ≤ 200000 * C0 * Stot ∧
      (TM2Spec.comp mCp mf).spaceOf inp ≤ 50000 * C0 * Stot := by
    intro f mf Cf hCf_le hCf hfL
    have h0 := hCf cp trivial
    have h1 : Cf * ((convParamsEnc cp).length + 1) ≤ 2 * C0 * W := by
      calc Cf * ((convParamsEnc cp).length + 1) ≤ C0 * (2 * W) := Nat.mul_le_mul hCf_le (by omega)
        _ = 2 * C0 * W := by ring
    have ⟨ht, hs⟩ := tm_comp_ts mCp mf inp hCp_t hCp_s (le_trans h0.1 h1) (le_trans h0.2.1 h1) hInL hCpL hfL
    have h2 : 2 * C0 * W ≤ 2 * (C0 * Stot) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * Stot) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have h3 : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have h4 : 200000 * C0 * Stot = 200000 * (C0 * Stot) := by ring
    have h5 : 50000 * C0 * Stot = 50000 * (C0 * Stot) := by ring
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have hMW1 := hCpProj cpW1 tmCpW1 Cw1 hCw1_le hCw1 hW1L
  have hMQ := hCpProj cpQ tmCpQ Cq hCq_le hCq hQL
  have hMB1 := hCpProj cpB1 tmCpB1 Cb1 hCb1_le hCb1 hB1L
  have hMR2 := hCpProj cpR2 tmCpR2 Cr2 hCr2_le hCr2 hR2L
  have hMPf := hCpProj cpPf2 tmCpPf2 Cpf hCpf_le hCpf hPfL
  have hET_L : (nat2Enc (e, t)).length ≤ 4 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hET_t, hET_s⟩ := tm_comp_ts mHdr (TM2Spec.snd convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (snd_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (snd_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hET_L
  have ⟨hT_t0, hT_s0⟩ := tm_comp_ts (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.snd natEnc natEnc) inp hET_t hET_s
    (le_trans (snd_t hET_L) (by omega) : _ ≤ 40 * W)
    (le_trans (snd_s hET_L) (by omega) : _ ≤ 40 * W) hInL hET_L hTL
  have hT_t : mT.timeOf inp ≤ 200000 * C0 * Stot := by
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : 200000 * C0 * Stot = 200000 * (C0 * Stot) := by ring
    exact le_trans hT_t0 (by omega)
  have hT_s : mT.spaceOf inp ≤ 50000 * C0 * Stot := by
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : 50000 * C0 * Stot = 50000 * (C0 * Stot) := by ring
    exact le_trans hT_s0 (by omega)
  -- Assemble `mVCtx`:
  have ⟨h1_t, h1_s, h1_o⟩ := tm_pair_ts (TM2Spec.comp mCp tmCpW1) (TM2Spec.comp mCp tmCpQ) inp hMW1.1 hMW1.2 hMQ.1 hMQ.2 hInL hW1L hQL
  have ⟨h2_t, h2_s, h2_o⟩ := tm_pair_ts (TM2Spec.comp mCp tmCpB1) (TM2Spec.comp mCp tmCpR2) inp hMB1.1 hMB1.2 hMR2.1 hMR2.2 hInL hB1L hR2L
  have ⟨h12_t, h12_s, h12_o⟩ := tm_pair_ts _ _ inp h1_t h1_s h2_t h2_s hInL h1_o h2_o
  have ⟨h3_t, h3_s, h3_o⟩ := tm_pair_ts (TM2Spec.comp mCp tmCpPf2) mT inp hMPf.1 hMPf.2 hT_t hT_s hInL hPfL hTL
  have ⟨h34_t, h34_s, h34_o⟩ := tm_pair_ts _ mAl inp h3_t h3_s hAl_t hAl_s hInL h3_o hAlL
  have ⟨hVC_t0, hVC_s0, _⟩ := tm_pair_ts _ _ inp h12_t h12_s h34_t h34_s hInL h12_o h34_o
  have hVC_t : mVCtx.timeOf inp ≤ 12 * 10 ^ 6 * C0 * Stot := by
    have : 200000 * C0 * Stot = 200000 * (C0 * Stot) := by ring
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : W ≤ Stot := by omega
    have : 12 * 10 ^ 6 * C0 * Stot = 12 * 10 ^ 6 * (C0 * Stot) := by ring
    exact le_trans hVC_t0 (by omega)
  have hVC_s : mVCtx.spaceOf inp ≤ 10 ^ 6 * C0 * Stot := by
    have : 50000 * C0 * Stot = 50000 * (C0 * Stot) := by ring
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : W ≤ Stot := by omega
    have : 10 ^ 6 * C0 * Stot = 10 ^ 6 * (C0 * Stot) := by ring
    exact le_trans hVC_s0 (by omega)
  -- `mVNode`:
  have ⟨hUV_t, hUV_s⟩ := tm_comp_ts mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _) inp hCtx_t hCtx_s
    (le_trans (snd_t hCtxL') (by omega) : _ ≤ 400 * Stot)
    (le_trans (snd_s hCtxL') (by omega) : _ ≤ 300 * Stot) hInL hCtxL' hUVL'
  have ⟨hVN_t0, hVN_s0⟩ := tm_comp_ts (TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) _))
    (TM2Spec.snd (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)) inp hUV_t hUV_s
    (le_trans (snd_t hUVL') (by omega) : _ ≤ 300 * Stot)
    (le_trans (snd_s hUVL') (by omega) : _ ≤ 200 * Stot) hInL hUVL' hVNL'
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := tm_pair_ts mVCtx mVNode inp hVC_t hVC_s hVN_t0 hVN_s0 hInL hVCtxL hVNL'
  -- `tmListScanMap_const_bounds` over `vNode`:
  have hStepV := tmListScanMap_const_bounds (g := stage2BuildV01)
    mStep vctx vNode W (7 * ((rho3 + 1) * W))
    (10 * C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W)) (10 * C0 * ((rho3 + Q + 1) * W)) (14 * (Q * W)) hVCtxL
    (fun v hv => by
      have hm := hv_ok v hv
      have hb := hCv W1 Q B1 R2 Pf2 t α v A W hW1 hQ hα hVCtxW hMW hm.2.1
        (fun p hp => ⟨(hm.2.2 p hp).1, (hm.2.2 p hp).2.1, (hm.2.2 p hp).2.2.2.1, (hm.2.2 p hp).2.2.2.2⟩)
      dsimp only at hb
      have hvE : (nodePairsEnc v).length ≤ 7 * ((rho3 + 1) * W) := by
        have hv1 := listBitEnc_bound_le natFxEnc (xs := v) (W := 3 * W + 2) fun p hp => by
          dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := hm.2.2 p hp; omega
        calc _ ≤ v.length * (7 * W) := le_trans hv1 (Nat.mul_le_mul_left _ (by omega))
          _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by omega)
          _ = 7 * ((rho3 + 1) * W) := by ring
      have hoE : (eVOut (stage2BuildV01 vctx v)).length ≤ 14 * (Q * W) :=
        (hV01_ok (stage2BuildV01 vctx v) (List.mem_map.mpr ⟨v, hv, rfl⟩)).2.2.2.2
      have hW_r : W ≤ (rho3 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have hPairL : (pairBitEnc stage2VCtxEnc nodePairsEnc (vctx, v)).length ≤ 10 * ((rho3 + 1) * W) := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hFst_t : (TM2Spec.fst stage2VCtxEnc nodePairsEnc).timeOf (vctx, v) ≤ 50 * ((rho3 + 1) * W) :=
        le_trans (fst_t hPairL) (by omega)
      have hFst_s : (TM2Spec.fst stage2VCtxEnc nodePairsEnc).spaceOf (vctx, v) ≤ 40 * ((rho3 + 1) * W) :=
        le_trans (fst_s hPairL) (by omega)
      have hVt : tmStage2BuildV01.timeOf (vctx, v) ≤ C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) := by
        have h1 : (v.length + 1) * (W ^ 2 + ch) + Q * W ≤ (rho3 + 1) * (W ^ 2 + ch) + Q * W :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        exact le_trans hb.1 (Nat.mul_le_mul hCv_le h1)
      have hVs : tmStage2BuildV01.spaceOf (vctx, v) ≤ C0 * ((rho3 + Q + 1) * W) := by
        have h1 : (v.length + Q + 1) * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
        exact le_trans hb.2.1 (Nat.mul_le_mul hCv_le h1)
      have ⟨hmt, hms, _⟩ := tm_pair_ts (TM2Spec.fst stage2VCtxEnc nodePairsEnc) tmStage2BuildV01 (vctx, v)
        hFst_t hFst_s hVt hVs hPairL hVCtxL hoE
      have hW_r2 : (rho3 + 1) * W ≤ (rho3 + 1) * (W ^ 2 + ch) :=
        Nat.mul_le_mul_left _ (by have : W ≤ W ^ 2 := (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)); omega)
      have hQW_le : Q * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
      have hrW_le : (rho3 + 1) * W ≤ (rho3 + Q + 1) * W := Nat.mul_le_mul_right W (by omega)
      have h10T : 10 * C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) = 10 * (C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W)) := by ring
      have h10S : 10 * C0 * ((rho3 + Q + 1) * W) = 10 * (C0 * ((rho3 + Q + 1) * W)) := by ring
      have hC1 : 100 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) ≤ C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) := Nat.mul_le_mul_right _ h100_C0
      have hC2 : 100 * ((rho3 + Q + 1) * W) ≤ C0 * ((rho3 + Q + 1) * W) := Nat.mul_le_mul_right _ h100_C0
      have h1_rW : 20 ≤ (rho3 + 1) * W := le_trans hW10 hW_r
      exact ⟨hvE, le_trans hmt (by omega), le_trans hms (by omega), hoE⟩)
  dsimp only at hStepV
  have hScan_t : (tmListScanMap stage2VCtxEnc nodePairsEnc eVOut (fun p => (p.1, stage2BuildV01 p.1 p.2)) mStep).timeOf (vctx, vNode) ≤ 1000 * C0 * Ttot := by
    have h0 := hStepV.1; rw [hvL, hStepV.2.2.1] at h0
    have h1 : 2 * (10 * C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W)) + 24 * W + 10 * (7 * ((rho3 + 1) * W)) +
        8 * (14 * (Q * W)) + 60 ≤ 500 * (C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W)) := by
      have ha : 10 * C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) = 10 * (C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W)) := by ring
      have hb : (rho3 + 1) * W ≤ (rho3 + 1) * (W ^ 2 + ch) :=
        Nat.mul_le_mul_left _ (by have : W ≤ W ^ 2 := (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)); omega)
      have hc : W ≤ (rho3 + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
      have hd : 100 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) ≤ C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W) := Nat.mul_le_mul_right _ h100_C0
      omega
    have h2 : h * (500 * (C0 * ((rho3 + 1) * (W ^ 2 + ch) + Q * W))) = 500 * (C0 * Ttot) := by dsimp only [Ttot, S]; ring
    have h3 := Nat.mul_le_mul_left h h1; rw [h2] at h3
    have h4 : 1000 * C0 * Ttot = 1000 * (C0 * Ttot) := by ring
    have h5 : 100 * Ttot ≤ C0 * Ttot := Nat.mul_le_mul_right _ h100_C0
    have h6 : (listBitEnc eVOut (vNode.map (stage2BuildV01 vctx))).length ≤ 30 * S := hV01E
    have h7 : S ≤ Ttot := by dsimp only [Ttot]; omega
    have h8 : Sr ≤ Ttot := by dsimp only [Ttot]; omega
    exact le_trans h0 (by omega)
  have hScan_s : (tmListScanMap stage2VCtxEnc nodePairsEnc eVOut (fun p => (p.1, stage2BuildV01 p.1 p.2)) mStep).spaceOf (vctx, vNode) ≤ 1000 * C0 * Stot := by
    have h0 := hStepV.2.1; rw [hStepV.2.2.1] at h0
    have h1 : (rho3 + Q + 1) * W ≤ Stot := by
      dsimp only [Stot]; calc (rho3 + Q + 1) * W = 1 * ((rho3 + Q + 1) * W) := (one_mul _).symm
        _ ≤ h * ((rho3 + Q + 1) * W) := Nat.mul_le_mul_right _ hh_pos
        _ = h * (rho3 + Q + 1) * W := by ring
    have h2 : 10 * C0 * ((rho3 + Q + 1) * W) ≤ 10 * (C0 * Stot) := by
      calc 10 * C0 * ((rho3 + Q + 1) * W) = 10 * (C0 * ((rho3 + Q + 1) * W)) := by ring
        _ ≤ 10 * (C0 * Stot) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 h1)
    have h3 : (rho3 + 1) * W ≤ Stot := le_trans (Nat.mul_le_mul_right W (by omega)) h1
    have h4 : Q * W ≤ Stot := le_trans (Nat.mul_le_mul_right W (by omega)) h1
    have h5 : 100 * Stot ≤ C0 * Stot := Nat.mul_le_mul_right _ h100_C0
    have h6 : 1000 * C0 * Stot = 1000 * (C0 * Stot) := by ring
    have h7 : (listBitEnc eVOut (vNode.map (stage2BuildV01 vctx))).length ≤ 30 * S := hV01E
    exact le_trans h0 (by omega)
  have ⟨hV01_t0, hV01_s0⟩ := tm_comp_ts (TM2Spec.pair mVCtx mVNode)
    (tmListScanMap stage2VCtxEnc nodePairsEnc eVOut (fun p => (p.1, stage2BuildV01 p.1 p.2)) mStep) inp
    hScIn_t hScIn_s hScan_t hScan_s hInL hScIn_o (by rw [hStepV.2.2.1]; exact hV01E : _ ≤ 30 * S)
  -- `mV0` & `mV1` via `tmListMap`:
  have h1_S : 20 ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc 20 ≤ 1 * W := by omega
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
  have hMapFst_t : (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _)).timeOf V01 ≤ 3 * 10 ^ 5 * S := by
    have h0 := tmListMap_timeOf_le eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _) V01 (200 * (Q * W)) fun q hq => by
      have hqe := (hV01_ok q hq).2.2.2.2
      have hft := fst_t hqe
      have h1e : (listBitEnc fxComplexEnc q.1).length ≤ 4 * (Q * W) := by
        have h1 := listBitEnc_fxComplex_le (hV01_ok q hq).2.2.1; rw [(hV01_ok q hq).1] at h1
        calc _ ≤ Q * (4 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * (Q * W) := by ring
      have : 1 ≤ Q * W := Nat.mul_pos hQ (by omega); omega
    rw [show V01.length = h by simp [V01, hvL]] at h0
    have hV0E' : (listBitEnc (listBitEnc fxComplexEnc) (V01.map Prod.fst)).length ≤ 9 * S := hV0E
    have hmul : 1100 * h * (200 * (Q * W) + 1) ≤ 250000 * S := by
      have : 1 ≤ Q * W := Nat.mul_pos hQ (by omega)
      calc 1100 * h * (200 * (Q * W) + 1) ≤ 1100 * h * (201 * (Q * W)) := Nat.mul_le_mul_left _ (by omega)
        _ = 221100 * S := by dsimp only [S]; ring
        _ ≤ 250000 * S := by omega
    exact le_trans h0 (by omega)
  have hMapFst_s : (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _)).spaceOf V01 ≤ 10 ^ 4 * S := by
    have h0 := tmListMap_spaceOf_le eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _) V01 (200 * (Q * W)) fun q hq => by
      have hqe := (hV01_ok q hq).2.2.2.2
      have hfs := fst_s hqe
      have h1e : (listBitEnc fxComplexEnc q.1).length ≤ 4 * (Q * W) := by
        have h1 := listBitEnc_fxComplex_le (hV01_ok q hq).2.2.1; rw [(hV01_ok q hq).1] at h1
        calc _ ≤ Q * (4 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * (Q * W) := by ring
      have : 1 ≤ Q * W := Nat.mul_pos hQ (by omega); omega
    have hV0E' : (listBitEnc (listBitEnc fxComplexEnc) (V01.map Prod.fst)).length ≤ 9 * S := hV0E
    have hQW_S : Q * W ≤ S := by calc Q * W = 1 * (Q * W) := (one_mul _).symm
      _ ≤ h * (Q * W) := Nat.mul_le_mul_right _ hh_pos
      _ = S := by dsimp only [S]; ring
    exact le_trans h0 (by omega)
  have hMapSnd_t : (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _)).timeOf V01 ≤ 3 * 10 ^ 5 * S := by
    have h0 := tmListMap_timeOf_le eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _) V01 (200 * (Q * W)) fun q hq => by
      have hqe := (hV01_ok q hq).2.2.2.2
      have hft := snd_t hqe
      have h2e : (listBitEnc fxComplexEnc q.2).length ≤ 4 * (Q * W) := by
        have h2 := listBitEnc_fxComplex_le (hV01_ok q hq).2.2.2.1; rw [(hV01_ok q hq).2.1] at h2
        calc _ ≤ Q * (4 * W) := le_trans h2 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * (Q * W) := by ring
      have : 1 ≤ Q * W := Nat.mul_pos hQ (by omega); omega
    rw [show V01.length = h by simp [V01, hvL]] at h0
    have hV1E' : (listBitEnc (listBitEnc fxComplexEnc) (V01.map Prod.snd)).length ≤ 9 * S := hV1E
    have hmul : 1100 * h * (200 * (Q * W) + 1) ≤ 250000 * S := by
      have : 1 ≤ Q * W := Nat.mul_pos hQ (by omega)
      calc 1100 * h * (200 * (Q * W) + 1) ≤ 1100 * h * (201 * (Q * W)) := Nat.mul_le_mul_left _ (by omega)
        _ = 221100 * S := by dsimp only [S]; ring
        _ ≤ 250000 * S := by omega
    exact le_trans h0 (by omega)
  have hMapSnd_s : (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _)).spaceOf V01 ≤ 10 ^ 4 * S := by
    have h0 := tmListMap_spaceOf_le eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _) V01 (200 * (Q * W)) fun q hq => by
      have hqe := (hV01_ok q hq).2.2.2.2
      have hfs := snd_s hqe
      have h2e : (listBitEnc fxComplexEnc q.2).length ≤ 4 * (Q * W) := by
        have h2 := listBitEnc_fxComplex_le (hV01_ok q hq).2.2.2.1; rw [(hV01_ok q hq).2.1] at h2
        calc _ ≤ Q * (4 * W) := le_trans h2 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * (Q * W) := by ring
      have : 1 ≤ Q * W := Nat.mul_pos hQ (by omega); omega
    have hV1E' : (listBitEnc (listBitEnc fxComplexEnc) (V01.map Prod.snd)).length ≤ 9 * S := hV1E
    have hQW_S : Q * W ≤ S := by calc Q * W = 1 * (Q * W) := (one_mul _).symm
      _ ≤ h * (Q * W) := Nat.mul_le_mul_right _ hh_pos
      _ = S := by dsimp only [S]; ring
    exact le_trans h0 (by omega)
  have hV01_t : mV01.timeOf inp ≤ 5 * 10 ^ 7 * C0 * Ttot := by
    have : 12 * 10 ^ 6 * C0 * Stot = 12 * 10 ^ 6 * (C0 * Stot) := by ring
    have : 1000 * C0 * Ttot = 1000 * (C0 * Ttot) := by ring
    have : C0 * Stot ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hStot_T
    have : Stot ≤ C0 * Ttot := le_trans hStot_T (Nat.le_mul_of_pos_left _ h1_C0)
    have : 5 * 10 ^ 7 * C0 * Ttot = 5 * 10 ^ 7 * (C0 * Ttot) := by ring
    exact le_trans hV01_t0 (by omega)
  have hV01_s : mV01.spaceOf inp ≤ 3 * 10 ^ 6 * C0 * Stot := by
    have : 10 ^ 6 * C0 * Stot = 10 ^ 6 * (C0 * Stot) := by ring
    have : 1000 * C0 * Stot = 1000 * (C0 * Stot) := by ring
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ (by omega)
    have : 3 * 10 ^ 6 * C0 * Stot = 3 * 10 ^ 6 * (C0 * Stot) := by ring
    exact le_trans hV01_s0 (by omega)
  have ⟨hV0_t, hV0_s⟩ := tm_comp_ts mV01 (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.fst (TM2Spec.fst _ _)) inp
    hV01_t hV01_s (by rw [hStepV.2.2.1]; exact hMapFst_t : _ ≤ 3 * 10 ^ 5 * S) (by rw [hStepV.2.2.1]; exact hMapFst_s : _ ≤ 10 ^ 4 * S)
    hInL (by rw [hStepV.2.2.1]; exact hV01E : _ ≤ 30 * S) (by rw [hStepV.2.2.1]; exact hV0E : _ ≤ 9 * S)
  have ⟨hV1_t, hV1_s⟩ := tm_comp_ts mV01 (tmListMap eVOut (listBitEnc fxComplexEnc) Prod.snd (TM2Spec.snd _ _)) inp
    hV01_t hV01_s (by rw [hStepV.2.2.1]; exact hMapSnd_t : _ ≤ 3 * 10 ^ 5 * S) (by rw [hStepV.2.2.1]; exact hMapSnd_s : _ ≤ 10 ^ 4 * S)
    hInL (by rw [hStepV.2.2.1]; exact hV01E : _ ≤ 30 * S) (by rw [hStepV.2.2.1]; exact hV1E : _ ≤ 9 * S)
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mV0 mV1 inp hV0_t hV0_s hV1_t hV1_s hInL
    (by rw [hStepV.2.2.1]; exact hV0E : _ ≤ 9 * S) (by rw [hStepV.2.2.1]; exact hV1E : _ ≤ 9 * S)
  have hEqT : tmDnBuildV01.timeOf inp = (TM2Spec.pair mV0 mV1).timeOf inp := by
    unfold tmDnBuildV01; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : tmDnBuildV01.spaceOf inp = (TM2Spec.pair mV0 mV1).spaceOf inp := by
    unfold tmDnBuildV01; exact tmSpecCongr_spaceOf _ _ inp
  dsimp only
  rw [hEqT, hEqS]
  have hE1 : 5 * 10 ^ 7 * C0 * Ttot = 5 * 10 ^ 7 * (C0 * Ttot) := by ring
  have hE2 : 3 * 10 ^ 6 * C0 * Stot = 3 * 10 ^ 6 * (C0 * Stot) := by ring
  have hE3 : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ (by omega)
  have hE4 : Stot ≤ C0 * Ttot := le_trans hStot_T (Nat.le_mul_of_pos_left _ (by omega))
  have hE5 : 10 ^ 9 * C0 * Ttot = 10 ^ 9 * (C0 * Ttot) := by ring
  have hE6 : 10 ^ 9 * C0 * Stot = 10 ^ 9 * (C0 * Stot) := by ring
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 9 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 9 * C0 * Stot; omega),
    hV0_len, hV1_len, hV0_ok, hV1_ok, hV0E, hV1E⟩

set_option maxHeartbeats 600000 in
private lemma tmDnAlphaStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (e t α : ℕ) (uNode vNode : List NodePairs)
      (acc : List FxComplex) (rho3 A W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB3 cp → 1 ≤ e → α < cpW1 cp →
      (convParamsEnc cp).length + (natEnc (cpQ cp + 1)).length + (natEnc e).length + (natEnc t).length + 60 ≤ W →
      (stage2VCtxEnc (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))).length + 20 ≤ W →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      cpB cp + (natEnc (cpB cp)).length + cpB3 cp + (natEnc (cpB3 cp)).length + 10 * cpB3 cp +
        3 * (natEnc e).length + (natEnc (8 * cpQ cp * 2 ^ e)).length + 120 ≤ W →
      uNode.length = 2 ^ e → vNode.length = 2 ^ e →
      (∀ u ∈ uNode, u.length ≤ rho3 ∧ (u.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ u, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (∀ v ∈ vNode, v.length ≤ rho3 ∧ (v.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ v, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W ∧
          p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      (listBitEnc fxComplexEnc acc).length ≤ 30 * (2 ^ e * cpQ cp * W) →
      let ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
      (listBitEnc fxComplexEnc (dnAlphaStepFn ((ctx, acc), α)).2).length ≤ 30 * (2 ^ e * cpQ cp * W) →
      let h := 2 ^ e
      (tmDnAlphaStep M).timeOf ((ctx, acc), α) ≤
        C * (h * (rho3 + 1) * (W ^ 2 + stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t) +
             e * dyadicMaxLevelMulTime M (cpQ cp) e (cpB3 cp) +
             e * (e + 1) * (h * cpQ cp * W + h * mulTimeBound M (2 * e + 2))) ∧
      (tmDnAlphaStep M).spaceOf ((ctx, acc), α) ≤
        C * (dyadicMaxLevelMulSpace M (cpQ cp) e (cpB3 cp) +
             h * (rho3 + cpQ cp + 1) * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) := by
  obtain ⟨Cu, hCu⟩ := tmDnBuildU_bounds
  obtain ⟨Cv, hCv⟩ := tmDnBuildV01_bounds
  obtain ⟨Cdal, hCdal⟩ := tmDyadicAlphaLevelsFast_bounds M
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmFxAddLists
  obtain ⟨Cb, hCb⟩ := isLinM_tmCpB
  obtain ⟨Cb3, hCb3⟩ := isLinM_tmCpB3
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  set C0 := Cu + Cv + Cdal + Cadd + Cb + Cb3 + Cq + 20
  have hCu_le : Cu ≤ C0 := by dsimp only [C0]; omega
  have hCv_le : Cv ≤ C0 := by dsimp only [C0]; omega
  have hCdal_le : Cdal ≤ C0 := by dsimp only [C0]; omega
  have hCadd_le : Cadd ≤ C0 := by dsimp only [C0]; omega
  have hCb_le : Cb ≤ C0 := by dsimp only [C0]; omega
  have hCb3_le : Cb3 ≤ C0 := by dsimp only [C0]; omega
  have hCq_le : Cq ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 9 * C0, fun cp e t α uNode vNode acc rho3 A W hW1 hQ hB3 he hα hW hVCtxW hMW hW_dal huL hvL hu_ok hv_ok hAccL hOutL => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set B := cpB cp; set B3 := cpB3 cp
  set R2 := cpR2 cp; set Pf2 := cpPf2 cp; set h := 2 ^ e; set ch := stage2ChCost W1 R2 Pf2 t
  set ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
  set inp : DyadicNodeSt × ℕ := ((ctx, acc), α)
  set S := h * Q * W
  set Sr := h * (rho3 + 1) * W
  set Snode := h * (rho3 + Q + 1) * W
  set TmM := dyadicMaxLevelMulTime M Q e B3
  set SmM := dyadicMaxLevelMulSpace M Q e B3
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE)
  set Stot := SmM + Snode + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 20 ≤ W := by omega
  have hSnode_eq : Snode = Sr + S := by dsimp only [Snode, Sr, S]; ring
  have hW_Snode : W ≤ Snode := by
    have : 1 ≤ h * (rho3 + Q + 1) := Nat.mul_pos hh_pos (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * (rho3 + Q + 1)) * W := Nat.mul_le_mul_right W this
  have h1_Snode : 20 ≤ Snode := le_trans hW10 hW_Snode
  have hSr_sq : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) := by
    have hWsq : W ≤ W ^ 2 + ch := by
      have : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
      omega
    exact Nat.mul_le_mul_left _ hWsq
  have hS_mul : S ≤ e * (e + 1) * (S + h * TmE) :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.mul_pos he (Nat.succ_pos e)))
  have hSnode_T : Snode ≤ Ttot := by dsimp only [Ttot]; omega
  have hSnode_St : Snode ≤ Stot := by dsimp only [Stot]; omega
  have hC0Sn_T : C0 * Snode ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hSnode_T
  have hC0Sn_St : C0 * Snode ≤ C0 * Stot := Nat.mul_le_mul_left C0 hSnode_St
  have hSn_C0T : Snode ≤ C0 * Ttot := le_trans hSnode_T (Nat.le_mul_of_pos_left _ h1_C0)
  have hSn_C0St : Snode ≤ C0 * Stot := le_trans hSnode_St (Nat.le_mul_of_pos_left _ h1_C0)
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hBL : (natEnc B).length ≤ W := by omega
  have hB3L : (natEnc B3).length ≤ W := by omega
  have hQL : (natEnc Q).length ≤ W := by have := natEnc_length_mono (show Q ≤ Q + 1 by omega); omega
  have hEL : (natEnc e).length ≤ W := by omega
  have hAlL : (natEnc α).length ≤ W := by
    dsimp only [stage2VCtxEnc] at hVCtxW; simp only [pairBitEnc_length] at hVCtxW; omega
  have hHdrL : (pairBitEnc convParamsEnc nat2Enc (cp, (e, t))).length ≤ 6 * W := by
    rw [pairBitEnc_length convParamsEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only; omega
  have hUNL : (listBitEnc nodePairsEnc uNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := uNode) (W := 7 * ((rho3 + 1) * W)) fun u hu => by
      have hu1 := listBitEnc_bound_le natFxEnc (xs := u) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hu_ok u hu).2.2 p hp; omega
      calc _ ≤ u.length * (7 * W) := le_trans hu1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hu_ok u hu).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [huL] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hVNL : (listBitEnc nodePairsEnc vNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := vNode) (W := 7 * ((rho3 + 1) * W)) fun v hv => by
      have hv1 := listBitEnc_bound_le natFxEnc (xs := v) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hv_ok v hv).2.2 p hp; omega
      calc _ ≤ v.length * (7 * W) := le_trans hv1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hv_ok v hv).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [hvL] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hUVL : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Sr := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL : (dyadicNodeCtxEnc ctx).length ≤ 70 * Sr := by
    dsimp only [dyadicNodeCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL' : (dyadicNodeCtxEnc ctx).length ≤ 70 * Snode := le_trans hCtxL (by omega)
  have hAccL' : (listBitEnc fxComplexEnc acc).length ≤ 30 * Snode := le_trans hAccL (by omega)
  have hStL : (dyadicNodeStEnc (ctx, acc)).length ≤ 200 * Snode := by
    dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc dyadicNodeStEnc natEnc inp).length ≤ 420 * Snode := by
    rw [pairBitEnc_length]; dsimp only [inp]; omega
  -- Call `tmDnBuildU_bounds`, `tmDnBuildV01_bounds`, `tmDyadicAlphaLevelsFast_bounds`:
  have hU := hCu cp e t α uNode vNode acc rho3 W hW1 hQ he hα hW huL hvL hu_ok
    (fun v hv => ⟨(hv_ok v hv).1, fun p hp => ⟨(hv_ok v hv).2.2 p hp |>.2.1, (hv_ok v hv).2.2 p hp |>.2.2.1⟩⟩) hAccL
  have hV := hCv cp e t α uNode vNode acc rho3 A W hW1 hQ he hα (by omega) hVCtxW hMW huL hvL
    (fun u hu => ⟨(hu_ok u hu).1, fun p hp => ⟨(hu_ok u hu).2.2 p hp |>.2.1, (hu_ok u hu).2.2 p hp |>.2.2⟩⟩) hv_ok hAccL
  dsimp only at hU hV
  set U_list := uNode.map (stage2BuildUForAlpha Q α)
  set vctx : Stage2VCtx := (((W1, Q), (cpB1 cp, R2)), ((Pf2, t), α))
  set V01 := vNode.map (stage2BuildV01 vctx)
  set V0_list := V01.map Prod.fst
  set V1_list := V01.map Prod.snd
  have hDal := hCdal B B3 Q e U_list V0_list V1_list W hB3 hQ he hW_dal
    hU.2.2.1 hV.2.2.1 hV.2.2.2.1 hU.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1
  dsimp only at hDal
  set lvl := dyadicAlphaLevelsFastFn B B3 Q e U_list V0_list V1_list
  have hLvlL : (listBitEnc fxComplexEnc lvl).length ≤ 30 * S := by
    convert hDal.2.2.2.1 using 1; dsimp only [S, h]; ring
  have hU_t : tmDnBuildU.timeOf inp ≤ C0 * Ttot := by
    have h1 : h * (rho3 + 1) * W ^ 2 + S ≤ Ttot := by
      have hsq : W ^ 2 ≤ W ^ 2 + ch := Nat.le_add_right _ _
      have h2 : h * (rho3 + 1) * W ^ 2 ≤ h * (rho3 + 1) * (W ^ 2 + ch) := Nat.mul_le_mul_left _ hsq
      have h3 : S ≤ e * (e + 1) * (S + h * TmE) :=
        le_trans (Nat.le_add_right S (h * TmE)) (Nat.le_mul_of_pos_left _ (Nat.mul_pos he (Nat.succ_pos e)))
      dsimp only [Ttot]; omega
    exact le_trans hU.1 (Nat.mul_le_mul hCu_le h1)
  have hU_s : tmDnBuildU.spaceOf inp ≤ C0 * Stot :=
    le_trans hU.2.1 (Nat.mul_le_mul hCu_le hSnode_St)
  have hV_t : tmDnBuildV01.timeOf inp ≤ C0 * Ttot := by
    have h1 : h * (rho3 + 1) * (W ^ 2 + ch) + S ≤ Ttot := by
      have h3 : S ≤ e * (e + 1) * (S + h * TmE) :=
        le_trans (Nat.le_add_right S (h * TmE)) (Nat.le_mul_of_pos_left _ (Nat.mul_pos he (Nat.succ_pos e)))
      dsimp only [Ttot]; omega
    exact le_trans hV.1 (Nat.mul_le_mul hCv_le h1)
  have hV_s : tmDnBuildV01.spaceOf inp ≤ C0 * Stot :=
    le_trans hV.2.1 (Nat.mul_le_mul hCv_le hSnode_St)
  have hDal_t : (tmDyadicAlphaLevelsFast M).timeOf (((B, B3), (Q, e)), (U_list, (V0_list, V1_list))) ≤ C0 * Ttot :=
    le_trans hDal.1 (Nat.mul_le_mul hCdal_le (by dsimp only [Ttot, TmM, S, h, TmE]; omega))
  have hDal_s : (tmDyadicAlphaLevelsFast M).spaceOf (((B, B3), (Q, e)), (U_list, (V0_list, V1_list))) ≤ C0 * Stot :=
    le_trans hDal.2.1 (Nat.mul_le_mul hCdal_le (by
      have : S ≤ Snode := by omega
      dsimp only [Stot, SmM, S, h, SmE, TmE] at *; omega))
  -- Compose sub-machines matching `tmDnAlphaStep M`:
  let mSt := TM2Spec.fst dyadicNodeStEnc natEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mAcc := TM2Spec.comp mSt (TM2Spec.snd dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mHdr := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _)
  let mCp := TM2Spec.comp mHdr (TM2Spec.fst convParamsEnc nat2Enc)
  let mE := TM2Spec.comp (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mDalHdr := TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpB) (TM2Spec.comp mCp tmCpB3))
    (TM2Spec.pair (TM2Spec.comp mCp tmCpQ) mE)
  let mDalCtx := TM2Spec.pair mDalHdr (TM2Spec.pair tmDnBuildU tmDnBuildV01)
  let mLvl := TM2Spec.comp mDalCtx (tmDyadicAlphaLevelsFast M)
  let mSum := TM2Spec.comp (TM2Spec.pair mAcc mLvl) tmFxAddLists
  have hSt_t : mSt.timeOf inp ≤ 2000 * Snode := le_trans (fst_t hInL) (by omega)
  have hSt_s : mSt.spaceOf inp ≤ 1500 * Snode := le_trans (fst_s hInL) (by omega)
  have ⟨hCtx_t0, hCtx_s0⟩ := tm_comp_ts mSt (TM2Spec.fst dyadicNodeCtxEnc (listBitEnc fxComplexEnc)) inp hSt_t hSt_s
    (le_trans (fst_t hStL) (by omega) : _ ≤ 1000 * Snode)
    (le_trans (fst_s hStL) (by omega) : _ ≤ 800 * Snode) hInL hStL hCtxL'
  have ⟨hAcc_t0, hAcc_s0⟩ := tm_comp_ts mSt (TM2Spec.snd dyadicNodeCtxEnc (listBitEnc fxComplexEnc)) inp hSt_t hSt_s
    (le_trans (snd_t hStL) (by omega) : _ ≤ 1000 * Snode)
    (le_trans (snd_s hStL) (by omega) : _ ≤ 800 * Snode) hInL hStL hAccL'
  have hCtx_t : mCtx.timeOf inp ≤ 10000 * Snode := le_trans hCtx_t0 (by omega)
  have hCtx_s : mCtx.spaceOf inp ≤ 5000 * Snode := le_trans hCtx_s0 (by omega)
  have hAcc_t : mAcc.timeOf inp ≤ 10000 * Snode := le_trans hAcc_t0 (by omega)
  have hAcc_s : mAcc.spaceOf inp ≤ 5000 * Snode := le_trans hAcc_s0 (by omega)
  have ⟨hHdr_t0, hHdr_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) _) inp hCtx_t hCtx_s
    (le_trans (fst_t hCtxL') (by omega) : _ ≤ 400 * Snode)
    (le_trans (fst_s hCtxL') (by omega) : _ ≤ 300 * Snode) hInL hCtxL' hHdrL
  have hHdr_t : mHdr.timeOf inp ≤ 30000 * Snode := le_trans hHdr_t0 (by omega)
  have hHdr_s : mHdr.spaceOf inp ≤ 10000 * Snode := le_trans hHdr_s0 (by omega)
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mHdr (TM2Spec.fst convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (fst_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hCpL
  have hCp_t : mCp.timeOf inp ≤ 70000 * Snode := le_trans hCp_t0 (by omega)
  have hCp_s : mCp.spaceOf inp ≤ 20000 * Snode := le_trans hCp_s0 (by omega)
  have hCpProj : ∀ (f : ConvParams → ℕ) (mf : TM2Spec convParamsEnc natEnc f) (Cf : ℕ),
      Cf ≤ C0 → (∀ x, True → mf.timeOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧
        mf.spaceOf x ≤ Cf * ((convParamsEnc x).length + 1) ∧ (natEnc (f x)).length ≤ Cf * ((convParamsEnc x).length + 1)) →
      (natEnc (f cp)).length ≤ W →
      (TM2Spec.comp mCp mf).timeOf inp ≤ 200000 * C0 * Snode ∧
      (TM2Spec.comp mCp mf).spaceOf inp ≤ 50000 * C0 * Snode := by
    intro f mf Cf hCf_le hCf hfL
    have h0 := hCf cp trivial
    have h1 : Cf * ((convParamsEnc cp).length + 1) ≤ 2 * C0 * W := by
      calc Cf * ((convParamsEnc cp).length + 1) ≤ C0 * (2 * W) := Nat.mul_le_mul hCf_le (by omega)
        _ = 2 * C0 * W := by ring
    have ⟨ht, hs⟩ := tm_comp_ts mCp mf inp hCp_t hCp_s (le_trans h0.1 h1) (le_trans h0.2.1 h1) hInL hCpL hfL
    have h2 : 2 * C0 * W ≤ 2 * (C0 * Snode) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * Snode) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 hW_Snode)
    have h3 : Snode ≤ C0 * Snode := Nat.le_mul_of_pos_left _ h1_C0
    have h4 : 200000 * C0 * Snode = 200000 * (C0 * Snode) := by ring
    have h5 : 50000 * C0 * Snode = 50000 * (C0 * Snode) := by ring
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have hMB := hCpProj cpB tmCpB Cb hCb_le hCb hBL
  have hMB3 := hCpProj cpB3 tmCpB3 Cb3 hCb3_le hCb3 hB3L
  have hMQ := hCpProj cpQ tmCpQ Cq hCq_le hCq hQL
  have hET_L : (nat2Enc (e, t)).length ≤ 4 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hET_t, hET_s⟩ := tm_comp_ts mHdr (TM2Spec.snd convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (snd_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (snd_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hET_L
  have ⟨hE_t0, hE_s0⟩ := tm_comp_ts (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc) inp hET_t hET_s
    (le_trans (fst_t hET_L) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hET_L) (by omega) : _ ≤ 40 * W) hInL hET_L hEL
  have hE_t : mE.timeOf inp ≤ 200000 * C0 * Snode := by
    have : Snode ≤ C0 * Snode := Nat.le_mul_of_pos_left _ h1_C0
    have : 200000 * C0 * Snode = 200000 * (C0 * Snode) := by ring
    exact le_trans hE_t0 (by omega)
  have hE_s : mE.spaceOf inp ≤ 50000 * C0 * Snode := by
    have : Snode ≤ C0 * Snode := Nat.le_mul_of_pos_left _ h1_C0
    have : 50000 * C0 * Snode = 50000 * (C0 * Snode) := by ring
    exact le_trans hE_s0 (by omega)
  have ⟨hBB3_t, hBB3_s, hBB3_o⟩ := tm_pair_ts (TM2Spec.comp mCp tmCpB) (TM2Spec.comp mCp tmCpB3) inp hMB.1 hMB.2 hMB3.1 hMB3.2 hInL hBL hB3L
  have ⟨hQE_t, hQE_s, hQE_o⟩ := tm_pair_ts (TM2Spec.comp mCp tmCpQ) mE inp hMQ.1 hMQ.2 hE_t hE_s hInL hQL hEL
  have ⟨hDH_t0, hDH_s0, hDH_o⟩ := tm_pair_ts _ _ inp hBB3_t hBB3_s hQE_t hQE_s hInL hBB3_o hQE_o
  have hV01PairL : (pairBitEnc fxListListEnc fxListListEnc (V0_list, V1_list)).length ≤ 30 * S := by
    rw [pairBitEnc_length]; dsimp only
    have h1 : (fxListListEnc V0_list).length ≤ 9 * S := hV.2.2.2.2.2.2.1
    have h2 : (fxListListEnc V1_list).length ≤ 9 * S := hV.2.2.2.2.2.2.2
    have h1_S : 20 ≤ S := by
      have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
      calc 20 ≤ 1 * W := by omega
        _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
    omega
  have hU_enc : (fxListListEnc U_list).length ≤ 9 * S := hU.2.2.2.2
  have ⟨hUV_t, hUV_s, hUV_o⟩ := tm_pair_ts tmDnBuildU tmDnBuildV01 inp hU_t hU_s hV_t hV_s hInL hU_enc hV01PairL
  have ⟨hDC_t0, hDC_s0, hDC_o⟩ := tm_pair_ts mDalHdr (TM2Spec.pair tmDnBuildU tmDnBuildV01) inp hDH_t0 hDH_s0 hUV_t hUV_s hInL hDH_o hUV_o
  have hDC_t : mDalCtx.timeOf inp ≤ 8 * 10 ^ 6 * C0 * Ttot := by
    have : 200000 * C0 * Snode = 200000 * (C0 * Snode) := by ring
    have : 8 * 10 ^ 6 * C0 * Ttot = 8 * 10 ^ 6 * (C0 * Ttot) := by ring
    have : S ≤ Snode := by omega
    exact le_trans hDC_t0 (by omega)
  have hDC_s : mDalCtx.spaceOf inp ≤ 8 * 10 ^ 5 * C0 * Stot := by
    have : 50000 * C0 * Snode = 50000 * (C0 * Snode) := by ring
    have : 8 * 10 ^ 5 * C0 * Stot = 8 * 10 ^ 5 * (C0 * Stot) := by ring
    have : S ≤ Snode := by omega
    exact le_trans hDC_s0 (by omega)
  have ⟨hLvl_t0, hLvl_s0⟩ := tm_comp_ts mDalCtx (tmDyadicAlphaLevelsFast M) inp hDC_t hDC_s hDal_t hDal_s hInL hDC_o hLvlL
  have hLvl_t : mLvl.timeOf inp ≤ 2 * 10 ^ 7 * C0 * Ttot := by
    have : 8 * 10 ^ 6 * C0 * Ttot = 8 * 10 ^ 6 * (C0 * Ttot) := by ring
    have : 2 * 10 ^ 7 * C0 * Ttot = 2 * 10 ^ 7 * (C0 * Ttot) := by ring
    have : S ≤ Snode := by omega
    exact le_trans hLvl_t0 (by omega)
  have hLvl_s : mLvl.spaceOf inp ≤ 2 * 10 ^ 6 * C0 * Stot := by
    have : 8 * 10 ^ 5 * C0 * Stot = 8 * 10 ^ 5 * (C0 * Stot) := by ring
    have : 2 * 10 ^ 6 * C0 * Stot = 2 * 10 ^ 6 * (C0 * Stot) := by ring
    have : S ≤ Snode := by omega
    exact le_trans hLvl_s0 (by omega)
  have ⟨hAL_t, hAL_s, hAL_o⟩ := tm_pair_ts mAcc mLvl inp hAcc_t hAcc_s hLvl_t hLvl_s hInL hAccL hLvlL
  have hAdd_ts : tmFxAddLists.timeOf (acc, lvl) ≤ 100 * C0 * S ∧ tmFxAddLists.spaceOf (acc, lvl) ≤ 100 * C0 * S := by
    have h0 := hCadd (acc, lvl) trivial
    have h1_S : 20 ≤ S := by
      have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
      calc 20 ≤ 1 * W := by omega
        _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (acc, lvl)).length + 1 ≤ 100 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * (100 * S) ≤ 100 * C0 * S := by
      calc Cadd * (100 * S) = (100 * Cadd) * S := by ring
        _ ≤ (100 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 hCadd_le)
        _ = 100 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2)⟩
  have ⟨hSum_t0, hSum_s0⟩ := tm_comp_ts (TM2Spec.pair mAcc mLvl) tmFxAddLists inp hAL_t hAL_s hAdd_ts.1 hAdd_ts.2 hInL hAL_o hOutL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mSum inp hCtx_t hCtx_s hSum_t0 hSum_s0 hInL hCtxL' hOutL
  have hEqT : (tmDnAlphaStep M).timeOf inp = (TM2Spec.pair mCtx mSum).timeOf inp := by
    unfold tmDnAlphaStep; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmDnAlphaStep M).spaceOf inp = (TM2Spec.pair mCtx mSum).spaceOf inp := by
    unfold tmDnAlphaStep; exact tmSpecCongr_spaceOf _ _ inp
  have hE1 : 2 * 10 ^ 7 * C0 * Ttot = 2 * 10 ^ 7 * (C0 * Ttot) := by ring
  have hE2 : 2 * 10 ^ 6 * C0 * Stot = 2 * 10 ^ 6 * (C0 * Stot) := by ring
  have hE3 : 100 * C0 * S ≤ 100 * (C0 * Snode) := by
    calc 100 * C0 * S = 100 * (C0 * S) := by ring
      _ ≤ 100 * (C0 * Snode) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left C0 (by omega))
  have hE4 : 10 ^ 9 * C0 * Ttot = 10 ^ 9 * (C0 * Ttot) := by ring
  have hE5 : 10 ^ 9 * C0 * Stot = 10 ^ 9 * (C0 * Stot) := by ring
  have hE6 : S ≤ Snode := by omega
  dsimp only
  change (tmDnAlphaStep M).timeOf inp ≤ _ ∧ (tmDnAlphaStep M).spaceOf inp ≤ _
  rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 9 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 9 * C0 * Stot; omega)⟩

/-- `TM2Spec` for `dyadicNodeRowsFastFn` (single-node dyadic Stage 2 across all `α ∈ alphas`,
chunked into `2 * 2^e` rows of length `2 * Q`). -/
noncomputable def tmDyadicNodeRows
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicNodeInEnc fxListListEnc
      (fun p => dyadicNodeRowsFastFn p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2.1 p.2.2) :=
  let mLeft := TM2Spec.fst (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc)) _
  let mUV := TM2Spec.snd (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc)) _
  let mHdr := TM2Spec.comp mLeft (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
  let mAlphas := TM2Spec.comp mLeft (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
  let mCp := TM2Spec.comp mHdr (TM2Spec.fst convParamsEnc nat2Enc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mE := TM2Spec.comp (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mOne := TM2Spec.const dyadicNodeInEnc natEnc 1
  let mTwo := TM2Spec.const dyadicNodeInEnc natEnc 2
  let mEp2 := TM2Spec.comp (TM2Spec.pair mE mTwo) tmNatAdd
  let m4QH : TM2Spec dyadicNodeInEnc natEnc (fun p => 4 * cpQ p.1.1.1 * 2 ^ p.1.1.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL) (fun p => by dsimp only; rw [pow_add]; ring)
  let mZfx := TM2Spec.const dyadicNodeInEnc fxComplexEnc (0, 0)
  let mAcc0 := TM2Spec.comp (TM2Spec.pair m4QH mZfx) (tmReplicate fxComplexEnc)
  let mCtx := TM2Spec.pair mHdr mUV
  let mFold := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCtx mAcc0) mAlphas)
    (tmListFoldl dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M))
  let mFlat := TM2Spec.comp mFold (TM2Spec.snd dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mEp1 := TM2Spec.comp (TM2Spec.pair mE mOne) tmNatAdd
  let m2H : TM2Spec dyadicNodeInEnc natEnc (fun p => 2 * 2 ^ p.1.1.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL) (fun p => by dsimp only; rw [pow_succ]; ring)
  let m2Q : TM2Spec dyadicNodeInEnc natEnc (fun p => 2 * cpQ p.1.1.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mOne mQ) tmNatShiftL) (fun p => by dsimp only; ring)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2H m2Q) mFlat) (tmListChunkFast fxComplexEnc M)) (fun p => by
    have hgen : ∀ (as : List ℕ) (acc : List FxComplex),
        as.foldl (fun s α => dnAlphaStepFn (s, α)) (((p.1.1, p.2), acc)) =
        ((p.1.1, p.2), as.foldl (fun a α =>
          let U_list := p.2.1.map (stage2BuildUForAlpha (cpQ p.1.1.1) α)
          let vctx : Stage2VCtx := (((cpW1 p.1.1.1, cpQ p.1.1.1), (cpB1 p.1.1.1, cpR2 p.1.1.1)), ((cpPf2 p.1.1.1, p.1.1.2.2), α))
          let V01 := p.2.2.map (stage2BuildV01 vctx)
          fxAddLists (a, dyadicAlphaLevelsFastFn (cpB p.1.1.1) (cpB3 p.1.1.1) (cpQ p.1.1.1) p.1.1.2.1 U_list (V01.map Prod.fst) (V01.map Prod.snd))) acc) := by
      intro as; induction as with
      | nil => intro _; rfl
      | cons α rest ih => intro acc; simp only [List.foldl_cons, dnAlphaStepFn]; exact ih _
    dsimp only [dyadicNodeRowsFastFn, dyadicNodeFlatFastFn]; rw [hgen])

attribute [irreducible] tmDyadicNodeRows

set_option maxHeartbeats 1200000 in
/-- Complexity and exact output/entry bounds for `tmDyadicNodeRows M`. -/
theorem tmDyadicNodeRows_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
      (uNode vNode : List NodePairs) (rho3 A W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB3 cp → 1 ≤ e →
      alphas.length ≤ cpW1 cp → (∀ α ∈ alphas, α < cpW1 cp) →
      (convParamsEnc cp).length + (natEnc (cpQ cp + 1)).length + (natEnc e).length + (natEnc t).length + 60 ≤ W →
      (∀ α < cpW1 cp, (stage2VCtxEnc (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))).length + 20 ≤ W) →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      cpB cp + (natEnc (cpB cp)).length + cpB3 cp + (natEnc (cpB3 cp)).length + 10 * cpB3 cp +
        3 * (natEnc (cpW1 cp * e)).length + (natEnc (8 * cpQ cp * 2 ^ e)).length + 120 ≤ W →
      uNode.length = 2 ^ e → vNode.length = 2 ^ e →
      (∀ u ∈ uNode, u.length ≤ rho3 ∧ (u.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ u, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (∀ v ∈ vNode, v.length ≤ rho3 ∧ (v.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ v, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W ∧
          p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      let inp : DyadicNodeIn := (((cp, (e, t)), alphas), (uNode, vNode))
      let h := 2 ^ e
      let out := dyadicNodeRowsFastFn cp e t alphas uNode vNode
      (tmDyadicNodeRows M).timeOf inp ≤
        C * ((alphas.length + 1) *
              (h * (rho3 + 1) * (W ^ 2 + stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t) +
               e * dyadicMaxLevelMulTime M (cpQ cp) e (cpB3 cp) +
               e * (e + 1) * (h * cpQ cp * W + h * mulTimeBound M (2 * e + 2))) +
             (e + 2) * h * mulTimeBound M (2 * W)) ∧
      (tmDyadicNodeRows M).spaceOf inp ≤
        C * (dyadicMaxLevelMulSpace M (cpQ cp) e (cpB3 cp) +
             h * (rho3 + cpQ cp + 1) * W + (alphas.length + 1) * W +
             (mulTimeBound M (2 * e + 2) + mulTimeBound M (2 * W)) * maxPushCount M.tm) ∧
      out.length = 2 * h ∧
      (∀ r ∈ out, r.length = 2 * cpQ cp ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W ∧
        z.1.natAbs ≤ 2 * alphas.length * e * 2 ^ (3 * cpB3 cp + 24) ∧
        z.2.natAbs ≤ 2 * alphas.length * e * 2 ^ (3 * cpB3 cp + 24)) ∧
      (fxListListEnc out).length ≤ 70 * (h * cpQ cp * W) := by
  obtain ⟨Cas, hCas⟩ := tmDnAlphaStep_bounds M
  obtain ⟨Cdal, hCdal⟩ := tmDyadicAlphaLevelsFast_bounds M
  obtain ⟨Cu, hCu⟩ := tmStage2BuildUForAlpha_bounds
  obtain ⟨Cv, hCv⟩ := tmStage2BuildV01_bounds
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Cch, hCch⟩ := hasTSOOn_tmListChunkFast fxComplexEnc M
  set C0 := Cas + Cq + Crep + Cch + 20
  have hCas_le : Cas ≤ C0 := by dsimp only [C0]; omega
  have hCq_le : Cq ≤ C0 := by dsimp only [C0]; omega
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hCch_le : Cch ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 10 * C0, fun cp e t alphas uNode vNode rho3 A W hW1 hQ hB3 he hAlLen hAlLt hW hVCtxW hMW hW_dal huL hvL hu_ok hv_ok => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set B := cpB cp; set B3 := cpB3 cp
  set B1 := cpB1 cp; set R2 := cpR2 cp; set Pf2 := cpPf2 cp
  set h := 2 ^ e; set ch := stage2ChCost W1 R2 Pf2 t
  set inp : DyadicNodeIn := (((cp, (e, t)), alphas), (uNode, vNode))
  set ctx : DyadicNodeCtx := ((cp, (e, t)), (uNode, vNode))
  set S := h * Q * W
  set Sr := h * (rho3 + 1) * W
  set Snode := h * (rho3 + Q + 1) * W
  set Sal := (alphas.length + 1) * W
  set TmM := dyadicMaxLevelMulTime M Q e B3
  set SmM := dyadicMaxLevelMulSpace M Q e B3
  set TmE := mulTimeBound M (2 * e + 2)
  set TmW := mulTimeBound M (2 * W)
  set Tstep := h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE)
  set Ttot := (alphas.length + 1) * Tstep + (e + 2) * h * TmW
  set Stot := SmM + Snode + Sal + (TmE + TmW) * maxPushCount M.tm
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 20 ≤ W := by omega
  have hSnode_eq : Snode = Sr + S := by dsimp only [Snode, Sr, S]; ring
  have hW_Snode : W ≤ Snode := by
    have : 1 ≤ h * (rho3 + Q + 1) := Nat.mul_pos hh_pos (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * (rho3 + Q + 1)) * W := Nat.mul_le_mul_right W this
  have h1_Snode : 20 ≤ Snode := le_trans hW10 hW_Snode
  have he_le_h : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self
  have hSr_sq : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) := by
    have hWsq : W ≤ W ^ 2 + ch := by
      have : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)
      omega
    exact Nat.mul_le_mul_left _ hWsq
  have hS_mul : S ≤ e * (e + 1) * (S + h * TmE) :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.mul_pos he (Nat.succ_pos e)))
  have hSnode_Tstep : Snode ≤ Tstep := by dsimp only [Tstep]; omega
  have hSal_T : Sal ≤ Ttot := by
    have h1 : W ≤ Tstep := le_trans hW_Snode hSnode_Tstep
    have h2 : Sal ≤ (alphas.length + 1) * Tstep := Nat.mul_le_mul_left _ h1
    dsimp only [Ttot]; omega
  have hSnode_T : Snode ≤ Ttot :=
    le_trans hSnode_Tstep (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _))
  have hS_T : S ≤ Ttot := le_trans (by omega : S ≤ Snode) hSnode_T
  have hSnode_St : Snode ≤ Stot := by dsimp only [Stot]; omega
  have hSal_St : Sal ≤ Stot := by dsimp only [Stot]; omega
  have hS_St : S ≤ Stot := by omega
  -- Size bounds for `W` & encodings:
  have hW_e : (natEnc e).length ≤ (natEnc (W1 * e)).length :=
    natEnc_length_mono (Nat.le_mul_of_pos_left e hW1)
  have hW_dal_e : B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 +
      3 * (natEnc e).length + (natEnc (8 * Q * h)).length + 120 ≤ W := by omega
  have he_W : e + 2 ≤ W := by
    have h1 : e + 1 ≤ (natEnc h).length := by
      dsimp only [h]; rw [natEnc_length]; by_contra hlt; exact lt_irrefl (2 ^ e) (Nat.size_le.mp (show (2 ^ e).size ≤ e by omega))
    have h2 : (natEnc h).length ≤ (natEnc (8 * Q * h)).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (by nlinarith only [hQ, hh_pos])
    omega
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hQL : (natEnc Q).length ≤ W := by have := natEnc_length_mono (show Q ≤ Q + 1 by omega); omega
  have hEL : (natEnc e).length ≤ W := by omega
  have h1L : (natEnc 1).length ≤ W := by have : (1 : ℕ).size = 1 := rfl; rw [natEnc_length, this]; omega
  have h2L : (natEnc 2).length ≤ W := by have : (2 : ℕ).size = 2 := rfl; rw [natEnc_length, this]; omega
  have hEp1L : (natEnc (e + 1)).length ≤ W := hEncLe (e + 1) (by nlinarith only [hQ, hh_pos, he_le_h])
  have hEp2L : (natEnc (e + 2)).length ≤ W := hEncLe (e + 2) (by nlinarith only [hQ, hh_pos, he_le_h])
  have h2HL : (natEnc (2 * h)).length ≤ W := hEncLe (2 * h) (by nlinarith only [hQ, hh_pos])
  have h2QL : (natEnc (2 * Q)).length ≤ W := hEncLe (2 * Q) (by nlinarith only [hQ, hh_pos])
  have h4QHL : (natEnc (4 * Q * h)).length ≤ W := hEncLe (4 * Q * h) (by nlinarith only [hQ, hh_pos])
  have hW1L : (natEnc W1).length ≤ W := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc] at hCpL; simp only [pairBitEnc_length] at hCpL
    dsimp only [W1, cpW1]; omega
  have hAlphasL : (listBitEnc natEnc alphas).length ≤ 3 * Sal := by
    have h0 := listBitEnc_bound_le natEnc (xs := alphas) (W := W) fun α hα =>
      le_trans (natEnc_length_mono (le_of_lt (hAlLt α hα))) hW1L
    calc _ ≤ alphas.length * (3 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (alphas.length + 1) * (3 * W) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = 3 * Sal := by dsimp only [Sal]; ring
  have hUNL : (listBitEnc nodePairsEnc uNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := uNode) (W := 7 * ((rho3 + 1) * W)) fun u hu => by
      have hu1 := listBitEnc_bound_le natFxEnc (xs := u) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hu_ok u hu).2.2 p hp; omega
      calc _ ≤ u.length * (7 * W) := le_trans hu1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hu_ok u hu).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [huL] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hVNL : (listBitEnc nodePairsEnc vNode).length ≤ 15 * Sr := by
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := vNode) (W := 7 * ((rho3 + 1) * W)) fun v hv => by
      have hv1 := listBitEnc_bound_le natFxEnc (xs := v) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hv_ok v hv).2.2 p hp; omega
      calc _ ≤ v.length * (7 * W) := le_trans hv1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hv_ok v hv).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [hvL] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hHdrL : (pairBitEnc convParamsEnc nat2Enc (cp, (e, t))).length ≤ 6 * W := by
    rw [pairBitEnc_length convParamsEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only; omega
  have hUVL : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Sr := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hCtxL : (dyadicNodeCtxEnc ctx).length ≤ 70 * Sr := by
    dsimp only [dyadicNodeCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    omega
  have hLeftL : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc) ((cp, (e, t)), alphas)).length ≤ 20 * Sal := by
    rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sal := Nat.le_mul_of_pos_left W (Nat.succ_pos _); omega
  have hInL : (dyadicNodeInEnc inp).length ≤ 100 * (Snode + Sal) := by
    dsimp only [dyadicNodeInEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hW_u : (natEnc Q).length + (natEnc (Q + 1)).length + (natEnc W1).length + 20 ≤ W := by
    have := convParamsEnc_ge_W1_Q cp; dsimp only [W1, Q] at *; omega
  -- Helper: any `FxComplex` with `natAbs ≤ 2 * (W1 * e) * 2^(3*B3 + 24)` has `fxComplexEnc.length ≤ W`!
  have hFxEncLeW : ∀ z : FxComplex, z.1.natAbs ≤ 2 * (W1 * e) * 2 ^ (3 * B3 + 24) →
      z.2.natAbs ≤ 2 * (W1 * e) * 2 ^ (3 * B3 + 24) → (fxComplexEnc z).length ≤ W := by
    intro z h1 h2
    have hsz : (natEnc (2 * (W1 * e) * 2 ^ (3 * B3 + 24))).length ≤ (natEnc (W1 * e)).length + 3 * B3 + 27 := by
      rw [natEnc_length, natEnc_length]
      have hlt : 2 * (W1 * e) * 2 ^ (3 * B3 + 24) < 2 ^ ((W1 * e).size + 3 * B3 + 26) := by
        have hwe_lt : W1 * e < 2 ^ (W1 * e).size := Nat.lt_size_self (W1 * e)
        calc 2 * (W1 * e) * 2 ^ (3 * B3 + 24) < 2 * 2 ^ (W1 * e).size * 2 ^ (3 * B3 + 24) :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hwe_lt (by decide)) (by positivity)
          _ = 2 ^ ((W1 * e).size + 3 * B3 + 25) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ ((W1 * e).size + 3 * B3 + 26) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.size_le.mpr hlt; omega
    have hle := fxComplexEnc_len_of_natAbs_le h1 h2; omega
  -- Fold invariant over `alphas`:
  set stepA : List FxComplex → ℕ → List FxComplex := fun acc α =>
    let U_list := uNode.map (stage2BuildUForAlpha Q α)
    let vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((Pf2, t), α))
    let V01 := vNode.map (stage2BuildV01 vctx)
    fxAddLists (acc, dyadicAlphaLevelsFastFn B B3 Q e U_list (V01.map Prod.fst) (V01.map Prod.snd))
  set acc0 : List FxComplex := List.replicate (4 * Q * h) (0, 0)
  have hFoldEq : ∀ (k : ℕ), (alphas.take k).foldl (fun s α => dnAlphaStepFn (s, α)) (ctx, acc0) =
      (ctx, (alphas.take k).foldl stepA acc0) := by
    have hgen : ∀ (as : List ℕ) (a : List FxComplex),
        as.foldl (fun s α => dnAlphaStepFn (s, α)) (ctx, a) = (ctx, as.foldl stepA a) := by
      intro as; induction as with
      | nil => intro _; rfl
      | cons α rest ih => intro a; simp only [List.foldl_cons, dnAlphaStepFn, stepA]; exact ih _
    intro k; exact hgen _ _
  have hFoldInv : ∀ k ≤ alphas.length,
      let acc := (alphas.take k).foldl stepA acc0
      acc.length = 4 * Q * h ∧
      (∀ z ∈ acc, z.1.natAbs ≤ 2 * k * e * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs ≤ 2 * k * e * 2 ^ (3 * B3 + 24)) ∧
      (listBitEnc fxComplexEnc acc).length ≤ 30 * S := by
    intro k hk; induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, acc0, List.length_replicate, zero_mul, mul_zero]
      refine ⟨trivial, fun z hz => by rw [List.eq_of_mem_replicate hz]; simp, ?_⟩
      have h0 := listBitEnc_fxComplex_le (xs := List.replicate (4 * Q * h) (0, 0)) (W := 5)
        (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
      rw [List.length_replicate] at h0
      calc _ ≤ (4 * Q * h) * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
        _ = 16 * S := by dsimp only [S]; ring
        _ ≤ 30 * S := by omega
    | succ k ih =>
      have hk_lt : k < alphas.length := by omega
      have hih := ih (by omega)
      set α := alphas[k]'hk_lt
      have hα_lt : α < W1 := hAlLt α (List.getElem_mem hk_lt)
      have htake : alphas.take (k + 1) = alphas.take k ++ [α] := List.take_succ_eq_append_getElem hk_lt
      set prev := (alphas.take k).foldl stepA acc0
      have hnext_eq : (alphas.take (k + 1)).foldl stepA acc0 = stepA prev α := by
        rw [htake, List.foldl_append]; rfl
      rw [hnext_eq]
      set U_list := uNode.map (stage2BuildUForAlpha Q α)
      set vctx : Stage2VCtx := (((W1, Q), (B1, R2)), ((Pf2, t), α))
      set V01 := vNode.map (stage2BuildV01 vctx)
      have hU_ok : ∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
        intro p hp; rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
        have hb := hCu W1 Q α u W hW1 hQ hα_lt hW_u (hu_ok u hu).2.1 (hu_ok u hu).2.2
        exact ⟨hb.2.2.1, hb.2.2.2⟩
      have hV0_ok : ∀ p ∈ V01.map Prod.fst, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
        intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
        have hm := hv_ok v hv
        have hb := hCv W1 Q B1 R2 Pf2 t α v A W hW1 hQ hα_lt (hVCtxW α hα_lt) hMW hm.2.1
          (fun p hp => ⟨(hm.2.2 p hp).1, (hm.2.2 p hp).2.1, (hm.2.2 p hp).2.2.2.1, (hm.2.2 p hp).2.2.2.2⟩)
        exact ⟨hb.2.2.1, fun z hz => (hb.2.2.2.2.1 z hz).2.2⟩
      have hV1_ok : ∀ p ∈ V01.map Prod.snd, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
        intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
        have hm := hv_ok v hv
        have hb := hCv W1 Q B1 R2 Pf2 t α v A W hW1 hQ hα_lt (hVCtxW α hα_lt) hMW hm.2.1
          (fun p hp => ⟨(hm.2.2 p hp).1, (hm.2.2 p hp).2.1, (hm.2.2 p hp).2.2.2.1, (hm.2.2 p hp).2.2.2.2⟩)
        exact ⟨hb.2.2.2.1, fun z hz => (hb.2.2.2.2.2 z hz).2.2⟩
      have hdal := hCdal B B3 Q e U_list (V01.map Prod.fst) (V01.map Prod.snd) W hB3 hQ he hW_dal_e
        (by simp [U_list, huL, h]) (by simp [V01, hvL, h]) (by simp [V01, hvL, h]) hU_ok hV0_ok hV1_ok
      dsimp only at hdal
      have hlen : (stepA prev α).length = 4 * Q * h := by
        dsimp only [stepA]; rw [fxAddLists_length, hih.1, hdal.2.2.1, min_self]
      have hmem : ∀ z ∈ stepA prev α, z.1.natAbs ≤ 2 * (k + 1) * e * 2 ^ (3 * B3 + 24) ∧
          z.2.natAbs ≤ 2 * (k + 1) * e * 2 ^ (3 * B3 + 24) := by
        intro z hz
        have ha := fxAddLists_natAbs_le hih.2.1
          (fun w hw => ⟨le_of_lt (hdal.2.2.2.2 w hw).1, le_of_lt (hdal.2.2.2.2 w hw).2⟩) z hz
        have hrew : 2 * k * e * 2 ^ (3 * B3 + 24) + 2 * e * 2 ^ (3 * B3 + 24) = 2 * (k + 1) * e * 2 ^ (3 * B3 + 24) := by ring
        omega
      have henc : (listBitEnc fxComplexEnc (stepA prev α)).length ≤ 30 * S := by
        have h0 := listBitEnc_fxComplex_le (xs := stepA prev α) (W := W) fun z hz => by
          have hm := hmem z hz
          have hle : 2 * (k + 1) * e * 2 ^ (3 * B3 + 24) ≤ 2 * (W1 * e) * 2 ^ (3 * B3 + 24) := by
            have hkW : k + 1 ≤ W1 := by omega
            calc 2 * (k + 1) * e * 2 ^ (3 * B3 + 24) = (k + 1) * (2 * e * 2 ^ (3 * B3 + 24)) := by ring
              _ ≤ W1 * (2 * e * 2 ^ (3 * B3 + 24)) := Nat.mul_le_mul_right _ hkW
              _ = 2 * (W1 * e) * 2 ^ (3 * B3 + 24) := by ring
          exact hFxEncLeW z (le_trans hm.1 hle) (le_trans hm.2 hle)
        rw [hlen] at h0
        calc _ ≤ (4 * Q * h) * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
          _ = 16 * S := by dsimp only [S]; ring
          _ ≤ 30 * S := by omega
      exact ⟨hlen, hmem, henc⟩
  have hFlat_fin := hFoldInv alphas.length le_rfl
  rw [List.take_length] at hFlat_fin
  set flat := dyadicNodeFlatFastFn cp e t alphas uNode vNode
  have hFlat_len : flat.length = (2 * h) * (2 * Q) := by
    have h0 := hFlat_fin.1; change flat.length = 4 * Q * h at h0; rw [h0]; ring
  have hFlat_enc : (listBitEnc fxComplexEnc flat).length ≤ 30 * S := hFlat_fin.2.2
  -- Chunked output properties:
  set out := dyadicNodeRowsFastFn cp e t alphas uNode vNode
  have hOut_eq : out = chunkExact (2 * h) (2 * Q) flat := chunkExactFast_eq_chunkExact _ hFlat_len
  have hOut_len : out.length = 2 * h := by rw [hOut_eq]; simp [chunkExact]
  have hOut_mem : ∀ r ∈ out, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W ∧
      z.1.natAbs ≤ 2 * alphas.length * e * 2 ^ (3 * B3 + 24) ∧
      z.2.natAbs ≤ 2 * alphas.length * e * 2 ^ (3 * B3 + 24) := by
    intro r hr; rw [hOut_eq] at hr; unfold chunkExact at hr
    rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
    have hi_lt := List.mem_range.mp hi
    have h1 : (i + 1) * (2 * Q) ≤ (2 * h) * (2 * Q) := Nat.mul_le_mul_right _ hi_lt
    have h2 : (i + 1) * (2 * Q) = i * (2 * Q) + 2 * Q := by ring
    refine ⟨by rw [List.length_take, List.length_drop, hFlat_len]; omega, fun z hz => ?_⟩
    have hzf : z ∈ flat := List.mem_of_mem_drop (List.mem_of_mem_take hz)
    have hm := hFlat_fin.2.1 z hzf
    have hle : 2 * alphas.length * e * 2 ^ (3 * B3 + 24) ≤ 2 * (W1 * e) * 2 ^ (3 * B3 + 24) := by
      calc 2 * alphas.length * e * 2 ^ (3 * B3 + 24) = alphas.length * (2 * e * 2 ^ (3 * B3 + 24)) := by ring
        _ ≤ W1 * (2 * e * 2 ^ (3 * B3 + 24)) := Nat.mul_le_mul_right _ hAlLen
        _ = 2 * (W1 * e) * 2 ^ (3 * B3 + 24) := by ring
    exact ⟨hFxEncLeW z (le_trans hm.1 hle) (le_trans hm.2 hle), hm.1, hm.2⟩
  have hOut_enc : (fxListListEnc out).length ≤ 70 * S := by
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := out) (W := 8 * (Q * W)) fun r hr => by
      have h1 := listBitEnc_fxComplex_le (fun z hz => (hOut_mem r hr).2 z hz |>.1)
      rw [(hOut_mem r hr).1] at h1
      calc _ ≤ (2 * Q) * (4 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 8 * (Q * W) := by ring
    rw [hOut_len] at h0; have : 2 ≤ Q * W := by nlinarith only [hQ, hW10]
    calc _ ≤ (2 * h) * (17 * (Q * W)) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 34 * S := by dsimp only [S]; ring
      _ ≤ 70 * S := by omega
  -- Machine time/space bounds matching `tmDyadicNodeRows M`:
  let mLeft := TM2Spec.fst (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
    (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mUV := TM2Spec.snd (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
    (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mHdr := TM2Spec.comp mLeft (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
  let mAlphas := TM2Spec.comp mLeft (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
  let mCp := TM2Spec.comp mHdr (TM2Spec.fst convParamsEnc nat2Enc)
  let mQ := TM2Spec.comp mCp tmCpQ
  let mE := TM2Spec.comp (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mOne := TM2Spec.const dyadicNodeInEnc natEnc 1
  let mTwo := TM2Spec.const dyadicNodeInEnc natEnc 2
  let mEp2 := TM2Spec.comp (TM2Spec.pair mE mTwo) tmNatAdd
  let m4QH : TM2Spec dyadicNodeInEnc natEnc (fun p => 4 * cpQ p.1.1.1 * 2 ^ p.1.1.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL) (fun p => by dsimp only; rw [pow_add]; ring)
  let mZfx := TM2Spec.const dyadicNodeInEnc fxComplexEnc (0, 0)
  let mAcc0 := TM2Spec.comp (TM2Spec.pair m4QH mZfx) (tmReplicate fxComplexEnc)
  let mCtx := TM2Spec.pair mHdr mUV
  let mFold := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCtx mAcc0) mAlphas)
    (tmListFoldl dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M))
  let mFlat := TM2Spec.comp mFold (TM2Spec.snd dyadicNodeCtxEnc (listBitEnc fxComplexEnc))
  let mEp1 := TM2Spec.comp (TM2Spec.pair mE mOne) tmNatAdd
  let m2H : TM2Spec dyadicNodeInEnc natEnc (fun p => 2 * 2 ^ p.1.1.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL) (fun p => by dsimp only; rw [pow_succ]; ring)
  let m2Q : TM2Spec dyadicNodeInEnc natEnc (fun p => 2 * cpQ p.1.1.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mOne mQ) tmNatShiftL) (fun p => by dsimp only; ring)
  set SnAl := Snode + Sal
  have h1_Sal : 20 ≤ Sal := le_trans hW10 (Nat.le_mul_of_pos_left W (Nat.succ_pos _))
  have hSnAl_T : SnAl ≤ 2 * Ttot := by omega
  have hSnAl_St : SnAl ≤ Stot := by dsimp only [Stot, SnAl]; omega
  have hLeft_t : mLeft.timeOf inp ≤ 500 * SnAl := le_trans (fst_t hInL) (by omega)
  have hLeft_s : mLeft.spaceOf inp ≤ 400 * SnAl := le_trans (fst_s hInL) (by omega)
  have hUV_t : mUV.timeOf inp ≤ 500 * SnAl := le_trans (snd_t hInL) (by omega)
  have hUV_s : mUV.spaceOf inp ≤ 400 * SnAl := le_trans (snd_s hInL) (by omega)
  have ⟨hHdr_t0, hHdr_s0⟩ := tm_comp_ts mLeft (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc)) inp hLeft_t hLeft_s
    (le_trans (fst_t hLeftL) (by omega) : _ ≤ 120 * Sal)
    (le_trans (fst_s hLeftL) (by omega) : _ ≤ 100 * Sal)
    hInL hLeftL hHdrL
  have ⟨hAl_t0, hAl_s0⟩ := tm_comp_ts mLeft (TM2Spec.snd (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc)) inp hLeft_t hLeft_s
    (le_trans (snd_t hLeftL) (by omega) : _ ≤ 120 * Sal)
    (le_trans (snd_s hLeftL) (by omega) : _ ≤ 100 * Sal)
    hInL hLeftL hAlphasL
  have hHdr_t : mHdr.timeOf inp ≤ 3000 * SnAl := le_trans hHdr_t0 (by omega)
  have hHdr_s : mHdr.spaceOf inp ≤ 1500 * SnAl := le_trans hHdr_s0 (by omega)
  have hAl_t : mAlphas.timeOf inp ≤ 3000 * SnAl := le_trans hAl_t0 (by omega)
  have hAl_s : mAlphas.spaceOf inp ≤ 1500 * SnAl := le_trans hAl_s0 (by omega)
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mHdr (TM2Spec.fst convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (fst_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hCpL
  have hCq_ts : tmCpQ.timeOf cp ≤ 2 * C0 * W ∧ tmCpQ.spaceOf cp ≤ 2 * C0 * W := by
    have h0 := hCq cp trivial
    have h1 : Cq * ((convParamsEnc cp).length + 1) ≤ 2 * C0 * W := by
      calc Cq * ((convParamsEnc cp).length + 1) ≤ C0 * (2 * W) := Nat.mul_le_mul hCq_le (by omega)
        _ = 2 * C0 * W := by ring
    exact ⟨le_trans h0.1 h1, le_trans h0.2.1 h1⟩
  have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts mCp tmCpQ inp hCp_t0 hCp_s0 hCq_ts.1 hCq_ts.2 hInL hCpL hQL
  have hQ_t : mQ.timeOf inp ≤ 50000 * C0 * SnAl := by
    have : 2 * C0 * W ≤ 2 * (C0 * SnAl) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * SnAl) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 50000 * C0 * SnAl = 50000 * (C0 * SnAl) := by ring
    exact le_trans hQ_t0 (by omega)
  have hQ_s : mQ.spaceOf inp ≤ 10000 * C0 * SnAl := by
    have : 2 * C0 * W ≤ 2 * (C0 * SnAl) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * SnAl) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 10000 * C0 * SnAl = 10000 * (C0 * SnAl) := by ring
    exact le_trans hQ_s0 (by omega)
  have hET_L : (nat2Enc (e, t)).length ≤ 4 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hET_t, hET_s⟩ := tm_comp_ts mHdr (TM2Spec.snd convParamsEnc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (snd_t hHdrL) (by omega) : _ ≤ 40 * W)
    (le_trans (snd_s hHdrL) (by omega) : _ ≤ 40 * W) hInL hHdrL hET_L
  have ⟨hE_t0, hE_s0⟩ := tm_comp_ts (TM2Spec.comp mHdr (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc) inp hET_t hET_s
    (le_trans (fst_t hET_L) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hET_L) (by omega) : _ ≤ 40 * W) hInL hET_L hEL
  have hE_t : mE.timeOf inp ≤ 50000 * SnAl := le_trans hE_t0 (by omega)
  have hE_s : mE.spaceOf inp ≤ 10000 * SnAl := le_trans hE_s0 (by omega)
  have hOne_t : mOne.timeOf inp ≤ 300 * SnAl := by have := tm2Spec_const_timeOf dyadicNodeInEnc natEnc 1 inp; dsimp only [mOne]; omega
  have hOne_s : mOne.spaceOf inp ≤ 150 * SnAl := by have := tm2Spec_const_spaceOf dyadicNodeInEnc natEnc 1 inp; dsimp only [mOne]; omega
  have hTwo_t : mTwo.timeOf inp ≤ 300 * SnAl := by have := tm2Spec_const_timeOf dyadicNodeInEnc natEnc 2 inp; dsimp only [mTwo]; omega
  have hTwo_s : mTwo.spaceOf inp ≤ 150 * SnAl := by have := tm2Spec_const_spaceOf dyadicNodeInEnc natEnc 2 inp; dsimp only [mTwo]; omega
  have hZfx_t : mZfx.timeOf inp ≤ 300 * SnAl := by have := tm2Spec_const_timeOf dyadicNodeInEnc fxComplexEnc (0, 0) inp; dsimp only [mZfx]; omega
  have hZfx_s : mZfx.spaceOf inp ≤ 150 * SnAl := by have := tm2Spec_const_spaceOf dyadicNodeInEnc fxComplexEnc (0, 0) inp; dsimp only [mZfx]; rw [fxComplexEnc_zero_len] at this; omega
  -- `mEp2`, `m4QH`, `mAcc0`, `mCtx`:
  have ⟨hEp2P_t, hEp2P_s, hEp2P_o⟩ := tm_pair_ts mE mTwo inp hE_t hE_s hTwo_t hTwo_s hInL hEL h2L
  have ⟨hEp2_t0, hEp2_s0⟩ := tm_comp_ts (TM2Spec.pair mE mTwo) tmNatAdd inp hEp2P_t hEp2P_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mE, mHdr, mLeft, mTwo, inp]; omega) : _ ≤ 100 * W)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mE, mHdr, mLeft, mTwo, inp]; omega) : _ ≤ 100 * W) hInL hEp2P_o hEp2L
  have hEp2_t : mEp2.timeOf inp ≤ 250000 * SnAl := le_trans hEp2_t0 (by omega)
  have hEp2_s : mEp2.spaceOf inp ≤ 50000 * SnAl := le_trans hEp2_s0 (by omega)
  have ⟨h4QHP_t, h4QHP_s, h4QHP_o⟩ := tm_pair_ts mEp2 mQ inp hEp2_t hEp2_s hQ_t hQ_s hInL hEp2L hQL
  have h4QHeq : Q * 2 ^ (e + 2) = 4 * Q * h := by rw [pow_add]; dsimp only [h]; ring
  have ⟨h4QH_t0, h4QH_s0⟩ := tm_comp_ts (TM2Spec.pair mEp2 mQ) tmNatShiftL inp h4QHP_t h4QHP_s
    (le_trans (tmNatShiftL_timeOf_le _) (by dsimp only [mEp2, mE, mHdr, mLeft, mTwo, mQ, mCp, inp]; change _ ≤ 200 * W; dsimp only [Q] at hQL; omega) : _ ≤ 200 * W)
    (le_trans (tmNatShiftL_spaceOf_le _) (by dsimp only [mEp2, mE, mHdr, mLeft, mTwo, mQ, mCp, inp]; change _ ≤ 200 * W; dsimp only [Q] at hQL; omega) : _ ≤ 200 * W)
    hInL h4QHP_o (by dsimp only [mEp2, mE, mHdr, mLeft, mTwo, mQ, mCp, inp]; change (natEnc (Q * 2 ^ (e + 2))).length ≤ W; rw [h4QHeq]; exact h4QHL : _ ≤ W)
  have h4QH_t : m4QH.timeOf inp ≤ 2 * 10 ^ 6 * C0 * SnAl := by
    rw [show m4QH.timeOf inp = (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL).timeOf inp from tmSpecCongr_timeOf _ _ inp]
    have : 50000 * C0 * SnAl = 50000 * (C0 * SnAl) := by ring
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 2 * 10 ^ 6 * C0 * SnAl = 2 * 10 ^ 6 * (C0 * SnAl) := by ring
    exact le_trans h4QH_t0 (by omega)
  have h4QH_s : m4QH.spaceOf inp ≤ 2 * 10 ^ 5 * C0 * SnAl := by
    rw [show m4QH.spaceOf inp = (TM2Spec.comp (TM2Spec.pair mEp2 mQ) tmNatShiftL).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
    have : 10000 * C0 * SnAl = 10000 * (C0 * SnAl) := by ring
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 2 * 10 ^ 5 * C0 * SnAl = 2 * 10 ^ 5 * (C0 * SnAl) := by ring
    exact le_trans h4QH_s0 (by omega)
  have hAcc0L : (listBitEnc fxComplexEnc acc0).length ≤ 30 * S := (hFoldInv 0 (Nat.zero_le _)).2.2
  have hRep_ts : (tmReplicate fxComplexEnc).timeOf (4 * Q * h, (0, 0)) ≤ 10 * C0 * S ∧
      (tmReplicate fxComplexEnc).spaceOf (4 * Q * h, (0, 0)) ≤ 10 * C0 * S := by
    have hr := hCrep (4 * Q * h, (0, 0)) trivial
    have h1 : (4 * Q * h + 1) * ((natEnc (4 * Q * h)).length + (fxComplexEnc (0, 0)).length + 1) ≤ 10 * S := by
      rw [fxComplexEnc_zero_len]
      have ha : 4 * Q * h + 1 ≤ 5 * (h * Q) := by nlinarith only [hQ, hh_pos]
      have hb : (natEnc (4 * Q * h)).length + 5 + 1 ≤ 2 * W := by omega
      calc _ ≤ (5 * (h * Q)) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 10 * S := by dsimp only [S]; ring
    have h2 : Crep * (10 * S) ≤ 10 * C0 * S := by
      calc Crep * (10 * S) = (10 * Crep) * S := by ring
        _ ≤ (10 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hCrep_le)
        _ = 10 * C0 * S := by ring
    exact ⟨le_trans hr.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2),
      le_trans hr.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2)⟩
  have ⟨hAcc0P_t, hAcc0P_s, hAcc0P_o⟩ := tm_pair_ts m4QH mZfx inp h4QH_t h4QH_s hZfx_t hZfx_s hInL h4QHL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have ⟨hAcc0_t0, hAcc0_s0⟩ := tm_comp_ts (TM2Spec.pair m4QH mZfx) (tmReplicate fxComplexEnc) inp hAcc0P_t hAcc0P_s hRep_ts.1 hRep_ts.2 hInL hAcc0P_o hAcc0L
  have hAcc0_t : mAcc0.timeOf inp ≤ 10 ^ 7 * C0 * SnAl := by
    have : 2 * 10 ^ 6 * C0 * SnAl = 2 * 10 ^ 6 * (C0 * SnAl) := by ring
    have : 10 * C0 * S ≤ 10 * (C0 * SnAl) := by
      calc 10 * C0 * S = 10 * (C0 * S) := by ring
        _ ≤ 10 * (C0 * SnAl) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 (by omega))
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 7 * C0 * SnAl = 10 ^ 7 * (C0 * SnAl) := by ring
    exact le_trans hAcc0_t0 (by omega)
  have hAcc0_s : mAcc0.spaceOf inp ≤ 10 ^ 6 * C0 * SnAl := by
    have : 2 * 10 ^ 5 * C0 * SnAl = 2 * 10 ^ 5 * (C0 * SnAl) := by ring
    have : 10 * C0 * S ≤ 10 * (C0 * SnAl) := by
      calc 10 * C0 * S = 10 * (C0 * S) := by ring
        _ ≤ 10 * (C0 * SnAl) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 (by omega))
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 6 * C0 * SnAl = 10 ^ 6 * (C0 * SnAl) := by ring
    exact le_trans hAcc0_s0 (by omega)
  have hUVL' : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uNode, vNode)).length ≤ 50 * Snode := le_trans hUVL (by omega)
  have hCtxL' : (dyadicNodeCtxEnc ctx).length ≤ 70 * Snode := le_trans hCtxL (by omega)
  have ⟨hCtx_t0, hCtx_s0, _⟩ := tm_pair_ts mHdr mUV inp hHdr_t hHdr_s hUV_t hUV_s hInL hHdrL hUVL'
  have hSt0L : (dyadicNodeStEnc (ctx, acc0)).length ≤ 200 * Snode := by
    dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hSt0_t, hSt0_s, _⟩ := tm_pair_ts mCtx mAcc0 inp hCtx_t0 hCtx_s0 hAcc0_t hAcc0_s hInL hCtxL' hAcc0L
  have ⟨hFIn_t, hFIn_s, hFIn_o⟩ := tm_pair_ts (TM2Spec.pair mCtx mAcc0) mAlphas inp hSt0_t hSt0_s hAl_t hAl_s hInL hSt0L hAlphasL
  -- Fold bounds over `alphas`:
  have hFold_t0 := tmListFoldl_timeOf_le dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M)
    (ctx, acc0) alphas (C0 * Tstep) (200 * Snode) hSt0L
    (fun k s a hk hs ha => by
      rw [hFoldEq k] at hs; subst hs; subst ha
      have hα_lt : alphas[k] < W1 := hAlLt _ (List.getElem_mem hk)
      have hPrev := hFoldInv k (le_of_lt hk)
      have hNext := hFoldInv (k + 1) hk
      have htake : alphas.take (k + 1) = alphas.take k ++ [alphas[k]] := List.take_succ_eq_append_getElem hk
      have hNextL : (listBitEnc fxComplexEnc (dnAlphaStepFn ((ctx, (alphas.take k).foldl stepA acc0), alphas[k])).2).length ≤ 30 * S := by
        have h0 := hNext.2.2; rw [htake, List.foldl_append] at h0; exact h0
      have has := hCas cp e t alphas[k] uNode vNode ((alphas.take k).foldl stepA acc0) rho3 A W
        hW1 hQ hB3 he hα_lt hW (hVCtxW _ hα_lt) hMW hW_dal_e huL hvL hu_ok hv_ok hPrev.2.2 hNextL
      dsimp only at has
      refine ⟨le_trans has.1 (Nat.mul_le_mul_right _ hCas_le), ?_, ?_⟩
      · dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; have := hPrev.2.2; omega
      · dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]
        have h1 : (dnAlphaStepFn ((ctx, (alphas.take k).foldl stepA acc0), alphas[k])).1 = ctx := rfl
        rw [h1]; omega)
  have hFold_s0 := tmListFoldl_spaceOf_le dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M)
    (ctx, acc0) alphas (C0 * Stot) (200 * Snode) W hSt0L
    (fun k s a hk hs ha => by
      rw [hFoldEq k] at hs; subst hs; subst ha
      have hα_lt : alphas[k] < W1 := hAlLt _ (List.getElem_mem hk)
      have hPrev := hFoldInv k (le_of_lt hk)
      have hNext := hFoldInv (k + 1) hk
      have htake : alphas.take (k + 1) = alphas.take k ++ [alphas[k]] := List.take_succ_eq_append_getElem hk
      have hNextL : (listBitEnc fxComplexEnc (dnAlphaStepFn ((ctx, (alphas.take k).foldl stepA acc0), alphas[k])).2).length ≤ 30 * S := by
        have h0 := hNext.2.2; rw [htake, List.foldl_append] at h0; exact h0
      have has := hCas cp e t alphas[k] uNode vNode ((alphas.take k).foldl stepA acc0) rho3 A W
        hW1 hQ hB3 he hα_lt hW (hVCtxW _ hα_lt) hMW hW_dal_e huL hvL hu_ok hv_ok hPrev.2.2 hNextL
      dsimp only at has
      have hSt1 : SmM + Snode + TmE * maxPushCount M.tm ≤ Stot := by
        dsimp only [Stot]; rw [Nat.add_mul]; omega
      refine ⟨le_trans has.2 (Nat.mul_le_mul hCas_le hSt1), ?_,
        le_trans (natEnc_length_mono (le_of_lt hα_lt)) hW1L, ?_⟩
      · dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; have := hPrev.2.2; omega
      · dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]
        have h1 : (dnAlphaStepFn ((ctx, (alphas.take k).foldl stepA acc0), alphas[k])).1 = ctx := rfl
        rw [h1]; omega)
  have hFold_t : (tmListFoldl dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M)).timeOf ((ctx, acc0), alphas) ≤ 2 * 10 ^ 5 * C0 * Ttot := by
    have h1 : C0 * Tstep + 40 * (200 * Snode) + 80 ≤ C0 * Tstep + 8100 * Snode := by omega
    have h2 : alphas.length * (C0 * Tstep + 8100 * Snode) ≤ (alphas.length + 1) * (C0 * Tstep) + 8100 * ((alphas.length + 1) * Snode) := by
      have ha : alphas.length ≤ alphas.length + 1 := Nat.le_succ _
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (by calc alphas.length * (8100 * Snode) = 8100 * (alphas.length * Snode) := by ring
        _ ≤ 8100 * ((alphas.length + 1) * Snode) := Nat.mul_le_mul_left 8100 (Nat.mul_le_mul_right _ ha))
    have h3 : (alphas.length + 1) * (C0 * Tstep) ≤ C0 * Ttot := by
      calc (alphas.length + 1) * (C0 * Tstep) = C0 * ((alphas.length + 1) * Tstep) := by ring
        _ ≤ C0 * Ttot := Nat.mul_le_mul_left C0 (by dsimp only [Ttot]; omega)
    have h4 : (alphas.length + 1) * Snode ≤ C0 * Ttot := by
      calc (alphas.length + 1) * Snode ≤ (alphas.length + 1) * Tstep := Nat.mul_le_mul_left _ hSnode_Tstep
        _ ≤ Ttot := by dsimp only [Ttot]; omega
        _ ≤ C0 * Ttot := Nat.le_mul_of_pos_left _ h1_C0
    have h5 : SnAl ≤ 2 * (C0 * Ttot) := le_trans hSnAl_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1_C0))
    have h6 : 8 * alphas.length * (C0 * Tstep + 40 * (200 * Snode) + 80) ≤ 8 * ((alphas.length + 1) * (C0 * Tstep) + 8100 * ((alphas.length + 1) * Snode)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 8 (le_trans (Nat.mul_le_mul_left _ h1) h2)
    have h7 : 2 * 10 ^ 5 * C0 * Ttot = 2 * 10 ^ 5 * (C0 * Ttot) := by ring
    have h8 : Snode ≤ SnAl := by dsimp only [SnAl]; omega
    have h9 : Sal ≤ SnAl := by dsimp only [SnAl]; omega
    exact le_trans hFold_t0 (by omega)
  have hFold_s : (tmListFoldl dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M)).spaceOf ((ctx, acc0), alphas) ≤ 10 ^ 5 * C0 * Stot := by
    have : SnAl ≤ C0 * Stot := le_trans hSnAl_St (Nat.le_mul_of_pos_left _ h1_C0)
    have : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
    exact le_trans hFold_s0 (by omega)
  have hFinStEq : alphas.foldl (fun s α => dnAlphaStepFn (s, α)) (ctx, acc0) = (ctx, flat) := by
    have h0 := hFoldEq alphas.length; rw [List.take_length] at h0; exact h0
  have hFinStL : (dyadicNodeStEnc (alphas.foldl (fun s α => dnAlphaStepFn (s, α)) (ctx, acc0))).length ≤ 200 * Snode := by
    rw [hFinStEq]; dsimp only [dyadicNodeStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hF_t0, hF_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mCtx mAcc0) mAlphas)
    (tmListFoldl dyadicNodeStEnc natEnc dnAlphaStepFn (tmDnAlphaStep M)) inp hFIn_t hFIn_s hFold_t hFold_s hInL hFIn_o hFinStL
  have hF_t : mFold.timeOf inp ≤ 2 * 10 ^ 8 * C0 * Ttot := by
    have : 10 ^ 7 * C0 * SnAl ≤ 2 * 10 ^ 7 * (C0 * Ttot) := by
      calc 10 ^ 7 * C0 * SnAl = 10 ^ 7 * (C0 * SnAl) := by ring
        _ ≤ 10 ^ 7 * (C0 * (2 * Ttot)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 hSnAl_T)
        _ = 2 * 10 ^ 7 * (C0 * Ttot) := by ring
    have : 2 * 10 ^ 5 * C0 * Ttot = 2 * 10 ^ 5 * (C0 * Ttot) := by ring
    have : SnAl ≤ 2 * (C0 * Ttot) := le_trans hSnAl_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1_C0))
    have : 2 * 10 ^ 8 * C0 * Ttot = 2 * 10 ^ 8 * (C0 * Ttot) := by ring
    have : Snode ≤ SnAl := by dsimp only [SnAl]; omega
    have : Sal ≤ SnAl := by dsimp only [SnAl]; omega
    exact le_trans hF_t0 (by omega)
  have hF_s : mFold.spaceOf inp ≤ 10 ^ 7 * C0 * Stot := by
    have : 10 ^ 6 * C0 * SnAl ≤ 10 ^ 6 * (C0 * Stot) := by
      calc 10 ^ 6 * C0 * SnAl = 10 ^ 6 * (C0 * SnAl) := by ring
        _ ≤ 10 ^ 6 * (C0 * Stot) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 hSnAl_St)
    have : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
    have : SnAl ≤ C0 * Stot := le_trans hSnAl_St (Nat.le_mul_of_pos_left _ h1_C0)
    have : 10 ^ 7 * C0 * Stot = 10 ^ 7 * (C0 * Stot) := by ring
    have : Snode ≤ SnAl := by dsimp only [SnAl]; omega
    have : Sal ≤ SnAl := by dsimp only [SnAl]; omega
    exact le_trans hF_s0 (by omega)
  have ⟨hFl_t0, hFl_s0⟩ := tm_comp_ts mFold (TM2Spec.snd dyadicNodeCtxEnc (listBitEnc fxComplexEnc)) inp hF_t hF_s
    (le_trans (snd_t hFinStL) (by omega) : _ ≤ 1000 * Snode)
    (le_trans (snd_s hFinStL) (by omega) : _ ≤ 800 * Snode)
    hInL hFinStL (by rw [hFinStEq]; exact hFlat_enc : _ ≤ 30 * S)
  have hFl_t : mFlat.timeOf inp ≤ 5 * 10 ^ 8 * C0 * Ttot := by
    have : 2 * 10 ^ 8 * C0 * Ttot = 2 * 10 ^ 8 * (C0 * Ttot) := by ring
    have : 5 * 10 ^ 8 * C0 * Ttot = 5 * 10 ^ 8 * (C0 * Ttot) := by ring
    have : SnAl ≤ 2 * (C0 * Ttot) := le_trans hSnAl_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1_C0))
    have : Snode ≤ SnAl := by dsimp only [SnAl]; omega
    exact le_trans hFl_t0 (by omega)
  have hFl_s : mFlat.spaceOf inp ≤ 2 * 10 ^ 7 * C0 * Stot := by
    have : 10 ^ 7 * C0 * Stot = 10 ^ 7 * (C0 * Stot) := by ring
    have : 2 * 10 ^ 7 * C0 * Stot = 2 * 10 ^ 7 * (C0 * Stot) := by ring
    have : SnAl ≤ C0 * Stot := le_trans hSnAl_St (Nat.le_mul_of_pos_left _ h1_C0)
    have : Snode ≤ SnAl := by dsimp only [SnAl]; omega
    exact le_trans hFl_s0 (by omega)
  -- `m2H`, `m2Q`, `tmListChunkFast`:
  have ⟨hEp1P_t, hEp1P_s, hEp1P_o⟩ := tm_pair_ts mE mOne inp hE_t hE_s hOne_t hOne_s hInL hEL h1L
  have ⟨hEp1_t0, hEp1_s0⟩ := tm_comp_ts (TM2Spec.pair mE mOne) tmNatAdd inp hEp1P_t hEp1P_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mE, mHdr, mLeft, mOne, inp]; omega) : _ ≤ 100 * W)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mE, mHdr, mLeft, mOne, inp]; omega) : _ ≤ 100 * W) hInL hEp1P_o hEp1L
  have ⟨h2HP_t, h2HP_s, h2HP_o⟩ := tm_pair_ts mEp1 mOne inp (le_trans hEp1_t0 (by omega) : _ ≤ 250000 * SnAl) (le_trans hEp1_s0 (by omega) : _ ≤ 50000 * SnAl) hOne_t hOne_s hInL hEp1L h1L
  have h2Heq : 1 * 2 ^ (e + 1) = 2 * h := by rw [pow_succ]; dsimp only [h]; ring
  have ⟨h2H_t0, h2H_s0⟩ := tm_comp_ts (TM2Spec.pair mEp1 mOne) tmNatShiftL inp h2HP_t h2HP_s
    (le_trans (tmNatShiftL_timeOf_le _) (by dsimp only [mEp1, mE, mHdr, mLeft, mOne, inp]; omega) : _ ≤ 200 * W)
    (le_trans (tmNatShiftL_spaceOf_le _) (by dsimp only [mEp1, mE, mHdr, mLeft, mOne, inp]; omega) : _ ≤ 200 * W)
    hInL h2HP_o (by dsimp only [mEp1, mE, mHdr, mLeft, mOne, inp]; rw [h2Heq]; exact h2HL : _ ≤ W)
  have h2H_t : m2H.timeOf inp ≤ 2 * 10 ^ 6 * SnAl := by
    rw [show m2H.timeOf inp = (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL).timeOf inp from tmSpecCongr_timeOf _ _ inp]
    exact le_trans h2H_t0 (by omega)
  have h2H_s : m2H.spaceOf inp ≤ 2 * 10 ^ 5 * SnAl := by
    rw [show m2H.spaceOf inp = (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
    exact le_trans h2H_s0 (by omega)
  have ⟨h2QP_t, h2QP_s, h2QP_o⟩ := tm_pair_ts mOne mQ inp hOne_t hOne_s hQ_t hQ_s hInL h1L hQL
  have h2Qeq : Q * 2 ^ 1 = 2 * Q := by ring
  have ⟨h2Q_t0, h2Q_s0⟩ := tm_comp_ts (TM2Spec.pair mOne mQ) tmNatShiftL inp h2QP_t h2QP_s
    (le_trans (tmNatShiftL_timeOf_le _) (by dsimp only [mOne, mQ, mCp, mHdr, mLeft, inp]; dsimp only [Q] at hQL; omega) : _ ≤ 200 * W)
    (le_trans (tmNatShiftL_spaceOf_le _) (by dsimp only [mOne, mQ, mCp, mHdr, mLeft, inp]; dsimp only [Q] at hQL; omega) : _ ≤ 200 * W)
    hInL h2QP_o (by dsimp only [mOne, mQ, mCp, mHdr, mLeft, inp]; change (natEnc (Q * 2 ^ 1)).length ≤ W; rw [h2Qeq]; exact h2QL : _ ≤ W)
  have h2Q_t : m2Q.timeOf inp ≤ 5 * 10 ^ 5 * C0 * SnAl := by
    rw [show m2Q.timeOf inp = (TM2Spec.comp (TM2Spec.pair mOne mQ) tmNatShiftL).timeOf inp from tmSpecCongr_timeOf _ _ inp]
    have : 50000 * C0 * SnAl = 50000 * (C0 * SnAl) := by ring
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 5 * 10 ^ 5 * C0 * SnAl = 5 * 10 ^ 5 * (C0 * SnAl) := by ring
    exact le_trans h2Q_t0 (by omega)
  have h2Q_s : m2Q.spaceOf inp ≤ 10 ^ 5 * C0 * SnAl := by
    rw [show m2Q.spaceOf inp = (TM2Spec.comp (TM2Spec.pair mOne mQ) tmNatShiftL).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
    have : 10000 * C0 * SnAl = 10000 * (C0 * SnAl) := by ring
    have : SnAl ≤ C0 * SnAl := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 5 * C0 * SnAl = 10 ^ 5 * (C0 * SnAl) := by ring
    exact le_trans h2Q_s0 (by omega)
  have hCh_ts : (tmListChunkFast fxComplexEnc M).timeOf ((2 * h, 2 * Q), flat) ≤ 200 * C0 * Ttot ∧
      (tmListChunkFast fxComplexEnc M).spaceOf ((2 * h, 2 * Q), flat) ≤ 100 * C0 * Stot := by
    have h0 := hCch ((2 * h, 2 * Q), flat) hFlat_len; dsimp only at h0
    have h2h_sz : (natEnc (2 * h)).length + 1 ≤ 2 * (e + 2) := by
      rw [natEnc_length]; have hlt : 2 * h < 2 ^ (e + 2) := by dsimp only [h]; rw [pow_add]; have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega
      have := Nat.size_le.mpr hlt; omega
    have hmle : mulTimeBound M ((natEnc (2 * h)).length + (natEnc (2 * Q)).length) ≤ TmW :=
      mulTimeBound_mono M (by omega)
    have hT1' : ((natEnc (2 * h)).length + 1) * ((listBitEnc fxComplexEnc flat).length + (2 * h + 1) *
        ((natEnc (2 * h)).length + (natEnc (2 * Q)).length + 1 + mulTimeBound M ((natEnc (2 * h)).length + (natEnc (2 * Q)).length))) ≤
        200 * Ttot := by
      have ha : (listBitEnc fxComplexEnc flat).length + (2 * h + 1) *
          ((natEnc (2 * h)).length + (natEnc (2 * Q)).length + 1 + mulTimeBound M ((natEnc (2 * h)).length + (natEnc (2 * Q)).length)) ≤
          40 * S + 3 * h * TmW := by
        have hb1 : (2 * h + 1) * ((natEnc (2 * h)).length + (natEnc (2 * Q)).length + 1) ≤ 10 * S := by
          have : 2 * h + 1 ≤ 3 * h := by omega
          have : (natEnc (2 * h)).length + (natEnc (2 * Q)).length + 1 ≤ 3 * W := by omega
          calc _ ≤ (3 * h) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 9 * (h * W) := by ring
            _ ≤ 9 * S := Nat.mul_le_mul_left 9 (by dsimp only [S]; calc h * W = h * (1 * W) := by ring
                _ ≤ h * (Q * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hQ)
                _ = h * Q * W := by ring)
            _ ≤ 10 * S := by omega
        have hb2 : (2 * h + 1) * mulTimeBound M ((natEnc (2 * h)).length + (natEnc (2 * Q)).length) ≤ 3 * h * TmW := by
          calc _ ≤ (3 * h) * TmW := Nat.mul_le_mul (by omega) hmle
            _ = 3 * h * TmW := by ring
        rw [Nat.mul_add]; omega
      have hES : (e + 2) * S ≤ 2 * Ttot := by
        have : e + 2 ≤ 2 * (e * (e + 1)) := by nlinarith only [he]
        have h1 : (e + 2) * S ≤ 2 * (e * (e + 1) * S) := by
          calc (e + 2) * S ≤ (2 * (e * (e + 1))) * S := Nat.mul_le_mul_right S this
            _ = 2 * (e * (e + 1) * S) := by ring
        have h2 : e * (e + 1) * S ≤ Ttot := by
          have : e * (e + 1) * S ≤ e * (e + 1) * (S + h * TmE) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          have : e * (e + 1) * (S + h * TmE) ≤ Tstep := by dsimp only [Tstep]; omega
          exact le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _))
        omega
      calc _ ≤ (2 * (e + 2)) * (40 * S + 3 * h * TmW) := Nat.mul_le_mul h2h_sz ha
        _ = 80 * ((e + 2) * S) + 6 * ((e + 2) * h * TmW) := by ring
        _ ≤ 80 * (2 * Ttot) + 6 * Ttot := by
          have : (e + 2) * h * TmW ≤ Ttot := by dsimp only [Ttot]; omega
          omega
        _ ≤ 200 * Ttot := by omega
    have hS1 : (listBitEnc fxComplexEnc flat).length + (2 * h + 1) *
        ((natEnc (2 * h)).length + (natEnc (2 * Q)).length + 1) +
        mulTimeBound M ((natEnc (2 * h)).length + (natEnc (2 * Q)).length) * maxPushCount M.tm ≤ 50 * Stot := by
      have hb1 : (2 * h + 1) * ((natEnc (2 * h)).length + (natEnc (2 * Q)).length + 1) ≤ 10 * S := by
        calc _ ≤ (3 * h) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 9 * (h * W) := by ring
          _ ≤ 9 * S := Nat.mul_le_mul_left 9 (by dsimp only [S]; calc h * W = h * (1 * W) := by ring
              _ ≤ h * (Q * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hQ)
              _ = h * Q * W := by ring)
          _ ≤ 10 * S := by omega
      have hb2 : mulTimeBound M ((natEnc (2 * h)).length + (natEnc (2 * Q)).length) * maxPushCount M.tm ≤ Stot := by
        calc _ ≤ TmW * maxPushCount M.tm := Nat.mul_le_mul_right _ hmle
          _ ≤ Stot := by dsimp only [Stot]; rw [Nat.add_mul]; omega
      omega
    have hC1 : Cch * (200 * Ttot) ≤ 200 * C0 * Ttot := by
      calc Cch * (200 * Ttot) = (200 * Cch) * Ttot := by ring
        _ ≤ (200 * C0) * Ttot := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200 hCch_le)
        _ = 200 * C0 * Ttot := by ring
    have hC2 : Cch * (50 * Stot) ≤ 100 * C0 * Stot := by
      calc Cch * (50 * Stot) = (50 * Cch) * Stot := by ring
        _ ≤ (100 * C0) * Stot := Nat.mul_le_mul_right _ (by have := hCch_le; omega)
        _ = 100 * C0 * Stot := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cch hT1') hC1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cch hS1) hC2)⟩
  have ⟨h2HQ_t, h2HQ_s, h2HQ_o⟩ := tm_pair_ts m2H m2Q inp h2H_t h2H_s h2Q_t h2Q_s hInL h2HL h2QL
  have ⟨hChIn_t, hChIn_s, hChIn_o⟩ := tm_pair_ts (TM2Spec.pair m2H m2Q) mFlat inp h2HQ_t h2HQ_s hFl_t hFl_s hInL h2HQ_o (by rw [hFinStEq]; exact hFlat_enc : _ ≤ 30 * S)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair m2H m2Q) mFlat) (tmListChunkFast fxComplexEnc M) inp
    hChIn_t hChIn_s (by rw [hFinStEq]; exact hCh_ts.1 : _ ≤ 200 * C0 * Ttot) (by rw [hFinStEq]; exact hCh_ts.2 : _ ≤ 100 * C0 * Stot) hInL hChIn_o (by rw [hFinStEq]; exact hOut_enc : _ ≤ 70 * S)
  have hEqT : (tmDyadicNodeRows M).timeOf inp =
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2H m2Q) mFlat) (tmListChunkFast fxComplexEnc M)).timeOf inp := by
    unfold tmDyadicNodeRows; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmDyadicNodeRows M).spaceOf inp =
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2H m2Q) mFlat) (tmListChunkFast fxComplexEnc M)).spaceOf inp := by
    unfold tmDyadicNodeRows; exact tmSpecCongr_spaceOf _ _ inp
  dsimp only
  rw [hEqT, hEqS]
  have hE1 : 5 * 10 ^ 8 * C0 * Ttot = 5 * 10 ^ 8 * (C0 * Ttot) := by ring
  have hE2 : 2 * 10 ^ 7 * C0 * Stot = 2 * 10 ^ 7 * (C0 * Stot) := by ring
  have hE3 : 5 * 10 ^ 5 * C0 * SnAl ≤ 10 ^ 6 * (C0 * Ttot) := by
    calc 5 * 10 ^ 5 * C0 * SnAl = 5 * 10 ^ 5 * (C0 * SnAl) := by ring
      _ ≤ 5 * 10 ^ 5 * (C0 * (2 * Ttot)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 hSnAl_T)
      _ = 10 ^ 6 * (C0 * Ttot) := by ring
  have hE4 : 10 ^ 5 * C0 * SnAl ≤ 10 ^ 5 * (C0 * Stot) := by
    calc 10 ^ 5 * C0 * SnAl = 10 ^ 5 * (C0 * SnAl) := by ring
      _ ≤ 10 ^ 5 * (C0 * Stot) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 hSnAl_St)
  have hE5 : 200 * C0 * Ttot = 200 * (C0 * Ttot) := by ring
  have hE6 : 100 * C0 * Stot = 100 * (C0 * Stot) := by ring
  have hE7 : SnAl ≤ 2 * (C0 * Ttot) := le_trans hSnAl_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1_C0))
  have hE8 : SnAl ≤ C0 * Stot := le_trans hSnAl_St (Nat.le_mul_of_pos_left _ h1_C0)
  have hE9 : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
  have hE10 : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 10 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 10 * C0 * Stot; omega),
    hOut_len, hOut_mem, hOut_enc⟩

/-! ## Section 4: `tmDyadicStage2` (Full Multi-Node Dyadic Stage 2 + Transpose) -/

abbrev DyadicStage2Hdr := (ConvParams × (ℕ × ℕ)) × List ℕ
abbrev dyadicStage2HdrEnc : DyadicStage2Hdr → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc)

abbrev DyadicStage2In := DyadicStage2Hdr × (List (List NodePairs) × List (List NodePairs))
abbrev dyadicStage2InEnc : DyadicStage2In → List Bool :=
  pairBitEnc dyadicStage2HdrEnc
    (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)))

/-- Top-level `TM2Spec` for `dyadicStage2FastFn` (which equals `dyadicStage2Fn` by `dyadicStage2FastFn_eq`):
evaluates dyadic Stage 2 at all `J = 2^s` DFT nodes and transposes `(k < J, w < 2*h) ↦ (w < 2*h, k < J)`. -/
noncomputable def tmDyadicStage2
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicStage2InEnc (listBitEnc fxListListEnc)
      (fun p => dyadicStage2FastFn p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2.1 p.2.2) :=
  let eNodePair := pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)
  let mHdr := TM2Spec.fst dyadicStage2HdrEnc (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)))
  let mUV := TM2Spec.snd dyadicStage2HdrEnc (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)))
  let mCpEt := TM2Spec.comp mHdr (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
  let mCp := TM2Spec.comp mCpEt (TM2Spec.fst convParamsEnc nat2Enc)
  let mS := TM2Spec.comp mCp tmCpS
  let mE := TM2Spec.comp (TM2Spec.comp mCpEt (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mOne := TM2Spec.const dyadicStage2InEnc natEnc 1
  let mJ : TM2Spec dyadicStage2InEnc natEnc (fun p => cpJ p.1.1.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mS mOne) tmNatShiftL) (fun p => by dsimp only [cpJ]; ring)
  let mEp1 := TM2Spec.comp (TM2Spec.pair mE mOne) tmNatAdd
  let m2H : TM2Spec dyadicStage2InEnc natEnc (fun p => 2 * 2 ^ p.1.1.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL) (fun p => by dsimp only; rw [pow_succ]; ring)
  let mZipped := TM2Spec.comp mUV (tmZipList (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mNodeStep : TM2Spec dyadicNodeInEnc (pairBitEnc dyadicStage2HdrEnc fxListListEnc)
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) :=
    TM2Spec.pair (TM2Spec.fst dyadicStage2HdrEnc eNodePair) (tmDyadicNodeRows M)
  let mRowsByNode := TM2Spec.comp (TM2Spec.pair mHdr mZipped)
    (tmListScanMap dyadicStage2HdrEnc eNodePair fxListListEnc
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) mNodeStep)
  let mFlat := TM2Spec.comp mRowsByNode (tmListFlatten (listBitEnc fxComplexEnc))
  let mTr := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ m2H) mFlat)
    (tmFloydTransposeTyped (listBitEnc fxComplexEnc) [] M)
  let mChunk := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2H mJ) mTr)
    (tmListChunkFast (listBitEnc fxComplexEnc) M)
  tmSpecCongr mChunk (fun _ => by
    dsimp only [dyadicStage2FastFn]
    rw [listScanMap_constState_eq (g := fun (hdr : DyadicStage2Hdr) (uv : List NodePairs × List NodePairs) => dyadicNodeRowsFastFn hdr.1.1 hdr.1.2.1 hdr.1.2.2 hdr.2 uv.1 uv.2)])

attribute [irreducible] tmDyadicStage2

set_option maxHeartbeats 1200000 in
/-- Top-level complexity and exact output/entry bounds for `tmDyadicStage2 M`:
matches the near-diagonal analysis of Section 4.3 of `Paper/main.tex` with ZERO extra `h` factor in polynomial multiplication! -/
theorem tmDyadicStage2_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (e t : ℕ) (alphas : List ℕ)
      (uByNode vByNode : List (List NodePairs)) (rho3 A W : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB3 cp → 1 ≤ e →
      alphas.length ≤ cpW1 cp → (∀ α ∈ alphas, α < cpW1 cp) →
      (convParamsEnc cp).length + (natEnc (cpQ cp + 1)).length + (natEnc e).length + (natEnc t).length +
        cpS cp + (natEnc (cpJ cp)).length + 60 ≤ W →
      (∀ α < cpW1 cp, (stage2VCtxEnc (((cpW1 cp, cpQ cp), (cpB1 cp, cpR2 cp)), ((cpPf2 cp, t), α))).length + 20 ≤ W) →
      3 * (natEnc (cpW1 cp * A)).length + 20 ≤ W →
      cpB cp + (natEnc (cpB cp)).length + cpB3 cp + (natEnc (cpB3 cp)).length + 10 * cpB3 cp +
        3 * (natEnc (cpW1 cp * e)).length + (natEnc (8 * cpQ cp * 2 ^ e)).length + 120 ≤ W →
      uByNode.length = cpJ cp → vByNode.length = cpJ cp →
      (∀ uNode ∈ uByNode, uNode.length = 2 ^ e ∧
        ∀ u ∈ uNode, u.length ≤ rho3 ∧ (u.map Prod.fst).Pairwise (· < ·) ∧
          ∀ p ∈ u, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (∀ vNode ∈ vByNode, vNode.length = 2 ^ e ∧
        ∀ v ∈ vNode, v.length ≤ rho3 ∧ (v.map Prod.fst).Pairwise (· < ·) ∧
          ∀ p ∈ v, p.1 < cpQ cp * cpW1 cp ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W ∧
            p.2.1.natAbs ≤ A ∧ p.2.2.natAbs ≤ A) →
      let inp : DyadicStage2In := (((cp, (e, t)), alphas), (uByNode, vByNode))
      let J := cpJ cp
      let h := 2 ^ e
      let out := dyadicStage2FastFn cp e t alphas uByNode vByNode
      out = dyadicStage2Fn cp e t alphas uByNode vByNode ∧
      (tmDyadicStage2 M).timeOf inp ≤
        C * (J * ((alphas.length + 1) *
              (h * (rho3 + 1) * (W ^ 2 + stage2ChCost (cpW1 cp) (cpR2 cp) (cpPf2 cp) t) +
               e * dyadicMaxLevelMulTime M (cpQ cp) e (cpB3 cp) +
               e * (e + 1) * (h * cpQ cp * W + h * mulTimeBound M (2 * e + 2))) +
              (e + 2) * h * mulTimeBound M (2 * W)) +
             (e + 2) * J * h * cpQ cp * W) ∧
      (tmDyadicStage2 M).spaceOf inp ≤
        C * (dyadicMaxLevelMulSpace M (cpQ cp) e (cpB3 cp) +
             J * h * (rho3 + cpQ cp + 1) * W + (alphas.length + 1) * W +
             (mulTimeBound M (2 * e + 2) + mulTimeBound M (2 * W)) * maxPushCount M.tm) ∧
      out.length = 2 * h ∧
      (∀ Zw ∈ out, Zw.length = J ∧ ∀ r ∈ Zw, r.length = 2 * cpQ cp ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W) := by
  obtain ⟨Cnr, hCnr⟩ := tmDyadicNodeRows_bounds M
  obtain ⟨Cs, hCs⟩ := isLinM_tmCpS
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten (listBitEnc fxComplexEnc)
  obtain ⟨Ctr, hCtr⟩ := hasTSOOn_tmFloydTransposeTyped (listBitEnc fxComplexEnc) [] M
  obtain ⟨Cch, hCch⟩ := hasTSOOn_tmListChunkFast (listBitEnc fxComplexEnc) M
  set C0 := Cnr + Cs + Cfl + Ctr + Cch + 1000
  have hCnr_le : Cnr ≤ C0 := by dsimp only [C0]; omega
  have hCs_le : Cs ≤ C0 := by dsimp only [C0]; omega
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hCtr_le : Ctr ≤ C0 := by dsimp only [C0]; omega
  have hCch_le : Cch ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  have h1000_C0 : 1000 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 9 * C0, fun cp e t alphas uByNode vByNode rho3 A W hW1 hQ hB3 he hAlLen hAlLt hW hVCtxW hMW hW_dal huBL hvBL huB_ok hvB_ok => ?_⟩
  set W1 := cpW1 cp; set Q := cpQ cp; set B := cpB cp; set B3 := cpB3 cp
  set B1 := cpB1 cp; set R2 := cpR2 cp; set Pf2 := cpPf2 cp
  set J := cpJ cp; set h := 2 ^ e; set ch := stage2ChCost W1 R2 Pf2 t
  set inp : DyadicStage2In := (((cp, (e, t)), alphas), (uByNode, vByNode))
  set hdr : DyadicStage2Hdr := ((cp, (e, t)), alphas)
  set S := h * Q * W
  set Sr := h * (rho3 + 1) * W
  set Snode := h * (rho3 + Q + 1) * W
  set Sal := (alphas.length + 1) * W
  set TmM := dyadicMaxLevelMulTime M Q e B3
  set SmM := dyadicMaxLevelMulSpace M Q e B3
  set TmE := mulTimeBound M (2 * e + 2)
  set TmW := mulTimeBound M (2 * W)
  set Tnode := (alphas.length + 1) * (h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE)) + (e + 2) * h * TmW
  set Ttot := J * Tnode + (e + 2) * J * S
  set Stot := SmM + J * Snode + Sal + (TmE + TmW) * maxPushCount M.tm
  have hJ_pos : 1 ≤ J := Nat.one_le_two_pow
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 20 ≤ W := by omega
  have he_le_h : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self
  have hSnode_eq : Snode = Sr + S := by dsimp only [Snode, Sr, S]; ring
  have hW_Snode : W ≤ Snode := by
    have : 1 ≤ h * (rho3 + Q + 1) := Nat.mul_pos hh_pos (by omega)
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * (rho3 + Q + 1)) * W := Nat.mul_le_mul_right W this
  have h1_JSn : 20 ≤ J * Snode := le_trans (le_trans hW10 hW_Snode) (Nat.le_mul_of_pos_left _ hJ_pos)
  have hSnode_Tn : Snode ≤ Tnode := by
    have hSr : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) :=
      Nat.mul_le_mul_left _ (by have : W ≤ W ^ 2 := (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)); omega)
    have hS1 : S ≤ e * (e + 1) * (S + h * TmE) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.mul_pos he (Nat.succ_pos e)))
    have h1 : Snode ≤ h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE) := by omega
    exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _))
  have hJSnode_T : J * Snode ≤ Ttot := le_trans (Nat.mul_le_mul_left J hSnode_Tn) (Nat.le_add_right _ _)
  have hJS_T : J * S ≤ Ttot := le_trans (Nat.mul_le_mul_left J (by omega : S ≤ Snode)) hJSnode_T
  have hSal_T : Sal ≤ Ttot := by
    have h1 : W ≤ h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE) := by
      have : W ≤ Sr := by
        have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
        calc W = 1 * W := (one_mul W).symm
          _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
      have hSr : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) :=
        Nat.mul_le_mul_left _ (by have : W ≤ W ^ 2 := (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)); omega)
      omega
    have h2 : Sal ≤ Tnode := le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
    exact le_trans h2 (le_trans (Nat.le_mul_of_pos_left _ hJ_pos) (Nat.le_add_right _ _))
  have hSnAl_T : J * Snode + Sal ≤ 2 * Ttot := by omega
  have hSnAl_St : J * Snode + Sal ≤ Stot := by dsimp only [Stot]; omega
  -- Fast = Spec equality:
  have hEqSpec : dyadicStage2FastFn cp e t alphas uByNode vByNode = dyadicStage2Fn cp e t alphas uByNode vByNode :=
    dyadicStage2FastFn_eq cp e t alphas uByNode vByNode he (fun u hu => (huB_ok u hu).1) (fun v hv => (hvB_ok v hv).1)
  -- Encoding lengths:
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hCpL : (convParamsEnc cp).length ≤ W := by omega
  have hW1L : (natEnc W1).length ≤ W := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc] at hCpL; simp only [pairBitEnc_length] at hCpL
    dsimp only [W1, cpW1]; omega
  have hSL : (natEnc (cpS cp)).length ≤ W := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc] at hCpL; simp only [pairBitEnc_length] at hCpL
    dsimp only [cpS]; omega
  have hEL : (natEnc e).length ≤ W := by omega
  have h1L : (natEnc 1).length ≤ W := by have : (1 : ℕ).size = 1 := rfl; rw [natEnc_length, this]; omega
  have hEp1L : (natEnc (e + 1)).length ≤ W := hEncLe (e + 1) (by nlinarith only [hQ, hh_pos, he_le_h])
  have h2HL : (natEnc (2 * h)).length ≤ W := hEncLe (2 * h) (by nlinarith only [hQ, hh_pos])
  have hJL : (natEnc J).length ≤ W := by omega
  have hAlphasL : (listBitEnc natEnc alphas).length ≤ 3 * Sal := by
    have h0 := listBitEnc_bound_le natEnc (xs := alphas) (W := W) fun α hα =>
      le_trans (natEnc_length_mono (le_of_lt (hAlLt α hα))) hW1L
    calc _ ≤ alphas.length * (3 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (alphas.length + 1) * (3 * W) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = 3 * Sal := by dsimp only [Sal]; ring
  have hCpEtL : (pairBitEnc convParamsEnc nat2Enc (cp, (e, t))).length ≤ 6 * W := by
    rw [pairBitEnc_length convParamsEnc nat2Enc, pairBitEnc_length natEnc natEnc]; dsimp only; omega
  have hHdrL : (dyadicStage2HdrEnc hdr).length ≤ 20 * Sal := by
    dsimp only [dyadicStage2HdrEnc, hdr]; rw [pairBitEnc_length]; dsimp only
    have : W ≤ Sal := Nat.le_mul_of_pos_left W (Nat.succ_pos _); omega
  have hNodeEnc : ∀ (nd : List NodePairs), nd.length = h →
      (∀ u ∈ nd, u.length ≤ rho3 ∧ ∀ p ∈ u, (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      (listBitEnc nodePairsEnc nd).length ≤ 15 * Sr := by
    intro nd hnd hok
    have h0' := listBitEnc_bound_le nodePairsEnc (xs := nd) (W := 7 * ((rho3 + 1) * W)) fun u hu => by
      have hu1 := listBitEnc_bound_le natFxEnc (xs := u) (W := 3 * W + 2) fun p hp => by
        dsimp only [natFxEnc]; rw [pairBitEnc_length]; have := (hok u hu).2 p hp; omega
      calc _ ≤ u.length * (7 * W) := le_trans hu1 (Nat.mul_le_mul_left _ (by omega))
        _ ≤ (rho3 + 1) * (7 * W) := Nat.mul_le_mul_right _ (by have := (hok u hu).1; omega)
        _ = 7 * ((rho3 + 1) * W) := by ring
    rw [hnd] at h0'; have : 2 ≤ (rho3 + 1) * W := by nlinarith only [hW10]
    calc _ ≤ h * (15 * ((rho3 + 1) * W)) := le_trans h0' (Nat.mul_le_mul_left h (by omega))
      _ = 15 * Sr := by dsimp only [Sr]; ring
  have hUBL_enc : (listBitEnc (listBitEnc nodePairsEnc) uByNode).length ≤ 32 * (J * Sr) := by
    have h0 := listBitEnc_bound_le (listBitEnc nodePairsEnc) (xs := uByNode) (W := 15 * Sr) fun uNode hu =>
      hNodeEnc uNode (huB_ok uNode hu).1 (fun u hu' => ⟨((huB_ok uNode hu).2 u hu').1,
        fun p hp => ⟨((huB_ok uNode hu).2 u hu').2.2 p hp |>.2.1, ((huB_ok uNode hu).2 u hu').2.2 p hp |>.2.2⟩⟩)
    rw [huBL] at h0
    have : 2 ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _); dsimp only [Sr]; nlinarith only [this, hW10]
    calc _ ≤ J * (32 * Sr) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
      _ = 32 * (J * Sr) := by ring
  have hVBL_enc : (listBitEnc (listBitEnc nodePairsEnc) vByNode).length ≤ 32 * (J * Sr) := by
    have h0 := listBitEnc_bound_le (listBitEnc nodePairsEnc) (xs := vByNode) (W := 15 * Sr) fun vNode hv =>
      hNodeEnc vNode (hvB_ok vNode hv).1 (fun v hv' => ⟨((hvB_ok vNode hv).2 v hv').1,
        fun p hp => ⟨((hvB_ok vNode hv).2 v hv').2.2 p hp |>.2.1, ((hvB_ok vNode hv).2 v hv').2.2 p hp |>.2.2.1⟩⟩)
    rw [hvBL] at h0
    have : 2 ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _); dsimp only [Sr]; nlinarith only [this, hW10]
    calc _ ≤ J * (32 * Sr) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
      _ = 32 * (J * Sr) := by ring
  have hUVL : (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)) (uByNode, vByNode)).length ≤ 100 * (J * Sr) := by
    rw [pairBitEnc_length]; dsimp only
    have : 2 ≤ J * Sr := by
      have hSr_pos : 20 ≤ Sr := by
        have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
        calc 20 ≤ 1 * W := by omega
          _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
      nlinarith only [hJ_pos, hSr_pos]
    omega
  set JS_Al := J * Snode + Sal
  have h1_Sal : 20 ≤ Sal := le_trans hW10 (Nat.le_mul_of_pos_left W (Nat.succ_pos _))
  have hSal_JSAl : Sal ≤ JS_Al := by dsimp only [JS_Al]; omega
  have hW_JSAl : W ≤ JS_Al := le_trans (Nat.le_mul_of_pos_left W (Nat.succ_pos _)) hSal_JSAl
  have h1_JSAl : 20 ≤ JS_Al := le_trans hW10 hW_JSAl
  have hJSr_JSn : J * Sr ≤ J * Snode := Nat.mul_le_mul_left J (by omega)
  have hInL : (dyadicStage2InEnc inp).length ≤ 200 * JS_Al := by
    dsimp only [dyadicStage2InEnc, inp]; rw [pairBitEnc_length]; dsimp only
    change 2 * (dyadicStage2HdrEnc hdr).length + 2 + _ ≤ 200 * (J * Snode + Sal); omega
  have he_W : e + 2 ≤ W := by
    have h1 : e + 1 ≤ (natEnc h).length := by
      dsimp only [h]; rw [natEnc_length]; by_contra hlt; exact lt_irrefl (2 ^ e) (Nat.size_le.mp (show (2 ^ e).size ≤ e by omega))
    have h2 : (natEnc h).length ≤ (natEnc (8 * Q * h)).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (by nlinarith only [hQ, hh_pos])
    omega
  -- Output properties of `rowsByNode`, `flat`, `tr`, `out`:
  set zipped := uByNode.zip vByNode
  have hZipL : zipped.length = J := by simp [zipped, huBL, hvBL]
  set rowsByNode := zipped.map fun uv => dyadicNodeRowsFastFn cp e t alphas uv.1 uv.2
  have hRowsLen : rowsByNode.length = J := by simp [rowsByNode, hZipL]
  have hRows_ok : ∀ r ∈ rowsByNode, r.length = 2 * h ∧
      (∀ row ∈ r, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W) ∧
      (fxListListEnc r).length ≤ 70 * S := by
    intro r hr; rcases List.mem_map.mp hr with ⟨uv, huv, rfl⟩
    have hmem := List.of_mem_zip huv
    have hu_n := huB_ok uv.1 hmem.1; have hv_n := hvB_ok uv.2 hmem.2
    have hnr := hCnr cp e t alphas uv.1 uv.2 rho3 A W hW1 hQ hB3 he hAlLen hAlLt (by dsimp only [Q] at hW; omega) hVCtxW hMW hW_dal
      hu_n.1 hv_n.1 hu_n.2 hv_n.2
    dsimp only at hnr
    exact ⟨hnr.2.2.1, fun row hrow => ⟨(hnr.2.2.2.1 row hrow).1, fun z hz => ((hnr.2.2.2.1 row hrow).2 z hz).1⟩, hnr.2.2.2.2⟩
  have hRowsEnc : (listBitEnc fxListListEnc rowsByNode).length ≤ 150 * (J * S) := by
    have h0 := listBitEnc_bound_le fxListListEnc (xs := rowsByNode) (W := 70 * S) fun r hr => (hRows_ok r hr).2.2
    rw [hRowsLen] at h0
    have h1S : 2 ≤ S := by
      have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ; dsimp only [S]; nlinarith only [this, hW10]
    calc _ ≤ J * (142 * S) := le_trans h0 (Nat.mul_le_mul_left J (by omega))
      _ = 142 * (J * S) := by ring
      _ ≤ 150 * (J * S) := by omega
  set flat := rowsByNode.flatten
  have hFlatLen : flat.length = J * (2 * h) := by
    have hmap : rowsByNode.map List.length = List.replicate J (2 * h) := by
      refine List.ext_getElem (by simp [hRowsLen]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact (hRows_ok (rowsByNode[i]'(by simpa using hi)) (List.getElem_mem _)).1
    rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]
  have hFlatRow : ∀ row ∈ flat, row.length = 2 * Q ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := by
    intro row hrow; rcases List.mem_flatten.mp hrow with ⟨r, hr, hrr⟩
    exact (hRows_ok r hr).2.1 row hrr
  have hFlatEnc : (listBitEnc (listBitEnc fxComplexEnc) flat).length ≤ 150 * (J * S) := by
    have hle : ∀ (ls : List (List (List FxComplex))),
        (listBitEnc (listBitEnc fxComplexEnc) ls.flatten).length ≤ (listBitEnc fxListListEnc ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => dsimp only [fxListListEnc] at *; simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hle rowsByNode) hRowsEnc
  set tr := matTransposeD ([] : List FxComplex) J (2 * h) flat
  have hTrLen : tr.length = (2 * h) * J := matTransposeD_length _ _ _ _
  have hTrEnc : (listBitEnc (listBitEnc fxComplexEnc) tr).length ≤ 150 * (J * S) := by
    rw [listBitEnc_matTransposeD_eq _ _ _ _ _ hFlatLen]; exact hFlatEnc
  set out := chunkExactFast (2 * h) J tr
  have hOut_eq : out = chunkExact (2 * h) J tr := chunkExactFast_eq_chunkExact _ hTrLen
  have hOutLen : out.length = 2 * h := by rw [hOut_eq]; simp [chunkExact]
  have hOutRow : ∀ Zw ∈ out, Zw.length = J ∧ ∀ r ∈ Zw, r.length = 2 * Q ∧ ∀ z ∈ r, (fxComplexEnc z).length ≤ W := by
    intro Zw hZw; rw [hOut_eq] at hZw; unfold chunkExact at hZw
    rcases List.mem_map.mp hZw with ⟨w, hw, rfl⟩
    have hw_lt := List.mem_range.mp hw
    have h1 : (w + 1) * J ≤ (2 * h) * J := Nat.mul_le_mul_right J hw_lt
    have h2 : (w + 1) * J = w * J + J := by ring
    refine ⟨by rw [List.length_take, List.length_drop, hTrLen]; omega, fun r hr => ?_⟩
    have hr_tr : r ∈ tr := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    rcases List.mem_iff_getElem.mp hr_tr with ⟨idx, hidx, rfl⟩
    have hidx' : idx < (2 * h) * J := by rw [← hTrLen]; exact hidx
    set w0 := idx / J; set k0 := idx % J
    have hw0 : w0 < 2 * h := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
    have hk0 : k0 < J := Nat.mod_lt idx hJ_pos
    have hidx_eq : idx = w0 * J + k0 := by rw [mul_comm, Nat.div_add_mod]
    have hget : tr[idx]'hidx = flat.getD (k0 * (2 * h) + w0) [] := by
      have h0 := matTransposeD_getD ([] : List FxComplex) J (2 * h) flat hw0 hk0
      rw [← hidx_eq] at h0
      rw [← h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hget]
    have hlt_fl : k0 * (2 * h) + w0 < flat.length := by
      rw [hFlatLen]
      have : (k0 + 1) * (2 * h) ≤ J * (2 * h) := Nat.mul_le_mul_right _ hk0
      have : (k0 + 1) * (2 * h) = k0 * (2 * h) + 2 * h := by ring
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_fl, Option.getD_some]
    exact hFlatRow _ (List.getElem_mem hlt_fl)
  have hOutEnc : (listBitEnc fxListListEnc out).length ≤ 320 * (J * S) := by
    have h0 := listBitEnc_bound_le fxListListEnc (xs := out) (W := 70 * (J * Q * W)) fun Zw hZw => by
      have h1 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := Zw) (W := 8 * (Q * W)) fun r hr => by
        have h2 := listBitEnc_fxComplex_le (fun z hz => ((hOutRow Zw hZw).2 r hr).2 z hz)
        rw [((hOutRow Zw hZw).2 r hr).1] at h2
        calc _ ≤ (2 * Q) * (4 * W) := le_trans h2 (Nat.mul_le_mul_left _ (by omega))
          _ = 8 * (Q * W) := by ring
      rw [(hOutRow Zw hZw).1] at h1
      have : 2 ≤ Q * W := by nlinarith only [hQ, hW10]
      calc _ ≤ J * (17 * (Q * W)) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 17 * (J * Q * W) := by ring
        _ ≤ 70 * (J * Q * W) := by omega
    rw [hOutLen] at h0
    have : 2 ≤ J * Q * W := by
      have : 1 ≤ J * Q := Nat.mul_pos hJ_pos hQ; nlinarith only [this, hW10]
    calc _ ≤ (2 * h) * (142 * (J * Q * W)) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 284 * (J * S) := by dsimp only [S]; ring
      _ ≤ 320 * (J * S) := by omega
  -- Sub-machine bounds matching `tmDyadicStage2 M`:
  let eNodePair := pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)
  let mHdr := TM2Spec.fst dyadicStage2HdrEnc (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)))
  let mUV := TM2Spec.snd dyadicStage2HdrEnc (pairBitEnc (listBitEnc (listBitEnc nodePairsEnc)) (listBitEnc (listBitEnc nodePairsEnc)))
  let mCpEt := TM2Spec.comp mHdr (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc))
  let mCp := TM2Spec.comp mCpEt (TM2Spec.fst convParamsEnc nat2Enc)
  let mS := TM2Spec.comp mCp tmCpS
  let mE := TM2Spec.comp (TM2Spec.comp mCpEt (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mOne := TM2Spec.const dyadicStage2InEnc natEnc 1
  let mJ : TM2Spec dyadicStage2InEnc natEnc (fun p => cpJ p.1.1.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mS mOne) tmNatShiftL) (fun p => by dsimp only [cpJ]; ring)
  let mEp1 := TM2Spec.comp (TM2Spec.pair mE mOne) tmNatAdd
  let m2H : TM2Spec dyadicStage2InEnc natEnc (fun p => 2 * 2 ^ p.1.1.2.1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL) (fun p => by dsimp only; rw [pow_succ]; ring)
  let mZipped := TM2Spec.comp mUV (tmZipList (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc))
  let mNodeStep : TM2Spec dyadicNodeInEnc (pairBitEnc dyadicStage2HdrEnc fxListListEnc)
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) :=
    TM2Spec.pair (TM2Spec.fst dyadicStage2HdrEnc eNodePair) (tmDyadicNodeRows M)
  let mRowsByNode := TM2Spec.comp (TM2Spec.pair mHdr mZipped)
    (tmListScanMap dyadicStage2HdrEnc eNodePair fxListListEnc
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) mNodeStep)
  let mFlat := TM2Spec.comp mRowsByNode (tmListFlatten (listBitEnc fxComplexEnc))
  let mTr := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ m2H) mFlat)
    (tmFloydTransposeTyped (listBitEnc fxComplexEnc) [] M)
  let mChunk := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2H mJ) mTr)
    (tmListChunkFast (listBitEnc fxComplexEnc) M)
  have hHdr_t : mHdr.timeOf inp ≤ 1000 * JS_Al := le_trans (fst_t hInL) (by omega)
  have hHdr_s : mHdr.spaceOf inp ≤ 800 * JS_Al := le_trans (fst_s hInL) (by omega)
  have hUV_t : mUV.timeOf inp ≤ 1000 * JS_Al := le_trans (snd_t hInL) (by omega)
  have hUV_s : mUV.spaceOf inp ≤ 800 * JS_Al := le_trans (snd_s hInL) (by omega)
  have ⟨hCpEt_t, hCpEt_s⟩ := tm_comp_ts mHdr (TM2Spec.fst (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc)) inp hHdr_t hHdr_s
    (le_trans (fst_t hHdrL) (by omega) : _ ≤ 120 * Sal)
    (le_trans (fst_s hHdrL) (by omega) : _ ≤ 100 * Sal)
    hInL hHdrL hCpEtL
  have hCpEt_t' : mCpEt.timeOf inp ≤ 6000 * JS_Al := le_trans hCpEt_t (by omega)
  have hCpEt_s' : mCpEt.spaceOf inp ≤ 2000 * JS_Al := le_trans hCpEt_s (by omega)
  have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mCpEt (TM2Spec.fst convParamsEnc nat2Enc) inp hCpEt_t' hCpEt_s'
    (le_trans (fst_t hCpEtL) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hCpEtL) (by omega) : _ ≤ 40 * W) hInL hCpEtL hCpL
  have hCs_ts : tmCpS.timeOf cp ≤ 2 * C0 * W ∧ tmCpS.spaceOf cp ≤ 2 * C0 * W := by
    have h0 := hCs cp trivial
    have h1 : Cs * ((convParamsEnc cp).length + 1) ≤ 2 * C0 * W := by
      calc Cs * ((convParamsEnc cp).length + 1) ≤ C0 * (2 * W) := Nat.mul_le_mul hCs_le (by omega)
        _ = 2 * C0 * W := by ring
    exact ⟨le_trans h0.1 h1, le_trans h0.2.1 h1⟩
  have ⟨hS_t0, hS_s0⟩ := tm_comp_ts mCp tmCpS inp hCp_t0 hCp_s0 hCs_ts.1 hCs_ts.2 hInL hCpL hSL
  have hS_t : mS.timeOf inp ≤ 10 ^ 5 * C0 * JS_Al := by
    have : 2 * C0 * W ≤ 2 * (C0 * JS_Al) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * JS_Al) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have : JS_Al ≤ C0 * JS_Al := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 5 * C0 * JS_Al = 10 ^ 5 * (C0 * JS_Al) := by ring
    exact le_trans hS_t0 (by omega)
  have hS_s : mS.spaceOf inp ≤ 20000 * C0 * JS_Al := by
    have : 2 * C0 * W ≤ 2 * (C0 * JS_Al) := by
      calc 2 * C0 * W = 2 * (C0 * W) := by ring
        _ ≤ 2 * (C0 * JS_Al) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C0 (by omega))
    have : JS_Al ≤ C0 * JS_Al := Nat.le_mul_of_pos_left _ h1_C0
    have : 20000 * C0 * JS_Al = 20000 * (C0 * JS_Al) := by ring
    exact le_trans hS_s0 (by omega)
  have hET_L : (nat2Enc (e, t)).length ≤ 4 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hET_t, hET_s⟩ := tm_comp_ts mCpEt (TM2Spec.snd convParamsEnc nat2Enc) inp hCpEt_t' hCpEt_s'
    (le_trans (snd_t hCpEtL) (by omega) : _ ≤ 40 * W)
    (le_trans (snd_s hCpEtL) (by omega) : _ ≤ 40 * W) hInL hCpEtL hET_L
  have ⟨hE_t0, hE_s0⟩ := tm_comp_ts (TM2Spec.comp mCpEt (TM2Spec.snd convParamsEnc nat2Enc)) (TM2Spec.fst natEnc natEnc) inp hET_t hET_s
    (le_trans (fst_t hET_L) (by omega) : _ ≤ 40 * W)
    (le_trans (fst_s hET_L) (by omega) : _ ≤ 40 * W) hInL hET_L hEL
  have hE_t : mE.timeOf inp ≤ 10 ^ 5 * JS_Al := le_trans hE_t0 (by omega)
  have hE_s : mE.spaceOf inp ≤ 20000 * JS_Al := le_trans hE_s0 (by omega)
  have hOne_t : mOne.timeOf inp ≤ 500 * JS_Al := by have := tm2Spec_const_timeOf dyadicStage2InEnc natEnc 1 inp; dsimp only [mOne]; omega
  have hOne_s : mOne.spaceOf inp ≤ 250 * JS_Al := by have := tm2Spec_const_spaceOf dyadicStage2InEnc natEnc 1 inp; dsimp only [mOne]; omega
  -- `mJ` & `m2H`:
  have ⟨hJP_t, hJP_s, hJP_o⟩ := tm_pair_ts mS mOne inp hS_t hS_s hOne_t hOne_s hInL hSL h1L
  have hJeq : 1 * 2 ^ cpS cp = J := by dsimp only [J, cpJ]; ring
  have ⟨hJ_t0, hJ_s0⟩ := tm_comp_ts (TM2Spec.pair mS mOne) tmNatShiftL inp hJP_t hJP_s
    (le_trans (tmNatShiftL_timeOf_le _) (by dsimp only [mS, mCp, mCpEt, mHdr, mOne, inp]; omega) : _ ≤ 200 * W)
    (le_trans (tmNatShiftL_spaceOf_le _) (by dsimp only [mS, mCp, mCpEt, mHdr, mOne, inp]; omega) : _ ≤ 200 * W)
    hInL hJP_o (by dsimp only [mS, mCp, mCpEt, mHdr, mOne, inp]; rw [hJeq]; exact hJL : _ ≤ W)
  have hJ_t : mJ.timeOf inp ≤ 10 ^ 6 * C0 * JS_Al := by
    rw [show mJ.timeOf inp = (TM2Spec.comp (TM2Spec.pair mS mOne) tmNatShiftL).timeOf inp from tmSpecCongr_timeOf _ _ inp]
    have : 10 ^ 5 * C0 * JS_Al = 10 ^ 5 * (C0 * JS_Al) := by ring
    have : JS_Al ≤ C0 * JS_Al := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 6 * C0 * JS_Al = 10 ^ 6 * (C0 * JS_Al) := by ring
    exact le_trans hJ_t0 (by omega)
  have hJ_s : mJ.spaceOf inp ≤ 2 * 10 ^ 5 * C0 * JS_Al := by
    rw [show mJ.spaceOf inp = (TM2Spec.comp (TM2Spec.pair mS mOne) tmNatShiftL).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
    have : 20000 * C0 * JS_Al = 20000 * (C0 * JS_Al) := by ring
    have : JS_Al ≤ C0 * JS_Al := Nat.le_mul_of_pos_left _ h1_C0
    have : 2 * 10 ^ 5 * C0 * JS_Al = 2 * 10 ^ 5 * (C0 * JS_Al) := by ring
    exact le_trans hJ_s0 (by omega)
  have ⟨hEp1P_t, hEp1P_s, hEp1P_o⟩ := tm_pair_ts mE mOne inp hE_t hE_s hOne_t hOne_s hInL hEL h1L
  have ⟨hEp1_t0, hEp1_s0⟩ := tm_comp_ts (TM2Spec.pair mE mOne) tmNatAdd inp hEp1P_t hEp1P_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mE, mCpEt, mHdr, mOne, inp]; omega) : _ ≤ 100 * W)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mE, mCpEt, mHdr, mOne, inp]; omega) : _ ≤ 100 * W) hInL hEp1P_o hEp1L
  have ⟨h2HP_t, h2HP_s, h2HP_o⟩ := tm_pair_ts mEp1 mOne inp (le_trans hEp1_t0 (by omega) : _ ≤ 5 * 10 ^ 5 * JS_Al) (le_trans hEp1_s0 (by omega) : _ ≤ 10 ^ 5 * JS_Al) hOne_t hOne_s hInL hEp1L h1L
  have h2Heq : 1 * 2 ^ (e + 1) = 2 * h := by rw [pow_succ]; dsimp only [h]; ring
  have ⟨h2H_t0, h2H_s0⟩ := tm_comp_ts (TM2Spec.pair mEp1 mOne) tmNatShiftL inp h2HP_t h2HP_s
    (le_trans (tmNatShiftL_timeOf_le _) (by dsimp only [mEp1, mE, mCpEt, mHdr, mOne, inp]; omega) : _ ≤ 200 * W)
    (le_trans (tmNatShiftL_spaceOf_le _) (by dsimp only [mEp1, mE, mCpEt, mHdr, mOne, inp]; omega) : _ ≤ 200 * W)
    hInL h2HP_o (by dsimp only [mEp1, mE, mCpEt, mHdr, mOne, inp]; rw [h2Heq]; exact h2HL : _ ≤ W)
  have h2H_t : m2H.timeOf inp ≤ 3 * 10 ^ 6 * JS_Al := by
    rw [show m2H.timeOf inp = (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL).timeOf inp from tmSpecCongr_timeOf _ _ inp]
    exact le_trans h2H_t0 (by omega)
  have h2H_s : m2H.spaceOf inp ≤ 3 * 10 ^ 5 * JS_Al := by
    rw [show m2H.spaceOf inp = (TM2Spec.comp (TM2Spec.pair mEp1 mOne) tmNatShiftL).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
    exact le_trans h2H_s0 (by omega)
  -- `mZipped`:
  have hZipEnc : (listBitEnc eNodePair zipped).length ≤ 100 * (J * Sr) := by
    dsimp only [eNodePair, zipped]
    have h0 := listBitEnc_zip_length_le (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) uByNode vByNode
    have hSr_pos : 20 ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc 20 ≤ 1 * W := by omega
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    have : 20 ≤ J * Sr := le_trans hSr_pos (Nat.le_mul_of_pos_left _ hJ_pos)
    have : uByNode.length ≤ J * Sr := by rw [huBL]; exact Nat.le_mul_of_pos_right J (by omega)
    omega
  have hZip_t0 : (tmZipList (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)).timeOf (uByNode, vByNode) ≤ 4000 * (J * Sr) := by
    have := tmZipList_timeOf_le (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uByNode, vByNode)
    dsimp only at this
    have hSr_pos : 20 ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc 20 ≤ 1 * W := by omega
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    have : 20 ≤ J * Sr := le_trans hSr_pos (Nat.le_mul_of_pos_left _ hJ_pos)
    omega
  have hZip_s0 : (tmZipList (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)).spaceOf (uByNode, vByNode) ≤ 2000 * (J * Sr) := by
    have := tmZipList_spaceOf_le (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) (uByNode, vByNode)
    dsimp only at this
    have hSr_pos : 20 ≤ Sr := by
      have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _)
      calc 20 ≤ 1 * W := by omega
        _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
    have : 20 ≤ J * Sr := le_trans hSr_pos (Nat.le_mul_of_pos_left _ hJ_pos)
    omega
  have ⟨hZipM_t, hZipM_s⟩ := tm_comp_ts mUV (tmZipList (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)) inp
    hUV_t hUV_s hZip_t0 hZip_s0 hInL hUVL hZipEnc
  -- `tmListScanMap_const_bounds` over `zipped` (length `J`):
  have hSc := tmListScanMap_const_bounds (g := fun hdr' uv => dyadicNodeRowsFastFn hdr'.1.1 hdr'.1.2.1 hdr'.1.2.2 hdr'.2 uv.1 uv.2)
    mNodeStep hdr zipped (20 * Sal) (50 * Sr) (10 * C0 * Tnode) (10 * C0 * (SmM + Snode + Sal + (TmE + TmW) * maxPushCount M.tm))
    (70 * S) hHdrL
    (fun uv huv => by
      have hmem := List.of_mem_zip huv
      have hu_n := huB_ok uv.1 hmem.1; have hv_n := hvB_ok uv.2 hmem.2
      have hnr := hCnr cp e t alphas uv.1 uv.2 rho3 A W hW1 hQ hB3 he hAlLen hAlLt (by dsimp only [Q] at hW; omega) hVCtxW hMW hW_dal
        hu_n.1 hv_n.1 hu_n.2 hv_n.2
      dsimp only at hnr
      have huvE : (eNodePair uv).length ≤ 50 * Sr := by
        dsimp only [eNodePair]; rw [pairBitEnc_length]
        have h1 := hNodeEnc uv.1 hu_n.1 (fun u hu' => ⟨(hu_n.2 u hu').1, fun p hp => ⟨(hu_n.2 u hu').2.2 p hp |>.2.1, (hu_n.2 u hu').2.2 p hp |>.2.2⟩⟩)
        have h2 := hNodeEnc uv.2 hv_n.1 (fun v hv' => ⟨(hv_n.2 v hv').1, fun p hp => ⟨(hv_n.2 v hv').2.2 p hp |>.2.1, (hv_n.2 v hv').2.2 p hp |>.2.2.1⟩⟩)
        have : 2 ≤ Sr := by have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _); dsimp only [Sr]; nlinarith only [this, hW10]
        omega
      have hPairL : (dyadicNodeInEnc (hdr, uv)).length ≤ 100 * (Snode + Sal) := by
        dsimp only [dyadicNodeInEnc]; rw [pairBitEnc_length]; dsimp only
        have hH : (pairBitEnc (pairBitEnc convParamsEnc nat2Enc) (listBitEnc natEnc) hdr).length ≤ 20 * Sal := hHdrL
        have huvE' : (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc) uv).length ≤ 50 * Sr := huvE
        have : Sr ≤ Snode := by omega
        have : 20 ≤ Snode := le_trans hW10 hW_Snode
        omega
      have hFst_t : (TM2Spec.fst dyadicStage2HdrEnc eNodePair).timeOf (hdr, uv) ≤ 500 * (Snode + Sal) :=
        le_trans (fst_t hPairL) (by have : 20 ≤ Snode := le_trans hW10 hW_Snode; omega)
      have hFst_s : (TM2Spec.fst dyadicStage2HdrEnc eNodePair).spaceOf (hdr, uv) ≤ 400 * (Snode + Sal) :=
        le_trans (fst_s hPairL) (by have : 20 ≤ Snode := le_trans hW10 hW_Snode; omega)
      set S1 := SmM + Snode + Sal + (TmE + TmW) * maxPushCount M.tm
      have hNR_t : (tmDyadicNodeRows M).timeOf (hdr, uv) ≤ C0 * Tnode :=
        le_trans hnr.1 (Nat.mul_le_mul_right _ hCnr_le)
      have hNR_s : (tmDyadicNodeRows M).spaceOf (hdr, uv) ≤ C0 * S1 :=
        le_trans hnr.2.1 (Nat.mul_le_mul_right _ hCnr_le)
      have hnrE : (fxListListEnc (dyadicNodeRowsFastFn cp e t alphas uv.1 uv.2)).length ≤ 70 * S := hnr.2.2.2.2
      have ⟨hmt, hms, _⟩ := tm_pair_ts (TM2Spec.fst dyadicStage2HdrEnc eNodePair) (tmDyadicNodeRows M) (hdr, uv)
        hFst_t hFst_s hNR_t hNR_s hPairL hHdrL hnrE
      have hSnSal_Tn : Snode + Sal ≤ 2 * Tnode := by
        have : Sal ≤ Tnode := by
          have h1 : W ≤ h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE) := by
            have : W ≤ Sr := by have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _); calc W = 1 * W := (one_mul W).symm
              _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
            have hSr : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) :=
              Nat.mul_le_mul_left _ (by have : W ≤ W ^ 2 := (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)); omega)
            omega
          exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
        omega
      have h10T : 10 * C0 * Tnode = 10 * (C0 * Tnode) := by ring
      have h10S : 10 * C0 * S1 = 10 * (C0 * S1) := by ring
      have hC1 : 1000 * Tnode ≤ C0 * Tnode := Nat.mul_le_mul_right _ h1000_C0
      have hC2 : 1000 * S1 ≤ C0 * S1 := Nat.mul_le_mul_right _ h1000_C0
      have hS1_ge : Snode + Sal ≤ S1 := by dsimp only [S1]; omega
      have h1_Sn : 20 ≤ Snode := le_trans hW10 hW_Snode
      exact ⟨huvE, le_trans hmt (by omega), le_trans hms (by change _ ≤ 10 * C0 * S1; omega), hnrE⟩)
  dsimp only at hSc
  have hJSr_T : J * Sr ≤ Ttot := le_trans hJSr_JSn hJSnode_T
  have hZipE' : (listBitEnc (pairBitEnc (listBitEnc nodePairsEnc) (listBitEnc nodePairsEnc)) zipped).length ≤ 100 * (J * Sr) := hZipEnc
  have hSc_t : (tmListScanMap dyadicStage2HdrEnc eNodePair fxListListEnc
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) mNodeStep).timeOf (hdr, zipped) ≤ 5000 * C0 * Ttot := by
    have h0 := hSc.1; rw [hZipL, hSc.2.2.1] at h0
    have hSal_Tn : Sal ≤ Tnode := by
      have h1 : W ≤ h * (rho3 + 1) * (W ^ 2 + ch) + e * TmM + e * (e + 1) * (S + h * TmE) := by
        have : W ≤ Sr := by have : 1 ≤ h * (rho3 + 1) := Nat.mul_pos hh_pos (Nat.succ_pos _); calc W = 1 * W := (one_mul W).symm
          _ ≤ (h * (rho3 + 1)) * W := Nat.mul_le_mul_right W this
        have hSr : Sr ≤ h * (rho3 + 1) * (W ^ 2 + ch) :=
          Nat.mul_le_mul_left _ (by have : W ≤ W ^ 2 := (by rw [sq]; exact Nat.le_mul_of_pos_left W (by omega)); omega)
        omega
      exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
    have h1 : 2 * (10 * C0 * Tnode) + 24 * (20 * Sal) + 10 * (50 * Sr) + 8 * (70 * S) + 60 ≤ 2000 * (C0 * Tnode) := by
      have : 10 * C0 * Tnode = 10 * (C0 * Tnode) := by ring
      have : Tnode ≤ C0 * Tnode := Nat.le_mul_of_pos_left _ h1_C0
      have : 20 ≤ Snode := le_trans hW10 hW_Snode
      omega
    have h2 : J * (2000 * (C0 * Tnode)) ≤ 2000 * (C0 * Ttot) := by
      calc J * (2000 * (C0 * Tnode)) = 2000 * (C0 * (J * Tnode)) := by ring
        _ ≤ 2000 * (C0 * Ttot) := Nat.mul_le_mul_left 2000 (Nat.mul_le_mul_left C0 (by dsimp only [Ttot]; omega))
    have h3 := le_trans (Nat.mul_le_mul_left J h1) h2
    have h4 : 5000 * C0 * Ttot = 5000 * (C0 * Ttot) := by ring
    have h5 : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left _ h1_C0
    have hRE : (listBitEnc fxListListEnc (zipped.map fun uv => dyadicNodeRowsFastFn hdr.1.1 hdr.1.2.1 hdr.1.2.2 hdr.2 uv.1 uv.2)).length ≤ 150 * (J * S) := hRowsEnc
    exact le_trans h0 (by omega)
  have hSc_s : (tmListScanMap dyadicStage2HdrEnc eNodePair fxListListEnc
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) mNodeStep).spaceOf (hdr, zipped) ≤ 5000 * C0 * Stot := by
    have h0 := hSc.2.1; rw [hSc.2.2.1] at h0
    have hS1_St : SmM + Snode + Sal + (TmE + TmW) * maxPushCount M.tm ≤ Stot := by
      have : Snode ≤ J * Snode := Nat.le_mul_of_pos_left Snode hJ_pos
      dsimp only [Stot]; omega
    have h1 : 10 * C0 * (SmM + Snode + Sal + (TmE + TmW) * maxPushCount M.tm) ≤ 10 * (C0 * Stot) := by
      calc _ = 10 * (C0 * (SmM + Snode + Sal + (TmE + TmW) * maxPushCount M.tm)) := by ring
        _ ≤ 10 * (C0 * Stot) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 hS1_St)
    have h2 : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have h3 : 5000 * C0 * Stot = 5000 * (C0 * Stot) := by ring
    have hRE : (listBitEnc fxListListEnc (zipped.map fun uv => dyadicNodeRowsFastFn hdr.1.1 hdr.1.2.1 hdr.1.2.2 hdr.2 uv.1 uv.2)).length ≤ 150 * (J * S) := hRowsEnc
    have hJS_St : J * S ≤ Stot := by have : J * S ≤ J * Snode := Nat.mul_le_mul_left J (by omega); omega
    have hJSr_St : J * Sr ≤ Stot := by omega
    have hS_St : S ≤ Stot := le_trans (Nat.le_mul_of_pos_left S hJ_pos) hJS_St
    have hSr_St : Sr ≤ Stot := le_trans (Nat.le_mul_of_pos_left Sr hJ_pos) hJSr_St
    exact le_trans h0 (by omega)
  have ⟨hScIn_t, hScIn_s, hScIn_o⟩ := tm_pair_ts mHdr mZipped inp hHdr_t hHdr_s hZipM_t hZipM_s hInL hHdrL hZipEnc
  have ⟨hRN_t0, hRN_s0⟩ := tm_comp_ts (TM2Spec.pair mHdr mZipped)
    (tmListScanMap dyadicStage2HdrEnc eNodePair fxListListEnc
      (fun q => (q.1, dyadicNodeRowsFastFn q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)) mNodeStep) inp
    hScIn_t hScIn_s hSc_t hSc_s hInL hScIn_o (by rw [hSc.2.2.1]; exact hRowsEnc : _ ≤ 150 * (J * S))
  -- `mFlat`, `mTr`, `mChunk`:
  have hFl_ts : (tmListFlatten (listBitEnc fxComplexEnc)).timeOf rowsByNode ≤ 160 * C0 * (J * S) ∧
      (tmListFlatten (listBitEnc fxComplexEnc)).spaceOf rowsByNode ≤ 160 * C0 * (J * S) := by
    have h0 := hCfl rowsByNode trivial
    have h1 : Cfl * ((listBitEnc fxListListEnc rowsByNode).length + 1) ≤ 160 * C0 * (J * S) := by
      have : 1 ≤ J * S := Nat.mul_pos hJ_pos (Nat.mul_pos (Nat.mul_pos hh_pos hQ) (by omega))
      calc _ ≤ C0 * (160 * (J * S)) := Nat.mul_le_mul hCfl_le (by omega)
        _ = 160 * C0 * (J * S) := by ring
    exact ⟨le_trans h0.1 h1, le_trans h0.2.1 h1⟩
  have ⟨hFl_t0, hFl_s0⟩ := tm_comp_ts mRowsByNode (tmListFlatten (listBitEnc fxComplexEnc)) inp
    hRN_t0 hRN_s0 (by rw [hSc.2.2.1]; exact hFl_ts.1 : _ ≤ 160 * C0 * (J * S)) (by rw [hSc.2.2.1]; exact hFl_ts.2 : _ ≤ 160 * C0 * (J * S))
    hInL (by rw [hSc.2.2.1]; exact hRowsEnc : _ ≤ 150 * (J * S)) (by rw [hSc.2.2.1]; exact hFlatEnc : _ ≤ 150 * (J * S))
  have hFl_t : mFlat.timeOf inp ≤ 3 * 10 ^ 5 * C0 * Ttot := by
    have : 5000 * C0 * Ttot = 5000 * (C0 * Ttot) := by ring
    have : 160 * C0 * (J * S) ≤ 160 * (C0 * Ttot) := by
      calc 160 * C0 * (J * S) = 160 * (C0 * (J * S)) := by ring
        _ ≤ 160 * (C0 * Ttot) := Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left C0 hJS_T)
    have : JS_Al ≤ 2 * (C0 * Ttot) := le_trans hSnAl_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1_C0))
    have : J * Sr ≤ JS_Al := by dsimp only [JS_Al]; omega
    have : J * S ≤ Ttot := hJS_T
    have : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left _ h1_C0
    have : 3 * 10 ^ 5 * C0 * Ttot = 3 * 10 ^ 5 * (C0 * Ttot) := by ring
    exact le_trans hFl_t0 (by omega)
  have hFl_s : mFlat.spaceOf inp ≤ 10 ^ 5 * C0 * Stot := by
    have : 5000 * C0 * Stot = 5000 * (C0 * Stot) := by ring
    have hJS_St : J * S ≤ Stot := by have : J * S ≤ J * Snode := Nat.mul_le_mul_left J (by omega); omega
    have : 160 * C0 * (J * S) ≤ 160 * (C0 * Stot) := by
      calc 160 * C0 * (J * S) = 160 * (C0 * (J * S)) := by ring
        _ ≤ 160 * (C0 * Stot) := Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left C0 hJS_St)
    have : JS_Al ≤ C0 * Stot := le_trans hSnAl_St (Nat.le_mul_of_pos_left _ h1_C0)
    have : J * Sr ≤ JS_Al := by dsimp only [JS_Al]; omega
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
    exact le_trans hFl_s0 (by omega)
  have hTr_ts : (tmFloydTransposeTyped (listBitEnc fxComplexEnc) [] M).timeOf ((J, 2 * h), flat) ≤ 1000 * C0 * Ttot ∧
      (tmFloydTransposeTyped (listBitEnc fxComplexEnc) [] M).spaceOf ((J, 2 * h), flat) ≤ 1000 * C0 * Stot := by
    have h0 := hCtr ((J, 2 * h), flat) ⟨hJ_pos, le_trans hh_pos (Nat.le_mul_of_pos_left h (by decide)), hFlatLen⟩; dsimp only at h0
    have hlog : min (Nat.log 2 J) (Nat.log 2 (2 * h)) + 2 ≤ e + 3 := by
      have h2h_eq : Nat.log 2 (2 * h) = e + 1 := by
        have : 2 * h = 2 ^ (e + 1) := by dsimp only [h]; rw [pow_succ]; ring
        rw [this, Nat.log_pow (by decide)]
      exact Nat.add_le_add_right (h2h_eq ▸ min_le_right _ _) 2
    have hmle : mulTimeBound M ((natEnc J).length + (natEnc (2 * h)).length) ≤ TmW :=
      mulTimeBound_mono M (by omega)
    have h2Jh_JS : J * (2 * h) ≤ 2 * (J * S) := by
      calc J * (2 * h) = 2 * (J * h) := by ring
        _ ≤ 2 * (J * S) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left J (by
          dsimp only [S]; calc h = h * 1 := (mul_one h).symm
            _ ≤ h * (Q * W) := Nat.mul_le_mul_left h (Nat.mul_pos hQ (by omega))
            _ = h * Q * W := by ring))
    have hW_JS : W ≤ J * S := by
      have : 1 ≤ J * (h * Q) := Nat.mul_pos hJ_pos (Nat.mul_pos hh_pos hQ)
      calc W = 1 * W := (one_mul W).symm
        _ ≤ (J * (h * Q)) * W := Nat.mul_le_mul_right W this
        _ = J * S := by dsimp only [S]; ring
    have hT1 : ((listBitEnc (listBitEnc fxComplexEnc) flat).length + J * (2 * h) + (natEnc J).length + (natEnc (2 * h)).length + 1) *
        (min (Nat.log 2 J) (Nat.log 2 (2 * h)) + 2) + mulTimeBound M ((natEnc J).length + (natEnc (2 * h)).length) ≤ 1000 * Ttot := by
      have ha : (listBitEnc (listBitEnc fxComplexEnc) flat).length + J * (2 * h) + (natEnc J).length + (natEnc (2 * h)).length + 1 ≤ 200 * (J * S) := by omega
      have hb : e + 3 ≤ 2 * (e + 2) := by omega
      have hc : (200 * (J * S)) * (2 * (e + 2)) = 400 * ((e + 2) * J * S) := by ring
      have hd : (e + 2) * J * S ≤ Ttot := by dsimp only [Ttot]; omega
      have he1 : TmW ≤ Ttot := by
        have : TmW ≤ (e + 2) * h * TmW := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hh_pos)
        have : (e + 2) * h * TmW ≤ Tnode := by dsimp only [Tnode]; omega
        exact le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ hJ_pos) (Nat.le_add_right _ _))
      have hprod := Nat.mul_le_mul ha (le_trans hlog hb)
      rw [hc] at hprod; omega
    have hS1 : (listBitEnc (listBitEnc fxComplexEnc) flat).length + J * (2 * h) + (natEnc J).length + (natEnc (2 * h)).length + 1 +
        mulTimeBound M ((natEnc J).length + (natEnc (2 * h)).length) * maxPushCount M.tm ≤ 250 * Stot := by
      have hJS_St : J * S ≤ Stot := by
        have : J * S ≤ J * Snode := Nat.mul_le_mul_left J (by omega); omega
      have hMW_St : mulTimeBound M ((natEnc J).length + (natEnc (2 * h)).length) * maxPushCount M.tm ≤ Stot := by
        calc _ ≤ TmW * maxPushCount M.tm := Nat.mul_le_mul_right _ hmle
          _ ≤ Stot := by dsimp only [Stot]; rw [Nat.add_mul]; omega
      omega
    have hC1 : Ctr * (1000 * Ttot) ≤ 1000 * C0 * Ttot := by
      calc Ctr * (1000 * Ttot) = (1000 * Ctr) * Ttot := by ring
        _ ≤ (1000 * C0) * Ttot := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hCtr_le)
        _ = 1000 * C0 * Ttot := by ring
    have hC2 : Ctr * (250 * Stot) ≤ 1000 * C0 * Stot := by
      calc Ctr * (250 * Stot) = (250 * Ctr) * Stot := by ring
        _ ≤ (1000 * C0) * Stot := Nat.mul_le_mul_right _ (by have := hCtr_le; omega)
        _ = 1000 * C0 * Stot := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Ctr hT1) hC1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Ctr hS1) hC2)⟩
  have hCh_ts : (tmListChunkFast (listBitEnc fxComplexEnc) M).timeOf ((2 * h, J), tr) ≤ 1000 * C0 * Ttot ∧
      (tmListChunkFast (listBitEnc fxComplexEnc) M).spaceOf ((2 * h, J), tr) ≤ 1000 * C0 * Stot := by
    have h0 := hCch ((2 * h, J), tr) hTrLen; dsimp only at h0
    have h2h_sz : (natEnc (2 * h)).length + 1 ≤ 2 * (e + 2) := by
      rw [natEnc_length]; have hlt : 2 * h < 2 ^ (e + 2) := by dsimp only [h]; rw [pow_add]; have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega
      have := Nat.size_le.mpr hlt; omega
    have hmle : mulTimeBound M ((natEnc (2 * h)).length + (natEnc J).length) ≤ TmW :=
      mulTimeBound_mono M (by omega)
    have hT1 : ((natEnc (2 * h)).length + 1) * ((listBitEnc (listBitEnc fxComplexEnc) tr).length + (2 * h + 1) *
        ((natEnc (2 * h)).length + (natEnc J).length + 1 + mulTimeBound M ((natEnc (2 * h)).length + (natEnc J).length))) ≤ 1000 * Ttot := by
      have ha1 : (2 * h + 1) * ((natEnc (2 * h)).length + (natEnc J).length + 1) ≤ 10 * (J * S) := by
        calc _ ≤ (3 * h) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 9 * (h * W) := by ring
          _ ≤ 9 * (J * S) := Nat.mul_le_mul_left 9 (by
              calc h * W ≤ h * (Q * W) := Nat.mul_le_mul_left h (Nat.le_mul_of_pos_left W hQ)
                _ = S := by dsimp only [S]; ring
                _ ≤ J * S := Nat.le_mul_of_pos_left S hJ_pos)
          _ ≤ 10 * (J * S) := by omega
      have ha2 : (2 * h + 1) * mulTimeBound M ((natEnc (2 * h)).length + (natEnc J).length) ≤ 3 * h * TmW := by
        calc _ ≤ (3 * h) * TmW := Nat.mul_le_mul (by omega) hmle
          _ = 3 * h * TmW := by ring
      have ha : (listBitEnc (listBitEnc fxComplexEnc) tr).length + (2 * h + 1) *
          ((natEnc (2 * h)).length + (natEnc J).length + 1 + mulTimeBound M ((natEnc (2 * h)).length + (natEnc J).length)) ≤
          160 * (J * S) + 3 * h * TmW := by rw [Nat.mul_add]; omega
      have hb : (2 * (e + 2)) * (160 * (J * S) + 3 * h * TmW) = 320 * ((e + 2) * J * S) + 6 * ((e + 2) * h * TmW) := by ring
      have hc : (e + 2) * h * TmW ≤ Ttot := by
        have : (e + 2) * h * TmW ≤ Tnode := by dsimp only [Tnode]; omega
        exact le_trans this (le_trans (Nat.le_mul_of_pos_left _ hJ_pos) (Nat.le_add_right _ _))
      have hd : (e + 2) * J * S ≤ Ttot := by dsimp only [Ttot]; omega
      have hprod := Nat.mul_le_mul h2h_sz ha; rw [hb] at hprod; omega
    have hS1 : (listBitEnc (listBitEnc fxComplexEnc) tr).length + (2 * h + 1) *
        ((natEnc (2 * h)).length + (natEnc J).length + 1) +
        mulTimeBound M ((natEnc (2 * h)).length + (natEnc J).length) * maxPushCount M.tm ≤ 250 * Stot := by
      have ha1 : (2 * h + 1) * ((natEnc (2 * h)).length + (natEnc J).length + 1) ≤ 10 * (J * S) := by
        calc _ ≤ (3 * h) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 9 * (h * W) := by ring
          _ ≤ 9 * (J * S) := Nat.mul_le_mul_left 9 (by
              calc h * W ≤ h * (Q * W) := Nat.mul_le_mul_left h (Nat.le_mul_of_pos_left W hQ)
                _ = S := by dsimp only [S]; ring
                _ ≤ J * S := Nat.le_mul_of_pos_left S hJ_pos)
          _ ≤ 10 * (J * S) := by omega
      have hJS_St : J * S ≤ Stot := by
        have : J * S ≤ J * Snode := Nat.mul_le_mul_left J (by omega); omega
      have hMW_St : mulTimeBound M ((natEnc (2 * h)).length + (natEnc J).length) * maxPushCount M.tm ≤ Stot := by
        calc _ ≤ TmW * maxPushCount M.tm := Nat.mul_le_mul_right _ hmle
          _ ≤ Stot := by dsimp only [Stot]; rw [Nat.add_mul]; omega
      omega
    have hC1 : Cch * (1000 * Ttot) ≤ 1000 * C0 * Ttot := by
      calc Cch * (1000 * Ttot) = (1000 * Cch) * Ttot := by ring
        _ ≤ (1000 * C0) * Ttot := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hCch_le)
        _ = 1000 * C0 * Ttot := by ring
    have hC2 : Cch * (250 * Stot) ≤ 1000 * C0 * Stot := by
      calc Cch * (250 * Stot) = (250 * Cch) * Stot := by ring
        _ ≤ (1000 * C0) * Stot := Nat.mul_le_mul_right _ (by have := hCch_le; omega)
        _ = 1000 * C0 * Stot := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cch hT1) hC1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cch hS1) hC2)⟩
  have ⟨hJ2H_t, hJ2H_s, hJ2H_o⟩ := tm_pair_ts mJ m2H inp hJ_t hJ_s h2H_t h2H_s hInL hJL h2HL
  have ⟨hTrIn_t, hTrIn_s, hTrIn_o⟩ := tm_pair_ts (TM2Spec.pair mJ m2H) mFlat inp hJ2H_t hJ2H_s hFl_t hFl_s hInL hJ2H_o
    (by dsimp only; rw [hSc.2.2.1]; exact hFlatEnc : _ ≤ 150 * (J * S))
  have ⟨hTr_t0, hTr_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mJ m2H) mFlat)
    (tmFloydTransposeTyped (listBitEnc fxComplexEnc) [] M) inp hTrIn_t hTrIn_s
    (by dsimp only; rw [hSc.2.2.1]; exact hTr_ts.1 : _ ≤ 1000 * C0 * Ttot)
    (by dsimp only; rw [hSc.2.2.1]; exact hTr_ts.2 : _ ≤ 1000 * C0 * Stot)
    hInL hTrIn_o (by dsimp only; rw [hSc.2.2.1]; exact hTrEnc : _ ≤ 150 * (J * S))
  have hE1 : 10 ^ 6 * C0 * JS_Al ≤ 2 * 10 ^ 6 * (C0 * Ttot) := by
    calc 10 ^ 6 * C0 * JS_Al = 10 ^ 6 * (C0 * JS_Al) := by ring
      _ ≤ 10 ^ 6 * (C0 * (2 * Ttot)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 hSnAl_T)
      _ = 2 * 10 ^ 6 * (C0 * Ttot) := by ring
  have hE2 : 2 * 10 ^ 5 * C0 * JS_Al ≤ 2 * 10 ^ 5 * (C0 * Stot) := by
    calc 2 * 10 ^ 5 * C0 * JS_Al = 2 * 10 ^ 5 * (C0 * JS_Al) := by ring
      _ ≤ 2 * 10 ^ 5 * (C0 * Stot) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 hSnAl_St)
  have hE3 : 3 * 10 ^ 5 * C0 * Ttot = 3 * 10 ^ 5 * (C0 * Ttot) := by ring
  have hE4 : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
  have hE5 : 1000 * C0 * Ttot = 1000 * (C0 * Ttot) := by ring
  have hE6 : 1000 * C0 * Stot = 1000 * (C0 * Stot) := by ring
  have hE7 : JS_Al ≤ 2 * (C0 * Ttot) := le_trans hSnAl_T (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h1_C0))
  have hE8 : JS_Al ≤ C0 * Stot := le_trans hSnAl_St (Nat.le_mul_of_pos_left _ h1_C0)
  have hTr_t : mTr.timeOf inp ≤ 10 ^ 8 * C0 * Ttot := by
    have : W ≤ JS_Al := hW_JSAl
    have : J * S ≤ Ttot := hJS_T
    have : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 8 * C0 * Ttot = 10 ^ 8 * (C0 * Ttot) := by ring
    exact le_trans hTr_t0 (by omega)
  have hTr_s : mTr.spaceOf inp ≤ 10 ^ 8 * C0 * Stot := by
    have : W ≤ JS_Al := hW_JSAl
    have : J * S ≤ Stot := by have : J * S ≤ J * Snode := Nat.mul_le_mul_left J (by omega); omega
    have : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
    have : 10 ^ 8 * C0 * Stot = 10 ^ 8 * (C0 * Stot) := by ring
    exact le_trans hTr_s0 (by omega)
  have ⟨h2HJ_t, h2HJ_s, h2HJ_o⟩ := tm_pair_ts m2H mJ inp h2H_t h2H_s hJ_t hJ_s hInL h2HL hJL
  have ⟨hChIn_t, hChIn_s, hChIn_o⟩ := tm_pair_ts (TM2Spec.pair m2H mJ) mTr inp h2HJ_t h2HJ_s hTr_t hTr_s hInL h2HJ_o
    (by dsimp only; rw [hSc.2.2.1]; exact hTrEnc : _ ≤ 150 * (J * S))
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair m2H mJ) mTr)
    (tmListChunkFast (listBitEnc fxComplexEnc) M) inp hChIn_t hChIn_s
    (by dsimp only; rw [hSc.2.2.1]; exact hCh_ts.1 : _ ≤ 1000 * C0 * Ttot)
    (by dsimp only; rw [hSc.2.2.1]; exact hCh_ts.2 : _ ≤ 1000 * C0 * Stot)
    hInL hChIn_o (by dsimp only; rw [hSc.2.2.1]; exact hOutEnc : _ ≤ 320 * (J * S))
  have hEqT : (tmDyadicStage2 M).timeOf inp = mChunk.timeOf inp := by
    unfold tmDyadicStage2; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : (tmDyadicStage2 M).spaceOf inp = mChunk.spaceOf inp := by
    unfold tmDyadicStage2; exact tmSpecCongr_spaceOf _ _ inp
  dsimp only
  rw [hEqT, hEqS]
  have hE9 : 10 ^ 8 * C0 * Ttot = 10 ^ 8 * (C0 * Ttot) := by ring
  have hE10 : 10 ^ 8 * C0 * Stot = 10 ^ 8 * (C0 * Stot) := by ring
  have hE11 : 10 ^ 9 * C0 * Ttot = 10 ^ 9 * (C0 * Ttot) := by ring
  have hE12 : 10 ^ 9 * C0 * Stot = 10 ^ 9 * (C0 * Stot) := by ring
  have hW_E : W ≤ JS_Al := hW_JSAl
  have hJS_E1 : J * S ≤ Ttot := hJS_T
  have hJS_E2 : J * S ≤ Stot := by have : J * S ≤ J * Snode := Nat.mul_le_mul_left J (by omega); omega
  have hT_C0T : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left _ h1_C0
  have hSt_C0St : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ h1_C0
  have hFin_t : mChunk.timeOf inp ≤ 10 ^ 9 * C0 * Ttot := le_trans hAll_t (by omega)
  have hFin_s : mChunk.spaceOf inp ≤ 10 ^ 9 * C0 * Stot := le_trans hAll_s (by omega)
  exact ⟨hEqSpec,
    le_trans hFin_t (le_of_eq (by dsimp only [Ttot, Tnode, S, TmM, TmE, TmW, h, J, Q, ch, W1, B, B3, B1, R2, Pf2]; ring)),
    le_trans hFin_s (le_of_eq (by dsimp only [Stot, Snode, Sal, SmM, TmE, TmW, h, J, Q, W1, B, B3, B1, R2, Pf2]; ring)),
    hOutLen, hOutRow⟩

end PrimeFinTM2.TM2.CompressedConvolution
