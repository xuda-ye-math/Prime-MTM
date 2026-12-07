import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicSpecification

/-!
# H₃ Near-Diagonal Dyadic Stage 2 — `FinTM2` Machines & Complexity Bounds

Constructs the `FinTM2` machines and proves flat time & working-space bounds for the dyadic
Stage-2 pipeline specified in `DyadicSpecification.lean`:
1. `tmTakeParity`: linear-time even/odd subsequence selector (`O(|xs|)` time & space).
2. `tmStage2BuildUForAlpha`: extracts and expands a single `α`-slice of `uPairs` into a length-`Q`
   `FxComplex` vector in `O((|uPairs| + 1) * W^2 + Q * W)` time and `O((|uPairs| + Q + 1) * W)` space.
3. `tmDyadicBlockMul M`: packs `(uSlice, v0Slice, v1Slice)` of length `d` and multiplies via
   `tmPolyMulFxScaledPair M` in `O(M(8 Q d B3) + Q d W)` time and `O(M(8 Q d B3) * maxPush + Q d W)` space.
4. `tmDyadicLevelPassFast M`: chunks `(U_list, V0_list, V1_list)` ONCE per level `ℓ < e` via
   `tmListChunkFast`, splits blocks by parity, and evaluates both disjoint passes in
   `O(2^ℓ * M(8 Q d_ℓ B3) + (ℓ + 1) * h * Q * W + 2^ℓ * M(2 e + 2))` time (LINEAR in `h`, avoiding
   quadratic `h^2` reslicing!), proved extensionally equal to `dyadicLevelPassFn` on valid inputs.
5. The top-level machine `tmDyadicStage2 M` built from these machines is in
   `DyadicStageTwoAssembly.lean`.
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.CompressedConvolution

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmNatShiftL tmRange
  tmListScanMap tmListFlatten tmReplicate tmListSlice tmListRev tmZipList tmFxAddLists

/-! ## Section 1: Encoding Helpers & Linear-Time Parity Subsequence Selector -/

/-- Exact bit-length of `(0, 0) : FxComplex`. -/
private lemma fxComplexEnc_zero_len : (fxComplexEnc (0, 0)).length = 5 := by
  dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl

/-- Exact bit-length of `listBitEnc ea (x :: xs)`. -/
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

/-- Bit-length bound for a `List FxComplex` whose elements each have encoding length `≤ W`. -/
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

/-- Bit-length bound for any `List α` whose elements each have encoding length `≤ W`. -/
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

/-- Bound `(fxComplexEnc z).length` from a coordinate bound `z.1.natAbs, z.2.natAbs ≤ M`. -/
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

/-- Coordinate bound for `fxAddLists` when each input list satisfies coordinate bounds `M1, M2`. -/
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

/-- Linear-time even/odd element selector: `takeParity true xs` returns `[xs[0], xs[2], ...]`
and `takeParity false xs` returns `[xs[1], xs[3], ...]`. -/
def takeParityStep {α : Type} (p : Bool × α) : Bool × List α :=
  (!p.1, if p.1 then [p.2] else [])

def takeParity {α : Type} (startEmit : Bool) (xs : List α) : List α :=
  (listScanMap takeParityStep startEmit xs).flatten

lemma takeParity_spec {α : Type} (d0 : α) (xs : List α) (n : ℕ) (hlen : xs.length = 2 * n) :
    (takeParity true xs).length = n ∧ (takeParity false xs).length = n ∧
    (∀ i < n, (takeParity true xs).getD i d0 = xs.getD (2 * i) d0) ∧
    (∀ i < n, (takeParity false xs).getD i d0 = xs.getD (2 * i + 1) d0) := by
  induction n generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [takeParity, listScanMap]
  | succ n ih =>
    rcases xs with _ | ⟨x0, xs1⟩
    · simp at hlen
    rcases xs1 with _ | ⟨x1, rest⟩
    · simp at hlen; omega
    have hrest : rest.length = 2 * n := by simp at hlen; omega
    have hrec := ih rest hrest
    have hT : takeParity true (x0 :: x1 :: rest) = x0 :: takeParity true rest := by
      simp [takeParity, listScanMap, takeParityStep]
    have hF : takeParity false (x0 :: x1 :: rest) = x1 :: takeParity false rest := by
      simp [takeParity, listScanMap, takeParityStep]
    rw [hT, hF]
    refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => simp
      | succ i' =>
        simp only [List.getD_cons_succ, hrec.2.2.1 i' (by omega)]
        have : 2 * (i' + 1) = (2 * i' + 1) + 1 := by ring
        rw [this, List.getD_cons_succ, List.getD_cons_succ]
    · cases i with
      | zero => simp
      | succ i' =>
        simp only [List.getD_cons_succ, hrec.2.2.2 i' (by omega)]
        have : 2 * (i' + 1) = (2 * i' + 1) + 1 := by ring
        rw [this, List.getD_cons_succ]

lemma takeParity_mem {α : Type} (b : Bool) (xs : List α) {x : α} (hx : x ∈ takeParity b xs) :
    x ∈ xs := by
  unfold takeParity at hx
  induction xs generalizing b with
  | nil => simp [listScanMap] at hx
  | cons a tl ih =>
    simp only [listScanMap, takeParityStep, List.flatten_cons, List.mem_append] at hx
    rcases hx with h1 | h2
    · split_ifs at h1
      · rcases List.mem_singleton.mp h1 with rfl; exact List.mem_cons_self
      · simp at h1
    · exact List.mem_cons_of_mem a (ih (!b) h2)

/-- `TM2Spec` for `takeParityStep`. -/
private noncomputable def tmTakeParityStep {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc boolBitEnc ea) (pairBitEnc boolBitEnc (listBitEnc ea)) (@takeParityStep α) :=
  let eIn := pairBitEnc boolBitEnc ea
  let mB := TM2Spec.fst boolBitEnc ea
  let mX := TM2Spec.snd boolBitEnc ea
  let mT := TM2Spec.const eIn boolBitEnc true
  let mF := TM2Spec.const eIn boolBitEnc false
  let mNotB := TM2Spec.cond mB mF mT
  let mNil := TM2Spec.const eIn (listBitEnc ea) []
  let mSing := TM2Spec.comp (TM2Spec.pair mX mNil) (tmListCons ea)
  let mEmit := TM2Spec.cond mB mSing mNil
  tmSpecCongr (TM2Spec.pair mNotB mEmit) (fun p => by
    unfold takeParityStep; cases p.1 <;> rfl)

private lemma isLinM_tmTakeParityStep {α : Type} (ea : α → List Bool) :
    IsLinM (tmTakeParityStep ea) := by
  let eIn := pairBitEnc boolBitEnc ea
  let L : Bool × α → ℕ := fun p => (eIn p).length + 1
  have hbLen : ∀ b : Bool, (boolBitEnc b).length = 1 := fun b => by cases b <;> rfl
  have hB := hasTSO_fst boolBitEnc ea
  have hX := hasTSO_snd boolBitEnc ea
  have hT := hasTSO_const eIn boolBitEnc true
  have hF := hasTSO_const eIn boolBitEnc false
  have hWeaken : ∀ {T S O : Bool × α → ℕ} {β : Type} {eb : β → List Bool} {f : Bool × α → β}
      {P : Bool × α → Prop} {M : TM2Spec eIn eb f}, HasTSO T S O M → HasTSOOn P T S O M :=
    fun ⟨C, hC⟩ => ⟨C, fun x _ => hC x trivial⟩
  have hNotB0 := hasTSOOn_cond hB (hWeaken hF) (hWeaken hT)
  have hNotB : HasTSO L L L (TM2Spec.cond (TM2Spec.fst boolBitEnc ea) (TM2Spec.const eIn boolBitEnc false)
      (TM2Spec.const eIn boolBitEnc true)) :=
    hasTSOOn_mono 20 (fun _ _ => trivial)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, hbLen]; split_ifs <;> omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, hbLen]; split_ifs <;> omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, hbLen]; split_ifs <;> omega) hNotB0
  have hNil0 := hasTSO_const eIn (listBitEnc ea) []
  have hNil : HasTSO L L L (TM2Spec.const eIn (listBitEnc ea) []) :=
    hasTSOOn_mono 10 (fun _ _ => trivial)
      (fun p _ => by simp only [L, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, listBitEnc, List.length_nil]; omega) hNil0
  have hSing0 := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hX hNil0) (hasTSO_tmListCons ea)
  have hSing : HasTSO L L L (TM2Spec.comp (TM2Spec.pair (TM2Spec.snd boolBitEnc ea)
      (TM2Spec.const eIn (listBitEnc ea) [])) (tmListCons ea)) :=
    hasTSOOn_mono 20 (fun _ _ => trivial)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, listBitEnc, List.length_nil]; omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, listBitEnc, List.length_nil]; omega) hSing0
  have hEmit0 := hasTSOOn_cond hB (hWeaken hSing) (hWeaken hNil)
  have hEmit : HasTSO L L L _ :=
    hasTSOOn_mono 40 (fun _ _ => trivial)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, hbLen]; split_ifs <;> omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, hbLen]; split_ifs <;> omega)
      (fun p _ => by simp only [L, eIn, pairBitEnc_length, hbLen]; split_ifs <;> omega) hEmit0
  have hAll := hasTSOOn_pair hNotB hEmit
  unfold tmTakeParityStep
  refine hasTSOOn_congr _ _ (hasTSOOn_mono 100 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro p _; simp only [L, eIn, pairBitEnc_length, hbLen]; omega

attribute [irreducible] tmTakeParityStep

/-- `TM2Spec` for `takeParity`: linear time & linear space. -/
noncomputable def tmTakeParity {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc boolBitEnc (listBitEnc ea)) (listBitEnc ea) (fun p => takeParity p.1 p.2) :=
  TM2Spec.comp (tmListScanMap boolBitEnc ea (listBitEnc ea) takeParityStep (tmTakeParityStep ea))
    (tmListFlatten ea)

lemma isLinM_tmTakeParity {α : Type} (ea : α → List Bool) : IsLinM (tmTakeParity ea) := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmTakeParityStep ea
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten ea
  have hbLen : ∀ b : Bool, (boolBitEnc b).length = 1 := fun b => by cases b <;> rfl
  have hScan : ∀ (ys : List α) (b : Bool),
      listScanTime takeParityStep
        (fun p => 2 * (tmTakeParityStep ea).timeOf p +
          6 * (boolBitEnc p.1).length + 8 * (ea p.2).length +
          18 * (boolBitEnc (takeParityStep p).1).length +
          6 * (listBitEnc ea (takeParityStep p).2).length + 52)
        b ys ≤
        (10 * Cs + 120) * ((listBitEnc ea ys).length + 1) ∧
      listScanSpace takeParityStep
        (fun p => (tmTakeParityStep ea).spaceOf p +
          4 * (boolBitEnc p.1).length + 2 * (ea p.2).length +
          4 * (boolBitEnc (takeParityStep p).1).length +
          2 * (listBitEnc ea (takeParityStep p).2).length + 12)
        b ys ≤
        (10 * Cs + 60) * ((listBitEnc ea ys).length + 1) ∧
      (listBitEnc (listBitEnc ea) (listScanMap takeParityStep b ys)).length ≤
        4 * (listBitEnc ea ys).length := by
    intro ys; induction ys with
    | nil => intro b; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons x tl ih =>
      intro b
      have hrec := ih (!b)
      have hst := hCs (b, x) trivial
      have hIn : (pairBitEnc boolBitEnc ea (b, x)).length = (ea x).length + 4 := by
        rw [pairBitEnc_length]; dsimp only; rw [hbLen]; omega
      have hEm : (listBitEnc ea (takeParityStep (b, x)).2).length ≤ 2 * (ea x).length + 2 := by
        dsimp only [takeParityStep]
        cases b
        · simp [listBitEnc]
        · simp only [ite_true]; rw [listBitEnc_cons]; simp [listBitEnc]
      have hCons : (listBitEnc ea (x :: tl)).length = 2 * (ea x).length + 2 + (listBitEnc ea tl).length := by
        rw [listBitEnc_cons]
      have hT1 : 2 * (tmTakeParityStep ea).timeOf (b, x) +
          6 * (boolBitEnc b).length + 8 * (ea x).length +
          18 * (boolBitEnc (takeParityStep (b, x)).1).length +
          6 * (listBitEnc ea (takeParityStep (b, x)).2).length + 52 ≤
          (10 * Cs + 120) * (2 * (ea x).length + 2) := by
        have ht : (tmTakeParityStep ea).timeOf (b, x) ≤ Cs * ((ea x).length + 5) := by
          have := hst.1; dsimp only at this; rw [hIn] at this; exact this
        have hcs : Cs * ((ea x).length + 5) = Cs * (ea x).length + 5 * Cs := by ring
        rw [hbLen, hbLen]
        have : (10 * Cs + 120) * (2 * (ea x).length + 2) = 20 * (Cs * (ea x).length) + 20 * Cs + 240 * (ea x).length + 240 := by ring
        omega
      have hS1 : (tmTakeParityStep ea).spaceOf (b, x) +
          4 * (boolBitEnc b).length + 2 * (ea x).length +
          4 * (boolBitEnc (takeParityStep (b, x)).1).length +
          2 * (listBitEnc ea (takeParityStep (b, x)).2).length + 12 ≤
          (10 * Cs + 60) * (2 * (ea x).length + 2) := by
        have hs : (tmTakeParityStep ea).spaceOf (b, x) ≤ Cs * ((ea x).length + 5) := by
          have := hst.2.1; dsimp only at this; rw [hIn] at this; exact this
        have hcs : Cs * ((ea x).length + 5) = Cs * (ea x).length + 5 * Cs := by ring
        rw [hbLen, hbLen]
        have : (10 * Cs + 60) * (2 * (ea x).length + 2) = 20 * (Cs * (ea x).length) + 20 * Cs + 120 * (ea x).length + 120 := by ring
        omega
      have hfst : (takeParityStep (b, x)).1 = !b := rfl
      refine ⟨?_, ?_, ?_⟩
      · simp only [listScanTime]
        have hmul : (10 * Cs + 120) * (2 * (ea x).length + 2) + (10 * Cs + 120) * ((listBitEnc ea tl).length + 1) =
            (10 * Cs + 120) * ((listBitEnc ea (x :: tl)).length + 1) := by rw [hCons]; ring
        have hsum := Nat.add_le_add hT1 hrec.1
        change _ + listScanTime takeParityStep _ (takeParityStep (b, x)).1 tl ≤ _
        rw [hfst]; exact le_trans hsum (le_of_eq hmul)
      · simp only [listScanSpace]
        have hmul : (10 * Cs + 60) * (2 * (ea x).length + 2) ≤ (10 * Cs + 60) * ((listBitEnc ea (x :: tl)).length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul2 : (10 * Cs + 60) * ((listBitEnc ea tl).length + 1) ≤ (10 * Cs + 60) * ((listBitEnc ea (x :: tl)).length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        change max _ (listScanSpace takeParityStep _ (takeParityStep (b, x)).1 tl) ≤ _
        rw [hfst]
        exact max_le (le_trans hS1 hmul) (le_trans hrec.2.1 hmul2)
      · simp only [listScanMap, listBitEnc_cons]
        have hrec3 := hrec.2.2
        have hgoal : 2 * (listBitEnc ea (takeParityStep (b, x)).2).length + 2 +
            (listBitEnc (listBitEnc ea) (listScanMap takeParityStep (!b) tl)).length ≤
            4 * (2 * (ea x).length + 2 + (listBitEnc ea tl).length) := by omega
        exact hgoal
  refine ⟨10 ^ 5 * (Cs + Cfl + 1), fun p _ => ?_⟩
  rcases p with ⟨b, xs⟩
  have hS := hScan xs b
  have hInL : (pairBitEnc boolBitEnc (listBitEnc ea) (b, xs)).length = (listBitEnc ea xs).length + 4 := by
    rw [pairBitEnc_length]; dsimp only; rw [hbLen]; omega
  set S := (listBitEnc ea xs).length + 1
  have hScanT : (tmListScanMap boolBitEnc ea (listBitEnc ea) takeParityStep (tmTakeParityStep ea)).timeOf (b, xs) ≤
      (20 * Cs + 500) * S := by
    have h0 := tmListScanMap_timeOf_le boolBitEnc ea (listBitEnc ea) takeParityStep (tmTakeParityStep ea) (b, xs)
    dsimp only at h0
    have h1 := hS.1; have h2 := hS.2.2; rw [hbLen] at h0
    have : (20 * Cs + 500) * S = 2 * ((10 * Cs + 120) * S) + 260 * S := by ring
    omega
  have hScanS : (tmListScanMap boolBitEnc ea (listBitEnc ea) takeParityStep (tmTakeParityStep ea)).spaceOf (b, xs) ≤
      (20 * Cs + 300) * S := by
    have h0 := tmListScanMap_spaceOf_le boolBitEnc ea (listBitEnc ea) takeParityStep (tmTakeParityStep ea) (b, xs)
    dsimp only at h0
    have h1 := hS.2.1; have h2 := hS.2.2; rw [hbLen] at h0
    have : (20 * Cs + 300) * S = (10 * Cs + 60) * S + 10 * Cs * S + 240 * S := by ring
    omega
  have hOut1 : (listBitEnc (listBitEnc ea) (listScanMap takeParityStep b xs)).length ≤ 4 * S := by
    have := hS.2.2; omega
  have hFl := hCfl (listScanMap takeParityStep b xs) trivial
  have hFlT : (tmListFlatten ea).timeOf (listScanMap takeParityStep b xs) ≤ Cfl * (4 * S + 1) := by
    have := hFl.1; dsimp only at this; exact le_trans this (Nat.mul_le_mul_left Cfl (by omega))
  have hFlS : (tmListFlatten ea).spaceOf (listScanMap takeParityStep b xs) ≤ Cfl * (4 * S + 1) := by
    have := hFl.2.1; dsimp only at this; exact le_trans this (Nat.mul_le_mul_left Cfl (by omega))
  have hOut2 : (listBitEnc ea (takeParity b xs)).length ≤ 4 * S := by
    have hlen_le : ∀ (ls : List (List α)), (listBitEnc ea ls.flatten).length ≤ (listBitEnc (listBitEnc ea) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih =>
        simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hlen_le _) hOut1
  have hComp := tm_comp_ts (tmListScanMap boolBitEnc ea (listBitEnc ea) takeParityStep (tmTakeParityStep ea))
    (tmListFlatten ea) (b, xs) hScanT hScanS hFlT hFlS (by omega : (pairBitEnc boolBitEnc (listBitEnc ea) (b, xs)).length ≤ 5 * S)
    hOut1 hOut2
  dsimp only [tmTakeParity]
  refine ⟨?_, ?_, ?_⟩
  · have hmul : 10 ^ 5 * (Cs + Cfl + 1) * ((pairBitEnc boolBitEnc (listBitEnc ea) (b, xs)).length + 1) ≥
        10 ^ 5 * (Cs + Cfl + 1) * S := Nat.mul_le_mul_left _ (by omega)
    have : 2 * ((20 * Cs + 500) * S) + 2 * (Cfl * (4 * S + 1)) + 4 * (5 * S) + 4 * (4 * S) + 4 * (4 * S) + 18 ≤
        10 ^ 5 * (Cs + Cfl + 1) * S := by
      have h1 : 4 * S + 1 ≤ 5 * S := by omega
      have h2 : Cfl * (4 * S + 1) ≤ 5 * (Cfl * S) := by
        calc Cfl * (4 * S + 1) ≤ Cfl * (5 * S) := Nat.mul_le_mul_left _ h1
          _ = 5 * (Cfl * S) := by ring
      have h3 : 2 * ((20 * Cs + 500) * S) = 40 * (Cs * S) + 1000 * S := by ring
      have h4 : 10 ^ 5 * (Cs + Cfl + 1) * S = 10 ^ 5 * (Cs * S) + 10 ^ 5 * (Cfl * S) + 10 ^ 5 * S := by ring
      omega
    exact le_trans hComp.1 (le_trans this hmul)
  · have hmul : 10 ^ 5 * (Cs + Cfl + 1) * ((pairBitEnc boolBitEnc (listBitEnc ea) (b, xs)).length + 1) ≥
        10 ^ 5 * (Cs + Cfl + 1) * S := Nat.mul_le_mul_left _ (by omega)
    have : (20 * Cs + 300) * S + Cfl * (4 * S + 1) + 2 * (5 * S) + 4 * S + 2 * (4 * S) + 1 ≤
        10 ^ 5 * (Cs + Cfl + 1) * S := by
      have h1 : 4 * S + 1 ≤ 5 * S := by omega
      have h2 : Cfl * (4 * S + 1) ≤ 5 * (Cfl * S) := by
        calc Cfl * (4 * S + 1) ≤ Cfl * (5 * S) := Nat.mul_le_mul_left _ h1
          _ = 5 * (Cfl * S) := by ring
      have h3 : (20 * Cs + 300) * S = 20 * (Cs * S) + 300 * S := by ring
      have h4 : 10 ^ 5 * (Cs + Cfl + 1) * S = 10 ^ 5 * (Cs * S) + 10 ^ 5 * (Cfl * S) + 10 ^ 5 * S := by ring
      omega
    exact le_trans hComp.2 (le_trans this hmul)
  · have : 4 * S ≤ 10 ^ 5 * (Cs + Cfl + 1) * ((pairBitEnc boolBitEnc (listBitEnc ea) (b, xs)).length + 1) := by
      have h1 : S ≤ (pairBitEnc boolBitEnc (listBitEnc ea) (b, xs)).length + 1 := by omega
      have h2 : 4 ≤ 10 ^ 5 * (Cs + Cfl + 1) := by omega
      exact Nat.mul_le_mul h2 h1
    exact le_trans hOut2 this

attribute [irreducible] tmTakeParity

/-! ## Section 2: `tmStage2BuildUForAlpha` -/

private noncomputable def tmFilterUForAlphaStep :
    TM2Spec (pairBitEnc nat2Enc natFxEnc) (pairBitEnc nat2Enc (listBitEnc natFxEnc))
      (fun q : (ℕ × ℕ) × (ℕ × FxComplex) => (q.1, filterUForAlphaStep q.1 q.2)) :=
  let eIn := pairBitEnc nat2Enc natFxEnc
  let mCtx := TM2Spec.fst nat2Enc natFxEnc
  let mP := TM2Spec.snd nat2Enc natFxEnc
  let mQ := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mAl := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let mTag := TM2Spec.comp mP (TM2Spec.fst natEnc fxComplexEnc)
  let mZ := TM2Spec.comp mP (TM2Spec.snd natEnc fxComplexEnc)
  let mDM := TM2Spec.comp (TM2Spec.pair mTag mQ) tmNatDivMod
  let mDiv := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mMod := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mDiv mAl) tmNatEq
  let mPair := TM2Spec.pair mMod mZ
  let mNil := TM2Spec.const eIn (listBitEnc natFxEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mPair mNil) (tmListCons natFxEnc)
  let mEmit := TM2Spec.cond mEq mSing mNil
  tmSpecCongr (TM2Spec.pair mCtx mEmit) (fun q => by
    unfold filterUForAlphaStep; rfl)

private lemma tmFilterUForAlphaStep_bounds :
    ∃ C : ℕ, ∀ (Q α : ℕ) (p : ℕ × FxComplex) (W : ℕ),
      20 ≤ W → (natEnc Q).length ≤ W → (natEnc α).length ≤ W →
      (natEnc p.1).length ≤ W → (fxComplexEnc p.2).length ≤ W →
      tmFilterUForAlphaStep.timeOf ((Q, α), p) ≤ C * W ^ 2 ∧
      tmFilterUForAlphaStep.spaceOf ((Q, α), p) ≤ C * W ∧
      (listBitEnc natFxEnc (filterUForAlphaStep (Q, α) p)).length ≤ 8 * W := by
  obtain ⟨Cdm, hCdm⟩ := hasTSO_tmNatDivMod
  obtain ⟨Ceq, hCeq⟩ := hasTSO_tmNatEq
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons natFxEnc
  set C0 := Cdm + Ceq + Cc + 10
  refine ⟨10 ^ 6 * C0, fun Q α p W hW hQL hAlL hTagL hZL => ?_⟩
  let eIn := pairBitEnc nat2Enc natFxEnc
  let a : (ℕ × ℕ) × (ℕ × FxComplex) := ((Q, α), p)
  have hQAl : (nat2Enc (Q, α)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hPL : (natFxEnc p).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hInL : (pairBitEnc nat2Enc natFxEnc a).length ≤ 10 * W + 10 := by
    rw [pairBitEnc_length]; dsimp only [a]; omega
  have hW1 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hDivL : (natEnc (p.1 / Q)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (Nat.div_le_self _ _)) (by rwa [← natEnc_length])
  have hModL : (natEnc (p.1 % Q)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (Nat.mod_le _ _)) (by rwa [← natEnc_length])
  have hDML : (nat2Enc (p.1 / Q, p.1 % Q)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hPairL : (natFxEnc (p.1 % Q, p.2)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hSingL : (listBitEnc natFxEnc [(p.1 % Q, p.2)]).length ≤ 8 * W := by
    rw [listBitEnc_cons]; simp only [listBitEnc, List.length_nil]; omega
  have hNilL : (listBitEnc natFxEnc []).length ≤ 8 * W := by simp [listBitEnc]
  have hEmL : (listBitEnc natFxEnc (filterUForAlphaStep (Q, α) p)).length ≤ 8 * W := by
    unfold filterUForAlphaStep; dsimp only; split_ifs
    · exact hSingL
    · exact hNilL
  -- Sub-machine bounds:
  let mCtx := TM2Spec.fst nat2Enc natFxEnc
  let mP := TM2Spec.snd nat2Enc natFxEnc
  let mQ := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mAl := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let mTag := TM2Spec.comp mP (TM2Spec.fst natEnc fxComplexEnc)
  let mZ := TM2Spec.comp mP (TM2Spec.snd natEnc fxComplexEnc)
  let mDM := TM2Spec.comp (TM2Spec.pair mTag mQ) tmNatDivMod
  let mDiv := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mMod := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mEq := TM2Spec.comp (TM2Spec.pair mDiv mAl) tmNatEq
  let mPair := TM2Spec.pair mMod mZ
  let mNil := TM2Spec.const eIn (listBitEnc natFxEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mPair mNil) (tmListCons natFxEnc)
  let mEmit := TM2Spec.cond mEq mSing mNil
  have hCtx_t : mCtx.timeOf a ≤ 50 * W := le_trans (fst_timeOf_le _ _ _) (by omega)
  have hCtx_s : mCtx.spaceOf a ≤ 30 * W := le_trans (fst_spaceOf_le _ _ _) (by omega)
  have hP_t : mP.timeOf a ≤ 50 * W := le_trans (snd_timeOf_le _ _ _) (by omega)
  have hP_s : mP.spaceOf a ≤ 40 * W := le_trans (snd_spaceOf_le _ _ _) (by omega)
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts mCtx (TM2Spec.fst natEnc natEnc) a hCtx_t hCtx_s
    (le_trans (fst_timeOf_le natEnc natEnc (Q, α)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc natEnc (Q, α)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hQAl hQL
  have ⟨hAl_t, hAl_s⟩ := tm_comp_ts mCtx (TM2Spec.snd natEnc natEnc) a hCtx_t hCtx_s
    (le_trans (snd_timeOf_le natEnc natEnc (Q, α)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (snd_spaceOf_le natEnc natEnc (Q, α)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hQAl hAlL
  have ⟨hTag_t, hTag_s⟩ := tm_comp_ts mP (TM2Spec.fst natEnc fxComplexEnc) a hP_t hP_s
    (le_trans (fst_timeOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 15 * W) hInL hPL hTagL
  have ⟨hZ_t, hZ_s⟩ := tm_comp_ts mP (TM2Spec.snd natEnc fxComplexEnc) a hP_t hP_s
    (le_trans (snd_timeOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 20 * W)
    (le_trans (snd_spaceOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 15 * W) hInL hPL hZL
  have ⟨hTQ_t, hTQ_s, hTQ_o⟩ := tm_pair_ts mTag mQ a hTag_t hTag_s hQ_t hQ_s hInL hTagL hQL
  have hDM0 := hCdm (p.1, Q) trivial
  have hDM_t0 : tmNatDivMod.timeOf (p.1, Q) ≤ 9 * C0 * W ^ 2 := by
    have h1 : ((natEnc p.1).length + (natEnc Q).length + 1) ^ 2 ≤ 9 * W ^ 2 := by nlinarith only [hTagL, hQL, hW]
    have h2 := le_trans hDM0.1 (Nat.mul_le_mul_left Cdm h1)
    have h3 : Cdm * (9 * W ^ 2) = 9 * Cdm * W ^ 2 := by ring
    have h4 : 9 * Cdm * W ^ 2 ≤ 9 * C0 * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hDM_s0 : tmNatDivMod.spaceOf (p.1, Q) ≤ 3 * C0 * W := by
    have h1 : (natEnc p.1).length + (natEnc Q).length + 1 ≤ 3 * W := by omega
    have h2 := le_trans hDM0.2.1 (Nat.mul_le_mul_left Cdm h1)
    have h3 : Cdm * (3 * W) = 3 * Cdm * W := by ring
    have h4 : 3 * Cdm * W ≤ 3 * C0 * W := Nat.mul_le_mul_right _ (by omega)
    omega
  have ⟨hDM_t, hDM_s⟩ := tm_comp_ts (TM2Spec.pair mTag mQ) tmNatDivMod a hTQ_t hTQ_s hDM_t0 hDM_s0 hInL hTQ_o hDML
  have ⟨hDiv_t, hDiv_s⟩ := tm_comp_ts mDM (TM2Spec.fst natEnc natEnc) a hDM_t hDM_s
    (le_trans (fst_timeOf_le natEnc natEnc (p.1 / Q, p.1 % Q)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc natEnc (p.1 / Q, p.1 % Q)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hDML hDivL
  have ⟨hMod_t, hMod_s⟩ := tm_comp_ts mDM (TM2Spec.snd natEnc natEnc) a hDM_t hDM_s
    (le_trans (snd_timeOf_le natEnc natEnc (p.1 / Q, p.1 % Q)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (snd_spaceOf_le natEnc natEnc (p.1 / Q, p.1 % Q)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hDML hModL
  have ⟨hDA_t, hDA_s, hDA_o⟩ := tm_pair_ts mDiv mAl a hDiv_t hDiv_s hAl_t hAl_s hInL hDivL hAlL
  have hEq0 := hCeq (p.1 / Q, α) trivial
  have hEq_t0 : tmNatEq.timeOf (p.1 / Q, α) ≤ 5 * C0 * W := by
    have h1 : (nat2Enc (p.1 / Q, α)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 := le_trans hEq0.1 (Nat.mul_le_mul_left Ceq h1)
    have h3 : Ceq * (5 * W) = 5 * Ceq * W := by ring
    have h4 : 5 * Ceq * W ≤ 5 * C0 * W := Nat.mul_le_mul_right _ (by omega)
    omega
  have hEq_s0 : tmNatEq.spaceOf (p.1 / Q, α) ≤ 5 * C0 * W := by
    have h1 : (nat2Enc (p.1 / Q, α)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 := le_trans hEq0.2.1 (Nat.mul_le_mul_left Ceq h1)
    have h3 : Ceq * (5 * W) = 5 * Ceq * W := by ring
    have h4 : 5 * Ceq * W ≤ 5 * C0 * W := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBoolL : (boolBitEnc (decide (p.1 / Q = α))).length ≤ 1 := by cases decide (p.1 / Q = α) <;> rfl
  have ⟨hEq_t, hEq_s⟩ := tm_comp_ts (TM2Spec.pair mDiv mAl) tmNatEq a hDA_t hDA_s hEq_t0 hEq_s0 hInL hDA_o hBoolL
  have ⟨hPr_t, hPr_s, hPr_o⟩ := tm_pair_ts mMod mZ a hMod_t hMod_s hZ_t hZ_s hInL hModL hZL
  have hNil_t : mNil.timeOf a ≤ 30 * W := by dsimp only [mNil, eIn]; rw [tm2Spec_const_timeOf]; omega
  have hNil_s : mNil.spaceOf a ≤ 20 * W := by dsimp only [mNil, eIn]; rw [tm2Spec_const_spaceOf]; simp [listBitEnc]; omega
  have ⟨hPN_t, hPN_s, hPN_o⟩ := tm_pair_ts mPair mNil a hPr_t hPr_s hNil_t hNil_s hInL hPr_o hNilL
  have hC0' := hCc ((p.1 % Q, p.2), []) trivial
  have hC_t0 : (tmListCons natFxEnc).timeOf ((p.1 % Q, p.2), []) ≤ 10 * C0 * W := by
    have h1 : (pairBitEnc natFxEnc (listBitEnc natFxEnc) ((p.1 % Q, p.2), [])).length + 1 ≤ 10 * W := by
      rw [pairBitEnc_length]; dsimp only; simp [listBitEnc]; omega
    have h2 := le_trans hC0'.1 (Nat.mul_le_mul_left Cc h1)
    have h3 : Cc * (10 * W) = 10 * Cc * W := by ring
    have h4 : 10 * Cc * W ≤ 10 * C0 * W := Nat.mul_le_mul_right _ (by omega)
    omega
  have hC_s0 : (tmListCons natFxEnc).spaceOf ((p.1 % Q, p.2), []) ≤ 10 * C0 * W := by
    have h1 : (pairBitEnc natFxEnc (listBitEnc natFxEnc) ((p.1 % Q, p.2), [])).length + 1 ≤ 10 * W := by
      rw [pairBitEnc_length]; dsimp only; simp [listBitEnc]; omega
    have h2 := le_trans hC0'.2.1 (Nat.mul_le_mul_left Cc h1)
    have h3 : Cc * (10 * W) = 10 * Cc * W := by ring
    have h4 : 10 * Cc * W ≤ 10 * C0 * W := Nat.mul_le_mul_right _ (by omega)
    omega
  have ⟨hSg_t, hSg_s⟩ := tm_comp_ts (TM2Spec.pair mPair mNil) (tmListCons natFxEnc) a hPN_t hPN_s hC_t0 hC_s0 hInL hPN_o hSingL
  have ⟨hEm_t, hEm_s, hEm_o⟩ := tm_cond_ts3 mEq mSing mNil a hEq_t hEq_s hSg_t hSg_s hNil_t hNil_s hInL hSingL hNilL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mEmit a hCtx_t hCtx_s hEm_t hEm_s hInL hQAl hEm_o
  unfold tmFilterUForAlphaStep
  dsimp only [tmSpecCongr]
  have hC0W : C0 * W ≤ C0 * W ^ 2 := Nat.mul_le_mul_left C0 hW1
  have hW_C0 : W ≤ C0 * W := Nat.le_mul_of_pos_left W (by omega)
  have hC0W2_eq : 10 ^ 6 * C0 * W ^ 2 = 10 ^ 6 * (C0 * W ^ 2) := by ring
  have hC0W_eq : 10 ^ 6 * C0 * W = 10 ^ 6 * (C0 * W) := by ring
  have h9 : 9 * C0 * W ^ 2 = 9 * (C0 * W ^ 2) := by ring
  have h3 : 3 * C0 * W = 3 * (C0 * W) := by ring
  have h5 : 5 * C0 * W = 5 * (C0 * W) := by ring
  have h10 : 10 * C0 * W = 10 * (C0 * W) := by ring
  refine ⟨?_, ?_, hEmL⟩
  · change (TM2Spec.pair mCtx mEmit).timeOf a ≤ _; omega
  · change (TM2Spec.pair mCtx mEmit).spaceOf a ≤ _; omega

attribute [irreducible] tmFilterUForAlphaStep

private noncomputable def tmExpandUForAlphaStep :
    TM2Spec (pairBitEnc natEnc natFxEnc) (pairBitEnc natEnc (listBitEnc fxComplexEnc))
      expandUForAlphaStep :=
  let eIn := pairBitEnc natEnc natFxEnc
  let mPrev := TM2Spec.fst natEnc natFxEnc
  let mP := TM2Spec.snd natEnc natFxEnc
  let mI := TM2Spec.comp mP (TM2Spec.fst natEnc fxComplexEnc)
  let mZ := TM2Spec.comp mP (TM2Spec.snd natEnc fxComplexEnc)
  let mOne := TM2Spec.const eIn natEnc 1
  let mI1 := TM2Spec.comp (TM2Spec.pair mI mOne) tmNatAdd
  let mGap := TM2Spec.comp (TM2Spec.pair mI mPrev) tmNatSub
  let mZeroFx := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mZeros := TM2Spec.comp (TM2Spec.pair mGap mZeroFx) (tmReplicate fxComplexEnc)
  let mNil := TM2Spec.const eIn (listBitEnc fxComplexEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mZ mNil) (tmListCons fxComplexEnc)
  let mEmit := TM2Spec.comp (TM2Spec.pair mZeros mSing) (tmListAppend fxComplexEnc)
  tmSpecCongr (TM2Spec.pair mI1 mEmit) (fun _ => rfl)

private lemma tmExpandUForAlphaStep_bounds :
    ∃ C : ℕ, ∀ (prev : ℕ) (p : ℕ × FxComplex) (W : ℕ),
      20 ≤ W → (natEnc prev).length ≤ W → (natEnc p.1).length ≤ W →
      (natEnc (p.1 + 1)).length ≤ W → (fxComplexEnc p.2).length ≤ W →
      tmExpandUForAlphaStep.timeOf (prev, p) ≤ C * ((p.1 - prev + 1) * W) ∧
      tmExpandUForAlphaStep.spaceOf (prev, p) ≤ C * ((p.1 - prev + 1) * W) ∧
      (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length ≤ 12 * (p.1 - prev) + 2 * W + 10 := by
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmNatAdd
  obtain ⟨Csub, hCsub⟩ := hasTSO_tmNatSub
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons fxComplexEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend fxComplexEnc
  set C0 := Cadd + Csub + Crep + Cc + Capp + 10
  refine ⟨10 ^ 5 * C0, fun prev p W hW hPrL hIL hI1L hZL => ?_⟩
  let eIn := pairBitEnc natEnc natFxEnc
  let a : ℕ × (ℕ × FxComplex) := (prev, p)
  set g := p.1 - prev
  set G := (g + 1) * W
  have hWG : W ≤ G := Nat.le_mul_of_pos_left W (Nat.succ_pos g)
  have hPL : (natFxEnc p).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; omega
  have hInL : (pairBitEnc natEnc natFxEnc a).length ≤ 6 * W + 6 := by rw [pairBitEnc_length]; dsimp only [a]; omega
  have hGapL : (natEnc g).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by rwa [← natEnc_length])
  have hZerosL : (listBitEnc fxComplexEnc (List.replicate g (0, 0))).length ≤ 12 * g := by
    have h0 := listBitEnc_fxComplex_le (xs := List.replicate g (0, 0)) (W := 5)
      (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate, mul_comm] at h0; exact h0
  have hSingL : (listBitEnc fxComplexEnc [p.2]).length ≤ 2 * W + 2 := by
    rw [listBitEnc_cons]; simp only [listBitEnc, List.length_nil]; omega
  have hEmitL : (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length ≤ 12 * g + 2 * W + 10 := by
    unfold expandUForAlphaStep; dsimp only; rw [listBitEnc_append, List.length_append]
    change (listBitEnc fxComplexEnc (List.replicate g (0, 0))).length + (listBitEnc fxComplexEnc [p.2]).length ≤ _
    omega
  have hEmitG : (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length ≤ 20 * G := by
    have h1 : 12 * g ≤ 12 * (g * W) := by
      have : g ≤ g * W := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : G = g * W + W := by dsimp only [G]; ring
    omega
  have hZerosG : (listBitEnc fxComplexEnc (List.replicate g (0, 0))).length ≤ 12 * G := by
    have h1 : 12 * g ≤ 12 * (g * W) := by
      have : g ≤ g * W := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : G = g * W + W := by dsimp only [G]; ring
    omega
  -- Sub-machine bounds:
  let mPrev := TM2Spec.fst natEnc natFxEnc
  let mP := TM2Spec.snd natEnc natFxEnc
  let mI := TM2Spec.comp mP (TM2Spec.fst natEnc fxComplexEnc)
  let mZ := TM2Spec.comp mP (TM2Spec.snd natEnc fxComplexEnc)
  let mOne := TM2Spec.const eIn natEnc 1
  let mI1 := TM2Spec.comp (TM2Spec.pair mI mOne) tmNatAdd
  let mGap := TM2Spec.comp (TM2Spec.pair mI mPrev) tmNatSub
  let mZeroFx := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mZeros := TM2Spec.comp (TM2Spec.pair mGap mZeroFx) (tmReplicate fxComplexEnc)
  let mNil := TM2Spec.const eIn (listBitEnc fxComplexEnc) []
  let mSing := TM2Spec.comp (TM2Spec.pair mZ mNil) (tmListCons fxComplexEnc)
  let mEmit := TM2Spec.comp (TM2Spec.pair mZeros mSing) (tmListAppend fxComplexEnc)
  have hPrev_t : mPrev.timeOf a ≤ 30 * W := le_trans (fst_timeOf_le _ _ _) (by omega)
  have hPrev_s : mPrev.spaceOf a ≤ 20 * W := le_trans (fst_spaceOf_le _ _ _) (by omega)
  have hP_t : mP.timeOf a ≤ 30 * W := le_trans (snd_timeOf_le _ _ _) (by omega)
  have hP_s : mP.spaceOf a ≤ 30 * W := le_trans (snd_spaceOf_le _ _ _) (by omega)
  have ⟨hI_t, hI_s⟩ := tm_comp_ts mP (TM2Spec.fst natEnc fxComplexEnc) a hP_t hP_s
    (le_trans (fst_timeOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 15 * W) hInL hPL hIL
  have ⟨hZ_t, hZ_s⟩ := tm_comp_ts mP (TM2Spec.snd natEnc fxComplexEnc) a hP_t hP_s
    (le_trans (snd_timeOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 20 * W)
    (le_trans (snd_spaceOf_le natEnc fxComplexEnc p) (by rw [pairBitEnc_length]; omega) : _ ≤ 15 * W) hInL hPL hZL
  have hOneL : (natEnc 1).length ≤ 1 := by simp [natEnc_length]
  have hOne_t : mOne.timeOf a ≤ 20 * W := by dsimp only [mOne, eIn]; rw [tm2Spec_const_timeOf]; omega
  have hOne_s : mOne.spaceOf a ≤ 10 * W := by dsimp only [mOne, eIn]; rw [tm2Spec_const_spaceOf]; omega
  have ⟨hIO_t, hIO_s, hIO_o⟩ := tm_pair_ts mI mOne a hI_t hI_s hOne_t hOne_s hInL hIL hOneL
  have hAdd0 := hCadd (p.1, 1) trivial
  have hAdd_ts : tmNatAdd.timeOf (p.1, 1) ≤ 5 * C0 * W ∧ tmNatAdd.spaceOf (p.1, 1) ≤ 5 * C0 * W := by
    have h1 : (nat2Enc (p.1, 1)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * 5 ≤ 5 * C0 := by omega
    exact ⟨le_trans hAdd0.1 (by calc Cadd * ((nat2Enc (p.1, 1)).length + 1) ≤ Cadd * (5 * W) := Nat.mul_le_mul_left _ h1
        _ = (Cadd * 5) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ h2),
      le_trans hAdd0.2.1 (by calc Cadd * ((nat2Enc (p.1, 1)).length + 1) ≤ Cadd * (5 * W) := Nat.mul_le_mul_left _ h1
        _ = (Cadd * 5) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hI1_t, hI1_s⟩ := tm_comp_ts (TM2Spec.pair mI mOne) tmNatAdd a hIO_t hIO_s hAdd_ts.1 hAdd_ts.2 hInL hIO_o hI1L
  have ⟨hIP_t, hIP_s, hIP_o⟩ := tm_pair_ts mI mPrev a hI_t hI_s hPrev_t hPrev_s hInL hIL hPrL
  have hSub0 := hCsub (p.1, prev) trivial
  have hSub_ts : tmNatSub.timeOf (p.1, prev) ≤ 5 * C0 * W ∧ tmNatSub.spaceOf (p.1, prev) ≤ 5 * C0 * W := by
    have h1 : (nat2Enc (p.1, prev)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Csub * 5 ≤ 5 * C0 := by omega
    exact ⟨le_trans hSub0.1 (by calc Csub * ((nat2Enc (p.1, prev)).length + 1) ≤ Csub * (5 * W) := Nat.mul_le_mul_left _ h1
        _ = (Csub * 5) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ h2),
      le_trans hSub0.2.1 (by calc Csub * ((nat2Enc (p.1, prev)).length + 1) ≤ Csub * (5 * W) := Nat.mul_le_mul_left _ h1
        _ = (Csub * 5) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hGap_t, hGap_s⟩ := tm_comp_ts (TM2Spec.pair mI mPrev) tmNatSub a hIP_t hIP_s hSub_ts.1 hSub_ts.2 hInL hIP_o hGapL
  have hZfx_t : mZeroFx.timeOf a ≤ 20 * W := by dsimp only [mZeroFx, eIn]; rw [tm2Spec_const_timeOf]; omega
  have hZfx_s : mZeroFx.spaceOf a ≤ 10 * W := by dsimp only [mZeroFx, eIn]; rw [tm2Spec_const_spaceOf, fxComplexEnc_zero_len]; omega
  have ⟨hGZ_t, hGZ_s, hGZ_o⟩ := tm_pair_ts mGap mZeroFx a hGap_t hGap_s hZfx_t hZfx_s hInL hGapL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have hRep0 := hCrep (g, (0, 0)) trivial
  have hRep_ts : (tmReplicate fxComplexEnc).timeOf (g, (0, 0)) ≤ 8 * C0 * G ∧
      (tmReplicate fxComplexEnc).spaceOf (g, (0, 0)) ≤ 8 * C0 * G := by
    have h1 : (g + 1) * ((natEnc g).length + (fxComplexEnc (0, 0)).length + 1) ≤ 8 * G := by
      rw [fxComplexEnc_zero_len]
      have : (natEnc g).length + 5 + 1 ≤ 8 * W := by omega
      calc (g + 1) * ((natEnc g).length + 5 + 1) ≤ (g + 1) * (8 * W) := Nat.mul_le_mul_left _ this
        _ = 8 * G := by dsimp only [G]; ring
    have h2 : Crep * 8 ≤ 8 * C0 := by omega
    exact ⟨le_trans hRep0.1 (by calc Crep * ((g + 1) * ((natEnc g).length + (fxComplexEnc (0, 0)).length + 1)) ≤ Crep * (8 * G) := Nat.mul_le_mul_left _ h1
        _ = (Crep * 8) * G := by ring
        _ ≤ (8 * C0) * G := Nat.mul_le_mul_right _ h2),
      le_trans hRep0.2.1 (by calc Crep * ((g + 1) * ((natEnc g).length + (fxComplexEnc (0, 0)).length + 1)) ≤ Crep * (8 * G) := Nat.mul_le_mul_left _ h1
        _ = (Crep * 8) * G := by ring
        _ ≤ (8 * C0) * G := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hZeros_t, hZeros_s⟩ := tm_comp_ts (TM2Spec.pair mGap mZeroFx) (tmReplicate fxComplexEnc) a hGZ_t hGZ_s hRep_ts.1 hRep_ts.2 hInL hGZ_o hZerosG
  have hNilL : (listBitEnc fxComplexEnc []).length ≤ 1 := by simp [listBitEnc]
  have hNil_t : mNil.timeOf a ≤ 20 * W := by dsimp only [mNil, eIn]; rw [tm2Spec_const_timeOf]; omega
  have hNil_s : mNil.spaceOf a ≤ 10 * W := by dsimp only [mNil, eIn]; rw [tm2Spec_const_spaceOf]; simp [listBitEnc]; omega
  have ⟨hZN_t, hZN_s, hZN_o⟩ := tm_pair_ts mZ mNil a hZ_t hZ_s hNil_t hNil_s hInL hZL hNilL
  have hCc0 := hCc (p.2, []) trivial
  have hCc_ts : (tmListCons fxComplexEnc).timeOf (p.2, []) ≤ 6 * C0 * W ∧
      (tmListCons fxComplexEnc).spaceOf (p.2, []) ≤ 6 * C0 * W := by
    have h1 : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (p.2, [])).length + 1 ≤ 6 * W := by
      rw [pairBitEnc_length]; dsimp only; simp [listBitEnc]; omega
    have h2 : Cc * 6 ≤ 6 * C0 := by omega
    exact ⟨le_trans hCc0.1 (by calc Cc * _ ≤ Cc * (6 * W) := Nat.mul_le_mul_left _ h1
        _ = (Cc * 6) * W := by ring
        _ ≤ (6 * C0) * W := Nat.mul_le_mul_right _ h2),
      le_trans hCc0.2.1 (by calc Cc * _ ≤ Cc * (6 * W) := Nat.mul_le_mul_left _ h1
        _ = (Cc * 6) * W := by ring
        _ ≤ (6 * C0) * W := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hSg_t, hSg_s⟩ := tm_comp_ts (TM2Spec.pair mZ mNil) (tmListCons fxComplexEnc) a hZN_t hZN_s hCc_ts.1 hCc_ts.2 hInL hZN_o hSingL
  have ⟨hZS_t, hZS_s, hZS_o⟩ := tm_pair_ts mZeros mSing a hZeros_t hZeros_s hSg_t hSg_s hInL hZerosG hSingL
  have hApp0 := hCapp (List.replicate g (0, 0), [p.2]) trivial
  have hApp_ts : (tmListAppend fxComplexEnc).timeOf (List.replicate g (0, 0), [p.2]) ≤ 30 * C0 * G ∧
      (tmListAppend fxComplexEnc).spaceOf (List.replicate g (0, 0), [p.2]) ≤ 30 * C0 * G := by
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (List.replicate g (0, 0), [p.2])).length + 1 ≤ 30 * G := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Capp * 30 ≤ 30 * C0 := by omega
    exact ⟨le_trans hApp0.1 (by calc Capp * _ ≤ Capp * (30 * G) := Nat.mul_le_mul_left _ h1
        _ = (Capp * 30) * G := by ring
        _ ≤ (30 * C0) * G := Nat.mul_le_mul_right _ h2),
      le_trans hApp0.2.1 (by calc Capp * _ ≤ Capp * (30 * G) := Nat.mul_le_mul_left _ h1
        _ = (Capp * 30) * G := by ring
        _ ≤ (30 * C0) * G := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hEm_t, hEm_s⟩ := tm_comp_ts (TM2Spec.pair mZeros mSing) (tmListAppend fxComplexEnc) a hZS_t hZS_s hApp_ts.1 hApp_ts.2 hInL hZS_o hEmitG
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mI1 mEmit a hI1_t hI1_s hEm_t hEm_s hInL hI1L hEmitG
  have hC0W : C0 * W ≤ C0 * G := Nat.mul_le_mul_left C0 hWG
  have hG_C0 : G ≤ C0 * G := Nat.le_mul_of_pos_left G (by omega)
  have hC0W5 : 5 * C0 * W = 5 * (C0 * W) := by ring
  have hC0W6 : 6 * C0 * W = 6 * (C0 * W) := by ring
  have hC0G8 : 8 * C0 * G = 8 * (C0 * G) := by ring
  have hC0G30 : 30 * C0 * G = 30 * (C0 * G) := by ring
  unfold tmExpandUForAlphaStep
  refine ⟨?_, ?_, hEmitL⟩
  · change (TM2Spec.pair mI1 mEmit).timeOf a ≤ _
    have : 10 ^ 5 * C0 * G = 10 ^ 5 * (C0 * G) := by ring
    omega
  · change (TM2Spec.pair mI1 mEmit).spaceOf a ≤ _
    have : 10 ^ 5 * C0 * G = 10 ^ 5 * (C0 * G) := by ring
    omega

attribute [irreducible] tmExpandUForAlphaStep

/-- `TM2Spec` for `stage2BuildUForAlpha`. -/
noncomputable def tmStage2BuildUForAlpha :
    TM2Spec (pairBitEnc nat2Enc nodePairsEnc) (listBitEnc fxComplexEnc)
      (fun p : (ℕ × ℕ) × NodePairs => stage2BuildUForAlpha p.1.1 p.1.2 p.2) :=
  let eIn := pairBitEnc nat2Enc nodePairsEnc
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc nodePairsEnc) (TM2Spec.fst natEnc natEnc)
  let mFiltScan := tmListScanMap nat2Enc natFxEnc (listBitEnc natFxEnc)
    (fun q => (q.1, filterUForAlphaStep q.1 q.2)) tmFilterUForAlphaStep
  let mFilt := TM2Spec.comp mFiltScan (tmListFlatten natFxEnc)
  let mZeroFx := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mSent := TM2Spec.pair mQ mZeroFx
  let mNilP := TM2Spec.const eIn nodePairsEnc []
  let mSentL := TM2Spec.comp (TM2Spec.pair mSent mNilP) (tmListCons natFxEnc)
  let mWithSent := TM2Spec.comp (TM2Spec.pair mFilt mSentL) (tmListAppend natFxEnc)
  let mZero0 := TM2Spec.const eIn natEnc 0
  let mExpScan := TM2Spec.comp (TM2Spec.pair mZero0 mWithSent)
    (tmListScanMap natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep)
  let mRaw := TM2Spec.comp mExpScan (tmListFlatten fxComplexEnc)
  let mSlice := TM2Spec.comp (TM2Spec.pair mZero0 (TM2Spec.pair mQ mRaw)) (tmListSlice fxComplexEnc)
  tmSpecCongr mSlice (fun p => by
    unfold stage2BuildUForAlpha filterUForAlpha; simp [List.drop_zero])

set_option maxHeartbeats 400000 in
theorem tmStage2BuildUForAlpha_bounds :
    ∃ C : ℕ, ∀ (W1 Q α : ℕ) (uPairs : NodePairs) (W : ℕ),
      1 ≤ W1 → 1 ≤ Q → α < W1 →
      (natEnc Q).length + (natEnc (Q + 1)).length + (natEnc W1).length + 20 ≤ W →
      (uPairs.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ uPairs, p.1 < Q * W1 ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      let res := stage2BuildUForAlpha Q α uPairs
      tmStage2BuildUForAlpha.timeOf ((Q, α), uPairs) ≤ C * ((uPairs.length + 1) * W ^ 2 + Q * W) ∧
      tmStage2BuildUForAlpha.spaceOf ((Q, α), uPairs) ≤ C * ((uPairs.length + Q + 1) * W) ∧
      res.length = Q ∧ (∀ z ∈ res, (fxComplexEnc z).length ≤ W) := by
  obtain ⟨Cf, hCf⟩ := tmFilterUForAlphaStep_bounds
  obtain ⟨Ce, hCe⟩ := tmExpandUForAlphaStep_bounds
  obtain ⟨CflP, hCflP⟩ := hasTSO_tmListFlatten natFxEnc
  obtain ⟨CflF, hCflF⟩ := hasTSO_tmListFlatten fxComplexEnc
  obtain ⟨CcP, hCcP⟩ := hasTSO_tmListCons natFxEnc
  obtain ⟨CappP, hCappP⟩ := hasTSO_tmListAppend natFxEnc
  set C0 := Cf + Ce + CflP + CflF + CcP + CappP + 20
  refine ⟨10 ^ 8 * C0, fun W1 Q α uPairs W hW1 hQ hα hW hpw hmem => ?_⟩
  have hW_pos : 20 ≤ W := by omega
  have hW1_pos : 1 ≤ W := by omega
  have hQL : (natEnc Q).length ≤ W := by omega
  have hQ1L : (natEnc (Q + 1)).length ≤ W := by omega
  have hAlL : (natEnc α).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (le_of_lt hα)) (by rw [← natEnc_length]; omega)
  have hQAl : (nat2Enc (Q, α)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  set K := uPairs.length
  set KW := K * W
  set KW2 := K * W ^ 2
  have huL : (nodePairsEnc uPairs).length ≤ K * (8 * W + 2) := by
    have h0 := listBitEnc_bound_le natFxEnc (xs := uPairs) (W := 4 * W) fun p hp => by
      have hm := hmem p hp; rw [pairBitEnc_length]; omega
    have : 2 * (4 * W) + 2 = 8 * W + 2 := by ring
    rwa [this] at h0
  have hInL : (pairBitEnc nat2Enc nodePairsEnc ((Q, α), uPairs)).length ≤ 10 * (K + 1) * W := by
    rw [pairBitEnc_length]; dsimp only
    have h1 : K * (8 * W + 2) ≤ 9 * KW := by
      have : 8 * W + 2 ≤ 9 * W := by omega
      calc K * (8 * W + 2) ≤ K * (9 * W) := Nat.mul_le_mul_left _ this
        _ = 9 * KW := by dsimp only [KW]; ring
    have h2 : 10 * (K + 1) * W = 10 * KW + 10 * W := by dsimp only [KW]; ring
    omega
  -- Filter scan + flatten bounds:
  set filt := filterUForAlpha Q α uPairs
  have hFiltScan := tmListScanMap_const_bounds
    (g := fun ctx p => filterUForAlphaStep ctx p) tmFilterUForAlphaStep (Q, α) uPairs
    (4 * W) (4 * W) (Cf * W ^ 2) (Cf * W) (8 * W) (by omega)
    (fun p hp => by
      have hm := hmem p hp
      have hs := hCf Q α p W hW_pos hQL hAlL hm.2.1 hm.2.2
      exact ⟨by rw [pairBitEnc_length]; omega, hs.1, hs.2.1, hs.2.2⟩)
  dsimp only at hFiltScan
  set filtRows := listScanMap (fun q : (ℕ × ℕ) × (ℕ × FxComplex) => (q.1, filterUForAlphaStep q.1 q.2)) (Q, α) uPairs
  have hFiltRowsL : (listBitEnc (listBitEnc natFxEnc) filtRows).length ≤ 18 * KW := by
    have h0 := hFiltScan.2.2.2
    have h1 : K * (2 * (8 * W) + 2) ≤ 18 * KW := by
      have : 2 * (8 * W) + 2 ≤ 18 * W := by omega
      calc K * (2 * (8 * W) + 2) ≤ K * (18 * W) := Nat.mul_le_mul_left _ this
        _ = 18 * KW := by dsimp only [KW]; ring
    exact le_trans h0 h1
  have hFiltLen : filt.length ≤ K ∧ (filt.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ filt, p.1 < Q ∧ (natEnc p.1).length ≤ W ∧ (natEnc (p.1 + 1)).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) := by
    have hfeq : filt = uPairs.flatMap (filterUForAlphaStep (Q, α)) := by
      dsimp only [filt, filterUForAlpha]
      rw [listScanMap_constState_eq (g := fun ctx p => filterUForAlphaStep ctx p)]
      rfl
    rw [hfeq]
    have hgen : ∀ (ps : NodePairs), (ps.map Prod.fst).Pairwise (· < ·) →
        (∀ p ∈ ps, p.1 < Q * W1 ∧ (natEnc p.1).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
        let fs := ps.flatMap (filterUForAlphaStep (Q, α))
        fs.length ≤ ps.length ∧ (fs.map Prod.fst).Pairwise (· < ·) ∧
        (∀ p ∈ fs, p.1 < Q ∧ (natEnc p.1).length ≤ W ∧ (natEnc (p.1 + 1)).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) := by
      intro ps; induction ps with
      | nil => intro _ _; simp
      | cons p rest ih =>
        intro hp hm
        rw [List.map_cons, List.pairwise_cons] at hp
        have hr := ih hp.2 (fun q hq => hm q (List.mem_cons_of_mem p hq))
        have hpm := hm p List.mem_cons_self
        simp only [List.flatMap_cons, filterUForAlphaStep]
        by_cases hdiv : p.1 / Q = α
        · simp only [hdiv, decide_true, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
          have hmodQ : p.1 % Q < Q := Nat.mod_lt p.1 hQ
          have hmodL : (natEnc (p.1 % Q)).length ≤ W := by
            rw [natEnc_length]; exact le_trans (Nat.size_le_size (le_of_lt hmodQ)) (by rwa [← natEnc_length])
          have hmod1L : (natEnc (p.1 % Q + 1)).length ≤ W := by
            rw [natEnc_length]; exact le_trans (Nat.size_le_size hmodQ) (by rwa [← natEnc_length])
          refine ⟨by omega, ?_, ?_⟩
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun j hj => ?_, hr.2.1⟩
            rcases List.mem_map.mp hj with ⟨q, hq, rfl⟩
            rcases List.mem_flatMap.mp hq with ⟨r, hrm, hqr⟩
            unfold filterUForAlphaStep at hqr; dsimp only at hqr
            split_ifs at hqr with hrd
            · rcases List.mem_singleton.mp hqr with rfl
              have hrdiv : r.1 / Q = α := of_decide_eq_true hrd
              have hlt : p.1 < r.1 := hp.1 r.1 (List.mem_map.mpr ⟨r, hrm, rfl⟩)
              have h1 := Nat.div_add_mod p.1 Q
              have h2 := Nat.div_add_mod r.1 Q
              rw [hdiv] at h1; rw [hrdiv] at h2; omega
            · simp at hqr
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
            · exact ⟨hmodQ, hmodL, hmod1L, hpm.2.2⟩
            · exact hr.2.2 q hqr
        · simp only [hdiv, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_cons]
          exact ⟨by omega, hr.2.1, hr.2.2⟩
    exact hgen uPairs hpw hmem
  have hFiltEncL : (nodePairsEnc filt).length ≤ 10 * KW := by
    have h0 := listBitEnc_bound_le natFxEnc (xs := filt) (W := 4 * W) fun p hp => by
      have hm := hFiltLen.2.2 p hp; rw [pairBitEnc_length]; omega
    have h1 : filt.length * (2 * (4 * W) + 2) ≤ K * (10 * W) :=
      Nat.mul_le_mul hFiltLen.1 (by omega)
    have h2 : K * (10 * W) = 10 * KW := by dsimp only [KW]; ring
    exact le_trans h0 (by omega)
  -- Expand scan invariant on `filt ++ [(Q, (0, 0))]`:
  have hExpScan : ∀ (prev : ℕ) (fs : NodePairs),
      prev ≤ Q → (natEnc prev).length ≤ W →
      (fs.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ fs, prev ≤ p.1 ∧ p.1 < Q ∧ (natEnc p.1).length ≤ W ∧ (natEnc (p.1 + 1)).length ≤ W ∧ (fxComplexEnc p.2).length ≤ W) →
      let ys := fs ++ [(Q, (0, 0))]
      let out := listScanMap expandUForAlphaStep prev ys
      listScanTime expandUForAlphaStep
        (fun q => 2 * tmExpandUForAlphaStep.timeOf q + 6 * (natEnc q.1).length + 8 * (natFxEnc q.2).length +
          18 * (natEnc (expandUForAlphaStep q).1).length +
          6 * (listBitEnc fxComplexEnc (expandUForAlphaStep q).2).length + 52)
        prev ys ≤
        (2 * Ce + 300) * ((Q - prev + fs.length + 1) * W) ∧
      listScanSpace expandUForAlphaStep
        (fun q => tmExpandUForAlphaStep.spaceOf q + 4 * (natEnc q.1).length + 2 * (natFxEnc q.2).length +
          4 * (natEnc (expandUForAlphaStep q).1).length +
          2 * (listBitEnc fxComplexEnc (expandUForAlphaStep q).2).length + 12)
        prev ys ≤
        (Ce + 150) * ((Q - prev + 1) * W) ∧
      out.flatten.length = Q - prev + 1 ∧
      (listBitEnc (listBitEnc fxComplexEnc) out).length ≤ 30 * ((Q - prev + fs.length + 1) * W) ∧
      (∀ z ∈ out.flatten, (fxComplexEnc z).length ≤ W) := by
    intro prev fs; induction fs generalizing prev with
    | nil =>
      intro hprev hPrL _ _
      have hZ5 : (fxComplexEnc (0, 0)).length ≤ W := by rw [fxComplexEnc_zero_len]; omega
      have hst := hCe prev (Q, (0, 0)) W hW_pos hPrL hQL hQ1L hZ5
      have hQFL : (natFxEnc (Q, (0, 0))).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; rw [fxComplexEnc_zero_len]; omega
      simp only [List.nil_append, listScanTime, listScanSpace, listScanMap, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_nil, add_zero, listBitEnc_cons]
      have hstep_len : ((expandUForAlphaStep (prev, (Q, (0, 0)))).2).length = Q - prev + 1 := by
        simp [expandUForAlphaStep]
      have hstep_enc : (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, (Q, (0, 0)))).2).length ≤ 14 * ((Q - prev + 1) * W) := by
        have h0 := hst.2.2
        have h1 : Q - prev ≤ (Q - prev) * W := Nat.le_mul_of_pos_right _ hW1_pos
        have h2 : (Q - prev + 1) * W = (Q - prev) * W + W := by ring
        omega
      refine ⟨?_, ?_, hstep_len, ?_, ?_⟩
      · have h1 : (2 * Ce + 300) * ((Q - prev + 1) * W) = 2 * (Ce * ((Q - prev + 1) * W)) + 300 * ((Q - prev + 1) * W) := by ring
        have h2 : W ≤ (Q - prev + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h3 : (Q - prev + 1) * W = (Q - prev) * W + W := by ring
        have h4 : Q - prev ≤ (Q - prev) * W := Nat.le_mul_of_pos_right _ hW1_pos
        dsimp only [expandUForAlphaStep] at hst ⊢; omega
      · have h1 : (Ce + 150) * ((Q - prev + 1) * W) = Ce * ((Q - prev + 1) * W) + 150 * ((Q - prev + 1) * W) := by ring
        have h2 : W ≤ (Q - prev + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have h3 : (Q - prev + 1) * W = (Q - prev) * W + W := by ring
        have h4 : Q - prev ≤ (Q - prev) * W := Nat.le_mul_of_pos_right _ hW1_pos
        dsimp only [expandUForAlphaStep] at hst ⊢; exact max_le (by omega) (Nat.zero_le _)
      · simp only [listBitEnc, List.length_nil]
        have : 2 ≤ (Q - prev + 1) * W := by
          have := Nat.le_mul_of_pos_left W (by omega : 0 < Q - prev + 1); omega
        omega
      · intro z hz; unfold expandUForAlphaStep at hz; dsimp only at hz
        rcases List.mem_append.mp hz with h1 | h2
        · rw [List.eq_of_mem_replicate h1]; exact hZ5
        · rcases List.mem_singleton.mp h2 with rfl; exact hZ5
    | cons p rest ih =>
      intro hprev hPrL hpw_f hm_f
      rw [List.map_cons, List.pairwise_cons] at hpw_f
      have hpm := hm_f p List.mem_cons_self
      have hrec := ih (p.1 + 1) (by omega) hpm.2.2.2.1 hpw_f.2 (fun q hq => by
        have hqm := hm_f q (List.mem_cons_of_mem p hq)
        have hlt := hpw_f.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        exact ⟨by omega, hqm.2⟩)
      have hst := hCe prev p W hW_pos hPrL hpm.2.2.1 hpm.2.2.2.1 hpm.2.2.2.2
      have hPL' : (natFxEnc p).length ≤ 4 * W := by rw [pairBitEnc_length]; omega
      simp only [List.cons_append, listScanTime, listScanSpace, listScanMap, List.flatten_cons,
        List.length_append, List.length_cons, listBitEnc_cons]
      have hgap_sum : (p.1 - prev + 1) + (Q - (p.1 + 1) + rest.length + 1) ≤
          Q - prev + (rest.length + 1) + 1 := by
        have h1 := hpm.1; have h2 := hpm.2.1; omega
      have hstep_len : (expandUForAlphaStep (prev, p)).2.length = p.1 - prev + 1 := by simp [expandUForAlphaStep]
      have hWle1 : W ≤ (p.1 - prev + 1) * W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h12g : p.1 - prev ≤ (p.1 - prev) * W := Nat.le_mul_of_pos_right _ hW1_pos
      have hprod1 : (p.1 - prev + 1) * W = (p.1 - prev) * W + W := by ring
      have hfst : (expandUForAlphaStep (prev, p)).1 = p.1 + 1 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h1 : 2 * tmExpandUForAlphaStep.timeOf (prev, p) + 6 * (natEnc prev).length + 8 * (natFxEnc p).length +
            18 * (natEnc (expandUForAlphaStep (prev, p)).1).length +
            6 * (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length + 52 ≤
            (2 * Ce + 300) * ((p.1 - prev + 1) * W) := by
          have hm1 : (2 * Ce + 300) * ((p.1 - prev + 1) * W) =
              2 * (Ce * ((p.1 - prev + 1) * W)) + 300 * ((p.1 - prev + 1) * W) := by ring
          dsimp only [expandUForAlphaStep] at hst ⊢; omega
        have hsum : (2 * Ce + 300) * ((p.1 - prev + 1) * W) +
            (2 * Ce + 300) * ((Q - (p.1 + 1) + rest.length + 1) * W) ≤
            (2 * Ce + 300) * ((Q - prev + (rest.length + 1) + 1) * W) := by
          rw [← Nat.mul_add, ← Nat.add_mul]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hgap_sum)
        exact le_trans (Nat.add_le_add h1 hrec.1) hsum
      · have h1 : tmExpandUForAlphaStep.spaceOf (prev, p) + 4 * (natEnc prev).length + 2 * (natFxEnc p).length +
            4 * (natEnc (expandUForAlphaStep (prev, p)).1).length +
            2 * (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length + 12 ≤
            (Ce + 150) * ((p.1 - prev + 1) * W) := by
          have hm1 : (Ce + 150) * ((p.1 - prev + 1) * W) =
              Ce * ((p.1 - prev + 1) * W) + 150 * ((p.1 - prev + 1) * W) := by ring
          dsimp only [expandUForAlphaStep] at hst ⊢; omega
        exact max_le (le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))))
          (le_trans hrec.2.1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))))
      · change (expandUForAlphaStep (prev, p)).2.length +
          (listScanMap expandUForAlphaStep (expandUForAlphaStep (prev, p)).1 (rest ++ [(Q, (0, 0))])).flatten.length = _
        rw [hstep_len, hfst, hrec.2.2.1]; omega
      · have hstep_enc : 2 * (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length + 2 ≤
            30 * ((p.1 - prev + 1) * W) := by omega
        have hsum : 30 * ((p.1 - prev + 1) * W) + 30 * ((Q - (p.1 + 1) + rest.length + 1) * W) ≤
            30 * ((Q - prev + (rest.length + 1) + 1) * W) := by
          rw [← Nat.mul_add, ← Nat.add_mul]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right W hgap_sum)
        have hrec3 := hrec.2.2.2.1
        change 2 * (listBitEnc fxComplexEnc (expandUForAlphaStep (prev, p)).2).length + 2 +
            (listBitEnc (listBitEnc fxComplexEnc) (listScanMap expandUForAlphaStep (expandUForAlphaStep (prev, p)).1 (rest ++ [(Q, (0, 0))]))).length ≤ _
        rw [hfst]; omega
      · intro z hz; rcases List.mem_append.mp hz with h1 | h2
        · unfold expandUForAlphaStep at h1; dsimp only at h1
          rcases List.mem_append.mp h1 with h1a | h1b
          · rw [List.eq_of_mem_replicate h1a, fxComplexEnc_zero_len]; omega
          · rcases List.mem_singleton.mp h1b with rfl; exact hpm.2.2.2.2
        · exact hrec.2.2.2.2 z h2
  have hExp := hExpScan 0 filt (Nat.zero_le Q) (by simp [natEnc_length]) hFiltLen.2.1
    (fun p hp => ⟨Nat.zero_le _, hFiltLen.2.2 p hp⟩)
  dsimp only at hExp
  simp only [Nat.sub_zero] at hExp
  -- Assemble all machine bounds!
  set Ttot := (K + 1) * W ^ 2 + Q * W
  set Stot := (K + Q + 1) * W
  have h1_S : 1 ≤ Stot := Nat.mul_pos (Nat.succ_pos _) hW1_pos
  have hW_S : W ≤ Stot := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
  have hKW_S : KW ≤ Stot := by dsimp only [KW, Stot]; exact Nat.mul_le_mul_right W (by omega)
  have hK1W_S : (K + 1) * W ≤ Stot := Nat.mul_le_mul_right W (by omega)
  have hW_T : W ≤ Ttot := by
    have : W ≤ (K + 1) * W ^ 2 := by nlinarith only [hW1_pos]
    omega
  have hKW_T : (K + 1) * W ≤ Ttot := by
    have : (K + 1) * W ≤ (K + 1) * W ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hW1_pos])
    omega
  have hS_T : Stot ≤ Ttot := by
    have : (K + 1) * W ≤ (K + 1) * W ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hW1_pos])
    have : Stot = (K + 1) * W + Q * W := by dsimp only [Stot]; ring
    omega
  have hFiltRowsS : (listBitEnc (listBitEnc natFxEnc) filtRows).length ≤ 18 * Stot := by omega
  have hFiltS : (nodePairsEnc filt).length ≤ 10 * Stot := by omega
  have hInS : (pairBitEnc nat2Enc nodePairsEnc ((Q, α), uPairs)).length ≤ 10 * Stot := by
    have : 10 * (K + 1) * W = 10 * ((K + 1) * W) := by ring
    omega
  let eIn := pairBitEnc nat2Enc nodePairsEnc
  let a : (ℕ × ℕ) × NodePairs := ((Q, α), uPairs)
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc nodePairsEnc) (TM2Spec.fst natEnc natEnc)
  let mFiltScan := tmListScanMap nat2Enc natFxEnc (listBitEnc natFxEnc)
    (fun q => (q.1, filterUForAlphaStep q.1 q.2)) tmFilterUForAlphaStep
  let mFilt := TM2Spec.comp mFiltScan (tmListFlatten natFxEnc)
  let mZeroFx := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mSent := TM2Spec.pair mQ mZeroFx
  let mNilP := TM2Spec.const eIn nodePairsEnc []
  let mSentL := TM2Spec.comp (TM2Spec.pair mSent mNilP) (tmListCons natFxEnc)
  let mWithSent := TM2Spec.comp (TM2Spec.pair mFilt mSentL) (tmListAppend natFxEnc)
  let mZero0 := TM2Spec.const eIn natEnc 0
  let mExpScan := TM2Spec.comp (TM2Spec.pair mZero0 mWithSent)
    (tmListScanMap natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep)
  let mRaw := TM2Spec.comp mExpScan (tmListFlatten fxComplexEnc)
  let mSlice := TM2Spec.comp (TM2Spec.pair mZero0 (TM2Spec.pair mQ mRaw)) (tmListSlice fxComplexEnc)
  -- Individual bounds:
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts (TM2Spec.fst nat2Enc nodePairsEnc) (TM2Spec.fst natEnc natEnc) a
    (le_trans (fst_timeOf_le nat2Enc nodePairsEnc a) (by dsimp only [a]; omega) : _ ≤ 45 * Stot)
    (le_trans (fst_spaceOf_le nat2Enc nodePairsEnc a) (by dsimp only [a]; omega) : _ ≤ 25 * Stot)
    (le_trans (fst_timeOf_le natEnc natEnc (Q, α)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc natEnc (Q, α)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W)
    hInS hQAl hQL
  have hFS_t : mFiltScan.timeOf a ≤ (2 * C0 + 600) * Ttot := by
    have h0 := hFiltScan.1
    have h1 : K * (2 * (Cf * W ^ 2) + 24 * (4 * W) + 10 * (4 * W) + 8 * (8 * W) + 60) +
        10 * (4 * W) + 4 * (K * (8 * W + 2)) + 4 * (18 * KW) + 40 ≤ (2 * Cf + 600) * ((K + 1) * W ^ 2) := by
      have ha : 24 * (4 * W) + 10 * (4 * W) + 8 * (8 * W) + 60 ≤ 230 * W := by omega
      have hb : 230 * W ≤ 230 * W ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hW1_pos])
      have hc : 2 * (Cf * W ^ 2) + 230 * W ^ 2 = (2 * Cf + 230) * W ^ 2 := by ring
      have hd : K * (2 * (Cf * W ^ 2) + 24 * (4 * W) + 10 * (4 * W) + 8 * (8 * W) + 60) ≤
          K * ((2 * Cf + 230) * W ^ 2) := Nat.mul_le_mul_left K (by omega)
      have he : 10 * (4 * W) + 4 * (K * (8 * W + 2)) + 4 * (18 * KW) + 40 ≤ 370 * ((K + 1) * W ^ 2) := by
        have h1' : 8 * W + 2 ≤ 9 * W := by omega
        have h2' : 4 * (K * (8 * W + 2)) ≤ 36 * KW := by
          calc 4 * (K * (8 * W + 2)) ≤ 4 * (K * (9 * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1')
            _ = 36 * KW := by dsimp only [KW]; ring
        have h3' : KW ≤ KW2 := by
          dsimp only [KW, KW2]; exact Nat.mul_le_mul_left K (by nlinarith only [hW1_pos])
        have h4' : 10 * (4 * W) + 40 ≤ 80 * W ^ 2 := by nlinarith only [hW1_pos]
        have h5' : 370 * ((K + 1) * W ^ 2) = 370 * KW2 + 370 * W ^ 2 := by dsimp only [KW2]; ring
        omega
      have hf : K * ((2 * Cf + 230) * W ^ 2) + 370 * ((K + 1) * W ^ 2) ≤ (2 * Cf + 600) * ((K + 1) * W ^ 2) := by
        have hf1 : (2 * Cf + 600) * ((K + 1) * W ^ 2) = K * ((2 * Cf + 230) * W ^ 2) + 370 * KW2 + (2 * Cf + 600) * W ^ 2 := by
          dsimp only [KW2]; ring
        have hf2 : 370 * ((K + 1) * W ^ 2) = 370 * KW2 + 370 * W ^ 2 := by dsimp only [KW2]; ring
        have hf3 : 370 * W ^ 2 ≤ (2 * Cf + 600) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    have h2 : (2 * Cf + 600) * ((K + 1) * W ^ 2) ≤ (2 * C0 + 600) * Ttot :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (listBitEnc natFxEnc uPairs).length ≤ K * (8 * W + 2) := huL
    have h4 : (listBitEnc (listBitEnc natFxEnc) filtRows).length ≤ 18 * KW := hFiltRowsL
    change mFiltScan.timeOf ((Q, α), uPairs) ≤ _
    dsimp only [K] at h1 h3 ⊢
    exact le_trans h0 (le_trans (by omega) (le_trans h1 h2))
  have hFS_s : mFiltScan.spaceOf a ≤ (C0 + 300) * Stot := by
    have h0 := hFiltScan.2.1
    have h1 : Cf * W + 14 * (4 * W) + 4 * (4 * W) + 4 * (8 * W) +
        3 * (K * (8 * W + 2)) + 2 * (18 * KW) + 30 ≤
        (Cf + 300) * ((K + 1) * W) := by
      have ha : 3 * (K * (8 * W + 2)) ≤ 27 * KW := by
        calc _ ≤ 3 * (K * (9 * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = 27 * KW := by dsimp only [KW]; ring
      have hc : Cf * W ≤ Cf * ((K + 1) * W) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left W (Nat.succ_pos K))
      have hd : (Cf + 300) * ((K + 1) * W) = Cf * ((K + 1) * W) + 300 * KW + 300 * W := by dsimp only [KW]; ring
      omega
    have h2 : (Cf + 300) * ((K + 1) * W) ≤ (C0 + 300) * Stot := Nat.mul_le_mul (by omega) hK1W_S
    have h3 : (listBitEnc natFxEnc uPairs).length ≤ K * (8 * W + 2) := huL
    have h4 : (listBitEnc (listBitEnc natFxEnc) filtRows).length ≤ 18 * KW := hFiltRowsL
    change mFiltScan.spaceOf ((Q, α), uPairs) ≤ _
    dsimp only [K] at h1 h3 ⊢
    exact le_trans h0 (le_trans (by omega) (le_trans h1 h2))
  have hFlP0 := hCflP filtRows trivial
  have hFlP_ts : (tmListFlatten natFxEnc).timeOf filtRows ≤ 19 * C0 * Stot ∧
      (tmListFlatten natFxEnc).spaceOf filtRows ≤ 19 * C0 * Stot := by
    have h1 : (listBitEnc (listBitEnc natFxEnc) filtRows).length + 1 ≤ 19 * Stot := by omega
    have h2 : CflP * 19 ≤ 19 * C0 := by omega
    exact ⟨le_trans hFlP0.1 (by calc _ ≤ CflP * (19 * Stot) := Nat.mul_le_mul_left _ h1
        _ = (CflP * 19) * Stot := by ring
        _ ≤ (19 * C0) * Stot := Nat.mul_le_mul_right _ h2),
      le_trans hFlP0.2.1 (by calc _ ≤ CflP * (19 * Stot) := Nat.mul_le_mul_left _ h1
        _ = (CflP * 19) * Stot := by ring
        _ ≤ (19 * C0) * Stot := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hFilt_t, hFilt_s⟩ := tm_comp_ts mFiltScan (tmListFlatten natFxEnc) a hFS_t hFS_s hFlP_ts.1 hFlP_ts.2 hInS hFiltRowsS hFiltS
  -- Sentinel + append:
  have hZfx_t : mZeroFx.timeOf a ≤ 25 * Stot := by dsimp only [mZeroFx, eIn, a]; rw [tm2Spec_const_timeOf]; omega
  have hZfx_s : mZeroFx.spaceOf a ≤ 15 * Stot := by dsimp only [mZeroFx, eIn, a]; rw [tm2Spec_const_spaceOf, fxComplexEnc_zero_len]; omega
  have ⟨hSent_t, hSent_s, hSent_o⟩ := tm_pair_ts mQ mZeroFx a hQ_t hQ_s hZfx_t hZfx_s hInS hQL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have hNilP_t : mNilP.timeOf a ≤ 25 * Stot := by dsimp only [mNilP, eIn, a]; rw [tm2Spec_const_timeOf]; omega
  have hNilP_s : mNilP.spaceOf a ≤ 15 * Stot := by
    dsimp only [mNilP, eIn, a]; rw [tm2Spec_const_spaceOf]
    have hnil : (nodePairsEnc []).length = 0 := rfl
    rw [hnil]; omega
  have ⟨hSN_t, hSN_s, hSN_o⟩ := tm_pair_ts mSent mNilP a hSent_t hSent_s hNilP_t hNilP_s hInS hSent_o (by decide : (nodePairsEnc []).length ≤ 1)
  have hSentL_len : (nodePairsEnc [(Q, (0, 0))]).length ≤ 6 * W + 20 := by
    change (listBitEnc natFxEnc [(Q, (0, 0))]).length ≤ 6 * W + 20
    rw [listBitEnc_cons]
    have hnil : (listBitEnc natFxEnc []).length = 0 := rfl
    rw [hnil, pairBitEnc_length]; dsimp only; rw [fxComplexEnc_zero_len]; omega
  have hCcP0 := hCcP ((Q, (0, 0)), []) trivial
  have hCcP_ts : (tmListCons natFxEnc).timeOf ((Q, (0, 0)), []) ≤ 10 * C0 * W ∧
      (tmListCons natFxEnc).spaceOf ((Q, (0, 0)), []) ≤ 10 * C0 * W := by
    have h1 : (pairBitEnc natFxEnc nodePairsEnc ((Q, (0, 0)), [])).length + 1 ≤ 10 * W := by
      rw [pairBitEnc_length]; dsimp only; rw [pairBitEnc_length]; dsimp only; rw [fxComplexEnc_zero_len]
      have hnil : (nodePairsEnc []).length = 0 := rfl
      rw [hnil]; omega
    have h2 : CcP * 10 ≤ 10 * C0 := by omega
    exact ⟨le_trans hCcP0.1 (by calc _ ≤ CcP * (10 * W) := Nat.mul_le_mul_left _ h1
        _ = (CcP * 10) * W := by ring
        _ ≤ (10 * C0) * W := Nat.mul_le_mul_right _ h2),
      le_trans hCcP0.2.1 (by calc _ ≤ CcP * (10 * W) := Nat.mul_le_mul_left _ h1
        _ = (CcP * 10) * W := by ring
        _ ≤ (10 * C0) * W := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hSentL_t, hSentL_s⟩ := tm_comp_ts (TM2Spec.pair mSent mNilP) (tmListCons natFxEnc) a hSN_t hSN_s hCcP_ts.1 hCcP_ts.2 hInS hSN_o hSentL_len
  have ⟨hFS_p_t, hFS_p_s, hFS_p_o⟩ := tm_pair_ts mFilt mSentL a hFilt_t hFilt_s hSentL_t hSentL_s hInS hFiltS hSentL_len
  have hWS_len : (nodePairsEnc (filt ++ [(Q, (0, 0))])).length ≤ 18 * Stot := by
    change (listBitEnc natFxEnc (filt ++ [(Q, (0, 0))])).length ≤ 18 * Stot
    rw [listBitEnc_append, List.length_append]
    change (listBitEnc natFxEnc filt).length ≤ 10 * Stot at hFiltS
    change (listBitEnc natFxEnc [(Q, (0, 0))]).length ≤ 6 * W + 20 at hSentL_len
    omega
  have hAppP0 := hCappP (filt, [(Q, (0, 0))]) trivial
  have hAppP_ts : (tmListAppend natFxEnc).timeOf (filt, [(Q, (0, 0))]) ≤ 40 * C0 * Stot ∧
      (tmListAppend natFxEnc).spaceOf (filt, [(Q, (0, 0))]) ≤ 40 * C0 * Stot := by
    have h1 : (pairBitEnc nodePairsEnc nodePairsEnc (filt, [(Q, (0, 0))])).length + 1 ≤ 40 * Stot := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : CappP * 40 ≤ 40 * C0 := by omega
    exact ⟨le_trans hAppP0.1 (by calc _ ≤ CappP * (40 * Stot) := Nat.mul_le_mul_left _ h1
        _ = (CappP * 40) * Stot := by ring
        _ ≤ (40 * C0) * Stot := Nat.mul_le_mul_right _ h2),
      le_trans hAppP0.2.1 (by calc _ ≤ CappP * (40 * Stot) := Nat.mul_le_mul_left _ h1
        _ = (CappP * 40) * Stot := by ring
        _ ≤ (40 * C0) * Stot := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hWS_t, hWS_s⟩ := tm_comp_ts (TM2Spec.pair mFilt mSentL) (tmListAppend natFxEnc) a hFS_p_t hFS_p_s hAppP_ts.1 hAppP_ts.2 hInS hFS_p_o hWS_len
  -- Expand scan + flatten + slice:
  have hZ0_t : mZero0.timeOf a ≤ 25 * Stot := by dsimp only [mZero0, eIn, a]; rw [tm2Spec_const_timeOf]; omega
  have hZ0_s : mZero0.spaceOf a ≤ 15 * Stot := by dsimp only [mZero0, eIn, a]; rw [tm2Spec_const_spaceOf]; simp [natEnc_length]; omega
  have ⟨h0WS_t, h0WS_s, h0WS_o⟩ := tm_pair_ts mZero0 mWithSent a hZ0_t hZ0_s hWS_t hWS_s hInS (by simp [natEnc_length] : _ ≤ 1) hWS_len
  have hExpOutL : (listBitEnc (listBitEnc fxComplexEnc) (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))]))).length ≤ 30 * Stot :=
    le_trans hExp.2.2.2.1 (Nat.mul_le_mul_left 30 (Nat.mul_le_mul_right W (by omega)))
  have hExpScan_t0 : (tmListScanMap natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep).timeOf
      (0, filt ++ [(Q, (0, 0))]) ≤ (2 * C0 + 800) * Stot := by
    have h0 := tmListScanMap_timeOf_le natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep
      (0, filt ++ [(Q, (0, 0))])
    have h1 : (2 * Ce + 300) * ((Q + filt.length + 1) * W) ≤ (2 * C0 + 300) * Stot :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right W (by omega))
    have h2 : (natEnc 0).length = 0 := by simp [natEnc_length]
    dsimp only at h0; rw [h2] at h0
    have h3 : (2 * C0 + 300) * Stot + 4 * (18 * Stot) + 4 * (30 * Stot) + 50 ≤ (2 * C0 + 800) * Stot := by
      have : 1 ≤ Stot := Nat.mul_pos (by omega) hW1_pos
      have : (2 * C0 + 800) * Stot = (2 * C0 + 300) * Stot + 500 * Stot := by ring
      omega
    exact le_trans h0 (le_trans (by omega) h3)
  have hExpScan_s0 : (tmListScanMap natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep).spaceOf
      (0, filt ++ [(Q, (0, 0))]) ≤ (C0 + 600) * Stot := by
    have h0 := tmListScanMap_spaceOf_le natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep
      (0, filt ++ [(Q, (0, 0))])
    have h1 : (Ce + 150) * ((Q + 1) * W) ≤ (C0 + 150) * Stot :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right W (by omega))
    have h2 : (natEnc 0).length = 0 := by simp [natEnc_length]
    rw [pairBitEnc_length] at h0; dsimp only at h0; rw [h2] at h0
    have h4 : (C0 + 150) * Stot + 4 * (18 * Stot) + 8 * (30 * Stot) + 40 ≤ (C0 + 600) * Stot := by
      have : 1 ≤ Stot := Nat.mul_pos (by omega) hW1_pos
      have : (C0 + 600) * Stot = (C0 + 150) * Stot + 450 * Stot := by ring
      omega
    change (listBitEnc natFxEnc (filt ++ [(Q, (0, 0))])).length ≤ 18 * Stot at hWS_len
    exact le_trans h0 (le_trans (by omega) h4)
  have ⟨hES_t, hES_s⟩ := tm_comp_ts (TM2Spec.pair mZero0 mWithSent)
    (tmListScanMap natEnc natFxEnc (listBitEnc fxComplexEnc) expandUForAlphaStep tmExpandUForAlphaStep)
    a h0WS_t h0WS_s hExpScan_t0 hExpScan_s0 hInS h0WS_o hExpOutL
  set raw := (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))])).flatten
  have hRawL : (listBitEnc fxComplexEnc raw).length ≤ 30 * Stot := by
    have hle : ∀ (ls : List (List FxComplex)), (listBitEnc fxComplexEnc ls.flatten).length ≤ (listBitEnc (listBitEnc fxComplexEnc) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hle _) hExpOutL
  have hFlF0 := hCflF (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))])) trivial
  have hFlF_ts : (tmListFlatten fxComplexEnc).timeOf (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))])) ≤ 31 * C0 * Stot ∧
      (tmListFlatten fxComplexEnc).spaceOf (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))])) ≤ 31 * C0 * Stot := by
    have h1 : (listBitEnc (listBitEnc fxComplexEnc) (listScanMap expandUForAlphaStep 0 (filt ++ [(Q, (0, 0))]))).length + 1 ≤ 31 * Stot := by
      have : 1 ≤ Stot := Nat.mul_pos (by omega) hW1_pos; omega
    have h2 : CflF * 31 ≤ 31 * C0 := by omega
    exact ⟨le_trans hFlF0.1 (by calc _ ≤ CflF * (31 * Stot) := Nat.mul_le_mul_left _ h1
        _ = (CflF * 31) * Stot := by ring
        _ ≤ (31 * C0) * Stot := Nat.mul_le_mul_right _ h2),
      le_trans hFlF0.2.1 (by calc _ ≤ CflF * (31 * Stot) := Nat.mul_le_mul_left _ h1
        _ = (CflF * 31) * Stot := by ring
        _ ≤ (31 * C0) * Stot := Nat.mul_le_mul_right _ h2)⟩
  have ⟨hRaw_t, hRaw_s⟩ := tm_comp_ts mExpScan (tmListFlatten fxComplexEnc) a hES_t hES_s hFlF_ts.1 hFlF_ts.2 hInS hExpOutL hRawL
  have ⟨hQR_t, hQR_s, hQR_o⟩ := tm_pair_ts mQ mRaw a hQ_t hQ_s hRaw_t hRaw_s hInS hQL hRawL
  have ⟨h0QR_t, h0QR_s, h0QR_o⟩ := tm_pair_ts mZero0 (TM2Spec.pair mQ mRaw) a hZ0_t hZ0_s hQR_t hQR_s hInS (by simp [natEnc_length] : _ ≤ 1) hQR_o
  have hResL : (listBitEnc fxComplexEnc (raw.take Q)).length ≤ 15 * Stot := by
    have h0 := listBitEnc_fxComplex_le (xs := raw.take Q) (W := W) (fun z hz => hExp.2.2.2.2 z (List.mem_of_mem_take hz))
    have hlen_t : (raw.take Q).length = Q := by rw [List.length_take, hExp.2.2.1]; omega
    rw [hlen_t] at h0
    have h1 : Q * (2 * W + 2) ≤ 4 * (Q * W) := by
      calc Q * (2 * W + 2) ≤ Q * (4 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (Q * W) := by ring
    have h2 : Q * W ≤ Stot := Nat.mul_le_mul_right W (by omega)
    omega
  have hSl_ts : (tmListSlice fxComplexEnc).timeOf (0, (Q, raw)) ≤ 2000 * Stot ∧
      (tmListSlice fxComplexEnc).spaceOf (0, (Q, raw)) ≤ 400 * Stot := by
    have ht := tmListSlice_timeOf_le fxComplexEnc (0, (Q, raw))
    have hs := tmListSlice_spaceOf_le fxComplexEnc (0, (Q, raw))
    have hQ_S : Q ≤ Stot := le_trans (Nat.le_mul_of_pos_right Q hW1_pos) (Nat.mul_le_mul_right W (by omega))
    have hW_S : W ≤ Stot := Nat.le_mul_of_pos_left W (by omega)
    have h1_S : 1 ≤ Stot := Nat.mul_pos (by omega) hW1_pos
    have h0L : (natEnc 0).length = 0 := by simp [natEnc_length]
    dsimp only at ht hs; rw [h0L] at ht hs
    exact ⟨by omega, by omega⟩
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mZero0 (TM2Spec.pair mQ mRaw)) (tmListSlice fxComplexEnc) a
    h0QR_t h0QR_s hSl_ts.1 hSl_ts.2 hInS h0QR_o (by rw [List.drop_zero]; exact hResL : _ ≤ 15 * Stot)
  have hC0S_T : C0 * Stot ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hS_T
  have hC0W_S : C0 * W ≤ C0 * Stot := Nat.mul_le_mul_left C0 (Nat.le_mul_of_pos_left _ (by omega))
  have hS_C0S : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left _ (by omega)
  have hT_C0T : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left _ (by omega)
  have h1_S : 1 ≤ Stot := Nat.mul_pos (by omega) hW1_pos
  have hE1 : (2 * C0 + 600) * Ttot = 2 * (C0 * Ttot) + 600 * Ttot := by ring
  have hE2 : (C0 + 300) * Stot = C0 * Stot + 300 * Stot := by ring
  have hE3 : (2 * C0 + 800) * Stot = 2 * (C0 * Stot) + 800 * Stot := by ring
  have hE4 : (C0 + 600) * Stot = C0 * Stot + 600 * Stot := by ring
  have hE5 : 19 * C0 * Stot = 19 * (C0 * Stot) := by ring
  have hE6 : 10 * C0 * W = 10 * (C0 * W) := by ring
  have hE7 : 40 * C0 * Stot = 40 * (C0 * Stot) := by ring
  have hE8 : 31 * C0 * Stot = 31 * (C0 * Stot) := by ring
  unfold tmStage2BuildUForAlpha
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [tmSpecCongr]
    change (TM2Spec.comp (TM2Spec.pair mZero0 (TM2Spec.pair mQ mRaw)) (tmListSlice fxComplexEnc)).timeOf a ≤ _
    have : 10 ^ 8 * C0 * Ttot = 10 ^ 8 * (C0 * Ttot) := by ring
    omega
  · dsimp only [tmSpecCongr]
    change (TM2Spec.comp (TM2Spec.pair mZero0 (TM2Spec.pair mQ mRaw)) (tmListSlice fxComplexEnc)).spaceOf a ≤ _
    have : 10 ^ 8 * C0 * Stot = 10 ^ 8 * (C0 * Stot) := by ring
    omega
  · unfold stage2BuildUForAlpha; rw [List.length_take, hExp.2.2.1]; omega
  · intro z hz; unfold stage2BuildUForAlpha at hz; exact hExp.2.2.2.2 z (List.mem_of_mem_take hz)

attribute [irreducible] tmStage2BuildUForAlpha

/-! ## Section 3: `tmDyadicPackU`, `tmDyadicPackV`, and `tmDyadicBlockMul M` -/

private noncomputable def tmAppendPadStep :
    TM2Spec (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
      (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
      (fun q : List FxComplex × List FxComplex => (q.1, q.2 ++ q.1)) :=
  let mPad := TM2Spec.fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
  let mP := TM2Spec.snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
  TM2Spec.pair mPad (TM2Spec.comp (TM2Spec.pair mP mPad) (tmListAppend fxComplexEnc))

private lemma isLinM_tmAppendPadStep : IsLinM tmAppendPadStep := by
  have h1 := hasTSO_fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
  have h2 := hasTSO_snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
  have hApp := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair h2 h1) (hasTSO_tmListAppend fxComplexEnc)
  have hAll := hasTSOOn_pair h1 hApp
  unfold tmAppendPadStep
  refine hasTSOOn_mono 100 (fun _ _ => trivial) ?_ ?_ ?_ hAll <;>
  · intro p _; simp only [pairBitEnc_length]; omega

attribute [irreducible] tmAppendPadStep

/-- `TM2Spec` for `dyadicPackU` (uses `Q + Q + Q` via `tmNatAdd`, zero multiplication!). -/
noncomputable def tmDyadicPackU :
    TM2Spec (pairBitEnc natEnc (listBitEnc (listBitEnc fxComplexEnc))) (listBitEnc fxComplexEnc)
      (fun p => dyadicPackU p.1 p.2) :=
  let eIn := pairBitEnc natEnc (listBitEnc (listBitEnc fxComplexEnc))
  let mQ := TM2Spec.fst natEnc (listBitEnc (listBitEnc fxComplexEnc))
  let mSl := TM2Spec.snd natEnc (listBitEnc (listBitEnc fxComplexEnc))
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let m3Q := TM2Spec.comp (TM2Spec.pair m2Q mQ) tmNatAdd
  let mZ0 := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mPad := TM2Spec.comp (TM2Spec.pair m3Q mZ0) (tmReplicate fxComplexEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mPad mSl)
    (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep)
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten fxComplexEnc)) (fun p => by
    unfold dyadicPackU
    have h3 : p.1 + p.1 + p.1 = 3 * p.1 := by ring
    dsimp only; rw [h3])

lemma tmDyadicPackU_bounds :
    ∃ C : ℕ, ∀ (Q d : ℕ) (uSlice : List (List FxComplex)) (W : ℕ),
      1 ≤ Q → 1 ≤ d → 20 ≤ W → (natEnc (3 * Q)).length ≤ W →
      uSlice.length = d → (∀ p ∈ uSlice, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      tmDyadicPackU.timeOf (Q, uSlice) ≤ C * (Q * d * W + W) ∧
      tmDyadicPackU.spaceOf (Q, uSlice) ≤ C * (Q * d * W + W) ∧
      (listBitEnc fxComplexEnc (dyadicPackU Q uSlice)).length ≤ 25 * Q * d * W := by
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmNatAdd
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Cst, hCst⟩ := isLinM_tmAppendPadStep
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten fxComplexEnc
  set C0 := Cadd + Crep + Cst + Cfl + 20
  refine ⟨10 ^ 6 * C0, fun Q d uSlice W hQ hd hW h3QL huL hu_ok => ?_⟩
  have hQL : (natEnc Q).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : Q ≤ 3 * Q)) (by rwa [← natEnc_length])
  have h2QL : (natEnc (Q + Q)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : Q + Q ≤ 3 * Q)) (by rwa [← natEnc_length])
  have h3QL' : (natEnc (Q + Q + Q)).length ≤ W := by
    have : Q + Q + Q = 3 * Q := by ring
    rw [this]; exact h3QL
  set QW := Q * W
  set M := Q * d * W
  have hQW_M : QW ≤ M := by
    have : M = QW * d := by dsimp only [M, QW]; ring
    rw [this]; exact Nat.le_mul_of_pos_right _ hd
  have hW_M : W ≤ M := le_trans (Nat.le_mul_of_pos_left W hQ) hQW_M
  have h1_M : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hQ hd) (by omega)
  have huEnc : (listBitEnc (listBitEnc fxComplexEnc) uSlice).length ≤ 9 * M := by
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := uSlice) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hu_ok p hp).2
      rw [(hu_ok p hp).1] at hp1
      have : Q * (2 * W + 2) ≤ 4 * QW := by
        calc Q * (2 * W + 2) ≤ Q * (4 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * QW := by dsimp only [QW]; ring
      exact le_trans hp1 this
    rw [huL] at h0
    have : d * (2 * (4 * QW) + 2) ≤ 9 * M := by
      have h1 : 2 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
      calc d * (2 * (4 * QW) + 2) ≤ d * (9 * QW) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * M := by dsimp only [M, QW]; ring
    exact le_trans h0 this
  have hInL : (pairBitEnc natEnc (listBitEnc (listBitEnc fxComplexEnc)) (Q, uSlice)).length ≤ 14 * M := by
    rw [pairBitEnc_length]; dsimp only; omega
  set pad := List.replicate (3 * Q) ((0, 0) : FxComplex)
  have hPadL : (listBitEnc fxComplexEnc pad).length ≤ 36 * Q := by
    have h0 := listBitEnc_fxComplex_le (xs := pad) (W := 5) (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0; omega
  have hPadQW : (listBitEnc fxComplexEnc pad).length ≤ 2 * QW := by dsimp only [QW]; nlinarith only [hPadL, hW]
  have hScan := tmListScanMap_const_bounds
    (g := fun (p1 p2 : List FxComplex) => p2 ++ p1) tmAppendPadStep pad uSlice
    (2 * QW) (4 * QW) (10 * C0 * QW) (10 * C0 * QW) (6 * QW) hPadQW
    (fun p hp => by
      have hpL : (listBitEnc fxComplexEnc p).length ≤ 4 * QW := by
        have hp1 := listBitEnc_fxComplex_le (hu_ok p hp).2
        rw [(hu_ok p hp).1] at hp1
        calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * QW := by dsimp only [QW]; ring
      have hst := hCst (pad, p) trivial
      have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (pad, p)).length + 1 ≤ 10 * QW := by
        have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
        rw [pairBitEnc_length]; dsimp only; omega
      have hCst_le : Cst * (10 * QW) ≤ 10 * C0 * QW := by
        calc Cst * (10 * QW) = (10 * Cst) * QW := by ring
          _ ≤ (10 * C0) * QW := Nat.mul_le_mul_right _ (by omega)
          _ = 10 * C0 * QW := by ring
      refine ⟨hpL, ?_, ?_, ?_⟩
      · exact le_trans hst.1 (le_trans (Nat.mul_le_mul_left Cst h1) hCst_le)
      · exact le_trans hst.2.1 (le_trans (Nat.mul_le_mul_left Cst h1) hCst_le)
      · rw [listBitEnc_append, List.length_append]; omega)
  dsimp only at hScan
  set rows := listScanMap (fun q : List FxComplex × List FxComplex => (q.1, q.2 ++ q.1)) pad uSlice
  have hRowsL : (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 14 * M := by
    have h0 := hScan.2.2.2; rw [huL] at h0
    have h1 : 2 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
    have h2 : d * (2 * (6 * QW) + 2) ≤ 14 * M := by
      calc d * (2 * (6 * QW) + 2) ≤ d * (14 * QW) := Nat.mul_le_mul_left _ (by omega)
        _ = 14 * M := by dsimp only [M, QW]; ring
    exact le_trans h0 h2
  have hOutL : (listBitEnc fxComplexEnc (dyadicPackU Q uSlice)).length ≤ 25 * M := by
    have hle : ∀ (ls : List (List FxComplex)), (listBitEnc fxComplexEnc ls.flatten).length ≤ (listBitEnc (listBitEnc fxComplexEnc) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hle rows) (by omega)
  -- Sub-machines of `tmDyadicPackU`:
  let eIn := pairBitEnc natEnc (listBitEnc (listBitEnc fxComplexEnc))
  let a : ℕ × List (List FxComplex) := (Q, uSlice)
  let mQ := TM2Spec.fst natEnc (listBitEnc (listBitEnc fxComplexEnc))
  let mSl := TM2Spec.snd natEnc (listBitEnc (listBitEnc fxComplexEnc))
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let m3Q := TM2Spec.comp (TM2Spec.pair m2Q mQ) tmNatAdd
  let mZ0 := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mPad := TM2Spec.comp (TM2Spec.pair m3Q mZ0) (tmReplicate fxComplexEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mPad mSl)
    (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep)
  have hQ_t : mQ.timeOf a ≤ 60 * M := le_trans (fst_timeOf_le _ _ _) (by dsimp only [a]; omega)
  have hQ_s : mQ.spaceOf a ≤ 30 * M := le_trans (fst_spaceOf_le _ _ _) (by dsimp only [a]; omega)
  have hSl_t : mSl.timeOf a ≤ 60 * M := le_trans (snd_timeOf_le _ _ _) (by dsimp only [a]; omega)
  have hSl_s : mSl.spaceOf a ≤ 45 * M := le_trans (snd_spaceOf_le _ _ _) (by dsimp only [a]; omega)
  have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ a hQ_t hQ_s hQ_t hQ_s hInL hQL hQL
  have hAdd1_ts : tmNatAdd.timeOf (Q, Q) ≤ 5 * C0 * W ∧ tmNatAdd.spaceOf (Q, Q) ≤ 5 * C0 * W := by
    have h0 := hCadd (Q, Q) trivial
    have h1 : (nat2Enc (Q, Q)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * (5 * W) ≤ 5 * C0 * W := by
      calc _ = (5 * Cadd) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * C0 * W := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2)⟩
  have ⟨h2Q_t, h2Q_s⟩ := tm_comp_ts (TM2Spec.pair mQ mQ) tmNatAdd a hQQ_t hQQ_s hAdd1_ts.1 hAdd1_ts.2 hInL hQQ_o h2QL
  have ⟨h2QQ_t, h2QQ_s, h2QQ_o⟩ := tm_pair_ts m2Q mQ a h2Q_t h2Q_s hQ_t hQ_s hInL h2QL hQL
  have hAdd2_ts : tmNatAdd.timeOf (Q + Q, Q) ≤ 5 * C0 * W ∧ tmNatAdd.spaceOf (Q + Q, Q) ≤ 5 * C0 * W := by
    have h0 := hCadd (Q + Q, Q) trivial
    have h1 : (nat2Enc (Q + Q, Q)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * (5 * W) ≤ 5 * C0 * W := by
      calc _ = (5 * Cadd) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * C0 * W := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2)⟩
  have ⟨h3Q_t, h3Q_s⟩ := tm_comp_ts (TM2Spec.pair m2Q mQ) tmNatAdd a h2QQ_t h2QQ_s hAdd2_ts.1 hAdd2_ts.2 hInL h2QQ_o h3QL'
  have hZ0_t : mZ0.timeOf a ≤ 30 * M := by dsimp only [mZ0, eIn, a]; rw [tm2Spec_const_timeOf]; omega
  have hZ0_s : mZ0.spaceOf a ≤ 20 * M := by dsimp only [mZ0, eIn, a]; rw [tm2Spec_const_spaceOf, fxComplexEnc_zero_len]; omega
  have ⟨hPZ_t, hPZ_s, hPZ_o⟩ := tm_pair_ts m3Q mZ0 a h3Q_t h3Q_s hZ0_t hZ0_s hInL h3QL' (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have h3Q_eq : Q + Q + Q = 3 * Q := by ring
  have hRep0 := hCrep (3 * Q, (0, 0)) trivial
  have hRep_ts : (tmReplicate fxComplexEnc).timeOf (Q + Q + Q, (0, 0)) ≤ 8 * C0 * M ∧
      (tmReplicate fxComplexEnc).spaceOf (Q + Q + Q, (0, 0)) ≤ 8 * C0 * M := by
    rw [h3Q_eq]
    have h1 : (3 * Q + 1) * ((natEnc (3 * Q)).length + (fxComplexEnc (0, 0)).length + 1) ≤ 8 * QW := by
      rw [fxComplexEnc_zero_len]
      have ha : 3 * Q + 1 ≤ 4 * Q := by omega
      have hb : (natEnc (3 * Q)).length + 5 + 1 ≤ 2 * W := by omega
      calc _ ≤ (4 * Q) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 8 * QW := by dsimp only [QW]; ring
    have h1' : (3 * Q + 1) * ((natEnc (3 * Q)).length + (fxComplexEnc (0, 0)).length + 1) ≤ 8 * M :=
      le_trans h1 (Nat.mul_le_mul_left 8 hQW_M)
    have h2 : Crep * (8 * M) ≤ 8 * C0 * M := by
      calc _ = (8 * Crep) * M := by ring
        _ ≤ (8 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 8 * C0 * M := by ring
    exact ⟨le_trans hRep0.1 (le_trans (Nat.mul_le_mul_left Crep h1') h2),
      le_trans hRep0.2.1 (le_trans (Nat.mul_le_mul_left Crep h1') h2)⟩
  have ⟨hPad_t, hPad_s⟩ := tm_comp_ts (TM2Spec.pair m3Q mZ0) (tmReplicate fxComplexEnc) a hPZ_t hPZ_s hRep_ts.1 hRep_ts.2 hInL hPZ_o (by rw [h3Q_eq]; exact hPadQW : _ ≤ 2 * QW)
  have ⟨hPSl_t, hPSl_s, hPSl_o⟩ := tm_pair_ts mPad mSl a hPad_t hPad_s hSl_t hSl_s hInL (by rw [h3Q_eq]; exact hPadQW : _ ≤ 2 * QW) huEnc
  have hScan_t0 : (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep).timeOf (List.replicate (Q + Q + Q) (0, 0), uSlice) ≤ 300 * C0 * M := by
    rw [h3Q_eq]
    have h0 := hScan.1; rw [huL] at h0
    have h1 : d * (2 * (10 * C0 * QW) + 24 * (2 * QW) + 10 * (4 * QW) + 8 * (6 * QW) + 60) ≤
        (20 * C0 + 200) * M := by
      have ha : 60 ≤ 60 * QW := by dsimp only [QW]; nlinarith only [hQ, hW]
      have hb : 2 * (10 * C0 * QW) + 24 * (2 * QW) + 10 * (4 * QW) + 8 * (6 * QW) + 60 ≤
          (20 * C0 + 200) * QW := by
        have : (20 * C0 + 200) * QW = 20 * (C0 * QW) + 200 * QW := by ring
        have : 10 * C0 * QW = 10 * (C0 * QW) := by ring
        omega
      calc _ ≤ d * ((20 * C0 + 200) * QW) := Nat.mul_le_mul_left d hb
        _ = (20 * C0 + 200) * M := by dsimp only [M, QW]; ring
    have h2 : 20 * M ≤ C0 * M := Nat.mul_le_mul_right M (by omega)
    have h3 : 300 * C0 * M = 20 * (C0 * M) + 280 * (C0 * M) := by ring
    have h4 : (20 * C0 + 200) * M = 20 * (C0 * M) + 200 * M := by ring
    exact le_trans h0 (by omega)
  have hScan_s0 : (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep).spaceOf (List.replicate (Q + Q + Q) (0, 0), uSlice) ≤ 200 * C0 * M := by
    rw [h3Q_eq]
    have h0 := hScan.2.1
    have h2 : 10 * C0 * QW ≤ 10 * (C0 * M) := by
      calc 10 * C0 * QW = 10 * (C0 * QW) := by ring
        _ ≤ 10 * (C0 * M) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 hQW_M)
    have h3 : 20 * M ≤ C0 * M := Nat.mul_le_mul_right M (by omega)
    have h4 : 200 * C0 * M = 200 * (C0 * M) := by ring
    exact le_trans h0 (by omega)
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts (TM2Spec.pair mPad mSl)
    (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep) a hPSl_t hPSl_s hScan_t0 hScan_s0 hInL hPSl_o (by rw [h3Q_eq]; exact hRowsL : _ ≤ 14 * M)
  have hFl0 := hCfl rows trivial
  have hFl_ts : (tmListFlatten fxComplexEnc).timeOf (listScanMap (fun q => (q.1, q.2 ++ q.1)) (List.replicate (Q + Q + Q) (0, 0)) uSlice) ≤ 15 * C0 * M ∧
      (tmListFlatten fxComplexEnc).spaceOf (listScanMap (fun q => (q.1, q.2 ++ q.1)) (List.replicate (Q + Q + Q) (0, 0)) uSlice) ≤ 15 * C0 * M := by
    rw [h3Q_eq]
    have h1 : (listBitEnc (listBitEnc fxComplexEnc) rows).length + 1 ≤ 15 * M := by omega
    have h2 : Cfl * (15 * M) ≤ 15 * C0 * M := by
      calc _ = (15 * Cfl) * M := by ring
        _ ≤ (15 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 15 * C0 * M := by ring
    exact ⟨le_trans hFl0.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2),
      le_trans hFl0.2.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2)⟩
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten fxComplexEnc) a hSc_t hSc_s hFl_ts.1 hFl_ts.2 hInL
    (by dsimp only [a]; rw [h3Q_eq]; exact hRowsL : _ ≤ 14 * M)
    (by dsimp only [a]; rw [h3Q_eq]; unfold dyadicPackU at hOutL; exact hOutL : _ ≤ 25 * M)
  have hM_C0 : M ≤ C0 * M := Nat.le_mul_of_pos_left _ (by omega)
  have hC0W_M : C0 * W ≤ C0 * M := Nat.mul_le_mul_left C0 hW_M
  have hE1 : 5 * C0 * W = 5 * (C0 * W) := by ring
  have hE2 : 8 * C0 * M = 8 * (C0 * M) := by ring
  have hE3 : 300 * C0 * M = 300 * (C0 * M) := by ring
  have hE4 : 200 * C0 * M = 200 * (C0 * M) := by ring
  have hE5 : 15 * C0 * M = 15 * (C0 * M) := by ring
  unfold tmDyadicPackU
  refine ⟨?_, ?_, by convert hOutL using 1; dsimp only [M]; ring⟩
  · dsimp only [tmSpecCongr]
    change (TM2Spec.comp mScan (tmListFlatten fxComplexEnc)).timeOf a ≤ _
    have : 10 ^ 6 * C0 * (M + W) = 10 ^ 6 * (C0 * M) + 10 ^ 6 * (C0 * W) := by ring
    omega
  · dsimp only [tmSpecCongr]
    change (TM2Spec.comp mScan (tmListFlatten fxComplexEnc)).spaceOf a ≤ _
    have : 10 ^ 6 * C0 * (M + W) = 10 ^ 6 * (C0 * M) + 10 ^ 6 * (C0 * W) := by ring
    omega

attribute [irreducible] tmDyadicPackU

private lemma flatten_replicate_replicate {α : Type} (d k : ℕ) (x : α) :
    (List.replicate d (List.replicate k x)).flatten = List.replicate (k * d) x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add]
    congr 1; ring

/-- `TM2Spec` for `dyadicPackV` (zero multiplication: builds `2 * Q * d` zeros by flattening `d` copies of `2 * Q` zeros!). -/
noncomputable def tmDyadicPackV :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc (listBitEnc fxComplexEnc))) (listBitEnc fxComplexEnc)
      (fun p => dyadicPackV p.1.1 p.1.2 p.2) :=
  let eIn := pairBitEnc nat2Enc (listBitEnc (listBitEnc fxComplexEnc))
  let mQd := TM2Spec.fst nat2Enc (listBitEnc (listBitEnc fxComplexEnc))
  let mSl := TM2Spec.snd nat2Enc (listBitEnc (listBitEnc fxComplexEnc))
  let mQ := TM2Spec.comp mQd (TM2Spec.fst natEnc natEnc)
  let mD := TM2Spec.comp mQd (TM2Spec.snd natEnc natEnc)
  let mZ0 := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mPad := TM2Spec.comp (TM2Spec.pair mQ mZ0) (tmReplicate fxComplexEnc)
  let mRev := TM2Spec.comp mSl (tmListRev (listBitEnc fxComplexEnc))
  let mScan := TM2Spec.comp (TM2Spec.pair mPad mRev)
    (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep)
  let mPacked := TM2Spec.comp mScan (tmListFlatten fxComplexEnc)
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let m2Pad := TM2Spec.comp (TM2Spec.pair m2Q mZ0) (tmReplicate fxComplexEnc)
  let mTailRows := TM2Spec.comp (TM2Spec.pair mD m2Pad) (tmReplicate (listBitEnc fxComplexEnc))
  let mTail := TM2Spec.comp mTailRows (tmListFlatten fxComplexEnc)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mPacked mTail) (tmListAppend fxComplexEnc)) (fun p => by
    unfold dyadicPackV; dsimp only
    rw [flatten_replicate_replicate]
    have : (p.1.1 + p.1.1) * p.1.2 = 2 * p.1.1 * p.1.2 := by ring
    rw [this])

lemma tmDyadicPackV_bounds :
    ∃ C : ℕ, ∀ (Q d : ℕ) (vSlice : List (List FxComplex)) (W : ℕ),
      1 ≤ Q → 1 ≤ d → 20 ≤ W → (natEnc (2 * Q * d)).length ≤ W →
      vSlice.length = d → (∀ p ∈ vSlice, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      tmDyadicPackV.timeOf ((Q, d), vSlice) ≤ C * (Q * d * W + W) ∧
      tmDyadicPackV.spaceOf ((Q, d), vSlice) ≤ C * (Q * d * W + W) ∧
      (listBitEnc fxComplexEnc (dyadicPackV Q d vSlice)).length ≤ 25 * Q * d * W := by
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmNatAdd
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨CrepL, hCrepL⟩ := hasTSO_tmReplicate (listBitEnc fxComplexEnc)
  obtain ⟨Cst, hCst⟩ := isLinM_tmAppendPadStep
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten fxComplexEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend fxComplexEnc
  set C0 := Cadd + Crep + CrepL + Cst + Cfl + Capp + 20
  refine ⟨10 ^ 6 * C0, fun Q d vSlice W hQ hd hW h2QDL hvL hv_ok => ?_⟩
  have hQL : (natEnc Q).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by nlinarith only [hQ, hd] : Q ≤ 2 * Q * d)) (by rwa [← natEnc_length])
  have hDL : (natEnc d).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by nlinarith only [hQ, hd] : d ≤ 2 * Q * d)) (by rwa [← natEnc_length])
  have h2QL : (natEnc (Q + Q)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by nlinarith only [hQ, hd] : Q + Q ≤ 2 * Q * d)) (by rwa [← natEnc_length])
  set QW := Q * W
  set M := Q * d * W
  have hQW_M : QW ≤ M := by
    have : M = QW * d := by dsimp only [M, QW]; ring
    rw [this]; exact Nat.le_mul_of_pos_right _ hd
  have hW_M : W ≤ M := le_trans (Nat.le_mul_of_pos_left W hQ) hQW_M
  have h1_M : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hQ hd) (by omega)
  have hvEnc : (listBitEnc (listBitEnc fxComplexEnc) vSlice).length ≤ 9 * M := by
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := vSlice) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hv_ok p hp).2
      rw [(hv_ok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hvL] at h0
    have h1 : 2 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
    calc _ ≤ d * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * M := by dsimp only [M, QW]; ring
  have hRevEnc : (listBitEnc (listBitEnc fxComplexEnc) vSlice.reverse).length =
      (listBitEnc (listBitEnc fxComplexEnc) vSlice).length := by
    have hgen : ∀ (ls : List (List FxComplex)), (listBitEnc (listBitEnc fxComplexEnc) ls.reverse).length =
        (listBitEnc (listBitEnc fxComplexEnc) ls).length := by
      intro ls; induction ls with
      | nil => rfl
      | cons hd tl ih =>
        have hnil : (listBitEnc (listBitEnc fxComplexEnc) []).length = 0 := rfl
        simp only [List.reverse_cons, listBitEnc_append, List.length_append, listBitEnc_cons, hnil, ih]; omega
    exact hgen vSlice
  have hInL : (pairBitEnc nat2Enc (listBitEnc (listBitEnc fxComplexEnc)) ((Q, d), vSlice)).length ≤ 18 * M := by
    rw [pairBitEnc_length]; dsimp only; rw [pairBitEnc_length]; dsimp only; omega
  set pad := List.replicate Q ((0, 0) : FxComplex)
  have hPadL : (listBitEnc fxComplexEnc pad).length ≤ 12 * Q := by
    have h0 := listBitEnc_fxComplex_le (xs := pad) (W := 5) (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0; omega
  have hPadQW : (listBitEnc fxComplexEnc pad).length ≤ QW := by dsimp only [QW]; nlinarith only [hPadL, hW]
  have hScan := tmListScanMap_const_bounds
    (g := fun (p1 p2 : List FxComplex) => p2 ++ p1) tmAppendPadStep pad vSlice.reverse
    QW (4 * QW) (10 * C0 * QW) (10 * C0 * QW) (5 * QW) hPadQW
    (fun p hp => by
      have hp' := List.mem_reverse.mp hp
      have hpL : (listBitEnc fxComplexEnc p).length ≤ 4 * QW := by
        have hp1 := listBitEnc_fxComplex_le (hv_ok p hp').2
        rw [(hv_ok p hp').1] at hp1
        calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * QW := by dsimp only [QW]; ring
      have hst := hCst (pad, p) trivial
      have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (pad, p)).length + 1 ≤ 7 * QW := by
        have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
        rw [pairBitEnc_length]; dsimp only; omega
      have hCst_le : Cst * (7 * QW) ≤ 10 * C0 * QW := by
        calc Cst * (7 * QW) = (7 * Cst) * QW := by ring
          _ ≤ (10 * C0) * QW := Nat.mul_le_mul_right _ (by omega)
          _ = 10 * C0 * QW := by ring
      refine ⟨hpL, le_trans hst.1 (le_trans (Nat.mul_le_mul_left Cst h1) hCst_le),
        le_trans hst.2.1 (le_trans (Nat.mul_le_mul_left Cst h1) hCst_le), by rw [listBitEnc_append, List.length_append]; omega⟩)
  dsimp only at hScan
  set rows := listScanMap (fun q : List FxComplex × List FxComplex => (q.1, q.2 ++ q.1)) pad vSlice.reverse
  have hRowsL : (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 11 * M := by
    have h0 := hScan.2.2.2; rw [List.length_reverse, hvL] at h0
    have h1 : 2 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
    calc _ ≤ d * (11 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 11 * M := by dsimp only [M, QW]; ring
  have hPackL : (listBitEnc fxComplexEnc rows.flatten).length ≤ 11 * M := by
    have hle : ∀ (ls : List (List FxComplex)), (listBitEnc fxComplexEnc ls.flatten).length ≤ (listBitEnc (listBitEnc fxComplexEnc) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hle rows) hRowsL
  set pad2 := List.replicate (Q + Q) ((0, 0) : FxComplex)
  have hPad2L : (listBitEnc fxComplexEnc pad2).length ≤ 2 * QW := by
    have h0 := listBitEnc_fxComplex_le (xs := pad2) (W := 5) (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0; dsimp only [QW]; nlinarith only [h0, hW]
  have hTailRowsL : (listBitEnc (listBitEnc fxComplexEnc) (List.replicate d pad2)).length ≤ 5 * M := by
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := List.replicate d pad2) (W := 2 * QW)
      (fun l hl => by rw [List.eq_of_mem_replicate hl]; exact hPad2L)
    rw [List.length_replicate] at h0
    have h1 : 2 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW]
    calc _ ≤ d * (5 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 5 * M := by dsimp only [M, QW]; ring
  have hTailL : (listBitEnc fxComplexEnc (List.replicate (2 * Q * d) (0, 0))).length ≤ 5 * M := by
    have h0 := listBitEnc_fxComplex_le (xs := List.replicate (2 * Q * d) (0, 0)) (W := 5)
      (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0
    have : 2 * Q * d * 12 ≤ 5 * M := by
      calc 2 * Q * d * 12 = (Q * d) * 24 := by ring
        _ ≤ (Q * d) * (5 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 5 * M := by dsimp only [M]; ring
    exact le_trans h0 this
  have hTailEq : (List.replicate d pad2).flatten = List.replicate (2 * Q * d) (0, 0) := by
    dsimp only [pad2]; rw [flatten_replicate_replicate]; congr 1; ring
  have hOutL : (listBitEnc fxComplexEnc (dyadicPackV Q d vSlice)).length ≤ 25 * M := by
    unfold dyadicPackV; rw [listBitEnc_append, List.length_append]
    change (listBitEnc fxComplexEnc rows.flatten).length + (listBitEnc fxComplexEnc (List.replicate (2 * Q * d) (0, 0))).length ≤ _
    omega
  -- Sub-machine bounds:
  let eIn := pairBitEnc nat2Enc (listBitEnc (listBitEnc fxComplexEnc))
  let a : (ℕ × ℕ) × List (List FxComplex) := ((Q, d), vSlice)
  let mQd := TM2Spec.fst nat2Enc (listBitEnc (listBitEnc fxComplexEnc))
  let mSl := TM2Spec.snd nat2Enc (listBitEnc (listBitEnc fxComplexEnc))
  let mQ := TM2Spec.comp mQd (TM2Spec.fst natEnc natEnc)
  let mD := TM2Spec.comp mQd (TM2Spec.snd natEnc natEnc)
  let mZ0 := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mPad := TM2Spec.comp (TM2Spec.pair mQ mZ0) (tmReplicate fxComplexEnc)
  let mRev := TM2Spec.comp mSl (tmListRev (listBitEnc fxComplexEnc))
  let mScan := TM2Spec.comp (TM2Spec.pair mPad mRev)
    (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep)
  let mPacked := TM2Spec.comp mScan (tmListFlatten fxComplexEnc)
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let m2Pad := TM2Spec.comp (TM2Spec.pair m2Q mZ0) (tmReplicate fxComplexEnc)
  let mTailRows := TM2Spec.comp (TM2Spec.pair mD m2Pad) (tmReplicate (listBitEnc fxComplexEnc))
  let mTail := TM2Spec.comp mTailRows (tmListFlatten fxComplexEnc)
  have hQdL : (nat2Enc (Q, d)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hQd_t : mQd.timeOf a ≤ 80 * M := le_trans (fst_timeOf_le _ _ _) (by dsimp only [a]; omega)
  have hQd_s : mQd.spaceOf a ≤ 40 * M := le_trans (fst_spaceOf_le _ _ _) (by dsimp only [a]; omega)
  have hSl_t : mSl.timeOf a ≤ 80 * M := le_trans (snd_timeOf_le _ _ _) (by dsimp only [a]; omega)
  have hSl_s : mSl.spaceOf a ≤ 60 * M := le_trans (snd_spaceOf_le _ _ _) (by dsimp only [a]; omega)
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts mQd (TM2Spec.fst natEnc natEnc) a hQd_t hQd_s
    (le_trans (fst_timeOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hQdL hQL
  have ⟨hD_t, hD_s⟩ := tm_comp_ts mQd (TM2Spec.snd natEnc natEnc) a hQd_t hQd_s
    (le_trans (snd_timeOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (snd_spaceOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hQdL hDL
  have hZ0_t : mZ0.timeOf a ≤ 40 * M := by dsimp only [mZ0, eIn, a]; rw [tm2Spec_const_timeOf]; omega
  have hZ0_s : mZ0.spaceOf a ≤ 25 * M := by dsimp only [mZ0, eIn, a]; rw [tm2Spec_const_spaceOf, fxComplexEnc_zero_len]; omega
  have ⟨hQZ_t, hQZ_s, hQZ_o⟩ := tm_pair_ts mQ mZ0 a hQ_t hQ_s hZ0_t hZ0_s hInL hQL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have hRep1_ts : (tmReplicate fxComplexEnc).timeOf (Q, (0, 0)) ≤ 4 * C0 * M ∧
      (tmReplicate fxComplexEnc).spaceOf (Q, (0, 0)) ≤ 4 * C0 * M := by
    have h0 := hCrep (Q, (0, 0)) trivial
    have h1 : (Q + 1) * ((natEnc Q).length + (fxComplexEnc (0, 0)).length + 1) ≤ 4 * M := by
      rw [fxComplexEnc_zero_len]
      calc _ ≤ (2 * Q) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * QW := by dsimp only [QW]; ring
        _ ≤ 4 * M := Nat.mul_le_mul_left 4 hQW_M
    have h2 : Crep * (4 * M) ≤ 4 * C0 * M := by
      calc _ = (4 * Crep) * M := by ring
        _ ≤ (4 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * C0 * M := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2)⟩
  have ⟨hPad_t, hPad_s⟩ := tm_comp_ts (TM2Spec.pair mQ mZ0) (tmReplicate fxComplexEnc) a hQZ_t hQZ_s hRep1_ts.1 hRep1_ts.2 hInL hQZ_o hPadQW
  have hRev_t0 : (tmListRev (listBitEnc fxComplexEnc)).timeOf vSlice ≤ 500 * M := by
    have h0 := tmListRev_timeOf_le (listBitEnc fxComplexEnc) vSlice; omega
  have hRev_s0 : (tmListRev (listBitEnc fxComplexEnc)).spaceOf vSlice ≤ 80 * M := by
    have h0 := tmListRev_spaceOf_le (listBitEnc fxComplexEnc) vSlice; omega
  have ⟨hRev_t, hRev_s⟩ := tm_comp_ts mSl (tmListRev (listBitEnc fxComplexEnc)) a hSl_t hSl_s hRev_t0 hRev_s0 hInL hvEnc (by rw [hRevEnc]; exact hvEnc : _ ≤ 9 * M)
  have ⟨hPR_t, hPR_s, hPR_o⟩ := tm_pair_ts mPad mRev a hPad_t hPad_s hRev_t hRev_s hInL hPadQW (by rw [hRevEnc]; exact hvEnc : _ ≤ 9 * M)
  have hScan_t0 : (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep).timeOf (pad, vSlice.reverse) ≤ 300 * C0 * M := by
    have h0 := hScan.1; rw [List.length_reverse, hvL, hRevEnc] at h0
    have h1 : d * (2 * (10 * C0 * QW) + 24 * QW + 10 * (4 * QW) + 8 * (5 * QW) + 60) ≤
        (20 * C0 + 200) * M := by
      have ha : 60 ≤ 60 * QW := by dsimp only [QW]; nlinarith only [hQ, hW]
      have hb : 2 * (10 * C0 * QW) + 24 * QW + 10 * (4 * QW) + 8 * (5 * QW) + 60 ≤
          (20 * C0 + 200) * QW := by
        have : (20 * C0 + 200) * QW = 20 * (C0 * QW) + 200 * QW := by ring
        have : 10 * C0 * QW = 10 * (C0 * QW) := by ring
        omega
      calc _ ≤ d * ((20 * C0 + 200) * QW) := Nat.mul_le_mul_left d hb
        _ = (20 * C0 + 200) * M := by dsimp only [M, QW]; ring
    have h2 : 20 * M ≤ C0 * M := Nat.mul_le_mul_right M (by omega)
    have h3 : 300 * C0 * M = 20 * (C0 * M) + 280 * (C0 * M) := by ring
    have h4 : (20 * C0 + 200) * M = 20 * (C0 * M) + 200 * M := by ring
    exact le_trans h0 (by omega)
  have hScan_s0 : (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep).spaceOf (pad, vSlice.reverse) ≤ 200 * C0 * M := by
    have h0 := hScan.2.1; rw [hRevEnc] at h0
    have h2 : 10 * C0 * QW ≤ 10 * (C0 * M) := by
      calc 10 * C0 * QW = 10 * (C0 * QW) := by ring
        _ ≤ 10 * (C0 * M) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left C0 hQW_M)
    have h3 : 20 * M ≤ C0 * M := Nat.mul_le_mul_right M (by omega)
    have h4 : 200 * C0 * M = 200 * (C0 * M) := by ring
    exact le_trans h0 (by omega)
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts (TM2Spec.pair mPad mRev)
    (tmListScanMap (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)
      (fun q => (q.1, q.2 ++ q.1)) tmAppendPadStep) a hPR_t hPR_s hScan_t0 hScan_s0 hInL hPR_o hRowsL
  have hFl_ts : (tmListFlatten fxComplexEnc).timeOf rows ≤ 12 * C0 * M ∧
      (tmListFlatten fxComplexEnc).spaceOf rows ≤ 12 * C0 * M := by
    have h0 := hCfl rows trivial
    have h1 : (listBitEnc (listBitEnc fxComplexEnc) rows).length + 1 ≤ 12 * M := by omega
    have h2 : Cfl * (12 * M) ≤ 12 * C0 * M := by
      calc _ = (12 * Cfl) * M := by ring
        _ ≤ (12 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 12 * C0 * M := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2)⟩
  have ⟨hPk_t, hPk_s⟩ := tm_comp_ts mScan (tmListFlatten fxComplexEnc) a hSc_t hSc_s hFl_ts.1 hFl_ts.2 hInL hRowsL hPackL
  -- Tail `(List.replicate d (List.replicate (Q + Q) (0, 0))).flatten`:
  have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ a hQ_t hQ_s hQ_t hQ_s hInL hQL hQL
  have hAdd_ts : tmNatAdd.timeOf (Q, Q) ≤ 5 * C0 * W ∧ tmNatAdd.spaceOf (Q, Q) ≤ 5 * C0 * W := by
    have h0 := hCadd (Q, Q) trivial
    have h1 : (nat2Enc (Q, Q)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * (5 * W) ≤ 5 * C0 * W := by
      calc _ = (5 * Cadd) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * C0 * W := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2)⟩
  have ⟨h2Q_t, h2Q_s⟩ := tm_comp_ts (TM2Spec.pair mQ mQ) tmNatAdd a hQQ_t hQQ_s hAdd_ts.1 hAdd_ts.2 hInL hQQ_o h2QL
  have ⟨h2QZ_t, h2QZ_s, h2QZ_o⟩ := tm_pair_ts m2Q mZ0 a h2Q_t h2Q_s hZ0_t hZ0_s hInL h2QL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have hRep2_ts : (tmReplicate fxComplexEnc).timeOf (Q + Q, (0, 0)) ≤ 6 * C0 * M ∧
      (tmReplicate fxComplexEnc).spaceOf (Q + Q, (0, 0)) ≤ 6 * C0 * M := by
    have h0 := hCrep (Q + Q, (0, 0)) trivial
    have h1 : (Q + Q + 1) * ((natEnc (Q + Q)).length + (fxComplexEnc (0, 0)).length + 1) ≤ 6 * M := by
      rw [fxComplexEnc_zero_len]
      calc _ ≤ (3 * Q) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6 * (Q * W) := by ring
        _ ≤ 6 * M := Nat.mul_le_mul_left 6 hQW_M
    have h2 : Crep * (6 * M) ≤ 6 * C0 * M := by
      calc _ = (6 * Crep) * M := by ring
        _ ≤ (6 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 6 * C0 * M := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2)⟩
  have ⟨h2Pad_t, h2Pad_s⟩ := tm_comp_ts (TM2Spec.pair m2Q mZ0) (tmReplicate fxComplexEnc) a h2QZ_t h2QZ_s hRep2_ts.1 hRep2_ts.2 hInL h2QZ_o hPad2L
  have ⟨hD2P_t, hD2P_s, hD2P_o⟩ := tm_pair_ts mD m2Pad a hD_t hD_s h2Pad_t h2Pad_s hInL hDL hPad2L
  have hRepL_ts : (tmReplicate (listBitEnc fxComplexEnc)).timeOf (d, pad2) ≤ 8 * C0 * M ∧
      (tmReplicate (listBitEnc fxComplexEnc)).spaceOf (d, pad2) ≤ 8 * C0 * M := by
    have h0 := hCrepL (d, pad2) trivial
    have h1 : (d + 1) * ((natEnc d).length + (listBitEnc fxComplexEnc pad2).length + 1) ≤ 8 * M := by
      have ha : d + 1 ≤ 2 * d := by omega
      have hb : (natEnc d).length + (listBitEnc fxComplexEnc pad2).length + 1 ≤ 4 * (Q * W) := by
        have : W ≤ Q * W := Nat.le_mul_of_pos_left W hQ
        omega
      calc _ ≤ (2 * d) * (4 * (Q * W)) := Nat.mul_le_mul ha hb
        _ = 8 * M := by dsimp only [M]; ring
    have h2 : CrepL * (8 * M) ≤ 8 * C0 * M := by
      calc _ = (8 * CrepL) * M := by ring
        _ ≤ (8 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 8 * C0 * M := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left CrepL h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left CrepL h1) h2)⟩
  have ⟨hTR_t, hTR_s⟩ := tm_comp_ts (TM2Spec.pair mD m2Pad) (tmReplicate (listBitEnc fxComplexEnc)) a hD2P_t hD2P_s hRepL_ts.1 hRepL_ts.2 hInL hD2P_o hTailRowsL
  have hFlT_ts : (tmListFlatten fxComplexEnc).timeOf (List.replicate d pad2) ≤ 6 * C0 * M ∧
      (tmListFlatten fxComplexEnc).spaceOf (List.replicate d pad2) ≤ 6 * C0 * M := by
    have h0 := hCfl (List.replicate d pad2) trivial
    have h1 : (listBitEnc (listBitEnc fxComplexEnc) (List.replicate d pad2)).length + 1 ≤ 6 * M := by omega
    have h2 : Cfl * (6 * M) ≤ 6 * C0 * M := by
      calc _ = (6 * Cfl) * M := by ring
        _ ≤ (6 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 6 * C0 * M := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2)⟩
  have ⟨hTail_t, hTail_s⟩ := tm_comp_ts mTailRows (tmListFlatten fxComplexEnc) a hTR_t hTR_s hFlT_ts.1 hFlT_ts.2 hInL hTailRowsL (by rw [hTailEq]; exact hTailL : _ ≤ 5 * M)
  have ⟨hPT_t, hPT_s, hPT_o⟩ := tm_pair_ts mPacked mTail a hPk_t hPk_s hTail_t hTail_s hInL hPackL (by rw [hTailEq]; exact hTailL : _ ≤ 5 * M)
  have hApp_ts : (tmListAppend fxComplexEnc).timeOf (rows.flatten, (List.replicate d pad2).flatten) ≤ 30 * C0 * M ∧
      (tmListAppend fxComplexEnc).spaceOf (rows.flatten, (List.replicate d pad2).flatten) ≤ 30 * C0 * M := by
    rw [hTailEq]
    have h0 := hCapp (rows.flatten, List.replicate (2 * Q * d) (0, 0)) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (rows.flatten, List.replicate (2 * Q * d) (0, 0))).length + 1 ≤ 30 * M := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Capp * (30 * M) ≤ 30 * C0 * M := by
      calc _ = (30 * Capp) * M := by ring
        _ ≤ (30 * C0) * M := Nat.mul_le_mul_right _ (by omega)
        _ = 30 * C0 * M := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2)⟩
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mPacked mTail) (tmListAppend fxComplexEnc) a
    hPT_t hPT_s hApp_ts.1 hApp_ts.2 hInL hPT_o
    (by dsimp only [a]; rw [hTailEq]; unfold dyadicPackV at hOutL; exact hOutL : _ ≤ 25 * M)
  have hM_C0 : M ≤ C0 * M := Nat.le_mul_of_pos_left _ (by omega)
  have hC0W_M : C0 * W ≤ C0 * M := Nat.mul_le_mul_left C0 hW_M
  have hE1 : 4 * C0 * M = 4 * (C0 * M) := by ring
  have hE2 : 300 * C0 * M = 300 * (C0 * M) := by ring
  have hE3 : 200 * C0 * M = 200 * (C0 * M) := by ring
  have hE4 : 12 * C0 * M = 12 * (C0 * M) := by ring
  have hE5 : 5 * C0 * W = 5 * (C0 * W) := by ring
  have hE6 : 6 * C0 * M = 6 * (C0 * M) := by ring
  have hE7 : 8 * C0 * M = 8 * (C0 * M) := by ring
  have hE8 : 30 * C0 * M = 30 * (C0 * M) := by ring
  unfold tmDyadicPackV
  refine ⟨?_, ?_, by convert hOutL using 1; dsimp only [M]; ring⟩
  · dsimp only [tmSpecCongr]
    change (TM2Spec.comp (TM2Spec.pair mPacked mTail) (tmListAppend fxComplexEnc)).timeOf a ≤ _
    have : 10 ^ 6 * C0 * (M + W) = 10 ^ 6 * (C0 * M) + 10 ^ 6 * (C0 * W) := by ring
    omega
  · dsimp only [tmSpecCongr]
    change (TM2Spec.comp (TM2Spec.pair mPacked mTail) (tmListAppend fxComplexEnc)).spaceOf a ≤ _
    have : 10 ^ 6 * C0 * (M + W) = 10 ^ 6 * (C0 * M) + 10 ^ 6 * (C0 * W) := by ring
    omega

attribute [irreducible] tmDyadicPackV

/-- Input bundle for `tmDyadicBlockMul`: `(((B, B3), (Q, d)), (uSlice, (v0Slice, v1Slice)))`. -/
abbrev DyadicBlockMulIn :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List FxComplex) × (List (List FxComplex) × List (List FxComplex)))
abbrev fxListListEnc : List (List FxComplex) → List Bool := listBitEnc (listBitEnc fxComplexEnc)
abbrev dyadicBlockMulInEnc : DyadicBlockMulIn → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))

private lemma two_mul_natSize_le {x : ℕ} (hx : 8 ≤ x) : 2 * x.size ≤ x := by
  by_cases hs : x.size ≤ 4
  · omega
  · have h5 : 5 ≤ x.size := by omega
    have hpow : 2 ^ (x.size - 1) ≤ x := by
      have hpos : 0 < x.size := by omega
      have hne : x ≠ 0 := by omega
      have := Nat.lt_size.mp (Nat.sub_lt hpos (by omega : 0 < 1))
      exact this
    have h2k : ∀ k : ℕ, 5 ≤ k → 2 * k ≤ 2 ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ n ih =>
        by_cases hn : 5 ≤ n
        · have h1 := ih hn
          have h2 : n - 1 + 1 = n := by omega
          calc 2 * (n + 1) ≤ 2 * (2 * n) := by omega
            _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 h1
            _ = 2 ^ (n - 1 + 1) := by rw [pow_succ]; ring
            _ = 2 ^ n := by rw [h2]
        · have : n = 4 := by omega
          subst this; decide
    exact le_trans (h2k x.size h5) hpow

/-- `TM2Spec` for `dyadicBlockMulFn`. -/
noncomputable def tmDyadicBlockMul
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicBlockMulInEnc (listBitEnc fxComplexEnc)
      (fun p => dyadicBlockMulFn p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) :=
  let eIn := dyadicBlockMulInEnc
  let mHdr := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mData := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mBB3 := TM2Spec.comp mHdr (TM2Spec.fst nat2Enc nat2Enc)
  let mQd := TM2Spec.comp mHdr (TM2Spec.snd nat2Enc nat2Enc)
  let mQ := TM2Spec.comp mQd (TM2Spec.fst natEnc natEnc)
  let mD := TM2Spec.comp mQd (TM2Spec.snd natEnc natEnc)
  let mU := TM2Spec.comp mData (TM2Spec.fst fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mV01 := TM2Spec.comp mData (TM2Spec.snd fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mV0 := TM2Spec.comp mV01 (TM2Spec.fst fxListListEnc fxListListEnc)
  let mV1 := TM2Spec.comp mV01 (TM2Spec.snd fxListListEnc fxListListEnc)
  let mUP := TM2Spec.comp (TM2Spec.pair mQ mU) tmDyadicPackU
  let mV0P := TM2Spec.comp (TM2Spec.pair mQd mV0) tmDyadicPackV
  let mV1P := TM2Spec.comp (TM2Spec.pair mQd mV1) tmDyadicPackV
  let mProd := TM2Spec.comp (TM2Spec.pair mBB3 (TM2Spec.pair mUP (TM2Spec.pair mV0P mV1P)))
    (tmPolyMulFxScaledPair M)
  let m2 := TM2Spec.const eIn natEnc 2
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let m2D := TM2Spec.comp (TM2Spec.pair mD mD) tmNatAdd
  let m3D := TM2Spec.comp (TM2Spec.pair m2D mD) tmNatAdd
  let m3D2 := TM2Spec.comp (TM2Spec.pair m3D m2) tmNatSub
  let mLen := TM2Spec.comp (TM2Spec.pair m2Q m3D2) (tmNatMul M)
  let mZero := TM2Spec.const eIn natEnc 0
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mZero (TM2Spec.pair mLen mProd)) (tmListSlice fxComplexEnc))
    (fun p => by
      unfold dyadicBlockMulFn; simp only [List.drop_zero]
      congr 1
      have h1 : p.1.2.1 + p.1.2.1 = 2 * p.1.2.1 := by ring
      have h2 : p.1.2.2 + p.1.2.2 + p.1.2.2 = 3 * p.1.2.2 := by ring
      rw [h1, h2])

set_option maxHeartbeats 800000 in
theorem tmDyadicBlockMul_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q d : ℕ) (uSl v0Sl v1Sl : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ d →
      B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * d)).length + 100 ≤ W →
      uSl.length = d → v0Sl.length = d → v1Sl.length = d →
      (∀ p ∈ uSl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ v0Sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ v1Sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicBlockMulIn := (((B, B3), (Q, d)), (uSl, (v0Sl, v1Sl)))
      let res := dyadicBlockMulFn B B3 Q d uSl v0Sl v1Sl
      (tmDyadicBlockMul M).timeOf inp ≤ C * (mulTimeBound M (8 * Q * d * B3) + Q * d * W) ∧
      (tmDyadicBlockMul M).spaceOf inp ≤ C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm + Q * d * W) ∧
      res.length = 2 * Q * (3 * d - 2) ∧
      (∀ z ∈ res, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧ (fxComplexEnc z).length ≤ 6 * B3 + 52) := by
  obtain ⟨Cpu, hCpu⟩ := tmDyadicPackU_bounds
  obtain ⟨Cpv, hCpv⟩ := tmDyadicPackV_bounds
  obtain ⟨Cpm, hCpm⟩ := tmPolyMulFxScaledPair_bounds M
  obtain ⟨Cm, hCm⟩ := hasTSO_tmNatMul M
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmNatAdd
  obtain ⟨Csub, hCsub⟩ := hasTSO_tmNatSub
  set C0 := Cpu + Cpv + Cpm + Cm + Cadd + Csub + 20
  have hCpu_le : Cpu ≤ C0 := by dsimp only [C0]; omega
  have hCpv_le : Cpv ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 8 * C0, fun B B3 Q d uSl v0Sl v1Sl W hB3 hQ hd hW huL hv0L hv1L hu_ok hv0_ok hv1_ok => ?_⟩
  set inp : DyadicBlockMulIn := (((B, B3), (Q, d)), (uSl, (v0Sl, v1Sl)))
  set S := Q * d * W
  set Tm := mulTimeBound M (8 * Q * d * B3)
  set Sm := Tm * maxPushCount M.tm
  have hW20 : 20 ≤ W := by omega
  have hQW_S : Q * W ≤ S := by
    have : S = (Q * W) * d := by dsimp only [S]; ring
    rw [this]; exact Nat.le_mul_of_pos_right _ hd
  have hW_S : W ≤ S := le_trans (Nat.le_mul_of_pos_left W hQ) hQW_S
  have h1_S : 1 ≤ S := Nat.mul_pos (Nat.mul_pos hQ hd) (by omega)
  have hPU_t' : Cpu * (S + W) ≤ C0 * S + C0 * W := by
    calc Cpu * (S + W) = Cpu * S + Cpu * W := by ring
      _ ≤ C0 * S + C0 * W := Nat.add_le_add (Nat.mul_le_mul_right _ hCpu_le) (Nat.mul_le_mul_right _ hCpu_le)
  have hPV_t' : Cpv * (S + W) ≤ C0 * S + C0 * W := by
    calc Cpv * (S + W) = Cpv * S + Cpv * W := by ring
      _ ≤ C0 * S + C0 * W := Nat.add_le_add (Nat.mul_le_mul_right _ hCpv_le) (Nat.mul_le_mul_right _ hCpv_le)
  have hS_C0 : S ≤ C0 * S := Nat.le_mul_of_pos_left _ h1_C0
  have hC0W_S : C0 * W ≤ C0 * S := Nat.mul_le_mul_left C0 hW_S
  have hE1 : 5 * C0 * W = 5 * (C0 * W) := by ring
  have hE2 : 4 * C0 * W = 4 * (C0 * W) := by ring
  have hE3 : 3 * C0 * (Tm + W) = 3 * (C0 * Tm) + 3 * (C0 * W) := by ring
  have hE4 : 3 * C0 * (Sm + W) = 3 * (C0 * Sm) + 3 * (C0 * W) := by ring
  have hE5 : C0 * (Tm + 4 * S) = C0 * Tm + 4 * (C0 * S) := by ring
  have hE6 : 10 ^ 8 * C0 * (Tm + S) = 10 ^ 8 * (C0 * Tm) + 10 ^ 8 * (C0 * S) := by ring
  have hE7 : C0 * (Sm + 4 * S) = C0 * Sm + 4 * (C0 * S) := by ring
  have hE8 : 10 ^ 8 * C0 * (Sm + S) = 10 ^ 8 * (C0 * Sm) + 10 ^ 8 * (C0 * S) := by ring
  have hEncLe : ∀ (k : ℕ), k ≤ 8 * Q * d → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hQL := hEncLe Q (by nlinarith only [hQ, hd])
  have hDL := hEncLe d (by nlinarith only [hQ, hd])
  have h2QL := hEncLe (Q + Q) (by nlinarith only [hQ, hd])
  have h2DL := hEncLe (d + d) (by nlinarith only [hQ, hd])
  have h3QL := hEncLe (3 * Q) (by nlinarith only [hQ, hd])
  have h3DL := hEncLe (d + d + d) (by nlinarith only [hQ, hd])
  have h3D2L := hEncLe (d + d + d - 2) (le_trans (Nat.sub_le _ _) (by nlinarith only [hQ, hd]))
  have h2QDL := hEncLe (2 * Q * d) (by nlinarith only [hQ, hd])
  have hLenEq : (Q + Q) * (d + d + d - 2) = 2 * Q * (3 * d - 2) := by
    have h1 : Q + Q = 2 * Q := by ring
    have h2 : d + d + d = 3 * d := by ring
    rw [h1, h2]
  have hLenL : (natEnc ((Q + Q) * (d + d + d - 2))).length ≤ W := by
    rw [hLenEq]; apply hEncLe
    have : 3 * d - 2 ≤ 4 * d := by omega
    calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ this
      _ = 8 * Q * d := by ring
  have hSlEnc : ∀ (sl : List (List FxComplex)), sl.length = d →
      (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (fxListListEnc sl).length ≤ 9 * S := by
    intro sl hsl hok
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := sl) (W := 4 * (Q * W)) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2
      rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * (Q * W) := by ring
    rw [hsl] at h0
    have h1 : 2 ≤ Q * W := by nlinarith only [hQ, hW20]
    calc _ ≤ d * (9 * (Q * W)) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S]; ring
  have huEnc := hSlEnc uSl huL hu_ok
  have hv0Enc := hSlEnc v0Sl hv0L hv0_ok
  have hv1Enc := hSlEnc v1Sl hv1L hv1_ok
  have hBB3L : (nat2Enc (B, B3)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hQdL : (nat2Enc (Q, d)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hHdrL : (pairBitEnc nat2Enc nat2Enc ((B, B3), (Q, d))).length ≤ 10 * W + 10 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hV01L : (pairBitEnc fxListListEnc fxListListEnc (v0Sl, v1Sl)).length ≤ 28 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDataL : (pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) (uSl, (v0Sl, v1Sl))).length ≤ 48 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (dyadicBlockMulInEnc inp).length ≤ 80 * S := by
    dsimp only [dyadicBlockMulInEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  -- Pack bounds + PolyMul bounds:
  have hPU := hCpu Q d uSl W hQ hd hW20 h3QL huL hu_ok
  have hPV0 := hCpv Q d v0Sl W hQ hd hW20 h2QDL hv0L hv0_ok
  have hPV1 := hCpv Q d v1Sl W hQ hd hW20 h2QDL hv1L hv1_ok
  set uP := dyadicPackU Q uSl
  set v0P := dyadicPackV Q d v0Sl
  set v1P := dyadicPackV Q d v1Sl
  have huP_len : uP.length = 4 * Q * d := by rw [dyadicPackU_length uSl (fun p hp => (hu_ok p hp).1), huL]
  have hv0P_len : v0P.length = 4 * Q * d := dyadicPackV_length v0Sl hv0L (fun p hp => (hv0_ok p hp).1)
  have hv1P_len : v1P.length = 4 * Q * d := dyadicPackV_length v1Sl hv1L (fun p hp => (hv1_ok p hp).1)
  have huP_el : ∀ z ∈ uP, (fxComplexEnc z).length ≤ W := by
    intro z hz; dsimp only [uP, dyadicPackU] at hz
    rw [listScanMap_constState_eq (g := fun pad p => p ++ pad), List.mem_flatten] at hz
    rcases hz with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
    rcases List.mem_append.mp hzl with h1 | h2
    · exact (hu_ok p hp).2 z h1
    · rw [List.eq_of_mem_replicate h2, fxComplexEnc_zero_len]; omega
  have hvP_el : ∀ (sl : List (List FxComplex)), (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      ∀ z ∈ dyadicPackV Q d sl, (fxComplexEnc z).length ≤ W := by
    intro sl hok z hz; dsimp only [dyadicPackV] at hz
    rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_flatten.mp h1 with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hzl with h1a | h1b
      · exact (hok p (List.mem_reverse.mp hp)).2 z h1a
      · rw [List.eq_of_mem_replicate h1b, fxComplexEnc_zero_len]; omega
    · rw [List.eq_of_mem_replicate h2, fxComplexEnc_zero_len]; omega
  have hPM := hCpm B B3 (4 * Q * d) uP v0P v1P W (by nlinarith only [hQ, hd]) huP_len hv0P_len hv1P_len
    (by omega) huP_el (hvP_el v0Sl hv0_ok) (hvP_el v1Sl hv1_ok)
  dsimp only at hPM
  have h24 : 2 * (4 * Q * d) * B3 = 8 * Q * d * B3 := by ring
  rw [h24] at hPM
  set prod := polyMulFxScaledPairFn ((B, B3), (uP, (v0P, v1P)))
  have hProdEnc : (listBitEnc fxComplexEnc prod).length ≤ 32 * S := by
    have h0 := listBitEnc_fxComplex_le (xs := prod) (W := W) (fun z hz => le_trans (hPM.2.2.2 z hz).2.2 (by omega))
    rw [hPM.2.2.1] at h0
    have : 2 * (4 * Q * d) * (2 * W + 2) ≤ 32 * S := by
      have : 2 * W + 2 ≤ 4 * W := by omega
      calc 2 * (4 * Q * d) * (2 * W + 2) ≤ 2 * (4 * Q * d) * (4 * W) := Nat.mul_le_mul_left _ this
        _ = 32 * S := by dsimp only [S]; ring
    exact le_trans h0 this
  have hResLen : (prod.take (2 * Q * (3 * d - 2))).length = 2 * Q * (3 * d - 2) := by
    rw [List.length_take, hPM.2.2.1]
    have : 3 * d - 2 ≤ 4 * d := by omega
    have : 2 * Q * (3 * d - 2) ≤ 2 * (4 * Q * d) := by
      calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ this
        _ = 2 * (4 * Q * d) := by ring
    omega
  have hResEnc : (listBitEnc fxComplexEnc (prod.take (2 * Q * (3 * d - 2)))).length ≤ 32 * S := by
    have h0 := listBitEnc_fxComplex_le (xs := prod.take (2 * Q * (3 * d - 2))) (W := W)
      (fun z hz => le_trans (hPM.2.2.2 z (List.mem_of_mem_take hz)).2.2 (by omega))
    rw [hResLen] at h0
    have : 3 * d - 2 ≤ 4 * d := by omega
    have : 2 * Q * (3 * d - 2) * (2 * W + 2) ≤ 32 * S := by
      calc _ ≤ (2 * Q * (4 * d)) * (4 * W) := Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega)
        _ = 32 * S := by dsimp only [S]; ring
    exact le_trans h0 this
  -- Sub-machine bounds for `tmDyadicBlockMul M`:
  let eIn := dyadicBlockMulInEnc
  let mHdr := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mData := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mBB3 := TM2Spec.comp mHdr (TM2Spec.fst nat2Enc nat2Enc)
  let mQd := TM2Spec.comp mHdr (TM2Spec.snd nat2Enc nat2Enc)
  let mQ := TM2Spec.comp mQd (TM2Spec.fst natEnc natEnc)
  let mD := TM2Spec.comp mQd (TM2Spec.snd natEnc natEnc)
  let mU := TM2Spec.comp mData (TM2Spec.fst fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mV01 := TM2Spec.comp mData (TM2Spec.snd fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
  let mV0 := TM2Spec.comp mV01 (TM2Spec.fst fxListListEnc fxListListEnc)
  let mV1 := TM2Spec.comp mV01 (TM2Spec.snd fxListListEnc fxListListEnc)
  let mUP := TM2Spec.comp (TM2Spec.pair mQ mU) tmDyadicPackU
  let mV0P := TM2Spec.comp (TM2Spec.pair mQd mV0) tmDyadicPackV
  let mV1P := TM2Spec.comp (TM2Spec.pair mQd mV1) tmDyadicPackV
  let mProd := TM2Spec.comp (TM2Spec.pair mBB3 (TM2Spec.pair mUP (TM2Spec.pair mV0P mV1P))) (tmPolyMulFxScaledPair M)
  let m2 := TM2Spec.const eIn natEnc 2
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let m2D := TM2Spec.comp (TM2Spec.pair mD mD) tmNatAdd
  let m3D := TM2Spec.comp (TM2Spec.pair m2D mD) tmNatAdd
  let m3D2 := TM2Spec.comp (TM2Spec.pair m3D m2) tmNatSub
  let mLen := TM2Spec.comp (TM2Spec.pair m2Q m3D2) (tmNatMul M)
  let mZero := TM2Spec.const eIn natEnc 0
  have hHdr_t : mHdr.timeOf inp ≤ 350 * S := le_trans (fst_timeOf_le _ _ _) (by dsimp only [dyadicBlockMulInEnc] at hInL; dsimp only [inp] at hInL ⊢; omega)
  have hHdr_s : mHdr.spaceOf inp ≤ 200 * S := le_trans (fst_spaceOf_le _ _ _) (by dsimp only [dyadicBlockMulInEnc] at hInL; dsimp only [inp] at hInL ⊢; omega)
  have hData_t : mData.timeOf inp ≤ 350 * S := le_trans (snd_timeOf_le _ _ _) (by dsimp only [dyadicBlockMulInEnc] at hInL; dsimp only [inp] at hInL ⊢; omega)
  have hData_s : mData.spaceOf inp ≤ 250 * S := le_trans (snd_spaceOf_le _ _ _) (by dsimp only [dyadicBlockMulInEnc] at hInL; dsimp only [inp] at hInL ⊢; omega)
  have ⟨hBB3_t, hBB3_s⟩ := tm_comp_ts mHdr (TM2Spec.fst nat2Enc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (fst_timeOf_le nat2Enc nat2Enc ((B, B3), (Q, d))) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 60 * W)
    (le_trans (fst_spaceOf_le nat2Enc nat2Enc ((B, B3), (Q, d))) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 40 * W) hInL hHdrL hBB3L
  have ⟨hQd_t, hQd_s⟩ := tm_comp_ts mHdr (TM2Spec.snd nat2Enc nat2Enc) inp hHdr_t hHdr_s
    (le_trans (snd_timeOf_le nat2Enc nat2Enc ((B, B3), (Q, d))) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 60 * W)
    (le_trans (snd_spaceOf_le nat2Enc nat2Enc ((B, B3), (Q, d))) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 40 * W) hInL hHdrL hQdL
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts mQd (TM2Spec.fst natEnc natEnc) inp hQd_t hQd_s
    (le_trans (fst_timeOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (fst_spaceOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hQdL hQL
  have ⟨hD_t, hD_s⟩ := tm_comp_ts mQd (TM2Spec.snd natEnc natEnc) inp hQd_t hQd_s
    (le_trans (snd_timeOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 20 * W)
    (le_trans (snd_spaceOf_le natEnc natEnc (Q, d)) (by rw [pairBitEnc_length]; dsimp only; omega) : _ ≤ 15 * W) hInL hQdL hDL
  have ⟨hU_t, hU_s⟩ := tm_comp_ts mData (TM2Spec.fst fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)) inp hData_t hData_s
    (le_trans (fst_timeOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) (uSl, (v0Sl, v1Sl))) (by omega) : _ ≤ 200 * S)
    (le_trans (fst_spaceOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) (uSl, (v0Sl, v1Sl))) (by omega) : _ ≤ 100 * S) hInL hDataL huEnc
  have ⟨hV01_t, hV01_s⟩ := tm_comp_ts mData (TM2Spec.snd fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)) inp hData_t hData_s
    (le_trans (snd_timeOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) (uSl, (v0Sl, v1Sl))) (by omega) : _ ≤ 200 * S)
    (le_trans (snd_spaceOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) (uSl, (v0Sl, v1Sl))) (by omega) : _ ≤ 150 * S) hInL hDataL hV01L
  have ⟨hV0_t, hV0_s⟩ := tm_comp_ts mV01 (TM2Spec.fst fxListListEnc fxListListEnc) inp hV01_t hV01_s
    (le_trans (fst_timeOf_le fxListListEnc fxListListEnc (v0Sl, v1Sl)) (by omega) : _ ≤ 120 * S)
    (le_trans (fst_spaceOf_le fxListListEnc fxListListEnc (v0Sl, v1Sl)) (by omega) : _ ≤ 60 * S) hInL hV01L hv0Enc
  have ⟨hV1_t, hV1_s⟩ := tm_comp_ts mV01 (TM2Spec.snd fxListListEnc fxListListEnc) inp hV01_t hV01_s
    (le_trans (snd_timeOf_le fxListListEnc fxListListEnc (v0Sl, v1Sl)) (by omega) : _ ≤ 120 * S)
    (le_trans (snd_spaceOf_le fxListListEnc fxListListEnc (v0Sl, v1Sl)) (by omega) : _ ≤ 90 * S) hInL hV01L hv1Enc
  have h25S : 25 * Q * d * W = 25 * S := by dsimp only [S]; ring
  rw [h25S] at hPU hPV0 hPV1
  have hPU1 : tmDyadicPackU.timeOf (Q, uSl) ≤ C0 * S + C0 * W := le_trans hPU.1 hPU_t'
  have hPU2 : tmDyadicPackU.spaceOf (Q, uSl) ≤ C0 * S + C0 * W := le_trans hPU.2.1 hPU_t'
  have hPV01 : tmDyadicPackV.timeOf ((Q, d), v0Sl) ≤ C0 * S + C0 * W := le_trans hPV0.1 hPV_t'
  have hPV02 : tmDyadicPackV.spaceOf ((Q, d), v0Sl) ≤ C0 * S + C0 * W := le_trans hPV0.2.1 hPV_t'
  have hPV11 : tmDyadicPackV.timeOf ((Q, d), v1Sl) ≤ C0 * S + C0 * W := le_trans hPV1.1 hPV_t'
  have hPV12 : tmDyadicPackV.spaceOf ((Q, d), v1Sl) ≤ C0 * S + C0 * W := le_trans hPV1.2.1 hPV_t'
  have ⟨hQU_t, hQU_s, hQU_o⟩ := tm_pair_ts mQ mU inp hQ_t hQ_s hU_t hU_s hInL hQL huEnc
  have ⟨hUP_t, hUP_s⟩ := tm_comp_ts (TM2Spec.pair mQ mU) tmDyadicPackU inp hQU_t hQU_s hPU1 hPU2 hInL hQU_o hPU.2.2
  have ⟨hQV0_t, hQV0_s, hQV0_o⟩ := tm_pair_ts mQd mV0 inp hQd_t hQd_s hV0_t hV0_s hInL hQdL hv0Enc
  have ⟨hV0P_t, hV0P_s⟩ := tm_comp_ts (TM2Spec.pair mQd mV0) tmDyadicPackV inp hQV0_t hQV0_s hPV01 hPV02 hInL hQV0_o hPV0.2.2
  have ⟨hQV1_t, hQV1_s, hQV1_o⟩ := tm_pair_ts mQd mV1 inp hQd_t hQd_s hV1_t hV1_s hInL hQdL hv1Enc
  have ⟨hV1P_t, hV1P_s⟩ := tm_comp_ts (TM2Spec.pair mQd mV1) tmDyadicPackV inp hQV1_t hQV1_s hPV11 hPV12 hInL hQV1_o hPV1.2.2
  have ⟨hVP_t, hVP_s, hVP_o⟩ := tm_pair_ts mV0P mV1P inp hV0P_t hV0P_s hV1P_t hV1P_s hInL hPV0.2.2 hPV1.2.2
  have ⟨hUVP_t, hUVP_s, hUVP_o⟩ := tm_pair_ts mUP (TM2Spec.pair mV0P mV1P) inp hUP_t hUP_s hVP_t hVP_s hInL hPU.2.2 hVP_o
  have ⟨hPMin_t, hPMin_s, hPMin_o⟩ := tm_pair_ts mBB3 (TM2Spec.pair mUP (TM2Spec.pair mV0P mV1P)) inp hBB3_t hBB3_s hUVP_t hUVP_s hInL hBB3L hUVP_o
  have h4S : 4 * Q * d * W = 4 * S := by dsimp only [S]; ring
  rw [h4S] at hPM
  have hPM_t0 : (tmPolyMulFxScaledPair M).timeOf ((B, B3), (uP, (v0P, v1P))) ≤ C0 * (Tm + 4 * S) :=
    le_trans hPM.1 (Nat.mul_le_mul (by omega) (by dsimp only [Tm]; omega))
  have hPM_s0 : (tmPolyMulFxScaledPair M).spaceOf ((B, B3), (uP, (v0P, v1P))) ≤ C0 * (Sm + 4 * S) :=
    le_trans hPM.2.1 (Nat.mul_le_mul (by omega) (by dsimp only [Sm, Tm]; omega))
  have ⟨hProd_t, hProd_s⟩ := tm_comp_ts (TM2Spec.pair mBB3 (TM2Spec.pair mUP (TM2Spec.pair mV0P mV1P)))
    (tmPolyMulFxScaledPair M) inp hPMin_t hPMin_s hPM_t0 hPM_s0 hInL hPMin_o hProdEnc
  -- Length `(Q + Q) * (d + d + d - 2)` and slice:
  have h2L : (natEnc 2).length ≤ 2 := by rw [natEnc_length]; decide
  have h2_t : m2.timeOf inp ≤ 170 * S := by dsimp only [m2, eIn]; rw [tm2Spec_const_timeOf]; omega
  have h2_s : m2.spaceOf inp ≤ 90 * S := by dsimp only [m2, eIn]; rw [tm2Spec_const_spaceOf]; omega
  have hAddW : ∀ x y : ℕ, (natEnc x).length ≤ W → (natEnc y).length ≤ W →
      tmNatAdd.timeOf (x, y) ≤ 5 * C0 * W ∧ tmNatAdd.spaceOf (x, y) ≤ 5 * C0 * W := fun x y hx hy => by
    have h0 := hCadd (x, y) trivial
    have h1 : (nat2Enc (x, y)).length + 1 ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) (by calc _ = (5 * Cadd) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * C0 * W := by ring)),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) (by calc _ = (5 * Cadd) * W := by ring
        _ ≤ (5 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * C0 * W := by ring))⟩
  have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ inp hQ_t hQ_s hQ_t hQ_s hInL hQL hQL
  have ⟨h2Q_t, h2Q_s⟩ := tm_comp_ts (TM2Spec.pair mQ mQ) tmNatAdd inp hQQ_t hQQ_s
    (hAddW Q Q hQL hQL).1 (hAddW Q Q hQL hQL).2 hInL hQQ_o h2QL
  have ⟨hDD_t, hDD_s, hDD_o⟩ := tm_pair_ts mD mD inp hD_t hD_s hD_t hD_s hInL hDL hDL
  have ⟨h2D_t, h2D_s⟩ := tm_comp_ts (TM2Spec.pair mD mD) tmNatAdd inp hDD_t hDD_s
    (hAddW d d hDL hDL).1 (hAddW d d hDL hDL).2 hInL hDD_o h2DL
  have ⟨h2DD_t, h2DD_s, h2DD_o⟩ := tm_pair_ts m2D mD inp h2D_t h2D_s hD_t hD_s hInL h2DL hDL
  have ⟨h3D_t, h3D_s⟩ := tm_comp_ts (TM2Spec.pair m2D mD) tmNatAdd inp h2DD_t h2DD_s
    (hAddW (d + d) d h2DL hDL).1 (hAddW (d + d) d h2DL hDL).2 hInL h2DD_o h3DL
  have ⟨h3D2p_t, h3D2p_s, h3D2p_o⟩ := tm_pair_ts m3D m2 inp h3D_t h3D_s h2_t h2_s hInL h3DL h2L
  have hSub_ts : tmNatSub.timeOf (d + d + d, 2) ≤ 4 * C0 * W ∧ tmNatSub.spaceOf (d + d + d, 2) ≤ 4 * C0 * W := by
    have h0 := hCsub (d + d + d, 2) trivial
    have h1 : (nat2Enc (d + d + d, 2)).length + 1 ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Csub h1) (by calc _ = (4 * Csub) * W := by ring
        _ ≤ (4 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * C0 * W := by ring)),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Csub h1) (by calc _ = (4 * Csub) * W := by ring
        _ ≤ (4 * C0) * W := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * C0 * W := by ring))⟩
  have ⟨h3D2_t, h3D2_s⟩ := tm_comp_ts (TM2Spec.pair m3D m2) tmNatSub inp h3D2p_t h3D2p_s hSub_ts.1 hSub_ts.2 hInL h3D2p_o h3D2L
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts m2Q m3D2 inp h2Q_t h2Q_s h3D2_t h3D2_s hInL h2QL h3D2L
  have hMulLen_ts : (tmNatMul M).timeOf (Q + Q, d + d + d - 2) ≤ 3 * C0 * (Tm + W) ∧
      (tmNatMul M).spaceOf (Q + Q, d + d + d - 2) ≤ 3 * C0 * (Sm + W) := by
    have h0 := hCm (Q + Q, d + d + d - 2) trivial
    have hsz : (natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length ≤ 8 * Q * d * B3 := by
      have ha : (natEnc (Q + Q)).length ≤ (natEnc (8 * Q * d)).length := by
        rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (by nlinarith only [hQ, hd])
      have hb : (natEnc (d + d + d - 2)).length ≤ (natEnc (8 * Q * d)).length := by
        rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (le_trans (Nat.sub_le _ _) (by nlinarith only [hQ, hd]))
      have hc : 2 * (8 * Q * d).size ≤ 8 * Q * d := two_mul_natSize_le (by nlinarith only [hQ, hd])
      simp only [natEnc_length] at ha hb ⊢
      have hd1 : 8 * Q * d ≤ 8 * Q * d * B3 := Nat.le_mul_of_pos_right _ hB3
      omega
    have htm : mulTimeBound M ((natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length) ≤ Tm :=
      mulTimeBound_mono M hsz
    have hsm : mulTimeBound M ((natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length) * maxPushCount M.tm ≤ Sm :=
      Nat.mul_le_mul_right _ htm
    have ht1 : mulTimeBound M ((natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length) +
        (natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length + 1 ≤ 3 * (Tm + W) := by omega
    have hs1 : mulTimeBound M ((natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length) * maxPushCount M.tm +
        (natEnc (Q + Q)).length + (natEnc (d + d + d - 2)).length + 1 ≤ 3 * (Sm + W) := by omega
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cm ht1) (by calc _ = (3 * Cm) * (Tm + W) := by ring
        _ ≤ (3 * C0) * (Tm + W) := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * C0 * (Tm + W) := by ring)),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cm hs1) (by calc _ = (3 * Cm) * (Sm + W) := by ring
        _ ≤ (3 * C0) * (Sm + W) := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * C0 * (Sm + W) := by ring))⟩
  have ⟨hLen_t, hLen_s⟩ := tm_comp_ts (TM2Spec.pair m2Q m3D2) (tmNatMul M) inp hLp_t hLp_s
    hMulLen_ts.1 hMulLen_ts.2 hInL hLp_o hLenL
  have hZ0_t : mZero.timeOf inp ≤ 170 * S := by dsimp only [mZero, eIn]; rw [tm2Spec_const_timeOf]; omega
  have hZ0_s : mZero.spaceOf inp ≤ 90 * S := by dsimp only [mZero, eIn]; rw [tm2Spec_const_spaceOf]; simp [natEnc_length]; omega
  have ⟨hLP_t, hLP_s, hLP_o⟩ := tm_pair_ts mLen mProd inp hLen_t hLen_s hProd_t hProd_s hInL hLenL hProdEnc
  have ⟨h0LP_t, h0LP_s, h0LP_o⟩ := tm_pair_ts mZero (TM2Spec.pair mLen mProd) inp hZ0_t hZ0_s hLP_t hLP_s hInL (by simp [natEnc_length] : _ ≤ 1) hLP_o
  have hSl_ts : (tmListSlice fxComplexEnc).timeOf (0, ((Q + Q) * (d + d + d - 2), prod)) ≤ 2000 * S ∧
      (tmListSlice fxComplexEnc).spaceOf (0, ((Q + Q) * (d + d + d - 2), prod)) ≤ 400 * S := by
    have ht := tmListSlice_timeOf_le fxComplexEnc (0, ((Q + Q) * (d + d + d - 2), prod))
    have hs := tmListSlice_spaceOf_le fxComplexEnc (0, ((Q + Q) * (d + d + d - 2), prod))
    have h0L : (natEnc 0).length = 0 := by simp [natEnc_length]
    have hlen_le_S : (Q + Q) * (d + d + d - 2) ≤ 8 * S := by
      rw [hLenEq]
      have : 3 * d - 2 ≤ 4 * d := by omega
      have h1 : 2 * Q * (3 * d - 2) ≤ 8 * (Q * d) := by
        calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ this
          _ = 8 * (Q * d) := by ring
      have h2 : Q * d ≤ S := by
        calc Q * d = Q * d * 1 := (Nat.mul_one _).symm
          _ ≤ Q * d * W := Nat.mul_le_mul_left _ (by omega)
      omega
    dsimp only at ht hs; rw [h0L] at ht hs
    exact ⟨by omega, by omega⟩
  have hOutR : (listBitEnc fxComplexEnc ((prod.drop 0).take ((Q + Q) * (d + d + d - 2)))).length ≤ 32 * S := by
    rw [List.drop_zero, hLenEq]; exact hResEnc
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mZero (TM2Spec.pair mLen mProd)) (tmListSlice fxComplexEnc) inp
    h0LP_t h0LP_s hSl_ts.1 hSl_ts.2 hInL h0LP_o hOutR
  -- Collapse coefficients!
  unfold tmDyadicBlockMul
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [tmSpecCongr]
    exact le_trans hAll_t (by change _ ≤ 10 ^ 8 * C0 * (Tm + S); omega)
  · dsimp only [tmSpecCongr]
    exact le_trans hAll_s (by change _ ≤ 10 ^ 8 * C0 * (Sm + S); omega)
  · unfold dyadicBlockMulFn; exact hResLen
  · intro z hz; unfold dyadicBlockMulFn at hz; exact hPM.2.2.2 z (List.mem_of_mem_take hz)

attribute [irreducible] tmDyadicBlockMul

/-! ## Section 4: Linear-in-`h` Level Pass (`dyadicLevelPassFastFn` & `tmDyadicLevelPassFast M`) -/

/-- Type alias for a block-triple `(uSlice, (v0Slice, v1Slice))` of half-width `d`. -/
abbrev DyadicTriple := List (List FxComplex) × (List (List FxComplex) × List (List FxComplex))
abbrev dyadicTripleEnc : DyadicTriple → List Bool :=
  pairBitEnc fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)

/-- Context for mapping `dyadicBlockMulFn` + `tailPad` zeros over a list of `DyadicTriple`s:
`(((B, B3), (Q, d)), tailPad)`. -/
abbrev DyadicBlkMapCtx := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ
abbrev dyadicBlkMapCtxEnc : DyadicBlkMapCtx → List Bool := pairBitEnc (pairBitEnc nat2Enc nat2Enc) natEnc

def dyadicBlkMapStep (ctx : DyadicBlkMapCtx) (tr : DyadicTriple) : List FxComplex :=
  dyadicBlockMulFn ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 tr.1 tr.2.1 tr.2.2 ++
    List.replicate ctx.2 (0, 0)

/-- Fast linear-in-`h` level pass: chunks `(U_list, V0_list, V1_list)` ONCE into `2^(ℓ+1)` chunks
of length `d = 2^(e - 1 - ℓ)`, selects odd chunks of `U` and even chunks of `V0, V1`, pairs them
into `2^ℓ` triples, and evaluates Pass 0 and Pass 1 without ever re-slicing `U_list`! -/
def dyadicLevelPassFastFn (B B3 Q e : ℕ)
    (U_list V0_list V1_list : List (List FxComplex)) (ℓ : ℕ) : List FxComplex :=
  let h := 1 * 2 ^ e
  let d := 1 * 2 ^ (e - 1 - ℓ)
  let twoL1 := 1 * 2 ^ (ℓ + 1)
  let uCh := chunkExactFast twoL1 d U_list
  let v0Ch := chunkExactFast twoL1 d V0_list
  let v1Ch := chunkExactFast twoL1 d V1_list
  let uBlks := takeParity false uCh
  let v0Blks := takeParity true v0Ch
  let v1Blks := takeParity true v1Ch
  let triples := uBlks.zip (v0Blks.zip v1Blks)
  if ℓ = 0 then
    let ctx : DyadicBlkMapCtx := (((B, B3), (Q, d)), 0)
    let body := (listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx triples).flatten
    List.replicate (2 * Q * d) (0, 0) ++ body ++ List.replicate (4 * Q) (0, 0)
  else
    let gapPad := 2 * Q * (d + 2)
    let ctx : DyadicBlkMapCtx := (((B, B3), (Q, d)), gapPad)
    let evenTr := takeParity true triples
    let oddTr := takeParity false triples
    let body0 := (listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx evenTr).flatten
    let body1 := (listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx oddTr).flatten
    let pass0 := List.replicate (2 * Q * d) (0, 0) ++ body0 ++ List.replicate (2 * Q * (h - d)) (0, 0)
    let pass1 := List.replicate (2 * Q * (3 * d)) (0, 0) ++ body1 ++ List.replicate (2 * Q * (h - 3 * d)) (0, 0)
    fxAddLists (pass0, pass1)

/-- Extensional equality: `dyadicLevelPassFastFn = dyadicLevelPassFn` on valid inputs! -/
theorem dyadicLevelPassFastFn_eq (B B3 Q e : ℕ)
    (U_list V0_list V1_list : List (List FxComplex))
    (hU : U_list.length = 2 ^ e) (hV0 : V0_list.length = 2 ^ e) (hV1 : V1_list.length = 2 ^ e)
    (ℓ : ℕ) (hℓ : ℓ < e) :
    dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ =
      dyadicLevelPassFn B B3 Q e U_list V0_list V1_list ℓ := by
  unfold dyadicLevelPassFastFn dyadicLevelPassFn
  simp only [one_mul]
  set d := 2 ^ (e - 1 - ℓ)
  set twoL1 := 2 ^ (ℓ + 1)
  have hmul : twoL1 * d = 2 ^ e := by
    dsimp only [twoL1, d]
    have : 2 ^ (ℓ + 1) * 2 ^ (e - 1 - ℓ) = 2 ^ (ℓ + 1 + (e - 1 - ℓ)) := (pow_add 2 _ _).symm
    rw [this]; congr 1; omega
  have huCh_eq : chunkExactFast twoL1 d U_list = chunkExact twoL1 d U_list :=
    chunkExactFast_eq_chunkExact _ (by rw [hU, hmul])
  have hv0Ch_eq : chunkExactFast twoL1 d V0_list = chunkExact twoL1 d V0_list :=
    chunkExactFast_eq_chunkExact _ (by rw [hV0, hmul])
  have hv1Ch_eq : chunkExactFast twoL1 d V1_list = chunkExact twoL1 d V1_list :=
    chunkExactFast_eq_chunkExact _ (by rw [hV1, hmul])
  rw [huCh_eq, hv0Ch_eq, hv1Ch_eq]
  have h2pow : twoL1 = 2 * 2 ^ ℓ := by dsimp only [twoL1]; rw [pow_succ]; ring
  have huP := takeParity_spec ([] : List (List FxComplex)) (chunkExact twoL1 d U_list) (2 ^ ℓ)
    (by simp [chunkExact, h2pow])
  have hv0P := takeParity_spec ([] : List (List FxComplex)) (chunkExact twoL1 d V0_list) (2 ^ ℓ)
    (by simp [chunkExact, h2pow])
  have hv1P := takeParity_spec ([] : List (List FxComplex)) (chunkExact twoL1 d V1_list) (2 ^ ℓ)
    (by simp [chunkExact, h2pow])
  set triples := (takeParity false (chunkExact twoL1 d U_list)).zip
    ((takeParity true (chunkExact twoL1 d V0_list)).zip (takeParity true (chunkExact twoL1 d V1_list)))
  have htr_len : triples.length = 2 ^ ℓ := by simp [triples, huP.2.1, hv0P.1, hv1P.1]
  have htr_get : ∀ b < 2 ^ ℓ, triples.getD b ([], ([], [])) =
      ((U_list.drop ((2 * b + 1) * d)).take d,
       ((V0_list.drop ((2 * b + 1) * d - d)).take d,
        (V1_list.drop ((2 * b + 1) * d - d)).take d)) := by
    intro b hb
    have hb_tr : b < triples.length := by rw [htr_len]; exact hb
    have hb_v : b < ((takeParity true (chunkExact twoL1 d V0_list)).zip (takeParity true (chunkExact twoL1 d V1_list))).length := by
      simp [hv0P.1, hv1P.1, hb]
    have hget_tr : triples.getD b ([], ([], [])) =
        ((takeParity false (chunkExact twoL1 d U_list)).getD b [],
         ((takeParity true (chunkExact twoL1 d V0_list)).getD b [],
          (takeParity true (chunkExact twoL1 d V1_list)).getD b [])) := by
      have h1 : b < (takeParity false (chunkExact twoL1 d U_list)).length := by rw [huP.2.1]; exact hb
      have h2 : b < (takeParity true (chunkExact twoL1 d V0_list)).length := by rw [hv0P.1]; exact hb
      have h3 : b < (takeParity true (chunkExact twoL1 d V1_list)).length := by rw [hv1P.1]; exact hb
      rw [List.getD_eq_getElem _ _ hb_tr, List.getD_eq_getElem _ _ h1,
          List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3]
      simp [triples]
    rw [hget_tr, huP.2.2.2 b hb, hv0P.2.2.1 b hb, hv1P.2.2.1 b hb]
    have hsub_d : (2 * b + 1) * d - d = 2 * b * d := by
      have : (2 * b + 1) * d = 2 * b * d + d := by ring
      omega
    rw [hsub_d]
    have hlt1 : 2 * b + 1 < twoL1 := by omega
    have hlt0 : 2 * b < twoL1 := by omega
    simp [chunkExact, List.getD_eq_getElem?_getD, hlt1, hlt0]
  have hscan_eq : ∀ (ctx : DyadicBlkMapCtx) (ts : List DyadicTriple),
      (listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx ts).flatten =
        (ts.map (dyadicBlkMapStep ctx)).flatten := by
    intro ctx ts; rw [listScanMap_constState_eq (g := fun c tr => dyadicBlkMapStep c tr)]
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; simp only [↓reduceIte, hscan_eq]
    have htr1 : triples = [triples.getD 0 ([], ([], []))] := by
      rcases hte : triples with _ | ⟨x, rest⟩
      · rw [hte] at htr_len; simp at htr_len
      · rw [hte] at htr_len
        have : rest = [] := by simpa using htr_len
        subst this; rfl
    rw [htr1, htr_get 0 (by simp)]
    simp [dyadicBlkMapStep, dyadicBlockAt]
  · simp only [hℓ0, ↓reduceIte, hscan_eq]
    have hpow_half : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hevP := takeParity_spec (([], ([], [])) : DyadicTriple) triples (2 ^ (ℓ - 1)) (by rw [htr_len, hpow_half])
    have hev_eq : (takeParity true triples).map (dyadicBlkMapStep (((B, B3), (Q, d)), 2 * Q * (d + 2))) =
        (List.range (2 ^ (ℓ - 1))).map fun m => dyadicBlockAt B B3 Q d (2 * Q * (d + 2)) U_list V0_list V1_list (2 * m) := by
      refine List.ext_getElem (by simp [hevP.1]) fun m hm1 hm2 => ?_
      have hm : m < 2 ^ (ℓ - 1) := by simp at hm2; exact hm2
      have h1 : ((takeParity true triples).map (dyadicBlkMapStep (((B, B3), (Q, d)), 2 * Q * (d + 2))))[m]'hm1 =
          dyadicBlkMapStep (((B, B3), (Q, d)), 2 * Q * (d + 2)) ((takeParity true triples).getD m ([], ([], []))) := by
        simp [List.getD_eq_getElem?_getD, hevP.1, hm]
      rw [h1, hevP.2.2.1 m hm, htr_get (2 * m) (by omega)]
      simp [dyadicBlkMapStep, dyadicBlockAt]
    have hodd_eq : (takeParity false triples).map (dyadicBlkMapStep (((B, B3), (Q, d)), 2 * Q * (d + 2))) =
        (List.range (2 ^ (ℓ - 1))).map fun m => dyadicBlockAt B B3 Q d (2 * Q * (d + 2)) U_list V0_list V1_list (2 * m + 1) := by
      refine List.ext_getElem (by simp [hevP.2.1]) fun m hm1 hm2 => ?_
      have hm : m < 2 ^ (ℓ - 1) := by simp at hm2; exact hm2
      have h1 : ((takeParity false triples).map (dyadicBlkMapStep (((B, B3), (Q, d)), 2 * Q * (d + 2))))[m]'hm1 =
          dyadicBlkMapStep (((B, B3), (Q, d)), 2 * Q * (d + 2)) ((takeParity false triples).getD m ([], ([], []))) := by
        simp [List.getD_eq_getElem?_getD, hevP.2.1, hm]
      rw [h1, hevP.2.2.2 m hm, htr_get (2 * m + 1) (by omega)]
      simp [dyadicBlkMapStep, dyadicBlockAt]
    rw [hev_eq, hodd_eq]

/-- `TM2Spec` for `dyadicBlkMapStep` with constant context `ctx`. -/
private noncomputable def tmDyadicBlkMapStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc dyadicBlkMapCtxEnc dyadicTripleEnc)
      (pairBitEnc dyadicBlkMapCtxEnc (listBitEnc fxComplexEnc))
      (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) :=
  let eIn := pairBitEnc dyadicBlkMapCtxEnc dyadicTripleEnc
  let mCtx := TM2Spec.fst dyadicBlkMapCtxEnc dyadicTripleEnc
  let mTr := TM2Spec.snd dyadicBlkMapCtxEnc dyadicTripleEnc
  let mHdr := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc)
  let mPad := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc)
  let mMul := TM2Spec.comp (TM2Spec.pair mHdr mTr) (tmDyadicBlockMul M)
  let mZ0 := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mZeros := TM2Spec.comp (TM2Spec.pair mPad mZ0) (tmReplicate fxComplexEnc)
  let mOut := TM2Spec.comp (TM2Spec.pair mMul mZeros) (tmListAppend fxComplexEnc)
  tmSpecCongr (TM2Spec.pair mCtx mOut) (fun _ => rfl)

private lemma tmDyadicBlkMapStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q d tailPad : ℕ) (tr : DyadicTriple) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ d → tailPad ≤ 8 * Q * d →
      B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * d)).length + 100 ≤ W →
      tr.1.length = d → tr.2.1.length = d → tr.2.2.length = d →
      (∀ p ∈ tr.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ tr.2.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ tr.2.2, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let ctx : DyadicBlkMapCtx := (((B, B3), (Q, d)), tailPad)
      let res := dyadicBlkMapStep ctx tr
      (tmDyadicBlkMapStep M).timeOf (ctx, tr) ≤ C * (mulTimeBound M (8 * Q * d * B3) + Q * d * W) ∧
      (tmDyadicBlkMapStep M).spaceOf (ctx, tr) ≤ C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm + Q * d * W) ∧
      (listBitEnc fxComplexEnc res).length ≤ 50 * Q * d * W ∧
      (∀ z ∈ res, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧ (fxComplexEnc z).length ≤ 6 * B3 + 52) := by
  obtain ⟨Cbm, hCbm⟩ := tmDyadicBlockMul_bounds M
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend fxComplexEnc
  set C0 := Cbm + Crep + Capp + 20
  refine ⟨10 ^ 6 * C0, fun B B3 Q d tailPad tr W hB3 hQ hd hPadLe hW huL hv0L hv1L hu_ok hv0_ok hv1_ok => ?_⟩
  set ctx : DyadicBlkMapCtx := (((B, B3), (Q, d)), tailPad)
  set S := Q * d * W
  set Tm := mulTimeBound M (8 * Q * d * B3)
  set Sm := Tm * maxPushCount M.tm
  have hW20 : 20 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ Q * d := Nat.mul_pos hQ hd
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (Q * d) * W := Nat.mul_le_mul_right W this
      _ = S := by dsimp only [S]
  have h1_S : 1 ≤ S := Nat.mul_pos (Nat.mul_pos hQ hd) (by omega)
  have hPadEnc : (natEnc tailPad).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hPadLe) (by rw [← natEnc_length]; omega)
  have hHdrL : (pairBitEnc nat2Enc nat2Enc ((B, B3), (Q, d))).length ≤ 10 * W + 10 := by
    have hQL : (natEnc Q).length ≤ W := by
      rw [natEnc_length]; exact le_trans (Nat.size_le_size (by nlinarith only [hQ, hd] : Q ≤ 8 * Q * d)) (by rw [← natEnc_length]; omega)
    have hDL : (natEnc d).length ≤ W := by
      rw [natEnc_length]; exact le_trans (Nat.size_le_size (by nlinarith only [hQ, hd] : d ≤ 8 * Q * d)) (by rw [← natEnc_length]; omega)
    rw [pairBitEnc_length]; dsimp only; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  have hCtxL : (dyadicBlkMapCtxEnc ctx).length ≤ 25 * W := by
    dsimp only [dyadicBlkMapCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only; omega
  have hSlEnc : ∀ (sl : List (List FxComplex)), sl.length = d →
      (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc sl).length ≤ 9 * S := by
    intro sl hsl hok
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := sl) (W := 4 * (Q * W)) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * (Q * W) := by ring
    rw [hsl] at h0; have : 2 ≤ Q * W := by nlinarith only [hQ, hW20]
    calc _ ≤ d * (9 * (Q * W)) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S]; ring
  have hTrL : (dyadicTripleEnc tr).length ≤ 50 * S := by
    dsimp only [dyadicTripleEnc]; rw [pairBitEnc_length, pairBitEnc_length]
    have h1 := hSlEnc tr.1 huL hu_ok; have h2 := hSlEnc tr.2.1 hv0L hv0_ok; have h3 := hSlEnc tr.2.2 hv1L hv1_ok; omega
  have hInL : (pairBitEnc dyadicBlkMapCtxEnc dyadicTripleEnc (ctx, tr)).length ≤ 110 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hBM := hCbm B B3 Q d tr.1 tr.2.1 tr.2.2 W hB3 hQ hd hW huL hv0L hv1L hu_ok hv0_ok hv1_ok
  dsimp only at hBM
  set mulRes := dyadicBlockMulFn B B3 Q d tr.1 tr.2.1 tr.2.2
  have hMulEnc : (listBitEnc fxComplexEnc mulRes).length ≤ 32 * S := by
    have h0 := listBitEnc_fxComplex_le (xs := mulRes) (W := W) (fun z hz => le_trans (hBM.2.2.2 z hz).2.2 (by omega))
    rw [hBM.2.2.1] at h0
    have : 3 * d - 2 ≤ 4 * d := by omega
    calc _ ≤ (2 * Q * (4 * d)) * (4 * W) := le_trans h0 (Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega))
      _ = 32 * S := by dsimp only [S]; ring
  have hZerosEnc : (listBitEnc fxComplexEnc (List.replicate tailPad (0, 0))).length ≤ 12 * S := by
    have h0 := listBitEnc_fxComplex_le (xs := List.replicate tailPad (0, 0)) (W := 5)
      (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0
    have : tailPad * 12 ≤ 12 * S := by
      calc tailPad * 12 ≤ (8 * Q * d) * 12 := Nat.mul_le_mul_right 12 hPadLe
        _ = (Q * d) * (12 * 8) := by ring
        _ ≤ (Q * d) * (12 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 12 * S := by dsimp only [S]; ring
    exact le_trans h0 this
  have hOutEnc : (listBitEnc fxComplexEnc (dyadicBlkMapStep ctx tr)).length ≤ 50 * S := by
    unfold dyadicBlkMapStep; rw [listBitEnc_append, List.length_append]
    dsimp only [ctx, mulRes] at hMulEnc ⊢; omega
  -- Sub-machine bounds:
  let eIn := pairBitEnc dyadicBlkMapCtxEnc dyadicTripleEnc
  let a := (ctx, tr)
  let mCtx := TM2Spec.fst dyadicBlkMapCtxEnc dyadicTripleEnc
  let mTr := TM2Spec.snd dyadicBlkMapCtxEnc dyadicTripleEnc
  let mHdr := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc)
  let mPad := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc)
  let mMul := TM2Spec.comp (TM2Spec.pair mHdr mTr) (tmDyadicBlockMul M)
  let mZ0 := TM2Spec.const eIn fxComplexEnc (0, 0)
  let mZeros := TM2Spec.comp (TM2Spec.pair mPad mZ0) (tmReplicate fxComplexEnc)
  let mOut := TM2Spec.comp (TM2Spec.pair mMul mZeros) (tmListAppend fxComplexEnc)
  have hCtx_t : mCtx.timeOf a ≤ 500 * S := le_trans (fst_timeOf_le _ _ _) (by dsimp only [a]; omega)
  have hCtx_s : mCtx.spaceOf a ≤ 250 * S := le_trans (fst_spaceOf_le _ _ _) (by dsimp only [a]; omega)
  have hTr_t : mTr.timeOf a ≤ 500 * S := le_trans (snd_timeOf_le _ _ _) (by dsimp only [a]; omega)
  have hTr_s : mTr.spaceOf a ≤ 350 * S := le_trans (snd_spaceOf_le _ _ _) (by dsimp only [a]; omega)
  have ⟨hHdr_t, hHdr_s⟩ := tm_comp_ts mCtx (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) natEnc) a hCtx_t hCtx_s
    (le_trans (fst_timeOf_le (pairBitEnc nat2Enc nat2Enc) natEnc ctx) (by dsimp only [dyadicBlkMapCtxEnc] at hCtxL; omega) : _ ≤ 120 * W)
    (le_trans (fst_spaceOf_le (pairBitEnc nat2Enc nat2Enc) natEnc ctx) (by dsimp only [dyadicBlkMapCtxEnc] at hCtxL; omega) : _ ≤ 80 * W) hInL hCtxL hHdrL
  have ⟨hPad_t, hPad_s⟩ := tm_comp_ts mCtx (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) natEnc) a hCtx_t hCtx_s
    (le_trans (snd_timeOf_le (pairBitEnc nat2Enc nat2Enc) natEnc ctx) (by dsimp only [dyadicBlkMapCtxEnc] at hCtxL; omega) : _ ≤ 120 * W)
    (le_trans (snd_spaceOf_le (pairBitEnc nat2Enc nat2Enc) natEnc ctx) (by dsimp only [dyadicBlkMapCtxEnc] at hCtxL; omega) : _ ≤ 80 * W) hInL hCtxL hPadEnc
  have ⟨hHT_t, hHT_s, hHT_o⟩ := tm_pair_ts mHdr mTr a hHdr_t hHdr_s hTr_t hTr_s hInL hHdrL hTrL
  have hBM1 : (tmDyadicBlockMul M).timeOf (((B, B3), (Q, d)), tr) ≤ Cbm * (Tm + S) := hBM.1
  have hBM2 : (tmDyadicBlockMul M).spaceOf (((B, B3), (Q, d)), tr) ≤ Cbm * (Sm + S) := hBM.2.1
  have ⟨hMul_t, hMul_s⟩ := tm_comp_ts (TM2Spec.pair mHdr mTr) (tmDyadicBlockMul M) a hHT_t hHT_s hBM1 hBM2 hInL hHT_o hMulEnc
  have hZ0_t : mZ0.timeOf a ≤ 250 * S := by dsimp only [mZ0, eIn, a]; rw [tm2Spec_const_timeOf]; omega
  have hZ0_s : mZ0.spaceOf a ≤ 130 * S := by dsimp only [mZ0, eIn, a]; rw [tm2Spec_const_spaceOf, fxComplexEnc_zero_len]; omega
  have ⟨hPZ_t, hPZ_s, hPZ_o⟩ := tm_pair_ts mPad mZ0 a hPad_t hPad_s hZ0_t hZ0_s hInL hPadEnc (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have hRep_ts : (tmReplicate fxComplexEnc).timeOf (tailPad, (0, 0)) ≤ 18 * C0 * S ∧
      (tmReplicate fxComplexEnc).spaceOf (tailPad, (0, 0)) ≤ 18 * C0 * S := by
    have h0 := hCrep (tailPad, (0, 0)) trivial
    have h1 : (tailPad + 1) * ((natEnc tailPad).length + (fxComplexEnc (0, 0)).length + 1) ≤ 18 * S := by
      rw [fxComplexEnc_zero_len]
      have ha : tailPad + 1 ≤ 9 * (Q * d) := by nlinarith only [hQ, hd, hPadLe]
      have hb : (natEnc tailPad).length + 5 + 1 ≤ 2 * W := by omega
      calc _ ≤ (9 * (Q * d)) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 18 * S := by dsimp only [S]; ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Crep h1) (by calc _ = (18 * Crep) * S := by ring
        _ ≤ (18 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 18 * C0 * S := by ring)),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) (by calc _ = (18 * Crep) * S := by ring
        _ ≤ (18 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 18 * C0 * S := by ring))⟩
  have ⟨hZeros_t, hZeros_s⟩ := tm_comp_ts (TM2Spec.pair mPad mZ0) (tmReplicate fxComplexEnc) a hPZ_t hPZ_s hRep_ts.1 hRep_ts.2 hInL hPZ_o hZerosEnc
  have ⟨hMZ_t, hMZ_s, hMZ_o⟩ := tm_pair_ts mMul mZeros a hMul_t hMul_s hZeros_t hZeros_s hInL hMulEnc hZerosEnc
  have hApp_ts : (tmListAppend fxComplexEnc).timeOf (mulRes, List.replicate tailPad (0, 0)) ≤ 80 * C0 * S ∧
      (tmListAppend fxComplexEnc).spaceOf (mulRes, List.replicate tailPad (0, 0)) ≤ 80 * C0 * S := by
    have h0 := hCapp (mulRes, List.replicate tailPad (0, 0)) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (mulRes, List.replicate tailPad (0, 0))).length + 1 ≤ 80 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) (by calc _ = (80 * Capp) * S := by ring
        _ ≤ (80 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 80 * C0 * S := by ring)),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) (by calc _ = (80 * Capp) * S := by ring
        _ ≤ (80 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 80 * C0 * S := by ring))⟩
  have ⟨hOut_t, hOut_s⟩ := tm_comp_ts (TM2Spec.pair mMul mZeros) (tmListAppend fxComplexEnc) a hMZ_t hMZ_s hApp_ts.1 hApp_ts.2 hInL hMZ_o hOutEnc
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mOut a hCtx_t hCtx_s hOut_t hOut_s hInL hCtxL hOutEnc
  have hS_C0 : S ≤ C0 * S := Nat.le_mul_of_pos_left _ (by omega)
  have hBM_t' : Cbm * (Tm + S) ≤ C0 * Tm + C0 * S := by
    calc Cbm * (Tm + S) = Cbm * Tm + Cbm * S := by ring
      _ ≤ C0 * Tm + C0 * S := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have hBM_s' : Cbm * (Sm + S) ≤ C0 * Sm + C0 * S := by
    calc Cbm * (Sm + S) = Cbm * Sm + Cbm * S := by ring
      _ ≤ C0 * Sm + C0 * S := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have hE1 : 18 * C0 * S = 18 * (C0 * S) := by ring
  have hE2 : 80 * C0 * S = 80 * (C0 * S) := by ring
  unfold tmDyadicBlkMapStep
  refine ⟨?_, ?_, by convert hOutEnc using 1; dsimp only [S]; ring, ?_⟩
  · dsimp only [tmSpecCongr]
    change (TM2Spec.pair mCtx mOut).timeOf a ≤ 10 ^ 6 * C0 * (Tm + S)
    have : 10 ^ 6 * C0 * (Tm + S) = 10 ^ 6 * (C0 * Tm) + 10 ^ 6 * (C0 * S) := by ring
    omega
  · dsimp only [tmSpecCongr]
    change (TM2Spec.pair mCtx mOut).spaceOf a ≤ 10 ^ 6 * C0 * (Sm + S)
    have : 10 ^ 6 * C0 * (Sm + S) = 10 ^ 6 * (C0 * Sm) + 10 ^ 6 * (C0 * S) := by ring
    omega
  · intro z hz; unfold dyadicBlkMapStep at hz; dsimp only [ctx] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hBM.2.2.2 z h1
    · rw [List.eq_of_mem_replicate h2]; refine ⟨by positivity, by positivity, by rw [fxComplexEnc_zero_len]; omega⟩

attribute [irreducible] tmDyadicBlkMapStep

/-- Context for `tmDyadicLevelPassFast`: `((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)`. -/
abbrev DyadicLevelCtx :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List FxComplex) × (List (List FxComplex) × List (List FxComplex)))
abbrev dyadicLevelCtxEnc : DyadicLevelCtx → List Bool := dyadicBlockMulInEnc
abbrev DyadicLevelIn := DyadicLevelCtx × ℕ
abbrev dyadicLevelInEnc : DyadicLevelIn → List Bool := pairBitEnc dyadicLevelCtxEnc natEnc

-- Module-level sub-machines for `tmDyadicLevelPassFast` (keeps `isDefEq` instant!)
private noncomputable def dlCtx : TM2Spec dyadicLevelInEnc dyadicLevelCtxEnc Prod.fst :=
  TM2Spec.fst dyadicLevelCtxEnc natEnc
private noncomputable def dlL : TM2Spec dyadicLevelInEnc natEnc Prod.snd :=
  TM2Spec.snd dyadicLevelCtxEnc natEnc
private noncomputable def dlHdr : TM2Spec dyadicLevelInEnc (pairBitEnc nat2Enc nat2Enc) (fun p => p.1.1) :=
  TM2Spec.comp dlCtx (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc)
private noncomputable def dlData : TM2Spec dyadicLevelInEnc dyadicTripleEnc (fun p => p.1.2) :=
  TM2Spec.comp dlCtx (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc)
private noncomputable def dlBB3 : TM2Spec dyadicLevelInEnc nat2Enc (fun p => p.1.1.1) :=
  TM2Spec.comp dlHdr (TM2Spec.fst nat2Enc nat2Enc)
private noncomputable def dlQe : TM2Spec dyadicLevelInEnc nat2Enc (fun p => p.1.1.2) :=
  TM2Spec.comp dlHdr (TM2Spec.snd nat2Enc nat2Enc)
private noncomputable def dlQ : TM2Spec dyadicLevelInEnc natEnc (fun p => p.1.1.2.1) :=
  TM2Spec.comp dlQe (TM2Spec.fst natEnc natEnc)
private noncomputable def dlE : TM2Spec dyadicLevelInEnc natEnc (fun p => p.1.1.2.2) :=
  TM2Spec.comp dlQe (TM2Spec.snd natEnc natEnc)
private noncomputable def dlU : TM2Spec dyadicLevelInEnc fxListListEnc (fun p => p.1.2.1) :=
  TM2Spec.comp dlData (TM2Spec.fst fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
private noncomputable def dlV01 : TM2Spec dyadicLevelInEnc (pairBitEnc fxListListEnc fxListListEnc) (fun p => p.1.2.2) :=
  TM2Spec.comp dlData (TM2Spec.snd fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))
private noncomputable def dlV0 : TM2Spec dyadicLevelInEnc fxListListEnc (fun p => p.1.2.2.1) :=
  TM2Spec.comp dlV01 (TM2Spec.fst fxListListEnc fxListListEnc)
private noncomputable def dlV1 : TM2Spec dyadicLevelInEnc fxListListEnc (fun p => p.1.2.2.2) :=
  TM2Spec.comp dlV01 (TM2Spec.snd fxListListEnc fxListListEnc)
private noncomputable def dlOne : TM2Spec dyadicLevelInEnc natEnc (fun _ => 1) :=
  TM2Spec.const dyadicLevelInEnc natEnc 1
private noncomputable def dlH : TM2Spec dyadicLevelInEnc natEnc (fun p => 1 * 2 ^ p.1.1.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatShiftL) (fun _ => rfl)
private noncomputable def dlD : TM2Spec dyadicLevelInEnc natEnc (fun p => 1 * 2 ^ (p.1.1.2.2 - 1 - p.2)) :=
  let mE1 := TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatSub
  let mExp := TM2Spec.comp (TM2Spec.pair mE1 dlL) tmNatSub
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mExp dlOne) tmNatShiftL) (fun _ => rfl)
private noncomputable def dlTwoL1 : TM2Spec dyadicLevelInEnc natEnc (fun p => 1 * 2 ^ (p.2 + 1)) :=
  let mL1 := TM2Spec.comp (TM2Spec.pair dlL dlOne) tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mL1 dlOne) tmNatShiftL) (fun _ => rfl)

private noncomputable def dlTriples
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicLevelInEnc (listBitEnc dyadicTripleEnc)
      (fun p =>
        let d := 1 * 2 ^ (p.1.1.2.2 - 1 - p.2)
        let twoL1 := 1 * 2 ^ (p.2 + 1)
        let uBlks := takeParity false (chunkExactFast twoL1 d p.1.2.1)
        let v0Blks := takeParity true (chunkExactFast twoL1 d p.1.2.2.1)
        let v1Blks := takeParity true (chunkExactFast twoL1 d p.1.2.2.2)
        uBlks.zip (v0Blks.zip v1Blks)) :=
  let mPairLD := TM2Spec.pair dlTwoL1 dlD
  let mUCh := TM2Spec.comp (TM2Spec.pair mPairLD dlU) (tmListChunkFast (listBitEnc fxComplexEnc) M)
  let mV0Ch := TM2Spec.comp (TM2Spec.pair mPairLD dlV0) (tmListChunkFast (listBitEnc fxComplexEnc) M)
  let mV1Ch := TM2Spec.comp (TM2Spec.pair mPairLD dlV1) (tmListChunkFast (listBitEnc fxComplexEnc) M)
  let mF := TM2Spec.const dyadicLevelInEnc boolBitEnc false
  let mT := TM2Spec.const dyadicLevelInEnc boolBitEnc true
  let mUBlks := TM2Spec.comp (TM2Spec.pair mF mUCh) (tmTakeParity fxListListEnc)
  let mV0Blks := TM2Spec.comp (TM2Spec.pair mT mV0Ch) (tmTakeParity fxListListEnc)
  let mV1Blks := TM2Spec.comp (TM2Spec.pair mT mV1Ch) (tmTakeParity fxListListEnc)
  let mV01Blks := TM2Spec.comp (TM2Spec.pair mV0Blks mV1Blks) (tmZipList fxListListEnc fxListListEnc)
  TM2Spec.comp (TM2Spec.pair mUBlks mV01Blks) (tmZipList fxListListEnc (pairBitEnc fxListListEnc fxListListEnc))

private noncomputable def dlExpD : TM2Spec dyadicLevelInEnc natEnc (fun p => p.1.1.2.2 - 1 - p.2) :=
  let mE1 := TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatSub
  TM2Spec.comp (TM2Spec.pair mE1 dlL) tmNatSub

private noncomputable def dl2QD : TM2Spec dyadicLevelInEnc natEnc (fun p => 2 * p.1.1.2.1 * (1 * 2 ^ (p.1.1.2.2 - 1 - p.2))) :=
  let mExp1 := TM2Spec.comp (TM2Spec.pair dlExpD dlOne) tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mExp1 dlQ) tmNatShiftL) (fun p => by
    dsimp only; rw [pow_succ]; ring)

private noncomputable def dl4Q : TM2Spec dyadicLevelInEnc natEnc (fun p => 4 * p.1.1.2.1) :=
  let m2 := TM2Spec.const dyadicLevelInEnc natEnc 2
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair m2 dlQ) tmNatShiftL) (fun p => by
    dsimp only; ring)

private noncomputable def dl2QH : TM2Spec dyadicLevelInEnc natEnc (fun p => 2 * p.1.1.2.1 * (1 * 2 ^ p.1.1.2.2)) :=
  let mE1 := TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mE1 dlQ) tmNatShiftL) (fun p => by
    dsimp only; rw [pow_succ]; ring)

private noncomputable def dl2Q3D : TM2Spec dyadicLevelInEnc natEnc (fun p => 2 * p.1.1.2.1 * (3 * (1 * 2 ^ (p.1.1.2.2 - 1 - p.2)))) :=
  let m2 := TM2Spec.const dyadicLevelInEnc natEnc 2
  let mExp2 := TM2Spec.comp (TM2Spec.pair dlExpD m2) tmNatAdd
  let m4QD := TM2Spec.comp (TM2Spec.pair mExp2 dlQ) tmNatShiftL
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair dl2QD m4QD) tmNatAdd) (fun p => by
    dsimp only; rw [pow_add]; ring)

private noncomputable def dlBranch0
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicLevelInEnc (listBitEnc fxComplexEnc)
      (fun p =>
        let B := p.1.1.1.1; let B3 := p.1.1.1.2; let Q := p.1.1.2.1; let e := p.1.1.2.2; let ℓ := p.2
        let d := 1 * 2 ^ (e - 1 - ℓ); let twoL1 := 1 * 2 ^ (ℓ + 1)
        let triples := (takeParity false (chunkExactFast twoL1 d p.1.2.1)).zip
          ((takeParity true (chunkExactFast twoL1 d p.1.2.2.1)).zip (takeParity true (chunkExactFast twoL1 d p.1.2.2.2)))
        let ctx : DyadicBlkMapCtx := (((B, B3), (Q, d)), 0)
        let body := (listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx triples).flatten
        List.replicate (2 * Q * d) (0, 0) ++ body ++ List.replicate (4 * Q) (0, 0)) :=
  let mZ := TM2Spec.const dyadicLevelInEnc natEnc 0
  let mZfx := TM2Spec.const dyadicLevelInEnc fxComplexEnc (0, 0)
  let mCtx := TM2Spec.pair (TM2Spec.pair dlBB3 (TM2Spec.pair dlQ dlD)) mZ
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx (dlTriples M))
    (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M))
  let mBody := TM2Spec.comp mScan (tmListFlatten fxComplexEnc)
  let mLead := TM2Spec.comp (TM2Spec.pair dl2QD mZfx) (tmReplicate fxComplexEnc)
  let mTail := TM2Spec.comp (TM2Spec.pair dl4Q mZfx) (tmReplicate fxComplexEnc)
  let mLB := TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)
  TM2Spec.comp (TM2Spec.pair mLB mTail) (tmListAppend fxComplexEnc)

private def dlPosBodyFn (isEven : Bool) (p : DyadicLevelIn) : List FxComplex :=
  let B := p.1.1.1.1; let B3 := p.1.1.1.2; let Q := p.1.1.2.1; let e := p.1.1.2.2; let ℓ := p.2
  let d := 1 * 2 ^ (e - 1 - ℓ); let twoL1 := 1 * 2 ^ (ℓ + 1)
  let triples := (takeParity false (chunkExactFast twoL1 d p.1.2.1)).zip
    ((takeParity true (chunkExactFast twoL1 d p.1.2.2.1)).zip (takeParity true (chunkExactFast twoL1 d p.1.2.2.2)))
  let gapPad := 2 * Q * (d + 2)
  let ctx : DyadicBlkMapCtx := (((B, B3), (Q, d)), gapPad)
  (listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx (takeParity isEven triples)).flatten

private def dlPosPassFn (isEven : Bool) (p : DyadicLevelIn) : List FxComplex :=
  let Q := p.1.1.2.1; let e := p.1.1.2.2; let ℓ := p.2
  let h := 1 * 2 ^ e; let d := 1 * 2 ^ (e - 1 - ℓ)
  let body := dlPosBodyFn isEven p
  if isEven then
    List.replicate (2 * Q * d) (0, 0) ++ body ++ List.replicate (2 * Q * (h - d)) (0, 0)
  else
    List.replicate (2 * Q * (3 * d)) (0, 0) ++ body ++ List.replicate (2 * Q * (h - 3 * d)) (0, 0)

private noncomputable def dlPosBody
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (isEven : Bool) :
    TM2Spec dyadicLevelInEnc (listBitEnc fxComplexEnc) (dlPosBodyFn isEven) :=
  let mB := TM2Spec.const dyadicLevelInEnc boolBitEnc isEven
  let mGap : TM2Spec dyadicLevelInEnc natEnc (fun p => 2 * p.1.1.2.1 * (1 * 2 ^ (p.1.1.2.2 - 1 - p.2) + 2)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair dl2QD dl4Q) tmNatAdd) (fun p => by dsimp only; ring)
  let mCtx := TM2Spec.pair (TM2Spec.pair dlBB3 (TM2Spec.pair dlQ dlD)) mGap
  let mSub := TM2Spec.comp (TM2Spec.pair mB (dlTriples M)) (tmTakeParity dyadicTripleEnc)
  let mScan := tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
    (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mCtx mSub) mScan) (tmListFlatten fxComplexEnc))
    (fun p => by unfold dlPosBodyFn; rfl)

private noncomputable def dl2QHD :
    TM2Spec dyadicLevelInEnc natEnc
      (fun p => 2 * p.1.1.2.1 * (1 * 2 ^ p.1.1.2.2 - 1 * 2 ^ (p.1.1.2.2 - 1 - p.2))) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair dl2QH dl2QD) tmNatSub) (fun p => by dsimp only; rw [Nat.mul_sub])

private noncomputable def dl2QH3D :
    TM2Spec dyadicLevelInEnc natEnc
      (fun p => 2 * p.1.1.2.1 * (1 * 2 ^ p.1.1.2.2 - 3 * (1 * 2 ^ (p.1.1.2.2 - 1 - p.2)))) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair dl2QH dl2Q3D) tmNatSub) (fun p => by dsimp only; rw [Nat.mul_sub])

private noncomputable def dlPosPass
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (isEven : Bool) :
    TM2Spec dyadicLevelInEnc (listBitEnc fxComplexEnc) (dlPosPassFn isEven) :=
  let mZfx := TM2Spec.const dyadicLevelInEnc fxComplexEnc (0, 0)
  match isEven with
  | true =>
    let mBody := dlPosBody M true
    let mLead := TM2Spec.comp (TM2Spec.pair dl2QD mZfx) (tmReplicate fxComplexEnc)
    let mTail := TM2Spec.comp (TM2Spec.pair dl2QHD mZfx) (tmReplicate fxComplexEnc)
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc))
      (fun p => by unfold dlPosPassFn; simp only [↓reduceIte])
  | false =>
    let mBody := dlPosBody M false
    let mLead := TM2Spec.comp (TM2Spec.pair dl2Q3D mZfx) (tmReplicate fxComplexEnc)
    let mTail := TM2Spec.comp (TM2Spec.pair dl2QH3D mZfx) (tmReplicate fxComplexEnc)
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc))
      (fun p => by unfold dlPosPassFn; simp only [Bool.false_eq_true, ↓reduceIte])

private noncomputable def dlBranchPos
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicLevelInEnc (listBitEnc fxComplexEnc)
      (fun p => fxAddLists (dlPosPassFn true p, dlPosPassFn false p)) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (dlPosPass M true) (dlPosPass M false)) tmFxAddLists) (fun _ => rfl)

/-- `TM2Spec` for `dyadicLevelPassFastFn`. -/
noncomputable def tmDyadicLevelPassFast
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec dyadicLevelInEnc (listBitEnc fxComplexEnc)
      (fun p => dyadicLevelPassFastFn p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) :=
  let mZero := TM2Spec.const dyadicLevelInEnc natEnc 0
  let mIs0 := TM2Spec.comp (TM2Spec.pair dlL mZero) tmNatEq
  tmSpecCongr (TM2Spec.cond mIs0 (dlBranch0 M) (dlBranchPos M)) (fun p => by
    unfold dyadicLevelPassFastFn dlPosPassFn dlPosBodyFn
    by_cases h : p.2 = 0 <;> simp [h])

attribute [irreducible] dlTriples dlBranch0 dlPosBody dlPosPass dlBranchPos

set_option maxHeartbeats 800000 in
/-- Helper bounds for the small projection & shift sub-machines of `tmDyadicLevelPassFast`. -/
private lemma dlProj_bounds
    (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ)
    (hQ : 1 ≤ Q) (he : 1 ≤ e) (hℓ : ℓ < e)
    (hW : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W)
    (hUL : U_list.length = 2 ^ e) (hV0L : V0_list.length = 2 ^ e) (hV1L : V1_list.length = 2 ^ e)
    (hU_ok : ∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W)
    (hV0_ok : ∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W)
    (hV1_ok : ∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) :
    let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
    let S := 2 ^ e * Q * W
    (dyadicLevelInEnc inp).length ≤ 150 * S ∧
    dlBB3.timeOf inp ≤ 100000 * S ∧ dlBB3.spaceOf inp ≤ 30000 * S ∧
    dlQ.timeOf inp ≤ 100000 * S ∧ dlQ.spaceOf inp ≤ 30000 * S ∧
    dlL.timeOf inp ≤ 1000 * S ∧ dlL.spaceOf inp ≤ 600 * S ∧
    dlU.timeOf inp ≤ 100000 * S ∧ dlU.spaceOf inp ≤ 30000 * S ∧
    dlV0.timeOf inp ≤ 100000 * S ∧ dlV0.spaceOf inp ≤ 30000 * S ∧
    dlV1.timeOf inp ≤ 100000 * S ∧ dlV1.spaceOf inp ≤ 30000 * S ∧
    dlD.timeOf inp ≤ 10 ^ 8 * S ∧ dlD.spaceOf inp ≤ 10 ^ 8 * S ∧
    dlTwoL1.timeOf inp ≤ 10 ^ 8 * S ∧ dlTwoL1.spaceOf inp ≤ 10 ^ 8 * S ∧
    dl2QD.timeOf inp ≤ 10 ^ 8 * S ∧ dl2QD.spaceOf inp ≤ 10 ^ 8 * S ∧
    dl4Q.timeOf inp ≤ 10 ^ 8 * S ∧ dl4Q.spaceOf inp ≤ 10 ^ 8 * S ∧
    dl2QH.timeOf inp ≤ 10 ^ 8 * S ∧ dl2QH.spaceOf inp ≤ 10 ^ 8 * S ∧
    dl2Q3D.timeOf inp ≤ 10 ^ 8 * S ∧ dl2Q3D.spaceOf inp ≤ 10 ^ 8 * S := by
  intro inp S
  set h := 2 ^ e
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hW10 : 10 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := by omega
  have he_W : e + 1 ≤ W := by
    have h1 : e + 1 ≤ (natEnc h).length := by
      rw [natEnc_length]; by_contra hle
      have hsz : h.size ≤ e := by omega
      exact lt_irrefl (2 ^ e) (Nat.size_le.mp hsz)
    have h2 : (natEnc h).length ≤ (natEnc (8 * Q * h)).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (by nlinarith only [hQ, hh_pos])
    omega
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hListEnc : ∀ (ls : List (List FxComplex)), ls.length = h →
      (∀ p ∈ ls, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc ls).length ≤ 9 * S := by
    intro ls hl hok
    set QW := Q * W
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := ls) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hl] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    calc _ ≤ h * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S, QW]; ring
  have hUEnc := hListEnc U_list hUL hU_ok
  have hV0Enc := hListEnc V0_list hV0L hV0_ok
  have hV1Enc := hListEnc V1_list hV1L hV1_ok
  have hQL : (natEnc Q).length ≤ W := hEncLe Q (by nlinarith only [hQ, hh_pos])
  have hEL : (natEnc e).length ≤ W := hEncLe e (by
    have : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self
    nlinarith only [hQ, hh_pos, this])
  have hLL : (natEnc ℓ).length ≤ W := hEncLe ℓ (by
    have : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self
    nlinarith only [hQ, hh_pos, hℓ, this])
  have hBB3L : (nat2Enc (B, B3)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hQeL : (nat2Enc (Q, e)).length ≤ 3 * W + 2 := by rw [pairBitEnc_length]; dsimp only; omega
  have hHdrL : (pairBitEnc nat2Enc nat2Enc ((B, B3), (Q, e))).length ≤ 10 * W + 10 := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hV01L' : (pairBitEnc fxListListEnc fxListListEnc (V0_list, V1_list)).length ≤ 28 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hDataL : (dyadicTripleEnc (U_list, (V0_list, V1_list))).length ≤ 48 * S := by
    dsimp only [dyadicTripleEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hCtxL : (dyadicLevelCtxEnc inp.1).length ≤ 70 * S := by
    change (pairBitEnc (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc (((B, B3), (Q, e)), (U_list, (V0_list, V1_list)))).length ≤ 70 * S
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (dyadicLevelInEnc inp).length ≤ 150 * S := by
    change (pairBitEnc dyadicLevelCtxEnc natEnc (inp.1, ℓ)).length ≤ 150 * S
    rw [pairBitEnc_length]; dsimp only; omega
  -- Basic projections:
  have hCtx_t : dlCtx.timeOf inp ≤ 650 * S := by
    unfold dlCtx; have := fst_timeOf_le dyadicLevelCtxEnc natEnc inp; change (pairBitEnc dyadicLevelCtxEnc natEnc inp).length ≤ 150 * S at hInL; omega
  have hCtx_s : dlCtx.spaceOf inp ≤ 350 * S := by
    unfold dlCtx; have := fst_spaceOf_le dyadicLevelCtxEnc natEnc inp; change (pairBitEnc dyadicLevelCtxEnc natEnc inp).length ≤ 150 * S at hInL; omega
  have hL_t : dlL.timeOf inp ≤ 650 * S := by
    unfold dlL; have := snd_timeOf_le dyadicLevelCtxEnc natEnc inp; change (pairBitEnc dyadicLevelCtxEnc natEnc inp).length ≤ 150 * S at hInL; omega
  have hL_s : dlL.spaceOf inp ≤ 500 * S := by
    unfold dlL; have := snd_spaceOf_le dyadicLevelCtxEnc natEnc inp; change (pairBitEnc dyadicLevelCtxEnc natEnc inp).length ≤ 150 * S at hInL; omega
  have ⟨hHdr_t, hHdr_s⟩ := tm_comp_ts dlCtx (TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc) inp hCtx_t hCtx_s
    (by have := fst_timeOf_le (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1; change (pairBitEnc (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1).length ≤ 70 * S at hCtxL; omega : _ ≤ 350 * S)
    (by have := fst_spaceOf_le (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1; change (pairBitEnc (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1).length ≤ 70 * S at hCtxL; omega : _ ≤ 250 * S) hInL hCtxL (by dsimp only [inp]; omega : _ ≤ 12 * S)
  have ⟨hData_t, hData_s⟩ := tm_comp_ts dlCtx (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc) inp hCtx_t hCtx_s
    (by have := snd_timeOf_le (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1; change (pairBitEnc (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1).length ≤ 70 * S at hCtxL; omega : _ ≤ 350 * S)
    (by have := snd_spaceOf_le (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1; change (pairBitEnc (pairBitEnc nat2Enc nat2Enc) dyadicTripleEnc inp.1).length ≤ 70 * S at hCtxL; omega : _ ≤ 250 * S) hInL hCtxL (by dsimp only [inp]; omega : _ ≤ 48 * S)
  have ⟨hBB3_t, hBB3_s⟩ := tm_comp_ts dlHdr (TM2Spec.fst nat2Enc nat2Enc) inp hHdr_t hHdr_s
    (by have h1 := fst_timeOf_le nat2Enc nat2Enc inp.1.1; dsimp only [inp] at h1 ⊢; omega : _ ≤ 80 * S)
    (by have h1 := fst_spaceOf_le nat2Enc nat2Enc inp.1.1; dsimp only [inp] at h1 ⊢; omega : _ ≤ 60 * S) hInL (by dsimp only [inp]; omega : _ ≤ 12 * S) (by dsimp only [inp]; omega : _ ≤ 4 * W)
  have ⟨hQe_t, hQe_s⟩ := tm_comp_ts dlHdr (TM2Spec.snd nat2Enc nat2Enc) inp hHdr_t hHdr_s
    (by have h1 := snd_timeOf_le nat2Enc nat2Enc inp.1.1; dsimp only [inp] at h1 ⊢; omega : _ ≤ 80 * S)
    (by have h1 := snd_spaceOf_le nat2Enc nat2Enc inp.1.1; dsimp only [inp] at h1 ⊢; omega : _ ≤ 60 * S) hInL (by dsimp only [inp]; omega : _ ≤ 12 * S) (by dsimp only [inp]; omega : _ ≤ 4 * W)
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts dlQe (TM2Spec.fst natEnc natEnc) inp hQe_t hQe_s
    (by have h1 := fst_timeOf_le natEnc natEnc inp.1.1.2; change (pairBitEnc natEnc natEnc (Q, e)).length ≤ 3 * W + 2 at hQeL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 25 * W)
    (by have h1 := fst_spaceOf_le natEnc natEnc inp.1.1.2; change (pairBitEnc natEnc natEnc (Q, e)).length ≤ 3 * W + 2 at hQeL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 25 * W) hInL (by dsimp only [inp]; omega : _ ≤ 4 * W) hQL
  have ⟨hE_t, hE_s⟩ := tm_comp_ts dlQe (TM2Spec.snd natEnc natEnc) inp hQe_t hQe_s
    (by have h1 := snd_timeOf_le natEnc natEnc inp.1.1.2; change (pairBitEnc natEnc natEnc (Q, e)).length ≤ 3 * W + 2 at hQeL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 25 * W)
    (by have h1 := snd_spaceOf_le natEnc natEnc inp.1.1.2; change (pairBitEnc natEnc natEnc (Q, e)).length ≤ 3 * W + 2 at hQeL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 25 * W) hInL (by dsimp only [inp]; omega : _ ≤ 4 * W) hEL
  have ⟨hU_t, hU_s⟩ := tm_comp_ts dlData (TM2Spec.fst fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)) inp hData_t hData_s
    (by have h1 := fst_timeOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) inp.1.2; dsimp only [dyadicTripleEnc] at hDataL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 250 * S)
    (by have h1 := fst_spaceOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) inp.1.2; dsimp only [dyadicTripleEnc] at hDataL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 180 * S) hInL (by dsimp only [inp]; omega : _ ≤ 48 * S) hUEnc
  have ⟨hV01_t, hV01_s⟩ := tm_comp_ts dlData (TM2Spec.snd fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)) inp hData_t hData_s
    (by have h1 := snd_timeOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) inp.1.2; dsimp only [dyadicTripleEnc] at hDataL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 250 * S)
    (by have h1 := snd_spaceOf_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) inp.1.2; dsimp only [dyadicTripleEnc] at hDataL; dsimp only [inp] at h1 ⊢; omega : _ ≤ 180 * S) hInL (by dsimp only [inp]; omega : _ ≤ 48 * S) (by dsimp only [inp]; omega : _ ≤ 28 * S)
  have ⟨hV0_t, hV0_s⟩ := tm_comp_ts dlV01 (TM2Spec.fst fxListListEnc fxListListEnc) inp hV01_t hV01_s
    (by have h1 := fst_timeOf_le fxListListEnc fxListListEnc inp.1.2.2; dsimp only [inp] at h1 ⊢; omega : _ ≤ 150 * S)
    (by have h1 := fst_spaceOf_le fxListListEnc fxListListEnc inp.1.2.2; dsimp only [inp] at h1 ⊢; omega : _ ≤ 120 * S) hInL (by dsimp only [inp]; omega : _ ≤ 28 * S) hV0Enc
  have ⟨hV1_t, hV1_s⟩ := tm_comp_ts dlV01 (TM2Spec.snd fxListListEnc fxListListEnc) inp hV01_t hV01_s
    (by have h1 := snd_timeOf_le fxListListEnc fxListListEnc inp.1.2.2; dsimp only [inp] at h1 ⊢; omega : _ ≤ 150 * S)
    (by have h1 := snd_spaceOf_le fxListListEnc fxListListEnc inp.1.2.2; dsimp only [inp] at h1 ⊢; omega : _ ≤ 120 * S) hInL (by dsimp only [inp]; omega : _ ≤ 28 * S) hV1Enc
  -- Constants & shifts:
  have h1L : (natEnc 1).length ≤ W := by have hsz : (1 : ℕ).size = 1 := rfl; rw [natEnc_length, hsz]; omega
  have h2L : (natEnc 2).length ≤ W := by have hsz : (2 : ℕ).size = 2 := rfl; rw [natEnc_length, hsz]; omega
  have hOne_t : dlOne.timeOf inp ≤ 310 * S := by
    have := tm2Spec_const_timeOf dyadicLevelInEnc natEnc 1 inp; dsimp only [dlOne]; omega
  have hOne_s : dlOne.spaceOf inp ≤ 160 * S := by
    have := tm2Spec_const_spaceOf dyadicLevelInEnc natEnc 1 inp; dsimp only [dlOne]; omega
  have hNatAdd : ∀ x y, (natEnc x).length ≤ W → (natEnc y).length ≤ W →
      tmNatAdd.timeOf (x, y) ≤ 100 * W ∧ tmNatAdd.spaceOf (x, y) ≤ 100 * W := fun x y hx hy => by
    have ht := tmNatAdd_timeOf_le (x, y); have hs := tmNatAdd_spaceOf_le (x, y); dsimp only at ht hs; omega
  have hNatSub : ∀ x y, (natEnc x).length ≤ W → (natEnc y).length ≤ W →
      tmNatSub.timeOf (x, y) ≤ 100 * W ∧ tmNatSub.spaceOf (x, y) ≤ 100 * W := fun x y hx hy => by
    have ht := tmNatSub_timeOf_le (x, y); have hs := tmNatSub_spaceOf_le (x, y); dsimp only at ht hs; omega
  have hShift : ∀ k x, k ≤ e + 2 → (natEnc k).length ≤ W → (natEnc x).length ≤ W →
      tmNatShiftL.timeOf (k, x) ≤ 200 * W ∧ tmNatShiftL.spaceOf (k, x) ≤ 200 * W := fun k x hk hkl hxl => by
    have ht := tmNatShiftL_timeOf_le (k, x); have hs := tmNatShiftL_spaceOf_le (k, x); dsimp only at ht hs; omega
  -- `dlExpD`:
  have hE1L : (natEnc (e - 1)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : e - 1 ≤ e)) (by rw [← natEnc_length]; exact hEL)
  have hExpDL : (natEnc (e - 1 - ℓ)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : e - 1 - ℓ ≤ e)) (by rw [← natEnc_length]; exact hEL)
  have ⟨hE1P_t, hE1P_s, hE1P_o⟩ := tm_pair_ts dlE dlOne inp hE_t hE_s hOne_t hOne_s hInL hEL h1L
  have ⟨hE1_t, hE1_s⟩ := tm_comp_ts (TM2Spec.pair dlE dlOne) tmNatSub inp hE1P_t hE1P_s
    (hNatSub e 1 hEL h1L).1 (hNatSub e 1 hEL h1L).2 hInL hE1P_o hE1L
  have ⟨hExpDP_t, hExpDP_s, hExpDP_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatSub) dlL inp hE1_t hE1_s hL_t hL_s hInL hE1L hLL
  have ⟨hExpD_t, hExpD_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatSub) dlL) tmNatSub inp
    hExpDP_t hExpDP_s (hNatSub (e - 1) ℓ hE1L hLL).1 (hNatSub (e - 1) ℓ hE1L hLL).2 hInL hExpDP_o hExpDL
  -- `dlD`:
  have hdLe : 1 * 2 ^ (e - 1 - ℓ) ≤ h := by
    rw [one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hDL : (natEnc (1 * 2 ^ (e - 1 - ℓ))).length ≤ W := hEncLe _ (by nlinarith only [hQ, hdLe])
  have ⟨hDP_t, hDP_s, hDP_o⟩ := tm_pair_ts dlExpD dlOne inp hExpD_t hExpD_s hOne_t hOne_s hInL hExpDL h1L
  have ⟨hD_t, hD_s⟩ := tm_comp_ts (TM2Spec.pair dlExpD dlOne) tmNatShiftL inp hDP_t hDP_s
    (hShift _ 1 (by omega) hExpDL h1L).1 (hShift _ 1 (by omega) hExpDL h1L).2 hInL hDP_o hDL
  -- `dlTwoL1`:
  have hL1L : (natEnc (ℓ + 1)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : ℓ + 1 ≤ e)) (by rw [← natEnc_length]; exact hEL)
  have h2L1Le : 1 * 2 ^ (ℓ + 1) ≤ h := by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2L1L : (natEnc (1 * 2 ^ (ℓ + 1))).length ≤ W := hEncLe _ (by nlinarith only [hQ, h2L1Le])
  have ⟨hL1P_t, hL1P_s, hL1P_o⟩ := tm_pair_ts dlL dlOne inp hL_t hL_s hOne_t hOne_s hInL hLL h1L
  have ⟨hL1_t, hL1_s⟩ := tm_comp_ts (TM2Spec.pair dlL dlOne) tmNatAdd inp hL1P_t hL1P_s
    (hNatAdd ℓ 1 hLL h1L).1 (hNatAdd ℓ 1 hLL h1L).2 hInL hL1P_o hL1L
  have ⟨h2L1P_t, h2L1P_s, h2L1P_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair dlL dlOne) tmNatAdd) dlOne inp hL1_t hL1_s hOne_t hOne_s hInL hL1L h1L
  have ⟨h2L1_t, h2L1_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair dlL dlOne) tmNatAdd) dlOne) tmNatShiftL inp
    h2L1P_t h2L1P_s (hShift _ 1 (by omega) hL1L h1L).1 (hShift _ 1 (by omega) hL1L h1L).2 hInL h2L1P_o h2L1L
  -- `dl2QD`:
  have hExp1L : (natEnc (e - 1 - ℓ + 1)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : e - 1 - ℓ + 1 ≤ e)) (by rw [← natEnc_length]; exact hEL)
  have h2QDL : (natEnc (Q * 2 ^ (e - 1 - ℓ + 1))).length ≤ W := hEncLe _ (by
    have : 2 ^ (e - 1 - ℓ + 1) ≤ h := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith only [hQ, this])
  have ⟨hE1pP_t, hE1pP_s, hE1pP_o⟩ := tm_pair_ts dlExpD dlOne inp hExpD_t hExpD_s hOne_t hOne_s hInL hExpDL h1L
  have ⟨hE1p_t, hE1p_s⟩ := tm_comp_ts (TM2Spec.pair dlExpD dlOne) tmNatAdd inp hE1pP_t hE1pP_s
    (hNatAdd _ 1 hExpDL h1L).1 (hNatAdd _ 1 hExpDL h1L).2 hInL hE1pP_o hExp1L
  have ⟨h2QDP_t, h2QDP_s, h2QDP_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair dlExpD dlOne) tmNatAdd) dlQ inp hE1p_t hE1p_s hQ_t hQ_s hInL hExp1L hQL
  have ⟨h2QD_t, h2QD_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair dlExpD dlOne) tmNatAdd) dlQ) tmNatShiftL inp
    h2QDP_t h2QDP_s (hShift _ Q (by omega) hExp1L hQL).1 (hShift _ Q (by omega) hExp1L hQL).2 hInL h2QDP_o h2QDL
  -- `dl4Q`:
  have h4QL : (natEnc (Q * 2 ^ 2)).length ≤ W := hEncLe _ (by nlinarith only [hQ, hh_pos])
  have h2_t : (TM2Spec.const dyadicLevelInEnc natEnc 2).timeOf inp ≤ 310 * S := by
    have := tm2Spec_const_timeOf dyadicLevelInEnc natEnc 2 inp; omega
  have h2_s : (TM2Spec.const dyadicLevelInEnc natEnc 2).spaceOf inp ≤ 160 * S := by
    have := tm2Spec_const_spaceOf dyadicLevelInEnc natEnc 2 inp; omega
  have ⟨h4QP_t, h4QP_s, h4QP_o⟩ := tm_pair_ts (TM2Spec.const dyadicLevelInEnc natEnc 2) dlQ inp h2_t h2_s hQ_t hQ_s hInL h2L hQL
  have ⟨h4Q_t, h4Q_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.const dyadicLevelInEnc natEnc 2) dlQ) tmNatShiftL inp
    h4QP_t h4QP_s (hShift 2 Q (by omega) h2L hQL).1 (hShift 2 Q (by omega) h2L hQL).2 hInL h4QP_o h4QL
  -- `dl2QH`:
  have hEp1L : (natEnc (e + 1)).length ≤ W := hEncLe (e + 1) (by
    have : e < h := Nat.lt_two_pow_self
    nlinarith only [hQ, hh_pos, this])
  have h2QHL : (natEnc (Q * 2 ^ (e + 1))).length ≤ W := hEncLe _ (by
    have : 2 ^ (e + 1) = 2 * h := by dsimp only [h]; rw [pow_succ]; ring
    rw [this]; nlinarith only [hQ, hh_pos])
  have ⟨hEp1P_t, hEp1P_s, hEp1P_o⟩ := tm_pair_ts dlE dlOne inp hE_t hE_s hOne_t hOne_s hInL hEL h1L
  have ⟨hEp1_t, hEp1_s⟩ := tm_comp_ts (TM2Spec.pair dlE dlOne) tmNatAdd inp hEp1P_t hEp1P_s
    (hNatAdd e 1 hEL h1L).1 (hNatAdd e 1 hEL h1L).2 hInL hEp1P_o hEp1L
  have ⟨h2QHP_t, h2QHP_s, h2QHP_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatAdd) dlQ inp hEp1_t hEp1_s hQ_t hQ_s hInL hEp1L hQL
  have ⟨h2QH_t, h2QH_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair dlE dlOne) tmNatAdd) dlQ) tmNatShiftL inp
    h2QHP_t h2QHP_s (hShift _ Q (by omega) hEp1L hQL).1 (hShift _ Q (by omega) hEp1L hQL).2 hInL h2QHP_o h2QHL
  -- `dl2Q3D`:
  have hExp2L : (natEnc (e - 1 - ℓ + 2)).length ≤ W := by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size (by omega : e - 1 - ℓ + 2 ≤ e + 1)) (by rw [← natEnc_length]; exact hEp1L)
  have h4QDL : (natEnc (Q * 2 ^ (e - 1 - ℓ + 2))).length ≤ W := hEncLe _ (by
    have : 2 ^ (e - 1 - ℓ + 2) ≤ 2 * h := by
      calc 2 ^ (e - 1 - ℓ + 2) ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 * h := by rw [pow_succ]; ring
    nlinarith only [hQ, this])
  have h2Q3DL : (natEnc (2 * Q * (1 * 2 ^ (e - 1 - ℓ)) + Q * 2 ^ (e - 1 - ℓ + 2))).length ≤ W := hEncLe _ (by
    have h1 : 2 ^ (e - 1 - ℓ) ≤ h := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (e - 1 - ℓ + 2) = 4 * 2 ^ (e - 1 - ℓ) := by rw [pow_add]; ring
    nlinarith only [hQ, h1, h2])
  have ⟨hE2pP_t, hE2pP_s, hE2pP_o⟩ := tm_pair_ts dlExpD (TM2Spec.const dyadicLevelInEnc natEnc 2) inp hExpD_t hExpD_s h2_t h2_s hInL hExpDL h2L
  have ⟨hE2p_t, hE2p_s⟩ := tm_comp_ts (TM2Spec.pair dlExpD (TM2Spec.const dyadicLevelInEnc natEnc 2)) tmNatAdd inp hE2pP_t hE2pP_s
    (hNatAdd _ 2 hExpDL h2L).1 (hNatAdd _ 2 hExpDL h2L).2 hInL hE2pP_o hExp2L
  have ⟨h4QDP_t, h4QDP_s, h4QDP_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair dlExpD (TM2Spec.const dyadicLevelInEnc natEnc 2)) tmNatAdd) dlQ inp hE2p_t hE2p_s hQ_t hQ_s hInL hExp2L hQL
  have ⟨h4QD_t, h4QD_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair dlExpD (TM2Spec.const dyadicLevelInEnc natEnc 2)) tmNatAdd) dlQ) tmNatShiftL inp
    h4QDP_t h4QDP_s (hShift _ Q (by omega) hExp2L hQL).1 (hShift _ Q (by omega) hExp2L hQL).2 hInL h4QDP_o h4QDL
  have h2QD_eq : (natEnc (2 * Q * (1 * 2 ^ (e - 1 - ℓ)))).length ≤ W := by
    have : 2 * Q * (1 * 2 ^ (e - 1 - ℓ)) = Q * 2 ^ (e - 1 - ℓ + 1) := by rw [pow_succ]; ring
    rw [this]; exact h2QDL
  have ⟨h2Q3DP_t, h2Q3DP_s, h2Q3DP_o⟩ := tm_pair_ts dl2QD (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair dlExpD (TM2Spec.const dyadicLevelInEnc natEnc 2)) tmNatAdd) dlQ) tmNatShiftL)
    inp h2QD_t h2QD_s h4QD_t h4QD_s hInL h2QD_eq h4QDL
  have ⟨h2Q3D_t, h2Q3D_s⟩ := tm_comp_ts _ tmNatAdd inp h2Q3DP_t h2Q3DP_s
    (hNatAdd _ _ h2QD_eq h4QDL).1 (hNatAdd _ _ h2QD_eq h4QDL).2 hInL h2Q3DP_o h2Q3DL
  refine ⟨hInL,
    by unfold dlBB3; exact le_trans hBB3_t (by omega), by unfold dlBB3; exact le_trans hBB3_s (by omega),
    by unfold dlQ; exact le_trans hQ_t (by omega), by unfold dlQ; exact le_trans hQ_s (by omega),
    by exact le_trans hL_t (by omega), by exact le_trans hL_s (by omega),
    by unfold dlU; exact le_trans hU_t (by omega), by unfold dlU; exact le_trans hU_s (by omega),
    by unfold dlV0; exact le_trans hV0_t (by omega), by unfold dlV0; exact le_trans hV0_s (by omega),
    by unfold dlV1; exact le_trans hV1_t (by omega), by unfold dlV1; exact le_trans hV1_s (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dlD; dsimp only [tmSpecCongr]; exact le_trans hD_t (by omega)
  · unfold dlD; dsimp only [tmSpecCongr]; exact le_trans hD_s (by omega)
  · unfold dlTwoL1; dsimp only [tmSpecCongr]; exact le_trans h2L1_t (by omega)
  · unfold dlTwoL1; dsimp only [tmSpecCongr]; exact le_trans h2L1_s (by omega)
  · unfold dl2QD; dsimp only [tmSpecCongr]; exact le_trans h2QD_t (by omega)
  · unfold dl2QD; dsimp only [tmSpecCongr]; exact le_trans h2QD_s (by omega)
  · unfold dl4Q; dsimp only [tmSpecCongr]; exact le_trans h4Q_t (by omega)
  · unfold dl4Q; dsimp only [tmSpecCongr]; exact le_trans h4Q_s (by omega)
  · unfold dl2QH; dsimp only [tmSpecCongr]; exact le_trans h2QH_t (by omega)
  · unfold dl2QH; dsimp only [tmSpecCongr]; exact le_trans h2QH_s (by omega)
  · unfold dl2Q3D; dsimp only [tmSpecCongr]; exact le_trans h2Q3D_t (by omega)
  · unfold dl2Q3D; dsimp only [tmSpecCongr]; exact le_trans h2Q3D_s (by omega)

attribute [irreducible] dlBB3 dlQ dlL dlU dlV0 dlV1 dlD dlTwoL1 dl2QD dl4Q dl2QH dl2Q3D

private lemma isLinM_tmZipList {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLinM (tmZipList ea eb) := by
  refine ⟨60, fun p _ => ?_⟩
  dsimp only
  have ht := tmZipList_timeOf_le ea eb p
  have hs := tmZipList_spaceOf_le ea eb p
  have hzl := listBitEnc_zip_length_le ea eb p.1 p.2
  rw [pairBitEnc_length] at *; omega

set_option maxHeartbeats 400000 in
/-- Helper bounds for `dlTriples M`: linear-in-`h` chunking + parity split + zip! -/
private lemma dlTriples_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ Q → 1 ≤ e → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
      let h := 2 ^ e
      let d := 2 ^ (e - 1 - ℓ)
      let trs := (takeParity false (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * d) U_list)).zip
        ((takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * d) V0_list)).zip
         (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * d) V1_list)))
      (dlTriples M).timeOf inp ≤
        C * ((e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (dlTriples M).spaceOf inp ≤
        C * (h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      (listBitEnc dyadicTripleEnc trs).length ≤ 250 * h * Q * W ∧
      trs.length = 2 ^ ℓ ∧
      (∀ tr ∈ trs, tr.1.length = d ∧ tr.2.1.length = d ∧ tr.2.2.length = d ∧
        (∀ p ∈ tr.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
        (∀ p ∈ tr.2.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
        (∀ p ∈ tr.2.2, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W)) := by
  obtain ⟨Cch, hCch⟩ := hasTSOOn_tmListChunkFast (listBitEnc fxComplexEnc) M
  obtain ⟨Ctp, hCtp⟩ := isLinM_tmTakeParity fxListListEnc
  obtain ⟨Cz1, hCz1⟩ := isLinM_tmZipList fxListListEnc fxListListEnc
  obtain ⟨Cz2, hCz2⟩ := isLinM_tmZipList fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)
  set C0 := Cch + Ctp + Cz1 + Cz2 + 20
  refine ⟨10 ^ 12 * C0, fun B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set twoL1 := 2 ^ (ℓ + 1)
  set S := h * Q * W
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have hW10 : 10 ≤ W := by omega
  have hmul_hd : twoL1 * d = h := by dsimp only [twoL1, d, h]; rw [← pow_add]; congr 1; omega
  have h2ℓ_le : 2 ^ ℓ ≤ h := Nat.pow_le_pow_right (by decide) (by omega)
  have h2ℓ1_le : twoL1 ≤ h := Nat.pow_le_pow_right (by decide) (by omega)
  have hd_le_h : d ≤ h := Nat.pow_le_pow_right (by decide) (by omega)
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := by omega
  have hHW_S : h * W ≤ S := by
    calc h * W = h * 1 * W := by ring
      _ ≤ h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left h hQ)
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hEncE : ∀ k, k ≤ h → (natEnc k).length ≤ e + 1 := fun k hk => by
    rw [natEnc_length, Nat.size_le]
    calc k ≤ 2 ^ e := hk
      _ < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hListEnc : ∀ (ls : List (List FxComplex)), ls.length = h →
      (∀ p ∈ ls, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc ls).length ≤ 9 * S := by
    intro ls hl hok
    set QW := Q * W
    have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := ls) (W := 4 * QW) fun p hp => by
      have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
      calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
        _ = 4 * QW := by dsimp only [QW]; ring
    rw [hl] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    calc _ ≤ h * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 9 * S := by dsimp only [S, QW]; ring
  obtain ⟨hInL, _hBB3_t, _hBB3_s, _hQ_t, _hQ_s, _hL_t, _hL_s, hU_t, hU_s, hV0_t, hV0_s, hV1_t, hV1_s,
    hD_t, hD_s, h2L1_t, h2L1_s, _⟩ :=
    dlProj_bounds B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  change (dyadicLevelInEnc inp).length ≤ 150 * S at hInL
  change dlU.timeOf inp ≤ 100000 * S at hU_t; change dlU.spaceOf inp ≤ 30000 * S at hU_s
  change dlV0.timeOf inp ≤ 100000 * S at hV0_t; change dlV0.spaceOf inp ≤ 30000 * S at hV0_s
  change dlV1.timeOf inp ≤ 100000 * S at hV1_t; change dlV1.spaceOf inp ≤ 30000 * S at hV1_s
  change dlD.timeOf inp ≤ 10 ^ 8 * S at hD_t; change dlD.spaceOf inp ≤ 10 ^ 8 * S at hD_s
  change dlTwoL1.timeOf inp ≤ 10 ^ 8 * S at h2L1_t; change dlTwoL1.spaceOf inp ≤ 10 ^ 8 * S at h2L1_s
  -- Chunking properties for `U_list, V0_list, V1_list`:
  have hChunkProp : ∀ (ls : List (List FxComplex)), ls.length = h →
      (∀ p ∈ ls, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let ch := chunkExactFast twoL1 d ls
      ch.length = twoL1 ∧
      (∀ blk ∈ ch, blk.length = d ∧ ∀ p ∈ blk, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
      (listBitEnc fxListListEnc ch).length ≤ 20 * S ∧
      (tmListChunkFast (listBitEnc fxComplexEnc) M).timeOf ((twoL1, d), ls) ≤
        40 * C0 * ((e + 1) * (S + h * TmE)) ∧
      (tmListChunkFast (listBitEnc fxComplexEnc) M).spaceOf ((twoL1, d), ls) ≤
        40 * C0 * (S + SmE) := by
    intro ls hl hok ch
    have hch_eq : ch = chunkExact twoL1 d ls := chunkExactFast_eq_chunkExact _ (by rw [hl, hmul_hd])
    have hch_len : ch.length = twoL1 := by rw [hch_eq]; simp [chunkExact]
    have hch_mem : ∀ blk ∈ ch, blk.length = d ∧ ∀ p ∈ blk, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W := by
      intro blk hblk; rw [hch_eq] at hblk; unfold chunkExact at hblk
      rcases List.mem_map.mp hblk with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi
      have h1 : (i + 1) * d ≤ twoL1 * d := Nat.mul_le_mul_right d hi'
      have h2 : (i + 1) * d = i * d + d := by ring
      refine ⟨by rw [List.length_take, List.length_drop, hl, ← hmul_hd]; omega,
        fun p hp => hok p (List.mem_of_mem_drop (List.mem_of_mem_take hp))⟩
    have hlsEnc := hListEnc ls hl hok
    have hch_c := hCch ((twoL1, d), ls) (by dsimp only; rw [hl, hmul_hd])
    have hmul_e : mulTimeBound M ((natEnc twoL1).length + (natEnc d).length) ≤ TmE := by
      apply mulTimeBound_mono M
      have h1 := hEncE twoL1 h2ℓ1_le; have h2 := hEncE d hd_le_h; omega
    have hlen_c1 : (natEnc twoL1).length + 1 ≤ e + 2 := by have := hEncE twoL1 h2ℓ1_le; omega
    have h2L1W : (natEnc twoL1).length ≤ W := hEncLe twoL1 (by nlinarith only [hQ, h2ℓ1_le])
    have hdW : (natEnc d).length ≤ W := hEncLe d (by nlinarith only [hQ, hd_le_h])
    have hch_enc : (listBitEnc fxListListEnc ch).length ≤ 20 * S := by
      set QW := Q * W; set DQW := d * QW
      have h3QW : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
      have h3DQW : 3 ≤ DQW := le_trans h3QW (Nat.le_mul_of_pos_left QW hd_pos)
      have h0 := listBitEnc_bound_le fxListListEnc (xs := ch) (W := 9 * DQW) fun blk hblk => by
        have hb := hch_mem blk hblk
        have hb0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := blk) (W := 4 * QW) fun p hp => by
          have hp1 := listBitEnc_fxComplex_le (hb.2 p hp).2; rw [(hb.2 p hp).1] at hp1
          calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
            _ = 4 * QW := by dsimp only [QW]; ring
        rw [hb.1] at hb0
        calc _ ≤ d * (9 * QW) := le_trans hb0 (Nat.mul_le_mul_left _ (by omega))
          _ = 9 * DQW := by dsimp only [DQW]; ring
      rw [hch_len] at h0
      calc _ ≤ twoL1 * (19 * DQW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
        _ = 19 * (twoL1 * d) * Q * W := by dsimp only [DQW, QW]; ring
        _ = 19 * S := by rw [hmul_hd]; dsimp only [S]; ring
        _ ≤ 20 * S := by omega
    refine ⟨hch_len, hch_mem, hch_enc, ?_, ?_⟩
    · have h1 : (twoL1 + 1) * ((natEnc twoL1).length + (natEnc d).length + 1 + mulTimeBound M ((natEnc twoL1).length + (natEnc d).length)) ≤
          2 * h * (3 * W + TmE) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (listBitEnc (listBitEnc fxComplexEnc) ls).length + (twoL1 + 1) * ((natEnc twoL1).length + (natEnc d).length + 1 + mulTimeBound M ((natEnc twoL1).length + (natEnc d).length)) ≤
          16 * S + 2 * h * TmE := by
        have : 2 * h * (3 * W + TmE) = 6 * (h * W) + 2 * h * TmE := by ring
        dsimp only [fxListListEnc] at hlsEnc; omega
      have h3 : ((natEnc twoL1).length + 1) * ((listBitEnc (listBitEnc fxComplexEnc) ls).length + (twoL1 + 1) * ((natEnc twoL1).length + (natEnc d).length + 1 + mulTimeBound M ((natEnc twoL1).length + (natEnc d).length))) ≤
          32 * ((e + 1) * (S + h * TmE)) := by
        have ha : (natEnc twoL1).length + 1 ≤ 2 * (e + 1) := by omega
        have hb : 2 * h * TmE = 2 * (h * TmE) := by ring
        calc _ ≤ (2 * (e + 1)) * (16 * S + 2 * h * TmE) := Nat.mul_le_mul ha h2
          _ ≤ (2 * (e + 1)) * (16 * (S + h * TmE)) := Nat.mul_le_mul_left _ (by omega)
          _ = 32 * ((e + 1) * (S + h * TmE)) := by ring
      exact le_trans hch_c.1 (le_trans (Nat.mul_le_mul_left Cch h3) (by
        calc Cch * (32 * ((e + 1) * (S + h * TmE))) = (32 * Cch) * ((e + 1) * (S + h * TmE)) := by ring
          _ ≤ (40 * C0) * ((e + 1) * (S + h * TmE)) := Nat.mul_le_mul_right _ (by omega)
          _ = 40 * C0 * ((e + 1) * (S + h * TmE)) := by ring))
    · have h1 : (twoL1 + 1) * ((natEnc twoL1).length + (natEnc d).length + 1) ≤ 6 * (h * W) := by
        calc _ ≤ (2 * h) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 6 * (h * W) := by ring
      have h2 : mulTimeBound M ((natEnc twoL1).length + (natEnc d).length) * maxPushCount M.tm ≤ SmE :=
        Nat.mul_le_mul_right _ hmul_e
      have h3 : (listBitEnc (listBitEnc fxComplexEnc) ls).length + (twoL1 + 1) * ((natEnc twoL1).length + (natEnc d).length + 1) +
          mulTimeBound M ((natEnc twoL1).length + (natEnc d).length) * maxPushCount M.tm ≤ 20 * (S + SmE) := by
        dsimp only [fxListListEnc] at hlsEnc; omega
      exact le_trans hch_c.2.1 (le_trans (Nat.mul_le_mul_left Cch h3) (by
        calc Cch * (20 * (S + SmE)) = (20 * Cch) * (S + SmE) := by ring
          _ ≤ (40 * C0) * (S + SmE) := Nat.mul_le_mul_right _ (by omega)
          _ = 40 * C0 * (S + SmE) := by ring))
  have hChU := hChunkProp U_list hUL hU_ok; dsimp only at hChU
  have hChV0 := hChunkProp V0_list hV0L hV0_ok; dsimp only at hChV0
  have hChV1 := hChunkProp V1_list hV1L hV1_ok; dsimp only at hChV1
  -- Parity split properties:
  set uCh := chunkExactFast twoL1 d U_list
  set v0Ch := chunkExactFast twoL1 d V0_list
  set v1Ch := chunkExactFast twoL1 d V1_list
  set uBlks := takeParity false uCh
  set v0Blks := takeParity true v0Ch
  set v1Blks := takeParity true v1Ch
  have h2L1_eq : twoL1 = 2 * 2 ^ ℓ := by dsimp only [twoL1]; rw [pow_succ]; ring
  have huB_len : uBlks.length = 2 ^ ℓ :=
    (takeParity_spec ([] : List (List FxComplex)) uCh (2 ^ ℓ) (by rw [hChU.1, h2L1_eq])).2.1
  have hv0B_len : v0Blks.length = 2 ^ ℓ :=
    (takeParity_spec ([] : List (List FxComplex)) v0Ch (2 ^ ℓ) (by rw [hChV0.1, h2L1_eq])).1
  have hv1B_len : v1Blks.length = 2 ^ ℓ :=
    (takeParity_spec ([] : List (List FxComplex)) v1Ch (2 ^ ℓ) (by rw [hChV1.1, h2L1_eq])).1
  have huB_mem : ∀ blk ∈ uBlks, blk.length = d ∧ ∀ p ∈ blk, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W :=
    fun blk hb => hChU.2.1 blk (takeParity_mem false uCh hb)
  have hv0B_mem : ∀ blk ∈ v0Blks, blk.length = d ∧ ∀ p ∈ blk, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W :=
    fun blk hb => hChV0.2.1 blk (takeParity_mem true v0Ch hb)
  have hv1B_mem : ∀ blk ∈ v1Blks, blk.length = d ∧ ∀ p ∈ blk, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W :=
    fun blk hb => hChV1.2.1 blk (takeParity_mem true v1Ch hb)
  have hBlksEnc : ∀ (bs : List (List (List FxComplex))), bs.length = 2 ^ ℓ →
      (∀ blk ∈ bs, blk.length = d ∧ ∀ p ∈ blk, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (listBitEnc fxListListEnc bs).length ≤ 20 * S := by
    intro bs hbs hok
    set QW := Q * W; set DQW := d * QW
    have h3QW : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
    have h3DQW : 3 ≤ DQW := le_trans h3QW (Nat.le_mul_of_pos_left QW hd_pos)
    have h0 := listBitEnc_bound_le fxListListEnc (xs := bs) (W := 9 * DQW) fun blk hblk => by
      have hb := hok blk hblk
      have hb0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := blk) (W := 4 * QW) fun p hp => by
        have hp1 := listBitEnc_fxComplex_le (hb.2 p hp).2; rw [(hb.2 p hp).1] at hp1
        calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
          _ = 4 * QW := by dsimp only [QW]; ring
      rw [hb.1] at hb0
      calc _ ≤ d * (9 * QW) := le_trans hb0 (Nat.mul_le_mul_left _ (by omega))
        _ = 9 * DQW := by dsimp only [DQW]; ring
    rw [hbs] at h0
    have h2ld : 2 ^ ℓ * d ≤ h := by
      calc 2 ^ ℓ * d ≤ twoL1 * d := Nat.mul_le_mul_right d (by dsimp only [twoL1]; rw [pow_succ]; omega)
        _ = h := hmul_hd
    calc _ ≤ 2 ^ ℓ * (19 * DQW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 19 * (2 ^ ℓ * d) * Q * W := by dsimp only [DQW, QW]; ring
      _ ≤ 19 * h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 19 h2ld))
      _ = 19 * S := by dsimp only [S]; ring
      _ ≤ 20 * S := by omega
  have huBEnc := hBlksEnc uBlks huB_len huB_mem
  have hv0BEnc := hBlksEnc v0Blks hv0B_len hv0B_mem
  have hv1BEnc := hBlksEnc v1Blks hv1B_len hv1B_mem
  set v01Blks := v0Blks.zip v1Blks
  set trs := uBlks.zip v01Blks
  have hv01Enc : (listBitEnc (pairBitEnc fxListListEnc fxListListEnc) v01Blks).length ≤ 80 * S := by
    have := listBitEnc_zip_length_le fxListListEnc fxListListEnc v0Blks v1Blks; dsimp only [v01Blks]; omega
  have htrsEnc : (listBitEnc dyadicTripleEnc trs).length ≤ 250 * S := by
    have := listBitEnc_zip_length_le fxListListEnc (pairBitEnc fxListListEnc fxListListEnc) uBlks v01Blks
    dsimp only [trs, dyadicTripleEnc]; omega
  have htrsLen : trs.length = 2 ^ ℓ := by simp [trs, v01Blks, huB_len, hv0B_len, hv1B_len]
  have htrsMem : ∀ tr ∈ trs, tr.1.length = d ∧ tr.2.1.length = d ∧ tr.2.2.length = d ∧
      (∀ p ∈ tr.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
      (∀ p ∈ tr.2.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
      (∀ p ∈ tr.2.2, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) := by
    intro tr htr
    have h1 := List.of_mem_zip htr
    have h2 := List.of_mem_zip h1.2
    have hu := huB_mem tr.1 h1.1
    have hv0 := hv0B_mem tr.2.1 h2.1
    have hv1 := hv1B_mem tr.2.2 h2.2
    exact ⟨hu.1, hv0.1, hv1.1, hu.2, hv0.2, hv1.2⟩
  -- Machine composition bounds for `dlTriples M`:
  have h2L1W : (natEnc (1 * twoL1)).length ≤ W := by rw [one_mul]; exact hEncLe twoL1 (by nlinarith only [hQ, h2ℓ1_le])
  have hdW : (natEnc (1 * d)).length ≤ W := by rw [one_mul]; exact hEncLe d (by nlinarith only [hQ, hd_le_h])
  let mPairLD := TM2Spec.pair dlTwoL1 dlD
  have ⟨hPLD_t, hPLD_s, hPLD_o⟩ := tm_pair_ts dlTwoL1 dlD inp h2L1_t h2L1_s hD_t hD_s hInL h2L1W hdW
  have hChHelper : ∀ (f : DyadicLevelIn → List (List FxComplex)) (mL : TM2Spec dyadicLevelInEnc fxListListEnc f)
      (ls : List (List FxComplex)),
      f inp = ls →
      mL.timeOf inp ≤ 100000 * S → mL.spaceOf inp ≤ 30000 * S →
      (fxListListEnc ls).length ≤ 9 * S →
      (listBitEnc fxListListEnc (chunkExactFast twoL1 d ls)).length ≤ 20 * S →
      (tmListChunkFast (listBitEnc fxComplexEnc) M).timeOf ((twoL1, d), ls) ≤ 40 * C0 * ((e + 1) * (S + h * TmE)) →
      (tmListChunkFast (listBitEnc fxComplexEnc) M).spaceOf ((twoL1, d), ls) ≤ 40 * C0 * (S + SmE) →
      (TM2Spec.comp (TM2Spec.pair mPairLD mL) (tmListChunkFast (listBitEnc fxComplexEnc) M)).timeOf inp ≤
        3 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) ∧
      (TM2Spec.comp (TM2Spec.pair mPairLD mL) (tmListChunkFast (listBitEnc fxComplexEnc) M)).spaceOf inp ≤
        3 * 10 ^ 9 * C0 * (S + SmE) := by
    intro f mL ls hfn hLt hLs hLE hChE hChT hChS
    have ⟨hP_t, hP_s, hP_o⟩ := tm_pair_ts mPairLD mL inp hPLD_t hPLD_s hLt hLs hInL hPLD_o (by rw [hfn]; exact hLE : _ ≤ 9 * S)
    have hStepT : (tmListChunkFast (listBitEnc fxComplexEnc) M).timeOf ((1 * twoL1, 1 * d), f inp) ≤
        40 * C0 * ((e + 1) * (S + h * TmE)) := by rw [one_mul, one_mul, hfn]; exact hChT
    have hStepS : (tmListChunkFast (listBitEnc fxComplexEnc) M).spaceOf ((1 * twoL1, 1 * d), f inp) ≤
        40 * C0 * (S + SmE) := by rw [one_mul, one_mul, hfn]; exact hChS
    have hOutE : (listBitEnc fxListListEnc (chunkExactFast (1 * twoL1) (1 * d) (f inp))).length ≤ 20 * S := by
      rw [one_mul, one_mul, hfn]; exact hChE
    have ⟨hC_t, hC_s⟩ := tm_comp_ts (TM2Spec.pair mPairLD mL) (tmListChunkFast (listBitEnc fxComplexEnc) M) inp
      hP_t hP_s hStepT hStepS hInL hP_o hOutE
    have hS_le : S ≤ (e + 1) * (S + h * TmE) := by
      calc S ≤ S + h * TmE := Nat.le_add_right _ _
        _ ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
    have hS_C0 : S ≤ C0 * ((e + 1) * (S + h * TmE)) := le_trans hS_le (Nat.le_mul_of_pos_left _ (by omega))
    have hS_C0s : S ≤ C0 * (S + SmE) := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have hEc1 : 40 * C0 * ((e + 1) * (S + h * TmE)) = 40 * (C0 * ((e + 1) * (S + h * TmE))) := by ring
    have hEc2 : 3 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) = 3 * 10 ^ 9 * (C0 * ((e + 1) * (S + h * TmE))) := by ring
    have hEc3 : 40 * C0 * (S + SmE) = 40 * (C0 * (S + SmE)) := by ring
    have hEc4 : 3 * 10 ^ 9 * C0 * (S + SmE) = 3 * 10 ^ 9 * (C0 * (S + SmE)) := by ring
    exact ⟨le_trans hC_t (by omega), le_trans hC_s (by omega)⟩
  have hUCh := hChHelper _ dlU U_list rfl hU_t hU_s (hListEnc U_list hUL hU_ok) hChU.2.2.1 hChU.2.2.2.1 hChU.2.2.2.2
  have hV0Ch := hChHelper _ dlV0 V0_list rfl hV0_t hV0_s (hListEnc V0_list hV0L hV0_ok) hChV0.2.2.1 hChV0.2.2.2.1 hChV0.2.2.2.2
  have hV1Ch := hChHelper _ dlV1 V1_list rfl hV1_t hV1_s (hListEnc V1_list hV1L hV1_ok) hChV1.2.2.1 hChV1.2.2.2.1 hChV1.2.2.2.2
  -- Parity splits:
  have hTpHelper : ∀ (b : Bool) (g : DyadicLevelIn → List (List (List FxComplex)))
      (mCh : TM2Spec dyadicLevelInEnc (listBitEnc fxListListEnc) g) (ch : List (List (List FxComplex))),
      g inp = ch →
      mCh.timeOf inp ≤ 3 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) →
      mCh.spaceOf inp ≤ 3 * 10 ^ 9 * C0 * (S + SmE) →
      (listBitEnc fxListListEnc ch).length ≤ 20 * S →
      (listBitEnc fxListListEnc (takeParity b ch)).length ≤ 20 * S →
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const dyadicLevelInEnc boolBitEnc b) mCh) (tmTakeParity fxListListEnc)).timeOf inp ≤
        15 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) ∧
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const dyadicLevelInEnc boolBitEnc b) mCh) (tmTakeParity fxListListEnc)).spaceOf inp ≤
        15 * 10 ^ 9 * C0 * (S + SmE) := by
    intro b g mCh ch hfn hCt hCs hChE hBE
    have hbt : (TM2Spec.const dyadicLevelInEnc boolBitEnc b).timeOf inp ≤ 310 * S := by
      have := tm2Spec_const_timeOf dyadicLevelInEnc boolBitEnc b inp; omega
    have hbs : (TM2Spec.const dyadicLevelInEnc boolBitEnc b).spaceOf inp ≤ 160 * S := by
      have := tm2Spec_const_spaceOf dyadicLevelInEnc boolBitEnc b inp; simp [boolBitEnc] at this; omega
    have ⟨hP_t, hP_s, hP_o⟩ := tm_pair_ts (TM2Spec.const dyadicLevelInEnc boolBitEnc b) mCh inp
      hbt hbs hCt hCs hInL (by simp [boolBitEnc] : _ ≤ 1) (by rw [hfn]; exact hChE : _ ≤ 20 * S)
    have htp := hCtp (b, ch) trivial
    have htpL : (pairBitEnc boolBitEnc (listBitEnc fxListListEnc) (b, ch)).length + 1 ≤ 25 * S := by
      rw [pairBitEnc_length]; simp [boolBitEnc]; omega
    have htpT : (tmTakeParity fxListListEnc).timeOf (b, g inp) ≤ 25 * C0 * S := by
      rw [hfn]; exact le_trans htp.1 (le_trans (Nat.mul_le_mul_left Ctp htpL) (by
        calc Ctp * (25 * S) = (25 * Ctp) * S := by ring
          _ ≤ (25 * C0) * S := Nat.mul_le_mul_right _ (by omega)
          _ = 25 * C0 * S := by ring))
    have htpS : (tmTakeParity fxListListEnc).spaceOf (b, g inp) ≤ 25 * C0 * S := by
      rw [hfn]; exact le_trans htp.2.1 (le_trans (Nat.mul_le_mul_left Ctp htpL) (by
        calc Ctp * (25 * S) = (25 * Ctp) * S := by ring
          _ ≤ (25 * C0) * S := Nat.mul_le_mul_right _ (by omega)
          _ = 25 * C0 * S := by ring))
    have ⟨hC_t, hC_s⟩ := tm_comp_ts _ (tmTakeParity fxListListEnc) inp hP_t hP_s htpT htpS hInL hP_o (by rw [hfn]; exact hBE : _ ≤ 20 * S)
    have hS_le : S ≤ (e + 1) * (S + h * TmE) := by
      calc S ≤ S + h * TmE := Nat.le_add_right _ _
        _ ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
    have hC0S_t : C0 * S ≤ C0 * ((e + 1) * (S + h * TmE)) := Nat.mul_le_mul_left C0 hS_le
    have hS_C0 : S ≤ C0 * ((e + 1) * (S + h * TmE)) := le_trans hS_le (Nat.le_mul_of_pos_left _ (by omega))
    have hC0S_s : C0 * S ≤ C0 * (S + SmE) := Nat.mul_le_mul_left C0 (Nat.le_add_right _ _)
    have hS_C0s : S ≤ C0 * (S + SmE) := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have hEt1 : 25 * C0 * S = 25 * (C0 * S) := by ring
    have hEt2 : 3 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) = 3 * 10 ^ 9 * (C0 * ((e + 1) * (S + h * TmE))) := by ring
    have hEt3 : 15 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) = 15 * 10 ^ 9 * (C0 * ((e + 1) * (S + h * TmE))) := by ring
    have hEt4 : 3 * 10 ^ 9 * C0 * (S + SmE) = 3 * 10 ^ 9 * (C0 * (S + SmE)) := by ring
    have hEt5 : 15 * 10 ^ 9 * C0 * (S + SmE) = 15 * 10 ^ 9 * (C0 * (S + SmE)) := by ring
    exact ⟨le_trans hC_t (by omega), le_trans hC_s (by omega)⟩
  let mUCh := TM2Spec.comp (TM2Spec.pair mPairLD dlU) (tmListChunkFast (listBitEnc fxComplexEnc) M)
  let mV0Ch := TM2Spec.comp (TM2Spec.pair mPairLD dlV0) (tmListChunkFast (listBitEnc fxComplexEnc) M)
  let mV1Ch := TM2Spec.comp (TM2Spec.pair mPairLD dlV1) (tmListChunkFast (listBitEnc fxComplexEnc) M)
  have hUB := hTpHelper false _ mUCh uCh (by simp [uCh, twoL1, d, inp]) hUCh.1 hUCh.2 hChU.2.2.1 huBEnc
  have hV0B := hTpHelper true _ mV0Ch v0Ch (by simp [v0Ch, twoL1, d, inp]) hV0Ch.1 hV0Ch.2 hChV0.2.2.1 hv0BEnc
  have hV1B := hTpHelper true _ mV1Ch v1Ch (by simp [v1Ch, twoL1, d, inp]) hV1Ch.1 hV1Ch.2 hChV1.2.2.1 hv1BEnc
  -- Zips:
  let mUBlks := TM2Spec.comp (TM2Spec.pair (TM2Spec.const dyadicLevelInEnc boolBitEnc false) mUCh) (tmTakeParity fxListListEnc)
  let mV0Blks := TM2Spec.comp (TM2Spec.pair (TM2Spec.const dyadicLevelInEnc boolBitEnc true) mV0Ch) (tmTakeParity fxListListEnc)
  let mV1Blks := TM2Spec.comp (TM2Spec.pair (TM2Spec.const dyadicLevelInEnc boolBitEnc true) mV1Ch) (tmTakeParity fxListListEnc)
  have hUB_fn : takeParity false (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) U_list) = uBlks := by
    simp [uBlks, uCh, twoL1, d]
  have hV0B_fn : takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V0_list) = v0Blks := by
    simp [v0Blks, v0Ch, twoL1, d]
  have hV1B_fn : takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V1_list) = v1Blks := by
    simp [v1Blks, v1Ch, twoL1, d]
  have ⟨hV01P_t, hV01P_s, hV01P_o⟩ := tm_pair_ts mV0Blks mV1Blks inp hV0B.1 hV0B.2 hV1B.1 hV1B.2 hInL
    (by dsimp only [inp]; rw [hV0B_fn]; exact hv0BEnc : _ ≤ 20 * S)
    (by dsimp only [inp]; rw [hV1B_fn]; exact hv1BEnc : _ ≤ 20 * S)
  have hz1 := hCz1 (v0Blks, v1Blks) trivial
  have hz1L : (pairBitEnc (listBitEnc fxListListEnc) (listBitEnc fxListListEnc) (v0Blks, v1Blks)).length + 1 ≤ 65 * S := by rw [pairBitEnc_length]; dsimp only; omega
  have hz1T : (tmZipList fxListListEnc fxListListEnc).timeOf
      (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V0_list),
       takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V1_list)) ≤ 65 * C0 * S := by
    rw [hV0B_fn, hV1B_fn]; exact le_trans hz1.1 (le_trans (Nat.mul_le_mul_left Cz1 hz1L) (by
      calc Cz1 * (65 * S) = (65 * Cz1) * S := by ring
        _ ≤ (65 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 65 * C0 * S := by ring))
  have hz1S : (tmZipList fxListListEnc fxListListEnc).spaceOf
      (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V0_list),
       takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V1_list)) ≤ 65 * C0 * S := by
    rw [hV0B_fn, hV1B_fn]; exact le_trans hz1.2.1 (le_trans (Nat.mul_le_mul_left Cz1 hz1L) (by
      calc Cz1 * (65 * S) = (65 * Cz1) * S := by ring
        _ ≤ (65 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 65 * C0 * S := by ring))
  let mV01Blks := TM2Spec.comp (TM2Spec.pair mV0Blks mV1Blks) (tmZipList fxListListEnc fxListListEnc)
  have hV01_fn : (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V0_list)).zip
      (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V1_list)) = v01Blks := by
    rw [hV0B_fn, hV1B_fn]
  have ⟨hV01_t, hV01_s⟩ := tm_comp_ts (TM2Spec.pair mV0Blks mV1Blks) (tmZipList fxListListEnc fxListListEnc) inp
    hV01P_t hV01P_s hz1T hz1S hInL hV01P_o (by dsimp only [inp]; rw [hV0B_fn, hV1B_fn]; exact hv01Enc : _ ≤ 80 * S)
  have ⟨hTrP_t, hTrP_s, hTrP_o⟩ := tm_pair_ts mUBlks mV01Blks inp hUB.1 hUB.2 hV01_t hV01_s hInL
    (by dsimp only [inp]; rw [hUB_fn]; exact huBEnc : _ ≤ 20 * S)
    (by dsimp only [inp]; rw [hV01_fn]; exact hv01Enc : _ ≤ 80 * S)
  have hz2 := hCz2 (uBlks, v01Blks) trivial
  have hz2L : (pairBitEnc (listBitEnc fxListListEnc) (listBitEnc (pairBitEnc fxListListEnc fxListListEnc)) (uBlks, v01Blks)).length + 1 ≤ 130 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hz2T : (tmZipList fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)).timeOf
      (takeParity false (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) U_list),
       (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V0_list)).zip
        (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V1_list))) ≤ 130 * C0 * S := by
    rw [hUB_fn, hV01_fn]; exact le_trans hz2.1 (le_trans (Nat.mul_le_mul_left Cz2 hz2L) (by
      calc Cz2 * (130 * S) = (130 * Cz2) * S := by ring
        _ ≤ (130 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 130 * C0 * S := by ring))
  have hz2S : (tmZipList fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)).spaceOf
      (takeParity false (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) U_list),
       (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V0_list)).zip
        (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * 2 ^ (e - 1 - ℓ)) V1_list))) ≤ 130 * C0 * S := by
    rw [hUB_fn, hV01_fn]; exact le_trans hz2.2.1 (le_trans (Nat.mul_le_mul_left Cz2 hz2L) (by
      calc Cz2 * (130 * S) = (130 * Cz2) * S := by ring
        _ ≤ (130 * C0) * S := Nat.mul_le_mul_right _ (by omega)
        _ = 130 * C0 * S := by ring))
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mUBlks mV01Blks) (tmZipList fxListListEnc (pairBitEnc fxListListEnc fxListListEnc)) inp
    hTrP_t hTrP_s hz2T hz2S hInL hTrP_o (by dsimp only [inp]; rw [hUB_fn, hV01_fn]; exact htrsEnc : _ ≤ 250 * S)
  have hS_le : S ≤ (e + 1) * (S + h * TmE) := by
    calc S ≤ S + h * TmE := Nat.le_add_right _ _
      _ ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  have hC0S_t : C0 * S ≤ C0 * ((e + 1) * (S + h * TmE)) := Nat.mul_le_mul_left C0 hS_le
  have hS_C0 : S ≤ C0 * ((e + 1) * (S + h * TmE)) := le_trans hS_le (Nat.le_mul_of_pos_left _ (by omega))
  have hC0S_s : C0 * S ≤ C0 * (S + SmE) := Nat.mul_le_mul_left C0 (Nat.le_add_right _ _)
  have hS_C0s : S ≤ C0 * (S + SmE) := le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  have hE1 : 65 * C0 * S = 65 * (C0 * S) := by ring
  have hE2 : 130 * C0 * S = 130 * (C0 * S) := by ring
  have hE3 : 15 * 10 ^ 9 * C0 * ((e + 1) * (S + h * TmE)) = 15 * 10 ^ 9 * (C0 * ((e + 1) * (S + h * TmE))) := by ring
  have hE4 : 15 * 10 ^ 9 * C0 * (S + SmE) = 15 * 10 ^ 9 * (C0 * (S + SmE)) := by ring
  have hE5 : 10 ^ 12 * C0 * ((e + 1) * (S + h * TmE)) = 10 ^ 12 * (C0 * ((e + 1) * (S + h * TmE))) := by ring
  have hE6 : 10 ^ 12 * C0 * (S + SmE) = 10 ^ 12 * (C0 * (S + SmE)) := by ring
  unfold dlTriples
  refine ⟨?_, ?_,
    by rw [hUB_fn, hV01_fn]; convert htrsEnc using 1; dsimp only [S]; ring,
    by rw [hUB_fn, hV01_fn]; exact htrsLen,
    by rw [hUB_fn, hV01_fn]; exact htrsMem⟩
  · exact le_trans hAll_t (by change _ ≤ 10 ^ 12 * C0 * ((e + 1) * (S + h * TmE)); omega)
  · exact le_trans hAll_s (by change _ ≤ 10 ^ 12 * C0 * (S + SmE); omega)

set_option maxHeartbeats 800000 in
/-- Helper bounds for `dlBranch0 M` (the `ℓ = 0` branch of `tmDyadicLevelPassFast M`). -/
private lemma dlBranch0_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), 0)
      let h := 2 ^ e
      let d := 2 ^ (e - 1)
      let out := dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list 0
      (dlBranch0 M).timeOf inp ≤
        C * (mulTimeBound M (8 * Q * d * B3) +
             (e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (dlBranch0 M).spaceOf inp ≤
        C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm +
             h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      out.length = 4 * Q * h ∧
      (listBitEnc fxComplexEnc out).length ≤ 30 * h * Q * W ∧
      (∀ z ∈ out, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
        (fxComplexEnc z).length ≤ 6 * B3 + 52) := by
  obtain ⟨Ctr, hCtr⟩ := dlTriples_bounds M
  obtain ⟨Cbm, hCbm⟩ := tmDyadicBlkMapStep_bounds M
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten fxComplexEnc
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend fxComplexEnc
  set C0 := Ctr + Cbm + Cfl + Crep + Capp + 20
  have hCtr_le : Ctr ≤ C0 := by dsimp only [C0]; omega
  have hCbm_le : Cbm ≤ C0 := by dsimp only [C0]; omega
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hCapp_le : Capp ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 12 * C0, fun B B3 Q e U_list V0_list V1_list W hB3 hQ he hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), 0)
  set h := 2 ^ e
  set d := 2 ^ (e - 1)
  set S := h * Q * W
  set TmD := mulTimeBound M (8 * Q * d * B3)
  set SmD := TmD * maxPushCount M.tm
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := TmD + (e + 1) * (S + h * TmE)
  set Stot := SmD + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have h2d_eq : 2 * d = h := by
    calc 2 * d = 2 ^ (e - 1) * 2 := by dsimp only [d]; ring
      _ = 2 ^ ((e - 1) + 1) := (pow_succ 2 (e - 1)).symm
      _ = h := by dsimp only [h]; congr 1; omega
  have hd_le_h : d ≤ h := by omega
  have hW_lo : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * h)).length + 100 ≤ W := by omega
  have hW_d : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * d)).length + 100 ≤ W := by
    have hle : (natEnc (8 * Q * d)).length ≤ (natEnc (8 * Q * h)).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (Nat.mul_le_mul_left (8 * Q) hd_le_h)
    omega
  have hW10 : 10 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := by omega
  have hQW_S : Q * W ≤ S := Nat.le_mul_of_pos_left (Q * W) hh_pos |> fun h1 => by
    calc Q * W ≤ h * (Q * W) := h1
      _ = S := by dsimp only [S]; ring
  have hQDW_S : Q * d * W ≤ S := by
    calc Q * d * W = d * Q * W := by ring
      _ ≤ h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q hd_le_h)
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
  have hDL : (natEnc (1 * d)).length ≤ W := by rw [one_mul]; exact hEncLe d (by nlinarith only [hQ, hd_le_h])
  have h2QDL : (natEnc (2 * Q * (1 * d))).length ≤ W := by rw [one_mul]; exact hEncLe _ (by nlinarith only [hQ, hd_le_h])
  have h4QL : (natEnc (4 * Q)).length ≤ W := hEncLe _ (by nlinarith only [hQ, hh_pos])
  have hBB3L : (nat2Enc (B, B3)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have h0L : (natEnc 0).length ≤ 1 := by simp [natEnc_length]
  -- Projections & triples:
  obtain ⟨hInL, hBB3_t, hBB3_s, hQ_t, hQ_s, _hL_t, _hL_s, _hU_t, _hU_s, _hV0_t, _hV0_s, _hV1_t, _hV1_s,
    hD_t, hD_s, _h2L1_t, _h2L1_s, h2QD_t, h2QD_s, h4Q_t, h4Q_s, _⟩ :=
    dlProj_bounds B B3 Q e 0 U_list V0_list V1_list W hQ he (by omega) hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  change (dyadicLevelInEnc inp).length ≤ 150 * S at hInL
  change dlBB3.timeOf inp ≤ 100000 * S at hBB3_t; change dlBB3.spaceOf inp ≤ 30000 * S at hBB3_s
  change dlQ.timeOf inp ≤ 100000 * S at hQ_t; change dlQ.spaceOf inp ≤ 30000 * S at hQ_s
  change dlD.timeOf inp ≤ 10 ^ 8 * S at hD_t; change dlD.spaceOf inp ≤ 10 ^ 8 * S at hD_s
  change dl2QD.timeOf inp ≤ 10 ^ 8 * S at h2QD_t; change dl2QD.spaceOf inp ≤ 10 ^ 8 * S at h2QD_s
  change dl4Q.timeOf inp ≤ 10 ^ 8 * S at h4Q_t; change dl4Q.spaceOf inp ≤ 10 ^ 8 * S at h4Q_s
  have hTr := hCtr B B3 Q e 0 U_list V0_list V1_list W hQ he (by omega) hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  dsimp only at hTr
  set trs := (takeParity false (chunkExactFast (1 * 2 ^ (0 + 1)) (1 * d) U_list)).zip
    ((takeParity true (chunkExactFast (1 * 2 ^ (0 + 1)) (1 * d) V0_list)).zip
     (takeParity true (chunkExactFast (1 * 2 ^ (0 + 1)) (1 * d) V1_list)))
  have hTr_t : (dlTriples M).timeOf inp ≤ C0 * Ttot := by
    have h1 : (e + 1) * (S + h * TmE) ≤ Ttot := by dsimp only [Ttot]; omega
    exact le_trans hTr.1 (Nat.mul_le_mul hCtr_le h1)
  have hTr_s : (dlTriples M).spaceOf inp ≤ C0 * Stot := by
    have h1 : S + SmE ≤ Stot := by dsimp only [Stot]; omega
    exact le_trans hTr.2.1 (Nat.mul_le_mul hCtr_le h1)
  have hTr_enc : (listBitEnc dyadicTripleEnc trs).length ≤ 250 * S := by
    convert hTr.2.2.1 using 1; dsimp only [S, h]; ring
  have hTr_len : trs.length = 1 := hTr.2.2.2.1
  have hTr_mem := hTr.2.2.2.2
  -- Scan over `trs` (length 1) with `ctx0 = (((B, B3), (Q, 1 * d)), 0)`:
  set ctx0 : DyadicBlkMapCtx := (((B, B3), (Q, 1 * d)), 0)
  have hCtx0L : (dyadicBlkMapCtxEnc ctx0).length ≤ 25 * W := by
    dsimp only [dyadicBlkMapCtxEnc, ctx0]; simp only [pairBitEnc_length, nat2Enc]
    omega
  have hScan := tmListScanMap_const_bounds
    (g := fun c tr => dyadicBlkMapStep c tr) (tmDyadicBlkMapStep M) ctx0 trs
    (25 * W) (50 * S) (C0 * (TmD + S)) (C0 * (SmD + S)) (50 * S) hCtx0L
    (fun tr htr => by
      have hm := hTr_mem tr htr
      have hbm := hCbm B B3 Q d 0 tr W hB3 hQ hd_pos (Nat.zero_le _) hW_d hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
      dsimp only at hbm
      have htrL : (dyadicTripleEnc tr).length ≤ 50 * S := by
        have hSlE : ∀ (sl : List (List FxComplex)), sl.length = d →
            (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc sl).length ≤ 9 * S := by
          intro sl hsl hok; set QW := Q * W
          have h0 := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := sl) (W := 4 * QW) fun p hp => by
            have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
            calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
              _ = 4 * QW := by dsimp only [QW]; ring
          rw [hsl] at h0; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
          calc _ ≤ d * (9 * QW) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
            _ = 9 * (Q * d * W) := by dsimp only [QW]; ring
            _ ≤ 9 * S := Nat.mul_le_mul_left 9 hQDW_S
        dsimp only [dyadicTripleEnc]; rw [pairBitEnc_length, pairBitEnc_length]
        have h1 := hSlE tr.1 hm.1 hm.2.2.2.1
        have h2 := hSlE tr.2.1 hm.2.1 hm.2.2.2.2.1
        have h3 := hSlE tr.2.2 hm.2.2.1 hm.2.2.2.2.2; omega
      have ht_le : (tmDyadicBlkMapStep M).timeOf (ctx0, tr) ≤ C0 * (TmD + S) := by
        dsimp only [ctx0]; rw [one_mul]
        exact le_trans hbm.1 (Nat.mul_le_mul hCbm_le (Nat.add_le_add_left hQDW_S TmD))
      have hs_le : (tmDyadicBlkMapStep M).spaceOf (ctx0, tr) ≤ C0 * (SmD + S) := by
        dsimp only [ctx0]; rw [one_mul]
        exact le_trans hbm.2.1 (Nat.mul_le_mul hCbm_le (Nat.add_le_add_left hQDW_S SmD))
      have ho_le : (listBitEnc fxComplexEnc (dyadicBlkMapStep ctx0 tr)).length ≤ 50 * S := by
        dsimp only [ctx0]; rw [one_mul]
        exact le_trans hbm.2.2.1 (by calc 50 * Q * d * W = 50 * (Q * d * W) := by ring
          _ ≤ 50 * S := Nat.mul_le_mul_left 50 hQDW_S)
      exact ⟨htrL, ht_le, hs_le, ho_le⟩)
  dsimp only at hScan
  set rows := listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx0 trs
  have hRowsL : (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 110 * S := by
    have h0 := hScan.2.2.2; rw [hTr_len, one_mul] at h0; omega
  have hBodyL : (listBitEnc fxComplexEnc rows.flatten).length ≤ 110 * S := by
    have hle : ∀ (ls : List (List FxComplex)), (listBitEnc fxComplexEnc ls.flatten).length ≤ (listBitEnc (listBitEnc fxComplexEnc) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hle rows) hRowsL
  -- Output length & entry bounds:
  have hBody_len : rows.flatten.length = 2 * Q * (3 * d - 2) := by
    rw [hScan.2.2.1]
    rcases hte : trs with _ | ⟨tr0, rest⟩
    · rw [hte] at hTr_len; simp at hTr_len
    · rw [hte] at hTr_len; have : rest = [] := by simpa using hTr_len
      subst this
      have htr0_mem : tr0 ∈ trs := by rw [hte]; exact List.mem_cons_self
      have hm := hTr_mem tr0 htr0_mem
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      unfold dyadicBlkMapStep; dsimp only [ctx0]; rw [one_mul, List.replicate_zero, List.append_nil]
      unfold dyadicBlockMulFn; rw [List.length_take]
      have hlen_p : (polyMulFxScaledPairFn ((B, B3), (dyadicPackU Q tr0.1, (dyadicPackV Q d tr0.2.1, dyadicPackV Q d tr0.2.2)))).length =
          2 * (4 * Q * d) := by
        obtain ⟨Cpm, hCpm⟩ := tmPolyMulFxScaledPair_bounds M
        have huP : (dyadicPackU Q tr0.1).length = 4 * Q * d := by
          rw [dyadicPackU_length tr0.1 (fun p hp => (hm.2.2.2.1 p hp).1), hm.1, Nat.sub_zero]
        have hv0P : (dyadicPackV Q d tr0.2.1).length = 4 * Q * d :=
          dyadicPackV_length tr0.2.1 hm.2.1 (fun p hp => (hm.2.2.2.2.1 p hp).1)
        have hv1P : (dyadicPackV Q d tr0.2.2).length = 4 * Q * d :=
          dyadicPackV_length tr0.2.2 hm.2.2.1 (fun p hp => (hm.2.2.2.2.2 p hp).1)
        have hzero : (fxComplexEnc (0, 0)).length ≤ W := by rw [fxComplexEnc_zero_len]; omega
        have huE : ∀ z ∈ dyadicPackU Q tr0.1, (fxComplexEnc z).length ≤ W := by
          intro z hz; unfold dyadicPackU at hz
          rw [listScanMap_constState_eq (g := fun pad p => p ++ pad), List.mem_flatten] at hz
          rcases hz with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
          rcases List.mem_append.mp hzl with h1 | h2
          · exact (hm.2.2.2.1 p hp).2 z h1
          · rw [List.eq_of_mem_replicate h2]; exact hzero
        have hvE : ∀ (sl : List (List FxComplex)), (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
            ∀ z ∈ dyadicPackV Q d sl, (fxComplexEnc z).length ≤ W := by
          intro sl hok z hz; unfold dyadicPackV at hz
          rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)] at hz
          rcases List.mem_append.mp hz with h1 | h2
          · rcases List.mem_flatten.mp h1 with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
            rcases List.mem_append.mp hzl with h1a | h1b
            · exact (hok p (List.mem_reverse.mp hp)).2 z h1a
            · rw [List.eq_of_mem_replicate h1b]; exact hzero
          · rw [List.eq_of_mem_replicate h2]; exact hzero
        exact (hCpm B B3 (4 * Q * d) _ _ _ W (by nlinarith only [hQ, hd_pos]) huP hv0P hv1P
          (by omega) huE (hvE _ hm.2.2.2.2.1) (hvE _ hm.2.2.2.2.2)).2.2.1
      rw [hlen_p]
      have : 2 * Q * (3 * d - 2) ≤ 2 * (4 * Q * d) := by
        have : 3 * d - 2 ≤ 4 * d := by omega
        calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ this
          _ = 2 * (4 * Q * d) := by ring
      omega
  have hBody_mem : ∀ z ∈ rows.flatten, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
      (fxComplexEnc z).length ≤ 6 * B3 + 52 := by
    intro z hz; rw [hScan.2.2.1, List.mem_flatten] at hz
    rcases hz with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨tr, htr, rfl⟩
    have hm := hTr_mem tr htr
    have hbm := hCbm B B3 Q d 0 tr W hB3 hQ hd_pos (Nat.zero_le _) hW_d hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
    dsimp only [ctx0] at hzl; rw [one_mul] at hzl
    exact hbm.2.2.2 z hzl
  set out := List.replicate (2 * Q * (1 * d)) (0, 0) ++ rows.flatten ++ List.replicate (4 * Q) (0, 0)
  have hOut_eq : dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list 0 = out := by
    unfold dyadicLevelPassFastFn; simp only [↓reduceIte, Nat.sub_zero, one_mul, out, rows, ctx0, trs, d]
  have hOut_len : out.length = 4 * Q * h := by
    dsimp only [out]; simp only [List.length_append, List.length_replicate, hBody_len, one_mul]
    have h1 : 2 * Q * d + 2 * Q * (3 * d - 2) + 4 * Q = 4 * Q * (2 * d) := by
      have : 2 ≤ 3 * d := by omega
      zify [this]; ring
    rw [h1, h2d_eq]
  have hOut_mem : ∀ z ∈ out, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
      (fxComplexEnc z).length ≤ 6 * B3 + 52 := by
    intro z hz; dsimp only [out] at hz
    rcases List.mem_append.mp hz with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · rw [List.eq_of_mem_replicate h1a]; exact ⟨by positivity, by positivity, by rw [fxComplexEnc_zero_len]; omega⟩
      · exact hBody_mem z h1b
    · rw [List.eq_of_mem_replicate h2]; exact ⟨by positivity, by positivity, by rw [fxComplexEnc_zero_len]; omega⟩
  have hOut_enc : (listBitEnc fxComplexEnc out).length ≤ 30 * S := by
    have h0 := listBitEnc_fxComplex_le (xs := out) (W := W) (fun z hz => le_trans (hOut_mem z hz).2.2 (by omega))
    rw [hOut_len] at h0
    calc _ ≤ (4 * Q * h) * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 16 * S := by dsimp only [S]; ring
      _ ≤ 30 * S := by omega
  -- Sub-machine bounds for `dlBranch0 M`:
  let mZ := TM2Spec.const dyadicLevelInEnc natEnc 0
  let mZfx := TM2Spec.const dyadicLevelInEnc fxComplexEnc (0, 0)
  let mCtx := TM2Spec.pair (TM2Spec.pair dlBB3 (TM2Spec.pair dlQ dlD)) mZ
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx (dlTriples M))
    (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M))
  let mBody := TM2Spec.comp mScan (tmListFlatten fxComplexEnc)
  let mLead := TM2Spec.comp (TM2Spec.pair dl2QD mZfx) (tmReplicate fxComplexEnc)
  let mTail := TM2Spec.comp (TM2Spec.pair dl4Q mZfx) (tmReplicate fxComplexEnc)
  let mLB := TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)
  have hZ_t : mZ.timeOf inp ≤ 310 * S := by have := tm2Spec_const_timeOf dyadicLevelInEnc natEnc 0 inp; dsimp only [mZ]; omega
  have hZ_s : mZ.spaceOf inp ≤ 160 * S := by have := tm2Spec_const_spaceOf dyadicLevelInEnc natEnc 0 inp; dsimp only [mZ]; simp [natEnc_length] at this; omega
  have hZfx_t : mZfx.timeOf inp ≤ 310 * S := by have := tm2Spec_const_timeOf dyadicLevelInEnc fxComplexEnc (0, 0) inp; dsimp only [mZfx]; omega
  have hZfx_s : mZfx.spaceOf inp ≤ 160 * S := by have := tm2Spec_const_spaceOf dyadicLevelInEnc fxComplexEnc (0, 0) inp; dsimp only [mZfx]; rw [fxComplexEnc_zero_len] at this; omega
  have ⟨hQD_t, hQD_s, hQD_o⟩ := tm_pair_ts dlQ dlD inp hQ_t hQ_s hD_t hD_s hInL hQL hDL
  have ⟨hHdr_t, hHdr_s, hHdr_o⟩ := tm_pair_ts dlBB3 (TM2Spec.pair dlQ dlD) inp hBB3_t hBB3_s hQD_t hQD_s hInL hBB3L hQD_o
  have ⟨hCtx_t, hCtx_s, hCtx_o⟩ := tm_pair_ts (TM2Spec.pair dlBB3 (TM2Spec.pair dlQ dlD)) mZ inp hHdr_t hHdr_s hZ_t hZ_s hInL hHdr_o h0L
  have ⟨hCT_t, hCT_s, hCT_o⟩ := tm_pair_ts mCtx (dlTriples M) inp hCtx_t hCtx_s hTr_t hTr_s hInL hCtx0L hTr_enc
  have hScan_t0 : (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).timeOf (ctx0, trs) ≤ 5000 * C0 * Ttot := by
    have h0 := hScan.1; rw [hTr_len, one_mul] at h0
    have h1 : C0 * (TmD + S) = C0 * TmD + C0 * S := by ring
    have h2 : C0 * TmD ≤ C0 * Ttot := Nat.mul_le_mul_left C0 (by dsimp only [Ttot]; omega)
    have h3 : 5000 * C0 * Ttot = 5000 * (C0 * Ttot) := by ring
    exact le_trans h0 (by omega)
  have hScan_s0 : (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).spaceOf (ctx0, trs) ≤ 5000 * C0 * Stot := by
    have h0 := hScan.2.1
    have h1 : C0 * (SmD + S) = C0 * SmD + C0 * S := by ring
    have h2 : C0 * SmD ≤ C0 * Stot := Nat.mul_le_mul_left C0 (by dsimp only [Stot]; omega)
    have h3 : 5000 * C0 * Stot = 5000 * (C0 * Stot) := by ring
    exact le_trans h0 (by omega)
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts (TM2Spec.pair mCtx (dlTriples M))
    (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M))
    inp hCT_t hCT_s hScan_t0 hScan_s0 hInL hCT_o hRowsL
  have hFl_ts : (tmListFlatten fxComplexEnc).timeOf rows ≤ 120 * C0 * S ∧
      (tmListFlatten fxComplexEnc).spaceOf rows ≤ 120 * C0 * S := by
    have h0 := hCfl rows trivial
    have h1 : (listBitEnc (listBitEnc fxComplexEnc) rows).length + 1 ≤ 120 * S := by omega
    have h2 : Cfl * (120 * S) ≤ 120 * C0 * S := by
      calc Cfl * (120 * S) = (120 * Cfl) * S := by ring
        _ ≤ (120 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 120 hCfl_le)
        _ = 120 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2)⟩
  have ⟨hBody_t, hBody_s⟩ := tm_comp_ts mScan (tmListFlatten fxComplexEnc) inp hSc_t hSc_s hFl_ts.1 hFl_ts.2 hInL hRowsL hBodyL
  -- Lead & tail replicates + appends:
  have hRepZeros : ∀ k : ℕ, k ≤ 4 * Q * h → (natEnc k).length ≤ W →
      (listBitEnc fxComplexEnc (List.replicate k (0, 0))).length ≤ 10 * S ∧
      (tmReplicate fxComplexEnc).timeOf (k, (0, 0)) ≤ 10 * C0 * S ∧
      (tmReplicate fxComplexEnc).spaceOf (k, (0, 0)) ≤ 10 * C0 * S := fun k hk hkl => by
    have h0 := listBitEnc_fxComplex_le (xs := List.replicate k (0, 0)) (W := 5)
      (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0
    have henc : (listBitEnc fxComplexEnc (List.replicate k (0, 0))).length ≤ 10 * S := by
      have : k * 12 ≤ 10 * S := by
        calc k * 12 ≤ (4 * Q * h) * 12 := Nat.mul_le_mul_right 12 hk
          _ = (h * Q) * 48 := by ring
          _ ≤ (h * Q) * (10 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 10 * S := by dsimp only [S]; ring
      exact le_trans h0 this
    have hr := hCrep (k, (0, 0)) trivial
    have h1 : (k + 1) * ((natEnc k).length + (fxComplexEnc (0, 0)).length + 1) ≤ 10 * S := by
      rw [fxComplexEnc_zero_len]
      have ha : k + 1 ≤ 5 * (h * Q) := by nlinarith only [hk, hQ, hh_pos]
      have hb : (natEnc k).length + 5 + 1 ≤ 2 * W := by omega
      calc _ ≤ (5 * (h * Q)) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 10 * S := by dsimp only [S]; ring
    have h2 : Crep * (10 * S) ≤ 10 * C0 * S := by
      calc Crep * (10 * S) = (10 * Crep) * S := by ring
        _ ≤ (10 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hCrep_le)
        _ = 10 * C0 * S := by ring
    exact ⟨henc, le_trans hr.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2),
      le_trans hr.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2)⟩
  have hRL := hRepZeros (2 * Q * (1 * d)) (by rw [one_mul]; nlinarith only [hQ, hd_le_h]) h2QDL
  have hRT := hRepZeros (4 * Q) (by nlinarith only [hQ, hh_pos]) h4QL
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts dl2QD mZfx inp h2QD_t h2QD_s hZfx_t hZfx_s hInL h2QDL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have ⟨hLead_t, hLead_s⟩ := tm_comp_ts (TM2Spec.pair dl2QD mZfx) (tmReplicate fxComplexEnc) inp hLp_t hLp_s hRL.2.1 hRL.2.2 hInL hLp_o hRL.1
  have ⟨hTp_t, hTp_s, hTp_o⟩ := tm_pair_ts dl4Q mZfx inp h4Q_t h4Q_s hZfx_t hZfx_s hInL h4QL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
  have ⟨hTail_t, hTail_s⟩ := tm_comp_ts (TM2Spec.pair dl4Q mZfx) (tmReplicate fxComplexEnc) inp hTp_t hTp_s hRT.2.1 hRT.2.2 hInL hTp_o hRT.1
  have hLBL : (listBitEnc fxComplexEnc (List.replicate (2 * Q * (1 * d)) (0, 0) ++ rows.flatten)).length ≤ 120 * S := by
    rw [listBitEnc_append, List.length_append]; omega
  have ⟨hLBp_t, hLBp_s, hLBp_o⟩ := tm_pair_ts mLead mBody inp hLead_t hLead_s hBody_t hBody_s hInL hRL.1 hBodyL
  have hApp1_ts : (tmListAppend fxComplexEnc).timeOf (List.replicate (2 * Q * (1 * d)) (0, 0), rows.flatten) ≤ 140 * C0 * S ∧
      (tmListAppend fxComplexEnc).spaceOf (List.replicate (2 * Q * (1 * d)) (0, 0), rows.flatten) ≤ 140 * C0 * S := by
    have h0 := hCapp (List.replicate (2 * Q * (1 * d)) (0, 0), rows.flatten) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (List.replicate (2 * Q * (1 * d)) (0, 0), rows.flatten)).length + 1 ≤ 140 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Capp * (140 * S) ≤ 140 * C0 * S := by
      calc Capp * (140 * S) = (140 * Capp) * S := by ring
        _ ≤ (140 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 140 hCapp_le)
        _ = 140 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2)⟩
  have ⟨hLB_t, hLB_s⟩ := tm_comp_ts (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc) inp hLBp_t hLBp_s hApp1_ts.1 hApp1_ts.2 hInL hLBp_o hLBL
  have ⟨hLBTp_t, hLBTp_s, hLBTp_o⟩ := tm_pair_ts mLB mTail inp hLB_t hLB_s hTail_t hTail_s hInL hLBL hRT.1
  have hApp2_ts : (tmListAppend fxComplexEnc).timeOf (List.replicate (2 * Q * (1 * d)) (0, 0) ++ rows.flatten, List.replicate (4 * Q) (0, 0)) ≤ 260 * C0 * S ∧
      (tmListAppend fxComplexEnc).spaceOf (List.replicate (2 * Q * (1 * d)) (0, 0) ++ rows.flatten, List.replicate (4 * Q) (0, 0)) ≤ 260 * C0 * S := by
    have h0 := hCapp (List.replicate (2 * Q * (1 * d)) (0, 0) ++ rows.flatten, List.replicate (4 * Q) (0, 0)) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (List.replicate (2 * Q * (1 * d)) (0, 0) ++ rows.flatten, List.replicate (4 * Q) (0, 0))).length + 1 ≤ 260 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Capp * (260 * S) ≤ 260 * C0 * S := by
      calc Capp * (260 * S) = (260 * Capp) * S := by ring
        _ ≤ (260 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 260 hCapp_le)
        _ = 260 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2)⟩
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mLB mTail) (tmListAppend fxComplexEnc) inp hLBTp_t hLBTp_s hApp2_ts.1 hApp2_ts.2 hInL hLBTp_o hOut_enc
  have hE1 : 5000 * C0 * Ttot = 5000 * (C0 * Ttot) := by ring
  have hE2 : 5000 * C0 * Stot = 5000 * (C0 * Stot) := by ring
  have hE3 : 120 * C0 * S = 120 * (C0 * S) := by ring
  have hE4 : 10 * C0 * S = 10 * (C0 * S) := by ring
  have hE5 : 140 * C0 * S = 140 * (C0 * S) := by ring
  have hE6 : 260 * C0 * S = 260 * (C0 * S) := by ring
  have hE7 : 10 ^ 12 * C0 * Ttot = 10 ^ 12 * (C0 * Ttot) := by ring
  have hE8 : 10 ^ 12 * C0 * Stot = 10 ^ 12 * (C0 * Stot) := by ring
  unfold dlBranch0
  refine ⟨?_, ?_, by rw [hOut_eq]; exact hOut_len,
    by rw [hOut_eq]; convert hOut_enc using 1; dsimp only [S, h]; ring,
    by rw [hOut_eq]; exact hOut_mem⟩
  · exact le_trans hAll_t (by change _ ≤ 10 ^ 12 * C0 * Ttot; omega)
  · exact le_trans hAll_s (by change _ ≤ 10 ^ 12 * C0 * Stot; omega)

set_option maxHeartbeats 600000 in
private lemma dlBranchPos_scan_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (sub : List DyadicTriple) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e → 1 ≤ ℓ → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      sub.length = 2 ^ (ℓ - 1) →
      (∀ tr ∈ sub, tr.1.length = 2 ^ (e - 1 - ℓ) ∧ tr.2.1.length = 2 ^ (e - 1 - ℓ) ∧
        tr.2.2.length = 2 ^ (e - 1 - ℓ) ∧
        (∀ p ∈ tr.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
        (∀ p ∈ tr.2.1, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) ∧
        (∀ p ∈ tr.2.2, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W)) →
      let h := 2 ^ e
      let d := 2 ^ (e - 1 - ℓ)
      let ctx1 : DyadicBlkMapCtx := (((B, B3), (Q, 1 * d)), 2 * Q * (1 * d + 2))
      let rows := listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx1 sub
      (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
        (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).timeOf (ctx1, sub) ≤
        C * (2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) + h * Q * W) ∧
      (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
        (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).spaceOf (ctx1, sub) ≤
        C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm + h * Q * W) ∧
      (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 110 * (h * Q * W) ∧
      (listBitEnc fxComplexEnc rows.flatten).length ≤ 110 * (h * Q * W) ∧
      rows.flatten.length = 2 * Q * h ∧
      (∀ z ∈ rows.flatten, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
        (fxComplexEnc z).length ≤ 6 * B3 + 52) := by
  obtain ⟨Cbm, hCbm⟩ := tmDyadicBlkMapStep_bounds M
  obtain ⟨Cpm, hCpm⟩ := tmPolyMulFxScaledPair_bounds M
  set C0 := Cbm + 10
  have hCbm_le : Cbm ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨5000 * C0, fun B B3 Q e ℓ sub W hB3 hQ he hℓ1 hℓ hW hsubL hsubM => ?_⟩
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set S := h * Q * W
  set TmD := mulTimeBound M (8 * Q * d * B3)
  set SmD := TmD * maxPushCount M.tm
  set ctx1 : DyadicBlkMapCtx := (((B, B3), (Q, 1 * d)), 2 * Q * (1 * d + 2))
  set rows := listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx1 sub
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have hpow_half : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
    calc 2 ^ ℓ = 2 ^ ((ℓ - 1) + 1) := by rw [← hℓ_eq]
      _ = 2 * 2 ^ (ℓ - 1) := by rw [pow_succ]; ring
  have h4half_d : 4 * 2 ^ (ℓ - 1) * d = h := by
    calc 4 * 2 ^ (ℓ - 1) * d = 2 ^ 2 * 2 ^ (ℓ - 1) * 2 ^ (e - 1 - ℓ) := by dsimp only [d]; ring
      _ = 2 ^ (2 + (ℓ - 1) + (e - 1 - ℓ)) := by rw [← pow_add, ← pow_add]
      _ = h := by dsimp only [h]; congr 1; omega
  have hhalf_d_le : 2 ^ (ℓ - 1) * d ≤ h := by
    have h4 : 4 * (2 ^ (ℓ - 1) * d) = h := by rw [← mul_assoc]; exact h4half_d
    omega
  have hd_le_h : d ≤ h := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ 2 ^ (ℓ - 1) * d := Nat.mul_le_mul_right d Nat.one_le_two_pow
      _ ≤ h := hhalf_d_le
  have hW10 : 10 ≤ W := by omega
  have hW_d : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * d)).length + 100 ≤ W := by
    have hle : (natEnc (8 * Q * d)).length ≤ (natEnc (8 * Q * h)).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (Nat.mul_le_mul_left (8 * Q) hd_le_h)
    omega
  have hEncLe : ∀ k, k ≤ 8 * Q * h → (natEnc k).length ≤ W := fun k hk => by
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hk) (by rw [← natEnc_length]; omega)
  have hQL := hEncLe Q (by nlinarith only [hQ, hh_pos])
  have hDL : (natEnc (1 * d)).length ≤ W := by rw [one_mul]; exact hEncLe d (by nlinarith only [hQ, hd_le_h])
  have hGapL : (natEnc (2 * Q * (1 * d + 2))).length ≤ W := by
    rw [one_mul]; exact hEncLe _ (by
      have h1 : d + 2 ≤ 4 * h := by omega
      calc 2 * Q * (d + 2) ≤ 2 * Q * (4 * h) := Nat.mul_le_mul_left _ h1
        _ = 8 * Q * h := by ring)
  have hCtx1L : (dyadicBlkMapCtxEnc ctx1).length ≤ 25 * W := by
    dsimp only [dyadicBlkMapCtxEnc, ctx1]; simp only [pairBitEnc_length, nat2Enc]; omega
  have hQDW_pos : 2 ≤ Q * d * W := by
    have h1 : 1 ≤ Q * d := Nat.mul_pos hQ hd_pos
    nlinarith only [h1, hW10]
  have hW_QDW : W ≤ Q * d * W := by
    have : 1 ≤ Q * d := Nat.mul_pos hQ hd_pos
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (Q * d) * W := Nat.mul_le_mul_right W this
  have hQDW_S : Q * d * W ≤ S := by
    calc Q * d * W = d * Q * W := by ring
      _ ≤ h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q hd_le_h)
  have hW_S : W ≤ S := le_trans hW_QDW hQDW_S
  have hSc := tmListScanMap_const_bounds
    (g := fun c tr => dyadicBlkMapStep c tr) (tmDyadicBlkMapStep M) ctx1 sub
    (25 * W) (50 * (Q * d * W)) (C0 * (TmD + Q * d * W)) (C0 * (SmD + Q * d * W)) (50 * (Q * d * W)) hCtx1L
    (fun tr htr => by
      have hm := hsubM tr htr
      have hpad : 2 * Q * (d + 2) ≤ 8 * Q * d := by nlinarith only [hQ, hd_pos]
      have hbm := hCbm B B3 Q d (2 * Q * (d + 2)) tr W hB3 hQ hd_pos hpad hW_d
        hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
      dsimp only at hbm
      have htrL : (dyadicTripleEnc tr).length ≤ 50 * (Q * d * W) := by
        have hSlE : ∀ (sl : List (List FxComplex)), sl.length = d →
            (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc sl).length ≤ 9 * (Q * d * W) := by
          intro sl hsl hok; set QW := Q * W
          have h0' := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := sl) (W := 4 * QW) fun p hp => by
            have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
            calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
              _ = 4 * QW := by dsimp only [QW]; ring
          rw [hsl] at h0'; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
          calc _ ≤ d * (9 * QW) := le_trans h0' (Nat.mul_le_mul_left _ (by omega))
            _ = 9 * (Q * d * W) := by dsimp only [QW]; ring
        dsimp only [dyadicTripleEnc]; rw [pairBitEnc_length, pairBitEnc_length]
        have h1 := hSlE tr.1 hm.1 hm.2.2.2.1
        have h2 := hSlE tr.2.1 hm.2.1 hm.2.2.2.2.1
        have h3 := hSlE tr.2.2 hm.2.2.1 hm.2.2.2.2.2; omega
      have ht_le : (tmDyadicBlkMapStep M).timeOf (ctx1, tr) ≤ C0 * (TmD + Q * d * W) := by
        dsimp only [ctx1]; rw [one_mul]; exact le_trans hbm.1 (Nat.mul_le_mul_right _ hCbm_le)
      have hs_le : (tmDyadicBlkMapStep M).spaceOf (ctx1, tr) ≤ C0 * (SmD + Q * d * W) := by
        dsimp only [ctx1]; rw [one_mul]; exact le_trans hbm.2.1 (Nat.mul_le_mul_right _ hCbm_le)
      have ho_le : (listBitEnc fxComplexEnc (dyadicBlkMapStep ctx1 tr)).length ≤ 50 * (Q * d * W) := by
        dsimp only [ctx1]; rw [one_mul]; convert hbm.2.2.1 using 1; ring
      exact ⟨htrL, ht_le, hs_le, ho_le⟩)
  dsimp only at hSc
  have hsubE : (listBitEnc dyadicTripleEnc sub).length ≤ 110 * S := by
    have h0' := listBitEnc_bound_le dyadicTripleEnc (xs := sub) (W := 50 * (Q * d * W)) fun tr htr => by
      have hm := hsubM tr htr
      have hSlE : ∀ (sl : List (List FxComplex)), sl.length = d →
          (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc sl).length ≤ 9 * (Q * d * W) := by
        intro sl hsl hok; set QW := Q * W
        have h0'' := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := sl) (W := 4 * QW) fun p hp => by
          have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
          calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
            _ = 4 * QW := by dsimp only [QW]; ring
        rw [hsl] at h0''; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
        calc _ ≤ d * (9 * QW) := le_trans h0'' (Nat.mul_le_mul_left _ (by omega))
          _ = 9 * (Q * d * W) := by dsimp only [QW]; ring
      dsimp only [dyadicTripleEnc]; rw [pairBitEnc_length, pairBitEnc_length]
      have h1' := hSlE tr.1 hm.1 hm.2.2.2.1
      have h2' := hSlE tr.2.1 hm.2.1 hm.2.2.2.2.1
      have h3' := hSlE tr.2.2 hm.2.2.1 hm.2.2.2.2.2; omega
    rw [hsubL] at h0'
    calc _ ≤ 2 ^ (ℓ - 1) * (102 * (Q * d * W)) := le_trans h0' (Nat.mul_le_mul_left _ (by omega))
      _ = 102 * (2 ^ (ℓ - 1) * d) * Q * W := by ring
      _ ≤ 102 * h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 102 hhalf_d_le))
      _ = 102 * S := by dsimp only [S]; ring
      _ ≤ 110 * S := by omega
  have hRL : (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 110 * S := by
    have h0 := hSc.2.2.2; rw [hsubL] at h0
    calc _ ≤ 2 ^ (ℓ - 1) * (102 * (Q * d * W)) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 102 * (2 ^ (ℓ - 1) * d) * Q * W := by ring
      _ ≤ 102 * h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 102 hhalf_d_le))
      _ = 102 * S := by dsimp only [S]; ring
      _ ≤ 110 * S := by omega
  have hFL : (listBitEnc fxComplexEnc rows.flatten).length ≤ 110 * S := by
    have hle : ∀ (ls : List (List FxComplex)), (listBitEnc fxComplexEnc ls.flatten).length ≤ (listBitEnc (listBitEnc fxComplexEnc) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc_cons]; omega
    exact le_trans (hle rows) hRL
  have hSt_t : (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).timeOf (ctx1, sub) ≤
      5000 * C0 * (2 ^ ℓ * TmD + S) := by
    have h0 := hSc.1; rw [hsubL] at h0
    have h1 : 2 * (C0 * (TmD + Q * d * W)) + 24 * (25 * W) + 10 * (50 * (Q * d * W)) +
        8 * (50 * (Q * d * W)) + 60 ≤ 2 * (C0 * TmD) + 1600 * (C0 * (Q * d * W)) := by
      have hc1 : C0 * (TmD + Q * d * W) = C0 * TmD + C0 * (Q * d * W) := by ring
      have hc2 : Q * d * W ≤ C0 * (Q * d * W) := Nat.le_mul_of_pos_left _ h1_C0
      omega
    have h2 : 2 ^ (ℓ - 1) * (2 * (C0 * TmD) + 1600 * (C0 * (Q * d * W))) ≤
        2 * (C0 * (2 ^ ℓ * TmD)) + 1600 * (C0 * S) := by
      have hb1 : 2 ^ (ℓ - 1) * (2 * (C0 * TmD)) = C0 * (2 ^ ℓ * TmD) := by rw [hpow_half]; ring
      have hb2 : 2 ^ (ℓ - 1) * (1600 * (C0 * (Q * d * W))) ≤ 1600 * (C0 * S) := by
        calc _ = 1600 * (C0 * ((2 ^ (ℓ - 1) * d) * Q * W)) := by ring
          _ ≤ 1600 * (C0 * (h * Q * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q hhalf_d_le)))
          _ = 1600 * (C0 * S) := rfl
      rw [Nat.mul_add, hb1]; omega
    have ha := le_trans (Nat.mul_le_mul_left _ h1) h2
    have hE : 5000 * C0 * (2 ^ ℓ * TmD + S) = 5000 * (C0 * (2 ^ ℓ * TmD)) + 5000 * (C0 * S) := by ring
    have hSC : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
    have hRL' : (listBitEnc (listBitEnc fxComplexEnc) (listScanMap (fun p => (p.1, dyadicBlkMapStep p.1 p.2)) ctx1 sub)).length ≤ 110 * S := hRL
    exact le_trans h0 (by omega)
  have hSt_s : (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).spaceOf (ctx1, sub) ≤
      5000 * C0 * (SmD + S) := by
    have h0 := hSc.2.1
    have hRL' : (listBitEnc (listBitEnc fxComplexEnc) (listScanMap (fun p => (p.1, dyadicBlkMapStep p.1 p.2)) ctx1 sub)).length ≤ 110 * S := hRL
    have h1 : C0 * (SmD + Q * d * W) = C0 * SmD + C0 * (Q * d * W) := by ring
    have h3 : C0 * (Q * d * W) ≤ C0 * S := Nat.mul_le_mul_left C0 hQDW_S
    have hSC : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
    have h4 : 5000 * C0 * (SmD + S) = 5000 * (C0 * SmD) + 5000 * (C0 * S) := by ring
    exact le_trans h0 (by omega)
  have hFlatLen : rows.flatten.length = 2 * Q * h := by
    dsimp only [rows]; rw [hSc.2.2.1]
    have heach : ∀ tr ∈ sub, (dyadicBlkMapStep ctx1 tr).length = 8 * Q * d := by
      intro tr htr; have hm := hsubM tr htr
      have huP : (dyadicPackU Q tr.1).length = 4 * Q * d := by
        rw [dyadicPackU_length tr.1 (fun p hp => (hm.2.2.2.1 p hp).1), hm.1]
      have hv0P : (dyadicPackV Q d tr.2.1).length = 4 * Q * d :=
        dyadicPackV_length tr.2.1 hm.2.1 (fun p hp => (hm.2.2.2.2.1 p hp).1)
      have hv1P : (dyadicPackV Q d tr.2.2).length = 4 * Q * d :=
        dyadicPackV_length tr.2.2 hm.2.2.1 (fun p hp => (hm.2.2.2.2.2 p hp).1)
      have hzero : (fxComplexEnc (0, 0)).length ≤ W := by rw [fxComplexEnc_zero_len]; omega
      have huE : ∀ z ∈ dyadicPackU Q tr.1, (fxComplexEnc z).length ≤ W := by
        intro z hz; unfold dyadicPackU at hz
        rw [listScanMap_constState_eq (g := fun pad p => p ++ pad), List.mem_flatten] at hz
        rcases hz with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hzl with h1 | h2
        · exact (hm.2.2.2.1 p hp).2 z h1
        · rw [List.eq_of_mem_replicate h2]; exact hzero
      have hvE : ∀ (sl : List (List FxComplex)), (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
          ∀ z ∈ dyadicPackV Q d sl, (fxComplexEnc z).length ≤ W := by
        intro sl hok z hz; unfold dyadicPackV at hz
        rw [listScanMap_constState_eq (g := fun pad p => p ++ pad)] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · rcases List.mem_flatten.mp h1 with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
          rcases List.mem_append.mp hzl with h1a | h1b
          · exact (hok p (List.mem_reverse.mp hp)).2 z h1a
          · rw [List.eq_of_mem_replicate h1b]; exact hzero
        · rw [List.eq_of_mem_replicate h2]; exact hzero
      have hplen := (hCpm B B3 (4 * Q * d) _ _ _ W (by nlinarith only [hQ, hd_pos]) huP hv0P hv1P
        (by omega) huE (hvE _ hm.2.2.2.2.1) (hvE _ hm.2.2.2.2.2)).2.2.1
      unfold dyadicBlkMapStep dyadicBlockMulFn; dsimp only [ctx1]; rw [one_mul, List.length_append, List.length_take, List.length_replicate, hplen]
      have hle1 : 2 * Q * (3 * d - 2) ≤ 2 * (4 * Q * d) := by
        have : 3 * d - 2 ≤ 4 * d := by omega
        calc 2 * Q * (3 * d - 2) ≤ 2 * Q * (4 * d) := Nat.mul_le_mul_left _ this
          _ = 2 * (4 * Q * d) := by ring
      rw [Nat.min_eq_left hle1]
      have : 2 ≤ 3 * d := by omega
      zify [this]; ring
    have hsum : ((sub.map (dyadicBlkMapStep ctx1)).map List.length).sum = sub.length * (8 * Q * d) := by
      have hmap : (sub.map (dyadicBlkMapStep ctx1)).map List.length = List.replicate sub.length (8 * Q * d) := by
        rw [List.map_map]; refine List.ext_getElem (by simp) fun i hi1 _ => ?_
        simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
        exact heach (sub[i]'(by simp at hi1; exact hi1)) (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    rw [List.length_flatten, hsum, hsubL]
    calc 2 ^ (ℓ - 1) * (8 * Q * d) = 2 * Q * (4 * 2 ^ (ℓ - 1) * d) := by ring
      _ = 2 * Q * h := by rw [h4half_d]
  have hFlatMem : ∀ z ∈ rows.flatten, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24) ∧
      (fxComplexEnc z).length ≤ 6 * B3 + 52 := by
    intro z hz; dsimp only [rows] at hz; rw [hSc.2.2.1, List.mem_flatten] at hz
    rcases hz with ⟨l, hl, hzl⟩; rcases List.mem_map.mp hl with ⟨tr, htr, rfl⟩
    have hm := hsubM tr htr
    have hpad : 2 * Q * (d + 2) ≤ 8 * Q * d := by nlinarith only [hQ, hd_pos]
    have hbm := hCbm B B3 Q d (2 * Q * (d + 2)) tr W hB3 hQ hd_pos hpad hW_d
      hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
    dsimp only [ctx1] at hzl; rw [one_mul] at hzl
    exact hbm.2.2.2 z hzl
  exact ⟨hSt_t, hSt_s, hRL, hFL, hFlatLen, hFlatMem⟩

set_option maxHeartbeats 600000 in
/-- Helper bounds for `dlPosBody M isEven`. -/
private lemma dlPosBody_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (isEven : Bool) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e → 1 ≤ ℓ → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
      let h := 2 ^ e
      let d := 2 ^ (e - 1 - ℓ)
      let body := dlPosBodyFn isEven inp
      (dlPosBody M isEven).timeOf inp ≤
        C * (2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) +
             (e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (dlPosBody M isEven).spaceOf inp ≤
        C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm +
             h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      body.length = 2 * Q * h ∧
      (listBitEnc fxComplexEnc body).length ≤ 110 * (h * Q * W) ∧
      (∀ z ∈ body, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24)) := by
  obtain ⟨Ctr, hCtr⟩ := dlTriples_bounds M
  obtain ⟨Csc, hCsc⟩ := dlBranchPos_scan_bounds M
  obtain ⟨Ctp, hCtp⟩ := isLinM_tmTakeParity dyadicTripleEnc
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten fxComplexEnc
  set C0 := Ctr + Csc + Ctp + Cfl + 20
  have hCtr_le : Ctr ≤ C0 := by dsimp only [C0]; omega
  have hCsc_le : Csc ≤ C0 := by dsimp only [C0]; omega
  have hCtp_le : Ctp ≤ C0 := by dsimp only [C0]; omega
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 11 * C0, fun B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set S := h * Q * W
  set TmD := mulTimeBound M (8 * Q * d * B3)
  set SmD := TmD * maxPushCount M.tm
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := 2 ^ ℓ * TmD + (e + 1) * (S + h * TmE)
  set Stot := SmD + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have hpow_half : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
    calc 2 ^ ℓ = 2 ^ ((ℓ - 1) + 1) := by rw [← hℓ_eq]
      _ = 2 * 2 ^ (ℓ - 1) := by rw [pow_succ]; ring
  have h4half_d : 4 * 2 ^ (ℓ - 1) * d = h := by
    calc 4 * 2 ^ (ℓ - 1) * d = 2 ^ 2 * 2 ^ (ℓ - 1) * 2 ^ (e - 1 - ℓ) := by dsimp only [d]; ring
      _ = 2 ^ (2 + (ℓ - 1) + (e - 1 - ℓ)) := by rw [← pow_add, ← pow_add]
      _ = h := by dsimp only [h]; congr 1; omega
  have hhalf_d_le : 2 ^ (ℓ - 1) * d ≤ h := by
    have h4 : 4 * (2 ^ (ℓ - 1) * d) = h := by rw [← mul_assoc]; exact h4half_d
    omega
  have hd_le_h : d ≤ h := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ 2 ^ (ℓ - 1) * d := Nat.mul_le_mul_right d Nat.one_le_two_pow
      _ ≤ h := hhalf_d_le
  have hW_lo : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * h)).length + 100 ≤ W := by omega
  have hW10 : 10 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := by omega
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
  have hDL : (natEnc (1 * d)).length ≤ W := by rw [one_mul]; exact hEncLe d (by nlinarith only [hQ, hd_le_h])
  have h2QDL : (natEnc (2 * Q * (1 * d))).length ≤ W := by rw [one_mul]; exact hEncLe _ (by nlinarith only [hQ, hd_le_h])
  have h4QL : (natEnc (4 * Q)).length ≤ W := hEncLe _ (by nlinarith only [hQ, hh_pos])
  have hGapL : (natEnc (2 * Q * (1 * d + 2))).length ≤ W := by
    rw [one_mul]; exact hEncLe _ (by
      have h1 : d + 2 ≤ 4 * h := by omega
      calc 2 * Q * (d + 2) ≤ 2 * Q * (4 * h) := Nat.mul_le_mul_left _ h1
        _ = 8 * Q * h := by ring)
  have hBB3L : (nat2Enc (B, B3)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
  obtain ⟨hInL, hBB3_t, hBB3_s, hQ_t, hQ_s, _hL_t, _hL_s, _hU_t, _hU_s, _hV0_t, _hV0_s, _hV1_t, _hV1_s,
    hD_t, hD_s, _h2L1_t, _h2L1_s, h2QD_t, h2QD_s, h4Q_t, h4Q_s, _⟩ :=
    dlProj_bounds B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  change (dyadicLevelInEnc inp).length ≤ 150 * S at hInL
  change dlBB3.timeOf inp ≤ 100000 * S at hBB3_t; change dlBB3.spaceOf inp ≤ 30000 * S at hBB3_s
  change dlQ.timeOf inp ≤ 100000 * S at hQ_t; change dlQ.spaceOf inp ≤ 30000 * S at hQ_s
  change dlD.timeOf inp ≤ 10 ^ 8 * S at hD_t; change dlD.spaceOf inp ≤ 10 ^ 8 * S at hD_s
  change dl2QD.timeOf inp ≤ 10 ^ 8 * S at h2QD_t; change dl2QD.spaceOf inp ≤ 10 ^ 8 * S at h2QD_s
  change dl4Q.timeOf inp ≤ 10 ^ 8 * S at h4Q_t; change dl4Q.spaceOf inp ≤ 10 ^ 8 * S at h4Q_s
  have hTr := hCtr B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  dsimp only at hTr
  set trs := (takeParity false (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * d) U_list)).zip
    ((takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * d) V0_list)).zip
     (takeParity true (chunkExactFast (1 * 2 ^ (ℓ + 1)) (1 * d) V1_list)))
  have hTr_t : (dlTriples M).timeOf inp ≤ C0 * Ttot :=
    le_trans hTr.1 (Nat.mul_le_mul hCtr_le (by dsimp only [Ttot, S, h, TmE]; omega))
  have hTr_s : (dlTriples M).spaceOf inp ≤ C0 * Stot :=
    le_trans hTr.2.1 (Nat.mul_le_mul hCtr_le (by dsimp only [Stot, S, h, SmE, TmE]; omega))
  have hTr_enc : (listBitEnc dyadicTripleEnc trs).length ≤ 250 * S := by
    convert hTr.2.2.1 using 1; dsimp only [S, h]; ring
  have hTr_len : trs.length = 2 ^ ℓ := hTr.2.2.2.1
  have hTr_mem := hTr.2.2.2.2
  set sub := takeParity isEven trs
  have hPar := takeParity_spec (([], ([], [])) : DyadicTriple) trs (2 ^ (ℓ - 1)) (by rw [hTr_len, hpow_half])
  have hSubL : sub.length = 2 ^ (ℓ - 1) := by cases isEven <;> simp [sub, hPar.1, hPar.2.1]
  have hSubM : ∀ tr ∈ sub, tr ∈ trs := fun _ h => takeParity_mem isEven trs h
  have hSubEnc : (listBitEnc dyadicTripleEnc sub).length ≤ 110 * S := by
    have h0 := listBitEnc_bound_le dyadicTripleEnc (xs := sub) (W := 50 * (Q * d * W)) fun tr htr => by
      have hm := hTr_mem tr (hSubM tr htr)
      have hSlE : ∀ (sl : List (List FxComplex)), sl.length = d →
          (∀ p ∈ sl, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) → (fxListListEnc sl).length ≤ 9 * (Q * d * W) := by
        intro sl hsl hok; set QW := Q * W
        have h0' := listBitEnc_bound_le (listBitEnc fxComplexEnc) (xs := sl) (W := 4 * QW) fun p hp => by
          have hp1 := listBitEnc_fxComplex_le (hok p hp).2; rw [(hok p hp).1] at hp1
          calc _ ≤ Q * (4 * W) := le_trans hp1 (Nat.mul_le_mul_left _ (by omega))
            _ = 4 * QW := by dsimp only [QW]; ring
        rw [hsl] at h0'; have : 3 ≤ QW := by dsimp only [QW]; nlinarith only [hQ, hW10]
        calc _ ≤ d * (9 * QW) := le_trans h0' (Nat.mul_le_mul_left _ (by omega))
          _ = 9 * (Q * d * W) := by dsimp only [QW]; ring
      dsimp only [dyadicTripleEnc]; rw [pairBitEnc_length, pairBitEnc_length]
      have h1 := hSlE tr.1 hm.1 hm.2.2.2.1
      have h2 := hSlE tr.2.1 hm.2.1 hm.2.2.2.2.1
      have h3 := hSlE tr.2.2 hm.2.2.1 hm.2.2.2.2.2
      have h1Q : 1 ≤ Q * d * W := Nat.mul_pos (Nat.mul_pos hQ hd_pos) (by omega)
      omega
    rw [hSubL] at h0
    have h1Q : 2 ≤ Q * d * W := by
      have h1 : 1 ≤ Q * d := Nat.mul_pos hQ hd_pos
      nlinarith only [h1, hW10]
    calc _ ≤ 2 ^ (ℓ - 1) * (102 * (Q * d * W)) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 102 * (2 ^ (ℓ - 1) * d) * Q * W := by ring
      _ ≤ 102 * h * Q * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 102 hhalf_d_le))
      _ = 102 * S := by dsimp only [S]; ring
      _ ≤ 110 * S := by omega
  set ctx1 : DyadicBlkMapCtx := (((B, B3), (Q, 1 * d)), 2 * Q * (1 * d + 2))
  have hCtx1L : (dyadicBlkMapCtxEnc ctx1).length ≤ 25 * W := by
    dsimp only [dyadicBlkMapCtxEnc, ctx1]; simp only [pairBitEnc_length, nat2Enc]; omega
  have hSc := hCsc B B3 Q e ℓ sub W hB3 hQ he hℓ1 hℓ hW_lo hSubL (fun tr htr => hTr_mem tr (hSubM tr htr))
  dsimp only at hSc
  set rows := listScanMap (fun q : DyadicBlkMapCtx × DyadicTriple => (q.1, dyadicBlkMapStep q.1 q.2)) ctx1 sub
  have hSc_t : (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).timeOf (ctx1, sub) ≤ C0 * Ttot := by
    have h1 : 2 ^ ℓ * TmD + S ≤ Ttot := by
      have hS_e : S ≤ (e + 1) * (S + h * TmE) :=
        le_trans (Nat.le_add_right S (h * TmE)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
      dsimp only [Ttot]; omega
    exact le_trans (by exact hSc.1 : _ ≤ Csc * (2 ^ ℓ * TmD + S)) (Nat.mul_le_mul hCsc_le h1)
  have hSc_s : (tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
      (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)).spaceOf (ctx1, sub) ≤ C0 * Stot :=
    le_trans hSc.2.1 (Nat.mul_le_mul hCsc_le (by dsimp only [Stot, SmD, TmD, d, S, h]; omega))
  have hSc_rl : (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 110 * S := hSc.2.2.1
  have hSc_fl : (listBitEnc fxComplexEnc rows.flatten).length ≤ 110 * S := hSc.2.2.2.1
  have h1_S : 10 ≤ S := le_trans hW10 hW_S
  let mB := TM2Spec.const dyadicLevelInEnc boolBitEnc isEven
  let mGap : TM2Spec dyadicLevelInEnc natEnc (fun p => 2 * p.1.1.2.1 * (1 * 2 ^ (p.1.1.2.2 - 1 - p.2) + 2)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair dl2QD dl4Q) tmNatAdd) (fun p => by dsimp only; ring)
  let mCtx := TM2Spec.pair (TM2Spec.pair dlBB3 (TM2Spec.pair dlQ dlD)) mGap
  let mSub := TM2Spec.comp (TM2Spec.pair mB (dlTriples M)) (tmTakeParity dyadicTripleEnc)
  let mScan := tmListScanMap dyadicBlkMapCtxEnc dyadicTripleEnc (listBitEnc fxComplexEnc)
    (fun q => (q.1, dyadicBlkMapStep q.1 q.2)) (tmDyadicBlkMapStep M)
  have hB_t : mB.timeOf inp ≤ 310 * S := by have := tm2Spec_const_timeOf dyadicLevelInEnc boolBitEnc isEven inp; dsimp only [mB]; omega
  have hB_s : mB.spaceOf inp ≤ 160 * S := by have := tm2Spec_const_spaceOf dyadicLevelInEnc boolBitEnc isEven inp; dsimp only [mB]; simp [boolBitEnc] at this; omega
  have hNatAddW : ∀ x y, (natEnc x).length ≤ W → (natEnc y).length ≤ W →
      tmNatAdd.timeOf (x, y) ≤ 100 * W ∧ tmNatAdd.spaceOf (x, y) ≤ 100 * W := fun x y hx hy => by
    have ht := tmNatAdd_timeOf_le (x, y); have hs := tmNatAdd_spaceOf_le (x, y); dsimp only at ht hs; omega
  have ⟨hGapP_t, hGapP_s, hGapP_o⟩ := tm_pair_ts dl2QD dl4Q inp h2QD_t h2QD_s h4Q_t h4Q_s hInL h2QDL h4QL
  have hGapSumL : (natEnc (2 * Q * (1 * d) + 4 * Q)).length ≤ W := by
    have : 2 * Q * (1 * d) + 4 * Q = 2 * Q * (1 * d + 2) := by ring
    rw [this]; exact hGapL
  have ⟨hGap_t, hGap_s⟩ := tm_comp_ts (TM2Spec.pair dl2QD dl4Q) tmNatAdd inp hGapP_t hGapP_s
    (hNatAddW _ _ h2QDL h4QL).1 (hNatAddW _ _ h2QDL h4QL).2 hInL hGapP_o hGapSumL
  have hGap_t' : mGap.timeOf inp ≤ 10 ^ 9 * S := le_trans hGap_t (by omega)
  have hGap_s' : mGap.spaceOf inp ≤ 10 ^ 9 * S := le_trans hGap_s (by omega)
  have ⟨hQD_t, hQD_s, hQD_o⟩ := tm_pair_ts dlQ dlD inp hQ_t hQ_s hD_t hD_s hInL hQL hDL
  have ⟨hHdr_t, hHdr_s, hHdr_o⟩ := tm_pair_ts dlBB3 (TM2Spec.pair dlQ dlD) inp hBB3_t hBB3_s hQD_t hQD_s hInL hBB3L hQD_o
  have ⟨hCtx_t0, hCtx_s0, _⟩ := tm_pair_ts (TM2Spec.pair dlBB3 (TM2Spec.pair dlQ dlD)) mGap inp hHdr_t hHdr_s hGap_t' hGap_s' hInL hHdr_o hGapL
  have hCtx_t : mCtx.timeOf inp ≤ 4 * 10 ^ 9 * S := le_trans hCtx_t0 (by omega)
  have hCtx_s : mCtx.spaceOf inp ≤ 4 * 10 ^ 9 * S := le_trans hCtx_s0 (by omega)
  have hTpBound : (tmTakeParity dyadicTripleEnc).timeOf (isEven, trs) ≤ 260 * C0 * S ∧
      (tmTakeParity dyadicTripleEnc).spaceOf (isEven, trs) ≤ 260 * C0 * S := by
    have h0 := hCtp (isEven, trs) trivial
    have h1 : (pairBitEnc boolBitEnc (listBitEnc dyadicTripleEnc) (isEven, trs)).length + 1 ≤ 260 * S := by
      rw [pairBitEnc_length]; simp [boolBitEnc]; omega
    have h2 : Ctp * (260 * S) ≤ 260 * C0 * S := by
      calc Ctp * (260 * S) = (260 * Ctp) * S := by ring
        _ ≤ (260 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 260 hCtp_le)
        _ = 260 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Ctp h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Ctp h1) h2)⟩
  have ⟨hSubP_t, hSubP_s, hSubP_o⟩ := tm_pair_ts mB (dlTriples M) inp hB_t hB_s hTr_t hTr_s hInL (by simp [boolBitEnc] : _ ≤ 1) hTr_enc
  have ⟨hSub_t0, hSub_s0⟩ := tm_comp_ts (TM2Spec.pair mB (dlTriples M)) (tmTakeParity dyadicTripleEnc) inp
    hSubP_t hSubP_s hTpBound.1 hTpBound.2 hInL hSubP_o hSubEnc
  have hSub_t : mSub.timeOf inp ≤ 10000 * C0 * Ttot := by
    have : 260 * C0 * S = 260 * (C0 * S) := by ring
    have : 10000 * C0 * Ttot = 10000 * (C0 * Ttot) := by ring
    exact le_trans hSub_t0 (by omega)
  have hSub_s : mSub.spaceOf inp ≤ 10000 * C0 * Stot := by
    have : 260 * C0 * S = 260 * (C0 * S) := by ring
    have : 10000 * C0 * Stot = 10000 * (C0 * Stot) := by ring
    exact le_trans hSub_s0 (by omega)
  have hFlRows : (tmListFlatten fxComplexEnc).timeOf rows ≤ 120 * C0 * S ∧
      (tmListFlatten fxComplexEnc).spaceOf rows ≤ 120 * C0 * S := by
    have h0 := hCfl rows trivial
    have h1 : (listBitEnc (listBitEnc fxComplexEnc) rows).length + 1 ≤ 120 * S := by omega
    have h2 : Cfl * (120 * S) ≤ 120 * C0 * S := by
      calc Cfl * (120 * S) = (120 * Cfl) * S := by ring
        _ ≤ (120 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 120 hCfl_le)
        _ = 120 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cfl h1) h2)⟩
  have ⟨hCSub_t, hCSub_s, hCSub_o⟩ := tm_pair_ts mCtx mSub inp hCtx_t hCtx_s hSub_t hSub_s hInL hCtx1L hSubEnc
  have ⟨hScM_t, hScM_s⟩ := tm_comp_ts (TM2Spec.pair mCtx mSub) mScan inp hCSub_t hCSub_s hSc_t hSc_s hInL hCSub_o hSc_rl
  have ⟨hBody_t0, hBody_s0⟩ := tm_comp_ts (TM2Spec.comp (TM2Spec.pair mCtx mSub) mScan) (tmListFlatten fxComplexEnc) inp
    hScM_t hScM_s hFlRows.1 hFlRows.2 hInL hSc_rl hSc_fl
  have hBodyEq : dlPosBodyFn isEven inp = rows.flatten := rfl
  have hE1 : 10000 * C0 * Ttot = 10000 * (C0 * Ttot) := by ring
  have hE2 : 10000 * C0 * Stot = 10000 * (C0 * Stot) := by ring
  have hE3 : 120 * C0 * S = 120 * (C0 * S) := by ring
  have hE4 : 10 ^ 11 * C0 * Ttot = 10 ^ 11 * (C0 * Ttot) := by ring
  have hE5 : 10 ^ 11 * C0 * Stot = 10 ^ 11 * (C0 * Stot) := by ring
  unfold dlPosBody; dsimp only [tmSpecCongr]
  refine ⟨le_trans hBody_t0 (by change _ ≤ 10 ^ 11 * C0 * Ttot; omega),
    le_trans hBody_s0 (by change _ ≤ 10 ^ 11 * C0 * Stot; omega),
    by rw [hBodyEq]; exact hSc.2.2.2.2.1,
    by rw [hBodyEq]; exact hSc.2.2.2.1,
    fun z hz => by rw [hBodyEq] at hz; exact ⟨(hSc.2.2.2.2.2 z hz).1, (hSc.2.2.2.2.2 z hz).2.1⟩⟩

set_option maxHeartbeats 1200000 in
/-- Helper bounds for `dlPosPass M isEven` (even or odd half-pass of `dlBranchPos M`). -/
private lemma dlPosPass_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (isEven : Bool) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e → 1 ≤ ℓ → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
      let h := 2 ^ e
      let d := 2 ^ (e - 1 - ℓ)
      let pass := dlPosPassFn isEven inp
      (dlPosPass M isEven).timeOf inp ≤
        C * (2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) +
             (e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (dlPosPass M isEven).spaceOf inp ≤
        C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm +
             h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      pass.length = 4 * Q * h ∧
      (listBitEnc fxComplexEnc pass).length ≤ 130 * (h * Q * W) ∧
      (∀ z ∈ pass, z.1.natAbs < 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 ^ (3 * B3 + 24)) := by
  obtain ⟨Cbd, hCbd⟩ := dlPosBody_bounds M isEven
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate fxComplexEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend fxComplexEnc
  set C0 := Cbd + Crep + Capp + 20
  have hCbd_le : Cbd ≤ C0 := by dsimp only [C0]; omega
  have hCrep_le : Crep ≤ C0 := by dsimp only [C0]; omega
  have hCapp_le : Capp ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 11 * C0, fun B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set S := h * Q * W
  set TmD := mulTimeBound M (8 * Q * d * B3)
  set SmD := TmD * maxPushCount M.tm
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := 2 ^ ℓ * TmD + (e + 1) * (S + h * TmE)
  set Stot := SmD + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have h4half_d : 4 * 2 ^ (ℓ - 1) * d = h := by
    calc 4 * 2 ^ (ℓ - 1) * d = 2 ^ 2 * 2 ^ (ℓ - 1) * 2 ^ (e - 1 - ℓ) := by dsimp only [d]; ring
      _ = 2 ^ (2 + (ℓ - 1) + (e - 1 - ℓ)) := by rw [← pow_add, ← pow_add]
      _ = h := by dsimp only [h]; congr 1; omega
  have h4d_le_h : 4 * d ≤ h := by
    calc 4 * d = 4 * 1 * d := by ring
      _ ≤ 4 * 2 ^ (ℓ - 1) * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 4 Nat.one_le_two_pow)
      _ = h := h4half_d
  have hd_le_h : d ≤ h := by omega
  have hW_lo : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * h)).length + 100 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := by omega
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
  have h2QDL : (natEnc (2 * Q * (1 * d))).length ≤ W := by rw [one_mul]; exact hEncLe _ (by nlinarith only [hQ, hd_le_h])
  have h2QHL : (natEnc (2 * Q * (1 * h))).length ≤ W := by rw [one_mul]; exact hEncLe _ (by nlinarith only [hQ, hh_pos])
  have h2Q3DL : (natEnc (2 * Q * (3 * (1 * d)))).length ≤ W := by rw [one_mul]; exact hEncLe _ (by nlinarith only [hQ, h4d_le_h])
  have h2QHDL : (natEnc (2 * Q * (1 * h - 1 * d))).length ≤ W := by
    rw [one_mul, one_mul]; exact hEncLe _ (by have : h - d ≤ h := Nat.sub_le _ _; nlinarith only [hQ, this])
  have h2QH3DL : (natEnc (2 * Q * (1 * h - 3 * (1 * d)))).length ≤ W := by
    rw [one_mul, one_mul]; exact hEncLe _ (by have : h - 3 * d ≤ h := Nat.sub_le _ _; nlinarith only [hQ, this])
  obtain ⟨hInL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2QD_t, h2QD_s, _, _, h2QH_t, h2QH_s, h2Q3D_t, h2Q3D_s⟩ :=
    dlProj_bounds B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  change (dyadicLevelInEnc inp).length ≤ 150 * S at hInL
  change dl2QD.timeOf inp ≤ 10 ^ 8 * S at h2QD_t; change dl2QD.spaceOf inp ≤ 10 ^ 8 * S at h2QD_s
  change dl2QH.timeOf inp ≤ 10 ^ 8 * S at h2QH_t; change dl2QH.spaceOf inp ≤ 10 ^ 8 * S at h2QH_s
  change dl2Q3D.timeOf inp ≤ 10 ^ 8 * S at h2Q3D_t; change dl2Q3D.spaceOf inp ≤ 10 ^ 8 * S at h2Q3D_s
  have hBd := hCbd B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  dsimp only at hBd
  have hBd_t : (dlPosBody M isEven).timeOf inp ≤ C0 * Ttot := le_trans hBd.1 (Nat.mul_le_mul_right _ hCbd_le)
  have hBd_s : (dlPosBody M isEven).spaceOf inp ≤ C0 * Stot := le_trans hBd.2.1 (Nat.mul_le_mul_right _ hCbd_le)
  have hBd_enc : (listBitEnc fxComplexEnc (dlPosBodyFn isEven inp)).length ≤ 110 * S := hBd.2.2.2.1
  let mZfx := TM2Spec.const dyadicLevelInEnc fxComplexEnc (0, 0)
  have hZfx_t : mZfx.timeOf inp ≤ 310 * S := by have := tm2Spec_const_timeOf dyadicLevelInEnc fxComplexEnc (0, 0) inp; dsimp only [mZfx]; omega
  have hZfx_s : mZfx.spaceOf inp ≤ 160 * S := by have := tm2Spec_const_spaceOf dyadicLevelInEnc fxComplexEnc (0, 0) inp; dsimp only [mZfx]; rw [fxComplexEnc_zero_len] at this; omega
  have hNatSubW : ∀ x y, (natEnc x).length ≤ W → (natEnc y).length ≤ W →
      tmNatSub.timeOf (x, y) ≤ 100 * W ∧ tmNatSub.spaceOf (x, y) ≤ 100 * W := fun x y hx hy => by
    have ht := tmNatSub_timeOf_le (x, y); have hs := tmNatSub_spaceOf_le (x, y); dsimp only at ht hs; omega
  have hRepZeros : ∀ k : ℕ, k ≤ 4 * Q * h → (natEnc k).length ≤ W →
      (listBitEnc fxComplexEnc (List.replicate k (0, 0))).length ≤ 10 * S ∧
      (tmReplicate fxComplexEnc).timeOf (k, (0, 0)) ≤ 10 * C0 * S ∧
      (tmReplicate fxComplexEnc).spaceOf (k, (0, 0)) ≤ 10 * C0 * S := fun k hk hkl => by
    have h0 := listBitEnc_fxComplex_le (xs := List.replicate k (0, 0)) (W := 5)
      (fun z hz => by rw [List.eq_of_mem_replicate hz, fxComplexEnc_zero_len])
    rw [List.length_replicate] at h0
    have henc : (listBitEnc fxComplexEnc (List.replicate k (0, 0))).length ≤ 10 * S := by
      have : k * 12 ≤ 10 * S := by
        calc k * 12 ≤ (4 * Q * h) * 12 := Nat.mul_le_mul_right 12 hk
          _ = (h * Q) * 48 := by ring
          _ ≤ (h * Q) * (10 * W) := Nat.mul_le_mul_left _ (by omega)
          _ = 10 * S := by dsimp only [S]; ring
      exact le_trans h0 this
    have hr := hCrep (k, (0, 0)) trivial
    have h1 : (k + 1) * ((natEnc k).length + (fxComplexEnc (0, 0)).length + 1) ≤ 10 * S := by
      rw [fxComplexEnc_zero_len]
      have ha : k + 1 ≤ 5 * (h * Q) := by nlinarith only [hk, hQ, hh_pos]
      have hb : (natEnc k).length + 5 + 1 ≤ 2 * W := by omega
      calc _ ≤ (5 * (h * Q)) * (2 * W) := Nat.mul_le_mul ha hb
        _ = 10 * S := by dsimp only [S]; ring
    have h2 : Crep * (10 * S) ≤ 10 * C0 * S := by
      calc Crep * (10 * S) = (10 * Crep) * S := by ring
        _ ≤ (10 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hCrep_le)
        _ = 10 * C0 * S := by ring
    exact ⟨henc, le_trans hr.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2),
      le_trans hr.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) h2)⟩
  have hAppS : ∀ (xs ys : List FxComplex), (listBitEnc fxComplexEnc xs).length ≤ 130 * S →
      (listBitEnc fxComplexEnc ys).length ≤ 110 * S →
      (tmListAppend fxComplexEnc).timeOf (xs, ys) ≤ 400 * C0 * S ∧
      (tmListAppend fxComplexEnc).spaceOf (xs, ys) ≤ 400 * C0 * S := fun xs ys hx hy => by
    have h0 := hCapp (xs, ys) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (xs, ys)).length + 1 ≤ 400 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Capp * (400 * S) ≤ 400 * C0 * S := by
      calc Capp * (400 * S) = (400 * Capp) * S := by ring
        _ ≤ (400 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 400 hCapp_le)
        _ = 400 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2)⟩
  have hE3 : 10 * C0 * S = 10 * (C0 * S) := by ring
  have hE4 : 400 * C0 * S = 400 * (C0 * S) := by ring
  have hE5 : 10 ^ 11 * C0 * Ttot = 10 ^ 11 * (C0 * Ttot) := by ring
  have hE6 : 10 ^ 11 * C0 * Stot = 10 ^ 11 * (C0 * Stot) := by ring
  cases isEven
  · let mBody := dlPosBody M false
    let mLead := TM2Spec.comp (TM2Spec.pair dl2Q3D mZfx) (tmReplicate fxComplexEnc)
    let mTail := TM2Spec.comp (TM2Spec.pair dl2QH3D mZfx) (tmReplicate fxComplexEnc)
    have ⟨hH3Dp_t, hH3Dp_s, hH3Dp_o⟩ := tm_pair_ts dl2QH dl2Q3D inp h2QH_t h2QH_s h2Q3D_t h2Q3D_s hInL h2QHL h2Q3DL
    have hH3DsubL : (natEnc (2 * Q * (1 * h) - 2 * Q * (3 * (1 * d)))).length ≤ W := by rw [← Nat.mul_sub]; exact h2QH3DL
    have ⟨hH3D_t, hH3D_s⟩ := tm_comp_ts (TM2Spec.pair dl2QH dl2Q3D) tmNatSub inp hH3Dp_t hH3Dp_s
      (hNatSubW _ _ h2QHL h2Q3DL).1 (hNatSubW _ _ h2QHL h2Q3DL).2 hInL hH3Dp_o hH3DsubL
    have h2QH3D_t : dl2QH3D.timeOf inp ≤ 10 ^ 9 * S := by
      rw [show dl2QH3D.timeOf inp = (TM2Spec.comp (TM2Spec.pair dl2QH dl2Q3D) tmNatSub).timeOf inp from tmSpecCongr_timeOf _ _ inp]
      exact le_trans hH3D_t (by omega)
    have h2QH3D_s : dl2QH3D.spaceOf inp ≤ 10 ^ 9 * S := by
      rw [show dl2QH3D.spaceOf inp = (TM2Spec.comp (TM2Spec.pair dl2QH dl2Q3D) tmNatSub).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
      exact le_trans hH3D_s (by omega)
    have hR_L := hRepZeros (2 * Q * (3 * (1 * d))) (by rw [one_mul]; nlinarith only [hQ, h4d_le_h]) h2Q3DL
    have hR_T := hRepZeros (2 * Q * (1 * h - 3 * (1 * d))) (by rw [one_mul, one_mul]; have : h - 3 * d ≤ h := Nat.sub_le _ _; nlinarith only [hQ, this]) h2QH3DL
    have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts dl2Q3D mZfx inp h2Q3D_t h2Q3D_s hZfx_t hZfx_s hInL h2Q3DL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
    have ⟨hL_t0, hL_s0⟩ := tm_comp_ts (TM2Spec.pair dl2Q3D mZfx) (tmReplicate fxComplexEnc) inp hLp_t hLp_s hR_L.2.1 hR_L.2.2 hInL hLp_o hR_L.1
    have hL_t : mLead.timeOf inp ≤ 10 ^ 9 * C0 * S := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hL_t0 (by omega)
    have hL_s : mLead.spaceOf inp ≤ 10 ^ 9 * C0 * S := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hL_s0 (by omega)
    have ⟨hTp_t, hTp_s, hTp_o⟩ := tm_pair_ts dl2QH3D mZfx inp h2QH3D_t h2QH3D_s hZfx_t hZfx_s hInL h2QH3DL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
    have ⟨hT_t0, hT_s0⟩ := tm_comp_ts (TM2Spec.pair dl2QH3D mZfx) (tmReplicate fxComplexEnc) inp hTp_t hTp_s hR_T.2.1 hR_T.2.2 hInL hTp_o hR_T.1
    have hT_t : mTail.timeOf inp ≤ 10 ^ 10 * C0 * S := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hT_t0 (by omega)
    have hT_s : mTail.spaceOf inp ≤ 10 ^ 10 * C0 * S := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hT_s0 (by omega)
    have hLBL : (listBitEnc fxComplexEnc (List.replicate (2 * Q * (3 * (1 * d))) (0, 0) ++ dlPosBodyFn false inp)).length ≤ 120 * S := by
      rw [listBitEnc_append, List.length_append]; omega
    have hPL_raw : (listBitEnc fxComplexEnc ((List.replicate (2 * Q * (3 * (1 * d))) (0, 0) ++ dlPosBodyFn false inp) ++ List.replicate (2 * Q * (1 * h - 3 * (1 * d))) (0, 0))).length ≤ 130 * S := by
      rw [listBitEnc_append, List.length_append]; omega
    have hPL : (listBitEnc fxComplexEnc (dlPosPassFn false inp)).length ≤ 130 * S := by
      have heq : dlPosPassFn false inp = (List.replicate (2 * Q * (3 * (1 * d))) (0, 0) ++ dlPosBodyFn false inp) ++ List.replicate (2 * Q * (1 * h - 3 * (1 * d))) (0, 0) := by
        unfold dlPosPassFn; simp only [inp, Bool.false_eq_true, ↓reduceIte, h, d]
      rw [heq]; exact hPL_raw
    have ⟨hLBp_t, hLBp_s, hLBp_o⟩ := tm_pair_ts mLead mBody inp hL_t hL_s hBd_t hBd_s hInL hR_L.1 hBd_enc
    have hA1 := hAppS (List.replicate (2 * Q * (3 * (1 * d))) (0, 0)) (dlPosBodyFn false inp) (by omega) hBd_enc
    have ⟨hLB_t0, hLB_s0⟩ := tm_comp_ts (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc) inp hLBp_t hLBp_s hA1.1 hA1.2 hInL hLBp_o hLBL
    have hLB_t : (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)).timeOf inp ≤ 10 ^ 10 * C0 * Ttot := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
      exact le_trans hLB_t0 (by omega)
    have hLB_s : (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)).spaceOf inp ≤ 10 ^ 10 * C0 * Stot := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
      exact le_trans hLB_s0 (by omega)
    have ⟨hPp_t, hPp_s, hPp_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail inp hLB_t hLB_s hT_t hT_s hInL hLBL hR_T.1
    have hA2 := hAppS (List.replicate (2 * Q * (3 * (1 * d))) (0, 0) ++ dlPosBodyFn false inp) (List.replicate (2 * Q * (1 * h - 3 * (1 * d))) (0, 0)) (by omega) (by omega)
    have ⟨hP_t, hP_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc) inp hPp_t hPp_s hA2.1 hA2.2 hInL hPp_o hPL_raw
    have hP_t' : (dlPosPass M false).timeOf inp ≤ 10 ^ 11 * C0 * Ttot := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
      have hEq : (dlPosPass M false).timeOf inp =
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc)).timeOf inp := by
        unfold dlPosPass; exact tmSpecCongr_timeOf _ _ inp
      rw [hEq]; exact le_trans hP_t (by omega)
    have hP_s' : (dlPosPass M false).spaceOf inp ≤ 10 ^ 11 * C0 * Stot := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
      have hEq : (dlPosPass M false).spaceOf inp =
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc)).spaceOf inp := by
        unfold dlPosPass; exact tmSpecCongr_spaceOf _ _ inp
      rw [hEq]; exact le_trans hP_s (by omega)
    refine ⟨hP_t', hP_s', ?_, hPL, ?_⟩
    · have hbd_len : (dlPosBodyFn false inp).length = 2 * Q * h := hBd.2.2.1
      have h3d : 3 * d ≤ h := by omega
      have heq : dlPosPassFn false inp = (List.replicate (2 * Q * (3 * (1 * d))) (0, 0) ++ dlPosBodyFn false inp) ++ List.replicate (2 * Q * (1 * h - 3 * (1 * d))) (0, 0) := by
        unfold dlPosPassFn; simp only [inp, Bool.false_eq_true, ↓reduceIte, h, d]
      rw [heq, List.length_append, List.length_append, List.length_replicate, List.length_replicate, hbd_len, one_mul, one_mul]
      zify [h3d]; ring
    · intro z hz; dsimp only [dlPosPassFn, inp] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · rw [List.eq_of_mem_replicate h1a]; exact ⟨by positivity, by positivity⟩
        · exact hBd.2.2.2.2 z h1b
      · rw [List.eq_of_mem_replicate h2]; exact ⟨by positivity, by positivity⟩
  · let mBody := dlPosBody M true
    let mLead := TM2Spec.comp (TM2Spec.pair dl2QD mZfx) (tmReplicate fxComplexEnc)
    let mTail := TM2Spec.comp (TM2Spec.pair dl2QHD mZfx) (tmReplicate fxComplexEnc)
    have ⟨hHDp_t, hHDp_s, hHDp_o⟩ := tm_pair_ts dl2QH dl2QD inp h2QH_t h2QH_s h2QD_t h2QD_s hInL h2QHL h2QDL
    have hHDsubL : (natEnc (2 * Q * (1 * h) - 2 * Q * (1 * d))).length ≤ W := by rw [← Nat.mul_sub]; exact h2QHDL
    have ⟨hHD_t, hHD_s⟩ := tm_comp_ts (TM2Spec.pair dl2QH dl2QD) tmNatSub inp hHDp_t hHDp_s
      (hNatSubW _ _ h2QHL h2QDL).1 (hNatSubW _ _ h2QHL h2QDL).2 hInL hHDp_o hHDsubL
    have h2QHD_t : dl2QHD.timeOf inp ≤ 10 ^ 9 * S := by
      rw [show dl2QHD.timeOf inp = (TM2Spec.comp (TM2Spec.pair dl2QH dl2QD) tmNatSub).timeOf inp from tmSpecCongr_timeOf _ _ inp]
      exact le_trans hHD_t (by omega)
    have h2QHD_s : dl2QHD.spaceOf inp ≤ 10 ^ 9 * S := by
      rw [show dl2QHD.spaceOf inp = (TM2Spec.comp (TM2Spec.pair dl2QH dl2QD) tmNatSub).spaceOf inp from tmSpecCongr_spaceOf _ _ inp]
      exact le_trans hHD_s (by omega)
    have hR_L := hRepZeros (2 * Q * (1 * d)) (by rw [one_mul]; nlinarith only [hQ, hd_le_h]) h2QDL
    have hR_T := hRepZeros (2 * Q * (1 * h - 1 * d)) (by rw [one_mul, one_mul]; have : h - d ≤ h := Nat.sub_le _ _; nlinarith only [hQ, this]) h2QHDL
    have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts dl2QD mZfx inp h2QD_t h2QD_s hZfx_t hZfx_s hInL h2QDL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
    have ⟨hL_t0, hL_s0⟩ := tm_comp_ts (TM2Spec.pair dl2QD mZfx) (tmReplicate fxComplexEnc) inp hLp_t hLp_s hR_L.2.1 hR_L.2.2 hInL hLp_o hR_L.1
    have hL_t : mLead.timeOf inp ≤ 10 ^ 9 * C0 * S := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hL_t0 (by omega)
    have hL_s : mLead.spaceOf inp ≤ 10 ^ 9 * C0 * S := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hL_s0 (by omega)
    have ⟨hTp_t, hTp_s, hTp_o⟩ := tm_pair_ts dl2QHD mZfx inp h2QHD_t h2QHD_s hZfx_t hZfx_s hInL h2QHDL (by rw [fxComplexEnc_zero_len] : _ ≤ 5)
    have ⟨hT_t0, hT_s0⟩ := tm_comp_ts (TM2Spec.pair dl2QHD mZfx) (tmReplicate fxComplexEnc) inp hTp_t hTp_s hR_T.2.1 hR_T.2.2 hInL hTp_o hR_T.1
    have hT_t : mTail.timeOf inp ≤ 10 ^ 10 * C0 * S := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hT_t0 (by omega)
    have hT_s : mTail.spaceOf inp ≤ 10 ^ 10 * C0 * S := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
      exact le_trans hT_s0 (by omega)
    have hLBL : (listBitEnc fxComplexEnc (List.replicate (2 * Q * (1 * d)) (0, 0) ++ dlPosBodyFn true inp)).length ≤ 120 * S := by
      rw [listBitEnc_append, List.length_append]; omega
    have hPL_raw : (listBitEnc fxComplexEnc ((List.replicate (2 * Q * (1 * d)) (0, 0) ++ dlPosBodyFn true inp) ++ List.replicate (2 * Q * (1 * h - 1 * d)) (0, 0))).length ≤ 130 * S := by
      rw [listBitEnc_append, List.length_append]; omega
    have hPL : (listBitEnc fxComplexEnc (dlPosPassFn true inp)).length ≤ 130 * S := by
      have heq : dlPosPassFn true inp = (List.replicate (2 * Q * (1 * d)) (0, 0) ++ dlPosBodyFn true inp) ++ List.replicate (2 * Q * (1 * h - 1 * d)) (0, 0) := by
        unfold dlPosPassFn; simp only [inp, ↓reduceIte, h, d]
      rw [heq]; exact hPL_raw
    have ⟨hLBp_t, hLBp_s, hLBp_o⟩ := tm_pair_ts mLead mBody inp hL_t hL_s hBd_t hBd_s hInL hR_L.1 hBd_enc
    have hA1 := hAppS (List.replicate (2 * Q * (1 * d)) (0, 0)) (dlPosBodyFn true inp) (by omega) hBd_enc
    have ⟨hLB_t0, hLB_s0⟩ := tm_comp_ts (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc) inp hLBp_t hLBp_s hA1.1 hA1.2 hInL hLBp_o hLBL
    have hLB_t : (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)).timeOf inp ≤ 10 ^ 10 * C0 * Ttot := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
      exact le_trans hLB_t0 (by omega)
    have hLB_s : (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)).spaceOf inp ≤ 10 ^ 10 * C0 * Stot := by
      have : 10 ^ 9 * C0 * S = 10 ^ 9 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
      exact le_trans hLB_s0 (by omega)
    have ⟨hPp_t, hPp_s, hPp_o⟩ := tm_pair_ts (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail inp hLB_t hLB_s hT_t hT_s hInL hLBL hR_T.1
    have hA2 := hAppS (List.replicate (2 * Q * (1 * d)) (0, 0) ++ dlPosBodyFn true inp) (List.replicate (2 * Q * (1 * h - 1 * d)) (0, 0)) (by omega) (by omega)
    have ⟨hP_t, hP_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc) inp hPp_t hPp_s hA2.1 hA2.2 hInL hPp_o hPL_raw
    have hP_t' : (dlPosPass M true).timeOf inp ≤ 10 ^ 11 * C0 * Ttot := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Ttot = 10 ^ 10 * (C0 * Ttot) := by ring
      have hEq : (dlPosPass M true).timeOf inp =
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc)).timeOf inp := by
        unfold dlPosPass; exact tmSpecCongr_timeOf _ _ inp
      rw [hEq]; exact le_trans hP_t (by omega)
    have hP_s' : (dlPosPass M true).spaceOf inp ≤ 10 ^ 11 * C0 * Stot := by
      have : 10 ^ 10 * C0 * S = 10 ^ 10 * (C0 * S) := by ring
      have : 10 ^ 10 * C0 * Stot = 10 ^ 10 * (C0 * Stot) := by ring
      have hEq : (dlPosPass M true).spaceOf inp =
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mLead mBody) (tmListAppend fxComplexEnc)) mTail) (tmListAppend fxComplexEnc)).spaceOf inp := by
        unfold dlPosPass; exact tmSpecCongr_spaceOf _ _ inp
      rw [hEq]; exact le_trans hP_s (by omega)
    refine ⟨hP_t', hP_s', ?_, hPL, ?_⟩
    · have hbd_len : (dlPosBodyFn true inp).length = 2 * Q * h := hBd.2.2.1
      have heq : dlPosPassFn true inp = (List.replicate (2 * Q * (1 * d)) (0, 0) ++ dlPosBodyFn true inp) ++ List.replicate (2 * Q * (1 * h - 1 * d)) (0, 0) := by
        unfold dlPosPassFn; simp only [inp, ↓reduceIte, h, d]
      rw [heq, List.length_append, List.length_append, List.length_replicate, List.length_replicate, hbd_len, one_mul, one_mul]
      zify [hd_le_h]; ring
    · intro z hz; dsimp only [dlPosPassFn, inp] at hz; simp only [↓reduceIte] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · rw [List.eq_of_mem_replicate h1a]; exact ⟨by positivity, by positivity⟩
        · exact hBd.2.2.2.2 z h1b
      · rw [List.eq_of_mem_replicate h2]; exact ⟨by positivity, by positivity⟩

/-- Helper bounds for `dlBranchPos M` (the `1 ≤ ℓ < e` branch of `tmDyadicLevelPassFast M`). -/
private lemma dlBranchPos_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e → 1 ≤ ℓ → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
      let h := 2 ^ e
      let d := 2 ^ (e - 1 - ℓ)
      let out := dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ
      (dlBranchPos M).timeOf inp ≤
        C * (2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) +
             (e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (dlBranchPos M).spaceOf inp ≤
        C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm +
             h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      out.length = 4 * Q * h ∧
      (listBitEnc fxComplexEnc out).length ≤ 30 * h * Q * W ∧
      (∀ z ∈ out, z.1.natAbs < 2 * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 * 2 ^ (3 * B3 + 24) ∧
        (fxComplexEnc z).length ≤ 9 * B3 + 85) := by
  obtain ⟨Cp0, hCp0⟩ := dlPosPass_bounds M true
  obtain ⟨Cp1, hCp1⟩ := dlPosPass_bounds M false
  obtain ⟨Cadd, hCadd⟩ := hasTSO_tmFxAddLists
  set C0 := Cp0 + Cp1 + Cadd + 20
  have hCp0_le : Cp0 ≤ C0 := by dsimp only [C0]; omega
  have hCp1_le : Cp1 ≤ C0 := by dsimp only [C0]; omega
  have hCadd_le : Cadd ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 5 * C0, fun B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set S := h * Q * W
  set TmD := mulTimeBound M (8 * Q * d * B3)
  set SmD := TmD * maxPushCount M.tm
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := 2 ^ ℓ * TmD + (e + 1) * (S + h * TmE)
  set Stot := SmD + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have h1_S : 10 ≤ S := by
    have h1 : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    have hW10 : 10 ≤ W := by omega
    calc 10 ≤ 1 * W := by omega
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W h1
      _ = S := rfl
  have hW_lo : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * h)).length + 100 ≤ W := by omega
  have hS_T : S ≤ Ttot := by
    have h1 : S ≤ S + h * TmE := Nat.le_add_right _ _
    have h2 : S + h * TmE ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
    dsimp only [Ttot]; omega
  have hS_St : S ≤ Stot := by dsimp only [Stot]; omega
  have hC0S_T : C0 * S ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hS_T
  have hC0S_St : C0 * S ≤ C0 * Stot := Nat.mul_le_mul_left C0 hS_St
  have hS_C0T : S ≤ C0 * Ttot := le_trans hS_T (Nat.le_mul_of_pos_left _ h1_C0)
  have hS_C0St : S ≤ C0 * Stot := le_trans hS_St (Nat.le_mul_of_pos_left _ h1_C0)
  obtain ⟨hInL, _⟩ := dlProj_bounds B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  change (dyadicLevelInEnc inp).length ≤ 150 * S at hInL
  have hp0 := hCp0 B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  have hp1 := hCp1 B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  dsimp only at hp0 hp1
  set pass0 := dlPosPassFn true inp
  set pass1 := dlPosPassFn false inp
  set out := fxAddLists (pass0, pass1)
  have hOut_eq : dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ = out := by
    unfold dyadicLevelPassFastFn; have hne : ℓ ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Bool.false_eq_true, out, pass0, pass1, dlPosPassFn, dlPosBodyFn, inp, one_mul]
  have hOut_len : out.length = 4 * Q * h := by
    dsimp only [out]; rw [fxAddLists_length, hp0.2.2.1, hp1.2.2.1, min_self]
  have hOut_mem : ∀ z ∈ out, z.1.natAbs < 2 * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 * 2 ^ (3 * B3 + 24) ∧
      (fxComplexEnc z).length ≤ 9 * B3 + 85 := by
    intro z hz
    have ha := fxAddLists_natAbs_le
      (M1 := 2 ^ (3 * B3 + 24) - 1) (M2 := 2 ^ (3 * B3 + 24) - 1)
      (fun w hw => ⟨Nat.le_sub_one_of_lt (hp0.2.2.2.2 w hw).1, Nat.le_sub_one_of_lt (hp0.2.2.2.2 w hw).2⟩)
      (fun w hw => ⟨Nat.le_sub_one_of_lt (hp1.2.2.2.2 w hw).1, Nat.le_sub_one_of_lt (hp1.2.2.2.2 w hw).2⟩) z hz
    have hpow_pos : 1 ≤ 2 ^ (3 * B3 + 24) := Nat.one_le_two_pow
    have hlt1 : z.1.natAbs < 2 * 2 ^ (3 * B3 + 24) := by omega
    have hlt2 : z.2.natAbs < 2 * 2 ^ (3 * B3 + 24) := by omega
    have hsz : (natEnc (2 ^ (3 * B3 + 25))).length ≤ 3 * B3 + 26 := by
      rw [natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hle1 : z.1.natAbs ≤ 2 ^ (3 * B3 + 25) := by rw [pow_succ]; omega
    have hle2 : z.2.natAbs ≤ 2 ^ (3 * B3 + 25) := by rw [pow_succ]; omega
    have henc := fxComplexEnc_len_of_natAbs_le hle1 hle2
    exact ⟨hlt1, hlt2, by omega⟩
  have hOut_enc : (listBitEnc fxComplexEnc out).length ≤ 30 * S := by
    have h0 := listBitEnc_fxComplex_le (xs := out) (W := W) (fun z hz => le_trans (hOut_mem z hz).2.2 (by omega))
    rw [hOut_len] at h0
    calc _ ≤ (4 * Q * h) * (4 * W) := le_trans h0 (Nat.mul_le_mul_left _ (by omega))
      _ = 16 * S := by dsimp only [S]; ring
      _ ≤ 30 * S := by omega
  have hP0_t : (dlPosPass M true).timeOf inp ≤ C0 * Ttot := le_trans hp0.1 (Nat.mul_le_mul_right _ hCp0_le)
  have hP0_s : (dlPosPass M true).spaceOf inp ≤ C0 * Stot := le_trans hp0.2.1 (Nat.mul_le_mul_right _ hCp0_le)
  have hP1_t : (dlPosPass M false).timeOf inp ≤ C0 * Ttot := le_trans hp1.1 (Nat.mul_le_mul_right _ hCp1_le)
  have hP1_s : (dlPosPass M false).spaceOf inp ≤ C0 * Stot := le_trans hp1.2.1 (Nat.mul_le_mul_right _ hCp1_le)
  have hp0_enc : (listBitEnc fxComplexEnc pass0).length ≤ 130 * S := hp0.2.2.2.1
  have hp1_enc : (listBitEnc fxComplexEnc pass1).length ≤ 130 * S := hp1.2.2.2.1
  have ⟨hPP_t, hPP_s, hPP_o⟩ := tm_pair_ts (dlPosPass M true) (dlPosPass M false) inp hP0_t hP0_s hP1_t hP1_s hInL hp0_enc hp1_enc
  have hAdd_ts : tmFxAddLists.timeOf (pass0, pass1) ≤ 400 * C0 * S ∧ tmFxAddLists.spaceOf (pass0, pass1) ≤ 400 * C0 * S := by
    have h0 := hCadd (pass0, pass1) trivial
    have h1 : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (pass0, pass1)).length + 1 ≤ 400 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Cadd * (400 * S) ≤ 400 * C0 * S := by
      calc Cadd * (400 * S) = (400 * Cadd) * S := by ring
        _ ≤ (400 * C0) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 400 hCadd_le)
        _ = 400 * C0 * S := by ring
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cadd h1) h2)⟩
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair (dlPosPass M true) (dlPosPass M false)) tmFxAddLists inp hPP_t hPP_s hAdd_ts.1 hAdd_ts.2 hInL hPP_o hOut_enc
  have hE4 : 400 * C0 * S = 400 * (C0 * S) := by ring
  have hE5 : 10 ^ 5 * C0 * Ttot = 10 ^ 5 * (C0 * Ttot) := by ring
  have hE6 : 10 ^ 5 * C0 * Stot = 10 ^ 5 * (C0 * Stot) := by ring
  unfold dlBranchPos; dsimp only [tmSpecCongr]
  refine ⟨le_trans hAll_t (by change _ ≤ 10 ^ 5 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 5 * C0 * Stot; omega),
    by rw [hOut_eq]; exact hOut_len,
    by rw [hOut_eq]; convert hOut_enc using 1; dsimp only [S, h]; ring,
    by rw [hOut_eq]; exact hOut_mem⟩

private lemma dl_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {Ttest Stest Tbr Sbr Lin Lout : ℕ}
    (hTt : M_test.timeOf a ≤ Ttest) (hSt : M_test.spaceOf a ≤ Stest)
    (hTbr : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ Tbr)
    (hSbr : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ Sbr)
    (hLin : (ea a).length ≤ Lin)
    (hLout : (eb (if p a then f a else g a)).length ≤ Lout) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ 2 * Ttest + 2 * Tbr + 6 * Lin + 4 * Lout + 20 ∧
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ Stest + Sbr + 3 * Lin + 2 * Lout + 1 := by
  have ht := tm2Spec_cond_timeOf M_test M_t M_f a
  have hs := tm2Spec_cond_spaceOf_le M_test M_t M_f a
  exact ⟨by omega, by omega⟩

/-- Top-level complexity and exact output/entry-bound theorem for `tmDyadicLevelPassFast M`:
`O(2^ℓ * M(8 * Q * d * B3) + (e + 1) * (h * Q * W + h * M(2 * e + 2)))` time and
`O(M(8 * Q * d * B3) * maxPushCount + h * Q * W + M(2 * e + 2) * maxPushCount)` space! -/
theorem tmDyadicLevelPassFast_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (B B3 Q e ℓ : ℕ) (U_list V0_list V1_list : List (List FxComplex)) (W : ℕ),
      1 ≤ B3 → 1 ≤ Q → 1 ≤ e → ℓ < e →
      B + (natEnc B).length + B3 + (natEnc B3).length + 10 * B3 + (natEnc (8 * Q * 2 ^ e)).length + 100 ≤ W →
      U_list.length = 2 ^ e → V0_list.length = 2 ^ e → V1_list.length = 2 ^ e →
      (∀ p ∈ U_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V0_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      (∀ p ∈ V1_list, p.length = Q ∧ ∀ z ∈ p, (fxComplexEnc z).length ≤ W) →
      let inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
      let h := 2 ^ e
      let d := 2 ^ (e - 1 - ℓ)
      let out := dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ
      (tmDyadicLevelPassFast M).timeOf inp ≤
        C * (2 ^ ℓ * mulTimeBound M (8 * Q * d * B3) +
             (e + 1) * (h * Q * W + h * mulTimeBound M (2 * e + 2))) ∧
      (tmDyadicLevelPassFast M).spaceOf inp ≤
        C * (mulTimeBound M (8 * Q * d * B3) * maxPushCount M.tm +
             h * Q * W + mulTimeBound M (2 * e + 2) * maxPushCount M.tm) ∧
      out.length = 4 * Q * h ∧
      (listBitEnc fxComplexEnc out).length ≤ 30 * h * Q * W ∧
      (∀ z ∈ out, z.1.natAbs < 2 * 2 ^ (3 * B3 + 24) ∧ z.2.natAbs < 2 * 2 ^ (3 * B3 + 24) ∧
        (fxComplexEnc z).length ≤ 9 * B3 + 85) := by
  obtain ⟨C0b, hC0b⟩ := dlBranch0_bounds M
  obtain ⟨Cpb, hCpb⟩ := dlBranchPos_bounds M
  set C0 := C0b + Cpb + 10 ^ 5
  refine ⟨10 * C0, fun B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok => ?_⟩
  set inp : DyadicLevelIn := ((((B, B3), (Q, e)), (U_list, (V0_list, V1_list))), ℓ)
  set h := 2 ^ e
  set d := 2 ^ (e - 1 - ℓ)
  set S := h * Q * W
  set TmD := mulTimeBound M (8 * Q * d * B3)
  set SmD := TmD * maxPushCount M.tm
  set TmE := mulTimeBound M (2 * e + 2)
  set SmE := TmE * maxPushCount M.tm
  set Ttot := 2 ^ ℓ * TmD + (e + 1) * (S + h * TmE)
  set Stot := SmD + S + SmE
  have hh_pos : 1 ≤ h := Nat.one_le_two_pow
  have h1_S : 10 ≤ S := by
    have h1 : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    have hW10 : 10 ≤ W := by omega
    calc 10 ≤ 1 * W := by omega
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W h1
      _ = S := rfl
  have hW_lo : B + (natEnc B).length + B3 + (natEnc B3).length + 6 * B3 + (natEnc (8 * Q * h)).length + 100 ≤ W := by omega
  have hW_S : W ≤ S := by
    have : 1 ≤ h * Q := Nat.mul_pos hh_pos hQ
    calc W = 1 * W := (one_mul W).symm
      _ ≤ (h * Q) * W := Nat.mul_le_mul_right W this
      _ = S := rfl
  have h1_S : 10 ≤ S := by omega
  have hS_T : S ≤ Ttot := by
    have h1 : S ≤ S + h * TmE := Nat.le_add_right _ _
    have h2 : S + h * TmE ≤ (e + 1) * (S + h * TmE) := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
    dsimp only [Ttot]; omega
  have hS_St : S ≤ Stot := by dsimp only [Stot]; omega
  obtain ⟨hInL, _, _, _, _, hL_t, hL_s, _⟩ :=
    dlProj_bounds B B3 Q e ℓ U_list V0_list V1_list W hQ he hℓ hW_lo hUL hV0L hV1L hU_ok hV0_ok hV1_ok
  change (dyadicLevelInEnc inp).length ≤ 150 * S at hInL
  change dlL.timeOf inp ≤ 1000 * S at hL_t; change dlL.spaceOf inp ≤ 600 * S at hL_s
  have hLL : (natEnc ℓ).length ≤ W := by
    have hle : ℓ ≤ 8 * Q * h := by
      have : e ≤ h := Nat.le_of_lt Nat.lt_two_pow_self; nlinarith only [hQ, hh_pos, hℓ, this]
    rw [natEnc_length]; exact le_trans (Nat.size_le_size hle) (by rw [← natEnc_length]; omega)
  let mZero := TM2Spec.const dyadicLevelInEnc natEnc 0
  let mIs0 := TM2Spec.comp (TM2Spec.pair dlL mZero) tmNatEq
  have h0L0 : (natEnc 0).length = 0 := by simp [natEnc_length]
  have hZ_t : mZero.timeOf inp ≤ 310 * S := by have := tm2Spec_const_timeOf dyadicLevelInEnc natEnc 0 inp; dsimp only [mZero]; omega
  have hZ_s : mZero.spaceOf inp ≤ 160 * S := by have := tm2Spec_const_spaceOf dyadicLevelInEnc natEnc 0 inp; dsimp only [mZero]; rw [h0L0] at this; omega
  have ⟨hLZ_t, hLZ_s, hLZ_o⟩ := tm_pair_ts dlL mZero inp hL_t hL_s hZ_t hZ_s hInL hLL (by rw [h0L0]; omega : _ ≤ 1)
  have hEq_t : tmNatEq.timeOf (ℓ, 0) ≤ 60 * W := by have h0 := tmNatEq_timeOf_le (ℓ, 0); dsimp only at h0; rw [h0L0] at h0; omega
  have hEq_s : tmNatEq.spaceOf (ℓ, 0) ≤ 60 * W := by have h0 := tmNatEq_spaceOf_le (ℓ, 0); dsimp only at h0; rw [h0L0] at h0; omega
  have ⟨hIs0_t, hIs0_s⟩ := tm_comp_ts (TM2Spec.pair dlL mZero) tmNatEq inp hLZ_t hLZ_s hEq_t hEq_s hInL hLZ_o (by simp [boolBitEnc] : _ ≤ 1)
  have hIs0_t' : mIs0.timeOf inp ≤ 20000 * S := le_trans hIs0_t (by omega)
  have hIs0_s' : mIs0.spaceOf inp ≤ 20000 * S := le_trans hIs0_s (by omega)
  have hS_C0T : 10 ^ 5 * S ≤ C0 * Ttot := by
    calc 10 ^ 5 * S ≤ 10 ^ 5 * Ttot := Nat.mul_le_mul_left _ hS_T
      _ ≤ C0 * Ttot := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have hS_C0St : 10 ^ 5 * S ≤ C0 * Stot := by
    calc 10 ^ 5 * S ≤ 10 ^ 5 * Stot := Nat.mul_le_mul_left _ hS_St
      _ ≤ C0 * Stot := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  have h10T : 10 * C0 * Ttot = 10 * (C0 * Ttot) := by ring
  have h10S : 10 * C0 * Stot = 10 * (C0 * Stot) := by ring
  unfold tmDyadicLevelPassFast; dsimp only [tmSpecCongr]
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hb0 := hC0b B B3 Q e U_list V0_list V1_list W hB3 hQ he hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
    dsimp only at hb0
    have hbt : (dlBranch0 M).timeOf inp ≤ C0 * Ttot := by
      have : C0b * (TmD + (e + 1) * (S + h * TmE)) ≤ C0 * Ttot := by
        have h1 : TmD + (e + 1) * (S + h * TmE) = Ttot := by dsimp only [Ttot]; simp
        rw [h1]; exact Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      exact le_trans hb0.1 (by dsimp only [TmD, d, S, h, TmE] at this; exact this)
    have hbs : (dlBranch0 M).spaceOf inp ≤ C0 * Stot := by
      have : C0b * (SmD + S + SmE) ≤ C0 * Stot := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      exact le_trans hb0.2.1 (by dsimp only [SmD, TmD, d, S, h, SmE, TmE] at this; exact this)
    have hOutL : (listBitEnc fxComplexEnc (dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list 0)).length ≤ 30 * S := by
      convert hb0.2.2.2.1 using 1; dsimp only [S, h]; ring
    have ⟨hC_t, hC_s⟩ := dl_cond_ts mIs0 (dlBranch0 M) (dlBranchPos M) inp hIs0_t' hIs0_s'
      (by simp [inp]; exact hbt : _ ≤ C0 * Ttot) (by simp [inp]; exact hbs : _ ≤ C0 * Stot)
      hInL (by convert hOutL using 2; unfold dyadicLevelPassFastFn; simp [inp] : _ ≤ 30 * S)
    refine ⟨le_trans hC_t (by change _ ≤ 10 * C0 * Ttot; omega),
      le_trans hC_s (by change _ ≤ 10 * C0 * Stot; omega),
      hb0.2.2.1, hb0.2.2.2.1, fun z hz => ?_⟩
    have hm := hb0.2.2.2.2 z hz; exact ⟨by omega, by omega, by omega⟩
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hbp := hCpb B B3 Q e ℓ U_list V0_list V1_list W hB3 hQ he hℓ1 hℓ hW hUL hV0L hV1L hU_ok hV0_ok hV1_ok
    dsimp only at hbp
    have hbt : (dlBranchPos M).timeOf inp ≤ C0 * Ttot :=
      le_trans hbp.1 (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))
    have hbs : (dlBranchPos M).spaceOf inp ≤ C0 * Stot :=
      le_trans hbp.2.1 (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))
    have hOutL : (listBitEnc fxComplexEnc (dyadicLevelPassFastFn B B3 Q e U_list V0_list V1_list ℓ)).length ≤ 30 * S := by
      convert hbp.2.2.2.1 using 1; dsimp only [S, h]; ring
    have ⟨hC_t, hC_s⟩ := dl_cond_ts mIs0 (dlBranch0 M) (dlBranchPos M) inp hIs0_t' hIs0_s'
      (by simp [inp, hℓ0]; exact hbt : _ ≤ C0 * Ttot) (by simp [inp, hℓ0]; exact hbs : _ ≤ C0 * Stot)
      hInL (by convert hOutL using 2; unfold dyadicLevelPassFastFn dlPosPassFn dlPosBodyFn; simp [inp, hℓ0] : _ ≤ 30 * S)
    exact ⟨le_trans hC_t (by change _ ≤ 10 * C0 * Ttot; omega),
      le_trans hC_s (by change _ ≤ 10 * C0 * Stot; omega),
      hbp.2.2.1, hbp.2.2.2.1, hbp.2.2.2.2⟩

attribute [irreducible] tmDyadicLevelPassFast

end PrimeFinTM2.TM2.CompressedConvolution
