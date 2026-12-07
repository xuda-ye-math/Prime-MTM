import PrimeFinTM2.PrimeCounting.PolynomialLinearOperationsModQ

/-!
# Quadratic Newton Inversion & Exponential over `ZMod q` on `FinTM2`

Implements and verifies:
1. `newtonInvList` & `listToPoly_newtonInvList`: exact match with `newtonInv`.
2. `newtonExpList` & `listToPoly_newtonExpList`: exact match with `newtonExp`.
3. `tmNewtonInvModQ (M)` & `tmNewtonInvModQ_cost`: `FinTM2` compilation of quadratic Newton
   power-series inversion in `O((k + 1) * (M(2 N B) + N B^2 + S))` time and
   `O(mulSpace M (2 N B) + N B + S)` space.
4. `tmNewtonExpModQ (M)` & `tmNewtonExpModQ_cost`: `FinTM2` compilation of quadratic Newton
   power-series exponential in `O((k + 1)^2 * (M(2 N B) + N (B M(2 B) + B^3) + S))` time and
   `O(mulSpace M (2 N B) + N B + S)` space.
-/

open Finset BigOperators Polynomial Turing Computability StateTransition
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section PolyNewtonModQSection

/-! ### Pure Specifications & `listToPoly` Bridges -/

/-- Maximum bit-length among entries of a coefficient list. -/
def maxNatEncLen : List ℕ → ℕ
  | [] => 0
  | x :: xs => max (natEnc x).length (maxNatEncLen xs)

lemma natEnc_length_le_maxNatEncLen {xs : List ℕ} {c : ℕ} (hc : c ∈ xs) :
    (natEnc c).length ≤ maxNatEncLen xs := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact le_max_left _ _
    · exact le_trans (ih hxs) (le_max_right _ _)

lemma maxNatEncLen_le_of_forall {xs : List ℕ} {B : ℕ} (h : ∀ c ∈ xs, (natEnc c).length ≤ B) :
    maxNatEncLen xs ≤ B := by
  induction xs with
  | nil => simp [maxNatEncLen]
  | cons x xs ih =>
    exact max_le (h x (List.mem_cons_self ..)) (ih fun c hc => h c (List.mem_cons_of_mem x hc))

lemma maxNatEncLen_le_polyEnc (xs : List ℕ) : maxNatEncLen xs ≤ (polyEnc xs).length := by
  induction xs with
  | nil => simp [maxNatEncLen]
  | cons x xs ih =>
    dsimp only [maxNatEncLen, polyEnc] at ih ⊢
    rw [listBitEnc_cons_length]
    omega

/-- Single quadratic Newton inversion step modulo `(X^m, q)`: `g ↦ g * (2 - f * g) mod (X^m, q)`. -/
def newtonInvStep (q m : ℕ) (f g : List ℕ) : List ℕ :=
  let fT := polyPadTrunc m f
  let fg := polyMulModQ q m fT g
  let twoSubFg := polySubModQ q m [2 % q] fg
  polyMulModQ q m g twoSubFg

lemma newtonInvStep_length (q m : ℕ) (f g : List ℕ) :
    (newtonInvStep q m f g).length = m := by
  simp [newtonInvStep, polyMulModQ_length]

lemma newtonInvStep_mem_lt {q m : ℕ} (hq : 1 ≤ q) {f g : List ℕ} {c : ℕ}
    (hc : c ∈ newtonInvStep q m f g) : c < q :=
  polyMulModQ_mem_lt hq hc

/-- Tail-recursive Newton inversion loop (`rem` doubling steps; halts immediately if `q = 0`). -/
def newtonInvAux (q : ℕ) (f : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, g => g
  | rem + 1, mCur, g =>
    if q = 0 then g
    else
      let mNext := 2 * mCur
      newtonInvAux q f rem mNext (newtonInvStep q mNext f g)

/-- Quadratic Newton power-series inverse modulo `(X^(2^k), q)`. -/
def newtonInvList (q : ℕ) (f : List ℕ) (k : ℕ) : List ℕ :=
  newtonInvAux q f k 1 [1 % q]

lemma newtonInvAux_length {q : ℕ} (hq : 1 ≤ q) (f : List ℕ) :
    ∀ (rem mCur : ℕ) (g : List ℕ), g.length = mCur →
      (newtonInvAux q f rem mCur g).length = mCur * 2 ^ rem
  | 0, mCur, g, hg => by simp [newtonInvAux, hg]
  | rem + 1, mCur, g, _ => by
    have hq0 : q ≠ 0 := by omega
    simp only [newtonInvAux, hq0, ↓reduceIte]
    rw [newtonInvAux_length hq f rem (2 * mCur) _ (newtonInvStep_length ..)]
    ring

lemma newtonInvList_length {q : ℕ} (hq : 1 ≤ q) (f : List ℕ) (k : ℕ) :
    (newtonInvList q f k).length = 2 ^ k := by
  simpa [newtonInvList] using newtonInvAux_length hq f k 1 [1 % q] rfl

lemma newtonInvAux_mem_lt {q : ℕ} (hq : 1 ≤ q) (f : List ℕ) :
    ∀ (rem mCur : ℕ) (g : List ℕ), (∀ c ∈ g, c < q) →
      ∀ c ∈ newtonInvAux q f rem mCur g, c < q
  | 0, _, _, hg, c, hc => hg c hc
  | rem + 1, mCur, g, _, c, hc => by
    have hq0 : q ≠ 0 := by omega
    simp only [newtonInvAux, hq0, ↓reduceIte] at hc
    exact newtonInvAux_mem_lt hq f rem (2 * mCur) _ (fun x hx => newtonInvStep_mem_lt hq hx) c hc

lemma newtonInvList_mem_lt {q : ℕ} (hq : 1 ≤ q) (f : List ℕ) (k : ℕ) {c : ℕ}
    (hc : c ∈ newtonInvList q f k) : c < q :=
  newtonInvAux_mem_lt hq f k 1 [1 % q]
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact Nat.mod_lt 1 (by omega)) c hc

lemma listToPoly_singleton_mod {q a : ℕ} :
    listToPoly q [a % q] = Polynomial.C ((a : ℕ) : ZMod q) := by
  ext i
  rw [coeff_listToPoly, Polynomial.coeff_C]
  cases i with
  | zero => simp [ZMod.natCast_mod]
  | succ j => simp

lemma listToPoly_newtonInvStep {q m : ℕ} (hq : 1 ≤ q) {f g : List ℕ}
    (hf : ∀ c ∈ f, c < q) (hg : ∀ c ∈ g, c < q) (hglen : g.length ≤ m) :
    listToPoly q (newtonInvStep q m f g) =
      truncPoly m (listToPoly q g * (2 - listToPoly q f * listToPoly q g)) := by
  dsimp only [newtonInvStep]
  have hfT_lt : ∀ c ∈ polyPadTrunc m f, c < q := fun _ hc => polyPadTrunc_mem_lt hq hf hc
  have hfT_len : (polyPadTrunc m f).length ≤ m := by rw [polyPadTrunc_length]
  have hfg_lt : ∀ c ∈ polyMulModQ q m (polyPadTrunc m f) g, c < q := fun _ hc => polyMulModQ_mem_lt hq hc
  have hfg_len : (polyMulModQ q m (polyPadTrunc m f) g).length ≤ m := by rw [polyMulModQ_length]
  have htwo_lt : ∀ c ∈ polySubModQ q m [2 % q] (polyMulModQ q m (polyPadTrunc m f) g), c < q :=
    fun _ hc => polySubModQ_mem_lt hq hc
  have htwo_len : (polySubModQ q m [2 % q] (polyMulModQ q m (polyPadTrunc m f) g)).length ≤ m := by
    rw [polySubModQ_length]
  rw [listToPoly_polyMulModQ hq hg htwo_lt hglen htwo_len,
    listToPoly_polySubModQ hq, listToPoly_singleton_mod,
    listToPoly_polyMulModQ hq hfT_lt hg hfT_len hglen,
    listToPoly_polyPadTrunc, truncPoly_mul_left]
  have h2 : Polynomial.C ((2 : ℕ) : ZMod q) = (2 : Polynomial (ZMod q)) := by
    rw [Nat.cast_ofNat, map_ofNat]
  rw [h2, truncPoly_mul_right, ← truncPoly_mul_right m (listToPoly q g) (2 - truncPoly m (listToPoly q f * listToPoly q g)),
    truncPoly_sub, truncPoly_truncPoly_of_le le_rfl, ← truncPoly_sub, truncPoly_mul_right]

lemma newtonInvAux_succ_right {q : ℕ} (hq : 1 ≤ q) (f : List ℕ) :
    ∀ (rem mCur : ℕ) (g : List ℕ),
      newtonInvAux q f (rem + 1) mCur g =
        newtonInvStep q (mCur * 2 ^ (rem + 1)) f (newtonInvAux q f rem mCur g)
  | 0, mCur, g => by
    have hq0 : q ≠ 0 := by omega
    simp only [newtonInvAux, hq0, ↓reduceIte]
    congr 1; ring
  | rem + 1, mCur, g => by
    have hq0 : q ≠ 0 := by omega
    conv_lhs => rw [newtonInvAux]; simp only [hq0, ↓reduceIte]
    rw [newtonInvAux_succ_right hq f rem (2 * mCur) _]
    conv_rhs => rw [newtonInvAux]; simp only [hq0, ↓reduceIte]
    congr 1; ring

/-- **Newton Inversion Correctness**:
For `1 ≤ q` and `f` with entries `< q`, `newtonInvList q f k` computes `newtonInv (listToPoly q f) k`. -/
theorem listToPoly_newtonInvList {q : ℕ} (hq : 1 ≤ q) {f : List ℕ} (hf : ∀ c ∈ f, c < q) (k : ℕ) :
    listToPoly q (newtonInvList q f k) = newtonInv (listToPoly q f) k := by
  induction k with
  | zero =>
    dsimp only [newtonInvList, newtonInvAux, newtonInv]
    rw [listToPoly_singleton_mod]; simp
  | succ r ih =>
    dsimp only [newtonInvList, newtonInv]
    rw [newtonInvAux_succ_right hq f r 1 [1 % q], one_mul]
    have hglen : (newtonInvList q f r).length ≤ 2 ^ (r + 1) := by
      rw [newtonInvList_length hq f r]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    change listToPoly q (newtonInvStep q (2 ^ (r + 1)) f (newtonInvList q f r)) = _
    rw [listToPoly_newtonInvStep hq hf (fun _ hc => newtonInvList_mem_lt hq f r hc) hglen, ih]

/-- Single quadratic Newton exponential step modulo `(X^(mNext), q)` using `j1`-round inversion (`mNext = 2^j1`). -/
def newtonExpStep (q j1 mNext : ℕ) (h g : List ℕ) : List ℕ :=
  let gInv := newtonInvList q g j1
  let dg := polyDerivModQ q g
  let prod := polyMulModQ q mNext dg gInv
  let logG := polyFormalIntModQ q (mNext - 1) prod
  let delta := polySubModQ q mNext h logG
  let onePlus := polyAddModQ q mNext [1 % q] delta
  polyMulModQ q mNext g onePlus

lemma newtonExpStep_length (q j1 mNext : ℕ) (h g : List ℕ) :
    (newtonExpStep q j1 mNext h g).length = mNext := by
  simp [newtonExpStep, polyMulModQ_length]

lemma newtonExpStep_mem_lt {q j1 mNext : ℕ} (hq : 1 ≤ q) {h g : List ℕ} {c : ℕ}
    (hc : c ∈ newtonExpStep q j1 mNext h g) : c < q :=
  polyMulModQ_mem_lt hq hc

/-- Tail-recursive Newton exponential loop (`rem` doubling steps; halts immediately if `q = 0`). -/
def newtonExpAux (q : ℕ) (h : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, g => g
  | rem + 1, j, mCur, g =>
    if q = 0 then g
    else
      let mNext := 2 * mCur
      newtonExpAux q h rem (j + 1) mNext (newtonExpStep q (j + 1) mNext h g)

/-- Quadratic Newton power-series exponential modulo `(X^(2^k), q)`. -/
def newtonExpList (q : ℕ) (h : List ℕ) (k : ℕ) : List ℕ :=
  newtonExpAux q h k 0 1 [1 % q]

lemma newtonExpAux_length {q : ℕ} (hq : 1 ≤ q) (h : List ℕ) :
    ∀ (rem j mCur : ℕ) (g : List ℕ), g.length = mCur →
      (newtonExpAux q h rem j mCur g).length = mCur * 2 ^ rem
  | 0, _, mCur, g, hg => by simp [newtonExpAux, hg]
  | rem + 1, j, mCur, g, _ => by
    have hq0 : q ≠ 0 := by omega
    simp only [newtonExpAux, hq0, ↓reduceIte]
    rw [newtonExpAux_length hq h rem (j + 1) (2 * mCur) _ (newtonExpStep_length ..)]
    ring

lemma newtonExpList_length {q : ℕ} (hq : 1 ≤ q) (h : List ℕ) (k : ℕ) :
    (newtonExpList q h k).length = 2 ^ k := by
  simpa [newtonExpList] using newtonExpAux_length hq h k 0 1 [1 % q] rfl

lemma newtonExpAux_mem_lt {q : ℕ} (hq : 1 ≤ q) (h : List ℕ) :
    ∀ (rem j mCur : ℕ) (g : List ℕ), (∀ c ∈ g, c < q) →
      ∀ c ∈ newtonExpAux q h rem j mCur g, c < q
  | 0, _, _, _, hg, c, hc => hg c hc
  | rem + 1, j, mCur, g, _, c, hc => by
    have hq0 : q ≠ 0 := by omega
    simp only [newtonExpAux, hq0, ↓reduceIte] at hc
    exact newtonExpAux_mem_lt hq h rem (j + 1) (2 * mCur) _ (fun x hx => newtonExpStep_mem_lt hq hx) c hc

lemma newtonExpList_mem_lt {q : ℕ} (hq : 1 ≤ q) (h : List ℕ) (k : ℕ) {c : ℕ}
    (hc : c ∈ newtonExpList q h k) : c < q :=
  newtonExpAux_mem_lt hq h k 0 1 [1 % q]
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact Nat.mod_lt 1 (by omega)) c hc

private lemma formalInt_truncPoly_of_le {F : Type*} [Field F] {m1 m2 : ℕ} (hm : m1 ≤ m2)
    (P : Polynomial F) : formalInt m1 (truncPoly m2 P) = formalInt m1 (truncPoly m1 P) := by
  ext i
  cases i with
  | zero => rw [coeff_formalInt_zero, coeff_formalInt_zero]
  | succ r =>
    rw [coeff_formalInt_succ, coeff_formalInt_succ]
    by_cases hr : r < m1
    · simp only [hr, ↓reduceIte, coeff_truncPoly, show r < m2 by omega]
    · simp only [hr, ↓reduceIte]

lemma listToPoly_newtonExpStep {q j : ℕ} [Fact q.Prime]
    (hmq : 2 ^ (j + 1) ≤ q) {h g : List ℕ}
    (hg : ∀ c ∈ g, c < q) (hglen : g.length ≤ 2 ^ (j + 1)) :
    listToPoly q (newtonExpStep q (j + 1) (2 ^ (j + 1)) h g) =
      truncPoly (2 ^ (j + 1))
        (listToPoly q g * (1 + (listToPoly q h -
          formalInt (2 ^ (j + 1) - 1)
            (truncPoly (2 ^ (j + 1) - 1)
              (Polynomial.derivative (listToPoly q g) * newtonInv (listToPoly q g) (j + 1)))))) := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  set m := 2 ^ (j + 1)
  have hm1_lt_q : m - 1 < q := by omega
  dsimp only [newtonExpStep]
  have hgInv_lt : ∀ c ∈ newtonInvList q g (j + 1), c < q := fun _ hc => newtonInvList_mem_lt hq g (j + 1) hc
  have hgInv_len : (newtonInvList q g (j + 1)).length ≤ m := by rw [newtonInvList_length hq g (j + 1)]
  have hdg_lt : ∀ c ∈ polyDerivModQ q g, c < q := fun _ hc => polyDerivModQ_mem_lt hq hc
  have hdg_len : (polyDerivModQ q g).length ≤ m := by rw [polyDerivModQ_length]; omega
  have h1p_lt : ∀ c ∈ polyAddModQ q m [1 % q] (polySubModQ q m h
      (polyFormalIntModQ q (m - 1) (polyMulModQ q m (polyDerivModQ q g) (newtonInvList q g (j + 1))))), c < q :=
    fun _ hc => polyAddModQ_mem_lt hq hc
  have h1p_len : (polyAddModQ q m [1 % q] (polySubModQ q m h
      (polyFormalIntModQ q (m - 1) (polyMulModQ q m (polyDerivModQ q g) (newtonInvList q g (j + 1)))))).length ≤ m := by
    rw [polyAddModQ_length]
  rw [listToPoly_polyMulModQ hq hg h1p_lt hglen h1p_len,
    listToPoly_polyAddModQ, listToPoly_singleton_mod,
    listToPoly_polySubModQ hq,
    listToPoly_polyFormalIntModQ (q := q) hm1_lt_q,
    listToPoly_polyMulModQ hq hdg_lt hgInv_lt hdg_len hgInv_len,
    listToPoly_polyDerivModQ q g,
    listToPoly_newtonInvList hq hg (j + 1),
    formalInt_truncPoly_of_le (show m - 1 ≤ m by omega)]
  have h1 : Polynomial.C ((1 : ℕ) : ZMod q) = (1 : Polynomial (ZMod q)) := by
    rw [Nat.cast_one, map_one]
  rw [h1, truncPoly_mul_right,
    ← truncPoly_mul_right m (listToPoly q g) (1 + truncPoly m (listToPoly q h - _)),
    truncPoly_add, truncPoly_truncPoly_of_le le_rfl, ← truncPoly_add, truncPoly_mul_right]

lemma newtonExpAux_succ_right {q : ℕ} (hq : 1 ≤ q) (h : List ℕ) :
    ∀ (rem j mCur : ℕ) (g : List ℕ),
      newtonExpAux q h (rem + 1) j mCur g =
        newtonExpStep q (j + rem + 1) (mCur * 2 ^ (rem + 1)) h (newtonExpAux q h rem j mCur g)
  | 0, j, mCur, g => by
    have hq0 : q ≠ 0 := by omega
    simp only [newtonExpAux, hq0, ↓reduceIte, add_zero]
    congr 1; ring
  | rem + 1, j, mCur, g => by
    have hq0 : q ≠ 0 := by omega
    conv_lhs => rw [newtonExpAux]; simp only [hq0, ↓reduceIte]
    rw [newtonExpAux_succ_right hq h rem (j + 1) (2 * mCur) _]
    conv_rhs => rw [newtonExpAux]; simp only [hq0, ↓reduceIte]
    congr 1; omega; ring

/-- **Newton Exponential Correctness**:
For `[Fact q.Prime]` and `2^k ≤ q`, `newtonExpList q h k` computes `newtonExp (listToPoly q h) k`! -/
theorem listToPoly_newtonExpList {q : ℕ} [Fact q.Prime] (h : List ℕ) {k : ℕ} (hkq : 2 ^ k ≤ q) :
    listToPoly q (newtonExpList q h k) = newtonExp (listToPoly q h) k := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  induction k with
  | zero =>
    dsimp only [newtonExpList, newtonExpAux, newtonExp]
    rw [listToPoly_singleton_mod]; simp
  | succ r ih =>
    have hrq : 2 ^ r ≤ q := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hkq
    dsimp only [newtonExpList, newtonExp]
    rw [newtonExpAux_succ_right hq h r 0 1 [1 % q], zero_add, one_mul]
    have hglen : (newtonExpList q h r).length ≤ 2 ^ (r + 1) := by
      rw [newtonExpList_length hq h r]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    change listToPoly q (newtonExpStep q (r + 1) (2 ^ (r + 1)) h (newtonExpList q h r)) = _
    rw [listToPoly_newtonExpStep hkq (fun _ hc => newtonExpList_mem_lt hq h r hc) hglen, ih hrq]

/-! ### FinTM2 Compilation of `newtonInvList` (`tmNewtonInvModQ`) -/

private abbrev InvArg := (ℕ × ℕ) × (List ℕ × List ℕ)
private abbrev invArgEnc : InvArg → List Bool := pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

private lemma invArgEnc_length (a : InvArg) :
    (invArgEnc a).length =
      4 * (natEnc a.1.1).length + 2 * (natEnc a.1.2).length +
      2 * (polyEnc a.2.1).length + (polyEnc a.2.2).length + 8 := by
  simp only [invArgEnc, pairBitEnc_length]; omega

private noncomputable def tmInvArgQ : TM2Spec invArgEnc natEnc (fun a => a.1.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvArgM : TM2Spec invArgEnc natEnc (fun a => a.1.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvArgF : TM2Spec invArgEnc polyEnc (fun a => a.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvArgG : TM2Spec invArgEnc polyEnc (fun a => a.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvArgProjs_cost (a : InvArg) :
    let L := (invArgEnc a).length + 1
    (tmInvArgQ.timeOf a ≤ 150 * L ∧ tmInvArgQ.spaceOf a ≤ 20 * L) ∧
    (tmInvArgM.timeOf a ≤ 150 * L ∧ tmInvArgM.spaceOf a ≤ 20 * L) ∧
    (tmInvArgF.timeOf a ≤ 150 * L ∧ tmInvArgF.spaceOf a ≤ 20 * L) ∧
    (tmInvArgG.timeOf a ≤ 150 * L ∧ tmInvArgG.spaceOf a ≤ 20 * L) := by
  set L := (invArgEnc a).length + 1
  have hL7 : 7 ≤ L := by dsimp only [L]; rw [invArgEnc_length]; omega
  have hInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) a).length + 1 = L := rfl
  have h1 : (nat2Enc a.1).length ≤ L := by rw [nat2Enc_length]; dsimp only [L]; rw [invArgEnc_length]; omega
  have h1p : (pairBitEnc natEnc natEnc a.1).length ≤ L := h1
  have h2 : (pairBitEnc polyEnc polyEnc a.2).length ≤ L := by rw [pairBitEnc_length]; dsimp only [L]; rw [invArgEnc_length]; omega
  have hq : (natEnc a.1.1).length ≤ L := by dsimp only [L]; rw [invArgEnc_length]; omega
  have hm : (natEnc a.1.2).length ≤ L := by dsimp only [L]; rw [invArgEnc_length]; omega
  have hf : (polyEnc a.2.1).length ≤ L := by dsimp only [L]; rw [invArgEnc_length]; omega
  have hg : (polyEnc a.2.2).length ≤ L := by dsimp only [L]; rw [invArgEnc_length]; omega
  have hFT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf a ≤ 16 * L := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hFS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf a ≤ 10 * L := by
    simp only [tm2Spec_fst_spaceOf]; omega
  have hST : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf a ≤ 16 * L := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hSS : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf a ≤ 10 * L := by
    simp only [tm2Spec_snd_spaceOf]; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmInvArgQ, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) a hFT (t₂ := 16 * L)
      (by simp only [tm2Spec_fst_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvArgQ, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.fst natEnc natEnc) a hFS (s₂ := 10 * L)
      (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 3 * L) (s := 20 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvArgM, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) a hFT (t₂ := 16 * L)
      (by simp only [tm2Spec_snd_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvArgM, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.snd natEnc natEnc) a hFS (s₂ := 10 * L)
      (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 3 * L) (s := 20 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvArgF, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.fst polyEnc polyEnc) a hST (t₂ := 16 * L)
      (by simp only [tm2Spec_fst_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvArgF, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.fst polyEnc polyEnc) a hSS (s₂ := 10 * L)
      (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 3 * L) (s := 20 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvArgG, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.snd polyEnc polyEnc) a hST (t₂ := 16 * L)
      (by simp only [tm2Spec_snd_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvArgG, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.snd polyEnc polyEnc) a hSS (s₂ := 10 * L)
      (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 3 * L) (s := 20 * L) (by omega) (by omega) (by omega)

attribute [irreducible] tmInvArgQ tmInvArgM tmInvArgF tmInvArgG

private noncomputable def tmInvModConst (c : ℕ) : TM2Spec invArgEnc polyEnc (fun a => [c % a.1.1]) :=
  let mP := TM2Spec.pair (TM2Spec.const invArgEnc natEnc c) tmInvArgQ
  let mRaw := TM2Spec.comp (TM2Spec.comp mP tmNatMod) (tmSingleton natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvModConst_cost (c : ℕ) (a : InvArg) :
    let W := (natEnc a.1.1).length + (natEnc c).length + 2
    let L := (invArgEnc a).length + 1
    (tmInvModConst c).timeOf a ≤ 5 * 10 ^ 9 * W ^ 2 + 2500 * L ∧
    (tmInvModConst c).spaceOf a ≤ 60000 * W + 100 * L := by
  set W := (natEnc a.1.1).length + (natEnc c).length + 2
  set L := (invArgEnc a).length + 1
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hProjs := tmInvArgProjs_cost a
  have hQT : tmInvArgQ.timeOf a ≤ 150 * L := hProjs.1.1
  have hQS : tmInvArgQ.spaceOf a ≤ 20 * L := hProjs.1.2
  have hModL : (natEnc (c % a.1.1)).length ≤ W := le_trans (natEnc_length_mod_le c a.1.1) (by dsimp only [W]; omega)
  have hPairL : (nat2Enc (c, a.1.1)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hOutL : (listBitEnc natEnc [c % a.1.1]).length ≤ 3 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hCT : (TM2Spec.const invArgEnc natEnc c).timeOf a ≤ 4 * L + 2 * W := by
    simp only [tm2Spec_const_timeOf]; dsimp only [L, W]; omega
  have hCS : (TM2Spec.const invArgEnc natEnc c).spaceOf a ≤ 4 * L + 2 * W := by
    simp only [tm2Spec_const_spaceOf]; dsimp only [L, W]; omega
  have hModT : tmNatMod.timeOf (c, a.1.1) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (c, a.1.1); dsimp only [Prod.fst, Prod.snd] at ht
    have hsq : ((natEnc c).length + (natEnc a.1.1).length + 1) ^ 2 ≤ W ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hModS : tmNatMod.spaceOf (c, a.1.1) ≤ 44000 * W := by
    have hs := tmNatMod_spaceOf_le (c, a.1.1); dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W]; omega
  have hSingC := tmSingleton_cost natEnc (c % a.1.1)
  dsimp only [tmInvModConst, TM2Spec.weaken]
  constructor
  · have hPT := pair_t _ tmInvArgQ a hCT hQT (l := L + 3 * W) (by dsimp only [L, W]; omega)
    have hMT := comp_t _ tmNatMod a hPT hModT (l := L + 5 * W) (by dsimp only [L, W] at hPairL hModL ⊢; omega)
    have hAll := comp_t _ (tmSingleton natEnc) a hMT hSingC.1 (l := L + 5 * W) (by dsimp only [L, W] at hModL hOutL ⊢; omega)
    nlinarith only [hAll, hModL, hW1, hWleW2, hL1]
  · have hPS := pair_s_flat _ tmInvArgQ a hCS hQS (l := L + 3 * W) (s := 40 * L + 20 * W)
      (by dsimp only [L, W]; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ tmNatMod a hPS hModS (l := L + 5 * W) (s := 60 * L + 50000 * W)
      (by dsimp only [L, W] at hPairL hModL ⊢; omega) (by omega) (by omega)
    exact comp_s_flat _ (tmSingleton natEnc) a hMS hSingC.2 (l := L + 5 * W) (s := 60000 * W + 100 * L)
      (by dsimp only [L, W] at hModL hOutL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmInvModConst

private noncomputable def tmInvFG (M : MulSpec) :
    TM2Spec invArgEnc polyEnc (fun a => polyMulModQ a.1.1 a.1.2 (polyPadTrunc a.1.2 a.2.1) a.2.2) :=
  let mFT := TM2Spec.comp (TM2Spec.pair tmInvArgM tmInvArgF) tmPolyPadTrunc
  let mIn := TM2Spec.pair (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.pair mFT tmInvArgG)
  let mRaw := TM2Spec.comp mIn (tmPolyMulModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvFG_cost (M : MulSpec) (a : InvArg) :
    let q := a.1.1; let m := a.1.2; let f := a.2.1; let g := a.2.2
    let B := kroneckerStride q m
    let N := max m g.length + 1
    let S := (polyEnc f).length + (polyEnc g).length + B
    (tmInvFG M).timeOf a ≤ 10 ^ 3 * mulTimeBound M (2 * N * B) + 8 * 10 ^ 12 * (N * B ^ 2 + S) ∧
    (tmInvFG M).spaceOf a ≤ 30 * mulSpace M (2 * N * B) + 4 * 10 ^ 6 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set m := a.1.2; set f := a.2.1; set g := a.2.2
  set B := kroneckerStride q m
  set N := max m g.length + 1
  set S := (polyEnc f).length + (polyEnc g).length + B
  set fT := polyPadTrunc m f
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hLmB : (natEnc m).length + 1 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hLqB : (natEnc q).length + 1 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hm_NB : m ≤ N * B := le_trans (by dsimp only [N]; omega) (Nat.le_mul_of_pos_right N (by omega))
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hmLm_NB2 : (m + 1) * ((natEnc m).length + 1) ≤ N * B ^ 2 :=
    le_trans (Nat.mul_le_mul (by dsimp only [N]; omega) hLmB) hNB_NB2
  have hInL : (invArgEnc a).length ≤ 6 * S := by rw [invArgEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hFTLen : fT.length = m := polyPadTrunc_length m f
  have hFTL : (polyEnc fT).length ≤ S + 2 * (N * B) := by
    have := polyEnc_polyPadTrunc_le m f; dsimp only [fT, S]; omega
  have hOutL : (polyEnc (polyMulModQ q m fT g)).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_kroneckerUnpack_length_le B m (kroneckerPack B fT * kroneckerPack B g)
    have hmod : ∀ ys : List ℕ, (listBitEnc natEnc (ys.map (· % q))).length ≤ (listBitEnc natEnc ys).length := by
      intro ys; induction ys with
      | nil => simp [listBitEnc]
      | cons y ys ih => rw [List.map_cons, listBitEnc_cons_length, listBitEnc_cons_length]; have := natEnc_length_mod_le y q; omega
    have h2 : m * (2 * B + 2) ≤ 4 * (N * B) := by
      have hmN : m ≤ N := by dsimp only [N]; omega
      nlinarith only [hB4, hmN]
    exact le_trans (hmod _) (le_trans h1 h2)
  have hProjs := tmInvArgProjs_cost a
  have hMT : tmInvArgM.timeOf a ≤ 1050 * S := le_trans hProjs.2.1.1 (by dsimp only [S]; omega)
  have hMS : tmInvArgM.spaceOf a ≤ 140 * S := le_trans hProjs.2.1.2 (by dsimp only [S]; omega)
  have hFT0 : tmInvArgF.timeOf a ≤ 1050 * S := le_trans hProjs.2.2.1.1 (by dsimp only [S]; omega)
  have hFS0 : tmInvArgF.spaceOf a ≤ 140 * S := le_trans hProjs.2.2.1.2 (by dsimp only [S]; omega)
  have hGT : tmInvArgG.timeOf a ≤ 1050 * S := le_trans hProjs.2.2.2.1 (by dsimp only [S]; omega)
  have hGS : tmInvArgG.spaceOf a ≤ 140 * S := le_trans hProjs.2.2.2.2 (by dsimp only [S]; omega)
  have hFstT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf a ≤ 40 * S := by
    simp only [tm2Spec_fst_timeOf, pairBitEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hFstS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf a ≤ 40 * S := by
    simp only [tm2Spec_fst_spaceOf, pairBitEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hPadC := tmPolyPadTrunc_cost (m, f)
  have hPadT : tmPolyPadTrunc.timeOf (m, f) ≤ 5 * 10 ^ 7 * (N * B ^ 2 + S) := by
    dsimp only at hPadC; dsimp only [S] at hPadC ⊢
    have : (polyEnc f).length + ((natEnc m).length + 1) ≤ S := by dsimp only [S]; omega
    nlinarith only [hPadC.1, hmLm_NB2, this]
  have hPadS : tmPolyPadTrunc.spaceOf (m, f) ≤ 30000 * (N * B + S) := by
    dsimp only at hPadC
    have : (polyEnc f).length + ((natEnc m).length + 1) ≤ S := by dsimp only [S]; omega
    omega
  have hMulC := tmPolyMulModQ_cost M ((q, m), (fT, g))
  have hN_eq : max m (max fT.length g.length) + 1 = N := by rw [hFTLen]; dsimp only [N]; omega
  have hMulT : (tmPolyMulModQ M).timeOf ((q, m), (fT, g)) ≤
      400 * mulTimeBound M (2 * N * B) + 10 ^ 12 * (3 * (N * B ^ 2) + 2 * S) := by
    dsimp only at hMulC; rw [hN_eq] at hMulC
    have hS' : (polyEnc fT).length + (polyEnc g).length + B ≤ 2 * S + 2 * (N * B) := by dsimp only [S]; omega
    nlinarith only [hMulC.1, hS', hNB_NB2]
  have hMulS : (tmPolyMulModQ M).spaceOf ((q, m), (fT, g)) ≤
      20 * mulSpace M (2 * N * B) + 10 ^ 6 * (3 * (N * B) + 2 * S) := by
    dsimp only at hMulC; rw [hN_eq] at hMulC
    have hS' : (polyEnc fT).length + (polyEnc g).length + B ≤ 2 * S + 2 * (N * B) := by dsimp only [S]; omega
    have h0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
    linarith only [hMulC.2, hS', h0]
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hPMFL : (pairBitEnc natEnc polyEnc (m, f)).length ≤ 3 * S := by rw [pairBitEnc_length]; dsimp only [S]; omega
  have hMulInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, (fT, g))).length ≤ 10 * S + 6 * (N * B) := by
    change (invArgEnc (a.1, (fT, g))).length ≤ _; rw [invArgEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S] at hFTL ⊢; omega
  dsimp only [tmInvFG, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmInvArgM tmInvArgF a hMT hFT0 (l := 9 * S) (by dsimp only [m, f, S] at hInL hLmB ⊢; omega)
    have hFTt := comp_t _ tmPolyPadTrunc a hP1 hPadT (l := 12 * S + 3 * (N * B))
      (by dsimp only [m, f, fT] at hInL hPMFL hFTL ⊢; omega)
    have hP2 := pair_t _ tmInvArgG a hFTt hGT (l := 10 * S + 3 * (N * B))
      (by dsimp only [m, f, g, fT, S] at hInL hFTL ⊢; omega)
    have hInT := pair_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) _ a hFstT hP2 (l := 16 * S + 6 * (N * B))
      (by dsimp only [invArgEnc] at hInL; rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [q, m, f, g, fT, B, kroneckerStride, S] at hInL hFTL ⊢; omega)
    have hAll := comp_t _ (tmPolyMulModQ M) a hInT hMulT (l := 18 * S + 12 * (N * B))
      (by change (invArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, (fT, g))).length +
            (polyEnc (polyMulModQ q m fT g)).length + 1 ≤ _
          omega)
    exact le_trans hAll (by linarith only [hM0, hNB_NB2, hB_NB, hS4])
  · have hP1 := pair_s_flat tmInvArgM tmInvArgF a hMS hFS0 (l := 9 * S) (s := 200 * S)
      (by dsimp only [m, f, S] at hInL hLmB ⊢; omega) (by omega) (by omega)
    have hFTs := comp_s_flat _ tmPolyPadTrunc a hP1 hPadS (l := 12 * S + 3 * (N * B)) (s := 40000 * (N * B + S))
      (by dsimp only [m, f, fT] at hInL hPMFL hFTL ⊢; omega) (by omega) (by omega)
    have hP2 := pair_s_flat _ tmInvArgG a hFTs hGS (l := 10 * S + 3 * (N * B)) (s := 50000 * (N * B + S))
      (by dsimp only [m, f, g, fT, S] at hInL hFTL ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) _ a hFstS hP2
      (l := 16 * S + 6 * (N * B)) (s := 60000 * (N * B + S))
      (by dsimp only [invArgEnc] at hInL; rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [q, m, f, g, fT, B, kroneckerStride, S] at hInL hFTL ⊢; omega)
      (by omega) (by omega)
    exact comp_s_flat _ (tmPolyMulModQ M) a hInS hMulS (l := 18 * S + 12 * (N * B))
      (s := 30 * mulSpace M (2 * N * B) + 4 * 10 ^ 6 * (N * B + S))
      (by change (invArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, (fT, g))).length +
            (polyEnc (polyMulModQ q m fT g)).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmInvFG

private noncomputable def tmInvTwoSub (M : MulSpec) :
    TM2Spec invArgEnc polyEnc
      (fun a => polySubModQ a.1.1 a.1.2 [2 % a.1.1] (polyMulModQ a.1.1 a.1.2 (polyPadTrunc a.1.2 a.2.1) a.2.2)) :=
  let mIn := TM2Spec.pair (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.pair (tmInvModConst 2) (tmInvFG M))
  let mRaw := TM2Spec.comp mIn tmPolySubModQ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvTwoSub_cost (M : MulSpec) (a : InvArg) (hq : 1 ≤ a.1.1) :
    let q := a.1.1; let m := a.1.2; let f := a.2.1; let g := a.2.2
    let B := kroneckerStride q m
    let N := max m g.length + 1
    let S := (polyEnc f).length + (polyEnc g).length + B
    (tmInvTwoSub M).timeOf a ≤ 10 ^ 4 * mulTimeBound M (2 * N * B) + 12 * 10 ^ 13 * (N * B ^ 2 + S) ∧
    (tmInvTwoSub M).spaceOf a ≤ 40 * mulSpace M (2 * N * B) + 12 * 10 ^ 6 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set m := a.1.2; set f := a.2.1; set g := a.2.2
  set B := kroneckerStride q m
  set N := max m g.length + 1
  set S := (polyEnc f).length + (polyEnc g).length + B
  set fg := polyMulModQ q m (polyPadTrunc m f) g
  set res := polySubModQ q m [2 % q] fg
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have h2L : (natEnc 2).length = 2 := by decide
  have hLmB : (natEnc m).length + 1 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hLqB : (natEnc q).length + 1 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hB2_NB2 : B ^ 2 ≤ N * B ^ 2 := Nat.le_mul_of_pos_left _ hN1
  have hInL : (invArgEnc a).length ≤ 6 * S := by rw [invArgEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have h2modB : ∀ c ∈ ([2 % q] : List ℕ), (natEnc c).length ≤ (natEnc q).length := by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact natEnc_length_mono (le_of_lt (Nat.mod_lt 2 (by omega)))
  have hfgB : ∀ c ∈ fg, (natEnc c).length ≤ (natEnc q).length := fun c hc =>
    natEnc_length_mono (le_of_lt (polyMulModQ_mem_lt hq hc))
  have hresB : ∀ c ∈ res, (natEnc c).length ≤ (natEnc q).length := fun c hc =>
    natEnc_length_mono (le_of_lt (polySubModQ_mem_lt hq hc))
  have h2L' : (polyEnc [2 % q]).length ≤ 3 * B := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
    have := h2modB (2 % q) (List.mem_singleton.mpr rfl); omega
  have hfgL : (polyEnc fg).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc hfgB
    rw [polyMulModQ_length] at h1
    have : m * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      have hmN : m ≤ N := by dsimp only [N]; omega
      have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by omega
      calc m * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul hmN hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 this
  have hresL : (polyEnc res).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc hresB
    rw [polySubModQ_length] at h1
    have : m * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      have hmN : m ≤ N := by dsimp only [N]; omega
      have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by omega
      calc m * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul hmN hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 this
  have hFstT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf a ≤ 40 * S := by
    simp only [tm2Spec_fst_timeOf, pairBitEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hFstS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf a ≤ 40 * S := by
    simp only [tm2Spec_fst_spaceOf, pairBitEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hC2 := tmInvModConst_cost 2 a
  have hC2T : (tmInvModConst 2).timeOf a ≤ 5 * 10 ^ 9 * B ^ 2 + 20000 * S := by
    dsimp only at hC2; rw [h2L] at hC2
    have hsq : ((natEnc a.1.1).length + 2 + 2) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by dsimp only [q, B, kroneckerStride]; omega) 2
    nlinarith only [hC2.1, hsq, hInL, hS4]
  have hC2S : (tmInvModConst 2).spaceOf a ≤ 60000 * B + 700 * S := by
    dsimp only at hC2; rw [h2L] at hC2
    have hle : (natEnc a.1.1).length + 2 + 2 ≤ B := by dsimp only [q, B, kroneckerStride]; omega
    omega
  have hFGC := tmInvFG_cost M a
  have hFGT : (tmInvFG M).timeOf a ≤ 10 ^ 3 * mulTimeBound M (2 * N * B) + 8 * 10 ^ 12 * (N * B ^ 2 + S) := hFGC.1
  have hFGS : (tmInvFG M).spaceOf a ≤ 30 * mulSpace M (2 * N * B) + 4 * 10 ^ 6 * (N * B + S) := hFGC.2
  have hSubC := tmPolySubModQ_cost ((q, m), ([2 % q], fg)) h2modB hfgB
  have hSubT : tmPolySubModQ.timeOf ((q, m), ([2 % q], fg)) ≤ 2 * 10 ^ 13 * (N * B ^ 2 + S) := by
    dsimp only at hSubC
    have hWle : (natEnc q).length + 2 * (natEnc q).length + 2 ≤ 2 * B := by dsimp only [B, kroneckerStride]; omega
    have hsq : ((natEnc q).length + 2 * (natEnc q).length + 2) ^ 2 ≤ 4 * B ^ 2 := by nlinarith only [hWle]
    have hLmB2 : (natEnc m).length + 1 ≤ B ^ 2 := le_trans hLmB (by nlinarith only [hB4])
    have hprod : (m + 1) * (((natEnc q).length + 2 * (natEnc q).length + 2) ^ 2 + ((natEnc m).length + 1)) ≤ N * (5 * B ^ 2) :=
      Nat.mul_le_mul (by dsimp only [N]; omega) (by omega)
    have hS' : (polyEnc [2 % q]).length + (polyEnc fg).length + (natEnc q).length + 1 + ((natEnc m).length + 1) ≤ 5 * B + 4 * (N * B) := by omega
    have hr : N * (5 * B ^ 2) = 5 * (N * B ^ 2) := by ring
    nlinarith only [hSubC.1, hprod, hr, hS', hB_NB, hNB_NB2, hS4]
  have hSubS : tmPolySubModQ.spaceOf ((q, m), ([2 % q], fg)) ≤ 5 * 10 ^ 6 * (N * B + S) := by
    dsimp only at hSubC
    have hWle : (natEnc q).length + 2 * (natEnc q).length + 2 ≤ 2 * B := by dsimp only [B, kroneckerStride]; omega
    have hprod : (m + 1) * ((natEnc q).length + 2 * (natEnc q).length + 2) ≤ 2 * (N * B) := by
      calc (m + 1) * ((natEnc q).length + 2 * (natEnc q).length + 2) ≤ N * (2 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hWle
        _ = 2 * (N * B) := by ring
    have hS' : (polyEnc [2 % q]).length + (polyEnc fg).length + (natEnc q).length + 1 + ((natEnc m).length + 1) ≤ 5 * B + 4 * (N * B) := by omega
    linarith only [hSubC.2, hprod, hS', hB_NB, hS4]
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hSubInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, ([2 % q], fg))).length ≤ 14 * (N * B) + 4 * S := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]
    dsimp only [q, m, B, kroneckerStride, S] at h2L' hfgL hB_NB ⊢; omega
  dsimp only [tmInvTwoSub, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t (tmInvModConst 2) (tmInvFG M) a hC2T hFGT (l := 10 * S + 5 * (N * B))
      (by dsimp only [q, m, f, g, fg, S] at hInL h2L' hfgL hB_NB ⊢; omega)
    have hInT := pair_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) _ a hFstT hP1 (l := 12 * S + 14 * (N * B))
      (by dsimp only [invArgEnc] at hInL; rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [q, m, f, g, fg, B, kroneckerStride, S] at hInL h2L' hfgL hB_NB ⊢; omega)
    have hAll := comp_t _ tmPolySubModQ a hInT hSubT (l := 12 * S + 20 * (N * B))
      (by change (invArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, ([2 % q], fg))).length +
            (polyEnc res).length + 1 ≤ _
          omega)
    exact le_trans hAll (by linarith only [hM0, hB2_NB2, hNB_NB2, hB_NB, hS4])
  · have hP1 := pair_s_flat (tmInvModConst 2) (tmInvFG M) a hC2S hFGS (l := 10 * S + 5 * (N * B))
      (s := 35 * mulSpace M (2 * N * B) + 5 * 10 ^ 6 * (N * B + S))
      (by dsimp only [q, m, f, g, fg, S] at hInL h2L' hfgL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInS := pair_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) _ a hFstS hP1
      (l := 12 * S + 14 * (N * B)) (s := 38 * mulSpace M (2 * N * B) + 6 * 10 ^ 6 * (N * B + S))
      (by dsimp only [invArgEnc] at hInL; rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [q, m, f, g, fg, B, kroneckerStride, S] at hInL h2L' hfgL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ tmPolySubModQ a hInS hSubS (l := 12 * S + 20 * (N * B))
      (s := 40 * mulSpace M (2 * N * B) + 12 * 10 ^ 6 * (N * B + S))
      (by change (invArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, ([2 % q], fg))).length +
            (polyEnc res).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmInvTwoSub

private noncomputable def tmInvGNext (M : MulSpec) :
    TM2Spec invArgEnc polyEnc (fun a => newtonInvStep a.1.1 a.1.2 a.2.1 a.2.2) :=
  let mIn := TM2Spec.pair (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.pair tmInvArgG (tmInvTwoSub M))
  let mRaw := TM2Spec.comp mIn (tmPolyMulModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvGNext_cost (M : MulSpec) (a : InvArg) (hq : 1 ≤ a.1.1) :
    let q := a.1.1; let m := a.1.2; let f := a.2.1; let g := a.2.2
    let B := kroneckerStride q m
    let N := max m g.length + 1
    let S := (polyEnc f).length + (polyEnc g).length + B
    (tmInvGNext M).timeOf a ≤ 10 ^ 5 * mulTimeBound M (2 * N * B) + 10 ^ 15 * (N * B ^ 2 + S) ∧
    (tmInvGNext M).spaceOf a ≤ 60 * mulSpace M (2 * N * B) + 20 * 10 ^ 6 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set m := a.1.2; set f := a.2.1; set g := a.2.2
  set B := kroneckerStride q m
  set N := max m g.length + 1
  set S := (polyEnc f).length + (polyEnc g).length + B
  set twoSub := polySubModQ q m [2 % q] (polyMulModQ q m (polyPadTrunc m f) g)
  set res := newtonInvStep q m f g
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hInL : (invArgEnc a).length ≤ 6 * S := by rw [invArgEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hTSLen : twoSub.length = m := polySubModQ_length ..
  have hTSL : (polyEnc twoSub).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := twoSub) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polySubModQ_mem_lt hq hc)))
    rw [hTSLen] at h1
    have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
    have h2 : m * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      calc m * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 h2
  have hResL : (polyEnc res).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := res) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonInvStep_mem_lt hq hc)))
    rw [newtonInvStep_length] at h1
    have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
    have h2 : m * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      calc m * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 h2
  have hProjs := tmInvArgProjs_cost a
  have hGT : tmInvArgG.timeOf a ≤ 1050 * S := le_trans hProjs.2.2.2.1 (by dsimp only [S]; omega)
  have hGS : tmInvArgG.spaceOf a ≤ 140 * S := le_trans hProjs.2.2.2.2 (by dsimp only [S]; omega)
  have hFstT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf a ≤ 40 * S := by
    simp only [tm2Spec_fst_timeOf, pairBitEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hFstS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf a ≤ 40 * S := by
    simp only [tm2Spec_fst_spaceOf, pairBitEnc_length]; dsimp only [q, m, f, g, B, kroneckerStride, S]; omega
  have hTSC := tmInvTwoSub_cost M a hq
  have hTST : (tmInvTwoSub M).timeOf a ≤ 10 ^ 4 * mulTimeBound M (2 * N * B) + 12 * 10 ^ 13 * (N * B ^ 2 + S) := hTSC.1
  have hTSS : (tmInvTwoSub M).spaceOf a ≤ 40 * mulSpace M (2 * N * B) + 12 * 10 ^ 6 * (N * B + S) := hTSC.2
  have hMulC := tmPolyMulModQ_cost M ((q, m), (g, twoSub))
  have hN_eq : max m (max g.length twoSub.length) + 1 = N := by rw [hTSLen]; dsimp only [N]; omega
  have hMulT : (tmPolyMulModQ M).timeOf ((q, m), (g, twoSub)) ≤
      400 * mulTimeBound M (2 * N * B) + 5 * 10 ^ 12 * (N * B ^ 2 + S) := by
    dsimp only at hMulC; rw [hN_eq] at hMulC
    have hS' : (polyEnc g).length + (polyEnc twoSub).length + B ≤ S + 4 * (N * B) := by dsimp only [S]; omega
    nlinarith only [hMulC.1, hS', hNB_NB2]
  have hMulS : (tmPolyMulModQ M).spaceOf ((q, m), (g, twoSub)) ≤
      20 * mulSpace M (2 * N * B) + 5 * 10 ^ 6 * (N * B + S) := by
    dsimp only at hMulC; rw [hN_eq] at hMulC
    have hS' : (polyEnc g).length + (polyEnc twoSub).length + B ≤ S + 4 * (N * B) := by dsimp only [S]; omega
    have h0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
    linarith only [hMulC.2, hS', h0]
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hMulInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, (g, twoSub))).length ≤ 6 * S + 6 * (N * B) := by
    change (invArgEnc (a.1, (g, twoSub))).length ≤ _; rw [invArgEnc_length]; dsimp only [q, m, g, B, kroneckerStride, S] at hTSL ⊢; omega
  dsimp only [tmInvGNext, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmInvArgG (tmInvTwoSub M) a hGT hTST (l := 10 * S + 5 * (N * B))
      (by dsimp only [q, m, f, g, twoSub, S] at hInL hTSL ⊢; omega)
    have hInT := pair_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) _ a hFstT hP1 (l := 12 * S + 8 * (N * B))
      (by dsimp only [invArgEnc] at hInL; rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [q, m, f, g, twoSub, B, kroneckerStride, S] at hInL hTSL ⊢; omega)
    have hAll := comp_t _ (tmPolyMulModQ M) a hInT hMulT (l := 14 * S + 12 * (N * B))
      (by change (invArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, (g, twoSub))).length +
            (polyEnc res).length + 1 ≤ _
          omega)
    exact le_trans hAll (by linarith only [hM0, hNB_NB2, hB_NB, hS4])
  · have hP1 := pair_s_flat tmInvArgG (tmInvTwoSub M) a hGS hTSS (l := 10 * S + 5 * (N * B))
      (s := 45 * mulSpace M (2 * N * B) + 13 * 10 ^ 6 * (N * B + S))
      (by dsimp only [q, m, f, g, twoSub, S] at hInL hTSL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInS := pair_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) _ a hFstS hP1
      (l := 12 * S + 8 * (N * B)) (s := 50 * mulSpace M (2 * N * B) + 14 * 10 ^ 6 * (N * B + S))
      (by dsimp only [invArgEnc] at hInL; rw [nat2Enc_length, pairBitEnc_length polyEnc polyEnc]; dsimp only [q, m, f, g, twoSub, B, kroneckerStride, S] at hInL hTSL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ (tmPolyMulModQ M) a hInS hMulS (l := 14 * S + 12 * (N * B))
      (s := 60 * mulSpace M (2 * N * B) + 20 * 10 ^ 6 * (N * B + S))
      (by change (invArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) (a.1, (g, twoSub))).length +
            (polyEnc res).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmInvGNext

/-- Loop state for `tmNewtonInvLoop`: `((q, (rem, mCur)), (f, g))`. -/
private abbrev InvSt := (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ)
private abbrev invStEnc : InvSt → List Bool := pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc)

private lemma invStEnc_length (s : InvSt) :
    (invStEnc s).length =
      4 * (natEnc s.1.1).length + 4 * (natEnc s.1.2.1).length + 2 * (natEnc s.1.2.2).length +
      2 * (polyEnc s.2.1).length + (polyEnc s.2.2).length + 12 := by
  simp only [invStEnc, pairBitEnc_length]; omega

private def invStepFn (s : InvSt) : InvSt ⊕ List ℕ :=
  if s.1.2.1 = 0 then Sum.inr s.2.2
  else if s.1.1 = 0 then Sum.inr s.2.2
  else
    let mNext := s.1.2.2 + s.1.2.2
    Sum.inl ((s.1.1, (s.1.2.1 - 1, mNext)), (s.2.1, newtonInvStep s.1.1 mNext s.2.1 s.2.2))

private noncomputable def tmInvStQ : TM2Spec invStEnc natEnc (fun s => s.1.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc nat2Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvStRem : TM2Spec invStEnc natEnc (fun s => s.1.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
    (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvStM : TM2Spec invStEnc natEnc (fun s => s.1.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc))
    (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvStF : TM2Spec invStEnc polyEnc (fun s => s.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvStG : TM2Spec invStEnc polyEnc (fun s => s.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvStProjs_cost (s : InvSt) :
    let L := (invStEnc s).length + 1
    (tmInvStQ.timeOf s ≤ 400 * L ∧ tmInvStQ.spaceOf s ≤ 40 * L) ∧
    (tmInvStRem.timeOf s ≤ 400 * L ∧ tmInvStRem.spaceOf s ≤ 40 * L) ∧
    (tmInvStM.timeOf s ≤ 400 * L ∧ tmInvStM.spaceOf s ≤ 40 * L) ∧
    (tmInvStF.timeOf s ≤ 400 * L ∧ tmInvStF.spaceOf s ≤ 40 * L) ∧
    (tmInvStG.timeOf s ≤ 400 * L ∧ tmInvStG.spaceOf s ≤ 40 * L) := by
  set L := (invStEnc s).length + 1
  have hL9 : 9 ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hInL : (pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc) s).length + 1 = L := rfl
  have h1 : (nat3Enc s.1).length ≤ L := by rw [nat3Enc_length]; dsimp only [L]; rw [invStEnc_length]; omega
  have h1p : (pairBitEnc natEnc nat2Enc s.1).length ≤ L := h1
  have h12 : (nat2Enc s.1.2).length ≤ L := by rw [nat2Enc_length]; dsimp only [L]; rw [invStEnc_length]; omega
  have h12p : (pairBitEnc natEnc natEnc s.1.2).length ≤ L := h12
  have h2 : (pairBitEnc polyEnc polyEnc s.2).length ≤ L := by rw [pairBitEnc_length]; dsimp only [L]; rw [invStEnc_length]; omega
  have hq : (natEnc s.1.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hr : (natEnc s.1.2.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hm : (natEnc s.1.2.2).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hf : (polyEnc s.2.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hg : (polyEnc s.2.2).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hFT : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 16 * L := by simp only [tm2Spec_fst_timeOf]; omega
  have hFS : (TM2Spec.fst nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 10 * L := by simp only [tm2Spec_fst_spaceOf]; omega
  have hST : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 16 * L := by simp only [tm2Spec_snd_timeOf]; omega
  have hSS : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf]; omega
  have hS3T : (TM2Spec.snd natEnc nat2Enc).timeOf s.1 ≤ 16 * L := by simp only [tm2Spec_snd_timeOf]; omega
  have hS3S : (TM2Spec.snd natEnc nat2Enc).spaceOf s.1 ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf]; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmInvStQ, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.fst natEnc nat2Enc) s hFT (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvStQ, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.fst natEnc nat2Enc) s hFS (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 3 * L) (s := 40 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvStRem, TM2Spec.weaken]
    have hsub := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) s.1 hS3T (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 4 * L) (by omega)
    exact le_trans (comp_t _ _ s hFT hsub (l := 4 * L) (by omega)) (by omega)
  · dsimp only [tmInvStRem, TM2Spec.weaken]
    have hsub := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) s.1 hS3S (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 4 * L) (s := 20 * L) (by omega) (by omega) (by omega)
    exact comp_s_flat _ _ s hFS hsub (l := 4 * L) (s := 40 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvStM, TM2Spec.weaken]
    have hsub := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) s.1 hS3T (t₂ := 16 * L) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 4 * L) (by omega)
    exact le_trans (comp_t _ _ s hFT hsub (l := 4 * L) (by omega)) (by omega)
  · dsimp only [tmInvStM, TM2Spec.weaken]
    have hsub := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) s.1 hS3S (s₂ := 10 * L) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 4 * L) (s := 20 * L) (by omega) (by omega) (by omega)
    exact comp_s_flat _ _ s hFS hsub (l := 4 * L) (s := 40 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvStF, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.fst polyEnc polyEnc) s hST (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvStF, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.fst polyEnc polyEnc) s hSS (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 3 * L) (s := 40 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmInvStG, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.snd polyEnc polyEnc) s hST (t₂ := 16 * L) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmInvStG, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.snd polyEnc polyEnc) s hSS (s₂ := 10 * L) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 3 * L) (s := 40 * L) (by omega) (by omega) (by omega)

attribute [irreducible] tmInvStQ tmInvStRem tmInvStM tmInvStF tmInvStG

private noncomputable def tmInvMNext : TM2Spec invStEnc natEnc (fun s => s.1.2.2 + s.1.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmInvStM tmInvStM) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvRemDec : TM2Spec invStEnc natEnc (fun s => s.1.2.1 - 1) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmInvStRem (TM2Spec.const invStEnc natEnc 1)) tmNatSub
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvMetaHelpers_cost (s : InvSt) :
    let L := (invStEnc s).length + 1
    (tmInvMNext.timeOf s ≤ 4000 * L ∧ tmInvMNext.spaceOf s ≤ 200 * L) ∧
    (tmInvRemDec.timeOf s ≤ 4000 * L ∧ tmInvRemDec.spaceOf s ≤ 200 * L) := by
  set L := (invStEnc s).length + 1
  have hL9 : 9 ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hInL : (invStEnc s).length + 1 = L := rfl
  have hProjs := tmInvStProjs_cost s
  have hr : (natEnc s.1.2.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hm : (natEnc s.1.2.2).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hm2 : (natEnc (s.1.2.2 + s.1.2.2)).length ≤ L + 1 := le_trans (natEnc_length_add_le _ _) (by omega)
  have hr1 : (natEnc (s.1.2.1 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) hr
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  constructor
  · dsimp only [tmInvMNext, TM2Spec.weaken]
    constructor
    · have hp := pair_t tmInvStM tmInvStM s hProjs.2.2.1.1 hProjs.2.2.1.1 (l := 4 * L) (by omega)
      have ha := comp_t _ tmNatAdd s hp (tmNatAdd_timeOf_le (s.1.2.2, s.1.2.2)) (l := 7 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      dsimp only [Prod.fst, Prod.snd] at ha; omega
    · have hp := pair_s_flat tmInvStM tmInvStM s hProjs.2.2.1.2 hProjs.2.2.1.2 (l := 4 * L) (s := 80 * L)
        (by omega) (by omega) (by omega)
      exact comp_s_flat _ tmNatAdd s hp (tmNatAdd_spaceOf_le (s.1.2.2, s.1.2.2)) (l := 7 * L) (s := 200 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
        (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
  · dsimp only [tmInvRemDec, TM2Spec.weaken]
    have hCT : (TM2Spec.const invStEnc natEnc 1).timeOf s ≤ 10 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hCS : (TM2Spec.const invStEnc natEnc 1).spaceOf s ≤ 10 * L := by simp only [tm2Spec_const_spaceOf, h1L]; omega
    constructor
    · have hp := pair_t tmInvStRem (TM2Spec.const invStEnc natEnc 1) s hProjs.2.1.1 hCT (l := 4 * L) (by rw [h1L]; omega)
      have ha := comp_t _ tmNatSub s hp (tmNatSub_timeOf_le (s.1.2.1, 1)) (l := 7 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
      dsimp only [Prod.fst, Prod.snd] at ha; rw [h1L] at ha; omega
    · have hp := pair_s_flat tmInvStRem (TM2Spec.const invStEnc natEnc 1) s hProjs.2.1.2 hCS (l := 4 * L) (s := 80 * L)
        (by rw [h1L]; omega) (by omega) (by omega)
      exact comp_s_flat _ tmNatSub s hp (tmNatSub_spaceOf_le (s.1.2.1, 1)) (l := 7 * L) (s := 200 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
        (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)

attribute [irreducible] tmInvMNext tmInvRemDec

private noncomputable def tmInvToArg : TM2Spec invStEnc invArgEnc (fun s => ((s.1.1, s.1.2.2 + s.1.2.2), s.2)) :=
  let mRaw := TM2Spec.pair (TM2Spec.pair tmInvStQ tmInvMNext) (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvNextMeta : TM2Spec invStEnc nat3Enc (fun s => (s.1.1, (s.1.2.1 - 1, s.1.2.2 + s.1.2.2))) :=
  let mRaw := TM2Spec.pair tmInvStQ (TM2Spec.pair tmInvRemDec tmInvMNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvToArg_NextMeta_cost (s : InvSt) :
    let L := (invStEnc s).length + 1
    (tmInvToArg.timeOf s ≤ 40000 * L ∧ tmInvToArg.spaceOf s ≤ 600 * L) ∧
    (tmInvNextMeta.timeOf s ≤ 40000 * L ∧ tmInvNextMeta.spaceOf s ≤ 600 * L) := by
  set L := (invStEnc s).length + 1
  have hL9 : 9 ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hInL : (pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc) s).length + 1 = L := rfl
  have hProjs := tmInvStProjs_cost s
  have hMeta := tmInvMetaHelpers_cost s
  have hq : (natEnc s.1.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hr1 : (natEnc (s.1.2.1 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; rw [invStEnc_length]; omega)
  have hm2 : (natEnc (s.1.2.2 + s.1.2.2)).length ≤ L + 1 :=
    le_trans (natEnc_length_add_le _ _) (by dsimp only [L]; rw [invStEnc_length]; omega)
  have h1 : (nat3Enc s.1).length ≤ L := by rw [nat3Enc_length]; dsimp only [L]; rw [invStEnc_length]; omega
  have h2 : (pairBitEnc polyEnc polyEnc s.2).length ≤ L := by rw [pairBitEnc_length]; dsimp only [L]; rw [invStEnc_length]; omega
  have hST : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 16 * L := by simp only [tm2Spec_snd_timeOf]; omega
  have hSS : (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf]; omega
  constructor
  · dsimp only [tmInvToArg, TM2Spec.weaken]
    constructor
    · have h1 := pair_t tmInvStQ tmInvMNext s hProjs.1.1 hMeta.1.1 (l := 5 * L) (by dsimp only [invStEnc] at *; omega)
      have h2' := pair_t _ (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) s h1 hST (l := 8 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      omega
    · have h1 := pair_s_flat tmInvStQ tmInvMNext s hProjs.1.2 hMeta.1.2 (l := 5 * L) (s := 300 * L) (by dsimp only [invStEnc] at *; omega) (by omega) (by omega)
      exact pair_s_flat _ (TM2Spec.snd nat3Enc (pairBitEnc polyEnc polyEnc)) s h1 hSS (l := 8 * L) (s := 600 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
  · dsimp only [tmInvNextMeta, TM2Spec.weaken]
    constructor
    · have h1 := pair_t tmInvRemDec tmInvMNext s hMeta.2.1 hMeta.1.1 (l := 5 * L) (by dsimp only [invStEnc] at *; omega)
      have h2' := pair_t tmInvStQ _ s hProjs.1.1 h1 (l := 8 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega)
      omega
    · have h1 := pair_s_flat tmInvRemDec tmInvMNext s hMeta.2.2 hMeta.1.2 (l := 5 * L) (s := 300 * L) (by dsimp only [invStEnc] at *; omega) (by omega) (by omega)
      exact pair_s_flat tmInvStQ _ s hProjs.1.2 h1 (l := 8 * L) (s := 600 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)

attribute [irreducible] tmInvToArg tmInvNextMeta

private noncomputable def tmInvCont (M : MulSpec) :
    TM2Spec invStEnc (sumBitEnc invStEnc polyEnc)
      (fun s => Sum.inl ((s.1.1, (s.1.2.1 - 1, s.1.2.2 + s.1.2.2)),
        (s.2.1, newtonInvStep s.1.1 (s.1.2.2 + s.1.2.2) s.2.1 s.2.2))) :=
  let mGNext := TM2Spec.comp tmInvToArg (tmInvGNext M)
  let mSt := TM2Spec.pair tmInvNextMeta (TM2Spec.pair tmInvStF mGNext)
  let mRaw := TM2Spec.comp mSt (tmInl invStEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvCont_cost (M : MulSpec) (s : InvSt) (hq : 1 ≤ s.1.1) :
    let q := s.1.1; let mNext := s.1.2.2 + s.1.2.2; let f := s.2.1; let g := s.2.2
    let B := kroneckerStride q mNext
    let N := max mNext g.length + 1
    let S := (polyEnc f).length + (polyEnc g).length + B + (natEnc s.1.2.1).length
    (tmInvCont M).timeOf s ≤ 2 * 10 ^ 6 * mulTimeBound M (2 * N * B) + 2 * 10 ^ 16 * (N * B ^ 2 + S) ∧
    (tmInvCont M).spaceOf s ≤ 80 * mulSpace M (2 * N * B) + 25 * 10 ^ 6 * (N * B + S) := by
  dsimp only
  set q := s.1.1; set rem := s.1.2.1; set mCur := s.1.2.2; set mNext := mCur + mCur
  set f := s.2.1; set g := s.2.2
  set B := kroneckerStride q mNext
  set N := max mNext g.length + 1
  set S0 := (polyEnc f).length + (polyEnc g).length + B
  set S := S0 + (natEnc rem).length
  set gNext := newtonInvStep q mNext f g
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hS4 : 4 ≤ S := by dsimp only [S, S0]; omega
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hmCurL : (natEnc mCur).length ≤ (natEnc mNext).length := natEnc_length_mono (by dsimp only [mNext]; omega)
  have hInL : (invStEnc s).length ≤ 6 * S := by
    rw [invStEnc_length]; dsimp only [q, rem, mCur, mNext, f, g, B, kroneckerStride, S, S0] at hmCurL ⊢; omega
  have hArgL : (invArgEnc ((q, mNext), s.2)).length ≤ 6 * S := by
    rw [invArgEnc_length]; dsimp only [q, mNext, f, g, B, kroneckerStride, S, S0]; omega
  have hGNL : (polyEnc gNext).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := gNext) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonInvStep_mem_lt hq hc)))
    rw [newtonInvStep_length] at h1
    have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
    have h2 : mNext * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      calc mNext * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 h2
  have hNextMetaL : (nat3Enc (q, (rem - 1, mNext))).length ≤ 5 * S := by
    rw [nat3Enc_length]; dsimp only [Prod.fst, Prod.snd]; have hsub := natEnc_length_sub_le rem 1
    dsimp only [q, rem, mNext, B, kroneckerStride, S, S0] at hsub ⊢; omega
  have hNextStL : (invStEnc ((q, (rem - 1, mNext)), (f, gNext))).length ≤ 10 * S + 4 * (N * B) := by
    rw [invStEnc_length]; dsimp only [Prod.fst, Prod.snd]; have hsub := natEnc_length_sub_le rem 1
    dsimp only [q, rem, mNext, f, B, kroneckerStride, S, S0] at hsub hGNL ⊢; omega
  have hProjs := tmInvStProjs_cost s
  have hTo := tmInvToArg_NextMeta_cost s
  have hToT : tmInvToArg.timeOf s ≤ 280000 * S := le_trans hTo.1.1 (by omega)
  have hToS : tmInvToArg.spaceOf s ≤ 4200 * S := le_trans hTo.1.2 (by omega)
  have hNMT : tmInvNextMeta.timeOf s ≤ 280000 * S := le_trans hTo.2.1 (by omega)
  have hNMS : tmInvNextMeta.spaceOf s ≤ 4200 * S := le_trans hTo.2.2 (by omega)
  have hFT : tmInvStF.timeOf s ≤ 2800 * S := le_trans hProjs.2.2.2.1.1 (by omega)
  have hFS : tmInvStF.spaceOf s ≤ 280 * S := le_trans hProjs.2.2.2.1.2 (by omega)
  have hGNC := tmInvGNext_cost M ((q, mNext), s.2) hq
  have hGNT : (tmInvGNext M).timeOf ((q, mNext), s.2) ≤
      10 ^ 5 * mulTimeBound M (2 * N * B) + 10 ^ 15 * (N * B ^ 2 + S) := by
    change (tmInvGNext M).timeOf ((q, mNext), s.2) ≤
      10 ^ 5 * mulTimeBound M (2 * N * B) + 10 ^ 15 * (N * B ^ 2 + S0) ∧ _ at hGNC
    have hS0S : S0 ≤ S := by dsimp only [S]; omega
    linarith only [hGNC.1, hS0S]
  have hGNS : (tmInvGNext M).spaceOf ((q, mNext), s.2) ≤
      60 * mulSpace M (2 * N * B) + 20 * 10 ^ 6 * (N * B + S) := by
    change _ ∧ (tmInvGNext M).spaceOf ((q, mNext), s.2) ≤
      60 * mulSpace M (2 * N * B) + 20 * 10 ^ 6 * (N * B + S0) at hGNC
    have hS0S : S0 ≤ S := by dsimp only [S]; omega
    linarith only [hGNC.2, hS0S]
  dsimp only [tmInvCont, TM2Spec.weaken]
  constructor
  · have hC1 := comp_t tmInvToArg (tmInvGNext M) s hToT hGNT (l := 13 * S + 5 * (N * B))
      (by dsimp only [q, mCur, mNext, f, g, gNext] at hInL hArgL hGNL ⊢; omega)
    have hP1 := pair_t tmInvStF _ s hFT hC1 (l := 8 * S + 5 * (N * B))
      (by dsimp only [q, mCur, mNext, f, g, gNext, S, S0] at hInL hGNL ⊢; omega)
    have hP2 := pair_t tmInvNextMeta _ s hNMT hP1 (l := 16 * S + 6 * (N * B))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, rem, mCur, mNext, f, g, gNext, S, S0] at hInL hNextMetaL hGNL ⊢; omega)
    have hInlT := tmInl_timeOf_le invStEnc polyEnc ((q, (rem - 1, mNext)), (f, gNext))
    have hAll := comp_t _ (tmInl invStEnc polyEnc) s hP2 hInlT (l := 30 * S + 10 * (N * B))
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [q, rem, mCur, mNext, f, g, gNext] at hInL hNextStL ⊢; omega)
    linarith only [hAll, hNextStL, hM0, hNB_NB2, hB_NB, hS4]
  · have hC1 := comp_s_flat tmInvToArg (tmInvGNext M) s hToS hGNS (l := 13 * S + 5 * (N * B))
      (s := 65 * mulSpace M (2 * N * B) + 21 * 10 ^ 6 * (N * B + S))
      (by dsimp only [q, mCur, mNext, f, g, gNext] at hInL hArgL hGNL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hP1 := pair_s_flat tmInvStF _ s hFS hC1 (l := 8 * S + 5 * (N * B))
      (s := 70 * mulSpace M (2 * N * B) + 22 * 10 ^ 6 * (N * B + S))
      (by dsimp only [q, mCur, mNext, f, g, gNext, S, S0] at hInL hGNL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hP2 := pair_s_flat tmInvNextMeta _ s hNMS hP1 (l := 16 * S + 6 * (N * B))
      (s := 75 * mulSpace M (2 * N * B) + 23 * 10 ^ 6 * (N * B + S))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, rem, mCur, mNext, f, g, gNext, S, S0] at hInL hNextMetaL hGNL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInlS := tmInl_spaceOf_le invStEnc polyEnc ((q, (rem - 1, mNext)), (f, gNext))
    exact comp_s_flat _ (tmInl invStEnc polyEnc) s hP2 hInlS (l := 30 * S + 10 * (N * B))
      (s := 80 * mulSpace M (2 * N * B) + 25 * 10 ^ 6 * (N * B + S))
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [q, rem, mCur, mNext, f, g, gNext] at hInL hNextStL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hNextStL, hMS0, hB_NB, hS4])

attribute [irreducible] tmInvCont

private noncomputable def tmInvRetG : TM2Spec invStEnc (sumBitEnc invStEnc polyEnc) (fun s => Sum.inr s.2.2) :=
  let mRaw := TM2Spec.comp tmInvStG (tmInr invStEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvIsRemZero : TM2Spec invStEnc boolBitEnc (fun s => decide (s.1.2.1 = 0)) :=
  let mRaw := TM2Spec.comp tmInvStRem tmNatIsZeroLocal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmInvIsQZero : TM2Spec invStEnc boolBitEnc (fun s => decide (s.1.1 = 0)) :=
  let mRaw := TM2Spec.comp tmInvStQ tmNatIsZeroLocal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvGuards_cost (s : InvSt) :
    let L := (invStEnc s).length + 1
    (tmInvRetG.timeOf s ≤ 1200 * L ∧ tmInvRetG.spaceOf s ≤ 80 * L) ∧
    (tmInvIsRemZero.timeOf s ≤ 3000 * L ∧ tmInvIsRemZero.spaceOf s ≤ 200 * L) ∧
    (tmInvIsQZero.timeOf s ≤ 3000 * L ∧ tmInvIsQZero.spaceOf s ≤ 200 * L) := by
  set L := (invStEnc s).length + 1
  have hL9 : 9 ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hInL : (invStEnc s).length + 1 = L := rfl
  have hProjs := tmInvStProjs_cost s
  have hq : (natEnc s.1.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hr : (natEnc s.1.2.1).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hg : (polyEnc s.2.2).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmInvRetG, TM2Spec.weaken]
    have h := comp_t tmInvStG (tmInr invStEnc polyEnc) s hProjs.2.2.2.2.1 (tmInr_timeOf_le invStEnc polyEnc s.2.2)
      (l := 4 * L) (by simp only [sumBitEnc, List.length_cons]; omega)
    omega
  · dsimp only [tmInvRetG, TM2Spec.weaken]
    exact comp_s_flat tmInvStG (tmInr invStEnc polyEnc) s hProjs.2.2.2.2.2 (tmInr_spaceOf_le invStEnc polyEnc s.2.2)
      (l := 4 * L) (s := 80 * L) (by simp only [sumBitEnc, List.length_cons]; omega)
      (by omega) (by omega)
  · dsimp only [tmInvIsRemZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.2.1
    have h := comp_t tmInvStRem tmNatIsZeroLocal s hProjs.2.1.1 hz.1 (l := 3 * L)
      (by simp only [boolBitEnc, List.length_singleton]; omega)
    omega
  · dsimp only [tmInvIsRemZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.2.1
    exact comp_s_flat tmInvStRem tmNatIsZeroLocal s hProjs.2.1.2 hz.2 (l := 3 * L) (s := 200 * L)
      (by simp only [boolBitEnc, List.length_singleton]; omega) (by omega) (by omega)
  · dsimp only [tmInvIsQZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.1
    have h := comp_t tmInvStQ tmNatIsZeroLocal s hProjs.1.1 hz.1 (l := 3 * L)
      (by simp only [boolBitEnc, List.length_singleton]; omega)
    omega
  · dsimp only [tmInvIsQZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.1
    exact comp_s_flat tmInvStQ tmNatIsZeroLocal s hProjs.1.2 hz.2 (l := 3 * L) (s := 200 * L)
      (by simp only [boolBitEnc, List.length_singleton]; omega) (by omega) (by omega)

attribute [irreducible] tmInvRetG tmInvIsRemZero tmInvIsQZero

private noncomputable def tmInvStep (M : MulSpec) :
    TM2Spec invStEnc (sumBitEnc invStEnc polyEnc) invStepFn :=
  let mInner := TM2Spec.cond tmInvIsQZero tmInvRetG (tmInvCont M)
  let mRaw := TM2Spec.cond tmInvIsRemZero tmInvRetG mInner
  mRaw.weaken (fun s => by
    simp [invStepFn])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmInvStep_cost (M : MulSpec) (s : InvSt) :
    let q := s.1.1; let mNext := s.1.2.2 + s.1.2.2; let f := s.2.1; let g := s.2.2
    let B := kroneckerStride q mNext
    let N := max mNext g.length + 1
    let S := (polyEnc f).length + (polyEnc g).length + B + (natEnc s.1.2.1).length
    (tmInvStep M).timeOf s ≤ 10 ^ 7 * mulTimeBound M (2 * N * B) + 10 ^ 17 * (N * B ^ 2 + S) ∧
    (tmInvStep M).spaceOf s ≤ 100 * mulSpace M (2 * N * B) + 4 * 10 ^ 7 * (N * B + S) := by
  dsimp only
  set q := s.1.1; set rem := s.1.2.1; set mCur := s.1.2.2; set mNext := mCur + mCur
  set f := s.2.1; set g := s.2.2
  set B := kroneckerStride q mNext
  set N := max mNext g.length + 1
  set S0 := (polyEnc f).length + (polyEnc g).length + B
  set S := S0 + (natEnc rem).length
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hS4 : 4 ≤ S := by dsimp only [S, S0]; omega
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hmCurL : (natEnc mCur).length ≤ (natEnc mNext).length := natEnc_length_mono (by dsimp only [mNext]; omega)
  have hInL : (invStEnc s).length ≤ 6 * S := by
    rw [invStEnc_length]; dsimp only [q, rem, mCur, mNext, f, g, B, kroneckerStride, S, S0] at hmCurL ⊢; omega
  have hGuards := tmInvGuards_cost s
  have hRetT : tmInvRetG.timeOf s ≤ 8400 * S := le_trans hGuards.1.1 (by omega)
  have hRetS : tmInvRetG.spaceOf s ≤ 560 * S := le_trans hGuards.1.2 (by omega)
  have hRemT : tmInvIsRemZero.timeOf s ≤ 21000 * S := le_trans hGuards.2.1.1 (by omega)
  have hRemS : tmInvIsRemZero.spaceOf s ≤ 1400 * S := le_trans hGuards.2.1.2 (by omega)
  have hQT : tmInvIsQZero.timeOf s ≤ 21000 * S := le_trans hGuards.2.2.1 (by omega)
  have hQS : tmInvIsQZero.spaceOf s ≤ 1400 * S := le_trans hGuards.2.2.2 (by omega)
  have hInnerOutL : (sumBitEnc invStEnc polyEnc
      (if decide (q = 0) = true then Sum.inr g
       else Sum.inl ((q, (rem - 1, mNext)), (f, newtonInvStep q mNext f g)))).length ≤ 11 * S + 4 * (N * B) := by
    by_cases hq0 : q = 0
    · simp only [hq0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]
      dsimp only [S, S0]; omega
    · have hq1 : 1 ≤ q := by omega
      simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      rw [invStEnc_length]
      have hGNL : (polyEnc (newtonInvStep q mNext f g)).length ≤ 4 * (N * B) := by
        have h1 := listBitEnc_length_le_mul natEnc (xs := newtonInvStep q mNext f g) (W := (natEnc q).length)
          (fun c hc => natEnc_length_mono (le_of_lt (newtonInvStep_mem_lt hq1 hc)))
        rw [newtonInvStep_length] at h1
        have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
        have h2 : mNext * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
          calc mNext * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
            _ = 4 * (N * B) := by ring
        exact le_trans h1 h2
      have hsub := natEnc_length_sub_le rem 1
      dsimp only [q, rem, mNext, f, B, kroneckerStride, S, S0] at hsub hGNL ⊢; omega
  have hOuterOutL : (sumBitEnc invStEnc polyEnc
      (if decide (rem = 0) = true then Sum.inr g
       else if decide (q = 0) = true then Sum.inr g
       else Sum.inl ((q, (rem - 1, mNext)), (f, newtonInvStep q mNext f g)))).length ≤ 11 * S + 4 * (N * B) := by
    by_cases hr0 : rem = 0
    · simp only [hr0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [S, S0]; omega
    · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hInnerOutL
  dsimp only [tmInvStep, TM2Spec.weaken]
  constructor
  · have hInBrT : (if decide (q = 0) = true then tmInvRetG.timeOf s else (tmInvCont M).timeOf s) ≤
        2 * 10 ^ 6 * mulTimeBound M (2 * N * B) + 2 * 10 ^ 16 * (N * B ^ 2 + S) := by
      by_cases hq0 : q = 0
      · simp only [hq0, decide_true, ↓reduceIte]; linarith only [hRetT, hM0, hNB_NB2, hB_NB, hS4]
      · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hc := tmInvCont_cost M s (by omega)
        exact hc.1
    have hInnerT := cond_t tmInvIsQZero tmInvRetG (tmInvCont M) s hQT hInBrT (l := 18 * S + 4 * (N * B))
      (by dsimp only [q, rem, mCur, mNext, f, g] at hInL hInnerOutL ⊢; omega)
    have hOutBrT : (if decide (rem = 0) = true then tmInvRetG.timeOf s
        else (TM2Spec.cond tmInvIsQZero tmInvRetG (tmInvCont M)).timeOf s) ≤
        45 * 10 ^ 5 * mulTimeBound M (2 * N * B) + 45 * 10 ^ 15 * (N * B ^ 2 + S) := by
      by_cases hr0 : rem = 0
      · simp only [hr0, decide_true, ↓reduceIte]; linarith only [hRetT, hM0, hNB_NB2, hB_NB, hS4]
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
        linarith only [hInnerT, hM0, hNB_NB2, hB_NB, hS4]
    have hAll := cond_t tmInvIsRemZero tmInvRetG _ s hRemT hOutBrT (l := 18 * S + 4 * (N * B))
      (by dsimp only [q, rem, mCur, mNext, f, g] at hInL hOuterOutL ⊢; omega)
    linarith only [hAll, hM0, hNB_NB2, hB_NB, hS4]
  · have hInBrS : (if decide (q = 0) = true then tmInvRetG.spaceOf s else (tmInvCont M).spaceOf s) ≤
        80 * mulSpace M (2 * N * B) + 25 * 10 ^ 6 * (N * B + S) := by
      by_cases hq0 : q = 0
      · simp only [hq0, decide_true, ↓reduceIte]; linarith only [hRetS, hMS0, hB_NB, hS4]
      · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (tmInvCont_cost M s (by omega)).2
    have hInnerS := cond_s_flat tmInvIsQZero tmInvRetG (tmInvCont M) s hQS hInBrS
      (l := 18 * S + 4 * (N * B)) (s := 90 * mulSpace M (2 * N * B) + 32 * 10 ^ 6 * (N * B + S))
      (by dsimp only [q, rem, mCur, mNext, f, g] at hInL hInnerOutL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hOutBrS : (if decide (rem = 0) = true then tmInvRetG.spaceOf s
        else (TM2Spec.cond tmInvIsQZero tmInvRetG (tmInvCont M)).spaceOf s) ≤
        90 * mulSpace M (2 * N * B) + 32 * 10 ^ 6 * (N * B + S) := by
      by_cases hr0 : rem = 0
      · simp only [hr0, decide_true, ↓reduceIte]; linarith only [hRetS, hMS0, hB_NB, hS4]
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hInnerS
    exact cond_s_flat tmInvIsRemZero tmInvRetG _ s hRemS hOutBrS
      (l := 18 * S + 4 * (N * B)) (s := 100 * mulSpace M (2 * N * B) + 4 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, rem, mCur, mNext, f, g] at hInL hOuterOutL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

private lemma tmInvStep_cost_zero (M : MulSpec) (s : InvSt) (hr0 : s.1.2.1 = 0) :
    let L := (invStEnc s).length + 1
    (tmInvStep M).timeOf s ≤ 30000 * L ∧
    (tmInvStep M).spaceOf s ≤ 2000 * L := by
  dsimp only
  set L := (invStEnc s).length + 1
  have hL9 : 9 ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  have hGuards := tmInvGuards_cost s
  have hRetT : tmInvRetG.timeOf s ≤ 1200 * L := hGuards.1.1
  have hRetS : tmInvRetG.spaceOf s ≤ 80 * L := hGuards.1.2
  have hRemT : tmInvIsRemZero.timeOf s ≤ 3000 * L := hGuards.2.1.1
  have hRemS : tmInvIsRemZero.spaceOf s ≤ 200 * L := hGuards.2.1.2
  have hg : (polyEnc s.2.2).length ≤ L := by dsimp only [L]; rw [invStEnc_length]; omega
  dsimp only [tmInvStep, TM2Spec.weaken]
  constructor
  · have hAll := cond_t tmInvIsRemZero tmInvRetG (TM2Spec.cond tmInvIsQZero tmInvRetG (tmInvCont M)) s hRemT (t1 := 1200 * L)
      (by simp only [hr0, decide_true, ↓reduceIte]; exact hRetT)
      (l := 3 * L) (by simp only [hr0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [L] at hg ⊢; omega)
    exact le_trans hAll (by omega)
  · exact le_trans (cond_s_flat tmInvIsRemZero tmInvRetG (TM2Spec.cond tmInvIsQZero tmInvRetG (tmInvCont M)) s hRemS (sb := 80 * L)
      (by simp only [hr0, decide_true, ↓reduceIte]; exact hRetS)
      (l := 3 * L) (s := 2000 * L)
      (by simp only [hr0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [L] at hg ⊢; omega)
      (by omega) (by omega)) le_rfl

attribute [irreducible] tmInvStep

private noncomputable def tmNewtonInvLoop (M : MulSpec) :
    TM2Spec invStEnc polyEnc (fun s => newtonInvAux s.1.1 s.2.1 s.1.2.1 s.1.2.2 s.2.2) :=
  tmLoopBounded (fun s => newtonInvAux s.1.1 s.2.1 s.1.2.1 s.1.2.2 s.2.2) (tmInvStep M)
    (fun s =>
      let M_end := s.1.2.2 * 2 ^ s.1.2.1
      let B := kroneckerStride s.1.1 M_end
      let N := max M_end s.2.2.length + 1
      let S := (polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc s.1.2.1).length
      (s.1.2.1 + 1) * (3 * 10 ^ 7 * mulTimeBound M (2 * N * B) + 12 * 10 ^ 17 * (N * B ^ 2 + S)))
    (fun s =>
      let M_end := s.1.2.2 * 2 ^ s.1.2.1
      let B := kroneckerStride s.1.1 M_end
      let N := max M_end s.2.2.length + 1
      let S := (polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc s.1.2.1).length
      100 * mulSpace M (2 * N * B) + 2 * 10 ^ 8 * (N * B + S))
    (fun s => by
      set M_end := s.1.2.2 * 2 ^ s.1.2.1
      set B := kroneckerStride s.1.1 M_end
      set N := max M_end s.2.2.length + 1
      set S := (polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc s.1.2.1).length
      set stepT := 3 * 10 ^ 7 * mulTimeBound M (2 * N * B) + 12 * 10 ^ 17 * (N * B ^ 2 + S)
      set stepS := 100 * mulSpace M (2 * N * B) + 2 * 10 ^ 8 * (N * B + S)
      have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
      have hN1 : 1 ≤ N := by dsimp only [N]; omega
      have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
      have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
      have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
      let Inv : InvSt → Prop := fun x =>
        x.1.1 = s.1.1 ∧ x.2.1 = s.2.1 ∧ x.1.2.1 ≤ s.1.2.1 ∧
        x.1.2.2 * 2 ^ x.1.2.1 = M_end ∧
        x.2.2.length ≤ max M_end s.2.2.length ∧
        (polyEnc x.2.2).length ≤ (polyEnc s.2.2).length + 4 * (N * B)
      refine loopTrace_of_measure Inv (fun x => x.1.2.1)
        (fun x => newtonInvAux x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2) stepT stepS
        (fun x ⟨hqx, hfx, hremx, hprodx, hglenx, hgencx⟩ => by
          have hmCur_le : x.1.2.2 ≤ M_end := by
            have h1 : 1 ≤ 2 ^ x.1.2.1 := Nat.one_le_pow _ 2 (by omega)
            have h2 : x.1.2.2 * 1 ≤ x.1.2.2 * 2 ^ x.1.2.1 := Nat.mul_le_mul_left _ h1
            omega
          have hxInL : (invStEnc x).length ≤ 6 * S + 4 * (N * B) := by
            rw [invStEnc_length, hqx, hfx]
            have h1 := natEnc_length_mono hremx
            have h2 := natEnc_length_mono hmCur_le
            dsimp only [B, kroneckerStride, S] at h1 h2 hgencx ⊢; omega
          by_cases hr0 : x.1.2.1 = 0
          · have hst0 := tmInvStep_cost_zero M x hr0
            have hstep_eq : invStepFn x = Sum.inr x.2.2 := by simp [invStepFn, hr0]
            have houtL : (polyEnc x.2.2).length ≤ S + 4 * (N * B) := by dsimp only [S]; omega
            refine ⟨?_, ?_, ?_⟩
            · rw [hstep_eq]; dsimp only [stepT]
              linarith only [hst0.1, hxInL, houtL, hM0, hNB_NB2, hB_NB, hS4]
            · rw [hstep_eq]; dsimp only [stepS]
              exact max_le (by linarith only [hst0.2, hxInL, hMS0, hB_NB, hS4])
                (max_le (by linarith only [hxInL, hMS0, hB_NB, hS4]) (by linarith only [houtL, hMS0, hB_NB, hS4]))
            · rw [hstep_eq]; dsimp only; rw [hr0]; rfl
          · have hr1 : 1 ≤ x.1.2.1 := by omega
            have hmNext_le : x.1.2.2 + x.1.2.2 ≤ M_end := by
              have h2pow : 2 ≤ 2 ^ x.1.2.1 := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr1; simpa using this
              have h1 : x.1.2.2 * 2 ≤ x.1.2.2 * 2 ^ x.1.2.1 := Nat.mul_le_mul_left _ h2pow
              omega
            have hBx : kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2) ≤ B := by
              rw [kroneckerStride, hqx]; dsimp only [B, kroneckerStride]
              have := natEnc_length_mono hmNext_le; omega
            have hNx : max (x.1.2.2 + x.1.2.2) x.2.2.length + 1 ≤ N := by dsimp only [N]; omega
            have hNBx : (max (x.1.2.2 + x.1.2.2) x.2.2.length + 1) * kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2) ≤ N * B :=
              Nat.mul_le_mul hNx hBx
            have hNB2x : (max (x.1.2.2 + x.1.2.2) x.2.2.length + 1) * kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2) ^ 2 ≤ N * B ^ 2 :=
              Nat.mul_le_mul hNx (Nat.pow_le_pow_left hBx 2)
            have hSx : (polyEnc x.2.1).length + (polyEnc x.2.2).length +
                kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2) + (natEnc x.1.2.1).length ≤ S + 4 * (N * B) := by
              rw [hfx]; have := natEnc_length_mono hremx; dsimp only [S] at hgencx ⊢; omega
            have hst := tmInvStep_cost M x; dsimp only at hst
            have hMt : mulTimeBound M (2 * (max (x.1.2.2 + x.1.2.2) x.2.2.length + 1) *
                kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2)) ≤ mulTimeBound M (2 * N * B) :=
              mulTimeBound_mono M (by
                have : 2 * ((max (x.1.2.2 + x.1.2.2) x.2.2.length + 1) * kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2)) ≤ 2 * (N * B) :=
                  Nat.mul_le_mul_left 2 hNBx
                linarith)
            have hMs : mulSpace M (2 * (max (x.1.2.2 + x.1.2.2) x.2.2.length + 1) *
                kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2)) ≤ mulSpace M (2 * N * B) :=
              mulSpace_mono M (by
                have : 2 * ((max (x.1.2.2 + x.1.2.2) x.2.2.length + 1) * kroneckerStride x.1.1 (x.1.2.2 + x.1.2.2)) ≤ 2 * (N * B) :=
                  Nat.mul_le_mul_left 2 hNBx
                linarith)
            have hstT : (tmInvStep M).timeOf x ≤ 10 ^ 7 * mulTimeBound M (2 * N * B) + 5 * 10 ^ 17 * (N * B ^ 2 + S) := by
              nlinarith only [hst.1, hMt, hNB2x, hSx, hNB_NB2]
            have hstS : (tmInvStep M).spaceOf x ≤ 100 * mulSpace M (2 * N * B) + 2 * 10 ^ 8 * (N * B + S) := by
              linarith only [hst.2, hMs, hNBx, hSx]
            by_cases hq0 : x.1.1 = 0
            · have hstep_eq : invStepFn x = Sum.inr x.2.2 := by simp [invStepFn, hr0, hq0]
              have houtL : (polyEnc x.2.2).length ≤ S + 4 * (N * B) := by dsimp only [S]; omega
              refine ⟨?_, ?_, ?_⟩
              · rw [hstep_eq]; dsimp only [stepT]
                linarith only [hstT, hxInL, houtL, hM0, hNB_NB2, hB_NB, hS4]
              · rw [hstep_eq]; dsimp only [stepS]
                exact max_le hstS (max_le (by linarith only [hxInL, hMS0, hB_NB, hS4])
                  (by linarith only [houtL, hMS0, hB_NB, hS4]))
              · rw [hstep_eq]; dsimp only
                rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', hr'⟩
                rw [hr', newtonInvAux, ite_eq_left hq0]
            · have hq1 : 1 ≤ x.1.1 := by omega
              set mNext := x.1.2.2 + x.1.2.2
              set gNext := newtonInvStep x.1.1 mNext x.2.1 x.2.2
              set x' : InvSt := ((x.1.1, (x.1.2.1 - 1, mNext)), (x.2.1, gNext))
              have hstep_eq : invStepFn x = Sum.inl x' := by simp [invStepFn, hr0, hq0, x', mNext, gNext]
              have hGN_len : gNext.length = mNext := newtonInvStep_length ..
              have hGN_enc : (polyEnc gNext).length ≤ 4 * (N * B) := by
                have h1 := listBitEnc_length_le_mul natEnc (xs := gNext) (W := (natEnc x.1.1).length)
                  (fun c hc => natEnc_length_mono (le_of_lt (newtonInvStep_mem_lt hq1 hc)))
                rw [hGN_len, hqx] at h1
                have hqB : 2 * (natEnc s.1.1).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
                have hmN : mNext ≤ N := by dsimp only [N]; omega
                have h2 : mNext * (2 * (natEnc s.1.1).length + 2) ≤ 4 * (N * B) := by
                  calc mNext * (2 * (natEnc s.1.1).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul hmN hqB
                    _ = 4 * (N * B) := by ring
                exact le_trans h1 h2
              have hx'L : (invStEnc x').length ≤ 6 * S + 4 * (N * B) := by
                rw [invStEnc_length]; dsimp only [x', Prod.fst, Prod.snd]; rw [hqx, hfx]
                have h1 := natEnc_length_mono (show x.1.2.1 - 1 ≤ s.1.2.1 by omega)
                have h2 := natEnc_length_mono hmNext_le
                dsimp only [B, kroneckerStride, S] at h1 h2 hGN_enc ⊢; omega
              refine ⟨?_, ?_, ?_⟩
              · rw [hstep_eq]; dsimp only [stepT]
                linarith only [hstT, hxInL, hx'L, hM0, hNB_NB2, hB_NB, hS4]
              · rw [hstep_eq]; dsimp only [stepS]
                exact max_le hstS (max_le (by linarith only [hxInL, hMS0, hB_NB, hS4])
                  (by linarith only [hx'L, hMS0, hB_NB, hS4]))
              · rw [hstep_eq]; dsimp only
                refine ⟨⟨hqx, hfx, by dsimp only [x']; omega, ?_, ?_, ?_⟩, ?_, by dsimp only [x']; omega⟩
                · dsimp only [x', mNext]
                  rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', hr'⟩
                  rw [hr', Nat.succ_sub_one]; rw [hr'] at hprodx
                  calc (x.1.2.2 + x.1.2.2) * 2 ^ r' = x.1.2.2 * 2 ^ (r' + 1) := by ring
                    _ = M_end := hprodx
                · dsimp only [x']; rw [hGN_len]; exact le_trans hmNext_le (le_max_left _ _)
                · dsimp only [x']; omega
                · dsimp only [x', mNext, gNext]
                  rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', hr'⟩
                  rw [hr', Nat.succ_sub_one, newtonInvAux, ite_eq_right hq0]
                  have h2m : x.1.2.2 + x.1.2.2 = 2 * x.1.2.2 := by omega
                  rw [h2m])
        s ⟨rfl, rfl, le_rfl, rfl, le_max_right _ _, by omega⟩)

private lemma tmNewtonInvLoop_cost (M : MulSpec) (s : InvSt) :
    let M_end := s.1.2.2 * 2 ^ s.1.2.1
    let B := kroneckerStride s.1.1 M_end
    let N := max M_end s.2.2.length + 1
    let S := (polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc s.1.2.1).length
    (tmNewtonInvLoop M).timeOf s =
      4 * (invStEnc s).length +
        (s.1.2.1 + 1) * (3 * 10 ^ 7 * mulTimeBound M (2 * N * B) + 12 * 10 ^ 17 * (N * B ^ 2 + S)) +
        4 * (polyEnc (newtonInvAux s.1.1 s.2.1 s.1.2.1 s.1.2.2 s.2.2)).length + 14 ∧
    (tmNewtonInvLoop M).spaceOf s =
      max (100 * mulSpace M (2 * N * B) + 2 * 10 ^ 8 * (N * B + S))
        (max (invStEnc s).length (polyEnc (newtonInvAux s.1.1 s.2.1 s.1.2.1 s.1.2.2 s.2.2)).length) +
        1 + (invStEnc s).length + (polyEnc (newtonInvAux s.1.1 s.2.1 s.1.2.1 s.1.2.2 s.2.2)).length :=
  ⟨rfl, rfl⟩

attribute [irreducible] tmNewtonInvLoop

private noncomputable def tmNewtonInvInit :
    TM2Spec (pairBitEnc nat2Enc polyEnc) invStEnc (fun p => ((p.1.1, (p.1.2, 1)), (p.2, [1 % p.1.1]))) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.fst natEnc natEnc)
  let mK := TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.snd natEnc natEnc)
  let mF := TM2Spec.snd nat2Enc polyEnc
  let m1 := TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1
  let m1Mod := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair m1 mQ) tmNatMod) (tmSingleton natEnc)
  let mRaw := TM2Spec.pair (TM2Spec.pair mQ (TM2Spec.pair mK m1)) (TM2Spec.pair mF m1Mod)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNewtonInvInit_cost (p : (ℕ × ℕ) × List ℕ) :
    let W := (natEnc p.1.1).length + 2
    let S := (polyEnc p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 2
    tmNewtonInvInit.timeOf p ≤ 10 ^ 10 * W ^ 2 + 30000 * S ∧
    tmNewtonInvInit.spaceOf p ≤ 60000 * W + 1000 * S := by
  dsimp only
  set q := p.1.1; set k := p.1.2; set f := p.2
  set W := (natEnc q).length + 2
  set S := (polyEnc f).length + (natEnc q).length + (natEnc k).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hS1 : 2 ≤ S := by dsimp only [S]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hN2L : (nat2Enc p.1).length ≤ 3 * S := by rw [nat2Enc_length]; dsimp only [q, k, S]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc p.1).length ≤ 3 * S := hN2L
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 7 * S := by rw [pairBitEnc_length]; dsimp only [f, S] at hN2L ⊢; omega
  have h1ModL : (natEnc (1 % q)).length ≤ 1 := le_trans (natEnc_length_mod_le 1 q) (by rw [h1L])
  have h1ListL : (polyEnc [1 % q]).length ≤ 4 := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hP1QL : (nat2Enc (1, q)).length ≤ 2 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega
  have hFstT : (TM2Spec.fst nat2Enc polyEnc).timeOf p ≤ 30 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc polyEnc).spaceOf p ≤ 20 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hFT : (TM2Spec.snd nat2Enc polyEnc).timeOf p ≤ 30 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hFS : (TM2Spec.snd nat2Enc polyEnc).spaceOf p ≤ 20 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, k, S]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, k, S]; omega
  have hK0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, k, S]; omega
  have hK0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, k, S]; omega
  have hC1T : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1).timeOf p ≤ 30 * S := by simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1).spaceOf p ≤ 30 * S := by simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hModT : tmNatMod.timeOf (1, q) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (1, q); dsimp only [Prod.fst, Prod.snd] at ht; rw [h1L] at ht
    have hsq : (1 + (natEnc q).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hModS : tmNatMod.spaceOf (1, q) ≤ 44000 * W := by
    have hs := tmNatMod_spaceOf_le (1, q); dsimp only [Prod.fst, Prod.snd] at hs; rw [h1L] at hs; dsimp only [W]; omega
  have hSingC := tmSingleton_cost natEnc (1 % q)
  have hWS : W ≤ S := by dsimp only [W, S]; omega
  dsimp only [tmNewtonInvInit, TM2Spec.weaken]
  constructor
  · have hQT := le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega)) (le_of_eq rfl)
    have hKT := le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hK0T (l := 12 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega)) (le_of_eq rfl)
    have hP1QT := pair_t _ _ p hC1T hQT (l := 10 * S) (by rw [h1L]; dsimp only [q, S] at hInL ⊢; omega)
    have hMT := comp_t _ tmNatMod p hP1QT hModT (l := 12 * S) (by dsimp only [q, Prod.fst, Prod.snd] at hInL hP1QL h1ModL ⊢; omega)
    have hSingT := comp_t _ (tmSingleton natEnc) p hMT hSingC.1 (l := 12 * S)
      (by dsimp only [q, polyEnc] at hInL h1ModL h1ListL ⊢; omega)
    have hK1T := pair_t _ _ p hKT hC1T (l := 10 * S) (by rw [h1L]; dsimp only [k, S] at hInL ⊢; omega)
    have hMetaT := pair_t _ _ p hQT hK1T (l := 12 * S) (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [q, k, S] at hInL ⊢; omega)
    have hPolysT := pair_t _ _ p hFT hSingT (l := 12 * S) (by dsimp only [q, f, S, polyEnc] at hInL h1ListL ⊢; omega)
    have hAll := pair_t _ _ p hMetaT hPolysT (l := 16 * S)
      (by rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc natEnc, pairBitEnc_length polyEnc polyEnc]
          dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [q, k, f, S, polyEnc] at hInL h1ListL ⊢; omega)
    exact le_trans hAll (by nlinarith only [h1ModL, hW1, hWleW2, hS1])
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * S) (s := 80 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega) (by omega) (by omega)
    have hKS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hK0S (l := 12 * S) (s := 80 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega) (by omega) (by omega)
    have hP1QS := pair_s_flat _ _ p hC1S hQS (l := 10 * S) (s := 200 * S) (by rw [h1L]; dsimp only [q, S] at hInL ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ tmNatMod p hP1QS hModS (l := 12 * S) (s := 50000 * W + 300 * S)
      (by dsimp only [q, Prod.fst, Prod.snd] at hInL hP1QL h1ModL ⊢; omega) (by omega) (by omega)
    have hSingS := comp_s_flat _ (tmSingleton natEnc) p hMS hSingC.2 (l := 12 * S) (s := 52000 * W + 400 * S)
      (by dsimp only [q, polyEnc] at hInL h1ModL h1ListL ⊢; omega) (by omega) (by omega)
    have hK1S := pair_s_flat _ _ p hKS hC1S (l := 10 * S) (s := 200 * S) (by rw [h1L]; dsimp only [k, S] at hInL ⊢; omega) (by omega) (by omega)
    have hMetaS := pair_s_flat _ _ p hQS hK1S (l := 12 * S) (s := 300 * S)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [q, k, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPolysS := pair_s_flat _ _ p hFS hSingS (l := 12 * S) (s := 55000 * W + 600 * S)
      (by dsimp only [q, f, S, polyEnc] at hInL h1ListL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hMetaS hPolysS (l := 16 * S) (s := 60000 * W + 1000 * S)
      (by rw [pairBitEnc_length natEnc nat2Enc, pairBitEnc_length natEnc natEnc, pairBitEnc_length polyEnc polyEnc]
          dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [q, k, f, S, polyEnc] at hInL h1ListL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmNewtonInvInit

/-- Quadratic Newton power-series inverse `((q, k), f) ↦ newtonInvList q f k` on `FinTM2`. -/
noncomputable def tmNewtonInvModQ (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun p => newtonInvList p.1.1 p.2 p.1.2) :=
  let mRaw := TM2Spec.comp tmNewtonInvInit (tmNewtonInvLoop M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNewtonInvModQ_cost (M : MulSpec) (p : (ℕ × ℕ) × List ℕ) (hq : 1 ≤ p.1.1) :
    let B := kroneckerStride p.1.1 (2 ^ p.1.2)
    let N := 2 ^ p.1.2 + 1
    let S := (polyEnc p.2).length + B
    (tmNewtonInvModQ M).timeOf p ≤
      6 * 10 ^ 18 * (p.1.2 + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) ∧
    (tmNewtonInvModQ M).spaceOf p ≤
      200 * mulSpace M (2 * N * B) + 5 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := p.1.1; set k := p.1.2; set f := p.2
  set B := kroneckerStride q (2 ^ k)
  set N := 2 ^ k + 1
  set S := (polyEnc f).length + B
  set s0 : InvSt := ((q, (k, 1)), (f, [1 % q]))
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hPow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B (by omega)
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hB2_NB2 : B ^ 2 ≤ N * B ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hS4 : 4 ≤ S := by dsimp only [S]; omega
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hk_le_pow : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  have hkL : (natEnc k).length ≤ (natEnc (2 ^ k)).length := natEnc_length_mono hk_le_pow
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h1ListL : (polyEnc [1 % q]).length ≤ 4 := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
    have := le_trans (natEnc_length_mod_le 1 q) (by rw [h1L]); omega
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 6 * S := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only [q, k, f, B, kroneckerStride, S] at hkL ⊢; omega
  have hS0L : (invStEnc s0).length ≤ 6 * S := by
    rw [invStEnc_length]; dsimp only [s0, Prod.fst, Prod.snd]; rw [h1L]
    dsimp only [q, k, f, B, kroneckerStride, S] at hkL h1ListL ⊢; omega
  have hOutL : (polyEnc (newtonInvList q f k)).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := newtonInvList q f k) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonInvList_mem_lt hq f k hc)))
    rw [newtonInvList_length hq f k] at h1
    have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
    have h2 : 2 ^ k * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      calc 2 ^ k * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 h2
  have hInitC := tmNewtonInvInit_cost p
  have hInitT : tmNewtonInvInit.timeOf p ≤ 10 ^ 10 * B ^ 2 + 60000 * S := by
    dsimp only at hInitC
    have hWle : (natEnc q).length + 2 ≤ B := by dsimp only [B, kroneckerStride]; omega
    have hsq : ((natEnc q).length + 2) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hWle 2
    have hSle : (polyEnc f).length + (natEnc q).length + (natEnc k).length + 2 ≤ 2 * S := by
      dsimp only [B, kroneckerStride, S] at hkL ⊢; omega
    nlinarith only [hInitC.1, hsq, hSle]
  have hInitS : tmNewtonInvInit.spaceOf p ≤ 70000 * S := by
    dsimp only at hInitC
    have hWle : (natEnc q).length + 2 ≤ B := by dsimp only [B, kroneckerStride]; omega
    have hSle : (polyEnc f).length + (natEnc q).length + (natEnc k).length + 2 ≤ 2 * S := by
      dsimp only [B, kroneckerStride, S] at hkL ⊢; omega
    dsimp only [q, k, f, B, kroneckerStride, S] at hInitC hWle hSle ⊢; omega
  have hM_end : 1 * 2 ^ k = 2 ^ k := one_mul _
  have hN_eq : max (2 ^ k) ([1 % q] : List ℕ).length + 1 = N := by simp only [List.length_singleton]; dsimp only [N]; omega
  have hS_s0 : (polyEnc f).length + (polyEnc [1 % q]).length + B + (natEnc k).length ≤ 2 * S := by
    dsimp only [q, k, f, B, kroneckerStride, S] at hkL h1ListL ⊢; omega
  have hLoopC := tmNewtonInvLoop_cost M s0
  have hLoopT : (tmNewtonInvLoop M).timeOf s0 ≤
      26 * 10 ^ 17 * (k + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by
    rw [hLoopC.1]
    dsimp only [s0, Prod.fst, Prod.snd]; rw [hM_end, hN_eq]
    have h1 : 3 * 10 ^ 7 * mulTimeBound M (2 * N * B) +
        12 * 10 ^ 17 * (N * B ^ 2 + ((polyEnc f).length + (polyEnc [1 % q]).length + B + (natEnc k).length)) ≤
        25 * 10 ^ 17 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by
      linarith only [hS_s0, hM0, hNB_NB2, hB_NB, hS4]
    have h2 := Nat.mul_le_mul_left (k + 1) h1
    have h3 : 4 * (invStEnc s0).length + 4 * (polyEnc (newtonInvList q f k)).length + 14 ≤
        10 ^ 17 * (k + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by
      have ha : 4 * (invStEnc s0).length + 4 * (polyEnc (newtonInvList q f k)).length + 14 ≤
          10 ^ 17 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by
        linarith only [hS0L, hOutL, hM0, hNB_NB2, hB_NB, hS4]
      have hb : 10 ^ 17 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) ≤
          (k + 1) * (10 ^ 17 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      linarith
    have hr1 : (k + 1) * (25 * 10 ^ 17 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S)) =
        25 * 10 ^ 17 * (k + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by ring
    change 4 * (invStEnc s0).length + _ + 4 * (polyEnc (newtonInvList q f k)).length + 14 ≤ _
    linarith
  have hLoopS : (tmNewtonInvLoop M).spaceOf s0 ≤ 120 * mulSpace M (2 * N * B) + 45 * 10 ^ 7 * (N * B + S) := by
    rw [hLoopC.2]
    dsimp only [s0, Prod.fst, Prod.snd]; rw [hM_end, hN_eq]
    change max (100 * mulSpace M (2 * N * B) +
        2 * 10 ^ 8 * (N * B + ((polyEnc f).length + (polyEnc [1 % q]).length + B + (natEnc k).length)))
        (max (invStEnc s0).length (polyEnc (newtonInvList q f k)).length) + 1 +
      (invStEnc s0).length + (polyEnc (newtonInvList q f k)).length ≤ _
    have hA : 100 * mulSpace M (2 * N * B) +
        2 * 10 ^ 8 * (N * B + ((polyEnc f).length + (polyEnc [1 % q]).length + B + (natEnc k).length)) ≤
        100 * mulSpace M (2 * N * B) + 4 * 10 ^ 8 * (N * B + S) := by
      linarith only [hS_s0, hMS0, hB_NB, hS4]
    have hMx : max (100 * mulSpace M (2 * N * B) +
        2 * 10 ^ 8 * (N * B + ((polyEnc f).length + (polyEnc [1 % q]).length + B + (natEnc k).length)))
        (max (invStEnc s0).length (polyEnc (newtonInvList q f k)).length) ≤
        100 * mulSpace M (2 * N * B) + 4 * 10 ^ 8 * (N * B + S) :=
      max_le hA (max_le (by linarith only [hS0L, hMS0, hB_NB, hS4]) (by linarith only [hOutL, hMS0, hB_NB, hS4]))
    linarith only [hMx, hS0L, hOutL, hMS0, hB_NB, hS4]
  dsimp only [tmNewtonInvModQ, TM2Spec.weaken]
  constructor
  · have hAll := comp_t tmNewtonInvInit (tmNewtonInvLoop M) p hInitT hLoopT (l := 12 * S + 5 * (N * B))
      (by dsimp only [q, k, f, s0, newtonInvList] at hInL hS0L hOutL ⊢; omega)
    have hK1 : 1 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) ≤
        (k + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := Nat.mul_le_mul_right _ (by omega)
    have hK1' : mulTimeBound M (2 * N * B) + N * B ^ 2 + S ≤
        (k + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by simpa using hK1
    linarith only [hAll, hK1', hB2_NB2, hNB_NB2, hB_NB, hM0, hS4]
  · exact comp_s_flat tmNewtonInvInit (tmNewtonInvLoop M) p hInitS hLoopS
      (l := 12 * S + 5 * (N * B)) (s := 200 * mulSpace M (2 * N * B) + 5 * 10 ^ 8 * (N * B + S))
      (by dsimp only [q, k, f, s0, newtonInvList] at hInL hS0L hOutL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmNewtonInvModQ

/-! ### FinTM2 Compilation of `newtonExpList` (`tmNewtonExpModQ`) -/

private abbrev ExpArg := (ℕ × (ℕ × ℕ)) × (List ℕ × List ℕ)
private abbrev expArgEnc : ExpArg → List Bool := pairBitEnc nat3Enc (pairBitEnc polyEnc polyEnc)

private lemma expArgEnc_length (a : ExpArg) :
    (expArgEnc a).length =
      4 * (natEnc a.1.1).length + 4 * (natEnc a.1.2.1).length + 2 * (natEnc a.1.2.2).length +
      2 * (polyEnc a.2.1).length + (polyEnc a.2.2).length + 12 := by
  simp only [expArgEnc, pairBitEnc_length]; omega

private noncomputable def tmExpArgQ : TM2Spec expArgEnc natEnc (fun a => a.1.1) := tmInvStQ
private noncomputable def tmExpArgJ1 : TM2Spec expArgEnc natEnc (fun a => a.1.2.1) := tmInvStRem
private noncomputable def tmExpArgM : TM2Spec expArgEnc natEnc (fun a => a.1.2.2) := tmInvStM
private noncomputable def tmExpArgH : TM2Spec expArgEnc polyEnc (fun a => a.2.1) := tmInvStF
private noncomputable def tmExpArgG : TM2Spec expArgEnc polyEnc (fun a => a.2.2) := tmInvStG

private noncomputable def tmExpArgQM : TM2Spec expArgEnc nat2Enc (fun a => (a.1.1, a.1.2.2)) :=
  let mRaw := TM2Spec.pair tmExpArgQ tmExpArgM
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpArg1Mod : TM2Spec expArgEnc polyEnc (fun a => [1 % a.1.1]) :=
  let mP := TM2Spec.pair (TM2Spec.const expArgEnc natEnc 1) tmExpArgQ
  let mRaw := TM2Spec.comp (TM2Spec.comp mP tmNatMod) (tmSingleton natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpArgHelpers_cost (a : ExpArg) :
    let W := (natEnc a.1.1).length + 2
    let L := (expArgEnc a).length + 1
    (tmExpArgQM.timeOf a ≤ 2000 * L ∧ tmExpArgQM.spaceOf a ≤ 200 * L) ∧
    (tmExpArg1Mod.timeOf a ≤ 5 * 10 ^ 9 * W ^ 2 + 10000 * L ∧ tmExpArg1Mod.spaceOf a ≤ 60000 * W + 250 * L) := by
  dsimp only
  set W := (natEnc a.1.1).length + 2
  set L := (expArgEnc a).length + 1
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hL9 : 9 ≤ L := by dsimp only [L]; rw [expArgEnc_length]; omega
  have hInL : (invStEnc a).length + 1 = L := rfl
  have hInL2 : (expArgEnc a).length + 1 = L := rfl
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hProjs := tmInvStProjs_cost a
  have hq : (natEnc a.1.1).length ≤ L := by dsimp only [L]; rw [expArgEnc_length]; omega
  have hm : (natEnc a.1.2.2).length ≤ L := by dsimp only [L]; rw [expArgEnc_length]; omega
  have h1ModL : (natEnc (1 % a.1.1)).length ≤ 1 := le_trans (natEnc_length_mod_le 1 a.1.1) (by rw [h1L])
  have h1ListL : (listBitEnc natEnc [1 % a.1.1]).length ≤ 4 := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hPairL : (nat2Enc (1, a.1.1)).length ≤ 2 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega
  have hPairLp : (pairBitEnc natEnc natEnc (1, a.1.1)).length ≤ 2 * W := hPairL
  constructor
  · dsimp only [tmExpArgQM, tmExpArgQ, tmExpArgM, TM2Spec.weaken]
    constructor
    · have h := pair_t tmInvStQ tmInvStM a hProjs.1.1 hProjs.2.2.1.1 (l := 4 * L) (by omega)
      omega
    · exact pair_s_flat tmInvStQ tmInvStM a hProjs.1.2 hProjs.2.2.1.2 (l := 4 * L) (s := 200 * L)
        (by omega) (by omega) (by omega)
  · dsimp only [tmExpArg1Mod, tmExpArgQ, TM2Spec.weaken]
    have hCT : (TM2Spec.const expArgEnc natEnc 1).timeOf a ≤ 10 * L := by simp only [tm2Spec_const_timeOf]; omega
    have hCS : (TM2Spec.const expArgEnc natEnc 1).spaceOf a ≤ 10 * L := by simp only [tm2Spec_const_spaceOf, h1L]; omega
    have hModT : tmNatMod.timeOf (1, a.1.1) ≤ 6 * 10 ^ 8 * W ^ 2 := by
      have ht := tmNatMod_timeOf_le (1, a.1.1); dsimp only [Prod.fst, Prod.snd] at ht; rw [h1L] at ht
      have hsq : (1 + (natEnc a.1.1).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
      nlinarith only [ht, hsq, hW1, hWleW2]
    have hModS : tmNatMod.spaceOf (1, a.1.1) ≤ 44000 * W := by
      have hs := tmNatMod_spaceOf_le (1, a.1.1); dsimp only [Prod.fst, Prod.snd] at hs; rw [h1L] at hs; dsimp only [W]; omega
    have hSingC := tmSingleton_cost natEnc (1 % a.1.1)
    constructor
    · have hPT := pair_t _ tmInvStQ a hCT hProjs.1.1 (l := 3 * L) (by rw [h1L]; omega)
      have hMT := comp_t _ tmNatMod a hPT hModT (l := 3 * L + 2 * W)
        (by change (expArgEnc a).length + (nat2Enc (1, a.1.1)).length + (natEnc (1 % a.1.1)).length + 1 ≤ _; omega)
      have hAll := comp_t _ (tmSingleton natEnc) a hMT hSingC.1 (l := 3 * L + 2 * W)
        (by change (expArgEnc a).length + (natEnc (1 % a.1.1)).length + (listBitEnc natEnc [1 % a.1.1]).length + 1 ≤ _; omega)
      exact le_trans hAll (by nlinarith only [h1ModL, hW1, hWleW2, hL9, hInL])
    · have hPS := pair_s_flat _ tmInvStQ a hCS hProjs.1.2 (l := 3 * L) (s := 80 * L) (by rw [h1L]; omega) (by omega) (by omega)
      have hMS := comp_s_flat _ tmNatMod a hPS hModS (l := 3 * L + 2 * W) (s := 50000 * W + 150 * L)
        (by change (expArgEnc a).length + (nat2Enc (1, a.1.1)).length + (natEnc (1 % a.1.1)).length + 1 ≤ _; omega) (by omega) (by omega)
      exact comp_s_flat _ (tmSingleton natEnc) a hMS hSingC.2 (l := 3 * L + 2 * W) (s := 60000 * W + 250 * L)
        (by omega) (by omega) (by omega)

attribute [irreducible] tmExpArgQM tmExpArg1Mod

private noncomputable def tmExpGInv (M : MulSpec) :
    TM2Spec expArgEnc polyEnc (fun a => newtonInvList a.1.1 a.2.2 a.1.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair tmExpArgQ tmExpArgJ1) tmExpArgG) (tmNewtonInvModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpDG (M : MulSpec) :
    TM2Spec expArgEnc polyEnc (fun a => polyDerivModQ a.1.1 a.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpArgQ tmExpArgG) (tmPolyDerivModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpProd (M : MulSpec) :
    TM2Spec expArgEnc polyEnc
      (fun a => polyMulModQ a.1.1 a.1.2.2 (polyDerivModQ a.1.1 a.2.2) (newtonInvList a.1.1 a.2.2 a.1.2.1)) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpArgQM (TM2Spec.pair (tmExpDG M) (tmExpGInv M))) (tmPolyMulModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpLogG (M : MulSpec) :
    TM2Spec expArgEnc polyEnc
      (fun a => polyFormalIntModQ a.1.1 (a.1.2.2 - 1)
        (polyMulModQ a.1.1 a.1.2.2 (polyDerivModQ a.1.1 a.2.2) (newtonInvList a.1.1 a.2.2 a.1.2.1))) :=
  let mM1 := TM2Spec.comp (TM2Spec.pair tmExpArgM (TM2Spec.const expArgEnc natEnc 1)) tmNatSub
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair tmExpArgQ mM1) (tmExpProd M)) (tmPolyFormalIntModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpDelta (M : MulSpec) :
    TM2Spec expArgEnc polyEnc
      (fun a => polySubModQ a.1.1 a.1.2.2 a.2.1
        (polyFormalIntModQ a.1.1 (a.1.2.2 - 1)
          (polyMulModQ a.1.1 a.1.2.2 (polyDerivModQ a.1.1 a.2.2) (newtonInvList a.1.1 a.2.2 a.1.2.1)))) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpArgQM (TM2Spec.pair tmExpArgH (tmExpLogG M))) tmPolySubModQ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpOnePlus (M : MulSpec) :
    TM2Spec expArgEnc polyEnc
      (fun a => polyAddModQ a.1.1 a.1.2.2 [1 % a.1.1]
        (polySubModQ a.1.1 a.1.2.2 a.2.1
          (polyFormalIntModQ a.1.1 (a.1.2.2 - 1)
            (polyMulModQ a.1.1 a.1.2.2 (polyDerivModQ a.1.1 a.2.2) (newtonInvList a.1.1 a.2.2 a.1.2.1))))) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpArgQM (TM2Spec.pair tmExpArg1Mod (tmExpDelta M))) tmPolyAddModQ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpGNext (M : MulSpec) :
    TM2Spec expArgEnc polyEnc (fun a => newtonExpStep a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpArgQM (TM2Spec.pair tmExpArgG (tmExpOnePlus M))) (tmPolyMulModQ M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpGInv_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1) :
    let q := a.1.1; let j1 := a.1.2.1
    let B := kroneckerStride q (2 ^ j1)
    let N := 2 ^ j1 + 1
    let S := (expArgEnc a).length + B + 1
    (tmExpGInv M).timeOf a ≤ 15 * 10 ^ 18 * (j1 + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) ∧
    (tmExpGInv M).spaceOf a ≤ 250 * mulSpace M (2 * N * B) + 6 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set j1 := a.1.2.1; set g := a.2.2
  set B := kroneckerStride q (2 ^ j1)
  set N := 2 ^ j1 + 1
  set L := (expArgEnc a).length + 1
  set S := (expArgEnc a).length + B + 1
  have hB4 : 4 ≤ B := by dsimp only [B, kroneckerStride]; omega
  have hPow1 : 1 ≤ 2 ^ j1 := Nat.one_le_pow _ 2 (by omega)
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B (by omega)
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hLS : (invStEnc a).length + 1 ≤ S := by change (expArgEnc a).length + 1 ≤ S; dsimp only [S]; omega
  have hS4 : 9 ≤ S := by dsimp only [S]; rw [expArgEnc_length]; omega
  have hM0 : 0 ≤ mulTimeBound M (2 * N * B) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hProjs := tmInvStProjs_cost a
  have hQT : tmExpArgQ.timeOf a ≤ 400 * S := le_trans hProjs.1.1 (by omega)
  have hQS : tmExpArgQ.spaceOf a ≤ 40 * S := le_trans hProjs.1.2 (by omega)
  have hJT : tmExpArgJ1.timeOf a ≤ 400 * S := le_trans hProjs.2.1.1 (by omega)
  have hJS : tmExpArgJ1.spaceOf a ≤ 40 * S := le_trans hProjs.2.1.2 (by omega)
  have hGT : tmExpArgG.timeOf a ≤ 400 * S := le_trans hProjs.2.2.2.2.1 (by omega)
  have hGS : tmExpArgG.spaceOf a ≤ 40 * S := le_trans hProjs.2.2.2.2.2 (by omega)
  have hqL : (natEnc q).length ≤ S := by dsimp only [q, S]; rw [expArgEnc_length]; omega
  have hjL : (natEnc j1).length ≤ S := by dsimp only [j1, S]; rw [expArgEnc_length]; omega
  have hgL : (polyEnc g).length ≤ S := by dsimp only [g, S]; rw [expArgEnc_length]; omega
  have hInL : (expArgEnc a).length ≤ S := by dsimp only [S]; omega
  have hInL' : (invStEnc a).length ≤ S := hInL
  have hArgL : (pairBitEnc nat2Enc polyEnc ((q, j1), g)).length ≤ 8 * S := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hOutL : (polyEnc (newtonInvList q g j1)).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := newtonInvList q g j1) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonInvList_mem_lt hq g j1 hc)))
    rw [newtonInvList_length hq g j1] at h1
    have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
    have h2 : 2 ^ j1 * (2 * (natEnc q).length + 2) ≤ 4 * (N * B) := by
      calc 2 ^ j1 * (2 * (natEnc q).length + 2) ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
        _ = 4 * (N * B) := by ring
    exact le_trans h1 h2
  have hInvC := tmNewtonInvModQ_cost M ((q, j1), g) hq
  have hInvT : (tmNewtonInvModQ M).timeOf ((q, j1), g) ≤
      6 * 10 ^ 18 * (j1 + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by
    change (tmNewtonInvModQ M).timeOf ((q, j1), g) ≤
      6 * 10 ^ 18 * (j1 + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + ((polyEnc g).length + B)) ∧ _ at hInvC
    have hS' : (polyEnc g).length + B ≤ S := by dsimp only [g, S]; rw [expArgEnc_length]; omega
    have h1 := Nat.mul_le_mul_left (6 * 10 ^ 18 * (j1 + 1)) (show mulTimeBound M (2 * N * B) + N * B ^ 2 + ((polyEnc g).length + B) ≤
      mulTimeBound M (2 * N * B) + N * B ^ 2 + S by omega)
    exact le_trans hInvC.1 h1
  have hInvS : (tmNewtonInvModQ M).spaceOf ((q, j1), g) ≤ 200 * mulSpace M (2 * N * B) + 5 * 10 ^ 8 * (N * B + S) := by
    change _ ∧ (tmNewtonInvModQ M).spaceOf ((q, j1), g) ≤
      200 * mulSpace M (2 * N * B) + 5 * 10 ^ 8 * (N * B + ((polyEnc g).length + B)) at hInvC
    have hS' : (polyEnc g).length + B ≤ S := by dsimp only [g, S]; rw [expArgEnc_length]; omega
    linarith only [hInvC.2, hS']
  dsimp only [tmExpGInv, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmExpArgQ tmExpArgJ1 a hQT hJT (l := 4 * S) (by dsimp only [q, j1] at hInL hqL hjL ⊢; omega)
    have hP2 := pair_t _ tmExpArgG a hP1 hGT (l := 6 * S)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [q, j1, g, Prod.fst, Prod.snd] at hInL hqL hjL hgL ⊢; omega)
    have hAll := comp_t _ (tmNewtonInvModQ M) a hP2 hInvT (l := 10 * S + 5 * (N * B))
      (by change (expArgEnc a).length + (pairBitEnc nat2Enc polyEnc ((q, j1), g)).length + (polyEnc (newtonInvList q g j1)).length + 1 ≤ _
          omega)
    have hJ1 : 1 * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) ≤
        (j1 + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := Nat.mul_le_mul_right _ (by omega)
    have hJ1' : mulTimeBound M (2 * N * B) + N * B ^ 2 + S ≤
        (j1 + 1) * (mulTimeBound M (2 * N * B) + N * B ^ 2 + S) := by simpa using hJ1
    linarith only [hAll, hJ1', hM0, hNB_NB2, hB_NB, hS4]
  · have hP1 := pair_s_flat tmExpArgQ tmExpArgJ1 a hQS hJS (l := 4 * S) (s := 100 * S)
      (by dsimp only [q, j1] at hInL hqL hjL ⊢; omega) (by omega) (by omega)
    have hP2 := pair_s_flat _ tmExpArgG a hP1 hGS (l := 6 * S) (s := 200 * S)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [q, j1, g, Prod.fst, Prod.snd] at hInL hqL hjL hgL ⊢; omega)
      (by omega) (by omega)
    exact comp_s_flat _ (tmNewtonInvModQ M) a hP2 hInvS (l := 10 * S + 5 * (N * B))
      (s := 250 * mulSpace M (2 * N * B) + 6 * 10 ^ 8 * (N * B + S))
      (by change (expArgEnc a).length + (pairBitEnc nat2Enc polyEnc ((q, j1), g)).length + (polyEnc (newtonInvList q g j1)).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpGInv

private lemma tmExpDG_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1) {Bg : ℕ}
    (hgB : ∀ c ∈ a.2.2, (natEnc c).length ≤ Bg) :
    let q := a.1.1; let g := a.2.2
    let W := (natEnc q).length + (natEnc g.length).length + Bg + 2
    let S := (expArgEnc a).length + 1
    (tmExpDG M).timeOf a ≤ 3 * 10 ^ 12 * ((g.length + 1) * (mulTimeBound M (2 * W) + W ^ 2) + S) ∧
    (tmExpDG M).spaceOf a ≤ 30 * mulSpace M (2 * W) + 6 * 10 ^ 5 * ((g.length + 1) * W + S) := by
  dsimp only
  set q := a.1.1; set g := a.2.2
  set W := (natEnc q).length + (natEnc g.length).length + Bg + 2
  set S := (expArgEnc a).length + 1
  have hW2 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW2]
  have hS1 : 9 ≤ S := by dsimp only [S]; rw [expArgEnc_length]; omega
  have hW_gW : W ≤ (g.length + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have hgW_W2 : (g.length + 1) * W ≤ (g.length + 1) * (mulTimeBound M (2 * W) + W ^ 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hM0 : 0 ≤ (g.length + 1) * (mulTimeBound M (2 * W) + W ^ 2) := Nat.zero_le _
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hProjs := tmInvStProjs_cost a
  have hQT : tmExpArgQ.timeOf a ≤ 400 * S := hProjs.1.1
  have hQS : tmExpArgQ.spaceOf a ≤ 40 * S := hProjs.1.2
  have hGT : tmExpArgG.timeOf a ≤ 400 * S := hProjs.2.2.2.2.1
  have hGS : tmExpArgG.spaceOf a ≤ 40 * S := hProjs.2.2.2.2.2
  have hqL : (natEnc q).length ≤ S := by dsimp only [q, S]; rw [expArgEnc_length]; omega
  have hgL : (polyEnc g).length ≤ S := by dsimp only [g, S]; rw [expArgEnc_length]; omega
  have hInL : (expArgEnc a).length ≤ S := by dsimp only [S]; omega
  have hInL' : (invStEnc a).length ≤ S := hInL
  have hArgL : (pairBitEnc natEnc polyEnc (q, g)).length ≤ 4 * S := by rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hOutL : (polyEnc (polyDerivModQ q g)).length ≤ 4 * ((g.length + 1) * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := polyDerivModQ q g) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyDerivModQ_mem_lt hq hc)))
    rw [polyDerivModQ_length] at h1
    have h2 : (g.length - 1) * (2 * (natEnc q).length + 2) ≤ (g.length + 1) * (4 * W) :=
      Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
    have hr : (g.length + 1) * (4 * W) = 4 * ((g.length + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq hr))
  have hDC := tmPolyDerivModQ_cost M (q, g) hgB
  have hS_tight : (polyEnc g).length + (natEnc q).length + 1 ≤ S := by
    dsimp only [q, g, S]; rw [expArgEnc_length]; omega
  have hDT' : (tmPolyDerivModQ M).timeOf (q, g) ≤ 10 ^ 12 * ((g.length + 1) * (mulTimeBound M (2 * W) + W ^ 2) + S) := by
    change (tmPolyDerivModQ M).timeOf (q, g) ≤
      10 ^ 12 * ((g.length + 1) * (mulTimeBound M (2 * W) + W ^ 2) + ((polyEnc g).length + (natEnc q).length + 1)) ∧ _ at hDC
    linarith only [hDC.1, hS_tight]
  have hDS' : (tmPolyDerivModQ M).spaceOf (q, g) ≤ 20 * mulSpace M (2 * W) + 5 * 10 ^ 5 * ((g.length + 1) * W + S) := by
    change _ ∧ (tmPolyDerivModQ M).spaceOf (q, g) ≤
      20 * mulSpace M (2 * W) + 5 * 10 ^ 5 * ((g.length + 1) * W + ((polyEnc g).length + (natEnc q).length + 1)) at hDC
    linarith only [hDC.2, hS_tight]
  dsimp only [tmExpDG, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmExpArgQ tmExpArgG a hQT hGT (l := 4 * S)
      (by dsimp only [q, g] at hInL hqL hgL ⊢; omega)
    have hAll := comp_t _ (tmPolyDerivModQ M) a hP1 hDT' (l := 6 * S + 5 * ((g.length + 1) * W))
      (by dsimp only [q, g] at hInL hArgL hOutL ⊢; omega)
    linarith only [hAll, hM0, hgW_W2, hS1]
  · have hP1 := pair_s_flat tmExpArgQ tmExpArgG a hQS hGS (l := 4 * S) (s := 100 * S)
      (by dsimp only [q, g] at hInL hqL hgL ⊢; omega) (by omega) (by omega)
    exact comp_s_flat _ (tmPolyDerivModQ M) a hP1 hDS' (l := 6 * S + 5 * ((g.length + 1) * W))
      (s := 30 * mulSpace M (2 * W) + 6 * 10 ^ 5 * ((g.length + 1) * W + S))
      (by dsimp only [q, g] at hInL hArgL hOutL ⊢; omega)
      (by linarith only [hMS0, hW_gW, hS1]) (by linarith only [hMS0, hW_gW, hS1])

attribute [irreducible] tmExpDG

private lemma tmExpProd_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1)
    {M_end B N S : ℕ}
    (hm_le : a.1.2.2 ≤ M_end) (h2j_le : 2 ^ a.1.2.1 ≤ M_end) (hg_le : a.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride a.1.1 M_end + maxNatEncLen a.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expArgEnc a).length + B + 1 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpProd M).timeOf a ≤ 2 * 10 ^ 20 * (a.1.2.1 + 1) * U ∧
    (tmExpProd M).spaceOf a ≤ 350 * mulSpace M (2 * N * B) + 7 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set j1 := a.1.2.1; set m := a.1.2.2; set g := a.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB2_U : N * B ^ 2 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 hNB2_U
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j1 + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expArgEnc a).length ≤ S := by omega
  have hBqM : kroneckerStride q m ≤ B := by
    dsimp only [kroneckerStride] at hB_ge ⊢; have := natEnc_length_mono hm_le; omega
  have hBqJ : kroneckerStride q (2 ^ j1) ≤ B := by
    dsimp only [kroneckerStride] at hB_ge ⊢; have := natEnc_length_mono h2j_le; omega
  have hW_dg : (natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2 ≤ B := by
    dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hg_le; omega
  have h2W_2NB : 2 * ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2) ≤ 2 * N * B := by
    have : 2 * B ≤ 2 * (N * B) := Nat.mul_le_mul_left 2 hB_NB; linarith
  have hHlp := tmExpArgHelpers_cost a
  have hQMT : tmExpArgQM.timeOf a ≤ 2000 * S := le_trans hHlp.1.1 (by omega)
  have hQMS : tmExpArgQM.spaceOf a ≤ 200 * S := le_trans hHlp.1.2 (by omega)
  have hGIC := tmExpGInv_cost M a hq
  have hGIT : (tmExpGInv M).timeOf a ≤ 15 * 10 ^ 18 * (j1 + 1) * U := by
    dsimp only at hGIC
    have hNJ : 2 ^ j1 + 1 ≤ N := by omega
    have hNBJ : (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1) ≤ N * B := Nat.mul_le_mul hNJ hBqJ
    have hNB2J : (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1) ^ 2 ≤ N * B ^ 2 := Nat.mul_le_mul hNJ (Nat.pow_le_pow_left hBqJ 2)
    have hMJ : mulTimeBound M (2 * (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1)) ≤ mulTimeBound M (2 * N * B) :=
      mulTimeBound_mono M (by linarith)
    have hle : mulTimeBound M (2 * (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1)) +
        (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1) ^ 2 + ((expArgEnc a).length + kroneckerStride q (2 ^ j1) + 1) ≤ U := by
      have h1 : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
      dsimp only [U]; omega
    exact le_trans hGIC.1 (Nat.mul_le_mul_left (15 * 10 ^ 18 * (j1 + 1)) hle)
  have hGIS : (tmExpGInv M).spaceOf a ≤ 250 * mulSpace M (2 * N * B) + 6 * 10 ^ 8 * (N * B + S) := by
    dsimp only at hGIC
    have hNJ : 2 ^ j1 + 1 ≤ N := by omega
    have hNBJ : (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1) ≤ N * B := Nat.mul_le_mul hNJ hBqJ
    have hMJ : mulSpace M (2 * (2 ^ j1 + 1) * kroneckerStride q (2 ^ j1)) ≤ mulSpace M (2 * N * B) :=
      mulSpace_mono M (by linarith)
    linarith only [hGIC.2, hMJ, hNBJ, hBqJ, hS_ge]
  have hDGC := tmExpDG_cost M a hq (fun c hc => natEnc_length_le_maxNatEncLen hc)
  have hDGT : (tmExpDG M).timeOf a ≤ 3 * 10 ^ 12 * U := by
    dsimp only at hDGC
    have hMd : mulTimeBound M (2 * ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2)) ≤
        mulTimeBound M (2 * B) := mulTimeBound_mono M (by omega)
    have hMdB : mulTimeBound M (2 * B) ≤ B * mulTimeBound M (2 * B) := Nat.le_mul_of_pos_left _ (by omega)
    have hsq : ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2) ^ 2 ≤ B ^ 3 :=
      le_trans (Nat.pow_le_pow_left hW_dg 2) (by nlinarith only [hB4])
    have hprod : (g.length + 1) * (mulTimeBound M (2 * ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2)) +
        ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2) ^ 2) ≤
        N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    have hle : (g.length + 1) * (mulTimeBound M (2 * ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2)) +
        ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2) ^ 2) + ((expArgEnc a).length + 1) ≤ U := by
      dsimp only [U]; omega
    exact le_trans hDGC.1 (Nat.mul_le_mul_left _ hle)
  have hDGS : (tmExpDG M).spaceOf a ≤ 30 * mulSpace M (2 * N * B) + 6 * 10 ^ 5 * (N * B + S) := by
    dsimp only at hDGC
    have hMs : mulSpace M (2 * ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2)) ≤ mulSpace M (2 * N * B) :=
      mulSpace_mono M h2W_2NB
    have hprod : (g.length + 1) * ((natEnc q).length + (natEnc g.length).length + maxNatEncLen g + 2) ≤ N * B :=
      Nat.mul_le_mul (by omega) hW_dg
    linarith only [hDGC.2, hMs, hprod, hS_ge]
  set dg := polyDerivModQ q g
  set gInv := newtonInvList q g j1
  set prod := polyMulModQ q m dg gInv
  have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hdgL : (polyEnc dg).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := dg) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyDerivModQ_mem_lt hq hc)))
    rw [polyDerivModQ_length] at h1
    calc (polyEnc dg).length ≤ (g.length - 1) * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hgInvL : (polyEnc gInv).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := gInv) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonInvList_mem_lt hq g j1 hc)))
    rw [newtonInvList_length hq g j1] at h1
    calc (polyEnc gInv).length ≤ 2 ^ j1 * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hprodL : (polyEnc prod).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := prod) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyMulModQ_mem_lt hq hc)))
    rw [polyMulModQ_length] at h1
    calc (polyEnc prod).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hMulC := tmPolyMulModQ_cost M ((q, m), (dg, gInv))
  have hNMul : max m (max dg.length gInv.length) + 1 ≤ N := by
    rw [polyDerivModQ_length, newtonInvList_length hq g j1]; omega
  have hNBMul : (max m (max dg.length gInv.length) + 1) * kroneckerStride q m ≤ N * B := Nat.mul_le_mul hNMul hBqM
  have hMulT : (tmPolyMulModQ M).timeOf ((q, m), (dg, gInv)) ≤ 2 * 10 ^ 13 * U := by
    dsimp only at hMulC
    have hMm : mulTimeBound M (2 * (max m (max dg.length gInv.length) + 1) * kroneckerStride q m) ≤
        mulTimeBound M (2 * N * B) := mulTimeBound_mono M (by linarith)
    have hNB2m : (max m (max dg.length gInv.length) + 1) * kroneckerStride q m ^ 2 ≤ N * B ^ 2 :=
      Nat.mul_le_mul hNMul (Nat.pow_le_pow_left hBqM 2)
    have hMleU : mulTimeBound M (2 * N * B) ≤ U := by dsimp only [U]; omega
    linarith only [hMulC.1, hMm, hNB2m, hdgL, hgInvL, hBqM, hB_NB, hNB_U, hNB2_U, hMleU]
  have hMulS : (tmPolyMulModQ M).spaceOf ((q, m), (dg, gInv)) ≤ 20 * mulSpace M (2 * N * B) + 10 ^ 7 * (N * B + S) := by
    dsimp only at hMulC
    have hMm : mulSpace M (2 * (max m (max dg.length gInv.length) + 1) * kroneckerStride q m) ≤
        mulSpace M (2 * N * B) := mulSpace_mono M (by linarith)
    linarith only [hMulC.2, hMm, hNBMul, hdgL, hgInvL, hBqM, hB_NB, hMS0, hS4]
  have hQML : (nat2Enc (q, m)).length ≤ 2 * B := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have hMulInL : (invArgEnc ((q, m), (dg, gInv))).length ≤ 18 * (N * B) := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), pairBitEnc_length polyEnc polyEnc]
    dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmExpProd, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t (tmExpDG M) (tmExpGInv M) a hDGT hGIT (l := S + 9 * (N * B))
      (by dsimp only [q, j1, g, dg, gInv] at hInL hdgL hgInvL ⊢; omega)
    have hInT := pair_t tmExpArgQM _ a hQMT hP1 (l := S + 16 * (N * B))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, g, dg, gInv] at hInL hQML hdgL hgInvL hB_NB ⊢; omega)
    have hAll := comp_t _ (tmPolyMulModQ M) a hInT hMulT (l := S + 24 * (N * B))
      (by change (expArgEnc a).length + (invArgEnc ((q, m), (dg, gInv))).length + (polyEnc prod).length + 1 ≤ _
          omega)
    linarith only [hAll, hU_jU, hNB_U, hS_U, hU0]
  · have hP1 := pair_s_flat (tmExpDG M) (tmExpGInv M) a hDGS hGIS (l := S + 9 * (N * B))
      (s := 280 * mulSpace M (2 * N * B) + 64 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, j1, g, dg, gInv] at hInL hdgL hgInvL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInS := pair_s_flat tmExpArgQM _ a hQMS hP1 (l := S + 16 * (N * B))
      (s := 300 * mulSpace M (2 * N * B) + 66 * 10 ^ 7 * (N * B + S))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, g, dg, gInv] at hInL hQML hdgL hgInvL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ (tmPolyMulModQ M) a hInS hMulS (l := S + 24 * (N * B))
      (s := 350 * mulSpace M (2 * N * B) + 7 * 10 ^ 8 * (N * B + S))
      (by change (expArgEnc a).length + (invArgEnc ((q, m), (dg, gInv))).length + (polyEnc prod).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpProd

private lemma tmExpLogG_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1)
    {M_end B N S : ℕ}
    (hm_le : a.1.2.2 ≤ M_end) (h2j_le : 2 ^ a.1.2.1 ≤ M_end) (hg_le : a.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride a.1.1 M_end + maxNatEncLen a.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expArgEnc a).length + B + 1 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpLogG M).timeOf a ≤ 2 * 10 ^ 21 * (a.1.2.1 + 1) * U ∧
    (tmExpLogG M).spaceOf a ≤ 400 * mulSpace M (2 * N * B) + 8 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set j1 := a.1.2.1; set m := a.1.2.2; set g := a.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  set prod := polyMulModQ q m (polyDerivModQ q g) (newtonInvList q g j1)
  set logG := polyFormalIntModQ q (m - 1) prod
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 (le_trans hNB2_NB3 hNB3_U)
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j1 + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expArgEnc a).length ≤ S := by omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hqL : (natEnc q).length ≤ B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hmL : (natEnc m).length ≤ B := by dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have hm1L : (natEnc (m - 1)).length ≤ B := le_trans (natEnc_length_sub_le m 1) hmL
  have hm1p1L : (natEnc (m - 1 + 1)).length ≤ (natEnc (M_end + 1)).length := natEnc_length_mono (by omega)
  have hW_fi : (natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2 ≤ B := by
    have h1 : (natEnc (m - 1 + 1)).length ≤ (natEnc M_end).length + 1 :=
      le_trans hm1p1L (natEnc_length_succ_le M_end)
    dsimp only [kroneckerStride] at hB_ge; omega
  have h2W_2NB : 2 * ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) ≤ 2 * N * B := by
    have : 2 * B ≤ 2 * (N * B) := Nat.mul_le_mul_left 2 hB_NB; linarith
  have hprodB : ∀ c ∈ prod, (natEnc c).length ≤ (natEnc q).length := fun c hc =>
    natEnc_length_mono (le_of_lt (polyMulModQ_mem_lt hq hc))
  have hprodL : (polyEnc prod).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc hprodB
    rw [polyMulModQ_length] at h1
    calc (polyEnc prod).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hlogGL : (polyEnc logG).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := logG) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyFormalIntModQ_mem_lt hq hc)))
    rw [polyFormalIntModQ_length] at h1
    calc (polyEnc logG).length ≤ (m - 1 + 1) * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hProjs := tmInvStProjs_cost a
  have hLS : (invStEnc a).length + 1 ≤ S := by change (expArgEnc a).length + 1 ≤ S; omega
  have hQT : tmExpArgQ.timeOf a ≤ 400 * S := le_trans hProjs.1.1 (by omega)
  have hQS : tmExpArgQ.spaceOf a ≤ 40 * S := le_trans hProjs.1.2 (by omega)
  have hMT : tmExpArgM.timeOf a ≤ 400 * S := le_trans hProjs.2.2.1.1 (by omega)
  have hMS : tmExpArgM.spaceOf a ≤ 40 * S := le_trans hProjs.2.2.1.2 (by omega)
  have hC1T : (TM2Spec.const expArgEnc natEnc 1).timeOf a ≤ 10 * S := by simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const expArgEnc natEnc 1).spaceOf a ≤ 10 * S := by simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hPrC := tmExpProd_cost M a hq hm_le h2j_le hg_le hB_ge hN_ge hS_ge
  have hPrT : (tmExpProd M).timeOf a ≤ 2 * 10 ^ 20 * (j1 + 1) * U := hPrC.1
  have hPrS : (tmExpProd M).spaceOf a ≤ 350 * mulSpace M (2 * N * B) + 7 * 10 ^ 8 * (N * B + S) := hPrC.2
  have hFIC := tmPolyFormalIntModQ_cost M ((q, m - 1), prod) hprodB
  have hFIT : (tmPolyFormalIntModQ M).timeOf ((q, m - 1), prod) ≤ 4 * 10 ^ 19 * U := by
    dsimp only at hFIC
    have hMfi : ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) *
        mulTimeBound M (2 * ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2)) ≤
        B * mulTimeBound M (2 * B) := Nat.mul_le_mul hW_fi (mulTimeBound_mono M (by omega))
    have hCfi : ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) ^ 3 ≤ B ^ 3 :=
      Nat.pow_le_pow_left hW_fi 3
    have hPfi : (m - 1 + 1) * (((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) *
        mulTimeBound M (2 * ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2)) +
        ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) ^ 3) ≤
        N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    have hSfi : (polyEnc prod).length + (natEnc q).length + (natEnc (m - 1)).length + 2 ≤ 7 * (N * B) := by omega
    have hU1 : N * (B * mulTimeBound M (2 * B) + B ^ 3) ≤ U := by dsimp only [U]; omega
    have hle : (m - 1 + 1) * (((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) *
        mulTimeBound M (2 * ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2)) +
        ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) ^ 3) +
        ((polyEnc prod).length + (natEnc q).length + (natEnc (m - 1)).length + 2) ≤ 2 * U := by
      have : 7 * (N * B) ≤ N * B ^ 3 := by
        have hB2 : 16 ≤ B ^ 2 := by nlinarith only [hB4]
        have : 7 * B ≤ B ^ 3 := by nlinarith only [hB4, hB2]
        calc 7 * (N * B) = N * (7 * B) := by ring
          _ ≤ N * B ^ 3 := Nat.mul_le_mul_left N this
      omega
    linarith only [hFIC.1, hle]
  have hFIS : (tmPolyFormalIntModQ M).spaceOf ((q, m - 1), prod) ≤ 40 * mulSpace M (2 * N * B) + 4 * 10 ^ 7 * (N * B + S) := by
    dsimp only at hFIC
    have hMfi : mulSpace M (2 * ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2)) ≤
        mulSpace M (2 * N * B) := mulSpace_mono M h2W_2NB
    have hPfi : (m - 1 + 1) * ((natEnc q).length + (natEnc (m - 1 + 1)).length + (natEnc q).length + 2) ≤ N * B :=
      Nat.mul_le_mul (by omega) hW_fi
    have hSfi : (polyEnc prod).length + (natEnc q).length + (natEnc (m - 1)).length + 2 ≤ 7 * (N * B) := by omega
    linarith only [hFIC.2, hMfi, hPfi, hSfi, hMS0, hS4]
  have hQM1L : (nat2Enc (q, m - 1)).length ≤ 4 * B := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  have hFIInL : (pairBitEnc nat2Enc polyEnc ((q, m - 1), prod)).length ≤ 14 * (N * B) := by
    rw [pairBitEnc_length]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmExpLogG, TM2Spec.weaken]
  constructor
  · have hPM1 := pair_t tmExpArgM (TM2Spec.const expArgEnc natEnc 1) a hMT hC1T (l := 3 * S)
      (by rw [h1L]; dsimp only [m] at hInL hmL ⊢; omega)
    have hM1T := comp_t _ tmNatSub a hPM1 (tmNatSub_timeOf_le (m, 1)) (l := 6 * S)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [m] at hInL hmL hm1L ⊢; omega)
    have hQM1T := pair_t tmExpArgQ _ a hQT hM1T (l := 4 * S) (by dsimp only [q, m] at hInL hqL hm1L ⊢; omega)
    have hInT := pair_t _ (tmExpProd M) a hQM1T hPrT (l := 2 * S + 10 * (N * B))
      (by dsimp only [q, j1, m, g, prod] at hInL hQM1L hprodL hB_NB ⊢; dsimp only [nat2Enc] at hQM1L; omega)
    have hAll := comp_t _ (tmPolyFormalIntModQ M) a hInT hFIT (l := 2 * S + 20 * (N * B))
      (by dsimp only [q, j1, m, g, prod, logG] at hInL hFIInL hlogGL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll; rw [h1L] at hAll
    exact le_trans hAll (by linarith only [hmL, hB_NB, hU_jU, hNB_U, hS_U, hS4, hU0])
  · have hPM1 := pair_s_flat tmExpArgM (TM2Spec.const expArgEnc natEnc 1) a hMS hC1S (l := 3 * S) (s := 100 * S)
      (by rw [h1L]; dsimp only [m] at hInL hmL ⊢; omega) (by omega) (by omega)
    have hM1S := comp_s_flat _ tmNatSub a hPM1 (tmNatSub_spaceOf_le (m, 1)) (l := 6 * S) (s := 200 * S)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [m] at hInL hmL hm1L ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
    have hQM1S := pair_s_flat tmExpArgQ _ a hQS hM1S (l := 4 * S) (s := 300 * S)
      (by dsimp only [q, m] at hInL hqL hm1L ⊢; omega) (by omega) (by omega)
    have hInS := pair_s_flat _ (tmExpProd M) a hQM1S hPrS (l := 2 * S + 10 * (N * B))
      (s := 360 * mulSpace M (2 * N * B) + 72 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, j1, m, g, prod] at hInL hQM1L hprodL hB_NB ⊢; dsimp only [nat2Enc] at hQM1L; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ (tmPolyFormalIntModQ M) a hInS hFIS (l := 2 * S + 20 * (N * B))
      (s := 400 * mulSpace M (2 * N * B) + 8 * 10 ^ 8 * (N * B + S))
      (by dsimp only [q, j1, m, g, prod, logG] at hInL hFIInL hlogGL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpLogG

private lemma tmExpDelta_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1)
    {M_end B N S : ℕ}
    (hm_le : a.1.2.2 ≤ M_end) (h2j_le : 2 ^ a.1.2.1 ≤ M_end) (hg_le : a.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride a.1.1 M_end + maxNatEncLen a.2.1 + maxNatEncLen a.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expArgEnc a).length + B + 1 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpDelta M).timeOf a ≤ 2 * 10 ^ 22 * (a.1.2.1 + 1) * U ∧
    (tmExpDelta M).spaceOf a ≤ 450 * mulSpace M (2 * N * B) + 9 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set j1 := a.1.2.1; set m := a.1.2.2; set h := a.2.1; set g := a.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  set logG := polyFormalIntModQ q (m - 1) (polyMulModQ q m (polyDerivModQ q g) (newtonInvList q g j1))
  set delta := polySubModQ q m h logG
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB2_U : N * B ^ 2 ≤ U := le_trans hNB2_NB3 hNB3_U
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 hNB2_U
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j1 + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expArgEnc a).length ≤ S := by omega
  have hhL : (polyEnc h).length ≤ S := by dsimp only [h]; rw [expArgEnc_length] at hInL; omega
  have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hQML : (nat2Enc (q, m)).length ≤ 2 * B := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have hlogGL : (polyEnc logG).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := logG) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyFormalIntModQ_mem_lt hq hc)))
    rw [polyFormalIntModQ_length] at h1
    calc (polyEnc logG).length ≤ (m - 1 + 1) * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hdeltaL : (polyEnc delta).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := delta) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polySubModQ_mem_lt hq hc)))
    rw [polySubModQ_length] at h1
    calc (polyEnc delta).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hProjs := tmInvStProjs_cost a
  have hLS : (invStEnc a).length + 1 ≤ S := by change (expArgEnc a).length + 1 ≤ S; omega
  have hHT : tmExpArgH.timeOf a ≤ 400 * S := le_trans hProjs.2.2.2.1.1 (by omega)
  have hHS : tmExpArgH.spaceOf a ≤ 40 * S := le_trans hProjs.2.2.2.1.2 (by omega)
  have hHlp := tmExpArgHelpers_cost a
  have hQMT : tmExpArgQM.timeOf a ≤ 2000 * S := le_trans hHlp.1.1 (by omega)
  have hQMS : tmExpArgQM.spaceOf a ≤ 200 * S := le_trans hHlp.1.2 (by omega)
  have hLgC := tmExpLogG_cost M a hq hm_le h2j_le hg_le (by dsimp only [q, h, g] at hB_ge; omega) hN_ge hS_ge
  have hLgT : (tmExpLogG M).timeOf a ≤ 2 * 10 ^ 21 * (j1 + 1) * U := hLgC.1
  have hLgS : (tmExpLogG M).spaceOf a ≤ 400 * mulSpace M (2 * N * B) + 8 * 10 ^ 8 * (N * B + S) := hLgC.2
  have hBsub : ∀ c ∈ h, (natEnc c).length ≤ max (natEnc q).length (maxNatEncLen h) :=
    fun c hc => le_trans (natEnc_length_le_maxNatEncLen hc) (le_max_right _ _)
  have hLgSub : ∀ c ∈ logG, (natEnc c).length ≤ max (natEnc q).length (maxNatEncLen h) :=
    fun c hc => le_trans (natEnc_length_mono (le_of_lt (polyFormalIntModQ_mem_lt hq hc))) (le_max_left _ _)
  have hSubC := tmPolySubModQ_cost ((q, m), (h, logG)) hBsub hLgSub
  have hWsub : (natEnc q).length + 2 * max (natEnc q).length (maxNatEncLen h) + 2 ≤ 2 * B := by
    dsimp only [kroneckerStride] at hB_ge; omega
  have hLmB : (natEnc m).length + 1 ≤ B := by dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have hSubT : tmPolySubModQ.timeOf ((q, m), (h, logG)) ≤ 5 * 10 ^ 13 * U := by
    dsimp only at hSubC
    have hsq : ((natEnc q).length + 2 * max (natEnc q).length (maxNatEncLen h) + 2) ^ 2 + ((natEnc m).length + 1) ≤ 5 * B ^ 2 := by
      have : ((natEnc q).length + 2 * max (natEnc q).length (maxNatEncLen h) + 2) ^ 2 ≤ 4 * B ^ 2 := by
        calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hWsub 2
          _ = 4 * B ^ 2 := by ring
      have : (natEnc m).length + 1 ≤ B ^ 2 := le_trans hLmB (by nlinarith only [hB4])
      omega
    have hP : (m + 1) * (((natEnc q).length + 2 * max (natEnc q).length (maxNatEncLen h) + 2) ^ 2 + ((natEnc m).length + 1)) ≤ 5 * (N * B ^ 2) := by
      calc _ ≤ N * (5 * B ^ 2) := Nat.mul_le_mul (by omega) hsq
        _ = 5 * (N * B ^ 2) := by ring
    have hS' : (polyEnc h).length + (polyEnc logG).length + (natEnc q).length + 1 + ((natEnc m).length + 1) ≤ S + 6 * (N * B) := by
      dsimp only [kroneckerStride] at hB_ge; omega
    linarith only [hSubC.1, hP, hS', hNB2_U, hNB_U, hS_U]
  have hSubS : tmPolySubModQ.spaceOf ((q, m), (h, logG)) ≤ 4 * 10 ^ 6 * (N * B + S) := by
    dsimp only at hSubC
    have hP : (m + 1) * ((natEnc q).length + 2 * max (natEnc q).length (maxNatEncLen h) + 2) ≤ 2 * (N * B) := by
      calc _ ≤ N * (2 * B) := Nat.mul_le_mul (by omega) hWsub
        _ = 2 * (N * B) := by ring
    have hS' : (polyEnc h).length + (polyEnc logG).length + (natEnc q).length + 1 + ((natEnc m).length + 1) ≤ S + 6 * (N * B) := by
      dsimp only [kroneckerStride] at hB_ge; omega
    linarith only [hSubC.2, hP, hS']
  have hSubInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q, m), (h, logG))).length ≤ 4 * S + 10 * (N * B) := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmExpDelta, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmExpArgH (tmExpLogG M) a hHT hLgT (l := 3 * S + 5 * (N * B))
      (by dsimp only [q, j1, m, h, g, logG] at hInL hhL hlogGL ⊢; omega)
    have hInT := pair_t tmExpArgQM _ a hQMT hP1 (l := 5 * S + 10 * (N * B))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, h, g, logG] at hInL hQML hhL hlogGL hB_NB ⊢; omega)
    have hAll := comp_t _ tmPolySubModQ a hInT hSubT (l := 6 * S + 16 * (N * B))
      (by change (expArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q, m), (h, logG))).length +
            (polyEnc delta).length + 1 ≤ _
          omega)
    linarith only [hAll, hU_jU, hNB_U, hS_U, hU0]
  · have hP1 := pair_s_flat tmExpArgH (tmExpLogG M) a hHS hLgS (l := 3 * S + 5 * (N * B))
      (s := 410 * mulSpace M (2 * N * B) + 82 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, j1, m, h, g, logG] at hInL hhL hlogGL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInS := pair_s_flat tmExpArgQM _ a hQMS hP1 (l := 5 * S + 10 * (N * B))
      (s := 420 * mulSpace M (2 * N * B) + 85 * 10 ^ 7 * (N * B + S))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, h, g, logG] at hInL hQML hhL hlogGL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ tmPolySubModQ a hInS hSubS (l := 6 * S + 16 * (N * B))
      (s := 450 * mulSpace M (2 * N * B) + 9 * 10 ^ 8 * (N * B + S))
      (by change (expArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q, m), (h, logG))).length +
            (polyEnc delta).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpDelta

private lemma tmExpOnePlus_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1)
    {M_end B N S : ℕ}
    (hm_le : a.1.2.2 ≤ M_end) (h2j_le : 2 ^ a.1.2.1 ≤ M_end) (hg_le : a.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride a.1.1 M_end + maxNatEncLen a.2.1 + maxNatEncLen a.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expArgEnc a).length + B + 1 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpOnePlus M).timeOf a ≤ 2 * 10 ^ 23 * (a.1.2.1 + 1) * U ∧
    (tmExpOnePlus M).spaceOf a ≤ 500 * mulSpace M (2 * N * B) + 10 ^ 9 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set j1 := a.1.2.1; set m := a.1.2.2; set h := a.2.1; set g := a.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  set delta := polySubModQ q m h (polyFormalIntModQ q (m - 1) (polyMulModQ q m (polyDerivModQ q g) (newtonInvList q g j1)))
  set oneP := polyAddModQ q m [1 % q] delta
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hB2_NB3 : B ^ 2 ≤ N * B ^ 3 := le_trans (Nat.le_mul_of_pos_left _ hN1) hNB2_NB3
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB2_U : N * B ^ 2 ≤ U := le_trans hNB2_NB3 hNB3_U
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 hNB2_U
  have hB2_U : B ^ 2 ≤ U := le_trans hB2_NB3 hNB3_U
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j1 + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expArgEnc a).length ≤ S := by omega
  have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hQML : (nat2Enc (q, m)).length ≤ 2 * B := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have h1modB : ∀ c ∈ ([1 % q] : List ℕ), (natEnc c).length ≤ (natEnc q).length := by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    exact natEnc_length_mono (le_of_lt (Nat.mod_lt 1 (by omega)))
  have h1L' : (polyEnc [1 % q]).length ≤ 3 * B := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
    have := h1modB (1 % q) (List.mem_singleton.mpr rfl); dsimp only [kroneckerStride] at hB_ge; omega
  have hdeltaB : ∀ c ∈ delta, (natEnc c).length ≤ (natEnc q).length := fun c hc =>
    natEnc_length_mono (le_of_lt (polySubModQ_mem_lt hq hc))
  have hdeltaL : (polyEnc delta).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc hdeltaB
    rw [polySubModQ_length] at h1
    calc (polyEnc delta).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have honePL : (polyEnc oneP).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := oneP) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyAddModQ_mem_lt hq hc)))
    rw [polyAddModQ_length] at h1
    calc (polyEnc oneP).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hHlp := tmExpArgHelpers_cost a
  have hLS : (expArgEnc a).length + 1 ≤ S := by omega
  have hQMT : tmExpArgQM.timeOf a ≤ 2000 * S := le_trans hHlp.1.1 (by omega)
  have hQMS : tmExpArgQM.spaceOf a ≤ 200 * S := le_trans hHlp.1.2 (by omega)
  have h1T : tmExpArg1Mod.timeOf a ≤ 5 * 10 ^ 9 * B ^ 2 + 10000 * S := by
    have hW : (natEnc q).length + 2 ≤ B := by dsimp only [kroneckerStride] at hB_ge; omega
    have hsq : ((natEnc q).length + 2) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hW 2
    nlinarith only [hHlp.2.1, hsq, hS_ge]
  have h1S : tmExpArg1Mod.spaceOf a ≤ 60000 * B + 250 * S := by
    have hW : (natEnc q).length + 2 ≤ B := by dsimp only [kroneckerStride] at hB_ge; omega
    dsimp only [q] at hW; omega
  have hDlC := tmExpDelta_cost M a hq hm_le h2j_le hg_le hB_ge hN_ge hS_ge
  have hDlT : (tmExpDelta M).timeOf a ≤ 2 * 10 ^ 22 * (j1 + 1) * U := hDlC.1
  have hDlS : (tmExpDelta M).spaceOf a ≤ 450 * mulSpace M (2 * N * B) + 9 * 10 ^ 8 * (N * B + S) := hDlC.2
  have hAddC := tmPolyAddModQ_cost ((q, m), ([1 % q], delta)) h1modB hdeltaB
  have hWadd : (natEnc q).length + 2 * (natEnc q).length + 2 ≤ 2 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hLmB : (natEnc m).length + 1 ≤ B := by dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have hAddT : tmPolyAddModQ.timeOf ((q, m), ([1 % q], delta)) ≤ 2 * 10 ^ 13 * U := by
    dsimp only at hAddC
    have hsq : ((natEnc q).length + 2 * (natEnc q).length + 2) ^ 2 + ((natEnc m).length + 1) ≤ 5 * B ^ 2 := by
      have : ((natEnc q).length + 2 * (natEnc q).length + 2) ^ 2 ≤ 4 * B ^ 2 := by nlinarith only [hWadd]
      have : (natEnc m).length + 1 ≤ B ^ 2 := le_trans hLmB (by nlinarith only [hB4])
      omega
    have hP : (m + 1) * (((natEnc q).length + 2 * (natEnc q).length + 2) ^ 2 + ((natEnc m).length + 1)) ≤ 5 * (N * B ^ 2) := by
      calc _ ≤ N * (5 * B ^ 2) := Nat.mul_le_mul (by omega) hsq
        _ = 5 * (N * B ^ 2) := by ring
    have hS' : (polyEnc [1 % q]).length + (polyEnc delta).length + (natEnc q).length + 1 + ((natEnc m).length + 1) ≤ 9 * (N * B) := by
      dsimp only [kroneckerStride] at hB_ge; omega
    linarith only [hAddC.1, hP, hS', hNB2_U, hNB_U]
  have hAddS : tmPolyAddModQ.spaceOf ((q, m), ([1 % q], delta)) ≤ 15 * 10 ^ 6 * (N * B + S) := by
    dsimp only at hAddC
    have hm_NB : m ≤ N * B := le_trans (by omega) (Nat.le_mul_of_pos_right N (by omega))
    have hS' : (polyEnc [1 % q]).length + (polyEnc delta).length + (natEnc q).length + 1 + ((natEnc m).length + 1) ≤ 9 * (N * B) := by
      dsimp only [kroneckerStride] at hB_ge; omega
    linarith only [hAddC.2, hWadd, hm_NB, hB_NB, hS', hS4]
  have hAddInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q, m), ([1 % q], delta))).length ≤ 16 * (N * B) := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmExpOnePlus, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmExpArg1Mod (tmExpDelta M) a h1T hDlT (l := 2 * S + 8 * (N * B))
      (by dsimp only [q, j1, m, h, g, delta] at hInL h1L' hdeltaL hB_NB ⊢; omega)
    have hInT := pair_t tmExpArgQM _ a hQMT hP1 (l := 2 * S + 14 * (N * B))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, h, g, delta] at hInL hQML h1L' hdeltaL hB_NB ⊢; omega)
    have hAll := comp_t _ tmPolyAddModQ a hInT hAddT (l := 2 * S + 22 * (N * B))
      (by change (expArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q, m), ([1 % q], delta))).length +
            (polyEnc oneP).length + 1 ≤ _
          omega)
    linarith only [hAll, hU_jU, hNB_U, hB2_U, hS_U, hU0]
  · have hP1 := pair_s_flat tmExpArg1Mod (tmExpDelta M) a h1S hDlS (l := 2 * S + 8 * (N * B))
      (s := 460 * mulSpace M (2 * N * B) + 92 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, j1, m, h, g, delta] at hInL h1L' hdeltaL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInS := pair_s_flat tmExpArgQM _ a hQMS hP1 (l := 2 * S + 14 * (N * B))
      (s := 470 * mulSpace M (2 * N * B) + 95 * 10 ^ 7 * (N * B + S))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, h, g, delta] at hInL hQML h1L' hdeltaL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ tmPolyAddModQ a hInS hAddS (l := 2 * S + 22 * (N * B))
      (s := 500 * mulSpace M (2 * N * B) + 10 ^ 9 * (N * B + S))
      (by change (expArgEnc a).length + (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) ((q, m), ([1 % q], delta))).length +
            (polyEnc oneP).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpOnePlus

private lemma tmExpGNext_cost (M : MulSpec) (a : ExpArg) (hq : 1 ≤ a.1.1)
    {M_end B N S : ℕ}
    (hm_le : a.1.2.2 ≤ M_end) (h2j_le : 2 ^ a.1.2.1 ≤ M_end) (hg_le : a.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride a.1.1 M_end + maxNatEncLen a.2.1 + maxNatEncLen a.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expArgEnc a).length + B + 1 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpGNext M).timeOf a ≤ 2 * 10 ^ 24 * (a.1.2.1 + 1) * U ∧
    (tmExpGNext M).spaceOf a ≤ 600 * mulSpace M (2 * N * B) + 12 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := a.1.1; set j1 := a.1.2.1; set m := a.1.2.2; set h := a.2.1; set g := a.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  set oneP := polyAddModQ q m [1 % q] (polySubModQ q m h (polyFormalIntModQ q (m - 1) (polyMulModQ q m (polyDerivModQ q g) (newtonInvList q g j1))))
  set res := newtonExpStep q j1 m h g
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB2_U : N * B ^ 2 ≤ U := le_trans hNB2_NB3 hNB3_U
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 hNB2_U
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j1 + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expArgEnc a).length ≤ S := by omega
  have hgL : (polyEnc g).length ≤ S := by dsimp only [g]; rw [expArgEnc_length] at hInL; omega
  have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hBqM : kroneckerStride q m ≤ B := by dsimp only [kroneckerStride] at hB_ge ⊢; have := natEnc_length_mono hm_le; omega
  have hQML : (nat2Enc (q, m)).length ≤ 2 * B := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; dsimp only [kroneckerStride] at hB_ge; have := natEnc_length_mono hm_le; omega
  have honePL : (polyEnc oneP).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := oneP) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (polyAddModQ_mem_lt hq hc)))
    rw [polyAddModQ_length] at h1
    calc (polyEnc oneP).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hresL : (polyEnc res).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := res) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonExpStep_mem_lt hq hc)))
    rw [newtonExpStep_length] at h1
    calc (polyEnc res).length ≤ m * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hProjs := tmInvStProjs_cost a
  have hLS : (invStEnc a).length + 1 ≤ S := by change (expArgEnc a).length + 1 ≤ S; omega
  have hGT : tmExpArgG.timeOf a ≤ 400 * S := le_trans hProjs.2.2.2.2.1 (by omega)
  have hGS : tmExpArgG.spaceOf a ≤ 40 * S := le_trans hProjs.2.2.2.2.2 (by omega)
  have hHlp := tmExpArgHelpers_cost a
  have hQMT : tmExpArgQM.timeOf a ≤ 2000 * S := le_trans hHlp.1.1 (by omega)
  have hQMS : tmExpArgQM.spaceOf a ≤ 200 * S := le_trans hHlp.1.2 (by omega)
  have hOPC := tmExpOnePlus_cost M a hq hm_le h2j_le hg_le hB_ge hN_ge hS_ge
  have hOPT : (tmExpOnePlus M).timeOf a ≤ 2 * 10 ^ 23 * (j1 + 1) * U := hOPC.1
  have hOPS : (tmExpOnePlus M).spaceOf a ≤ 500 * mulSpace M (2 * N * B) + 10 ^ 9 * (N * B + S) := hOPC.2
  have hMulC := tmPolyMulModQ_cost M ((q, m), (g, oneP))
  have hNMul : max m (max g.length oneP.length) + 1 ≤ N := by rw [polyAddModQ_length]; omega
  have hNBMul : (max m (max g.length oneP.length) + 1) * kroneckerStride q m ≤ N * B := Nat.mul_le_mul hNMul hBqM
  have hMulT : (tmPolyMulModQ M).timeOf ((q, m), (g, oneP)) ≤ 10 ^ 13 * U := by
    dsimp only at hMulC
    have hMm : mulTimeBound M (2 * (max m (max g.length oneP.length) + 1) * kroneckerStride q m) ≤
        mulTimeBound M (2 * N * B) := mulTimeBound_mono M (by linarith)
    have hNB2m : (max m (max g.length oneP.length) + 1) * kroneckerStride q m ^ 2 ≤ N * B ^ 2 :=
      Nat.mul_le_mul hNMul (Nat.pow_le_pow_left hBqM 2)
    have hMleU : mulTimeBound M (2 * N * B) ≤ U := by dsimp only [U]; omega
    linarith only [hMulC.1, hMm, hNB2m, hgL, honePL, hBqM, hB_NB, hNB_U, hNB2_U, hS_U, hMleU]
  have hMulS : (tmPolyMulModQ M).spaceOf ((q, m), (g, oneP)) ≤ 20 * mulSpace M (2 * N * B) + 10 ^ 7 * (N * B + S) := by
    dsimp only at hMulC
    have hMm : mulSpace M (2 * (max m (max g.length oneP.length) + 1) * kroneckerStride q m) ≤
        mulSpace M (2 * N * B) := mulSpace_mono M (by linarith)
    linarith only [hMulC.2, hMm, hNBMul, hgL, honePL, hBqM, hB_NB, hMS0, hS4]
  have hMulInL : (invArgEnc ((q, m), (g, oneP))).length ≤ 4 * S + 10 * (N * B) := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), pairBitEnc_length polyEnc polyEnc]; dsimp only [Prod.fst, Prod.snd]; omega
  dsimp only [tmExpGNext, TM2Spec.weaken]
  constructor
  · have hP1 := pair_t tmExpArgG (tmExpOnePlus M) a hGT hOPT (l := 3 * S + 5 * (N * B))
      (by dsimp only [q, j1, m, h, g, oneP] at hInL hgL honePL ⊢; omega)
    have hInT := pair_t tmExpArgQM _ a hQMT hP1 (l := 5 * S + 10 * (N * B))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, h, g, oneP] at hInL hQML hgL honePL hB_NB ⊢; omega)
    have hAll := comp_t _ (tmPolyMulModQ M) a hInT hMulT (l := 6 * S + 16 * (N * B))
      (by change (expArgEnc a).length + (invArgEnc ((q, m), (g, oneP))).length + (polyEnc res).length + 1 ≤ _
          omega)
    linarith only [hAll, hU_jU, hNB_U, hS_U, hU0]
  · have hP1 := pair_s_flat tmExpArgG (tmExpOnePlus M) a hGS hOPS (l := 3 * S + 5 * (N * B))
      (s := 520 * mulSpace M (2 * N * B) + 105 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, j1, m, h, g, oneP] at hInL hgL honePL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInS := pair_s_flat tmExpArgQM _ a hQMS hP1 (l := 5 * S + 10 * (N * B))
      (s := 550 * mulSpace M (2 * N * B) + 11 * 10 ^ 8 * (N * B + S))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, j1, m, h, g, oneP] at hInL hQML hgL honePL hB_NB ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    exact comp_s_flat _ (tmPolyMulModQ M) a hInS hMulS (l := 6 * S + 16 * (N * B))
      (s := 600 * mulSpace M (2 * N * B) + 12 * 10 ^ 8 * (N * B + S))
      (by change (expArgEnc a).length + (invArgEnc ((q, m), (g, oneP))).length + (polyEnc res).length + 1 ≤ _
          omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpGNext

/-- Loop state for `tmNewtonExpLoop`: `((q, (rem, (j, mCur))), (h, g))`. -/
private abbrev ExpSt := (ℕ × (ℕ × (ℕ × ℕ))) × (List ℕ × List ℕ)
private abbrev expStEnc : ExpSt → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)

private lemma expStEnc_length (s : ExpSt) :
    (expStEnc s).length =
      4 * (natEnc s.1.1).length + 4 * (natEnc s.1.2.1).length +
      4 * (natEnc s.1.2.2.1).length + 2 * (natEnc s.1.2.2.2).length +
      2 * (polyEnc s.2.1).length + (polyEnc s.2.2).length + 16 := by
  simp only [expStEnc, pairBitEnc_length]; omega

private def expStepFn (s : ExpSt) : ExpSt ⊕ List ℕ :=
  if s.1.2.1 = 0 then Sum.inr s.2.2
  else if s.1.1 = 0 then Sum.inr s.2.2
  else
    let j1 := s.1.2.2.1 + 1
    let mNext := s.1.2.2.2 + s.1.2.2.2
    Sum.inl ((s.1.1, (s.1.2.1 - 1, (j1, mNext))), (s.2.1, newtonExpStep s.1.1 j1 mNext s.2.1 s.2.2))

private noncomputable def tmExpStQ : TM2Spec expStEnc natEnc (fun s => s.1.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc nat3Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpStRem : TM2Spec expStEnc natEnc (fun s => s.1.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
    (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) (TM2Spec.fst natEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpStJM : TM2Spec expStEnc nat2Enc (fun s => s.1.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
    (TM2Spec.comp (TM2Spec.snd natEnc nat3Enc) (TM2Spec.snd natEnc nat2Enc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpStJ : TM2Spec expStEnc natEnc (fun s => s.1.2.2.1) :=
  let mRaw := TM2Spec.comp tmExpStJM (TM2Spec.fst natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpStM : TM2Spec expStEnc natEnc (fun s => s.1.2.2.2) :=
  let mRaw := TM2Spec.comp tmExpStJM (TM2Spec.snd natEnc natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpStH : TM2Spec expStEnc polyEnc (fun s => s.2.1) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpStG : TM2Spec expStEnc polyEnc (fun s => s.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpStProjs_cost (s : ExpSt) :
    let L := (expStEnc s).length + 1
    (tmExpStQ.timeOf s ≤ 400 * L ∧ tmExpStQ.spaceOf s ≤ 80 * L) ∧
    (tmExpStRem.timeOf s ≤ 400 * L ∧ tmExpStRem.spaceOf s ≤ 80 * L) ∧
    (tmExpStJ.timeOf s ≤ 1000 * L ∧ tmExpStJ.spaceOf s ≤ 160 * L) ∧
    (tmExpStM.timeOf s ≤ 1000 * L ∧ tmExpStM.spaceOf s ≤ 160 * L) ∧
    (tmExpStH.timeOf s ≤ 400 * L ∧ tmExpStH.spaceOf s ≤ 80 * L) ∧
    (tmExpStG.timeOf s ≤ 400 * L ∧ tmExpStG.spaceOf s ≤ 80 * L) := by
  set L := (expStEnc s).length + 1
  have hL17 : 17 ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc) s).length + 1 = L := rfl
  have h1 : (pairBitEnc natEnc nat3Enc s.1).length ≤ L := by rw [pairBitEnc_length, nat3Enc_length]; dsimp only [L]; rw [expStEnc_length]; omega
  have h12 : (nat3Enc s.1.2).length ≤ L := by rw [nat3Enc_length]; dsimp only [L]; rw [expStEnc_length]; omega
  have h12p : (pairBitEnc natEnc nat2Enc s.1.2).length ≤ L := h12
  have h122 : (nat2Enc s.1.2.2).length ≤ L := by rw [nat2Enc_length]; dsimp only [L]; rw [expStEnc_length]; omega
  have h122p : (pairBitEnc natEnc natEnc s.1.2.2).length ≤ L := h122
  have h2 : (pairBitEnc polyEnc polyEnc s.2).length ≤ L := by rw [pairBitEnc_length]; dsimp only [L]; rw [expStEnc_length]; omega
  have hq : (natEnc s.1.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hr : (natEnc s.1.2.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hj : (natEnc s.1.2.2.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hm : (natEnc s.1.2.2.2).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hh : (polyEnc s.2.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hg : (polyEnc s.2.2).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hFT : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 16 * L := by simp only [tm2Spec_fst_timeOf]; omega
  have hFS : (TM2Spec.fst (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 10 * L := by simp only [tm2Spec_fst_spaceOf]; omega
  have hST : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 16 * L := by simp only [tm2Spec_snd_timeOf]; omega
  have hSS : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf]; omega
  have hS1T : (TM2Spec.snd natEnc nat3Enc).timeOf s.1 ≤ 16 * L := by simp only [tm2Spec_snd_timeOf]; omega
  have hS1S : (TM2Spec.snd natEnc nat3Enc).spaceOf s.1 ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf]; omega
  have hJMT : tmExpStJM.timeOf s ≤ 400 * L := by
    dsimp only [tmExpStJM, TM2Spec.weaken]
    have hsub := comp_t (TM2Spec.snd natEnc nat3Enc) (TM2Spec.snd natEnc nat2Enc) s.1 hS1T (t₂ := 16 * L)
      (by simp only [tm2Spec_snd_timeOf]; omega) (l := 4 * L) (by omega)
    exact le_trans (comp_t _ _ s hFT hsub (l := 4 * L) (by omega)) (by omega)
  have hJMS : tmExpStJM.spaceOf s ≤ 60 * L := by
    dsimp only [tmExpStJM, TM2Spec.weaken]
    have hsub := comp_s_flat (TM2Spec.snd natEnc nat3Enc) (TM2Spec.snd natEnc nat2Enc) s.1 hS1S (s₂ := 10 * L)
      (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 4 * L) (s := 25 * L) (by omega) (by omega) (by omega)
    exact comp_s_flat _ _ s hFS hsub (l := 4 * L) (s := 60 * L) (by omega) (by omega) (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmExpStQ, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.fst natEnc nat3Enc) s hFT (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 4 * L) (by omega)) (by omega)
  · dsimp only [tmExpStQ, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.fst natEnc nat3Enc) s hFS (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 4 * L) (s := 80 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmExpStRem, TM2Spec.weaken]
    have hsub := comp_t (TM2Spec.snd natEnc nat3Enc) (TM2Spec.fst natEnc nat2Enc) s.1 hS1T (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 4 * L) (by omega)
    exact le_trans (comp_t _ _ s hFT hsub (l := 4 * L) (by omega)) (by omega)
  · dsimp only [tmExpStRem, TM2Spec.weaken]
    have hsub := comp_s_flat (TM2Spec.snd natEnc nat3Enc) (TM2Spec.fst natEnc nat2Enc) s.1 hS1S (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 4 * L) (s := 30 * L) (by omega) (by omega) (by omega)
    exact comp_s_flat _ _ s hFS hsub (l := 4 * L) (s := 80 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmExpStJ, TM2Spec.weaken]
    exact le_trans (comp_t tmExpStJM (TM2Spec.fst natEnc natEnc) s hJMT (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 4 * L) (by omega)) (by omega)
  · dsimp only [tmExpStJ, TM2Spec.weaken]
    exact comp_s_flat tmExpStJM (TM2Spec.fst natEnc natEnc) s hJMS (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 4 * L) (s := 160 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmExpStM, TM2Spec.weaken]
    exact le_trans (comp_t tmExpStJM (TM2Spec.snd natEnc natEnc) s hJMT (t₂ := 16 * L) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 4 * L) (by omega)) (by omega)
  · dsimp only [tmExpStM, TM2Spec.weaken]
    exact comp_s_flat tmExpStJM (TM2Spec.snd natEnc natEnc) s hJMS (s₂ := 10 * L) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 4 * L) (s := 160 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmExpStH, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.fst polyEnc polyEnc) s hST (t₂ := 16 * L) (by simp only [tm2Spec_fst_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmExpStH, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.fst polyEnc polyEnc) s hSS (s₂ := 10 * L) (by simp only [tm2Spec_fst_spaceOf]; omega) (l := 3 * L) (s := 80 * L) (by omega) (by omega) (by omega)
  · dsimp only [tmExpStG, TM2Spec.weaken]
    exact le_trans (comp_t _ (TM2Spec.snd polyEnc polyEnc) s hST (t₂ := 16 * L) (by simp only [tm2Spec_snd_timeOf]; omega) (l := 3 * L) (by omega)) (by omega)
  · dsimp only [tmExpStG, TM2Spec.weaken]
    exact comp_s_flat _ (TM2Spec.snd polyEnc polyEnc) s hSS (s₂ := 10 * L) (by simp only [tm2Spec_snd_spaceOf]; omega) (l := 3 * L) (s := 80 * L) (by omega) (by omega) (by omega)

attribute [irreducible] tmExpStQ tmExpStRem tmExpStJM tmExpStJ tmExpStM tmExpStH tmExpStG

private noncomputable def tmExpJ1 : TM2Spec expStEnc natEnc (fun s => s.1.2.2.1 + 1) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpStJ (TM2Spec.const expStEnc natEnc 1)) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpMNext : TM2Spec expStEnc natEnc (fun s => s.1.2.2.2 + s.1.2.2.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpStM tmExpStM) tmNatAdd
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpRemDec : TM2Spec expStEnc natEnc (fun s => s.1.2.1 - 1) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair tmExpStRem (TM2Spec.const expStEnc natEnc 1)) tmNatSub
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpMetaHelpers_cost (s : ExpSt) :
    let L := (expStEnc s).length + 1
    (tmExpJ1.timeOf s ≤ 6000 * L ∧ tmExpJ1.spaceOf s ≤ 400 * L) ∧
    (tmExpMNext.timeOf s ≤ 10000 * L ∧ tmExpMNext.spaceOf s ≤ 400 * L) ∧
    (tmExpRemDec.timeOf s ≤ 6000 * L ∧ tmExpRemDec.spaceOf s ≤ 400 * L) := by
  set L := (expStEnc s).length + 1
  have hL17 : 17 ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hInL : (expStEnc s).length + 1 = L := rfl
  have hProjs := tmExpStProjs_cost s
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have hr : (natEnc s.1.2.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hj : (natEnc s.1.2.2.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hm : (natEnc s.1.2.2.2).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hj1 : (natEnc (s.1.2.2.1 + 1)).length ≤ L + 1 := le_trans (natEnc_length_succ_le _) (by omega)
  have hm2 : (natEnc (s.1.2.2.2 + s.1.2.2.2)).length ≤ L + 1 := le_trans (natEnc_length_add_le _ _) (by omega)
  have hr1 : (natEnc (s.1.2.1 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) hr
  have hCT : (TM2Spec.const expStEnc natEnc 1).timeOf s ≤ 10 * L := by simp only [tm2Spec_const_timeOf]; dsimp only [L]; omega
  have hCS : (TM2Spec.const expStEnc natEnc 1).spaceOf s ≤ 10 * L := by simp only [tm2Spec_const_spaceOf, h1L]; dsimp only [L]; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmExpJ1, TM2Spec.weaken]
    have hp := pair_t tmExpStJ (TM2Spec.const expStEnc natEnc 1) s hProjs.2.2.1.1 hCT (l := 4 * L) (by rw [h1L]; dsimp only [L]; omega)
    have ha := comp_t _ tmNatAdd s hp (tmNatAdd_timeOf_le (s.1.2.2.1, 1)) (l := 6 * L)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [L] at hj hj1 ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at ha; rw [h1L] at ha; omega
  · dsimp only [tmExpJ1, TM2Spec.weaken]
    have hp := pair_s_flat tmExpStJ (TM2Spec.const expStEnc natEnc 1) s hProjs.2.2.1.2 hCS (l := 4 * L) (s := 200 * L)
      (by rw [h1L]; dsimp only [L]; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatAdd s hp (tmNatAdd_spaceOf_le (s.1.2.2.1, 1)) (l := 6 * L) (s := 400 * L)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [L] at hj hj1 ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)
  · dsimp only [tmExpMNext, TM2Spec.weaken]
    have hp := pair_t tmExpStM tmExpStM s hProjs.2.2.2.1.1 hProjs.2.2.2.1.1 (l := 4 * L) (by dsimp only [L]; omega)
    have ha := comp_t _ tmNatAdd s hp (tmNatAdd_timeOf_le (s.1.2.2.2, s.1.2.2.2)) (l := 6 * L)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, L] at hm hm2 ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at ha; omega
  · dsimp only [tmExpMNext, TM2Spec.weaken]
    have hp := pair_s_flat tmExpStM tmExpStM s hProjs.2.2.2.1.2 hProjs.2.2.2.1.2 (l := 4 * L) (s := 200 * L)
      (by dsimp only [L]; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatAdd s hp (tmNatAdd_spaceOf_le (s.1.2.2.2, s.1.2.2.2)) (l := 6 * L) (s := 400 * L)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, L] at hm hm2 ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; omega)
  · dsimp only [tmExpRemDec, TM2Spec.weaken]
    have hp := pair_t tmExpStRem (TM2Spec.const expStEnc natEnc 1) s hProjs.2.1.1 hCT (l := 4 * L) (by rw [h1L]; dsimp only [L]; omega)
    have ha := comp_t _ tmNatSub s hp (tmNatSub_timeOf_le (s.1.2.1, 1)) (l := 6 * L)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [L] at hr hr1 ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at ha; rw [h1L] at ha; omega
  · dsimp only [tmExpRemDec, TM2Spec.weaken]
    have hp := pair_s_flat tmExpStRem (TM2Spec.const expStEnc natEnc 1) s hProjs.2.1.2 hCS (l := 4 * L) (s := 200 * L)
      (by rw [h1L]; dsimp only [L]; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatSub s hp (tmNatSub_spaceOf_le (s.1.2.1, 1)) (l := 6 * L) (s := 400 * L)
      (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [L] at hr hr1 ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [h1L]; omega)

attribute [irreducible] tmExpJ1 tmExpMNext tmExpRemDec

private noncomputable def tmExpToArg :
    TM2Spec expStEnc expArgEnc (fun s => ((s.1.1, (s.1.2.2.1 + 1, s.1.2.2.2 + s.1.2.2.2)), s.2)) :=
  let mRaw := TM2Spec.pair (TM2Spec.pair tmExpStQ (TM2Spec.pair tmExpJ1 tmExpMNext))
    (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpNextMeta :
    TM2Spec expStEnc (pairBitEnc natEnc nat3Enc)
      (fun s => (s.1.1, (s.1.2.1 - 1, (s.1.2.2.1 + 1, s.1.2.2.2 + s.1.2.2.2)))) :=
  let mRaw := TM2Spec.pair tmExpStQ (TM2Spec.pair tmExpRemDec (TM2Spec.pair tmExpJ1 tmExpMNext))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpToArg_NextMeta_cost (s : ExpSt) :
    let L := (expStEnc s).length + 1
    (tmExpToArg.timeOf s ≤ 200000 * L ∧ tmExpToArg.spaceOf s ≤ 1600 * L) ∧
    (tmExpNextMeta.timeOf s ≤ 200000 * L ∧ tmExpNextMeta.spaceOf s ≤ 1600 * L) := by
  set L := (expStEnc s).length + 1
  have hL17 : 17 ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hInL : (pairBitEnc (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc) s).length + 1 = L := rfl
  have hProjs := tmExpStProjs_cost s
  have hMeta := tmExpMetaHelpers_cost s
  have hq : (natEnc s.1.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hr1 : (natEnc (s.1.2.1 - 1)).length ≤ L := le_trans (natEnc_length_sub_le _ _) (by dsimp only [L]; rw [expStEnc_length]; omega)
  have hj1 : (natEnc (s.1.2.2.1 + 1)).length ≤ L + 1 := le_trans (natEnc_length_succ_le _) (by dsimp only [L]; rw [expStEnc_length]; omega)
  have hm2 : (natEnc (s.1.2.2.2 + s.1.2.2.2)).length ≤ L + 1 := le_trans (natEnc_length_add_le _ _) (by dsimp only [L]; rw [expStEnc_length]; omega)
  have h1 : (pairBitEnc natEnc nat3Enc s.1).length ≤ L := by rw [pairBitEnc_length, nat3Enc_length]; dsimp only [L]; rw [expStEnc_length]; omega
  have h2 : (pairBitEnc polyEnc polyEnc s.2).length ≤ L := by rw [pairBitEnc_length]; dsimp only [L]; rw [expStEnc_length]; omega
  have hST : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)).timeOf s ≤ 16 * L := by simp only [tm2Spec_snd_timeOf]; omega
  have hSS : (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)).spaceOf s ≤ 10 * L := by simp only [tm2Spec_snd_spaceOf]; omega
  constructor
  · dsimp only [tmExpToArg, TM2Spec.weaken]
    constructor
    · have h1 := pair_t tmExpJ1 tmExpMNext s hMeta.1.1 hMeta.2.1.1 (l := 5 * L) (by dsimp only [L]; omega)
      have h2' := pair_t tmExpStQ _ s hProjs.1.1 h1 (l := 8 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, L] at hq hj1 hm2 ⊢; omega)
      have h3 := pair_t _ (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) s h2' hST (l := 12 * L)
        (by rw [pairBitEnc_length natEnc nat2Enc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, L] at hq hj1 hm2 h2 ⊢; omega)
      exact le_trans h3 (by omega)
    · have h1 := pair_s_flat tmExpJ1 tmExpMNext s hMeta.1.2 hMeta.2.1.2 (l := 5 * L) (s := 600 * L) (by dsimp only [L]; omega) (by omega) (by omega)
      have h2' := pair_s_flat tmExpStQ _ s hProjs.1.2 h1 (l := 8 * L) (s := 1000 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, L] at hq hj1 hm2 ⊢; omega) (by omega) (by omega)
      exact pair_s_flat _ (TM2Spec.snd (pairBitEnc natEnc nat3Enc) (pairBitEnc polyEnc polyEnc)) s h2' hSS (l := 12 * L) (s := 1600 * L)
        (by rw [pairBitEnc_length natEnc nat2Enc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, L] at hq hj1 hm2 h2 ⊢; omega) (by omega) (by omega)
  · dsimp only [tmExpNextMeta, TM2Spec.weaken]
    constructor
    · have h1 := pair_t tmExpJ1 tmExpMNext s hMeta.1.1 hMeta.2.1.1 (l := 5 * L) (by dsimp only [L]; omega)
      have h2' := pair_t tmExpRemDec _ s hMeta.2.2.1 h1 (l := 8 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, L] at hr1 hj1 hm2 ⊢; omega)
      have h3 := pair_t tmExpStQ _ s hProjs.1.1 h2' (l := 12 * L)
        (by rw [pairBitEnc_length natEnc nat2Enc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, L] at hq hr1 hj1 hm2 ⊢; omega)
      exact le_trans h3 (by omega)
    · have h1 := pair_s_flat tmExpJ1 tmExpMNext s hMeta.1.2 hMeta.2.1.2 (l := 5 * L) (s := 600 * L) (by dsimp only [L]; omega) (by omega) (by omega)
      have h2' := pair_s_flat tmExpRemDec _ s hMeta.2.2.2 h1 (l := 8 * L) (s := 1000 * L)
        (by rw [pairBitEnc_length natEnc natEnc]; dsimp only [Prod.fst, Prod.snd, L] at hr1 hj1 hm2 ⊢; omega) (by omega) (by omega)
      exact pair_s_flat tmExpStQ _ s hProjs.1.2 h2' (l := 12 * L) (s := 1600 * L)
        (by rw [pairBitEnc_length natEnc nat2Enc, nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, L] at hq hr1 hj1 hm2 ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmExpToArg tmExpNextMeta

private noncomputable def tmExpCont (M : MulSpec) :
    TM2Spec expStEnc (sumBitEnc expStEnc polyEnc)
      (fun s => Sum.inl ((s.1.1, (s.1.2.1 - 1, (s.1.2.2.1 + 1, s.1.2.2.2 + s.1.2.2.2))),
        (s.2.1, newtonExpStep s.1.1 (s.1.2.2.1 + 1) (s.1.2.2.2 + s.1.2.2.2) s.2.1 s.2.2))) :=
  let mGNext := TM2Spec.comp tmExpToArg (tmExpGNext M)
  let mSt := TM2Spec.pair tmExpNextMeta (TM2Spec.pair tmExpStH mGNext)
  let mRaw := TM2Spec.comp mSt (tmInl expStEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpRetG : TM2Spec expStEnc (sumBitEnc expStEnc polyEnc) (fun s => Sum.inr s.2.2) :=
  let mRaw := TM2Spec.comp tmExpStG (tmInr expStEnc polyEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpIsRemZero : TM2Spec expStEnc boolBitEnc (fun s => decide (s.1.2.1 = 0)) :=
  let mRaw := TM2Spec.comp tmExpStRem tmNatIsZeroLocal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private noncomputable def tmExpIsQZero : TM2Spec expStEnc boolBitEnc (fun s => decide (s.1.1 = 0)) :=
  let mRaw := TM2Spec.comp tmExpStQ tmNatIsZeroLocal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpGuards_cost (s : ExpSt) :
    let L := (expStEnc s).length + 1
    (tmExpRetG.timeOf s ≤ 1200 * L ∧ tmExpRetG.spaceOf s ≤ 160 * L) ∧
    (tmExpIsRemZero.timeOf s ≤ 2500 * L ∧ tmExpIsRemZero.spaceOf s ≤ 250 * L) ∧
    (tmExpIsQZero.timeOf s ≤ 2500 * L ∧ tmExpIsQZero.spaceOf s ≤ 250 * L) := by
  dsimp only
  set L := (expStEnc s).length + 1
  have hL17 : 17 ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hInL : (expStEnc s).length + 1 = L := rfl
  have hProjs := tmExpStProjs_cost s
  have hq : (natEnc s.1.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hr : (natEnc s.1.2.1).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hg : (polyEnc s.2.2).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [tmExpRetG, TM2Spec.weaken]
    have h := comp_t tmExpStG (tmInr expStEnc polyEnc) s hProjs.2.2.2.2.2.1 (tmInr_timeOf_le expStEnc polyEnc s.2.2)
      (l := 4 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hg ⊢; omega)
    omega
  · dsimp only [tmExpRetG, TM2Spec.weaken]
    exact comp_s_flat tmExpStG (tmInr expStEnc polyEnc) s hProjs.2.2.2.2.2.2 (tmInr_spaceOf_le expStEnc polyEnc s.2.2)
      (l := 4 * L) (s := 160 * L) (by simp only [sumBitEnc, List.length_cons]; dsimp only [L] at hg ⊢; omega) (by omega) (by omega)
  · dsimp only [tmExpIsRemZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.2.1
    have h := comp_t tmExpStRem tmNatIsZeroLocal s hProjs.2.1.1 hz.1 (l := 3 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hr ⊢; omega)
    omega
  · dsimp only [tmExpIsRemZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.2.1
    exact comp_s_flat tmExpStRem tmNatIsZeroLocal s hProjs.2.1.2 hz.2 (l := 3 * L) (s := 250 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hr ⊢; omega) (by omega) (by omega)
  · dsimp only [tmExpIsQZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.1
    have h := comp_t tmExpStQ tmNatIsZeroLocal s hProjs.1.1 hz.1 (l := 3 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hq ⊢; omega)
    omega
  · dsimp only [tmExpIsQZero, TM2Spec.weaken]
    have hz := tmNatIsZeroLocal_cost s.1.1
    exact comp_s_flat tmExpStQ tmNatIsZeroLocal s hProjs.1.2 hz.2 (l := 3 * L) (s := 250 * L)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [L] at hq ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmExpRetG tmExpIsRemZero tmExpIsQZero

private lemma tmExpCont_cost (M : MulSpec) (s : ExpSt) (hq : 1 ≤ s.1.1)
    {M_end B N S : ℕ}
    (hm_le : s.1.2.2.2 + s.1.2.2.2 ≤ M_end) (h2j_le : 2 ^ (s.1.2.2.1 + 1) ≤ M_end) (hg_le : s.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride s.1.1 M_end + maxNatEncLen s.2.1 + maxNatEncLen s.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expStEnc s).length + 2 * B + 4 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpCont M).timeOf s ≤ 4 * 10 ^ 25 * (s.1.2.2.1 + 2) * U ∧
    (tmExpCont M).spaceOf s ≤ 700 * mulSpace M (2 * N * B) + 15 * 10 ^ 8 * (N * B + S) := by
  dsimp only
  set q := s.1.1; set rem := s.1.2.1; set j := s.1.2.2.1; set mCur := s.1.2.2.2
  set j1 := j + 1; set mNext := mCur + mCur; set h := s.2.1; set g := s.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  set a : ExpArg := ((q, (j1, mNext)), s.2)
  set gNext := newtonExpStep q j1 mNext h g
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 (le_trans hNB2_NB3 hNB3_U)
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j + 2) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expStEnc s).length ≤ S := by omega
  have hhL : (polyEnc h).length ≤ S := by dsimp only [h]; rw [expStEnc_length] at hInL; omega
  have hj1L : (natEnc j1).length ≤ (natEnc j).length + 1 := natEnc_length_succ_le j
  have hmNL : (natEnc mNext).length ≤ (natEnc mCur).length + 1 := by simpa using natEnc_length_add_le mCur mCur
  have hr1L : (natEnc (rem - 1)).length ≤ (natEnc rem).length := natEnc_length_sub_le rem 1
  have hArgL : (expArgEnc a).length ≤ (expStEnc s).length + 6 := by
    rw [expArgEnc_length, expStEnc_length]; dsimp only [a, Prod.fst, Prod.snd, q, j, mCur, j1, mNext, h, g] at hj1L hmNL ⊢; omega
  have hArgS : (expArgEnc a).length + B + 1 ≤ S := by omega
  have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
  have hGNL : (polyEnc gNext).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := gNext) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonExpStep_mem_lt hq hc)))
    rw [newtonExpStep_length] at h1
    calc (polyEnc gNext).length ≤ mNext * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
      _ = 4 * (N * B) := by ring
  have hNextMetaL : (pairBitEnc natEnc nat3Enc (q, (rem - 1, (j1, mNext)))).length ≤ S + 6 := by
    rw [pairBitEnc_length, nat3Enc_length]; rw [expStEnc_length] at hInL
    dsimp only [Prod.fst, Prod.snd, q, rem, j, mCur, j1, mNext] at hInL hj1L hmNL hr1L ⊢; omega
  have hNextStL : (expStEnc ((q, (rem - 1, (j1, mNext))), (h, gNext))).length ≤ 4 * S + 4 * (N * B) := by
    rw [expStEnc_length]; rw [expStEnc_length] at hInL
    dsimp only [Prod.fst, Prod.snd, q, rem, j, mCur, j1, mNext, h] at hInL hj1L hmNL hr1L hGNL ⊢; omega
  have hProjs := tmExpStProjs_cost s
  have hTo := tmExpToArg_NextMeta_cost s
  have hHT : tmExpStH.timeOf s ≤ 400 * S := le_trans hProjs.2.2.2.2.1.1 (by omega)
  have hHS : tmExpStH.spaceOf s ≤ 80 * S := le_trans hProjs.2.2.2.2.1.2 (by omega)
  have hToT : tmExpToArg.timeOf s ≤ 200000 * S := le_trans hTo.1.1 (by omega)
  have hToS : tmExpToArg.spaceOf s ≤ 1600 * S := le_trans hTo.1.2 (by omega)
  have hNMT : tmExpNextMeta.timeOf s ≤ 200000 * S := le_trans hTo.2.1 (by omega)
  have hNMS : tmExpNextMeta.spaceOf s ≤ 1600 * S := le_trans hTo.2.2 (by omega)
  have hGNC := tmExpGNext_cost M a hq hm_le h2j_le hg_le hB_ge hN_ge hArgS
  have hGNT : (tmExpGNext M).timeOf a ≤ 2 * 10 ^ 24 * (j + 2) * U := hGNC.1
  have hGNS : (tmExpGNext M).spaceOf a ≤ 600 * mulSpace M (2 * N * B) + 12 * 10 ^ 8 * (N * B + S) := hGNC.2
  dsimp only [tmExpCont, TM2Spec.weaken]
  constructor
  · have hC1 := comp_t tmExpToArg (tmExpGNext M) s hToT hGNT (l := 3 * S + 5 * (N * B))
      (by dsimp only [q, j, mCur, j1, mNext, h, g, a, gNext] at hInL hArgL hGNL ⊢; omega)
    have hP1 := pair_t tmExpStH _ s hHT hC1 (l := 3 * S + 5 * (N * B))
      (by dsimp only [q, j, mCur, j1, mNext, h, g, gNext] at hInL hhL hGNL ⊢; omega)
    have hP2 := pair_t tmExpNextMeta _ s hNMT hP1 (l := 6 * S + 6 * (N * B))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, rem, j, mCur, j1, mNext, h, g, gNext] at hInL hNextMetaL hhL hGNL ⊢; omega)
    have hInlT := tmInl_timeOf_le expStEnc polyEnc ((q, (rem - 1, (j1, mNext))), (h, gNext))
    have hAll := comp_t _ (tmInl expStEnc polyEnc) s hP2 hInlT (l := 10 * S + 10 * (N * B))
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [q, rem, j, mCur, j1, mNext, h, g, gNext] at hInL hNextStL ⊢; omega)
    exact le_trans hAll (by linarith only [hNextStL, hU_jU, hNB_U, hS_U, hS4, hU0])
  · have hC1 := comp_s_flat tmExpToArg (tmExpGNext M) s hToS hGNS (l := 3 * S + 5 * (N * B))
      (s := 620 * mulSpace M (2 * N * B) + 125 * 10 ^ 7 * (N * B + S))
      (by dsimp only [q, j, mCur, j1, mNext, h, g, a, gNext] at hInL hArgL hGNL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hP1 := pair_s_flat tmExpStH _ s hHS hC1 (l := 3 * S + 5 * (N * B))
      (s := 640 * mulSpace M (2 * N * B) + 13 * 10 ^ 8 * (N * B + S))
      (by dsimp only [q, j, mCur, j1, mNext, h, g, gNext] at hInL hhL hGNL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hP2 := pair_s_flat tmExpNextMeta _ s hNMS hP1 (l := 6 * S + 6 * (N * B))
      (s := 660 * mulSpace M (2 * N * B) + 14 * 10 ^ 8 * (N * B + S))
      (by rw [pairBitEnc_length polyEnc polyEnc]; dsimp only [q, rem, j, mCur, j1, mNext, h, g, gNext] at hInL hNextMetaL hhL hGNL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hInlS := tmInl_spaceOf_le expStEnc polyEnc ((q, (rem - 1, (j1, mNext))), (h, gNext))
    exact comp_s_flat _ (tmInl expStEnc polyEnc) s hP2 hInlS (l := 10 * S + 10 * (N * B))
      (s := 700 * mulSpace M (2 * N * B) + 15 * 10 ^ 8 * (N * B + S))
      (by simp only [sumBitEnc, List.length_cons]; dsimp only [q, rem, j, mCur, j1, mNext, h, g, gNext] at hInL hNextStL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hNextStL, hMS0, hB_NB, hS4])

attribute [irreducible] tmExpCont

private noncomputable def tmExpStep (M : MulSpec) :
    TM2Spec expStEnc (sumBitEnc expStEnc polyEnc) expStepFn :=
  let mInner := TM2Spec.cond tmExpIsQZero tmExpRetG (tmExpCont M)
  let mRaw := TM2Spec.cond tmExpIsRemZero tmExpRetG mInner
  mRaw.weaken (fun s => by
    simp [expStepFn])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmExpStep_cost_zero (M : MulSpec) (s : ExpSt) (hr0 : s.1.2.1 = 0) :
    let L := (expStEnc s).length + 1
    (tmExpStep M).timeOf s ≤ 40000 * L ∧
    (tmExpStep M).spaceOf s ≤ 3000 * L := by
  dsimp only
  set L := (expStEnc s).length + 1
  have hL17 : 17 ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  have hGuards := tmExpGuards_cost s
  have hRetT : tmExpRetG.timeOf s ≤ 1200 * L := hGuards.1.1
  have hRetS : tmExpRetG.spaceOf s ≤ 160 * L := hGuards.1.2
  have hRemT : tmExpIsRemZero.timeOf s ≤ 2500 * L := hGuards.2.1.1
  have hRemS : tmExpIsRemZero.spaceOf s ≤ 250 * L := hGuards.2.1.2
  have hg : (polyEnc s.2.2).length ≤ L := by dsimp only [L]; rw [expStEnc_length]; omega
  dsimp only [tmExpStep, TM2Spec.weaken]
  constructor
  · have hAll := cond_t tmExpIsRemZero tmExpRetG (TM2Spec.cond tmExpIsQZero tmExpRetG (tmExpCont M)) s hRemT (t1 := 1200 * L)
      (by simp only [hr0, decide_true, ↓reduceIte]; exact hRetT)
      (l := 3 * L) (by simp only [hr0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [L] at hg ⊢; omega)
    exact le_trans hAll (by omega)
  · exact le_trans (cond_s_flat tmExpIsRemZero tmExpRetG (TM2Spec.cond tmExpIsQZero tmExpRetG (tmExpCont M)) s hRemS (sb := 160 * L)
      (by simp only [hr0, decide_true, ↓reduceIte]; exact hRetS)
      (l := 3 * L) (s := 3000 * L)
      (by simp only [hr0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; dsimp only [L] at hg ⊢; omega)
      (by omega) (by omega)) le_rfl

private lemma tmExpStep_cost (M : MulSpec) (s : ExpSt)
    {M_end B N S : ℕ}
    (hm_le : s.1.2.2.2 + s.1.2.2.2 ≤ M_end) (h2j_le : 2 ^ (s.1.2.2.1 + 1) ≤ M_end) (hg_le : s.2.2.length ≤ M_end)
    (hB_ge : kroneckerStride s.1.1 M_end + maxNatEncLen s.2.1 + maxNatEncLen s.2.2 ≤ B)
    (hN_ge : M_end + 1 ≤ N)
    (hS_ge : (expStEnc s).length + 2 * B + 4 ≤ S) :
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmExpStep M).timeOf s ≤ 2 * 10 ^ 26 * (s.1.2.2.1 + 2) * U ∧
    (tmExpStep M).spaceOf s ≤ 800 * mulSpace M (2 * N * B) + 2 * 10 ^ 9 * (N * B + S) := by
  dsimp only
  set q := s.1.1; set rem := s.1.2.1; set j := s.1.2.2.1; set mCur := s.1.2.2.2
  set j1 := j + 1; set mNext := mCur + mCur; set h := s.2.1; set g := s.2.2
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  have hB4 : 4 ≤ B := by
    have : 4 ≤ kroneckerStride q M_end := by dsimp only [kroneckerStride]; omega
    omega
  have hN1 : 1 ≤ N := by omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
  have hS4 : 4 ≤ S := by omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 (le_trans hNB2_NB3 hNB3_U)
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hU_jU : U ≤ (j + 2) * U := Nat.le_mul_of_pos_left U (by omega)
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hInL : (expStEnc s).length ≤ S := by omega
  have hGuards := tmExpGuards_cost s
  have hRetT : tmExpRetG.timeOf s ≤ 1200 * S := le_trans hGuards.1.1 (by omega)
  have hRetS : tmExpRetG.spaceOf s ≤ 160 * S := le_trans hGuards.1.2 (by omega)
  have hRemT : tmExpIsRemZero.timeOf s ≤ 2500 * S := le_trans hGuards.2.1.1 (by omega)
  have hRemS : tmExpIsRemZero.spaceOf s ≤ 250 * S := le_trans hGuards.2.1.2 (by omega)
  have hQT : tmExpIsQZero.timeOf s ≤ 2500 * S := le_trans hGuards.2.2.1 (by omega)
  have hQS : tmExpIsQZero.spaceOf s ≤ 250 * S := le_trans hGuards.2.2.2 (by omega)
  have hInnerOutL : (sumBitEnc expStEnc polyEnc
      (if decide (q = 0) = true then Sum.inr g
       else Sum.inl ((q, (rem - 1, (j1, mNext))), (h, newtonExpStep q j1 mNext h g)))).length ≤ 5 * S + 4 * (N * B) := by
    by_cases hq0 : q = 0
    · simp only [hq0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]
      rw [expStEnc_length] at hInL; dsimp only [g] at hInL ⊢; omega
    · have hq1 : 1 ≤ q := by omega
      simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
      rw [expStEnc_length]
      have hqB4 : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [kroneckerStride] at hB_ge; omega
      have hGNL : (polyEnc (newtonExpStep q j1 mNext h g)).length ≤ 4 * (N * B) := by
        have h1 := listBitEnc_length_le_mul natEnc (xs := newtonExpStep q j1 mNext h g) (W := (natEnc q).length)
          (fun c hc => natEnc_length_mono (le_of_lt (newtonExpStep_mem_lt hq1 hc)))
        rw [newtonExpStep_length] at h1
        calc _ ≤ mNext * (2 * (natEnc q).length + 2) := h1
          _ ≤ N * (4 * B) := Nat.mul_le_mul (by omega) hqB4
          _ = 4 * (N * B) := by ring
      have hsub := natEnc_length_sub_le rem 1
      have hsucc := natEnc_length_succ_le j
      have hadd := natEnc_length_add_le mCur mCur
      rw [expStEnc_length] at hInL
      dsimp only [q, rem, j, mCur, j1, mNext, h, g] at hInL hGNL hsub hsucc hadd ⊢; omega
  have hOuterOutL : (sumBitEnc expStEnc polyEnc
      (if decide (rem = 0) = true then Sum.inr g
       else if decide (q = 0) = true then Sum.inr g
       else Sum.inl ((q, (rem - 1, (j1, mNext))), (h, newtonExpStep q j1 mNext h g)))).length ≤ 5 * S + 4 * (N * B) := by
    by_cases hr0 : rem = 0
    · simp only [hr0, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; rw [expStEnc_length] at hInL; dsimp only [g] at hInL ⊢; omega
    · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hInnerOutL
  dsimp only [tmExpStep, TM2Spec.weaken]
  constructor
  · have hInBrT : (if decide (q = 0) = true then tmExpRetG.timeOf s else (tmExpCont M).timeOf s) ≤
        4 * 10 ^ 25 * (j + 2) * U := by
      by_cases hq0 : q = 0
      · simp only [hq0, decide_true, ↓reduceIte]; linarith only [hRetT, hU_jU, hS_U, hU0]
      · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (tmExpCont_cost M s (by omega) hm_le h2j_le hg_le hB_ge hN_ge hS_ge).1
    have hInnerT := cond_t tmExpIsQZero tmExpRetG (tmExpCont M) s hQT hInBrT (l := 7 * S + 4 * (N * B))
      (by dsimp only [q, rem, j, mCur, j1, mNext, h, g] at hInL hInnerOutL ⊢; omega)
    have hOutBrT : (if decide (rem = 0) = true then tmExpRetG.timeOf s
        else (TM2Spec.cond tmExpIsQZero tmExpRetG (tmExpCont M)).timeOf s) ≤
        9 * 10 ^ 25 * (j + 2) * U := by
      by_cases hr0 : rem = 0
      · simp only [hr0, decide_true, ↓reduceIte]; linarith only [hRetT, hU_jU, hS_U, hU0]
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith only [hInnerT, hU_jU, hNB_U, hS_U, hU0]
    have hAll := cond_t tmExpIsRemZero tmExpRetG _ s hRemT hOutBrT (l := 7 * S + 4 * (N * B))
      (by dsimp only [q, rem, j, mCur, j1, mNext, h, g] at hInL hOuterOutL ⊢; omega)
    linarith only [hAll, hU_jU, hNB_U, hS_U, hU0]
  · have hInBrS : (if decide (q = 0) = true then tmExpRetG.spaceOf s else (tmExpCont M).spaceOf s) ≤
        700 * mulSpace M (2 * N * B) + 15 * 10 ^ 8 * (N * B + S) := by
      by_cases hq0 : q = 0
      · simp only [hq0, decide_true, ↓reduceIte]; linarith only [hRetS, hMS0, hB_NB, hS4]
      · simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (tmExpCont_cost M s (by omega) hm_le h2j_le hg_le hB_ge hN_ge hS_ge).2
    have hInnerS := cond_s_flat tmExpIsQZero tmExpRetG (tmExpCont M) s hQS hInBrS
      (l := 7 * S + 4 * (N * B)) (s := 750 * mulSpace M (2 * N * B) + 18 * 10 ^ 8 * (N * B + S))
      (by dsimp only [q, rem, j, mCur, j1, mNext, h, g] at hInL hInnerOutL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])
    have hOutBrS : (if decide (rem = 0) = true then tmExpRetG.spaceOf s
        else (TM2Spec.cond tmExpIsQZero tmExpRetG (tmExpCont M)).spaceOf s) ≤
        750 * mulSpace M (2 * N * B) + 18 * 10 ^ 8 * (N * B + S) := by
      by_cases hr0 : rem = 0
      · simp only [hr0, decide_true, ↓reduceIte]; linarith only [hRetS, hMS0, hB_NB, hS4]
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hInnerS
    exact cond_s_flat tmExpIsRemZero tmExpRetG _ s hRemS hOutBrS
      (l := 7 * S + 4 * (N * B)) (s := 800 * mulSpace M (2 * N * B) + 2 * 10 ^ 9 * (N * B + S))
      (by dsimp only [q, rem, j, mCur, j1, mNext, h, g] at hInL hOuterOutL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS4]) (by linarith only [hMS0, hB_NB, hS4])

attribute [irreducible] tmExpStep

private noncomputable def tmNewtonExpLoop (M : MulSpec) :
    TM2Spec expStEnc polyEnc (fun s => newtonExpAux s.1.1 s.2.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.2) :=
  tmLoopBounded (fun s => newtonExpAux s.1.1 s.2.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.2) (tmExpStep M)
    (fun s =>
      let M_end := max (max (s.1.2.2.2 * 2 ^ s.1.2.1) (2 ^ (s.1.2.2.1 + s.1.2.1))) s.2.2.length
      let B := kroneckerStride s.1.1 M_end + maxNatEncLen s.2.1 + max (natEnc s.1.1).length (maxNatEncLen s.2.2)
      let N := M_end + 1
      let S := 8 * ((polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc (s.1.2.2.1 + s.1.2.1)).length) + 4 * (N * B) + 64
      let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
      (s.1.2.1 + 1) * (5 * 10 ^ 26 * (s.1.2.2.1 + s.1.2.1 + 2) * U))
    (fun s =>
      let M_end := max (max (s.1.2.2.2 * 2 ^ s.1.2.1) (2 ^ (s.1.2.2.1 + s.1.2.1))) s.2.2.length
      let B := kroneckerStride s.1.1 M_end + maxNatEncLen s.2.1 + max (natEnc s.1.1).length (maxNatEncLen s.2.2)
      let N := M_end + 1
      let S := 8 * ((polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc (s.1.2.2.1 + s.1.2.1)).length) + 4 * (N * B) + 64
      800 * mulSpace M (2 * N * B) + 2 * 10 ^ 9 * (N * B + S))
    (fun s => by
      set M_end := max (max (s.1.2.2.2 * 2 ^ s.1.2.1) (2 ^ (s.1.2.2.1 + s.1.2.1))) s.2.2.length
      set B := kroneckerStride s.1.1 M_end + maxNatEncLen s.2.1 + max (natEnc s.1.1).length (maxNatEncLen s.2.2)
      set N := M_end + 1
      set S0 := (polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc (s.1.2.2.1 + s.1.2.1)).length
      set S := 8 * S0 + 4 * (N * B) + 64
      set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
      set stepT := 5 * 10 ^ 26 * (s.1.2.2.1 + s.1.2.1 + 2) * U
      set stepS := 800 * mulSpace M (2 * N * B) + 2 * 10 ^ 9 * (N * B + S)
      have hB4 : 4 ≤ B := by
        have : 4 ≤ kroneckerStride s.1.1 M_end := by dsimp only [kroneckerStride]; omega
        omega
      have hN1 : 1 ≤ N := by dsimp only [N]; omega
      have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B hN1
      have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ≤ B ^ 2)
      have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB4] : B ^ 2 ≤ B ^ 3)
      have hS4 : 4 ≤ S := by dsimp only [S]; omega
      have hU0 : 0 ≤ U := Nat.zero_le _
      have hNB3_U : N * B ^ 3 ≤ U := by
        have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
        dsimp only [U]; omega
      have hNB_U : N * B ≤ U := le_trans hNB_NB2 (le_trans hNB2_NB3 hNB3_U)
      have hS_U : S ≤ U := by dsimp only [U]; omega
      have hU_kU : U ≤ (s.1.2.2.1 + s.1.2.1 + 2) * U := Nat.le_mul_of_pos_left U (by omega)
      have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
      let Inv : ExpSt → Prop := fun x =>
        x.1.1 = s.1.1 ∧ x.2.1 = s.2.1 ∧ x.1.2.1 ≤ s.1.2.1 ∧
        x.1.2.2.1 + x.1.2.1 = s.1.2.2.1 + s.1.2.1 ∧
        x.1.2.2.2 * 2 ^ x.1.2.1 = s.1.2.2.2 * 2 ^ s.1.2.1 ∧
        x.2.2.length ≤ M_end ∧
        (polyEnc x.2.2).length ≤ (polyEnc s.2.2).length + 4 * (N * B) ∧
        maxNatEncLen x.2.2 ≤ max (natEnc s.1.1).length (maxNatEncLen s.2.2)
      refine loopTrace_of_measure Inv (fun x => x.1.2.1)
        (fun x => newtonExpAux x.1.1 x.2.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.2) stepT stepS
        (fun x ⟨hqx, hhx, hremx, hsumj, hprodm, hglenx, hgencx, hmaxgx⟩ => by
          have hmCur_le : x.1.2.2.2 ≤ M_end := by
            have h1 : 1 ≤ 2 ^ x.1.2.1 := Nat.one_le_pow _ 2 (by omega)
            have h2 : x.1.2.2.2 * 1 ≤ x.1.2.2.2 * 2 ^ x.1.2.1 := Nat.mul_le_mul_left _ h1
            dsimp only [M_end]; omega
          have hxInL : (expStEnc x).length + 2 * B + 4 ≤ S := by
            rw [expStEnc_length, hqx, hhx]
            have h1 := natEnc_length_mono (show x.1.2.1 ≤ s.1.2.2.1 + s.1.2.1 by omega)
            have h2 := natEnc_length_mono (show x.1.2.2.1 ≤ s.1.2.2.1 + s.1.2.1 by omega)
            have h3 := natEnc_length_mono hmCur_le
            have h4 : (natEnc s.1.1).length ≤ B := by dsimp only [B, kroneckerStride]; omega
            have h5 : (natEnc M_end).length ≤ B := by dsimp only [B, kroneckerStride]; omega
            dsimp only [S, S0] at hgencx ⊢; omega
          by_cases hr0 : x.1.2.1 = 0
          · have hst0 := tmExpStep_cost_zero M x hr0
            have hstep_eq : expStepFn x = Sum.inr x.2.2 := by simp [expStepFn, hr0]
            have houtL : (polyEnc x.2.2).length ≤ S := by dsimp only [S, S0]; omega
            refine ⟨?_, ?_, ?_⟩
            · rw [hstep_eq]; dsimp only [stepT]
              linarith only [hst0.1, hxInL, houtL, hU_kU, hS_U, hU0]
            · rw [hstep_eq]; dsimp only [stepS]
              exact max_le (by linarith only [hst0.2, hxInL, hMS0, hB_NB, hS4])
                (max_le (by linarith only [hxInL, hMS0, hB_NB, hS4]) (by linarith only [houtL, hMS0, hB_NB, hS4]))
            · rw [hstep_eq]; dsimp only; rw [hr0]; rfl
          · have hr1 : 1 ≤ x.1.2.1 := by omega
            have hmNext_le : x.1.2.2.2 + x.1.2.2.2 ≤ M_end := by
              have h2pow : 2 ≤ 2 ^ x.1.2.1 := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr1; simpa using this
              have h1 : x.1.2.2.2 * 2 ≤ x.1.2.2.2 * 2 ^ x.1.2.1 := Nat.mul_le_mul_left _ h2pow
              dsimp only [M_end]; omega
            have h2j_le : 2 ^ (x.1.2.2.1 + 1) ≤ M_end := by
              have h1 : 2 ^ (x.1.2.2.1 + 1) ≤ 2 ^ (s.1.2.2.1 + s.1.2.1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              dsimp only [M_end]; omega
            have hB_ge' : kroneckerStride x.1.1 M_end + maxNatEncLen x.2.1 + maxNatEncLen x.2.2 ≤ B := by
              rw [hqx, hhx]; dsimp only [B]; omega
            have hst := tmExpStep_cost M x hmNext_le h2j_le hglenx hB_ge' le_rfl hxInL
            change (tmExpStep M).timeOf x ≤ 2 * 10 ^ 26 * (x.1.2.2.1 + 2) * U ∧ _ at hst
            have hj2_le : x.1.2.2.1 + 2 ≤ s.1.2.2.1 + s.1.2.1 + 2 := by omega
            have hstT : (tmExpStep M).timeOf x ≤ 2 * 10 ^ 26 * (s.1.2.2.1 + s.1.2.1 + 2) * U := by
              have h1 : (x.1.2.2.1 + 2) * U ≤ (s.1.2.2.1 + s.1.2.1 + 2) * U := Nat.mul_le_mul_right U hj2_le
              have hr1 : 2 * 10 ^ 26 * (x.1.2.2.1 + 2) * U = 2 * 10 ^ 26 * ((x.1.2.2.1 + 2) * U) := by ring
              have hr2 : 2 * 10 ^ 26 * (s.1.2.2.1 + s.1.2.1 + 2) * U = 2 * 10 ^ 26 * ((s.1.2.2.1 + s.1.2.1 + 2) * U) := by ring
              have h2 := Nat.mul_le_mul_left (2 * 10 ^ 26) h1
              linarith [hst.1, hr1, hr2, h2]
            have hstS : (tmExpStep M).spaceOf x ≤ stepS := hst.2
            by_cases hq0 : x.1.1 = 0
            · have hstep_eq : expStepFn x = Sum.inr x.2.2 := by simp [expStepFn, hr0, hq0]
              have houtL : (polyEnc x.2.2).length ≤ S := by dsimp only [S, S0]; omega
              refine ⟨?_, ?_, ?_⟩
              · rw [hstep_eq]; dsimp only [stepT]
                linarith only [hstT, hxInL, houtL, hU_kU, hS_U, hU0]
              · rw [hstep_eq]; dsimp only [stepS]
                exact max_le hstS (max_le (by linarith only [hxInL, hMS0, hB_NB, hS4])
                  (by linarith only [houtL, hMS0, hB_NB, hS4]))
              · rw [hstep_eq]; dsimp only
                rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', hr'⟩
                rw [hr', newtonExpAux, ite_eq_left hq0]
            · have hq1 : 1 ≤ x.1.1 := by omega
              set j1 := x.1.2.2.1 + 1
              set mNext := x.1.2.2.2 + x.1.2.2.2
              set gNext := newtonExpStep x.1.1 j1 mNext x.2.1 x.2.2
              set x' : ExpSt := ((x.1.1, (x.1.2.1 - 1, (j1, mNext))), (x.2.1, gNext))
              have hstep_eq : expStepFn x = Sum.inl x' := by simp [expStepFn, hr0, hq0, x', j1, mNext, gNext]
              have hGN_len : gNext.length = mNext := newtonExpStep_length ..
              have hGN_max : maxNatEncLen gNext ≤ (natEnc s.1.1).length :=
                maxNatEncLen_le_of_forall (fun c hc => by rw [← hqx]; exact natEnc_length_mono (le_of_lt (newtonExpStep_mem_lt hq1 hc)))
              have hGN_enc : (polyEnc gNext).length ≤ 4 * (N * B) := by
                have h1 := listBitEnc_length_le_mul natEnc (xs := gNext) (W := (natEnc s.1.1).length)
                  (fun c hc => le_trans (natEnc_length_le_maxNatEncLen hc) hGN_max)
                rw [hGN_len] at h1
                have hqB : 2 * (natEnc s.1.1).length + 2 ≤ 4 * B := by dsimp only [B, kroneckerStride]; omega
                have h2 : mNext * (2 * (natEnc s.1.1).length + 2) ≤ 4 * (N * B) := by
                  calc _ ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
                    _ = 4 * (N * B) := by ring
                exact le_trans h1 h2
              have hx'L : (expStEnc x').length ≤ S := by
                rw [expStEnc_length]; dsimp only [x', Prod.fst, Prod.snd]; rw [hqx, hhx]
                have h1 := natEnc_length_mono (show x.1.2.1 - 1 ≤ s.1.2.2.1 + s.1.2.1 by omega)
                have h2 := natEnc_length_mono (show j1 ≤ s.1.2.2.1 + s.1.2.1 by omega)
                have h3 := natEnc_length_mono hmNext_le
                have h4 : (natEnc s.1.1).length ≤ B := by dsimp only [B, kroneckerStride]; omega
                have h5 : (natEnc M_end).length ≤ B := by dsimp only [B, kroneckerStride]; omega
                dsimp only [S, S0] at hGN_enc ⊢; omega
              refine ⟨?_, ?_, ?_⟩
              · rw [hstep_eq]; dsimp only [stepT]
                linarith only [hstT, hxInL, hx'L, hU_kU, hS_U, hU0]
              · rw [hstep_eq]; dsimp only [stepS]
                exact max_le hstS (max_le (by linarith only [hxInL, hMS0, hB_NB, hS4])
                  (by linarith only [hx'L, hMS0, hB_NB, hS4]))
              · rw [hstep_eq]; dsimp only
                refine ⟨⟨hqx, hhx, by dsimp only [x']; omega, by dsimp only [x', j1]; omega, ?_, ?_, ?_, ?_⟩, ?_, by dsimp only [x']; omega⟩
                · dsimp only [x', mNext]
                  rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', hr'⟩
                  rw [hr', Nat.succ_sub_one]; rw [hr'] at hprodm
                  calc (x.1.2.2.2 + x.1.2.2.2) * 2 ^ r' = x.1.2.2.2 * 2 ^ (r' + 1) := by ring
                    _ = s.1.2.2.2 * 2 ^ s.1.2.1 := hprodm
                · dsimp only [x']; rw [hGN_len]; exact hmNext_le
                · dsimp only [x']; omega
                · dsimp only [x']; exact le_trans hGN_max (le_max_left _ _)
                · dsimp only [x', j1, mNext, gNext]
                  rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', hr'⟩
                  rw [hr', Nat.succ_sub_one, newtonExpAux, ite_eq_right hq0]
                  have h2m : x.1.2.2.2 + x.1.2.2.2 = 2 * x.1.2.2.2 := by omega
                  rw [h2m])
        s ⟨rfl, rfl, le_rfl, rfl, rfl, le_max_right _ _, by omega, le_max_right _ _⟩)

private lemma tmNewtonExpLoop_cost (M : MulSpec) (s : ExpSt) :
    let M_end := max (max (s.1.2.2.2 * 2 ^ s.1.2.1) (2 ^ (s.1.2.2.1 + s.1.2.1))) s.2.2.length
    let B := kroneckerStride s.1.1 M_end + maxNatEncLen s.2.1 + max (natEnc s.1.1).length (maxNatEncLen s.2.2)
    let N := M_end + 1
    let S := 8 * ((polyEnc s.2.1).length + (polyEnc s.2.2).length + B + (natEnc (s.1.2.2.1 + s.1.2.1)).length) + 4 * (N * B) + 64
    let U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
    (tmNewtonExpLoop M).timeOf s =
      4 * (expStEnc s).length +
        (s.1.2.1 + 1) * (5 * 10 ^ 26 * (s.1.2.2.1 + s.1.2.1 + 2) * U) +
        4 * (polyEnc (newtonExpAux s.1.1 s.2.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.2)).length + 14 ∧
    (tmNewtonExpLoop M).spaceOf s =
      max (800 * mulSpace M (2 * N * B) + 2 * 10 ^ 9 * (N * B + S))
        (max (expStEnc s).length (polyEnc (newtonExpAux s.1.1 s.2.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.2)).length) +
        1 + (expStEnc s).length + (polyEnc (newtonExpAux s.1.1 s.2.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2 s.2.2)).length :=
  ⟨rfl, rfl⟩

attribute [irreducible] tmNewtonExpLoop

private noncomputable def tmNewtonExpInit :
    TM2Spec (pairBitEnc nat2Enc polyEnc) expStEnc (fun p => ((p.1.1, (p.1.2, (0, 1))), (p.2, [1 % p.1.1]))) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.fst natEnc natEnc)
  let mK := TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.snd natEnc natEnc)
  let mH := TM2Spec.snd nat2Enc polyEnc
  let m01 := TM2Spec.const (pairBitEnc nat2Enc polyEnc) nat2Enc (0, 1)
  let m1Mod := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1) mQ) tmNatMod) (tmSingleton natEnc)
  let mRaw := TM2Spec.pair (TM2Spec.pair mQ (TM2Spec.pair mK m01)) (TM2Spec.pair mH m1Mod)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNewtonExpInit_cost (p : (ℕ × ℕ) × List ℕ) :
    let W := (natEnc p.1.1).length + 2
    let S := (polyEnc p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 2
    tmNewtonExpInit.timeOf p ≤ 10 ^ 10 * W ^ 2 + 40000 * S ∧
    tmNewtonExpInit.spaceOf p ≤ 60000 * W + 1200 * S := by
  dsimp only
  set q := p.1.1; set k := p.1.2; set h := p.2
  set W := (natEnc q).length + 2
  set S := (polyEnc h).length + (natEnc q).length + (natEnc k).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hS1 : 2 ≤ S := by dsimp only [S]; omega
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h01L : (nat2Enc (0, 1)).length = 3 := by rw [nat2Enc_length]; simp [natEnc_length_zero, h1L]
  have hN2L : (nat2Enc p.1).length ≤ 3 * S := by rw [nat2Enc_length]; dsimp only [q, k, S]; omega
  have hN2Lp : (pairBitEnc natEnc natEnc p.1).length ≤ 3 * S := hN2L
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 7 * S := by rw [pairBitEnc_length]; dsimp only [h, S] at hN2L ⊢; omega
  have h1ModL : (natEnc (1 % q)).length ≤ 1 := le_trans (natEnc_length_mod_le 1 q) (by rw [h1L])
  have h1ListL : (polyEnc [1 % q]).length ≤ 4 := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hP1QL : (nat2Enc (1, q)).length ≤ 2 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h1L]; dsimp only [W]; omega
  have hFstT : (TM2Spec.fst nat2Enc polyEnc).timeOf p ≤ 30 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [h, S] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc polyEnc).spaceOf p ≤ 20 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [h, S] at hN2L ⊢; omega
  have hHT : (TM2Spec.snd nat2Enc polyEnc).timeOf p ≤ 30 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [h, S] at hN2L ⊢; omega
  have hHS : (TM2Spec.snd nat2Enc polyEnc).spaceOf p ≤ 20 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [h, S] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, k, S]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, k, S]; omega
  have hK0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, k, S]; omega
  have hK0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, k, S]; omega
  have hC1T : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1).timeOf p ≤ 30 * S := by simp only [tm2Spec_const_timeOf]; omega
  have hC1S : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1).spaceOf p ≤ 30 * S := by simp only [tm2Spec_const_spaceOf, h1L]; omega
  have hC01T : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) nat2Enc (0, 1)).timeOf p ≤ 30 * S := by simp only [tm2Spec_const_timeOf]; omega
  have hC01S : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) nat2Enc (0, 1)).spaceOf p ≤ 30 * S := by simp only [tm2Spec_const_spaceOf, h01L]; omega
  have hModT : tmNatMod.timeOf (1, q) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (1, q); dsimp only [Prod.fst, Prod.snd] at ht; rw [h1L] at ht
    have hsq : (1 + (natEnc q).length + 1) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hModS : tmNatMod.spaceOf (1, q) ≤ 44000 * W := by
    have hs := tmNatMod_spaceOf_le (1, q); dsimp only [Prod.fst, Prod.snd] at hs; rw [h1L] at hs; dsimp only [W]; omega
  have hSingC := tmSingleton_cost natEnc (1 % q)
  have hWS : W ≤ S := by dsimp only [W, S]; omega
  dsimp only [tmNewtonExpInit, TM2Spec.weaken]
  constructor
  · have hQT := le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega)) (le_of_eq rfl)
    have hKT := le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hK0T (l := 12 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega)) (le_of_eq rfl)
    have hP1QT := pair_t _ _ p hC1T hQT (l := 10 * S) (by rw [h1L]; dsimp only [q, S] at hInL ⊢; omega)
    have hMT := comp_t _ tmNatMod p hP1QT hModT (l := 12 * S) (by dsimp only [q, Prod.fst, Prod.snd] at hInL hP1QL h1ModL ⊢; omega)
    have hSingT := comp_t _ (tmSingleton natEnc) p hMT hSingC.1 (l := 12 * S)
      (by dsimp only [q, polyEnc] at hInL h1ModL h1ListL ⊢; omega)
    have hK01T := pair_t _ _ p hKT hC01T (l := 12 * S) (by rw [h01L]; dsimp only [k, S] at hInL ⊢; omega)
    have hMetaT := pair_t _ _ p hQT hK01T (l := 14 * S)
      (by rw [pairBitEnc_length natEnc nat2Enc]; dsimp only [Prod.fst, Prod.snd]; rw [h01L]; dsimp only [q, k, S] at hInL ⊢; omega)
    have hPolysT := pair_t _ _ p hHT hSingT (l := 12 * S) (by dsimp only [q, h, S, polyEnc] at hInL h1ListL ⊢; omega)
    have hAll := pair_t _ _ p hMetaT hPolysT (l := 18 * S)
      (by rw [pairBitEnc_length natEnc nat3Enc, pairBitEnc_length natEnc nat2Enc, pairBitEnc_length polyEnc polyEnc]
          dsimp only [Prod.fst, Prod.snd]; rw [h01L]; dsimp only [q, k, h, S, polyEnc] at hInL h1ListL ⊢; omega)
    exact le_trans hAll (by nlinarith only [h1ModL, hW1, hWleW2, hS1])
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * S) (s := 80 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega) (by omega) (by omega)
    have hKS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hK0S (l := 12 * S) (s := 80 * S) (by dsimp only [q, k, S] at hInL hN2Lp ⊢; omega) (by omega) (by omega)
    have hP1QS := pair_s_flat _ _ p hC1S hQS (l := 10 * S) (s := 200 * S) (by rw [h1L]; dsimp only [q, S] at hInL ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ tmNatMod p hP1QS hModS (l := 12 * S) (s := 50000 * W + 300 * S)
      (by dsimp only [q, Prod.fst, Prod.snd] at hInL hP1QL h1ModL ⊢; omega) (by omega) (by omega)
    have hSingS := comp_s_flat _ (tmSingleton natEnc) p hMS hSingC.2 (l := 12 * S) (s := 52000 * W + 400 * S)
      (by dsimp only [q, polyEnc] at hInL h1ModL h1ListL ⊢; omega) (by omega) (by omega)
    have hK01S := pair_s_flat _ _ p hKS hC01S (l := 12 * S) (s := 200 * S) (by rw [h01L]; dsimp only [k, S] at hInL ⊢; omega) (by omega) (by omega)
    have hMetaS := pair_s_flat _ _ p hQS hK01S (l := 14 * S) (s := 320 * S)
      (by rw [pairBitEnc_length natEnc nat2Enc]; dsimp only [Prod.fst, Prod.snd]; rw [h01L]; dsimp only [q, k, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPolysS := pair_s_flat _ _ p hHS hSingS (l := 12 * S) (s := 55000 * W + 650 * S)
      (by dsimp only [q, h, S, polyEnc] at hInL h1ListL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hMetaS hPolysS (l := 18 * S) (s := 60000 * W + 1200 * S)
      (by rw [pairBitEnc_length natEnc nat3Enc, pairBitEnc_length natEnc nat2Enc, pairBitEnc_length polyEnc polyEnc]
          dsimp only [Prod.fst, Prod.snd]; rw [h01L]; dsimp only [q, k, h, S, polyEnc] at hInL h1ListL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmNewtonExpInit

/-- Quadratic Newton power-series exponential `((q, k), h) ↦ newtonExpList q h k` on `FinTM2`. -/
noncomputable def tmNewtonExpModQ (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun p => newtonExpList p.1.1 p.2 p.1.2) :=
  let mRaw := TM2Spec.comp tmNewtonExpInit (tmNewtonExpLoop M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmNewtonExpModQ_cost (M : MulSpec) (p : (ℕ × ℕ) × List ℕ) (hq : 1 ≤ p.1.1)
    (hh : ∀ c ∈ p.2, c < p.1.1) :
    let B := 2 * kroneckerStride p.1.1 (2 ^ p.1.2)
    let N := 2 ^ p.1.2 + 1
    let S := (polyEnc p.2).length + B
    (tmNewtonExpModQ M).timeOf p ≤
      10 ^ 29 * (p.1.2 + 1) ^ 2 *
        (mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S) ∧
    (tmNewtonExpModQ M).spaceOf p ≤
      10 ^ 3 * mulSpace M (2 * N * B) + 7 * 10 ^ 10 * (N * B + S) := by
  dsimp only
  set q := p.1.1; set k := p.1.2; set h := p.2
  set B0 := kroneckerStride q (2 ^ k)
  set B := 2 * B0
  set N := 2 ^ k + 1
  set S := (polyEnc h).length + B
  set U := mulTimeBound M (2 * N * B) + N * (B * mulTimeBound M (2 * B) + B ^ 3) + S
  set s0 : ExpSt := ((q, (k, (0, 1))), (h, [1 % q]))
  have hB0_4 : 4 ≤ B0 := by dsimp only [B0, kroneckerStride]; omega
  have hB8 : 8 ≤ B := by dsimp only [B]; omega
  have hPow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hN2 : 2 ≤ N := by dsimp only [N]; omega
  have hB_NB : B ≤ N * B := Nat.le_mul_of_pos_left B (by omega)
  have hNB_NB2 : N * B ≤ N * B ^ 2 := Nat.mul_le_mul_left N (by nlinarith only [hB8] : B ≤ B ^ 2)
  have hNB2_NB3 : N * B ^ 2 ≤ N * B ^ 3 := Nat.mul_le_mul_left N (by nlinarith only [hB8] : B ^ 2 ≤ B ^ 3)
  have hB2_NB3 : B ^ 2 ≤ N * B ^ 3 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hNB2_NB3
  have hS8 : 8 ≤ S := by dsimp only [S]; omega
  have hU0 : 0 ≤ U := Nat.zero_le _
  have hNB3_U : N * B ^ 3 ≤ U := by
    have : N * B ^ 3 ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) := Nat.mul_le_mul_left N (by omega)
    dsimp only [U]; omega
  have hNB_U : N * B ≤ U := le_trans hNB_NB2 (le_trans hNB2_NB3 hNB3_U)
  have hB2_U : B ^ 2 ≤ U := le_trans hB2_NB3 hNB3_U
  have hS_U : S ≤ U := by dsimp only [U]; omega
  have hMS0 : 0 ≤ mulSpace M (2 * N * B) := Nat.zero_le _
  have hk_le_pow : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  have hkL : (natEnc k).length ≤ (natEnc (2 ^ k)).length := natEnc_length_mono hk_le_pow
  have h1L : (natEnc 1).length = 1 := natEnc_length_one
  have h1ListL : (polyEnc [1 % q]).length ≤ 4 := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
    have := le_trans (natEnc_length_mod_le 1 q) (by rw [h1L]); omega
  have hMaxH : maxNatEncLen h ≤ (natEnc q).length :=
    maxNatEncLen_le_of_forall (fun c hc => natEnc_length_mono (le_of_lt (hh c hc)))
  have hMax1 : maxNatEncLen [1 % q] ≤ (natEnc q).length :=
    maxNatEncLen_le_of_forall (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact natEnc_length_mono (le_of_lt (Nat.mod_lt 1 (by omega))))
  have hM_end_eq : max (max (1 * 2 ^ k) (2 ^ (0 + k))) ([1 % q] : List ℕ).length = 2 ^ k := by
    simp only [one_mul, zero_add, List.length_singleton, max_self]; omega
  have hB_s0 : kroneckerStride q (2 ^ k) + maxNatEncLen h + max (natEnc q).length (maxNatEncLen [1 % q]) ≤ B := by
    dsimp only [B, B0, kroneckerStride] at hMaxH hMax1 ⊢; omega
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 6 * S := by
    rw [pairBitEnc_length, nat2Enc_length]; dsimp only [q, k, h, B, B0, kroneckerStride, S] at hkL ⊢; omega
  have hS0L : (expStEnc s0).length ≤ 6 * S := by
    rw [expStEnc_length]; dsimp only [s0, Prod.fst, Prod.snd]; rw [natEnc_length_zero, h1L]
    dsimp only [q, k, h, B, B0, kroneckerStride, S] at hkL h1ListL ⊢; omega
  have hOutL : (polyEnc (newtonExpList q h k)).length ≤ 4 * (N * B) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := newtonExpList q h k) (W := (natEnc q).length)
      (fun c hc => natEnc_length_mono (le_of_lt (newtonExpList_mem_lt hq h k hc)))
    rw [newtonExpList_length hq h k] at h1
    have hqB : 2 * (natEnc q).length + 2 ≤ 4 * B := by dsimp only [B, B0, kroneckerStride]; omega
    calc _ ≤ 2 ^ k * (2 * (natEnc q).length + 2) := h1
      _ ≤ N * (4 * B) := Nat.mul_le_mul (by dsimp only [N]; omega) hqB
      _ = 4 * (N * B) := by ring
  have hInitC := tmNewtonExpInit_cost p
  have hInitT : tmNewtonExpInit.timeOf p ≤ 10 ^ 10 * B ^ 2 + 80000 * S := by
    dsimp only at hInitC
    have hWle : (natEnc q).length + 2 ≤ B := by dsimp only [B, B0, kroneckerStride]; omega
    have hsq : ((natEnc q).length + 2) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hWle 2
    have hSle : (polyEnc h).length + (natEnc q).length + (natEnc k).length + 2 ≤ 2 * S := by
      dsimp only [B, B0, kroneckerStride, S] at hkL ⊢; omega
    nlinarith only [hInitC.1, hsq, hSle]
  have hInitS : tmNewtonExpInit.spaceOf p ≤ 70000 * S := by
    dsimp only at hInitC
    have hWle : (natEnc q).length + 2 ≤ B := by dsimp only [B, B0, kroneckerStride]; omega
    have hSle : (polyEnc h).length + (natEnc q).length + (natEnc k).length + 2 ≤ 2 * S := by
      dsimp only [B, B0, kroneckerStride, S] at hkL ⊢; omega
    dsimp only [q, k, h, B, B0, kroneckerStride, S] at hInitC hWle hSle ⊢; omega
  set B_s0 := kroneckerStride q (2 ^ k) + maxNatEncLen h + max (natEnc q).length (maxNatEncLen [1 % q])
  set S_s0 := 8 * ((polyEnc h).length + (polyEnc [1 % q]).length + B_s0 + (natEnc (0 + k)).length) + 4 * (N * B_s0) + 64
  have hB_s0' : B_s0 ≤ B := hB_s0
  have hS_s0_le : S_s0 ≤ 28 * S + 4 * (N * B) := by
    dsimp only [S_s0]; rw [zero_add]
    have hNB_le : N * B_s0 ≤ N * B := Nat.mul_le_mul_left N hB_s0'
    have hkB : (natEnc k).length ≤ B := by dsimp only [B, B0, kroneckerStride] at hkL ⊢; omega
    dsimp only [S] at h1ListL hB_s0' hkB hS8 ⊢; omega
  have hU_s0_le : mulTimeBound M (2 * N * B_s0) + N * (B_s0 * mulTimeBound M (2 * B_s0) + B_s0 ^ 3) + S_s0 ≤ 33 * U := by
    have hNB_le : N * B_s0 ≤ N * B := Nat.mul_le_mul_left N hB_s0'
    have hM1 : mulTimeBound M (2 * N * B_s0) ≤ mulTimeBound M (2 * N * B) := mulTimeBound_mono M (by linarith only [hNB_le])
    have hM2 : B_s0 * mulTimeBound M (2 * B_s0) ≤ B * mulTimeBound M (2 * B) :=
      Nat.mul_le_mul hB_s0' (mulTimeBound_mono M (by omega))
    have hC : B_s0 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB_s0' 3
    have hP : N * (B_s0 * mulTimeBound M (2 * B_s0) + B_s0 ^ 3) ≤ N * (B * mulTimeBound M (2 * B) + B ^ 3) :=
      Nat.mul_le_mul_left N (by omega)
    dsimp only [U] at hNB_U hS_U ⊢; omega
  have hK2 : (k + 1) * (0 + k + 2) ≤ 2 * (k + 1) ^ 2 := by nlinarith only []
  have hAuxEq : newtonExpAux q h k 0 1 [1 % q] = newtonExpList q h k := rfl
  have hLoopC := tmNewtonExpLoop_cost M s0
  have hLoopT : (tmNewtonExpLoop M).timeOf s0 ≤ 4 * 10 ^ 28 * (k + 1) ^ 2 * U := by
    rw [hLoopC.1]
    dsimp only [s0, Prod.fst, Prod.snd]; rw [hM_end_eq, hAuxEq]
    change 4 * (expStEnc s0).length +
        (k + 1) * (5 * 10 ^ 26 * (0 + k + 2) *
          (mulTimeBound M (2 * N * B_s0) + N * (B_s0 * mulTimeBound M (2 * B_s0) + B_s0 ^ 3) + S_s0)) +
        4 * (polyEnc (newtonExpList q h k)).length + 14 ≤ _
    have h1 : (k + 1) * (5 * 10 ^ 26 * (0 + k + 2) *
        (mulTimeBound M (2 * N * B_s0) + N * (B_s0 * mulTimeBound M (2 * B_s0) + B_s0 ^ 3) + S_s0)) ≤
        33 * 10 ^ 27 * (k + 1) ^ 2 * U := by
      have ha : 5 * 10 ^ 26 * (0 + k + 2) * (mulTimeBound M (2 * N * B_s0) + N * (B_s0 * mulTimeBound M (2 * B_s0) + B_s0 ^ 3) + S_s0) ≤
          5 * 10 ^ 26 * (0 + k + 2) * (33 * U) := Nat.mul_le_mul_left _ hU_s0_le
      have hb := Nat.mul_le_mul_left (k + 1) ha
      have hc : (k + 1) * (5 * 10 ^ 26 * (0 + k + 2) * (33 * U)) = 165 * 10 ^ 26 * ((k + 1) * (0 + k + 2)) * U := by ring
      have hd : 165 * 10 ^ 26 * ((k + 1) * (0 + k + 2)) * U ≤ 165 * 10 ^ 26 * (2 * (k + 1) ^ 2) * U :=
        Nat.mul_le_mul_right U (Nat.mul_le_mul_left _ hK2)
      have he : 165 * 10 ^ 26 * (2 * (k + 1) ^ 2) * U = 33 * 10 ^ 27 * (k + 1) ^ 2 * U := by ring
      linarith only [hb, hc, hd, he]
    have h2 : 4 * (expStEnc s0).length + 4 * (polyEnc (newtonExpList q h k)).length + 14 ≤
        10 ^ 27 * (k + 1) ^ 2 * U := by
      have ha : 4 * (expStEnc s0).length + 4 * (polyEnc (newtonExpList q h k)).length + 14 ≤ 10 ^ 27 * U := by
        linarith only [hS0L, hOutL, hNB_U, hS_U, hS8, hU0]
      have hb : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
      have hc : 10 ^ 27 * U ≤ (k + 1) ^ 2 * (10 ^ 27 * U) := Nat.le_mul_of_pos_left _ (by omega)
      have hd : (k + 1) ^ 2 * (10 ^ 27 * U) = 10 ^ 27 * (k + 1) ^ 2 * U := by ring
      linarith only [ha, hc, hd]
    linarith only [h1, h2]
  have hLoopS : (tmNewtonExpLoop M).spaceOf s0 ≤ 900 * mulSpace M (2 * N * B) + 6 * 10 ^ 10 * (N * B + S) := by
    rw [hLoopC.2]
    dsimp only [s0, Prod.fst, Prod.snd]; rw [hM_end_eq, hAuxEq]
    change max (800 * mulSpace M (2 * N * B_s0) + 2 * 10 ^ 9 * (N * B_s0 + S_s0))
        (max (expStEnc s0).length (polyEnc (newtonExpList q h k)).length) + 1 +
      (expStEnc s0).length + (polyEnc (newtonExpList q h k)).length ≤ _
    have hNB_le : N * B_s0 ≤ N * B := Nat.mul_le_mul_left N hB_s0'
    have hMs : mulSpace M (2 * N * B_s0) ≤ mulSpace M (2 * N * B) := mulSpace_mono M (by linarith only [hNB_le])
    have hA : 800 * mulSpace M (2 * N * B_s0) + 2 * 10 ^ 9 * (N * B_s0 + S_s0) ≤
        800 * mulSpace M (2 * N * B) + 56 * 10 ^ 9 * (N * B + S) := by
      linarith only [hMs, hNB_le, hS_s0_le, hMS0, hB_NB, hS8]
    have hMx : max (800 * mulSpace M (2 * N * B_s0) + 2 * 10 ^ 9 * (N * B_s0 + S_s0))
        (max (expStEnc s0).length (polyEnc (newtonExpList q h k)).length) ≤
        800 * mulSpace M (2 * N * B) + 56 * 10 ^ 9 * (N * B + S) :=
      max_le hA (max_le (by linarith only [hS0L, hMS0, hB_NB, hS8]) (by linarith only [hOutL, hMS0, hB_NB, hS8]))
    linarith only [hMx, hS0L, hOutL, hMS0, hB_NB, hS8]
  dsimp only [tmNewtonExpModQ, TM2Spec.weaken]
  constructor
  · have hAll := comp_t tmNewtonExpInit (tmNewtonExpLoop M) p hInitT hLoopT (l := 12 * S + 5 * (N * B))
      (by dsimp only [q, k, h, s0, newtonExpList] at hInL hS0L hOutL ⊢; omega)
    have hU_k2 : U ≤ (k + 1) ^ 2 * U := Nat.le_mul_of_pos_left U (Nat.one_le_pow 2 (k + 1) (by omega))
    linarith only [hAll, hU_k2, hB2_U, hNB_U, hS_U, hU0]
  · exact comp_s_flat tmNewtonExpInit (tmNewtonExpLoop M) p hInitS hLoopS
      (l := 12 * S + 5 * (N * B)) (s := 10 ^ 3 * mulSpace M (2 * N * B) + 7 * 10 ^ 10 * (N * B + S))
      (by dsimp only [q, k, h, s0, newtonExpList] at hInL hS0L hOutL ⊢; omega)
      (by linarith only [hMS0, hB_NB, hS8]) (by linarith only [hMS0, hB_NB, hS8])

attribute [irreducible] tmNewtonExpModQ

end PolyNewtonModQSection

end PrimeFinTM2.TM2.PrimeCounting




