import PrimeFinTM2.PrimeCounting.PolynomialMultiplicationModQ

/-!
# Linear-Time Polynomial Operations over `ZMod q` on `FinTM2`

Provides pure specifications, `listToPoly` correctness theorems, and `FinTM2` machines (with
explicit time and space bounds) for:
1. `polyPadTrunc` / `tmPolyPadTrunc`
2. `polyAddModQ` / `tmPolyAddModQ`
3. `polySubModQ` / `tmPolySubModQ`
4. `polyDerivModQ` / `tmPolyDerivModQ (M)`
5. `polyFormalIntModQ` / `tmPolyFormalIntModQ (M)`
6. `polyPrefixSumsModQ` / `tmPolyPrefixSumsModQ`
-/

open Finset BigOperators Polynomial Turing Computability StateTransition
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.PrimeCounting

section PolyLinModQSection

private abbrev poly2InEnc : (ℕ × ℕ) × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

/-! ### Pure Specifications & `listToPoly` Bridges -/

/-- Truncate or zero-pad a coefficient list `f` to exact length `m`. -/
def polyPadTrunc (m : ℕ) (f : List ℕ) : List ℕ :=
  ((f ++ List.replicate m 0).zip (List.replicate m ())).map Prod.fst

lemma polyPadTrunc_length (m : ℕ) (f : List ℕ) : (polyPadTrunc m f).length = m := by
  simp [polyPadTrunc]

lemma polyPadTrunc_getD (m : ℕ) (f : List ℕ) (i : ℕ) :
    (polyPadTrunc m f).getD i 0 = if i < m then f.getD i 0 else 0 := by
  by_cases hi : i < m
  · have hi_zip : i < ((f ++ List.replicate m 0).zip (List.replicate m ())).length := by simp; omega
    simp only [hi, ↓reduceIte, polyPadTrunc, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (((f ++ List.replicate m 0).zip (List.replicate m ())).map Prod.fst).length by simpa using hi_zip),
      Option.getD_some, List.getElem_map, List.getElem_zip]
    by_cases hif : i < f.length
    · rw [List.getElem_append_left hif, List.getElem?_eq_getElem hif, Option.getD_some]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hif), List.getElem_replicate,
        List.getElem?_eq_none (Nat.le_of_not_lt hif), Option.getD_none]
  · have hge : (polyPadTrunc m f).length ≤ i := by rw [polyPadTrunc_length]; omega
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

lemma polyPadTrunc_eq_take_append (m : ℕ) (f : List ℕ) :
    polyPadTrunc m f = f.take m ++ List.replicate (m - f.length) 0 := by
  apply List.ext_getElem
  · rw [polyPadTrunc_length, List.length_append, List.length_take, List.length_replicate]; omega
  · intro i h1 h2
    have hi : i < m := by rw [polyPadTrunc_length] at h1; exact h1
    have hget : (polyPadTrunc m f)[i] = (polyPadTrunc m f).getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rw [hget, polyPadTrunc_getD, ite_eq_left hi]
    by_cases hif : i < f.length
    · have htk : i < (f.take m).length := by rw [List.length_take]; omega
      rw [List.getElem_append_left htk, List.getElem_take]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hif]
    · have htk : (f.take m).length ≤ i := by rw [List.length_take]; omega
      rw [List.getElem_append_right htk, List.getElem_replicate]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hif)]

lemma polyPadTrunc_mem_lt {m q : ℕ} (hq : 1 ≤ q) {f : List ℕ} (hf : ∀ c ∈ f, c < q)
    {c : ℕ} (hc : c ∈ polyPadTrunc m f) : c < q := by
  rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
  have hget : (polyPadTrunc m f)[i] = (polyPadTrunc m f).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hget, polyPadTrunc_getD]
  rw [polyPadTrunc_length] at hi
  rw [ite_eq_left hi]
  by_cases hif : i < f.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hif, Option.getD_some]
    exact hf _ (List.getElem_mem hif)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hif)]; omega

lemma listToPoly_polyPadTrunc (q m : ℕ) (f : List ℕ) :
    listToPoly q (polyPadTrunc m f) = truncPoly m (listToPoly q f) := by
  ext i
  rw [coeff_listToPoly, coeff_truncPoly, polyPadTrunc_getD, coeff_listToPoly]
  split_ifs <;> simp

lemma listBitEnc_replicate_zero (m : ℕ) :
    (listBitEnc natEnc (List.replicate m 0)).length = 2 * m := by
  induction m with
  | zero => simp [listBitEnc]
  | succ k ih =>
    rw [List.replicate_succ, listBitEnc_cons_length, natEnc_length_zero, ih]; omega

lemma listBitEnc_take_le {α : Type} (ea : α → List Bool) (m : ℕ) (xs : List α) :
    (listBitEnc ea (xs.take m)).length ≤ (listBitEnc ea xs).length := by
  induction m generalizing xs with
  | zero => simp [listBitEnc]
  | succ k ih =>
    cases xs with
    | nil => simp [listBitEnc]
    | cons x xs =>
      rw [List.take_succ_cons, listBitEnc_cons_length, listBitEnc_cons_length]
      have := ih xs; omega

lemma polyEnc_polyPadTrunc_le (m : ℕ) (f : List ℕ) :
    (polyEnc (polyPadTrunc m f)).length ≤ (polyEnc f).length + 2 * m := by
  rw [polyPadTrunc_eq_take_append]
  dsimp only [polyEnc]
  rw [listBitEnc_append, List.length_append, listBitEnc_replicate_zero]
  have := listBitEnc_take_le natEnc m f
  omega

/-- Pointwise polynomial addition modulo `(X^m, q)`. -/
def polyAddModQ (q m : ℕ) (f g : List ℕ) : List ℕ :=
  ((polyPadTrunc m f).zip (polyPadTrunc m g)).map (fun p => (p.1 + p.2) % q)

lemma polyAddModQ_length (q m : ℕ) (f g : List ℕ) :
    (polyAddModQ q m f g).length = m := by
  simp [polyAddModQ, polyPadTrunc_length]

lemma polyAddModQ_mem_lt {q m : ℕ} (hq : 1 ≤ q) {f g : List ℕ} {c : ℕ}
    (hc : c ∈ polyAddModQ q m f g) : c < q := by
  dsimp only [polyAddModQ] at hc
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  exact Nat.mod_lt _ (by omega)

lemma listToPoly_polyAddModQ (q m : ℕ) (f g : List ℕ) :
    listToPoly q (polyAddModQ q m f g) = truncPoly m (listToPoly q f + listToPoly q g) := by
  ext i
  rw [coeff_listToPoly, coeff_truncPoly, Polynomial.coeff_add, coeff_listToPoly, coeff_listToPoly]
  by_cases hi : i < m
  · have hi_len : i < (polyAddModQ q m f g).length := by rw [polyAddModQ_length]; exact hi
    rw [ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
    simp only [polyAddModQ, List.getElem_map, List.getElem_zip]
    have hf : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact hi) = f.getD i 0 := by
      have h1 : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact hi) = (polyPadTrunc m f).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m f).length by rw [polyPadTrunc_length]; exact hi)]
      rw [h1, polyPadTrunc_getD, ite_eq_left hi]
    have hg : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact hi) = g.getD i 0 := by
      have h1 : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact hi) = (polyPadTrunc m g).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m g).length by rw [polyPadTrunc_length]; exact hi)]
      rw [h1, polyPadTrunc_getD, ite_eq_left hi]
    rw [hf, hg, ZMod.natCast_mod, Nat.cast_add]
  · have hge : (polyAddModQ q m f g).length ≤ i := by rw [polyAddModQ_length]; omega
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- Pointwise polynomial subtraction modulo `(X^m, q)`. -/
def polySubModQ (q m : ℕ) (f g : List ℕ) : List ℕ :=
  ((polyPadTrunc m f).zip (polyPadTrunc m g)).map (fun p => (p.1 + q - p.2 % q) % q)

lemma polySubModQ_length (q m : ℕ) (f g : List ℕ) :
    (polySubModQ q m f g).length = m := by
  simp [polySubModQ, polyPadTrunc_length]

lemma polySubModQ_mem_lt {q m : ℕ} (hq : 1 ≤ q) {f g : List ℕ} {c : ℕ}
    (hc : c ∈ polySubModQ q m f g) : c < q := by
  dsimp only [polySubModQ] at hc
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  exact Nat.mod_lt _ (by omega)

lemma listToPoly_polySubModQ {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (f g : List ℕ) :
    listToPoly q (polySubModQ q m f g) = truncPoly m (listToPoly q f - listToPoly q g) := by
  ext i
  rw [coeff_listToPoly, coeff_truncPoly, Polynomial.coeff_sub, coeff_listToPoly, coeff_listToPoly]
  by_cases hi : i < m
  · have hi_len : i < (polySubModQ q m f g).length := by rw [polySubModQ_length]; exact hi
    rw [ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
    simp only [polySubModQ, List.getElem_map, List.getElem_zip]
    have hf : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact hi) = f.getD i 0 := by
      have h1 : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact hi) = (polyPadTrunc m f).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m f).length by rw [polyPadTrunc_length]; exact hi)]
      rw [h1, polyPadTrunc_getD, ite_eq_left hi]
    have hg : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact hi) = g.getD i 0 := by
      have h1 : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact hi) = (polyPadTrunc m g).getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m g).length by rw [polyPadTrunc_length]; exact hi)]
      rw [h1, polyPadTrunc_getD, ite_eq_left hi]
    rw [hf, hg, ZMod.natCast_mod]
    have hle : g.getD i 0 % q ≤ f.getD i 0 + q := le_trans (le_of_lt (Nat.mod_lt _ (by omega))) (by omega)
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
  · have hge : (polySubModQ q m f g).length ≤ i := by rw [polySubModQ_length]; omega
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- Formal derivative of a coefficient list modulo `q`. -/
def polyDerivModQ (q : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (f.length - 1)).map (fun i => (f.getD (i + 1) 0 * (i + 1)) % q)

lemma polyDerivModQ_length (q : ℕ) (f : List ℕ) :
    (polyDerivModQ q f).length = f.length - 1 := by
  simp [polyDerivModQ]

lemma polyDerivModQ_mem_lt {q : ℕ} (hq : 1 ≤ q) {f : List ℕ} {c : ℕ}
    (hc : c ∈ polyDerivModQ q f) : c < q := by
  dsimp only [polyDerivModQ] at hc
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  exact Nat.mod_lt _ (by omega)

lemma listToPoly_polyDerivModQ (q : ℕ) (f : List ℕ) :
    listToPoly q (polyDerivModQ q f) = Polynomial.derivative (listToPoly q f) := by
  ext i
  rw [coeff_listToPoly, Polynomial.coeff_derivative, coeff_listToPoly]
  by_cases hi : i < f.length - 1
  · have hi_len : i < (polyDerivModQ q f).length := by rw [polyDerivModQ_length]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
    simp only [polyDerivModQ, List.getElem_map, List.getElem_range]
    rw [ZMod.natCast_mod, Nat.cast_mul]; push_cast; rfl
  · have hge1 : (polyDerivModQ q f).length ≤ i := by rw [polyDerivModQ_length]; omega
    have hge2 : f.length ≤ i + 1 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

/-- Formal integral `∫_0^X f(t) dt` up to degree `m` modulo prime `q` via Fermat inversion
`natPowMod (i + 1) (q - 2) q`. -/
def polyFormalIntModQ (q m : ℕ) (f : List ℕ) : List ℕ :=
  0 :: (List.range m).map (fun i => (f.getD i 0 * natPowMod (i + 1) (q - 2) q) % q)

lemma polyFormalIntModQ_length (q m : ℕ) (f : List ℕ) :
    (polyFormalIntModQ q m f).length = m + 1 := by
  simp [polyFormalIntModQ]

lemma polyFormalIntModQ_mem_lt {q m : ℕ} (hq : 1 ≤ q) {f : List ℕ} {c : ℕ}
    (hc : c ∈ polyFormalIntModQ q m f) : c < q := by
  dsimp only [polyFormalIntModQ] at hc
  rcases List.mem_cons.mp hc with rfl | hmem
  · omega
  · rcases List.mem_map.mp hmem with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ (by omega)

lemma natPowMod_fermat_inv {q a : ℕ} [Fact q.Prime] (ha1 : 1 ≤ a) (haq : a < q) :
    ((natPowMod a (q - 2) q : ℕ) : ZMod q) = ((a : ℕ) : ZMod q)⁻¹ := by
  have hqp : q.Prime := Fact.out
  have hq2 : 2 ≤ q := hqp.two_le
  rw [natPowMod_eq_pow_mod hqp.ne_zero, ZMod.natCast_mod, Nat.cast_pow]
  have hne : ((a : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
  have hferm : ((a : ℕ) : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hmul : ((a : ℕ) : ZMod q) * ((a : ℕ) : ZMod q) ^ (q - 2) = 1 := by
    rw [← pow_succ', show (q - 2) + 1 = q - 1 by omega, hferm]
  exact eq_inv_of_mul_eq_one_right hmul

lemma listToPoly_polyFormalIntModQ {q : ℕ} [Fact q.Prime] {m : ℕ} (hmq : m < q) (f : List ℕ) :
    listToPoly q (polyFormalIntModQ q m f) = formalInt m (listToPoly q f) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_listToPoly, coeff_formalInt_zero]
    simp [polyFormalIntModQ]
  | succ j =>
    rw [coeff_listToPoly, coeff_formalInt_succ, coeff_listToPoly]
    by_cases hj : j < m
    · rw [ite_eq_left hj]
      have hj_len : j < ((List.range m).map (fun i => (f.getD i 0 * natPowMod (i + 1) (q - 2) q) % q)).length := by
        simpa using hj
      rw [polyFormalIntModQ, List.getD_cons_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj_len, Option.getD_some]
      simp only [List.getElem_map, List.getElem_range]
      rw [ZMod.natCast_mod, Nat.cast_mul, natPowMod_fermat_inv (by omega) (by omega)]
    · rw [ite_eq_right hj]
      have hge : ((List.range m).map (fun i => (f.getD i 0 * natPowMod (i + 1) (q - 2) q) % q)).length ≤ j := by
        simp; omega
      rw [polyFormalIntModQ, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      simp

/-- Running prefix sums of a coefficient list modulo `q`. -/
def polyPrefixSumsModQAux (q acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => let acc' := (acc + c) % q; acc' :: polyPrefixSumsModQAux q acc' cs

def polyPrefixSumsModQ (q : ℕ) (f : List ℕ) : List ℕ :=
  polyPrefixSumsModQAux q 0 f

lemma polyPrefixSumsModQAux_length (q acc : ℕ) (f : List ℕ) :
    (polyPrefixSumsModQAux q acc f).length = f.length := by
  induction f generalizing acc with
  | nil => simp [polyPrefixSumsModQAux]
  | cons c cs ih => simp [polyPrefixSumsModQAux, ih]

lemma polyPrefixSumsModQ_length (q : ℕ) (f : List ℕ) :
    (polyPrefixSumsModQ q f).length = f.length :=
  polyPrefixSumsModQAux_length q 0 f

lemma polyPrefixSumsModQAux_mem_lt {q : ℕ} (hq : 1 ≤ q) :
    ∀ (acc : ℕ) (f : List ℕ) {c : ℕ}, c ∈ polyPrefixSumsModQAux q acc f → c < q
  | _, [], _, hc => by simp [polyPrefixSumsModQAux] at hc
  | acc, x :: xs, c, hc => by
    simp only [polyPrefixSumsModQAux, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact Nat.mod_lt _ (by omega)
    · exact polyPrefixSumsModQAux_mem_lt hq _ xs hmem

lemma polyPrefixSumsModQ_mem_lt {q : ℕ} (hq : 1 ≤ q) {f : List ℕ} {c : ℕ}
    (hc : c ∈ polyPrefixSumsModQ q f) : c < q :=
  polyPrefixSumsModQAux_mem_lt hq 0 f hc

lemma polyPrefixSumsModQAux_getD (q : ℕ) :
    ∀ (f : List ℕ) (acc i : ℕ), i < f.length →
      (polyPrefixSumsModQAux q acc f).getD i 0 =
        (acc + ∑ j ∈ Finset.range (i + 1), f.getD j 0) % q
  | [], _, _, hi => by simp at hi
  | x :: xs, acc, 0, _ => by
    simp [polyPrefixSumsModQAux]
  | x :: xs, acc, i + 1, hi => by
    rw [List.length_cons] at hi
    dsimp only [polyPrefixSumsModQAux]
    rw [List.getD_cons_succ, polyPrefixSumsModQAux_getD q xs ((acc + x) % q) i (by omega)]
    rw [Nat.mod_add_mod]
    conv_rhs => rw [Finset.sum_range_succ']
    have hsum : (∑ k ∈ Finset.range (i + 1), (x :: xs).getD (k + 1) 0) =
        ∑ k ∈ Finset.range (i + 1), xs.getD k 0 :=
      Finset.sum_congr rfl (fun k _ => by simp)
    rw [hsum, List.getD_cons_zero]
    congr 1; ring

lemma polyPrefixSumsModQ_getD (q : ℕ) (f : List ℕ) {i : ℕ} (hi : i < f.length) :
    (polyPrefixSumsModQ q f).getD i 0 = (∑ j ∈ Finset.range (i + 1), f.getD j 0) % q := by
  dsimp only [polyPrefixSumsModQ]
  rw [polyPrefixSumsModQAux_getD q f 0 i hi, zero_add]

/-! ### FinTM2 Compilation of `polyPadTrunc` -/

private def repZeroStepFn (_ : Unit × Unit) : List ℕ × Unit := ([0], ())

private noncomputable def tmRepZeroStep :
    TM2Spec (pairBitEnc unitEnc unitEnc) (pairBitEnc polyEnc unitEnc) repZeroStepFn :=
  TM2Spec.const (pairBitEnc unitEnc unitEnc) (pairBitEnc polyEnc unitEnc) ([0], ())

private noncomputable def tmReplicateZero :
    TM2Spec natEnc polyEnc (fun m => List.replicate m 0) :=
  let mPrep := TM2Spec.pair (TM2Spec.const natEnc unitEnc ()) tmNatToUnits
  let mScan := TM2Spec.comp mPrep (tmListScanStream tmRepZeroStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd unitEnc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun m => by
    have h : ∀ k, (listScanRev repZeroStepFn () (List.replicate k ())).2 = List.replicate k 0 := by
      intro k; induction k with
      | zero => simp [listScanRev]
      | succ k ih =>
        rw [List.replicate_succ, listScanRev]
        have hst : repZeroStepFn ((), ()) = ([0], ()) := rfl
        rw [hst, ih, ← List.replicate_succ']
    change (listScanRev repZeroStepFn () (List.replicate m ())).2.reverse = List.replicate m 0
    rw [h m, List.reverse_replicate])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmReplicateZero_cost (m : ℕ) :
    let Lm := (natEnc m).length + 1
    tmReplicateZero.timeOf m ≤ 500000 * (m + 1) * Lm ∧
    tmReplicateZero.spaceOf m ≤ 6000 * Lm + 100 * m := by
  set Lm := (natEnc m).length + 1
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hUL : (listBitEnc unitEnc (List.replicate m ())).length = 2 * m := listBitEnc_unitEnc_replicate m
  have hZL : (polyEnc (List.replicate m 0)).length = 2 * m := listBitEnc_replicate_zero m
  have hScanEq : (listScanRev repZeroStepFn () (List.replicate m ())).1 = () ∧
      (listScanRev repZeroStepFn () (List.replicate m ())).2 = List.replicate m 0 := by
    have h : ∀ k, (listScanRev repZeroStepFn () (List.replicate k ())).1 = () ∧
        (listScanRev repZeroStepFn () (List.replicate k ())).2 = List.replicate k 0 := by
      intro k; induction k with
      | zero => simp [listScanRev]
      | succ k ih =>
        rw [List.replicate_succ, listScanRev]
        have hst : repZeroStepFn ((), ()) = ([0], ()) := rfl
        rw [hst]; exact ⟨ih.1, by rw [ih.2, ← List.replicate_succ']⟩
    exact h m
  have hStepT : ∀ ys : List Unit,
      listScanTime unitEnc unitEnc natEnc repZeroStepFn tmRepZeroStep.timeOf () ys ≤ ys.length * 400 := by
    intro ys; induction ys with
    | nil => simp [listScanTime]
    | cons u ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ht : tmRepZeroStep.timeOf ((), u) ≤ 40 := by
        dsimp only [tmRepZeroStep]; simp only [tm2Spec_const_timeOf, pairBitEnc_length, unitEnc,
          List.length_nil]; omega
      have hEm : (listBitEnc natEnc [0]).length = 2 := by
        rw [listBitEnc_cons_length]; simp [listBitEnc, natEnc_length_zero]
      dsimp only [repZeroStepFn] at ih ⊢
      simp only [unitEnc, List.length_nil] at ih ⊢; omega
  have hStepS : ∀ ys : List Unit,
      listScanSpace unitEnc unitEnc natEnc repZeroStepFn tmRepZeroStep.spaceOf () ys ≤ 100 := by
    intro ys; induction ys with
    | nil => simp [listScanSpace, unitEnc]
    | cons u ys ih =>
      rw [listScanSpace]
      have hs : tmRepZeroStep.spaceOf ((), u) ≤ 40 := by
        dsimp only [tmRepZeroStep]
        rw [tm2Spec_const_spaceOf, pairBitEnc_length, pairBitEnc_length]
        have hEm : (polyEnc [0]).length = 2 := by
          dsimp only [polyEnc]; rw [listBitEnc_cons_length]; simp [listBitEnc, natEnc_length_zero]
        simp only [unitEnc, List.length_nil, hEm]; omega
      have hEm : (listBitEnc natEnc [0]).length = 2 := by
        rw [listBitEnc_cons_length]; simp [listBitEnc, natEnc_length_zero]
      dsimp only [repZeroStepFn]
      simp only [unitEnc, List.length_nil]
      exact max_le (max_le (by omega) (by omega)) ih
  have hScanT : (tmListScanStream tmRepZeroStep).timeOf ((), List.replicate m ()) ≤ 600 * (m + 1) := by
    have hs := tmListScanStream_timeOf_le tmRepZeroStep ((), List.replicate m ())
    have ht := hStepT (List.replicate m ()); rw [List.length_replicate] at ht
    dsimp only [Prod.fst, Prod.snd] at hs
    rw [hUL] at hs; simp only [unitEnc, List.length_nil] at hs; omega
  have hScanS : (tmListScanStream tmRepZeroStep).spaceOf ((), List.replicate m ()) ≤ 12 * m + 120 := by
    have hs := tmListScanStream_spaceOf_le tmRepZeroStep ((), List.replicate m ())
    have hsp := hStepS (List.replicate m ())
    dsimp only [Prod.fst, Prod.snd] at hs
    have hZL' : (listBitEnc natEnc (listScanRev repZeroStepFn () (List.replicate m ())).2).length = 2 * m := by
      rw [hScanEq.2]; exact hZL
    rw [hUL, hZL'] at hs; simp only [unitEnc, List.length_nil] at hs; omega
  have hPrepOutL : (pairBitEnc unitEnc (listBitEnc unitEnc) ((), List.replicate m ())).length = 2 * m + 2 := by
    rw [pairBitEnc_length unitEnc (listBitEnc unitEnc)]; simp only [unitEnc, List.length_nil, hUL]; omega
  have hScanOutL : (pairBitEnc unitEnc polyEnc (listScanRev repZeroStepFn () (List.replicate m ()))).length = 2 * m + 2 := by
    rw [pairBitEnc_length unitEnc polyEnc, hScanEq.1, hScanEq.2]; simp only [unitEnc, List.length_nil, hZL]; omega
  have hC0T : (TM2Spec.const natEnc unitEnc ()).timeOf m ≤ 8 * Lm := by
    simp only [tm2Spec_const_timeOf]; dsimp only [Lm]; omega
  have hC0S : (TM2Spec.const natEnc unitEnc ()).spaceOf m ≤ 4 * Lm := by
    simp only [tm2Spec_const_spaceOf, unitEnc, List.length_nil]; dsimp only [Lm]; omega
  have hUT : tmNatToUnits.timeOf m ≤ 26000 * ((m + 1) * Lm) := by
    have ht := tmNatToUnits_timeOf_le m
    have hr : 26000 * (m + 1) * Lm = 26000 * ((m + 1) * Lm) := by ring
    dsimp only [Lm] at hr ⊢; rw [hr] at ht; exact ht
  have hUS : tmNatToUnits.spaceOf m ≤ 2500 * Lm + 4 * m := by
    have hs := tmNatToUnits_spaceOf_le m; dsimp only [Lm]; omega
  have hmLm : m + 1 ≤ (m + 1) * Lm := Nat.le_mul_of_pos_right _ hLm1
  have hLm_mLm : Lm ≤ (m + 1) * Lm := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [tmReplicateZero, TM2Spec.weaken]
  constructor
  · have hPrepT := pair_t (TM2Spec.const natEnc unitEnc ()) tmNatToUnits m hC0T hUT (l := 2 * Lm + 2 * m + 2)
      (by simp only [unitEnc, List.length_nil, hUL]; dsimp only [Lm]; omega)
    have hC1 := comp_t _ (tmListScanStream tmRepZeroStep) m hPrepT hScanT (l := 2 * Lm + 5 * m + 6)
      (by dsimp only [polyEnc] at hScanOutL ⊢; dsimp only [Lm]; omega)
    have hSndT : (TM2Spec.snd unitEnc polyEnc).timeOf (listScanRev repZeroStepFn () (List.replicate m ())) ≤ 8 * m + 12 := by
      simp only [tm2Spec_snd_timeOf, hScanEq.2, unitEnc, List.length_nil, hZL]; omega
    have hC2 := comp_t _ (TM2Spec.snd unitEnc polyEnc) m hC1 hSndT (l := 2 * Lm + 5 * m + 6)
      (by rw [hScanEq.2]; dsimp only [polyEnc] at hScanOutL hZL ⊢; dsimp only [Lm]; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev repZeroStepFn () (List.replicate m ())).2 ≤ 16 * m + 6 := by
      have hr := tmListReverse_timeOf_le natEnc (listScanRev repZeroStepFn () (List.replicate m ())).2
      have hZL' : (listBitEnc natEnc (listScanRev repZeroStepFn () (List.replicate m ())).2).length = 2 * m := by
        rw [hScanEq.2]; exact hZL
      rw [hZL'] at hr; omega
    have hAll := comp_t _ (tmListReverse natEnc) m hC2 hRevT (l := 2 * Lm + 5 * m + 6)
      (by rw [hScanEq.2, List.reverse_replicate]; have hZL' : (listBitEnc natEnc (List.replicate m 0)).length = 2 * m := hZL
          dsimp only [Lm]; omega)
    have hrFinal : 500000 * (m + 1) * Lm = 500000 * ((m + 1) * Lm) := by ring
    rw [hrFinal]; exact le_trans hAll (by omega)
  · have hPrepS := pair_s_flat (TM2Spec.const natEnc unitEnc ()) tmNatToUnits m hC0S hUS
      (l := 2 * Lm + 2 * m + 2) (s := 3000 * Lm + 16 * m)
      (by simp only [unitEnc, List.length_nil, hUL]; dsimp only [Lm]; omega) (by omega) (by omega)
    have hC1 := comp_s_flat _ (tmListScanStream tmRepZeroStep) m hPrepS hScanS
      (l := 2 * Lm + 5 * m + 6) (s := 4000 * Lm + 40 * m)
      (by dsimp only [polyEnc] at hScanOutL ⊢; dsimp only [Lm]; omega) (by omega) (by omega)
    have hSndS : (TM2Spec.snd unitEnc polyEnc).spaceOf (listScanRev repZeroStepFn () (List.replicate m ())) ≤ 8 * m + 6 := by
      simp only [tm2Spec_snd_spaceOf, hScanEq.2, unitEnc, List.length_nil, hZL]; omega
    have hC2 := comp_s_flat _ (TM2Spec.snd unitEnc polyEnc) m hC1 hSndS
      (l := 2 * Lm + 5 * m + 6) (s := 5000 * Lm + 70 * m)
      (by rw [hScanEq.2]; dsimp only [polyEnc] at hScanOutL hZL ⊢; dsimp only [Lm]; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev repZeroStepFn () (List.replicate m ())).2 ≤ 6 * m + 1 := by
      have hr := tmListReverse_spaceOf_le natEnc (listScanRev repZeroStepFn () (List.replicate m ())).2
      have hZL' : (listBitEnc natEnc (listScanRev repZeroStepFn () (List.replicate m ())).2).length = 2 * m := by
        rw [hScanEq.2]; exact hZL
      rw [hZL'] at hr; omega
    exact comp_s_flat _ (tmListReverse natEnc) m hC2 hRevS
      (l := 2 * Lm + 5 * m + 6) (s := 6000 * Lm + 100 * m)
      (by rw [hScanEq.2, List.reverse_replicate]; have hZL' : (listBitEnc natEnc (List.replicate m 0)).length = 2 * m := hZL
          dsimp only [Lm]; omega) (by omega) (by omega)

attribute [irreducible] tmReplicateZero

private def mapFstUnitStepFn (p : Unit × (ℕ × Unit)) : List ℕ × Unit := ([p.2.1], ())

private noncomputable def tmMapFstUnitStep :
    TM2Spec (pairBitEnc unitEnc (pairBitEnc natEnc unitEnc)) (pairBitEnc polyEnc unitEnc) mapFstUnitStepFn :=
  let mC := TM2Spec.comp (TM2Spec.snd unitEnc (pairBitEnc natEnc unitEnc)) (TM2Spec.fst natEnc unitEnc)
  let mEm := TM2Spec.comp mC (tmSingleton natEnc)
  let mRaw := TM2Spec.pair mEm (TM2Spec.const (pairBitEnc unitEnc (pairBitEnc natEnc unitEnc)) unitEnc ())
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMapFstUnitStep_cost (p : Unit × (ℕ × Unit)) :
    let W := (natEnc p.2.1).length + 1
    tmMapFstUnitStep.timeOf p ≤ 3000 * W ∧
    tmMapFstUnitStep.spaceOf p ≤ 300 * W := by
  set W := (natEnc p.2.1).length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hP2L : (pairBitEnc natEnc unitEnc p.2).length ≤ 2 * W := by
    rw [pairBitEnc_length natEnc unitEnc]; simp only [unitEnc, List.length_nil]; dsimp only [W]; omega
  have hInL : (pairBitEnc unitEnc (pairBitEnc natEnc unitEnc) p).length ≤ 4 * W := by
    rw [pairBitEnc_length unitEnc (pairBitEnc natEnc unitEnc)]; simp only [unitEnc, List.length_nil]; omega
  have hEmL : (listBitEnc natEnc [p.2.1]).length ≤ 2 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; dsimp only [W]; omega
  have hSndT : (TM2Spec.snd unitEnc (pairBitEnc natEnc unitEnc)).timeOf p ≤ 20 * W := by
    simp only [tm2Spec_snd_timeOf, unitEnc, List.length_nil]; omega
  have hSndS : (TM2Spec.snd unitEnc (pairBitEnc natEnc unitEnc)).spaceOf p ≤ 12 * W := by
    simp only [tm2Spec_snd_spaceOf, unitEnc, List.length_nil]; omega
  have hFstT : (TM2Spec.fst natEnc unitEnc).timeOf p.2 ≤ 20 * W := by
    simp only [tm2Spec_fst_timeOf, unitEnc, List.length_nil]; dsimp only [W]; omega
  have hFstS : (TM2Spec.fst natEnc unitEnc).spaceOf p.2 ≤ 12 * W := by
    simp only [tm2Spec_fst_spaceOf, unitEnc, List.length_nil]; dsimp only [W]; omega
  have hC0T : (TM2Spec.const (pairBitEnc unitEnc (pairBitEnc natEnc unitEnc)) unitEnc ()).timeOf p ≤ 16 * W := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC0S : (TM2Spec.const (pairBitEnc unitEnc (pairBitEnc natEnc unitEnc)) unitEnc ()).spaceOf p ≤ 12 * W := by
    simp only [tm2Spec_const_spaceOf, unitEnc, List.length_nil]; omega
  dsimp only [tmMapFstUnitStep, TM2Spec.weaken]
  constructor
  · have hCT := comp_t (TM2Spec.snd unitEnc (pairBitEnc natEnc unitEnc)) (TM2Spec.fst natEnc unitEnc) p hSndT hFstT
      (l := 8 * W) (by dsimp only [W] at hInL hP2L ⊢; omega)
    have hEmT := comp_t _ (tmSingleton natEnc) p hCT (tmSingleton_cost natEnc p.2.1).1 (l := 8 * W)
      (by dsimp only [W] at hInL hEmL ⊢; omega)
    have hAll := pair_t _ (TM2Spec.const _ unitEnc ()) p hEmT hC0T (l := 8 * W)
      (by simp only [unitEnc, List.length_nil]; omega)
    exact le_trans hAll (by dsimp only [W]; omega)
  · have hCS := comp_s_flat (TM2Spec.snd unitEnc (pairBitEnc natEnc unitEnc)) (TM2Spec.fst natEnc unitEnc) p hSndS hFstS
      (l := 8 * W) (s := 60 * W) (by dsimp only [W] at hInL hP2L ⊢; omega) (by omega) (by omega)
    have hEmS := comp_s_flat _ (tmSingleton natEnc) p hCS (tmSingleton_cost natEnc p.2.1).2
      (l := 8 * W) (s := 150 * W) (by dsimp only [W] at hInL hEmL ⊢; omega) (by omega) (by dsimp only [W]; omega)
    exact pair_s_flat _ (TM2Spec.const _ unitEnc ()) p hEmS hC0S (l := 8 * W) (s := 300 * W)
      (by simp only [unitEnc, List.length_nil]; omega) (by omega) (by omega)

attribute [irreducible] tmMapFstUnitStep

private noncomputable def tmMapFstUnit :
    TM2Spec (listBitEnc (pairBitEnc natEnc unitEnc)) polyEnc (fun xs => xs.map Prod.fst) :=
  let mPrep := TM2Spec.pair (TM2Spec.const (listBitEnc (pairBitEnc natEnc unitEnc)) unitEnc ())
    (TM2Spec.id (listBitEnc (pairBitEnc natEnc unitEnc)))
  let mScan := TM2Spec.comp mPrep (tmListScanStream tmMapFstUnitStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd unitEnc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun xs => by
    have h : ∀ ys : List (ℕ × Unit), (listScanRev mapFstUnitStepFn () ys).2 = (ys.map Prod.fst).reverse := by
      intro ys; induction ys with
      | nil => simp [listScanRev]
      | cons y ys ih =>
        rw [listScanRev]
        have hst : mapFstUnitStepFn ((), y) = ([y.1], ()) := rfl
        rw [hst, ih]; simp
    change (listScanRev mapFstUnitStepFn () xs).2.reverse = xs.map Prod.fst
    rw [h xs, List.reverse_reverse])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmMapFstUnit_cost (xs : List (ℕ × Unit)) :
    let L := (listBitEnc (pairBitEnc natEnc unitEnc) xs).length + 1
    tmMapFstUnit.timeOf xs ≤ 40000 * L ∧
    tmMapFstUnit.spaceOf xs ≤ 600 * L := by
  set L := (listBitEnc (pairBitEnc natEnc unitEnc) xs).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hOutL : ∀ ys : List (ℕ × Unit),
      (listBitEnc natEnc (ys.map Prod.fst)).length ≤ (listBitEnc (pairBitEnc natEnc unitEnc) ys).length := by
    intro ys; induction ys with
    | nil => simp [listBitEnc]
    | cons y ys ih =>
      rw [List.map_cons, listBitEnc_cons_length, listBitEnc_cons_length, pairBitEnc_length natEnc unitEnc]
      simp only [unitEnc, List.length_nil]; omega
  have hScanEq : (listScanRev mapFstUnitStepFn () xs).1 = () ∧
      (listScanRev mapFstUnitStepFn () xs).2 = (xs.map Prod.fst).reverse := by
    have h : ∀ ys : List (ℕ × Unit), (listScanRev mapFstUnitStepFn () ys).1 = () ∧
        (listScanRev mapFstUnitStepFn () ys).2 = (ys.map Prod.fst).reverse := by
      intro ys; induction ys with
      | nil => simp [listScanRev]
      | cons y ys ih =>
        rw [listScanRev]; have hst : mapFstUnitStepFn ((), y) = ([y.1], ()) := rfl
        rw [hst]; exact ⟨ih.1, by rw [ih.2]; simp⟩
    exact h xs
  have hStepT : ∀ ys : List (ℕ × Unit),
      listScanTime unitEnc (pairBitEnc natEnc unitEnc) natEnc mapFstUnitStepFn tmMapFstUnitStep.timeOf () ys ≤
        4000 * (listBitEnc (pairBitEnc natEnc unitEnc) ys).length := by
    intro ys; induction ys with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, listBitEnc_cons_length]
      have hst := tmMapFstUnitStep_cost ((), y)
      dsimp only at hst
      have hyL : (pairBitEnc natEnc unitEnc y).length = 2 * (natEnc y.1).length + 2 := by
        rw [pairBitEnc_length natEnc unitEnc]; simp [unitEnc]
      have hEm : (listBitEnc natEnc [y.1]).length = 2 * (natEnc y.1).length + 2 := by
        rw [listBitEnc_cons_length]; simp [listBitEnc]
      dsimp only [mapFstUnitStepFn] at ih ⊢
      simp only [unitEnc, List.length_nil] at ih ⊢; omega
  have hStepS : ∀ ys : List (ℕ × Unit),
      listScanSpace unitEnc (pairBitEnc natEnc unitEnc) natEnc mapFstUnitStepFn tmMapFstUnitStep.spaceOf () ys ≤
        300 * ((listBitEnc (pairBitEnc natEnc unitEnc) ys).length + 1) := by
    intro ys; induction ys with
    | nil => simp [listScanSpace, unitEnc, listBitEnc]
    | cons y ys ih =>
      rw [listScanSpace, listBitEnc_cons_length]
      have hst := tmMapFstUnitStep_cost ((), y)
      dsimp only at hst
      have hyL : (pairBitEnc natEnc unitEnc y).length = 2 * (natEnc y.1).length + 2 := by
        rw [pairBitEnc_length natEnc unitEnc]; simp [unitEnc]
      have hEm : (listBitEnc natEnc [y.1]).length = 2 * (natEnc y.1).length + 2 := by
        rw [listBitEnc_cons_length]; simp [listBitEnc]
      dsimp only [mapFstUnitStepFn]
      simp only [unitEnc, List.length_nil]
      exact max_le (max_le (by omega) (by omega)) (by omega)
  have hRevL : (listBitEnc natEnc (listScanRev mapFstUnitStepFn () xs).2).length ≤ L := by
    rw [hScanEq.2, listBitEnc_reverse_length]; have := hOutL xs; dsimp only [L]; omega
  have hOutL_xs : (listBitEnc natEnc (xs.map Prod.fst)).length ≤ L := by
    have := hOutL xs; dsimp only [L]; omega
  have hScanT : (tmListScanStream tmMapFstUnitStep).timeOf ((), xs) ≤ 4100 * L := by
    have hs := tmListScanStream_timeOf_le tmMapFstUnitStep ((), xs)
    have ht := hStepT xs
    dsimp only [Prod.fst, Prod.snd] at hs; simp only [unitEnc, List.length_nil] at hs
    dsimp only [L] at hRevL ⊢; omega
  have hScanS : (tmListScanStream tmMapFstUnitStep).spaceOf ((), xs) ≤ 320 * L := by
    have hs := tmListScanStream_spaceOf_le tmMapFstUnitStep ((), xs)
    have hsp := hStepS xs
    dsimp only [Prod.fst, Prod.snd] at hs; simp only [unitEnc, List.length_nil] at hs
    dsimp only [L] at hRevL hsp ⊢; omega
  have hC0T : (TM2Spec.const (listBitEnc (pairBitEnc natEnc unitEnc)) unitEnc ()).timeOf xs ≤ 8 * L := by
    simp only [tm2Spec_const_timeOf]; dsimp only [L]; omega
  have hC0S : (TM2Spec.const (listBitEnc (pairBitEnc natEnc unitEnc)) unitEnc ()).spaceOf xs ≤ 4 * L := by
    simp only [tm2Spec_const_spaceOf, unitEnc, List.length_nil]; dsimp only [L]; omega
  have hIdT : (TM2Spec.id (listBitEnc (pairBitEnc natEnc unitEnc))).timeOf xs ≤ 10 * L := by
    simp only [tm2Spec_id_timeOf]; dsimp only [L]; omega
  have hIdS : (TM2Spec.id (listBitEnc (pairBitEnc natEnc unitEnc))).spaceOf xs ≤ 4 * L := by
    simp only [tm2Spec_id_spaceOf]; dsimp only [L]; omega
  have hPrepL : (pairBitEnc unitEnc (listBitEnc (pairBitEnc natEnc unitEnc)) ((), xs)).length ≤ 3 * L := by
    rw [pairBitEnc_length]; simp only [unitEnc, List.length_nil]; dsimp only [L]; omega
  have hScanOutL : (pairBitEnc unitEnc polyEnc (listScanRev mapFstUnitStepFn () xs)).length ≤ 3 * L := by
    rw [pairBitEnc_length, hScanEq.1]; simp only [unitEnc, List.length_nil]; dsimp only [polyEnc] at hRevL ⊢; omega
  dsimp only [tmMapFstUnit, TM2Spec.weaken]
  constructor
  · have hPrepT := pair_t (TM2Spec.const _ unitEnc ()) (TM2Spec.id _) xs hC0T hIdT (l := 3 * L)
      (by simp only [unitEnc, List.length_nil]; dsimp only [L]; omega)
    have hC1 := comp_t _ (tmListScanStream tmMapFstUnitStep) xs hPrepT hScanT (l := 7 * L)
      (by dsimp only [polyEnc] at hScanOutL ⊢; dsimp only [L]; omega)
    have hSndT : (TM2Spec.snd unitEnc polyEnc).timeOf (listScanRev mapFstUnitStepFn () xs) ≤ 14 * L := by
      simp only [tm2Spec_snd_timeOf, unitEnc, List.length_nil]; dsimp only [polyEnc] at hRevL ⊢; omega
    have hC2 := comp_t _ (TM2Spec.snd unitEnc polyEnc) xs hC1 hSndT (l := 6 * L)
      (by dsimp only [polyEnc] at hScanOutL ⊢; dsimp only [L]; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev mapFstUnitStepFn () xs).2 ≤ 15 * L :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse natEnc) xs hC2 hRevT (l := 5 * L)
      (by rw [hScanEq.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [L]; omega)
    exact le_trans hAll (by omega)
  · have hPrepS := pair_s_flat (TM2Spec.const _ unitEnc ()) (TM2Spec.id _) xs hC0S hIdS
      (l := 3 * L) (s := 20 * L) (by simp only [unitEnc, List.length_nil]; dsimp only [L]; omega) (by omega) (by omega)
    have hC1 := comp_s_flat _ (tmListScanStream tmMapFstUnitStep) xs hPrepS hScanS
      (l := 7 * L) (s := 400 * L) (by dsimp only [polyEnc] at hScanOutL ⊢; dsimp only [L]; omega) (by omega) (by omega)
    have hSndS : (TM2Spec.snd unitEnc polyEnc).spaceOf (listScanRev mapFstUnitStepFn () xs) ≤ 10 * L := by
      simp only [tm2Spec_snd_spaceOf, unitEnc, List.length_nil]; dsimp only [polyEnc] at hRevL ⊢; omega
    have hC2 := comp_s_flat _ (TM2Spec.snd unitEnc polyEnc) xs hC1 hSndS
      (l := 6 * L) (s := 480 * L) (by dsimp only [polyEnc] at hScanOutL ⊢; dsimp only [L]; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev mapFstUnitStepFn () xs).2 ≤ 5 * L :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)
    exact comp_s_flat _ (tmListReverse natEnc) xs hC2 hRevS
      (l := 5 * L) (s := 600 * L) (by rw [hScanEq.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [L]; omega) (by omega) (by omega)

attribute [irreducible] tmMapFstUnit

/-- Truncate or zero-pad `(m, f) ↦ polyPadTrunc m f` on `FinTM2` in linear time
`O((m + 1) * |m| + |f|)` and linear space `O(|m| + m + |f|)`. -/
noncomputable def tmPolyPadTrunc :
    TM2Spec (pairBitEnc natEnc polyEnc) polyEnc (fun p => polyPadTrunc p.1 p.2) :=
  let mRepZ := TM2Spec.comp (TM2Spec.fst natEnc polyEnc) tmReplicateZero
  let mApp := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc polyEnc) mRepZ) (tmListAppend natEnc)
  let mU := TM2Spec.comp (TM2Spec.fst natEnc polyEnc) tmNatToUnits
  let mZip := TM2Spec.comp (TM2Spec.pair mApp mU) (tmListZip natEnc unitEnc)
  let mRaw := TM2Spec.comp mZip tmMapFstUnit
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolyPadTrunc_cost (p : ℕ × List ℕ) :
    let Lm := (natEnc p.1).length + 1
    let Lf := (polyEnc p.2).length
    tmPolyPadTrunc.timeOf p ≤ 5 * 10 ^ 7 * ((p.1 + 1) * Lm + Lf) ∧
    tmPolyPadTrunc.spaceOf p ≤ 30000 * Lm + 20000 * p.1 + 10000 * Lf := by
  set m := p.1; set f := p.2
  set Lm := (natEnc m).length + 1
  set Lf := (polyEnc f).length
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hmLm : m + 1 ≤ (m + 1) * Lm := Nat.le_mul_of_pos_right _ hLm1
  have hLm_mLm : Lm ≤ (m + 1) * Lm := Nat.le_mul_of_pos_left _ (by omega)
  have hInL : (pairBitEnc natEnc polyEnc p).length ≤ 2 * Lm + Lf := by
    rw [pairBitEnc_length natEnc polyEnc]; dsimp only [m, f, Lm, Lf]; omega
  have hZL : (listBitEnc natEnc (List.replicate m 0)).length = 2 * m := listBitEnc_replicate_zero m
  have hUL : (listBitEnc unitEnc (List.replicate m ())).length = 2 * m := listBitEnc_unitEnc_replicate m
  have hAppL : (listBitEnc natEnc (f ++ List.replicate m 0)).length = Lf + 2 * m := by
    rw [listBitEnc_append, List.length_append, hZL]
  have hZipL : (listBitEnc (pairBitEnc natEnc unitEnc) ((f ++ List.replicate m 0).zip (List.replicate m ()))).length ≤
      2 * (Lf + 2 * m) + 2 * m := by
    have hz := listBitEnc_zip_length_le natEnc unitEnc (f ++ List.replicate m 0) (List.replicate m ())
    rw [hAppL, hUL] at hz; exact hz
  have hOutL : (listBitEnc natEnc (polyPadTrunc m f)).length ≤ Lf + 2 * m := polyEnc_polyPadTrunc_le m f
  have hFstT : (TM2Spec.fst natEnc polyEnc).timeOf p ≤ 14 * Lm + 4 * Lf := by
    simp only [tm2Spec_fst_timeOf]; dsimp only [m, f, Lm, Lf]; omega
  have hFstS : (TM2Spec.fst natEnc polyEnc).spaceOf p ≤ 8 * Lm + 4 * Lf := by
    simp only [tm2Spec_fst_spaceOf]; dsimp only [m, f, Lm, Lf]; omega
  have hSndT : (TM2Spec.snd natEnc polyEnc).timeOf p ≤ 14 * Lm + 4 * Lf := by
    simp only [tm2Spec_snd_timeOf]; dsimp only [m, f, Lm, Lf]; omega
  have hSndS : (TM2Spec.snd natEnc polyEnc).spaceOf p ≤ 8 * Lm + 4 * Lf := by
    simp only [tm2Spec_snd_spaceOf]; dsimp only [m, f, Lm, Lf]; omega
  have hRepC := tmReplicateZero_cost m
  have hRepT : tmReplicateZero.timeOf m ≤ 500000 * ((m + 1) * Lm) := by
    dsimp only at hRepC
    have hr : 500000 * (m + 1) * Lm = 500000 * ((m + 1) * Lm) := by ring
    exact le_trans hRepC.1 (le_of_eq hr)
  have hRepS : tmReplicateZero.spaceOf m ≤ 6000 * Lm + 100 * m := hRepC.2
  have hUT : tmNatToUnits.timeOf m ≤ 26000 * ((m + 1) * Lm) := by
    have ht := tmNatToUnits_timeOf_le m
    have hr : 26000 * (m + 1) * Lm = 26000 * ((m + 1) * Lm) := by ring
    dsimp only [Lm] at hr ⊢; rw [hr] at ht; exact ht
  have hUS : tmNatToUnits.spaceOf m ≤ 2500 * Lm + 4 * m := by
    have hs := tmNatToUnits_spaceOf_le m; dsimp only [Lm]; omega
  have hMapC := tmMapFstUnit_cost ((f ++ List.replicate m 0).zip (List.replicate m ()))
  have hMapT : tmMapFstUnit.timeOf ((f ++ List.replicate m 0).zip (List.replicate m ())) ≤
      40000 * (2 * Lf + 6 * m + 1) := by dsimp only at hMapC; omega
  have hMapS : tmMapFstUnit.spaceOf ((f ++ List.replicate m 0).zip (List.replicate m ())) ≤
      600 * (2 * Lf + 6 * m + 1) := by dsimp only at hMapC; omega
  have hPairAppL : (pairBitEnc polyEnc polyEnc (f, List.replicate m 0)).length ≤ 2 * Lf + 2 * m + 2 := by
    rw [pairBitEnc_length]; dsimp only [polyEnc, Lf]; rw [hZL]; omega
  have hPairZipL : (pairBitEnc polyEnc (listBitEnc unitEnc) (f ++ List.replicate m 0, List.replicate m ())).length ≤
      2 * Lf + 6 * m + 2 := by
    rw [pairBitEnc_length]; dsimp only [polyEnc]; rw [hAppL, hUL]; omega
  dsimp only [tmPolyPadTrunc, TM2Spec.weaken]
  constructor
  · have hRZ_T := comp_t (TM2Spec.fst natEnc polyEnc) tmReplicateZero p hFstT hRepT (l := 4 * Lm + Lf + 2 * m)
      (by dsimp only [m, f, Lm, Lf, polyEnc] at hInL hZL ⊢; omega)
    have hPA_T := pair_t (TM2Spec.snd natEnc polyEnc) _ p hSndT hRZ_T (l := 4 * Lm + 2 * Lf + 2 * m)
      (by dsimp only [m, f, Lm, Lf, polyEnc] at hInL hZL ⊢; omega)
    have hApp_T := comp_t _ (tmListAppend natEnc) p hPA_T (tmListAppend_timeOf_le natEnc (f, List.replicate m 0))
      (l := 4 * Lm + 4 * Lf + 4 * m + 4)
      (by dsimp only [m, f, polyEnc] at hInL hPairAppL hAppL ⊢; omega)
    have hU_T := comp_t (TM2Spec.fst natEnc polyEnc) tmNatToUnits p hFstT hUT (l := 4 * Lm + Lf + 2 * m)
      (by dsimp only [m, f, Lm, Lf, polyEnc] at hInL hUL ⊢; omega)
    have hPZ_T := pair_t _ _ p hApp_T hU_T (l := 4 * Lm + 2 * Lf + 4 * m)
      (by dsimp only [m, f, polyEnc] at hInL hAppL hUL ⊢; omega)
    have hZip_T := comp_t _ (tmListZip natEnc unitEnc) p hPZ_T
      (tmListZip_timeOf_le natEnc unitEnc (f ++ List.replicate m 0, List.replicate m ()))
      (l := 4 * Lm + 5 * Lf + 12 * m + 4)
      (by dsimp only [m, f, polyEnc] at hInL hPairZipL hZipL ⊢; omega)
    have hAll := comp_t _ tmMapFstUnit p hZip_T hMapT (l := 4 * Lm + 4 * Lf + 8 * m + 2)
      (by dsimp only [m, f, polyEnc, polyPadTrunc] at hInL hZipL hOutL ⊢; omega)
    dsimp only [Prod.fst, Prod.snd] at hAll
    rw [hAppL, hUL, hZL] at hAll
    have hLf' : (listBitEnc natEnc f).length = Lf := rfl
    rw [hLf'] at hAll
    exact le_trans hAll (by omega)
  · have hRZ_S := comp_s_flat (TM2Spec.fst natEnc polyEnc) tmReplicateZero p hFstS hRepS
      (l := 4 * Lm + Lf + 2 * m) (s := 7000 * Lm + 200 * m + 20 * Lf)
      (by dsimp only [m, f, Lm, Lf, polyEnc] at hInL hZL ⊢; omega) (by omega) (by omega)
    have hPA_S := pair_s_flat (TM2Spec.snd natEnc polyEnc) _ p hSndS hRZ_S
      (l := 4 * Lm + 2 * Lf + 2 * m) (s := 8000 * Lm + 300 * m + 40 * Lf)
      (by dsimp only [m, f, Lm, Lf, polyEnc] at hInL hZL ⊢; omega) (by omega) (by omega)
    have hApp_S := comp_s_flat _ (tmListAppend natEnc) p hPA_S (tmListAppend_spaceOf_le natEnc (f, List.replicate m 0))
      (l := 4 * Lm + 4 * Lf + 4 * m + 4) (s := 9000 * Lm + 400 * m + 100 * Lf)
      (by dsimp only [m, f, polyEnc] at hInL hPairAppL hAppL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [hZL]; have hLf' : (listBitEnc natEnc f).length = Lf := rfl; rw [hLf']; omega)
    have hU_S := comp_s_flat (TM2Spec.fst natEnc polyEnc) tmNatToUnits p hFstS hUS
      (l := 4 * Lm + Lf + 2 * m) (s := 3000 * Lm + 100 * m + 20 * Lf)
      (by dsimp only [m, f, Lm, Lf, polyEnc] at hInL hUL ⊢; omega) (by omega) (by omega)
    have hPZ_S := pair_s_flat _ _ p hApp_S hU_S (l := 4 * Lm + 2 * Lf + 4 * m)
      (s := 10000 * Lm + 500 * m + 200 * Lf)
      (by dsimp only [m, f, polyEnc] at hInL hAppL hUL ⊢; omega) (by omega) (by omega)
    have hZip_S := comp_s_flat _ (tmListZip natEnc unitEnc) p hPZ_S
      (tmListZip_spaceOf_le natEnc unitEnc (f ++ List.replicate m 0, List.replicate m ()))
      (l := 4 * Lm + 5 * Lf + 12 * m + 4) (s := 15000 * Lm + 1000 * m + 1000 * Lf)
      (by dsimp only [m, f, polyEnc] at hInL hPairZipL hZipL ⊢; omega)
      (by omega) (by dsimp only [Prod.fst, Prod.snd]; rw [hAppL, hUL]; omega)
    exact comp_s_flat _ tmMapFstUnit p hZip_S hMapS
      (l := 4 * Lm + 4 * Lf + 8 * m + 2) (s := 30000 * Lm + 20000 * m + 10000 * Lf)
      (by dsimp only [m, f, polyEnc, polyPadTrunc] at hInL hZipL hOutL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmPolyPadTrunc

/-! ### FinTM2 Compilation of `polyAddModQ` and `polySubModQ` -/

private def addModQStepFn (p : ℕ × (ℕ × ℕ)) : List ℕ × ℕ :=
  ([(p.2.1 + p.2.2) % p.1], p.1)

private noncomputable def tmAddModQStep :
    TM2Spec (pairBitEnc natEnc nat2Enc) (pairBitEnc polyEnc natEnc) addModQStepFn :=
  let mSum := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) tmNatAdd
  let mMod := TM2Spec.comp (TM2Spec.pair mSum (TM2Spec.fst natEnc nat2Enc)) tmNatMod
  let mRaw := TM2Spec.pair (TM2Spec.comp mMod (tmSingleton natEnc)) (TM2Spec.fst natEnc nat2Enc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmAddModQStep_cost (p : ℕ × (ℕ × ℕ)) :
    let W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 2
    tmAddModQStep.timeOf p ≤ 2 * 10 ^ 10 * W ^ 2 ∧
    tmAddModQStep.spaceOf p ≤ 80000 * W := by
  set W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.2).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 5 * W := by
    rw [pairBitEnc_length natEnc nat2Enc]; dsimp only [W] at hN2L ⊢; omega
  have hSumL : (natEnc (p.2.1 + p.2.2)).length ≤ W :=
    le_trans (natEnc_length_add_le p.2.1 p.2.2) (by dsimp only [W]; omega)
  have hModL : (natEnc ((p.2.1 + p.2.2) % p.1)).length ≤ W :=
    le_trans (natEnc_length_mod_le _ _) hSumL
  have hEmL : (listBitEnc natEnc [(p.2.1 + p.2.2) % p.1]).length ≤ 3 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hPairL : (nat2Enc (p.2.1 + p.2.2, p.1)).length ≤ 4 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, W] at hSumL ⊢; omega
  have hFstT : (TM2Spec.fst natEnc nat2Enc).timeOf p ≤ 20 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst natEnc nat2Enc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [W] at hN2L ⊢; omega
  have hSndT : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 20 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [W] at hN2L ⊢; omega
  have hSndS : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [W] at hN2L ⊢; omega
  have hModT : tmNatMod.timeOf (p.2.1 + p.2.2, p.1) ≤ 15 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (p.2.1 + p.2.2, p.1)
    dsimp only [Prod.fst, Prod.snd] at ht
    have hsq : ((natEnc (p.2.1 + p.2.2)).length + (natEnc p.1).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have : (natEnc (p.2.1 + p.2.2)).length + (natEnc p.1).length + 1 ≤ 2 * W := by dsimp only [W] at hSumL ⊢; omega
      nlinarith only [this]
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hModS : tmNatMod.spaceOf (p.2.1 + p.2.2, p.1) ≤ 55000 * W := by
    have hs := tmNatMod_spaceOf_le (p.2.1 + p.2.2, p.1)
    dsimp only [Prod.fst, Prod.snd] at hs
    have := natEnc_length_add_le p.2.1 p.2.2; dsimp only [W]; omega
  dsimp only [tmAddModQStep, TM2Spec.weaken]
  have hSingC := tmSingleton_cost natEnc ((p.2.1 + p.2.2) % p.1)
  constructor
  · have hSumT : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) tmNatAdd).timeOf p ≤ 600 * W :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) tmNatAdd p hSndT (tmNatAdd_timeOf_le p.2) (l := 10 * W) (by omega))
        (by dsimp only [W]; omega)
    have hPT := pair_t _ (TM2Spec.fst natEnc nat2Enc) p hSumT hFstT (l := 8 * W) (by dsimp only [W] at hInL hSumL ⊢; omega)
    have hMT := comp_t _ tmNatMod p hPT hModT (l := 12 * W) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hEmT := comp_t _ (tmSingleton natEnc) p hMT hSingC.1 (l := 10 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := pair_t _ (TM2Spec.fst natEnc nat2Enc) p hEmT hFstT (l := 10 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL hEmL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hSumS := comp_s_flat (TM2Spec.snd natEnc nat2Enc) tmNatAdd p hSndS (tmNatAdd_spaceOf_le p.2)
      (l := 10 * W) (s := 200 * W) (by omega) (by omega) (by dsimp only [W]; omega)
    have hPS := pair_s_flat _ (TM2Spec.fst natEnc nat2Enc) p hSumS hFstS (l := 8 * W) (s := 300 * W)
      (by dsimp only [W] at hInL hSumL ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ tmNatMod p hPS hModS (l := 12 * W) (s := 60000 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hEmS := comp_s_flat _ (tmSingleton natEnc) p hMS hSingC.2 (l := 10 * W) (s := 70000 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact pair_s_flat _ (TM2Spec.fst natEnc nat2Enc) p hEmS hFstS (l := 10 * W) (s := 80000 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL hEmL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmAddModQStep

private def subModQStepFn (p : ℕ × (ℕ × ℕ)) : List ℕ × ℕ :=
  ([(p.2.1 + p.1 - p.2.2 % p.1) % p.1], p.1)

private noncomputable def tmSubModQStep :
    TM2Spec (pairBitEnc natEnc nat2Enc) (pairBitEnc polyEnc natEnc) subModQStepFn :=
  let mQ := TM2Spec.fst natEnc nat2Enc
  let mA := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mAQ := TM2Spec.comp (TM2Spec.pair mA mQ) tmNatAdd
  let mBQ := TM2Spec.comp (TM2Spec.pair mB mQ) tmNatMod
  let mDiff := TM2Spec.comp (TM2Spec.pair mAQ mBQ) tmNatSub
  let mMod := TM2Spec.comp (TM2Spec.pair mDiff mQ) tmNatMod
  let mRaw := TM2Spec.pair (TM2Spec.comp mMod (tmSingleton natEnc)) mQ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmSubModQStep_cost (p : ℕ × (ℕ × ℕ)) :
    let W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 2
    tmSubModQStep.timeOf p ≤ 10 ^ 11 * W ^ 2 ∧
    tmSubModQStep.spaceOf p ≤ 150000 * W := by
  set W := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.2).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 5 * W := by
    rw [pairBitEnc_length natEnc nat2Enc]; dsimp only [W] at hN2L ⊢; omega
  have hAQL : (natEnc (p.2.1 + p.1)).length ≤ W := le_trans (natEnc_length_add_le p.2.1 p.1) (by dsimp only [W]; omega)
  have hBQL : (natEnc (p.2.2 % p.1)).length ≤ W := le_trans (natEnc_length_mod_le p.2.2 p.1) (by dsimp only [W]; omega)
  have hDiffL : (natEnc (p.2.1 + p.1 - p.2.2 % p.1)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hAQL
  have hModL : (natEnc ((p.2.1 + p.1 - p.2.2 % p.1) % p.1)).length ≤ W := le_trans (natEnc_length_mod_le _ _) hDiffL
  have hEmL : (listBitEnc natEnc [(p.2.1 + p.1 - p.2.2 % p.1) % p.1]).length ≤ 3 * W := by
    rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hPAQL : (nat2Enc (p.2.1, p.1)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hPBQL : (nat2Enc (p.2.2, p.1)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hPDL : (nat2Enc (p.2.1 + p.1, p.2.2 % p.1)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only; omega
  have hPML : (nat2Enc (p.2.1 + p.1 - p.2.2 % p.1, p.1)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [W] at hDiffL ⊢; omega
  have hQT : (TM2Spec.fst natEnc nat2Enc).timeOf p ≤ 20 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [W] at hN2L ⊢; omega
  have hQS : (TM2Spec.fst natEnc nat2Enc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [W] at hN2L ⊢; omega
  have hSndT : (TM2Spec.snd natEnc nat2Enc).timeOf p ≤ 20 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [W] at hN2L ⊢; omega
  have hSndS : (TM2Spec.snd natEnc nat2Enc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [W] at hN2L ⊢; omega
  have hA0T : (TM2Spec.fst natEnc natEnc).timeOf p.2 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [W]; omega
  have hA0S : (TM2Spec.fst natEnc natEnc).spaceOf p.2 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [W]; omega
  have hB0T : (TM2Spec.snd natEnc natEnc).timeOf p.2 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [W]; omega
  have hB0S : (TM2Spec.snd natEnc natEnc).spaceOf p.2 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [W]; omega
  have hMod1T : tmNatMod.timeOf (p.2.2, p.1) ≤ 6 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (p.2.2, p.1); dsimp only [Prod.fst, Prod.snd] at ht
    have hsq : ((natEnc p.2.2).length + (natEnc p.1).length + 1) ^ 2 ≤ W ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [W]; omega) 2
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hMod1S : tmNatMod.spaceOf (p.2.2, p.1) ≤ 44000 * W := by
    have hs := tmNatMod_spaceOf_le (p.2.2, p.1); dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W]; omega
  have hMod2T : tmNatMod.timeOf (p.2.1 + p.1 - p.2.2 % p.1, p.1) ≤ 15 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (p.2.1 + p.1 - p.2.2 % p.1, p.1); dsimp only [Prod.fst, Prod.snd] at ht
    have hsq : ((natEnc (p.2.1 + p.1 - p.2.2 % p.1)).length + (natEnc p.1).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have : (natEnc (p.2.1 + p.1 - p.2.2 % p.1)).length + (natEnc p.1).length + 1 ≤ 2 * W := by dsimp only [W] at hDiffL ⊢; omega
      nlinarith only [this]
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hMod2S : tmNatMod.spaceOf (p.2.1 + p.1 - p.2.2 % p.1, p.1) ≤ 66000 * W := by
    have hs := tmNatMod_spaceOf_le (p.2.1 + p.1 - p.2.2 % p.1, p.1); dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W] at hDiffL ⊢; omega
  have hAddT0 : tmNatAdd.timeOf (p.2.1, p.1) ≤ 60 * W := by
    have ht := tmNatAdd_timeOf_le (p.2.1, p.1); dsimp only [Prod.fst, Prod.snd] at ht; dsimp only [W]; omega
  have hAddS0 : tmNatAdd.spaceOf (p.2.1, p.1) ≤ 40 * W := by
    have hs := tmNatAdd_spaceOf_le (p.2.1, p.1); dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W]; omega
  have hSubT0 : tmNatSub.timeOf (p.2.1 + p.1, p.2.2 % p.1) ≤ 60 * W := by
    have ht := tmNatSub_timeOf_le (p.2.1 + p.1, p.2.2 % p.1); dsimp only [Prod.fst, Prod.snd] at ht; omega
  have hSubS0 : tmNatSub.spaceOf (p.2.1 + p.1, p.2.2 % p.1) ≤ 40 * W := by
    have hs := tmNatSub_spaceOf_le (p.2.1 + p.1, p.2.2 % p.1); dsimp only [Prod.fst, Prod.snd] at hs; omega
  have hSingC := tmSingleton_cost natEnc ((p.2.1 + p.1 - p.2.2 % p.1) % p.1)
  dsimp only [tmSubModQStep, TM2Spec.weaken]
  constructor
  · have hAT : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 300 * W :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSndT hA0T (l := 10 * W) (by dsimp only [W] at hInL hN2L ⊢; omega)) (by omega)
    have hBT : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 300 * W :=
      le_trans (comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSndT hB0T (l := 10 * W) (by dsimp only [W] at hInL hN2L ⊢; omega)) (by omega)
    have hPAQ := pair_t _ (TM2Spec.fst natEnc nat2Enc) p hAT hQT (l := 8 * W) (by dsimp only [W] at hInL ⊢; omega)
    have hAQT : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) (TM2Spec.fst natEnc nat2Enc)) tmNatAdd).timeOf p ≤ 3000 * W :=
      le_trans (comp_t _ tmNatAdd p hPAQ hAddT0 (l := 10 * W) (by dsimp only [nat2Enc] at hPAQL; dsimp only [Prod.fst, Prod.snd]; omega)) (by omega)
    have hPBQ := pair_t _ (TM2Spec.fst natEnc nat2Enc) p hBT hQT (l := 8 * W) (by dsimp only [W] at hInL ⊢; omega)
    have hBQT := comp_t _ tmNatMod p hPBQ hMod1T (l := 10 * W) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hPD := pair_t _ _ p hAQT hBQT (l := 8 * W) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hDiffT := comp_t _ tmNatSub p hPD hSubT0 (l := 12 * W) (by dsimp only [nat2Enc] at hPDL; dsimp only [Prod.fst, Prod.snd]; omega)
    have hPM := pair_t _ (TM2Spec.fst natEnc nat2Enc) p hDiffT hQT (l := 8 * W) (by dsimp only [Prod.fst, Prod.snd, W] at hInL hDiffL ⊢; omega)
    have hMT := comp_t _ tmNatMod p hPM hMod2T (l := 12 * W) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hEmT := comp_t _ (tmSingleton natEnc) p hMT hSingC.1 (l := 10 * W) (by dsimp only [Prod.fst, Prod.snd]; omega)
    have hAll := pair_t _ (TM2Spec.fst natEnc nat2Enc) p hEmT hQT (l := 10 * W) (by dsimp only [Prod.fst, Prod.snd, W] at hInL hEmL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hAS := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p hSndS hA0S (l := 10 * W) (s := 80 * W)
      (by dsimp only [W] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hBS := comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p hSndS hB0S (l := 10 * W) (s := 80 * W)
      (by dsimp only [W] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hPAQ := pair_s_flat _ (TM2Spec.fst natEnc nat2Enc) p hAS hQS (l := 8 * W) (s := 150 * W)
      (by dsimp only [W] at hInL ⊢; omega) (by omega) (by omega)
    have hAQS := comp_s_flat _ tmNatAdd p hPAQ hAddS0 (l := 10 * W) (s := 300 * W)
      (by dsimp only [nat2Enc] at hPAQL; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hPBQ := pair_s_flat _ (TM2Spec.fst natEnc nat2Enc) p hBS hQS (l := 8 * W) (s := 150 * W)
      (by dsimp only [W] at hInL ⊢; omega) (by omega) (by omega)
    have hBQS := comp_s_flat _ tmNatMod p hPBQ hMod1S (l := 10 * W) (s := 50000 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hPD := pair_s_flat _ _ p hAQS hBQS (l := 8 * W) (s := 55000 * W) (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hDiffS := comp_s_flat _ tmNatSub p hPD hSubS0
      (l := 12 * W) (s := 60000 * W) (by dsimp only [nat2Enc] at hPDL; dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hPM := pair_s_flat _ (TM2Spec.fst natEnc nat2Enc) p hDiffS hQS (l := 8 * W) (s := 65000 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL hDiffL ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ tmNatMod p hPM hMod2S (l := 12 * W) (s := 135000 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    have hEmS := comp_s_flat _ (tmSingleton natEnc) p hMS hSingC.2 (l := 10 * W) (s := 142000 * W)
      (by dsimp only [Prod.fst, Prod.snd]; omega) (by omega) (by omega)
    exact pair_s_flat _ (TM2Spec.fst natEnc nat2Enc) p hEmS hQS (l := 10 * W) (s := 150000 * W)
      (by dsimp only [Prod.fst, Prod.snd, W] at hInL hEmL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmSubModQStep

/-- Shared prep for `tmPolyAddModQ` / `tmPolySubModQ`:
`((q, m), (f, g)) ↦ (q, (polyPadTrunc m f).zip (polyPadTrunc m g))`. -/
private noncomputable def tmPolyPairPrep :
    TM2Spec poly2InEnc (pairBitEnc natEnc (listBitEnc nat2Enc))
      (fun p => (p.1.1, (polyPadTrunc p.1.2 p.2.1).zip (polyPadTrunc p.1.2 p.2.2))) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc)
  let mM := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)
  let mF := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  let mG := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  let mPF := TM2Spec.comp (TM2Spec.pair mM mF) tmPolyPadTrunc
  let mPG := TM2Spec.comp (TM2Spec.pair mM mG) tmPolyPadTrunc
  let mZ := TM2Spec.comp (TM2Spec.pair mPF mPG) (tmListZip natEnc natEnc)
  let mRaw := TM2Spec.pair mQ mZ
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPolyPairPrep_cost (p : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    let Lm := (natEnc p.1.2).length + 1
    let Lq := (natEnc p.1.1).length + 1
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + Lq + Lm
    tmPolyPairPrep.timeOf p ≤ 2 * 10 ^ 9 * ((p.1.2 + 1) * Lm + S) ∧
    tmPolyPairPrep.spaceOf p ≤ 80000 * (p.1.2 + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2.1; set g := p.2.2
  set Lm := (natEnc m).length + 1
  set Lq := (natEnc q).length + 1
  set S := (polyEnc f).length + (polyEnc g).length + Lq + Lm
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hmLm : m + 1 ≤ (m + 1) * Lm := Nat.le_mul_of_pos_right _ hLm1
  have hN2L : (nat2Enc p.1).length ≤ 3 * (Lq + Lm) := by rw [nat2Enc_length]; dsimp only [q, m, Lq, Lm]; omega
  have hP2L : (pairBitEnc polyEnc polyEnc p.2).length ≤ 2 * (polyEnc f).length + (polyEnc g).length + 2 := by
    rw [pairBitEnc_length]; dsimp only [f, g]; omega
  have hInL : (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) p).length ≤ 9 * S := by
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc)]; dsimp only [S] at hN2L hP2L ⊢; omega
  have hPFL : (polyEnc (polyPadTrunc m f)).length ≤ S + 2 * m := by
    have := polyEnc_polyPadTrunc_le m f; dsimp only [S]; omega
  have hPGL : (polyEnc (polyPadTrunc m g)).length ≤ S + 2 * m := by
    have := polyEnc_polyPadTrunc_le m g; dsimp only [S]; omega
  have hZL : (listBitEnc nat2Enc ((polyPadTrunc m f).zip (polyPadTrunc m g))).length ≤ 4 * S + 8 * m := by
    have := listBitEnc_zip_length_le natEnc natEnc (polyPadTrunc m f) (polyPadTrunc m g)
    dsimp only [polyEnc] at hPFL hPGL; dsimp only [nat2Enc]; omega
  have hFstT : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf p ≤ 30 * S := by
    simp only [tm2Spec_fst_timeOf]; omega
  have hFstS : (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf p ≤ 20 * S := by
    simp only [tm2Spec_fst_spaceOf]; omega
  have hSndT : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).timeOf p ≤ 30 * S := by
    simp only [tm2Spec_snd_timeOf]; omega
  have hSndS : (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)).spaceOf p ≤ 20 * S := by
    simp only [tm2Spec_snd_spaceOf]; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, m, Lq, Lm, S]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, m, Lq, Lm, S]; omega
  have hM0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, m, Lq, Lm, S]; omega
  have hM0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, m, Lq, Lm, S]; omega
  have hF0T : (TM2Spec.fst polyEnc polyEnc).timeOf p.2 ≤ 12 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [f, g, S]; omega
  have hF0S : (TM2Spec.fst polyEnc polyEnc).spaceOf p.2 ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [f, g, S]; omega
  have hG0T : (TM2Spec.snd polyEnc polyEnc).timeOf p.2 ≤ 12 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [f, g, S]; omega
  have hG0S : (TM2Spec.snd polyEnc polyEnc).spaceOf p.2 ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [f, g, S]; omega
  have hPadFC := tmPolyPadTrunc_cost (m, f)
  have hPadGC := tmPolyPadTrunc_cost (m, g)
  have hPadFT : tmPolyPadTrunc.timeOf (m, f) ≤ 5 * 10 ^ 7 * ((m + 1) * Lm + S) := by dsimp only at hPadFC; dsimp only [Lm, S] at hPadFC ⊢; omega
  have hPadFS : tmPolyPadTrunc.spaceOf (m, f) ≤ 30000 * S + 20000 * m := by dsimp only at hPadFC; dsimp only [Lm, S] at hPadFC ⊢; omega
  have hPadGT : tmPolyPadTrunc.timeOf (m, g) ≤ 5 * 10 ^ 7 * ((m + 1) * Lm + S) := by dsimp only at hPadGC; dsimp only [Lm, S] at hPadGC ⊢; omega
  have hPadGS : tmPolyPadTrunc.spaceOf (m, g) ≤ 30000 * S + 20000 * m := by dsimp only at hPadGC; dsimp only [Lm, S] at hPadGC ⊢; omega
  have hPMFL : (pairBitEnc natEnc polyEnc (m, f)).length ≤ 3 * S := by rw [pairBitEnc_length]; dsimp only [Lm, S]; omega
  have hPMGL : (pairBitEnc natEnc polyEnc (m, g)).length ≤ 3 * S := by rw [pairBitEnc_length]; dsimp only [Lm, S]; omega
  have hPPFGL : (pairBitEnc polyEnc polyEnc (polyPadTrunc m f, polyPadTrunc m g)).length ≤ 4 * S + 6 * m := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hZipT0 : (tmListZip natEnc natEnc).timeOf (polyPadTrunc m f, polyPadTrunc m g) ≤ 600 * S + 1200 * m + 300 := by
    have ht := tmListZip_timeOf_le natEnc natEnc (polyPadTrunc m f, polyPadTrunc m g)
    dsimp only [Prod.fst, Prod.snd] at ht; dsimp only [polyEnc] at hPFL hPGL; omega
  have hZipS0 : (tmListZip natEnc natEnc).spaceOf (polyPadTrunc m f, polyPadTrunc m g) ≤ 100 * S + 200 * m + 100 := by
    have hs := tmListZip_spaceOf_le natEnc natEnc (polyPadTrunc m f, polyPadTrunc m g)
    dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [polyEnc] at hPFL hPGL; omega
  dsimp only [tmPolyPairPrep, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * S :=
      le_trans (comp_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc) p hFstT hQ0T
        (l := 16 * S) (by dsimp only [q, m, Lq, Lm, S] at hInL hN2L ⊢; omega)) (by omega)
    have hMT : (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * S :=
      le_trans (comp_t (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc) p hFstT hM0T
        (l := 16 * S) (by dsimp only [q, m, Lq, Lm, S] at hInL hN2L ⊢; omega)) (by omega)
    have hFT : (TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)).timeOf p ≤ 400 * S :=
      le_trans (comp_t (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc) p hSndT hF0T
        (l := 16 * S) (by dsimp only [f, g, S] at hInL hP2L ⊢; omega)) (by omega)
    have hGT : (TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)).timeOf p ≤ 400 * S :=
      le_trans (comp_t (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc) p hSndT hG0T
        (l := 16 * S) (by dsimp only [f, g, S] at hInL hP2L ⊢; omega)) (by omega)
    have hP1 := pair_t _ _ p hMT hFT (l := 12 * S) (by dsimp only [m, f, Lm, S] at hInL ⊢; omega)
    have hPFT := comp_t _ tmPolyPadTrunc p hP1 hPadFT (l := 14 * S + 2 * m) (by dsimp only [m, f, Prod.fst, Prod.snd] at hPMFL hPFL ⊢; omega)
    have hP2 := pair_t _ _ p hMT hGT (l := 12 * S) (by dsimp only [m, g, Lm, S] at hInL ⊢; omega)
    have hPGT := comp_t _ tmPolyPadTrunc p hP2 hPadGT (l := 14 * S + 2 * m) (by dsimp only [m, g, Prod.fst, Prod.snd] at hPMGL hPGL ⊢; omega)
    have hPZ := pair_t _ _ p hPFT hPGT (l := 12 * S + 4 * m) (by dsimp only [m, f, g, Prod.fst, Prod.snd] at hPFL hPGL ⊢; omega)
    have hZT := comp_t _ (tmListZip natEnc natEnc) p hPZ hZipT0
      (l := 18 * S + 14 * m) (by dsimp only [polyEnc] at hPPFGL; dsimp only [nat2Enc] at hZL; dsimp only [m, f, g, Prod.fst, Prod.snd] at hPPFGL hZL ⊢; omega)
    have hAll := pair_t _ _ p hQT hZT (l := 14 * S + 8 * m) (by dsimp only [nat2Enc] at hZL; dsimp only [q, m, f, g, Lq, S, Prod.fst, Prod.snd] at hInL hZL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hQS := comp_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc) p hFstS hQ0S
      (l := 16 * S) (s := 80 * S) (by dsimp only [q, m, Lq, Lm, S] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc) p hFstS hM0S
      (l := 16 * S) (s := 80 * S) (by dsimp only [q, m, Lq, Lm, S] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hFS := comp_s_flat (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc) p hSndS hF0S
      (l := 16 * S) (s := 80 * S) (by dsimp only [f, g, S] at hInL hP2L ⊢; omega) (by omega) (by omega)
    have hGS := comp_s_flat (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc) p hSndS hG0S
      (l := 16 * S) (s := 80 * S) (by dsimp only [f, g, S] at hInL hP2L ⊢; omega) (by omega) (by omega)
    have hP1 := pair_s_flat _ _ p hMS hFS (l := 12 * S) (s := 200 * S) (by dsimp only [m, f, Lm, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPFS := comp_s_flat _ tmPolyPadTrunc p hP1 hPadFS (l := 14 * S + 2 * m) (s := 32000 * S + 22000 * m)
      (by dsimp only [m, f, Prod.fst, Prod.snd] at hPMFL hPFL ⊢; omega) (by omega) (by omega)
    have hP2 := pair_s_flat _ _ p hMS hGS (l := 12 * S) (s := 200 * S) (by dsimp only [m, g, Lm, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPGS := comp_s_flat _ tmPolyPadTrunc p hP2 hPadGS (l := 14 * S + 2 * m) (s := 32000 * S + 22000 * m)
      (by dsimp only [m, g, Prod.fst, Prod.snd] at hPMGL hPGL ⊢; omega) (by omega) (by omega)
    have hPZ := pair_s_flat _ _ p hPFS hPGS (l := 12 * S + 4 * m) (s := 40000 * S + 30000 * m)
      (by dsimp only [m, f, g, Prod.fst, Prod.snd] at hPFL hPGL ⊢; omega) (by omega) (by omega)
    have hZS := comp_s_flat _ (tmListZip natEnc natEnc) p hPZ hZipS0
      (l := 18 * S + 14 * m) (s := 60000 * S + 50000 * m)
      (by dsimp only [polyEnc] at hPPFGL; dsimp only [nat2Enc] at hZL; dsimp only [m, f, g, Prod.fst, Prod.snd] at hPPFGL hZL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hQS hZS (l := 14 * S + 8 * m) (s := 80000 * (m + S))
      (by dsimp only [nat2Enc] at hZL; dsimp only [q, m, f, g, Lq, S, Prod.fst, Prod.snd] at hInL hZL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmPolyPairPrep

/-- Pointwise polynomial addition `((q, m), (f, g)) ↦ polyAddModQ q m f g` on `FinTM2`. -/
noncomputable def tmPolyAddModQ :
    TM2Spec poly2InEnc polyEnc (fun p => polyAddModQ p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mScan := TM2Spec.comp tmPolyPairPrep (tmListScanStream tmAddModQStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd natEnc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun p => by
    have h : ∀ ys : List (ℕ × ℕ),
        (listScanRev addModQStepFn p.1.1 ys).2 = (ys.map (fun ab => (ab.1 + ab.2) % p.1.1)).reverse := by
      intro ys; induction ys with
      | nil => simp [listScanRev]
      | cons y ys ih =>
        rw [listScanRev]; have hst : addModQStepFn (p.1.1, y) = ([(y.1 + y.2) % p.1.1], p.1.1) := rfl
        rw [hst, ih]; simp
    change (listScanRev addModQStepFn p.1.1 ((polyPadTrunc p.1.2 p.2.1).zip (polyPadTrunc p.1.2 p.2.2))).2.reverse =
      polyAddModQ p.1.1 p.1.2 p.2.1 p.2.2
    rw [h, List.reverse_reverse]; rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolyAddModQ_cost (p : (ℕ × ℕ) × (List ℕ × List ℕ)) {B : ℕ}
    (hfB : ∀ c ∈ p.2.1, (natEnc c).length ≤ B) (hgB : ∀ c ∈ p.2.2, (natEnc c).length ≤ B) :
    let W := (natEnc p.1.1).length + 2 * B + 2
    let Lm := (natEnc p.1.2).length + 1
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + (natEnc p.1.1).length + 1 + Lm
    tmPolyAddModQ.timeOf p ≤ 10 ^ 12 * ((p.1.2 + 1) * (W ^ 2 + Lm) + S) ∧
    tmPolyAddModQ.spaceOf p ≤ 2 * 10 ^ 5 * (W + p.1.2 + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2.1; set g := p.2.2
  set Lm := (natEnc m).length + 1
  set Lq := (natEnc q).length + 1
  set W := (natEnc q).length + 2 * B + 2
  set S := (polyEnc f).length + (polyEnc g).length + Lq + Lm
  set zs := (polyPadTrunc m f).zip (polyPadTrunc m g)
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hZsLen : zs.length = m := by dsimp only [zs]; simp [polyPadTrunc_length]
  have hZsB : ∀ ab ∈ zs, (natEnc ab.1).length ≤ B ∧ (natEnc ab.2).length ≤ B := by
    intro ab hab
    rcases List.getElem_of_mem hab with ⟨i, hi, rfl⟩
    rw [List.getElem_zip]
    have him : i < m := by
      have : zs.length = m := hZsLen; omega
    constructor
    · have hget : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact him) = f.getD i 0 := by
        have h1 : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact him) = (polyPadTrunc m f).getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m f).length by rw [polyPadTrunc_length]; exact him)]
        rw [h1, polyPadTrunc_getD, ite_eq_left him]
      rw [hget]
      by_cases hif : i < f.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hif, Option.getD_some]
        exact hfB _ (List.getElem_mem hif)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hif), natEnc_length_zero]
    · have hget : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact him) = g.getD i 0 := by
        have h1 : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact him) = (polyPadTrunc m g).getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m g).length by rw [polyPadTrunc_length]; exact him)]
        rw [h1, polyPadTrunc_getD, ite_eq_left him]
      rw [hget]
      by_cases hig : i < g.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hig, Option.getD_some]
        exact hgB _ (List.getElem_mem hig)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hig), natEnc_length_zero]
  have hZsL : (listBitEnc nat2Enc zs).length ≤ 4 * S + 8 * m := by
    have h1 := listBitEnc_zip_length_le natEnc natEnc (polyPadTrunc m f) (polyPadTrunc m g)
    have h2 := polyEnc_polyPadTrunc_le m f
    have h3 := polyEnc_polyPadTrunc_le m g
    dsimp only [zs, polyEnc, S, nat2Enc] at h1 h2 h3 ⊢; omega
  have hOutL_S : (listBitEnc natEnc (polyAddModQ q m f g)).length ≤ 4 * S + 8 * m := by
    have hlen : ∀ ys : List (ℕ × ℕ),
        (listBitEnc natEnc (ys.map (fun ab => (ab.1 + ab.2) % q))).length ≤ (listBitEnc nat2Enc ys).length := by
      intro ys; induction ys with
      | nil => simp [listBitEnc]
      | cons y ys ih =>
        rw [List.map_cons, listBitEnc_cons_length, listBitEnc_cons_length, nat2Enc_length]
        have := natEnc_length_mod_le (y.1 + y.2) q
        have := natEnc_length_add_le y.1 y.2
        omega
    exact le_trans (hlen zs) hZsL
  have hScanEq : (listScanRev addModQStepFn q zs).1 = q ∧
      (listScanRev addModQStepFn q zs).2.reverse = polyAddModQ q m f g := by
    have h : ∀ ys : List (ℕ × ℕ), (listScanRev addModQStepFn q ys).1 = q ∧
        (listScanRev addModQStepFn q ys).2 = (ys.map (fun ab => (ab.1 + ab.2) % q)).reverse := by
      intro ys; induction ys with
      | nil => simp [listScanRev]
      | cons y ys ih =>
        rw [listScanRev]; have hst : addModQStepFn (q, y) = ([(y.1 + y.2) % q], q) := rfl
        rw [hst]; exact ⟨ih.1, by rw [ih.2]; simp⟩
    exact ⟨(h zs).1, by rw [(h zs).2, List.reverse_reverse]; rfl⟩
  have hRevL : (listBitEnc natEnc (listScanRev addModQStepFn q zs).2).length ≤ 4 * S + 8 * m := by
    rw [← listBitEnc_reverse_length, hScanEq.2]; exact hOutL_S
  have hStepT : ∀ ys : List (ℕ × ℕ), (∀ ab ∈ ys, (natEnc ab.1).length ≤ B ∧ (natEnc ab.2).length ≤ B) →
      listScanTime natEnc nat2Enc natEnc addModQStepFn tmAddModQStep.timeOf q ys ≤
        ys.length * (5 * 10 ^ 10 * W ^ 2) := by
    intro ys hys; induction ys with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy := hys y (List.mem_cons_self ..)
      have hst := tmAddModQStep_cost (q, y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc y.1).length + (natEnc y.2).length + 2 ≤ W := by dsimp only [W]; omega
      have hsq : ((natEnc q).length + (natEnc y.1).length + (natEnc y.2).length + 2) ^ 2 ≤ W ^ 2 :=
        Nat.pow_le_pow_left hWy 2
      have hstT : tmAddModQStep.timeOf (q, y) ≤ 2 * 10 ^ 10 * W ^ 2 := by nlinarith only [hst.1, hsq]
      have hyL : (nat2Enc y).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(y.1 + y.2) % q]).length ≤ 3 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_mod_le (y.1 + y.2) q; have := natEnc_length_add_le y.1 y.2; dsimp only [W]; omega
      have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (fun ab hab => hys ab (List.mem_cons_of_mem y hab))
      dsimp only [addModQStepFn] at hrest ⊢
      have hstep : 2 * tmAddModQStep.timeOf (q, y) + 18 * (natEnc q).length + 12 * (nat2Enc y).length +
          16 * (listBitEnc natEnc [(y.1 + y.2) % q]).length + 12 * (natEnc q).length + 50 ≤ 5 * 10 ^ 10 * W ^ 2 := by
        nlinarith only [hstT, hqW, hyL, hEmL, hW1, hWleW2]
      linarith
  have hStepS : ∀ ys : List (ℕ × ℕ), (∀ ab ∈ ys, (natEnc ab.1).length ≤ B ∧ (natEnc ab.2).length ≤ B) →
      listScanSpace natEnc nat2Enc natEnc addModQStepFn tmAddModQStep.spaceOf q ys ≤ 90000 * W := by
    intro ys hys; induction ys with
    | nil => simp [listScanSpace]; dsimp only [W]; omega
    | cons y ys ih =>
      rw [listScanSpace]
      have hy := hys y (List.mem_cons_self ..)
      have hst := tmAddModQStep_cost (q, y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc y.1).length + (natEnc y.2).length + 2 ≤ W := by dsimp only [W]; omega
      have hstS : tmAddModQStep.spaceOf (q, y) ≤ 80000 * W := by omega
      have hyL : (nat2Enc y).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(y.1 + y.2) % q]).length ≤ 3 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_mod_le (y.1 + y.2) q; have := natEnc_length_add_le y.1 y.2; dsimp only [W]; omega
      have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (fun ab hab => hys ab (List.mem_cons_of_mem y hab))
      dsimp only [addModQStepFn]
      exact max_le (max_le (by omega) (by omega)) hrest
  have hPrepC := tmPolyPairPrep_cost p
  have hPrepT : tmPolyPairPrep.timeOf p ≤ 2 * 10 ^ 9 * ((m + 1) * Lm + S) := hPrepC.1
  have hPrepS : tmPolyPairPrep.spaceOf p ≤ 80000 * (m + S) := hPrepC.2
  have hScanT : (tmListScanStream tmAddModQStep).timeOf (q, zs) ≤ 6 * 10 ^ 10 * ((m + 1) * (W ^ 2 + Lm) + S) := by
    have hs := tmListScanStream_timeOf_le tmAddModQStep (q, zs)
    have ht := hStepT zs hZsB; rw [hZsLen] at ht
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have hqS : (natEnc q).length ≤ S := by dsimp only [Lq, S]; omega
    have hm_W : m + 1 ≤ (m + 1) * (W ^ 2 + Lm) := Nat.le_mul_of_pos_right _ (by omega)
    have h1 : m * (5 * 10 ^ 10 * W ^ 2) ≤ 5 * 10 ^ 10 * ((m + 1) * (W ^ 2 + Lm)) := by
      have : m * W ^ 2 ≤ (m + 1) * (W ^ 2 + Lm) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    linarith
  have hScanS : (tmListScanStream tmAddModQStep).spaceOf (q, zs) ≤ 95000 * W + 25 * S + 50 * m := by
    have hs := tmListScanStream_spaceOf_le tmAddModQStep (q, zs)
    have hsp := hStepS zs hZsB
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have hqS : (natEnc q).length ≤ S := by dsimp only [Lq, S]; omega
    omega
  have hInL : (poly2InEnc p).length ≤ 9 * S := by
    dsimp only [poly2InEnc]
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]
    dsimp only [q, m, f, g, Lq, Lm, S]; omega
  have hPrepOutL : (pairBitEnc natEnc (listBitEnc nat2Enc) (q, zs)).length ≤ 6 * S + 8 * m + 2 := by
    rw [pairBitEnc_length]; dsimp only [Lq, S] at hZsL ⊢; omega
  have hScanOutL : (pairBitEnc natEnc polyEnc (listScanRev addModQStepFn q zs)).length ≤ 6 * S + 8 * m + 2 := by
    rw [pairBitEnc_length, hScanEq.1]; dsimp only [Lq, S, polyEnc] at hRevL ⊢; omega
  have hm_W : m + 1 ≤ (m + 1) * (W ^ 2 + Lm) := Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [tmPolyAddModQ, TM2Spec.weaken]
  constructor
  · have hC1 := comp_t tmPolyPairPrep (tmListScanStream tmAddModQStep) p hPrepT hScanT (l := 22 * S + 18 * m + 6)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega)
    have hSndT : (TM2Spec.snd natEnc polyEnc).timeOf (listScanRev addModQStepFn q zs) ≤ 24 * S + 36 * m + 20 := by
      simp only [tm2Spec_snd_timeOf, hScanEq.1]; dsimp only [Lq, S, polyEnc] at hRevL ⊢; omega
    have hC2 := comp_t _ (TM2Spec.snd natEnc polyEnc) p hC1 hSndT (l := 20 * S + 18 * m + 6)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hScanOutL hRevL ⊢; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev addModQStepFn q zs).2 ≤ 32 * S + 64 * m + 6 :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse natEnc) p hC2 hRevT (l := 20 * S + 18 * m + 6)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hRevL hOutL_S hScanEq ⊢; rw [hScanEq.2]; omega)
    have hmLm_le : (m + 1) * Lm ≤ (m + 1) * (W ^ 2 + Lm) := Nat.mul_le_mul_left _ (by omega)
    exact le_trans hAll (by omega)
  · have hC1 := comp_s_flat tmPolyPairPrep (tmListScanStream tmAddModQStep) p hPrepS hScanS
      (l := 22 * S + 18 * m + 6) (s := 100000 * W + 100000 * S + 100000 * m)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega) (by omega) (by omega)
    have hSndS : (TM2Spec.snd natEnc polyEnc).spaceOf (listScanRev addModQStepFn q zs) ≤ 24 * S + 36 * m + 20 := by
      simp only [tm2Spec_snd_spaceOf, hScanEq.1]; dsimp only [Lq, S, polyEnc] at hRevL ⊢; omega
    have hC2 := comp_s_flat _ (TM2Spec.snd natEnc polyEnc) p hC1 hSndS
      (l := 20 * S + 18 * m + 6) (s := 120000 * W + 120000 * S + 120000 * m)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hScanOutL hRevL ⊢; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev addModQStepFn q zs).2 ≤ 12 * S + 24 * m + 2 :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)
    exact comp_s_flat _ (tmListReverse natEnc) p hC2 hRevS
      (l := 20 * S + 18 * m + 6) (s := 2 * 10 ^ 5 * (W + m + S))
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hRevL hOutL_S hScanEq ⊢; rw [hScanEq.2]; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyAddModQ

/-- Pointwise polynomial subtraction `((q, m), (f, g)) ↦ polySubModQ q m f g` on `FinTM2`. -/
noncomputable def tmPolySubModQ :
    TM2Spec poly2InEnc polyEnc (fun p => polySubModQ p.1.1 p.1.2 p.2.1 p.2.2) :=
  let mScan := TM2Spec.comp tmPolyPairPrep (tmListScanStream tmSubModQStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd natEnc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun p => by
    have h : ∀ ys : List (ℕ × ℕ),
        (listScanRev subModQStepFn p.1.1 ys).2 = (ys.map (fun ab => (ab.1 + p.1.1 - ab.2 % p.1.1) % p.1.1)).reverse := by
      intro ys; induction ys with
      | nil => simp [listScanRev]
      | cons y ys ih =>
        rw [listScanRev]; have hst : subModQStepFn (p.1.1, y) = ([(y.1 + p.1.1 - y.2 % p.1.1) % p.1.1], p.1.1) := rfl
        rw [hst, ih]; simp
    change (listScanRev subModQStepFn p.1.1 ((polyPadTrunc p.1.2 p.2.1).zip (polyPadTrunc p.1.2 p.2.2))).2.reverse =
      polySubModQ p.1.1 p.1.2 p.2.1 p.2.2
    rw [h, List.reverse_reverse]; rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolySubModQ_cost (p : (ℕ × ℕ) × (List ℕ × List ℕ)) {B : ℕ}
    (hfB : ∀ c ∈ p.2.1, (natEnc c).length ≤ B) (hgB : ∀ c ∈ p.2.2, (natEnc c).length ≤ B) :
    let W := (natEnc p.1.1).length + 2 * B + 2
    let Lm := (natEnc p.1.2).length + 1
    let S := (polyEnc p.2.1).length + (polyEnc p.2.2).length + (natEnc p.1.1).length + 1 + Lm
    tmPolySubModQ.timeOf p ≤ 2 * 10 ^ 12 * ((p.1.2 + 1) * (W ^ 2 + Lm) + S) ∧
    tmPolySubModQ.spaceOf p ≤ 4 * 10 ^ 5 * ((p.1.2 + 1) * W + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2.1; set g := p.2.2
  set Lm := (natEnc m).length + 1
  set Lq := (natEnc q).length + 1
  set W := (natEnc q).length + 2 * B + 2
  set S := (polyEnc f).length + (polyEnc g).length + Lq + Lm
  set zs := (polyPadTrunc m f).zip (polyPadTrunc m g)
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hmW : m + 1 ≤ (m + 1) * W := Nat.le_mul_of_pos_right _ (by omega)
  have hW_mW : W ≤ (m + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hmW_W2 : (m + 1) * W ≤ (m + 1) * (W ^ 2 + Lm) := Nat.mul_le_mul_left _ (by omega)
  have hZsLen : zs.length = m := by dsimp only [zs]; simp [polyPadTrunc_length]
  have hZsB : ∀ ab ∈ zs, (natEnc ab.1).length ≤ B ∧ (natEnc ab.2).length ≤ B := by
    intro ab hab
    rcases List.getElem_of_mem hab with ⟨i, hi, rfl⟩
    rw [List.getElem_zip]
    have him : i < m := by have : zs.length = m := hZsLen; omega
    constructor
    · have hget : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact him) = f.getD i 0 := by
        have h1 : (polyPadTrunc m f)[i]'(by rw [polyPadTrunc_length]; exact him) = (polyPadTrunc m f).getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m f).length by rw [polyPadTrunc_length]; exact him)]
        rw [h1, polyPadTrunc_getD, ite_eq_left him]
      rw [hget]
      by_cases hif : i < f.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hif, Option.getD_some]
        exact hfB _ (List.getElem_mem hif)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hif), natEnc_length_zero]
    · have hget : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact him) = g.getD i 0 := by
        have h1 : (polyPadTrunc m g)[i]'(by rw [polyPadTrunc_length]; exact him) = (polyPadTrunc m g).getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (polyPadTrunc m g).length by rw [polyPadTrunc_length]; exact him)]
        rw [h1, polyPadTrunc_getD, ite_eq_left him]
      rw [hget]
      by_cases hig : i < g.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hig, Option.getD_some]
        exact hgB _ (List.getElem_mem hig)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hig), natEnc_length_zero]
  have hZsL : (listBitEnc nat2Enc zs).length ≤ 4 * S + 8 * m := by
    have h1 := listBitEnc_zip_length_le natEnc natEnc (polyPadTrunc m f) (polyPadTrunc m g)
    have h2 := polyEnc_polyPadTrunc_le m f
    have h3 := polyEnc_polyPadTrunc_le m g
    dsimp only [zs, polyEnc, S, nat2Enc] at h1 h2 h3 ⊢; omega
  have hOutL : (listBitEnc natEnc (polySubModQ q m f g)).length ≤ 4 * ((m + 1) * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := polySubModQ q m f g) (W := W) (fun c hc => by
      dsimp only [polySubModQ] at hc
      rcases List.mem_map.mp hc with ⟨ab, hab, rfl⟩
      have hba := hZsB ab hab
      have h1 := natEnc_length_mod_le (ab.1 + q - ab.2 % q) q
      have h2 := natEnc_length_sub_le (ab.1 + q) (ab.2 % q)
      have h3 := natEnc_length_add_le ab.1 q
      dsimp only [W]; omega)
    rw [polySubModQ_length] at h1
    have h2 : m * (2 * W + 2) ≤ 4 * ((m + 1) * W) := by nlinarith only [hW1]
    exact le_trans h1 h2
  have hScanEq : (listScanRev subModQStepFn q zs).1 = q ∧
      (listScanRev subModQStepFn q zs).2.reverse = polySubModQ q m f g := by
    have h : ∀ ys : List (ℕ × ℕ), (listScanRev subModQStepFn q ys).1 = q ∧
        (listScanRev subModQStepFn q ys).2 = (ys.map (fun ab => (ab.1 + q - ab.2 % q) % q)).reverse := by
      intro ys; induction ys with
      | nil => simp [listScanRev]
      | cons y ys ih =>
        rw [listScanRev]; have hst : subModQStepFn (q, y) = ([(y.1 + q - y.2 % q) % q], q) := rfl
        rw [hst]; exact ⟨ih.1, by rw [ih.2]; simp⟩
    exact ⟨(h zs).1, by rw [(h zs).2, List.reverse_reverse]; rfl⟩
  have hRevL : (listBitEnc natEnc (listScanRev subModQStepFn q zs).2).length ≤ 4 * ((m + 1) * W) := by
    rw [← listBitEnc_reverse_length, hScanEq.2]; exact hOutL
  have hStepT : ∀ ys : List (ℕ × ℕ), (∀ ab ∈ ys, (natEnc ab.1).length ≤ B ∧ (natEnc ab.2).length ≤ B) →
      listScanTime natEnc nat2Enc natEnc subModQStepFn tmSubModQStep.timeOf q ys ≤
        ys.length * (21 * 10 ^ 10 * W ^ 2) := by
    intro ys hys; induction ys with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy := hys y (List.mem_cons_self ..)
      have hst := tmSubModQStep_cost (q, y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc y.1).length + (natEnc y.2).length + 2 ≤ W := by dsimp only [W]; omega
      have hsq : ((natEnc q).length + (natEnc y.1).length + (natEnc y.2).length + 2) ^ 2 ≤ W ^ 2 :=
        Nat.pow_le_pow_left hWy 2
      have hstT : tmSubModQStep.timeOf (q, y) ≤ 10 ^ 11 * W ^ 2 := by nlinarith only [hst.1, hsq]
      have hyL : (nat2Enc y).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(y.1 + q - y.2 % q) % q]).length ≤ 3 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_mod_le (y.1 + q - y.2 % q) q
        have := natEnc_length_sub_le (y.1 + q) (y.2 % q)
        have := natEnc_length_add_le y.1 q; dsimp only [W]; omega
      have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (fun ab hab => hys ab (List.mem_cons_of_mem y hab))
      dsimp only [subModQStepFn] at hrest ⊢
      have hstep : 2 * tmSubModQStep.timeOf (q, y) + 18 * (natEnc q).length + 12 * (nat2Enc y).length +
          16 * (listBitEnc natEnc [(y.1 + q - y.2 % q) % q]).length + 12 * (natEnc q).length + 50 ≤
            21 * 10 ^ 10 * W ^ 2 := by
        nlinarith only [hstT, hqW, hyL, hEmL, hW1, hWleW2]
      linarith
  have hStepS : ∀ ys : List (ℕ × ℕ), (∀ ab ∈ ys, (natEnc ab.1).length ≤ B ∧ (natEnc ab.2).length ≤ B) →
      listScanSpace natEnc nat2Enc natEnc subModQStepFn tmSubModQStep.spaceOf q ys ≤ 160000 * W := by
    intro ys hys; induction ys with
    | nil => simp [listScanSpace]; dsimp only [W]; omega
    | cons y ys ih =>
      rw [listScanSpace]
      have hy := hys y (List.mem_cons_self ..)
      have hst := tmSubModQStep_cost (q, y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc y.1).length + (natEnc y.2).length + 2 ≤ W := by dsimp only [W]; omega
      have hstS : tmSubModQStep.spaceOf (q, y) ≤ 150000 * W := by omega
      have hyL : (nat2Enc y).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(y.1 + q - y.2 % q) % q]).length ≤ 3 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have := natEnc_length_mod_le (y.1 + q - y.2 % q) q
        have := natEnc_length_sub_le (y.1 + q) (y.2 % q)
        have := natEnc_length_add_le y.1 q; dsimp only [W]; omega
      have hqW : (natEnc q).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (fun ab hab => hys ab (List.mem_cons_of_mem y hab))
      dsimp only [subModQStepFn]
      exact max_le (max_le (by omega) (by omega)) hrest
  have hPrepC := tmPolyPairPrep_cost p
  have hPrepT : tmPolyPairPrep.timeOf p ≤ 2 * 10 ^ 9 * ((m + 1) * Lm + S) := hPrepC.1
  have hPrepS : tmPolyPairPrep.spaceOf p ≤ 80000 * (m + S) := hPrepC.2
  have hScanT : (tmListScanStream tmSubModQStep).timeOf (q, zs) ≤ 22 * 10 ^ 10 * ((m + 1) * (W ^ 2 + Lm) + S) := by
    have hs := tmListScanStream_timeOf_le tmSubModQStep (q, zs)
    have ht := hStepT zs hZsB; rw [hZsLen] at ht
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have hqS : (natEnc q).length ≤ S := by dsimp only [Lq, S]; omega
    have h1 : m * (21 * 10 ^ 10 * W ^ 2) ≤ 21 * 10 ^ 10 * ((m + 1) * (W ^ 2 + Lm)) := by
      have : m * W ^ 2 ≤ (m + 1) * (W ^ 2 + Lm) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    linarith
  have hScanS : (tmListScanStream tmSubModQStep).spaceOf (q, zs) ≤ 170000 * ((m + 1) * W) + 25 * S := by
    have hs := tmListScanStream_spaceOf_le tmSubModQStep (q, zs)
    have hsp := hStepS zs hZsB
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have hqS : (natEnc q).length ≤ S := by dsimp only [Lq, S]; omega
    omega
  have hInL : (poly2InEnc p).length ≤ 9 * S := by
    dsimp only [poly2InEnc]
    rw [pairBitEnc_length nat2Enc (pairBitEnc polyEnc polyEnc), nat2Enc_length, pairBitEnc_length polyEnc polyEnc]
    dsimp only [q, m, f, g, Lq, Lm, S]; omega
  have hPrepOutL : (pairBitEnc natEnc (listBitEnc nat2Enc) (q, zs)).length ≤ 6 * S + 8 * ((m + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only [Lq, S] at hZsL ⊢; omega
  have hScanOutL : (pairBitEnc natEnc polyEnc (listScanRev subModQStepFn q zs)).length ≤ 2 * S + 4 * ((m + 1) * W) + 2 := by
    rw [pairBitEnc_length, hScanEq.1]; dsimp only [Lq, S, polyEnc] at hRevL ⊢; omega
  dsimp only [tmPolySubModQ, TM2Spec.weaken]
  constructor
  · have hC1 := comp_t tmPolyPairPrep (tmListScanStream tmSubModQStep) p hPrepT hScanT (l := 19 * S + 15 * ((m + 1) * W))
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega)
    have hSndT : (TM2Spec.snd natEnc polyEnc).timeOf (listScanRev subModQStepFn q zs) ≤ 8 * S + 20 * ((m + 1) * W) := by
      simp only [tm2Spec_snd_timeOf, hScanEq.1]; dsimp only [Lq, S, polyEnc] at hRevL ⊢; omega
    have hC2 := comp_t _ (TM2Spec.snd natEnc polyEnc) p hC1 hSndT (l := 14 * S + 10 * ((m + 1) * W))
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hScanOutL hRevL ⊢; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev subModQStepFn q zs).2 ≤ 36 * ((m + 1) * W) :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse natEnc) p hC2 hRevT (l := 12 * S + 10 * ((m + 1) * W))
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hRevL hOutL hScanEq ⊢; rw [hScanEq.2]; omega)
    have hmLm_le : (m + 1) * Lm ≤ (m + 1) * (W ^ 2 + Lm) := Nat.mul_le_mul_left _ (by omega)
    exact le_trans hAll (by omega)
  · have hC1 := comp_s_flat tmPolyPairPrep (tmListScanStream tmSubModQStep) p hPrepS hScanS
      (l := 19 * S + 15 * ((m + 1) * W)) (s := 200000 * ((m + 1) * W) + 120000 * S)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega) (by omega) (by omega)
    have hSndS : (TM2Spec.snd natEnc polyEnc).spaceOf (listScanRev subModQStepFn q zs) ≤ 8 * S + 20 * ((m + 1) * W) := by
      simp only [tm2Spec_snd_spaceOf, hScanEq.1]; dsimp only [Lq, S, polyEnc] at hRevL ⊢; omega
    have hC2 := comp_s_flat _ (TM2Spec.snd natEnc polyEnc) p hC1 hSndS
      (l := 14 * S + 10 * ((m + 1) * W)) (s := 250000 * ((m + 1) * W) + 180000 * S)
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hScanOutL hRevL ⊢; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev subModQStepFn q zs).2 ≤ 16 * ((m + 1) * W) :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)
    exact comp_s_flat _ (tmListReverse natEnc) p hC2 hRevS
      (l := 12 * S + 10 * ((m + 1) * W)) (s := 4 * 10 ^ 5 * ((m + 1) * W + S))
      (by dsimp only [q, m, f, g, zs, polyEnc] at hInL hRevL hOutL hScanEq ⊢; rw [hScanEq.2]; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolySubModQ

/-! ### FinTM2 Compilation of `polyDerivModQ` -/

private def derivStepFn (p : (ℕ × ℕ) × ℕ) : List ℕ × (ℕ × ℕ) :=
  (if p.1.2 = 0 then [] else [(p.2 * p.1.2) % p.1.1], (p.1.1, p.1.2 + 1))

private noncomputable def tmDerivMulArg :
    TM2Spec (pairBitEnc nat2Enc natEnc) nat3Enc (fun p => (p.2, (p.1.2, p.1.1))) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mI := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)
  let mC := TM2Spec.snd nat2Enc natEnc
  let mRaw := TM2Spec.pair mC (TM2Spec.pair mI mQ)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDerivMulArg_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmDerivMulArg.timeOf p ≤ 10000 * W ∧
    tmDerivMulArg.spaceOf p ≤ 400 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hIQ_L : (pairBitEnc natEnc natEnc (idx, q)).length ≤ 3 * W := by rw [pairBitEnc_length]; dsimp only [W]; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hCT : (TM2Spec.snd nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hCS : (TM2Spec.snd nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, idx, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, idx, W]; omega
  have hI0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, idx, W]; omega
  have hI0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, idx, W]; omega
  dsimp only [tmDerivMulArg, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hIT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hI0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hIQ := pair_t _ _ p hIT hQT (l := 10 * W) (by dsimp only [q, idx, W] at hInL ⊢; omega)
    have hAll := pair_t (TM2Spec.snd nat2Enc natEnc) _ p hCT hIQ (l := 12 * W) (by dsimp only [q, idx, c, W] at hInL hIQ_L ⊢; omega)
    linarith only [hAll, hW1]
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hIS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hI0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hIQ := pair_s_flat _ _ p hIS hQS (l := 10 * W) (s := 200 * W) (by dsimp only [q, idx, W] at hInL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat (TM2Spec.snd nat2Enc natEnc) _ p hCS hIQ (l := 12 * W) (s := 400 * W)
      (by dsimp only [q, idx, c, W] at hInL hIQ_L ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmDerivMulArg

private noncomputable def tmDerivMul (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) polyEnc (fun p => [(p.2 * p.1.2) % p.1.1]) :=
  let mRaw := TM2Spec.comp (TM2Spec.comp tmDerivMulArg (tmNatMulMod M)) (tmSingleton natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDerivMul_cost (M : MulSpec) (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    (tmDerivMul M).timeOf p ≤ 80 * mulTimeBound M (2 * W) + 10 ^ 10 * W ^ 2 ∧
    (tmDerivMul M).spaceOf p ≤ 3 * mulSpace M (2 * W) + 70000 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hArgL : (nat3Enc (p.2, (p.1.2, p.1.1))).length ≤ 5 * W := by rw [nat3Enc_length]; dsimp only [q, idx, c, W]; omega
  have hModL : (natEnc ((p.2 * p.1.2) % p.1.1)).length ≤ 2 * W := by
    have h1 := natEnc_length_mod_le (p.2 * p.1.2) p.1.1
    have h2 := natEnc_length_mul_le p.2 p.1.2
    dsimp only [q, idx, c, W]; omega
  have hArgC := tmDerivMulArg_cost p
  have hArgT : tmDerivMulArg.timeOf p ≤ 10000 * W := hArgC.1
  have hArgS : tmDerivMulArg.spaceOf p ≤ 400 * W := hArgC.2
  have hMulModT : (tmNatMulMod M).timeOf (p.2, (p.1.2, p.1.1)) ≤ 16 * mulTimeBound M (2 * W) + 2 * 10 ^ 9 * W ^ 2 := by
    have ht := tmNatMulMod_timeOf_le M (p.2, (p.1.2, p.1.1)); dsimp only [Prod.fst, Prod.snd] at ht
    have hm := le_mulTimeBound M (n := (natEnc p.2).length + (natEnc p.1.2).length) (k := 2 * W) (by dsimp only [q, idx, c, W]; omega)
    have hsq : ((natEnc p.2).length + (natEnc p.1.2).length + (natEnc p.1.1).length + 1) ^ 2 ≤ W ^ 2 :=
      Nat.pow_le_pow_left (by dsimp only [q, idx, c, W]; omega) 2
    nlinarith only [ht, hm, hsq, hW1, hWleW2]
  have hMulModS : (tmNatMulMod M).spaceOf (p.2, (p.1.2, p.1.1)) ≤ mulSpace M (2 * W) + 50000 * W := by
    have hs := tmNatMulMod_spaceOf_le M (p.2, (p.1.2, p.1.1)); dsimp only [Prod.fst, Prod.snd] at hs
    have hm := le_mulSpace M (n := (natEnc p.2).length + (natEnc p.1.2).length) (k := 2 * W) (by dsimp only [q, idx, c, W]; omega)
    have hle : (natEnc p.2).length + (natEnc p.1.2).length + (natEnc p.1.1).length + 1 ≤ W := by dsimp only [q, idx, c, W]; omega
    linarith only [hs, hm, hle, hW1]
  have hSingC := tmSingleton_cost natEnc ((p.2 * p.1.2) % p.1.1)
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hM0 : 0 ≤ mulTimeBound M (2 * W) := Nat.zero_le _
  dsimp only [tmDerivMul, TM2Spec.weaken]
  constructor
  · have hMT := comp_t tmDerivMulArg (tmNatMulMod M) p hArgT hMulModT (l := 15 * W)
      (by dsimp only [Prod.fst, Prod.snd] at hArgL hModL ⊢; omega)
    have hAll := comp_t _ (tmSingleton natEnc) p hMT hSingC.1 (l := 15 * W)
      (by rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega)
    nlinarith only [hAll, hM0, hModL, hW1, hWleW2]
  · have hMS := comp_s_flat tmDerivMulArg (tmNatMulMod M) p hArgS hMulModS (l := 15 * W) (s := 2 * mulSpace M (2 * W) + 60000 * W)
      (by dsimp only [Prod.fst, Prod.snd] at hArgL hModL ⊢; omega)
      (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])
    exact comp_s_flat _ (tmSingleton natEnc) p hMS hSingC.2 (l := 15 * W) (s := 3 * mulSpace M (2 * W) + 70000 * W)
      (by rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega)
      (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1, hModL])

attribute [irreducible] tmDerivMul

private noncomputable def tmDerivIsZero :
    TM2Spec (pairBitEnc nat2Enc natEnc) boolBitEnc (fun p => decide (p.1.2 = 0)) :=
  let mI := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)
  let mRaw := TM2Spec.comp mI tmNatIsZeroLocal
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDerivIsZero_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmDerivIsZero.timeOf p ≤ 3000 * W ∧
    tmDerivIsZero.spaceOf p ≤ 200 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hI0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, idx, W]; omega
  have hI0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, idx, W]; omega
  have hZeroC := tmNatIsZeroLocal_cost idx
  dsimp only [tmDerivIsZero, TM2Spec.weaken]
  constructor
  · have hIT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hI0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    exact le_trans (comp_t _ tmNatIsZeroLocal p hIT hZeroC.1 (l := 10 * W)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [idx, W] at hInL ⊢; omega)) (by dsimp only [idx, W]; omega)
  · have hIS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hI0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatIsZeroLocal p hIS hZeroC.2 (l := 10 * W) (s := 200 * W)
      (by simp only [boolBitEnc, List.length_singleton]; dsimp only [idx, W] at hInL ⊢; omega) (by omega) (by dsimp only [idx, W]; omega)

attribute [irreducible] tmDerivIsZero

private noncomputable def tmDerivEmit (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) polyEnc (fun p => if p.1.2 = 0 then [] else [(p.2 * p.1.2) % p.1.1]) :=
  let mRaw := TM2Spec.cond tmDerivIsZero (TM2Spec.const (pairBitEnc nat2Enc natEnc) polyEnc []) (tmDerivMul M)
  mRaw.weaken (fun p => by simp) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDerivEmit_cost (M : MulSpec) (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    (tmDerivEmit M).timeOf p ≤ 200 * mulTimeBound M (2 * W) + 22 * 10 ^ 9 * W ^ 2 ∧
    (tmDerivEmit M).spaceOf p ≤ 4 * mulSpace M (2 * W) + 10 ^ 5 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hModL : (natEnc ((p.2 * p.1.2) % p.1.1)).length ≤ 2 * W := by
    have h1 := natEnc_length_mod_le (p.2 * p.1.2) p.1.1
    have h2 := natEnc_length_mul_le p.2 p.1.2
    dsimp only [q, idx, c, W]; omega
  have hEmL : (polyEnc (if decide (p.1.2 = 0) = true then [] else [(p.2 * p.1.2) % p.1.1])).length ≤ 5 * W := by
    by_cases h : p.1.2 = 0
    · simp [h, polyEnc, listBitEnc]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, polyEnc, listBitEnc_cons_length]
      simp only [listBitEnc, List.length_nil]; omega
  have hZC := tmDerivIsZero_cost p
  have hZT : tmDerivIsZero.timeOf p ≤ 3000 * W := hZC.1
  have hZS : tmDerivIsZero.spaceOf p ≤ 200 * W := hZC.2
  have hMulC := tmDerivMul_cost M p
  have hMulT : (tmDerivMul M).timeOf p ≤ 80 * mulTimeBound M (2 * W) + 10 ^ 10 * W ^ 2 := hMulC.1
  have hMulS : (tmDerivMul M).spaceOf p ≤ 3 * mulSpace M (2 * W) + 70000 * W := hMulC.2
  have hNilT : (TM2Spec.const (pairBitEnc nat2Enc natEnc) polyEnc []).timeOf p ≤ 30 * W := by simp only [tm2Spec_const_timeOf]; omega
  have hNilS : (TM2Spec.const (pairBitEnc nat2Enc natEnc) polyEnc []).spaceOf p ≤ 30 * W := by
    simp only [tm2Spec_const_spaceOf, polyEnc, listBitEnc, List.length_nil]; omega
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hM0 : 0 ≤ mulTimeBound M (2 * W) := Nat.zero_le _
  dsimp only [tmDerivEmit, TM2Spec.weaken]
  constructor
  · have hAll := cond_t tmDerivIsZero (TM2Spec.const (pairBitEnc nat2Enc natEnc) polyEnc []) (tmDerivMul M) p hZT
      (t1 := 80 * mulTimeBound M (2 * W) + 10 ^ 10 * W ^ 2)
      (by split_ifs <;> nlinarith only [hNilT, hMulT, hM0, hW1, hWleW2])
      (l := 16 * W) (by omega)
    nlinarith only [hAll, hM0, hW1, hWleW2]
  · exact cond_s_flat tmDerivIsZero (TM2Spec.const (pairBitEnc nat2Enc natEnc) polyEnc []) (tmDerivMul M) p hZS
      (sb := 3 * mulSpace M (2 * W) + 70000 * W)
      (by split_ifs <;> linarith only [hNilS, hMulS, hMS0, hW1])
      (l := 16 * W) (s := 4 * mulSpace M (2 * W) + 10 ^ 5 * W)
      (by omega) (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])

attribute [irreducible] tmDerivEmit

private noncomputable def tmDerivNextSt :
    TM2Spec (pairBitEnc nat2Enc natEnc) nat2Enc (fun p => (p.1.1, p.1.2 + 1)) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mI := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)
  let mNextI := TM2Spec.comp (TM2Spec.pair mI (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair mQ mNextI
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDerivNextSt_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmDerivNextSt.timeOf p ≤ 20000 * W ∧
    tmDerivNextSt.spaceOf p ≤ 800 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hNextIL : (natEnc (idx + 1)).length ≤ W := le_trans (natEnc_length_succ_le idx) (by dsimp only [W]; omega)
  have hPI1L : (nat2Enc (idx, 1)).length ≤ 3 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [natEnc_length_one]; dsimp only [W]; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, idx, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, idx, W]; omega
  have hI0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, idx, W]; omega
  have hI0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, idx, W]; omega
  have hAddT0 : tmNatAdd.timeOf (idx, 1) ≤ 60 * W := by
    have ht := tmNatAdd_timeOf_le (idx, 1); dsimp only [Prod.fst, Prod.snd] at ht; rw [natEnc_length_one] at ht; dsimp only [W]; omega
  have hAddS0 : tmNatAdd.spaceOf (idx, 1) ≤ 40 * W := by
    have hs := tmNatAdd_spaceOf_le (idx, 1); dsimp only [Prod.fst, Prod.snd] at hs; rw [natEnc_length_one] at hs; dsimp only [W]; omega
  dsimp only [tmDerivNextSt, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hIT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hI0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hOneT : (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1).timeOf p ≤ 30 * W := by simp only [tm2Spec_const_timeOf]; omega
    have hPI1T := pair_t _ _ p hIT hOneT (l := 10 * W) (by rw [natEnc_length_one]; dsimp only [idx, W] at hInL ⊢; omega)
    have hNextIT := comp_t _ tmNatAdd p hPI1T hAddT0 (l := 12 * W)
      (by dsimp only [idx, nat2Enc, Prod.fst, Prod.snd] at hInL hPI1L hNextIL ⊢; omega)
    have hAll := pair_t _ _ p hQT hNextIT (l := 12 * W) (by dsimp only [q, idx, W] at hInL hNextIL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hIS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hI0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hOneS : (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1).spaceOf p ≤ 30 * W := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_one]; omega
    have hPI1S := pair_s_flat _ _ p hIS hOneS (l := 10 * W) (s := 200 * W)
      (by rw [natEnc_length_one]; dsimp only [idx, W] at hInL ⊢; omega) (by omega) (by omega)
    have hNextIS := comp_s_flat _ tmNatAdd p hPI1S hAddS0 (l := 12 * W) (s := 400 * W)
      (by dsimp only [idx, nat2Enc, Prod.fst, Prod.snd] at hInL hPI1L hNextIL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hQS hNextIS (l := 12 * W) (s := 800 * W)
      (by dsimp only [q, idx, W] at hInL hNextIL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmDerivNextSt

private noncomputable def tmDerivStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc polyEnc nat2Enc) derivStepFn :=
  let mRaw := TM2Spec.pair (tmDerivEmit M) tmDerivNextSt
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmDerivStep_cost (M : MulSpec) (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    (tmDerivStep M).timeOf p ≤ 5 * 10 ^ 10 * (mulTimeBound M (2 * W) + W ^ 2) ∧
    (tmDerivStep M).spaceOf p ≤ 8 * mulSpace M (2 * W) + 2 * 10 ^ 5 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hModL : (natEnc ((p.2 * p.1.2) % p.1.1)).length ≤ 2 * W := by
    have h1 := natEnc_length_mod_le (p.2 * p.1.2) p.1.1
    have h2 := natEnc_length_mul_le p.2 p.1.2
    dsimp only [q, idx, c, W]; omega
  have hEmL : (polyEnc (if p.1.2 = 0 then [] else [(p.2 * p.1.2) % p.1.1])).length ≤ 5 * W := by
    by_cases h : p.1.2 = 0
    · simp [h, polyEnc, listBitEnc]
    · simp only [h, ↓reduceIte, polyEnc, listBitEnc_cons_length]
      simp only [listBitEnc, List.length_nil]; omega
  have hNextIL : (natEnc (p.1.2 + 1)).length ≤ W := le_trans (natEnc_length_succ_le p.1.2) (by dsimp only [q, idx, c, W]; omega)
  have hNextStL : (nat2Enc (p.1.1, p.1.2 + 1)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [q, idx, c, W] at hNextIL ⊢; omega
  have hEmC := tmDerivEmit_cost M p
  have hEmT : (tmDerivEmit M).timeOf p ≤ 200 * mulTimeBound M (2 * W) + 22 * 10 ^ 9 * W ^ 2 := hEmC.1
  have hEmS : (tmDerivEmit M).spaceOf p ≤ 4 * mulSpace M (2 * W) + 10 ^ 5 * W := hEmC.2
  have hStC := tmDerivNextSt_cost p
  have hStT : tmDerivNextSt.timeOf p ≤ 20000 * W := hStC.1
  have hStS : tmDerivNextSt.spaceOf p ≤ 800 * W := hStC.2
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hM0 : 0 ≤ mulTimeBound M (2 * W) := Nat.zero_le _
  dsimp only [tmDerivStep, TM2Spec.weaken]
  constructor
  · have hAll := pair_t (tmDerivEmit M) tmDerivNextSt p hEmT hStT (l := 17 * W) (by omega)
    nlinarith only [hAll, hM0, hW1, hWleW2]
  · exact pair_s_flat (tmDerivEmit M) tmDerivNextSt p hEmS hStS
      (l := 17 * W) (s := 8 * mulSpace M (2 * W) + 2 * 10 ^ 5 * W)
      (by omega) (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])

attribute [irreducible] tmDerivStep

private lemma listScanRev_derivStep (q : ℕ) :
    ∀ (idx : ℕ) (ys : List ℕ),
      (listScanRev derivStepFn (q, idx) ys).1 = (q, idx + ys.length) ∧
      (listScanRev derivStepFn (q, idx) ys).2 =
        (if idx = 0 then polyDerivModQ q ys
         else (List.range ys.length).map (fun j => (ys.getD j 0 * (idx + j)) % q)).reverse
  | idx, [] => by simp [listScanRev, polyDerivModQ]
  | idx, y :: ys => by
    rw [listScanRev]
    have hst : derivStepFn ((q, idx), y) = (if idx = 0 then [] else [(y * idx) % q], (q, idx + 1)) := rfl
    rw [hst]
    have ih := listScanRev_derivStep q (idx + 1) ys
    constructor
    · rw [ih.1, List.length_cons]; congr 1; omega
    · rw [ih.2]
      by_cases h0 : idx = 0
      · subst h0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, List.append_nil, List.length_cons,
          Nat.add_sub_cancel, polyDerivModQ]
        congr 1; apply List.ext_getElem <;> simp [add_comm]
      · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, List.length_cons]
        rw [← List.reverse_cons]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          cases i with
          | zero => simp
          | succ j =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, List.getD_cons_succ]
            congr 2; omega

/-- Formal derivative `(q, f) ↦ polyDerivModQ q f` on `FinTM2`. -/
noncomputable def tmPolyDerivModQ (M : MulSpec) :
    TM2Spec (pairBitEnc natEnc polyEnc) polyEnc (fun p => polyDerivModQ p.1 p.2) :=
  let mInitSt := TM2Spec.pair (TM2Spec.fst natEnc polyEnc) (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0)
  let mPrep := TM2Spec.pair mInitSt (TM2Spec.snd natEnc polyEnc)
  let mScan := TM2Spec.comp mPrep (tmListScanStream (tmDerivStep M))
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd nat2Enc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun p => by
    change (listScanRev derivStepFn (p.1, 0) p.2).2.reverse = polyDerivModQ p.1 p.2
    rw [(listScanRev_derivStep p.1 0 p.2).2, ite_eq_left rfl, List.reverse_reverse])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolyDerivModQ_cost (M : MulSpec) (p : ℕ × List ℕ) {B : ℕ}
    (hfB : ∀ c ∈ p.2, (natEnc c).length ≤ B) :
    let W := (natEnc p.1).length + (natEnc p.2.length).length + B + 2
    let S := (polyEnc p.2).length + (natEnc p.1).length + 1
    (tmPolyDerivModQ M).timeOf p ≤ 10 ^ 12 * ((p.2.length + 1) * (mulTimeBound M (2 * W) + W ^ 2) + S) ∧
    (tmPolyDerivModQ M).spaceOf p ≤ 20 * mulSpace M (2 * W) + 5 * 10 ^ 5 * ((p.2.length + 1) * W + S) := by
  set q := p.1; set f := p.2; set m := f.length
  set W := (natEnc q).length + (natEnc m).length + B + 2
  set S := (polyEnc f).length + (natEnc q).length + 1
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_mW : W ≤ (m + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hmW_W2 : (m + 1) * W ≤ (m + 1) * (mulTimeBound M (2 * W) + W ^ 2) := Nat.mul_le_mul_left _ (by omega)
  have hScanEq := listScanRev_derivStep q 0 f
  rw [zero_add, ite_eq_left rfl] at hScanEq
  have hOutL : (listBitEnc natEnc (polyDerivModQ q f)).length ≤ 6 * ((m + 1) * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := polyDerivModQ q f) (W := 2 * W) (fun c hc => by
      dsimp only [polyDerivModQ] at hc
      rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have hfi : (natEnc (f.getD (i + 1) 0)).length ≤ B := by
        have hlt : i + 1 < f.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hfB _ (List.getElem_mem hlt)
      have hiL : (natEnc (i + 1)).length ≤ (natEnc m).length := natEnc_length_mono (by omega)
      have hm1 := natEnc_length_mod_le (f.getD (i + 1) 0 * (i + 1)) q
      have hm2 := natEnc_length_mul_le (f.getD (i + 1) 0) (i + 1)
      dsimp only [W]; omega)
    rw [polyDerivModQ_length] at h1
    have h2 : (m - 1) * (2 * (2 * W) + 2) ≤ (m + 1) * (6 * W) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (m + 1) * (6 * W) = 6 * ((m + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hRevL : (listBitEnc natEnc (listScanRev derivStepFn (q, 0) f).2).length ≤ 6 * ((m + 1) * W) := by
    rw [hScanEq.2, listBitEnc_reverse_length]; exact hOutL
  have hStepT : ∀ (idx : ℕ) (ys : List ℕ), idx + ys.length ≤ m → (∀ c ∈ ys, (natEnc c).length ≤ B) →
      listScanTime nat2Enc natEnc natEnc derivStepFn (tmDerivStep M).timeOf (q, idx) ys ≤
        ys.length * (11 * 10 ^ 10 * (mulTimeBound M (2 * W) + W ^ 2)) := by
    intro idx ys hlen hys; induction ys generalizing idx with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy := hys y (List.mem_cons_self ..)
      have hidxL : (natEnc idx).length ≤ (natEnc m).length := natEnc_length_mono (by rw [List.length_cons] at hlen; omega)
      have hst := tmDerivStep_cost M ((q, idx), y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc idx).length + (natEnc y).length + 2 ≤ W := by dsimp only [W]; omega
      have hsq : ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2) ^ 2 ≤ W ^ 2 :=
        Nat.pow_le_pow_left hWy 2
      have hmul : mulTimeBound M (2 * ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2)) ≤
          mulTimeBound M (2 * W) := mulTimeBound_mono M (by omega)
      have hstT : (tmDerivStep M).timeOf ((q, idx), y) ≤ 5 * 10 ^ 10 * (mulTimeBound M (2 * W) + W ^ 2) := by
        nlinarith only [hst.1, hsq, hmul]
      have hStL : (nat2Enc (q, idx)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hNextStL : (nat2Enc (q, idx + 1)).length ≤ 4 * W := by
        rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; have := natEnc_length_succ_le idx; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc (if idx = 0 then [] else [(y * idx) % q])).length ≤ 5 * W := by
        by_cases h0 : idx = 0
        · simp [h0, listBitEnc]
        · simp only [h0, ↓reduceIte, listBitEnc_cons_length]
          simp only [listBitEnc, List.length_nil]
          have := natEnc_length_mod_le (y * idx) q; have := natEnc_length_mul_le y idx; dsimp only [W]; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (idx + 1) (by rw [List.length_cons] at hlen; omega) (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [derivStepFn] at hrest ⊢
      have hstep : 2 * (tmDerivStep M).timeOf ((q, idx), y) + 18 * (nat2Enc (q, idx)).length + 12 * (natEnc y).length +
          16 * (listBitEnc natEnc (if idx = 0 then [] else [(y * idx) % q])).length + 12 * (nat2Enc (q, idx + 1)).length + 50 ≤
            11 * 10 ^ 10 * (mulTimeBound M (2 * W) + W ^ 2) := by
        nlinarith only [hstT, hStL, hNextStL, hEmL, hyW, hW1, hWleW2]
      linarith
  have hStepS : ∀ (idx : ℕ) (ys : List ℕ), idx + ys.length ≤ m → (∀ c ∈ ys, (natEnc c).length ≤ B) →
      listScanSpace nat2Enc natEnc natEnc derivStepFn (tmDerivStep M).spaceOf (q, idx) ys ≤
        8 * mulSpace M (2 * W) + 210000 * W := by
    intro idx ys hlen hys; induction ys generalizing idx with
    | nil => simp [listScanSpace]; rw [nat2Enc_length]; have := natEnc_length_mono (show idx ≤ m by omega); dsimp only [W]; omega
    | cons y ys ih =>
      rw [listScanSpace]
      have hy := hys y (List.mem_cons_self ..)
      have hidxL : (natEnc idx).length ≤ (natEnc m).length := natEnc_length_mono (by rw [List.length_cons] at hlen; omega)
      have hst := tmDerivStep_cost M ((q, idx), y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc idx).length + (natEnc y).length + 2 ≤ W := by dsimp only [W]; omega
      have hmS : mulSpace M (2 * ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2)) ≤ mulSpace M (2 * W) :=
        mulSpace_mono M (by omega)
      have hstS : (tmDerivStep M).spaceOf ((q, idx), y) ≤ 8 * mulSpace M (2 * W) + 2 * 10 ^ 5 * W := by linarith only [hst.2, hmS, hWy]
      have hStL : (nat2Enc (q, idx)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hNextStL : (nat2Enc (q, idx + 1)).length ≤ 4 * W := by
        rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; have := natEnc_length_succ_le idx; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc (if idx = 0 then [] else [(y * idx) % q])).length ≤ 5 * W := by
        by_cases h0 : idx = 0
        · simp [h0, listBitEnc]
        · simp only [h0, ↓reduceIte, listBitEnc_cons_length]
          simp only [listBitEnc, List.length_nil]
          have := natEnc_length_mod_le (y * idx) q; have := natEnc_length_mul_le y idx; dsimp only [W]; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (idx + 1) (by rw [List.length_cons] at hlen; omega) (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [derivStepFn]
      have hB1 : (tmDerivStep M).spaceOf ((q, idx), y) ≤ 8 * mulSpace M (2 * W) + 210000 * W := by
        linarith only [hstS, hW1]
      have hB2 : 3 * (nat2Enc (q, idx)).length + 2 * (natEnc y).length +
          4 * (listBitEnc natEnc (if idx = 0 then [] else [(y * idx) % q])).length +
          2 * (nat2Enc (q, idx + 1)).length + 8 ≤
            8 * mulSpace M (2 * W) + 210000 * W := by
        have h0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
        linarith only [h0, hStL, hyW, hEmL, hNextStL, hW1]
      exact max_le (max_le hB1 hB2) hrest
  have hInL : (pairBitEnc natEnc polyEnc p).length ≤ 3 * S := by
    rw [pairBitEnc_length]; dsimp only [q, f, S]; omega
  have hInitStL : (nat2Enc (q, 0)).length ≤ 3 * S := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [natEnc_length_zero]; dsimp only [S]; omega
  have hFinStL : (nat2Enc (q, f.length)).length ≤ 3 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd, m, W]; omega
  have hPrepOutL : (pairBitEnc nat2Enc polyEnc ((q, 0), f)).length ≤ 8 * S := by
    rw [pairBitEnc_length]; dsimp only [S] at hInitStL ⊢; omega
  have hScanOutL : (pairBitEnc nat2Enc polyEnc (listScanRev derivStepFn (q, 0) f)).length ≤ 13 * ((m + 1) * W) := by
    rw [pairBitEnc_length, hScanEq.1]; dsimp only [polyEnc] at hRevL ⊢; omega
  have hFstT : (TM2Spec.fst natEnc polyEnc).timeOf p ≤ 14 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, f, S]; omega
  have hFstS : (TM2Spec.fst natEnc polyEnc).spaceOf p ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, f, S]; omega
  have hSndT : (TM2Spec.snd natEnc polyEnc).timeOf p ≤ 14 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, f, S]; omega
  have hSndS : (TM2Spec.snd natEnc polyEnc).spaceOf p ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, f, S]; omega
  have hC0T : (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0).timeOf p ≤ 12 * S := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC0S : (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0).spaceOf p ≤ 12 * S := by
    simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
  have hScanT : (tmListScanStream (tmDerivStep M)).timeOf ((q, 0), f) ≤
      12 * 10 ^ 10 * ((m + 1) * (mulTimeBound M (2 * W) + W ^ 2) + S) := by
    have hs := tmListScanStream_timeOf_le (tmDerivStep M) ((q, 0), f)
    have ht := hStepT 0 f (by omega) hfB
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have h1 : m * (11 * 10 ^ 10 * (mulTimeBound M (2 * W) + W ^ 2)) ≤
        11 * 10 ^ 10 * ((m + 1) * (mulTimeBound M (2 * W) + W ^ 2)) := by
      have : m * (mulTimeBound M (2 * W) + W ^ 2) ≤ (m + 1) * (mulTimeBound M (2 * W) + W ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hfS : (listBitEnc natEnc f).length ≤ S := by dsimp only [polyEnc, S]; omega
    linarith
  have hScanS : (tmListScanStream (tmDerivStep M)).spaceOf ((q, 0), f) ≤
      8 * mulSpace M (2 * W) + 220000 * ((m + 1) * W) + 20 * S := by
    have hs := tmListScanStream_spaceOf_le (tmDerivStep M) ((q, 0), f)
    have hsp := hStepS 0 f (by omega) hfB
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have hfS : (listBitEnc natEnc f).length ≤ S := by dsimp only [polyEnc, S]; omega
    have hWmW : W ≤ (m + 1) * W := hW_mW
    linarith only [hs, hsp, hInitStL, hfS, hFinStL, hRevL, hWmW, hW1]
  dsimp only [tmPolyDerivModQ, TM2Spec.weaken]
  constructor
  · have hInitT := pair_t (TM2Spec.fst natEnc polyEnc) (TM2Spec.const _ natEnc 0) p hFstT hC0T (l := 5 * S)
      (by rw [natEnc_length_zero]; dsimp only [q, S] at hInL ⊢; omega)
    have hPrepT := pair_t _ (TM2Spec.snd natEnc polyEnc) p hInitT hSndT (l := 9 * S)
      (by dsimp only [q, f, S, nat2Enc] at hInL hInitStL ⊢; omega)
    have hC1 := comp_t _ (tmListScanStream (tmDerivStep M)) p hPrepT hScanT (l := 12 * S + 15 * ((m + 1) * W))
      (by dsimp only [q, f, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega)
    have hEndSndT : (TM2Spec.snd nat2Enc polyEnc).timeOf (listScanRev derivStepFn (q, 0) f) ≤ 40 * ((m + 1) * W) := by
      simp only [tm2Spec_snd_timeOf, hScanEq.1]; dsimp only [polyEnc] at hRevL ⊢; omega
    have hC2 := comp_t _ (TM2Spec.snd nat2Enc polyEnc) p hC1 hEndSndT (l := 5 * S + 20 * ((m + 1) * W))
      (by dsimp only [q, f, polyEnc] at hInL hScanOutL hRevL ⊢; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev derivStepFn (q, 0) f).2 ≤ 52 * ((m + 1) * W) :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse natEnc) p hC2 hRevT (l := 5 * S + 15 * ((m + 1) * W))
      (by rw [hScanEq.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [q, f, polyEnc] at hInL hRevL hOutL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hInitS := pair_s_flat (TM2Spec.fst natEnc polyEnc) (TM2Spec.const _ natEnc 0) p hFstS hC0S
      (l := 5 * S) (s := 60 * S) (by rw [natEnc_length_zero]; dsimp only [q, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPrepS := pair_s_flat _ (TM2Spec.snd natEnc polyEnc) p hInitS hSndS
      (l := 9 * S) (s := 150 * S) (by dsimp only [q, f, S, nat2Enc] at hInL hInitStL ⊢; omega) (by omega) (by omega)
    have hC1 := comp_s_flat _ (tmListScanStream (tmDerivStep M)) p hPrepS hScanS
      (l := 12 * S + 15 * ((m + 1) * W)) (s := 12 * mulSpace M (2 * W) + 260000 * ((m + 1) * W) + 2000 * S)
      (by dsimp only [q, f, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega) (by omega) (by omega)
    have hEndSndS : (TM2Spec.snd nat2Enc polyEnc).spaceOf (listScanRev derivStepFn (q, 0) f) ≤ 40 * ((m + 1) * W) := by
      simp only [tm2Spec_snd_spaceOf, hScanEq.1]; dsimp only [polyEnc] at hRevL ⊢; omega
    have hC2 := comp_s_flat _ (TM2Spec.snd nat2Enc polyEnc) p hC1 hEndSndS
      (l := 5 * S + 20 * ((m + 1) * W)) (s := 16 * mulSpace M (2 * W) + 340000 * ((m + 1) * W) + 4000 * S)
      (by dsimp only [q, f, polyEnc] at hInL hScanOutL hRevL ⊢; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev derivStepFn (q, 0) f).2 ≤ 26 * ((m + 1) * W) :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)
    exact comp_s_flat _ (tmListReverse natEnc) p hC2 hRevS
      (l := 5 * S + 15 * ((m + 1) * W)) (s := 20 * mulSpace M (2 * W) + 5 * 10 ^ 5 * ((m + 1) * W + S))
      (by rw [hScanEq.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [q, f, polyEnc] at hInL hRevL hOutL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyDerivModQ

/-! ### FinTM2 Compilation of `polyFormalIntModQ` -/

private def formalIntStepFn (p : (ℕ × ℕ) × ℕ) : List ℕ × (ℕ × ℕ) :=
  ([(p.2 * natPowMod p.1.2 (p.1.1 - 2) p.1.1) % p.1.1], (p.1.1, p.1.2 + 1))

private noncomputable def tmFormalIntPowArg :
    TM2Spec (pairBitEnc nat2Enc natEnc) nat3Enc (fun p => (p.1.2, (p.1.1 - 2, p.1.1))) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mI := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)
  let mQ2 := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 2)) tmNatSub
  let mRaw := TM2Spec.pair mI (TM2Spec.pair mQ2 mQ)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntPowArg_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmFormalIntPowArg.timeOf p ≤ 30000 * W ∧
    tmFormalIntPowArg.spaceOf p ≤ 1000 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have h2L : (natEnc 2).length = 2 := by decide
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ2L : (natEnc (q - 2)).length ≤ W := le_trans (natEnc_length_sub_le q 2) (by dsimp only [W]; omega)
  have hPQ2L : (nat2Enc (q, 2)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [h2L]; dsimp only [W]; omega
  have hQ2QL : (pairBitEnc natEnc natEnc (q - 2, q)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only [W] at hQ2L ⊢; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, idx, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, idx, W]; omega
  have hI0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, idx, W]; omega
  have hI0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, idx, W]; omega
  have hSubT0 : tmNatSub.timeOf (q, 2) ≤ 60 * W := by
    have ht := tmNatSub_timeOf_le (q, 2); dsimp only [Prod.fst, Prod.snd] at ht; rw [h2L] at ht; dsimp only [W]; omega
  have hSubS0 : tmNatSub.spaceOf (q, 2) ≤ 40 * W := by
    have hs := tmNatSub_spaceOf_le (q, 2); dsimp only [Prod.fst, Prod.snd] at hs; rw [h2L] at hs; dsimp only [W]; omega
  dsimp only [tmFormalIntPowArg, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hIT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hI0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hTwoT : (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 2).timeOf p ≤ 30 * W := by
      simp only [tm2Spec_const_timeOf]; omega
    have hPQ2T := pair_t _ _ p hQT hTwoT (l := 10 * W) (by rw [h2L]; dsimp only [q, W] at hInL ⊢; omega)
    have hQ2T := comp_t _ tmNatSub p hPQ2T hSubT0 (l := 12 * W)
      (by dsimp only [nat2Enc] at hPQ2L; dsimp only [q, Prod.fst, Prod.snd] at hInL hPQ2L hQ2L ⊢; omega)
    have hPQ2QT := pair_t _ _ p hQ2T hQT (l := 12 * W) (by dsimp only [q, W] at hInL hQ2L ⊢; omega)
    have hAll := pair_t _ _ p hIT hPQ2QT (l := 14 * W) (by dsimp only [q, idx, W] at hInL hQ2QL ⊢; omega)
    linarith only [hAll, hW1]
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hIS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hI0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hTwoS : (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 2).spaceOf p ≤ 30 * W := by
      simp only [tm2Spec_const_spaceOf, h2L]; omega
    have hPQ2S := pair_s_flat _ _ p hQS hTwoS (l := 10 * W) (s := 200 * W) (by rw [h2L]; dsimp only [q, W] at hInL ⊢; omega) (by omega) (by omega)
    have hQ2S := comp_s_flat _ tmNatSub p hPQ2S hSubS0 (l := 12 * W) (s := 400 * W)
      (by dsimp only [nat2Enc] at hPQ2L; dsimp only [q, Prod.fst, Prod.snd] at hInL hPQ2L hQ2L ⊢; omega) (by omega) (by omega)
    have hPQ2QS := pair_s_flat _ _ p hQ2S hQS (l := 12 * W) (s := 600 * W) (by dsimp only [q, W] at hInL hQ2L ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hIS hPQ2QS (l := 14 * W) (s := 1000 * W) (by dsimp only [q, idx, W] at hInL hQ2QL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmFormalIntPowArg

private noncomputable def tmFormalIntInv (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc (fun p => natPowMod p.1.2 (p.1.1 - 2) p.1.1) :=
  let mRaw := TM2Spec.comp tmFormalIntPowArg (tmNatPowMod M)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntInv_cost (M : MulSpec) (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    (tmFormalIntInv M).timeOf p ≤ 2 * 10 ^ 15 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
    (tmFormalIntInv M).spaceOf p ≤ 3 * mulSpace M (2 * W) + 12 * 10 ^ 5 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW1, hWleW2]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ2L : (natEnc (q - 2)).length ≤ W := le_trans (natEnc_length_sub_le q 2) (by dsimp only [W]; omega)
  have hInvL : (natEnc (natPowMod idx (q - 2) q)).length ≤ W := by
    by_cases hq0 : q = 0
    · simp [natPowMod, hq0, natEnc_length_zero]
    · rw [natPowMod_eq_pow_mod hq0]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
  have hPowArgL : (nat3Enc (idx, (q - 2, q))).length ≤ 6 * W := by rw [nat3Enc_length]; dsimp only [W] at hQ2L ⊢; omega
  have hArgC := tmFormalIntPowArg_cost p
  have hArgT : tmFormalIntPowArg.timeOf p ≤ 30000 * W := hArgC.1
  have hArgS : tmFormalIntPowArg.spaceOf p ≤ 1000 * W := hArgC.2
  have hPowT : (tmNatPowMod M).timeOf (p.1.2, (p.1.1 - 2, p.1.1)) ≤ 5 * 10 ^ 14 * (W * mulTimeBound M (2 * W) + W ^ 3) := by
    have ht := tmNatPowMod_timeOf_le M (p.1.2, (p.1.1 - 2, p.1.1)); dsimp only [Prod.fst, Prod.snd] at ht
    have hm1 : (natEnc (p.1.1 - 2)).length + 1 ≤ W := by have := natEnc_length_sub_le p.1.1 2; dsimp only [q, W]; omega
    have hm2 : mulTimeBound M (2 * (natEnc p.1.1).length) ≤ mulTimeBound M (2 * W) := mulTimeBound_mono M (by dsimp only [q, W]; omega)
    have hmul : ((natEnc (p.1.1 - 2)).length + 1) * mulTimeBound M (2 * (natEnc p.1.1).length) ≤ W * mulTimeBound M (2 * W) :=
      Nat.mul_le_mul hm1 hm2
    have hsq1 : ((natEnc p.1.1).length + (natEnc (p.1.1 - 2)).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have : (natEnc p.1.1).length + (natEnc (p.1.1 - 2)).length + 1 ≤ 2 * W := by dsimp only [q, W] at hQ2L ⊢; omega
      nlinarith only [this]
    have hcb1 : ((natEnc (p.1.1 - 2)).length + 1) * ((natEnc p.1.1).length + (natEnc (p.1.1 - 2)).length + 1) ^ 2 ≤ 4 * W ^ 3 := by
      have := Nat.mul_le_mul hm1 hsq1; nlinarith only [this]
    have hsq2 : ((natEnc p.1.2).length + (natEnc (p.1.1 - 2)).length + (natEnc p.1.1).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have : (natEnc p.1.2).length + (natEnc (p.1.1 - 2)).length + (natEnc p.1.1).length + 1 ≤ 2 * W := by dsimp only [q, idx, W] at hQ2L ⊢; omega
      nlinarith only [this]
    nlinarith only [ht, hmul, hcb1, hsq2, hm1, hW1, hWleW2, hW2leW3]
  have hPowS : (tmNatPowMod M).spaceOf (p.1.2, (p.1.1 - 2, p.1.1)) ≤ 2 * mulSpace M (2 * W) + 10 ^ 6 * W := by
    have hs := tmNatPowMod_spaceOf_le M (p.1.2, (p.1.1 - 2, p.1.1)); dsimp only [Prod.fst, Prod.snd] at hs
    have hm : mulTimeBound M (2 * (natEnc p.1.1).length) * maxPushCount M.tm ≤ mulSpace M (2 * W) :=
      mulSpace_mono M (by dsimp only [q, W]; omega)
    have hle : (natEnc p.1.2).length + (natEnc (p.1.1 - 2)).length + (natEnc p.1.1).length + 1 ≤ 2 * W := by
      dsimp only [q, idx, W] at hQ2L ⊢; omega
    linarith only [hs, hm, hle, hW1]
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hM0 : 0 ≤ W * mulTimeBound M (2 * W) := Nat.zero_le _
  dsimp only [tmFormalIntInv, TM2Spec.weaken]
  constructor
  · have hAll := comp_t tmFormalIntPowArg (tmNatPowMod M) p hArgT hPowT (l := 16 * W)
      (by dsimp only [q, idx, Prod.fst, Prod.snd] at hPowArgL hInvL ⊢; omega)
    nlinarith only [hAll, hM0, hW1, hWleW2, hW2leW3]
  · exact comp_s_flat tmFormalIntPowArg (tmNatPowMod M) p hArgS hPowS (l := 16 * W)
      (s := 3 * mulSpace M (2 * W) + 12 * 10 ^ 5 * W)
      (by dsimp only [q, idx, Prod.fst, Prod.snd] at hPowArgL hInvL ⊢; omega)
      (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])

attribute [irreducible] tmFormalIntInv

private noncomputable def tmFormalIntEmit (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) polyEnc
      (fun p => [(p.2 * natPowMod p.1.2 (p.1.1 - 2) p.1.1) % p.1.1]) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mC := TM2Spec.snd nat2Enc natEnc
  let mProd := TM2Spec.comp (TM2Spec.pair mC (TM2Spec.pair (tmFormalIntInv M) mQ)) (tmNatMulMod M)
  let mRaw := TM2Spec.comp mProd (tmSingleton natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntEmit_cost (M : MulSpec) (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    (tmFormalIntEmit M).timeOf p ≤ 4 * 10 ^ 16 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
    (tmFormalIntEmit M).spaceOf p ≤ 8 * mulSpace M (2 * W) + 18 * 10 ^ 5 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW1, hWleW2]
  have hM_WM : mulTimeBound M (2 * W) ≤ W * mulTimeBound M (2 * W) := Nat.le_mul_of_pos_left _ (by omega)
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hInvL : (natEnc (natPowMod idx (q - 2) q)).length ≤ W := by
    by_cases hq0 : q = 0
    · simp [natPowMod, hq0, natEnc_length_zero]
    · rw [natPowMod_eq_pow_mod hq0]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
  have hInvQL : (pairBitEnc natEnc natEnc (natPowMod idx (q - 2) q, q)).length ≤ 4 * W := by
    rw [pairBitEnc_length]; dsimp only [W] at hInvL ⊢; omega
  have hMulArgL : (nat3Enc (c, (natPowMod idx (q - 2) q, q))).length ≤ 6 * W := by
    rw [nat3Enc_length]; dsimp only [W] at hInvL ⊢; omega
  have hProdL : (natEnc ((c * natPowMod idx (q - 2) q) % q)).length ≤ 2 * W := by
    have h1 := natEnc_length_mod_le (c * natPowMod idx (q - 2) q) q
    have h2 := natEnc_length_mul_le c (natPowMod idx (q - 2) q)
    dsimp only [W]; omega
  have hEmL : (polyEnc [(c * natPowMod idx (q - 2) q) % q]).length ≤ 5 * W := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hCT : (TM2Spec.snd nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hCS : (TM2Spec.snd nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, idx, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, idx, W]; omega
  have hInvC := tmFormalIntInv_cost M p
  have hInvT : (tmFormalIntInv M).timeOf p ≤ 2 * 10 ^ 15 * (W * mulTimeBound M (2 * W) + W ^ 3) := hInvC.1
  have hInvS : (tmFormalIntInv M).spaceOf p ≤ 3 * mulSpace M (2 * W) + 12 * 10 ^ 5 * W := hInvC.2
  have hMulModT : (tmNatMulMod M).timeOf (c, (natPowMod idx (q - 2) q, q)) ≤
      16 * mulTimeBound M (2 * W) + 3 * 10 ^ 9 * W ^ 2 := by
    have ht := tmNatMulMod_timeOf_le M (c, (natPowMod idx (q - 2) q, q)); dsimp only [Prod.fst, Prod.snd] at ht
    have hm := le_mulTimeBound M (n := (natEnc c).length + (natEnc (natPowMod idx (q - 2) q)).length) (k := 2 * W)
      (by dsimp only [W] at hInvL ⊢; omega)
    have hsq : ((natEnc c).length + (natEnc (natPowMod idx (q - 2) q)).length + (natEnc q).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have : (natEnc c).length + (natEnc (natPowMod idx (q - 2) q)).length + (natEnc q).length + 1 ≤ 2 * W := by
        dsimp only [W] at hInvL ⊢; omega
      nlinarith only [this]
    nlinarith only [ht, hm, hsq, hW1, hWleW2]
  have hMulModS : (tmNatMulMod M).spaceOf (c, (natPowMod idx (q - 2) q, q)) ≤ mulSpace M (2 * W) + 80000 * W := by
    have hs := tmNatMulMod_spaceOf_le M (c, (natPowMod idx (q - 2) q, q)); dsimp only [Prod.fst, Prod.snd] at hs
    have hm := le_mulSpace M (n := (natEnc c).length + (natEnc (natPowMod idx (q - 2) q)).length) (k := 2 * W)
      (by dsimp only [W] at hInvL ⊢; omega)
    have hle : (natEnc c).length + (natEnc (natPowMod idx (q - 2) q)).length + (natEnc q).length + 1 ≤ 2 * W := by
      dsimp only [W] at hInvL ⊢; omega
    linarith only [hs, hm, hle, hW1]
  have hSingC := tmSingleton_cost natEnc ((c * natPowMod idx (q - 2) q) % q)
  dsimp only [tmFormalIntEmit, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hInvQT := pair_t _ _ p hInvT hQT (l := 12 * W) (by dsimp only [q, idx, W] at hInL hInvL ⊢; omega)
    have hMulArgT := pair_t (TM2Spec.snd nat2Enc natEnc) _ p hCT hInvQT (l := 14 * W)
      (by dsimp only [q, idx, c, W] at hInL hInvQL ⊢; omega)
    have hProdT := comp_t _ (tmNatMulMod M) p hMulArgT hMulModT (l := 16 * W)
      (by dsimp only [q, idx, c, Prod.fst, Prod.snd] at hMulArgL hProdL ⊢; omega)
    have hAll := comp_t _ (tmSingleton natEnc) p hProdT hSingC.1 (l := 16 * W)
      (by dsimp only [q, idx, c, polyEnc, Prod.fst, Prod.snd] at hProdL hEmL ⊢; omega)
    nlinarith only [hAll, hM_WM, hProdL, hW1, hWleW2, hW2leW3]
  · have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
    have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hInvQS := pair_s_flat _ _ p hInvS hQS (l := 12 * W) (s := 4 * mulSpace M (2 * W) + 13 * 10 ^ 5 * W)
      (by dsimp only [q, idx, W] at hInL hInvL ⊢; omega) (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])
    have hMulArgS := pair_s_flat (TM2Spec.snd nat2Enc natEnc) _ p hCS hInvQS (l := 14 * W)
      (s := 5 * mulSpace M (2 * W) + 14 * 10 ^ 5 * W)
      (by dsimp only [q, idx, c, W] at hInL hInvQL ⊢; omega) (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])
    have hProdS := comp_s_flat _ (tmNatMulMod M) p hMulArgS hMulModS (l := 16 * W)
      (s := 6 * mulSpace M (2 * W) + 16 * 10 ^ 5 * W)
      (by dsimp only [q, idx, c, Prod.fst, Prod.snd] at hMulArgL hProdL ⊢; omega)
      (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])
    exact comp_s_flat _ (tmSingleton natEnc) p hProdS hSingC.2 (l := 16 * W)
      (s := 8 * mulSpace M (2 * W) + 18 * 10 ^ 5 * W)
      (by dsimp only [q, idx, c, polyEnc, Prod.fst, Prod.snd] at hProdL hEmL ⊢; omega)
      (by linarith only [hMS0, hW1, hProdL]) (by linarith only [hMS0, hW1, hProdL])

attribute [irreducible] tmFormalIntEmit

private noncomputable def tmFormalIntNextSt :
    TM2Spec (pairBitEnc nat2Enc natEnc) nat2Enc (fun p => (p.1.1, p.1.2 + 1)) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mI := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)
  let mNextI := TM2Spec.comp (TM2Spec.pair mI (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1)) tmNatAdd
  let mRaw := TM2Spec.pair mQ mNextI
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntNextSt_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmFormalIntNextSt.timeOf p ≤ 20000 * W ∧
    tmFormalIntNextSt.spaceOf p ≤ 800 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hNextIL : (natEnc (idx + 1)).length ≤ W := le_trans (natEnc_length_succ_le idx) (by dsimp only [W]; omega)
  have hPI1L : (nat2Enc (idx, 1)).length ≤ 3 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [natEnc_length_one]; dsimp only [W]; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, idx, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, idx, W]; omega
  have hI0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, idx, W]; omega
  have hI0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, idx, W]; omega
  have hAddT0 : tmNatAdd.timeOf (idx, 1) ≤ 60 * W := by
    have ht := tmNatAdd_timeOf_le (idx, 1); dsimp only [Prod.fst, Prod.snd] at ht; rw [natEnc_length_one] at ht; dsimp only [W]; omega
  have hAddS0 : tmNatAdd.spaceOf (idx, 1) ≤ 40 * W := by
    have hs := tmNatAdd_spaceOf_le (idx, 1); dsimp only [Prod.fst, Prod.snd] at hs; rw [natEnc_length_one] at hs; dsimp only [W]; omega
  dsimp only [tmFormalIntNextSt, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hIT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hI0T (l := 12 * W) (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hOneT : (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1).timeOf p ≤ 30 * W := by simp only [tm2Spec_const_timeOf]; omega
    have hPI1T := pair_t _ _ p hIT hOneT (l := 10 * W) (by rw [natEnc_length_one]; dsimp only [idx, W] at hInL ⊢; omega)
    have hNextIT := comp_t _ tmNatAdd p hPI1T hAddT0 (l := 12 * W)
      (by dsimp only [idx, nat2Enc, Prod.fst, Prod.snd] at hInL hPI1L hNextIL ⊢; omega)
    have hAll := pair_t _ _ p hQT hNextIT (l := 12 * W) (by dsimp only [q, idx, W] at hInL hNextIL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hIS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hI0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, idx, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hOneS : (TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1).spaceOf p ≤ 30 * W := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_one]; omega
    have hPI1S := pair_s_flat _ _ p hIS hOneS (l := 10 * W) (s := 200 * W)
      (by rw [natEnc_length_one]; dsimp only [idx, W] at hInL ⊢; omega) (by omega) (by omega)
    have hNextIS := comp_s_flat _ tmNatAdd p hPI1S hAddS0 (l := 12 * W) (s := 400 * W)
      (by dsimp only [idx, nat2Enc, Prod.fst, Prod.snd] at hInL hPI1L hNextIL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hQS hNextIS (l := 12 * W) (s := 800 * W)
      (by dsimp only [q, idx, W] at hInL hNextIL ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmFormalIntNextSt

private noncomputable def tmFormalIntStep (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc polyEnc nat2Enc) formalIntStepFn :=
  let mRaw := TM2Spec.pair (tmFormalIntEmit M) tmFormalIntNextSt
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntStep_cost (M : MulSpec) (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    (tmFormalIntStep M).timeOf p ≤ 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3) ∧
    (tmFormalIntStep M).spaceOf p ≤ 12 * mulSpace M (2 * W) + 2 * 10 ^ 6 * W := by
  set q := p.1.1; set idx := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc idx).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW1, hWleW2]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, idx, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length nat2Enc natEnc]; dsimp only [c, W] at hN2L ⊢; omega
  have hInvL : (natEnc (natPowMod idx (q - 2) q)).length ≤ W := by
    by_cases hq0 : q = 0
    · simp [natPowMod, hq0, natEnc_length_zero]
    · rw [natPowMod_eq_pow_mod hq0]
      exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
  have hProdL : (natEnc ((c * natPowMod idx (q - 2) q) % q)).length ≤ 2 * W := by
    have h1 := natEnc_length_mod_le (c * natPowMod idx (q - 2) q) q
    have h2 := natEnc_length_mul_le c (natPowMod idx (q - 2) q)
    dsimp only [W]; omega
  have hEmL : (polyEnc [(c * natPowMod idx (q - 2) q) % q]).length ≤ 5 * W := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hNextIL : (natEnc (idx + 1)).length ≤ W := le_trans (natEnc_length_succ_le idx) (by dsimp only [W]; omega)
  have hNextStL : (nat2Enc (q, idx + 1)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [W] at hNextIL ⊢; omega
  have hEmC := tmFormalIntEmit_cost M p
  have hStC := tmFormalIntNextSt_cost p
  have hEmT : (tmFormalIntEmit M).timeOf p ≤ 4 * 10 ^ 16 * (W * mulTimeBound M (2 * W) + W ^ 3) := hEmC.1
  have hEmS : (tmFormalIntEmit M).spaceOf p ≤ 8 * mulSpace M (2 * W) + 18 * 10 ^ 5 * W := hEmC.2
  have hStT : tmFormalIntNextSt.timeOf p ≤ 20000 * W := hStC.1
  have hStS : tmFormalIntNextSt.spaceOf p ≤ 800 * W := hStC.2
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hM0 : 0 ≤ W * mulTimeBound M (2 * W) := Nat.zero_le _
  dsimp only [tmFormalIntStep, TM2Spec.weaken]
  constructor
  · have hAll := pair_t (tmFormalIntEmit M) tmFormalIntNextSt p hEmT hStT (l := 18 * W)
      (by dsimp only [q, idx, c] at hInL hEmL hNextStL ⊢; omega)
    nlinarith only [hAll, hM0, hW1, hWleW2, hW2leW3]
  · exact pair_s_flat (tmFormalIntEmit M) tmFormalIntNextSt p hEmS hStS
      (l := 18 * W) (s := 12 * mulSpace M (2 * W) + 2 * 10 ^ 6 * W)
      (by dsimp only [q, idx, c] at hInL hEmL hNextStL ⊢; omega)
      (by linarith only [hMS0, hW1]) (by linarith only [hMS0, hW1])

attribute [irreducible] tmFormalIntStep

private lemma listScanRev_formalIntStep (q : ℕ) :
    ∀ (idx : ℕ) (ys : List ℕ),
      (listScanRev formalIntStepFn (q, idx) ys).1 = (q, idx + ys.length) ∧
      (listScanRev formalIntStepFn (q, idx) ys).2 =
        ((List.range ys.length).map (fun j => (ys.getD j 0 * natPowMod (idx + j) (q - 2) q) % q)).reverse
  | idx, [] => by simp [listScanRev]
  | idx, y :: ys => by
    rw [listScanRev]
    have hst : formalIntStepFn ((q, idx), y) = ([(y * natPowMod idx (q - 2) q) % q], (q, idx + 1)) := rfl
    rw [hst]
    have ih := listScanRev_formalIntStep q (idx + 1) ys
    constructor
    · rw [ih.1, List.length_cons]; congr 1; omega
    · rw [ih.2, List.length_cons, ← List.reverse_cons]
      apply congr_arg List.reverse
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          rw [List.getD_cons_succ, show idx + 1 + j = idx + (j + 1) by omega]

private noncomputable def tmFormalIntPrep :
    TM2Spec (pairBitEnc nat2Enc polyEnc) (pairBitEnc nat2Enc polyEnc)
      (fun p => ((p.1.1, 1), polyPadTrunc p.1.2 p.2)) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.fst natEnc natEnc)
  let mM := TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.snd natEnc natEnc)
  let mF := TM2Spec.snd nat2Enc polyEnc
  let mPad := TM2Spec.comp (TM2Spec.pair mM mF) tmPolyPadTrunc
  let mInitSt := TM2Spec.pair mQ (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1)
  let mRaw := TM2Spec.pair mInitSt mPad
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntPrep_cost (p : (ℕ × ℕ) × List ℕ) :
    let Lm := (natEnc p.1.2).length + 1
    let S := (polyEnc p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 2
    tmFormalIntPrep.timeOf p ≤ 3 * 10 ^ 8 * ((p.1.2 + 1) * Lm + S) ∧
    tmFormalIntPrep.spaceOf p ≤ 50000 * S + 30000 * p.1.2 := by
  set q := p.1.1; set m := p.1.2; set f := p.2
  set Lm := (natEnc m).length + 1
  set S := (polyEnc f).length + (natEnc q).length + (natEnc m).length + 2
  have hLm1 : 1 ≤ Lm := by dsimp only [Lm]; omega
  have hmLm : m + 1 ≤ (m + 1) * Lm := Nat.le_mul_of_pos_right _ hLm1
  have hN2L : (nat2Enc p.1).length ≤ 3 * S := by rw [nat2Enc_length]; dsimp only [q, m, S]; omega
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 8 * S := by
    rw [pairBitEnc_length]; dsimp only [f, S] at hN2L ⊢; omega
  have hPMFL : (pairBitEnc natEnc polyEnc (m, f)).length ≤ 3 * S := by rw [pairBitEnc_length]; dsimp only [S]; omega
  have hFpL : (polyEnc (polyPadTrunc m f)).length ≤ S + 2 * m := by
    have := polyEnc_polyPadTrunc_le m f; dsimp only [S]; omega
  have hInitStL : (nat2Enc (q, 1)).length ≤ 3 * S := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [natEnc_length_one]; dsimp only [S]; omega
  have hFstT : (TM2Spec.fst nat2Enc polyEnc).timeOf p ≤ 30 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc polyEnc).spaceOf p ≤ 20 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hFT : (TM2Spec.snd nat2Enc polyEnc).timeOf p ≤ 30 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hFS : (TM2Spec.snd nat2Enc polyEnc).spaceOf p ≤ 20 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [f, S] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, m, S]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, m, S]; omega
  have hM0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, m, S]; omega
  have hM0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, m, S]; omega
  have hPadC := tmPolyPadTrunc_cost (m, f)
  have hPadT : tmPolyPadTrunc.timeOf (m, f) ≤ 5 * 10 ^ 7 * ((m + 1) * Lm + S) := by
    dsimp only at hPadC; dsimp only [Lm, S] at hPadC ⊢; omega
  have hPadS : tmPolyPadTrunc.spaceOf (m, f) ≤ 30000 * S + 20000 * m := by
    dsimp only at hPadC; dsimp only [Lm, S] at hPadC ⊢; omega
  dsimp only [tmFormalIntPrep, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * S :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 14 * S) (by dsimp only [q, m, S, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hMT : (TM2Spec.comp (TM2Spec.fst nat2Enc polyEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * S :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hM0T (l := 14 * S) (by dsimp only [q, m, S, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hPMFT := pair_t _ (TM2Spec.snd nat2Enc polyEnc) p hMT hFT (l := 12 * S) (by dsimp only [m, f, S] at hInL ⊢; omega)
    have hPadAllT := comp_t _ tmPolyPadTrunc p hPMFT hPadT (l := 14 * S + 2 * m)
      (by dsimp only [m, f, Prod.fst, Prod.snd] at hPMFL hFpL ⊢; omega)
    have hOneT : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1).timeOf p ≤ 30 * S := by simp only [tm2Spec_const_timeOf]; omega
    have hInitT := pair_t _ _ p hQT hOneT (l := 12 * S) (by rw [natEnc_length_one]; dsimp only [q, S] at hInL ⊢; omega)
    have hAll := pair_t _ _ p hInitT hPadAllT (l := 14 * S + 2 * m)
      (by dsimp only [q, m, f, Prod.fst, Prod.snd] at hInitStL hFpL ⊢; dsimp only [nat2Enc] at hInitStL; omega)
    exact le_trans hAll (by omega)
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 14 * S) (s := 80 * S)
      (by dsimp only [q, m, S, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hMS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hM0S (l := 14 * S) (s := 80 * S)
      (by dsimp only [q, m, S, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hPMFS := pair_s_flat _ (TM2Spec.snd nat2Enc polyEnc) p hMS hFS (l := 12 * S) (s := 200 * S)
      (by dsimp only [m, f, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPadAllS := comp_s_flat _ tmPolyPadTrunc p hPMFS hPadS (l := 14 * S + 2 * m) (s := 40000 * S + 25000 * m)
      (by dsimp only [m, f, Prod.fst, Prod.snd] at hPMFL hFpL ⊢; omega) (by omega) (by omega)
    have hOneS : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) natEnc 1).spaceOf p ≤ 30 * S := by
      simp only [tm2Spec_const_spaceOf, natEnc_length_one]; omega
    have hInitS := pair_s_flat _ _ p hQS hOneS (l := 12 * S) (s := 200 * S)
      (by rw [natEnc_length_one]; dsimp only [q, S] at hInL ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hInitS hPadAllS (l := 14 * S + 2 * m) (s := 50000 * S + 30000 * m)
      (by dsimp only [q, m, f, Prod.fst, Prod.snd] at hInitStL hFpL ⊢; dsimp only [nat2Enc] at hInitStL; omega) (by omega) (by omega)

attribute [irreducible] tmFormalIntPrep

private noncomputable def tmFormalIntBody (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc
      (fun p => (listScanRev formalIntStepFn (p.1.1, 1) (polyPadTrunc p.1.2 p.2)).2.reverse) :=
  let mScan := TM2Spec.comp tmFormalIntPrep (tmListScanStream (tmFormalIntStep M))
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd nat2Enc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmFormalIntBody_cost (M : MulSpec) (p : (ℕ × ℕ) × List ℕ) {B : ℕ}
    (hfB : ∀ c ∈ p.2, (natEnc c).length ≤ B) :
    let W := (natEnc p.1.1).length + (natEnc (p.1.2 + 1)).length + B + 2
    let S := (polyEnc p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 2
    (tmFormalIntBody M).timeOf p ≤ 4 * 10 ^ 18 * ((p.1.2 + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) + S) ∧
    (tmFormalIntBody M).spaceOf p ≤ 30 * mulSpace M (2 * W) + 35 * 10 ^ 5 * ((p.1.2 + 1) * W) + 300000 * S := by
  set q := p.1.1; set m := p.1.2; set f := p.2
  set W := (natEnc q).length + (natEnc (m + 1)).length + B + 2
  set S := (polyEnc f).length + (natEnc q).length + (natEnc m).length + 2
  set fp := polyPadTrunc m f
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW1, hWleW2]
  have hW_mW : W ≤ (m + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hm_mW : m + 1 ≤ (m + 1) * W := Nat.le_mul_of_pos_right _ (by omega)
  have hLmW : (natEnc m).length + 1 ≤ W := by
    have := natEnc_length_mono (show m ≤ m + 1 by omega); dsimp only [W]; omega
  have hmLm_W3 : (m + 1) * ((natEnc m).length + 1) ≤ (m + 1) * W ^ 3 :=
    Nat.mul_le_mul_left _ (le_trans hLmW (le_trans hWleW2 hW2leW3))
  have hmW_W3 : (m + 1) * W ≤ (m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hFpLen : fp.length = m := polyPadTrunc_length m f
  have hFpB : ∀ c ∈ fp, (natEnc c).length ≤ B := by
    intro c hc
    rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
    have him : i < m := by rw [← hFpLen]; exact hi
    have hget : fp[i]'hi = f.getD i 0 := by
      have h1 : fp[i]'hi = fp.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [h1, polyPadTrunc_getD, ite_eq_left him]
    rw [hget]
    by_cases hif : i < f.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hif, Option.getD_some]
      exact hfB _ (List.getElem_mem hif)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hif), natEnc_length_zero]
  have hFpL : (polyEnc fp).length ≤ S + 2 * m := by
    have := polyEnc_polyPadTrunc_le m f; dsimp only [fp, S]; omega
  have hScanEq := listScanRev_formalIntStep q 1 fp
  rw [hFpLen] at hScanEq
  have hRevBodyL : (listBitEnc natEnc (listScanRev formalIntStepFn (q, 1) fp).2).length ≤ 6 * ((m + 1) * W) := by
    rw [hScanEq.2, listBitEnc_reverse_length]
    have h1 := listBitEnc_length_le_mul natEnc
      (xs := (List.range m).map (fun j => (fp.getD j 0 * natPowMod (1 + j) (q - 2) q) % q)) (W := 2 * W) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hfj : (natEnc (fp.getD j 0)).length ≤ B := by
        have hjf : j < fp.length := by rw [hFpLen]; exact hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, Option.getD_some]
        exact hFpB _ (List.getElem_mem hjf)
      have hInvL : (natEnc (natPowMod (1 + j) (q - 2) q)).length ≤ W := by
        by_cases hq0 : q = 0
        · simp [natPowMod, hq0, natEnc_length_zero]
        · rw [natPowMod_eq_pow_mod hq0]
          exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
      have h1 := natEnc_length_mod_le (fp.getD j 0 * natPowMod (1 + j) (q - 2) q) q
      have h2 := natEnc_length_mul_le (fp.getD j 0) (natPowMod (1 + j) (q - 2) q)
      dsimp only [W]; omega)
    simp only [List.length_map, List.length_range] at h1
    have h2 : m * (2 * (2 * W) + 2) ≤ (m + 1) * (6 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (m + 1) * (6 * W) = 6 * ((m + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hRevL : (listBitEnc natEnc (listScanRev formalIntStepFn (q, 1) fp).2.reverse).length ≤ 6 * ((m + 1) * W) := by
    rw [listBitEnc_reverse_length]; exact hRevBodyL
  have hStepT : ∀ (idx : ℕ) (ys : List ℕ), idx + ys.length ≤ m + 1 → (∀ c ∈ ys, (natEnc c).length ≤ B) →
      listScanTime nat2Enc natEnc natEnc formalIntStepFn (tmFormalIntStep M).timeOf (q, idx) ys ≤
        ys.length * (3 * 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3)) := by
    intro idx ys hlen hys; induction ys generalizing idx with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy := hys y (List.mem_cons_self ..)
      have hidxL : (natEnc idx).length ≤ (natEnc (m + 1)).length :=
        natEnc_length_mono (by rw [List.length_cons] at hlen; omega)
      have hst := tmFormalIntStep_cost M ((q, idx), y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc idx).length + (natEnc y).length + 2 ≤ W := by dsimp only [W]; omega
      have hmul : ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2) *
          mulTimeBound M (2 * ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2)) ≤
          W * mulTimeBound M (2 * W) := Nat.mul_le_mul hWy (mulTimeBound_mono M (by omega))
      have hcb : ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2) ^ 3 ≤ W ^ 3 :=
        Nat.pow_le_pow_left hWy 3
      have hstT : (tmFormalIntStep M).timeOf ((q, idx), y) ≤ 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3) := by
        nlinarith only [hst.1, hmul, hcb]
      have hStL : (nat2Enc (q, idx)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hNextStL : (nat2Enc (q, idx + 1)).length ≤ 4 * W := by
        rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; have := natEnc_length_succ_le idx; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(y * natPowMod idx (q - 2) q) % q]).length ≤ 5 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have hInvL : (natEnc (natPowMod idx (q - 2) q)).length ≤ W := by
          by_cases hq0 : q = 0
          · simp [natPowMod, hq0, natEnc_length_zero]
          · rw [natPowMod_eq_pow_mod hq0]
            exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
        have := natEnc_length_mod_le (y * natPowMod idx (q - 2) q) q
        have := natEnc_length_mul_le y (natPowMod idx (q - 2) q); dsimp only [W]; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (idx + 1) (by rw [List.length_cons] at hlen; omega) (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [formalIntStepFn] at hrest ⊢
      have hM0 : 0 ≤ W * mulTimeBound M (2 * W) := Nat.zero_le _
      have hstep : 2 * (tmFormalIntStep M).timeOf ((q, idx), y) + 18 * (nat2Enc (q, idx)).length + 12 * (natEnc y).length +
          16 * (listBitEnc natEnc [(y * natPowMod idx (q - 2) q) % q]).length + 12 * (nat2Enc (q, idx + 1)).length + 50 ≤
            3 * 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3) := by
        nlinarith only [hstT, hM0, hStL, hNextStL, hEmL, hyW, hW1, hWleW2, hW2leW3]
      linarith
  have hStepS : ∀ (idx : ℕ) (ys : List ℕ), idx + ys.length ≤ m + 1 → (∀ c ∈ ys, (natEnc c).length ≤ B) →
      listScanSpace nat2Enc natEnc natEnc formalIntStepFn (tmFormalIntStep M).spaceOf (q, idx) ys ≤
        12 * mulSpace M (2 * W) + 21 * 10 ^ 5 * W := by
    intro idx ys hlen hys; induction ys generalizing idx with
    | nil =>
      rw [listScanSpace]
      have hStL : (nat2Enc (q, idx)).length ≤ 3 * W := by
        rw [nat2Enc_length]; have := natEnc_length_mono (show idx ≤ m + 1 by omega); dsimp only [W]; omega
      have h0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
      linarith only [hStL, h0, hW1]
    | cons y ys ih =>
      rw [listScanSpace]
      have hy := hys y (List.mem_cons_self ..)
      have hidxL : (natEnc idx).length ≤ (natEnc (m + 1)).length :=
        natEnc_length_mono (by rw [List.length_cons] at hlen; omega)
      have hst := tmFormalIntStep_cost M ((q, idx), y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc idx).length + (natEnc y).length + 2 ≤ W := by dsimp only [W]; omega
      have hmS : mulSpace M (2 * ((natEnc q).length + (natEnc idx).length + (natEnc y).length + 2)) ≤ mulSpace M (2 * W) :=
        mulSpace_mono M (by omega)
      have hstS : (tmFormalIntStep M).spaceOf ((q, idx), y) ≤ 12 * mulSpace M (2 * W) + 2 * 10 ^ 6 * W := by
        linarith only [hst.2, hmS, hWy]
      have hStL : (nat2Enc (q, idx)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hNextStL : (nat2Enc (q, idx + 1)).length ≤ 4 * W := by
        rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; have := natEnc_length_succ_le idx; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(y * natPowMod idx (q - 2) q) % q]).length ≤ 5 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]
        have hInvL : (natEnc (natPowMod idx (q - 2) q)).length ≤ W := by
          by_cases hq0 : q = 0
          · simp [natPowMod, hq0, natEnc_length_zero]
          · rw [natPowMod_eq_pow_mod hq0]
            exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
        have := natEnc_length_mod_le (y * natPowMod idx (q - 2) q) q
        have := natEnc_length_mul_le y (natPowMod idx (q - 2) q); dsimp only [W]; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hrest := ih (idx + 1) (by rw [List.length_cons] at hlen; omega) (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [formalIntStepFn]
      have hB1 : (tmFormalIntStep M).spaceOf ((q, idx), y) ≤ 12 * mulSpace M (2 * W) + 21 * 10 ^ 5 * W := by
        linarith only [hstS, hW1]
      have hB2 : 3 * (nat2Enc (q, idx)).length + 2 * (natEnc y).length +
          4 * (listBitEnc natEnc [(y * natPowMod idx (q - 2) q) % q]).length +
          2 * (nat2Enc (q, idx + 1)).length + 8 ≤
            12 * mulSpace M (2 * W) + 21 * 10 ^ 5 * W := by
        have h0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
        linarith only [h0, hStL, hyW, hEmL, hNextStL, hW1]
      exact max_le (max_le hB1 hB2) hrest
  have hN2L : (nat2Enc p.1).length ≤ 3 * S := by rw [nat2Enc_length]; dsimp only [q, m, S]; omega
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 8 * S := by
    rw [pairBitEnc_length]; dsimp only [f, S] at hN2L ⊢; omega
  have hInitStL : (nat2Enc (q, 1)).length ≤ 3 * S := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [natEnc_length_one]; dsimp only [S]; omega
  have hFinStL : (nat2Enc (q, 1 + m)).length ≤ 3 * W := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [show 1 + m = m + 1 by omega]; dsimp only [W]; omega
  have hPrepOutL : (pairBitEnc nat2Enc polyEnc ((q, 1), fp)).length ≤ 8 * S + 2 * ((m + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only [S] at hInitStL hFpL ⊢; omega
  have hScanOutL : (pairBitEnc nat2Enc polyEnc (listScanRev formalIntStepFn (q, 1) fp)).length ≤ 13 * ((m + 1) * W) := by
    rw [pairBitEnc_length, hScanEq.1]; dsimp only [polyEnc] at hRevBodyL ⊢; omega
  have hPrepC := tmFormalIntPrep_cost p
  have hPrepT : tmFormalIntPrep.timeOf p ≤ 3 * 10 ^ 8 * ((m + 1) * ((natEnc m).length + 1) + S) := hPrepC.1
  have hPrepS : tmFormalIntPrep.spaceOf p ≤ 50000 * S + 30000 * m := hPrepC.2
  have hScanT : (tmListScanStream (tmFormalIntStep M)).timeOf ((q, 1), fp) ≤
      4 * 10 ^ 17 * ((m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) + S) := by
    have hs := tmListScanStream_timeOf_le (tmFormalIntStep M) ((q, 1), fp)
    have ht := hStepT 1 fp (by rw [hFpLen]; omega) hFpB; rw [hFpLen] at ht
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    have h1 : m * (3 * 10 ^ 17 * (W * mulTimeBound M (2 * W) + W ^ 3)) ≤
        3 * 10 ^ 17 * ((m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3)) := by
      have : m * (W * mulTimeBound M (2 * W) + W ^ 3) ≤ (m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    dsimp only [polyEnc] at hFpL
    linarith
  have hScanS : (tmListScanStream (tmFormalIntStep M)).spaceOf ((q, 1), fp) ≤
      12 * mulSpace M (2 * W) + 22 * 10 ^ 5 * ((m + 1) * W) + 20 * S := by
    have hs := tmListScanStream_spaceOf_le (tmFormalIntStep M) ((q, 1), fp)
    have hsp := hStepS 1 fp (by rw [hFpLen]; omega) hFpB
    dsimp only [Prod.fst, Prod.snd] at hs; rw [hScanEq.1] at hs
    dsimp only [polyEnc] at hFpL
    linarith only [hs, hsp, hInitStL, hFpL, hFinStL, hRevBodyL, hW_mW, hm_mW, hW1]
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hS1 : 2 ≤ S := by dsimp only [S]; omega
  have hPadLe : (m + 1) * ((natEnc m).length + 1) ≤ (m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) :=
    le_trans hmLm_W3 (Nat.mul_le_mul_left _ (by omega))
  dsimp only [tmFormalIntBody, TM2Spec.weaken]
  constructor
  · have hC1 := comp_t tmFormalIntPrep (tmListScanStream (tmFormalIntStep M)) p hPrepT hScanT
      (l := 18 * S + 16 * ((m + 1) * W))
      (by dsimp only [q, m, f, fp, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega)
    have hEndSndT : (TM2Spec.snd nat2Enc polyEnc).timeOf (listScanRev formalIntStepFn (q, 1) fp) ≤ 40 * ((m + 1) * W) := by
      rw [tm2Spec_snd_timeOf, hScanEq.1]; dsimp only [polyEnc]; linarith only [hFinStL, hRevBodyL, hW_mW, hW1]
    have hC2 := comp_t _ (TM2Spec.snd nat2Enc polyEnc) p hC1 hEndSndT (l := 12 * S + 20 * ((m + 1) * W))
      (by dsimp only [q, m, f, fp, polyEnc] at hInL hScanOutL hRevBodyL ⊢; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev formalIntStepFn (q, 1) fp).2 ≤ 52 * ((m + 1) * W) :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse natEnc) p hC2 hRevT (l := 12 * S + 15 * ((m + 1) * W))
      (by dsimp only [q, m, f, fp, polyEnc] at hInL hRevBodyL hRevL ⊢; omega)
    linarith only [hAll, hPadLe, hmW_W3, hW1, hS1]
  · have hC1 := comp_s_flat tmFormalIntPrep (tmListScanStream (tmFormalIntStep M)) p hPrepS hScanS
      (l := 18 * S + 16 * ((m + 1) * W)) (s := 20 * mulSpace M (2 * W) + 25 * 10 ^ 5 * ((m + 1) * W) + 100000 * S)
      (by dsimp only [q, m, f, fp, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega)
      (by linarith only [hMS0, hm_mW, hW_mW, hW1, hS1]) (by linarith only [hMS0, hm_mW, hW_mW, hW1, hS1])
    have hEndSndS : (TM2Spec.snd nat2Enc polyEnc).spaceOf (listScanRev formalIntStepFn (q, 1) fp) ≤ 40 * ((m + 1) * W) := by
      rw [tm2Spec_snd_spaceOf, hScanEq.1]; dsimp only [polyEnc]; linarith only [hFinStL, hRevBodyL, hW_mW, hW1]
    have hC2 := comp_s_flat _ (TM2Spec.snd nat2Enc polyEnc) p hC1 hEndSndS
      (l := 12 * S + 20 * ((m + 1) * W)) (s := 25 * mulSpace M (2 * W) + 30 * 10 ^ 5 * ((m + 1) * W) + 200000 * S)
      (by dsimp only [q, m, f, fp, polyEnc] at hInL hScanOutL hRevBodyL ⊢; omega)
      (by linarith only [hMS0, hW_mW, hW1, hS1]) (by linarith only [hMS0, hW_mW, hW1, hS1])
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev formalIntStepFn (q, 1) fp).2 ≤ 26 * ((m + 1) * W) :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)
    exact comp_s_flat _ (tmListReverse natEnc) p hC2 hRevS
      (l := 12 * S + 15 * ((m + 1) * W)) (s := 30 * mulSpace M (2 * W) + 35 * 10 ^ 5 * ((m + 1) * W) + 300000 * S)
      (by dsimp only [q, m, f, fp, polyEnc] at hInL hRevBodyL hRevL ⊢; omega)
      (by linarith only [hMS0, hW_mW, hW1, hS1]) (by linarith only [hMS0, hW_mW, hW1, hS1])

attribute [irreducible] tmFormalIntBody

/-- Formal integral `((q, m), f) ↦ polyFormalIntModQ q m f` on `FinTM2`. -/
noncomputable def tmPolyFormalIntModQ (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun p => polyFormalIntModQ p.1.1 p.1.2 p.2) :=
  let mRaw := TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc nat2Enc polyEnc) polyEnc [0]) (tmFormalIntBody M)) (tmListAppend natEnc)
  mRaw.weaken (fun p => by
    change [0] ++ (listScanRev formalIntStepFn (p.1.1, 1) (polyPadTrunc p.1.2 p.2)).2.reverse =
      polyFormalIntModQ p.1.1 p.1.2 p.2
    rw [(listScanRev_formalIntStep p.1.1 1 (polyPadTrunc p.1.2 p.2)).2, List.reverse_reverse, polyPadTrunc_length]
    simp only [List.singleton_append, polyFormalIntModQ]
    congr 1; apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      rw [polyPadTrunc_getD, ite_eq_left (by simp at hi2; exact hi2), add_comm])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolyFormalIntModQ_cost (M : MulSpec) (p : (ℕ × ℕ) × List ℕ) {B : ℕ}
    (hfB : ∀ c ∈ p.2, (natEnc c).length ≤ B) :
    let W := (natEnc p.1.1).length + (natEnc (p.1.2 + 1)).length + B + 2
    let S := (polyEnc p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 2
    (tmPolyFormalIntModQ M).timeOf p ≤ 2 * 10 ^ 19 * ((p.1.2 + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) + S) ∧
    (tmPolyFormalIntModQ M).spaceOf p ≤ 40 * mulSpace M (2 * W) + 5 * 10 ^ 6 * ((p.1.2 + 1) * W + S) := by
  set q := p.1.1; set m := p.1.2; set f := p.2
  set W := (natEnc q).length + (natEnc (m + 1)).length + B + 2
  set S := (polyEnc f).length + (natEnc q).length + (natEnc m).length + 2
  set fp := polyPadTrunc m f
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW2leW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW1, hWleW2]
  have hW_mW : W ≤ (m + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hmW_W3 : (m + 1) * W ≤ (m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hFpLen : fp.length = m := polyPadTrunc_length m f
  have hFpB : ∀ c ∈ fp, (natEnc c).length ≤ B := by
    intro c hc
    rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
    have him : i < m := by rw [← hFpLen]; exact hi
    have hget : fp[i]'hi = f.getD i 0 := by
      have h1 : fp[i]'hi = fp.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [h1, polyPadTrunc_getD, ite_eq_left him]
    rw [hget]
    by_cases hif : i < f.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hif, Option.getD_some]
      exact hfB _ (List.getElem_mem hif)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hif), natEnc_length_zero]
  have hScanEq := listScanRev_formalIntStep q 1 fp
  rw [hFpLen] at hScanEq
  have hRevL : (listBitEnc natEnc (listScanRev formalIntStepFn (q, 1) fp).2.reverse).length ≤ 6 * ((m + 1) * W) := by
    rw [hScanEq.2, List.reverse_reverse]
    have h1 := listBitEnc_length_le_mul natEnc
      (xs := (List.range m).map (fun j => (fp.getD j 0 * natPowMod (1 + j) (q - 2) q) % q)) (W := 2 * W) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hfj : (natEnc (fp.getD j 0)).length ≤ B := by
        have hjf : j < fp.length := by rw [hFpLen]; exact hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, Option.getD_some]
        exact hFpB _ (List.getElem_mem hjf)
      have hInvL : (natEnc (natPowMod (1 + j) (q - 2) q)).length ≤ W := by
        by_cases hq0 : q = 0
        · simp [natPowMod, hq0, natEnc_length_zero]
        · rw [natPowMod_eq_pow_mod hq0]
          exact le_trans (natEnc_length_mono (le_of_lt (Nat.mod_lt _ (by omega)))) (by dsimp only [W]; omega)
      have h1 := natEnc_length_mod_le (fp.getD j 0 * natPowMod (1 + j) (q - 2) q) q
      have h2 := natEnc_length_mul_le (fp.getD j 0) (natPowMod (1 + j) (q - 2) q)
      dsimp only [W]; omega)
    simp only [List.length_map, List.length_range] at h1
    have h2 : m * (2 * (2 * W) + 2) ≤ (m + 1) * (6 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (m + 1) * (6 * W) = 6 * ((m + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hZeroL : (polyEnc [0]).length = 2 := by
    dsimp only [polyEnc]; rw [listBitEnc_cons_length]; simp [listBitEnc, natEnc_length_zero]
  have hOutL : (listBitEnc natEnc ([0] ++ (listScanRev formalIntStepFn (q, 1) fp).2.reverse)).length ≤ 6 * ((m + 1) * W) + 2 := by
    rw [listBitEnc_append, List.length_append]; dsimp only [polyEnc] at hZeroL; rw [hZeroL]; omega
  have hN2L : (nat2Enc p.1).length ≤ 3 * S := by rw [nat2Enc_length]; dsimp only [q, m, S]; omega
  have hInL : (pairBitEnc nat2Enc polyEnc p).length ≤ 8 * S := by
    rw [pairBitEnc_length]; dsimp only [f, S] at hN2L ⊢; omega
  have hAppInL : (pairBitEnc polyEnc polyEnc ([0], (listScanRev formalIntStepFn (q, 1) fp).2.reverse)).length ≤ 7 * ((m + 1) * W) + 6 := by
    rw [pairBitEnc_length, hZeroL]; dsimp only [polyEnc] at hRevL ⊢; omega
  have hBodyC := tmFormalIntBody_cost M p hfB
  have hBodyT : (tmFormalIntBody M).timeOf p ≤ 4 * 10 ^ 18 * ((m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) + S) := hBodyC.1
  have hBodyS : (tmFormalIntBody M).spaceOf p ≤ 30 * mulSpace M (2 * W) + 35 * 10 ^ 5 * ((m + 1) * W) + 300000 * S := hBodyC.2
  have hMS0 : 0 ≤ mulSpace M (2 * W) := Nat.zero_le _
  have hS1 : 2 ≤ S := by dsimp only [S]; omega
  dsimp only [tmPolyFormalIntModQ, TM2Spec.weaken]
  constructor
  · have hZ0T : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) polyEnc [0]).timeOf p ≤ 30 * S := by
      simp only [tm2Spec_const_timeOf]; omega
    have hPAppT := pair_t _ (tmFormalIntBody M) p hZ0T hBodyT (l := 12 * S + 8 * ((m + 1) * W))
      (by rw [hZeroL]; dsimp only [q, m, f, fp, polyEnc] at hInL hRevL ⊢; omega)
    have hAppT : (tmListAppend natEnc).timeOf ([0], (listScanRev formalIntStepFn (q, 1) fp).2.reverse) ≤
        50 * ((m + 1) * W) := by
      have ha := tmListAppend_timeOf_le natEnc ([0], (listScanRev formalIntStepFn (q, 1) fp).2.reverse)
      dsimp only [Prod.fst, Prod.snd] at ha; dsimp only [polyEnc] at hZeroL; rw [hZeroL] at ha; omega
    have hAll := comp_t _ (tmListAppend natEnc) p hPAppT hAppT (l := 15 * S + 16 * ((m + 1) * W))
      (by dsimp only [polyEnc] at hAppInL; dsimp only [q, m, f, fp] at hInL hAppInL hOutL ⊢; omega)
    have hM0 : 0 ≤ (m + 1) * (W * mulTimeBound M (2 * W) + W ^ 3) := Nat.zero_le _
    linarith only [hAll, hM0, hmW_W3, hW1, hS1]
  · have hZ0S : (TM2Spec.const (pairBitEnc nat2Enc polyEnc) polyEnc [0]).spaceOf p ≤ 30 * S := by
      simp only [tm2Spec_const_spaceOf, hZeroL]; omega
    have hPAppS := pair_s_flat _ (tmFormalIntBody M) p hZ0S hBodyS
      (l := 12 * S + 8 * ((m + 1) * W)) (s := 35 * mulSpace M (2 * W) + 40 * 10 ^ 5 * ((m + 1) * W) + 400000 * S)
      (by rw [hZeroL]; dsimp only [q, m, f, fp, polyEnc] at hInL hRevL ⊢; omega)
      (by linarith only [hMS0, hW_mW, hW1, hS1]) (by linarith only [hMS0, hW_mW, hW1, hS1])
    have hAppS : (tmListAppend natEnc).spaceOf ([0], (listScanRev formalIntStepFn (q, 1) fp).2.reverse) ≤
        26 * ((m + 1) * W) := by
      have ha := tmListAppend_spaceOf_le natEnc ([0], (listScanRev formalIntStepFn (q, 1) fp).2.reverse)
      dsimp only [Prod.fst, Prod.snd] at ha; dsimp only [polyEnc] at hZeroL; rw [hZeroL] at ha; omega
    exact comp_s_flat _ (tmListAppend natEnc) p hPAppS hAppS
      (l := 15 * S + 16 * ((m + 1) * W)) (s := 40 * mulSpace M (2 * W) + 5 * 10 ^ 6 * ((m + 1) * W + S))
      (by dsimp only [polyEnc] at hAppInL; dsimp only [q, m, f, fp] at hInL hAppInL hOutL ⊢; omega)
      (by linarith only [hMS0, hW_mW, hW1, hS1]) (by linarith only [hMS0, hW_mW, hW1, hS1])

attribute [irreducible] tmPolyFormalIntModQ

/-! ### FinTM2 Compilation of `polyPrefixSumsModQ` -/

private def prefixSumStepFn (p : (ℕ × ℕ) × ℕ) : List ℕ × (ℕ × ℕ) :=
  let acc' := (p.1.2 + p.2) % p.1.1
  ([acc'], (p.1.1, acc'))

private noncomputable def tmPrefixSumAcc' :
    TM2Spec (pairBitEnc nat2Enc natEnc) natEnc (fun p => (p.1.2 + p.2) % p.1.1) :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mAcc := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)
  let mC := TM2Spec.snd nat2Enc natEnc
  let mSum := TM2Spec.comp (TM2Spec.pair mAcc mC) tmNatAdd
  let mRaw := TM2Spec.comp (TM2Spec.pair mSum mQ) tmNatMod
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPrefixSumAcc'_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmPrefixSumAcc'.timeOf p ≤ 4 * 10 ^ 9 * W ^ 2 ∧
    tmPrefixSumAcc'.spaceOf p ≤ 80000 * W := by
  set q := p.1.1; set acc := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc acc).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, acc, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length]; dsimp only [c, W] at hN2L ⊢; omega
  have hSumL : (natEnc (acc + c)).length ≤ W := le_trans (natEnc_length_add_le acc c) (by dsimp only [W]; omega)
  have hAcc'L : (natEnc ((acc + c) % q)).length ≤ W := le_trans (natEnc_length_mod_le _ _) hSumL
  have hP1L : (nat2Enc (acc, c)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
  have hP2L : (nat2Enc (acc + c, q)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [W] at hSumL ⊢; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hCT : (TM2Spec.snd nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hCS : (TM2Spec.snd nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, acc, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, acc, W]; omega
  have hA0T : (TM2Spec.snd natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, acc, W]; omega
  have hA0S : (TM2Spec.snd natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, acc, W]; omega
  have hAddT0 : tmNatAdd.timeOf (acc, c) ≤ 60 * W := by
    have ht := tmNatAdd_timeOf_le (acc, c); dsimp only [Prod.fst, Prod.snd] at ht; dsimp only [W]; omega
  have hAddS0 : tmNatAdd.spaceOf (acc, c) ≤ 40 * W := by
    have hs := tmNatAdd_spaceOf_le (acc, c); dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W]; omega
  have hModT : tmNatMod.timeOf (acc + c, q) ≤ 15 * 10 ^ 8 * W ^ 2 := by
    have ht := tmNatMod_timeOf_le (acc + c, q); dsimp only [Prod.fst, Prod.snd] at ht
    have hsq : ((natEnc (acc + c)).length + (natEnc q).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have : (natEnc (acc + c)).length + (natEnc q).length + 1 ≤ 2 * W := by dsimp only [W] at hSumL ⊢; omega
      nlinarith only [this]
    nlinarith only [ht, hsq, hW1, hWleW2]
  have hModS : tmNatMod.spaceOf (acc + c, q) ≤ 66000 * W := by
    have hs := tmNatMod_spaceOf_le (acc + c, q); dsimp only [Prod.fst, Prod.snd] at hs; dsimp only [W] at hSumL ⊢; omega
  dsimp only [tmPrefixSumAcc', TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, acc, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hAT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.snd natEnc natEnc) p hFstT hA0T (l := 12 * W) (by dsimp only [q, acc, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hP1T := pair_t _ (TM2Spec.snd nat2Enc natEnc) p hAT hCT (l := 10 * W) (by dsimp only [acc, c, W] at hInL ⊢; omega)
    have hSumT := comp_t _ tmNatAdd p hP1T hAddT0 (l := 12 * W)
      (by dsimp only [acc, c, W, nat2Enc, Prod.fst, Prod.snd] at hInL hP1L hSumL ⊢; omega)
    have hP2T := pair_t _ _ p hSumT hQT (l := 10 * W) (by dsimp only [q, acc, c, W, Prod.fst, Prod.snd] at hInL hSumL ⊢; omega)
    have hAll := comp_t _ tmNatMod p hP2T hModT (l := 14 * W)
      (by dsimp only [q, acc, c, W, nat2Enc, Prod.fst, Prod.snd] at hInL hP2L hAcc'L ⊢; omega)
    exact le_trans hAll (by omega)
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, acc, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hAS := comp_s_flat _ (TM2Spec.snd natEnc natEnc) p hFstS hA0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, acc, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hP1S := pair_s_flat _ (TM2Spec.snd nat2Enc natEnc) p hAS hCS (l := 10 * W) (s := 200 * W)
      (by dsimp only [acc, c, W] at hInL ⊢; omega) (by omega) (by omega)
    have hSumS := comp_s_flat _ tmNatAdd p hP1S hAddS0 (l := 12 * W) (s := 400 * W)
      (by dsimp only [acc, c, W, nat2Enc, Prod.fst, Prod.snd] at hInL hP1L hSumL ⊢; omega) (by omega) (by omega)
    have hP2S := pair_s_flat _ _ p hSumS hQS (l := 10 * W) (s := 600 * W)
      (by dsimp only [q, acc, c, W, Prod.fst, Prod.snd] at hInL hSumL ⊢; omega) (by omega) (by omega)
    exact comp_s_flat _ tmNatMod p hP2S hModS (l := 14 * W) (s := 80000 * W)
      (by dsimp only [q, acc, c, W, nat2Enc, Prod.fst, Prod.snd] at hInL hP2L hAcc'L ⊢; omega) (by omega) (by omega)

attribute [irreducible] tmPrefixSumAcc'

private noncomputable def tmPrefixSumStep :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc polyEnc nat2Enc) prefixSumStepFn :=
  let mQ := TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)
  let mRaw := TM2Spec.pair (TM2Spec.comp tmPrefixSumAcc' (tmSingleton natEnc)) (TM2Spec.pair mQ tmPrefixSumAcc')
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmPrefixSumStep_cost (p : (ℕ × ℕ) × ℕ) :
    let W := (natEnc p.1.1).length + (natEnc p.1.2).length + (natEnc p.2).length + 2
    tmPrefixSumStep.timeOf p ≤ 4 * 10 ^ 10 * W ^ 2 ∧
    tmPrefixSumStep.spaceOf p ≤ 120000 * W := by
  set q := p.1.1; set acc := p.1.2; set c := p.2
  set W := (natEnc q).length + (natEnc acc).length + (natEnc c).length + 2
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hN2L : (nat2Enc p.1).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [q, acc, W]; omega
  have hInL : (pairBitEnc nat2Enc natEnc p).length ≤ 7 * W := by
    rw [pairBitEnc_length]; dsimp only [c, W] at hN2L ⊢; omega
  have hSumL : (natEnc (acc + c)).length ≤ W := le_trans (natEnc_length_add_le acc c) (by dsimp only [W]; omega)
  have hAcc'L : (natEnc ((acc + c) % q)).length ≤ W := le_trans (natEnc_length_mod_le _ _) hSumL
  have hEmL : (polyEnc [(acc + c) % q]).length ≤ 3 * W := by
    rw [polyEnc, listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; omega
  have hNextStL : (nat2Enc (q, (acc + c) % q)).length ≤ 4 * W := by rw [nat2Enc_length]; dsimp only [W] at hAcc'L ⊢; omega
  have hFstT : (TM2Spec.fst nat2Enc natEnc).timeOf p ≤ 30 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hFstS : (TM2Spec.fst nat2Enc natEnc).spaceOf p ≤ 20 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [c, W] at hN2L ⊢; omega
  have hQ0T : (TM2Spec.fst natEnc natEnc).timeOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, acc, W]; omega
  have hQ0S : (TM2Spec.fst natEnc natEnc).spaceOf p.1 ≤ 12 * W := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, acc, W]; omega
  have hAccC := tmPrefixSumAcc'_cost p
  have hAccT : tmPrefixSumAcc'.timeOf p ≤ 4 * 10 ^ 9 * W ^ 2 := hAccC.1
  have hAccS : tmPrefixSumAcc'.spaceOf p ≤ 80000 * W := hAccC.2
  have hSingC := tmSingleton_cost natEnc ((acc + c) % q)
  dsimp only [tmPrefixSumStep, TM2Spec.weaken]
  constructor
  · have hQT : (TM2Spec.comp (TM2Spec.fst nat2Enc natEnc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 400 * W :=
      le_trans (comp_t _ (TM2Spec.fst natEnc natEnc) p hFstT hQ0T (l := 12 * W) (by dsimp only [q, acc, W, nat2Enc] at hInL hN2L ⊢; omega)) (by omega)
    have hEmT := comp_t tmPrefixSumAcc' (tmSingleton natEnc) p hAccT hSingC.1 (l := 12 * W)
      (by dsimp only [q, acc, c, polyEnc] at hInL hAcc'L hEmL ⊢; omega)
    have hNextStT := pair_t _ tmPrefixSumAcc' p hQT hAccT (l := 12 * W)
      (by dsimp only [q, acc, c, W] at hInL hAcc'L ⊢; omega)
    have hAll := pair_t _ _ p hEmT hNextStT (l := 16 * W)
      (by dsimp only [q, acc, c, polyEnc] at hInL hEmL hNextStL ⊢; dsimp only [nat2Enc] at hNextStL; omega)
    nlinarith only [hAll, hAcc'L, hW1, hWleW2]
  · have hQS := comp_s_flat _ (TM2Spec.fst natEnc natEnc) p hFstS hQ0S (l := 12 * W) (s := 80 * W)
      (by dsimp only [q, acc, W, nat2Enc] at hInL hN2L ⊢; omega) (by omega) (by omega)
    have hEmS := comp_s_flat tmPrefixSumAcc' (tmSingleton natEnc) p hAccS hSingC.2 (l := 12 * W) (s := 90000 * W)
      (by dsimp only [q, acc, c, polyEnc] at hInL hAcc'L hEmL ⊢; omega) (by omega) (by omega)
    have hNextStS := pair_s_flat _ tmPrefixSumAcc' p hQS hAccS (l := 12 * W) (s := 100000 * W)
      (by dsimp only [q, acc, c, W] at hInL hAcc'L ⊢; omega) (by omega) (by omega)
    exact pair_s_flat _ _ p hEmS hNextStS (l := 16 * W) (s := 120000 * W)
      (by dsimp only [q, acc, c, polyEnc] at hInL hEmL hNextStL ⊢; dsimp only [nat2Enc] at hNextStL; omega) (by omega) (by omega)

attribute [irreducible] tmPrefixSumStep

private lemma listScanRev_prefixSumStep (q : ℕ) :
    ∀ (acc : ℕ) (ys : List ℕ),
      (listScanRev prefixSumStepFn (q, acc) ys).1.1 = q ∧
      (listScanRev prefixSumStepFn (q, acc) ys).1.2 = (if ys = [] then acc else (acc + ys.sum) % q) ∧
      (listScanRev prefixSumStepFn (q, acc) ys).2 = (polyPrefixSumsModQAux q acc ys).reverse
  | acc, [] => by simp [listScanRev, polyPrefixSumsModQAux]
  | acc, y :: ys => by
    rw [listScanRev]
    have hst : prefixSumStepFn ((q, acc), y) = ([(acc + y) % q], (q, (acc + y) % q)) := rfl
    rw [hst]
    have ih := listScanRev_prefixSumStep q ((acc + y) % q) ys
    refine ⟨ih.1, ?_, ?_⟩
    · rw [ih.2.1]; cases ys with
      | nil => simp
      | cons z zs => simp only [List.cons_ne_nil, ↓reduceIte, List.sum_cons, Nat.mod_add_mod, add_assoc]
    · rw [ih.2.2]; simp [polyPrefixSumsModQAux]

/-- Running prefix sums `(q, f) ↦ polyPrefixSumsModQ q f` on `FinTM2`. -/
noncomputable def tmPolyPrefixSumsModQ :
    TM2Spec (pairBitEnc natEnc polyEnc) polyEnc (fun p => polyPrefixSumsModQ p.1 p.2) :=
  let mInitSt := TM2Spec.pair (TM2Spec.fst natEnc polyEnc) (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0)
  let mPrep := TM2Spec.pair mInitSt (TM2Spec.snd natEnc polyEnc)
  let mScan := TM2Spec.comp mPrep (tmListScanStream tmPrefixSumStep)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd nat2Enc polyEnc)) (tmListReverse natEnc)
  mRaw.weaken (fun p => by
    change (listScanRev prefixSumStepFn (p.1, 0) p.2).2.reverse = polyPrefixSumsModQ p.1 p.2
    rw [(listScanRev_prefixSumStep p.1 0 p.2).2.2, List.reverse_reverse]; rfl)
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmPolyPrefixSumsModQ_cost (p : ℕ × List ℕ) (hq : 1 ≤ p.1) {B : ℕ}
    (hfB : ∀ c ∈ p.2, (natEnc c).length ≤ B) :
    let W := 2 * (natEnc p.1).length + B + 2
    let S := (polyEnc p.2).length + (natEnc p.1).length + 1
    tmPolyPrefixSumsModQ.timeOf p ≤ 10 ^ 12 * ((p.2.length + 1) * W ^ 2 + S) ∧
    tmPolyPrefixSumsModQ.spaceOf p ≤ 4 * 10 ^ 5 * ((p.2.length + 1) * W + S) := by
  set q := p.1; set f := p.2; set m := f.length
  set W := 2 * (natEnc q).length + B + 2
  set S := (polyEnc f).length + (natEnc q).length + 1
  have hW1 : 2 ≤ W := by dsimp only [W]; omega
  have hWleW2 : W ≤ W ^ 2 := by nlinarith only [hW1]
  have hW_mW : W ≤ (m + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  have hmW_W2 : (m + 1) * W ≤ (m + 1) * W ^ 2 := Nat.mul_le_mul_left _ hWleW2
  have hScanEq := listScanRev_prefixSumStep q 0 f
  have hModLen : ∀ x : ℕ, (natEnc (x % q)).length ≤ (natEnc q).length :=
    fun x => natEnc_length_mono (le_of_lt (Nat.mod_lt x (by omega)))
  have hOutL : (listBitEnc natEnc (polyPrefixSumsModQ q f)).length ≤ 4 * ((m + 1) * W) := by
    have h1 := listBitEnc_length_le_mul natEnc (xs := polyPrefixSumsModQ q f) (W := (natEnc q).length) (fun c hc =>
      natEnc_length_mono (le_of_lt (polyPrefixSumsModQ_mem_lt hq hc)))
    rw [polyPrefixSumsModQ_length] at h1
    have h2 : m * (2 * (natEnc q).length + 2) ≤ (m + 1) * (4 * W) :=
      Nat.mul_le_mul (by omega) (by dsimp only [W]; omega)
    have h3 : (m + 1) * (4 * W) = 4 * ((m + 1) * W) := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hRevL : (listBitEnc natEnc (listScanRev prefixSumStepFn (q, 0) f).2).length ≤ 4 * ((m + 1) * W) := by
    rw [hScanEq.2.2, listBitEnc_reverse_length]; exact hOutL
  have hFinStL : (nat2Enc (listScanRev prefixSumStepFn (q, 0) f).1).length ≤ 3 * W := by
    rw [nat2Enc_length, hScanEq.1, hScanEq.2.1]
    split_ifs
    · rw [natEnc_length_zero]; dsimp only [W]; omega
    · have := hModLen (0 + f.sum); dsimp only [W]; omega
  have hStepT : ∀ (acc : ℕ) (ys : List ℕ), (natEnc acc).length ≤ (natEnc q).length →
      (∀ c ∈ ys, (natEnc c).length ≤ B) →
      listScanTime nat2Enc natEnc natEnc prefixSumStepFn tmPrefixSumStep.timeOf (q, acc) ys ≤
        ys.length * (9 * 10 ^ 10 * W ^ 2) := by
    intro acc ys hacc hys; induction ys generalizing acc with
    | nil => simp [listScanTime]
    | cons y ys ih =>
      rw [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy := hys y (List.mem_cons_self ..)
      have hst := tmPrefixSumStep_cost ((q, acc), y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc acc).length + (natEnc y).length + 2 ≤ W := by dsimp only [W]; omega
      have hsq : ((natEnc q).length + (natEnc acc).length + (natEnc y).length + 2) ^ 2 ≤ W ^ 2 :=
        Nat.pow_le_pow_left hWy 2
      have hstT : tmPrefixSumStep.timeOf ((q, acc), y) ≤ 4 * 10 ^ 10 * W ^ 2 := by nlinarith only [hst.1, hsq]
      have hStL : (nat2Enc (q, acc)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hAcc'L : (natEnc ((acc + y) % q)).length ≤ (natEnc q).length := hModLen (acc + y)
      have hNextStL : (nat2Enc (q, (acc + y) % q)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(acc + y) % q]).length ≤ 3 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; dsimp only [W] at hAcc'L ⊢; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hrest := ih ((acc + y) % q) hAcc'L (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [prefixSumStepFn] at hrest ⊢
      have hstep : 2 * tmPrefixSumStep.timeOf ((q, acc), y) + 18 * (nat2Enc (q, acc)).length + 12 * (natEnc y).length +
          16 * (listBitEnc natEnc [(acc + y) % q]).length + 12 * (nat2Enc (q, (acc + y) % q)).length + 50 ≤
            9 * 10 ^ 10 * W ^ 2 := by
        nlinarith only [hstT, hStL, hNextStL, hEmL, hyW, hW1, hWleW2]
      linarith
  have hStepS : ∀ (acc : ℕ) (ys : List ℕ), (natEnc acc).length ≤ (natEnc q).length →
      (∀ c ∈ ys, (natEnc c).length ≤ B) →
      listScanSpace nat2Enc natEnc natEnc prefixSumStepFn tmPrefixSumStep.spaceOf (q, acc) ys ≤
        130000 * W := by
    intro acc ys hacc hys; induction ys generalizing acc with
    | nil => simp [listScanSpace]; rw [nat2Enc_length]; dsimp only [W]; omega
    | cons y ys ih =>
      rw [listScanSpace]
      have hy := hys y (List.mem_cons_self ..)
      have hst := tmPrefixSumStep_cost ((q, acc), y); dsimp only at hst
      have hWy : (natEnc q).length + (natEnc acc).length + (natEnc y).length + 2 ≤ W := by dsimp only [W]; omega
      have hstS : tmPrefixSumStep.spaceOf ((q, acc), y) ≤ 120000 * W := by omega
      have hStL : (nat2Enc (q, acc)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hAcc'L : (natEnc ((acc + y) % q)).length ≤ (natEnc q).length := hModLen (acc + y)
      have hNextStL : (nat2Enc (q, (acc + y) % q)).length ≤ 3 * W := by rw [nat2Enc_length]; dsimp only [W]; omega
      have hEmL : (listBitEnc natEnc [(acc + y) % q]).length ≤ 3 * W := by
        rw [listBitEnc_cons_length]; simp only [listBitEnc, List.length_nil]; dsimp only [W] at hAcc'L ⊢; omega
      have hyW : (natEnc y).length ≤ W := by dsimp only [W]; omega
      have hrest := ih ((acc + y) % q) hAcc'L (fun c hc => hys c (List.mem_cons_of_mem y hc))
      dsimp only [prefixSumStepFn]
      exact max_le (max_le (by omega) (by omega)) hrest
  have hInL : (pairBitEnc natEnc polyEnc p).length ≤ 3 * S := by
    rw [pairBitEnc_length]; dsimp only [q, f, S]; omega
  have hInitStL : (nat2Enc (q, 0)).length ≤ 3 * S := by
    rw [nat2Enc_length]; dsimp only [Prod.fst, Prod.snd]; rw [natEnc_length_zero]; dsimp only [S]; omega
  have hPrepOutL : (pairBitEnc nat2Enc polyEnc ((q, 0), f)).length ≤ 8 * S := by
    rw [pairBitEnc_length]; dsimp only [S] at hInitStL ⊢; omega
  have hScanOutL : (pairBitEnc nat2Enc polyEnc (listScanRev prefixSumStepFn (q, 0) f)).length ≤ 11 * ((m + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only [polyEnc] at hRevL ⊢; omega
  have hFstT : (TM2Spec.fst natEnc polyEnc).timeOf p ≤ 14 * S := by simp only [tm2Spec_fst_timeOf]; dsimp only [q, f, S]; omega
  have hFstS : (TM2Spec.fst natEnc polyEnc).spaceOf p ≤ 12 * S := by simp only [tm2Spec_fst_spaceOf]; dsimp only [q, f, S]; omega
  have hSndT : (TM2Spec.snd natEnc polyEnc).timeOf p ≤ 14 * S := by simp only [tm2Spec_snd_timeOf]; dsimp only [q, f, S]; omega
  have hSndS : (TM2Spec.snd natEnc polyEnc).spaceOf p ≤ 12 * S := by simp only [tm2Spec_snd_spaceOf]; dsimp only [q, f, S]; omega
  have hC0T : (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0).timeOf p ≤ 12 * S := by
    simp only [tm2Spec_const_timeOf]; omega
  have hC0S : (TM2Spec.const (pairBitEnc natEnc polyEnc) natEnc 0).spaceOf p ≤ 12 * S := by
    simp only [tm2Spec_const_spaceOf, natEnc_length_zero]; omega
  have hScanT : (tmListScanStream tmPrefixSumStep).timeOf ((q, 0), f) ≤ 10 ^ 11 * ((m + 1) * W ^ 2 + S) := by
    have hs := tmListScanStream_timeOf_le tmPrefixSumStep ((q, 0), f)
    have ht := hStepT 0 f (by rw [natEnc_length_zero]; omega) hfB
    dsimp only [Prod.fst, Prod.snd] at hs
    have h1 : m * (9 * 10 ^ 10 * W ^ 2) ≤ 9 * 10 ^ 10 * ((m + 1) * W ^ 2) := by
      have : m * W ^ 2 ≤ (m + 1) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hfS : (listBitEnc natEnc f).length ≤ S := by dsimp only [polyEnc, S]; omega
    linarith
  have hScanS : (tmListScanStream tmPrefixSumStep).spaceOf ((q, 0), f) ≤ 140000 * ((m + 1) * W) + 20 * S := by
    have hs := tmListScanStream_spaceOf_le tmPrefixSumStep ((q, 0), f)
    have hsp := hStepS 0 f (by rw [natEnc_length_zero]; omega) hfB
    dsimp only [Prod.fst, Prod.snd] at hs
    have hfS : (listBitEnc natEnc f).length ≤ S := by dsimp only [polyEnc, S]; omega
    omega
  dsimp only [tmPolyPrefixSumsModQ, TM2Spec.weaken]
  constructor
  · have hInitT := pair_t (TM2Spec.fst natEnc polyEnc) (TM2Spec.const _ natEnc 0) p hFstT hC0T (l := 5 * S)
      (by rw [natEnc_length_zero]; dsimp only [q, S] at hInL ⊢; omega)
    have hPrepT := pair_t _ (TM2Spec.snd natEnc polyEnc) p hInitT hSndT (l := 9 * S)
      (by dsimp only [q, f, S, nat2Enc] at hInL hInitStL ⊢; omega)
    have hC1 := comp_t _ (tmListScanStream tmPrefixSumStep) p hPrepT hScanT (l := 12 * S + 15 * ((m + 1) * W))
      (by dsimp only [q, f, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega)
    have hEndSndT : (TM2Spec.snd nat2Enc polyEnc).timeOf (listScanRev prefixSumStepFn (q, 0) f) ≤ 30 * ((m + 1) * W) := by
      rw [tm2Spec_snd_timeOf]; dsimp only [polyEnc]; linarith only [hFinStL, hRevL, hW_mW, hW1]
    have hC2 := comp_t _ (TM2Spec.snd nat2Enc polyEnc) p hC1 hEndSndT (l := 5 * S + 18 * ((m + 1) * W))
      (by dsimp only [q, f, polyEnc] at hInL hScanOutL hRevL ⊢; omega)
    have hRevT : (tmListReverse natEnc).timeOf (listScanRev prefixSumStepFn (q, 0) f).2 ≤ 40 * ((m + 1) * W) :=
      le_trans (tmListReverse_timeOf_le natEnc _) (by omega)
    have hAll := comp_t _ (tmListReverse natEnc) p hC2 hRevT (l := 5 * S + 12 * ((m + 1) * W))
      (by rw [hScanEq.2.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [q, f, polyEnc, polyPrefixSumsModQ] at hInL hRevL hOutL ⊢; omega)
    exact le_trans hAll (by omega)
  · have hInitS := pair_s_flat (TM2Spec.fst natEnc polyEnc) (TM2Spec.const _ natEnc 0) p hFstS hC0S
      (l := 5 * S) (s := 60 * S) (by rw [natEnc_length_zero]; dsimp only [q, S] at hInL ⊢; omega) (by omega) (by omega)
    have hPrepS := pair_s_flat _ (TM2Spec.snd natEnc polyEnc) p hInitS hSndS
      (l := 9 * S) (s := 150 * S) (by dsimp only [q, f, S, nat2Enc] at hInL hInitStL ⊢; omega) (by omega) (by omega)
    have hC1 := comp_s_flat _ (tmListScanStream tmPrefixSumStep) p hPrepS hScanS
      (l := 12 * S + 15 * ((m + 1) * W)) (s := 200000 * ((m + 1) * W) + 2000 * S)
      (by dsimp only [q, f, polyEnc] at hInL hPrepOutL hScanOutL ⊢; omega) (by omega) (by omega)
    have hEndSndS : (TM2Spec.snd nat2Enc polyEnc).spaceOf (listScanRev prefixSumStepFn (q, 0) f) ≤ 30 * ((m + 1) * W) := by
      rw [tm2Spec_snd_spaceOf]; dsimp only [polyEnc]; linarith only [hFinStL, hRevL, hW_mW, hW1]
    have hC2 := comp_s_flat _ (TM2Spec.snd nat2Enc polyEnc) p hC1 hEndSndS
      (l := 5 * S + 18 * ((m + 1) * W)) (s := 280000 * ((m + 1) * W) + 4000 * S)
      (by dsimp only [q, f, polyEnc] at hInL hScanOutL hRevL ⊢; omega) (by omega) (by omega)
    have hRevS : (tmListReverse natEnc).spaceOf (listScanRev prefixSumStepFn (q, 0) f).2 ≤ 20 * ((m + 1) * W) :=
      le_trans (tmListReverse_spaceOf_le natEnc _) (by omega)
    exact comp_s_flat _ (tmListReverse natEnc) p hC2 hRevS
      (l := 5 * S + 12 * ((m + 1) * W)) (s := 4 * 10 ^ 5 * ((m + 1) * W + S))
      (by rw [hScanEq.2.2, listBitEnc_reverse_length, List.reverse_reverse]; dsimp only [q, f, polyEnc, polyPrefixSumsModQ] at hInL hRevL hOutL ⊢; omega)
      (by omega) (by omega)

attribute [irreducible] tmPolyPrefixSumsModQ

end PolyLinModQSection

end PrimeFinTM2.TM2.PrimeCounting
