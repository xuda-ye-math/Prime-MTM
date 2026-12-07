import PrimeFinTM2.FiniteFields.BinaryExtensionFieldOperations

/-!
# Univariate Polynomial Arithmetic over `𝔽₂[x]/(P)` on `Turing.FinTM2`

Reusable polynomial-arithmetic engine and composable `HasTS` / `tmLoopTS` complexity calculus
supporting table-free characteristic-two syndrome decoding (`TableFreeSyndromeDecoder.lean`):

1. **Field & Polynomial Bridge (`mkF`, `polyOfList`, `PolyBounded`, `PolyTrimmed`)**:
   MSB-first `List ℕ` representation of polynomials over `AdjoinRoot (natToPolyF2 P)`.
2. **Composable `HasTS` / `tmLoopTS` Calculus & Polymorphic List Primitives (`TM2Engine`)**:
   Linear-time uncons/head/tail, reversal, length, and bounded-measure loop compilation on `FinTM2`.
3. **Univariate Polynomial Arithmetic over `F = 𝔽₂[x]/(P)` (`PolyArith`)**:
   `tmFPolyTrim`, `tmFPolyAdd`, `tmFPolyShiftX`, `tmFPolyScale`, `tmFPolyMul`, `tmFPolyMonic`,
   `tmFPolyDivMod`, `tmFPolyGcd`, and `tmFPolySqMod` with exact algebraic specifications and
   polynomial time / linear-degree space bounds.
-/

open Finset BigOperators Polynomial Turing Computability
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.Repair

section PolyBridge

/-! ### Bridge `mkF` and MSB-First `polyOfList` -/

/-- Canonical map `ℕ → AdjoinRoot (natToPolyF2 P)` interpreting bits of `n` as polynomial coeffs. -/
noncomputable def mkF (P : ℕ) (n : ℕ) : AdjoinRoot (natToPolyF2 P) :=
  AdjoinRoot.mk (natToPolyF2 P) (natToPolyF2 n)

@[simp] lemma mkF_zero (P : ℕ) : mkF P 0 = 0 := by simp [mkF]
@[simp] lemma mkF_one (P : ℕ) : mkF P 1 = 1 := by simp [mkF]

lemma mkF_xor (P a b : ℕ) : mkF P (a ^^^ b) = mkF P a + mkF P b := by
  simp [mkF, natToPolyF2_xor]

lemma mkF_f2Rem (P a : ℕ) : mkF P (f2Rem a P) = mkF P a := by
  by_cases hP : P = 0
  · subst hP; simp [mkF, f2Rem]
  · unfold mkF
    rw [natToPolyF2_f2Rem]
    have hdiv := EuclideanDomain.div_add_mod (natToPolyF2 a) (natToPolyF2 P)
    have hsub : natToPolyF2 a - natToPolyF2 a % natToPolyF2 P =
        natToPolyF2 P * (natToPolyF2 a / natToPolyF2 P) := (eq_sub_of_add_eq hdiv).symm
    have h0 : AdjoinRoot.mk (natToPolyF2 P) (natToPolyF2 a - natToPolyF2 a % natToPolyF2 P) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr ⟨_, hsub⟩
    rw [map_sub] at h0
    exact (sub_eq_zero.mp h0).symm

lemma mkF_f2MulMod (P a b : ℕ) :
    mkF P (f2MulMod a b P) = mkF P a * mkF P b := by
  unfold mkF
  rw [natToPolyF2_f2MulMod]
  have hdiv := EuclideanDomain.div_add_mod (natToPolyF2 a * natToPolyF2 b) (natToPolyF2 P)
  have hsub : natToPolyF2 a * natToPolyF2 b - (natToPolyF2 a * natToPolyF2 b) % natToPolyF2 P =
      natToPolyF2 P * ((natToPolyF2 a * natToPolyF2 b) / natToPolyF2 P) := (eq_sub_of_add_eq hdiv).symm
  have h0 : AdjoinRoot.mk (natToPolyF2 P)
      (natToPolyF2 a * natToPolyF2 b - (natToPolyF2 a * natToPolyF2 b) % natToPolyF2 P) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr ⟨_, hsub⟩
  rw [map_sub, map_mul] at h0
  exact (sub_eq_zero.mp h0).symm

lemma mkF_two_pow (P k : ℕ) :
    mkF P (2 ^ k) = (AdjoinRoot.root (natToPolyF2 P)) ^ k := by
  unfold mkF
  rw [natToPolyF2_two_pow, map_pow, AdjoinRoot.mk_X]

lemma mkF_ne_zero_of_lt {P R₂ a : ℕ}
    (hdeg : (natToPolyF2 P).natDegree = R₂)
    (ha0 : 0 < a) (ha : a < 2 ^ R₂) : mkF P a ≠ 0 := by
  intro h0
  have hdvd : natToPolyF2 P ∣ natToPolyF2 a := AdjoinRoot.mk_eq_zero.mp h0
  have ha_ne : natToPolyF2 a ≠ 0 := fun h => by have := natToPolyF2_eq_zero_iff.mp h; omega
  have hle := Polynomial.natDegree_le_of_dvd hdvd ha_ne
  have hlt : (natToPolyF2 a).natDegree < R₂ := by
    rw [natToPolyF2_natDegree (by omega)]
    exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha
  omega

lemma mkF_inj_of_lt {P R₂ a b : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (ha : a < 2 ^ R₂) (hb : b < 2 ^ R₂) (heq : mkF P a = mkF P b) : a = b := by
  have hsub0 : mkF P (a ^^^ b) = 0 := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
    rw [mkF_xor, heq, CharTwo.add_self_eq_zero]
  have hxor_lt : a ^^^ b < 2 ^ R₂ := Nat.xor_lt_two_pow ha hb
  have hxor0 : a ^^^ b = 0 := by
    by_contra hne
    exact mkF_ne_zero_of_lt hdeg (Nat.pos_of_ne_zero hne) hxor_lt hsub0
  refine Nat.eq_of_testBit_eq fun i => ?_
  have htb := congrArg (fun n => n.testBit i) hxor0
  rw [Nat.testBit_xor, Nat.zero_testBit] at htb
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp [h1, h2] at htb ⊢

lemma mkF_f2Inv {P R₂ a : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂)
    (hR₂ : 1 ≤ R₂) (ha0 : 0 < a) (ha : a < 2 ^ R₂) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    mkF P (f2Inv a R₂ P) = (mkF P a)⁻¹ := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hmul : mkF P a * mkF P (f2Inv a R₂ P) = 1 := by
    rw [← mkF_f2MulMod, f2MulMod_f2Inv_eq_one hIrr hdeg hR₂ ha0 ha, mkF_one]
  exact eq_inv_of_mul_eq_one_right hmul

lemma f2Inv_length_lt {a R P : ℕ} (hP : P ≠ 0) :
    (natEnc (f2Inv a R P)).length < (natEnc P).length := by
  by_cases hR : 1 ≤ R
  · rw [natEnc_length_lt_iff_degree_lt hP, natToPolyF2_f2Inv hP hR]
    exact Polynomial.degree_mod_lt _ (fun h => hP (natToPolyF2_eq_zero_iff.mp h))
  · have hR0 : R = 0 := by omega
    subst hR0
    simp only [f2Inv, hP, ↓reduceIte, Nat.zero_sub, f2InvLoop]
    exact f2Rem_length_lt hP

lemma f2Inv_length_le (a R P : ℕ) : (natEnc (f2Inv a R P)).length ≤ (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; simp [f2Inv]
  · exact le_of_lt (f2Inv_length_lt hP)

/-- MSB-first interpretation of `f : List ℕ` as a polynomial over `AdjoinRoot (natToPolyF2 P)`. -/
noncomputable def polyOfList (P : ℕ) : List ℕ → Polynomial (AdjoinRoot (natToPolyF2 P))
  | [] => 0
  | c :: cs => Polynomial.C (mkF P c) * Polynomial.X ^ cs.length + polyOfList P cs

@[simp] lemma polyOfList_nil (P : ℕ) : polyOfList P [] = 0 := rfl

lemma polyOfList_cons (P c : ℕ) (cs : List ℕ) :
    polyOfList P (c :: cs) = Polynomial.C (mkF P c) * Polynomial.X ^ cs.length + polyOfList P cs := rfl

lemma polyOfList_zero_cons (P : ℕ) (cs : List ℕ) : polyOfList P (0 :: cs) = polyOfList P cs := by
  simp [polyOfList]

lemma polyOfList_append (P : ℕ) (a b : List ℕ) :
    polyOfList P (a ++ b) = polyOfList P a * Polynomial.X ^ b.length + polyOfList P b := by
  induction a with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    simp only [List.cons_append, polyOfList_cons, List.length_append, ih]
    rw [pow_add]; ring

lemma polyOfList_coeff_eq_zero_of_ge (P : ℕ) :
    ∀ (f : List ℕ) (j : ℕ), f.length ≤ j → (polyOfList P f).coeff j = 0
  | [], _, _ => by simp [polyOfList]
  | c :: cs, j, hj => by
    simp only [List.length_cons] at hj
    rw [polyOfList_cons, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : j ≠ cs.length := by omega
    simp only [hne, ↓reduceIte, mul_zero, zero_add]
    exact polyOfList_coeff_eq_zero_of_ge P cs j (by omega)

lemma polyOfList_coeff_top (P c : ℕ) (cs : List ℕ) :
    (polyOfList P (c :: cs)).coeff cs.length = mkF P c := by
  rw [polyOfList_cons, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp only [↓reduceIte, mul_one]
  rw [polyOfList_coeff_eq_zero_of_ge P cs cs.length le_rfl, add_zero]

lemma polyOfList_natDegree_lt (P : ℕ) {f : List ℕ} (hf : f ≠ []) :
    (polyOfList P f).natDegree < f.length := by
  cases f with
  | nil => exact absurd rfl hf
  | cons c cs =>
    have hle : (polyOfList P (c :: cs)).natDegree ≤ cs.length :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
        polyOfList_coeff_eq_zero_of_ge P (c :: cs) j (by simp only [List.length_cons]; omega)
    simp only [List.length_cons]; omega

lemma polyOfList_natDegree_eq {P c : ℕ} {cs : List ℕ} (hc : mkF P c ≠ 0) :
    (polyOfList P (c :: cs)).natDegree = cs.length := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
      polyOfList_coeff_eq_zero_of_ge P (c :: cs) j (by simp; omega)
  · rwa [polyOfList_coeff_top]

lemma polyOfList_leadingCoeff {P c : ℕ} {cs : List ℕ} (hc : mkF P c ≠ 0) :
    (polyOfList P (c :: cs)).leadingCoeff = mkF P c := by
  rw [Polynomial.leadingCoeff, polyOfList_natDegree_eq hc, polyOfList_coeff_top]


/-- Coefficient bit-length bound for a polynomial list `f : List ℕ`. -/
def PolyBounded (B : ℕ) (f : List ℕ) : Prop :=
  ∀ c ∈ f, (natEnc c).length ≤ B

/-- Leading-zero-free invariant for MSB-first polynomial lists. -/
def PolyTrimmed : List ℕ → Prop
  | [] => True
  | c :: _ => c ≠ 0

lemma polyBounded_mono {B₁ B₂ : ℕ} {f : List ℕ} (h : B₁ ≤ B₂) (hf : PolyBounded B₁ f) :
    PolyBounded B₂ f := fun c hc => le_trans (hf c hc) h

lemma polyBounded_lt_two_pow {B : ℕ} {f : List ℕ} (hf : PolyBounded B f) :
    ∀ c ∈ f, c < 2 ^ B := fun c hc =>
  lt_of_lt_of_le (lt_two_pow_natEnc_length c) (Nat.pow_le_pow_right (by decide) (hf c hc))

lemma polyOfList_eq_zero_iff_of_trimmed {P R₂ : ℕ}
    (hdeg : (natToPolyF2 P).natDegree = R₂)
    {f : List ℕ} (htr : PolyTrimmed f) (hb : PolyBounded R₂ f) :
    polyOfList P f = 0 ↔ f = [] := by
  cases f with
  | nil => simp only [polyOfList_nil, iff_self]
  | cons c cs =>
    simp only [List.cons_ne_nil, iff_false]
    have hc0 : 0 < c := Nat.pos_of_ne_zero htr
    have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hb c (List.mem_cons_self ..)
    have hne : mkF P c ≠ 0 := mkF_ne_zero_of_lt hdeg hc0 hclt
    intro h0
    have := congrArg (fun p : Polynomial (AdjoinRoot (natToPolyF2 P)) => p.coeff cs.length) h0
    rw [polyOfList_coeff_top, Polynomial.coeff_zero] at this
    exact hne this


end PolyBridge

/-! ## Section 2: `HasTS` / `tmLoopTS` Complexity Calculus & List Primitives on `FinTM2` -/

section TM2Engine

open PrimeFinTM2.TM2.StackProg

/-- Encoding of `List ℕ` using `listBitEnc natEnc`. -/
abbrev polyEnc : List ℕ → List Bool := listBitEnc natEnc

/-- Encoding of `List (List ℕ)` using `listBitEnc polyEnc`. -/
abbrev polyListEnc : List (List ℕ) → List Bool := listBitEnc polyEnc

/-- Maximum bit-length of any natural number entry in a list. -/
def maxBits : List ℕ → ℕ
  | [] => 0
  | c :: cs => max (natEnc c).length (maxBits cs)

lemma maxBits_le_iff {B : ℕ} {f : List ℕ} : maxBits f ≤ B ↔ PolyBounded B f := by
  induction f with
  | nil => simp [maxBits, PolyBounded]
  | cons c cs ih =>
    simp only [maxBits, max_le_iff, ih, PolyBounded, List.mem_cons, forall_eq_or_imp]

lemma mem_length_le_maxBits {c : ℕ} {f : List ℕ} (hc : c ∈ f) : (natEnc c).length ≤ maxBits f :=
  maxBits_le_iff.mp le_rfl c hc

lemma maxBits_append (a b : List ℕ) : maxBits (a ++ b) = max (maxBits a) (maxBits b) := by
  induction a with
  | nil => simp [maxBits]
  | cons c cs ih => simp [maxBits, ih, Nat.max_assoc]

lemma maxBits_reverse (f : List ℕ) : maxBits f.reverse = maxBits f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.reverse_cons, maxBits_append, ih, maxBits]
    omega

lemma maxBits_le_polyEnc_length (f : List ℕ) : maxBits f ≤ (polyEnc f).length := by
  induction f with
  | nil => simp [maxBits]
  | cons c cs ih =>
    simp only [maxBits, polyEnc, listBitEnc_length, List.map_cons, List.sum_cons] at ih ⊢
    omega

lemma polyEnc_length_ge_two_mul (f : List ℕ) : 2 * f.length ≤ (polyEnc f).length := by
  induction f with
  | nil => simp [polyEnc, listBitEnc]
  | cons c cs ih =>
    simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

lemma listBitEnc_length_ge_two_mul {α : Type} (ea : α → List Bool) (xs : List α) :
    2 * xs.length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x xs ih =>
    simp only [listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

lemma polyEnc_length_le_mul_maxBits (f : List ℕ) :
    (polyEnc f).length ≤ f.length * (2 * maxBits f + 2) := by
  induction f with
  | nil => simp [polyEnc, listBitEnc]
  | cons c cs ih =>
    simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons,
      maxBits] at ih ⊢
    have h1 : 2 * (natEnc c).length + 2 ≤ 2 * max (natEnc c).length (maxBits cs) + 2 := by omega
    have h2 : cs.length * (2 * maxBits cs + 2) ≤
        cs.length * (2 * max (natEnc c).length (maxBits cs) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (cs.length + 1) * (2 * max (natEnc c).length (maxBits cs) + 2) =
        cs.length * (2 * max (natEnc c).length (maxBits cs) + 2) +
          (2 * max (natEnc c).length (maxBits cs) + 2) := by ring
    omega

lemma polyEnc_length_le_of_bounded {B : ℕ} {f : List ℕ} (hB : PolyBounded B f) :
    (polyEnc f).length ≤ f.length * (2 * B + 2) := by
  have hm : maxBits f ≤ B := maxBits_le_iff.mpr hB
  exact le_trans (polyEnc_length_le_mul_maxBits f) (Nat.mul_le_mul_left _ (by omega))

lemma listBitEnc_append_length {α : Type} (ea : α → List Bool) (xs ys : List α) :
    (listBitEnc ea (xs ++ ys)).length = (listBitEnc ea xs).length + (listBitEnc ea ys).length := by
  simp only [listBitEnc_length, List.map_append, List.sum_append]

lemma listBitEnc_reverse_length {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs.reverse).length = (listBitEnc ea xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, listBitEnc_append_length, ih]
    simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

lemma nat2Enc_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma nat3Enc_len (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

lemma nat4Enc_len (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-- Admissible `(T, L)` complexity profile for encoding `ea`: `(ea x).length + 1 ≤ L x ≤ T x`. -/
def ValidTL {α : Type} (ea : α → List Bool) (T L : α → ℕ) : Prop :=
  ∀ x, (ea x).length + 1 ≤ L x ∧ L x ≤ T x

/-- Uniform time `O(T)`, space `O(L)`, and output-length `O(L)` predicate for `TM2Spec`. -/
def HasTS {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (T L : α → ℕ) (M : TM2Spec ea eb f) : Prop :=
  ∃ C : ℕ, ∀ x, M.timeOf x ≤ C * T x ∧ M.spaceOf x ≤ C * L x ∧ (eb (f x)).length ≤ C * L x

abbrev IsLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  HasTS (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) M

private lemma validTL_lin {α : Type} (ea : α → List Bool) :
    ValidTL ea (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) :=
  fun _ => ⟨le_rfl, le_rfl⟩

private lemma validTL_add_enc {α : Type} (ea : α → List Bool) (F : α → ℕ) :
    ValidTL ea (fun x => F x + (ea x).length + 1) (fun x => (ea x).length + 1) :=
  fun x => ⟨le_rfl, by dsimp only; omega⟩

lemma hasTS_mono {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L T' L' : α → ℕ} {M : TM2Spec ea eb f} (K : ℕ)
    (hT : ∀ x, T x ≤ K * T' x) (hL : ∀ x, L x ≤ K * L' x) (hM : HasTS T L M) :
    HasTS T' L' M := by
  rcases hM with ⟨C, hC⟩
  refine ⟨C * K, fun x => ?_⟩
  rcases hC x with ⟨ht, hs, ho⟩
  exact ⟨le_trans ht (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hT x)),
    le_trans hs (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hL x)),
    le_trans ho (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hL x))⟩

lemma hasTS_of_isLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L : α → ℕ} {M : TM2Spec ea eb f} (hV : ValidTL ea T L) (hM : IsLin M) :
    HasTS T L M :=
  hasTS_mono 1 (fun x => by have := hV x; omega) (fun x => by have := hV x; omega) hM

lemma hasTS_weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} {T L : α → ℕ} {M : TM2Spec ea eb f} (hfg : ∀ x, f x = g x) (hM : HasTS T L M) :
    HasTS T L (M.weaken hfg M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)) := by
  rcases hM with ⟨C, hC⟩
  exact ⟨C, fun x => ⟨(hC x).1, (hC x).2.1, by rw [← hfg x]; exact (hC x).2.2⟩⟩

lemma hasTS_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {T L : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (hV : ValidTL ea T L) (h₁ : HasTS T L M₁) (h₂ : HasTS T L M₂) :
    HasTS T L (TM2Spec.pair M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * C₂ + 28, fun x => ?_⟩
  rcases hV x with ⟨hEa, hLT⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have ho1T : (eb (f x)).length ≤ C₁ * T x := le_trans ho1 (Nat.mul_le_mul_left C₁ hLT)
  have ho2T : (ec (g x)).length ≤ C₂ * T x := le_trans ho2 (Nat.mul_le_mul_left C₂ hLT)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_pair_timeOf]
    have hexp : (6 * C₁ + 6 * C₂ + 28) * T x = 6 * (C₁ * T x) + 6 * (C₂ * T x) + 28 * T x := by ring
    rw [hexp]; clear * - ht1 ht2 ho1T ho2T hEa hLT; omega
  · have hsp := tm2Spec_pair_spaceOf_le M₁ M₂ x
    have hexp : (6 * C₁ + 6 * C₂ + 28) * L x = 6 * (C₁ * L x) + 6 * (C₂ * L x) + 28 * L x := by ring
    rw [hexp]; clear * - hsp hs1 hs2 ho1 ho2 hEa; omega
  · dsimp only; rw [pairBitEnc_length]; dsimp only
    have hexp : (6 * C₁ + 6 * C₂ + 28) * L x = 6 * (C₁ * L x) + 6 * (C₂ * L x) + 28 * L x := by ring
    rw [hexp]; clear * - ho1 ho2 hEa; omega

lemma hasTS_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β} {T L : α → ℕ}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hV : ValidTL ea T L) (hTest : HasTS T L M_test) (ht : HasTS T L M_t) (hf : HasTS T L M_f) :
    HasTS T L (TM2Spec.cond M_test M_t M_f) := by
  rcases hTest with ⟨C₀, hC₀⟩; rcases ht with ⟨C₁, hC₁⟩; rcases hf with ⟨C₂, hC₂⟩
  refine ⟨2 * C₀ + 6 * (C₁ + C₂) + 28, fun x => ?_⟩
  rcases hV x with ⟨hEa, hLT⟩
  rcases hC₀ x with ⟨ht0, hs0, _⟩; rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have hbrT : (if p x then M_t.timeOf x else M_f.timeOf x) ≤ (C₁ + C₂) * T x := by
    have hadd : (C₁ + C₂) * T x = C₁ * T x + C₂ * T x := by ring
    split_ifs <;> omega
  have hbrS : (if p x then M_t.spaceOf x else M_f.spaceOf x) ≤ (C₁ + C₂) * L x := by
    have hadd : (C₁ + C₂) * L x = C₁ * L x + C₂ * L x := by ring
    split_ifs <;> omega
  have hbrO : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * L x := by
    have hadd : (C₁ + C₂) * L x = C₁ * L x + C₂ * L x := by ring
    split_ifs <;> omega
  have hbrOT : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * T x :=
    le_trans hbrO (Nat.mul_le_mul_left _ hLT)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * T x =
        2 * (C₀ * T x) + 6 * ((C₁ + C₂) * T x) + 28 * T x := by ring
    rw [hexp]; clear * - ht0 hbrT hbrOT hEa hLT; omega
  · have hsp := tm2Spec_cond_spaceOf_le M_test M_t M_f x
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * L x =
        2 * (C₀ * L x) + 6 * ((C₁ + C₂) * L x) + 28 * L x := by ring
    rw [hexp]; clear * - hsp hs0 hbrS hbrO hEa; omega
  · dsimp only
    have hexp : (2 * C₀ + 6 * (C₁ + C₂) + 28) * L x =
        2 * (C₀ * L x) + 6 * ((C₁ + C₂) * L x) + 28 * L x := by ring
    rw [hexp]; clear * - hbrO; omega

lemma hasTS_comp_gen {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T L : α → ℕ} {T₂ L₂ : β → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTL ea T L) (K : ℕ)
    (hT : ∀ x, T₂ (f x) ≤ K * T x) (hL : ∀ x, L₂ (f x) ≤ K * L x)
    (h₁ : HasTS T L M₁) (h₂ : HasTS T₂ L₂ M₂) :
    HasTS T L (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * (C₂ * K) + 24, fun x => ?_⟩
  rcases hV x with ⟨hEa, hLT⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩; rcases hC₂ (f x) with ⟨ht2, hs2, ho2⟩
  have ht2' : M₂.timeOf (f x) ≤ (C₂ * K) * T x :=
    le_trans ht2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hT x))
  have hs2' : M₂.spaceOf (f x) ≤ (C₂ * K) * L x :=
    le_trans hs2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hL x))
  have ho2' : (ec (g (f x))).length ≤ (C₂ * K) * L x :=
    le_trans ho2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ (hL x))
  have ho1T : (eb (f x)).length ≤ C₁ * T x := le_trans ho1 (Nat.mul_le_mul_left C₁ hLT)
  have ho2T : (ec (g (f x))).length ≤ (C₂ * K) * T x := le_trans ho2' (Nat.mul_le_mul_left _ hLT)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_comp_timeOf]
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * T x =
        6 * (C₁ * T x) + 6 * ((C₂ * K) * T x) + 24 * T x := by ring
    rw [hexp]; clear * - ht1 ht2' ho1T ho2T hEa hLT; omega
  · have hsp := tm2Spec_comp_spaceOf_le M₁ M₂ x
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * L x =
        6 * (C₁ * L x) + 6 * ((C₂ * K) * L x) + 24 * L x := by ring
    rw [hexp]; clear * - hsp hs1 hs2' ho1 ho2' hEa; omega
  · dsimp only
    have hexp : (6 * C₁ + 6 * (C₂ * K) + 24) * L x =
        6 * (C₁ * L x) + 6 * ((C₂ * K) * L x) + 24 * L x := by ring
    rw [hexp]; clear * - ho2'; omega

lemma hasTS_comp_lin {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T L : α → ℕ}
    {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (hV : ValidTL ea T L) (h₁ : HasTS T L M₁) (h₂ : IsLin M₂) :
    HasTS T L (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  refine hasTS_comp_gen hV (C₁ + 1) ?_ ?_ ⟨C₁, hC₁⟩ h₂
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have h3 : (eb (f x)).length + 1 ≤ (C₁ + 1) * L x := by
      have hexp : (C₁ + 1) * L x = C₁ * L x + L x := by ring
      rw [hexp]; clear * - h1 h2; omega
    exact le_trans h3 (Nat.mul_le_mul_left _ h2.2)
  · intro x
    have h1 := (hC₁ x).2.2; have h2 := hV x
    have hexp : (C₁ + 1) * L x = C₁ * L x + L x := by ring
    rw [hexp]; clear * - h1 h2; omega

lemma isLin_id {α : Type} (ea : α → List Bool) : IsLin (TM2Spec.id ea) :=
  ⟨6, fun x => by dsimp only; exact ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega, by omega⟩⟩

lemma isLin_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    IsLin (TM2Spec.const ea eb c) :=
  ⟨(eb c).length + 6, fun x => by
    dsimp only
    exact ⟨by rw [tm2Spec_const_timeOf]; nlinarith,
      by rw [tm2Spec_const_spaceOf]; nlinarith, by nlinarith⟩⟩

lemma isLin_fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (TM2Spec.fst ea eb) :=
  ⟨10, fun p => by
    dsimp only; have h := pairBitEnc_length ea eb p
    exact ⟨by rw [tm2Spec_fst_timeOf]; omega, by rw [tm2Spec_fst_spaceOf]; omega, by omega⟩⟩

lemma isLin_snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (TM2Spec.snd ea eb) :=
  ⟨10, fun p => by
    dsimp only; have h := pairBitEnc_length ea eb p
    exact ⟨by rw [tm2Spec_snd_timeOf]; omega, by rw [tm2Spec_snd_spaceOf]; omega, by omega⟩⟩

lemma isLin_inl {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmInl ea eb) :=
  ⟨8, fun a => by
    dsimp only
    exact ⟨le_trans (tmInl_timeOf_le ea eb a) (by omega),
      le_trans (tmInl_spaceOf_le ea eb a) (by omega),
      by simp only [sumBitEnc, List.length_cons]; omega⟩⟩

lemma isLin_inr {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmInr ea eb) :=
  ⟨8, fun b => by
    dsimp only
    exact ⟨le_trans (tmInr_timeOf_le ea eb b) (by omega),
      le_trans (tmInr_spaceOf_le ea eb b) (by omega),
      by simp only [sumBitEnc, List.length_cons]; omega⟩⟩

lemma isLin_comp {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (h₁ : IsLin M₁) (h₂ : IsLin M₂) : IsLin (TM2Spec.comp M₁ M₂) :=
  hasTS_comp_lin (validTL_lin ea) h₁ h₂

lemma isLin_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (h₁ : IsLin M₁) (h₂ : IsLin M₂) : IsLin (TM2Spec.pair M₁ M₂) :=
  hasTS_pair (validTL_lin ea) h₁ h₂

lemma isLin_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hTest : IsLin M_test) (ht : IsLin M_t) (hf : IsLin M_f) :
    IsLin (TM2Spec.cond M_test M_t M_f) :=
  hasTS_cond (validTL_lin ea) hTest ht hf

private lemma isLin_tmBoolNot : IsLin tmBoolNot :=
  ⟨4, fun b => by
    dsimp only
    exact ⟨le_trans (tmBoolNot_timeOf_le b) (by simp [boolBitEnc]),
      le_trans (tmBoolNot_spaceOf_le b) (by simp [boolBitEnc]), by simp [boolBitEnc]⟩⟩

lemma isLin_tmNatAdd : IsLin tmNatAdd :=
  ⟨34, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p; have ho := natEnc_length_add_le p.1 p.2
    exact ⟨le_trans (tmNatAdd_timeOf_le p) (by omega),
      le_trans (tmNatAdd_spaceOf_le p) (by omega), by omega⟩⟩

private lemma isLin_tmNatSub : IsLin tmNatSub :=
  ⟨34, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p; have ho := natEnc_length_sub_le p.1 p.2
    exact ⟨le_trans (tmNatSub_timeOf_le p) (by omega),
      le_trans (tmNatSub_spaceOf_le p) (by omega), by omega⟩⟩

private lemma isLin_tmNatXor : IsLin tmNatXor :=
  ⟨34, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p; have ho := natEnc_length_xor_le p.1 p.2
    exact ⟨le_trans (tmNatXor_timeOf_le p) (by omega),
      le_trans (tmNatXor_spaceOf_le p) (by omega), by omega⟩⟩

lemma isLin_tmNatEq : IsLin tmNatEq :=
  ⟨20, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatEq_timeOf_le p) (by omega),
      le_trans (tmNatEq_spaceOf_le p) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

lemma isLin_tmNatLe : IsLin tmNatLe :=
  ⟨20, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatLe_timeOf_le p) (by omega),
      le_trans (tmNatLe_spaceOf_le p) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

lemma isLin_tmNatLt : IsLin tmNatLt :=
  ⟨20, fun p => by
    dsimp only; have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatLt_timeOf_le p) (by omega),
      le_trans (tmNatLt_spaceOf_le p) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

lemma isLin_tmNatShiftL1 : IsLin tmNatShiftL1 :=
  ⟨14, fun n => by
    dsimp only
    exact ⟨le_trans (tmNatShiftL1_timeOf_le n) (by omega),
      le_trans (tmNatShiftL1_spaceOf_le n) (by omega),
      le_trans (natEnc_length_two_mul_le n) (by omega)⟩⟩

lemma isLin_tmListNil {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmListNil ea eb) := isLin_const ea (listBitEnc eb) []

lemma isLin_tmListCons {α : Type} (ea : α → List Bool) : IsLin (tmListCons ea) :=
  ⟨14, fun p => by
    dsimp only; have hp := pairBitEnc_length ea (listBitEnc ea) p
    have ho : (listBitEnc ea (p.1 :: p.2)).length = (pairBitEnc ea (listBitEnc ea) p).length := rfl
    exact ⟨le_trans (tmListCons_timeOf_le ea p) (by omega),
      le_trans (tmListCons_spaceOf_le ea p) (by omega), by omega⟩⟩

lemma isLin_tmListIsNil {α : Type} (ea : α → List Bool) : IsLin (tmListIsNil ea) :=
  ⟨8, fun xs => by
    dsimp only
    exact ⟨le_trans (tmListIsNil_timeOf_le ea xs) (by omega),
      le_trans (tmListIsNil_spaceOf_le ea xs) (by omega),
      by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

lemma hasTS_tmF2Rem :
    HasTS (fun p => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1) tmF2Rem := by
  rcases tmF2Rem_timeOf_le with ⟨C₁, hC₁⟩; rcases tmF2Rem_spaceOf_le with ⟨C₂, hC₂⟩
  refine ⟨2 * (C₁ + C₂) + 2, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have ho := f2Rem_length_le p.1 p.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := hC₁ p; have h1m := Nat.mul_le_mul_left C₁ h1sq
    have hexp : (2 * (C₁ + C₂) + 2) * L ^ 2 = 2 * (C₁ * L ^ 2) + 2 * (C₂ * L ^ 2) + 2 * L ^ 2 := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - ht h1m; omega
  · have hs := hC₂ p; have h1m := Nat.mul_le_mul_left C₂ h1
    have hexp : (2 * (C₁ + C₂) + 2) * L = 2 * (C₁ * L) + 2 * (C₂ * L) + 2 * L := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - hs h1m; omega
  · have h2 : L ≤ (2 * (C₁ + C₂) + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    have hLdef : (natEnc p.1).length + (natEnc p.2).length + 1 = L := rfl
    clear * - ho h2 hLdef; omega

private lemma hasTS_tmF2MulMod :
    HasTS (fun p => ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) tmF2MulMod := by
  rcases tmF2MulMod_timeOf_le with ⟨C₁, hC₁⟩; rcases tmF2MulMod_spaceOf_le with ⟨C₂, hC₂⟩
  refine ⟨2 * (C₁ + C₂) + 2, fun p => ?_⟩
  dsimp only
  set L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have h1sq : 1 ≤ L ^ 2 := by nlinarith
  have ho := f2MulMod_length_le p.1 p.2.1 p.2.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := hC₁ p; have h1m := Nat.mul_le_mul_left C₁ h1sq
    have hexp : (2 * (C₁ + C₂) + 2) * L ^ 2 = 2 * (C₁ * L ^ 2) + 2 * (C₂ * L ^ 2) + 2 * L ^ 2 := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - ht h1m; omega
  · have hs := hC₂ p; have h1m := Nat.mul_le_mul_left C₂ h1
    have hexp : (2 * (C₁ + C₂) + 2) * L = 2 * (C₁ * L) + 2 * (C₂ * L) + 2 * L := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - hs h1m; omega
  · have h2 : L ≤ (2 * (C₁ + C₂) + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    have hLdef : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1 = L := rfl
    clear * - ho h2 hLdef; omega

private lemma hasTS_tmF2Inv :
    HasTS
      (fun p : ℕ × (ℕ × ℕ) =>
        (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
          (natEnc p.2.1).length + 1))
      (fun p : ℕ × (ℕ × ℕ) =>
        (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) tmF2Inv := by
  rcases tmF2Inv_timeOf_le with ⟨C₁, hC₁⟩; rcases tmF2Inv_spaceOf_le with ⟨C₂, hC₂⟩
  refine ⟨2 * (C₁ + C₂) + 2, fun p => ?_⟩
  dsimp only
  set T := (p.2.1 + 1) * (((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 +
    (natEnc p.2.1).length + 1)
  set L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hT1 : 1 ≤ T := by dsimp only [T]; nlinarith
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have ho := f2Inv_length_le p.1 p.2.1 p.2.2
  refine ⟨?_, ?_, ?_⟩
  · have ht := hC₁ p; have h1m := Nat.mul_le_mul_left C₁ hT1
    have hexp : (2 * (C₁ + C₂) + 2) * T = 2 * (C₁ * T) + 2 * (C₂ * T) + 2 * T := by ring
    rw [hexp]; dsimp only [T] at h1m ⊢; clear * - ht h1m; omega
  · have hs := hC₂ p; have h1m := Nat.mul_le_mul_left C₂ hL1
    have hexp : (2 * (C₁ + C₂) + 2) * L = 2 * (C₁ * L) + 2 * (C₂ * L) + 2 * L := by ring
    rw [hexp]; dsimp only [L] at h1m ⊢; clear * - hs h1m; omega
  · have h2 : L ≤ (2 * (C₁ + C₂) + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
    have hLdef : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1 = L := rfl
    clear * - ho h2 hLdef; omega

noncomputable def tmIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq
noncomputable def tmLeOne : TM2Spec natEnc boolBitEnc (fun n => decide (n ≤ 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatLe
noncomputable def tmLeTwo : TM2Spec natEnc boolBitEnc (fun n => decide (n ≤ 2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLe
private noncomputable def tmEqOne : TM2Spec natEnc boolBitEnc (fun n => decide (n = 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatEq
private noncomputable def tmEqTwo : TM2Spec natEnc boolBitEnc (fun n => decide (n = 2)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatEq
noncomputable def tmAdd1 : TM2Spec natEnc natEnc (fun n => n + 1) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
noncomputable def tmSub1 : TM2Spec natEnc natEnc (fun n => n - 1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub

lemma isLin_tmIsZero : IsLin tmIsZero :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
lemma isLin_tmLeOne : IsLin tmLeOne :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatLe
lemma isLin_tmLeTwo : IsLin tmLeTwo :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatLe
private lemma isLin_tmEqOne : IsLin tmEqOne :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
private lemma isLin_tmEqTwo : IsLin tmEqTwo :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
lemma isLin_tmAdd1 : IsLin tmAdd1 :=
  hasTS_weaken (fun _ => rfl) (isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatAdd)
lemma isLin_tmSub1 : IsLin tmSub1 :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatSub

/-- Generic loop wrapper for a step machine `M` with `HasTS Tstep Lstep M`. -/
noncomputable def tmLoopTS
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    {Tstep Lstep : α → ℕ} (M : TM2Spec ea (sumBitEnc ea eb) step)
    (hTS : HasTS Tstep Lstep M)
    (I : α → α → Prop) (Φ : α → ℕ) (K Tmax W : α → ℕ)
    (hinit : ∀ x₀, I x₀ x₀)
    (hK : ∀ x₀, Φ x₀ + 1 ≤ K x₀)
    (hstep : ∀ x₀ y, I x₀ y →
      Tstep y ≤ Tmax x₀ ∧ Lstep y ≤ W x₀ ∧ (ea y).length ≤ W x₀ ∧ W x₀ ≤ Tmax x₀ ∧
      match step y with
      | .inr b => b = final y
      | .inl y' => I x₀ y' ∧ final y' = final y ∧ Φ y' < Φ y) :
    TM2Spec ea eb final :=
  let C := Classical.choose hTS
  tmLoopBounded final M
    (fun x₀ => K x₀ * ((6 * C + 16) * (Tmax x₀ + 1)))
    (fun x₀ => (C + 1) * (W x₀ + 1))
    (fun x₀ => by
      have hC := Classical.choose_spec hTS
      refine loopTrace_of_measure_le (I x₀) Φ final (K x₀)
        ((6 * C + 16) * (Tmax x₀ + 1)) ((C + 1) * (W x₀ + 1))
        (fun y hy => by
          rcases hstep x₀ y hy with ⟨hTm, hLm, hWy, hWT, hcase⟩
          rcases hC y with ⟨ht, hs, ho⟩
          have ht' : M.timeOf y ≤ C * Tmax x₀ := le_trans ht (Nat.mul_le_mul_left C hTm)
          have hs' : M.spaceOf y ≤ C * W x₀ := le_trans hs (Nat.mul_le_mul_left C hLm)
          have hoW : (sumBitEnc ea eb (step y)).length ≤ C * W x₀ :=
            le_trans ho (Nat.mul_le_mul_left C hLm)
          have hoT : (sumBitEnc ea eb (step y)).length ≤ C * Tmax x₀ :=
            le_trans hoW (Nat.mul_le_mul_left C hWT)
          have hTexp : (6 * C + 16) * (Tmax x₀ + 1) = 6 * (C * Tmax x₀) + 6 * C + 16 * Tmax x₀ + 16 := by ring
          have hSexp : (C + 1) * (W x₀ + 1) = C * W x₀ + C + W x₀ + 1 := by ring
          cases hs_eq : step y with
          | inl x' =>
            rw [hs_eq] at hoW hoT hcase; simp only [sumBitEnc, List.length_cons] at hoW hoT
            refine ⟨?_, max_le ?_ (max_le ?_ ?_), hcase⟩
            · dsimp only [C] at ht' hoT hTexp ⊢; clear * - ht' hoT hWy hWT hTexp; omega
            · dsimp only [C] at hs' hSexp ⊢; clear * - hs' hSexp; omega
            · clear * - hWy hSexp; omega
            · dsimp only [C] at hoW hSexp ⊢; clear * - hoW hSexp; omega
          | inr b =>
            rw [hs_eq] at hoW hoT hcase; simp only [sumBitEnc, List.length_cons] at hoW hoT
            refine ⟨?_, max_le ?_ (max_le ?_ ?_), hcase⟩
            · dsimp only [C] at ht' hoT hTexp ⊢; clear * - ht' hoT hWy hWT hTexp; omega
            · dsimp only [C] at hs' hSexp ⊢; clear * - hs' hSexp; omega
            · clear * - hWy hSexp; omega
            · dsimp only [C] at hoW hSexp ⊢; clear * - hoW hSexp; omega)
        x₀ (hinit x₀) (hK x₀))

lemma tmLoopTS_hasTS
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    {Tstep Lstep : α → ℕ} (M : TM2Spec ea (sumBitEnc ea eb) step)
    (hTS : HasTS Tstep Lstep M)
    (I : α → α → Prop) (Φ : α → ℕ) (K Tmax W : α → ℕ) (hinit hK hstep)
    (hout : ∃ D : ℕ, ∀ x, (eb (final x)).length ≤ D * (W x + (ea x).length + 1)) :
    HasTS (fun x => K x * (Tmax x + 1) + W x + (ea x).length + 1)
      (fun x => W x + (ea x).length + 1)
      (tmLoopTS final M hTS I Φ K Tmax W hinit hK hstep) := by
  rcases hout with ⟨D, hD⟩
  set c := Classical.choose hTS
  refine ⟨6 * c + 4 * D + 24, fun x => ?_⟩
  dsimp only [tmLoopTS]; rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  have ho := hD x
  have hmul : K x * ((6 * c + 16) * (Tmax x + 1)) = (6 * c + 16) * (K x * (Tmax x + 1)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hexp : (6 * c + 4 * D + 24) * (K x * (Tmax x + 1) + W x + (ea x).length + 1) =
        (6 * c + 4 * D + 24) * (K x * (Tmax x + 1)) +
        (6 * c + 4 * D + 24) * (W x + (ea x).length + 1) := by ring
    have h4 : 4 * (eb (final x)).length ≤ (4 * D) * (W x + (ea x).length + 1) := by
      have := Nat.mul_le_mul_left 4 ho; linarith only [this]
    have hc1 : (6 * c + 16) * (K x * (Tmax x + 1)) ≤ (6 * c + 4 * D + 24) * (K x * (Tmax x + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h24 : 4 * (ea x).length + 14 ≤ 24 * (W x + (ea x).length + 1) := by omega
    have h4D : (4 * D) * (W x + (ea x).length + 1) + 24 * (W x + (ea x).length + 1) ≤
        (6 * c + 4 * D + 24) * (W x + (ea x).length + 1) := by
      have : (4 * D + 24) * (W x + (ea x).length + 1) =
          (4 * D) * (W x + (ea x).length + 1) + 24 * (W x + (ea x).length + 1) := by ring
      rw [← this]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hmul, hexp]; linarith only [h4, hc1, h24, h4D]
  · have hmax : max ((c + 1) * (W x + 1)) (max (ea x).length (eb (final x)).length) ≤
        (c + 1) * (W x + 1) + (ea x).length + (eb (final x)).length := by omega
    have hW1 : (c + 1) * (W x + 1) ≤ (c + 1) * (W x + (ea x).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hexp : (6 * c + 4 * D + 24) * (W x + (ea x).length + 1) =
        (c + 1) * (W x + (ea x).length + 1) + 2 * (D * (W x + (ea x).length + 1)) +
        (5 * c + 2 * D + 23) * (W x + (ea x).length + 1) := by ring
    have h23 : 2 * (ea x).length + 1 ≤ (5 * c + 2 * D + 23) * (W x + (ea x).length + 1) := by nlinarith
    change max ((c + 1) * (W x + 1)) (max (ea x).length (eb (final x)).length) + 1 + (ea x).length +
      (eb (final x)).length ≤ _
    rw [hexp]; clear * - hmax hW1 ho h23; omega
  · exact le_trans ho (Nat.mul_le_mul_right _ (by omega))

/-! ### 2.1 Polymorphic List Primitives (`tmListUnconsD`, `tmListHeadD`, `tmListTail`, `tmListRev`, `tmListLen`) -/

private inductive SDUnconsK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype SDUnconsK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

/-- Linear-time uncons with default `d` (where `ea d = []`):
`[] ↦ (d, [])`, `x :: xs ↦ (x, xs)`. -/
private noncomputable def tmListUnconsD {α : Type} (ea : α → List Bool)
    (d : α) (hd : ea d = []) :
    TM2Spec (listBitEnc ea) (pairBitEnc ea (listBitEnc ea))
      (fun xs => match xs with | [] => (d, []) | x :: xs' => (x, xs')) := by
  let sl : Slot (Option Bool) Bool := ⟨fun x => x, fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let prog : Prog Unit (fun _ : SDUnconsK => Bool) (Option Bool) :=
    .seq (.act (.peek SDUnconsK.kIn (fun _ o => o) .done))
      (.cond (fun v => v.isSome)
        (.seq (.act (.load (fun _ => none) .done))
          (.seq (transferMapStackProg SDUnconsK.kIn SDUnconsK.kTmp _root_.id sl)
                (transferMapStackProg SDUnconsK.kTmp SDUnconsK.kOut _root_.id sl)))
        (.act (.push SDUnconsK.kOut (fun _ => false) (.push SDUnconsK.kOut (fun _ => true) .done))))
  refine TM2Spec.of_stackProg
    (K := SDUnconsK) (Γ := fun _ => Bool) (σ := Option Bool) (P := Unit)
    (listBitEnc ea) (pairBitEnc ea (listBitEnc ea))
    (fun xs => match xs with | [] => (d, []) | x :: xs' => (x, xs'))
    .kIn .kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩, trivial⟩⟩)
    (fun xs => 4 * (listBitEnc ea xs).length + 9) 0 (fun xs => (listBitEnc ea xs).length)
    (fun xs => ?_)
  have hws : ∀ (v : Option Bool) (sIn sTmp sOut : List Bool),
      storeWorkSpace SDUnconsK.kIn SDUnconsK.kOut
        (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ :
          Store (fun _ : SDUnconsK => Bool) (Option Bool)) = sTmp.length := by
    intro v sIn sTmp sOut; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : SDUnconsK => k ≠ SDUnconsK.kIn ∧ k ≠ SDUnconsK.kOut)) = {.kTmp} := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_singleton]
  set l := listBitEnc ea xs
  let s0 : Store (fun _ : SDUnconsK => Bool) (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => l | .kTmp => [] | .kOut => []⟩
  have hs0 : initStore SDUnconsK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  rw [hs0]
  cases xs with
  | nil =>
    have hl : l = [] := rfl
    let sEnd : Store (fun _ : SDUnconsK => Bool) (Option Bool) :=
      ⟨none, fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => [true, false]⟩
    have rP : RunsWithin SDUnconsK.kIn SDUnconsK.kOut (fun _ => prog)
        (.act (.peek SDUnconsK.kIn (fun _ o => o) .done)) s0 1 0 0 s0 :=
      RunsWithin.act_le _ s0 (by rw [hws]; rfl) (by dsimp only [Action.run, s0, hl]; rw [hws]; rfl)
    have hrun : (Action.push SDUnconsK.kOut (fun _ => false)
        (.push SDUnconsK.kOut (fun _ => true) .done)).run s0 = sEnd := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, hl, Function.update]
    have rF : RunsWithin SDUnconsK.kIn SDUnconsK.kOut (fun _ => prog)
        (.act (.push SDUnconsK.kOut (fun _ => false) (.push SDUnconsK.kOut (fun _ => true) .done)))
        s0 1 0 0 sEnd := by
      rw [← hrun]; exact RunsWithin.act_le _ s0 (by rw [hws]; rfl) (by rw [hrun, hws]; rfl)
    have hsEnd : sEnd = haltStore SDUnconsK.kOut (none : Option Bool)
        ((pairBitEnc ea (listBitEnc ea) (d, [])).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [pairBitEnc, hd, doubleBits, listBitEnc]
    rw [← hsEnd]
    exact (rP.seq (RunsWithin.cond_false rfl rF)).mono (by simp [hl]) (by simp) (by simp [hl])
  | cons x xs' =>
    have hne : l ≠ [] := by simp [l, listBitEnc]
    cases hl : l with
    | nil => exact absurd hl hne
    | cons b bs =>
      let sPeek : Store (fun _ : SDUnconsK => Bool) (Option Bool) :=
        ⟨some b, fun k => match k with | .kIn => l | .kTmp => [] | .kOut => []⟩
      let s1 : Store (fun _ : SDUnconsK => Bool) (Option Bool) :=
        ⟨none, fun k => match k with | .kIn => [] | .kTmp => l.reverse | .kOut => []⟩
      let s2 : Store (fun _ : SDUnconsK => Bool) (Option Bool) :=
        ⟨none, fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => l⟩
      have rP : RunsWithin SDUnconsK.kIn SDUnconsK.kOut (fun _ => prog)
          (.act (.peek SDUnconsK.kIn (fun _ o => o) .done)) s0 1 0 l.length sPeek := by
        have heq : (Action.peek (Γ := fun _ : SDUnconsK => Bool) (σ := Option Bool)
            SDUnconsK.kIn (fun _ o => o) .done).run s0 = sPeek := by
          simp [Action.run, s0, sPeek, hl]
        rw [← heq]
        exact RunsWithin.act_le _ s0 (by rw [hws]; simp) (by rw [heq, hws]; simp)
      have rClr : RunsWithin SDUnconsK.kIn SDUnconsK.kOut (fun _ => prog)
          (.act (.load (fun _ => none) .done)) sPeek 1 0 l.length s0 :=
        RunsWithin.act_le _ sPeek (by rw [hws]; simp) (by dsimp only [Action.run]; rw [hws]; simp)
      have r1 : RunsWithin SDUnconsK.kIn SDUnconsK.kOut (fun _ => prog)
          (transferMapStackProg SDUnconsK.kIn SDUnconsK.kTmp _root_.id sl) s0 (2 * l.length + 2) 0 l.length s1 := by
        have hr := transferMapStackProg_spec (k₀ := SDUnconsK.kIn) (k₁ := SDUnconsK.kOut) (body := fun _ => prog)
          SDUnconsK.kIn SDUnconsK.kTmp (by decide) _root_.id sl s0
        have hws0 : storeWorkSpace SDUnconsK.kIn SDUnconsK.kOut s0 = 0 := by rw [hws]; rfl
        have hlen : (s0.stk SDUnconsK.kIn).length = l.length := rfl
        have hcond : ¬ ((SDUnconsK.kIn ≠ SDUnconsK.kIn ∧ SDUnconsK.kIn ≠ SDUnconsK.kOut) ∨
            SDUnconsK.kTmp = SDUnconsK.kIn ∨ SDUnconsK.kTmp = SDUnconsK.kOut) := by decide
        simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s0, Function.update]
      have r2 : RunsWithin SDUnconsK.kIn SDUnconsK.kOut (fun _ => prog)
          (transferMapStackProg SDUnconsK.kTmp SDUnconsK.kOut _root_.id sl) s1 (2 * l.length + 2) 0 l.length s2 := by
        have hr := transferMapStackProg_spec (k₀ := SDUnconsK.kIn) (k₁ := SDUnconsK.kOut) (body := fun _ => prog)
          SDUnconsK.kTmp SDUnconsK.kOut (by decide) _root_.id sl s1
        have hws1 : storeWorkSpace SDUnconsK.kIn SDUnconsK.kOut s1 = l.length := by rw [hws]; simp
        have hlen : (s1.stk SDUnconsK.kTmp).length = l.length := by simp [s1]
        simp only [or_true, ↓reduceIte, add_zero, hws1, hlen] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s1, Function.update]
      have hs2 : s2 = haltStore SDUnconsK.kOut (none : Option Bool)
          ((pairBitEnc ea (listBitEnc ea) (x, xs')).map (Equiv.refl Bool)) := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [pairBitEnc, l, listBitEnc]
      have hll : l.length = bs.length + 1 := by rw [hl]; rfl
      rw [← hs2]
      exact (rP.seq (RunsWithin.cond_true rfl (rClr.seq (r1.seq r2)))).mono
        (by rw [hll]; simp only [List.length_cons]; omega) (by simp) (by simp [hll])

private lemma isLin_tmListUnconsD {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLin (tmListUnconsD ea d hd) := by
  refine ⟨12, fun xs => ?_⟩
  cases xs with
  | nil =>
    change 4 * (listBitEnc ea []).length + 11 ≤ _ ∧
      ((listBitEnc ea []).length + 0 + 1 + (listBitEnc ea []).length +
        (pairBitEnc ea (listBitEnc ea) (d, [])).length ≤ _) ∧
      (pairBitEnc ea (listBitEnc ea) (d, [])).length ≤ _
    dsimp only
    simp only [listBitEnc, List.length_nil, pairBitEnc_length, hd]
    omega
  | cons x xs' =>
    have ho : (pairBitEnc ea (listBitEnc ea) (x, xs')).length = (listBitEnc ea (x :: xs')).length := rfl
    change 4 * (listBitEnc ea (x :: xs')).length + 11 ≤ _ ∧
      ((listBitEnc ea (x :: xs')).length + 0 + 1 + (listBitEnc ea (x :: xs')).length +
        (pairBitEnc ea (listBitEnc ea) (x, xs')).length ≤ _) ∧
      (pairBitEnc ea (listBitEnc ea) (x, xs')).length ≤ _
    dsimp only
    rw [ho]; omega

noncomputable def tmListHeadD {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (listBitEnc ea) ea (fun xs => xs.headD d) :=
  let m := TM2Spec.comp (tmListUnconsD ea d hd) (TM2Spec.fst ea (listBitEnc ea))
  m.weaken (fun xs => by cases xs <;> rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma isLin_tmListHeadD {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLin (tmListHeadD ea d hd) := by
  unfold tmListHeadD
  exact hasTS_weaken _ (isLin_comp (isLin_tmListUnconsD ea d hd) (isLin_fst _ _))

noncomputable def tmListTail {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) List.tail :=
  let m := TM2Spec.comp (tmListUnconsD ea d hd) (TM2Spec.snd ea (listBitEnc ea))
  m.weaken (fun xs => by cases xs <;> rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma isLin_tmListTail {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLin (tmListTail ea d hd) := by
  unfold tmListTail
  exact hasTS_weaken _ (isLin_comp (isLin_tmListUnconsD ea d hd) (isLin_snd _ _))

/-- Tail-recursive list reversal onto accumulator: `listRevOnto xs acc = xs.reverse ++ acc`. -/
def listRevOnto {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => listRevOnto xs (x :: acc)

lemma listRevOnto_eq {α : Type} (xs acc : List α) : listRevOnto xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [listRevOnto, ih]

private def listRevOntoStepFn {α : Type} (d : α) (p : List α × List α) : (List α × List α) ⊕ List α :=
  if p.1.isEmpty then .inr p.2
  else .inl (p.1.tail, p.1.headD d :: p.2)

private noncomputable def tmListRevOntoStep {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc ea))
      (sumBitEnc (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea))
      (listRevOntoStepFn d) :=
  let eL := listBitEnc ea
  let eP := pairBitEnc eL eL
  let mTest := TM2Spec.comp (TM2Spec.fst eL eL) (tmListIsNil ea)
  let mDone := TM2Spec.comp (TM2Spec.snd eL eL) (tmInr eP eL)
  let mTail := TM2Spec.comp (TM2Spec.fst eL eL) (tmListTail ea d hd)
  let mCons := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst eL eL) (tmListHeadD ea d hd)) (TM2Spec.snd eL eL))
    (tmListCons ea)
  let mNext := TM2Spec.comp (TM2Spec.pair mTail mCons) (tmInl eP eL)
  let mRaw := TM2Spec.cond mTest mDone mNext
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmListRevOntoStep {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLin (tmListRevOntoStep ea d hd) := by
  unfold tmListRevOntoStep
  exact hasTS_weaken _ (isLin_cond
    (isLin_comp (isLin_fst _ _) (isLin_tmListIsNil ea))
    (isLin_comp (isLin_snd _ _) (isLin_inr _ _))
    (isLin_comp
      (isLin_pair (isLin_comp (isLin_fst _ _) (isLin_tmListTail ea d hd))
        (isLin_comp (isLin_pair (isLin_comp (isLin_fst _ _) (isLin_tmListHeadD ea d hd)) (isLin_snd _ _))
          (isLin_tmListCons ea)))
      (isLin_inl _ _)))

private noncomputable def tmListRevOnto {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea)
      (fun p => p.1.reverse ++ p.2) :=
  let eL := listBitEnc ea
  let W : List α × List α → ℕ := fun p => 2 * ((eL p.1).length + (eL p.2).length) + 3
  let mLoop := tmLoopTS (fun p : List α × List α => listRevOnto p.1 p.2)
    (tmListRevOntoStep ea d hd) (isLin_tmListRevOntoStep ea d hd)
    (fun p₀ y => (eL y.1).length + (eL y.2).length = (eL p₀.1).length + (eL p₀.2).length)
    (fun y => y.1.length) (fun p₀ => p₀.1.length + 1) W W
    (fun _ => rfl) (fun _ => le_rfl)
    (fun p₀ y hy => by
      have hlen : (pairBitEnc (listBitEnc ea) (listBitEnc ea) y).length + 1 ≤ W p₀ := by
        dsimp only [W, eL]; rw [pairBitEnc_length]; dsimp only [eL] at hy; omega
      refine ⟨hlen, hlen, by omega, le_rfl, ?_⟩
      dsimp only [listRevOntoStepFn]
      cases hy1 : y.1 with
      | nil => simp [listRevOnto]
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        have heq : (eL as).length + (eL (a :: y.2)).length = (eL (a :: as)).length + (eL y.2).length := by
          simp only [eL, listBitEnc_length, List.map_cons, List.sum_cons]; omega
        rw [hy1] at hy
        exact ⟨by omega, by simp [listRevOnto], by simp⟩)
  mLoop.weaken (fun p => listRevOnto_eq p.1 p.2) mLoop.timeOf mLoop.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmListRevOnto {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    HasTS
      (fun p : List α × List α =>
        (p.1.length + 1) * ((listBitEnc ea p.1).length + (listBitEnc ea p.2).length + 1))
      (fun p : List α × List α => (listBitEnc ea p.1).length + (listBitEnc ea p.2).length + 1)
      (tmListRevOnto ea d hd) := by
  unfold tmListRevOnto
  refine hasTS_mono 12 ?_ ?_ (hasTS_weaken _ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun p => by
      rw [listRevOnto_eq, listBitEnc_append_length, listBitEnc_reverse_length]; omega⟩))
  · intro p
    set S := (listBitEnc ea p.1).length + (listBitEnc ea p.2).length + 1
    have hp : (pairBitEnc (listBitEnc ea) (listBitEnc ea) p).length ≤ 2 * S := by
      rw [pairBitEnc_length]; dsimp only [S]; omega
    have hmul : (p.1.length + 1) * (2 * ((listBitEnc ea p.1).length + (listBitEnc ea p.2).length) + 3 + 1) ≤
        4 * ((p.1.length + 1) * S) := by
      have h1 : 2 * ((listBitEnc ea p.1).length + (listBitEnc ea p.2).length) + 3 + 1 ≤ 4 * S := by
        dsimp only [S]; omega
      calc _ ≤ (p.1.length + 1) * (4 * S) := Nat.mul_le_mul_left _ h1
        _ = 4 * ((p.1.length + 1) * S) := by ring
    have h1 : S ≤ (p.1.length + 1) * S := Nat.le_mul_of_pos_left S (by omega)
    clear * - hp hmul h1; dsimp only [S] at hp hmul h1 ⊢; omega
  · intro p; rw [pairBitEnc_length]; omega

noncomputable def tmListRev {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) List.reverse :=
  let m := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id (listBitEnc ea)) (tmListNil (listBitEnc ea) ea))
    (tmListRevOnto ea d hd)
  m.weaken (fun xs => List.append_nil xs.reverse) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmListRev {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    HasTS
      (fun xs : List α => (xs.length + 1) * ((listBitEnc ea xs).length + 1))
      (fun xs : List α => (listBitEnc ea xs).length + 1)
      (tmListRev ea d hd) := by
  have hV : ValidTL (listBitEnc ea)
      (fun xs => (xs.length + 1) * ((listBitEnc ea xs).length + 1))
      (fun xs => (listBitEnc ea xs).length + 1) := fun xs =>
    ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩
  unfold tmListRev
  exact hasTS_weaken _ (hasTS_comp_gen hV 1
    (fun xs => by simp [listBitEnc])
    (fun xs => by simp [listBitEnc])
    (hasTS_of_isLin hV (isLin_pair (isLin_id _) (isLin_tmListNil _ _)))
    (hasTS_tmListRevOnto ea d hd))

private def listLenAcc {α : Type} : List α → ℕ → ℕ
  | [], acc => acc
  | _ :: xs, acc => listLenAcc xs (acc + 1)

private lemma listLenAcc_eq {α : Type} (xs : List α) (acc : ℕ) :
    listLenAcc xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenAcc]
  | cons _ xs ih => simp [listLenAcc, ih]; omega

private def listLenStepFn {α : Type} (p : List α × ℕ) : (List α × ℕ) ⊕ ℕ :=
  if p.1.isEmpty then .inr p.2 else .inl (p.1.tail, p.2 + 1)

private noncomputable def tmListLenStep {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (pairBitEnc (listBitEnc ea) natEnc)
      (sumBitEnc (pairBitEnc (listBitEnc ea) natEnc) natEnc)
      listLenStepFn :=
  let eL := listBitEnc ea
  let eP := pairBitEnc eL natEnc
  let mRaw := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.fst eL natEnc) (tmListIsNil ea))
    (TM2Spec.comp (TM2Spec.snd eL natEnc) (tmInr eP natEnc))
    (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst eL natEnc) (tmListTail ea d hd))
        (TM2Spec.comp (TM2Spec.snd eL natEnc) tmAdd1))
      (tmInl eP natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmListLenStep {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLin (tmListLenStep ea d hd) := by
  unfold tmListLenStep
  exact hasTS_weaken _ (isLin_cond
    (isLin_comp (isLin_fst _ _) (isLin_tmListIsNil ea))
    (isLin_comp (isLin_snd _ _) (isLin_inr _ _))
    (isLin_comp (isLin_pair (isLin_comp (isLin_fst _ _) (isLin_tmListTail ea d hd))
      (isLin_comp (isLin_snd _ _) isLin_tmAdd1)) (isLin_inl _ _)))

noncomputable def tmListLen {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    TM2Spec (listBitEnc ea) natEnc List.length :=
  let eL := listBitEnc ea
  let W : List α × ℕ → ℕ := fun p => 2 * (eL p.1).length + p.1.length + p.2 + 4
  let mLoop := tmLoopTS (fun p : List α × ℕ => listLenAcc p.1 p.2)
    (tmListLenStep ea d hd) (isLin_tmListLenStep ea d hd)
    (fun p₀ y => (eL y.1).length ≤ (eL p₀.1).length ∧ y.1.length + y.2 = p₀.1.length + p₀.2)
    (fun y => y.1.length) (fun p₀ => p₀.1.length + 1) W W
    (fun _ => ⟨le_rfl, rfl⟩) (fun _ => le_rfl)
    (fun p₀ y hy => by
      have hy2 : (natEnc y.2).length ≤ y.2 := natEnc_length_le_self y.2
      have hlen : (pairBitEnc (listBitEnc ea) natEnc y).length + 1 ≤ W p₀ := by
        dsimp only [W, eL]; rw [pairBitEnc_length]; dsimp only [eL] at hy; omega
      refine ⟨hlen, hlen, by omega, le_rfl, ?_⟩
      dsimp only [listLenStepFn]
      cases hy1 : y.1 with
      | nil => simp [listLenAcc]
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        have htl : (eL as).length ≤ (eL (a :: as)).length := by
          simp only [eL, listBitEnc_length, List.map_cons, List.sum_cons]; omega
        rw [hy1] at hy
        exact ⟨⟨by omega, by simp at hy ⊢; omega⟩, by simp [listLenAcc], by simp⟩)
  let mFull := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id eL) (TM2Spec.const eL natEnc 0)) mLoop
  mFull.weaken (fun xs => by simp [listLenAcc_eq]) mFull.timeOf mFull.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmListLen {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    HasTS
      (fun xs : List α => (xs.length + 1) * ((listBitEnc ea xs).length + 1))
      (fun xs : List α => (listBitEnc ea xs).length + 1)
      (tmListLen ea d hd) := by
  have hV : ValidTL (listBitEnc ea)
      (fun xs => (xs.length + 1) * ((listBitEnc ea xs).length + 1))
      (fun xs => (listBitEnc ea xs).length + 1) := fun xs =>
    ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩
  unfold tmListLen
  dsimp only
  refine hasTS_weaken _ (hasTS_comp_gen hV 16 ?_ ?_
    (hasTS_of_isLin hV (isLin_pair (isLin_id _) (isLin_const _ _ _)))
    (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun p : List α × ℕ => by
        have h1 : (natEnc (listLenAcc p.1 p.2)).length ≤ listLenAcc p.1 p.2 := natEnc_length_le_self _
        rw [listLenAcc_eq] at h1 ⊢; omega⟩))
  · intro xs
    dsimp only
    have hge := listBitEnc_length_ge_two_mul ea xs
    have hP : (pairBitEnc (listBitEnc ea) natEnc (xs, 0)).length = 2 * (listBitEnc ea xs).length + 2 := by
      rw [pairBitEnc_length, natEnc_length_zero]
    rw [hP]
    set L := (listBitEnc ea xs).length + 1
    have hstep : 2 * (listBitEnc ea xs).length + xs.length + 0 + 4 + 1 ≤ 5 * L := by
      dsimp only [L]; omega
    have hmul : (xs.length + 1) * (2 * (listBitEnc ea xs).length + xs.length + 0 + 4 + 1) ≤
        5 * ((xs.length + 1) * L) := by
      calc _ ≤ (xs.length + 1) * (5 * L) := Nat.mul_le_mul_left _ hstep
        _ = 5 * ((xs.length + 1) * L) := by ring
    have h1 : L ≤ (xs.length + 1) * L := Nat.le_mul_of_pos_left L (by omega)
    dsimp only [L] at hmul h1 ⊢; clear * - hmul h1 hge; omega
  · intro xs
    dsimp only
    have hge := listBitEnc_length_ge_two_mul ea xs
    have hP : (pairBitEnc (listBitEnc ea) natEnc (xs, 0)).length = 2 * (listBitEnc ea xs).length + 2 := by
      rw [pairBitEnc_length, natEnc_length_zero]
    rw [hP]; omega

end TM2Engine

/-! ## Section 3: Univariate Polynomial Arithmetic over `F = 𝔽₂[x]/(P)` on `FinTM2` -/

section PolyArith

/-! ### 3.1 Trim Leading Zeros (`fPolyTrim`, `tmFPolyTrim`) -/

/-- Drop leading zeros from an MSB-first polynomial list. -/
def fPolyTrim : List ℕ → List ℕ
  | [] => []
  | 0 :: cs => fPolyTrim cs
  | c :: cs => c :: cs

lemma fPolyTrim_trimmed (f : List ℕ) : PolyTrimmed (fPolyTrim f) := by
  induction f with
  | nil => trivial
  | cons c cs ih =>
    cases c with
    | zero => exact ih
    | succ c' => exact Nat.succ_ne_zero c'

lemma fPolyTrim_length_le (f : List ℕ) : (fPolyTrim f).length ≤ f.length := by
  induction f with
  | nil => exact le_rfl
  | cons c cs ih =>
    cases c with
    | zero => exact le_trans ih (Nat.le_succ _)
    | succ _ => exact le_rfl

lemma fPolyTrim_maxBits_le (f : List ℕ) : maxBits (fPolyTrim f) ≤ maxBits f := by
  induction f with
  | nil => exact le_rfl
  | cons c cs ih =>
    cases c with
    | zero => simp only [fPolyTrim, maxBits]; omega
    | succ _ => exact le_rfl

lemma fPolyTrim_polyEnc_length_le (f : List ℕ) : (polyEnc (fPolyTrim f)).length ≤ (polyEnc f).length := by
  induction f with
  | nil => exact le_rfl
  | cons c cs ih =>
    cases c with
    | zero =>
      simp only [fPolyTrim, polyEnc, listBitEnc_length, List.map_cons, List.sum_cons] at ih ⊢
      omega
    | succ _ => exact le_rfl

lemma polyOfList_fPolyTrim (P : ℕ) (f : List ℕ) :
    polyOfList P (fPolyTrim f) = polyOfList P f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | zero => rw [fPolyTrim, ih, polyOfList_zero_cons]
    | succ _ => rfl

lemma fPolyTrim_eq_self_of_trimmed {f : List ℕ} (h : PolyTrimmed f) : fPolyTrim f = f := by
  cases f with
  | nil => rfl
  | cons c cs =>
    cases c with
    | zero => exact absurd rfl h
    | succ _ => rfl

private def fPolyTrimStepFn (f : List ℕ) : List ℕ ⊕ List ℕ :=
  if f.isEmpty then .inr []
  else if decide (f.headD 0 = 0) then .inl f.tail
  else .inr f

private noncomputable def tmFPolyTrimStep :
    TM2Spec polyEnc (sumBitEnc polyEnc polyEnc) fPolyTrimStepFn :=
  let mRaw := TM2Spec.cond (tmListIsNil natEnc)
    (TM2Spec.comp (tmListNil polyEnc natEnc) (tmInr polyEnc polyEnc))
    (TM2Spec.cond
      (TM2Spec.comp (tmListHeadD natEnc 0 rfl) tmIsZero)
      (TM2Spec.comp (tmListTail natEnc 0 rfl) (tmInl polyEnc polyEnc))
      (TM2Spec.comp (TM2Spec.id polyEnc) (tmInr polyEnc polyEnc)))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmFPolyTrimStep : IsLin tmFPolyTrimStep := by
  unfold tmFPolyTrimStep
  exact hasTS_weaken _ (isLin_cond (isLin_tmListIsNil natEnc)
    (isLin_comp (isLin_tmListNil _ _) (isLin_inr _ _))
    (isLin_cond (isLin_comp (isLin_tmListHeadD natEnc 0 rfl) isLin_tmIsZero)
      (isLin_comp (isLin_tmListTail natEnc 0 rfl) (isLin_inl _ _))
      (isLin_comp (isLin_id _) (isLin_inr _ _))))

/-- `TM2Spec` trimming leading zeros from an MSB-first polynomial list. -/
noncomputable def tmFPolyTrim : TM2Spec polyEnc polyEnc fPolyTrim :=
  let W : List ℕ → ℕ := fun f => (polyEnc f).length + 1
  tmLoopTS fPolyTrim tmFPolyTrimStep isLin_tmFPolyTrimStep
    (fun f₀ y => (polyEnc y).length ≤ (polyEnc f₀).length)
    List.length (fun f₀ => f₀.length + 1) W W
    (fun _ => le_rfl) (fun _ => le_rfl)
    (fun f₀ y hy => by
      have hlen : (polyEnc y).length + 1 ≤ W f₀ := by dsimp only [W]; omega
      refine ⟨hlen, hlen, by omega, le_rfl, ?_⟩
      dsimp only [fPolyTrimStepFn]
      cases hy1 : y with
      | nil => simp [fPolyTrim]
      | cons c cs =>
        cases c with
        | zero =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            decide_true, List.tail_cons]
          have htl : (polyEnc cs).length ≤ (polyEnc (0 :: cs)).length := by
            simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons]; omega
          rw [hy1] at hy
          exact ⟨by omega, by simp [fPolyTrim], by simp⟩
        | succ c' =>
          simp [fPolyTrim])

lemma hasTS_tmFPolyTrim :
    HasTS
      (fun f : List ℕ => (f.length + 1) * ((polyEnc f).length + 1))
      (fun f : List ℕ => (polyEnc f).length + 1)
      tmFPolyTrim := by
  unfold tmFPolyTrim
  refine hasTS_mono 12 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
    ⟨1, fun f => by have := fPolyTrim_polyEnc_length_le f; omega⟩)
  · intro f
    set L := (polyEnc f).length + 1
    have hmul : (f.length + 1) * ((polyEnc f).length + 1 + 1) ≤ 2 * ((f.length + 1) * L) := by
      have h1 : (polyEnc f).length + 1 + 1 ≤ 2 * L := by dsimp only [L]; omega
      calc _ ≤ (f.length + 1) * (2 * L) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((f.length + 1) * L) := by ring
    have h1 : L ≤ (f.length + 1) * L := Nat.le_mul_of_pos_left L (by omega)
    dsimp only [L] at hmul h1 ⊢; clear * - hmul h1; omega
  · intro f; omega

/-! ### 3.2 Polynomial Addition (`fPolyAdd`, `tmFPolyAdd`) -/

/-- Zip-XOR two LSB-first lists onto an MSB-first accumulator. -/
def fPolyAddRevLoop : List ℕ → List ℕ → List ℕ → List ℕ
  | [], [], acc => acc
  | a :: as, [], acc => fPolyAddRevLoop as [] (a :: acc)
  | [], b :: bs, acc => fPolyAddRevLoop [] bs (b :: acc)
  | a :: as, b :: bs, acc => fPolyAddRevLoop as bs ((a ^^^ b) :: acc)

/-- Addition (= subtraction in char 2) of two MSB-first polynomials over `𝔽₂[x]/(P)`. -/
def fPolyAdd (a b : List ℕ) : List ℕ :=
  fPolyTrim (fPolyAddRevLoop a.reverse b.reverse [])

private lemma fPolyAddRevLoop_length (ra rb acc : List ℕ) :
    (fPolyAddRevLoop ra rb acc).length = max ra.length rb.length + acc.length := by
  induction ra generalizing rb acc with
  | nil =>
    induction rb generalizing acc with
    | nil => simp [fPolyAddRevLoop]
    | cons b bs ih => simp [fPolyAddRevLoop, ih]; omega
  | cons a as iha =>
    cases rb with
    | nil => simp [fPolyAddRevLoop, iha]; omega
    | cons b bs => simp [fPolyAddRevLoop, iha]; omega

private lemma fPolyAddRevLoop_maxBits (ra rb acc : List ℕ) :
    maxBits (fPolyAddRevLoop ra rb acc) ≤ max (max (maxBits ra) (maxBits rb)) (maxBits acc) := by
  induction ra generalizing rb acc with
  | nil =>
    induction rb generalizing acc with
    | nil => simp [fPolyAddRevLoop]
    | cons b bs ih =>
      simp only [fPolyAddRevLoop]
      have h := ih (b :: acc)
      simp only [maxBits] at h ⊢; omega
  | cons a as iha =>
    cases rb with
    | nil =>
      simp only [fPolyAddRevLoop]
      have h := iha [] (a :: acc)
      simp only [maxBits] at h ⊢; omega
    | cons b bs =>
      simp only [fPolyAddRevLoop]
      have h := iha bs ((a ^^^ b) :: acc)
      have hx := natEnc_length_xor_le a b
      simp only [maxBits] at h ⊢; omega

private lemma fPolyAddRevLoop_polyEnc_length (ra rb acc : List ℕ) :
    (polyEnc (fPolyAddRevLoop ra rb acc)).length ≤
      (polyEnc ra).length + (polyEnc rb).length + (polyEnc acc).length := by
  induction ra generalizing rb acc with
  | nil =>
    induction rb generalizing acc with
    | nil => simp [fPolyAddRevLoop]
    | cons b bs ih =>
      simp only [fPolyAddRevLoop]
      have h := ih (b :: acc)
      simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons] at h ⊢; omega
  | cons a as iha =>
    cases rb with
    | nil =>
      simp only [fPolyAddRevLoop]
      have h := iha [] (a :: acc)
      simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons] at h ⊢; omega
    | cons b bs =>
      simp only [fPolyAddRevLoop]
      have h := iha bs ((a ^^^ b) :: acc)
      have hx := natEnc_length_xor_le a b
      simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons] at h ⊢; omega

private lemma polyOfList_fPolyAddRevLoop (P : ℕ) (ra rb acc : List ℕ) :
    polyOfList P (fPolyAddRevLoop ra rb acc) =
      (polyOfList P ra.reverse + polyOfList P rb.reverse) * Polynomial.X ^ acc.length +
        polyOfList P acc := by
  induction ra generalizing rb acc with
  | nil =>
    induction rb generalizing acc with
    | nil => simp [fPolyAddRevLoop]
    | cons b bs ih =>
      rw [fPolyAddRevLoop, ih]
      simp only [List.reverse_nil, List.reverse_cons, polyOfList_append, polyOfList_cons,
        List.length_nil, pow_zero, mul_one, polyOfList_nil, add_zero, List.length_cons, zero_add]
      rw [pow_succ']; ring
  | cons a as iha =>
    cases rb with
    | nil =>
      rw [fPolyAddRevLoop, iha]
      simp only [List.reverse_nil, List.reverse_cons, polyOfList_append, polyOfList_cons,
        List.length_nil, pow_zero, mul_one, polyOfList_nil, add_zero, List.length_cons]
      rw [pow_succ']; ring
    | cons b bs =>
      rw [fPolyAddRevLoop, iha]
      simp only [List.reverse_cons, polyOfList_append, polyOfList_cons, List.length_nil,
        pow_zero, mul_one, polyOfList_nil, add_zero, List.length_cons, mkF_xor, map_add]
      rw [pow_succ']; ring

lemma fPolyAdd_trimmed (a b : List ℕ) : PolyTrimmed (fPolyAdd a b) := fPolyTrim_trimmed _

lemma fPolyAdd_length_le (a b : List ℕ) : (fPolyAdd a b).length ≤ max a.length b.length := by
  unfold fPolyAdd
  refine le_trans (fPolyTrim_length_le _) ?_
  rw [fPolyAddRevLoop_length]; simp

lemma fPolyAdd_maxBits_le (a b : List ℕ) : maxBits (fPolyAdd a b) ≤ max (maxBits a) (maxBits b) := by
  unfold fPolyAdd
  refine le_trans (fPolyTrim_maxBits_le _) ?_
  have h := fPolyAddRevLoop_maxBits a.reverse b.reverse []
  rw [maxBits_reverse, maxBits_reverse] at h
  simp only [maxBits] at h; omega

lemma fPolyAdd_polyEnc_length_le (a b : List ℕ) :
    (polyEnc (fPolyAdd a b)).length ≤ (polyEnc a).length + (polyEnc b).length := by
  unfold fPolyAdd
  refine le_trans (fPolyTrim_polyEnc_length_le _) ?_
  have h := fPolyAddRevLoop_polyEnc_length a.reverse b.reverse []
  rw [listBitEnc_reverse_length, listBitEnc_reverse_length] at h
  simp only [polyEnc, listBitEnc, List.length_nil] at h; omega

lemma polyOfList_fPolyAdd (P : ℕ) (a b : List ℕ) :
    polyOfList P (fPolyAdd a b) = polyOfList P a + polyOfList P b := by
  unfold fPolyAdd
  rw [polyOfList_fPolyTrim, polyOfList_fPolyAddRevLoop]
  simp

private abbrev poly3Enc : (List ℕ × List ℕ) × List ℕ → List Bool :=
  pairBitEnc (pairBitEnc polyEnc polyEnc) polyEnc

private def fPolyAddRevStepFn (x : (List ℕ × List ℕ) × List ℕ) :
    ((List ℕ × List ℕ) × List ℕ) ⊕ List ℕ :=
  if x.1.1.isEmpty then
    if x.1.2.isEmpty then .inr x.2
    else .inl (([], x.1.2.tail), x.1.2.headD 0 :: x.2)
  else
    if x.1.2.isEmpty then .inl ((x.1.1.tail, []), x.1.1.headD 0 :: x.2)
    else .inl ((x.1.1.tail, x.1.2.tail), (x.1.1.headD 0 ^^^ x.1.2.headD 0) :: x.2)

private noncomputable def tmFPolyAddRevStep :
    TM2Spec poly3Enc (sumBitEnc poly3Enc polyEnc) fPolyAddRevStepFn :=
  let mA := TM2Spec.comp (TM2Spec.fst (pairBitEnc polyEnc polyEnc) polyEnc) (TM2Spec.fst polyEnc polyEnc)
  let mB := TM2Spec.comp (TM2Spec.fst (pairBitEnc polyEnc polyEnc) polyEnc) (TM2Spec.snd polyEnc polyEnc)
  let mAcc := TM2Spec.snd (pairBitEnc polyEnc polyEnc) polyEnc
  let mNilA := TM2Spec.comp mA (tmListIsNil natEnc)
  let mNilB := TM2Spec.comp mB (tmListIsNil natEnc)
  let mHeadA := TM2Spec.comp mA (tmListHeadD natEnc 0 rfl)
  let mHeadB := TM2Spec.comp mB (tmListHeadD natEnc 0 rfl)
  let mTailA := TM2Spec.comp mA (tmListTail natEnc 0 rfl)
  let mTailB := TM2Spec.comp mB (tmListTail natEnc 0 rfl)
  let mXor := TM2Spec.comp (TM2Spec.pair mHeadA mHeadB) tmNatXor
  let mNilPoly := tmListNil poly3Enc natEnc
  let mCaseB := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mNilPoly mTailB) (TM2Spec.comp (TM2Spec.pair mHeadB mAcc) (tmListCons natEnc)))
    (tmInl poly3Enc polyEnc)
  let mCaseA := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mTailA mNilPoly) (TM2Spec.comp (TM2Spec.pair mHeadA mAcc) (tmListCons natEnc)))
    (tmInl poly3Enc polyEnc)
  let mCaseAB := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mTailA mTailB) (TM2Spec.comp (TM2Spec.pair mXor mAcc) (tmListCons natEnc)))
    (tmInl poly3Enc polyEnc)
  let mRaw := TM2Spec.cond mNilA
    (TM2Spec.cond mNilB (TM2Spec.comp mAcc (tmInr poly3Enc polyEnc)) mCaseB)
    (TM2Spec.cond mNilB mCaseA mCaseAB)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmFPolyAddRevStep : IsLin tmFPolyAddRevStep := by
  unfold tmFPolyAddRevStep
  have hA : IsLin (TM2Spec.comp (TM2Spec.fst (pairBitEnc polyEnc polyEnc) polyEnc) (TM2Spec.fst polyEnc polyEnc)) :=
    isLin_comp (isLin_fst _ _) (isLin_fst _ _)
  have hB : IsLin (TM2Spec.comp (TM2Spec.fst (pairBitEnc polyEnc polyEnc) polyEnc) (TM2Spec.snd polyEnc polyEnc)) :=
    isLin_comp (isLin_fst _ _) (isLin_snd _ _)
  have hAcc : IsLin (TM2Spec.snd (pairBitEnc polyEnc polyEnc) polyEnc) := isLin_snd _ _
  exact hasTS_weaken _ (isLin_cond (isLin_comp hA (isLin_tmListIsNil natEnc))
    (isLin_cond (isLin_comp hB (isLin_tmListIsNil natEnc))
      (isLin_comp hAcc (isLin_inr _ _))
      (isLin_comp (isLin_pair (isLin_pair (isLin_tmListNil _ _) (isLin_comp hB (isLin_tmListTail natEnc 0 rfl)))
        (isLin_comp (isLin_pair (isLin_comp hB (isLin_tmListHeadD natEnc 0 rfl)) hAcc) (isLin_tmListCons natEnc)))
        (isLin_inl _ _)))
    (isLin_cond (isLin_comp hB (isLin_tmListIsNil natEnc))
      (isLin_comp (isLin_pair (isLin_pair (isLin_comp hA (isLin_tmListTail natEnc 0 rfl)) (isLin_tmListNil _ _))
        (isLin_comp (isLin_pair (isLin_comp hA (isLin_tmListHeadD natEnc 0 rfl)) hAcc) (isLin_tmListCons natEnc)))
        (isLin_inl _ _))
      (isLin_comp (isLin_pair
        (isLin_pair (isLin_comp hA (isLin_tmListTail natEnc 0 rfl)) (isLin_comp hB (isLin_tmListTail natEnc 0 rfl)))
        (isLin_comp (isLin_pair (isLin_comp (isLin_pair (isLin_comp hA (isLin_tmListHeadD natEnc 0 rfl))
          (isLin_comp hB (isLin_tmListHeadD natEnc 0 rfl))) isLin_tmNatXor) hAcc) (isLin_tmListCons natEnc)))
        (isLin_inl _ _))))

private noncomputable def tmFPolyAddRevLoop :
    TM2Spec poly3Enc polyEnc (fun x => fPolyAddRevLoop x.1.1 x.1.2 x.2) :=
  let W : (List ℕ × List ℕ) × List ℕ → ℕ := fun x =>
    4 * ((polyEnc x.1.1).length + (polyEnc x.1.2).length + (polyEnc x.2).length) + 8
  tmLoopTS (fun x => fPolyAddRevLoop x.1.1 x.1.2 x.2) tmFPolyAddRevStep isLin_tmFPolyAddRevStep
    (fun x₀ y => (polyEnc y.1.1).length + (polyEnc y.1.2).length + (polyEnc y.2).length ≤
      (polyEnc x₀.1.1).length + (polyEnc x₀.1.2).length + (polyEnc x₀.2).length)
    (fun y => y.1.1.length + y.1.2.length) (fun x₀ => x₀.1.1.length + x₀.1.2.length + 1) W W
    (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x₀ y hy => by
      have hlen : (poly3Enc y).length + 1 ≤ W x₀ := by
        dsimp only [poly3Enc, W]; rw [pairBitEnc_length, pairBitEnc_length]; omega
      refine ⟨hlen, hlen, by omega, le_rfl, ?_⟩
      dsimp only [fPolyAddRevStepFn]
      cases ha : y.1.1 with
      | nil =>
        cases hb : y.1.2 with
        | nil => simp [fPolyAddRevLoop]
        | cons b bs =>
          simp only [List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
            List.tail_cons, List.headD_cons]
          rw [ha, hb] at hy
          simp only [polyEnc, listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at hy ⊢
          exact ⟨by omega, by simp [fPolyAddRevLoop], by simp⟩
      | cons a as =>
        cases hb : y.1.2 with
        | nil =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
            List.tail_cons, List.headD_cons]
          rw [ha, hb] at hy
          simp only [polyEnc, listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at hy ⊢
          exact ⟨by omega, by simp [fPolyAddRevLoop], by simp⟩
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          have hx := natEnc_length_xor_le a b
          rw [ha, hb] at hy
          simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons] at hy ⊢
          exact ⟨by omega, by simp [fPolyAddRevLoop], by simp; omega⟩)

/-- `TM2Spec` adding two MSB-first polynomials over `𝔽₂[x]/(P)`. -/
noncomputable def tmFPolyAdd :
    TM2Spec (pairBitEnc polyEnc polyEnc) polyEnc (fun p => fPolyAdd p.1 p.2) :=
  let mRevA := TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) (tmListRev natEnc 0 rfl)
  let mRevB := TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) (tmListRev natEnc 0 rfl)
  let mInit := TM2Spec.pair (TM2Spec.pair mRevA mRevB) (tmListNil (pairBitEnc polyEnc polyEnc) natEnc)
  let mFull := TM2Spec.comp (TM2Spec.comp mInit tmFPolyAddRevLoop) tmFPolyTrim
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmFPolyAdd :
    HasTS
      (fun p : List ℕ × List ℕ =>
        (p.1.length + p.2.length + 1) * ((polyEnc p.1).length + (polyEnc p.2).length + 1))
      (fun p : List ℕ × List ℕ => (polyEnc p.1).length + (polyEnc p.2).length + 1)
      tmFPolyAdd := by
  let T : List ℕ × List ℕ → ℕ := fun p =>
    (p.1.length + p.2.length + 1) * ((polyEnc p.1).length + (polyEnc p.2).length + 1)
  let L : List ℕ × List ℕ → ℕ := fun p => (polyEnc p.1).length + (polyEnc p.2).length + 1
  have hV : ValidTL (pairBitEnc polyEnc polyEnc) (fun p => T p + (pairBitEnc polyEnc polyEnc p).length + 1)
      (fun p => (pairBitEnc polyEnc polyEnc p).length + 1) := validTL_add_enc _ T
  have hLenc : ∀ p, L p ≤ (pairBitEnc polyEnc polyEnc p).length + 1 := fun p => by
    dsimp only [L]; rw [pairBitEnc_length]; omega
  have hRevA : HasTS (fun p => T p + (pairBitEnc polyEnc polyEnc p).length + 1)
      (fun p => (pairBitEnc polyEnc polyEnc p).length + 1)
      (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) (tmListRev natEnc 0 rfl)) :=
    hasTS_comp_gen hV 1
      (fun p => by
        dsimp only [T, polyEnc]
        have hm := Nat.mul_le_mul (by omega : p.1.length + 1 ≤ p.1.length + p.2.length + 1)
          (by omega : (listBitEnc natEnc p.1).length + 1 ≤ (listBitEnc natEnc p.1).length + (listBitEnc natEnc p.2).length + 1)
        clear * - hm; omega)
      (fun p => by dsimp only [polyEnc]; rw [pairBitEnc_length]; omega)
      (hasTS_of_isLin hV (isLin_fst _ _)) (hasTS_tmListRev natEnc 0 rfl)
  have hRevB : HasTS (fun p => T p + (pairBitEnc polyEnc polyEnc p).length + 1)
      (fun p => (pairBitEnc polyEnc polyEnc p).length + 1)
      (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) (tmListRev natEnc 0 rfl)) :=
    hasTS_comp_gen hV 1
      (fun p => by
        dsimp only [T, polyEnc]
        have hm := Nat.mul_le_mul (by omega : p.2.length + 1 ≤ p.1.length + p.2.length + 1)
          (by omega : (listBitEnc natEnc p.2).length + 1 ≤ (listBitEnc natEnc p.1).length + (listBitEnc natEnc p.2).length + 1)
        clear * - hm; omega)
      (fun p => by dsimp only [polyEnc]; rw [pairBitEnc_length]; omega)
      (hasTS_of_isLin hV (isLin_snd _ _)) (hasTS_tmListRev natEnc 0 rfl)
  have hInit := hasTS_pair hV (hasTS_pair hV hRevA hRevB) (hasTS_of_isLin hV (isLin_tmListNil _ natEnc))
  have hLoop : HasTS
      (fun x : (List ℕ × List ℕ) × List ℕ =>
        (x.1.1.length + x.1.2.length + 1) *
          ((polyEnc x.1.1).length + (polyEnc x.1.2).length + (polyEnc x.2).length + 1))
      (fun x : (List ℕ × List ℕ) × List ℕ =>
        (polyEnc x.1.1).length + (polyEnc x.1.2).length + (polyEnc x.2).length + 1)
      tmFPolyAddRevLoop := by
    unfold tmFPolyAddRevLoop
    refine hasTS_mono 32 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun x => by have := fPolyAddRevLoop_polyEnc_length x.1.1 x.1.2 x.2; omega⟩)
    · intro x
      set S := (polyEnc x.1.1).length + (polyEnc x.1.2).length + (polyEnc x.2).length + 1
      have h3 : (poly3Enc x).length ≤ 4 * S + 6 := by
        dsimp only [poly3Enc, S]; rw [pairBitEnc_length, pairBitEnc_length]; omega
      have hst : 4 * ((polyEnc x.1.1).length + (polyEnc x.1.2).length + (polyEnc x.2).length) + 8 + 1 ≤ 9 * S := by
        dsimp only [S]; omega
      have hmul : (x.1.1.length + x.1.2.length + 1) *
          (4 * ((polyEnc x.1.1).length + (polyEnc x.1.2).length + (polyEnc x.2).length) + 8 + 1) ≤
          9 * ((x.1.1.length + x.1.2.length + 1) * S) := by
        calc _ ≤ (x.1.1.length + x.1.2.length + 1) * (9 * S) := Nat.mul_le_mul_left _ hst
          _ = 9 * ((x.1.1.length + x.1.2.length + 1) * S) := by ring
      have h1 : S ≤ (x.1.1.length + x.1.2.length + 1) * S := Nat.le_mul_of_pos_left S (by omega)
      dsimp only [S] at h3 hmul h1 ⊢; clear * - h3 hmul h1; omega
    · intro x; dsimp only [poly3Enc]; rw [pairBitEnc_length, pairBitEnc_length]; omega
  have hMid := hasTS_comp_gen hV 1
    (fun p => by
      dsimp only [T]
      simp only [List.length_reverse, listBitEnc_reverse_length, polyEnc, listBitEnc,
        List.length_nil, add_zero]
      omega)
    (fun p => by
      dsimp only
      simp only [listBitEnc_reverse_length, polyEnc, listBitEnc, List.length_nil, add_zero]
      rw [pairBitEnc_length]; omega)
    hInit hLoop
  have hFull := hasTS_comp_gen hV 1
    (fun p => by
      dsimp only [T]
      have hlen : (fPolyAddRevLoop p.1.reverse p.2.reverse []).length ≤ p.1.length + p.2.length := by
        rw [fPolyAddRevLoop_length]; simp
      have henc : (polyEnc (fPolyAddRevLoop p.1.reverse p.2.reverse [])).length ≤
          (polyEnc p.1).length + (polyEnc p.2).length := by
        have h := fPolyAddRevLoop_polyEnc_length p.1.reverse p.2.reverse []
        rw [listBitEnc_reverse_length, listBitEnc_reverse_length] at h
        simp only [polyEnc, listBitEnc, List.length_nil] at h; omega
      have hmul := Nat.mul_le_mul (by omega : (fPolyAddRevLoop p.1.reverse p.2.reverse []).length + 1 ≤
          p.1.length + p.2.length + 1) (by omega : (polyEnc (fPolyAddRevLoop p.1.reverse p.2.reverse [])).length + 1 ≤
          (polyEnc p.1).length + (polyEnc p.2).length + 1)
      clear * - hmul; omega)
    (fun p => by
      dsimp only
      have henc : (polyEnc (fPolyAddRevLoop p.1.reverse p.2.reverse [])).length ≤
          (polyEnc p.1).length + (polyEnc p.2).length := by
        have h := fPolyAddRevLoop_polyEnc_length p.1.reverse p.2.reverse []
        rw [listBitEnc_reverse_length, listBitEnc_reverse_length] at h
        simp only [polyEnc, listBitEnc, List.length_nil] at h; omega
      rw [pairBitEnc_length]; omega)
    hMid hasTS_tmFPolyTrim
  unfold tmFPolyAdd
  refine hasTS_mono 6 ?_ ?_ (hasTS_weaken _ hFull)
  · intro p; dsimp only [T]
    have hP : (pairBitEnc polyEnc polyEnc p).length ≤ 2 * ((polyEnc p.1).length + (polyEnc p.2).length) + 2 := by
      rw [pairBitEnc_length]; omega
    have h1 : (polyEnc p.1).length + (polyEnc p.2).length + 1 ≤
        (p.1.length + p.2.length + 1) * ((polyEnc p.1).length + (polyEnc p.2).length + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    clear * - hP h1; omega
  · intro p; rw [pairBitEnc_length]; omega

/-! ### 3.3 Multiplication by `X` (`fPolyShiftX`, `tmFPolyShiftX`) -/

/-- Multiply an MSB-first polynomial by `X` (appending a trailing `0` when nonempty). -/
def fPolyShiftX (f : List ℕ) : List ℕ :=
  if f.isEmpty then [] else (0 :: f.reverse).reverse

lemma fPolyShiftX_eq (f : List ℕ) : fPolyShiftX f = if f.isEmpty then [] else f ++ [0] := by
  unfold fPolyShiftX
  split_ifs <;> simp

lemma fPolyShiftX_length_le (f : List ℕ) : (fPolyShiftX f).length ≤ f.length + 1 := by
  rw [fPolyShiftX_eq]; split_ifs <;> simp

lemma fPolyShiftX_maxBits_le (f : List ℕ) : maxBits (fPolyShiftX f) ≤ maxBits f := by
  rw [fPolyShiftX_eq]; split_ifs
  · simp [maxBits]
  · rw [maxBits_append]; simp [maxBits, natEnc_length_zero]

lemma fPolyShiftX_polyEnc_length_le (f : List ℕ) :
    (polyEnc (fPolyShiftX f)).length ≤ (polyEnc f).length + 2 := by
  rw [fPolyShiftX_eq]; split_ifs
  · simp [polyEnc, listBitEnc]
  · rw [listBitEnc_append_length]
    simp [polyEnc, listBitEnc, doubleBits, natEnc_zero]

lemma polyOfList_fPolyShiftX (P : ℕ) (f : List ℕ) :
    polyOfList P (fPolyShiftX f) = polyOfList P f * Polynomial.X := by
  rw [fPolyShiftX_eq]
  cases f with
  | nil => simp [polyOfList]
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [polyOfList_append]
    simp [polyOfList]

/-- `TM2Spec` multiplying an MSB-first polynomial by `X`. -/
noncomputable def tmFPolyShiftX : TM2Spec polyEnc polyEnc fPolyShiftX :=
  let mShift := TM2Spec.comp
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.const polyEnc natEnc 0) (tmListRev natEnc 0 rfl))
      (tmListCons natEnc))
    (tmListRev natEnc 0 rfl)
  let mRaw := TM2Spec.cond (tmListIsNil natEnc) (tmListNil polyEnc natEnc) mShift
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyShiftX :
    HasTS
      (fun f : List ℕ => (f.length + 1) * ((polyEnc f).length + 1))
      (fun f : List ℕ => (polyEnc f).length + 1)
      tmFPolyShiftX := by
  let T : List ℕ → ℕ := fun f => (f.length + 1) * ((polyEnc f).length + 1)
  let L : List ℕ → ℕ := fun f => (polyEnc f).length + 1
  have hV : ValidTL polyEnc T L := fun f => ⟨le_rfl, Nat.le_mul_of_pos_left _ (by omega)⟩
  have hCons := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV (isLin_const polyEnc natEnc 0)) (hasTS_tmListRev natEnc 0 rfl))
    (isLin_tmListCons natEnc)
  have hShift := hasTS_comp_gen hV 8
    (fun f => by
      dsimp only [T]
      have hlen : (0 :: f.reverse).length = f.length + 1 := by simp
      have henc : (polyEnc (0 :: f.reverse)).length = (polyEnc f).length + 2 := by
        simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons, natEnc_length_zero]
        have := listBitEnc_reverse_length natEnc f
        simp only [listBitEnc_length] at this; omega
      rw [hlen, henc]
      have h1 : f.length + 1 + 1 ≤ 2 * (f.length + 1) := by omega
      have h2 : (polyEnc f).length + 2 + 1 ≤ 3 * ((polyEnc f).length + 1) := by omega
      calc (f.length + 1 + 1) * ((polyEnc f).length + 2 + 1)
          ≤ (2 * (f.length + 1)) * (3 * ((polyEnc f).length + 1)) := Nat.mul_le_mul h1 h2
        _ = 6 * ((f.length + 1) * ((polyEnc f).length + 1)) := by ring
        _ ≤ _ := by omega)
    (fun f => by
      dsimp only [L]
      have henc : (polyEnc (0 :: f.reverse)).length = (polyEnc f).length + 2 := by
        simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons, natEnc_length_zero]
        have := listBitEnc_reverse_length natEnc f
        simp only [listBitEnc_length] at this; omega
      rw [henc]; omega)
    hCons (hasTS_tmListRev natEnc 0 rfl)
  unfold tmFPolyShiftX
  exact hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_tmListIsNil natEnc))
    (hasTS_of_isLin hV (isLin_tmListNil _ _)) hShift)

/-! ### 3.4 Scalar Multiplication (`fPolyScale`, `tmFPolyScale`) -/

/-- Map `x ↦ f2MulMod c x P` over an LSB-first list onto an MSB-first accumulator. -/
def fPolyScaleLoop (c P : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | x :: xs, acc => fPolyScaleLoop c P xs (f2MulMod c x P :: acc)

/-- Scalar multiplication `c * f` in `(𝔽₂[x]/(P))[X]` (returns `[]` if `P = 0`). -/
def fPolyScale (c : ℕ) (f : List ℕ) (P : ℕ) : List ℕ :=
  if P = 0 then [] else fPolyTrim (fPolyScaleLoop c P f.reverse [])

private lemma fPolyScaleLoop_length (c P : ℕ) (xs acc : List ℕ) :
    (fPolyScaleLoop c P xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => simp [fPolyScaleLoop]
  | cons x xs ih => simp [fPolyScaleLoop, ih]; omega

private lemma fPolyScaleLoop_maxBits {c P : ℕ} (hP : P ≠ 0) (xs acc : List ℕ) :
    maxBits (fPolyScaleLoop c P xs acc) ≤ max ((natEnc P).length - 1) (maxBits acc) := by
  induction xs generalizing acc with
  | nil => simp [fPolyScaleLoop]
  | cons x xs ih =>
    simp only [fPolyScaleLoop]
    have h := ih (f2MulMod c x P :: acc)
    have hm : (natEnc (f2MulMod c x P)).length < (natEnc P).length := f2MulMod_length_lt hP
    simp only [maxBits] at h ⊢; omega

private lemma polyOfList_fPolyScaleLoop (c P : ℕ) (xs acc : List ℕ) :
    polyOfList P (fPolyScaleLoop c P xs acc) =
      Polynomial.C (mkF P c) * polyOfList P xs.reverse * Polynomial.X ^ acc.length + polyOfList P acc := by
  induction xs generalizing acc with
  | nil => simp [fPolyScaleLoop]
  | cons x xs ih =>
    rw [fPolyScaleLoop, ih]
    simp only [List.reverse_cons, polyOfList_append, polyOfList_cons, List.length_nil, pow_zero,
      mul_one, polyOfList_nil, add_zero, List.length_cons, mkF_f2MulMod, map_mul]
    rw [pow_succ']; ring

lemma fPolyScale_trimmed (c : ℕ) (f : List ℕ) (P : ℕ) : PolyTrimmed (fPolyScale c f P) := by
  unfold fPolyScale; split_ifs
  · trivial
  · exact fPolyTrim_trimmed _

lemma fPolyScale_length_le (c : ℕ) (f : List ℕ) (P : ℕ) : (fPolyScale c f P).length ≤ f.length := by
  unfold fPolyScale; split_ifs
  · simp
  · refine le_trans (fPolyTrim_length_le _) ?_
    rw [fPolyScaleLoop_length]; simp

lemma fPolyScale_maxBits_lt {c P : ℕ} (hP : P ≠ 0) (f : List ℕ) :
    maxBits (fPolyScale c f P) ≤ (natEnc P).length - 1 := by
  unfold fPolyScale; simp only [hP, ↓reduceIte]
  refine le_trans (fPolyTrim_maxBits_le _) ?_
  have h := fPolyScaleLoop_maxBits (c := c) hP f.reverse []
  simp only [maxBits] at h; omega

lemma fPolyScale_maxBits_le (c : ℕ) (f : List ℕ) (P : ℕ) :
    maxBits (fPolyScale c f P) ≤ (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; simp [fPolyScale, maxBits]
  · exact le_trans (fPolyScale_maxBits_lt hP f) (Nat.sub_le _ _)

lemma fPolyScale_polyEnc_length_le (c : ℕ) (f : List ℕ) (P : ℕ) :
    (polyEnc (fPolyScale c f P)).length ≤ f.length * (2 * (natEnc P).length + 2) := by
  have h1 := polyEnc_length_le_mul_maxBits (fPolyScale c f P)
  have h2 := fPolyScale_length_le c f P
  have h3 := fPolyScale_maxBits_le c f P
  exact le_trans h1 (Nat.mul_le_mul h2 (by omega))

lemma polyOfList_fPolyScale {P : ℕ} (hP : P ≠ 0) (c : ℕ) (f : List ℕ) :
    polyOfList P (fPolyScale c f P) = Polynomial.C (mkF P c) * polyOfList P f := by
  unfold fPolyScale; simp only [hP, ↓reduceIte]
  rw [polyOfList_fPolyTrim, polyOfList_fPolyScaleLoop]
  simp

private abbrev scaleStateEnc : (ℕ × ℕ) × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

private def fPolyScaleStepFn (x : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    ((ℕ × ℕ) × (List ℕ × List ℕ)) ⊕ List ℕ :=
  if decide (x.1.2 = 0) then .inr []
  else if x.2.1.isEmpty then .inr x.2.2
  else .inl ((x.1.1, x.1.2), (x.2.1.tail, f2MulMod x.1.1 (x.2.1.headD 0) x.1.2 :: x.2.2))

private noncomputable def tmFPolyScaleStep :
    TM2Spec scaleStateEnc (sumBitEnc scaleStateEnc polyEnc) fPolyScaleStepFn :=
  let mC := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)
  let mXs := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  let mAcc := TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  let mHead := TM2Spec.comp mXs (tmListHeadD natEnc 0 rfl)
  let mTail := TM2Spec.comp mXs (tmListTail natEnc 0 rfl)
  let mMul := TM2Spec.comp (TM2Spec.pair mC (TM2Spec.pair mHead mP)) tmF2MulMod
  let mCons := TM2Spec.comp (TM2Spec.pair mMul mAcc) (tmListCons natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.pair mTail mCons))
    (tmInl scaleStateEnc polyEnc)
  let mRaw := TM2Spec.cond (TM2Spec.comp mP tmIsZero)
    (TM2Spec.comp (tmListNil scaleStateEnc natEnc) (tmInr scaleStateEnc polyEnc))
    (TM2Spec.cond (TM2Spec.comp mXs (tmListIsNil natEnc))
      (TM2Spec.comp mAcc (tmInr scaleStateEnc polyEnc)) mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyScaleStep :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        ((natEnc x.1.1).length + maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2 +
          (scaleStateEnc x).length + 1)
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) => (scaleStateEnc x).length + 1)
      tmFPolyScaleStep := by
  let F : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    ((natEnc x.1.1).length + maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2
  have hV := validTL_add_enc scaleStateEnc F
  have hC : IsLin (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc)) :=
    isLin_comp (isLin_fst _ _) (isLin_fst _ _)
  have hP : IsLin (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc)) :=
    isLin_comp (isLin_fst _ _) (isLin_snd _ _)
  have hXs : IsLin (TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)) :=
    isLin_comp (isLin_snd _ _) (isLin_fst _ _)
  have hAcc : IsLin (TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)) :=
    isLin_comp (isLin_snd _ _) (isLin_snd _ _)
  have hHead := isLin_comp hXs (isLin_tmListHeadD natEnc 0 rfl)
  have hMul : HasTS (fun x => F x + (scaleStateEnc x).length + 1) (fun x => (scaleStateEnc x).length + 1)
      (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst natEnc natEnc))
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc))
            (tmListHeadD natEnc 0 rfl))
          (TM2Spec.comp (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd natEnc natEnc))))
        tmF2MulMod) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [F]
        have hhd : (natEnc (x.2.1.headD 0)).length ≤ maxBits x.2.1 := by
          cases h : x.2.1 with
          | nil => simp [natEnc_length_zero]
          | cons a as => simp [maxBits]
        have hsq : ((natEnc x.1.1).length + (natEnc (x.2.1.headD 0)).length + (natEnc x.1.2).length + 1) ^ 2 ≤
            ((natEnc x.1.1).length + maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        clear * - hsq; omega)
      (fun x => by
        dsimp only [scaleStateEnc]
        have hhd : (natEnc (x.2.1.headD 0)).length ≤ (polyEnc x.2.1).length := by
          cases h : x.2.1 with
          | nil => simp [natEnc_length_zero]
          | cons a as => simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons, List.headD_cons]; omega
        rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]; omega)
      (hasTS_of_isLin hV (isLin_pair hC (isLin_pair hHead hP)))
      hasTS_tmF2MulMod
  have hCons := hasTS_comp_lin hV (hasTS_pair hV hMul (hasTS_of_isLin hV hAcc)) (isLin_tmListCons natEnc)
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV (isLin_fst _ _))
      (hasTS_pair hV (hasTS_of_isLin hV (isLin_comp hXs (isLin_tmListTail natEnc 0 rfl))) hCons))
    (isLin_inl scaleStateEnc polyEnc)
  unfold tmFPolyScaleStep
  exact hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero))
    (hasTS_of_isLin hV (isLin_comp (isLin_tmListNil _ _) (isLin_inr _ _)))
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hXs (isLin_tmListIsNil natEnc)))
      (hasTS_of_isLin hV (isLin_comp hAcc (isLin_inr _ _))) hNext))

private noncomputable def tmFPolyScaleLoop :
    TM2Spec scaleStateEnc polyEnc
      (fun x => if x.1.2 = 0 then [] else fPolyScaleLoop x.1.1 x.1.2 x.2.1 x.2.2) :=
  let W : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    4 * (natEnc x.1.1).length + 2 * (natEnc x.1.2).length +
      2 * (polyEnc x.2.1).length + (polyEnc x.2.2).length +
      x.2.1.length * (2 * (natEnc x.1.2).length + 2) + 12
  let Tmax : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    ((natEnc x.1.1).length + maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2 + W x + 1
  tmLoopTS (fun x => if x.1.2 = 0 then [] else fPolyScaleLoop x.1.1 x.1.2 x.2.1 x.2.2)
    tmFPolyScaleStep hasTS_tmFPolyScaleStep
    (fun x₀ y => y.1 = x₀.1 ∧
      maxBits y.2.1 ≤ maxBits x₀.2.1 ∧
      (polyEnc y.2.1).length ≤ (polyEnc x₀.2.1).length ∧
      (polyEnc y.2.2).length + y.2.1.length * (2 * (natEnc x₀.1.2).length + 2) ≤
        (polyEnc x₀.2.2).length + x₀.2.1.length * (2 * (natEnc x₀.1.2).length + 2))
    (fun y => y.2.1.length) (fun x₀ => x₀.2.1.length + 1) Tmax W
    (fun _ => ⟨rfl, le_rfl, le_rfl, le_rfl⟩) (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hmb, hxs, hacc⟩
      have hyC : y.1.1 = x₀.1.1 := congrArg Prod.fst hy1
      have hyP : y.1.2 = x₀.1.2 := congrArg Prod.snd hy1
      have hlen : (scaleStateEnc y).length + 1 ≤ W x₀ := by
        dsimp only [scaleStateEnc, W]
        rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, hyC, hyP]; omega
      have hsq : ((natEnc y.1.1).length + maxBits y.2.1 + (natEnc y.1.2).length + 1) ^ 2 ≤
          ((natEnc x₀.1.1).length + maxBits x₀.2.1 + (natEnc x₀.1.2).length + 1) ^ 2 := by
        rw [hyC, hyP]; exact Nat.pow_le_pow_left (by omega) 2
      refine ⟨by dsimp only [Tmax]; omega, hlen, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fPolyScaleStepFn]
      by_cases hP0 : y.1.2 = 0
      · simp [hP0]
      · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hys : y.2.1 with
        | nil => simp [fPolyScaleLoop]
        | cons a as =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          have hm : (natEnc (f2MulMod y.1.1 a y.1.2)).length < (natEnc y.1.2).length := f2MulMod_length_lt hP0
          rw [hys] at hmb hxs hacc
          have hmb' : maxBits as ≤ maxBits x₀.2.1 := by simp only [maxBits] at hmb; omega
          have hxs' : (polyEnc as).length ≤ (polyEnc x₀.2.1).length := by
            have hcons : (polyEnc (a :: as)).length = 2 * (natEnc a).length + 2 + (polyEnc as).length := by
              simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons]
            omega
          have hacc' : (polyEnc (f2MulMod y.1.1 a y.1.2 :: y.2.2)).length +
              as.length * (2 * (natEnc x₀.1.2).length + 2) ≤
              (polyEnc x₀.2.2).length + x₀.2.1.length * (2 * (natEnc x₀.1.2).length + 2) := by
            have hcons : (polyEnc (f2MulMod y.1.1 a y.1.2 :: y.2.2)).length =
                2 * (natEnc (f2MulMod y.1.1 a y.1.2)).length + 2 + (polyEnc y.2.2).length := by
              simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons]
            have hstep_mul : (as.length + 1) * (2 * (natEnc x₀.1.2).length + 2) =
                as.length * (2 * (natEnc x₀.1.2).length + 2) + (2 * (natEnc x₀.1.2).length + 2) := by ring
            simp only [List.length_cons] at hacc
            rw [hyP] at hm
            rw [hcons, hyP]; clear * - hacc hstep_mul hm; omega
          refine ⟨⟨hy1, hmb', hxs', hacc'⟩, ?_, by simp⟩
          simp only [hP0, ↓reduceIte, fPolyScaleLoop])

/-- `TM2Spec` for scalar multiplication `((c, P), f) ↦ fPolyScale c f P`. -/
noncomputable def tmFPolyScale :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun x => fPolyScale x.1.1 x.2 x.1.2) :=
  let mRev := TM2Spec.comp (TM2Spec.snd nat2Enc polyEnc) (tmListRev natEnc 0 rfl)
  let mInit := TM2Spec.pair (TM2Spec.fst nat2Enc polyEnc)
    (TM2Spec.pair mRev (tmListNil (pairBitEnc nat2Enc polyEnc) natEnc))
  let mFull := TM2Spec.comp (TM2Spec.comp mInit tmFPolyScaleLoop) tmFPolyTrim
  mFull.weaken
    (fun x => by dsimp only [fPolyScale, mFull, mInit, mRev]; by_cases hP : x.1.2 = 0 <;> simp [hP, fPolyTrim])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyScale :
    HasTS
      (fun x : (ℕ × ℕ) × List ℕ =>
        (x.2.length + 1) *
          (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
            x.2.length * ((natEnc x.1.2).length + 1) + 1))
      (fun x : (ℕ × ℕ) × List ℕ =>
        (natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
          x.2.length * ((natEnc x.1.2).length + 1) + 1)
      tmFPolyScale := by
  let L : (ℕ × ℕ) × List ℕ → ℕ := fun x =>
    (natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
      x.2.length * ((natEnc x.1.2).length + 1) + 1
  let T : (ℕ × ℕ) × List ℕ → ℕ := fun x =>
    (x.2.length + 1) * (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 + L x)
  have hV : ValidTL (pairBitEnc nat2Enc polyEnc)
      (fun x => T x + (pairBitEnc nat2Enc polyEnc x).length + 1)
      (fun x => L x + (pairBitEnc nat2Enc polyEnc x).length + 1) := fun x => by
    dsimp only [T, L]
    have h1 : L x ≤ (x.2.length + 1) * (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 + L x) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨by omega, by dsimp only [L] at h1 ⊢; clear * - h1; omega⟩
  have hRev := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, L, polyEnc]
      have h1 : (listBitEnc natEnc x.2).length + 1 ≤ ((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
          ((natEnc x.1.1).length + (natEnc x.1.2).length + (listBitEnc natEnc x.2).length +
            x.2.length * ((natEnc x.1.2).length + 1) + 1) := by omega
      have h2 := Nat.mul_le_mul_left (x.2.length + 1) h1
      clear * - h2; omega)
    (fun x => by dsimp only [L, polyEnc]; omega)
    (hasTS_of_isLin hV (isLin_snd _ _)) (hasTS_tmListRev natEnc 0 rfl)
  have hInit := hasTS_pair hV (hasTS_of_isLin hV (isLin_fst _ _))
    (hasTS_pair hV hRev (hasTS_of_isLin hV (isLin_tmListNil _ natEnc)))
  have hLoop : HasTS
      (fun y : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        (y.2.1.length + 1) *
          (((natEnc y.1.1).length + maxBits y.2.1 + (natEnc y.1.2).length + 1) ^ 2 +
            (natEnc y.1.1).length + (natEnc y.1.2).length +
            (polyEnc y.2.1).length + (polyEnc y.2.2).length +
            y.2.1.length * ((natEnc y.1.2).length + 1) + 1))
      (fun y : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        (natEnc y.1.1).length + (natEnc y.1.2).length +
          (polyEnc y.2.1).length + (polyEnc y.2.2).length +
          y.2.1.length * ((natEnc y.1.2).length + 1) + 1)
      tmFPolyScaleLoop := by
    unfold tmFPolyScaleLoop
    refine hasTS_mono 36 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨2, fun y => by
        split_ifs with hP
        · simp [polyEnc, listBitEnc]
        · have h1 := polyEnc_length_le_mul_maxBits (fPolyScaleLoop y.1.1 y.1.2 y.2.1 y.2.2)
          have hlen := fPolyScaleLoop_length y.1.1 y.1.2 y.2.1 y.2.2
          have hmb := fPolyScaleLoop_maxBits (c := y.1.1) hP y.2.1 y.2.2
          have hP1 : ∀ (l1 l2 : List ℕ), (polyEnc (fPolyScaleLoop y.1.1 y.1.2 l1 l2)).length ≤
              (polyEnc l2).length + l1.length * (2 * (natEnc y.1.2).length + 2) := by
            intro l1
            induction l1 with
            | nil => intro l2; simp [fPolyScaleLoop]
            | cons a as ih =>
              intro l2
              simp only [fPolyScaleLoop, List.length_cons]
              have hr := ih (f2MulMod y.1.1 a y.1.2 :: l2)
              have hm : (natEnc (f2MulMod y.1.1 a y.1.2)).length < (natEnc y.1.2).length := f2MulMod_length_lt hP
              have hcons : (polyEnc (f2MulMod y.1.1 a y.1.2 :: l2)).length =
                  2 * (natEnc (f2MulMod y.1.1 a y.1.2)).length + 2 + (polyEnc l2).length := by
                simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons]
              have hmul : (as.length + 1) * (2 * (natEnc y.1.2).length + 2) =
                  as.length * (2 * (natEnc y.1.2).length + 2) + (2 * (natEnc y.1.2).length + 2) := by ring
              rw [hcons] at hr; clear * - hr hm hmul; omega
          have hP1' := hP1 y.2.1 y.2.2
          clear * - hP1'; omega⟩)
    · intro y
      set S := (natEnc y.1.1).length + (natEnc y.1.2).length + (polyEnc y.2.1).length +
        (polyEnc y.2.2).length + y.2.1.length * ((natEnc y.1.2).length + 1) + 1
      set Q := ((natEnc y.1.1).length + maxBits y.2.1 + (natEnc y.1.2).length + 1) ^ 2
      have hmul2 : y.2.1.length * (2 * (natEnc y.1.2).length + 2) =
          2 * (y.2.1.length * ((natEnc y.1.2).length + 1)) := by ring
      have hW : 4 * (natEnc y.1.1).length + 2 * (natEnc y.1.2).length + 2 * (polyEnc y.2.1).length +
          (polyEnc y.2.2).length + y.2.1.length * (2 * (natEnc y.1.2).length + 2) + 12 ≤ 12 * S := by
        dsimp only [S]; rw [hmul2]; omega
      have hEnc : (scaleStateEnc y).length ≤ 8 * S := by
        dsimp only [scaleStateEnc, S]; rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]; omega
      have hSt : Q + (4 * (natEnc y.1.1).length + 2 * (natEnc y.1.2).length + 2 * (polyEnc y.2.1).length +
          (polyEnc y.2.2).length + y.2.1.length * (2 * (natEnc y.1.2).length + 2) + 12) + 1 + 1 ≤
          14 * (Q + S) := by dsimp only [S] at hW ⊢; clear * - hW; omega
      have hProd : (y.2.1.length + 1) * (Q + (4 * (natEnc y.1.1).length + 2 * (natEnc y.1.2).length +
          2 * (polyEnc y.2.1).length + (polyEnc y.2.2).length +
          y.2.1.length * (2 * (natEnc y.1.2).length + 2) + 12) + 1 + 1) ≤
          14 * ((y.2.1.length + 1) * (Q + S)) := by
        calc _ ≤ (y.2.1.length + 1) * (14 * (Q + S)) := Nat.mul_le_mul_left _ hSt
          _ = 14 * ((y.2.1.length + 1) * (Q + S)) := by ring
      have hS1 : S ≤ (y.2.1.length + 1) * (Q + S) :=
        le_trans (Nat.le_add_left S Q) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [Q, S] at hW hEnc hProd hS1 ⊢
      have hrew : ((natEnc y.1.1).length + maxBits y.2.1 + (natEnc y.1.2).length + 1) ^ 2 +
          ((natEnc y.1.1).length + (natEnc y.1.2).length + (polyEnc y.2.1).length +
            (polyEnc y.2.2).length + y.2.1.length * ((natEnc y.1.2).length + 1) + 1) =
          ((natEnc y.1.1).length + maxBits y.2.1 + (natEnc y.1.2).length + 1) ^ 2 +
            (natEnc y.1.1).length + (natEnc y.1.2).length + (polyEnc y.2.1).length +
            (polyEnc y.2.2).length + y.2.1.length * ((natEnc y.1.2).length + 1) + 1 := by omega
      rw [← hrew]; clear * - hW hEnc hProd hS1; omega
    · intro y; dsimp only [scaleStateEnc]
      have hmul2 : y.2.1.length * (2 * (natEnc y.1.2).length + 2) =
          2 * (y.2.1.length * ((natEnc y.1.2).length + 1)) := by ring
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, hmul2]; omega
  have hMid := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, L]
      simp only [List.length_reverse, maxBits_reverse, listBitEnc_reverse_length, polyEnc,
        listBitEnc, List.length_nil, add_zero]
      have hrew : ((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
          (natEnc x.1.1).length + (natEnc x.1.2).length + (listBitEnc natEnc x.2).length +
          x.2.length * ((natEnc x.1.2).length + 1) + 1 =
          ((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
          ((natEnc x.1.1).length + (natEnc x.1.2).length + (listBitEnc natEnc x.2).length +
            x.2.length * ((natEnc x.1.2).length + 1) + 1) := by omega
      rw [hrew]; omega)
    (fun x => by
      dsimp only [L]
      simp only [List.length_reverse, listBitEnc_reverse_length, polyEnc, listBitEnc,
        List.length_nil, add_zero]
      omega)
    hInit hLoop
  have hFull := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, L]
      split_ifs with hP
      · simp [polyEnc, listBitEnc]; omega
      · have hlen : (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse []).length = x.2.length := by
          rw [fPolyScaleLoop_length]; simp
        have henc : (polyEnc (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse [])).length ≤
            2 * (x.2.length * ((natEnc x.1.2).length + 1)) := by
          have h1 := polyEnc_length_le_mul_maxBits (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse [])
          have hmb := fPolyScaleLoop_maxBits (c := x.1.1) hP x.2.reverse []
          simp only [maxBits] at hmb
          rw [hlen] at h1
          have h2 : 2 * maxBits (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse []) + 2 ≤
              2 * ((natEnc x.1.2).length + 1) := by omega
          calc _ ≤ x.2.length * (2 * ((natEnc x.1.2).length + 1)) := le_trans h1 (Nat.mul_le_mul_left _ h2)
            _ = 2 * (x.2.length * ((natEnc x.1.2).length + 1)) := by ring
        rw [hlen]
        have hstep : (polyEnc (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse [])).length + 1 ≤
            2 * (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
              ((natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
                x.2.length * ((natEnc x.1.2).length + 1) + 1)) := by clear * - henc; omega
        have hmul := Nat.mul_le_mul_left (x.2.length + 1) hstep
        have hring : (x.2.length + 1) * (2 * (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
              ((natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
                x.2.length * ((natEnc x.1.2).length + 1) + 1))) =
            2 * ((x.2.length + 1) * (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
              ((natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
                x.2.length * ((natEnc x.1.2).length + 1) + 1))) := by ring
        rw [hring] at hmul; clear * - hmul; omega)
    (fun x => by
      dsimp only [L]
      split_ifs with hP
      · simp [polyEnc, listBitEnc]; omega
      · have hlen : (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse []).length = x.2.length := by
          rw [fPolyScaleLoop_length]; simp
        have henc : (polyEnc (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse [])).length ≤
            2 * (x.2.length * ((natEnc x.1.2).length + 1)) := by
          have h1 := polyEnc_length_le_mul_maxBits (fPolyScaleLoop x.1.1 x.1.2 x.2.reverse [])
          have hmb := fPolyScaleLoop_maxBits (c := x.1.1) hP x.2.reverse []
          simp only [maxBits] at hmb; rw [hlen] at h1
          calc _ ≤ x.2.length * (2 * ((natEnc x.1.2).length + 1)) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
            _ = 2 * (x.2.length * ((natEnc x.1.2).length + 1)) := by ring
        clear * - henc; omega)
    hMid hasTS_tmFPolyTrim
  unfold tmFPolyScale
  refine hasTS_mono 8 ?_ ?_ (hasTS_weaken _ hFull)
  · intro x; dsimp only [T, L]
    have hEnc : (pairBitEnc nat2Enc polyEnc x).length ≤
        4 * ((natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length + 1) + 2 := by
      rw [pairBitEnc_length, nat2Enc_len]; omega
    have h1 : (natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
        x.2.length * ((natEnc x.1.2).length + 1) + 1 ≤
        (x.2.length + 1) * (((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
          ((natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
            x.2.length * ((natEnc x.1.2).length + 1) + 1)) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have hrew : ((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
        ((natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
          x.2.length * ((natEnc x.1.2).length + 1) + 1) =
        ((natEnc x.1.1).length + maxBits x.2 + (natEnc x.1.2).length + 1) ^ 2 +
          (natEnc x.1.1).length + (natEnc x.1.2).length + (polyEnc x.2).length +
          x.2.length * ((natEnc x.1.2).length + 1) + 1 := by omega
    rw [← hrew]; clear * - hEnc h1; omega
  · intro x; dsimp only [L]; rw [pairBitEnc_length, nat2Enc_len]; omega

/-! ### 3.5 Polynomial Multiplication (`fPolyMul`, `tmFPolyMul`) -/

/-- Horner-style polynomial multiplication loop over `𝔽₂[x]/(P)` (MSB-first). -/
def fPolyMulLoop (b : List ℕ) (P : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | c :: cs, acc => fPolyMulLoop b P cs (fPolyAdd (fPolyShiftX acc) (fPolyScale c b P))

/-- Multiplication of two MSB-first polynomials over `𝔽₂[x]/(P)` (returns `[]` if `P = 0`). -/
def fPolyMul (a b : List ℕ) (P : ℕ) : List ℕ :=
  if P = 0 then [] else fPolyMulLoop b P a []

private lemma fPolyMulLoop_trimmed (b : List ℕ) (P : ℕ) (a acc : List ℕ) (hacc : PolyTrimmed acc) :
    PolyTrimmed (fPolyMulLoop b P a acc) := by
  induction a generalizing acc with
  | nil => exact hacc
  | cons c cs ih => exact ih _ (fPolyAdd_trimmed _ _)

private lemma fPolyMulLoop_length_le (b : List ℕ) (P : ℕ) (a acc : List ℕ) :
    (fPolyMulLoop b P a acc).length ≤
      if a = [] then acc.length else max (acc.length + a.length) (b.length + a.length - 1) := by
  induction a generalizing acc with
  | nil => simp [fPolyMulLoop]
  | cons c cs ih =>
    simp only [fPolyMulLoop, List.cons_ne_nil, ↓reduceIte, List.length_cons]
    have hstep : (fPolyAdd (fPolyShiftX acc) (fPolyScale c b P)).length ≤
        max (acc.length + 1) b.length := by
      have h1 := fPolyAdd_length_le (fPolyShiftX acc) (fPolyScale c b P)
      have h2 := fPolyShiftX_length_le acc
      have h3 := fPolyScale_length_le c b P
      omega
    have hih := ih (fPolyAdd (fPolyShiftX acc) (fPolyScale c b P))
    cases cs with
    | nil => simp only [↓reduceIte, List.length_nil] at hih ⊢; omega
    | cons c' cs' =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons] at hih ⊢; omega

private lemma fPolyMulLoop_maxBits_le (b : List ℕ) (P : ℕ) (a acc : List ℕ) :
    maxBits (fPolyMulLoop b P a acc) ≤ max (maxBits acc) (natEnc P).length := by
  induction a generalizing acc with
  | nil => simp [fPolyMulLoop]
  | cons c cs ih =>
    simp only [fPolyMulLoop]
    have hstep : maxBits (fPolyAdd (fPolyShiftX acc) (fPolyScale c b P)) ≤
        max (maxBits acc) (natEnc P).length := by
      have h1 := fPolyAdd_maxBits_le (fPolyShiftX acc) (fPolyScale c b P)
      have h2 := fPolyShiftX_maxBits_le acc
      have h3 := fPolyScale_maxBits_le c b P
      omega
    have hih := ih (fPolyAdd (fPolyShiftX acc) (fPolyScale c b P))
    omega

private lemma fPolyMulLoop_maxBits_lt {b : List ℕ} {P : ℕ} (hP : P ≠ 0) (a acc : List ℕ)
    (hacc : maxBits acc ≤ (natEnc P).length - 1) :
    maxBits (fPolyMulLoop b P a acc) ≤ (natEnc P).length - 1 := by
  induction a generalizing acc with
  | nil => exact hacc
  | cons c cs ih =>
    refine ih _ ?_
    have h1 := fPolyAdd_maxBits_le (fPolyShiftX acc) (fPolyScale c b P)
    have h2 := fPolyShiftX_maxBits_le acc
    have h3 := fPolyScale_maxBits_lt (c := c) hP b
    omega

private lemma polyOfList_fPolyMulLoop {P : ℕ} (hP : P ≠ 0) (b a acc : List ℕ) :
    polyOfList P (fPolyMulLoop b P a acc) =
      polyOfList P acc * Polynomial.X ^ a.length + polyOfList P a * polyOfList P b := by
  induction a generalizing acc with
  | nil => simp [fPolyMulLoop]
  | cons c cs ih =>
    rw [fPolyMulLoop, ih, polyOfList_fPolyAdd, polyOfList_fPolyShiftX, polyOfList_fPolyScale hP,
      polyOfList_cons, List.length_cons, pow_succ']
    ring

lemma fPolyMul_trimmed (a b : List ℕ) (P : ℕ) : PolyTrimmed (fPolyMul a b P) := by
  unfold fPolyMul; split_ifs
  · trivial
  · exact fPolyMulLoop_trimmed b P a [] trivial

lemma fPolyMul_length_le (a b : List ℕ) (P : ℕ) : (fPolyMul a b P).length ≤ a.length + b.length := by
  unfold fPolyMul; split_ifs
  · simp
  · have h := fPolyMulLoop_length_le b P a []
    by_cases ha : a = []
    · simp only [ha, ↓reduceIte, List.length_nil] at h ⊢; omega
    · simp only [ha, ↓reduceIte, List.length_nil, zero_add] at h ⊢; omega

lemma fPolyMul_length_le_sub_one (a b : List ℕ) (P : ℕ) (ha : a ≠ []) (hb : b ≠ []) :
    (fPolyMul a b P).length ≤ a.length + b.length - 1 := by
  unfold fPolyMul; split_ifs
  · simp
  · have h := fPolyMulLoop_length_le b P a []
    simp only [ha, ↓reduceIte, List.length_nil, zero_add] at h
    have hb1 : 1 ≤ b.length := List.length_pos_iff.mpr hb
    omega

lemma fPolyMul_maxBits_le (a b : List ℕ) (P : ℕ) : maxBits (fPolyMul a b P) ≤ (natEnc P).length := by
  unfold fPolyMul; split_ifs
  · simp [maxBits]
  · have h := fPolyMulLoop_maxBits_le b P a []
    simp only [maxBits] at h; omega

lemma fPolyMul_maxBits_lt {P : ℕ} (hP : P ≠ 0) (a b : List ℕ) :
    maxBits (fPolyMul a b P) ≤ (natEnc P).length - 1 := by
  unfold fPolyMul; simp only [hP, ↓reduceIte]
  exact fPolyMulLoop_maxBits_lt hP a [] (by simp [maxBits])

lemma polyOfList_fPolyMul {P : ℕ} (hP : P ≠ 0) (a b : List ℕ) :
    polyOfList P (fPolyMul a b P) = polyOfList P a * polyOfList P b := by
  unfold fPolyMul; simp only [hP, ↓reduceIte]
  rw [polyOfList_fPolyMulLoop hP]; simp

private abbrev mulStateEnc : (ℕ × List ℕ) × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc)

private def fPolyMulStepFn (x : (ℕ × List ℕ) × (List ℕ × List ℕ)) :
    ((ℕ × List ℕ) × (List ℕ × List ℕ)) ⊕ List ℕ :=
  if decide (x.1.1 = 0) then .inr []
  else if x.2.1.isEmpty then .inr x.2.2
  else
    let acc' := fPolyAdd (fPolyShiftX x.2.2) (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1)
    .inl ((x.1.1, x.1.2), (x.2.1.tail, acc'))

private noncomputable def tmFPolyMulStep :
    TM2Spec mulStateEnc (sumBitEnc mulStateEnc polyEnc) fPolyMulStepFn :=
  let mL := TM2Spec.fst (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  let mR := TM2Spec.snd (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc)
  let mP := TM2Spec.comp mL (TM2Spec.fst natEnc polyEnc)
  let mB := TM2Spec.comp mL (TM2Spec.snd natEnc polyEnc)
  let mA := TM2Spec.comp mR (TM2Spec.fst polyEnc polyEnc)
  let mAcc := TM2Spec.comp mR (TM2Spec.snd polyEnc polyEnc)
  let mHead := TM2Spec.comp mA (tmListHeadD natEnc 0 rfl)
  let mTail := TM2Spec.comp mA (tmListTail natEnc 0 rfl)
  let mShift := TM2Spec.comp mAcc tmFPolyShiftX
  let mScale := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mHead mP) mB) tmFPolyScale
  let mAcc' := TM2Spec.comp (TM2Spec.pair mShift mScale) tmFPolyAdd
  let mNext := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mTail mAcc')) (tmInl mulStateEnc polyEnc)
  let mRaw := TM2Spec.cond (TM2Spec.comp mP tmIsZero)
    (TM2Spec.comp (tmListNil mulStateEnc natEnc) (tmInr mulStateEnc polyEnc))
    (TM2Spec.cond (TM2Spec.comp mA (tmListIsNil natEnc))
      (TM2Spec.comp mAcc (tmInr mulStateEnc polyEnc)) mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyMulStep :
    HasTS
      (fun x : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
        let D := x.1.2.length + x.2.1.length + x.2.2.length + 1
        let M := maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1
        D * M ^ 2 + D ^ 2 * M)
      (fun x : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
        let D := x.1.2.length + x.2.1.length + x.2.2.length + 1
        let M := maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1
        D * M)
      tmFPolyMulStep := by
  let D : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    x.1.2.length + x.2.1.length + x.2.2.length + 1
  let M : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1
  let T : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x ^ 2 + D x ^ 2 * M x
  let L : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x
  have hEncDM : ∀ x, (mulStateEnc x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [mulStateEnc, L, D, M]
    have hb := polyEnc_length_le_mul_maxBits x.1.2
    have ha := polyEnc_length_le_mul_maxBits x.2.1
    have hacc := polyEnc_length_le_mul_maxBits x.2.2
    have hb' : (polyEnc x.1.2).length ≤ 2 * (x.1.2.length * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1)) := by
      have : 2 * maxBits x.1.2 + 2 ≤ 2 * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) := by omega
      calc _ ≤ x.1.2.length * (2 * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1)) := le_trans hb (Nat.mul_le_mul_left _ this)
        _ = _ := by ring
    have ha' : (polyEnc x.2.1).length ≤ 2 * (x.2.1.length * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1)) := by
      have : 2 * maxBits x.2.1 + 2 ≤ 2 * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) := by omega
      calc _ ≤ x.2.1.length * (2 * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1)) := le_trans ha (Nat.mul_le_mul_left _ this)
        _ = _ := by ring
    have hacc' : (polyEnc x.2.2).length ≤ 2 * (x.2.2.length * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1)) := by
      have : 2 * maxBits x.2.2 + 2 ≤ 2 * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) := by omega
      calc _ ≤ x.2.2.length * (2 * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1)) := le_trans hacc (Nat.mul_le_mul_left _ this)
        _ = _ := by ring
    have hsum : (x.1.2.length + x.2.1.length + x.2.2.length + 1) *
        (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) =
        x.1.2.length * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) +
        x.2.1.length * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) +
        x.2.2.length * (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) +
        (maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1) := by ring
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
    clear * - hb' ha' hacc' hsum; omega
  have hV : ValidTL mulStateEnc (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x * M x ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [M]; nlinarith)
    omega
  have hL_lin : IsLin (TM2Spec.fst (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc)) := isLin_fst _ _
  have hR_lin : IsLin (TM2Spec.snd (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc)) := isLin_snd _ _
  have hP := isLin_comp hL_lin (isLin_fst natEnc polyEnc)
  have hB := isLin_comp hL_lin (isLin_snd natEnc polyEnc)
  have hA := isLin_comp hR_lin (isLin_fst polyEnc polyEnc)
  have hAcc := isLin_comp hR_lin (isLin_snd polyEnc polyEnc)
  have hHead := isLin_comp hA (isLin_tmListHeadD natEnc 0 rfl)
  have hTail := isLin_comp hA (isLin_tmListTail natEnc 0 rfl)
  have hShift : HasTS (fun x => 20 * T x) (fun x => 20 * L x)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc))
        (TM2Spec.snd polyEnc polyEnc)) tmFPolyShiftX) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [T, D, M]
        have h1 : (polyEnc x.2.2).length + 1 ≤ 3 * (D x * M x) := by
          have := polyEnc_length_le_mul_maxBits x.2.2
          have hle : 2 * maxBits x.2.2 + 2 ≤ 2 * M x := by dsimp only [M]; omega
          have hm : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
            calc _ ≤ x.2.2.length * (2 * M x) := le_trans this (Nat.mul_le_mul_left _ hle)
              _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
              _ = 2 * (D x * M x) := by ring
          have h1DM : 1 ≤ D x * M x := by dsimp only [D, M]; nlinarith
          clear * - hm h1DM; omega
        have hmul : (x.2.2.length + 1) * ((polyEnc x.2.2).length + 1) ≤ 3 * (D x ^ 2 * M x) := by
          calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) h1
            _ = 3 * (D x ^ 2 * M x) := by ring
        dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
      (fun x => by
        have h1 := hEncDM x
        dsimp only [mulStateEnc] at h1
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length] at h1
        clear * - h1; omega)
      (hasTS_of_isLin hV hAcc) hasTS_tmFPolyShiftX
  have hScale : HasTS (fun x => 20 * T x) (fun x => 20 * L x)
      (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc))
            (TM2Spec.fst polyEnc polyEnc)) (tmListHeadD natEnc 0 rfl))
          (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc))
            (TM2Spec.fst natEnc polyEnc)))
        (TM2Spec.comp (TM2Spec.fst (pairBitEnc natEnc polyEnc) (pairBitEnc polyEnc polyEnc))
          (TM2Spec.snd natEnc polyEnc))) tmFPolyScale) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [T, D, M]
        have hhd : (natEnc (x.2.1.headD 0)).length ≤ maxBits x.2.1 := by
          cases x.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
        have hsq : ((natEnc (x.2.1.headD 0)).length + maxBits x.1.2 + (natEnc x.1.1).length + 1) ^ 2 ≤ M x ^ 2 :=
          Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
        have hbL : (polyEnc x.1.2).length ≤ 2 * (D x * M x) := by
          have := polyEnc_length_le_mul_maxBits x.1.2
          calc _ ≤ x.1.2.length * (2 * M x) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have hbmul : x.1.2.length * ((natEnc x.1.1).length + 1) ≤ D x * M x :=
          Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
        have hM_le : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
        have hstep : ((natEnc (x.2.1.headD 0)).length + maxBits x.1.2 + (natEnc x.1.1).length + 1) ^ 2 +
            (natEnc (x.2.1.headD 0)).length + (natEnc x.1.1).length + (polyEnc x.1.2).length +
            x.1.2.length * ((natEnc x.1.1).length + 1) + 1 ≤ M x ^ 2 + 5 * (D x * M x) := by
          have hMpart : (natEnc (x.2.1.headD 0)).length + (natEnc x.1.1).length + 1 ≤ M x := by
            dsimp only [M]; omega
          clear * - hsq hbL hbmul hM_le hMpart; omega
        have hmul : (x.1.2.length + 1) *
            (((natEnc (x.2.1.headD 0)).length + maxBits x.1.2 + (natEnc x.1.1).length + 1) ^ 2 +
              (natEnc (x.2.1.headD 0)).length + (natEnc x.1.1).length + (polyEnc x.1.2).length +
              x.1.2.length * ((natEnc x.1.1).length + 1) + 1) ≤
            D x * M x ^ 2 + 5 * (D x ^ 2 * M x) := by
          calc _ ≤ D x * (M x ^ 2 + 5 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hstep
            _ = D x * M x ^ 2 + 5 * (D x ^ 2 * M x) := by ring
        dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
      (fun x => by
        dsimp only [L, D, M]
        have hhd : (natEnc (x.2.1.headD 0)).length ≤ maxBits x.2.1 := by
          cases x.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
        have hbL : (polyEnc x.1.2).length ≤ 2 * (D x * M x) := by
          have := polyEnc_length_le_mul_maxBits x.1.2
          calc _ ≤ x.1.2.length * (2 * M x) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have hbmul : x.1.2.length * ((natEnc x.1.1).length + 1) ≤ D x * M x :=
          Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
        have hM_le : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
        have hMpart : (natEnc (x.2.1.headD 0)).length + (natEnc x.1.1).length + 1 ≤ M x := by
          dsimp only [M]; omega
        dsimp only [D, M] at hbL hbmul hM_le hMpart ⊢
        clear * - hbL hbmul hM_le hMpart; omega)
      (hasTS_of_isLin hV (isLin_pair (isLin_pair hHead hP) hB)) hasTS_tmFPolyScale
  have hAcc' := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hlen1 := fPolyShiftX_length_le x.2.2
      have hlen2 := fPolyScale_length_le (x.2.1.headD 0) x.1.2 x.1.1
      have henc1 : (polyEnc (fPolyShiftX x.2.2)).length ≤ 4 * (D x * M x) := by
        have h := fPolyShiftX_polyEnc_length_le x.2.2
        have hacc := polyEnc_length_le_mul_maxBits x.2.2
        have hm : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans hacc (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
        clear * - h hm h1; omega
      have henc2 : (polyEnc (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1)).length ≤ 2 * (D x * M x) := by
        have h := fPolyScale_polyEnc_length_le (x.2.1.headD 0) x.1.2 x.1.1
        calc _ ≤ x.1.2.length * (2 * M x) := le_trans h (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have h1DM : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hDsum : (fPolyShiftX x.2.2).length + (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1).length + 1 ≤ 2 * D x := by
        dsimp only [D]; omega
      have hEsum : (polyEnc (fPolyShiftX x.2.2)).length +
          (polyEnc (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1)).length + 1 ≤ 8 * (D x * M x) := by
        clear * - henc1 henc2 h1DM; omega
      have hmul : ((fPolyShiftX x.2.2).length + (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1).length + 1) *
          ((polyEnc (fPolyShiftX x.2.2)).length + (polyEnc (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1)).length + 1) ≤
          16 * (D x ^ 2 * M x) := by
        calc _ ≤ (2 * D x) * (8 * (D x * M x)) := Nat.mul_le_mul hDsum hEsum
          _ = 16 * (D x ^ 2 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have h := fPolyShiftX_polyEnc_length_le x.2.2
      have hacc := polyEnc_length_le_mul_maxBits x.2.2
      have hm1 : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
        calc _ ≤ x.2.2.length * (2 * M x) := le_trans hacc (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have hm2 : (polyEnc (fPolyScale (x.2.1.headD 0) x.1.2 x.1.1)).length ≤ 2 * (D x * M x) := by
        have hs := fPolyScale_polyEnc_length_le (x.2.1.headD 0) x.1.2 x.1.1
        calc _ ≤ x.1.2.length * (2 * M x) := le_trans hs (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have h1DM : 1 ≤ D x * M x := by dsimp only [D, M]; nlinarith
      dsimp only [D, M] at hm1 hm2 h1DM ⊢; clear * - h hm1 hm2 h1DM; omega)
    (hasTS_pair hV hShift hScale) hasTS_tmFPolyAdd
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV hL_lin) (hasTS_pair hV (hasTS_of_isLin hV hTail) hAcc'))
    (isLin_inl mulStateEnc polyEnc)
  unfold tmFPolyMulStep
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_comp (isLin_tmListNil _ natEnc) (isLin_inr _ _)))
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hA (isLin_tmListIsNil natEnc)))
        (hasTS_of_isLin hV (isLin_comp hAcc (isLin_inr _ _))) hNext)))

private noncomputable def tmFPolyMulLoop :
    TM2Spec mulStateEnc polyEnc
      (fun x => if x.1.1 = 0 then [] else fPolyMulLoop x.1.2 x.1.1 x.2.1 x.2.2) :=
  let D₀ : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    x.1.2.length + x.2.1.length + x.2.2.length + 1
  let M₀ : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.1.2 + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.1).length + 1
  let W : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x => 80 * (D₀ x * M₀ x)
  let Tmax : (ℕ × List ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    16 * (D₀ x * M₀ x ^ 2) + 16 * (D₀ x ^ 2 * M₀ x) + W x
  tmLoopTS (fun x => if x.1.1 = 0 then [] else fPolyMulLoop x.1.2 x.1.1 x.2.1 x.2.2)
    tmFPolyMulStep hasTS_tmFPolyMulStep
    (fun x₀ y => y.1 = x₀.1 ∧
      y.2.1.length ≤ x₀.2.1.length ∧
      y.2.1.length + y.2.2.length ≤ x₀.2.1.length + max x₀.2.2.length x₀.1.2.length ∧
      maxBits y.2.1 ≤ maxBits x₀.2.1 ∧
      maxBits y.2.2 ≤ max (maxBits x₀.2.2) (natEnc x₀.1.1).length)
    (fun y => y.2.1.length) (fun x₀ => x₀.2.1.length + 1) Tmax W
    (fun _ => ⟨rfl, le_rfl, by omega, le_rfl, le_max_left _ _⟩) (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hyaLe, hlen, hmbA, hmbAcc⟩
      have hyP : y.1.1 = x₀.1.1 := congrArg Prod.fst hy1
      have hyB : y.1.2 = x₀.1.2 := congrArg Prod.snd hy1
      have hDy : y.1.2.length + y.2.1.length + y.2.2.length + 1 ≤ 2 * D₀ x₀ := by
        dsimp only [D₀]; rw [hyB]; omega
      have hMy : maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1 ≤ 2 * M₀ x₀ := by
        dsimp only [M₀]; rw [hyB, hyP]; omega
      have hDM : (y.1.2.length + y.2.1.length + y.2.2.length + 1) *
          (maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1) ≤
          4 * (D₀ x₀ * M₀ x₀) := by
        calc _ ≤ (2 * D₀ x₀) * (2 * M₀ x₀) := Nat.mul_le_mul hDy hMy
          _ = 4 * (D₀ x₀ * M₀ x₀) := by ring
      have hT1 : (y.1.2.length + y.2.1.length + y.2.2.length + 1) *
          (maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1) ^ 2 ≤
          8 * (D₀ x₀ * M₀ x₀ ^ 2) := by
        have hsq : (maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1) ^ 2 ≤
            4 * M₀ x₀ ^ 2 := by
          calc _ ≤ (2 * M₀ x₀) ^ 2 := Nat.pow_le_pow_left hMy 2
            _ = 4 * M₀ x₀ ^ 2 := by ring
        calc _ ≤ (2 * D₀ x₀) * (4 * M₀ x₀ ^ 2) := Nat.mul_le_mul hDy hsq
          _ = 8 * (D₀ x₀ * M₀ x₀ ^ 2) := by ring
      have hT2 : (y.1.2.length + y.2.1.length + y.2.2.length + 1) ^ 2 *
          (maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1) ≤
          8 * (D₀ x₀ ^ 2 * M₀ x₀) := by
        have hsq : (y.1.2.length + y.2.1.length + y.2.2.length + 1) ^ 2 ≤ 4 * D₀ x₀ ^ 2 := by
          calc _ ≤ (2 * D₀ x₀) ^ 2 := Nat.pow_le_pow_left hDy 2
            _ = 4 * D₀ x₀ ^ 2 := by ring
        calc _ ≤ (4 * D₀ x₀ ^ 2) * (2 * M₀ x₀) := Nat.mul_le_mul hsq hMy
          _ = 8 * (D₀ x₀ ^ 2 * M₀ x₀) := by ring
      have hEncY : (mulStateEnc y).length ≤ 80 * (D₀ x₀ * M₀ x₀) := by
        set My := maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1
        set Dy := y.1.2.length + y.2.1.length + y.2.2.length + 1
        have hbL : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
          have := polyEnc_length_le_mul_maxBits y.1.2
          calc _ ≤ y.1.2.length * (2 * My) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have haL : (polyEnc y.2.1).length ≤ 2 * (Dy * My) := by
          have := polyEnc_length_le_mul_maxBits y.2.1
          calc _ ≤ y.2.1.length * (2 * My) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have haccL : (polyEnc y.2.2).length ≤ 2 * (Dy * My) := by
          have := polyEnc_length_le_mul_maxBits y.2.2
          calc _ ≤ y.2.2.length * (2 * My) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hP_le : (natEnc y.1.1).length + 1 ≤ Dy * My :=
          le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
        have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
        dsimp only [mulStateEnc]
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
        have hDyMy : Dy * My ≤ 4 * (D₀ x₀ * M₀ x₀) := hDM
        clear * - hbL haL haccL hP_le h1 hDyMy; omega
      refine ⟨by dsimp only [Tmax]; omega, by dsimp only [W]; omega, hEncY, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fPolyMulStepFn]
      by_cases hP0 : y.1.1 = 0
      · simp [hP0]
      · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hya : y.2.1 with
        | nil => simp [fPolyMulLoop]
        | cons c cs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          have hAccLen : (fPolyAdd (fPolyShiftX y.2.2) (fPolyScale c y.1.2 y.1.1)).length ≤
              max (y.2.2.length + 1) x₀.1.2.length := by
            have h1 := fPolyAdd_length_le (fPolyShiftX y.2.2) (fPolyScale c y.1.2 y.1.1)
            have h2 := fPolyShiftX_length_le y.2.2
            have h3 := fPolyScale_length_le c y.1.2 y.1.1
            have h4 : y.1.2.length = x₀.1.2.length := congrArg List.length hyB
            clear * - h1 h2 h3 h4; omega
          have hAccMb : maxBits (fPolyAdd (fPolyShiftX y.2.2) (fPolyScale c y.1.2 y.1.1)) ≤
              max (maxBits x₀.2.2) (natEnc x₀.1.1).length := by
            have h1 := fPolyAdd_maxBits_le (fPolyShiftX y.2.2) (fPolyScale c y.1.2 y.1.1)
            have h2 := fPolyShiftX_maxBits_le y.2.2
            have h3 := fPolyScale_maxBits_le c y.1.2 y.1.1
            have h4 : (natEnc y.1.1).length = (natEnc x₀.1.1).length := congrArg (fun n => (natEnc n).length) hyP
            clear * - h1 h2 h3 h4 hmbAcc; omega
          rw [hya] at hyaLe hlen hmbA
          have hmb' : maxBits cs ≤ maxBits x₀.2.1 := by simp only [maxBits] at hmbA; omega
          have hyaLe' : cs.length ≤ x₀.2.1.length := by simp only [List.length_cons] at hyaLe; omega
          have hlen' : cs.length + (fPolyAdd (fPolyShiftX y.2.2) (fPolyScale c y.1.2 y.1.1)).length ≤
              x₀.2.1.length + max x₀.2.2.length x₀.1.2.length := by
            simp only [List.length_cons] at hlen
            clear * - hyaLe' hlen hAccLen; omega
          refine ⟨⟨hy1, hyaLe', hlen', hmb', hAccMb⟩, ?_, by simp⟩
          simp only [hP0, ↓reduceIte, fPolyMulLoop])

/-- `TM2Spec` for polynomial multiplication `(P, (a, b)) ↦ fPolyMul a b P`. -/
noncomputable def tmFPolyMul :
    TM2Spec (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc)) polyEnc
      (fun x => fPolyMul x.2.1 x.2.2 x.1) :=
  let mP := TM2Spec.fst natEnc (pairBitEnc polyEnc polyEnc)
  let mA := TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc polyEnc polyEnc)) (TM2Spec.fst polyEnc polyEnc)
  let mB := TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc polyEnc polyEnc)) (TM2Spec.snd polyEnc polyEnc)
  let mInit := TM2Spec.pair (TM2Spec.pair mP mB)
    (TM2Spec.pair mA (tmListNil (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc)) natEnc))
  let mFull := TM2Spec.comp mInit tmFPolyMulLoop
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmFPolyMul :
    HasTS
      (fun x : ℕ × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1).length + 1
        D ^ 2 * M ^ 2 + D ^ 3 * M)
      (fun x : ℕ × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1).length + 1
        D * M)
      tmFPolyMul := by
  let D : ℕ × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let M : ℕ × (List ℕ × List ℕ) → ℕ := fun x => maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1).length + 1
  let T : ℕ × (List ℕ × List ℕ) → ℕ := fun x => D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
  let L : ℕ × (List ℕ × List ℕ) → ℕ := fun x => D x * M x
  have hEncDM : ∀ x, (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc) x).length + 1 ≤ 12 * L x := fun x => by
    dsimp only [L, D, M]
    have haL : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
      have := polyEnc_length_le_mul_maxBits x.2.1
      calc _ ≤ x.2.1.length * (2 * M x) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hbL : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      have := polyEnc_length_le_mul_maxBits x.2.2
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans this (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    have h1 : 1 ≤ D x * M x := by dsimp only [D, M]; nlinarith
    rw [pairBitEnc_length, pairBitEnc_length]
    dsimp only [D, M] at haL hbL hP h1 ⊢; clear * - haL hbL hP h1; omega
  have hV : ValidTL (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
      (fun x => 12 * T x) (fun x => 12 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 := by
      have hD : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
      have hM : M x ≤ M x ^ 2 := by dsimp only [M]; nlinarith
      exact Nat.mul_le_mul hD hM
    omega
  have hLoop : HasTS
      (fun y : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
        let Dy := y.1.2.length + y.2.1.length + y.2.2.length + 1
        let My := maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1
        (y.2.1.length + 1) * (Dy * My ^ 2 + Dy ^ 2 * My))
      (fun y : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
        let Dy := y.1.2.length + y.2.1.length + y.2.2.length + 1
        let My := maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1
        Dy * My)
      tmFPolyMulLoop := by
    unfold tmFPolyMulLoop
    refine hasTS_mono 240 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun y => by
        split_ifs with hP
        · simp [polyEnc, listBitEnc]
        · set Dy := y.1.2.length + y.2.1.length + y.2.2.length + 1
          set My := maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1
          have hlen := fPolyMulLoop_length_le y.1.2 y.1.1 y.2.1 y.2.2
          have hlen' : (fPolyMulLoop y.1.2 y.1.1 y.2.1 y.2.2).length ≤ Dy := by
            split_ifs at hlen <;> dsimp only [Dy] <;> omega
          have hmb := fPolyMulLoop_maxBits_le y.1.2 y.1.1 y.2.1 y.2.2
          have hmb' : 2 * maxBits (fPolyMulLoop y.1.2 y.1.1 y.2.1 y.2.2) + 2 ≤ 2 * My := by
            dsimp only [My]; omega
          have henc : (polyEnc (fPolyMulLoop y.1.2 y.1.1 y.2.1 y.2.2)).length ≤ 2 * (Dy * My) := by
            calc _ ≤ (fPolyMulLoop y.1.2 y.1.1 y.2.1 y.2.2).length *
                  (2 * maxBits (fPolyMulLoop y.1.2 y.1.1 y.2.1 y.2.2) + 2) := polyEnc_length_le_mul_maxBits _
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul hlen' hmb'
              _ = 2 * (Dy * My) := by ring
          dsimp only [Dy, My] at henc ⊢; clear * - henc; omega⟩)
    · intro y
      set Dy := y.1.2.length + y.2.1.length + y.2.2.length + 1
      set My := maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1
      have hDM_le : Dy * My ≤ Dy * My ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [My]; nlinarith)
      have h1_le : 1 ≤ Dy * My ^ 2 :=
        Nat.mul_pos (by dsimp only [Dy]; omega) (pow_pos (by dsimp only [My]; omega) 2)
      have hEncY : (mulStateEnc y).length ≤ 18 * (Dy * My) := by
        have hbL : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have haL : (polyEnc y.2.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have haccL : (polyEnc y.2.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hP : (natEnc y.1.1).length + 1 ≤ Dy * My :=
          le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
        have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
        dsimp only [mulStateEnc]
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
        clear * - hbL haL haccL hP h1; omega
      have hSt : 16 * (Dy * My ^ 2) + 16 * (Dy ^ 2 * My) + 80 * (Dy * My) + 1 ≤
          100 * (Dy * My ^ 2 + Dy ^ 2 * My) := by clear * - hDM_le h1_le; omega
      have hMul : (y.2.1.length + 1) * (16 * (Dy * My ^ 2) + 16 * (Dy ^ 2 * My) + 80 * (Dy * My) + 1) ≤
          100 * ((y.2.1.length + 1) * (Dy * My ^ 2 + Dy ^ 2 * My)) := by
        calc _ ≤ (y.2.1.length + 1) * (100 * (Dy * My ^ 2 + Dy ^ 2 * My)) := Nat.mul_le_mul_left _ hSt
          _ = 100 * ((y.2.1.length + 1) * (Dy * My ^ 2 + Dy ^ 2 * My)) := by ring
      have hBase : Dy * My ^ 2 + Dy ^ 2 * My ≤ (y.2.1.length + 1) * (Dy * My ^ 2 + Dy ^ 2 * My) :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [Dy, My] at hDM_le h1_le hEncY hMul hBase ⊢
      clear * - hDM_le h1_le hEncY hMul hBase; omega
    · intro y
      set Dy := y.1.2.length + y.2.1.length + y.2.2.length + 1
      set My := maxBits y.1.2 + maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.1).length + 1
      have hbL : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have haL : (polyEnc y.2.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have haccL : (polyEnc y.2.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hP : (natEnc y.1.1).length + 1 ≤ Dy * My :=
        le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
      have h1 : 1 ≤ Dy * My := by dsimp only [Dy, My]; nlinarith
      dsimp only [mulStateEnc]
      rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
      dsimp only [Dy, My] at hbL haL haccL hP h1 ⊢; clear * - hbL haL haccL hP h1; omega
  have hInit := hasTS_of_isLin hV
    (isLin_pair (isLin_pair (isLin_fst _ _) (isLin_comp (isLin_snd _ _) (isLin_snd _ _)))
      (isLin_pair (isLin_comp (isLin_snd _ _) (isLin_fst _ _)) (isLin_tmListNil _ natEnc)))
  unfold tmFPolyMul
  refine hasTS_mono 12 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_comp_gen hV 1 ?_ ?_ hInit hLoop))
  · intro x
    dsimp only [T, D, M]
    simp only [List.length_nil, maxBits, add_zero]
    have hD : x.2.2.length + x.2.1.length + 1 = x.2.1.length + x.2.2.length + 1 := by omega
    have hM : maxBits x.2.2 + maxBits x.2.1 + (natEnc x.1).length + 1 =
        maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1).length + 1 := by omega
    rw [hD, hM]
    set Dx := x.2.1.length + x.2.2.length + 1
    set Mx := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1).length + 1
    have hle : (x.2.1.length + 1) * (Dx * Mx ^ 2 + Dx ^ 2 * Mx) ≤ Dx ^ 2 * Mx ^ 2 + Dx ^ 3 * Mx := by
      calc _ ≤ Dx * (Dx * Mx ^ 2 + Dx ^ 2 * Mx) := Nat.mul_le_mul_right _ (by dsimp only [Dx]; omega)
        _ = Dx ^ 2 * Mx ^ 2 + Dx ^ 3 * Mx := by ring
    clear * - hle; omega
  · intro x
    dsimp only [L, D, M]
    simp only [List.length_nil, maxBits, add_zero]
    have hD : x.2.2.length + x.2.1.length + 1 = x.2.1.length + x.2.2.length + 1 := by omega
    have hM : maxBits x.2.2 + maxBits x.2.1 + (natEnc x.1).length + 1 =
        maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1).length + 1 := by omega
    rw [hD, hM]; omega

/-! ### 3.6 Monic Normalization (`fPolyMonic`, `tmFPolyMonic`) -/

/-- Normalize an MSB-first polynomial over `𝔽₂[x]/(P)` to be monic (returns `[]` if `P = 0` or `f = 0`). -/
def fPolyMonic (f : List ℕ) (R₂ P : ℕ) : List ℕ :=
  let ft := fPolyTrim f
  if P = 0 then []
  else if ft.isEmpty then []
  else fPolyScale (f2Inv (ft.headD 0) R₂ P) ft P

lemma fPolyMonic_trimmed (f : List ℕ) (R₂ P : ℕ) : PolyTrimmed (fPolyMonic f R₂ P) := by
  unfold fPolyMonic; dsimp only
  split_ifs
  · trivial
  · trivial
  · exact fPolyScale_trimmed _ _ _

lemma fPolyMonic_length_le (f : List ℕ) (R₂ P : ℕ) : (fPolyMonic f R₂ P).length ≤ f.length := by
  unfold fPolyMonic; dsimp only
  split_ifs
  · simp
  · simp
  · exact le_trans (fPolyScale_length_le _ _ _) (fPolyTrim_length_le f)

lemma fPolyMonic_maxBits_le (f : List ℕ) (R₂ P : ℕ) :
    maxBits (fPolyMonic f R₂ P) ≤ (natEnc P).length := by
  unfold fPolyMonic; dsimp only
  split_ifs
  · simp [maxBits]
  · simp [maxBits]
  · exact fPolyScale_maxBits_le _ _ _

lemma fPolyMonic_maxBits_lt {P : ℕ} (hP : P ≠ 0) (f : List ℕ) (R₂ : ℕ) :
    maxBits (fPolyMonic f R₂ P) ≤ (natEnc P).length - 1 := by
  unfold fPolyMonic; dsimp only; simp only [hP, ↓reduceIte]
  split_ifs
  · simp [maxBits]
  · exact fPolyScale_maxBits_lt hP _

lemma polyOfList_fPolyMonic {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    {f : List ℕ} (hb : PolyBounded R₂ f) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fPolyMonic f R₂ P) =
      if polyOfList P f = 0 then 0
      else Polynomial.C ((polyOfList P f).leadingCoeff)⁻¹ * polyOfList P f := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  unfold fPolyMonic; dsimp only; simp only [hP, ↓reduceIte]
  have htr := fPolyTrim_trimmed f
  have hbt : PolyBounded R₂ (fPolyTrim f) :=
    maxBits_le_iff.mp (le_trans (fPolyTrim_maxBits_le f) (maxBits_le_iff.mpr hb))
  have hpeq : polyOfList P (fPolyTrim f) = polyOfList P f := polyOfList_fPolyTrim P f
  cases hft : fPolyTrim f with
  | nil =>
    rw [hft] at hpeq
    simp [← hpeq]
  | cons c cs =>
    rw [hft] at htr hbt hpeq
    have hc0 : 0 < c := Nat.pos_of_ne_zero htr
    have hclt : c < 2 ^ R₂ := polyBounded_lt_two_pow hbt c (List.mem_cons_self ..)
    have hne : mkF P c ≠ 0 := mkF_ne_zero_of_lt hdeg hc0 hclt
    have hpf_ne : polyOfList P f ≠ 0 := by
      rw [← hpeq]
      exact (polyOfList_eq_zero_iff_of_trimmed hdeg htr hbt).not.mpr (List.cons_ne_nil c cs)
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, hpf_ne]
    rw [polyOfList_fPolyScale hP, hpeq, ← hpeq, polyOfList_leadingCoeff hne]
    congr 2
    exact mkF_f2Inv hIrr hdeg hR₂ hc0 hclt

lemma polyOfList_fPolyMonic_monic {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    {f : List ℕ} (hb : PolyBounded R₂ f) (hne : polyOfList P f ≠ 0) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    (polyOfList P (fPolyMonic f R₂ P)).Monic := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  rw [polyOfList_fPolyMonic hIrr hdeg hR₂ hb]
  simp only [hne, ↓reduceIte]
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne)

/-- `TM2Spec` for monic normalization `((R₂, P), f) ↦ fPolyMonic f R₂ P`. -/
noncomputable def tmFPolyMonic :
    TM2Spec (pairBitEnc nat2Enc polyEnc) polyEnc (fun x => fPolyMonic x.2 x.1.1 x.1.2) :=
  let mRP := TM2Spec.fst nat2Enc polyEnc
  let mR₂ := TM2Spec.comp mRP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mTrim := TM2Spec.comp (TM2Spec.snd nat2Enc polyEnc) tmFPolyTrim
  let mHead := TM2Spec.comp mTrim (tmListHeadD natEnc 0 rfl)
  let mInv := TM2Spec.comp (TM2Spec.pair mHead (TM2Spec.pair mR₂ mP)) tmF2Inv
  let mScale := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mInv mP) mTrim) tmFPolyScale
  let mRaw := TM2Spec.cond (TM2Spec.comp mP tmIsZero)
    (tmListNil (pairBitEnc nat2Enc polyEnc) natEnc)
    (TM2Spec.cond (TM2Spec.comp mTrim (tmListIsNil natEnc))
      (tmListNil (pairBitEnc nat2Enc polyEnc) natEnc) mScale)
  mRaw.weaken
    (fun x => by dsimp only [fPolyMonic, mRaw, mScale, mInv, mHead, mTrim, mP, mR₂, mRP]; by_cases hP : x.1.2 = 0 <;> simp [hP])
    mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmFPolyMonic :
    HasTS
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2).length + 1
        (x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D * M ^ 2 + D ^ 2 * M)
      (fun x : (ℕ × ℕ) × List ℕ =>
        let D := x.2.length + 1
        let M := maxBits x.2 + (natEnc x.1.2).length + 1
        D * M + (natEnc x.1.1).length)
      tmFPolyMonic := by
  let D : (ℕ × ℕ) × List ℕ → ℕ := fun x => x.2.length + 1
  let M : (ℕ × ℕ) × List ℕ → ℕ := fun x => maxBits x.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × List ℕ → ℕ := fun x =>
    (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x * M x ^ 2 + D x ^ 2 * M x
  let L : (ℕ × ℕ) × List ℕ → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (pairBitEnc nat2Enc polyEnc x).length + 1 ≤ 12 * L x := fun x => by
    dsimp only [L, D, M]
    have hfL : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    have h1 : 1 ≤ D x * M x := by dsimp only [D, M]; nlinarith
    rw [pairBitEnc_length, nat2Enc_len]
    dsimp only [D, M] at hfL hP h1 ⊢; clear * - hfL hP h1; omega
  have hV : ValidTL (pairBitEnc nat2Enc polyEnc) (fun x => 12 * T x) (fun x => 12 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x * M x ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc polyEnc) := isLin_fst _ _
  have hR₂ := isLin_comp hRP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hTrim : HasTS (fun x => 12 * T x) (fun x => 12 * L x)
      (TM2Spec.comp (TM2Spec.snd nat2Enc polyEnc) tmFPolyTrim) :=
    hasTS_comp_gen hV 1
      (fun x => by
        dsimp only [T, D, M]
        have hfL : (polyEnc x.2).length + 1 ≤ 3 * (D x * M x) := by
          have h := polyEnc_length_le_mul_maxBits x.2
          have h1 : (polyEnc x.2).length ≤ 2 * (D x * M x) := by
            calc _ ≤ x.2.length * (2 * M x) := le_trans h (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
              _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
              _ = 2 * (D x * M x) := by ring
          have h1DM : 1 ≤ D x * M x := by dsimp only [D, M]; nlinarith
          clear * - h1 h1DM; omega
        have hmul : (x.2.length + 1) * ((polyEnc x.2).length + 1) ≤ 3 * (D x ^ 2 * M x) := by
          calc _ ≤ D x * (3 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hfL
            _ = 3 * (D x ^ 2 * M x) := by ring
        dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
      (fun x => by
        have h := hEncDM x; rw [pairBitEnc_length] at h; omega)
      (hasTS_of_isLin hV (isLin_snd _ _)) hasTS_tmFPolyTrim
  have hHead := hasTS_comp_lin hV hTrim (isLin_tmListHeadD natEnc 0 rfl)
  have hInv := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hhd : (natEnc ((fPolyTrim x.2).headD 0)).length ≤ maxBits x.2 := by
        have hm := fPolyTrim_maxBits_le x.2
        cases h : fPolyTrim x.2 with
        | nil => simp [natEnc_length_zero]
        | cons a as => rw [h] at hm; simp only [List.headD_cons, maxBits] at hm ⊢; omega
      have hsq : ((natEnc ((fPolyTrim x.2).headD 0)).length + (natEnc x.1.2).length + 1) ^ 2 ≤ M x ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hmul : (x.1.1 + 1) * (((natEnc ((fPolyTrim x.2).headD 0)).length + (natEnc x.1.2).length + 1) ^ 2 +
          (natEnc x.1.1).length + 1) ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hhd : (natEnc ((fPolyTrim x.2).headD 0)).length ≤ maxBits x.2 := by
        have hm := fPolyTrim_maxBits_le x.2
        cases h : fPolyTrim x.2 with
        | nil => simp [natEnc_length_zero]
        | cons a as => rw [h] at hm; simp only [List.headD_cons, maxBits] at hm ⊢; omega
      have hM : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      dsimp only [D, M] at hM ⊢; clear * - hhd hM; omega)
    (hasTS_pair hV hHead (hasTS_pair hV (hasTS_of_isLin hV hR₂) (hasTS_of_isLin hV hP)))
    hasTS_tmF2Inv
  have hScale := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hinv := f2Inv_length_le ((fPolyTrim x.2).headD 0) x.1.1 x.1.2
      have htrL := fPolyTrim_length_le x.2
      have htrMb := fPolyTrim_maxBits_le x.2
      have htrE := fPolyTrim_polyEnc_length_le x.2
      have hsq : ((natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + maxBits (fPolyTrim x.2) +
          (natEnc x.1.2).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
        have h1 : (natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + maxBits (fPolyTrim x.2) +
            (natEnc x.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
        calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 4 * M x ^ 2 := by ring
      have hfL : (polyEnc (fPolyTrim x.2)).length ≤ 2 * (D x * M x) := by
        have h := polyEnc_length_le_mul_maxBits x.2
        calc _ ≤ (polyEnc x.2).length := htrE
          _ ≤ x.2.length * (2 * M x) := le_trans h (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have hfmul : (fPolyTrim x.2).length * ((natEnc x.1.2).length + 1) ≤ D x * M x :=
        Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hM : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      have hP2 : (natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length + 1 ≤ 2 * M x := by
        dsimp only [M]; omega
      have hstep : ((natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + maxBits (fPolyTrim x.2) +
            (natEnc x.1.2).length + 1) ^ 2 +
          (natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length +
          (polyEnc (fPolyTrim x.2)).length + (fPolyTrim x.2).length * ((natEnc x.1.2).length + 1) + 1 ≤
          4 * M x ^ 2 + 5 * (D x * M x) := by clear * - hsq hfL hfmul hM hP2; omega
      have hmul : ((fPolyTrim x.2).length + 1) *
          (((natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + maxBits (fPolyTrim x.2) +
              (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length +
            (polyEnc (fPolyTrim x.2)).length + (fPolyTrim x.2).length * ((natEnc x.1.2).length + 1) + 1) ≤
          4 * (D x * M x ^ 2) + 5 * (D x ^ 2 * M x) := by
        calc _ ≤ D x * (4 * M x ^ 2 + 5 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) hstep
          _ = 4 * (D x * M x ^ 2) + 5 * (D x ^ 2 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hinv := f2Inv_length_le ((fPolyTrim x.2).headD 0) x.1.1 x.1.2
      have htrL := fPolyTrim_length_le x.2
      have htrE := fPolyTrim_polyEnc_length_le x.2
      have hfL : (polyEnc (fPolyTrim x.2)).length ≤ 2 * (D x * M x) := by
        calc _ ≤ (polyEnc x.2).length := htrE
          _ ≤ x.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
          _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
          _ = 2 * (D x * M x) := by ring
      have hfmul : (fPolyTrim x.2).length * ((natEnc x.1.2).length + 1) ≤ D x * M x :=
        Nat.mul_le_mul (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hM : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      have hP2 : (natEnc (f2Inv ((fPolyTrim x.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length + 1 ≤ 2 * M x := by
        dsimp only [M]; omega
      dsimp only [D, M] at hfL hfmul hM hP2 ⊢; clear * - hfL hfmul hM hP2; omega)
    (hasTS_pair hV (hasTS_pair hV hInv (hasTS_of_isLin hV hP)) hTrim) hasTS_tmFPolyScale
  unfold tmFPolyMonic
  exact hasTS_mono 12 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_tmListNil _ natEnc))
      (hasTS_cond hV (hasTS_comp_lin hV hTrim (isLin_tmListIsNil natEnc))
        (hasTS_of_isLin hV (isLin_tmListNil _ natEnc)) hScale)))

/-! ### 3.7 Prefix Subtraction & Polynomial DivMod (`fPolySubPrefix`, `fPolyDivMod`) -/

/-- Subtract `q * bTail` (aligned at the head) from `aTail`, accumulating modified prefix in `acc`. -/
def fPolySubPrefixLoop (q P : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | as, [], acc => acc.reverse ++ as
  | as, b :: bs, acc =>
      fPolySubPrefixLoop q P as.tail bs ((as.headD 0 ^^^ f2MulMod q b P) :: acc)

/-- Prefix-aligned subtraction `aTail + q * X^{|aTail| - |bTail|} * bTail` in char 2. -/
def fPolySubPrefix (q : ℕ) (aTail bTail : List ℕ) (P : ℕ) : List ℕ :=
  if P = 0 then aTail else fPolySubPrefixLoop q P aTail bTail []

private lemma fPolySubPrefixLoop_length (q P : ℕ) (as bs acc : List ℕ)
    (hle : bs.length ≤ as.length) :
    (fPolySubPrefixLoop q P as bs acc).length = acc.length + as.length := by
  induction bs generalizing as acc with
  | nil => simp [fPolySubPrefixLoop]
  | cons b bs ih =>
    cases as with
    | nil => simp at hle
    | cons a as' =>
      simp only [fPolySubPrefixLoop, List.tail_cons, List.headD_cons]
      simp only [List.length_cons] at hle
      rw [ih as' _ (by omega)]; simp; omega

private lemma fPolySubPrefixLoop_maxBits_lt {q P : ℕ} (hP : P ≠ 0) (as bs acc : List ℕ) :
    maxBits (fPolySubPrefixLoop q P as bs acc) ≤
      max (max (maxBits as) (maxBits acc)) ((natEnc P).length - 1) := by
  induction bs generalizing as acc with
  | nil =>
    simp only [fPolySubPrefixLoop, maxBits_append, maxBits_reverse]; omega
  | cons b bs ih =>
    simp only [fPolySubPrefixLoop]
    have h := ih as.tail ((as.headD 0 ^^^ f2MulMod q b P) :: acc)
    have htl : maxBits as.tail ≤ maxBits as := by cases as <;> simp [maxBits]
    have hhd : (natEnc (as.headD 0)).length ≤ maxBits as := by cases as <;> simp [maxBits, natEnc_length_zero]
    have hm : (natEnc (f2MulMod q b P)).length < (natEnc P).length := f2MulMod_length_lt hP
    have hx := natEnc_length_xor_le (as.headD 0) (f2MulMod q b P)
    simp only [maxBits] at h; omega

private lemma polyOfList_fPolySubPrefixLoop (q P : ℕ) (as bs acc : List ℕ)
    (hle : bs.length ≤ as.length) :
    polyOfList P (fPolySubPrefixLoop q P as bs acc) =
      polyOfList P acc.reverse * Polynomial.X ^ as.length + polyOfList P as +
        Polynomial.C (mkF P q) * Polynomial.X ^ (as.length - bs.length) * polyOfList P bs := by
  induction bs generalizing as acc with
  | nil =>
    simp [fPolySubPrefixLoop, polyOfList_append]
  | cons b bs ih =>
    cases as with
    | nil => simp at hle
    | cons a as' =>
      simp only [fPolySubPrefixLoop, List.tail_cons, List.headD_cons]
      simp only [List.length_cons] at hle
      rw [ih as' _ (by omega)]
      simp only [List.reverse_cons, polyOfList_append, polyOfList_cons, List.length_nil,
        pow_zero, mul_one, polyOfList_nil, add_zero, mkF_xor, mkF_f2MulMod, map_add, map_mul,
        List.length_cons, Nat.add_sub_add_right]
      have hpow : (Polynomial.X : Polynomial (AdjoinRoot (natToPolyF2 P))) ^ (as'.length - bs.length) *
          Polynomial.X ^ bs.length = Polynomial.X ^ as'.length := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow1 : (Polynomial.X : Polynomial (AdjoinRoot (natToPolyF2 P))) ^ (as'.length + 1) =
          Polynomial.X * Polynomial.X ^ as'.length := by
        rw [pow_succ']
      rw [hpow1]
      linear_combination -(Polynomial.C (mkF P q) * Polynomial.C (mkF P b)) * hpow

lemma fPolySubPrefix_length (q : ℕ) (aTail bTail : List ℕ) (P : ℕ) (hle : bTail.length ≤ aTail.length) :
    (fPolySubPrefix q aTail bTail P).length = aTail.length := by
  unfold fPolySubPrefix; split_ifs
  · rfl
  · rw [fPolySubPrefixLoop_length q P aTail bTail [] hle]; simp

lemma fPolySubPrefix_maxBits_lt {q P : ℕ} (hP : P ≠ 0) (aTail bTail : List ℕ) :
    maxBits (fPolySubPrefix q aTail bTail P) ≤ max (maxBits aTail) ((natEnc P).length - 1) := by
  unfold fPolySubPrefix; simp only [hP, ↓reduceIte]
  have h := fPolySubPrefixLoop_maxBits_lt (q := q) hP aTail bTail []
  simp only [maxBits] at h; omega

lemma fPolySubPrefix_maxBits_le (q : ℕ) (aTail bTail : List ℕ) (P : ℕ) :
    maxBits (fPolySubPrefix q aTail bTail P) ≤ max (maxBits aTail) (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; simp [fPolySubPrefix]
  · exact le_trans (fPolySubPrefix_maxBits_lt hP aTail bTail) (by omega)

lemma polyOfList_fPolySubPrefix {q P : ℕ} (hP : P ≠ 0) (aTail bTail : List ℕ)
    (hle : bTail.length ≤ aTail.length) :
    polyOfList P (fPolySubPrefix q aTail bTail P) =
      polyOfList P aTail +
        Polynomial.C (mkF P q) * Polynomial.X ^ (aTail.length - bTail.length) * polyOfList P bTail := by
  unfold fPolySubPrefix; simp only [hP, ↓reduceIte]
  rw [polyOfList_fPolySubPrefixLoop q P aTail bTail [] hle]
  simp

private abbrev subPrefStateEnc : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc polyEnc (pairBitEnc polyEnc polyEnc))

private def fPolySubPrefStepFn (x : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) :
    ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) ⊕ (List ℕ × List ℕ) :=
  if decide (x.1.2 = 0) then .inr ([], x.2.1)
  else if x.2.2.1.isEmpty then .inr (x.2.2.2, x.2.1)
  else
    let prod := f2MulMod x.1.1 (x.2.2.1.headD 0) x.1.2
    let entry := x.2.1.headD 0 ^^^ prod
    .inl ((x.1.1, x.1.2), (x.2.1.tail, (x.2.2.1.tail, entry :: x.2.2.2)))

private noncomputable def tmFPolySubPrefStep :
    TM2Spec subPrefStateEnc (sumBitEnc subPrefStateEnc (pairBitEnc polyEnc polyEnc)) fPolySubPrefStepFn :=
  let mL := TM2Spec.fst nat2Enc (pairBitEnc polyEnc (pairBitEnc polyEnc polyEnc))
  let mR := TM2Spec.snd nat2Enc (pairBitEnc polyEnc (pairBitEnc polyEnc polyEnc))
  let mQ := TM2Spec.comp mL (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mL (TM2Spec.snd natEnc natEnc)
  let mAs := TM2Spec.comp mR (TM2Spec.fst polyEnc (pairBitEnc polyEnc polyEnc))
  let mR2 := TM2Spec.comp mR (TM2Spec.snd polyEnc (pairBitEnc polyEnc polyEnc))
  let mBs := TM2Spec.comp mR2 (TM2Spec.fst polyEnc polyEnc)
  let mAcc := TM2Spec.comp mR2 (TM2Spec.snd polyEnc polyEnc)
  let mHdA := TM2Spec.comp mAs (tmListHeadD natEnc 0 rfl)
  let mTlA := TM2Spec.comp mAs (tmListTail natEnc 0 rfl)
  let mHdB := TM2Spec.comp mBs (tmListHeadD natEnc 0 rfl)
  let mTlB := TM2Spec.comp mBs (tmListTail natEnc 0 rfl)
  let mMul := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.pair mHdB mP)) tmF2MulMod
  let mEnt := TM2Spec.comp (TM2Spec.pair mHdA mMul) tmNatXor
  let mCons := TM2Spec.comp (TM2Spec.pair mEnt mAcc) (tmListCons natEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair mL (TM2Spec.pair mTlA (TM2Spec.pair mTlB mCons)))
    (tmInl subPrefStateEnc (pairBitEnc polyEnc polyEnc))
  let mRaw := TM2Spec.cond (TM2Spec.comp mP tmIsZero)
    (TM2Spec.comp (TM2Spec.pair (tmListNil subPrefStateEnc natEnc) mAs)
      (tmInr subPrefStateEnc (pairBitEnc polyEnc polyEnc)))
    (TM2Spec.cond (TM2Spec.comp mBs (tmListIsNil natEnc))
      (TM2Spec.comp (TM2Spec.pair mAcc mAs) (tmInr subPrefStateEnc (pairBitEnc polyEnc polyEnc)))
      mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolySubPrefStep :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        ((natEnc x.1.1).length + maxBits x.2.2.1 + (natEnc x.1.2).length + 1) ^ 2 +
          (subPrefStateEnc x).length + 1)
      (fun x : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) => (subPrefStateEnc x).length + 1)
      tmFPolySubPrefStep := by
  let F : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    ((natEnc x.1.1).length + maxBits x.2.2.1 + (natEnc x.1.2).length + 1) ^ 2
  have hV := validTL_add_enc subPrefStateEnc F
  have hL : IsLin (TM2Spec.fst nat2Enc (pairBitEnc polyEnc (pairBitEnc polyEnc polyEnc))) := isLin_fst _ _
  have hR : IsLin (TM2Spec.snd nat2Enc (pairBitEnc polyEnc (pairBitEnc polyEnc polyEnc))) := isLin_snd _ _
  have hQ := isLin_comp hL (isLin_fst natEnc natEnc)
  have hP := isLin_comp hL (isLin_snd natEnc natEnc)
  have hAs := isLin_comp hR (isLin_fst polyEnc (pairBitEnc polyEnc polyEnc))
  have hR2 := isLin_comp hR (isLin_snd polyEnc (pairBitEnc polyEnc polyEnc))
  have hBs := isLin_comp hR2 (isLin_fst polyEnc polyEnc)
  have hAcc := isLin_comp hR2 (isLin_snd polyEnc polyEnc)
  have hHdA := isLin_comp hAs (isLin_tmListHeadD natEnc 0 rfl)
  have hTlA := isLin_comp hAs (isLin_tmListTail natEnc 0 rfl)
  have hHdB := isLin_comp hBs (isLin_tmListHeadD natEnc 0 rfl)
  have hTlB := isLin_comp hBs (isLin_tmListTail natEnc 0 rfl)
  have hMul := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [F]
      have hhd : (natEnc (x.2.2.1.headD 0)).length ≤ maxBits x.2.2.1 := by
        cases x.2.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
      have hsq : ((natEnc x.1.1).length + (natEnc (x.2.2.1.headD 0)).length + (natEnc x.1.2).length + 1) ^ 2 ≤
          ((natEnc x.1.1).length + maxBits x.2.2.1 + (natEnc x.1.2).length + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      clear * - hsq; omega)
    (fun x => by
      dsimp only [subPrefStateEnc]
      have hhd : (natEnc (x.2.2.1.headD 0)).length ≤ (polyEnc x.2.2.1).length := by
        cases x.2.2.1 with
        | nil => simp [natEnc_length_zero]
        | cons a as => simp only [polyEnc, listBitEnc_length, List.map_cons, List.sum_cons, List.headD_cons]; omega
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]; omega)
    (hasTS_of_isLin hV (isLin_pair hQ (isLin_pair hHdB hP))) hasTS_tmF2MulMod
  have hEnt := hasTS_comp_lin hV (hasTS_pair hV (hasTS_of_isLin hV hHdA) hMul) isLin_tmNatXor
  have hCons := hasTS_comp_lin hV (hasTS_pair hV hEnt (hasTS_of_isLin hV hAcc)) (isLin_tmListCons natEnc)
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV hL)
      (hasTS_pair hV (hasTS_of_isLin hV hTlA) (hasTS_pair hV (hasTS_of_isLin hV hTlB) hCons)))
    (isLin_inl subPrefStateEnc (pairBitEnc polyEnc polyEnc))
  unfold tmFPolySubPrefStep
  exact hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero))
    (hasTS_of_isLin hV (isLin_comp (isLin_pair (isLin_tmListNil _ natEnc) hAs) (isLin_inr _ _)))
    (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hBs (isLin_tmListIsNil natEnc)))
      (hasTS_of_isLin hV (isLin_comp (isLin_pair hAcc hAs) (isLin_inr _ _))) hNext))

private def fPolySubPrefRawLoop (q P : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | as, [], acc => (acc, as)
  | as, b :: bs, acc => fPolySubPrefRawLoop q P as.tail bs ((as.headD 0 ^^^ f2MulMod q b P) :: acc)

private lemma fPolySubPrefRawLoop_eq (q P : ℕ) (as bs acc : List ℕ) :
    let r := fPolySubPrefRawLoop q P as bs acc
    r.1.reverse ++ r.2 = fPolySubPrefixLoop q P as bs acc := by
  induction bs generalizing as acc with
  | nil => rfl
  | cons b bs ih => exact ih as.tail _

private lemma fPolySubPrefRawLoop_bounds {q P : ℕ} (hP : P ≠ 0) (as bs acc : List ℕ) :
    let r := fPolySubPrefRawLoop q P as bs acc
    r.1.length = acc.length + bs.length ∧
    r.2.length ≤ as.length ∧
    maxBits r.1 ≤ max (max (maxBits as) (maxBits acc)) (natEnc P).length ∧
    maxBits r.2 ≤ maxBits as := by
  induction bs generalizing as acc with
  | nil => simp [fPolySubPrefRawLoop]
  | cons b bs ih =>
    dsimp only [fPolySubPrefRawLoop]
    have h := ih as.tail ((as.headD 0 ^^^ f2MulMod q b P) :: acc)
    have htl : as.tail.length ≤ as.length := by cases as <;> simp
    have htlM : maxBits as.tail ≤ maxBits as := by cases as <;> simp [maxBits]
    have hhd : (natEnc (as.headD 0)).length ≤ maxBits as := by cases as <;> simp [maxBits, natEnc_length_zero]
    have hm : (natEnc (f2MulMod q b P)).length < (natEnc P).length := f2MulMod_length_lt hP
    have hx := natEnc_length_xor_le (as.headD 0) (f2MulMod q b P)
    simp only [maxBits, List.length_cons] at h ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩

private noncomputable def tmFPolySubPrefRawLoop :
    TM2Spec subPrefStateEnc (pairBitEnc polyEnc polyEnc)
      (fun x => if x.1.2 = 0 then ([], x.2.1) else fPolySubPrefRawLoop x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let D₀ : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    x.2.1.length + x.2.2.1.length + x.2.2.2.length + 1
  let M₀ : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    (natEnc x.1.1).length + maxBits x.2.1 + maxBits x.2.2.1 + maxBits x.2.2.2 + (natEnc x.1.2).length + 1
  let W : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) → ℕ := fun x => 40 * (D₀ x * M₀ x)
  let Tmax : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) → ℕ := fun x => M₀ x ^ 2 + W x + 1
  tmLoopTS (fun x => if x.1.2 = 0 then ([], x.2.1) else fPolySubPrefRawLoop x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    tmFPolySubPrefStep hasTS_tmFPolySubPrefStep
    (fun x₀ y => y.1 = x₀.1 ∧
      y.2.1.length ≤ x₀.2.1.length ∧
      y.2.2.1.length + y.2.2.2.length = x₀.2.2.1.length + x₀.2.2.2.length ∧
      maxBits y.2.1 ≤ maxBits x₀.2.1 ∧
      maxBits y.2.2.1 ≤ maxBits x₀.2.2.1 ∧
      maxBits y.2.2.2 ≤ max (max (maxBits x₀.2.1) (maxBits x₀.2.2.2)) (natEnc x₀.1.2).length)
    (fun y => y.2.2.1.length) (fun x₀ => x₀.2.2.1.length + 1) Tmax W
    (fun _ => ⟨rfl, le_rfl, rfl, le_rfl, le_rfl, le_trans (le_max_right _ _) (le_max_left _ _)⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hAsL, hBsAcc, hAsM, hBsM, hAccM⟩
      have hyQ : y.1.1 = x₀.1.1 := congrArg Prod.fst hy1
      have hyP : y.1.2 = x₀.1.2 := congrArg Prod.snd hy1
      have hsq : ((natEnc y.1.1).length + maxBits y.2.2.1 + (natEnc y.1.2).length + 1) ^ 2 ≤ M₀ x₀ ^ 2 := by
        rw [hyQ, hyP]; exact Nat.pow_le_pow_left (by dsimp only [M₀]; omega) 2
      have hEncY : (subPrefStateEnc y).length + 1 ≤ W x₀ := by
        have hAsE : (polyEnc y.2.1).length ≤ 2 * (D₀ x₀ * M₀ x₀) := by
          calc _ ≤ y.2.1.length * (2 * M₀ x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M₀]; omega))
            _ ≤ D₀ x₀ * (2 * M₀ x₀) := Nat.mul_le_mul_right _ (by dsimp only [D₀]; omega)
            _ = 2 * (D₀ x₀ * M₀ x₀) := by ring
        have hBsE : (polyEnc y.2.2.1).length ≤ 2 * (D₀ x₀ * M₀ x₀) := by
          calc _ ≤ y.2.2.1.length * (2 * M₀ x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M₀]; omega))
            _ ≤ D₀ x₀ * (2 * M₀ x₀) := Nat.mul_le_mul_right _ (by dsimp only [D₀]; omega)
            _ = 2 * (D₀ x₀ * M₀ x₀) := by ring
        have hAccE : (polyEnc y.2.2.2).length ≤ 2 * (D₀ x₀ * M₀ x₀) := by
          calc _ ≤ y.2.2.2.length * (2 * M₀ x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M₀]; omega))
            _ ≤ D₀ x₀ * (2 * M₀ x₀) := Nat.mul_le_mul_right _ (by dsimp only [D₀]; omega)
            _ = 2 * (D₀ x₀ * M₀ x₀) := by ring
        have hQP : (natEnc y.1.1).length + (natEnc y.1.2).length + 1 ≤ D₀ x₀ * M₀ x₀ := by
          rw [hyQ, hyP]
          exact le_trans (by dsimp only [M₀]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D₀]; omega))
        have h1 : 1 ≤ D₀ x₀ * M₀ x₀ := Nat.mul_pos (by dsimp only [D₀]; omega) (by dsimp only [M₀]; omega)
        dsimp only [subPrefStateEnc, W]
        rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
        clear * - hAsE hBsE hAccE hQP h1; omega
      refine ⟨by dsimp only [Tmax]; omega, hEncY, by omega, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fPolySubPrefStepFn]
      by_cases hP0 : y.1.2 = 0
      · simp [hP0]
      · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hbs : y.2.2.1 with
        | nil => simp [fPolySubPrefRawLoop]
        | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          have htlL : y.2.1.tail.length ≤ y.2.1.length := by cases y.2.1 <;> simp
          have htlM : maxBits y.2.1.tail ≤ maxBits y.2.1 := by cases y.2.1 <;> simp [maxBits]
          have hhdA : (natEnc (y.2.1.headD 0)).length ≤ maxBits y.2.1 := by
            cases y.2.1 <;> simp [maxBits, natEnc_length_zero]
          have hm : (natEnc (f2MulMod y.1.1 b y.1.2)).length < (natEnc y.1.2).length := f2MulMod_length_lt hP0
          have hx := natEnc_length_xor_le (y.2.1.headD 0) (f2MulMod y.1.1 b y.1.2)
          have hPeq : (natEnc y.1.2).length = (natEnc x₀.1.2).length := congrArg (fun n => (natEnc n).length) hyP
          rw [hbs] at hBsAcc hBsM
          simp only [List.length_cons, maxBits] at hBsAcc hBsM
          refine ⟨⟨hy1, by omega, by simp; omega, by omega, by omega, ?_⟩, ?_, by simp⟩
          · simp only [maxBits]; clear * - hhdA hm hx hPeq hAsM hAccM; omega
          · simp only [hP0, ↓reduceIte, fPolySubPrefRawLoop])

/-- `TM2Spec` for prefix-aligned subtraction `((q, P), (aTail, bTail)) ↦ fPolySubPrefix q aTail bTail P`. -/
noncomputable def tmFPolySubPrefix :
    TM2Spec (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)) polyEnc
      (fun x => fPolySubPrefix x.1.1 x.2.1 x.2.2 x.1.2) :=
  let eIn := pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)
  let mL := TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)
  let mR := TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)
  let mAs := TM2Spec.comp mR (TM2Spec.fst polyEnc polyEnc)
  let mBs := TM2Spec.comp mR (TM2Spec.snd polyEnc polyEnc)
  let mInit := TM2Spec.pair mL (TM2Spec.pair mAs (TM2Spec.pair mBs (tmListNil eIn natEnc)))
  let mFull := TM2Spec.comp (TM2Spec.comp mInit tmFPolySubPrefRawLoop) (tmListRevOnto natEnc 0 rfl)
  mFull.weaken
    (fun x => by
      dsimp only [fPolySubPrefix, mFull, mInit, mBs, mAs, mR, mL]
      by_cases hP : x.1.2 = 0
      · simp [hP]
      · simp only [hP, ↓reduceIte]; exact fPolySubPrefRawLoop_eq x.1.1 x.1.2 x.2.1 x.2.2 [])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolySubPrefix :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := (natEnc x.1.1).length + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        (x.2.2.length + 1) * (M ^ 2 + D * M))
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := (natEnc x.1.1).length + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        D * M)
      tmFPolySubPrefix := by
  let D : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let M : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    (natEnc x.1.1).length + maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => (x.2.2.length + 1) * (M x ^ 2 + D x * M x)
  let L : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x
  have hEncDM : ∀ x, (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [L, D, M]
    have haE : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hbE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hQP : (natEnc x.1.1).length + (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at haE hbE hQP h1 ⊢; clear * - haE hbE hQP h1; omega
  have hV : ValidTL (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc))
      (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ (x.2.2.length + 1) * (M x ^ 2 + D x * M x) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hLoop : HasTS
      (fun y : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        let Dy := y.2.1.length + y.2.2.1.length + y.2.2.2.length + 1
        let My := (natEnc y.1.1).length + maxBits y.2.1 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.2).length + 1
        (y.2.2.1.length + 1) * (My ^ 2 + Dy * My))
      (fun y : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)) =>
        let Dy := y.2.1.length + y.2.2.1.length + y.2.2.2.length + 1
        let My := (natEnc y.1.1).length + maxBits y.2.1 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.2).length + 1
        Dy * My)
      tmFPolySubPrefRawLoop := by
    unfold tmFPolySubPrefRawLoop
    refine hasTS_mono 120 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun y => by
        set Dy := y.2.1.length + y.2.2.1.length + y.2.2.2.length + 1
        set My := (natEnc y.1.1).length + maxBits y.2.1 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.2).length + 1
        have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
        split_ifs with hP
        · have haE : (polyEnc y.2.1).length ≤ 2 * (Dy * My) := by
            calc _ ≤ y.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
              _ = 2 * (Dy * My) := by ring
          rw [pairBitEnc_length]; simp only [polyEnc, listBitEnc, List.length_nil] at haE ⊢
          dsimp only [Dy, My] at haE h1 ⊢; clear * - haE h1; omega
        · rcases fPolySubPrefRawLoop_bounds (q := y.1.1) hP y.2.1 y.2.2.1 y.2.2.2 with ⟨hr1L, hr2L, hr1M, hr2M⟩
          set r := fPolySubPrefRawLoop y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2
          have hr1E : (polyEnc r.1).length ≤ 2 * (Dy * My) := by
            calc _ ≤ r.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
              _ = 2 * (Dy * My) := by ring
          have hr2E : (polyEnc r.2).length ≤ 2 * (Dy * My) := by
            calc _ ≤ r.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
              _ = 2 * (Dy * My) := by ring
          rw [pairBitEnc_length]
          dsimp only [Dy, My] at hr1E hr2E h1 ⊢; clear * - hr1E hr2E h1; omega⟩)
    · intro y
      set Dy := y.2.1.length + y.2.2.1.length + y.2.2.2.length + 1
      set My := (natEnc y.1.1).length + maxBits y.2.1 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.2).length + 1
      have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
      have hEncY : (subPrefStateEnc y).length ≤ 32 * (Dy * My) := by
        have h1E : (polyEnc y.2.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have h2E : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have h3E : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hQP : (natEnc y.1.1).length + (natEnc y.1.2).length + 1 ≤ Dy * My :=
          le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
        dsimp only [subPrefStateEnc]
        rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
        clear * - h1E h2E h3E hQP h1; omega
      have hSt : My ^ 2 + 40 * (Dy * My) + 1 + 1 ≤ 42 * (My ^ 2 + Dy * My) := by clear * - h1; omega
      have hMul : (y.2.2.1.length + 1) * (My ^ 2 + 40 * (Dy * My) + 1 + 1) ≤
          42 * ((y.2.2.1.length + 1) * (My ^ 2 + Dy * My)) := by
        calc _ ≤ (y.2.2.1.length + 1) * (42 * (My ^ 2 + Dy * My)) := Nat.mul_le_mul_left _ hSt
          _ = 42 * ((y.2.2.1.length + 1) * (My ^ 2 + Dy * My)) := by ring
      have hBase : Dy * My ≤ (y.2.2.1.length + 1) * (My ^ 2 + Dy * My) :=
        le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [Dy, My] at h1 hEncY hMul hBase ⊢; clear * - h1 hEncY hMul hBase; omega
    · intro y
      set Dy := y.2.1.length + y.2.2.1.length + y.2.2.2.length + 1
      set My := (natEnc y.1.1).length + maxBits y.2.1 + maxBits y.2.2.1 + maxBits y.2.2.2 + (natEnc y.1.2).length + 1
      have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
      have h1E : (polyEnc y.2.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have h2E : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have h3E : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hQP : (natEnc y.1.1).length + (natEnc y.1.2).length + 1 ≤ Dy * My :=
        le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
      dsimp only [subPrefStateEnc]
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
      dsimp only [Dy, My] at h1 h1E h2E h3E hQP ⊢; clear * - h1 h1E h2E h3E hQP; omega
  have hInit := hasTS_of_isLin hV
    (isLin_pair (isLin_fst _ _)
      (isLin_pair (isLin_comp (isLin_snd _ _) (isLin_fst _ _))
        (isLin_pair (isLin_comp (isLin_snd _ _) (isLin_snd _ _)) (isLin_tmListNil _ natEnc))))
  have hMid := hasTS_comp_gen hV 1
    (fun x => by dsimp only [T, D, M]; simp only [List.length_nil, maxBits, add_zero]; omega)
    (fun x => by dsimp only [L, D, M]; simp only [List.length_nil, maxBits, add_zero]; omega)
    hInit hLoop
  have hFull := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      split_ifs with hP
      · have haE : (listBitEnc natEnc x.2.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have hBase : D x * M x ≤ (x.2.2.length + 1) * (M x ^ 2 + D x * M x) :=
          le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
        simp only [List.length_nil, listBitEnc, zero_add, one_mul]
        dsimp only [D, M] at haE h1 hBase ⊢; clear * - haE h1 hBase; omega
      · rcases fPolySubPrefRawLoop_bounds (q := x.1.1) hP x.2.1 x.2.2 [] with ⟨hr1L, hr2L, hr1M, hr2M⟩
        set r := fPolySubPrefRawLoop x.1.1 x.1.2 x.2.1 x.2.2 []
        simp only [List.length_nil, zero_add, maxBits] at hr1L hr1M
        have hr1E : (listBitEnc natEnc r.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ r.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have hr2E : (listBitEnc natEnc r.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ r.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have hsum : (listBitEnc natEnc r.1).length + (listBitEnc natEnc r.2).length + 1 ≤ 5 * (M x ^ 2 + D x * M x) := by
          clear * - hr1E hr2E h1; omega
        have hmul : (r.1.length + 1) * ((listBitEnc natEnc r.1).length + (listBitEnc natEnc r.2).length + 1) ≤
            5 * ((x.2.2.length + 1) * (M x ^ 2 + D x * M x)) := by
          rw [hr1L]
          calc _ ≤ (x.2.2.length + 1) * (5 * (M x ^ 2 + D x * M x)) := Nat.mul_le_mul_left _ hsum
            _ = 5 * ((x.2.2.length + 1) * (M x ^ 2 + D x * M x)) := by ring
        dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      split_ifs with hP
      · have haE : (listBitEnc natEnc x.2.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        simp only [listBitEnc, List.length_nil, zero_add]
        dsimp only [D, M] at haE h1 ⊢; clear * - haE h1; omega
      · rcases fPolySubPrefRawLoop_bounds (q := x.1.1) hP x.2.1 x.2.2 [] with ⟨hr1L, hr2L, hr1M, hr2M⟩
        set r := fPolySubPrefRawLoop x.1.1 x.1.2 x.2.1 x.2.2 []
        simp only [List.length_nil, zero_add, maxBits] at hr1L hr1M
        have hr1E : (listBitEnc natEnc r.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ r.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        have hr2E : (listBitEnc natEnc r.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ r.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [D, M] at hr1E hr2E h1 ⊢; clear * - hr1E hr2E h1; omega)
    hMid (hasTS_tmListRevOnto natEnc 0 rfl)
  unfold tmFPolySubPrefix
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl) (hasTS_weaken _ hFull)

/-- Inner Euclidean long-division loop for MSB-first polynomials over `𝔽₂[x]/(P)`. -/
def fPolyDivModLoop (invLead P : ℕ) (bTail : List ℕ) : ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, cur, qRev => (fPolyTrim qRev.reverse, fPolyTrim cur)
  | steps + 1, cur, qRev =>
      let q := f2MulMod (cur.headD 0) invLead P
      let cur' := fPolySubPrefix q cur.tail bTail P
      fPolyDivModLoop invLead P bTail steps cur' (q :: qRev)

/-- Polynomial Euclidean division `(a / b, a % b)` over `𝔽₂[x]/(P)` (MSB-first). -/
def fPolyDivMod (a b : List ℕ) (R₂ P : ℕ) : List ℕ × List ℕ :=
  let at_ := fPolyTrim a
  let bt := fPolyTrim b
  if P = 0 then ([], at_)
  else if bt.isEmpty then ([], at_)
  else if at_.length < bt.length then ([], at_)
  else
    let invLead := f2Inv (bt.headD 0) R₂ P
    let steps := at_.length - bt.length + 1
    fPolyDivModLoop invLead P bt.tail steps at_ []

private lemma fPolyDivModLoop_bounds {invLead P : ℕ} (hP : P ≠ 0) (bTail : List ℕ) :
    ∀ (steps : ℕ) (cur qRev : List ℕ), cur.length = steps + bTail.length →
      let res := fPolyDivModLoop invLead P bTail steps cur qRev
      PolyTrimmed res.1 ∧ PolyTrimmed res.2 ∧
      res.1.length ≤ steps + qRev.length ∧
      res.2.length ≤ bTail.length ∧
      maxBits res.1 ≤ max (maxBits qRev) ((natEnc P).length - 1) ∧
      maxBits res.2 ≤ max (maxBits cur) ((natEnc P).length - 1) := by
  intro steps
  induction steps with
  | zero =>
    intro cur qRev hlen
    dsimp only [fPolyDivModLoop]
    refine ⟨fPolyTrim_trimmed _, fPolyTrim_trimmed _,
      le_trans (fPolyTrim_length_le _) (by simp),
      le_trans (fPolyTrim_length_le _) (by omega),
      le_trans (fPolyTrim_maxBits_le _) (by rw [maxBits_reverse]; exact le_max_left _ _),
      le_trans (fPolyTrim_maxBits_le _) (le_max_left _ _)⟩
  | succ s ih =>
    intro cur qRev hlen
    dsimp only [fPolyDivModLoop]
    have hcur_pos : 0 < cur.length := by omega
    have htail_len : cur.tail.length = s + bTail.length := by
      cases cur with | nil => simp at hcur_pos | cons _ _ => simp at hlen ⊢; omega
    have hcur'_len : (fPolySubPrefix (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P).length =
        s + bTail.length := by
      rw [fPolySubPrefix_length _ _ _ _ (by omega), htail_len]
    have hrec := ih (fPolySubPrefix (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P)
      (f2MulMod (cur.headD 0) invLead P :: qRev) hcur'_len
    have htlM : maxBits cur.tail ≤ maxBits cur := by cases cur <;> simp [maxBits]
    have hcur'M : maxBits (fPolySubPrefix (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P) ≤
        max (maxBits cur) ((natEnc P).length - 1) :=
      le_trans (fPolySubPrefix_maxBits_lt hP _ _) (by omega)
    have hqM : (natEnc (f2MulMod (cur.headD 0) invLead P)).length < (natEnc P).length := f2MulMod_length_lt hP
    have hqRevM : maxBits (f2MulMod (cur.headD 0) invLead P :: qRev) ≤
        max (maxBits qRev) ((natEnc P).length - 1) := by simp only [maxBits]; omega
    rcases hrec with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [List.length_cons] at h3
    exact ⟨h1, h2, by omega, h4, by omega, by omega⟩

lemma fPolyDivMod_trimmed (a b : List ℕ) (R₂ P : ℕ) :
    PolyTrimmed (fPolyDivMod a b R₂ P).1 ∧ PolyTrimmed (fPolyDivMod a b R₂ P).2 := by
  unfold fPolyDivMod; dsimp only
  by_cases hP : P = 0
  · simp only [hP, ↓reduceIte]; exact ⟨trivial, fPolyTrim_trimmed a⟩
  · simp only [hP, ↓reduceIte]
    by_cases hbt : (fPolyTrim b).isEmpty = true
    · simp only [hbt, ↓reduceIte]; exact ⟨trivial, fPolyTrim_trimmed a⟩
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (fPolyTrim a).length < (fPolyTrim b).length
      · simp only [hlt, ↓reduceIte]; exact ⟨trivial, fPolyTrim_trimmed a⟩
      · simp only [hlt, ↓reduceIte]
        have hbt_ne : fPolyTrim b ≠ [] := fun h => hbt (by simp [h])
        have htl : (fPolyTrim b).tail.length = (fPolyTrim b).length - 1 := by
          cases h : fPolyTrim b with | nil => exact absurd h hbt_ne | cons _ _ => simp
        have hbt_pos : 0 < (fPolyTrim b).length := List.length_pos_iff.mpr hbt_ne
        have hlen : (fPolyTrim a).length =
            ((fPolyTrim a).length - (fPolyTrim b).length + 1) + (fPolyTrim b).tail.length := by omega
        have h := fPolyDivModLoop_bounds (invLead := f2Inv ((fPolyTrim b).headD 0) R₂ P) hP
          (fPolyTrim b).tail ((fPolyTrim a).length - (fPolyTrim b).length + 1) (fPolyTrim a) [] hlen
        exact ⟨h.1, h.2.1⟩

lemma fPolyDivMod_length_le (a b : List ℕ) (R₂ P : ℕ) :
    (fPolyDivMod a b R₂ P).1.length ≤ a.length ∧
    (fPolyDivMod a b R₂ P).2.length ≤ a.length ∧
    (fPolyTrim b ≠ [] → (fPolyDivMod a b R₂ P).1.length ≤ a.length - (fPolyTrim b).length + 1) ∧
    (P ≠ 0 → fPolyTrim b ≠ [] → (fPolyDivMod a b R₂ P).2.length < (fPolyTrim b).length) := by
  unfold fPolyDivMod; dsimp only
  have haL := fPolyTrim_length_le a
  by_cases hP : P = 0
  · simp [hP, haL]
  · simp only [hP, ↓reduceIte]
    by_cases hbt : (fPolyTrim b).isEmpty = true
    · have hbt0 : fPolyTrim b = [] := List.isEmpty_iff.mp hbt
      simp [hbt0, haL]
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      have hbt_ne : fPolyTrim b ≠ [] := fun h => hbt (by simp [h])
      have hbt_pos : 0 < (fPolyTrim b).length := List.length_pos_iff.mpr hbt_ne
      by_cases hlt : (fPolyTrim a).length < (fPolyTrim b).length
      · simp only [hlt, ↓reduceIte]; exact ⟨by simp, haL, fun _ => by simp, fun _ _ => trivial⟩
      · simp only [hlt, ↓reduceIte]
        have htl : (fPolyTrim b).tail.length = (fPolyTrim b).length - 1 := by
          cases h' : fPolyTrim b with | nil => exact absurd h' hbt_ne | cons _ _ => simp
        have hlen : (fPolyTrim a).length =
            ((fPolyTrim a).length - (fPolyTrim b).length + 1) + (fPolyTrim b).tail.length := by omega
        have h := fPolyDivModLoop_bounds (invLead := f2Inv ((fPolyTrim b).headD 0) R₂ P) hP
          (fPolyTrim b).tail ((fPolyTrim a).length - (fPolyTrim b).length + 1) (fPolyTrim a) [] hlen
        simp only [List.length_nil, add_zero] at h
        refine ⟨by omega, by omega, fun _ => by omega, fun _ _ => by omega⟩

lemma fPolyDivMod_maxBits_lt {P : ℕ} (hP : P ≠ 0) (a b : List ℕ) (R₂ : ℕ) :
    maxBits (fPolyDivMod a b R₂ P).1 ≤ (natEnc P).length - 1 ∧
    maxBits (fPolyDivMod a b R₂ P).2 ≤ max (maxBits a) ((natEnc P).length - 1) := by
  unfold fPolyDivMod; dsimp only; simp only [hP, ↓reduceIte]
  have haM := fPolyTrim_maxBits_le a
  by_cases hbt : (fPolyTrim b).isEmpty = true
  · simp only [hbt, ↓reduceIte, maxBits]; exact ⟨Nat.zero_le _, le_trans haM (le_max_left _ _)⟩
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    have hbt_ne : fPolyTrim b ≠ [] := fun h => hbt (by simp [h])
    have hbt_pos : 0 < (fPolyTrim b).length := List.length_pos_iff.mpr hbt_ne
    by_cases hlt : (fPolyTrim a).length < (fPolyTrim b).length
    · simp only [hlt, ↓reduceIte]; exact ⟨Nat.zero_le _, le_trans haM (le_max_left _ _)⟩
    · simp only [hlt, ↓reduceIte]
      have htl : (fPolyTrim b).tail.length = (fPolyTrim b).length - 1 := by
        cases h' : fPolyTrim b with | nil => exact absurd h' hbt_ne | cons _ _ => simp
      have hlen : (fPolyTrim a).length =
          ((fPolyTrim a).length - (fPolyTrim b).length + 1) + (fPolyTrim b).tail.length := by omega
      have h := fPolyDivModLoop_bounds (invLead := f2Inv ((fPolyTrim b).headD 0) R₂ P) hP
        (fPolyTrim b).tail ((fPolyTrim a).length - (fPolyTrim b).length + 1) (fPolyTrim a) [] hlen
      simp only [maxBits] at h
      exact ⟨by omega, by omega⟩

lemma fPolyDivMod_maxBits_le (a b : List ℕ) (R₂ P : ℕ) :
    maxBits (fPolyDivMod a b R₂ P).1 ≤ (natEnc P).length ∧
    maxBits (fPolyDivMod a b R₂ P).2 ≤ max (maxBits a) (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; unfold fPolyDivMod; dsimp only; simp only [↓reduceIte, maxBits]
    exact ⟨Nat.zero_le _, le_trans (fPolyTrim_maxBits_le a) (le_max_left _ _)⟩
  · have h := fPolyDivMod_maxBits_lt hP a b R₂; exact ⟨by omega, by omega⟩

private lemma polyOfList_fPolyDivModLoop {P R₂ b0 : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (hb0_pos : 0 < b0) (hb0_lt : b0 < 2 ^ R₂) (bTail : List ℕ) :
    ∀ (steps : ℕ) (cur qRev : List ℕ), cur.length = steps + bTail.length →
      let res := fPolyDivModLoop (f2Inv b0 R₂ P) P bTail steps cur qRev
      polyOfList P qRev.reverse * Polynomial.X ^ steps * polyOfList P (b0 :: bTail) + polyOfList P cur =
        polyOfList P res.1 * polyOfList P (b0 :: bTail) + polyOfList P res.2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have _ : CharP (AdjoinRoot (natToPolyF2 P)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (natToPolyF2 P))).injective 2
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hb0_ne : mkF P b0 ≠ 0 := mkF_ne_zero_of_lt hdeg hb0_pos hb0_lt
  have hinv : mkF P (f2Inv b0 R₂ P) = (mkF P b0)⁻¹ := mkF_f2Inv hIrr hdeg hR₂ hb0_pos hb0_lt
  intro steps
  induction steps with
  | zero =>
    intro cur qRev _
    simp [fPolyDivModLoop, polyOfList_fPolyTrim]
  | succ s ih =>
    intro cur qRev hlen
    dsimp only [fPolyDivModLoop]
    cases cur with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons c curTail =>
      simp only [List.length_cons] at hlen
      simp only [List.headD_cons, List.tail_cons]
      have htail_len : curTail.length = s + bTail.length := by omega
      have hcur'_len : (fPolySubPrefix (f2MulMod c (f2Inv b0 R₂ P) P) curTail bTail P).length =
          s + bTail.length := by
        rw [fPolySubPrefix_length _ _ _ _ (by omega), htail_len]
      rw [← ih (fPolySubPrefix (f2MulMod c (f2Inv b0 R₂ P) P) curTail bTail P)
        (f2MulMod c (f2Inv b0 R₂ P) P :: qRev) hcur'_len]
      rw [polyOfList_fPolySubPrefix hP curTail bTail (by omega)]
      simp only [List.reverse_cons, polyOfList_append, polyOfList_cons, List.length_singleton,
        List.length_nil, pow_zero, pow_one, mul_one, polyOfList_nil, add_zero, htail_len,
        Nat.add_sub_cancel]
      have hq_mul : mkF P (f2MulMod c (f2Inv b0 R₂ P) P) * mkF P b0 = mkF P c := by
        rw [mkF_f2MulMod, hinv, mul_assoc, inv_mul_cancel₀ hb0_ne, mul_one]
      have hchar2 : ∀ u : Polynomial (AdjoinRoot (natToPolyF2 P)), u + u = 0 := CharTwo.add_self_eq_zero
      have hqB : Polynomial.C (mkF P (f2MulMod c (f2Inv b0 R₂ P) P)) * Polynomial.X ^ s *
          (Polynomial.C (mkF P b0) * Polynomial.X ^ bTail.length + polyOfList P bTail) =
          Polynomial.C (mkF P c) * Polynomial.X ^ (s + bTail.length) +
          Polynomial.C (mkF P (f2MulMod c (f2Inv b0 R₂ P) P)) * Polynomial.X ^ s * polyOfList P bTail := by
        have h1 : Polynomial.C (mkF P (f2MulMod c (f2Inv b0 R₂ P) P)) * Polynomial.C (mkF P b0) =
            Polynomial.C (mkF P c) := by rw [← map_mul, hq_mul]
        have h2 : (Polynomial.X : Polynomial (AdjoinRoot (natToPolyF2 P))) ^ s * Polynomial.X ^ bTail.length =
            Polynomial.X ^ (s + bTail.length) := (pow_add _ _ _).symm
        calc _ = (Polynomial.C (mkF P (f2MulMod c (f2Inv b0 R₂ P) P)) * Polynomial.C (mkF P b0)) *
              (Polynomial.X ^ s * Polynomial.X ^ bTail.length) +
              Polynomial.C (mkF P (f2MulMod c (f2Inv b0 R₂ P) P)) * Polynomial.X ^ s * polyOfList P bTail := by ring
          _ = _ := by rw [h1, h2]
      set term := Polynomial.C (mkF P (f2MulMod c (f2Inv b0 R₂ P) P)) * Polynomial.X ^ s * polyOfList P bTail
      have hzero : term + term = 0 := hchar2 term
      have hpow1 : (Polynomial.X : Polynomial (AdjoinRoot (natToPolyF2 P))) ^ (s + 1) =
          Polynomial.X * Polynomial.X ^ s := pow_succ' _ _
      rw [hpow1]
      linear_combination -hqB - hzero

/-- **Exact Algebraic Specification of `fPolyDivMod`**:
For irreducible degree-`R₂` `P` (`R₂ ≥ 1`), `PolyBounded R₂ b`, and `polyOfList P b ≠ 0`,
`fPolyDivMod a b R₂ P` computes `(polyOfList P a / polyOfList P b, polyOfList P a % polyOfList P b)`! -/
theorem polyOfList_fPolyDivMod {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (a : List ℕ) {b : List ℕ} (hb : PolyBounded R₂ b) (hb_ne : polyOfList P b ≠ 0) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fPolyDivMod a b R₂ P).1 = polyOfList P a / polyOfList P b ∧
    polyOfList P (fPolyDivMod a b R₂ P).2 = polyOfList P a % polyOfList P b := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hbt_tr := fPolyTrim_trimmed b
  have hbt_bd : PolyBounded R₂ (fPolyTrim b) :=
    maxBits_le_iff.mp (le_trans (fPolyTrim_maxBits_le b) (maxBits_le_iff.mpr hb))
  have hbt_eq : polyOfList P (fPolyTrim b) = polyOfList P b := polyOfList_fPolyTrim P b
  have hbt_ne : fPolyTrim b ≠ [] := fun h0 => hb_ne (by rw [← hbt_eq, h0, polyOfList_nil])
  cases hbt_cons : fPolyTrim b with
  | nil => exact absurd hbt_cons hbt_ne
  | cons b0 bTail =>
    rw [hbt_cons] at hbt_tr hbt_bd hbt_eq
    have hb0_pos : 0 < b0 := Nat.pos_of_ne_zero hbt_tr
    have hb0_lt : b0 < 2 ^ R₂ := polyBounded_lt_two_pow hbt_bd b0 (List.mem_cons_self ..)
    have hb0_ne : mkF P b0 ≠ 0 := mkF_ne_zero_of_lt hdeg hb0_pos hb0_lt
    have hdeg_b : (polyOfList P b).natDegree = bTail.length := by
      rw [← hbt_eq, polyOfList_natDegree_eq hb0_ne]
    -- Show `polyOfList P a = q * polyOfList P b + r` and `r.degree < (polyOfList P b).degree`.
    have hdiv_rem :
        polyOfList P a = polyOfList P (fPolyDivMod a b R₂ P).1 * polyOfList P b +
          polyOfList P (fPolyDivMod a b R₂ P).2 ∧
        (polyOfList P (fPolyDivMod a b R₂ P).2).degree < (polyOfList P b).degree := by
      unfold fPolyDivMod; dsimp only; simp only [hP, ↓reduceIte, hbt_cons, List.isEmpty_cons,
        Bool.false_eq_true, List.headD_cons, List.tail_cons, List.length_cons]
      by_cases hlt : (fPolyTrim a).length < bTail.length + 1
      · simp only [hlt, ↓reduceIte, polyOfList_nil, zero_mul, zero_add]
        refine ⟨(polyOfList_fPolyTrim P a).symm, ?_⟩
        rw [polyOfList_fPolyTrim]
        by_cases ha0 : polyOfList P a = 0
        · rw [ha0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_ne]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree ha0, Polynomial.degree_eq_natDegree hb_ne, hdeg_b]
          have hne_a : fPolyTrim a ≠ [] := fun h0 => ha0 (by rw [← polyOfList_fPolyTrim P a, h0]; rfl)
          have hlt_a := polyOfList_natDegree_lt P hne_a
          rw [polyOfList_fPolyTrim] at hlt_a
          exact_mod_cast (by omega : (polyOfList P a).natDegree < bTail.length)
      · simp only [hlt, ↓reduceIte]
        have hlen : (fPolyTrim a).length = ((fPolyTrim a).length - (bTail.length + 1) + 1) + bTail.length := by omega
        have heq := polyOfList_fPolyDivModLoop hIrr hdeg hR₂ hb0_pos hb0_lt bTail
          ((fPolyTrim a).length - (bTail.length + 1) + 1) (fPolyTrim a) [] hlen
        simp only [List.reverse_nil, polyOfList_nil, zero_mul, zero_add, polyOfList_fPolyTrim, hbt_eq] at heq
        have hbd := fPolyDivModLoop_bounds (invLead := f2Inv b0 R₂ P) hP bTail
          ((fPolyTrim a).length - (bTail.length + 1) + 1) (fPolyTrim a) [] hlen
        refine ⟨heq, ?_⟩
        set r := (fPolyDivModLoop (f2Inv b0 R₂ P) P bTail ((fPolyTrim a).length - (bTail.length + 1) + 1) (fPolyTrim a) []).2
        by_cases hr0 : polyOfList P r = 0
        · rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hb_ne]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hb_ne, hdeg_b]
          have hr_ne : r ≠ [] := fun h0 => hr0 (by rw [h0]; rfl)
          have hlt_r := polyOfList_natDegree_lt P hr_ne
          have hle_r : r.length ≤ bTail.length := hbd.2.2.2.1
          exact_mod_cast (by omega : (polyOfList P r).natDegree < bTail.length)
    -- Deduce uniqueness of `(q, r)` in `Polynomial F`!
    rcases hdiv_rem with ⟨hdecomp, hr_deg⟩
    have hEuc := EuclideanDomain.div_add_mod (polyOfList P a) (polyOfList P b)
    have hrem_deg : (polyOfList P a % polyOfList P b).degree < (polyOfList P b).degree :=
      Polynomial.degree_mod_lt _ hb_ne
    have hq_eq : polyOfList P (fPolyDivMod a b R₂ P).1 = polyOfList P a / polyOfList P b := by
      by_contra hne
      have hdiff_ne : polyOfList P (fPolyDivMod a b R₂ P).1 - polyOfList P a / polyOfList P b ≠ 0 :=
        sub_ne_zero.mpr hne
      have hrel : (polyOfList P (fPolyDivMod a b R₂ P).1 - polyOfList P a / polyOfList P b) * polyOfList P b =
          polyOfList P a % polyOfList P b - polyOfList P (fPolyDivMod a b R₂ P).2 := by
        linear_combination -hdecomp + hEuc.symm
      have hge : (polyOfList P b).degree ≤
          ((polyOfList P (fPolyDivMod a b R₂ P).1 - polyOfList P a / polyOfList P b) * polyOfList P b).degree := by
        rw [Polynomial.degree_mul, add_comm]
        have h0 : (0 : WithBot ℕ) ≤ (polyOfList P (fPolyDivMod a b R₂ P).1 - polyOfList P a / polyOfList P b).degree :=
          Polynomial.zero_le_degree_iff.mpr hdiff_ne
        simpa using add_le_add_right h0 (polyOfList P b).degree
      have hlt_d : (polyOfList P a % polyOfList P b - polyOfList P (fPolyDivMod a b R₂ P).2).degree <
          (polyOfList P b).degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hrem_deg hr_deg)
      rw [hrel] at hge
      exact not_lt_of_ge hge hlt_d
    refine ⟨hq_eq, ?_⟩
    rw [hq_eq] at hdecomp
    linear_combination -hdecomp - hEuc

private abbrev divStateEnc : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc polyEnc) (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))

private def fPolyDivModStepFn (x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ))) :
    (((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ))) ⊕ (List ℕ × List ℕ) :=
  if decide (x.1.1.2 = 0) then .inr ([], x.2.2.1)
  else if decide (x.2.1 = 0) then .inr (x.2.2.2, x.2.2.1)
  else
    let q := f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2
    let cur' := fPolySubPrefix q x.2.2.1.tail x.1.2 x.1.1.2
    .inl (x.1, (x.2.1 - 1, (cur', q :: x.2.2.2)))

private noncomputable def tmFPolyDivModStep :
    TM2Spec divStateEnc (sumBitEnc divStateEnc (pairBitEnc polyEnc polyEnc)) fPolyDivModStepFn :=
  let mL := TM2Spec.fst (pairBitEnc nat2Enc polyEnc) (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
  let mR := TM2Spec.snd (pairBitEnc nat2Enc polyEnc) (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))
  let mInvP := TM2Spec.comp mL (TM2Spec.fst nat2Enc polyEnc)
  let mInv := TM2Spec.comp mInvP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mInvP (TM2Spec.snd natEnc natEnc)
  let mBTail := TM2Spec.comp mL (TM2Spec.snd nat2Enc polyEnc)
  let mSteps := TM2Spec.comp mR (TM2Spec.fst natEnc (pairBitEnc polyEnc polyEnc))
  let mCQ := TM2Spec.comp mR (TM2Spec.snd natEnc (pairBitEnc polyEnc polyEnc))
  let mCur := TM2Spec.comp mCQ (TM2Spec.fst polyEnc polyEnc)
  let mQRev := TM2Spec.comp mCQ (TM2Spec.snd polyEnc polyEnc)
  let mHd := TM2Spec.comp mCur (tmListHeadD natEnc 0 rfl)
  let mTl := TM2Spec.comp mCur (tmListTail natEnc 0 rfl)
  let mQ := TM2Spec.comp (TM2Spec.pair mHd (TM2Spec.pair mInv mP)) tmF2MulMod
  let mCur' := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQ mP) (TM2Spec.pair mTl mBTail)) tmFPolySubPrefix
  let mQRev' := TM2Spec.comp (TM2Spec.pair mQ mQRev) (tmListCons natEnc)
  let mNext := TM2Spec.comp
    (TM2Spec.pair mL (TM2Spec.pair (TM2Spec.comp mSteps tmSub1) (TM2Spec.pair mCur' mQRev')))
    (tmInl divStateEnc (pairBitEnc polyEnc polyEnc))
  let mRaw := TM2Spec.cond (TM2Spec.comp mP tmIsZero)
    (TM2Spec.comp (TM2Spec.pair (tmListNil divStateEnc natEnc) mCur)
      (tmInr divStateEnc (pairBitEnc polyEnc polyEnc)))
    (TM2Spec.cond (TM2Spec.comp mSteps tmIsZero)
      (TM2Spec.comp (TM2Spec.pair mQRev mCur) (tmInr divStateEnc (pairBitEnc polyEnc polyEnc)))
      mNext)
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyDivModStep :
    HasTS
      (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let D := x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
        let M := (natEnc x.1.1.1).length + (natEnc x.1.1.2).length +
          maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + 1
        D * M ^ 2 + D ^ 2 * M + (natEnc x.2.1).length)
      (fun x : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let D := x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
        let M := (natEnc x.1.1.1).length + (natEnc x.1.1.2).length +
          maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + 1
        D * M + (natEnc x.2.1).length)
      tmFPolyDivModStep := by
  let D : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    x.1.2.length + x.2.2.1.length + x.2.2.2.length + 1
  let M : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    (natEnc x.1.1.1).length + (natEnc x.1.1.2).length +
      maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + 1
  let T : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    D x * M x ^ 2 + D x ^ 2 * M x + (natEnc x.2.1).length
  let L : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    D x * M x + (natEnc x.2.1).length
  have hEncDM : ∀ x, (divStateEnc x).length + 1 ≤ 32 * L x := fun x => by
    dsimp only [divStateEnc, L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have hBT : (polyEnc x.1.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.1.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hC : (polyEnc x.2.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hQ : (polyEnc x.2.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hIP : (natEnc x.1.1.1).length + (natEnc x.1.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
    dsimp only [D, M] at h1 hBT hC hQ hIP ⊢; clear * - h1 hBT hC hQ hIP; omega
  have hV : ValidTL divStateEnc (fun x => 32 * T x) (fun x => 32 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x * M x ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [M]; nlinarith)
    omega
  have hL : IsLin (TM2Spec.fst (pairBitEnc nat2Enc polyEnc) (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))) := isLin_fst _ _
  have hR : IsLin (TM2Spec.snd (pairBitEnc nat2Enc polyEnc) (pairBitEnc natEnc (pairBitEnc polyEnc polyEnc))) := isLin_snd _ _
  have hInvP := isLin_comp hL (isLin_fst nat2Enc polyEnc)
  have hInv := isLin_comp hInvP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hInvP (isLin_snd natEnc natEnc)
  have hBTail := isLin_comp hL (isLin_snd nat2Enc polyEnc)
  have hSteps := isLin_comp hR (isLin_fst natEnc (pairBitEnc polyEnc polyEnc))
  have hCQ := isLin_comp hR (isLin_snd natEnc (pairBitEnc polyEnc polyEnc))
  have hCur := isLin_comp hCQ (isLin_fst polyEnc polyEnc)
  have hQRev := isLin_comp hCQ (isLin_snd polyEnc polyEnc)
  have hHd := isLin_comp hCur (isLin_tmListHeadD natEnc 0 rfl)
  have hTl := isLin_comp hCur (isLin_tmListTail natEnc 0 rfl)
  have hQ := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hhd : (natEnc (x.2.2.1.headD 0)).length ≤ maxBits x.2.2.1 := by
        cases x.2.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
      have hsq : ((natEnc (x.2.2.1.headD 0)).length + (natEnc x.1.1.1).length + (natEnc x.1.1.2).length + 1) ^ 2 ≤ M x ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hDM : M x ^ 2 ≤ D x * M x ^ 2 := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      dsimp only [D, M] at hsq hDM ⊢; clear * - hsq hDM; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hhd : (natEnc (x.2.2.1.headD 0)).length ≤ maxBits x.2.2.1 := by
        cases x.2.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
      have hM : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      dsimp only [D, M] at hM ⊢; clear * - hhd hM; omega)
    (hasTS_of_isLin hV (isLin_pair hHd (isLin_pair hInv hP))) hasTS_tmF2MulMod
  have hCur' := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hqL : (natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length ≤ M x := by
        have hm := f2MulMod_length_le (x.2.2.1.headD 0) x.1.1.1 x.1.1.2
        have hhd : (natEnc (x.2.2.1.headD 0)).length ≤ maxBits x.2.2.1 := by
          cases x.2.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
        dsimp only [M]; omega
      have htlL : x.2.2.1.tail.length ≤ x.2.2.1.length := by cases x.2.2.1 <;> simp
      have htlM : maxBits x.2.2.1.tail ≤ maxBits x.2.2.1 := by cases x.2.2.1 <;> simp [maxBits]
      have hD' : x.2.2.1.tail.length + x.1.2.length + 1 ≤ D x := by dsimp only [D]; omega
      have hM' : (natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
          maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1 ≤ 2 * M x := by
        dsimp only [M] at hqL ⊢; omega
      have hsq : ((natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
          maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
        calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hM' 2
          _ = 4 * M x ^ 2 := by ring
      have hDM' : (x.2.2.1.tail.length + x.1.2.length + 1) *
          ((natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
            maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1) ≤ 2 * (D x * M x) := by
        calc _ ≤ D x * (2 * M x) := Nat.mul_le_mul hD' hM'
          _ = 2 * (D x * M x) := by ring
      have hmul : (x.1.2.length + 1) *
          (((natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
              maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1) ^ 2 +
            (x.2.2.1.tail.length + x.1.2.length + 1) *
              ((natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
                maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1)) ≤
          4 * (D x * M x ^ 2) + 2 * (D x ^ 2 * M x) := by
        calc _ ≤ D x * (4 * M x ^ 2 + 2 * (D x * M x)) := Nat.mul_le_mul (by dsimp only [D]; omega) (by clear * - hsq hDM'; omega)
          _ = 4 * (D x * M x ^ 2) + 2 * (D x ^ 2 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hqL : (natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length ≤ M x := by
        have hm := f2MulMod_length_le (x.2.2.1.headD 0) x.1.1.1 x.1.1.2
        have hhd : (natEnc (x.2.2.1.headD 0)).length ≤ maxBits x.2.2.1 := by
          cases x.2.2.1 with | nil => simp [natEnc_length_zero] | cons a as => simp [maxBits]
        dsimp only [M]; omega
      have htlL : x.2.2.1.tail.length ≤ x.2.2.1.length := by cases x.2.2.1 <;> simp
      have htlM : maxBits x.2.2.1.tail ≤ maxBits x.2.2.1 := by cases x.2.2.1 <;> simp [maxBits]
      have hD' : x.2.2.1.tail.length + x.1.2.length + 1 ≤ D x := by dsimp only [D]; omega
      have hM' : (natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
          maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1 ≤ 2 * M x := by
        dsimp only [M] at hqL ⊢; omega
      have hDM' : (x.2.2.1.tail.length + x.1.2.length + 1) *
          ((natEnc (f2MulMod (x.2.2.1.headD 0) x.1.1.1 x.1.1.2)).length +
            maxBits x.2.2.1.tail + maxBits x.1.2 + (natEnc x.1.1.2).length + 1) ≤ 2 * (D x * M x) := by
        calc _ ≤ D x * (2 * M x) := Nat.mul_le_mul hD' hM'
          _ = 2 * (D x * M x) := by ring
      dsimp only [D, M] at hDM' ⊢; clear * - hDM'; omega)
    (hasTS_pair hV (hasTS_pair hV hQ (hasTS_of_isLin hV hP)) (hasTS_pair hV (hasTS_of_isLin hV hTl) (hasTS_of_isLin hV hBTail)))
    hasTS_tmFPolySubPrefix
  have hQRev' := hasTS_comp_lin hV (hasTS_pair hV hQ (hasTS_of_isLin hV hQRev)) (isLin_tmListCons natEnc)
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV hL)
      (hasTS_pair hV (hasTS_of_isLin hV (isLin_comp hSteps isLin_tmSub1)) (hasTS_pair hV hCur' hQRev')))
    (isLin_inl divStateEnc (pairBitEnc polyEnc polyEnc))
  unfold tmFPolyDivModStep
  exact hasTS_mono 32 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero))
      (hasTS_of_isLin hV (isLin_comp (isLin_pair (isLin_tmListNil _ natEnc) hCur) (isLin_inr _ _)))
      (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hSteps isLin_tmIsZero))
        (hasTS_of_isLin hV (isLin_comp (isLin_pair hQRev hCur) (isLin_inr _ _))) hNext)))

private def fPolyDivModRawLoop (invLead P : ℕ) (bTail : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, cur, qRev => (qRev, cur)
  | steps + 1, cur, qRev =>
      let q := f2MulMod (cur.headD 0) invLead P
      let cur' := fPolySubPrefix q cur.tail bTail P
      fPolyDivModRawLoop invLead P bTail steps cur' (q :: qRev)

private lemma fPolyDivModRawLoop_eq (invLead P : ℕ) (bTail : List ℕ) (steps : ℕ) (cur qRev : List ℕ) :
    let r := fPolyDivModRawLoop invLead P bTail steps cur qRev
    (fPolyTrim r.1.reverse, fPolyTrim r.2) = fPolyDivModLoop invLead P bTail steps cur qRev := by
  induction steps generalizing cur qRev with
  | zero => rfl
  | succ s ih => exact ih _ _

private lemma fPolyDivModRawLoop_bounds {invLead P : ℕ} (hP : P ≠ 0) (bTail : List ℕ) :
    ∀ (steps : ℕ) (cur qRev : List ℕ),
      let r := fPolyDivModRawLoop invLead P bTail steps cur qRev
      r.1.length = steps + qRev.length ∧
      r.2.length ≤ max cur.length bTail.length ∧
      maxBits r.1 ≤ max (maxBits qRev) (natEnc P).length ∧
      maxBits r.2 ≤ max (maxBits cur) (natEnc P).length := by
  intro steps
  induction steps with
  | zero => intro cur qRev; simp [fPolyDivModRawLoop]
  | succ s ih =>
    intro cur qRev
    dsimp only [fPolyDivModRawLoop]
    have hq := f2MulMod_length_lt (a := cur.headD 0) (b := invLead) hP
    have hcur'M : maxBits (fPolySubPrefix (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P) ≤
        max (maxBits cur) (natEnc P).length := by
      have h1 := fPolySubPrefix_maxBits_le (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P
      have h2 : maxBits cur.tail ≤ maxBits cur := by cases cur <;> simp [maxBits]
      omega
    have hcur'L : (fPolySubPrefix (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P).length ≤
        max cur.tail.length bTail.length := by
      unfold fPolySubPrefix; simp only [hP, ↓reduceIte]
      have hlen : ∀ (as bs acc : List ℕ),
          (fPolySubPrefixLoop (f2MulMod (cur.headD 0) invLead P) P as bs acc).length ≤
            acc.length + max as.length bs.length := by
        intro as bs
        induction bs generalizing as with
        | nil => intro acc; simp [fPolySubPrefixLoop]
        | cons b bs' ihb =>
          intro acc; simp only [fPolySubPrefixLoop]
          have h := ihb as.tail ((as.headD 0 ^^^ f2MulMod (f2MulMod (cur.headD 0) invLead P) b P) :: acc)
          have htl : as.tail.length = as.length - 1 := by cases as <;> simp
          simp only [List.length_cons] at h ⊢; omega
      simpa using hlen cur.tail bTail []
    have hrec := ih (fPolySubPrefix (f2MulMod (cur.headD 0) invLead P) cur.tail bTail P)
      (f2MulMod (cur.headD 0) invLead P :: qRev)
    have htl_le : cur.tail.length ≤ cur.length := by cases cur <;> simp
    simp only [List.length_cons, maxBits] at hrec ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩

private noncomputable def tmFPolyDivModRawLoop :
    TM2Spec divStateEnc (pairBitEnc polyEnc polyEnc)
      (fun x => if x.1.1.2 = 0 then ([], x.2.2.1)
        else fPolyDivModRawLoop x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let D₀ : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    x.1.2.length + x.2.1 + x.2.2.1.length + x.2.2.2.length + 1
  let M₀ : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    (natEnc x.1.1.1).length + (natEnc x.1.1.2).length +
      maxBits x.1.2 + maxBits x.2.2.1 + maxBits x.2.2.2 + 1
  let W : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    160 * (D₀ x * M₀ x) + 8 * (natEnc x.2.1).length
  let Tmax : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) → ℕ := fun x =>
    32 * (D₀ x * M₀ x ^ 2) + 32 * (D₀ x ^ 2 * M₀ x) + W x
  tmLoopTS
    (fun x => if x.1.1.2 = 0 then ([], x.2.2.1)
      else fPolyDivModRawLoop x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    tmFPolyDivModStep hasTS_tmFPolyDivModStep
    (fun x₀ y => y.1 = x₀.1 ∧
      y.2.1 ≤ x₀.2.1 ∧
      y.2.2.1.length ≤ max x₀.2.2.1.length x₀.1.2.length ∧
      y.2.1 + y.2.2.2.length = x₀.2.1 + x₀.2.2.2.length ∧
      maxBits y.2.2.1 ≤ max (maxBits x₀.2.2.1) (natEnc x₀.1.1.2).length ∧
      maxBits y.2.2.2 ≤ max (maxBits x₀.2.2.2) (natEnc x₀.1.1.2).length)
    (fun y => y.2.1) (fun x₀ => x₀.2.1 + 1) Tmax W
    (fun _ => ⟨rfl, le_rfl, le_max_left _ _, rfl, le_max_left _ _, le_max_left _ _⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hstLe, hcurL, hqSum, hcurM, hqM⟩
      have hyInv : y.1.1.1 = x₀.1.1.1 := congrArg (fun p => p.1.1) hy1
      have hyP : y.1.1.2 = x₀.1.1.2 := congrArg (fun p => p.1.2) hy1
      have hyBT : y.1.2 = x₀.1.2 := congrArg Prod.snd hy1
      have hstEnc : (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length := natEnc_length_mono hstLe
      have hDy : y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1 ≤ 2 * D₀ x₀ := by
        dsimp only [D₀]; rw [hyBT]; omega
      have hMy : (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
          maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1 ≤ 3 * M₀ x₀ := by
        dsimp only [M₀]; rw [hyInv, hyP, hyBT]; omega
      have hDM : (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) *
          ((natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
            maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1) ≤ 6 * (D₀ x₀ * M₀ x₀) := by
        calc _ ≤ (2 * D₀ x₀) * (3 * M₀ x₀) := Nat.mul_le_mul hDy hMy
          _ = 6 * (D₀ x₀ * M₀ x₀) := by ring
      have hT1 : (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) *
          ((natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
            maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1) ^ 2 ≤ 18 * (D₀ x₀ * M₀ x₀ ^ 2) := by
        have hsq : ((natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
            maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1) ^ 2 ≤ 9 * M₀ x₀ ^ 2 := by
          calc _ ≤ (3 * M₀ x₀) ^ 2 := Nat.pow_le_pow_left hMy 2
            _ = 9 * M₀ x₀ ^ 2 := by ring
        calc _ ≤ (2 * D₀ x₀) * (9 * M₀ x₀ ^ 2) := Nat.mul_le_mul hDy hsq
          _ = 18 * (D₀ x₀ * M₀ x₀ ^ 2) := by ring
      have hT2 : (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) ^ 2 *
          ((natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
            maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1) ≤ 12 * (D₀ x₀ ^ 2 * M₀ x₀) := by
        have hsq : (y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1) ^ 2 ≤ 4 * D₀ x₀ ^ 2 := by
          calc _ ≤ (2 * D₀ x₀) ^ 2 := Nat.pow_le_pow_left hDy 2
            _ = 4 * D₀ x₀ ^ 2 := by ring
        calc _ ≤ (4 * D₀ x₀ ^ 2) * (3 * M₀ x₀) := Nat.mul_le_mul hsq hMy
          _ = 12 * (D₀ x₀ ^ 2 * M₀ x₀) := by ring
      have hEncY : (divStateEnc y).length ≤ W x₀ := by
        set Dy := y.1.2.length + y.2.2.1.length + y.2.2.2.length + 1
        set My := (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
          maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1
        have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
        have hBT : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hC : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hQ : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hIP : (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
          le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
        dsimp only [divStateEnc, W]
        rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
        have hDM' : Dy * My ≤ 6 * (D₀ x₀ * M₀ x₀) := hDM
        clear * - h1 hBT hC hQ hIP hDM' hstEnc; omega
      refine ⟨by dsimp only [Tmax, W]; clear * - hT1 hT2 hstEnc; omega,
        by dsimp only [W]; clear * - hDM hstEnc; omega, hEncY, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fPolyDivModStepFn]
      by_cases hP0 : y.1.1.2 = 0
      · simp [hP0]
      · simp only [hP0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hst : y.2.1 with
        | zero => simp [fPolyDivModRawLoop]
        | succ s =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, Nat.add_sub_cancel]
          have hqL : (natEnc (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2)).length < (natEnc y.1.1.2).length :=
            f2MulMod_length_lt hP0
          have hcur'L : (fPolySubPrefix (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2) y.2.2.1.tail y.1.2 y.1.1.2).length ≤
              max x₀.2.2.1.length x₀.1.2.length := by
            unfold fPolySubPrefix; simp only [hP0, ↓reduceIte]
            have hlen : ∀ (as bs acc : List ℕ),
                (fPolySubPrefixLoop (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2) y.1.1.2 as bs acc).length ≤
                  acc.length + max as.length bs.length := by
              intro as bs
              induction bs generalizing as with
              | nil => intro acc; simp [fPolySubPrefixLoop]
              | cons b bs' ihb =>
                intro acc; simp only [fPolySubPrefixLoop]
                have h := ihb as.tail ((as.headD 0 ^^^ f2MulMod (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2) b y.1.1.2) :: acc)
                have htl : as.tail.length = as.length - 1 := by cases as <;> simp
                simp only [List.length_cons] at h ⊢; omega
            have h1 := hlen y.2.2.1.tail y.1.2 []
            have htl : y.2.2.1.tail.length ≤ y.2.2.1.length := by cases y.2.2.1 <;> simp
            have hbt : y.1.2.length = x₀.1.2.length := congrArg List.length hyBT
            simp only [List.length_nil, zero_add] at h1
            clear * - h1 htl hcurL hbt; omega
          have hcur'M : maxBits (fPolySubPrefix (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2) y.2.2.1.tail y.1.2 y.1.1.2) ≤
              max (maxBits x₀.2.2.1) (natEnc x₀.1.1.2).length := by
            have h1 := fPolySubPrefix_maxBits_le (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2) y.2.2.1.tail y.1.2 y.1.1.2
            have htl : maxBits y.2.2.1.tail ≤ maxBits y.2.2.1 := by cases y.2.2.1 <;> simp [maxBits]
            have hp : (natEnc y.1.1.2).length = (natEnc x₀.1.1.2).length := congrArg (fun n => (natEnc n).length) hyP
            clear * - h1 htl hcurM hp; omega
          have hq'M : maxBits (f2MulMod (y.2.2.1.headD 0) y.1.1.1 y.1.1.2 :: y.2.2.2) ≤
              max (maxBits x₀.2.2.2) (natEnc x₀.1.1.2).length := by
            have hp : (natEnc y.1.1.2).length = (natEnc x₀.1.1.2).length := congrArg (fun n => (natEnc n).length) hyP
            simp only [maxBits]; clear * - hqL hqM hp; omega
          rw [hst] at hstLe hqSum
          refine ⟨⟨hy1, by omega, hcur'L, by simp; omega, hcur'M, hq'M⟩, ?_, by omega⟩
          simp only [hP0, ↓reduceIte, fPolyDivModRawLoop])

/-- `TM2Spec` for polynomial Euclidean division `((R₂, P), (a, b)) ↦ fPolyDivMod a b R₂ P`. -/
noncomputable def tmFPolyDivMod :
    TM2Spec (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)) (pairBitEnc polyEnc polyEnc)
      (fun x => fPolyDivMod x.2.1 x.2.2 x.1.1 x.1.2) :=
  let eIn := pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)
  let mR₂ := TM2Spec.comp mRP (TM2Spec.fst natEnc natEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mAB := TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)
  let mAT := TM2Spec.comp (TM2Spec.comp mAB (TM2Spec.fst polyEnc polyEnc)) tmFPolyTrim
  let mBT := TM2Spec.comp (TM2Spec.comp mAB (TM2Spec.snd polyEnc polyEnc)) tmFPolyTrim
  let mLenA := TM2Spec.comp mAT (tmListLen natEnc 0 rfl)
  let mLenB := TM2Spec.comp mBT (tmListLen natEnc 0 rfl)
  let mInv := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mBT (tmListHeadD natEnc 0 rfl)) (TM2Spec.pair mR₂ mP)) tmF2Inv
  let mSteps := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mLenA mLenB) tmNatSub) tmAdd1
  let mInit := TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mInv mP) (TM2Spec.comp mBT (tmListTail natEnc 0 rfl)))
    (TM2Spec.pair mSteps (TM2Spec.pair mAT (tmListNil eIn natEnc)))
  let mRawLoop := TM2Spec.comp mInit tmFPolyDivModRawLoop
  let mPost := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) (tmListRev natEnc 0 rfl)) tmFPolyTrim)
    (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) tmFPolyTrim)
  let mMain := TM2Spec.comp mRawLoop mPost
  let mTriv := TM2Spec.pair (tmListNil eIn natEnc) mAT
  let mFull := TM2Spec.cond (TM2Spec.comp mP tmIsZero) mTriv
    (TM2Spec.cond (TM2Spec.comp mBT (tmListIsNil natEnc)) mTriv
      (TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mLenA mLenB) tmNatLt) mTriv mMain))
  mFull.weaken
    (fun x => by
      dsimp only [fPolyDivMod, mFull, mTriv, mMain, mPost, mRawLoop, mInit, mSteps, mInv, mLenB, mLenA, mBT, mAT, mAB, mP, mR₂, mRP]
      by_cases hP : x.1.2 = 0
      · simp [hP]
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hbt : (fPolyTrim x.2.2).isEmpty = true
        · simp [hbt]
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : (fPolyTrim x.2.1).length < (fPolyTrim x.2.2).length
          · simp [hlt]
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact fPolyDivModRawLoop_eq _ _ _ _ _ _)
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmFPolyDivMod :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        (x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M)
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        D * M + (natEnc x.1.1).length)
      tmFPolyDivMod := by
  let D : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let M : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
  let L : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc) x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [L, D, M]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have haE : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hbE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 haE hbE hP ⊢; clear * - h1 haE hbE hP; omega
  have hV : ValidTL (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc))
      (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_fst _ _
  have hR₂ := isLin_comp hRP (isLin_fst natEnc natEnc)
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hAB : IsLin (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_snd _ _
  have hA := isLin_comp hAB (isLin_fst polyEnc polyEnc)
  have hB := isLin_comp hAB (isLin_snd polyEnc polyEnc)
  have hAT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have haE : (polyEnc x.2.1).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hmul : (x.2.1.length + 1) * ((polyEnc x.2.1).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        have hD1 : x.2.1.length + 1 ≤ D x := by dsimp only [D]; omega
        have hDsq : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul (by omega) haE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by have h := hEncDM x; rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hA) hasTS_tmFPolyTrim
  have hBT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hbE : (polyEnc x.2.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hmul : (x.2.2.length + 1) * ((polyEnc x.2.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        have hD1 : x.2.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have hDsq : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul (by omega) hbE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by have h := hEncDM x; rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hB) hasTS_tmFPolyTrim
  have hLenA := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have htrL := fPolyTrim_length_le x.2.1
      have htrE := fPolyTrim_polyEnc_length_le x.2.1
      have haE : (listBitEnc natEnc (fPolyTrim x.2.1)).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at htrE h; clear * - htrE h h1; omega
      have hDsq : (fPolyTrim x.2.1).length + 1 ≤ D x ^ 2 := by
        have : (fPolyTrim x.2.1).length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : ((fPolyTrim x.2.1).length + 1) * ((listBitEnc natEnc (fPolyTrim x.2.1)).length + 1) ≤
          3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq haE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      have htrE := fPolyTrim_polyEnc_length_le x.2.1
      have h := hEncDM x; rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h
      dsimp only [polyEnc] at htrE h ⊢; clear * - htrE h; omega)
    hAT (hasTS_tmListLen natEnc 0 rfl)
  have hLenB := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have htrL := fPolyTrim_length_le x.2.2
      have htrE := fPolyTrim_polyEnc_length_le x.2.2
      have hbE : (listBitEnc natEnc (fPolyTrim x.2.2)).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [polyEnc] at htrE h; clear * - htrE h h1; omega
      have hDsq : (fPolyTrim x.2.2).length + 1 ≤ D x ^ 2 := by
        have : (fPolyTrim x.2.2).length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : ((fPolyTrim x.2.2).length + 1) * ((listBitEnc natEnc (fPolyTrim x.2.2)).length + 1) ≤
          3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hbE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      have htrE := fPolyTrim_polyEnc_length_le x.2.2
      have h := hEncDM x; rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h
      dsimp only [polyEnc] at htrE h ⊢; clear * - htrE h; omega)
    hBT (hasTS_tmListLen natEnc 0 rfl)
  have hInv := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hhd : (natEnc ((fPolyTrim x.2.2).headD 0)).length ≤ maxBits x.2.2 := by
        have hm := fPolyTrim_maxBits_le x.2.2
        cases h : fPolyTrim x.2.2 with
        | nil => simp [natEnc_length_zero]
        | cons a as => rw [h] at hm; simp only [List.headD_cons, maxBits] at hm ⊢; omega
      have hsq : ((natEnc ((fPolyTrim x.2.2).headD 0)).length + (natEnc x.1.2).length + 1) ^ 2 ≤ M x ^ 2 :=
        Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
      have hmul := Nat.mul_le_mul_left (x.1.1 + 1) (by omega :
        ((natEnc ((fPolyTrim x.2.2).headD 0)).length + (natEnc x.1.2).length + 1) ^ 2 + (natEnc x.1.1).length + 1 ≤
          M x ^ 2 + (natEnc x.1.1).length + 1)
      dsimp only [M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hhd : (natEnc ((fPolyTrim x.2.2).headD 0)).length ≤ maxBits x.2.2 := by
        have hm := fPolyTrim_maxBits_le x.2.2
        cases h : fPolyTrim x.2.2 with
        | nil => simp [natEnc_length_zero]
        | cons a as => rw [h] at hm; simp only [List.headD_cons, maxBits] at hm ⊢; omega
      have hM : M x ≤ D x * M x := Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega)
      dsimp only [D, M] at hM ⊢; clear * - hhd hM; omega)
    (hasTS_pair hV (hasTS_comp_lin hV hBT (isLin_tmListHeadD natEnc 0 rfl))
      (hasTS_pair hV (hasTS_of_isLin hV hR₂) (hasTS_of_isLin hV hP)))
    hasTS_tmF2Inv
  have hSteps := hasTS_comp_lin hV (hasTS_comp_lin hV (hasTS_pair hV hLenA hLenB) isLin_tmNatSub) isLin_tmAdd1
  have hInit := hasTS_pair hV
    (hasTS_pair hV (hasTS_pair hV hInv (hasTS_of_isLin hV hP)) (hasTS_comp_lin hV hBT (isLin_tmListTail natEnc 0 rfl)))
    (hasTS_pair hV hSteps (hasTS_pair hV hAT (hasTS_of_isLin hV (isLin_tmListNil _ natEnc))))
  have hRawLoopTS : HasTS
      (fun y : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let Dy := y.1.2.length + y.2.1 + y.2.2.1.length + y.2.2.2.length + 1
        let My := (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
          maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1
        (y.2.1 + 1) * (Dy * My ^ 2 + Dy ^ 2 * My))
      (fun y : ((ℕ × ℕ) × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        let Dy := y.1.2.length + y.2.1 + y.2.2.1.length + y.2.2.2.length + 1
        let My := (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
          maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1
        Dy * My)
      tmFPolyDivModRawLoop := by
    unfold tmFPolyDivModRawLoop
    refine hasTS_mono 500 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun y => by
        set Dy := y.1.2.length + y.2.1 + y.2.2.1.length + y.2.2.2.length + 1
        set My := (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
          maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1
        have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
        split_ifs with hP
        · have hCE : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
            calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
              _ = 2 * (Dy * My) := by ring
          rw [pairBitEnc_length]; simp only [polyEnc, listBitEnc, List.length_nil] at hCE ⊢
          dsimp only [Dy, My] at hCE h1 ⊢; clear * - hCE h1; omega
        · rcases fPolyDivModRawLoop_bounds (invLead := y.1.1.1) hP y.1.2 y.2.1 y.2.2.1 y.2.2.2 with ⟨hr1L, hr2L, hr1M, hr2M⟩
          set r := fPolyDivModRawLoop y.1.1.1 y.1.1.2 y.1.2 y.2.1 y.2.2.1 y.2.2.2
          have hr1E : (polyEnc r.1).length ≤ 2 * (Dy * My) := by
            calc _ ≤ r.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
              _ = 2 * (Dy * My) := by ring
          have hr2E : (polyEnc r.2).length ≤ 2 * (Dy * My) := by
            calc _ ≤ r.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
              _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
              _ = 2 * (Dy * My) := by ring
          rw [pairBitEnc_length]
          dsimp only [Dy, My] at hr1E hr2E h1 ⊢; clear * - hr1E hr2E h1; omega⟩)
    · intro y
      set Dy := y.1.2.length + y.2.1 + y.2.2.1.length + y.2.2.2.length + 1
      set My := (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
        maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1
      have hstL : (natEnc y.2.1).length ≤ Dy := le_trans (natEnc_length_le_self _) (by dsimp only [Dy]; omega)
      have hstDM : (natEnc y.2.1).length ≤ Dy * My :=
        le_trans hstL (Nat.le_mul_of_pos_right _ (by dsimp only [My]; omega))
      have hDM_le : Dy * My ≤ Dy * My ^ 2 := Nat.mul_le_mul_left _ (by dsimp only [My]; nlinarith)
      have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
      have hEncY : (divStateEnc y).length ≤ 36 * (Dy * My) := by
        have hBT : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hC : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hQ : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
          calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
            _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
            _ = 2 * (Dy * My) := by ring
        have hIP : (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
          le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
        dsimp only [divStateEnc]
        rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
        clear * - hBT hC hQ hIP hstDM h1; omega
      have hSt : 32 * (Dy * My ^ 2) + 32 * (Dy ^ 2 * My) + (160 * (Dy * My) + 8 * (natEnc y.2.1).length) + 1 ≤
          220 * (Dy * My ^ 2 + Dy ^ 2 * My) := by clear * - hDM_le hstDM h1; omega
      have hMul : (y.2.1 + 1) * (32 * (Dy * My ^ 2) + 32 * (Dy ^ 2 * My) + (160 * (Dy * My) + 8 * (natEnc y.2.1).length) + 1) ≤
          220 * ((y.2.1 + 1) * (Dy * My ^ 2 + Dy ^ 2 * My)) := by
        calc _ ≤ (y.2.1 + 1) * (220 * (Dy * My ^ 2 + Dy ^ 2 * My)) := Nat.mul_le_mul_left _ hSt
          _ = 220 * ((y.2.1 + 1) * (Dy * My ^ 2 + Dy ^ 2 * My)) := by ring
      have hBase : Dy * My ^ 2 + Dy ^ 2 * My ≤ (y.2.1 + 1) * (Dy * My ^ 2 + Dy ^ 2 * My) :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [Dy, My] at hDM_le hstDM h1 hEncY hMul hBase ⊢
      clear * - hDM_le hstDM h1 hEncY hMul hBase; omega
    · intro y
      set Dy := y.1.2.length + y.2.1 + y.2.2.1.length + y.2.2.2.length + 1
      set My := (natEnc y.1.1.1).length + (natEnc y.1.1.2).length +
        maxBits y.1.2 + maxBits y.2.2.1 + maxBits y.2.2.2 + 1
      have hstDM : (natEnc y.2.1).length ≤ Dy * My :=
        le_trans (le_trans (natEnc_length_le_self _) (by dsimp only [Dy]; omega))
          (Nat.le_mul_of_pos_right _ (by dsimp only [My]; omega))
      have h1 : 1 ≤ Dy * My := Nat.mul_pos (by dsimp only [Dy]; omega) (by dsimp only [My]; omega)
      have hBT : (polyEnc y.1.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.1.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hC : (polyEnc y.2.2.1).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.1.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hQ : (polyEnc y.2.2.2).length ≤ 2 * (Dy * My) := by
        calc _ ≤ y.2.2.2.length * (2 * My) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [My]; omega))
          _ ≤ Dy * (2 * My) := Nat.mul_le_mul_right _ (by dsimp only [Dy]; omega)
          _ = 2 * (Dy * My) := by ring
      have hIP : (natEnc y.1.1.1).length + (natEnc y.1.1.2).length + 1 ≤ Dy * My :=
        le_trans (by dsimp only [My]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega))
      dsimp only [divStateEnc]
      rw [pairBitEnc_length, pairBitEnc_length, nat2Enc_len, pairBitEnc_length, pairBitEnc_length]
      dsimp only [Dy, My] at hstDM h1 hBT hC hQ hIP ⊢; clear * - hstDM h1 hBT hC hQ hIP; omega
  have hRawLoop := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M]
      have htrA := fPolyTrim_length_le x.2.1
      have htrB := fPolyTrim_length_le x.2.2
      have hbtL : (fPolyTrim x.2.2).tail.length ≤ x.2.2.length := by
        have : (fPolyTrim x.2.2).tail.length ≤ (fPolyTrim x.2.2).length := by cases fPolyTrim x.2.2 <;> simp
        omega
      have htrAM := fPolyTrim_maxBits_le x.2.1
      have hbtM : maxBits (fPolyTrim x.2.2).tail ≤ maxBits x.2.2 := by
        have h1 := fPolyTrim_maxBits_le x.2.2
        have h2 : maxBits (fPolyTrim x.2.2).tail ≤ maxBits (fPolyTrim x.2.2) := by cases fPolyTrim x.2.2 <;> simp [maxBits]
        omega
      have hinv := f2Inv_length_le ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2
      set Dy := (fPolyTrim x.2.2).tail.length + ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) +
        (fPolyTrim x.2.1).length + ([] : List ℕ).length + 1
      set My := (natEnc (f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length +
        maxBits (fPolyTrim x.2.2).tail + maxBits (fPolyTrim x.2.1) + maxBits [] + 1
      have hDy : Dy ≤ 3 * D x := by dsimp only [Dy, D]; simp only [List.length_nil]; omega
      have hMy : My ≤ 2 * M x := by dsimp only [My, M]; simp only [maxBits]; omega
      have hSt : (fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1 + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have h1 : Dy * My ^ 2 ≤ 12 * (D x * M x ^ 2) := by
        have hsq : My ^ 2 ≤ 4 * M x ^ 2 := by
          calc My ^ 2 ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hMy 2
            _ = 4 * M x ^ 2 := by ring
        calc _ ≤ (3 * D x) * (4 * M x ^ 2) := Nat.mul_le_mul hDy hsq
          _ = 12 * (D x * M x ^ 2) := by ring
      have h2 : Dy ^ 2 * My ≤ 18 * (D x ^ 2 * M x) := by
        have hsq : Dy ^ 2 ≤ 9 * D x ^ 2 := by
          calc Dy ^ 2 ≤ (3 * D x) ^ 2 := Nat.pow_le_pow_left hDy 2
            _ = 9 * D x ^ 2 := by ring
        calc _ ≤ (9 * D x ^ 2) * (2 * M x) := Nat.mul_le_mul hsq hMy
          _ = 18 * (D x ^ 2 * M x) := by ring
      have hmul : ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1 + 1) * (Dy * My ^ 2 + Dy ^ 2 * My) ≤
          36 * (D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x) * (18 * (D x * M x ^ 2 + D x ^ 2 * M x)) :=
              Nat.mul_le_mul hSt (by clear * - h1 h2; omega)
          _ = 36 * (D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have htrA := fPolyTrim_length_le x.2.1
      have htrB := fPolyTrim_length_le x.2.2
      have hbtL : (fPolyTrim x.2.2).tail.length ≤ x.2.2.length := by
        have : (fPolyTrim x.2.2).tail.length ≤ (fPolyTrim x.2.2).length := by cases fPolyTrim x.2.2 <;> simp
        omega
      have htrAM := fPolyTrim_maxBits_le x.2.1
      have hbtM : maxBits (fPolyTrim x.2.2).tail ≤ maxBits x.2.2 := by
        have h1 := fPolyTrim_maxBits_le x.2.2
        have h2 : maxBits (fPolyTrim x.2.2).tail ≤ maxBits (fPolyTrim x.2.2) := by cases fPolyTrim x.2.2 <;> simp [maxBits]
        omega
      have hinv := f2Inv_length_le ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2
      have hDy : (fPolyTrim x.2.2).tail.length + ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) +
          (fPolyTrim x.2.1).length + ([] : List ℕ).length + 1 ≤ 3 * D x := by
        dsimp only [D]; simp only [List.length_nil]; omega
      have hMy : (natEnc (f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length +
          maxBits (fPolyTrim x.2.2).tail + maxBits (fPolyTrim x.2.1) + maxBits [] + 1 ≤ 2 * M x := by
        dsimp only [M]; simp only [maxBits]; omega
      have hmul : ((fPolyTrim x.2.2).tail.length + ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) +
          (fPolyTrim x.2.1).length + ([] : List ℕ).length + 1) *
          ((natEnc (f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2)).length + (natEnc x.1.2).length +
            maxBits (fPolyTrim x.2.2).tail + maxBits (fPolyTrim x.2.1) + maxBits [] + 1) ≤ 6 * (D x * M x) := by
        calc _ ≤ (3 * D x) * (2 * M x) := Nat.mul_le_mul hDy hMy
          _ = 6 * (D x * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    hInit hRawLoopTS
  have hPost : HasTS
      (fun p : List ℕ × List ℕ =>
        (p.1.length + p.2.length + 1) * ((polyEnc p.1).length + (polyEnc p.2).length + 1))
      (fun p : List ℕ × List ℕ => (polyEnc p.1).length + (polyEnc p.2).length + 1)
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst polyEnc polyEnc) (tmListRev natEnc 0 rfl)) tmFPolyTrim)
        (TM2Spec.comp (TM2Spec.snd polyEnc polyEnc) tmFPolyTrim)) := by
    let Tp : List ℕ × List ℕ → ℕ := fun p => (p.1.length + p.2.length + 1) * ((polyEnc p.1).length + (polyEnc p.2).length + 1)
    let Lp : List ℕ × List ℕ → ℕ := fun p => (polyEnc p.1).length + (polyEnc p.2).length + 1
    have hVp : ValidTL (pairBitEnc polyEnc polyEnc) (fun p => 4 * Tp p) (fun p => 4 * Lp p) := fun p => by
      dsimp only [Tp, Lp]
      have h1 : (polyEnc p.1).length + (polyEnc p.2).length + 1 ≤
          (p.1.length + p.2.length + 1) * ((polyEnc p.1).length + (polyEnc p.2).length + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [pairBitEnc_length]; omega
    have hRev1 := hasTS_comp_gen hVp 1
      (fun p => by
        dsimp only [Tp, polyEnc]
        have hm := Nat.mul_le_mul (by omega : p.1.length + 1 ≤ p.1.length + p.2.length + 1)
          (by omega : (listBitEnc natEnc p.1).length + 1 ≤ (listBitEnc natEnc p.1).length + (listBitEnc natEnc p.2).length + 1)
        clear * - hm; omega)
      (fun p => by dsimp only [Lp, polyEnc]; omega)
      (hasTS_of_isLin hVp (isLin_fst _ _)) (hasTS_tmListRev natEnc 0 rfl)
    have hTr1 := hasTS_comp_gen hVp 1
      (fun p => by
        dsimp only [Tp, polyEnc]; simp only [List.length_reverse, listBitEnc_reverse_length]
        have hm := Nat.mul_le_mul (by omega : p.1.length + 1 ≤ p.1.length + p.2.length + 1)
          (by omega : (listBitEnc natEnc p.1).length + 1 ≤ (listBitEnc natEnc p.1).length + (listBitEnc natEnc p.2).length + 1)
        clear * - hm; omega)
      (fun p => by dsimp only [Lp, polyEnc]; simp only [listBitEnc_reverse_length]; omega)
      hRev1 hasTS_tmFPolyTrim
    have hTr2 := hasTS_comp_gen hVp 1
      (fun p => by
        dsimp only [Tp]
        have hm := Nat.mul_le_mul (by omega : p.2.length + 1 ≤ p.1.length + p.2.length + 1)
          (by omega : (polyEnc p.2).length + 1 ≤ (polyEnc p.1).length + (polyEnc p.2).length + 1)
        clear * - hm; omega)
      (fun p => by dsimp only [Lp]; omega)
      (hasTS_of_isLin hVp (isLin_snd _ _)) hasTS_tmFPolyTrim
    exact hasTS_mono 4 (fun _ => le_rfl) (fun _ => le_rfl) (hasTS_pair hVp hTr1 hTr2)
  have hMain := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have htrA := fPolyTrim_length_le x.2.1
      have htrB := fPolyTrim_length_le x.2.2
      have htrAM := fPolyTrim_maxBits_le x.2.1
      split_ifs with hP
      · have haE : (polyEnc (fPolyTrim x.2.1)).length ≤ 2 * (D x * M x) := by
          calc _ ≤ (polyEnc x.2.1).length := fPolyTrim_polyEnc_length_le _
            _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        simp only [List.length_nil, zero_add, polyEnc, listBitEnc] at haE ⊢
        have hDsq : (fPolyTrim x.2.1).length + 1 ≤ D x ^ 2 := by
          have : (fPolyTrim x.2.1).length + 1 ≤ D x := by dsimp only [D]; omega
          have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
          omega
        have hmul : ((fPolyTrim x.2.1).length + 1) * ((listBitEnc natEnc (fPolyTrim x.2.1)).length + 1) ≤
            3 * (D x ^ 3 * M x) := by
          calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq (by clear * - haE h1; omega)
            _ = 3 * (D x ^ 3 * M x) := by ring
        dsimp only [D, M] at hmul ⊢; clear * - hmul; omega
      · rcases fPolyDivModRawLoop_bounds (invLead := f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2) hP
          (fPolyTrim x.2.2).tail ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) (fPolyTrim x.2.1) [] with
          ⟨hr1L, hr2L, hr1M, hr2M⟩
        set r := fPolyDivModRawLoop (f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2) x.1.2 (fPolyTrim x.2.2).tail
          ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) (fPolyTrim x.2.1) []
        have hbtL : (fPolyTrim x.2.2).tail.length ≤ x.2.2.length := by
          have : (fPolyTrim x.2.2).tail.length ≤ (fPolyTrim x.2.2).length := by cases fPolyTrim x.2.2 <;> simp
          omega
        simp only [List.length_nil, add_zero, maxBits] at hr1L hr1M
        have hr1L' : r.1.length ≤ 2 * D x := by dsimp only [D]; omega
        have hr2L' : r.2.length ≤ D x := by dsimp only [D]; omega
        have hr1E : (polyEnc r.1).length ≤ 4 * (D x * M x) := by
          calc _ ≤ r.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul_right _ hr1L'
            _ = 4 * (D x * M x) := by ring
        have hr2E : (polyEnc r.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ r.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ hr2L'
            _ = 2 * (D x * M x) := by ring
        have hDsum : r.1.length + r.2.length + 1 ≤ 4 * D x ^ 2 := by
          have hDsq : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
          dsimp only [D] at hr1L' hr2L' hDsq ⊢; clear * - hr1L' hr2L' hDsq; omega
        have hmul : (r.1.length + r.2.length + 1) * ((polyEnc r.1).length + (polyEnc r.2).length + 1) ≤
            28 * (D x ^ 3 * M x) := by
          calc _ ≤ (4 * D x ^ 2) * (7 * (D x * M x)) := Nat.mul_le_mul hDsum (by clear * - hr1E hr2E h1; omega)
            _ = 28 * (D x ^ 3 * M x) := by ring
        dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      dsimp only [L, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have htrA := fPolyTrim_length_le x.2.1
      have htrB := fPolyTrim_length_le x.2.2
      have htrAM := fPolyTrim_maxBits_le x.2.1
      split_ifs with hP
      · have haE : (polyEnc (fPolyTrim x.2.1)).length ≤ 2 * (D x * M x) := by
          calc _ ≤ (polyEnc x.2.1).length := fPolyTrim_polyEnc_length_le _
            _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        simp only [polyEnc, listBitEnc, List.length_nil, zero_add] at haE ⊢
        dsimp only [D, M] at haE h1 ⊢; clear * - haE h1; omega
      · rcases fPolyDivModRawLoop_bounds (invLead := f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2) hP
          (fPolyTrim x.2.2).tail ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) (fPolyTrim x.2.1) [] with
          ⟨hr1L, hr2L, hr1M, hr2M⟩
        set r := fPolyDivModRawLoop (f2Inv ((fPolyTrim x.2.2).headD 0) x.1.1 x.1.2) x.1.2 (fPolyTrim x.2.2).tail
          ((fPolyTrim x.2.1).length - (fPolyTrim x.2.2).length + 1) (fPolyTrim x.2.1) []
        have hbtL : (fPolyTrim x.2.2).tail.length ≤ x.2.2.length := by
          have : (fPolyTrim x.2.2).tail.length ≤ (fPolyTrim x.2.2).length := by cases fPolyTrim x.2.2 <;> simp
          omega
        simp only [List.length_nil, add_zero, maxBits] at hr1L hr1M
        have hr1E : (polyEnc r.1).length ≤ 4 * (D x * M x) := by
          calc _ ≤ r.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 4 * (D x * M x) := by ring
        have hr2E : (polyEnc r.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ r.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        dsimp only [D, M] at hr1E hr2E h1 ⊢; clear * - hr1E hr2E h1; omega)
    hRawLoop hPost
  have hTriv := hasTS_pair hV (hasTS_of_isLin hV (isLin_tmListNil _ natEnc)) hAT
  unfold tmFPolyDivMod
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hTriv
      (hasTS_cond hV (hasTS_comp_lin hV hBT (isLin_tmListIsNil natEnc)) hTriv
        (hasTS_cond hV (hasTS_comp_lin hV (hasTS_pair hV hLenA hLenB) isLin_tmNatLt) hTriv hMain))))

/-! ### 3.8 Polynomial GCD (`fPolyGcd`) and Modular Squaring (`fPolySqMod`) -/

private lemma fPolyTrim_idem (f : List ℕ) : fPolyTrim (fPolyTrim f) = fPolyTrim f :=
  fPolyTrim_eq_self_of_trimmed (fPolyTrim_trimmed f)

lemma natEnc_length_of_natDegree {P R₂ : ℕ} (hP : P ≠ 0)
    (hdeg : (natToPolyF2 P).natDegree = R₂) : (natEnc P).length = R₂ + 1 := by
  rw [natEnc_length_eq_natDegree_add_one hP, hdeg]

/-- Euclidean GCD loop over `F_2[x]/(P)[X]` (terminates on `b.length`). -/
def fPolyGcdLoop (R₂ P : ℕ) (a b : List ℕ) : List ℕ :=
  if P = 0 ∨ (fPolyTrim b).isEmpty then fPolyMonic a R₂ P
  else
    let bt := fPolyTrim b
    let r := (fPolyDivMod a bt R₂ P).2
    fPolyGcdLoop R₂ P bt r
termination_by b.length
decreasing_by
  have h : ¬(P = 0 ∨ (fPolyTrim b).isEmpty = true) := ‹_›
  have hP : P ≠ 0 := fun hp => h (Or.inl hp)
  have hbt_ne : fPolyTrim b ≠ [] := fun hb => h (Or.inr (by simp [hb]))
  have htr_id : fPolyTrim (fPolyTrim b) = fPolyTrim b := fPolyTrim_idem b
  have hlt := (fPolyDivMod_length_le a (fPolyTrim b) R₂ P).2.2.2 hP (by rwa [htr_id])
  rw [htr_id] at hlt
  have hle := fPolyTrim_length_le b
  omega

/-- Monic GCD of polynomials `a, b` over `F_2[x]/(P)[X]`. -/
def fPolyGcd (a b : List ℕ) (R₂ P : ℕ) : List ℕ :=
  fPolyGcdLoop R₂ P (fPolyTrim a) (fPolyTrim b)

lemma fPolyGcdLoop_bounds (R₂ P : ℕ) (a b : List ℕ) :
    PolyTrimmed (fPolyGcdLoop R₂ P a b) ∧
    (fPolyGcdLoop R₂ P a b).length ≤ max a.length b.length ∧
    maxBits (fPolyGcdLoop R₂ P a b) ≤ (natEnc P).length ∧
    (P ≠ 0 → maxBits (fPolyGcdLoop R₂ P a b) ≤ (natEnc P).length - 1) := by
  induction hn : b.length using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    unfold fPolyGcdLoop
    by_cases h : P = 0 ∨ (fPolyTrim b).isEmpty = true
    · simp only [h, ↓reduceIte]
      have h1 := fPolyMonic_trimmed a R₂ P
      have h2 := fPolyMonic_length_le a R₂ P
      have h3 := fPolyMonic_maxBits_le a R₂ P
      refine ⟨h1, le_trans h2 (le_max_left _ _), h3, fun hP => fPolyMonic_maxBits_lt hP a R₂⟩
    · simp only [h, ↓reduceIte]
      have hP : P ≠ 0 := fun hp => h (Or.inl hp)
      have hbt_ne : fPolyTrim b ≠ [] := fun hb => h (Or.inr (by simp [hb]))
      have htr_id : fPolyTrim (fPolyTrim b) = fPolyTrim b := fPolyTrim_idem b
      have hdm := fPolyDivMod_length_le a (fPolyTrim b) R₂ P
      have hr_lt : (fPolyDivMod a (fPolyTrim b) R₂ P).2.length < (fPolyTrim b).length := by
        have := hdm.2.2.2 hP (by rwa [htr_id]); rwa [htr_id] at this
      have hbt_le := fPolyTrim_length_le b
      have hrec := ih _ (by omega) (fPolyTrim b) (fPolyDivMod a (fPolyTrim b) R₂ P).2 rfl
      refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2⟩
      have hmax : max (fPolyTrim b).length (fPolyDivMod a (fPolyTrim b) R₂ P).2.length ≤
          max a.length b.length := by omega
      exact le_trans hrec.2.1 (by rwa [hn] at hmax)

lemma fPolyGcd_trimmed (a b : List ℕ) (R₂ P : ℕ) : PolyTrimmed (fPolyGcd a b R₂ P) :=
  (fPolyGcdLoop_bounds R₂ P (fPolyTrim a) (fPolyTrim b)).1

lemma fPolyGcd_length_le (a b : List ℕ) (R₂ P : ℕ) :
    (fPolyGcd a b R₂ P).length ≤ max a.length b.length := by
  unfold fPolyGcd
  have h := (fPolyGcdLoop_bounds R₂ P (fPolyTrim a) (fPolyTrim b)).2.1
  have ha := fPolyTrim_length_le a; have hb := fPolyTrim_length_le b; omega

lemma fPolyGcd_maxBits_le (a b : List ℕ) (R₂ P : ℕ) :
    maxBits (fPolyGcd a b R₂ P) ≤ (natEnc P).length :=
  (fPolyGcdLoop_bounds R₂ P (fPolyTrim a) (fPolyTrim b)).2.2.1

lemma fPolyGcd_maxBits_lt {P : ℕ} (hP : P ≠ 0) (a b : List ℕ) (R₂ : ℕ) :
    maxBits (fPolyGcd a b R₂ P) ≤ (natEnc P).length - 1 :=
  (fPolyGcdLoop_bounds R₂ P (fPolyTrim a) (fPolyTrim b)).2.2.2 hP

/-- Exact algebraic GCD specification of `fPolyGcdLoop`. -/
private lemma polyOfList_fPolyGcdLoop {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂) :
    ∀ (n : ℕ) (a b : List ℕ), b.length = n →
      PolyBounded R₂ a → PolyBounded R₂ b →
      (polyOfList P a ≠ 0 ∨ polyOfList P b ≠ 0) →
      let g := polyOfList P (fPolyGcdLoop R₂ P a b)
      g.Monic ∧ g ∣ polyOfList P a ∧ g ∣ polyOfList P b ∧
        ∀ d, d ∣ polyOfList P a → d ∣ polyOfList P b → d ∣ g := by
  have _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  have hPlen : (natEnc P).length = R₂ + 1 := natEnc_length_of_natDegree hP hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hbn ha hb hab
    unfold fPolyGcdLoop
    by_cases hcond : P = 0 ∨ (fPolyTrim b).isEmpty = true
    · simp only [hcond, ↓reduceIte]
      have hb0 : fPolyTrim b = [] := by
        rcases hcond with hP0 | hbe
        · exact absurd hP0 hP
        · exact List.isEmpty_iff.mp hbe
      have hpb0 : polyOfList P b = 0 := by rw [← polyOfList_fPolyTrim P b, hb0, polyOfList_nil]
      have hpa_ne : polyOfList P a ≠ 0 := hab.resolve_right (not_not.mpr hpb0)
      have hmon := polyOfList_fPolyMonic_monic hIrr hdeg hR₂ ha hpa_ne
      have hceq := polyOfList_fPolyMonic hIrr hdeg hR₂ ha
      simp only [hpa_ne, ↓reduceIte] at hceq
      have hlc_ne : (polyOfList P a).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpa_ne
      have hdvd_a : polyOfList P (fPolyMonic a R₂ P) ∣ polyOfList P a := by
        refine ⟨Polynomial.C (polyOfList P a).leadingCoeff, ?_⟩
        rw [hceq, mul_comm _ (Polynomial.C (polyOfList P a).leadingCoeff), ← mul_assoc,
          ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]
      refine ⟨hmon, hdvd_a, by rw [hpb0]; exact dvd_zero _, fun d hda _ => ?_⟩
      rw [hceq]; exact dvd_mul_of_dvd_right hda _
    · simp only [hcond, ↓reduceIte]
      have hbt_ne : fPolyTrim b ≠ [] := fun h0 => hcond (Or.inr (by simp [h0]))
      have hbt_bd : PolyBounded R₂ (fPolyTrim b) :=
        maxBits_le_iff.mp (le_trans (fPolyTrim_maxBits_le b) (maxBits_le_iff.mpr hb))
      have hbt_tr := fPolyTrim_trimmed b
      have hbt_pne : polyOfList P (fPolyTrim b) ≠ 0 :=
        fun h0 => hbt_ne ((polyOfList_eq_zero_iff_of_trimmed hdeg hbt_tr hbt_bd).mp h0)
      have htr_id := fPolyTrim_idem b
      have hdm_len := fPolyDivMod_length_le a (fPolyTrim b) R₂ P
      have hr_lt : (fPolyDivMod a (fPolyTrim b) R₂ P).2.length < (fPolyTrim b).length := by
        have := hdm_len.2.2.2 hP (by rwa [htr_id]); rwa [htr_id] at this
      have hbt_le := fPolyTrim_length_le b
      have hr_bd : PolyBounded R₂ (fPolyDivMod a (fPolyTrim b) R₂ P).2 := by
        have hm := (fPolyDivMod_maxBits_lt hP a (fPolyTrim b) R₂).2
        have haM := maxBits_le_iff.mpr ha
        exact maxBits_le_iff.mp (by omega)
      have hdm := polyOfList_fPolyDivMod hIrr hdeg hR₂ a hbt_bd hbt_pne
      have hrec := ih _ (by omega) (fPolyTrim b) (fPolyDivMod a (fPolyTrim b) R₂ P).2 rfl
        hbt_bd hr_bd (Or.inl hbt_pne)
      rcases hrec with ⟨hmon, hg_b, hg_r, hg_max⟩
      rw [polyOfList_fPolyTrim] at hg_b
      rw [hdm.2, polyOfList_fPolyTrim] at hg_r
      have hEuc := EuclideanDomain.div_add_mod (polyOfList P a) (polyOfList P b)
      have hg_a : polyOfList P (fPolyGcdLoop R₂ P (fPolyTrim b) (fPolyDivMod a (fPolyTrim b) R₂ P).2) ∣
          polyOfList P a := by
        rw [← hEuc]
        exact dvd_add (dvd_mul_of_dvd_left hg_b _) hg_r
      refine ⟨hmon, hg_a, hg_b, fun d hda hdb => ?_⟩
      apply hg_max d
      · rwa [polyOfList_fPolyTrim]
      · rw [hdm.2, polyOfList_fPolyTrim]
        have hrem_eq : polyOfList P a % polyOfList P b =
            polyOfList P a - polyOfList P b * (polyOfList P a / polyOfList P b) := by
          linear_combination hEuc
        rw [hrem_eq]
        exact dvd_sub hda (dvd_mul_of_dvd_left hdb _)

/-- **Exact Algebraic Specification of `fPolyGcd`**:
For irreducible degree-`R₂` `P` (`R₂ ≥ 1`) and bounded `a, b` not both zero,
`polyOfList P (fPolyGcd a b R₂ P)` is the unique monic greatest common divisor of `a` and `b`. -/
theorem polyOfList_fPolyGcd {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    {a b : List ℕ} (ha : PolyBounded R₂ a) (hb : PolyBounded R₂ b)
    (hab : polyOfList P a ≠ 0 ∨ polyOfList P b ≠ 0) :
    let g := polyOfList P (fPolyGcd a b R₂ P)
    g.Monic ∧ g ∣ polyOfList P a ∧ g ∣ polyOfList P b ∧
      ∀ d, d ∣ polyOfList P a → d ∣ polyOfList P b → d ∣ g := by
  have ha' : PolyBounded R₂ (fPolyTrim a) :=
    maxBits_le_iff.mp (le_trans (fPolyTrim_maxBits_le a) (maxBits_le_iff.mpr ha))
  have hb' : PolyBounded R₂ (fPolyTrim b) :=
    maxBits_le_iff.mp (le_trans (fPolyTrim_maxBits_le b) (maxBits_le_iff.mpr hb))
  have hab' : polyOfList P (fPolyTrim a) ≠ 0 ∨ polyOfList P (fPolyTrim b) ≠ 0 := by
    simpa only [polyOfList_fPolyTrim] using hab
  have h := polyOfList_fPolyGcdLoop hIrr hdeg hR₂ (fPolyTrim b).length (fPolyTrim a) (fPolyTrim b)
    rfl ha' hb' hab'
  simpa only [fPolyGcd, polyOfList_fPolyTrim] using h

private abbrev gcdStateEnc : (ℕ × ℕ) × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)

private def fPolyGcdStepFn (x : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    ((ℕ × ℕ) × (List ℕ × List ℕ)) ⊕ List ℕ :=
  if decide (x.1.2 = 0) then .inr (fPolyMonic x.2.1 x.1.1 x.1.2)
  else
    let bt := fPolyTrim x.2.2
    if bt.isEmpty then .inr (fPolyMonic x.2.1 x.1.1 x.1.2)
    else .inl (x.1, (bt, (fPolyDivMod x.2.1 bt x.1.1 x.1.2).2))

private noncomputable def tmFPolyGcdStep :
    TM2Spec gcdStateEnc (sumBitEnc gcdStateEnc polyEnc) fPolyGcdStepFn :=
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mAB := TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)
  let mA := TM2Spec.comp mAB (TM2Spec.fst polyEnc polyEnc)
  let mB := TM2Spec.comp mAB (TM2Spec.snd polyEnc polyEnc)
  let mBT := TM2Spec.comp mB tmFPolyTrim
  let mMonic := TM2Spec.comp (TM2Spec.pair mRP mA) tmFPolyMonic
  let mRet := TM2Spec.comp mMonic (tmInr gcdStateEnc polyEnc)
  let mDiv := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mA mBT)) tmFPolyDivMod
  let mRem := TM2Spec.comp mDiv (TM2Spec.snd polyEnc polyEnc)
  let mNext := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mBT mRem)) (tmInl gcdStateEnc polyEnc)
  let mFull := TM2Spec.cond (TM2Spec.comp mP tmIsZero) mRet
    (TM2Spec.cond (TM2Spec.comp mBT (tmListIsNil natEnc)) mRet mNext)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma hasTS_tmFPolyGcdStep :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        (x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M)
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        D * M + (natEnc x.1.1).length)
      tmFPolyGcdStep := by
  let D : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let M : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
  let L : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (gcdStateEnc x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [L, D, M, gcdStateEnc]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have haE : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hbE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 haE hbE hP ⊢; clear * - h1 haE hbE hP; omega
  have hV : ValidTL gcdStateEnc (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_fst _ _
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hAB : IsLin (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_snd _ _
  have hA := isLin_comp hAB (isLin_fst polyEnc polyEnc)
  have hB := isLin_comp hAB (isLin_snd polyEnc polyEnc)
  have hBT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hbE : (polyEnc x.2.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hDsq : x.2.2.length + 1 ≤ D x ^ 2 := by
        have : x.2.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.2.length + 1) * ((polyEnc x.2.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hDsq hbE
          _ = 3 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at hmul ⊢; clear * - hmul; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [gcdStateEnc] at h
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hB) hasTS_tmFPolyTrim
  have hMonic := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hD : x.2.1.length + 1 ≤ D x := by dsimp only [D]; omega
      have hM : maxBits x.2.1 + (natEnc x.1.2).length + 1 ≤ M x := by dsimp only [M]; omega
      have h1 : (x.1.1 + 1) * ((maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2 + (natEnc x.1.1).length + 1) ≤
          (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        Nat.mul_le_mul_left _ (by have := Nat.pow_le_pow_left hM 2; omega)
      have h2 : (x.2.1.length + 1) * (maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2 ≤ D x ^ 2 * M x ^ 2 :=
        Nat.mul_le_mul (le_trans hD (by dsimp only [D]; nlinarith)) (Nat.pow_le_pow_left hM 2)
      have h3 : (x.2.1.length + 1) ^ 2 * (maxBits x.2.1 + (natEnc x.1.2).length + 1) ≤ D x ^ 3 * M x :=
        Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left hD 2)
          (calc D x ^ 2 = D x ^ 2 * 1 := (mul_one _).symm
            _ ≤ D x ^ 2 * D x := Nat.mul_le_mul_left _ (by dsimp only [D]; omega)
            _ = D x ^ 3 := by ring)) hM
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hm := Nat.mul_le_mul (by dsimp only [D]; omega : x.2.1.length + 1 ≤ D x)
        (by dsimp only [M]; omega : maxBits x.2.1 + (natEnc x.1.2).length + 1 ≤ M x)
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_of_isLin hV hA)) hasTS_tmFPolyMonic
  have hRet := hasTS_comp_lin hV hMonic (isLin_inr gcdStateEnc polyEnc)
  have hDiv := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hbtL := fPolyTrim_length_le x.2.2
      have hbtM := fPolyTrim_maxBits_le x.2.2
      have hD : x.2.1.length + (fPolyTrim x.2.2).length + 1 ≤ D x := by dsimp only [D]; omega
      have hM : maxBits x.2.1 + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1 ≤ M x := by
        dsimp only [M]; omega
      have h1 : (x.1.1 + 1) * ((maxBits x.2.1 + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1) ≤
          (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
        Nat.mul_le_mul_left _ (by have := Nat.pow_le_pow_left hM 2; omega)
      have h2 : (x.2.1.length + (fPolyTrim x.2.2).length + 1) ^ 2 *
            (maxBits x.2.1 + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ^ 2 ≤
          D x ^ 2 * M x ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
      have h3 : (x.2.1.length + (fPolyTrim x.2.2).length + 1) ^ 3 *
            (maxBits x.2.1 + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ≤
          D x ^ 3 * M x :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hbtL := fPolyTrim_length_le x.2.2
      have hbtM := fPolyTrim_maxBits_le x.2.2
      have hm := Nat.mul_le_mul
        (by dsimp only [D]; omega : x.2.1.length + (fPolyTrim x.2.2).length + 1 ≤ D x)
        (by dsimp only [M]; omega : maxBits x.2.1 + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1 ≤ M x)
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV (hasTS_of_isLin hV hA) hBT)) hasTS_tmFPolyDivMod
  have hRem := hasTS_comp_lin hV hDiv (isLin_snd polyEnc polyEnc)
  have hNext := hasTS_comp_lin hV
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV hBT hRem))
    (isLin_inl gcdStateEnc polyEnc)
  unfold tmFPolyGcdStep
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_cond hV (hasTS_of_isLin hV (isLin_comp hP isLin_tmIsZero)) hRet
      (hasTS_cond hV (hasTS_comp_lin hV hBT (isLin_tmListIsNil natEnc)) hRet hNext)))

private noncomputable def tmFPolyGcdLoop :
    TM2Spec gcdStateEnc polyEnc (fun x => fPolyGcdLoop x.1.1 x.1.2 x.2.1 x.2.2) :=
  let D₀ : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let Mmax : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    max (maxBits x.2.1) (max (maxBits x.2.2) (natEnc x.1.2).length) + 1
  let W : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => 40 * (D₀ x * Mmax x) + 4 * (natEnc x.1.1).length
  let Tmax : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + 1) * ((4 * Mmax x) ^ 2 + (natEnc x.1.1).length + 1) +
      D₀ x ^ 2 * (4 * Mmax x) ^ 2 + D₀ x ^ 3 * (4 * Mmax x) + W x
  let Inv : (ℕ × ℕ) × (List ℕ × List ℕ) → (ℕ × ℕ) × (List ℕ × List ℕ) → Prop := fun x₀ y =>
    y.1 = x₀.1 ∧
    y.2.1.length + y.2.2.length ≤ x₀.2.1.length + x₀.2.2.length ∧
    maxBits y.2.1 + 1 ≤ Mmax x₀ ∧
    maxBits y.2.2 + 1 ≤ Mmax x₀
  tmLoopTS
    (fun x => fPolyGcdLoop x.1.1 x.1.2 x.2.1 x.2.2)
    tmFPolyGcdStep hasTS_tmFPolyGcdStep
    Inv (fun y => y.2.2.length) (fun x₀ => x₀.2.2.length + 1) Tmax W
    (fun x₀ => by dsimp only [Inv, Mmax]; exact ⟨rfl, le_rfl, by omega, by omega⟩)
    (fun _ => le_rfl)
    (fun x₀ y hInv => by
      rcases hInv with ⟨h1, hlen, hm1, hm2⟩
      have hy1 : y.1.1 = x₀.1.1 := congrArg Prod.fst h1
      have hy2 : y.1.2 = x₀.1.2 := congrArg Prod.snd h1
      have hD : y.2.1.length + y.2.2.length + 1 ≤ D₀ x₀ := by dsimp only [D₀]; omega
      have hM : maxBits y.2.1 + maxBits y.2.2 + (natEnc x₀.1.2).length + 1 ≤ 4 * Mmax x₀ := by
        dsimp only [Mmax] at hm1 hm2 ⊢; omega
      have hT : (y.1.1 + 1) * ((maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.2).length + 1) ^ 2 +
            (natEnc y.1.1).length + 1) +
          (y.2.1.length + y.2.2.length + 1) ^ 2 *
            (maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.2).length + 1) ^ 2 +
          (y.2.1.length + y.2.2.length + 1) ^ 3 *
            (maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.2).length + 1) ≤ Tmax x₀ := by
        rw [hy1, hy2]; dsimp only [Tmax]
        have hA := Nat.mul_le_mul_left (x₀.1.1 + 1) (by have := Nat.pow_le_pow_left hM 2; omega :
          (maxBits y.2.1 + maxBits y.2.2 + (natEnc x₀.1.2).length + 1) ^ 2 + (natEnc x₀.1.1).length + 1 ≤
            (4 * Mmax x₀) ^ 2 + (natEnc x₀.1.1).length + 1)
        have hB := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
        have hC := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
        clear * - hA hB hC; omega
      have hS : (y.2.1.length + y.2.2.length + 1) *
          (maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.2).length + 1) + (natEnc y.1.1).length ≤ W x₀ := by
        rw [hy1, hy2]; dsimp only [W]
        have hm : (y.2.1.length + y.2.2.length + 1) *
            (maxBits y.2.1 + maxBits y.2.2 + (natEnc x₀.1.2).length + 1) ≤ 4 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ D₀ x₀ * (4 * Mmax x₀) := Nat.mul_le_mul hD hM
            _ = 4 * (D₀ x₀ * Mmax x₀) := by ring
        clear * - hm; omega
      have hEncY : (gcdStateEnc y).length ≤ W x₀ := by
        dsimp only [W, gcdStateEnc]
        have h1DM : 1 ≤ D₀ x₀ * Mmax x₀ := Nat.mul_pos (by dsimp only [D₀]; omega) (by dsimp only [Mmax]; omega)
        have haE : (polyEnc y.2.1).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.1.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ (by dsimp only [D₀]; omega)
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have hbE : (polyEnc y.2.2).length ≤ 2 * (D₀ x₀ * Mmax x₀) := by
          calc _ ≤ y.2.2.length * (2 * Mmax x₀) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
            _ ≤ D₀ x₀ * (2 * Mmax x₀) := Nat.mul_le_mul_right _ (by dsimp only [D₀]; omega)
            _ = 2 * (D₀ x₀ * Mmax x₀) := by ring
        have hP : (natEnc x₀.1.2).length + 1 ≤ D₀ x₀ * Mmax x₀ :=
          le_trans (by dsimp only [Mmax]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D₀]; omega))
        rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length, hy1, hy2]
        clear * - haE hbE hP h1DM; omega
      refine ⟨hT, hS, hEncY, by dsimp only [Tmax]; omega, ?_⟩
      dsimp only [fPolyGcdStepFn]
      by_cases hP : y.1.2 = 0
      · simp only [hP, decide_true, ↓reduceIte]
        unfold fPolyGcdLoop
        simp
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hbt : (fPolyTrim y.2.2).isEmpty = true
        · simp only [hbt, ↓reduceIte]
          unfold fPolyGcdLoop
          simp [hbt]
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          have hbt_ne : fPolyTrim y.2.2 ≠ [] := fun h0 => hbt (by simp [h0])
          have htr_id := fPolyTrim_idem y.2.2
          have hlt := (fPolyDivMod_length_le y.2.1 (fPolyTrim y.2.2) y.1.1 y.1.2).2.2.2 hP (by rwa [htr_id])
          rw [htr_id] at hlt
          have hbtL := fPolyTrim_length_le y.2.2
          have hbtM := fPolyTrim_maxBits_le y.2.2
          have hdmL := (fPolyDivMod_length_le y.2.1 (fPolyTrim y.2.2) y.1.1 y.1.2).2.1
          have hdmM := (fPolyDivMod_maxBits_le y.2.1 (fPolyTrim y.2.2) y.1.1 y.1.2).2
          have hP_le : (natEnc y.1.2).length + 1 ≤ Mmax x₀ := by rw [hy2]; dsimp only [Mmax]; omega
          refine ⟨⟨h1, ?_, ?_, ?_⟩, ?_, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
          · dsimp only; omega
          · conv_rhs => unfold fPolyGcdLoop
            have hcond : ¬(y.1.2 = 0 ∨ (fPolyTrim y.2.2).isEmpty = true) := by tauto
            simp only [hcond, ↓reduceIte]
          · omega)

/-- Compiled `TM2Spec` for monic polynomial GCD over `F_2[x]/(P)[X]`. -/
noncomputable def tmFPolyGcd :
    TM2Spec (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)) polyEnc
      (fun x => fPolyGcd x.2.1 x.2.2 x.1.1 x.1.2) :=
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)
  let mAB := TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)
  let mAT := TM2Spec.comp (TM2Spec.comp mAB (TM2Spec.fst polyEnc polyEnc)) tmFPolyTrim
  let mBT := TM2Spec.comp (TM2Spec.comp mAB (TM2Spec.snd polyEnc polyEnc)) tmFPolyTrim
  let mFull := TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mAT mBT)) tmFPolyGcdLoop
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmFPolyGcd :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        D * ((x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M))
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        D * M + (natEnc x.1.1).length)
      tmFPolyGcd := by
  let D : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let M : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    D x * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x)
  let L : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (gcdStateEnc x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [L, D, M, gcdStateEnc]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have haE : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hbE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 haE hbE hP ⊢; clear * - h1 haE hbE hP; omega
  have hV : ValidTL gcdStateEnc (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have hD1 : 1 ≤ D x := by dsimp only [D]; omega
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x ≤ T x :=
      Nat.le_mul_of_pos_left _ hD1
    dsimp only [T] at h3; clear * - h1 h2 h3; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_fst _ _
  have hAB : IsLin (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_snd _ _
  have hA := isLin_comp hAB (isLin_fst polyEnc polyEnc)
  have hB := isLin_comp hAB (isLin_snd polyEnc polyEnc)
  have hAT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have haE : (polyEnc x.2.1).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hD3 : x.2.1.length + 1 ≤ D x ^ 2 := by
        have : x.2.1.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.1.length + 1) * ((polyEnc x.2.1).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hD3 haE
          _ = 3 * (D x ^ 3 * M x) := by ring
      have hD1 : 1 ≤ D x := by dsimp only [D]; omega
      have hle : D x ^ 3 * M x ≤ D x * (D x ^ 3 * M x) := Nat.le_mul_of_pos_left _ hD1
      have hT : D x * (D x ^ 3 * M x) ≤ D x * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [D, M] at hmul hle hT ⊢; clear * - hmul hle hT; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [gcdStateEnc] at h
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hA) hasTS_tmFPolyTrim
  have hBT := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
      have hbE : (polyEnc x.2.2).length + 1 ≤ 3 * (D x * M x) := by
        have h : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
          calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
            _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
            _ = 2 * (D x * M x) := by ring
        clear * - h h1; omega
      have hD3 : x.2.2.length + 1 ≤ D x ^ 2 := by
        have : x.2.2.length + 1 ≤ D x := by dsimp only [D]; omega
        have : D x ≤ D x ^ 2 := by dsimp only [D]; nlinarith
        omega
      have hmul : (x.2.2.length + 1) * ((polyEnc x.2.2).length + 1) ≤ 3 * (D x ^ 3 * M x) := by
        calc _ ≤ D x ^ 2 * (3 * (D x * M x)) := Nat.mul_le_mul hD3 hbE
          _ = 3 * (D x ^ 3 * M x) := by ring
      have hD1 : 1 ≤ D x := by dsimp only [D]; omega
      have hle : D x ^ 3 * M x ≤ D x * (D x ^ 3 * M x) := Nat.le_mul_of_pos_left _ hD1
      have hT : D x * (D x ^ 3 * M x) ≤ D x * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [D, M] at hmul hle hT ⊢; clear * - hmul hle hT; omega)
    (fun x => by
      have h := hEncDM x; dsimp only [gcdStateEnc] at h
      rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length] at h; omega)
    (hasTS_of_isLin hV hB) hasTS_tmFPolyTrim
  have hLoop : HasTS T L tmFPolyGcdLoop := by
    unfold tmFPolyGcdLoop
    refine hasTS_mono 200 ?_ ?_ (tmLoopTS_hasTS _ _ _ _ _ _ _ _ _ _ _
      ⟨1, fun y => by
        have hbd := fPolyGcdLoop_bounds y.1.1 y.1.2 y.2.1 y.2.2
        have hE' : (polyEnc (fPolyGcdLoop y.1.1 y.1.2 y.2.1 y.2.2)).length ≤
            40 * (D y * (max (maxBits y.2.1) (max (maxBits y.2.2) (natEnc y.1.2).length) + 1)) := by
          have h1 : (polyEnc (fPolyGcdLoop y.1.1 y.1.2 y.2.1 y.2.2)).length ≤
              (fPolyGcdLoop y.1.1 y.1.2 y.2.1 y.2.2).length *
                (2 * (max (maxBits y.2.1) (max (maxBits y.2.2) (natEnc y.1.2).length) + 1)) :=
            le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by omega))
          calc _ ≤ D y * (2 * (max (maxBits y.2.1) (max (maxBits y.2.2) (natEnc y.1.2).length) + 1)) :=
                le_trans h1 (Nat.mul_le_mul_right _ (by dsimp only [D]; omega))
            _ ≤ _ := by ring_nf; omega
        dsimp only [D] at hE' ⊢; clear * - hE'; omega⟩)
    · intro y
      dsimp only [T, D, M]
      set Dy := y.2.1.length + y.2.2.length + 1
      set My := maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.2).length + 1
      set Mm := max (maxBits y.2.1) (max (maxBits y.2.2) (natEnc y.1.2).length) + 1
      have hMm : Mm ≤ My := by dsimp only [Mm, My]; omega
      have hEncY : (gcdStateEnc y).length ≤ 20 * (Dy * My + (natEnc y.1.1).length) := by
        have := hEncDM y; dsimp only [L, D, M] at this; dsimp only [Dy, My]; omega
      have h4sq : (4 * Mm) ^ 2 ≤ 16 * My ^ 2 := by
        calc _ = 16 * Mm ^ 2 := by ring
          _ ≤ 16 * My ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hMm 2)
      have hA : (y.1.1 + 1) * ((4 * Mm) ^ 2 + (natEnc y.1.1).length + 1) ≤
          16 * ((y.1.1 + 1) * (My ^ 2 + (natEnc y.1.1).length + 1)) := by
        calc _ ≤ (y.1.1 + 1) * (16 * (My ^ 2 + (natEnc y.1.1).length + 1)) :=
              Nat.mul_le_mul_left _ (by clear * - h4sq; omega)
          _ = 16 * ((y.1.1 + 1) * (My ^ 2 + (natEnc y.1.1).length + 1)) := by ring
      have hB : Dy ^ 2 * (4 * Mm) ^ 2 ≤ 16 * (Dy ^ 2 * My ^ 2) := by
        calc _ ≤ Dy ^ 2 * (16 * My ^ 2) := Nat.mul_le_mul_left _ h4sq
          _ = 16 * (Dy ^ 2 * My ^ 2) := by ring
      have hC : Dy ^ 3 * (4 * Mm) ≤ 4 * (Dy ^ 3 * My) := by
        calc _ = 4 * (Dy ^ 3 * Mm) := by ring
          _ ≤ 4 * (Dy ^ 3 * My) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hMm)
      have hDM_le : Dy * My ≤ Dy ^ 2 * My ^ 2 :=
        Nat.mul_le_mul (by dsimp only [Dy]; nlinarith) (by dsimp only [My]; nlinarith)
      have hR2_le : (natEnc y.1.1).length ≤ (y.1.1 + 1) * (My ^ 2 + (natEnc y.1.1).length + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      have hW_le : 40 * (Dy * Mm) + 4 * (natEnc y.1.1).length ≤
          40 * (Dy ^ 2 * My ^ 2) + 4 * ((y.1.1 + 1) * (My ^ 2 + (natEnc y.1.1).length + 1)) := by
        have hDMm : Dy * Mm ≤ Dy * My := Nat.mul_le_mul_left _ hMm
        clear * - hDMm hDM_le hR2_le; omega
      have h1_le : 1 ≤ Dy ^ 2 * My ^ 2 := Nat.mul_pos (by dsimp only [Dy]; positivity) (by dsimp only [My]; positivity)
      set Core := (y.1.1 + 1) * (My ^ 2 + (natEnc y.1.1).length + 1) + Dy ^ 2 * My ^ 2 + Dy ^ 3 * My
      have hSt : (y.1.1 + 1) * ((4 * Mm) ^ 2 + (natEnc y.1.1).length + 1) + Dy ^ 2 * (4 * Mm) ^ 2 +
            Dy ^ 3 * (4 * Mm) + (40 * (Dy * Mm) + 4 * (natEnc y.1.1).length) + 1 ≤ 80 * Core := by
        dsimp only [Core]; clear * - hA hB hC hW_le h1_le; omega
      have hMul : (y.2.2.length + 1) *
            ((y.1.1 + 1) * ((4 * Mm) ^ 2 + (natEnc y.1.1).length + 1) + Dy ^ 2 * (4 * Mm) ^ 2 +
              Dy ^ 3 * (4 * Mm) + (40 * (Dy * Mm) + 4 * (natEnc y.1.1).length) + 1) ≤
          80 * (Dy * Core) := by
        calc _ ≤ Dy * (80 * Core) := Nat.mul_le_mul (by dsimp only [Dy]; omega) hSt
          _ = 80 * (Dy * Core) := by ring
      have hCore_le : Core ≤ Dy * Core := Nat.le_mul_of_pos_left _ (by dsimp only [Dy]; omega)
      have hW_Core : 40 * (Dy * Mm) + 4 * (natEnc y.1.1).length ≤ 40 * Core := by
        dsimp only [Core]; clear * - hW_le; omega
      have hEncY_le : (gcdStateEnc y).length ≤ 20 * Core := by
        dsimp only [Core]; clear * - hEncY hDM_le hR2_le; omega
      dsimp only [Core, Dy, My, Mm] at hMul hCore_le hW_Core hEncY_le h1_le ⊢
      clear * - hMul hCore_le hW_Core hEncY_le h1_le; omega
    · intro y
      dsimp only [L, D, M]
      have hMm : max (maxBits y.2.1) (max (maxBits y.2.2) (natEnc y.1.2).length) + 1 ≤
          maxBits y.2.1 + maxBits y.2.2 + (natEnc y.1.2).length + 1 := by omega
      have hDM := Nat.mul_le_mul_left (y.2.1.length + y.2.2.length + 1) hMm
      have hEncY := hEncDM y
      dsimp only [L, D, M] at hEncY; clear * - hDM hEncY; omega
  have hMain := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have haL := fPolyTrim_length_le x.2.1; have hbL := fPolyTrim_length_le x.2.2
      have haM := fPolyTrim_maxBits_le x.2.1; have hbM := fPolyTrim_maxBits_le x.2.2
      have hD : (fPolyTrim x.2.1).length + (fPolyTrim x.2.2).length + 1 ≤ D x := by dsimp only [D]; omega
      have hM : maxBits (fPolyTrim x.2.1) + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1 ≤ M x := by
        dsimp only [M]; omega
      have hCore : (x.1.1 + 1) * ((maxBits (fPolyTrim x.2.1) + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1) +
          ((fPolyTrim x.2.1).length + (fPolyTrim x.2.2).length + 1) ^ 2 *
            (maxBits (fPolyTrim x.2.1) + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ^ 2 +
          ((fPolyTrim x.2.1).length + (fPolyTrim x.2.2).length + 1) ^ 3 *
            (maxBits (fPolyTrim x.2.1) + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ≤
          (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x := by
        have h1 := Nat.mul_le_mul_left (x.1.1 + 1) (by have := Nat.pow_le_pow_left hM 2; omega :
          (maxBits (fPolyTrim x.2.1) + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1 ≤ M x ^ 2 + (natEnc x.1.1).length + 1)
        have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
        have h3 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
        clear * - h1 h2 h3; omega
      have hAll := Nat.mul_le_mul hD hCore
      dsimp only [D, M] at hAll ⊢; clear * - hAll; omega)
    (fun x => by
      dsimp only [L, D, M]
      have haL := fPolyTrim_length_le x.2.1; have hbL := fPolyTrim_length_le x.2.2
      have haM := fPolyTrim_maxBits_le x.2.1; have hbM := fPolyTrim_maxBits_le x.2.2
      have hm := Nat.mul_le_mul
        (by dsimp only [D]; omega : (fPolyTrim x.2.1).length + (fPolyTrim x.2.2).length + 1 ≤ D x)
        (by dsimp only [M]; omega : maxBits (fPolyTrim x.2.1) + maxBits (fPolyTrim x.2.2) + (natEnc x.1.2).length + 1 ≤ M x)
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV hAT hBT)) hLoop
  unfold tmFPolyGcd
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl) (hasTS_weaken _ hMain)

/-- Modular squaring `g^2 mod f` over `F_2[x]/(P)[X]`. -/
def fPolySqMod (g f : List ℕ) (R₂ P : ℕ) : List ℕ :=
  (fPolyDivMod (fPolyMul g g P) f R₂ P).2

lemma fPolySqMod_trimmed (g f : List ℕ) (R₂ P : ℕ) : PolyTrimmed (fPolySqMod g f R₂ P) :=
  (fPolyDivMod_trimmed _ _ _ _).2

lemma fPolySqMod_length_lt {P : ℕ} (hP : P ≠ 0) (g : List ℕ) {f : List ℕ} (hf : fPolyTrim f ≠ []) (R₂ : ℕ) :
    (fPolySqMod g f R₂ P).length < (fPolyTrim f).length :=
  (fPolyDivMod_length_le _ _ _ _).2.2.2 hP hf

lemma fPolySqMod_maxBits_lt {P : ℕ} (hP : P ≠ 0) (g f : List ℕ) (R₂ : ℕ) :
    maxBits (fPolySqMod g f R₂ P) ≤ (natEnc P).length - 1 := by
  unfold fPolySqMod
  have h1 := (fPolyDivMod_maxBits_lt hP (fPolyMul g g P) f R₂).2
  have h2 := fPolyMul_maxBits_lt hP g g
  omega

lemma fPolySqMod_maxBits_le (g f : List ℕ) (R₂ P : ℕ) :
    maxBits (fPolySqMod g f R₂ P) ≤ (natEnc P).length := by
  by_cases hP : P = 0
  · subst hP; unfold fPolySqMod fPolyMul fPolyDivMod; simp [fPolyTrim, maxBits]
  · have := fPolySqMod_maxBits_lt hP g f R₂; omega

theorem polyOfList_fPolySqMod {P R₂ : ℕ}
    (hIrr : Irreducible (natToPolyF2 P)) (hdeg : (natToPolyF2 P).natDegree = R₂) (hR₂ : 1 ≤ R₂)
    (g : List ℕ) {f : List ℕ} (hf : PolyBounded R₂ f) (hf_ne : polyOfList P f ≠ 0) :
    let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
    polyOfList P (fPolySqMod g f R₂ P) = (polyOfList P g) ^ 2 % polyOfList P f := by
  let _ : Fact (Irreducible (natToPolyF2 P)) := ⟨hIrr⟩
  have hP : P ≠ 0 := fun h => hIrr.ne_zero (by rw [h, natToPolyF2_zero])
  unfold fPolySqMod
  rw [(polyOfList_fPolyDivMod hIrr hdeg hR₂ (fPolyMul g g P) hf hf_ne).2,
    polyOfList_fPolyMul hP, sq]

/-- Compiled `TM2Spec` for modular squaring `g^2 mod f` over `F_2[x]/(P)[X]`. -/
noncomputable def tmFPolySqMod :
    TM2Spec (pairBitEnc nat2Enc (pairBitEnc polyEnc polyEnc)) polyEnc
      (fun x => fPolySqMod x.2.1 x.2.2 x.1.1 x.1.2) :=
  let mRP := TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)
  let mP := TM2Spec.comp mRP (TM2Spec.snd natEnc natEnc)
  let mGF := TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)
  let mG := TM2Spec.comp mGF (TM2Spec.fst polyEnc polyEnc)
  let mF := TM2Spec.comp mGF (TM2Spec.snd polyEnc polyEnc)
  let mSq := TM2Spec.comp (TM2Spec.pair mP (TM2Spec.pair mG mG)) tmFPolyMul
  let mFull := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mRP (TM2Spec.pair mSq mF)) tmFPolyDivMod)
    (TM2Spec.snd polyEnc polyEnc)
  mFull.weaken (fun _ => rfl) mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma hasTS_tmFPolySqMod :
    HasTS
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        (x.1.1 + 1) * (M ^ 2 + (natEnc x.1.1).length + 1) + D ^ 2 * M ^ 2 + D ^ 3 * M)
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        let D := x.2.1.length + x.2.2.length + 1
        let M := maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
        D * M + (natEnc x.1.1).length)
      tmFPolySqMod := by
  let D : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => x.2.1.length + x.2.2.length + 1
  let M : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    maxBits x.2.1 + maxBits x.2.2 + (natEnc x.1.2).length + 1
  let T : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x =>
    (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) + D x ^ 2 * M x ^ 2 + D x ^ 3 * M x
  let L : (ℕ × ℕ) × (List ℕ × List ℕ) → ℕ := fun x => D x * M x + (natEnc x.1.1).length
  have hEncDM : ∀ x, (gcdStateEnc x).length + 1 ≤ 20 * L x := fun x => by
    dsimp only [L, D, M, gcdStateEnc]
    have h1 : 1 ≤ D x * M x := Nat.mul_pos (by dsimp only [D]; omega) (by dsimp only [M]; omega)
    have haE : (polyEnc x.2.1).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.1.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hbE : (polyEnc x.2.2).length ≤ 2 * (D x * M x) := by
      calc _ ≤ x.2.2.length * (2 * M x) := le_trans (polyEnc_length_le_mul_maxBits _) (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
        _ ≤ D x * (2 * M x) := Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
        _ = 2 * (D x * M x) := by ring
    have hP : (natEnc x.1.2).length + 1 ≤ D x * M x :=
      le_trans (by dsimp only [M]; omega) (Nat.le_mul_of_pos_left _ (by dsimp only [D]; omega))
    rw [pairBitEnc_length, nat2Enc_len, pairBitEnc_length]
    dsimp only [D, M] at h1 haE hbE hP ⊢; clear * - h1 haE hbE hP; omega
  have hV : ValidTL gcdStateEnc (fun x => 20 * T x) (fun x => 20 * L x) := fun x => by
    refine ⟨hEncDM x, ?_⟩
    dsimp only [T, L]
    have h1 : D x * M x ≤ D x ^ 2 * M x ^ 2 :=
      Nat.mul_le_mul (by dsimp only [D]; nlinarith) (by dsimp only [M]; nlinarith)
    have h2 : (natEnc x.1.1).length ≤ (x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    clear * - h1 h2; omega
  have hRP : IsLin (TM2Spec.fst nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_fst _ _
  have hP := isLin_comp hRP (isLin_snd natEnc natEnc)
  have hGF : IsLin (TM2Spec.snd nat2Enc (pairBitEnc polyEnc polyEnc)) := isLin_snd _ _
  have hG := isLin_comp hGF (isLin_fst polyEnc polyEnc)
  have hF := isLin_comp hGF (isLin_snd polyEnc polyEnc)
  have hSq := hasTS_comp_gen hV 1
    (fun x => by
      dsimp only [T, D, M]
      have hD : x.2.1.length + x.2.1.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hM : maxBits x.2.1 + maxBits x.2.1 + (natEnc x.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
      have h2 : (x.2.1.length + x.2.1.length + 1) ^ 2 *
            (maxBits x.2.1 + maxBits x.2.1 + (natEnc x.1.2).length + 1) ^ 2 ≤ 16 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ (2 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
          _ = 16 * (D x ^ 2 * M x ^ 2) := by ring
      have h3 : (x.2.1.length + x.2.1.length + 1) ^ 3 *
            (maxBits x.2.1 + maxBits x.2.1 + (natEnc x.1.2).length + 1) ≤ 16 * (D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
          _ = 16 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at h2 h3 ⊢; clear * - h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hD : x.2.1.length + x.2.1.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hM : maxBits x.2.1 + maxBits x.2.1 + (natEnc x.1.2).length + 1 ≤ 2 * M x := by dsimp only [M]; omega
      have hm : (x.2.1.length + x.2.1.length + 1) *
          (maxBits x.2.1 + maxBits x.2.1 + (natEnc x.1.2).length + 1) ≤ 4 * (D x * M x) := by
        calc _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul hD hM
          _ = 4 * (D x * M x) := by ring
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hP) (hasTS_pair hV (hasTS_of_isLin hV hG) (hasTS_of_isLin hV hG)))
    hasTS_tmFPolyMul
  have hDiv := hasTS_comp_gen hV 4
    (fun x => by
      dsimp only [T, D, M]
      have hsqL := fPolyMul_length_le x.2.1 x.2.1 x.1.2
      have hsqM := fPolyMul_maxBits_le x.2.1 x.2.1 x.1.2
      have hD : (fPolyMul x.2.1 x.2.1 x.1.2).length + x.2.2.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hM : maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1 ≤ 2 * M x := by
        dsimp only [M]; omega
      have h1 : (x.1.1 + 1) * ((maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ^ 2 +
            (natEnc x.1.1).length + 1) ≤ 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by
        have hsq : (maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ^ 2 ≤ 4 * M x ^ 2 := by
          calc _ ≤ (2 * M x) ^ 2 := Nat.pow_le_pow_left hM 2
            _ = 4 * M x ^ 2 := by ring
        calc _ ≤ (x.1.1 + 1) * (4 * (M x ^ 2 + (natEnc x.1.1).length + 1)) :=
              Nat.mul_le_mul_left _ (by clear * - hsq; omega)
          _ = 4 * ((x.1.1 + 1) * (M x ^ 2 + (natEnc x.1.1).length + 1)) := by ring
      have h2 : ((fPolyMul x.2.1 x.2.1 x.1.2).length + x.2.2.length + 1) ^ 2 *
            (maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ^ 2 ≤
          16 * (D x ^ 2 * M x ^ 2) := by
        calc _ ≤ (2 * D x) ^ 2 * (2 * M x) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hM 2)
          _ = 16 * (D x ^ 2 * M x ^ 2) := by ring
      have h3 : ((fPolyMul x.2.1 x.2.1 x.1.2).length + x.2.2.length + 1) ^ 3 *
            (maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ≤
          16 * (D x ^ 3 * M x) := by
        calc _ ≤ (2 * D x) ^ 3 * (2 * M x) := Nat.mul_le_mul (Nat.pow_le_pow_left hD 3) hM
          _ = 16 * (D x ^ 3 * M x) := by ring
      dsimp only [D, M] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega)
    (fun x => by
      dsimp only [L, D, M]
      have hsqL := fPolyMul_length_le x.2.1 x.2.1 x.1.2
      have hsqM := fPolyMul_maxBits_le x.2.1 x.2.1 x.1.2
      have hD : (fPolyMul x.2.1 x.2.1 x.1.2).length + x.2.2.length + 1 ≤ 2 * D x := by dsimp only [D]; omega
      have hM : maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1 ≤ 2 * M x := by
        dsimp only [M]; omega
      have hm : ((fPolyMul x.2.1 x.2.1 x.1.2).length + x.2.2.length + 1) *
          (maxBits (fPolyMul x.2.1 x.2.1 x.1.2) + maxBits x.2.2 + (natEnc x.1.2).length + 1) ≤ 4 * (D x * M x) := by
        calc _ ≤ (2 * D x) * (2 * M x) := Nat.mul_le_mul hD hM
          _ = 4 * (D x * M x) := by ring
      dsimp only [D, M] at hm ⊢; clear * - hm; omega)
    (hasTS_pair hV (hasTS_of_isLin hV hRP) (hasTS_pair hV hSq (hasTS_of_isLin hV hF))) hasTS_tmFPolyDivMod
  unfold tmFPolySqMod
  exact hasTS_mono 20 (fun _ => le_rfl) (fun _ => le_rfl)
    (hasTS_weaken _ (hasTS_comp_lin hV hDiv (isLin_snd polyEnc polyEnc)))

end PolyArith

end PrimeFinTM2.TM2.Repair
