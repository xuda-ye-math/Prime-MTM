import PrimeFinTM2.FiniteFields.FiniteFieldFoundations
import PrimeMTM.SyndromeDecoding
import PrimeFinTM2.TapeSubroutines.BinaryArithmetic

/-!
# Table-Free Finite Field $\mathbb{F}_{2^R}$ on `FinTM2`

Provides a complete, table-free `FinTM2` implementation of $\mathbb{F}_{2^R} = \mathbb{F}_2[x] / (P(x))$,
where polynomials in $\mathbb{F}_2[x]$ are encoded natively as natural numbers `n : ℕ` whose bit `i`
is the coefficient of `X^i` via `natToPolyF2 : ℕ → Polynomial (ZMod 2)`:

1. **Exact Bridge (`natToPolyF2`)**: recursive characterization, coefficient/testBit formula,
   XOR = polynomial addition/subtraction, bit-shifts = multiplication by `X^k`, `natDegree = Nat.log 2`,
   automatic monicity for `n ≠ 0`, and full bijection `natToPolyF2Equiv : ℕ ≃ Polynomial (ZMod 2)`.
2. **Table-Free $\mathbb{F}_2[x]$ & $\mathbb{F}_{2^R}$ Arithmetic**:
   - `tmF2Add` (`tmNatXor`, $O(R)$ time & space)
   - `tmF2Rem` (binary polynomial long division, $O((|a|+|P|+1)^2)$ time, $O(|a|+|P|+1)$ space)
   - `tmF2MulMod` (shift-and-XOR mod `P`, $O((|a|+|b|+|P|+1)^2)$ time, $O(|a|+|b|+|P|+1)$ space)

The remaining field operations (`tmF2PowMod`, `tmF2Gcd`, `tmF2Inv`), the search for an irreducible
polynomial (`tmFindIrredF2`) and the channel evaluation (`tmEvalChannelPhi`) are in
`BinaryExtensionFieldOperations.lean`.
-/

open Polynomial Turing Computability PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.FiniteFields

/-! ## Section 1: Exact Bridge `natToPolyF2 : ℕ → Polynomial (ZMod 2)` -/

/-- Interpret a natural number `n` as a polynomial in `(ZMod 2)[X]` whose `i`-th coefficient is
the `i`-th binary digit of `n`. -/
noncomputable def natToPolyF2 (n : ℕ) : Polynomial (ZMod 2) :=
  if h : n = 0 then 0
  else Polynomial.C ((n % 2 : ℕ) : ZMod 2) + Polynomial.X * natToPolyF2 (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

@[simp] lemma natToPolyF2_zero : natToPolyF2 0 = 0 := by
  rw [natToPolyF2]; rfl

lemma natToPolyF2_unfold (n : ℕ) :
    natToPolyF2 n = Polynomial.C ((n % 2 : ℕ) : ZMod 2) + Polynomial.X * natToPolyF2 (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp
  · conv_lhs => rw [natToPolyF2]
    simp [hn]

@[simp] lemma natToPolyF2_one : natToPolyF2 1 = 1 := by
  rw [natToPolyF2_unfold]; simp

@[simp] lemma natToPolyF2_two : natToPolyF2 2 = Polynomial.X := by
  rw [natToPolyF2_unfold]; simp

lemma natToPolyF2_two_mul (n : ℕ) : natToPolyF2 (2 * n) = Polynomial.X * natToPolyF2 n := by
  rw [natToPolyF2_unfold]
  have hmod : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n (by decide)
  rw [hmod, hdiv]; simp

lemma natToPolyF2_two_mul_add_one (n : ℕ) :
    natToPolyF2 (2 * n + 1) = 1 + Polynomial.X * natToPolyF2 n := by
  rw [natToPolyF2_unfold]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]; simp

lemma natToPolyF2_mul_two_pow (a k : ℕ) :
    natToPolyF2 (a * 2 ^ k) = Polynomial.X ^ k * natToPolyF2 a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by ring
    rw [hmul, natToPolyF2_two_mul, ih, pow_succ', mul_assoc]

lemma natToPolyF2_two_pow (k : ℕ) : natToPolyF2 (2 ^ k) = Polynomial.X ^ k := by
  simpa using natToPolyF2_mul_two_pow 1 k

/-- Exact coefficient formula: bit `i` of `n` is the `i`-th coefficient of `natToPolyF2 n`. -/
theorem natToPolyF2_coeff (n i : ℕ) :
    (natToPolyF2 n).coeff i = if n.testBit i then 1 else 0 := by
  induction i generalizing n with
  | zero =>
    rw [natToPolyF2_unfold, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, add_zero, Nat.testBit_zero]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  | succ i ih =>
    rw [natToPolyF2_unfold, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, ih (n / 2), Nat.testBit_succ]

lemma natToPolyF2_eq_sum (n : ℕ) :
    natToPolyF2 n =
      ∑ i ∈ Finset.range (Nat.size n),
        if n.testBit i then (Polynomial.X : Polynomial (ZMod 2)) ^ i else 0 := by
  ext j
  rw [natToPolyF2_coeff, Polynomial.finsetSum_coeff]
  by_cases hj : j < Nat.size n
  · rw [Finset.sum_eq_single j]
    · split_ifs <;> simp
    · intro i _ hij
      split_ifs <;> simp [Polynomial.coeff_X_pow, hij.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
  · have hlt : n < 2 ^ j :=
      lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by decide) (by omega))
    have htb : n.testBit j = false := Nat.testBit_lt_two_pow hlt
    rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
    split_ifs <;> simp [Polynomial.coeff_X_pow, hij.symm]

/-- Bitwise XOR on `ℕ` corresponds exactly to addition in `(ZMod 2)[X]`. -/
theorem natToPolyF2_xor (a b : ℕ) :
    natToPolyF2 (a ^^^ b) = natToPolyF2 a + natToPolyF2 b := by
  ext i
  rw [Polynomial.coeff_add, natToPolyF2_coeff, natToPolyF2_coeff, natToPolyF2_coeff,
    Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-- Subtraction in `(ZMod 2)[X]` coincides with addition. -/
lemma polyF2_sub_eq_add (f g : Polynomial (ZMod 2)) : f - g = f + g := by
  ext i; rw [Polynomial.coeff_sub, Polynomial.coeff_add]; exact CharTwo.sub_eq_add _ _

lemma natToPolyF2_sub (a b : ℕ) :
    natToPolyF2 a - natToPolyF2 b = natToPolyF2 (a ^^^ b) := by
  rw [polyF2_sub_eq_add, natToPolyF2_xor]

/-- `natToPolyF2` is injective. -/
theorem natToPolyF2_injective : Function.Injective natToPolyF2 := by
  intro a b h
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) h
  rw [natToPolyF2_coeff, natToPolyF2_coeff] at hc
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hc ⊢

@[simp] lemma natToPolyF2_eq_zero_iff {n : ℕ} : natToPolyF2 n = 0 ↔ n = 0 :=
  ⟨fun h => natToPolyF2_injective (by simpa using h), fun h => by subst h; exact natToPolyF2_zero⟩

/-- `natToPolyF2` is surjective onto `Polynomial (ZMod 2)`. -/
theorem natToPolyF2_surjective : Function.Surjective natToPolyF2 := by
  intro f
  generalize hd : f.natDegree = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases hf : f = 0
    · exact ⟨0, by simp [hf]⟩
    · have hdecomp : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
        ext i; cases i with
        | zero => simp
        | succ i => simp [Polynomial.coeff_divX]
      by_cases hd0 : d = 0
      · have hdeg0 : f.natDegree = 0 := hd.trans hd0
        have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : f.coeff 0 = 1 := by
          have hne : f.coeff 0 ≠ 0 := fun h0 => hf (by rw [hfC, h0, map_zero])
          generalize f.coeff 0 = c at hne ⊢
          fin_cases c
          · exact absurd rfl hne
          · rfl
        exact ⟨1, by rw [natToPolyF2_one, hfC, hc0, map_one]⟩
      · have hdivX_deg : f.divX.natDegree < d := by
          have hle : f.divX.natDegree ≤ d - 1 := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
            rw [Polynomial.coeff_divX]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          omega
        rcases ih f.divX.natDegree hdivX_deg f.divX rfl with ⟨q, hq⟩
        have hc0_cases : f.coeff 0 = 0 ∨ f.coeff 0 = 1 := by
          generalize f.coeff 0 = c
          fin_cases c
          · left; rfl
          · right; rfl
        rcases hc0_cases with h0 | h1
        · refine ⟨2 * q, ?_⟩
          rw [natToPolyF2_two_mul, hq]
          conv_rhs => rw [hdecomp, h0, map_zero, zero_add]
        · refine ⟨2 * q + 1, ?_⟩
          rw [natToPolyF2_two_mul_add_one, hq]
          conv_rhs => rw [hdecomp, h1, map_one]

/-- Exact bijection between `ℕ` and `(ZMod 2)[X]`. -/
noncomputable def natToPolyF2Equiv : ℕ ≃ Polynomial (ZMod 2) :=
  Equiv.ofBijective natToPolyF2 ⟨natToPolyF2_injective, natToPolyF2_surjective⟩

/-- For every `n ≠ 0`, `natDegree (natToPolyF2 n) = Nat.log 2 n`. -/
theorem natToPolyF2_natDegree {n : ℕ} (hn : n ≠ 0) :
    (natToPolyF2 n).natDegree = Nat.log 2 n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [natToPolyF2_coeff]
    have hlt : n < 2 ^ i :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) n)
        (Nat.pow_le_pow_right (by decide) hi)
    rw [Nat.testBit_lt_two_pow hlt]; rfl
  · rw [natToPolyF2_coeff]
    have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
      rw [Nat.pow_succ] at hlt
      exact Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
    have htb : n.testBit (Nat.log 2 n) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    rw [htb]; simp

/-- Every nonzero polynomial in `(ZMod 2)[X]` is monic. -/
theorem natToPolyF2_monic {n : ℕ} (hn : n ≠ 0) : (natToPolyF2 n).Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natToPolyF2_natDegree hn, natToPolyF2_coeff]
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by
    rw [Nat.pow_succ] at hlt
    exact Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
  have htb : n.testBit (Nat.log 2 n) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
  rw [htb]; simp

/-- Monic polynomials of degree `R` correspond exactly to `2^R ≤ n < 2^(R+1)`. -/
theorem natToPolyF2_natDegree_eq_iff {n R : ℕ} :
    (n ≠ 0 ∧ (natToPolyF2 n).natDegree = R) ↔ (2 ^ R ≤ n ∧ n < 2 ^ (R + 1)) := by
  constructor
  · rintro ⟨hn, hdeg⟩
    rw [natToPolyF2_natDegree hn] at hdeg
    rw [← hdeg]
    exact ⟨Nat.pow_log_le_self 2 hn, Nat.lt_pow_succ_log_self (by decide) n⟩
  · rintro ⟨hge, hlt⟩
    have hpos : 0 < 2 ^ R := pow_pos (by decide) R
    have hn : n ≠ 0 := by omega
    refine ⟨hn, ?_⟩
    rw [natToPolyF2_natDegree hn]
    have h1 : R ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hge
    have h2 : Nat.log 2 n < R + 1 := (Nat.log_lt_iff_lt_pow (by decide) hn).mpr hlt
    omega

lemma natEnc_length_eq_natDegree_add_one {n : ℕ} (hn : n ≠ 0) :
    (natEnc n).length = (natToPolyF2 n).natDegree + 1 := by
  rw [natEnc_length_eq_log2_add_one hn, natToPolyF2_natDegree hn]

lemma natEnc_length_lt_iff_degree_lt {a P : ℕ} (hP : P ≠ 0) :
    (natEnc a).length < (natEnc P).length ↔
      (natToPolyF2 a).degree < (natToPolyF2 P).degree := by
  have hP0 : natToPolyF2 P ≠ 0 := fun h => hP (natToPolyF2_eq_zero_iff.mp h)
  rw [Polynomial.degree_eq_natDegree hP0]
  by_cases ha : a = 0
  · subst ha; simp [natEnc_length_zero, natEnc_length_pos_iff.mpr hP]
  · have ha0 : natToPolyF2 a ≠ 0 := fun h => ha (natToPolyF2_eq_zero_iff.mp h)
    rw [Polynomial.degree_eq_natDegree ha0, natEnc_length_eq_natDegree_add_one ha,
      natEnc_length_eq_natDegree_add_one hP, Nat.cast_lt]
    omega

lemma natEnc_length_xor_le (a b : ℕ) :
    (natEnc (a ^^^ b)).length ≤ max (natEnc a).length (natEnc b).length := by
  rw [natEnc_length, Nat.size_le]
  set m := max (natEnc a).length (natEnc b).length
  have ha : a < 2 ^ m := lt_of_lt_of_le (lt_two_pow_natEnc_length a)
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ m := lt_of_lt_of_le (lt_two_pow_natEnc_length b)
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact Nat.xor_lt_two_pow ha hb

lemma natEnc_length_xor_lt_of_eq {a b : ℕ} (hb : b ≠ 0)
    (heq : (natEnc a).length = (natEnc b).length) :
    (natEnc (a ^^^ b)).length < (natEnc b).length := by
  have ha : a ≠ 0 := by
    intro h0; have hpos := natEnc_length_pos_iff.mpr hb
    rw [h0, natEnc_length_zero] at heq; omega
  have hlen : (natEnc b).length = Nat.log 2 b + 1 := natEnc_length_eq_log2_add_one hb
  have hlog : Nat.log 2 a = Nat.log 2 b := by have := natEnc_length_eq_log2_add_one ha; omega
  set k := Nat.log 2 b
  have hlt_a : a < 2 ^ (k + 1) := by rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide) a
  have hlt_b : b < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hlt_xor : a ^^^ b < 2 ^ (k + 1) := Nat.xor_lt_two_pow hlt_a hlt_b
  have htb_a : a.testBit k = true := by
    have hge : 2 ^ k ≤ a := by rw [← hlog]; exact Nat.pow_log_le_self 2 ha
    have hdiv : a / 2 ^ k = 1 := by
      rw [Nat.pow_succ] at hlt_a; exact Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
  have htb_b : b.testBit k = true := by
    have hge : 2 ^ k ≤ b := Nat.pow_log_le_self 2 hb
    have hdiv : b / 2 ^ k = 1 := by
      rw [Nat.pow_succ] at hlt_b; exact Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
  have hlt_k : a ^^^ b < 2 ^ k := by
    by_contra hge
    have hge' : 2 ^ k ≤ a ^^^ b := by omega
    have hdiv : (a ^^^ b) / 2 ^ k = 1 := by
      rw [Nat.pow_succ] at hlt_xor; exact Nat.div_eq_of_lt_le (by simpa using hge') (by omega)
    have htb_x : (a ^^^ b).testBit k = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
    rw [Nat.testBit_xor, htb_a, htb_b] at htb_x
    exact absurd htb_x (by decide)
  have hsize : (natEnc (a ^^^ b)).length ≤ k := by rw [natEnc_length]; exact Nat.size_le.mpr hlt_k
  omega

/-- In `(ZMod 2)[X]`, the unique unit is `1`. -/
lemma isUnit_polyF2_iff {p : Polynomial (ZMod 2)} : IsUnit p ↔ p = 1 := by
  constructor
  · intro hu
    have hp0 : p ≠ 0 := hu.ne_zero
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
    have hc : p.coeff 0 = 1 := by
      have hne : p.coeff 0 ≠ 0 := fun h0 => hp0 (by rw [hpC, h0, map_zero])
      generalize p.coeff 0 = c at hne ⊢
      fin_cases c
      · exact absurd rfl hne
      · rfl
    rw [hpC, hc, map_one]
  · rintro rfl; exact isUnit_one

lemma polyF2_mod_eq_self_of_degree_lt {f g : Polynomial (ZMod 2)}
    (h : f.degree < g.degree) : f % g = f := by
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, Polynomial.degree_zero] at h; exact not_lt_bot h
  have hlt : (f % g).degree < g.degree := Polynomial.degree_mod_lt f hg0
  have heq := EuclideanDomain.div_add_mod f g
  have hdiv : g * (f / g) = f - f % g := eq_sub_of_add_eq heq
  have hq0 : f / g = 0 := by
    by_contra hne
    have hge : g.degree ≤ (g * (f / g)).degree := by
      rw [Polynomial.degree_mul, add_comm]
      have h0 : (0 : WithBot ℕ) ≤ (f / g).degree := Polynomial.zero_le_degree_iff.mpr hne
      simpa using add_le_add_left h0 g.degree
    have hsub_lt : (f - f % g).degree < g.degree := by
      rw [polyF2_sub_eq_add]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h hlt)
    rw [hdiv] at hge
    exact not_lt_of_ge hge hsub_lt
  rw [hq0, mul_zero, zero_add] at heq
  exact heq

lemma polyF2_add_mul_mod (f g q : Polynomial (ZMod 2)) :
    (f + q * g) % g = f % g := by
  by_cases hg : g = 0
  · subst hg; simp
  · have h1 := EuclideanDomain.div_add_mod f g
    have h2 := EuclideanDomain.div_add_mod (f + q * g) g
    have hsub : (f + q * g) % g - f % g = g * ((f / g + q) - (f + q * g) / g) := by
      calc (f + q * g) % g - f % g
          = (f + q * g - g * ((f + q * g) / g)) - (f - g * (f / g)) := by
            rw [eq_sub_of_add_eq' h2, eq_sub_of_add_eq' h1]
        _ = g * ((f / g + q) - (f + q * g) / g) := by ring
    have hlt : ((f + q * g) % g - f % g).degree < g.degree := by
      rw [polyF2_sub_eq_add]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_mod_lt _ hg) (Polynomial.degree_mod_lt _ hg))
    have hzero : (f / g + q) - (f + q * g) / g = 0 := by
      by_contra hne
      have hge : g.degree ≤ (g * ((f / g + q) - (f + q * g) / g)).degree := by
        rw [Polynomial.degree_mul, add_comm]
        have h0 : (0 : WithBot ℕ) ≤ ((f / g + q) - (f + q * g) / g).degree :=
          Polynomial.zero_le_degree_iff.mpr hne
        simpa using add_le_add_left h0 g.degree
      rw [← hsub] at hge
      exact not_lt_of_ge hge hlt
    rw [hzero, mul_zero] at hsub
    exact sub_eq_zero.mp hsub

lemma polyF2_mul_mod_left (f g P : Polynomial (ZMod 2)) :
    ((f % P) * g) % P = (f * g) % P := by
  conv_rhs => rw [← EuclideanDomain.div_add_mod f P, add_mul]
  rw [add_comm, mul_assoc, mul_comm P]
  exact (polyF2_add_mul_mod (f % P * g) P ((f / P) * g)).symm

lemma polyF2_mul_mod_right (f g P : Polynomial (ZMod 2)) :
    (f * (g % P)) % P = (f * g) % P := by
  rw [mul_comm f (g % P), mul_comm f g]; exact polyF2_mul_mod_left g f P

/-! ## Section 2: Compact Linear & Loop Complexity Calculus for `TM2Spec` -/

private lemma mul_le_mul_swap {c a b k : ℕ} (h : a ≤ k * b) : c * a ≤ k * (c * b) := by
  calc c * a ≤ c * (k * b) := Nat.mul_le_mul_left c h
    _ = k * (c * b) := by ring

private lemma comp_time_le {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 := by
  rw [tm2Spec_comp_timeOf]; linarith only [h₁, h₂]

private lemma comp_space_le {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have h := tm2Spec_comp_spaceOf_le M₁ M₂ a; linarith only [h, h₁, h₂]

private lemma pair_time_le {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 := by
  rw [tm2Spec_pair_timeOf]; linarith only [h₁, h₂]

private lemma pair_space_le {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 := by
  have h := tm2Spec_pair_spaceOf_le M₁ M₂ a; linarith only [h, h₁, h₂]

private lemma cond_time_le {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {tTest tBranch : ℕ} (hTest : M_test.timeOf a ≤ tTest)
    (hBranch : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ tBranch) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤
      2 * tTest + 2 * tBranch + 6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 := by
  rw [tm2Spec_cond_timeOf]; linarith only [hTest, hBranch]

private lemma cond_space_le {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {sTest sBranch : ℕ} (hTest : M_test.spaceOf a ≤ sTest)
    (hBranch : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ sBranch) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤
      sTest + sBranch + 3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 := by
  have h := tm2Spec_cond_spaceOf_le M_test M_t M_f a; linarith only [h, hTest, hBranch]

private lemma nat2Enc_len (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma nat3Enc_len (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length = 2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma nat4Enc_len (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

/-- A `TM2Spec` has linear time, linear space, and linear output blowup in `(ea x).length + 1`. -/
private def IsLin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  ∃ C : ℕ, ∀ x, M.timeOf x ≤ C * ((ea x).length + 1) ∧
    M.spaceOf x ≤ C * ((ea x).length + 1) ∧
    (eb (f x)).length ≤ C * ((ea x).length + 1)

private lemma isLin_id {α : Type} (ea : α → List Bool) : IsLin (TM2Spec.id ea) :=
  ⟨6, fun x => ⟨by rw [tm2Spec_id_timeOf]; omega, by rw [tm2Spec_id_spaceOf]; omega, by dsimp only; omega⟩⟩

private lemma isLin_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    IsLin (TM2Spec.const ea eb c) :=
  ⟨(eb c).length + 6, fun x => by
    refine ⟨?_, ?_, ?_⟩
    · rw [tm2Spec_const_timeOf]; nlinarith
    · rw [tm2Spec_const_spaceOf]; nlinarith
    · dsimp only; nlinarith⟩

private lemma isLin_fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (TM2Spec.fst ea eb) :=
  ⟨10, fun p => by
    have h := pairBitEnc_length ea eb p
    refine ⟨?_, ?_, ?_⟩
    · rw [tm2Spec_fst_timeOf]; omega
    · rw [tm2Spec_fst_spaceOf]; omega
    · omega⟩

private lemma isLin_snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (TM2Spec.snd ea eb) :=
  ⟨10, fun p => by
    have h := pairBitEnc_length ea eb p
    refine ⟨?_, ?_, ?_⟩
    · rw [tm2Spec_snd_timeOf]; omega
    · rw [tm2Spec_snd_spaceOf]; omega
    · omega⟩

private lemma isLin_inl {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmInl ea eb) :=
  ⟨8, fun a => ⟨le_trans (tmInl_timeOf_le ea eb a) (by omega),
    le_trans (tmInl_spaceOf_le ea eb a) (by omega), by simp only [sumBitEnc, List.length_cons]; omega⟩⟩

private lemma isLin_inr {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLin (tmInr ea eb) :=
  ⟨8, fun b => ⟨le_trans (tmInr_timeOf_le ea eb b) (by omega),
    le_trans (tmInr_spaceOf_le ea eb b) (by omega), by simp only [sumBitEnc, List.length_cons]; omega⟩⟩

private lemma isLin_weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} {M : TM2Spec ea eb f} (hfg : ∀ x, f x = g x) (hM : IsLin M) :
    IsLin (M.weaken hfg M.timeOf M.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)) := by
  rcases hM with ⟨C, hC⟩
  exact ⟨C, fun x => by
    have hx := hC x
    refine ⟨hx.1, hx.2.1, ?_⟩
    rw [← hfg x]; exact hx.2.2⟩

private lemma isLin_comp {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec eb ec g}
    (h₁ : IsLin M₁) (h₂ : IsLin M₂) : IsLin (TM2Spec.comp M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * C₂ * (C₁ + 1) + 24, fun x => ?_⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩
  rcases hC₂ (f x) with ⟨ht2, hs2, ho2⟩
  have h1 : (eb (f x)).length + 1 ≤ (C₁ + 1) * ((ea x).length + 1) := by nlinarith
  have ht2' : M₂.timeOf (f x) ≤ C₂ * (C₁ + 1) * ((ea x).length + 1) :=
    le_trans ht2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ h1)
  have hs2' : M₂.spaceOf (f x) ≤ C₂ * (C₁ + 1) * ((ea x).length + 1) :=
    le_trans hs2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ h1)
  have ho2' : (ec (g (f x))).length ≤ C₂ * (C₁ + 1) * ((ea x).length + 1) :=
    le_trans ho2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left C₂ h1)
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_comp_timeOf]; nlinarith
  · have hsp := tm2Spec_comp_spaceOf_le M₁ M₂ x; nlinarith
  · dsimp only; nlinarith

private lemma isLin_pair {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M₁ : TM2Spec ea eb f} {M₂ : TM2Spec ea ec g}
    (h₁ : IsLin M₁) (h₂ : IsLin M₂) : IsLin (TM2Spec.pair M₁ M₂) := by
  rcases h₁ with ⟨C₁, hC₁⟩
  rcases h₂ with ⟨C₂, hC₂⟩
  refine ⟨6 * C₁ + 6 * C₂ + 28, fun x => ?_⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩
  rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_pair_timeOf]; nlinarith
  · have hsp := tm2Spec_pair_spaceOf_le M₁ M₂ x; nlinarith
  · dsimp only; rw [pairBitEnc_length]; nlinarith

private lemma isLin_cond {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    {M_test : TM2Spec ea boolBitEnc p} {M_t : TM2Spec ea eb f} {M_f : TM2Spec ea eb g}
    (hTest : IsLin M_test) (ht : IsLin M_t) (hf : IsLin M_f) :
    IsLin (TM2Spec.cond M_test M_t M_f) := by
  rcases hTest with ⟨C₀, hC₀⟩
  rcases ht with ⟨C₁, hC₁⟩
  rcases hf with ⟨C₂, hC₂⟩
  refine ⟨2 * C₀ + 6 * (C₁ + C₂) + 28, fun x => ?_⟩
  rcases hC₀ x with ⟨ht0, hs0, _⟩
  rcases hC₁ x with ⟨ht1, hs1, ho1⟩
  rcases hC₂ x with ⟨ht2, hs2, ho2⟩
  have hbrT : (if p x then M_t.timeOf x else M_f.timeOf x) ≤ (C₁ + C₂) * ((ea x).length + 1) := by
    split_ifs <;> nlinarith
  have hbrS : (if p x then M_t.spaceOf x else M_f.spaceOf x) ≤ (C₁ + C₂) * ((ea x).length + 1) := by
    split_ifs <;> nlinarith
  have hbrO : (eb (if p x then f x else g x)).length ≤ (C₁ + C₂) * ((ea x).length + 1) := by
    split_ifs <;> nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [tm2Spec_cond_timeOf]; nlinarith
  · have hsp := tm2Spec_cond_spaceOf_le M_test M_t M_f x; nlinarith
  · dsimp only; exact le_trans hbrO (by nlinarith)

private lemma isLin_tmNatAdd : IsLin tmNatAdd :=
  ⟨34, fun p => by
    have hp := pairBitEnc_length natEnc natEnc p
    have ho := natEnc_length_add_le p.1 p.2
    refine ⟨le_trans (tmNatAdd_timeOf_le p) (by omega),
      le_trans (tmNatAdd_spaceOf_le p) (by omega), by dsimp only; omega⟩⟩

private lemma isLin_tmNatSub : IsLin tmNatSub :=
  ⟨34, fun p => by
    have hp := pairBitEnc_length natEnc natEnc p
    have ho := natEnc_length_sub_le p.1 p.2
    refine ⟨le_trans (tmNatSub_timeOf_le p) (by omega),
      le_trans (tmNatSub_spaceOf_le p) (by omega), by dsimp only; omega⟩⟩

private lemma isLin_tmNatXor : IsLin tmNatXor :=
  ⟨34, fun p => by
    have hp := pairBitEnc_length natEnc natEnc p
    have ho := natEnc_length_xor_le p.1 p.2
    refine ⟨le_trans (tmNatXor_timeOf_le p) (by omega),
      le_trans (tmNatXor_spaceOf_le p) (by omega), by dsimp only; omega⟩⟩

private lemma isLin_tmNatEq : IsLin tmNatEq :=
  ⟨20, fun p => by
    have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatEq_timeOf_le p) (by omega),
      le_trans (tmNatEq_spaceOf_le p) (by omega), by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatLe : IsLin tmNatLe :=
  ⟨20, fun p => by
    have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatLe_timeOf_le p) (by omega),
      le_trans (tmNatLe_spaceOf_le p) (by omega), by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatLt : IsLin tmNatLt :=
  ⟨20, fun p => by
    have hp := pairBitEnc_length natEnc natEnc p
    exact ⟨le_trans (tmNatLt_timeOf_le p) (by omega),
      le_trans (tmNatLt_spaceOf_le p) (by omega), by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatShiftL1 : IsLin tmNatShiftL1 :=
  ⟨14, fun n => ⟨le_trans (tmNatShiftL1_timeOf_le n) (by omega),
    le_trans (tmNatShiftL1_spaceOf_le n) (by omega),
    by dsimp only; exact le_trans (natEnc_length_two_mul_le n) (by omega)⟩⟩

private lemma isLin_tmNatShiftR1 : IsLin tmNatShiftR1 :=
  ⟨12, fun n => ⟨le_trans (tmNatShiftR1_timeOf_le n) (by omega),
    le_trans (tmNatShiftR1_spaceOf_le n) (by omega),
    by dsimp only; exact le_trans (natEnc_length_div_le n 2) (by omega)⟩⟩

private lemma isLin_tmNatMod2 : IsLin tmNatMod2 :=
  ⟨8, fun n => ⟨le_trans (tmNatMod2_timeOf_le n) (by omega),
    le_trans (tmNatMod2_spaceOf_le n) (by omega), by simp only [boolBitEnc, List.length_singleton]; omega⟩⟩

private lemma isLin_tmNatBitLen : IsLin tmNatBitLen :=
  ⟨25, fun n => ⟨le_trans (tmNatBitLen_timeOf_le n) (by omega),
    le_trans (tmNatBitLen_spaceOf_le n) (by omega),
    by dsimp only; exact le_trans (natEnc_length_le_self (natEnc n).length) (by omega)⟩⟩

-- Compact projections and 1-ary helpers with one-line `IsLin` proofs.
private noncomputable def tmIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq
private noncomputable def tmLeOne : TM2Spec natEnc boolBitEnc (fun n => decide (n ≤ 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatLe
private noncomputable def tmEqOne : TM2Spec natEnc boolBitEnc (fun n => decide (n = 1)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatEq
private noncomputable def tmAdd1 : TM2Spec natEnc natEnc (fun n => n + 1) :=
  let m := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatAdd
  m.weaken (fun _ => rfl) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)
private noncomputable def tmSub1 : TM2Spec natEnc natEnc (fun n => n - 1) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub

private noncomputable def tmProj3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc
private noncomputable def tmProj3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private noncomputable def tmProj4_1 : TM2Spec nat4Enc natEnc (fun p => p.1.1) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_2 : TM2Spec nat4Enc natEnc (fun p => p.1.2) :=
  TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)
private noncomputable def tmProj4_3 : TM2Spec nat4Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc)
private noncomputable def tmProj4_4 : TM2Spec nat4Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma isLin_tmIsZero : IsLin tmIsZero :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
private lemma isLin_tmLeOne : IsLin tmLeOne :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatLe
private lemma isLin_tmEqOne : IsLin tmEqOne :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatEq
private lemma isLin_tmAdd1 : IsLin tmAdd1 :=
  isLin_weaken (fun _ => rfl) (isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatAdd)
private lemma isLin_tmSub1 : IsLin tmSub1 :=
  isLin_comp (isLin_pair (isLin_id _) (isLin_const _ _ _)) isLin_tmNatSub
private lemma isLin_tmProj3_1 : IsLin tmProj3_1 := isLin_fst _ _
private lemma isLin_tmProj3_2 : IsLin tmProj3_2 := isLin_comp (isLin_snd _ _) (isLin_fst _ _)
private lemma isLin_tmProj3_3 : IsLin tmProj3_3 := isLin_comp (isLin_snd _ _) (isLin_snd _ _)
private lemma isLin_tmProj4_1 : IsLin tmProj4_1 := isLin_comp (isLin_fst _ _) (isLin_fst _ _)
private lemma isLin_tmProj4_2 : IsLin tmProj4_2 := isLin_comp (isLin_fst _ _) (isLin_snd _ _)
private lemma isLin_tmProj4_3 : IsLin tmProj4_3 := isLin_comp (isLin_snd _ _) (isLin_fst _ _)
private lemma isLin_tmProj4_4 : IsLin tmProj4_4 := isLin_comp (isLin_snd _ _) (isLin_snd _ _)

/-- Generic loop wrapper for a linear-time/linear-space step machine: given an invariant `I`,
decreasing measure `Φ`, iteration bound `K`, and uniform input-encoding width `W`, builds a
`TM2Spec` with `O(K * W)` time and `O(W)` space. -/
private noncomputable def tmLoopLin
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step) (hLin : IsLin M)
    (I : α → α → Prop) (Φ : α → ℕ) (K W : α → ℕ)
    (hinit : ∀ x₀, I x₀ x₀)
    (hK : ∀ x₀, Φ x₀ + 1 ≤ K x₀)
    (hstep : ∀ x₀ y, I x₀ y →
      (ea y).length ≤ W x₀ ∧
      match step y with
      | .inr b => b = final y
      | .inl y' => I x₀ y' ∧ final y' = final y ∧ Φ y' < Φ y) :
    TM2Spec ea eb final :=
  let C := Classical.choose hLin
  tmLoopBounded final M
    (fun x₀ => K x₀ * ((6 * C + 16) * (W x₀ + 1)))
    (fun x₀ => (C + 1) * (W x₀ + 1))
    (fun x₀ => by
      have hC : ∀ x, M.timeOf x ≤ C * ((ea x).length + 1) ∧
          M.spaceOf x ≤ C * ((ea x).length + 1) ∧
          (sumBitEnc ea eb (step x)).length ≤ C * ((ea x).length + 1) :=
        Classical.choose_spec hLin
      refine loopTrace_of_measure_le (I x₀) Φ final (K x₀)
        ((6 * C + 16) * (W x₀ + 1)) ((C + 1) * (W x₀ + 1))
        (fun y hy => by
          rcases hstep x₀ y hy with ⟨hW, hcase⟩
          rcases hC y with ⟨ht, hs, ho⟩
          have hCW : C * ((ea y).length + 1) ≤ C * (W x₀ + 1) := Nat.mul_le_mul_left C (by omega)
          have hTexp : (6 * C + 16) * (W x₀ + 1) = 6 * (C * (W x₀ + 1)) + 16 * W x₀ + 16 := by ring
          have ht' : M.timeOf y ≤ C * (W x₀ + 1) := le_trans ht hCW
          cases hs_eq : step y with
          | inl x' =>
            rw [hs_eq] at ho hcase
            simp only [sumBitEnc, List.length_cons] at ho
            have ho' : (ea x').length ≤ C * (W x₀ + 1) := le_trans (by omega) hCW
            refine ⟨?_, max_le (le_trans hs (le_trans hCW (by nlinarith))) (max_le (by nlinarith) (le_trans ho' (by nlinarith))), hcase⟩
            dsimp only [C] at ht' ho' hTexp ⊢; linarith only [hTexp, ht', ho', hW]
          | inr b =>
            rw [hs_eq] at ho hcase
            simp only [sumBitEnc, List.length_cons] at ho
            have ho' : (eb b).length ≤ C * (W x₀ + 1) := le_trans (by omega) hCW
            refine ⟨?_, max_le (le_trans hs (le_trans hCW (by nlinarith))) (max_le (by nlinarith) (le_trans ho' (by nlinarith))), hcase⟩
            dsimp only [C] at ht' ho' hTexp ⊢; linarith only [hTexp, ht', ho', hW])
        x₀ (hinit x₀) (hK x₀))

private lemma tmLoopLin_bounds
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step) (hLin : IsLin M)
    (I : α → α → Prop) (Φ : α → ℕ) (K W : α → ℕ)
    (hinit hK hstep) :
    ∃ C : ℕ, ∀ x,
      (tmLoopLin final M hLin I Φ K W hinit hK hstep).timeOf x ≤
        C * (K x * (W x + 1) + (ea x).length + (eb (final x)).length + 1) ∧
      (tmLoopLin final M hLin I Φ K W hinit hK hstep).spaceOf x ≤
        C * (W x + (ea x).length + (eb (final x)).length + 1) := by
  refine ⟨6 * Classical.choose hLin + 16, fun x => ?_⟩
  dsimp only [tmLoopLin]
  rw [tmLoopBounded_timeOf, tmLoopBounded_spaceOf]
  set c := Classical.choose hLin
  constructor
  · have hmul : K x * ((6 * c + 16) * (W x + 1)) = (6 * c + 16) * (K x * (W x + 1)) := by ring
    nlinarith
  · have hmax : max ((c + 1) * (W x + 1)) (max (ea x).length (eb (final x)).length) ≤
        (c + 1) * (W x + 1) + (ea x).length + (eb (final x)).length := by omega
    nlinarith

/-- Generic loop wrapper for an arbitrary step machine with uniform per-step bounds `stepT`,
`stepS`, and encoding-length width `W`. -/
private noncomputable def tmLoopGeneral
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → α ⊕ β} (final : α → β)
    (M : TM2Spec ea (sumBitEnc ea eb) step)
    (I : α → α → Prop) (Φ : α → ℕ) (K stepT stepS W : α → ℕ)
    (hinit : ∀ x₀, I x₀ x₀)
    (hK : ∀ x₀, Φ x₀ + 1 ≤ K x₀)
    (hstep : ∀ x₀ y, I x₀ y →
      M.timeOf y ≤ stepT x₀ ∧ M.spaceOf y ≤ stepS x₀ ∧
      (ea y).length ≤ W x₀ ∧ (sumBitEnc ea eb (step y)).length ≤ W x₀ ∧
      match step y with
      | .inr b => b = final y
      | .inl y' => I x₀ y' ∧ final y' = final y ∧ Φ y' < Φ y) :
    TM2Spec ea eb final :=
  tmLoopBounded final M
    (fun x₀ => K x₀ * (2 * stepT x₀ + 8 * W x₀ + 12))
    (fun x₀ => stepS x₀ + W x₀)
    (fun x₀ =>
      loopTrace_of_measure_le (I x₀) Φ final (K x₀)
        (2 * stepT x₀ + 8 * W x₀ + 12) (stepS x₀ + W x₀)
        (fun y hy => by
          rcases hstep x₀ y hy with ⟨hT, hS, hWy, hWo, hcase⟩
          cases hs_eq : step y with
          | inl x' =>
            rw [hs_eq] at hWo hcase
            simp only [sumBitEnc, List.length_cons] at hWo
            exact ⟨by linarith only [hT, hWy, hWo],
              max_le (by omega) (max_le (by omega) (by dsimp only; omega)), hcase⟩
          | inr b =>
            rw [hs_eq] at hWo hcase
            simp only [sumBitEnc, List.length_cons] at hWo
            exact ⟨by linarith only [hT, hWy, hWo],
              max_le (by omega) (max_le (by omega) (by dsimp only; omega)), hcase⟩)
        x₀ (hinit x₀) (hK x₀))

/-! ## Section 3: Table-Free $\mathbb{F}_2[x]$ and $\mathbb{F}_{2^R}$ Arithmetic on `FinTM2` -/

/-! ### 3.1 Addition / Subtraction (`tmF2Add`) -/

/-- Addition (and subtraction) in `(ZMod 2)[X]` and `𝔽_{2^R}` is bitwise XOR (`tmNatXor`). -/
noncomputable def tmF2Add : TM2Spec nat2Enc natEnc (fun p => p.1 ^^^ p.2) := tmNatXor

lemma tmF2Add_timeOf_le (p : ℕ × ℕ) :
    tmF2Add.timeOf p ≤ 10 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 24 :=
  tmNatXor_timeOf_le p

lemma tmF2Add_spaceOf_le (p : ℕ × ℕ) :
    tmF2Add.spaceOf p ≤ 4 * ((natEnc p.1).length + (natEnc p.2).length + 1) + 4 :=
  tmNatXor_spaceOf_le p

/-! ### 3.2 Polynomial Remainder in $\mathbb{F}_2[x]$ (`f2Rem`, `tmF2Rem`) -/

/-- Phase 1 of `f2Rem`: shift `d` left until `(natEnc a).length ≤ (natEnc d).length`. -/
def f2AlignFn (a d P : ℕ) : ℕ × (ℕ × ℕ) :=
  if h : d ≠ 0 ∧ (natEnc d).length < (natEnc a).length then
    f2AlignFn a (2 * d) P
  else (a, (d, P))
termination_by (natEnc a).length - (natEnc d).length
decreasing_by
  have hd2 : (natEnc (2 * d)).length = (natEnc d).length + 1 := by
    rw [natEnc_two_mul h.1, List.length_cons]
  omega

/-- Phase 2 of `f2Rem`: shift `d` right down to `P`, conditionally XORing `a` whenever `|a| = |d|`. -/
def f2RedFn (a d P : ℕ) : ℕ :=
  let a' := if (natEnc a).length = (natEnc d).length then a ^^^ d else a
  if h : d ≤ P then a'
  else f2RedFn a' (d / 2) P
termination_by d
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Polynomial remainder `a % P` in `(ZMod 2)[X]` (with `f2Rem a 0 = a`). -/
def f2Rem (a P : ℕ) : ℕ :=
  if P = 0 then a
  else
    let st := f2AlignFn a P P
    f2RedFn st.1 st.2.1 st.2.2

private lemma f2AlignFn_spec {a d P k : ℕ} (hP : P ≠ 0) (hd : d = P * 2 ^ k) :
    let st := f2AlignFn a d P
    st.1 = a ∧ st.2.2 = P ∧ (∃ m, st.2.1 = P * 2 ^ m) ∧
      (natEnc a).length ≤ (natEnc st.2.1).length ∧
      (natEnc st.2.1).length ≤ max (natEnc a).length (natEnc d).length := by
  generalize hdiff : (natEnc a).length - (natEnc d).length = diff
  induction diff using Nat.strong_induction_on generalizing d k with
  | h diff ih =>
    have hd0 : d ≠ 0 := by rw [hd]; exact mul_ne_zero hP (pow_ne_zero k (by decide))
    dsimp only
    rw [f2AlignFn]
    by_cases hlt : (natEnc d).length < (natEnc a).length
    · simp only [hd0, hlt, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
      have hd2_len : (natEnc (2 * d)).length = (natEnc d).length + 1 := by
        rw [natEnc_two_mul hd0, List.length_cons]
      have hres := ih ((natEnc a).length - (natEnc (2 * d)).length) (by omega)
        (d := 2 * d) (k := k + 1) (by rw [hd]; ring) rfl
      exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, by omega⟩
    · simp only [hlt, and_false, ↓reduceDIte]
      exact ⟨trivial, trivial, ⟨k, hd⟩, by omega, le_max_right _ _⟩

private lemma f2RedFn_spec {P : ℕ} (hP : P ≠ 0) :
    ∀ (k a : ℕ), (natEnc a).length ≤ (natEnc (P * 2 ^ k)).length →
      let r := f2RedFn a (P * 2 ^ k) P
      (natEnc r).length < (natEnc P).length ∧
      (natEnc r).length ≤ (natEnc a).length ∧
      natToPolyF2 r % natToPolyF2 P = natToPolyF2 a % natToPolyF2 P := by
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [pow_zero, mul_one] at ha ⊢
    dsimp only
    rw [f2RedFn]; simp only [le_refl, ↓reduceDIte]
    by_cases heq : (natEnc a).length = (natEnc P).length
    · simp only [heq, ↓reduceIte]
      have hlt := natEnc_length_xor_lt_of_eq hP heq
      refine ⟨hlt, by omega, ?_⟩
      rw [natToPolyF2_xor]
      simpa using polyF2_add_mul_mod (natToPolyF2 a) (natToPolyF2 P) 1
    · simp only [heq, ↓reduceIte]
      exact ⟨by omega, le_rfl, trivial⟩
  | succ k ih =>
    intro a ha
    set d := P * 2 ^ (k + 1)
    set d' := P * 2 ^ k
    have hd'_ne : d' ≠ 0 := mul_ne_zero hP (pow_ne_zero k (by decide))
    have hd_eq : d = 2 * d' := by dsimp only [d, d']; ring
    have hd_ne : d ≠ 0 := by rw [hd_eq]; omega
    have hnotle : ¬ d ≤ P := by
      have hPd : P ≤ d' := Nat.le_mul_of_pos_right P (Nat.one_le_pow k 2 (by decide))
      omega
    have hd_len : (natEnc d).length = (natEnc d').length + 1 := by
      rw [hd_eq, natEnc_two_mul hd'_ne, List.length_cons]
    have hd_div : d / 2 = d' := by rw [hd_eq]; omega
    dsimp only
    rw [f2RedFn]; simp only [hnotle, ↓reduceDIte]
    set a' := if (natEnc a).length = (natEnc d).length then a ^^^ d else a
    have ha'_lt : (natEnc a').length < (natEnc d).length := by
      dsimp only [a']
      by_cases heq : (natEnc a).length = (natEnc d).length
      · simp only [heq, ↓reduceIte]; exact natEnc_length_xor_lt_of_eq hd_ne heq
      · simp only [heq, ↓reduceIte]; omega
    have ha'_le : (natEnc a').length ≤ (natEnc a).length := by
      dsimp only [a']
      by_cases heq : (natEnc a).length = (natEnc d).length
      · simp only [heq, ↓reduceIte]; have := natEnc_length_xor_lt_of_eq hd_ne heq; omega
      · simp only [heq, ↓reduceIte]; exact le_rfl
    have ha'_mod : natToPolyF2 a' % natToPolyF2 P = natToPolyF2 a % natToPolyF2 P := by
      dsimp only [a']
      by_cases heq : (natEnc a).length = (natEnc d).length
      · simp only [heq, ↓reduceIte, natToPolyF2_xor, d, natToPolyF2_mul_two_pow]
        exact polyF2_add_mul_mod (natToPolyF2 a) (natToPolyF2 P) (Polynomial.X ^ (k + 1))
      · simp only [heq, ↓reduceIte]
    have hrec := ih a' (by omega)
    rw [hd_div]
    exact ⟨hrec.1, le_trans hrec.2.1 ha'_le, hrec.2.2.trans ha'_mod⟩

/-- Exact algebraic specification of `f2Rem`: `natToPolyF2 (f2Rem a P) = natToPolyF2 a % natToPolyF2 P`. -/
theorem natToPolyF2_f2Rem (a P : ℕ) :
    natToPolyF2 (f2Rem a P) = natToPolyF2 a % natToPolyF2 P := by
  unfold f2Rem
  by_cases hP : P = 0
  · subst hP; simp
  · simp only [hP, ↓reduceIte]
    rcases f2AlignFn_spec (a := a) (d := P) (P := P) (k := 0) hP (by ring) with ⟨h1, h2, ⟨m, hm⟩, hle, _⟩
    rw [h1, h2, hm]
    have hred := f2RedFn_spec hP m a (hm ▸ hle)
    rw [← polyF2_mod_eq_self_of_degree_lt ((natEnc_length_lt_iff_degree_lt hP).mp hred.1), hred.2.2]

lemma f2Rem_length_lt {a P : ℕ} (hP : P ≠ 0) :
    (natEnc (f2Rem a P)).length < (natEnc P).length := by
  unfold f2Rem; simp only [hP, ↓reduceIte]
  rcases f2AlignFn_spec (a := a) (d := P) (P := P) (k := 0) hP (by ring) with ⟨h1, h2, ⟨m, hm⟩, hle, _⟩
  rw [h1, h2, hm]
  exact (f2RedFn_spec hP m a (hm ▸ hle)).1

lemma f2Rem_length_le (a P : ℕ) : (natEnc (f2Rem a P)).length ≤ (natEnc a).length := by
  unfold f2Rem
  by_cases hP : P = 0
  · simp [hP]
  · simp only [hP, ↓reduceIte]
    rcases f2AlignFn_spec (a := a) (d := P) (P := P) (k := 0) hP (by ring) with ⟨h1, h2, ⟨m, hm⟩, hle, _⟩
    rw [h1, h2, hm]
    exact (f2RedFn_spec hP m a (hm ▸ hle)).2.1

private def f2AlignStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ (ℕ × (ℕ × ℕ)) :=
  if decide (x.2.1 = 0) then .inr x
  else if decide ((natEnc x.2.1).length < (natEnc x.1).length) then .inl (x.1, (2 * x.2.1, x.2.2))
  else .inr x

private noncomputable def tmF2AlignStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc nat3Enc) f2AlignStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp tmProj3_2 tmIsZero)
    (TM2Spec.comp (TM2Spec.id nat3Enc) (tmInr nat3Enc nat3Enc))
    (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatBitLen) (TM2Spec.comp tmProj3_1 tmNatBitLen)) tmNatLt)
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatShiftL1) tmProj3_3)) (tmInl nat3Enc nat3Enc))
      (TM2Spec.comp (TM2Spec.id nat3Enc) (tmInr nat3Enc nat3Enc)))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmF2AlignStep : IsLin tmF2AlignStep :=
  isLin_weaken (fun _ => rfl) (isLin_cond (isLin_comp isLin_tmProj3_2 isLin_tmIsZero)
    (isLin_comp (isLin_id _) (isLin_inr _ _))
    (isLin_cond
      (isLin_comp (isLin_pair (isLin_comp isLin_tmProj3_2 isLin_tmNatBitLen) (isLin_comp isLin_tmProj3_1 isLin_tmNatBitLen)) isLin_tmNatLt)
      (isLin_comp (isLin_pair isLin_tmProj3_1 (isLin_pair (isLin_comp isLin_tmProj3_2 isLin_tmNatShiftL1) isLin_tmProj3_3)) (isLin_inl _ _))
      (isLin_comp (isLin_id _) (isLin_inr _ _))))

private noncomputable def tmF2AlignLoop :
    TM2Spec nat3Enc nat3Enc (fun x => f2AlignFn x.1 x.2.1 x.2.2) :=
  tmLoopLin (fun x => f2AlignFn x.1 x.2.1 x.2.2) tmF2AlignStep isLin_tmF2AlignStep
    (fun x₀ y => y.1 = x₀.1 ∧ y.2.2 = x₀.2.2 ∧
      (natEnc y.2.1).length ≤ max (natEnc x₀.1).length (natEnc x₀.2.1).length)
    (fun y => (natEnc y.1).length - (natEnc y.2.1).length)
    (fun x₀ => (natEnc x₀.1).length + 1)
    (fun x₀ => 4 * (natEnc x₀.1).length + 2 * (natEnc x₀.2.1).length + (natEnc x₀.2.2).length + 4)
    (fun _ => ⟨rfl, rfl, le_max_right _ _⟩)
    (fun _ => by omega)
    (fun x₀ y hy => by
      rcases hy with ⟨hy1, hy3, hy2⟩
      refine ⟨by rw [nat3Enc_len, hy1, hy3]; omega, ?_⟩
      dsimp only [f2AlignStepFn]
      by_cases hd0 : y.2.1 = 0
      · simp only [hd0, decide_true, ↓reduceIte]
        conv_rhs => rw [f2AlignFn]; simp only [hd0, ne_eq, not_true_eq_false, false_and, ↓reduceDIte]
        rw [← hd0]
      · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : (natEnc y.2.1).length < (natEnc y.1).length
        · simp only [hlt, decide_true, ↓reduceIte]
          have hd2 : (natEnc (2 * y.2.1)).length = (natEnc y.2.1).length + 1 := by
            rw [natEnc_two_mul hd0, List.length_cons]
          refine ⟨⟨hy1, hy3, by rw [hy1] at hlt; omega⟩, ?_, by omega⟩
          conv_rhs => rw [f2AlignFn]; simp only [hd0, hlt, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          conv_rhs => rw [f2AlignFn]; simp only [hlt, and_false, ↓reduceDIte])

private lemma tmF2AlignLoop_bounds :
    ∃ C : ℕ, ∀ x : ℕ × (ℕ × ℕ),
      tmF2AlignLoop.timeOf x ≤
        C * (((natEnc x.1).length + 1) * (4 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 5) +
          (nat3Enc x).length + (nat3Enc (f2AlignFn x.1 x.2.1 x.2.2)).length + 1) ∧
      tmF2AlignLoop.spaceOf x ≤
        C * ((4 * (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 4) +
          (nat3Enc x).length + (nat3Enc (f2AlignFn x.1 x.2.1 x.2.2)).length + 1) :=
  tmLoopLin_bounds _ _ _ _ _ _ _ _ _ _

private def f2RedStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  let a' := if decide ((natEnc x.1).length = (natEnc x.2.1).length) then x.1 ^^^ x.2.1 else x.1
  if decide (x.2.1 ≤ x.2.2) then .inr a'
  else .inl (a', (x.2.1 / 2, x.2.2))

private noncomputable def tmF2RedNewA :
    TM2Spec nat3Enc natEnc
      (fun x => if decide ((natEnc x.1).length = (natEnc x.2.1).length) then x.1 ^^^ x.2.1 else x.1) :=
  TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj3_1 tmNatBitLen) (TM2Spec.comp tmProj3_2 tmNatBitLen)) tmNatEq)
    (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmNatXor)
    tmProj3_1

private noncomputable def tmF2RedStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) f2RedStepFn :=
  let mRaw := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) tmNatLe)
    (TM2Spec.comp tmF2RedNewA (tmInr nat3Enc natEnc))
    (TM2Spec.comp (TM2Spec.pair tmF2RedNewA (TM2Spec.pair (TM2Spec.comp tmProj3_2 tmNatShiftR1) tmProj3_3)) (tmInl nat3Enc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmF2RedStep : IsLin tmF2RedStep := by
  have hNewA : IsLin tmF2RedNewA :=
    isLin_cond
      (isLin_comp (isLin_pair (isLin_comp isLin_tmProj3_1 isLin_tmNatBitLen) (isLin_comp isLin_tmProj3_2 isLin_tmNatBitLen)) isLin_tmNatEq)
      (isLin_comp (isLin_pair isLin_tmProj3_1 isLin_tmProj3_2) isLin_tmNatXor)
      isLin_tmProj3_1
  exact isLin_weaken (fun _ => rfl) (isLin_cond
    (isLin_comp (isLin_pair isLin_tmProj3_2 isLin_tmProj3_3) isLin_tmNatLe)
    (isLin_comp hNewA (isLin_inr _ _))
    (isLin_comp (isLin_pair hNewA (isLin_pair (isLin_comp isLin_tmProj3_2 isLin_tmNatShiftR1) isLin_tmProj3_3)) (isLin_inl _ _)))

private noncomputable def tmF2RedLoop :
    TM2Spec nat3Enc natEnc (fun x => f2RedFn x.1 x.2.1 x.2.2) :=
  tmLoopLin (fun x => f2RedFn x.1 x.2.1 x.2.2) tmF2RedStep isLin_tmF2RedStep
    (fun x₀ y => y.2.2 = x₀.2.2 ∧
      (natEnc y.1).length ≤ max (natEnc x₀.1).length (natEnc x₀.2.1).length ∧
      (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length)
    (fun y => (natEnc y.2.1).length)
    (fun x₀ => (natEnc x₀.2.1).length + 1)
    (fun x₀ => 2 * (natEnc x₀.1).length + 4 * (natEnc x₀.2.1).length + (natEnc x₀.2.2).length + 4)
    (fun _ => ⟨rfl, le_max_left _ _, le_rfl⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hy3, hy1, hy2⟩
      refine ⟨by rw [nat3Enc_len, hy3]; omega, ?_⟩
      dsimp only [f2RedStepFn]
      by_cases hle : y.2.1 ≤ y.2.2
      · simp only [hle, decide_true, ↓reduceIte]
        conv_rhs => rw [f2RedFn]; simp only [hle, ↓reduceDIte]
        by_cases heq : (natEnc y.1).length = (natEnc y.2.1).length <;> simp [heq]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hd0 : y.2.1 ≠ 0 := by omega
        have hdiv_lt : (natEnc (y.2.1 / 2)).length < (natEnc y.2.1).length := by
          have h := congrArg List.length (natEnc_cons_div_mod hd0)
          simp only [List.length_cons] at h; omega
        have hxorL := natEnc_length_xor_le y.1 y.2.1
        refine ⟨⟨hy3, by split_ifs <;> omega, by omega⟩, ?_, hdiv_lt⟩
        conv_rhs => rw [f2RedFn]; simp only [hle, ↓reduceDIte]
        by_cases heq : (natEnc y.1).length = (natEnc y.2.1).length <;> simp [heq])

private lemma tmF2RedLoop_bounds :
    ∃ C : ℕ, ∀ x : ℕ × (ℕ × ℕ),
      tmF2RedLoop.timeOf x ≤
        C * (((natEnc x.2.1).length + 1) * (2 * (natEnc x.1).length + 4 * (natEnc x.2.1).length + (natEnc x.2.2).length + 5) +
          (nat3Enc x).length + (natEnc (f2RedFn x.1 x.2.1 x.2.2)).length + 1) ∧
      tmF2RedLoop.spaceOf x ≤
        C * ((2 * (natEnc x.1).length + 4 * (natEnc x.2.1).length + (natEnc x.2.2).length + 4) +
          (nat3Enc x).length + (natEnc (f2RedFn x.1 x.2.1 x.2.2)).length + 1) :=
  tmLoopLin_bounds _ _ _ _ _ _ _ _ _ _

/-- Table-free polynomial remainder `(a, P) ↦ f2Rem a P` in `(ZMod 2)[X]`. -/
noncomputable def tmF2Rem : TM2Spec nat2Enc natEnc (fun p => f2Rem p.1 p.2) :=
  let mPos := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc)))
    (TM2Spec.comp tmF2AlignLoop tmF2RedLoop)
  let mFull := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero)
    (TM2Spec.fst natEnc natEnc)
    mPos
  mFull.weaken
    (fun p => by dsimp only [f2Rem, mFull, mPos]; by_cases hP : p.2 = 0 <;> simp [hP])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmF2Rem_ts :
    ∃ C : ℕ, ∀ p : ℕ × ℕ,
      tmF2Rem.timeOf p ≤ C * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + C ∧
      tmF2Rem.spaceOf p ≤ C * ((natEnc p.1).length + (natEnc p.2).length + 1) + C := by
  rcases isLin_tmIsZero with ⟨C₀, hC₀⟩
  rcases tmF2AlignLoop_bounds with ⟨C₁, hC₁⟩
  rcases tmF2RedLoop_bounds with ⟨C₂, hC₂⟩
  refine ⟨200 * (C₀ + C₁ + C₂) + 800, fun p => ?_⟩
  set L := (natEnc p.1).length + (natEnc p.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hC0sq : C₀ * L ≤ C₀ * L ^ 2 := Nat.mul_le_mul_left C₀ hLsq
  have hTestT : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero).timeOf p ≤ (2 * C₀ + 40) * L + 60 := by
    have hc := comp_time_le (TM2Spec.snd natEnc natEnc) tmIsZero p le_rfl (hC₀ p.2).1
    rw [tm2Spec_snd_timeOf, nat2Enc_len] at hc
    simp only [boolBitEnc, List.length_singleton] at hc; dsimp only [L]; nlinarith
  have hTestS : (TM2Spec.comp (TM2Spec.snd natEnc natEnc) tmIsZero).spaceOf p ≤ (C₀ + 20) * L + 20 := by
    have hc := comp_space_le (TM2Spec.snd natEnc natEnc) tmIsZero p le_rfl (hC₀ p.2).2.1
    rw [tm2Spec_snd_spaceOf, nat2Enc_len] at hc
    simp only [boolBitEnc, List.length_singleton] at hc; dsimp only [L]; nlinarith
  have hOutL : (natEnc (if decide (p.2 = 0) = true then p.1
      else f2RedFn (f2AlignFn p.1 p.2 p.2).1 (f2AlignFn p.1 p.2 p.2).2.1 (f2AlignFn p.1 p.2 p.2).2.2)).length ≤ L := by
    have hrem := f2Rem_length_le p.1 p.2; unfold f2Rem at hrem
    by_cases hP : p.2 = 0
    · simp only [hP, decide_true, ↓reduceIte]; dsimp only [L]; omega
    · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hP, ↓reduceIte] at hrem; dsimp only [L]; omega
  have hPos : p.2 ≠ 0 →
      let mPos := TM2Spec.comp
        (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc)))
        (TM2Spec.comp tmF2AlignLoop tmF2RedLoop)
      mPos.timeOf p ≤ (64 * C₁ + 64 * C₂ + 300) * L ^ 2 + 300 ∧
      mPos.spaceOf p ≤ (16 * C₁ + 16 * C₂ + 120) * L + 120 := by
    intro hP
    rcases f2AlignFn_spec (a := p.1) (d := p.2) (P := p.2) (k := 0) hP (by ring) with ⟨ha1, ha2, ⟨m, hm⟩, hle, hmax⟩
    have hred := f2RedFn_spec hP m p.1 (hm ▸ hle)
    have hresL : (natEnc (f2RedFn p.1 (f2AlignFn p.1 p.2 p.2).2.1 p.2)).length ≤ (natEnc p.1).length := by
      rw [hm]; exact hred.2.1
    rcases hC₁ (p.1, (p.2, p.2)) with ⟨hAlT0, hAlS0⟩
    rcases hC₂ (f2AlignFn p.1 p.2 p.2) with ⟨hRedT0, hRedS0⟩
    simp only [nat3Enc_len, ha1, ha2] at hAlT0 hAlS0 hRedT0 hRedS0
    have hAlT : tmF2AlignLoop.timeOf (p.1, (p.2, p.2)) ≤ 16 * (C₁ * L ^ 2) := by
      have hm1 : (natEnc p.1).length + 1 ≤ L := by dsimp only [L]; omega
      have hm2 : 4 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 5 ≤ 5 * L := by dsimp only [L]; omega
      have hprod : ((natEnc p.1).length + 1) * (4 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 5) ≤ 5 * L ^ 2 := by
        calc _ ≤ L * (5 * L) := Nat.mul_le_mul hm1 hm2
          _ = 5 * L ^ 2 := by ring
      have hlin : (2 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 4) +
          (2 * (natEnc p.1).length + 2 * (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + (natEnc p.2).length + 4) + 1 ≤ 11 * L := by
        dsimp only [L]; omega
      exact le_trans hAlT0 (mul_le_mul_swap (by linarith only [hprod, hlin, hLsq]))
    have hAlS : tmF2AlignLoop.spaceOf (p.1, (p.2, p.2)) ≤ 16 * (C₁ * L) :=
      le_trans hAlS0 (mul_le_mul_swap (by dsimp only [L]; omega))
    have hRedT : tmF2RedLoop.timeOf (f2AlignFn p.1 p.2 p.2) ≤ 16 * (C₂ * L ^ 2) := by
      have hm1 : (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + 1 ≤ L := by dsimp only [L]; omega
      have hm2 : 2 * (natEnc p.1).length + 4 * (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + (natEnc p.2).length + 5 ≤ 7 * L := by
        dsimp only [L]; omega
      have hprod : ((natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + 1) *
          (2 * (natEnc p.1).length + 4 * (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + (natEnc p.2).length + 5) ≤ 7 * L ^ 2 := by
        calc _ ≤ L * (7 * L) := Nat.mul_le_mul hm1 hm2
          _ = 7 * L ^ 2 := by ring
      have hlin : (2 * (natEnc p.1).length + 2 * (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + (natEnc p.2).length + 4) +
          (natEnc (f2RedFn p.1 (f2AlignFn p.1 p.2 p.2).2.1 p.2)).length + 1 ≤ 9 * L := by
        dsimp only [L]; omega
      exact le_trans hRedT0 (mul_le_mul_swap (by linarith only [hprod, hlin, hLsq]))
    have hRedS : tmF2RedLoop.spaceOf (f2AlignFn p.1 p.2 p.2) ≤ 16 * (C₂ * L) :=
      le_trans hRedS0 (mul_le_mul_swap (by dsimp only [L]; omega))
    constructor
    · have hp2 := pair_time_le (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
      have hp1 := pair_time_le (TM2Spec.fst natEnc natEnc) _ p le_rfl hp2
      have hc2 := comp_time_le tmF2AlignLoop tmF2RedLoop (p.1, (p.2, p.2)) hAlT hRedT
      have hc1 := comp_time_le _ (TM2Spec.comp tmF2AlignLoop tmF2RedLoop) p hp1 hc2
      simp only [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf, nat2Enc_len, nat3Enc_len, ha1, ha2] at hc1
      have hrest : 2 * (2 * (4 * (natEnc p.1).length + 2 * (natEnc p.2).length + 10) +
          2 * (2 * (2 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10) +
            2 * (2 * (natEnc p.1).length + 4 * (natEnc p.2).length + 10) +
            6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
            4 * (natEnc p.2).length + 4 * (natEnc p.2).length + 22) +
          6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
          4 * (natEnc p.1).length + 4 * (2 * (natEnc p.2).length + 2 + (natEnc p.2).length) + 22) +
          2 * (4 * (2 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 4) +
            4 * (2 * (natEnc p.1).length + 2 * (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + (natEnc p.2).length + 4) +
            4 * (natEnc (f2RedFn p.1 (f2AlignFn p.1 p.2 p.2).2.1 p.2)).length + 18) +
          4 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
          4 * (2 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 4) +
          4 * (natEnc (f2RedFn p.1 (f2AlignFn p.1 p.2 p.2).2.1 p.2)).length + 18 ≤ 300 * L + 300 := by
        dsimp only [L]; omega
      have hlin' : 300 * L + 300 ≤ 300 * L ^ 2 + 300 := by linarith only [hLsq]
      have hexpT : (64 * C₁ + 64 * C₂ + 300) * L ^ 2 = 64 * (C₁ * L ^ 2) + 64 * (C₂ * L ^ 2) + 300 * L ^ 2 := by ring
      linarith only [hc1, hrest, hlin', hexpT]
    · have hp2 := pair_space_le (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
      have hp1 := pair_space_le (TM2Spec.fst natEnc natEnc) _ p le_rfl hp2
      have hc2 := comp_space_le tmF2AlignLoop tmF2RedLoop (p.1, (p.2, p.2)) hAlS hRedS
      have hc1 := comp_space_le _ (TM2Spec.comp tmF2AlignLoop tmF2RedLoop) p hp1 hc2
      simp only [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf, nat2Enc_len, nat3Enc_len, ha1, ha2] at hc1
      have hexp : (16 * C₁ + 16 * C₂ + 120) * L = 16 * (C₁ * L) + 16 * (C₂ * L) + 120 * L := by ring
      have htail : (4 * (natEnc p.1).length + (natEnc p.2).length + 3) +
          ((2 * (natEnc p.1).length + 3 * (natEnc p.2).length + 3) + (2 * (natEnc p.1).length + 3 * (natEnc p.2).length + 3) +
            3 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 3 * (natEnc p.2).length + 2 * (natEnc p.2).length + 3) +
          3 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) + 3 * (natEnc p.1).length +
          2 * (2 * (natEnc p.2).length + 2 + (natEnc p.2).length) + 3 +
          (2 * (2 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 4) +
            (2 * (natEnc p.1).length + 2 * (natEnc (f2AlignFn p.1 p.2 p.2).2.1).length + (natEnc p.2).length + 4) +
            2 * (natEnc (f2RedFn p.1 (f2AlignFn p.1 p.2 p.2).2.1 p.2)).length + 1) +
          2 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) +
          (2 * (natEnc p.1).length + 2 * (natEnc p.2).length + (natEnc p.2).length + 4) +
          2 * (natEnc (f2RedFn p.1 (f2AlignFn p.1 p.2 p.2).2.1 p.2)).length + 1 ≤ 120 * L + 120 := by
        dsimp only [L]; omega
      linarith only [hc1, hexp, htail]
  dsimp only [tmF2Rem, TM2Spec.weaken]
  constructor
  · have hBr : (if decide (p.2 = 0) = true then (TM2Spec.fst natEnc natEnc).timeOf p
        else (TM2Spec.comp
          (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc)))
          (TM2Spec.comp tmF2AlignLoop tmF2RedLoop)).timeOf p) ≤ (64 * C₁ + 64 * C₂ + 300) * L ^ 2 + 300 := by
      by_cases hP : p.2 = 0
      · simp only [hP, decide_true, ↓reduceIte, tm2Spec_fst_timeOf, natEnc_length_zero]
        have h0 : 4 * (natEnc p.1).length + 2 * 0 + 10 ≤ 300 * L ^ 2 + 300 := by
          have : 4 * (natEnc p.1).length + 2 * 0 + 10 ≤ 4 * L + 10 := by dsimp only [L]; omega
          linarith only [this, hLsq]
        have h1 : 300 * L ^ 2 ≤ (64 * C₁ + 64 * C₂ + 300) * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
        linarith only [h0, h1]
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (hPos hP).1
    have hc := cond_time_le _ _ _ p hTestT hBr
    refine le_trans hc ?_
    dsimp only
    simp only [nat2Enc_len]
    have hexp : (200 * (C₀ + C₁ + C₂) + 800) * L ^ 2 = 200 * (C₀ * L ^ 2) + 200 * (C₁ * L ^ 2) + 200 * (C₂ * L ^ 2) + 800 * L ^ 2 := by ring
    have hexp2 : (64 * C₁ + 64 * C₂ + 300) * L ^ 2 = 64 * (C₁ * L ^ 2) + 64 * (C₂ * L ^ 2) + 300 * L ^ 2 := by ring
    have hexp3 : (2 * C₀ + 40) * L = 2 * (C₀ * L) + 40 * L := by ring
    have hlin : 6 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) ≤ 12 * L + 12 := by dsimp only [L]; omega
    rw [hexp, hexp2, hexp3]
    clear * - hC0sq hLsq hOutL hlin; omega
  · have hBr : (if decide (p.2 = 0) = true then (TM2Spec.fst natEnc natEnc).spaceOf p
        else (TM2Spec.comp
          (TM2Spec.pair (TM2Spec.fst natEnc natEnc) (TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.snd natEnc natEnc)))
          (TM2Spec.comp tmF2AlignLoop tmF2RedLoop)).spaceOf p) ≤ (16 * C₁ + 16 * C₂ + 120) * L + 120 := by
      by_cases hP : p.2 = 0
      · simp only [hP, decide_true, ↓reduceIte, tm2Spec_fst_spaceOf, natEnc_length_zero]
        have h0 : 4 * (natEnc p.1).length + 0 + 3 ≤ 120 * L + 120 := by dsimp only [L]; omega
        have h1 : 120 * L ≤ (16 * C₁ + 16 * C₂ + 120) * L := Nat.mul_le_mul_right _ (by omega)
        linarith only [h0, h1]
      · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (hPos hP).2
    have hc := cond_space_le _ _ _ p hTestS hBr
    refine le_trans hc ?_
    dsimp only
    simp only [nat2Enc_len]
    have hexp : (200 * (C₀ + C₁ + C₂) + 800) * L = 200 * (C₀ * L) + 200 * (C₁ * L) + 200 * (C₂ * L) + 800 * L := by ring
    have hexp2 : (16 * C₁ + 16 * C₂ + 120) * L = 16 * (C₁ * L) + 16 * (C₂ * L) + 120 * L := by ring
    have hexp3 : (C₀ + 20) * L = C₀ * L + 20 * L := by ring
    have hlin : 3 * (2 * (natEnc p.1).length + 2 + (natEnc p.2).length) ≤ 6 * L + 6 := by dsimp only [L]; omega
    rw [hexp, hexp2, hexp3]
    clear * - hOutL hlin; omega

lemma tmF2Rem_timeOf_le :
    ∃ C : ℕ, ∀ p : ℕ × ℕ,
      tmF2Rem.timeOf p ≤ C * ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 + C :=
  let ⟨C, h⟩ := tmF2Rem_ts; ⟨C, fun p => (h p).1⟩

lemma tmF2Rem_spaceOf_le :
    ∃ C : ℕ, ∀ p : ℕ × ℕ,
      tmF2Rem.spaceOf p ≤ C * ((natEnc p.1).length + (natEnc p.2).length + 1) + C :=
  let ⟨C, h⟩ := tmF2Rem_ts; ⟨C, fun p => (h p).2⟩

/-! ### 3.3 Modular Polynomial Multiplication (`f2MulMod`, `tmF2MulMod`) -/

/-- Shift-and-XOR loop computing `(acc + cur * b) mod P` in `(ZMod 2)[X]`. -/
def f2MulModLoop (acc cur b P : ℕ) : ℕ :=
  if h : b = 0 then acc
  else
    let acc' := if b % 2 = 1 then acc ^^^ cur else acc
    let cur2 := 2 * cur
    let cur' := if (natEnc cur2).length = (natEnc P).length then cur2 ^^^ P else cur2
    f2MulModLoop acc' cur' (b / 2) P
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Polynomial multiplication modulo `P` in `(ZMod 2)[X]`: `(a * b) mod P`. -/
def f2MulMod (a b P : ℕ) : ℕ :=
  f2MulModLoop 0 (f2Rem a P) b P

private lemma f2MulModLoop_spec :
    ∀ (b acc cur P : ℕ),
      (P = 0 ∨ ((natEnc acc).length < (natEnc P).length ∧ (natEnc cur).length < (natEnc P).length)) →
      (P = 0 ∨ (natEnc (f2MulModLoop acc cur b P)).length < (natEnc P).length) ∧
      (natEnc (f2MulModLoop acc cur b P)).length ≤ max (natEnc acc).length (natEnc cur).length + (natEnc b).length ∧
      natToPolyF2 (f2MulModLoop acc cur b P) =
        (natToPolyF2 acc + natToPolyF2 cur * natToPolyF2 b) % natToPolyF2 P := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro acc cur P hinv
    rw [f2MulModLoop]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceDIte]; subst hb
      refine ⟨hinv.imp_right And.left, by omega, ?_⟩
      simp only [natToPolyF2_zero, mul_zero, add_zero]
      rcases hinv with rfl | ⟨hacc, _⟩
      · simp
      · by_cases hP : P = 0
        · subst hP; simp
        · exact (polyF2_mod_eq_self_of_degree_lt ((natEnc_length_lt_iff_degree_lt hP).mp hacc)).symm
    · simp only [hb, ↓reduceDIte]
      set acc' := if b % 2 = 1 then acc ^^^ cur else acc
      set cur2 := 2 * cur
      set cur' := if (natEnc cur2).length = (natEnc P).length then cur2 ^^^ P else cur2
      have hcur2_le : (natEnc cur2).length ≤ (natEnc cur).length + 1 := natEnc_length_two_mul_le cur
      have hacc'_le : (natEnc acc').length ≤ max (natEnc acc).length (natEnc cur).length := by
        dsimp only [acc']; split_ifs
        · exact natEnc_length_xor_le acc cur
        · exact le_max_left _ _
      have hcur'_le : (natEnc cur').length ≤ (natEnc cur).length + 1 := by
        dsimp only [cur']; split_ifs with heq
        · by_cases hP : P = 0
          · subst hP; simp [cur2]; exact hcur2_le
          · have := natEnc_length_xor_lt_of_eq hP heq; omega
        · exact hcur2_le
      have hinv' : P = 0 ∨ ((natEnc acc').length < (natEnc P).length ∧ (natEnc cur').length < (natEnc P).length) := by
        rcases hinv with rfl | ⟨hacc, hcur⟩
        · exact Or.inl rfl
        · right
          refine ⟨by omega, ?_⟩
          dsimp only [cur']
          by_cases heq : (natEnc cur2).length = (natEnc P).length
          · simp only [heq, ↓reduceIte]
            by_cases hP : P = 0
            · subst hP; rw [natEnc_length_zero] at hacc; omega
            · exact natEnc_length_xor_lt_of_eq hP heq
          · simp only [heq, ↓reduceIte]; omega
      have hdiv_lt : b / 2 < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)
      have hblen : (natEnc b).length = (natEnc (b / 2)).length + 1 := by
        rw [natEnc_cons_div_mod hb, List.length_cons]
      rcases ih (b / 2) hdiv_lt acc' cur' P hinv' with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · exact le_trans h2 (by omega)
      rw [h3]
      have hacc'_poly : natToPolyF2 acc' =
          natToPolyF2 acc + Polynomial.C ((b % 2 : ℕ) : ZMod 2) * natToPolyF2 cur := by
        dsimp only [acc']
        have hmod := Nat.mod_two_eq_zero_or_one b
        rcases hmod with h0 | h1
        · simp [h0]
        · simp [h1, natToPolyF2_xor]
      have hcur'_mod : (natToPolyF2 acc' + natToPolyF2 cur' * natToPolyF2 (b / 2)) % natToPolyF2 P =
          (natToPolyF2 acc' + (Polynomial.X * natToPolyF2 cur) * natToPolyF2 (b / 2)) % natToPolyF2 P := by
        dsimp only [cur']
        split_ifs
        · rw [natToPolyF2_xor, natToPolyF2_two_mul, add_mul, ← add_assoc, mul_comm (natToPolyF2 P)]
          exact polyF2_add_mul_mod _ (natToPolyF2 P) (natToPolyF2 (b / 2))
        · rw [natToPolyF2_two_mul]
      rw [hcur'_mod, hacc'_poly]
      congr 1
      conv_rhs => rw [natToPolyF2_unfold b]
      ring

/-- Exact algebraic specification of `f2MulMod`: `natToPolyF2 (f2MulMod a b P) = (natToPolyF2 a * natToPolyF2 b) % natToPolyF2 P`. -/
theorem natToPolyF2_f2MulMod (a b P : ℕ) :
    natToPolyF2 (f2MulMod a b P) = (natToPolyF2 a * natToPolyF2 b) % natToPolyF2 P := by
  unfold f2MulMod
  have hinv : P = 0 ∨ ((natEnc 0).length < (natEnc P).length ∧ (natEnc (f2Rem a P)).length < (natEnc P).length) := by
    by_cases hP : P = 0
    · exact Or.inl hP
    · exact Or.inr ⟨by rw [natEnc_length_zero]; exact natEnc_length_pos_iff.mpr hP, f2Rem_length_lt hP⟩
  have hspec := (f2MulModLoop_spec b 0 (f2Rem a P) P hinv).2.2
  rw [hspec, natToPolyF2_zero, zero_add, natToPolyF2_f2Rem, polyF2_mul_mod_left]

lemma f2MulMod_length_lt {a b P : ℕ} (hP : P ≠ 0) :
    (natEnc (f2MulMod a b P)).length < (natEnc P).length := by
  unfold f2MulMod
  have hinv : P = 0 ∨ ((natEnc 0).length < (natEnc P).length ∧ (natEnc (f2Rem a P)).length < (natEnc P).length) :=
    Or.inr ⟨by rw [natEnc_length_zero]; exact natEnc_length_pos_iff.mpr hP, f2Rem_length_lt hP⟩
  exact (f2MulModLoop_spec b 0 (f2Rem a P) P hinv).1.resolve_left hP

lemma f2MulMod_length_le (a b P : ℕ) :
    (natEnc (f2MulMod a b P)).length ≤ (natEnc a).length + (natEnc b).length := by
  unfold f2MulMod
  have hinv : P = 0 ∨ ((natEnc 0).length < (natEnc P).length ∧ (natEnc (f2Rem a P)).length < (natEnc P).length) := by
    by_cases hP : P = 0
    · exact Or.inl hP
    · exact Or.inr ⟨by rw [natEnc_length_zero]; exact natEnc_length_pos_iff.mpr hP, f2Rem_length_lt hP⟩
  have hle := (f2MulModLoop_spec b 0 (f2Rem a P) P hinv).2.1
  have hrem := f2Rem_length_le a P
  rw [natEnc_length_zero] at hle; omega

private def f2MulModStepFn (x : (ℕ × ℕ) × (ℕ × ℕ)) : ((ℕ × ℕ) × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.2.1 = 0) then .inr x.1.1
  else
    let acc' := if decide (x.2.1 % 2 = 1) then x.1.1 ^^^ x.1.2 else x.1.1
    let cur2 := 2 * x.1.2
    let cur' := if decide ((natEnc cur2).length = (natEnc x.2.2).length) then cur2 ^^^ x.2.2 else cur2
    .inl ((acc', cur'), (x.2.1 / 2, x.2.2))

private noncomputable def tmF2MulModStep :
    TM2Spec nat4Enc (sumBitEnc nat4Enc natEnc) f2MulModStepFn :=
  let mAcc := TM2Spec.cond (TM2Spec.comp tmProj4_3 tmNatMod2)
    (TM2Spec.comp (TM2Spec.pair tmProj4_1 tmProj4_2) tmNatXor) tmProj4_1
  let mCur2 := TM2Spec.comp tmProj4_2 tmNatShiftL1
  let mCur := TM2Spec.cond
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mCur2 tmNatBitLen) (TM2Spec.comp tmProj4_4 tmNatBitLen)) tmNatEq)
    (TM2Spec.comp (TM2Spec.pair mCur2 tmProj4_4) tmNatXor) mCur2
  let mRaw := TM2Spec.cond (TM2Spec.comp tmProj4_3 tmIsZero)
    (TM2Spec.comp tmProj4_1 (tmInr nat4Enc natEnc))
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mAcc mCur) (TM2Spec.pair (TM2Spec.comp tmProj4_3 tmNatShiftR1) tmProj4_4))
      (tmInl nat4Enc natEnc))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma isLin_tmF2MulModStep : IsLin tmF2MulModStep := by
  have hAcc : IsLin (TM2Spec.cond (TM2Spec.comp tmProj4_3 tmNatMod2)
      (TM2Spec.comp (TM2Spec.pair tmProj4_1 tmProj4_2) tmNatXor) tmProj4_1) :=
    isLin_cond (isLin_comp isLin_tmProj4_3 isLin_tmNatMod2)
      (isLin_comp (isLin_pair isLin_tmProj4_1 isLin_tmProj4_2) isLin_tmNatXor) isLin_tmProj4_1
  have hCur2 : IsLin (TM2Spec.comp tmProj4_2 tmNatShiftL1) := isLin_comp isLin_tmProj4_2 isLin_tmNatShiftL1
  have hCur : IsLin (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.comp tmProj4_2 tmNatShiftL1) tmNatBitLen)
        (TM2Spec.comp tmProj4_4 tmNatBitLen)) tmNatEq)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj4_2 tmNatShiftL1) tmProj4_4) tmNatXor)
      (TM2Spec.comp tmProj4_2 tmNatShiftL1)) :=
    isLin_cond (isLin_comp (isLin_pair (isLin_comp hCur2 isLin_tmNatBitLen) (isLin_comp isLin_tmProj4_4 isLin_tmNatBitLen)) isLin_tmNatEq)
      (isLin_comp (isLin_pair hCur2 isLin_tmProj4_4) isLin_tmNatXor) hCur2
  exact isLin_weaken (fun _ => rfl) (isLin_cond (isLin_comp isLin_tmProj4_3 isLin_tmIsZero)
    (isLin_comp isLin_tmProj4_1 (isLin_inr _ _))
    (isLin_comp (isLin_pair (isLin_pair hAcc hCur) (isLin_pair (isLin_comp isLin_tmProj4_3 isLin_tmNatShiftR1) isLin_tmProj4_4))
      (isLin_inl _ _)))

private noncomputable def tmF2MulModLoop :
    TM2Spec nat4Enc natEnc (fun x => f2MulModLoop x.1.1 x.1.2 x.2.1 x.2.2) :=
  tmLoopLin (fun x => f2MulModLoop x.1.1 x.1.2 x.2.1 x.2.2) tmF2MulModStep isLin_tmF2MulModStep
    (fun x₀ y => y.2.2 = x₀.2.2 ∧
      (natEnc y.1.1).length + (natEnc y.2.1).length ≤ max (natEnc x₀.1.1).length (natEnc x₀.1.2).length + (natEnc x₀.2.1).length ∧
      (natEnc y.1.2).length + (natEnc y.2.1).length ≤ max (natEnc x₀.1.1).length (natEnc x₀.1.2).length + (natEnc x₀.2.1).length ∧
      (natEnc y.2.1).length ≤ (natEnc x₀.2.1).length)
    (fun y => (natEnc y.2.1).length)
    (fun x₀ => (natEnc x₀.2.1).length + 1)
    (fun x₀ => 6 * (max (natEnc x₀.1.1).length (natEnc x₀.1.2).length + (natEnc x₀.2.1).length) +
      2 * (natEnc x₀.2.1).length + (natEnc x₀.2.2).length + 8)
    (fun _ => ⟨rfl, by omega, by omega, le_rfl⟩)
    (fun _ => le_rfl)
    (fun x₀ y hy => by
      rcases hy with ⟨hyP, hy1, hy2, hyb⟩
      refine ⟨by rw [nat4Enc_len, hyP]; omega, ?_⟩
      dsimp only [f2MulModStepFn]
      by_cases hb : y.2.1 = 0
      · simp only [hb, decide_true, ↓reduceIte]
        conv_rhs => rw [f2MulModLoop]; simp only [hb, ↓reduceDIte]
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hblen : (natEnc y.2.1).length = (natEnc (y.2.1 / 2)).length + 1 := by
          rw [natEnc_cons_div_mod hb, List.length_cons]
        have hxor1 := natEnc_length_xor_le y.1.1 y.1.2
        have hcur2 := natEnc_length_two_mul_le y.1.2
        have hcur' : (natEnc (if decide ((natEnc (2 * y.1.2)).length = (natEnc y.2.2).length) = true
            then (2 * y.1.2) ^^^ y.2.2 else 2 * y.1.2)).length ≤ (natEnc y.1.2).length + 1 := by
          split_ifs with heq
          · have heq' : (natEnc (2 * y.1.2)).length = (natEnc y.2.2).length := of_decide_eq_true heq
            by_cases hP : y.2.2 = 0
            · rw [hP, Nat.xor_zero]; exact hcur2
            · have := natEnc_length_xor_lt_of_eq hP heq'; omega
          · exact hcur2
        have hacc' : (natEnc (if decide (y.2.1 % 2 = 1) = true then y.1.1 ^^^ y.1.2 else y.1.1)).length ≤
            max (natEnc y.1.1).length (natEnc y.1.2).length := by
          split_ifs <;> omega
        refine ⟨⟨hyP, by omega, by omega, by omega⟩, ?_, by omega⟩
        conv_rhs => rw [f2MulModLoop]; simp only [hb, ↓reduceDIte]
        by_cases h1 : y.2.1 % 2 = 1 <;> by_cases h2 : (natEnc (2 * y.1.2)).length = (natEnc y.2.2).length <;>
          simp [h1, h2])

private lemma tmF2MulModLoop_bounds :
    ∃ C : ℕ, ∀ x : (ℕ × ℕ) × (ℕ × ℕ),
      tmF2MulModLoop.timeOf x ≤
        C * (((natEnc x.2.1).length + 1) *
          (6 * (max (natEnc x.1.1).length (natEnc x.1.2).length + (natEnc x.2.1).length) +
            2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 9) +
          (nat4Enc x).length + (natEnc (f2MulModLoop x.1.1 x.1.2 x.2.1 x.2.2)).length + 1) ∧
      tmF2MulModLoop.spaceOf x ≤
        C * ((6 * (max (natEnc x.1.1).length (natEnc x.1.2).length + (natEnc x.2.1).length) +
            2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 8) +
          (nat4Enc x).length + (natEnc (f2MulModLoop x.1.1 x.1.2 x.2.1 x.2.2)).length + 1) :=
  tmLoopLin_bounds _ _ _ _ _ _ _ _ _ _

/-- Table-free polynomial multiplication modulo `P`: `(a, (b, P)) ↦ f2MulMod a b P`. -/
noncomputable def tmF2MulMod : TM2Spec nat3Enc natEnc (fun p => f2MulMod p.1 p.2.1 p.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair
      (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 0) (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem))
      (TM2Spec.pair tmProj3_2 tmProj3_3))
    tmF2MulModLoop

private lemma tmF2MulMod_ts :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2MulMod.timeOf p ≤ C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 + C ∧
      tmF2MulMod.spaceOf p ≤ C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + C := by
  rcases tmF2Rem_ts with ⟨C₁, hC₁⟩
  rcases tmF2MulModLoop_bounds with ⟨C₂, hC₂⟩
  rcases isLin_tmProj3_1 with ⟨Cp1, hCp1⟩
  rcases isLin_tmProj3_2 with ⟨Cp2, hCp2⟩
  rcases isLin_tmProj3_3 with ⟨Cp3, hCp3⟩
  refine ⟨800 * (C₁ + C₂ + Cp1 + Cp2 + Cp3) + 4000, fun p => ?_⟩
  set L := (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hremL := f2Rem_length_le p.1 p.2.2
  have hmulL : (natEnc (f2MulModLoop 0 (f2Rem p.1 p.2.2) p.2.1 p.2.2)).length ≤ (natEnc p.1).length + (natEnc p.2.1).length :=
    f2MulMod_length_le p.1 p.2.1 p.2.2
  have hp1 := hCp1 p; have hp2 := hCp2 p; have hp3 := hCp3 p
  have hrem := hC₁ (p.1, p.2.2)
  have hloop := hC₂ ((0, f2Rem p.1 p.2.2), (p.2.1, p.2.2))
  have h3L : (nat3Enc p).length + 1 ≤ 7 * L := by rw [nat3Enc_len]; dsimp only [L]; omega
  have hp1T : tmProj3_1.timeOf p ≤ 7 * (Cp1 * L) := le_trans hp1.1 (mul_le_mul_swap h3L)
  have hp2T : tmProj3_2.timeOf p ≤ 7 * (Cp2 * L) := le_trans hp2.1 (mul_le_mul_swap h3L)
  have hp3T : tmProj3_3.timeOf p ≤ 7 * (Cp3 * L) := le_trans hp3.1 (mul_le_mul_swap h3L)
  have hp1S : tmProj3_1.spaceOf p ≤ 7 * (Cp1 * L) := le_trans hp1.2.1 (mul_le_mul_swap h3L)
  have hp2S : tmProj3_2.spaceOf p ≤ 7 * (Cp2 * L) := le_trans hp2.2.1 (mul_le_mul_swap h3L)
  have hp3S : tmProj3_3.spaceOf p ≤ 7 * (Cp3 * L) := le_trans hp3.2.1 (mul_le_mul_swap h3L)
  have hremT : tmF2Rem.timeOf (p.1, p.2.2) ≤ C₁ * L ^ 2 + C₁ := by
    have hsq : ((natEnc p.1).length + (natEnc p.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
      have : (natEnc p.1).length + (natEnc p.2.2).length + 1 ≤ L := by dsimp only [L]; omega
      nlinarith
    exact le_trans hrem.1 (Nat.add_le_add_right (Nat.mul_le_mul_left C₁ hsq) C₁)
  have hremS : tmF2Rem.spaceOf (p.1, p.2.2) ≤ C₁ * L + C₁ :=
    le_trans hrem.2 (Nat.add_le_add_right (Nat.mul_le_mul_left C₁ (by dsimp only [L]; omega)) C₁)
  have hloopT : tmF2MulModLoop.timeOf ((0, f2Rem p.1 p.2.2), (p.2.1, p.2.2)) ≤ 32 * (C₂ * L ^ 2) := by
    dsimp only at hloop
    simp only [nat4Enc_len, natEnc_length_zero, Nat.zero_max] at hloop
    have hm1 : (natEnc p.2.1).length + 1 ≤ L := by dsimp only [L]; omega
    have hm2 : 6 * ((natEnc (f2Rem p.1 p.2.2)).length + (natEnc p.2.1).length) +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 9 ≤ 17 * L := by dsimp only [L]; omega
    have hprod : ((natEnc p.2.1).length + 1) *
        (6 * ((natEnc (f2Rem p.1 p.2.2)).length + (natEnc p.2.1).length) +
          2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 9) ≤ 17 * L ^ 2 := by
      calc _ ≤ L * (17 * L) := Nat.mul_le_mul hm1 hm2
        _ = 17 * L ^ 2 := by ring
    have hlin : (4 * 0 + 2 * (natEnc (f2Rem p.1 p.2.2)).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8) +
        (natEnc (f2MulModLoop 0 (f2Rem p.1 p.2.2) p.2.1 p.2.2)).length + 1 ≤ 15 * L := by
      dsimp only [L]; omega
    exact le_trans hloop.1 (mul_le_mul_swap (by linarith only [hprod, hlin, hLsq]))
  have hloopS : tmF2MulModLoop.spaceOf ((0, f2Rem p.1 p.2.2), (p.2.1, p.2.2)) ≤ 32 * (C₂ * L) := by
    dsimp only at hloop
    simp only [nat4Enc_len, natEnc_length_zero, Nat.zero_max] at hloop
    exact le_trans hloop.2 (mul_le_mul_swap (by dsimp only [L]; omega))
  have hP1sq : Cp1 * L ≤ Cp1 * L ^ 2 := Nat.mul_le_mul_left Cp1 hLsq
  have hP2sq : Cp2 * L ≤ Cp2 * L ^ 2 := Nat.mul_le_mul_left Cp2 hLsq
  have hP3sq : Cp3 * L ≤ Cp3 * L ^ 2 := Nat.mul_le_mul_left Cp3 hLsq
  dsimp only [tmF2MulMod]
  constructor
  · have hremC_lin : (natEnc (f2Rem p.1 p.2.2)).length ≤ L := by dsimp only [L]; omega
    have hmul_lin : (natEnc (f2MulModLoop 0 (f2Rem p.1 p.2.2) p.2.1 p.2.2)).length ≤ L := by dsimp only [L]; omega
    have hLdef : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1 = L := rfl
    have hremC_bd : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem).timeOf p ≤
        2 * (C₁ * L ^ 2) + 28 * (Cp1 * L ^ 2) + 28 * (Cp3 * L ^ 2) + 200 * L ^ 2 + 2 * C₁ + 200 := by
      have h1 : (TM2Spec.pair tmProj3_1 tmProj3_3).timeOf p ≤
          14 * (Cp1 * L ^ 2) + 14 * (Cp3 * L ^ 2) + 60 * L ^ 2 + 60 := by
        refine le_trans (pair_time_le tmProj3_1 tmProj3_3 p hp1T hp3T) ?_
        simp only [nat3Enc_len]; clear * - hLsq hP1sq hP3sq hLdef; omega
      refine le_trans (comp_time_le (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem p h1 hremT) ?_
      dsimp only; simp only [nat3Enc_len, nat2Enc_len]; clear * - hLsq hremC_lin hLdef; omega
    have hpL_bd : (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 0)
        (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem)).timeOf p ≤
        4 * (C₁ * L ^ 2) + 56 * (Cp1 * L ^ 2) + 56 * (Cp3 * L ^ 2) + 500 * L ^ 2 + 4 * C₁ + 500 := by
      have h0 : (TM2Spec.const nat3Enc natEnc 0).timeOf p ≤ 20 * L ^ 2 + 20 := by
        rw [tm2Spec_const_timeOf]; simp only [nat3Enc_len]; clear * - hLsq hLdef; omega
      refine le_trans (pair_time_le (TM2Spec.const nat3Enc natEnc 0) _ p h0 hremC_bd) ?_
      dsimp only; simp only [nat3Enc_len, natEnc_length_zero]; clear * - hLsq hremC_lin hLdef; omega
    have hpR_bd : (TM2Spec.pair tmProj3_2 tmProj3_3).timeOf p ≤
        14 * (Cp2 * L ^ 2) + 14 * (Cp3 * L ^ 2) + 60 * L ^ 2 + 60 := by
      refine le_trans (pair_time_le tmProj3_2 tmProj3_3 p hp2T hp3T) ?_
      simp only [nat3Enc_len]; clear * - hLsq hP2sq hP3sq hLdef; omega
    have hpAll_bd : (TM2Spec.pair
        (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 0) (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem))
        (TM2Spec.pair tmProj3_2 tmProj3_3)).timeOf p ≤
        8 * (C₁ * L ^ 2) + 112 * (Cp1 * L ^ 2) + 28 * (Cp2 * L ^ 2) + 140 * (Cp3 * L ^ 2) + 1200 * L ^ 2 + 8 * C₁ + 1200 := by
      refine le_trans (pair_time_le _ _ p hpL_bd hpR_bd) ?_
      dsimp only; simp only [nat3Enc_len, nat2Enc_len, natEnc_length_zero]; clear * - hLsq hremC_lin hLdef; omega
    have hc := comp_time_le _ tmF2MulModLoop p hpAll_bd hloopT
    refine le_trans hc ?_
    dsimp only; simp only [nat3Enc_len, nat4Enc_len, natEnc_length_zero]
    have hconst : (800 * (C₁ + C₂ + Cp1 + Cp2 + Cp3) + 4000) * L ^ 2 =
        800 * (C₁ * L ^ 2) + 800 * (C₂ * L ^ 2) + 800 * (Cp1 * L ^ 2) + 800 * (Cp2 * L ^ 2) + 800 * (Cp3 * L ^ 2) + 4000 * L ^ 2 := by ring
    rw [hconst]
    clear * - hLsq hremC_lin hmul_lin hLdef; omega
  · have hremC_lin : (natEnc (f2Rem p.1 p.2.2)).length ≤ L := by dsimp only [L]; omega
    have hmul_lin : (natEnc (f2MulModLoop 0 (f2Rem p.1 p.2.2) p.2.1 p.2.2)).length ≤ L := by dsimp only [L]; omega
    have hLdef : (natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1 = L := rfl
    have hremC_bd : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem).spaceOf p ≤
        C₁ * L + 7 * (Cp1 * L) + 7 * (Cp3 * L) + 40 * L + C₁ + 40 := by
      have h1 : (TM2Spec.pair tmProj3_1 tmProj3_3).spaceOf p ≤ 7 * (Cp1 * L) + 7 * (Cp3 * L) + 20 * L + 20 := by
        refine le_trans (pair_space_le tmProj3_1 tmProj3_3 p hp1S hp3S) ?_
        simp only [nat3Enc_len]
        clear * - hLdef; omega
      refine le_trans (comp_space_le (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem p h1 hremS) ?_
      dsimp only; simp only [nat3Enc_len, nat2Enc_len]
      clear * - hremC_lin hLdef; omega
    have hpL_bd : (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 0)
        (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem)).spaceOf p ≤
        C₁ * L + 7 * (Cp1 * L) + 7 * (Cp3 * L) + 80 * L + C₁ + 80 := by
      have h0 : (TM2Spec.const nat3Enc natEnc 0).spaceOf p ≤ 10 * L + 10 := by
        rw [tm2Spec_const_spaceOf]; simp only [nat3Enc_len, natEnc_length_zero]; clear * - hLdef; omega
      refine le_trans (pair_space_le (TM2Spec.const nat3Enc natEnc 0) _ p h0 hremC_bd) ?_
      dsimp only; simp only [nat3Enc_len, natEnc_length_zero]
      clear * - hremC_lin hLdef; omega
    have hpR_bd : (TM2Spec.pair tmProj3_2 tmProj3_3).spaceOf p ≤ 7 * (Cp2 * L) + 7 * (Cp3 * L) + 20 * L + 20 := by
      refine le_trans (pair_space_le tmProj3_2 tmProj3_3 p hp2S hp3S) ?_
      simp only [nat3Enc_len]
      clear * - hLdef; omega
    have hpAll_bd : (TM2Spec.pair
        (TM2Spec.pair (TM2Spec.const nat3Enc natEnc 0) (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmF2Rem))
        (TM2Spec.pair tmProj3_2 tmProj3_3)).spaceOf p ≤
        C₁ * L + 7 * (Cp1 * L) + 7 * (Cp2 * L) + 14 * (Cp3 * L) + 140 * L + C₁ + 140 := by
      refine le_trans (pair_space_le _ _ p hpL_bd hpR_bd) ?_
      dsimp only; simp only [nat3Enc_len, nat2Enc_len, natEnc_length_zero]
      clear * - hremC_lin hLdef; omega
    have hc := comp_space_le _ tmF2MulModLoop p hpAll_bd hloopS
    refine le_trans hc ?_
    dsimp only; simp only [nat3Enc_len, nat4Enc_len, natEnc_length_zero]
    have hconst : (800 * (C₁ + C₂ + Cp1 + Cp2 + Cp3) + 4000) * L =
        800 * (C₁ * L) + 800 * (C₂ * L) + 800 * (Cp1 * L) + 800 * (Cp2 * L) + 800 * (Cp3 * L) + 4000 * L := by ring
    rw [hconst]
    clear * - hremC_lin hmul_lin hLdef; omega

lemma tmF2MulMod_timeOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2MulMod.timeOf p ≤ C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) ^ 2 + C :=
  let ⟨C, h⟩ := tmF2MulMod_ts; ⟨C, fun p => (h p).1⟩

lemma tmF2MulMod_spaceOf_le :
    ∃ C : ℕ, ∀ p : ℕ × (ℕ × ℕ),
      tmF2MulMod.spaceOf p ≤ C * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + C :=
  let ⟨C, h⟩ := tmF2MulMod_ts; ⟨C, fun p => (h p).2⟩

end PrimeFinTM2.TM2.FiniteFields
