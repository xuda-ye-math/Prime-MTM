import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Bostan–Schost Geometric Evaluation & Interpolation Identities (Section 4.1, Lemma 7)

Formalizes the three exact algebraic identities powering sequential MTM evaluation and
interpolation at geometric points `1, q, ..., q^(J-1)` over `K` in Lemma 7 (`lem:geom`)
of `Paper/main.tex`:
1. Bluestein identity `i * j + C(i, 2) + C(j, 2) = C(i + j, 2)` and power identity.
2. Barycentric weight product identity for `∏_{j < J, j ≠ k} (q^k - q^j)`.
3. Functional equation `(1 - Z) M_q(q Z) = (1 - q^J Z) M_q(Z)` and exact `q`-binomial
   coefficient recurrence `(q^(m+1) - 1) c_{m+1} = -q^m (q^(J-m) - 1) c_m`, together with
   nonvanishing of all denominators `q^(m+1) - 1` for `0 ≤ m ≤ J - 2` when `orderOf q ≥ J`.
-/

open Finset BigOperators Polynomial

namespace PrimeMTM

/-- Bluestein's combinatorial exponent identity: `i * j + C(i, 2) + C(j, 2) = C(i + j, 2)`. -/
theorem bluestein_exponent_identity (i j : ℕ) :
    i * j + i.choose 2 + j.choose 2 = (i + j).choose 2 := by
  have h : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n => by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h1 := h i
  have h2 := h j
  have h3 := h (i + j)
  have hmul : 2 * (i * j + i.choose 2 + j.choose 2) = 2 * (i + j).choose 2 := by
    rw [mul_add, mul_add, h1, h2, h3]
    rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp
    · simp
    · have : i + 1 + (j + 1) - 1 = i + j + 1 := by omega
      rw [this]
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Bluestein's power identity over a field `K` for any nonzero `q ∈ Kˣ`. -/
theorem bluestein_pow_identity {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (i j : ℕ) :
    q ^ (i * j) = q ^ ((i + j).choose 2) * (q ^ (i.choose 2))⁻¹ * (q ^ (j.choose 2))⁻¹ := by
  have hpow : q ^ (i * j) * q ^ (i.choose 2) * q ^ (j.choose 2) = q ^ ((i + j).choose 2) := by
    rw [← pow_add, ← pow_add, bluestein_exponent_identity]
  have h1 : q ^ (i.choose 2) ≠ 0 := pow_ne_zero _ hq
  have h2 : q ^ (j.choose 2) ≠ 0 := pow_ne_zero _ hq
  rw [← hpow]
  field_simp [h1, h2]

/-- **Lemma 4 (Barycentric Denominator Product Identity):**
For any field `K`, `q ∈ K`, and `k < J`,
`∏_{j < J, j ≠ k} (q^k - q^j) = (-1)^(J-1-k) q^(C(k,2) + k*(J-1-k)) (∏_{i=1}^k (q^i - 1)) (∏_{i=1}^{J-1-k} (q^i - 1))`. -/
theorem barycentric_prod_identity {K : Type*} [Field K] (q : K) {J k : ℕ} (hk : k < J) :
    ∏ j ∈ (Finset.range J).erase k, (q ^ k - q ^ j) =
      (-1 : K) ^ (J - 1 - k) * q ^ (k.choose 2 + k * (J - 1 - k)) *
        (∏ i ∈ Finset.Icc 1 k, (q ^ i - 1)) *
        (∏ i ∈ Finset.Icc 1 (J - 1 - k), (q ^ i - 1)) := by
  -- Split `(range J).erase k` into `range k` (`j < k`) and `Icc (k+1) (J-1)` (`j > k`).
  have hsplit : (Finset.range J).erase k = Finset.range k ∪ Finset.Icc (k + 1) (J - 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc (k + 1) (J - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  -- Part 1: `∏_{j < k} (q^k - q^j) = q^(C(k,2)) * ∏_{i ∈ Icc 1 k} (q^i - 1)`.
  have hleft : ∏ j ∈ Finset.range k, (q ^ k - q ^ j) =
      q ^ (k.choose 2) * ∏ i ∈ Finset.Icc 1 k, (q ^ i - 1) := by
    have hfac : ∀ j ∈ Finset.range k, q ^ k - q ^ j = q ^ j * (q ^ (k - j) - 1) := by
      intro j hj
      have hjk : j ≤ k := le_of_lt (Finset.mem_range.mp hj)
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hjk]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      have hsum : ∑ j ∈ Finset.range k, j = k.choose 2 := by
        rw [Finset.sum_range_id, Nat.choose_two_right]
      exact hsum
    · refine Finset.prod_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj
        have := Finset.mem_range.mp hj
        simp only [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ h
        have := Finset.mem_range.mp hj₁
        have := Finset.mem_range.mp hj₂
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
  -- Part 2: `∏_{j=k+1}^{J-1} (q^k - q^j) = (-1)^(J-1-k) * q^(k*(J-1-k)) * ∏_{i=1}^{J-1-k} (q^i - 1)`.
  have hright : ∏ j ∈ Finset.Icc (k + 1) (J - 1), (q ^ k - q ^ j) =
      (-1 : K) ^ (J - 1 - k) * q ^ (k * (J - 1 - k)) *
        ∏ i ∈ Finset.Icc 1 (J - 1 - k), (q ^ i - 1) := by
    have hfac : ∀ j ∈ Finset.Icc (k + 1) (J - 1),
        q ^ k - q ^ j = (-1 : K) * q ^ k * (q ^ (j - k) - 1) := by
      intro j hj
      have hkj : k ≤ j := by simp only [Finset.mem_Icc] at hj; omega
      have : q ^ k * q ^ (j - k) = q ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
      linear_combination this
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Nat.card_Icc]
    have hcard : J - 1 + 1 - (k + 1) = J - 1 - k := by omega
    rw [hcard, ← pow_mul]
    congr 1
    refine Finset.prod_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact ⟨k + i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hleft, hright, pow_add]
  ring

/-- The `q`-binomial polynomial `M_q(Z) = ∏_{j < J} (1 - q^j Z) ∈ K[Z]`. -/
noncomputable def qBinomPoly {K : Type*} [CommRing K] (q : K) (J : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range J, (1 - Polynomial.C (q ^ j) * Polynomial.X)

/-- Functional equation `(1 - Z) * M_q(q * Z) = (1 - q^J * Z) * M_q(Z)`. -/
theorem q_binomial_functional_eq {K : Type*} [CommRing K] (q : K) (J : ℕ) :
    (1 - Polynomial.X) * (qBinomPoly q J).comp (Polynomial.C q * Polynomial.X) =
      (1 - Polynomial.C (q ^ J) * Polynomial.X) * qBinomPoly q J := by
  unfold qBinomPoly
  rw [Polynomial.prod_comp]
  have hcomp : ∀ j ∈ Finset.range J,
      (1 - Polynomial.C (q ^ j) * Polynomial.X).comp (Polynomial.C q * Polynomial.X) =
        1 - Polynomial.C (q ^ (j + 1)) * Polynomial.X := by
    intro j _
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, pow_succ', map_mul]
    ring
  rw [Finset.prod_congr rfl hcomp]
  clear hcomp
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    -- Direct algebraic telescoping:
    -- LHS = (1 - X) * (∏_{j<n} (1 - q^(j+1) X)) * (1 - q^(n+1) X)
    --     = (1 - q^n X) * (∏_{j<n} (1 - q^j X)) * (1 - q^(n+1) X)  (by ih)
    -- RHS = (1 - q^(n+1) X) * (∏_{j<n} (1 - q^j X)) * (1 - q^n X).
    calc (1 - Polynomial.X) *
          ((∏ x ∈ Finset.range n, (1 - Polynomial.C (q ^ (x + 1)) * Polynomial.X)) *
            (1 - Polynomial.C (q ^ (n + 1)) * Polynomial.X))
        = ((1 - Polynomial.X) *
            ∏ x ∈ Finset.range n, (1 - Polynomial.C (q ^ (x + 1)) * Polynomial.X)) *
          (1 - Polynomial.C (q ^ (n + 1)) * Polynomial.X) := by ring
      _ = ((1 - Polynomial.C (q ^ n) * Polynomial.X) *
            ∏ x ∈ Finset.range n, (1 - Polynomial.C (q ^ x) * Polynomial.X)) *
          (1 - Polynomial.C (q ^ (n + 1)) * Polynomial.X) := by rw [ih]
      _ = (1 - Polynomial.C (q ^ (n + 1)) * Polynomial.X) *
          ((∏ x ∈ Finset.range n, (1 - Polynomial.C (q ^ x) * Polynomial.X)) *
            (1 - Polynomial.C (q ^ n) * Polynomial.X)) := by ring

/-- **Lemma 4 (`q`-Binomial Coefficient Recurrence):**
The coefficients `c_m := (qBinomPoly q J).coeff m` satisfy `c_0 = 1` and
`(q^(m+1) - 1) * c_{m+1} = -q^m * (q^(J - m) - 1) * c_m` for every `m < J`. -/
theorem q_binomial_recurrence {K : Type*} [CommRing K] (q : K) {J m : ℕ} (hm : m < J) :
    (q ^ (m + 1) - 1) * (qBinomPoly q J).coeff (m + 1) =
      -(q ^ m) * (q ^ (J - m) - 1) * (qBinomPoly q J).coeff m := by
  have hfe := congr_arg (fun P => P.coeff (m + 1)) (q_binomial_functional_eq q J)
  have hcomp_coeff : ∀ k : ℕ,
      ((qBinomPoly q J).comp (Polynomial.C q * Polynomial.X)).coeff k =
        q ^ k * (qBinomPoly q J).coeff k := by
    intro k
    rw [Polynomial.comp_C_mul_X_coeff]
    ring
  have hlhs : ((1 - Polynomial.X) * (qBinomPoly q J).comp (Polynomial.C q * Polynomial.X)).coeff (m + 1) =
      q ^ (m + 1) * (qBinomPoly q J).coeff (m + 1) - q ^ m * (qBinomPoly q J).coeff m := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, hcomp_coeff, hcomp_coeff]
  have hrhs : ((1 - Polynomial.C (q ^ J) * Polynomial.X) * qBinomPoly q J).coeff (m + 1) =
      (qBinomPoly q J).coeff (m + 1) - q ^ J * (qBinomPoly q J).coeff m := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
  rw [hlhs, hrhs] at hfe
  have hpow : q ^ m * q ^ (J - m) = q ^ J := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hm)]
  linear_combination hfe + (qBinomPoly q J).coeff m * hpow

/-- Nonvanishing of all `q`-binomial recurrence denominators `q^(m+1) - 1` for `0 ≤ m ≤ J - 2`
whenever `orderOf q ≥ J`. -/
theorem q_binomial_denom_ne_zero {K : Type*} [Field K] {q : K} {J m : ℕ}
    (hord : J ≤ orderOf q) (hm : m + 1 < J) :
    q ^ (m + 1) - 1 ≠ 0 := by
  intro h
  have hpow : q ^ (m + 1) = 1 := sub_eq_zero.mp h
  have hdvd : orderOf q ∣ m + 1 := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf q ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
  omega

end PrimeMTM
