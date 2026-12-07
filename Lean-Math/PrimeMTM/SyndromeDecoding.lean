import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
# Table-Free Characteristic-Two Syndrome Decoding and One-Sided Weight Certification
(Section 3.2 Eq. (3.15), Section 6.1 Lemma 10, and Section 6.3)

Formalizes:
1. Nonzero embedding for odd `W₁ ≥ 3` (`odd_le_two_pow_R2_sub_one`): `W₁ ≤ 2^(Nat.clog 2 W₁) - 1`.
2. Vandermonde injectivity on binary vectors of weight `≤ R₃` (`syndrome_inj_on_low_weight`).
3. Characteristic-independent (in particular characteristic-two) error-locator degree and
   coprimality `IsCoprime Ω Λ` (`error_locator_natDegree`, `error_locator_coprime`, Lemma 10).
4. One-sided weight certification (`one_sided_weight_certification`, Section 6.3):
   `∑ i, (U i).card ≤ ∑ i, (T i).card` with equality iff every subblock has `(T i).card ≤ R₃`
   and `U i = T i`.
-/

open Finset BigOperators Polynomial Matrix

namespace PrimeMTM

/-- For any odd integer `W₁ ≥ 3`, `W₁` is not a power of two, so `W₁ ≤ 2^{R₂} - 1` where
`R₂ := Nat.clog 2 W₁`. Hence `u ↦ u + 1` maps `{0, ..., W₁ - 1}` injectively into
`{1, ..., 2^{R₂} - 1}` (nonzero elements of `F ≅ 𝔽_{2^{R₂}}`). -/
theorem odd_le_two_pow_R2_sub_one {W1 : ℕ} (hW3 : 3 ≤ W1) (hodd : Odd W1) :
    W1 ≤ 2 ^ Nat.clog 2 W1 - 1 := by
  have hle : W1 ≤ 2 ^ Nat.clog 2 W1 := Nat.le_pow_clog (by decide) W1
  have hclog_pos : 1 ≤ Nat.clog 2 W1 := by
    have : 1 < W1 := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using this)
  have hne : W1 ≠ 2 ^ Nat.clog 2 W1 := by
    intro heq
    have heven : Even (2 ^ Nat.clog 2 W1) := by
      have : 2 ^ Nat.clog 2 W1 = 2 * 2 ^ (Nat.clog 2 W1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ']
      exact ⟨2 ^ (Nat.clog 2 W1 - 1), by omega⟩
    rw [← heq] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven
  omega

/-- Linear syndrome map `Φ(v)_j = ∑_{u : Fin W1} (if v u = 1 then ξ u ^ j else 0)` over a field `F`. -/
def syndrome {F : Type*} [Field F] {W1 : ℕ} (ξ : Fin W1 → F) (v : Fin W1 → ZMod 2) (j : ℕ) : F :=
  ∑ u : Fin W1, if v u = 1 then (ξ u) ^ j else 0

/-- Hamming support of a binary vector `v : Fin W1 → ZMod 2`. -/
def binSupp {W1 : ℕ} (v : Fin W1 → ZMod 2) : Finset (Fin W1) :=
  Finset.univ.filter (fun u => v u = 1)

/-- Hamming weight of a binary vector `v : Fin W1 → ZMod 2`. -/
def binWt {W1 : ℕ} (v : Fin W1 → ZMod 2) : ℕ :=
  (binSupp v).card

/-- In characteristic 2, the difference of syndromes of `v₁, v₂` equals the sum over the
symmetric difference of their supports. -/
lemma syndrome_sub_eq_symmDiff {F : Type*} [Field F] [CharP F 2] {W1 : ℕ}
    (ξ : Fin W1 → F) (v₁ v₂ : Fin W1 → ZMod 2) (j : ℕ) :
    syndrome ξ v₁ j - syndrome ξ v₂ j =
      ∑ u ∈ symmDiff (binSupp v₁) (binSupp v₂), (ξ u) ^ j := by
  unfold syndrome binSupp
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ u : Fin W1,
      ((if v₁ u = 1 then (ξ u) ^ j else 0) - (if v₂ u = 1 then (ξ u) ^ j else 0)) =
        if u ∈ symmDiff (Finset.univ.filter (fun u => v₁ u = 1))
                        (Finset.univ.filter (fun u => v₂ u = 1))
        then (ξ u) ^ j else 0 := by
    intro u
    simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : v₁ u = 1 <;> by_cases h2 : v₂ u = 1 <;> simp [h1, h2]
    exact CharTwo.neg_eq ((ξ u) ^ j)
  rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Vandermonde Injectivity on Low-Weight Binary Vectors (Section 6.1, Lemma 10):**
Over any field `F` of characteristic 2 with pairwise distinct nodes `ξ : Fin W1 → F`,
if `binWt v₁ ≤ R3`, `binWt v₂ ≤ R3`, and `syndrome ξ v₁ j = syndrome ξ v₂ j` for all `j < 2 * R3`,
then `v₁ = v₂`. -/
theorem syndrome_inj_on_low_weight {F : Type*} [Field F] [CharP F 2] {W1 R3 : ℕ}
    {ξ : Fin W1 → F} (hξ : Function.Injective ξ)
    {v₁ v₂ : Fin W1 → ZMod 2} (hw₁ : binWt v₁ ≤ R3) (hw₂ : binWt v₂ ≤ R3)
    (hEq : ∀ j < 2 * R3, syndrome ξ v₁ j = syndrome ξ v₂ j) :
    v₁ = v₂ := by
  set D := symmDiff (binSupp v₁) (binSupp v₂)
  have hD_card : D.card ≤ 2 * R3 := by
    have hsub : D ⊆ binSupp v₁ ∪ binSupp v₂ := Finset.symmDiff_subset_union
    calc D.card ≤ (binSupp v₁ ∪ binSupp v₂).card := Finset.card_le_card hsub
      _ ≤ (binSupp v₁).card + (binSupp v₂).card := Finset.card_union_le _ _
      _ ≤ R3 + R3 := Nat.add_le_add hw₁ hw₂
      _ = 2 * R3 := by ring
  have hD_empty : D = ∅ := by
    by_contra hne
    have hpos : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    let m := D.card
    let e : Fin m ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
    let α : Fin m → F := fun i => ξ (e i).1
    have hα_inj : Function.Injective α := fun i₁ i₂ h =>
      e.injective (Subtype.ext (hξ h))
    -- The Vandermonde matrix `V(i, j) = (α i)^j` has nonzero determinant, so its transpose is nonsingular.
    have hdet : (Matrix.vandermonde α).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hij : i < j := Finset.mem_Ioi.mp hj
      exact sub_ne_zero.mpr fun h => ne_of_gt hij (hα_inj h)
    -- Yet `(Matrix.vandermonde α)ᵀ *ᵥ (fun _ => 1) = 0`, contradiction!
    have hmul : (Matrix.vandermonde α)ᵀ *ᵥ (fun _ : Fin m => (1 : F)) = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        mul_one, Pi.zero_apply]
      have hj_lt : j.1 < 2 * R3 := lt_of_lt_of_le j.2 hD_card
      have h0 : ∑ u ∈ D, (ξ u) ^ j.1 = 0 := by
        rw [← syndrome_sub_eq_symmDiff, hEq j.1 hj_lt, sub_self]
      rw [← h0]
      -- Reindex `Fin m` to `D` via equivalence `e`.
      rw [← Finset.sum_coe_sort D (fun u => (ξ u) ^ j.1)]
      exact Fintype.sum_equiv e (fun i => (α i) ^ j.1) (fun u => (ξ u.1) ^ j.1) (fun _ => rfl)
    have hdetT : (Matrix.vandermonde α)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hvec0 : (fun _ : Fin m => (1 : F)) = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
    have h10 : (1 : F) = 0 := congr_fun hvec0 ⟨0, hpos⟩
    exact one_ne_zero h10
  funext u
  have hiff : v₁ u = 1 ↔ v₂ u = 1 := by
    have hu : u ∉ D := by rw [hD_empty]; exact Finset.notMem_empty u
    simp only [D, Finset.mem_symmDiff, binSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    tauto
  have h1 : v₁ u = 0 ∨ v₁ u = 1 := by
    generalize v₁ u = x
    fin_cases x
    · left; rfl
    · right; rfl
  have h2 : v₂ u = 0 ∨ v₂ u = 1 := by
    generalize v₂ u = x
    fin_cases x
    · left; rfl
    · right; rfl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2]
  · exfalso; have := hiff.mpr h2; rw [h1] at this; exact absurd this (by decide)
  · exfalso; have := hiff.mp h1; rw [h2] at this; exact absurd this (by decide)
  · rw [h1, h2]

/-- Reciprocal error-locator polynomial `Λ_S(X) = ∏_{u ∈ S} (1 - ξ u * X)`. -/
noncomputable def errorLocator {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (S : Finset (Fin W1)) : Polynomial F :=
  ∏ u ∈ S, (1 - Polynomial.C (ξ u) * Polynomial.X)

/-- Numerator polynomial `Ω_S(X) = ∑_{u ∈ S} ∏_{w ∈ S.erase u} (1 - ξ w * X)`. -/
noncomputable def errorEvaluator {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (S : Finset (Fin W1)) : Polynomial F :=
  ∑ u ∈ S, ∏ w ∈ S.erase u, (1 - Polynomial.C (ξ w) * Polynomial.X)

lemma errorLocator_eval_zero {F : Type*} [Field F] {W1 : ℕ}
    (ξ : Fin W1 → F) (S : Finset (Fin W1)) :
    (errorLocator ξ S).eval 0 = 1 := by
  unfold errorLocator
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro u _
  simp

lemma errorLocator_natDegree {F : Type*} [Field F] {W1 : ℕ}
    {ξ : Fin W1 → F} (hξ_nz : ∀ u, ξ u ≠ 0) (S : Finset (Fin W1)) :
    (errorLocator ξ S).natDegree = S.card := by
  unfold errorLocator
  have hdeg1 : ∀ u ∈ S, (1 - Polynomial.C (ξ u) * Polynomial.X).natDegree = 1 := by
    intro u _
    have hrew : (1 : Polynomial F) - Polynomial.C (ξ u) * Polynomial.X =
        Polynomial.C (-(ξ u)) * Polynomial.X + Polynomial.C 1 := by
      simp only [map_neg, map_one]; ring
    rw [hrew]
    have hcx : (Polynomial.C (-(ξ u)) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr (hξ_nz u))
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hcx
    · rw [hcx, Polynomial.natDegree_C]; decide
  have hne0 : ∀ u ∈ S, (1 - Polynomial.C (ξ u) * Polynomial.X) ≠ 0 := by
    intro u hu h0
    have := hdeg1 u hu
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  rw [Polynomial.natDegree_prod S _ hne0, Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul,
      mul_one]

/-- **Lemma 10 (Error-Locator Coprimality in Arbitrary Characteristic, incl. Char 2):**
For pairwise distinct nonzero `ξ : Fin W1 → F`, `Ω_S` does not vanish at any root `ξ_u⁻¹` of `Λ_S`,
and `IsCoprime (errorEvaluator ξ S) (errorLocator ξ S)`. -/
theorem error_locator_coprime {F : Type*} [Field F] {W1 : ℕ}
    {ξ : Fin W1 → F} (hξ_inj : Function.Injective ξ) (hξ_nz : ∀ u, ξ u ≠ 0)
    (S : Finset (Fin W1)) :
    IsCoprime (errorEvaluator ξ S) (errorLocator ξ S) := by
  unfold errorLocator
  refine IsCoprime.prod_right fun u hu => ?_
  have hfac_eq : 1 - Polynomial.C (ξ u) * Polynomial.X =
      Polynomial.C (-(ξ u)) * (Polynomial.X - Polynomial.C (ξ u)⁻¹) := by
    have hmul : Polynomial.C (-(ξ u)) * Polynomial.C (ξ u)⁻¹ = -1 := by
      rw [← map_mul, neg_mul, mul_inv_cancel₀ (hξ_nz u), map_neg, map_one]
    rw [mul_sub, hmul, map_neg]
    ring
  rw [hfac_eq]
  have hunit : IsUnit (Polynomial.C (-(ξ u))) :=
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (hξ_nz u))).map Polynomial.C
  have hcop_unit : IsCoprime (errorEvaluator ξ S) (Polynomial.C (-(ξ u))) := by
    rcases hunit with ⟨w, hw⟩
    exact ⟨0, (w⁻¹ : (Polynomial F)ˣ), by simp [← hw]⟩
  refine (IsCoprime.mul_right_iff).mpr ⟨hcop_unit, ?_⟩
  have hirr : Irreducible (Polynomial.X - Polynomial.C (ξ u)⁻¹) :=
    Polynomial.irreducible_X_sub_C _
  have heval_ne0 : (errorEvaluator ξ S).eval (ξ u)⁻¹ ≠ 0 := by
    unfold errorEvaluator
    rw [Polynomial.eval_finsetSum]
    have hzero : ∀ v ∈ S,
        (∏ w ∈ S.erase v, (1 - Polynomial.C (ξ w) * Polynomial.X)).eval (ξ u)⁻¹ =
          if v = u then ∏ w ∈ S.erase u, (1 - ξ w * (ξ u)⁻¹) else 0 := by
      intro v hv
      rw [Polynomial.eval_prod]
      split_ifs with hvu
      · subst hvu
        refine Finset.prod_congr rfl fun w _ => by simp
      · apply Finset.prod_eq_zero (i := u)
        · exact Finset.mem_erase.mpr ⟨Ne.symm hvu, hu⟩
        · simp [mul_inv_cancel₀ (hξ_nz u)]
    rw [Finset.sum_congr rfl hzero, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd hu h)]
    apply Finset.prod_ne_zero_iff.mpr
    intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hwu, _⟩
    intro h0
    have h1 : ξ w * (ξ u)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ξ w = ξ u := by
      calc ξ w = ξ w * (ξ u)⁻¹ * ξ u := by rw [mul_assoc, inv_mul_cancel₀ (hξ_nz u), mul_one]
        _ = ξ u := by rw [h1, one_mul]
    exact hwu (hξ_inj h2)
  exact (hirr.coprime_iff_not_dvd.mpr fun hdvd =>
    heval_ne0 (Polynomial.dvd_iff_isRoot.mp hdvd)).symm

/-- **Section 6.3, Eq. (6.6) (One-Sided Weight Certification):**
Given `q = W₂ / W₁` subblocks with true prime sets `T i` and decoded candidate sets `U i` satisfying:
- `(h_exact)`: if `(T i).card ≤ R3`, then `U i = T i`;
- `(h_bound)`: `(U i).card ≤ R3` for every `i`,
then `∑ i, (U i).card ≤ ∑ i, (T i).card`, and equality holds if and only if every subblock
has `(T i).card ≤ R3` and decodes identically (`U i = T i`). -/
theorem one_sided_weight_certification {α : Type*} [DecidableEq α] {q R3 : ℕ}
    (T U : Fin q → Finset α)
    (h_exact : ∀ i, (T i).card ≤ R3 → U i = T i)
    (h_bound : ∀ i, (U i).card ≤ R3) :
    (∑ i : Fin q, (U i).card ≤ ∑ i : Fin q, (T i).card) ∧
    (∑ i : Fin q, (U i).card = ∑ i : Fin q, (T i).card ↔
      ∀ i : Fin q, (T i).card ≤ R3 ∧ U i = T i) := by
  have hle : ∀ i : Fin q, (U i).card ≤ (T i).card := by
    intro i
    by_cases h : (T i).card ≤ R3
    · rw [h_exact i h]
    · have hb := h_bound i; omega
  have hsum_le : ∑ i : Fin q, (U i).card ≤ ∑ i : Fin q, (T i).card :=
    Finset.sum_le_sum fun i _ => hle i
  refine ⟨hsum_le, ?_⟩
  constructor
  · intro heq i
    have hcard_eq : (U i).card = (T i).card := by
      by_contra hne
      have hlt : (U i).card < (T i).card := lt_of_le_of_ne (hle i) hne
      have hstrict : ∑ j : Fin q, (U j).card < ∑ j : Fin q, (T j).card :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have hTi_le : (T i).card ≤ R3 := by rw [← hcard_eq]; exact h_bound i
    exact ⟨hTi_le, h_exact i hTi_le⟩
  · intro hall
    refine Finset.sum_congr rfl fun i _ => by rw [(hall i).2]

end PrimeMTM
