import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact Base-2^b Digit-Sum Carry Detection and K[Y] Kronecker Packing
(Section 4.1, Lemma 6 & Section 4.2, Lemma 8)

Formalizes Lemma 6 (`lem:K-mul`, Kronecker slice separation with slice width `B₃`) and
Lemma 8 (`lem:carry`, exact digit-sum carry detection, invoked at `b = R₄`) of `Paper/main.tex`:
1. `base_carry_sum_identity`: given nonnegative integer coefficients `C : ℕ → ℕ`, digits
   `d : ℕ → ℕ`, and carries `γ : ℕ → ℕ` with `γ 0 = 0`, `γ L = 0`, and
   `C j + γ j = d j + base * γ (j + 1)` for all `j < L`, we have
   `∑ j < L, C j = ∑ j < L, d j + (base - 1) * ∑ j < L, γ j`.
2. **Lemma 8 (`exact_base_carry_detection`)**: for `base = 2 ^ b ≥ 2` and `d j < base`,
   - `∑ j < L, d j ≤ ∑ j < L, C j`;
   - equality holds if and only if `∀ j < L, C j < base` (equivalently zero carries `γ j = 0`);
   - whenever equality holds, `d j = C j` and `d j % 2 = C j % 2` for every `j < L`.
3. **Lemma 6 (`kronecker_K_coeff_bound`, Eq. (4.1))**: if `u₁ k a, u₂ k a < p₀` for all `k < J, a < 4`
   and `4 * J * p₀^2 < 2 ^ B3`, then every unreduced `(ζ^a Y^k)`-coefficient in the product of
   two degree-`< J` polynomials in `K[Y]` (where `K = 𝔽_{p₀}[ζ]/(P₄(ζ))`) is strictly less
   than `2 ^ B3`, guaranteeing zero inter-slice carry under `ζ ↦ 2^B3`, `Y ↦ 2^(7 B3)`.
-/

open Finset

namespace PrimeMTM

/-- **Lemma 8 (Exact Carry-Sum Identity in Base `base ≥ 2`):**
If `γ 0 = 0`, `γ L = 0`, and `C j + γ j = d j + base * γ (j + 1)` for all `j < L`, then
`∑ j ∈ range L, C j = (∑ j ∈ range L, d j) + (base - 1) * ∑ j ∈ range L, γ j`. -/
theorem base_carry_sum_identity {base L : ℕ} (hbase : 2 ≤ base)
    (C d γ : ℕ → ℕ)
    (hγ0 : γ 0 = 0) (hγL : γ L = 0)
    (hstep : ∀ j < L, C j + γ j = d j + base * γ (j + 1)) :
    ∑ j ∈ Finset.range L, C j =
      (∑ j ∈ Finset.range L, d j) + (base - 1) * ∑ j ∈ Finset.range L, γ j := by
  have hsum_step : ∑ j ∈ Finset.range L, (C j + γ j) =
      ∑ j ∈ Finset.range L, (d j + base * γ (j + 1)) :=
    Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have hshift : ∑ j ∈ Finset.range L, γ (j + 1) = ∑ j ∈ Finset.range L, γ j := by
    induction L with
    | zero => simp
    | succ k _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hγ0, hγL, add_zero]
  rw [hshift] at hsum_step
  have hb1 : base = (base - 1) + 1 := by omega
  have hmul : base * ∑ j ∈ Finset.range L, γ j =
      (base - 1) * ∑ j ∈ Finset.range L, γ j + ∑ j ∈ Finset.range L, γ j := by
    calc base * ∑ j ∈ Finset.range L, γ j
        = ((base - 1) + 1) * ∑ j ∈ Finset.range L, γ j := by rw [← hb1]
      _ = (base - 1) * ∑ j ∈ Finset.range L, γ j + ∑ j ∈ Finset.range L, γ j := by ring
  omega

/-- **Lemma 8 (Exact Base-`2^g` Digit-Sum Carry Detection):**
Under the carry recurrence `C j + γ j = d j + 2^g * γ (j + 1)` with `g ≥ 1`, `γ 0 = 0`,
`γ L = 0`, and digits `d j < 2^g`:
1. `∑ j < L, d j ≤ ∑ j < L, C j`;
2. `∑ j < L, d j = ∑ j < L, C j ↔ ∀ j < L, C j < 2 ^ g`;
3. if `∑ j < L, d j = ∑ j < L, C j`, then `d j = C j` and `d j % 2 = C j % 2` for all `j < L`. -/
theorem exact_base_carry_detection {g L : ℕ} (hg : 1 ≤ g)
    (C d γ : ℕ → ℕ)
    (hd : ∀ j < L, d j < 2 ^ g)
    (hγ0 : γ 0 = 0) (hγL : γ L = 0)
    (hstep : ∀ j < L, C j + γ j = d j + 2 ^ g * γ (j + 1)) :
    (∑ j ∈ Finset.range L, d j ≤ ∑ j ∈ Finset.range L, C j) ∧
    (∑ j ∈ Finset.range L, d j = ∑ j ∈ Finset.range L, C j ↔ ∀ j < L, C j < 2 ^ g) ∧
    (∑ j ∈ Finset.range L, d j = ∑ j ∈ Finset.range L, C j →
      ∀ j < L, d j = C j ∧ d j % 2 = C j % 2) := by
  have hbase : 2 ≤ 2 ^ g := by
    have h1 : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg
    simpa using h1
  have hid := base_carry_sum_identity hbase C d γ hγ0 hγL hstep
  have hbsub_pos : 0 < 2 ^ g - 1 := by omega
  have hle : ∑ j ∈ Finset.range L, d j ≤ ∑ j ∈ Finset.range L, C j := by omega
  have heq_iff_γ0 : ∑ j ∈ Finset.range L, d j = ∑ j ∈ Finset.range L, C j ↔
      ∀ j < L, γ j = 0 := by
    constructor
    · intro heq
      have hmul0 : (2 ^ g - 1) * ∑ j ∈ Finset.range L, γ j = 0 := by linarith
      have hsum0 : ∑ j ∈ Finset.range L, γ j = 0 := by
        rcases Nat.mul_eq_zero.mp hmul0 with h | h
        · omega
        · exact h
      intro j hj
      exact Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_range.mpr hj)
    · intro hall
      have hsum0 : ∑ j ∈ Finset.range L, γ j = 0 :=
        Finset.sum_eq_zero fun j hj => hall j (Finset.mem_range.mp hj)
      rw [hsum0, mul_zero, add_zero] at hid
      exact hid.symm
  have hγ0_all_succ : (∀ j < L, γ j = 0) → ∀ j < L, γ (j + 1) = 0 := by
    intro hall j hj
    by_cases hlast : j + 1 < L
    · exact hall (j + 1) hlast
    · have : j + 1 = L := by omega
      rw [this]; exact hγL
  have heq_iff_Clt : ∑ j ∈ Finset.range L, d j = ∑ j ∈ Finset.range L, C j ↔
      ∀ j < L, C j < 2 ^ g := by
    rw [heq_iff_γ0]
    constructor
    · intro hall j hj
      have h1 := hstep j hj
      rw [hall j hj, hγ0_all_succ hall j hj] at h1
      have h2 := hd j hj
      omega
    · intro hClt j hj
      induction j with
      | zero => exact hγ0
      | succ k ih =>
        have hk : k < L := by omega
        have h1 := hstep k hk
        rw [ih hk] at h1
        have hCk := hClt k hk
        have hdk := hd k hk
        by_contra hne
        have hge1 : 1 ≤ γ (k + 1) := by omega
        have : 2 ^ g * 1 ≤ 2 ^ g * γ (k + 1) := Nat.mul_le_mul_left (2 ^ g) hge1
        omega
  refine ⟨hle, heq_iff_Clt, ?_⟩
  intro heq j hj
  have hall := heq_iff_γ0.mp heq
  have h1 := hstep j hj
  rw [hall j hj, hγ0_all_succ hall j hj] at h1
  have hdj : d j = C j := by omega
  exact ⟨hdj, by rw [hdj]⟩

/-- **Lemma 6, Eq. (4.1) (Zero Inter-Slice Carry Bound for `K[Y]` Kronecker Substitution):**
For two degree-`< J` polynomials in `K[Y]` where `K = 𝔽_{p₀}[ζ]/(P₄(ζ))` with integer
coefficients `u₁ k a < p₀` and `u₂ k a < p₀` (`k < J`, `a < 4`), every unreduced `(ζ^r Y^m)`
product coefficient is strictly less than `4 * J * p₀^2`, hence strictly less than `2 ^ B3`
whenever `4 * J * p₀^2 < 2 ^ B3`. -/
theorem kronecker_K_coeff_bound {J p₀ B3 : ℕ} (_hJ : 0 < J) (_hp₀ : 0 < p₀)
    (hB3 : 4 * J * p₀ ^ 2 < 2 ^ B3)
    (u₁ u₂ : ℕ → ℕ → ℕ)
    (hu₁ : ∀ k < J, ∀ a < 4, u₁ k a < p₀)
    (hu₂ : ∀ k < J, ∀ a < 4, u₂ k a < p₀)
    (m r : ℕ) :
    (∑ k₁ ∈ Finset.range J, ∑ k₂ ∈ Finset.range J,
      if k₁ + k₂ = m then
        ∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
          if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0
      else 0) < 2 ^ B3 := by
  have hinner : ∀ k₁ ∈ Finset.range J, ∀ k₂ ∈ Finset.range J,
      (∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
        if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0) ≤ 4 * p₀ ^ 2 := by
    intro k₁ hk₁ k₂ hk₂
    rw [Finset.mem_range] at hk₁ hk₂
    calc ∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
            (if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0)
        ≤ ∑ a₁ ∈ Finset.range 4, p₀ ^ 2 := by
          refine Finset.sum_le_sum fun a₁ ha₁ => ?_
          rw [Finset.mem_range] at ha₁
          by_cases hle : a₁ ≤ r ∧ r - a₁ < 4
          · have hsingle : (∑ a₂ ∈ Finset.range 4,
                if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0) =
                u₁ k₁ a₁ * u₂ k₂ (r - a₁) := by
              rw [Finset.sum_eq_single (r - a₁)]
              · exact ite_eq_left_iff.mpr fun h => absurd (by omega) h
              · intro a₂ _ hne; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
              · intro hnot; exact absurd (Finset.mem_range.mpr hle.2) hnot
            rw [hsingle, sq]
            exact Nat.mul_le_mul (Nat.le_of_lt (hu₁ k₁ hk₁ a₁ ha₁))
              (Nat.le_of_lt (hu₂ k₂ hk₂ (r - a₁) hle.2))
          · have hzero : (∑ a₂ ∈ Finset.range 4,
                if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro a₂ ha₂
              rw [Finset.mem_range] at ha₂
              exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
            rw [hzero]; exact Nat.zero_le _
      _ = 4 * p₀ ^ 2 := by simp
  have houter : (∑ k₁ ∈ Finset.range J, ∑ k₂ ∈ Finset.range J,
      if k₁ + k₂ = m then
        ∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
          if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0
      else 0) ≤ J * (4 * p₀ ^ 2) := by
    calc _ ≤ ∑ k₁ ∈ Finset.range J, (4 * p₀ ^ 2) := by
          refine Finset.sum_le_sum fun k₁ hk₁ => ?_
          by_cases hle : k₁ ≤ m ∧ m - k₁ < J
          · have hsingle : (∑ k₂ ∈ Finset.range J,
                if k₁ + k₂ = m then
                  ∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
                    if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0
                else 0) =
                ∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
                  if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ (m - k₁) a₂ else 0 := by
              rw [Finset.sum_eq_single (m - k₁)]
              · exact ite_eq_left_iff.mpr fun h => absurd (by omega) h
              · intro k₂ _ hne; exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
              · intro hnot; exact absurd (Finset.mem_range.mpr hle.2) hnot
            rw [hsingle]
            exact hinner k₁ hk₁ (m - k₁) (Finset.mem_range.mpr hle.2)
          · have hzero : (∑ k₂ ∈ Finset.range J,
                if k₁ + k₂ = m then
                  ∑ a₁ ∈ Finset.range 4, ∑ a₂ ∈ Finset.range 4,
                    if a₁ + a₂ = r then u₁ k₁ a₁ * u₂ k₂ a₂ else 0
                else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro k₂ hk₂
              rw [Finset.mem_range] at hk₂
              exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
            rw [hzero]; exact Nat.zero_le _
      _ = J * (4 * p₀ ^ 2) := by simp
  have hcomm : J * (4 * p₀ ^ 2) = 4 * J * p₀ ^ 2 := by ring
  exact lt_of_le_of_lt (hcomm ▸ houter) hB3

end PrimeMTM
