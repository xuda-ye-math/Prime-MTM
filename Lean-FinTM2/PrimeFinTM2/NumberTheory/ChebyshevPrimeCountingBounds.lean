import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev Prime-Counting Bounds and Prime-Enumeration Output Size

This module formalizes explicit Chebyshev lower and upper bounds on `π(N)` and `θ(N)`, together
with the `Θ(N)` binary output-length bound (Eq. (1.1) of `Paper/main.tex`) for enumerating all
primes `≤ N`:

  `primeOutputBits N := ∑ p ∈ Nat.primesLE N, (Nat.log 2 p + 1)`.

All bounds are built directly on Mathlib's `Mathlib.NumberTheory.Chebyshev` and
`Mathlib.NumberTheory.Primorial` with zero `sorry` and zero custom axioms.
-/

namespace PrimeMTM

open scoped Chebyshev

/-- Total binary bit-length required to output all primes `≤ N` in standard binary representation
(each prime `p ≥ 2` has `⌊log₂ p⌋ + 1 = Nat.log 2 p + 1` bits; Eq. (1.1) of `Paper/main.tex`). -/
def primeOutputBits (N : ℕ) : ℕ :=
  ∑ p ∈ Nat.primesLE N, (Nat.log 2 p + 1)

/-- Elementary inequality `log (N + 1) ≤ 2 * √(N + 1)` for all `N : ℕ`. -/
lemma log_add_one_le_two_sqrt (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  have hlog : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
    rw [Real.log_sqrt hpos.le]; ring
  have hle : Real.log (Real.sqrt ((N : ℝ) + 1)) ≤ Real.sqrt ((N : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

/-- Explicit Chebyshev lower bound on the prime-counting function `π(N)`:
for all `N ≥ 128`, `(1 / 2) * N / log N ≤ π(N)`. -/
theorem chebyshev_pi_lower {N : ℕ} (hN : 128 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) / Real.log N ≤ (Nat.primeCounting N : ℝ) := by
  have hge := Chebyshev.pi_ge N
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine le_trans ?_ hge
  refine div_le_div_of_nonneg_right ?_ hlog_pos.le
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := log_add_one_le_two_sqrt N
  have hN_r : (128 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_le : 2 * Real.sqrt ((N : ℝ) + 1) ≤ 0.19 * (N : ℝ) := by
    have hsq : (2 * Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ (0.19 * (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have h1 : 0 ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by positivity
    have h2 : 0 ≤ 0.19 * (N : ℝ) := by positivity
    nlinarith
  nlinarith

/-- Explicit Chebyshev upper bound on the prime-counting function `π(N)`:
for all `N ≥ 2`, `π(N) ≤ 5 * N / log N`. -/
theorem chebyshev_pi_upper {N : ℕ} (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ 5 * (N : ℝ) / Real.log N := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hle := Chebyshev.pi_le_log4_mul_div hN_gt1
  rw [Nat.floor_natCast] at hle
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 :=
    Real.log_sqrt (by positivity)
  have hlog4 : Real.log (4 : ℝ) ≤ 1.4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hterm1 : Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) ≤ 2.8 * (N : ℝ) / Real.log N := by
    rw [hlog_sqrt]
    have hrew : Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) = 2 * Real.log 4 * (N : ℝ) / Real.log (N : ℝ) := by
      field_simp
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    nlinarith
  have hterm2 : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log N := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_le : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hcomb : 2.8 * (N : ℝ) / Real.log N + 2 * (N : ℝ) / Real.log N ≤ 5 * (N : ℝ) / Real.log N := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    nlinarith
  linarith

/-- Explicit Chebyshev upper bound on `θ(N)`: `θ(N) ≤ log 4 * N` for all `N : ℕ`. -/
theorem chebyshev_theta_upper (N : ℕ) :
    θ (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
  Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)

/-- Explicit Chebyshev lower bound on `θ(N)`: for all `N ≥ 20000`, `(1 / 2) * N ≤ θ(N)`. -/
theorem chebyshev_theta_lower {N : ℕ} (hN : 20000 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ≤ θ (N : ℝ) := by
  have hN_r : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hpsi_ge : (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) ≤ ψ (N : ℝ) := by
    have h := Chebyshev.psi_ge N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    simpa [hcast] using h
  have hpsi_sub : ψ (N : ℝ) - θ (N : ℝ) ≤ 3 * (Real.log 4 + 4) * Real.sqrt (N : ℝ) := by
    have hbound : ∀ k : ℕ, 2 ≤ k → ψ ((N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt (N : ℝ) := by
      intro k hk
      have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) (by positivity)
      have h2 : (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
        have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact one_div_le_one_div_of_le (by norm_num) hk_r
      have hc_nn : 0 ≤ Real.log 4 + 4 := by
        have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_nn)
    have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (N : ℝ)
    have h2 := hbound 2 (by norm_num)
    have h3 := hbound 3 (by norm_num)
    have h5 := hbound 5 (by norm_num)
    norm_num at h2 h3 h5
    linarith
  have hlog4 : Real.log (4 : ℝ) ≤ 1.4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := log_add_one_le_two_sqrt N
  have hsqrtN1_le : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hsq : (Real.sqrt ((N : ℝ) + 1)) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have h1 : 0 ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_nonneg _
    have h2 : 0 ≤ 2 * Real.sqrt (N : ℝ) := by positivity
    nlinarith
  -- `3 * (1.4 + 4) + 4 = 20.2`, and for `N ≥ 20000`, `20.2 * √N ≤ 0.15 * N`.
  have hsqrt_small : 20.2 * Real.sqrt (N : ℝ) ≤ 0.15 * (N : ℝ) := by
    have hsq : (20.2 * Real.sqrt (N : ℝ)) ^ 2 ≤ (0.15 * (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have h1 : 0 ≤ 20.2 * Real.sqrt (N : ℝ) := by positivity
    have h2 : 0 ≤ 0.15 * (N : ℝ) := by positivity
    nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- Output bit-length lower bound in terms of Chebyshev's `θ(N)`:
for every `N : ℕ`, `θ(N) / log 2 ≤ primeOutputBits N`. -/
lemma theta_div_log2_le_primeOutputBits (N : ℕ) :
    θ (N : ℝ) / Real.log 2 ≤ (primeOutputBits N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos, Chebyshev.theta_eq_sum_primesLE_log]
  unfold primeOutputBits
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hlt_r : (p : ℝ) < (2 : ℝ) ^ (Nat.log 2 p + 1) := by exact_mod_cast hlt
  have hlog := Real.log_le_log hp_pos hlt_r.le
  rw [Real.log_pow] at hlog
  push_cast at hlog ⊢
  exact hlog

/-- **Eq. (1.1) lower bound**: Enumerating all primes `≤ N` in binary requires `Ω(N)` bits:
for all `N ≥ 20000`, `(1 / 2) * N ≤ primeOutputBits N`. -/
theorem primeOutputBits_ge {N : ℕ} (hN : 20000 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ≤ (primeOutputBits N : ℝ) := by
  have htheta := chebyshev_theta_lower hN
  have hbits := theta_div_log2_le_primeOutputBits N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h1 : (1 / 2 : ℝ) * (N : ℝ) ≤ θ (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  exact h1.trans hbits

/-- **Eq. (1.1) upper bound**: Enumerating all primes `≤ N` in binary uses `O(N)` bits:
for all `N ≥ 2`, `primeOutputBits N ≤ 15 * N`. -/
theorem primeOutputBits_le {N : ℕ} (hN : 2 ≤ N) :
    (primeOutputBits N : ℝ) ≤ 15 * (N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hterm : ∀ p ∈ Nat.primesLE N, ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    intro p hp
    have hp_le : p ≤ N := Nat.le_of_mem_primesLE hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
    have hpow : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (Nat.prime_of_mem_primesLE hp).ne_zero
    have hpow_r : (2 : ℝ) ^ Nat.log 2 p ≤ (N : ℝ) := by exact_mod_cast (hpow.trans hp_le)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 p) hpow_r
    rw [Real.log_pow] at hlog
    have hlog_div : (Nat.log 2 p : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog
    push_cast
    have h1 : (Nat.log 2 p : ℝ) ≤ 1.5 * Real.log (N : ℝ) := by
      have : Real.log (N : ℝ) / Real.log 2 ≤ 1.5 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
    have h2 : (1 : ℝ) ≤ 1.5 * Real.log (N : ℝ) := by nlinarith
    linarith
  have hsum : (primeOutputBits N : ℝ) ≤ (Nat.primeCounting N : ℝ) * (3 * Real.log (N : ℝ)) := by
    unfold primeOutputBits
    rw [Nat.cast_sum]
    calc ∑ p ∈ Nat.primesLE N, ((Nat.log 2 p + 1 : ℕ) : ℝ)
        ≤ ∑ _p ∈ Nat.primesLE N, (3 * Real.log (N : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Nat.primesLE N).card : ℝ) * (3 * Real.log (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.primeCounting N : ℝ) * (3 * Real.log (N : ℝ)) := by
          rw [Nat.primesLE_card_eq_primeCounting]
  have hpi := chebyshev_pi_upper hN
  calc (primeOutputBits N : ℝ)
      ≤ (Nat.primeCounting N : ℝ) * (3 * Real.log (N : ℝ)) := hsum
    _ ≤ (5 * (N : ℝ) / Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = 15 * (N : ℝ) := by field_simp; ring

/-- Primorial exponential upper bound in logarithmic form:
`log (primorial N) ≤ log 4 * N` for every `N : ℕ`. -/
theorem log_primorial_le (N : ℕ) :
    Real.log (primorial N : ℝ) ≤ Real.log 4 * (N : ℝ) := by
  have h1 : (primorial N : ℝ) ≤ (4 : ℝ) ^ N := by exact_mod_cast primorial_le_four_pow N
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos N)) h1
  rw [Real.log_pow] at hlog
  linarith

end PrimeMTM
