import PrimeFinTM2.LinearEnumeration.AsymptoticsTargetsAndDecodeXorPerNode
import PrimeFinTM2.GapEnumeration.AsymptoticsConvolutionOverAllSegments

/-!
# Theorem 1: Convolution Context `Thm1ConvCtx` and Per-Node Outer Convolution Budgets

Establishes the uniform Theorem 1 convolution context `Thm1ConvCtx` (independent of recursive
interval `(X, L)`), proves `eventually_thm1ConvCtx`, derives the per-interval parameter & pair-list
bounds for any recursive node `(X, L) = recNodeInterval p s t`, and proves the Theorem 1 per-node
bounds on `mcTimeBudget` (`≤ 10^33 * Cm * (L + N / l1^3)`) and `mcSpaceBudget`
(`≤ 10^20 * Cm * Mp * (N * l2^2 / (K₀ * l1) + N / l1^2)`).
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-- Uniform real-valued context bundling all `N`-level parameter bounds for Theorem 1 compressed
convolution and amortized elimination (independent of recursive node `(s, t)` and interval `(X, L)`). -/
structure Thm1ConvCtx (M : MulSpec) (N : ℕ) (Cm Mp κ' : ℝ) : Prop where
  hN0 : thm1ThresholdN0 ≤ N
  hc2 : Thm2ConvCtx M N Cm Mp κ'
  h150 : (log1 (N : ℝ)) ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4)
  hl2_6_le_k : (log2 (N : ℝ)) ^ 6 ≤ (log1 (N : ℝ)) ^ κ'
  hCm_sub : ∀ k : ℕ, 3 ≤ k →
    (mulTimeBound M k : ℝ) ≤ Cm * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ')
  hCm_all : ∀ k : ℕ,
    (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1)
  hCm_K : ∀ W : ℕ, ∃ K : ℕ,
    (K : ℝ) ≤ Cm * (Real.log ((W : ℝ) + 2) + 2) ∧
    ∀ k ≤ W, mulTimeBound M k ≤ K * (k + 1)
  hguard : thm1FastGuard N (computeSieveParams N) = true
  hK4 : 4 ≤ (computeSieveParams N).K
  hK_hi : ((computeSieveParams N).K : ℝ) ≤ log1 (N : ℝ) / (7 * (log2 (N : ℝ)) ^ 6)
  hK_mul_rho : ((computeSieveParams N).K : ℝ) *
      (PrimeMTM.rho (computeSieveParams N).W1 : ℝ) * ((computeSieveParams N).R1 : ℝ) ^ 6 ≤
      ((computeSieveParams N).W1 : ℝ)
  hn'_lo : (N : ℝ) < (thm1NPrime (computeSieveParams N) : ℝ)
  hn'_hi : (thm1NPrime (computeSieveParams N) : ℝ) ≤ 2 * (N : ℝ)
  hL0_lo : (N : ℝ) / ((computeSieveParams N).K : ℝ) ≤ ((computeSieveParams N).L0 : ℝ)
  hL0_hi : ((computeSieveParams N).L0 : ℝ) ≤ 2 * (N : ℝ) / ((computeSieveParams N).K : ℝ)
  hbitN_hi : (thm1ConvBitN (computeSieveParams N) : ℝ) ≤ 4 * log1 (N : ℝ)
  hW_hi : (thm1WorkW (computeSieveParams N) : ℝ) ≤ 4000 * log1 (N : ℝ)
  hB3_hi : (thm1ConvB3 (computeSieveParams N) : ℝ) ≤ 300 * log1 (N : ℝ)
  hTmW_hi : (mulTimeBound M (6000 * thm1WorkW (computeSieveParams N)) : ℝ) ≤
    10 ^ 9 * Cm * log1 (N : ℝ) * log2 (N : ℝ)
  hTmS2_hi : (mulTimeBound M (2 * (computeSieveParams N).Q * thm1ConvB3 (computeSieveParams N)) : ℝ) ≤
    10 ^ 5 * Cm * ((computeSieveParams N).Q : ℝ) * (thm1ConvB3 (computeSieveParams N) : ℝ) *
      log2 (N : ℝ) * log3 (N : ℝ)
  hDyMulT_hi : (dyadicMaxLevelMulTime M (computeSieveParams N).Q (thm1NearE (computeSieveParams N))
      (thm1ConvB3 (computeSieveParams N)) : ℝ) ≤
    10 ^ 5 * Cm * ((2 ^ thm1NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) *
      (thm1ConvB3 (computeSieveParams N) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)
  hDyMulS_hi : (dyadicMaxLevelMulSpace M (computeSieveParams N).Q (thm1NearE (computeSieveParams N))
      (thm1ConvB3 (computeSieveParams N)) : ℝ) ≤
    10 ^ 5 * Cm * Mp * ((2 ^ thm1NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) *
      (thm1ConvB3 (computeSieveParams N) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)
  hHP_hi : ((genHigherPowerTriples (thm1NPrime (computeSieveParams N))).length : ℝ) ≤
    24 * (N : ℝ) ^ ((1 : ℝ) / 2) * log1 (N : ℝ)
  hWset_hi : (((Finset.Icc 1 (2 * thm1NPrime (computeSieveParams N))).filter
      (fun m => 2 ^ (computeSieveParams N).R4 ≤ (computeSieveParams N).W1 * PrimeMTM.tau m)).card : ℝ) ≤
    (N : ℝ) / (log1 (N : ℝ)) ^ 150

section Thm1ConvAIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

set_option maxHeartbeats 1200000 in
/-- Eventually for large `N`, `Thm1ConvCtx M N Cm Mp κ'` holds. -/
lemma eventually_thm1ConvCtx
    {κ : ℝ} (hκ : 0 < κ) {M : MulSpec}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ Cm Mp κ' : ℝ, 1 ≤ Cm ∧ 1 ≤ Mp ∧ 0 < κ' ∧ κ' ≤ 1 / 2 ∧
      ∀ᶠ N : ℕ in atTop, Thm1ConvCtx M N Cm Mp κ' := by
  obtain ⟨Cm2, Mp, κ', hCm2_1, hMp1, hκ'_pos, hκ'_le, hc2_ev⟩ := eventually_thm2ConvCtx hκ hM
  set κ0 := min κ κ'
  have hκ0_pos : 0 < κ0 := lt_min hκ hκ'_pos
  have hκ0_le : κ0 ≤ 1 / 2 := le_trans (min_le_right _ _) hκ'_le
  have hκ0_le_κ : κ0 ≤ κ := min_le_left _ _
  have hκ0_le_κ' : κ0 ≤ κ' := min_le_right _ _
  have hM0 : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0)) := by
    refine hM.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 4] with k hk4
    have hlog1 : 1 ≤ Real.log (k : ℝ) := by
      have : Real.exp 1 ≤ (k : ℝ) := by
        have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
        linarith only [h3, Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) this
    have hpow := Real.rpow_le_rpow_of_exponent_le hlog1 (show 1 - κ ≤ 1 - κ0 by linarith)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (by linarith) _)),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)
  obtain ⟨Cm0, hCm0_1, hMul_k, hMul_all, hMul_K⟩ := mulTimeBound_global_bounds M hκ0_pos hM0
  set Cm := max Cm2 Cm0
  have hCm1 : 1 ≤ Cm := le_trans hCm2_1 (le_max_left _ _)
  have hCm_ge2 : Cm2 ≤ Cm := le_max_left _ _
  have hCm_ge0 : Cm0 ≤ Cm := le_max_right _ _
  have hCm_nn : 0 ≤ Cm := by linarith
  have hMp_nn : 0 ≤ Mp := by linarith
  have hSub : ∀ k : ℕ, 3 ≤ k → (mulTimeBound M k : ℝ) ≤ Cm * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0) := by
    intro k hk
    have h1 := hMul_k k hk
    have hnn : 0 ≤ (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0) :=
      mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) _)
    have hm := mul_le_mul_of_nonneg_right hCm_ge0 hnn
    linarith only [h1, hm, show Cm0 * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0)) = Cm0 * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0) by ring,
      show Cm * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0)) = Cm * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ0) by ring]
  have hAll : ∀ k : ℕ, (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) := by
    intro k
    have h1 := hMul_all k
    have hnn : 0 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) :=
      mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by norm_num))
    have hm := mul_le_mul_of_nonneg_right hCm_ge0 hnn
    linarith only [h1, hm, show Cm0 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1)) = Cm0 * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) by ring,
      show Cm * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1)) = Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) by ring]
  have hKfn : ∀ W : ℕ, ∃ K : ℕ, (K : ℝ) ≤ Cm * (Real.log ((W : ℝ) + 2) + 2) ∧ ∀ k ≤ W, mulTimeBound M k ≤ K * (k + 1) := by
    intro W
    obtain ⟨K, hK1, hK2⟩ := hMul_K W
    have hnn : 0 ≤ Real.log ((W : ℝ) + 2) + 2 :=
      add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) W])) (by norm_num)
    exact ⟨K, le_trans hK1 (mul_le_mul_of_nonneg_right hCm_ge0 hnn), hK2⟩
  have hl2_6_ev : ∀ᶠ N : ℕ in atTop, (log2 (N : ℝ)) ^ 6 ≤ (log1 (N : ℝ)) ^ κ0 := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (κ0 / 6)) :=
      isLittleO_log_rpow_atTop (by positivity)
    filter_upwards [tendsto_natCast_log1.eventually (hlo.bound zero_lt_one),
      tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 1)] with N hb hl1 hl2
    have hl1_pos : 0 < log1 (N : ℝ) := by linarith
    have hl2_nn : 0 ≤ log2 (N : ℝ) := by linarith
    change ‖log2 (N : ℝ)‖ ≤ 1 * ‖(log1 (N : ℝ)) ^ (κ0 / 6)‖ at hb
    rw [one_mul, Real.norm_of_nonneg hl2_nn, Real.norm_of_nonneg (Real.rpow_nonneg hl1_pos.le _)] at hb
    calc (log2 (N : ℝ)) ^ 6 ≤ ((log1 (N : ℝ)) ^ (κ0 / 6)) ^ 6 := pow_le_pow_left₀ hl2_nn hb 6
      _ = (log1 (N : ℝ)) ^ ((κ0 / 6) * (6 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hl1_pos.le]
      _ = (log1 (N : ℝ)) ^ κ0 := by congr 1; push_cast; ring
  refine ⟨Cm, Mp, κ0, hCm1, hMp1, hκ0_pos, hκ0_le, ?_⟩
  filter_upwards [eventually_ge_atTop thm1ThresholdN0, hc2_ev, eventually_log1_pow_le_rpow14 150 (by decide), hl2_6_ev]
    with N hN0 c2_raw h150 hl2_6
  -- Lift `c2_raw : Thm2ConvCtx M N Cm2 Mp κ'` to `(Cm, Mp, κ0)`:
  have c2 : Thm2ConvCtx M N Cm Mp κ0 := by
    have hl1_ge1 : (1 : ℝ) ≤ log1 (N : ℝ) := by linarith only [c2_raw.hl1]
    have hpow_mono : (log1 (N : ℝ)) ^ (1 - κ') ≤ (log1 (N : ℝ)) ^ (1 - κ0) :=
      Real.rpow_le_rpow_of_exponent_le hl1_ge1 (by linarith)
    refine ⟨c2_raw.hN, c2_raw.hl1, c2_raw.hl2, c2_raw.hl3, c2_raw.hl2_le_l1, c2_raw.hl3_le_l2,
      hCm1, hMp1, c2_raw.hMp_ge, hκ0_pos, hκ0_le, c2_raw.h150, c2_raw.hguard, c2_raw.hn_lo, c2_raw.hn_hi,
      c2_raw.hR1_lo, c2_raw.hR1_hi, c2_raw.hR2_hi, c2_raw.hR3_hi, c2_raw.hR4_hi, c2_raw.hB1_hi,
      c2_raw.hB2_lo, c2_raw.hB2_hi, c2_raw.hW1_lo, c2_raw.hW1_hi, c2_raw.hW3_lo, c2_raw.hW3_hi,
      c2_raw.hW3_N, c2_raw.hL1_hi, c2_raw.hW_hi, c2_raw.he_hi, c2_raw.h2e_lo, c2_raw.h2e_hi,
      c2_raw.hrho3, c2_raw.hB3_hi, c2_raw.hB3_near_hi, c2_raw.hS_hi, c2_raw.hS_near_hi,
      c2_raw.hJ_hi, c2_raw.hJ_near_hi, c2_raw.hL2_hi, c2_raw.hChMax_hi,
      le_trans c2_raw.hTmW_hi (by
        have hnn : 0 ≤ log1 (N : ℝ) * log2 (N : ℝ) := by have := c2_raw.hl1; have := c2_raw.hl2; positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_ge2 (by norm_num : (0 : ℝ) ≤ 10 ^ 9)) hnn
        linarith only [hm, show 10 ^ 9 * Cm2 * (log1 (N : ℝ) * log2 (N : ℝ)) = 10 ^ 9 * Cm2 * log1 (N : ℝ) * log2 (N : ℝ) by ring,
          show 10 ^ 9 * Cm * (log1 (N : ℝ) * log2 (N : ℝ)) = 10 ^ 9 * Cm * log1 (N : ℝ) * log2 (N : ℝ) by ring]),
      le_trans c2_raw.hTmS2_hi (by
        have hnn : 0 ≤ ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) := by
          have := c2_raw.hl2; have := c2_raw.hl3; positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_ge2 (by norm_num : (0 : ℝ) ≤ 10 ^ 5)) hnn
        linarith only [hm, show 10 ^ 5 * Cm2 * (((computeSieveParams N).Q : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)) =
            10 ^ 5 * Cm2 * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) by ring,
          show 10 ^ 5 * Cm * (((computeSieveParams N).Q : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)) =
            10 ^ 5 * Cm * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) by ring]),
      le_trans c2_raw.hTmS1_hi (by
        have hCm2_nn : 0 ≤ Cm2 := by linarith only [hCm2_1]
        have h1 := mul_le_mul_of_nonneg_left hpow_mono (show 0 ≤ 20 * Cm2 * (cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) by positivity)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_ge2 (by norm_num : (0 : ℝ) ≤ 20))
          (show 0 ≤ (cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0) by
            have := c2_raw.hl1; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg (by linarith) _))
        linarith only [h1, h2, show 20 * Cm2 * ((cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0)) =
            20 * Cm2 * (cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0) by ring,
          show 20 * Cm * ((cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0)) =
            20 * Cm * (cpJ (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2OuterConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0) by ring]),
      le_trans c2_raw.hTmS1_near_hi (by
        have hCm2_nn : 0 ≤ Cm2 := by linarith only [hCm2_1]
        have h1 := mul_le_mul_of_nonneg_left hpow_mono (show 0 ≤ 20 * Cm2 * (cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) by positivity)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_ge2 (by norm_num : (0 : ℝ) ≤ 20))
          (show 0 ≤ (cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0) by
            have := c2_raw.hl1; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg (by linarith) _))
        linarith only [h1, h2, show 20 * Cm2 * ((cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0)) =
            20 * Cm2 * (cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0) by ring,
          show 20 * Cm * ((cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0)) =
            20 * Cm * (cpJ (thm2NearConvParams (computeSieveParams N)) : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * (log1 (N : ℝ)) ^ (1 - κ0) by ring]),
      le_trans c2_raw.hDyMulT_hi (by
        have hnn : 0 ≤ ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) *
            (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) := by
          have := c2_raw.hl2; have := c2_raw.hl3; positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_ge2 (by norm_num : (0 : ℝ) ≤ 10 ^ 5)) hnn
        linarith only [hm, show 10 ^ 5 * Cm2 * (((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)) =
            10 ^ 5 * Cm2 * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) by ring,
          show 10 ^ 5 * Cm * (((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)) =
            10 ^ 5 * Cm * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) by ring]),
      le_trans c2_raw.hDyMulS_hi (by
        have hnn : 0 ≤ Mp * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) *
            (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) := by
          have := c2_raw.hl2; have := c2_raw.hl3; positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm_ge2 (by norm_num : (0 : ℝ) ≤ 10 ^ 5)) hnn
        linarith only [hm, show 10 ^ 5 * Cm2 * (Mp * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)) =
            10 ^ 5 * Cm2 * Mp * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) by ring,
          show 10 ^ 5 * Cm * (Mp * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ)) =
            10 ^ 5 * Cm * Mp * ((2 ^ thm2NearE (computeSieveParams N) : ℕ) : ℝ) * ((computeSieveParams N).Q : ℝ) * (cpB3 (thm2NearConvParams (computeSieveParams N)) : ℝ) * log2 (N : ℝ) * log3 (N : ℝ) by ring]),
      c2_raw.hHP_hi, c2_raw.hWset_hi⟩
  have hbas := thm1ThresholdN0_spec hN0; dsimp only at hbas
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hN := c2.hN; have hl1 := c2.hl1; have hl2 := c2.hl2; have hl3 := c2.hl3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hl3_pos : 0 < l3 := by linarith
  have hguard := hbas.2.2.2.2.1
  have hK4 := hbas.2.2.2.2.2.1
  have hK_hi := hbas.2.2.2.2.2.2.1
  have hn'_lo := hbas.2.2.2.2.2.2.2.2.1
  have hn'_hi := hbas.2.2.2.2.2.2.2.2.2.1
  have hL0_lo := hbas.2.2.2.2.2.2.2.2.2.2.1
  have hL0_hi := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hN1_hi := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbitN_hi := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_hi := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg := (thm1FastGuard_eq_true_iff N p).mp hguard
  have hW1_ge1 : 1 ≤ p.W1 := hg.2.2.2.2.2.2.2.1
  have hW3_ge1 : 1 ≤ p.W3 := hg.2.2.2.2.2.2.2.2.2.1
  have hQ_ge1 : 1 ≤ p.Q := hg.2.2.2.2.2.2.2.2.2.2.1
  have hQW1_eq : p.Q * p.W1 = p.W3 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB2R4_le : p.B2 * p.R4 ≤ p.N1hat :=
    hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast hW1_ge1
  have hK_mul_rho : (p.K : ℝ) * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6 ≤ (p.W1 : ℝ) := by
    have hKdef : p.K = max 1 (p.W1 / (p.rhoW1 * p.R1 ^ 6)) := computeSieveParams_K_eq N
    have hrho_eq : p.rhoW1 = PrimeMTM.rho p.W1 := computeSieveParams_rhoW1_eq N
    have hKeq : p.K = p.W1 / (p.rhoW1 * p.R1 ^ 6) := by
      have : ¬ p.W1 / (p.rhoW1 * p.R1 ^ 6) ≤ 1 := by intro hle; rw [hKdef, max_eq_left hle] at hK4; omega
      rw [hKdef, max_eq_right (by omega)]
    have hnat : p.K * (PrimeMTM.rho p.W1 * p.R1 ^ 6) ≤ p.W1 := by
      rw [hKeq, ← hrho_eq]; exact Nat.div_mul_le_self _ _
    have hcast : (p.K : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (p.W1 : ℝ) := by exact_mod_cast hnat
    linarith only [hcast]
  have hB3_hi : (thm1ConvB3 p : ℝ) ≤ 300 * l1 := by
    have hB2R4 : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by exact_mod_cast hB2R4_le
    have hdef : thm1ConvB3 p = 2 * (12 * thm1ConvBitN p + 2 * p.B2 * p.R4 + 80) + 20 * thm1ConvBitN p + 4 * p.B2 * p.R4 + 100 := rfl
    have hcast : (thm1ConvB3 p : ℝ) = 44 * (thm1ConvBitN p : ℝ) + 8 * ((p.B2 : ℝ) * (p.R4 : ℝ)) + 260 := by
      rw [hdef]; push_cast; ring
    linarith only [hcast, hbitN_hi, hB2R4, hN1_hi, hl1]
  have hTmW_hi : (mulTimeBound M (6000 * thm1WorkW p) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := by
    have ha := hAll (6000 * thm1WorkW p)
    have h1 : ((6000 * thm1WorkW p : ℕ) : ℝ) + 1 ≤ 2.5 * 10 ^ 7 * l1 := by push_cast; linarith only [hW_hi, hl1]
    have hlog : Real.log (((6000 * thm1WorkW p : ℕ) : ℝ) + 2) + 1 ≤ 20 * l2 := by
      have h2 : ((6000 * thm1WorkW p : ℕ) : ℝ) + 2 ≤ l1 ^ 3 := by
        have hsq : (2.6 * 10 ^ 7 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hcb : (2.6 * 10 ^ 7 : ℝ) * l1 ≤ l1 ^ 3 := by nlinarith only [hsq, hl1_pos]
        push_cast at h1 ⊢; linarith only [h1, hcb, hl1]
      have h3 : Real.log (((6000 * thm1WorkW p : ℕ) : ℝ) + 2) ≤ 3 * l2 := by
        calc Real.log (((6000 * thm1WorkW p : ℕ) : ℝ) + 2) ≤ Real.log (l1 ^ 3) := Real.log_le_log (by positivity) h2
          _ = 3 * l2 := by rw [Real.log_pow]; dsimp only [l2, log2, l1, log1]; push_cast; ring
      linarith only [h3, hl2]
    have hlog_nn : 0 ≤ Real.log (((6000 * thm1WorkW p : ℕ) : ℝ) + 2) + 1 :=
      add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (6000 * thm1WorkW p)])) (by norm_num)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm_nn) hlog hlog_nn (mul_nonneg hCm_nn (by linarith only [hl1_pos]))
    have hnn : 0 ≤ Cm * l1 * l2 := mul_nonneg (mul_nonneg hCm_nn hl1_pos.le) hl2_pos.le
    linarith only [ha, hprod, hnn, show Cm * (2.5 * 10 ^ 7 * l1) * (20 * l2) = 5 * 10 ^ 8 * Cm * l1 * l2 by ring]
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have : p.Q ≤ p.W3 := by rw [← hQW1_eq]; exact Nat.le_mul_of_pos_right p.Q hW1_ge1
    exact_mod_cast this
  have hTmS2_hi : (mulTimeBound M (2 * p.Q * thm1ConvB3 p) : ℝ) ≤
      10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
    have hB3_ge : 100 ≤ thm1ConvB3 p := by unfold thm1ConvB3; omega
    have hge3 : 3 ≤ 2 * p.Q * thm1ConvB3 p := by nlinarith only [hQ_ge1, hB3_ge]
    have ha := hSub (2 * p.Q * thm1ConvB3 p) hge3
    have hlog : Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) ≤ 50 * l2 * l3 := by
      have h1 : ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) ≤ Real.exp (45 * l2 * l3) * (600 * l1) := by
        push_cast
        have := mul_le_mul (le_trans hQ_le_W3 c2.hW3_hi) hB3_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
        linarith only [this, show 2 * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) = 2 * ((p.Q : ℝ) * (thm1ConvB3 p : ℝ)) by ring,
          show Real.exp (45 * l2 * l3) * (600 * l1) = 2 * (Real.exp (45 * l2 * l3) * (300 * l1)) by ring]
      calc Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) ≤ Real.log (Real.exp (45 * l2 * l3) * (600 * l1)) :=
            Real.log_le_log (by positivity) h1
        _ = 45 * l2 * l3 + (Real.log 600 + l2) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul (by norm_num) hl1_pos.ne']; rfl
        _ ≤ 50 * l2 * l3 := by
            have h600 : Real.log 600 ≤ 600 := by
              have h := Real.add_one_le_exp (Real.log 600); rw [Real.exp_log (by norm_num)] at h; linarith only [h]
            nlinarith only [h600, hl2, hl3]
    have hlog_pow : (Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ)) ^ (1 - κ0) ≤ 50 * l2 * l3 := by
      have hge1 : 1 ≤ Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) := by
        have h3 : Real.exp 1 ≤ ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) := by
          have h3' : (3 : ℝ) ≤ ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) := by exact_mod_cast hge3
          linarith only [h3', Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
      calc (Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ)) ^ (1 - κ0)
          ≤ (Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hκ0_pos])
        _ = Real.log ((2 * p.Q * thm1ConvB3 p : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ 50 * l2 * l3 := hlog
    have hprod := mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg hCm_nn (Nat.cast_nonneg (2 * p.Q * thm1ConvB3 p)))
    push_cast at hprod ha
    have hnn : 0 ≤ Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hl2_pos.le) hl3_pos.le
    linarith only [ha, hprod, hnn,
      show Cm * (2 * (p.Q : ℝ) * (thm1ConvB3 p : ℝ)) * (50 * l2 * l3) = 100 * (Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3) by ring,
      show 10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 = 10 ^ 5 * (Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3) by ring]
  have hDyMul_each : ∀ ℓ ∈ Finset.range (thm1NearE p),
      (((2 ^ ℓ * mulTimeBound M (8 * p.Q * 2 ^ (thm1NearE p - 1 - ℓ) * thm1ConvB3 p) : ℕ) : ℝ)) ≤
        10 ^ 5 * Cm * ((2 ^ thm1NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 ∧
      ((mulTimeBound M (8 * p.Q * 2 ^ (thm1NearE p - 1 - ℓ) * thm1ConvB3 p) * maxPushCount M.tm : ℕ) : ℝ) ≤
        10 ^ 5 * Cm * Mp * ((2 ^ thm1NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
    intro ℓ hℓ
    have hℓ_lt : ℓ < thm1NearE p := Finset.mem_range.mp hℓ
    set k := 8 * p.Q * 2 ^ (thm1NearE p - 1 - ℓ) * thm1ConvB3 p
    have hge3 : 3 ≤ k := by
      have hB3_100 : 100 ≤ thm1ConvB3 p := by unfold thm1ConvB3; omega
      have h1 : 1 ≤ p.Q * 2 ^ (thm1NearE p - 1 - ℓ) := Nat.mul_pos hQ_ge1 Nat.one_le_two_pow
      dsimp only [k]; nlinarith only [h1, hB3_100]
    have ha := hSub k hge3
    have hpow_le : 2 ^ (thm1NearE p - 1 - ℓ) ≤ 2 ^ thm1NearE p := Nat.pow_le_pow_right (by decide) (by omega)
    have hlog : Real.log (k : ℝ) ≤ 100 * l2 * l3 := by
      have h1 : (k : ℝ) ≤ Real.exp (45 * l2 * l3) * (10 ^ 12 * l1 ^ 11) := by
        have hh_l1 : ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
          have hrew : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
          have h2e : ((2 ^ thm1NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 := c2.h2e_hi
          linarith only [h2e, hrew, pow_nonneg hl1_pos.le 10]
        have hpR : ((2 ^ (thm1NearE p - 1 - ℓ) : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := le_trans (by exact_mod_cast hpow_le) hh_l1
        have h1' := mul_le_mul (le_trans hQ_le_W3 c2.hW3_hi) hpR (Nat.cast_nonneg _) (Real.exp_pos _).le
        have h2' := mul_le_mul h1' hB3_hi (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (pow_nonneg hl1_pos.le 10)))
        have hkR : (k : ℝ) = 8 * ((p.Q : ℝ) * ((2 ^ (thm1NearE p - 1 - ℓ) : ℕ) : ℝ) * (thm1ConvB3 p : ℝ)) := by
          dsimp only [k]; push_cast; ring
        rw [hkR]
        have hnn : 0 ≤ Real.exp (45 * l2 * l3) * l1 ^ 11 := mul_nonneg (Real.exp_pos _).le (pow_nonneg hl1_pos.le 11)
        linarith only [h2', hnn,
          show 8 * (Real.exp (45 * l2 * l3) * (10 ^ 7 * l1 ^ 10) * (300 * l1)) = 2.4 * 10 ^ 10 * (Real.exp (45 * l2 * l3) * l1 ^ 11) by ring,
          show Real.exp (45 * l2 * l3) * (10 ^ 12 * l1 ^ 11) = 10 ^ 12 * (Real.exp (45 * l2 * l3) * l1 ^ 11) by ring]
      calc Real.log (k : ℝ) ≤ Real.log (Real.exp (45 * l2 * l3) * (10 ^ 12 * l1 ^ 11)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) h1
        _ = 45 * l2 * l3 + (12 * Real.log 10 + 11 * l2) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (mul_ne_zero (by positivity) (pow_ne_zero 11 hl1_pos.ne')),
              Real.log_exp, Real.log_mul (by positivity) (pow_ne_zero 11 hl1_pos.ne'), Real.log_pow, Real.log_pow]
            dsimp only [l2, log2, l1, log1]; push_cast; ring
        _ ≤ 100 * l2 * l3 := by
            have hlog10 : Real.log 10 ≤ 4 := by
              have h10 : (10 : ℝ) ≤ Real.exp 4 := by
                have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
                have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
                rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
              calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h10
                _ = 4 := Real.log_exp 4
            nlinarith only [hlog10, hl2, hl3]
    have hlog_pow : (Real.log (k : ℝ)) ^ (1 - κ0) ≤ 100 * l2 * l3 := by
      have hge1 : 1 ≤ Real.log (k : ℝ) := by
        have h3 : Real.exp 1 ≤ (k : ℝ) := by
          have h3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge3
          linarith only [h3', Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
      calc (Real.log (k : ℝ)) ^ (1 - κ0) ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hκ0_pos])
        _ = Real.log (k : ℝ) := Real.rpow_one _
        _ ≤ 100 * l2 * l3 := hlog
    have hmul_k : (mulTimeBound M k : ℝ) ≤ 100 * Cm * (k : ℝ) * l2 * l3 := by
      have hm := mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg hCm_nn (Nat.cast_nonneg k))
      linarith only [ha, hm, show Cm * (k : ℝ) * (100 * l2 * l3) = 100 * Cm * (k : ℝ) * l2 * l3 by ring]
    have hpow_prod : 2 ^ ℓ * 2 ^ (thm1NearE p - 1 - ℓ) ≤ 2 ^ thm1NearE p := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hmul_k (Nat.cast_nonneg (2 ^ ℓ))
      have hrew : ((2 ^ ℓ : ℕ) : ℝ) * (100 * Cm * (k : ℝ) * l2 * l3) =
          800 * Cm * (((2 ^ ℓ * 2 ^ (thm1NearE p - 1 - ℓ) : ℕ) : ℝ)) * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
        dsimp only [k]; push_cast; ring
      have hpp : ((2 ^ ℓ * 2 ^ (thm1NearE p - 1 - ℓ) : ℕ) : ℝ) ≤ ((2 ^ thm1NearE p : ℕ) : ℝ) := by exact_mod_cast hpow_prod
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp (show 0 ≤ 800 * Cm by positivity))
        (show 0 ≤ (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by positivity)
      have hnn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg (2 ^ thm1NearE p)))
        (Nat.cast_nonneg p.Q)) (Nat.cast_nonneg (thm1ConvB3 p))) hl2_pos.le) hl3_pos.le
      rw [Nat.cast_mul]; linarith only [h1, hrew, h2, hnn]
    · have h1 := mul_le_mul hmul_k c2.hMp_ge (Nat.cast_nonneg _) (by positivity)
      have hrew : 100 * Cm * (k : ℝ) * l2 * l3 * Mp =
          800 * Cm * Mp * ((2 ^ (thm1NearE p - 1 - ℓ) : ℕ) : ℝ) * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
        dsimp only [k]; push_cast; ring
      have hpp : ((2 ^ (thm1NearE p - 1 - ℓ) : ℕ) : ℝ) ≤ ((2 ^ thm1NearE p : ℕ) : ℝ) := by exact_mod_cast hpow_le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp (show 0 ≤ 800 * Cm * Mp by positivity))
        (show 0 ≤ (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by positivity)
      have hnn := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm_nn hMp_nn)
        (Nat.cast_nonneg (2 ^ thm1NearE p))) (Nat.cast_nonneg p.Q)) (Nat.cast_nonneg (thm1ConvB3 p))) hl2_pos.le) hl3_pos.le
      rw [Nat.cast_mul]; linarith only [h1, hrew, h2, hnn]
  have hDyMulT_hi : (dyadicMaxLevelMulTime M p.Q (thm1NearE p) (thm1ConvB3 p) : ℝ) ≤
      10 ^ 5 * Cm * ((2 ^ thm1NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
    unfold dyadicMaxLevelMulTime
    by_cases hne : (Finset.range (thm1NearE p)).Nonempty
    · obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (thm1NearE p)) hne
        (fun ℓ => 2 ^ ℓ * mulTimeBound M (8 * p.Q * 2 ^ (thm1NearE p - 1 - ℓ) * thm1ConvB3 p))
      rw [hmax]; exact (hDyMul_each ℓ hℓ).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp; positivity
  have hDyMulS_hi : (dyadicMaxLevelMulSpace M p.Q (thm1NearE p) (thm1ConvB3 p) : ℝ) ≤
      10 ^ 5 * Cm * Mp * ((2 ^ thm1NearE p : ℕ) : ℝ) * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
    unfold dyadicMaxLevelMulSpace
    by_cases hne : (Finset.range (thm1NearE p)).Nonempty
    · obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (thm1NearE p)) hne
        (fun ℓ => mulTimeBound M (8 * p.Q * 2 ^ (thm1NearE p - 1 - ℓ) * thm1ConvB3 p) * maxPushCount M.tm)
      rw [hmax]; exact (hDyMul_each ℓ hℓ).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp; positivity
  have hHP_hi : ((genHigherPowerTriples (thm1NPrime p)).length : ℝ) ≤ 24 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
    have h1 := genHigherPowerTriples_length_le (thm1NPrime p)
    have hsq : (Nat.sqrt (thm1NPrime p) : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ha := natSqrt_cast_le_realSqrt (thm1NPrime p)
      have hb := Real.sqrt_le_sqrt hn'_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at hb
      have hsq2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
      have hN12 : (30 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h900 := Real.sqrt_le_sqrt (show (900 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 900 ≤ N by omega))
        rw [show Real.sqrt 900 = 30 by rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_eq_rpow] at h900
        exact h900
      have hmul := mul_le_mul_of_nonneg_right hsq2 (by linarith only [hN12] : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
      linarith only [ha, hb, hmul, hN12]
    have hN2 : ((Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) + 8 : ℕ) : ℝ) ≤ l1 := by
      have h1' := natLog2_le_two_mul_log_add (x := Nat.log 2 (thm1NPrime p + 2) + 2)
      have h2' := natLog2_le_two_mul_log_add (x := thm1NPrime p + 2)
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlogN2 : Real.log ((N : ℝ) ^ 2) = 2 * l1 := by rw [Real.log_pow]; dsimp only [l1, log1]; push_cast; ring
      have h3' : ((Nat.log 2 (thm1NPrime p + 2) + 2 : ℕ) : ℝ) + 2 ≤ 4 * l1 + 4 := by
        have h4 : Real.log (((thm1NPrime p + 2 : ℕ) : ℝ) + 2) ≤ 2 * l1 := by
          have ha : ((thm1NPrime p + 2 : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith only [hn'_hi, hN1000]
          have hb := Real.log_le_log (by positivity) ha
          rw [hlogN2] at hb; exact hb
        have h2'' : (Nat.log 2 (thm1NPrime p + 2) : ℝ) ≤ 2 * Real.log (((thm1NPrime p + 2 : ℕ) : ℝ) + 2) :=
          le_trans (Nat.cast_le.mpr (Nat.log_mono_right (b := 2) (Nat.le_succ _))) h2'
        push_cast; linarith only [h2'', h4]
      have hlog2 : Real.log (((Nat.log 2 (thm1NPrime p + 2) + 2 : ℕ) : ℝ) + 2) ≤ Real.log (5 * l1) :=
        Real.log_le_log (by positivity) (by linarith only [h3', hl1])
      have h5l1 : Real.log (5 * l1) ≤ 3 + l2 := by
        rw [Real.log_mul (by norm_num) hl1_pos.ne']
        have hlog5 : Real.log 5 ≤ 3 := by
          have h5e : (5 : ℝ) ≤ Real.exp 3 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
            rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith only [h3]
          calc Real.log 5 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h5e
            _ = 3 := Real.log_exp 3
        change Real.log 5 + l2 ≤ 3 + l2
        linarith only [hlog5]
      have hcast : ((Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) + 8 : ℕ) : ℝ) =
          (Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) : ℝ) + 8 := by push_cast; ring
      have h1'' : (Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) : ℝ) ≤
          2 * Real.log (((Nat.log 2 (thm1NPrime p + 2) + 2 : ℕ) : ℝ) + 2) :=
        le_trans (Nat.cast_le.mpr (Nat.log_mono_right (b := 2) (Nat.le_succ _))) h1'
      have hl2_quarter : l2 ≤ l1 / 4 := by
        have hlog16 : Real.log 16 ≤ 4 := by
          have h16 : (16 : ℝ) ≤ Real.exp 4 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
            rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
          calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h16
            _ = 4 := Real.log_exp 4
        have hdiv : l2 = Real.log (l1 / 16) + Real.log 16 := by
          have heq : l1 = (l1 / 16) * 16 := by ring
          change Real.log l1 = Real.log (l1 / 16) + Real.log 16
          conv_lhs => rw [heq]
          rw [Real.log_mul (by linarith only [hl1]) (by norm_num)]
        have hle := Real.log_le_sub_one_of_pos (show 0 < l1 / 16 by linarith only [hl1])
        linarith only [hdiv, hle, hlog16, hl1]
      rw [hcast]; linarith only [h1'', hlog2, h5l1, hl2_quarter, hl1]
    have hcast : ((genHigherPowerTriples (thm1NPrime p)).length : ℝ) ≤
        12 * ((Nat.sqrt (thm1NPrime p) : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) + 8 : ℕ) : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr h1
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 12)) hN2 (Nat.cast_nonneg _) (by positivity)
    linarith only [hcast, hprod, show 12 * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * l1 = 24 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 by ring]
  have hWset_hi : (((Finset.Icc 1 (2 * thm1NPrime p)).filter (fun m => 2 ^ p.R4 ≤ p.W1 * PrimeMTM.tau m)).card : ℝ) ≤
      (N : ℝ) / l1 ^ 150 := by
    have hN_lt_n' : N < thm1NPrime p := by exact_mod_cast hn'_lo
    have hmk := tau_overflow_witness_card_le_real (N := 2 * thm1NPrime p) (W1 := p.W1) (R4 := p.R4) (by omega) hW1_ge1
    have h2n_le : ((2 * thm1NPrime p : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by push_cast; linarith only [hn'_hi]
    have hlog2n : Real.log ((2 * thm1NPrime p : ℕ) : ℝ) + 1 ≤ 2 * l1 := by
      have h2' : Real.log ((2 * thm1NPrime p : ℕ) : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < 2 * thm1NPrime p by omega)) h2n_le
      have h4N : Real.log (4 * (N : ℝ)) = Real.log 4 + l1 := by rw [Real.log_mul (by norm_num) hN_pos.ne']; rfl
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h4e : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
          rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
        calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
          _ = 2 := Real.log_exp 2
      linarith only [h2', h4N, hlog4, hl1]
    have hR4_lo : 142 * l2 ≤ (p.R4 : ℝ) := by
      have hdef : p.R4 = (3 * cParam + 22) * p.R1 := computeSieveParams_R4_eq N
      have hR1_ge_l2 : l2 ≤ (p.R1 : ℝ) := by
        have hN1_ge : l1 ≤ (p.N1hat : ℝ) := computeSieveParams_N1hat_ge_log1 (by omega : 1 ≤ N)
        have hN1_pos : 1 ≤ p.N1hat := by exact_mod_cast (by linarith only [hN1_ge, hl1] : (1 : ℝ) ≤ (p.N1hat : ℝ))
        have hN2_ge : Real.log (p.N1hat : ℝ) ≤ (p.N2hat : ℝ) := computeSieveParams_N2hat_ge_log hN1_pos
        have hl2_le : l2 ≤ Real.log (p.N1hat : ℝ) := Real.log_le_log hl1_pos hN1_ge
        have hN2_le_R1 : (p.N2hat : ℝ) ≤ (p.R1 : ℝ) := by exact_mod_cast computeSieveParams_N2hat_le_R1 N
        linarith only [hl2_le, hN2_ge, hN2_le_R1]
      have hc142 : 3 * cParam + 22 = 142 := by decide
      rw [hdef, hc142]; push_cast; linarith only [hR1_ge_l2]
    have h2R4_lo : l1 ^ 98 ≤ (2 ^ p.R4 : ℝ) := by
      have h1 : l1 ^ 98 = Real.exp (98 * l2) := by
        have := (Real.exp_log (by positivity : 0 < l1 ^ 98)).symm
        rw [this, Real.log_pow]; dsimp only [l2, log2, l1, log1]; push_cast; ring_nf
      have h2 : (2 ^ p.R4 : ℝ) = Real.exp ((p.R4 : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      have hlog2_ge : (0.693 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [hR4_lo, hlog2_ge, hl2]
    have hdiv_lo : l1 ^ 97 ≤ (2 ^ p.R4 : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]
      have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith only [c2.hW1_hi, hl1]
      calc l1 ^ 97 * (p.W1 : ℝ) ≤ l1 ^ 97 * l1 := mul_le_mul_of_nonneg_left hW1_l1 (pow_nonneg hl1_pos.le 97)
        _ = l1 ^ 98 := by ring
        _ ≤ (2 ^ p.R4 : ℝ) := h2R4_lo
    have hsq_lo : l1 ^ 194 ≤ ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (pow_nonneg hl1_pos.le 97) hdiv_lo 2
      linarith only [this, show (l1 ^ 97) ^ 2 = l1 ^ 194 by ring]
    have hnum_le : ((2 * thm1NPrime p : ℕ) : ℝ) * (Real.log ((2 * thm1NPrime p : ℕ) : ℝ) + 1) ^ 3 ≤ 32 * (N : ℝ) * l1 ^ 3 := by
      have := mul_le_mul h2n_le (pow_le_pow_left₀ (by positivity) hlog2n 3) (by positivity) (by positivity)
      linarith only [this, show 4 * (N : ℝ) * (2 * l1) ^ 3 = 32 * (N : ℝ) * l1 ^ 3 by ring]
    have hfrac : ((2 * thm1NPrime p : ℕ) : ℝ) * (Real.log ((2 * thm1NPrime p : ℕ) : ℝ) + 1) ^ 3 / ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 ≤
        32 * (N : ℝ) / l1 ^ 191 := by
      have h1 := div_le_div₀ (by positivity) hnum_le (pow_pos hl1_pos 194) hsq_lo
      have hrew : 32 * (N : ℝ) * l1 ^ 3 / l1 ^ 194 = 32 * (N : ℝ) / l1 ^ 191 := by field_simp [hl1_pos.ne']
      linarith only [h1, hrew]
    have h32 : 32 * (N : ℝ) / l1 ^ 191 ≤ (N : ℝ) / l1 ^ 150 := by
      rw [div_le_div_iff₀ (pow_pos hl1_pos 191) (pow_pos hl1_pos 150)]
      have h41 : (32 : ℝ) ≤ l1 ^ 41 := le_trans (by norm_num : (32 : ℝ) ≤ (20000 : ℝ) ^ 41) (pow_le_pow_left₀ (by norm_num) hl1 41)
      have hmul := mul_le_mul_of_nonneg_left h41 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 150))
      linarith only [hmul, show (N : ℝ) * l1 ^ 150 * l1 ^ 41 = (N : ℝ) * l1 ^ 191 by ring]
    exact le_trans hmk (le_trans hfrac h32)
  exact ⟨hN0, c2, h150, hl2_6, hSub, hAll, hKfn, hguard, hK4, hK_hi, hK_mul_rho, hn'_lo, hn'_hi,
    hL0_lo, hL0_hi, hbitN_hi, hW_hi, hB3_hi, hTmW_hi, hTmS2_hi, hDyMulT_hi, hDyMulS_hi, hHP_hi, hWset_hi⟩

/-! ## Section 2: Per-Node Convolution Parameter & Pair-List Bounds -/

/-- Uniform multiplication bound for `TmS1 = mulTimeBound M (3 * J * thm1ConvB3 p)` whenever
`J ≤ 4 * thm1NPrime p`. -/
lemma thm1_TmS1_le {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {J : ℕ} (hJ1 : 1 ≤ J) (hJ4n : J ≤ 4 * thm1NPrime (computeSieveParams N)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ)
    (mulTimeBound M (3 * J * thm1ConvB3 p) : ℝ) ≤
      20 * Cm * (J : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') := by
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hB3_100 : 100 ≤ thm1ConvB3 p := by unfold thm1ConvB3; omega
  have hge3 : 3 ≤ 3 * J * thm1ConvB3 p := by nlinarith only [hJ1, hB3_100]
  have ha := c.hCm_sub (3 * J * thm1ConvB3 p) hge3
  have hlog : Real.log ((3 * J * thm1ConvB3 p : ℕ) : ℝ) ≤ 2 * l1 := by
    have h1 : ((3 * J * thm1ConvB3 p : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hJ_R : (J : ℝ) ≤ 8 * (N : ℝ) := by
        have h4n : (J : ℝ) ≤ 4 * (thm1NPrime p : ℝ) := by exact_mod_cast hJ4n
        linarith only [h4n, c.hn'_hi]
      have hprod' := mul_le_mul hJ_R c.hB3_hi (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hN_pos.le)
      have hl1_N : 7200 * l1 ≤ (N : ℝ) := by
        have h3 : 7200 * l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
        have h4 : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have h5 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [c.h150, h3, h4, h5]
      have hmulN := mul_le_mul_of_nonneg_left hl1_N hN_pos.le
      push_cast
      linarith only [hprod', hmulN,
        show 3 * ((J : ℝ) * (thm1ConvB3 p : ℝ)) = 3 * (J : ℝ) * (thm1ConvB3 p : ℝ) by ring,
        show 3 * (8 * (N : ℝ) * (300 * l1)) = (N : ℝ) * (7200 * l1) by ring,
        show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
    calc Real.log ((3 * J * thm1ConvB3 p : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast (show 0 < 3 * J * thm1ConvB3 p by omega)) h1
      _ = 2 * l1 := by rw [Real.log_pow]; dsimp only [l1, log1]; push_cast; ring
  have hpow : (Real.log ((3 * J * thm1ConvB3 p : ℕ) : ℝ)) ^ (1 - κ') ≤ 2 * l1 ^ (1 - κ') := by
    have hlog_nn : 0 ≤ Real.log ((3 * J * thm1ConvB3 p : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * J * thm1ConvB3 p by omega))
    have h1 := Real.rpow_le_rpow hlog_nn hlog (show (0 : ℝ) ≤ 1 - κ' by linarith only [c.hc2.hκ'_le])
    rw [Real.mul_rpow (by norm_num) hl1_pos.le] at h1
    have h2 : (2 : ℝ) ^ (1 - κ') ≤ 2 := by
      calc (2 : ℝ) ^ (1 - κ') ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [c.hc2.hκ'_pos])
        _ = 2 := Real.rpow_one _
    have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hl1_pos.le (1 - κ'))
    linarith only [h1, hm]
  have hprod := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCm_nn (Nat.cast_nonneg (3 * J * thm1ConvB3 p)))
  push_cast at ha hprod
  have hnn : 0 ≤ Cm * (J : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') :=
    mul_nonneg (mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hl1_pos.le _)
  linarith only [ha, hprod, hnn,
    show Cm * (3 * (J : ℝ) * (thm1ConvB3 p : ℝ)) * (2 * l1 ^ (1 - κ')) = 6 * (Cm * (J : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ')) by ring,
    show 20 * Cm * (J : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') = 20 * (Cm * (J : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ')) by ring]

/-- Per-interval parameter bounds for any `(X, L)` satisfying `RecInv` (giving `cpJ`, `cpS`,
`cpJ_near`, `L2`, `J ≤ 4 * n'`, and `L ≤ 4 * N / K₀`). -/
lemma thm1_interval_conv_bounds
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val) :
    let p := computeSieveParams N
    let cp := thm1OuterConvParams p L
    let cpNear := thm1NearConvParams p L
    let e := thm1NearE p
    let L2 := thm1NearL2 p L
    let l1 := log1 (N : ℝ)
    (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) ∧
    (L : ℝ) ≤ 2 * (N : ℝ) ∧
    cpJ cp ≤ 4 * thm1NPrime p ∧
    cpJ cpNear ≤ 4 * thm1NPrime p ∧
    (cpS cp : ℝ) ≤ 4 * l1 ∧
    (cpS cpNear : ℝ) ≤ 4 * l1 ∧
    (cpJ cp : ℝ) ≤ 10 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4 ∧
    ((2 ^ e : ℕ) : ℝ) * (cpJ cpNear : ℝ) ≤
      32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * ((2 ^ e : ℕ) : ℝ) ∧
    L2 ≤ 2 * L ∧
    2 ^ e * L2 ≤ 16 * L ∧
    (L2 : ℝ) ≤ 8 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) + 4 * (p.B2 : ℝ) * (p.W3 : ℝ) := by
  set p := computeSieveParams N
  set cp := thm1OuterConvParams p L; set cpNear := thm1NearConvParams p L
  set e := thm1NearE p; set L2 := thm1NearL2 p L
  set l1 := log1 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
  have hB2_1 : 1 ≤ p.B2 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW3_1 : 1 ≤ p.W3 := hg.2.2.2.2.2.2.2.2.2.1
  have h2eUK : 2 ^ e * thm1AlignUnit p * p.K ≤ p.L0 :=
    hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJMax : cpJ (thm1OuterConvParams p (2 * p.L0)) ≤ 4 * thm1NPrime p :=
    hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJnMax : cpJ (thm1NearConvParams p (2 * p.L0)) ≤ 4 * thm1NPrime p :=
    hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL_le_2L0_nat : L ≤ 2 * p.L0 :=
    le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos))
      (hinv.hL_le_two_L0 (show 1 ≤ (computeSieveParams N).K by have := c.hK4; omega))
  have hL_4NK : (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
    have h1 : (L : ℝ) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast hL_le_2L0_nat
    have hL0' : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := c.hL0_hi
    linarith only [h1, hL0', show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
  have hL_2N : (L : ℝ) ≤ 2 * (N : ℝ) := by
    have hK4 : (4 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast c.hK4
    have hK_pos : (0 : ℝ) < (p.K : ℝ) := by linarith
    have h1 : 4 * (N : ℝ) / (p.K : ℝ) ≤ (N : ℝ) := by rw [div_le_iff₀ hK_pos]; nlinarith only [hK4, hN_pos]
    linarith only [hL_4NK, h1, hN_pos]
  have hJ_le : cpJ cp ≤ 4 * thm1NPrime p := le_trans (thm1Outer_cpJ_mono hL_le_2L0_nat).2.2 hJMax
  have hJn_le : cpJ cpNear ≤ 4 * thm1NPrime p := le_trans (thm1Near_cpJ_mono hL_le_2L0_nat).2.2.1 hJnMax
  have h4n_len : ((natEnc (4 * thm1NPrime p)).length : ℝ) ≤ 4 * l1 := by
    have hN_lt_n' : N < thm1NPrime p := by exact_mod_cast c.hn'_lo
    have hlen := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (show 1 ≤ 4 * thm1NPrime p by omega)
    have hlog4n : Real.log ((4 * thm1NPrime p : ℕ) : ℝ) ≤ l1 + 3 := by
      have h1 : ((4 * thm1NPrime p : ℕ) : ℝ) ≤ 8 * (N : ℝ) := by push_cast; linarith only [c.hn'_hi]
      calc Real.log ((4 * thm1NPrime p : ℕ) : ℝ) ≤ Real.log (8 * (N : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < 4 * thm1NPrime p by omega)) h1
        _ = Real.log 8 + l1 := by rw [Real.log_mul (by norm_num) hN_pos.ne']; rfl
        _ ≤ l1 + 3 := by
            have h8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
            linarith only [h8, Real.log_two_lt_d9]
    have hdiv : Real.log ((4 * thm1NPrime p : ℕ) : ℝ) / Real.log 2 ≤ 2 * (l1 + 3) := by
      rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
      have hlog2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [hlog4n, hlog2, c.hc2.hl1]
    change ((natEnc (4 * thm1NPrime p)).length : ℝ) ≤ _ at hlen
    linarith only [hlen, hdiv, c.hc2.hl1]
  have hS_le : (cpS cp : ℝ) ≤ 4 * l1 := by
    have hs : cpS cp ≤ (natEnc (4 * thm1NPrime p)).length := by
      have h1 : 2 ^ cpS cp ≤ 4 * thm1NPrime p := hJ_le
      have h2 : 4 * thm1NPrime p < 2 ^ (natEnc (4 * thm1NPrime p)).length := TapeSubroutines.lt_two_pow_natEnc_length _
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2))
    exact le_trans (by exact_mod_cast hs) h4n_len
  have hSn_le : (cpS cpNear : ℝ) ≤ 4 * l1 := by
    have hs : cpS cpNear ≤ (natEnc (4 * thm1NPrime p)).length := by
      have h1 : 2 ^ cpS cpNear ≤ 4 * thm1NPrime p := hJn_le
      have h2 : 4 * thm1NPrime p < 2 ^ (natEnc (4 * thm1NPrime p)).length := TapeSubroutines.lt_two_pow_natEnc_length _
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2))
    exact le_trans (by exact_mod_cast hs) h4n_len
  have hden_pos : 0 < p.B2 * p.W3 := Nat.mul_pos hB2_1 hW3_1
  have hden_pos_R : (0 : ℝ) < (p.B2 : ℝ) * (p.W3 : ℝ) := by exact_mod_cast hden_pos
  have hJ_hi : (cpJ cp : ℝ) ≤ 10 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4 := by
    have hP1 : 1 ≤ cpP cp := by
      dsimp only [cp, thm1OuterConvParams, cpP]; simp only [Nat.ne_of_gt hden_pos, ↓reduceIte]; exact le_max_left _ _
    have hJ4P : cpJ cp ≤ 4 * cpP cp := two_pow_max_natEnc_two_mul_le hP1
    have hP_le : (cpP cp : ℝ) ≤ 2 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 1 := by
      have hPdef : cpP cp = max 1 ((2 * L) / (p.B2 * p.W3)) := by
        dsimp only [cp, thm1OuterConvParams, cpP]; simp only [Nat.ne_of_gt hden_pos, ↓reduceIte]
      rw [hPdef]
      have hdiv : (((2 * L) / (p.B2 * p.W3) : ℕ) : ℝ) ≤ 2 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
        rw [le_div_iff₀ hden_pos_R]
        have := Nat.div_mul_le_self (2 * L) (p.B2 * p.W3)
        have hcast : (((2 * L) / (p.B2 * p.W3) : ℕ) : ℝ) * ((p.B2 * p.W3 : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith only [hcast]
      have hmax : (max 1 ((2 * L) / (p.B2 * p.W3)) : ℕ) ≤ 1 + (2 * L) / (p.B2 * p.W3) :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hcast : ((max 1 ((2 * L) / (p.B2 * p.W3)) : ℕ) : ℝ) ≤ 1 + (((2 * L) / (p.B2 * p.W3) : ℕ) : ℝ) := by exact_mod_cast hmax
      linarith only [hcast, hdiv]
    have hcast : (cpJ cp : ℝ) ≤ 4 * (cpP cp : ℝ) := by exact_mod_cast hJ4P
    have hLnn : 0 ≤ (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by positivity
    linarith only [hcast, hP_le, hLnn,
      show 2 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) = 2 * ((L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) by ring,
      show 10 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) = 10 * ((L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) by ring]
  have h2eU_le_L : 2 ^ e * thm1AlignUnit p ≤ L := by
    have hL_lo : p.L0 ≤ L * p.K := hinv.hL_ge_L0_div_K
    exact Nat.le_of_mul_le_mul_right (le_trans h2eUK hL_lo) (by have := c.hK4; omega)
  have hL2b := thm1NearL2_bounds hB2_1 hW3_1 h2eU_le_L
  have hL2_hi : (L2 : ℝ) ≤ 8 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) + 4 * (p.B2 : ℝ) * (p.W3 : ℝ) := by
    set unit := 2 * 2 ^ e * p.B2 * p.W3
    have hunit_pos : 0 < unit := by
      dsimp only [unit]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) Nat.one_le_two_pow) hB2_1) hW3_1
    have hPdef : thm1NearP p L = 2 * max 1 ((4 * L + unit - 1) / unit) := by
      unfold thm1NearP; dsimp only [e, unit] at hunit_pos ⊢; simp only [Nat.ne_of_gt hunit_pos, ↓reduceIte]
    have hdiv : (4 * L + unit - 1) / unit ≤ 4 * L / unit + 1 := by
      have := Nat.div_add_mod (4 * L) unit
      have hm := Nat.mod_lt (4 * L) hunit_pos
      have hlt : 4 * L + unit - 1 < unit * (4 * L / unit + 2) := by
        have hr : unit * (4 * L / unit + 2) = unit * (4 * L / unit) + 2 * unit := by ring
        omega
      have := Nat.div_lt_of_lt_mul hlt; omega
    have hP_nat : thm1NearP p L ≤ 2 * (4 * L / unit) + 4 := by
      rw [hPdef]
      have hmax : max 1 ((4 * L + unit - 1) / unit) ≤ 4 * L / unit + 2 :=
        max_le (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)) (Nat.le_trans hdiv (Nat.le_succ _))
      calc 2 * max 1 ((4 * L + unit - 1) / unit)
          ≤ 2 * (4 * L / unit + 2) := Nat.mul_le_mul_left 2 hmax
        _ = 2 * (4 * L / unit) + 4 := by ring
    have hP_R : (thm1NearP p L : ℝ) ≤ 8 * (L : ℝ) / (unit : ℝ) + 4 := by
      have h1 : ((4 * L / unit : ℕ) : ℝ) ≤ 4 * (L : ℝ) / (unit : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hunit_pos)]
        have hcast : ((4 * L / unit : ℕ) : ℝ) * (unit : ℝ) ≤ ((4 * L : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (4 * L) unit
        push_cast at hcast; linarith only [hcast]
      have h2 : (thm1NearP p L : ℝ) ≤ 2 * ((4 * L / unit : ℕ) : ℝ) + 4 := by exact_mod_cast hP_nat
      linarith only [h1, h2, show 2 * (4 * (L : ℝ) / (unit : ℝ)) = 8 * (L : ℝ) / (unit : ℝ) by ring]
    have hL2_eq : (L2 : ℝ) = (thm1NearP p L : ℝ) * ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
      dsimp only [L2, thm1NearL2]; push_cast; ring
    rw [hL2_eq]
    have hm := mul_le_mul_of_nonneg_right hP_R hden_pos_R.le
    have hunit_R : (unit : ℝ) = 2 * ((2 ^ e : ℕ) : ℝ) * ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
      dsimp only [unit]; push_cast; ring
    have hrew : (8 * (L : ℝ) / (unit : ℝ) + 4) * ((p.B2 : ℝ) * (p.W3 : ℝ)) =
        4 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) + 4 * (p.B2 : ℝ) * (p.W3 : ℝ) := by
      rw [hunit_R]; field_simp [hden_pos_R.ne', (show (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) by positivity).ne']; ring
    have hLnn : 0 ≤ (L : ℝ) / ((2 ^ e : ℕ) : ℝ) := by positivity
    linarith only [hm, hrew, hLnn,
      show 4 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) = 4 * ((L : ℝ) / ((2 ^ e : ℕ) : ℝ)) by ring,
      show 8 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) = 8 * ((L : ℝ) / ((2 ^ e : ℕ) : ℝ)) by ring]
  have hJ_near_hi : ((2 ^ e : ℕ) : ℝ) * (cpJ cpNear : ℝ) ≤
      32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * ((2 ^ e : ℕ) : ℝ) := by
    have hP1 : 1 ≤ cpP cpNear := by
      dsimp only [cpNear, thm1NearConvParams, cpP, thm1NearP]; split_ifs <;> omega
    have hJ4P : cpJ cpNear ≤ 4 * cpP cpNear := two_pow_max_natEnc_two_mul_le hP1
    have hP_eq : (cpP cpNear : ℝ) = (L2 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
      have hL2_eq : (L2 : ℝ) = (cpP cpNear : ℝ) * ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
        dsimp only [L2, thm1NearL2, cpNear, thm1NearConvParams, cpP]; push_cast; ring
      rw [hL2_eq, mul_div_cancel_right₀ _ hden_pos_R.ne']
    have h1 : (cpJ cpNear : ℝ) ≤ 4 * (L2 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) := by
      have hcast : (cpJ cpNear : ℝ) ≤ 4 * (cpP cpNear : ℝ) := by exact_mod_cast hJ4P
      rw [hP_eq] at hcast
      linarith only [hcast, show 4 * ((L2 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) = 4 * (L2 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL2_hi hden_pos_R.le)
      (show (0 : ℝ) ≤ 4 * ((2 ^ e : ℕ) : ℝ) by positivity)
    have hrew1 : ((2 ^ e : ℕ) : ℝ) * (4 * (L2 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) =
        4 * ((2 ^ e : ℕ) : ℝ) * ((L2 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ))) := by ring
    have hrew2 : 4 * ((2 ^ e : ℕ) : ℝ) * ((8 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) + 4 * (p.B2 : ℝ) * (p.W3 : ℝ)) / ((p.B2 : ℝ) * (p.W3 : ℝ))) =
        32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * ((2 ^ e : ℕ) : ℝ) := by
      field_simp [hden_pos_R.ne', (show (0 : ℝ) < ((2 ^ e : ℕ) : ℝ) by positivity).ne']; ring
    linarith only [h2, hrew1, h3, hrew2]
  exact ⟨hL_4NK, hL_2N, hJ_le, hJn_le, hS_le, hSn_le, hJ_hi, hJ_near_hi, hL2b.2.2, hL2b.2.1, hL2_hi⟩

/-- Length and `Ntot` bounds for all 5 outer convolution pair lists on any recursive node `(X, L)`. -/
lemma thm1_outerPairs_size_bounds
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val) :
    let p := computeSieveParams N
    ((h12InteriorPairs 4 X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
    ((((h12InteriorPairs 4 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h12BoundaryPair 4 X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
    ((((h12BoundaryPair 4 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h12InteriorPairs 2 X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
    ((((h12InteriorPairs 2 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h12BoundaryPair 2 X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
    ((((h12BoundaryPair 2 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((h3OffDiagPairs X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
    ((((h3OffDiagPairs X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  set p := computeSieveParams N
  set n' := thm1NPrime p
  have hL_pos : 0 < L := lt_of_lt_of_le (by
    have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
    exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hinv.hL_ge_U
  have hXL_le_n' : X + L ≤ n' := hinv.hXL_le_n'
  have hX_lt_KL : X < p.K * L := hinv.hX_lt_KL
  have hXL_div_lt : X / L < p.K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hX_lt_KL)
  have h2XL_div_lt : (2 * X) / L < 2 * p.K :=
    Nat.div_lt_of_lt_mul (by linarith only [hX_lt_KL])
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
  have hsq2n : (Nat.sqrt (2 * n') : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := natSqrt_cast_le_realSqrt (2 * n')
    have h2 : ((2 * n' : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by push_cast; linarith only [c.hn'_hi]
    have h3 := Real.sqrt_le_sqrt h2
    have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
    linarith only [h1, h3]
  have hbr10 : 2 * (Nat.sqrt (2 * n') : ℝ) + 6 ≤ 10 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsq2n, hN12_ge1]
  have hsum_le : ∀ (ls : List (List ℕ × List ℕ)) (B : ℕ),
      (∀ pr ∈ ls, pr.1.length + pr.2.length ≤ B) →
      (ls.map (fun pr => pr.1.length + pr.2.length)).sum ≤ ls.length * B := by
    intro ls B hB; induction ls with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := hB a List.mem_cons_self
      have := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      omega
  have hK_ge4 : (4 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast c.hK4
  have h12Int_all : ∀ c0 : ℕ, 1 ≤ c0 →
      ((h12InteriorPairs c0 X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
      ((((h12InteriorPairs c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    intro c0 hc0
    have hlen : (h12InteriorPairs c0 X L).length = X / L := by unfold h12InteriorPairs; simp
    have hlen_R : ((h12InteriorPairs c0 X L).length : ℝ) ≤ (p.K : ℝ) := by
      rw [hlen]; exact_mod_cast le_of_lt hXL_div_lt
    have hbd : ∀ pr ∈ h12InteriorPairs c0 X L, pr.1.length + pr.2.length ≤ 2 * Nat.sqrt (2 * n') + 6 := by
      intro pr hpr
      rcases List.mem_map.mp hpr with ⟨i, hi, rfl⟩
      have hi' : i < X / L := List.mem_range.mp hi
      have h1 := oddSquaresShifted_length_le (i * L) ((i + 1) * L)
      have h2 := scaledSquaresShiftedTight_length_le c0 (X - (i + 1) * L) (X + L - i * L)
      have h1' : (i + 1) * L ≤ 2 * n' := by
        have ha : (i + 1) * L ≤ (X / L) * L := Nat.mul_le_mul_right L hi'
        have hb : (X / L) * L ≤ X := Nat.div_mul_le_self X L
        omega
      have h2' : (X + L - i * L) / max 1 c0 ≤ 2 * n' := le_trans (Nat.div_le_self _ _) (by omega)
      have hs1 := Nat.sqrt_le_sqrt h1'
      have hs2 := Nat.sqrt_le_sqrt h2'
      dsimp only; omega
    have hS := hsum_le _ _ hbd
    refine ⟨by linarith only [hlen_R, hK_ge4], ?_⟩
    have hcast : ((((h12InteriorPairs c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        ((h12InteriorPairs c0 X L).length : ℝ) * (2 * (Nat.sqrt (2 * n') : ℝ) + 6) := by exact_mod_cast hS
    have hmul := mul_le_mul hlen_R hbr10 (by positivity) (by positivity)
    have hnn : 0 ≤ (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    linarith only [hcast, hmul, hnn,
      show (p.K : ℝ) * (10 * (N : ℝ) ^ ((1 : ℝ) / 2)) = 10 * ((p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring,
      show 20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) = 20 * ((p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring]
  have h12Bnd_all : ∀ c0 : ℕ, 1 ≤ c0 →
      ((h12BoundaryPair c0 X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
      ((((h12BoundaryPair c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    intro c0 hc0
    have hlen : (h12BoundaryPair c0 X L).length = 1 := rfl
    have hbd : ∀ pr ∈ h12BoundaryPair c0 X L, pr.1.length + pr.2.length ≤ 2 * Nat.sqrt (2 * n') + 6 := by
      intro pr hpr
      unfold h12BoundaryPair at hpr; simp only [List.mem_singleton] at hpr; subst hpr
      have h1 := oddSquaresShifted_length_le ((X / L) * L) (X + L)
      have h2 := scaledSquaresShiftedTight_length_le c0 0 (X + L - (X / L) * L)
      have h1' : X + L ≤ 2 * n' := by omega
      have h2' : (X + L - (X / L) * L) / max 1 c0 ≤ 2 * n' := le_trans (Nat.div_le_self _ _) (by omega)
      have hs1 := Nat.sqrt_le_sqrt h1'
      have hs2 := Nat.sqrt_le_sqrt h2'
      dsimp only; omega
    have hS := hsum_le _ _ hbd
    rw [hlen, one_mul] at hS
    refine ⟨by rw [hlen]; push_cast; linarith only [hK_ge4], ?_⟩
    have hcast : ((((h12BoundaryPair c0 X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        2 * (Nat.sqrt (2 * n') : ℝ) + 6 := by exact_mod_cast hS
    have h10 : (10 : ℝ) ≤ 20 * (p.K : ℝ) := by linarith only [hK_ge4]
    have hmul := mul_le_mul_of_nonneg_right h10 (by linarith only [hN12_ge1] : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
    linarith only [hcast, hbr10, hmul]
  have h3Off_all :
      ((h3OffDiagPairs X L).length : ℝ) ≤ 2 * (p.K : ℝ) ∧
      ((((h3OffDiagPairs X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hlen : (h3OffDiagPairs X L).length ≤ 2 * p.K := by
      unfold h3OffDiagPairs; simp only [List.length_map, List.length_range]; split_ifs <;> omega
    have hlenR : ((h3OffDiagPairs X L).length : ℝ) ≤ 2 * (p.K : ℝ) := by exact_mod_cast hlen
    refine ⟨hlenR, ?_⟩
    have hbd2 : ∀ pr ∈ h3OffDiagPairs X L, pr.1.length + pr.2.length ≤ 2 * Nat.sqrt (2 * n') + 6 := by
      intro pr hpr
      unfold h3OffDiagPairs at hpr
      rcases List.mem_map.mp hpr with ⟨j, hj, rfl⟩
      have hj' : j + 1 ≤ (2 * X) / L := by
        rw [List.mem_range] at hj; split_ifs at hj <;> omega
      have h1 := oddSquaresShifted_length_le (X + j * (L / 2)) (X + (j + 3) * (L / 2))
      have h2 := h3ReversedSquares_length_le (j * L) ((j + 1) * L)
      have h1' : X + (j + 3) * (L / 2) ≤ 2 * n' := by
        have h2L : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
        have hmul_j : (j + 1) * L ≤ 2 * X := le_trans (Nat.mul_le_mul_right L hj') (Nat.div_mul_le_self (2 * X) L)
        have hhalf : (j + 3) * (L / 2) ≤ X + L := by
          have ha : 2 * ((j + 3) * (L / 2)) = (j + 3) * (2 * (L / 2)) := by ring
          have hb : (j + 3) * (2 * (L / 2)) ≤ (j + 3) * L := Nat.mul_le_mul_left _ h2L
          have hc : (j + 3) * L = (j + 1) * L + 2 * L := by ring
          omega
        omega
      have h2' : ((j + 1) * L) / 4 ≤ 2 * n' := by
        refine le_trans (Nat.div_le_self _ _) ?_
        have hmul_j : (j + 1) * L ≤ 2 * X := le_trans (Nat.mul_le_mul_right L hj') (Nat.div_mul_le_self (2 * X) L)
        omega
      have hs1 := Nat.sqrt_le_sqrt h1'
      have hs2 := Nat.sqrt_le_sqrt h2'
      dsimp only; omega
    have hS2 := hsum_le _ _ hbd2
    have hcast2 : ((((h3OffDiagPairs X L).map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
        ((h3OffDiagPairs X L).length : ℝ) * (2 * (Nat.sqrt (2 * n') : ℝ) + 6) := by exact_mod_cast hS2
    have hmul := mul_le_mul hlenR hbr10 (by positivity) (by positivity)
    linarith only [hcast2, hmul,
      show 2 * (p.K : ℝ) * (10 * (N : ℝ) ^ ((1 : ℝ) / 2)) = 20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) by ring]
  exact ⟨(h12Int_all 4 (by decide)).1, (h12Int_all 4 (by decide)).2,
         (h12Bnd_all 4 (by decide)).1, (h12Bnd_all 4 (by decide)).2,
         (h12Int_all 2 (by decide)).1, (h12Int_all 2 (by decide)).2,
         (h12Bnd_all 2 (by decide)).1, (h12Bnd_all 2 (by decide)).2,
         h3Off_all.1, h3Off_all.2⟩

/-! ## Section 3: Theorem 1 `mcTimeBudget` and `mcSpaceBudget` Bounds -/

set_option maxHeartbeats 2400000 in
/-- Master Theorem 1 bound on `mcTimeBudget` for any recursive node `(X, L)` and outer pair list
with `pairs.length ≤ 2 * p.K`, `Ntot ≤ 20 * p.K * N^(1/2)`, and `numBad ≤ 10^10 * (N / l1^140 + l1^10)`. -/
lemma thm1_mcTimeBudget_le
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    (x0 : ℕ) (pairs : List (List ℕ × List ℕ))
    (hK : (pairs.length : ℝ) ≤ 2 * ((computeSieveParams N).K : ℝ))
    (hNtot : (((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * ((computeSieveParams N).K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2))
    (hNB : (mcNumBad (thm1OuterConvParams (computeSieveParams N) L) x0 pairs : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ)
    (mcTimeBudget M (thm1OuterConvParams p L) L x0 pairs (thm1WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 33 * Cm * ((L : ℝ) + (N : ℝ) / l1 ^ 3) := by
  set p := computeSieveParams N
  set cp := thm1OuterConvParams p L
  set W := thm1WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set Tgt := (L : ℝ) + (N : ℝ) / l1 ^ 3
  have hd := ctx_derived c.hc2; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, _,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, hl1_k, _, hrho1_1, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hlq := ctx_logQ_Lout_le c.hc2; dsimp only at hlq
  have hib := thm1_interval_conv_bounds c hinv; dsimp only at hib
  rcases hib with ⟨_, hL_2N, hJ4n, _, hS_hi, _, hJ_hi, _, _, _, _⟩
  have hTgt_nn : 0 ≤ Tgt := by positivity
  have hL_le_Tgt : (L : ℝ) ≤ Tgt := by
    have : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    linarith only [this]
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith only [this]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hPow_to_3 : ∀ d0 : ℕ, 3 ≤ d0 → (N : ℝ) / l1 ^ d0 ≤ (N : ℝ) / l1 ^ 3 := fun d0 hd0 =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) hd0)
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by
      have : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [c.hc2.hl2])
      linarith only [this]
    exact le_trans c.hK_hi (div_le_self hl1_pos.le h7)
  have hJ_W3 : (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hJ_hi hW3_pos.le
    have h2 : (10 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * (p.W3 : ℝ) =
        10 * (L : ℝ) * (1 / (p.B2 : ℝ)) + 4 * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 10 * (L : ℝ) by positivity)
    linarith only [h1, h3, show 10 * (L : ℝ) * (50000 * l2 / l1) = 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 by ring]
  have hQJ_le : (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ) := by
    have h1 : (p.Q : ℝ) * (cpJ cp : ℝ) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (2000 / l1) =
        10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 8000 * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 8000 * (p.W3 : ℝ) / l1 ≤ 4 * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hc2.hl1, hW3_pos]
    linarith only [h2, h3, h4]
  have hW3_poly : (p.W3 : ℝ) * l1 ^ 15 ≤ (N : ℝ) / l1 ^ 3 := by
    have h1 : (p.W3 : ℝ) * l1 ^ 15 ≤ (N : ℝ) / l1 ^ 150 * l1 ^ 15 :=
      mul_le_mul_of_nonneg_right (le_trans c.hc2.hW3_N hN16) (pow_nonneg hl1_pos.le 15)
    have h2 : (N : ℝ) / l1 ^ 150 * l1 ^ 15 = (N : ℝ) / l1 ^ 135 := by field_simp [hl1_ne]
    rw [h2] at h1; exact le_trans h1 (hPow_to_3 135 (by decide))
  have hl2_6_div_k : l2 ^ 6 / l1 ^ κ' ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hl1_pos _)).mpr c.hl2_6_le_k
  have hl2_6_div_l1 : l2 ^ 6 / l1 ≤ 1 :=
    le_trans (div_le_div_of_nonneg_left (pow_nonneg hl2_pos.le 6) (Real.rpow_pos_of_pos hl1_pos _) hl1_k) hl2_6_div_k
  set K := pairs.length
  set Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  set numW3 := L / p.W3; set numW1 := L / p.W1
  set numBad := mcNumBad cp x0 pairs
  set chMax := stage2ChCostMax p.W1 p.B1 p.R2 p.irredF2
  set L_N := Nat.log 2 (Ntot + 1) + 2
  set L_r1 := Nat.log 2 (ρ1 + 1) + 2
  set L_rJ := Nat.log 2 (cpJ cp + 1) + Nat.log 2 (ρ3 + 1) + 2
  set L_QJ := Nat.log 2 (p.Q + 1) + 4
  set L_fl := Nat.log 2 (2 * p.B2 * numBad + 1) + 2
  set L_out := (natEnc p.B1).length + (natEnc p.Q).length + 4
  set TmS1 := mulTimeBound M (3 * cpJ cp * cpB3 cp)
  set TmS2 := mulTimeBound M (2 * p.Q * cpB3 cp)
  set TmW := mulTimeBound M (6000 * W)
  have hB3_eq : cpB3 cp = thm1ConvB3 p := rfl
  have hTmS1_hi : (TmS1 : ℝ) ≤ 20 * Cm * (cpJ cp : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') := by
    dsimp only [TmS1]; rw [hB3_eq]; exact thm1_TmS1_le c Nat.one_le_two_pow hJ4n
  have hLr1 : (L_r1 : ℝ) ≤ 4 * l2 := by dsimp only [L_r1]; push_cast; exact hlq.2.2
  have hLQJ : (L_QJ : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_QJ]; push_cast; exact hlq.1
  have hLout : (L_out : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_out]; push_cast; exact hlq.2.1
  have hK1_K : (K : ℝ) + 1 ≤ 3 * (p.K : ℝ) := by
    have hK4R : (4 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast c.hK4
    linarith only [hK, hK4R]
  have hK1_l1 : (K : ℝ) + 1 ≤ 3 * l1 := by linarith only [hK1_K, hK_le_l1]
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2]
  have hnumW1 : (numW1 : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
    have h1 : (numW1 : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
    have h3 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
    linarith only [h1, h3, show (L : ℝ) * (1 / (p.W1 : ℝ)) = (L : ℝ) / (p.W1 : ℝ) by ring,
      show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
  have hnumW3 : (numW3 : ℝ) ≤ (L : ℝ) / (p.W3 : ℝ) := by
    rw [le_div_iff₀ hW3_pos]; exact_mod_cast Nat.div_mul_le_self L p.W3
  have hN10 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hc2.hN
  have hl1_N : l1 ≤ (N : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (N : ℝ)); rw [Real.exp_log hN_pos] at h
    change l1 + 1 ≤ (N : ℝ) at h; linarith only [h]
  have hLN : (L_N : ℝ) ≤ 10 * l1 := by
    dsimp only [L_N]; push_cast
    refine natLog2_add_le_four_l1 c.hc2.hl1 ?_
    have h1 : ((Ntot + 1 : ℕ) : ℝ) ≤ 20 * l1 * (N : ℝ) ^ ((1 : ℝ) / 2) + 1 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le_l1 (by norm_num : (0 : ℝ) ≤ 20))
        (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
      push_cast; linarith only [hNtot, hm]
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have h23 := mul_le_mul hl1_N h3 (Real.rpow_nonneg hN_pos.le _) hN_pos.le
    have hsq : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN10]
    have hN2 : 20 * ((N : ℝ) * (N : ℝ)) + 1 ≤ (N : ℝ) ^ 4 := by nlinarith only [hsq, hN10]
    linarith only [h1, h23, hN2]
  have hLrJ : (L_rJ : ℝ) ≤ 20 * l1 := by
    have hW3_ge1 : 1 ≤ p.W3 := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.1
    have hJ4n_R : (cpJ cp : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
      have hJ4 : (cpJ cp : ℝ) ≤ 4 * (thm1NPrime p : ℝ) := by exact_mod_cast hJ4n
      have hcast : (cpJ cp : ℝ) ≤ 8 * (N : ℝ) := by linarith only [hJ4, c.hn'_hi]
      have hsq : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN10]
      have hcb : (1000 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hsq, hN10]
      nlinarith only [hcast, hcb, hN10]
    have hR3n : (ρ3 : ℝ) + 1 ≤ (N : ℝ) ^ 4 := by
      have hρW : (ρ3 : ℝ) ≤ (p.W3 : ℝ) := by exact_mod_cast rho_le_self hW3_ge1
      have hWN : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans c.hc2.hW3_N (by
        calc (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _)
      have hsq : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN10]
      have hcb : (1000 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hsq, hN10]
      nlinarith only [hρW, hWN, hcb, hN10]
    have ha := natLog2_add_le_four_l1 c.hc2.hl1 (x := cpJ cp + 1) (by push_cast; exact hJ4n_R)
    have hb := natLog2_add_le_four_l1 c.hc2.hl1 (x := ρ3 + 1) (by push_cast; exact hR3n)
    dsimp only [L_rJ]; push_cast; linarith only [ha, hb]
  have hLfl : (L_fl : ℝ) ≤ 10 * l1 := by
    dsimp only [L_fl]; push_cast
    refine natLog2_add_le_four_l1 c.hc2.hl1 ?_
    have hnb_N : (numBad : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
      have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl1]))
      have hb : l1 ^ 10 ≤ (N : ℝ) := by
        have h1 : l1 ^ 10 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [h1, c.h150, h2]
      linarith only [hNB, ha, hb]
    have hprod : 2 * (p.B2 : ℝ) * (numBad : ℝ) + 1 ≤ 4 * 10 ^ 10 * (N : ℝ) ^ 2 + 1 := by
      have ha : (p.B2 : ℝ) ≤ (N : ℝ) := le_trans c.hc2.hB2_hi hl1_N
      have hb := mul_le_mul ha hnb_N (Nat.cast_nonneg _) hN_pos.le
      nlinarith only [hb]
    have hNbig : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by
      have h20 : (10 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
      have hp : (10 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) h20 20
      rw [← Real.exp_nat_mul] at hp
      have hp' : (10 : ℝ) ^ 20 ≤ Real.exp 200 := by
        have : ((20 : ℕ) : ℝ) * 10 = 200 := by norm_num
        rwa [this] at hp
      have he : Real.exp 200 ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp 20000 ≤ (N : ℝ) := le_trans (Real.exp_le_exp.mpr c.hc2.hl1) (le_of_eq (Real.exp_log hN_pos))
      linarith only [show (10 ^ 12 : ℝ) ≤ 10 ^ 20 by norm_num, hp', he, h2]
    have hNsq : (10 ^ 12 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hNbig]
    have hNcb : (10 ^ 12 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNsq, hNbig]
    have hN4 : 4 * 10 ^ 10 * (N : ℝ) ^ 2 + 1 ≤ (N : ℝ) ^ 4 := by nlinarith only [hNsq, hNcb, hNbig]
    push_cast; linarith only [hprod, hN4]
  -- Group 1: `(K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ)`
  have hT1 : ((K : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ)) ≤
      10 ^ 24 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have hTmS1' : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
      have ha : l1 ^ (1 - κ') ≤ l1 := by
        calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_pos])
          _ = l1 := Real.rpow_one _
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_hi (by positivity : 0 ≤ 20 * Cm * (cpJ cp : ℝ))) ha (Real.rpow_nonneg hl1_pos.le _) (by positivity)
      linarith only [hTmS1_hi, hb, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
    have hJW : (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ) ≤ 3 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 1.5 * 10 ^ 9 * Cm * l1 ^ 2 := by
        have hpre : 0 ≤ 10 ^ 9 * Cm * l1 := mul_nonneg (mul_nonneg (by norm_num) hCm_nn) hl1_pos.le
        have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hpre]
        have h2 : 4000 * l1 ≤ 0.5 * 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl1]
        linarith only [c.hTmW_hi, c.hW_hi, h1, h2]
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp))) hLrJ (Nat.cast_nonneg L_rJ)
        (mul_nonneg (Nat.cast_nonneg (cpJ cp)) (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (sq_nonneg l1)))
      linarith only [hb, show (cpJ cp : ℝ) * (1.5 * 10 ^ 9 * Cm * l1 ^ 2) * (20 * l1) = 3 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 by ring]
    have hbr : (TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ) ≤ 4 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
      have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1]
      have h1 := mul_le_mul_of_nonneg_left hl23 (show 0 ≤ 6000 * Cm * (cpJ cp : ℝ) by positivity)
      have h2 : 0 ≤ Cm * (cpJ cp : ℝ) * l1 ^ 3 := by positivity
      linarith only [hTmS1', hJW, h1, h2]
    have hprod : ((K : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ)) ≤
        2.4 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 8 := by
      have ha := mul_le_mul (mul_le_mul hK1_l1 hrho3_1 (by positivity) (by positivity)) hbr (by positivity) (by positivity)
      have hrew : 3 * l1 * (2 * (p.W3 : ℝ) / l1 ^ 12) * (4 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3) =
          2.4 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 8 := by field_simp [hl1_ne]; ring
      linarith only [ha, hrew]
    have hJW3' : ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 8 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 8 + 4 * (N : ℝ) / l1 ^ 3 := by
      have ha := div_le_div_of_nonneg_right hJ_W3 (pow_nonneg hl1_pos.le 8)
      have hb : (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) / l1 ^ 8 =
          5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 9 + 4 * (p.W3 : ℝ) / l1 ^ 8 := by field_simp [hl1_ne]
      have hc : 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 9 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 8 := by
        have h1 := mul_le_mul hL_2N c.hc2.hl2_le_l1 hl2_pos.le (mul_nonneg (by norm_num) hN_pos.le)
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5 * 10 ^ 5)) (pow_nonneg hl1_pos.le 9)
        have h3 : 5 * 10 ^ 5 * (2 * (N : ℝ) * l1) / l1 ^ 9 = 10 ^ 6 * (N : ℝ) / l1 ^ 8 := by field_simp [hl1_ne]; ring
        linarith only [h2, h3, show 5 * 10 ^ 5 * ((L : ℝ) * l2) / l1 ^ 9 = 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 9 by ring]
      have hd' : 4 * (p.W3 : ℝ) / l1 ^ 8 ≤ 4 * (N : ℝ) / l1 ^ 3 := by
        have h1 : (p.W3 : ℝ) / l1 ^ 8 ≤ (p.W3 : ℝ) * l1 ^ 15 := by
          rw [div_le_iff₀ (pow_pos hl1_pos 8)]
          have h23 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [c.hc2.hl1]) : (1 : ℝ) ≤ l1 ^ 23) hW3_pos.le
          linarith only [h23, show (p.W3 : ℝ) * l1 ^ 15 * l1 ^ 8 = (p.W3 : ℝ) * l1 ^ 23 by ring]
        linarith only [h1, hW3_poly, show 4 * (p.W3 : ℝ) / l1 ^ 8 = 4 * ((p.W3 : ℝ) / l1 ^ 8) by ring,
          show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
      linarith only [ha, hb, hc, hd']
    have h8to3 := hPow_to_3 8 (by decide)
    have hsum1 : 10 ^ 6 * (N : ℝ) / l1 ^ 8 + 4 * (N : ℝ) / l1 ^ 3 ≤ (10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3) := by
      linarith only [h8to3, show 10 ^ 6 * (N : ℝ) / l1 ^ 8 = 10 ^ 6 * ((N : ℝ) / l1 ^ 8) by ring,
        show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
    have hcomb := mul_le_mul_of_nonneg_left (le_trans hJW3' hsum1) (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 2.4 * 10 ^ 11 * Cm)
    have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
    linarith only [hprod, hcomb, hN3_nn,
      show 2.4 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ) / l1 ^ 8) = 2.4 * 10 ^ 11 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 8 by ring,
      show 2.4 * 10 ^ 11 * Cm * ((10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3)) = 2.4 * 10 ^ 11 * (10 ^ 6 + 4) * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 24 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 24 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  -- Group 2: `(Ntot + K + 1) * (L_N * W^2 + TmW)`
  have hT2 : ((Ntot : ℝ) + (K : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ)) ≤
      10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have ha : (Ntot : ℝ) + (K : ℝ) + 1 ≤ 23 * l1 * ((N : ℝ) / l1 ^ 150) := by
      have h1 : 20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 * l1 * ((N : ℝ) / l1 ^ 150) :=
        mul_le_mul (by linarith only [hK_le_l1]) hN12 (by positivity) (by positivity)
      have h2 : (K : ℝ) + 1 ≤ 3 * l1 * ((N : ℝ) / l1 ^ 150) := by
        have := mul_le_mul hK1_l1 h1_div (by positivity) (by positivity); linarith only [this]
      linarith only [hNtot, h1, h2]
    have hb : (L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 3 := by
      have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
      have h1 := mul_le_mul hLN hW2 (by positivity) (by positivity)
      have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
      have h1cm : (L_N : ℝ) * (W : ℝ) ^ 2 ≤ 1.6 * 10 ^ 8 * Cm * l1 ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left c.hc2.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.6 * 10 ^ 8) hl3_nn)
        linarith only [h1, hm, show 10 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 1.6 * 10 ^ 8 * l1 ^ 3 by ring,
          show 1.6 * 10 ^ 8 * l1 ^ 3 * Cm = 1.6 * 10 ^ 8 * Cm * l1 ^ 3 by ring]
      have h2 : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 ^ 3 := by
        have hl2l1 : l1 * l2 ≤ l1 ^ 3 := by
          have ha' : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
          have hb' : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1]
          linarith only [ha', hb']
        have hm := mul_le_mul_of_nonneg_left hl2l1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn)
        linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
      have hCml3 : 0 ≤ Cm * l1 ^ 3 := mul_nonneg hCm_nn hl3_nn
      linarith only [h1cm, h2, hCml3]
    have hc := mul_le_mul ha hb (by positivity) (by positivity)
    have hrew : 23 * l1 * ((N : ℝ) / l1 ^ 150) * (2 * 10 ^ 9 * Cm * l1 ^ 3) =
        46 * 10 ^ 9 * Cm * ((N : ℝ) / l1 ^ 146) := by field_simp [hl1_ne]; ring
    have h146 := mul_le_mul_of_nonneg_left (hPow_to_3 146 (by decide)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 46 * 10 ^ 9) hCm_nn)
    have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
    linarith only [hc, hrew, h146, hN3_nn,
      show 46 * 10 ^ 9 * Cm * ((N : ℝ) / l1 ^ 3) = 46 * 10 ^ 9 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  -- Group 3: `(B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W^2 + chMax) + TmW * L_r1)`
  -- KEY CANCELLATION: `p.K * ρ1 ≤ 64 * p.W1 / l2^6`!
  have hT3 : ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
      ((TmS2 : ℝ) + (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) + ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
        (TmW : ℝ) * (L_r1 : ℝ)) ≤
      10 ^ 25 * Cm * Tgt := by
    have hKρ1 : (p.K : ℝ) * (ρ1 : ℝ) ≤ 64 * (p.W1 : ℝ) / l2 ^ 6 := by
      have hR1_6 : l2 ^ 6 / 64 ≤ (p.R1 : ℝ) ^ 6 := by
        have h1 := pow_le_pow_left₀ (by positivity) c.hc2.hR1_lo 6
        linarith only [h1, show (l2 / 2) ^ 6 = l2 ^ 6 / 64 by ring]
      rw [le_div_iff₀ (pow_pos hl2_pos 6)]
      have hm := mul_le_mul_of_nonneg_left hR1_6 (show 0 ≤ (p.K : ℝ) * (ρ1 : ℝ) by positivity)
      linarith only [hm, c.hK_mul_rho,
        show (p.K : ℝ) * (ρ1 : ℝ) * (l2 ^ 6 / 64) = ((p.K : ℝ) * (ρ1 : ℝ) * l2 ^ 6) / 64 by ring,
        show (p.K : ℝ) * (ρ1 : ℝ) * (p.R1 : ℝ) ^ 6 = (p.K : ℝ) * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6 by rfl]
    have hpre : ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * ((ρ1 : ℝ) + 1) ≤ 4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4 := by
      have ha := mul_le_mul hB11 (mul_le_mul hK1_K hrho1_1 (by positivity) (by positivity)) (by positivity) (by positivity)
      have hb := mul_le_mul_of_nonneg_left hKρ1 (show 0 ≤ 60006 * l2 ^ 2 by positivity)
      have hrew1 : 10001 * l2 ^ 2 * (3 * (p.K : ℝ) * (2 * (ρ1 : ℝ))) = 60006 * l2 ^ 2 * ((p.K : ℝ) * (ρ1 : ℝ)) := by ring
      have hrew2 : 60006 * l2 ^ 2 * (64 * (p.W1 : ℝ) / l2 ^ 6) = 3840384 * ((p.W1 : ℝ) / l2 ^ 4) := by field_simp [hl2_ne]; ring
      have hnn : 0 ≤ (p.W1 : ℝ) / l2 ^ 4 := by positivity
      linarith only [ha, hb, hrew1, hrew2, hnn,
        show ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * ((ρ1 : ℝ) + 1) = ((p.B1 : ℝ) + 1) * (((K : ℝ) + 1) * ((ρ1 : ℝ) + 1)) by ring,
        show 4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4 = 4 * 10 ^ 6 * ((p.W1 : ℝ) / l2 ^ 4) by ring]
    have hA : (TmS2 : ℝ) + (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) ≤ 4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 := by
      have h1 : (TmS2 : ℝ) ≤ 3 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 := by
        have hTm2 : (TmS2 : ℝ) ≤ 10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
          dsimp only [TmS2]; rw [hB3_eq]; exact c.hTmS2_hi
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 10 ^ 5 * Cm * (p.Q : ℝ) by positivity)) (show 0 ≤ l2 * l3 by positivity)
        linarith only [hTm2, hm, show 10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * (l2 * l3) = 10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
          show 10 ^ 5 * Cm * (p.Q : ℝ) * (300 * l1) * (l2 * l3) = 3 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 by ring]
      have h2 : (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) ≤ 16000 * Cm * (p.Q : ℝ) * l1 * l2 * l3 := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_left c.hW_hi hQ_pos.le) hLr1 (by positivity) (by positivity)
        have hcm : (1 : ℝ) ≤ Cm * l3 := by nlinarith only [c.hc2.hCm1, c.hc2.hl3]
        have hb := mul_le_mul_of_nonneg_left hcm (show 0 ≤ (p.Q : ℝ) * (4000 * l1) * (4 * l2) by positivity)
        linarith only [ha, hb, show (p.Q : ℝ) * (4000 * l1) * (4 * l2) * (Cm * l3) = 16000 * Cm * (p.Q : ℝ) * l1 * l2 * l3 by ring]
      have hnn : 0 ≤ Cm * (p.Q : ℝ) * l1 * l2 * l3 := by positivity
      linarith only [h1, h2, hnn]
    have hB : ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) + (TmW : ℝ) * (L_r1 : ℝ) ≤
        4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 := by
      have hW2c : (W : ℝ) ^ 2 + (chMax : ℝ) ≤ 1.7 * 10 ^ 7 * l1 ^ 2 := by
        nlinarith only [c.hW_hi, c.hc2.hChMax_hi, Nat.cast_nonneg (α := ℝ) W]
      have h1 := mul_le_mul hrho3_1 hW2c (by positivity) (by positivity)
      have h1' : 2 * (p.W3 : ℝ) / l1 ^ 12 * (1.7 * 10 ^ 7 * l1 ^ 2) = 3.4 * 10 ^ 7 * (p.W3 : ℝ) / l1 ^ 10 := by
        field_simp [hl1_ne]; ring
      have h2 : (TmW : ℝ) * (L_r1 : ℝ) ≤ 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 := by
        have := mul_le_mul c.hTmW_hi hLr1 (by positivity) (by positivity)
        linarith only [this, show 10 ^ 9 * Cm * l1 * l2 * (4 * l2) = 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 by ring]
      have h3 : 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 ≤ 10 ^ 6 * Cm * (p.W3 : ℝ) / l1 ^ 10 := by
        rw [le_div_iff₀ (by positivity)]
        have hl2l1 : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
        have h13 : l1 * l2 ^ 2 * l1 ^ 10 ≤ l1 ^ 13 := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2l1 hl1_pos.le) (pow_nonneg hl1_pos.le 10)
          linarith only [this, show l1 * l1 ^ 2 * l1 ^ 10 = l1 ^ 13 by ring]
        have h7 : (4 * 10 ^ 9 : ℝ) ≤ 10 ^ 6 * l1 ^ 7 :=
          le_trans (by norm_num : (4 * 10 ^ 9 : ℝ) ≤ 10 ^ 6 * (20000 : ℝ) ^ 7)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) c.hc2.hl1 7) (by positivity))
        have hb : 4 * 10 ^ 9 * (l1 * l2 ^ 2 * l1 ^ 10) ≤ 10 ^ 6 * (p.W3 : ℝ) := by
          have := mul_le_mul h7 h13 (by positivity) (by positivity)
          have hw := mul_le_mul_of_nonneg_left hW3_20 (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
          linarith only [this, hw, show 10 ^ 6 * l1 ^ 7 * l1 ^ 13 = 10 ^ 6 * l1 ^ 20 by ring]
        have hc := mul_le_mul_of_nonneg_left hb hCm_nn
        linarith only [hc, show Cm * (4 * 10 ^ 9 * (l1 * l2 ^ 2 * l1 ^ 10)) = 4 * 10 ^ 9 * Cm * l1 * l2 ^ 2 * l1 ^ 10 by ring,
          show Cm * (10 ^ 6 * (p.W3 : ℝ)) = 10 ^ 6 * Cm * (p.W3 : ℝ) by ring]
      have hW310_nn : 0 ≤ (p.W3 : ℝ) / l1 ^ 10 := by positivity
      have h1cm : 3.4 * 10 ^ 7 * (p.W3 : ℝ) / l1 ^ 10 ≤ 3.4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 := by
        have hm := mul_le_mul_of_nonneg_left c.hc2.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.4 * 10 ^ 7) hW310_nn)
        linarith only [hm, show 3.4 * 10 ^ 7 * ((p.W3 : ℝ) / l1 ^ 10) * 1 = 3.4 * 10 ^ 7 * (p.W3 : ℝ) / l1 ^ 10 by ring,
          show 3.4 * 10 ^ 7 * ((p.W3 : ℝ) / l1 ^ 10) * Cm = 3.4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 by ring]
      have hCmW310 : 0 ≤ Cm * (p.W3 : ℝ) / l1 ^ 10 := by positivity
      linarith only [h1, h1', h1cm, h2, h3, hCmW310,
        show 3.4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 = 3.4 * 10 ^ 7 * (Cm * (p.W3 : ℝ) / l1 ^ 10) by ring,
        show 10 ^ 6 * Cm * (p.W3 : ℝ) / l1 ^ 10 = 10 ^ 6 * (Cm * (p.W3 : ℝ) / l1 ^ 10) by ring,
        show 4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10 = 4 * 10 ^ 7 * (Cm * (p.W3 : ℝ) / l1 ^ 10) by ring]
    have hP1 : (4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3) ≤
        10 ^ 21 * Cm * Tgt := by
      have hrew : (4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3) =
          1.6 * 10 ^ 14 * Cm * ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (l1 * l3 / l2 ^ 3) := by
        rw [hQ_eq]; field_simp [hW1_ne, hl2_ne]; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_W3 (show 0 ≤ 1.6 * 10 ^ 14 * Cm by positivity))
        (show 0 ≤ l1 * l3 / l2 ^ 3 by positivity)
      have h2 : 1.6 * 10 ^ 14 * Cm * (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (l1 * l3 / l2 ^ 3) =
          8 * 10 ^ 19 * Cm * ((L : ℝ) * (l3 / l2 ^ 2)) + 6.4 * 10 ^ 14 * Cm * ((p.W3 : ℝ) * (l1 * l3 / l2 ^ 3)) := by
        field_simp [hl1_ne, hl2_ne]; ring
      have h3 : (L : ℝ) * (l3 / l2 ^ 2) ≤ (L : ℝ) := by
        have hl32 : l3 / l2 ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hl2_pos)).mpr (by nlinarith only [c.hc2.hl3_le_l2, c.hc2.hl2])
        exact mul_le_of_le_one_right (Nat.cast_nonneg L) hl32
      have h4 : (p.W3 : ℝ) * (l1 * l3 / l2 ^ 3) ≤ (N : ℝ) / l1 ^ 3 := by
        have h4a : l1 * l3 / l2 ^ 3 ≤ l1 ^ 15 := by
          have ha : l1 * l3 / l2 ^ 3 ≤ l1 * l3 := div_le_self (by positivity) (one_le_pow₀ (by linarith only [c.hc2.hl2]))
          have hb : l1 * l3 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl3_le_l2, c.hc2.hl2_le_l1, hl1_pos]
          exact le_trans ha (le_trans hb (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
        exact le_trans (mul_le_mul_of_nonneg_left h4a hW3_pos.le) hW3_poly
      have hm1 := mul_le_mul_of_nonneg_left (le_trans h3 hL_le_Tgt) (show 0 ≤ 8 * 10 ^ 19 * Cm by positivity)
      have hm2 := mul_le_mul_of_nonneg_left (le_trans h4 hT3_le) (show 0 ≤ 6.4 * 10 ^ 14 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [h1, h2, hm1, hm2, hCmT,
        show 8 * 10 ^ 19 * Cm * Tgt = 8 * 10 ^ 19 * (Cm * Tgt) by ring,
        show 6.4 * 10 ^ 14 * Cm * Tgt = 6.4 * 10 ^ 14 * (Cm * Tgt) by ring,
        show 10 ^ 21 * Cm * Tgt = 10 ^ 21 * (Cm * Tgt) by ring]
    have hP2 : (4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) ≤
        10 ^ 21 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith only [c.hc2.hW1_hi, c.hc2.hl1]
      have h1 : (p.W1 : ℝ) / l2 ^ 4 ≤ l1 := le_trans (div_le_self hW1_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl2]))) hW1_l1
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 6))
        (show 0 ≤ (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) by positivity)
      have hrew : 4 * 10 ^ 6 * l1 * ((cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10)) =
          1.6 * 10 ^ 14 * Cm * (((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 9) := by field_simp [hl1_ne]; ring
      have h3 : ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 9 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 9 + 4 * (N : ℝ) / l1 ^ 3 := by
        have ha := div_le_div_of_nonneg_right hJ_W3 (pow_nonneg hl1_pos.le 9)
        have hb : (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) / l1 ^ 9 =
            5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 10 + 4 * (p.W3 : ℝ) / l1 ^ 9 := by field_simp [hl1_ne]
        have hc : 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 10 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 9 := by
          have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hL_2N c.hc2.hl2_le_l1 hl2_pos.le (mul_nonneg (by norm_num) hN_pos.le)) (by norm_num : (0 : ℝ) ≤ 5 * 10 ^ 5)) (pow_nonneg hl1_pos.le 10)
          have hr : 5 * 10 ^ 5 * (2 * (N : ℝ) * l1) / l1 ^ 10 = 10 ^ 6 * (N : ℝ) / l1 ^ 9 := by field_simp [hl1_ne]; ring
          linarith only [hm, hr, show 5 * 10 ^ 5 * ((L : ℝ) * l2) / l1 ^ 10 = 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 10 by ring]
        have hd' : 4 * (p.W3 : ℝ) / l1 ^ 9 ≤ 4 * (N : ℝ) / l1 ^ 3 := by
          have ha' : (p.W3 : ℝ) / l1 ^ 9 ≤ (p.W3 : ℝ) * l1 ^ 15 := by
            rw [div_le_iff₀ (pow_pos hl1_pos 9)]
            have h24 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [c.hc2.hl1]) : (1 : ℝ) ≤ l1 ^ 24) hW3_pos.le
            linarith only [h24, show (p.W3 : ℝ) * l1 ^ 15 * l1 ^ 9 = (p.W3 : ℝ) * l1 ^ 24 by ring]
          linarith only [ha', hW3_poly, show 4 * (p.W3 : ℝ) / l1 ^ 9 = 4 * ((p.W3 : ℝ) / l1 ^ 9) by ring,
            show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
        linarith only [ha, hb, hc, hd']
      have h9to3 := hPow_to_3 9 (by decide)
      have h4 : 10 ^ 6 * (N : ℝ) / l1 ^ 9 + 4 * (N : ℝ) / l1 ^ 3 ≤ (10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3) := by
        linarith only [h9to3, show 10 ^ 6 * (N : ℝ) / l1 ^ 9 = 10 ^ 6 * ((N : ℝ) / l1 ^ 9) by ring,
          show 4 * (N : ℝ) / l1 ^ 3 = 4 * ((N : ℝ) / l1 ^ 3) by ring]
      have hm := mul_le_mul_of_nonneg_left (le_trans h3 h4) (show 0 ≤ 1.6 * 10 ^ 14 * Cm by positivity)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [h2, hrew, hm, hN3_nn,
        show (4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) =
          4 * 10 ^ 6 * ((p.W1 : ℝ) / l2 ^ 4) * ((cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10)) by ring,
        show 1.6 * 10 ^ 14 * Cm * ((10 ^ 6 + 4) * ((N : ℝ) / l1 ^ 3)) = 1.6 * 10 ^ 14 * (10 ^ 6 + 4) * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 21 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 21 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hfull := mul_le_mul (mul_le_mul_of_nonneg_right hpre (Nat.cast_nonneg (cpJ cp))) (add_le_add hA hB) (by positivity) (by positivity)
    have hrew_l : ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) =
        ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * ((ρ1 : ℝ) + 1) * (cpJ cp : ℝ) := by ring
    have hrew_r : 4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4 * (cpJ cp : ℝ) *
        (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3 + 4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) =
        (4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.Q : ℝ) * l1 * l2 * l3) +
        (4 * 10 ^ 6 * (p.W1 : ℝ) / l2 ^ 4) * (cpJ cp : ℝ) * (4 * 10 ^ 7 * Cm * (p.W3 : ℝ) / l1 ^ 10) := by ring
    rw [hrew_l]
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 21) hCm_nn)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hfull, hrew_r, hP1, hP2, hT3m, hCmT,
      show 10 ^ 21 * Cm * Tgt = 10 ^ 21 * (Cm * Tgt) by ring,
      show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring]
  -- Group 4: `(B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ)`
  have hT4 : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) ≤
      2 * 10 ^ 25 * Cm * Tgt := by
    have h1 : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) (Real.rpow_nonneg hl1_pos.le (1 - κ'))
      linarith only [hTmS1_hi, this, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 ^ (1 - κ') = 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') by ring]
    have h2 : (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ) ≤ 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 := by
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 * l2 := by
        have h4 : (4000 : ℝ) ≤ 10 ^ 9 * Cm * l2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl2]
        have hW' : (W : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := by
          have hm := mul_le_mul_of_nonneg_right h4 hl1_pos.le
          linarith only [c.hW_hi, hm, show 10 ^ 9 * Cm * l2 * l1 = 10 ^ 9 * Cm * l1 * l2 by ring]
        linarith only [c.hTmW_hi, hW']
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp))) hLQJ (by positivity) (by positivity)
      linarith only [hb, show (cpJ cp : ℝ) * (2 * 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) = 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 by ring]
    have hQJT1 : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) ≤ 10 ^ 18 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l1 ^ (1 - κ') := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 6000 * Cm by positivity)) hQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l1 ^ (1 - κ') by positivity)
      have hb : 6000 * Cm * (10001 * l2 ^ 2) * (10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          60006 * 10 ^ 12 * Cm * ((L : ℝ) * l2 ^ 3 * (l1 ^ (1 - κ') / l1)) +
          240024 * 10 ^ 3 * Cm * ((p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ')) := by field_simp [hl1_ne]; ring
      have hpow_simp : l1 ^ (1 - κ') / l1 = 1 / l1 ^ κ' := by
        rw [Real.rpow_sub hl1_pos, Real.rpow_one, div_div, mul_comm, ← div_div, div_self hl1_ne]
      have hc : (L : ℝ) * l2 ^ 3 * (l1 ^ (1 - κ') / l1) ≤ (L : ℝ) := by
        rw [hpow_simp, mul_one_div]
        have h36 : l2 ^ 3 / l1 ^ κ' ≤ l2 ^ 6 / l1 ^ κ' :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide : 3 ≤ 6)) (Real.rpow_nonneg hl1_pos.le _)
        have hle1 : l2 ^ 3 / l1 ^ κ' ≤ 1 := le_trans h36 hl2_6_div_k
        have hm := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg L)
        linarith only [hm, show (L : ℝ) * (l2 ^ 3 / l1 ^ κ') = (L : ℝ) * l2 ^ 3 / l1 ^ κ' by ring]
      have hd' : (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ (N : ℝ) / l1 ^ 3 := by
        have h1' : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have h2' : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 15 := by
          have h22 : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_right h22 hl1_pos.le) h1' (Real.rpow_nonneg hl1_pos.le _) (by positivity)
          exact le_trans (by linarith only [h4, show l1 ^ 2 * l1 * l1 = l1 ^ 4 by ring] : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 4)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (by
          have := mul_le_mul_of_nonneg_left h2' hW3_pos.le
          linarith only [this, show (p.W3 : ℝ) * (l2 ^ 2 * l1 * l1 ^ (1 - κ')) = (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') by ring]) hW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hL_le_Tgt) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 60006 * 10 ^ 12) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240024 * 10 ^ 3) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 6000 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l1 ^ (1 - κ') by ring,
        show 60006 * 10 ^ 12 * Cm * Tgt = 60006 * 10 ^ 12 * (Cm * Tgt) by ring,
        show 240024 * 10 ^ 3 * Cm * Tgt = 240024 * 10 ^ 3 * (Cm * Tgt) by ring,
        show 10 ^ 18 * Cm * Tgt = 10 ^ 18 * (Cm * Tgt) by ring]
    have hQJT2 : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) ≤ 10 ^ 25 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * ((p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l2 ^ 2 * l3) := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 2 * 10 ^ 11 * Cm by positivity)) hQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l2 ^ 2 * l3 by positivity)
      have hb : 2 * 10 ^ 11 * Cm * (10001 * l2 ^ 2) * (10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (l1 * l2 ^ 2 * l3) =
          20002 * 10 ^ 20 * Cm * ((L : ℝ) * (l2 ^ 5 * l3 / l1)) +
          80008 * 10 ^ 11 * Cm * ((p.W3 : ℝ) * l2 ^ 4 * l1 * l3) := by field_simp [hl1_ne]; ring
      have hc : (L : ℝ) * (l2 ^ 5 * l3 / l1) ≤ (L : ℝ) := by
        have h1' : l2 ^ 5 * l3 / l1 ≤ l2 ^ 6 / l1 :=
          div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (pow_nonneg hl2_pos.le 5); linarith only [this, show l2 ^ 5 * l2 = l2 ^ 6 by ring]) hl1_pos.le
        exact mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans h1' hl2_6_div_l1)
      have hd' : (p.W3 : ℝ) * l2 ^ 4 * l1 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
        have h2' : l2 ^ 4 * l1 * l3 ≤ l1 ^ 15 := by
          have h4 := pow_le_pow_left₀ hl2_pos.le c.hc2.hl2_le_l1 4
          have h3 : l3 ≤ l1 := le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1
          have hm := mul_le_mul (mul_le_mul_of_nonneg_right h4 hl1_pos.le) h3 hl3_pos.le (by positivity)
          exact le_trans (by linarith only [hm, show l1 ^ 4 * l1 * l1 = l1 ^ 6 by ring] : l2 ^ 4 * l1 * l3 ≤ l1 ^ 6)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (by have := mul_le_mul_of_nonneg_left h2' hW3_pos.le; linarith only [this, show (p.W3 : ℝ) * (l2 ^ 4 * l1 * l3) = (p.W3 : ℝ) * l2 ^ 4 * l1 * l3 by ring]) hW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hL_le_Tgt) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20002 * 10 ^ 20) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 80008 * 10 ^ 11) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 20002 * 10 ^ 20 * Cm * Tgt = 20002 * 10 ^ 20 * (Cm * Tgt) by ring,
        show 80008 * 10 ^ 11 * Cm * Tgt = 80008 * 10 ^ 11 * (Cm * Tgt) by ring,
        show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring]
    have hfull := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ ((p.B1 : ℝ) + 1) * (p.Q : ℝ) by positivity)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hfull, hQJT1, hQJT2, hCmT,
      show ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') + 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
        ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) +
        ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) by ring,
      show 10 ^ 18 * Cm * Tgt = 10 ^ 18 * (Cm * Tgt) by ring,
      show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
      show 2 * 10 ^ 25 * Cm * Tgt = 2 * 10 ^ 25 * (Cm * Tgt) by ring]
  -- Group 5: remaining Stage 4 + decode + flag-merge + S*W^2 terms
  have hT5 :
      ((p.B1 : ℝ) + 1) *
        ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2) +
      ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) +
      ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
      ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤
      10 ^ 26 * Cm * Tgt := by
    have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
      have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
      have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.2.2.2.2.1
      exact_mod_cast this
    have hQnumW3 : (p.Q : ℝ) * (numW3 : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
      have ha := mul_le_mul_of_nonneg_left hnumW3 hQ_pos.le
      have hrew : (p.Q : ℝ) * ((L : ℝ) / (p.W3 : ℝ)) = (L : ℝ) * (1 / (p.W1 : ℝ)) := by
        rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
      have hb := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
      linarith only [ha, hrew, hb, show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
    have hB2R4W : (p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ) ≤ 6000 * l1 := by
      have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
      have hB2R4 : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ 2 * l1 := by
        have h1 : p.B2 * p.R4 ≤ p.N1hat := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : (p.N1hat : ℝ) ≤ 2 * l1 := (thm1ThresholdN0_spec c.hN0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact le_trans (by exact_mod_cast h1) h2
      have hR4 : (p.R4 : ℝ) ≤ 1000 * l1 := by linarith only [c.hc2.hR4_hi, c.hc2.hl2_le_l1]
      have hB2 : (p.B2 : ℝ) ≤ l1 := c.hc2.hB2_hi
      have hW' : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
      linarith only [hB2R4, hR4, hB2, hW', c.hc2.hl1]
    have hB2len : (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) ≤ 3 * l1 ^ 2 := by
      have h1 : ((natEnc p.B2).length : ℝ) + 1 ≤ 3 * l1 := by
        have hle : (natEnc p.B2).length ≤ p.B2 := by rw [natEnc_length]; exact Nat.size_le.mpr Nat.lt_two_pow_self
        have hcast : ((natEnc p.B2).length : ℝ) ≤ (p.B2 : ℝ) := by exact_mod_cast hle
        linarith only [hcast, c.hc2.hB2_hi, c.hc2.hl1]
      have hm := mul_le_mul c.hc2.hB2_hi h1 (by positivity) hl1_pos.le
      linarith only [hm, show l1 * (3 * l1) = 3 * l1 ^ 2 by ring]
    have hinner :
        (p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
        ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
        (W : ℝ) ^ 2 ≤
        10 ^ 16 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + (p.W3 : ℝ) * l1 ^ 3) := by
      have h1 : (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) ≤
          6 * 10 ^ 12 * (L : ℝ) * l2 / l1 + 2.4 * 10 ^ 4 * (p.W3 : ℝ) * l1 := by
        have hm := mul_le_mul hQJ_le hB2R4W (by positivity) (by positivity)
        have hr : (10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (6000 * l1) =
            6 * 10 ^ 12 * (L : ℝ) * l2 / l1 + 2.4 * 10 ^ 4 * (p.W3 : ℝ) * l1 := by field_simp [hl1_ne]; ring
        linarith only [hm, hr]
      have h2 : (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) ≤
          4 * 10 ^ 14 * (L : ℝ) * l2 ^ 2 * l3 / l1 + 1.6 * 10 ^ 6 * (p.W3 : ℝ) * l1 * l2 * l3 := by
        have hm := mul_le_mul (mul_le_mul hQJ_le c.hW_hi (Nat.cast_nonneg W) (by positivity)) hLout (Nat.cast_nonneg L_out) (by positivity)
        have hr : (10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (4000 * l1) * (100 * l2 * l3) =
            4 * 10 ^ 14 * (L : ℝ) * l2 ^ 2 * l3 / l1 + 1.6 * 10 ^ 6 * (p.W3 : ℝ) * l1 * l2 * l3 := by field_simp [hl1_ne]; ring
        linarith only [hm, hr]
      have h3 : (p.Q : ℝ) * (numW3 : ℝ) * (L_out : ℝ) ≤ 2 * 10 ^ 5 * (L : ℝ) * l2 * l3 / l1 := by
        have hm := mul_le_mul hQnumW3 hLout (Nat.cast_nonneg L_out) (by positivity)
        linarith only [hm, show 2000 * (L : ℝ) / l1 * (100 * l2 * l3) = 2 * 10 ^ 5 * (L : ℝ) * l2 * l3 / l1 by ring]
      have h4 : (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) ≤ 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 3 := by
        have hm := mul_le_mul (mul_le_mul hQ_le_W3 c.hTmW_hi (Nat.cast_nonneg TmW) hW3_pos.le) hLout (Nat.cast_nonneg L_out) (by positivity)
        have hl : l1 * l2 * (l2 * l3) ≤ l1 ^ 3 := by
          have ha : l2 ^ 2 * l3 ≤ l1 ^ 2 := by
            have h1' : l2 ^ 2 ≤ l1 * l1 := by rw [sq]; exact mul_le_mul c.hc2.hl2_le_l1 c.hc2.hl2_le_l1 hl2_pos.le hl1_pos.le
            have h2' : l2 ^ 3 ≤ l1 ^ 2 := by
              have h3' : l2 / 3 ≤ l1 ^ ((1 : ℝ) / 3) := by
                have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl1_pos ((1 : ℝ) / 3))
                rw [Real.log_rpow hl1_pos] at this; change Real.log l1 / 3 ≤ l1 ^ ((1 : ℝ) / 3); linarith only [this]
              have hb := pow_le_pow_left₀ (by positivity) h3' 3
              rw [← Real.rpow_natCast (l1 ^ _), ← Real.rpow_mul hl1_pos.le] at hb
              have hsimp : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
              rw [hsimp, Real.rpow_one] at hb
              have h27 : l2 ^ 3 ≤ 27 * l1 := by linarith only [hb, show (l2 / 3) ^ 3 = l2 ^ 3 / 27 by ring]
              nlinarith only [h27, c.hc2.hl1]
            have h3'' : l2 ^ 2 * l3 ≤ l2 ^ 3 := by
              have := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (sq_nonneg l2); linarith only [this, show l2 ^ 2 * l2 = l2 ^ 3 by ring]
            linarith only [h2', h3'']
          have := mul_le_mul_of_nonneg_left ha hl1_pos.le
          linarith only [this, show l1 * (l2 ^ 2 * l3) = l1 * l2 * (l2 * l3) by ring, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
        have hm2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 10 ^ 11 * Cm * (p.W3 : ℝ) by positivity)
        linarith only [hm, hm2, show (p.W3 : ℝ) * (10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) = 10 ^ 11 * Cm * (p.W3 : ℝ) * (l1 * l2 * (l2 * l3)) by ring,
          show 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 3 = 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 3 by ring]
      have h5 : (p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) + (W : ℝ) ^ 2 ≤
          2 * 10 ^ 7 * (p.W3 : ℝ) * l1 ^ 3 := by
        have ha : (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ) ≤ 103 * l1 ^ 2 := by
          have hLout_l1 : (L_out : ℝ) ≤ 100 * l1 ^ 2 := by
            have := mul_le_mul c.hc2.hl2_le_l1 (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le hl1_pos.le
            linarith only [hLout, this, show l1 * l1 = l1 ^ 2 by ring]
          linarith only [hB2len, hLout_l1]
        have hb := mul_le_mul hQ_le_W3 ha (by positivity) hW3_pos.le
        have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 3 := by
          have hWsq : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
          have h1W3 : (1 : ℝ) ≤ (p.W3 : ℝ) * l1 := by
            have hW3_1 : (1 : ℝ) ≤ (p.W3 : ℝ) := by exact_mod_cast ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.1
            nlinarith only [hW3_1, c.hc2.hl1]
          have hm := mul_le_mul_of_nonneg_left h1W3 (show 0 ≤ 16 * 10 ^ 6 * l1 ^ 2 by positivity)
          linarith only [hWsq, hm, show 16 * 10 ^ 6 * l1 ^ 2 * ((p.W3 : ℝ) * l1) = 16 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 3 by ring]
        have h23 : (p.W3 : ℝ) * (103 * l1 ^ 2) ≤ 103 * (p.W3 : ℝ) * l1 ^ 3 := by
          have := mul_le_mul_of_nonneg_left (show l1 ^ 2 ≤ l1 ^ 3 by nlinarith only [c.hc2.hl1]) (show 0 ≤ 103 * (p.W3 : ℝ) by positivity)
          linarith only [this]
        have hnn : 0 ≤ (p.W3 : ℝ) * l1 ^ 3 := by positivity
        linarith only [hb, h23, hW2, hnn]
      have hA_le : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 2 * l3 / l1 := by
        have h1' : (1 : ℝ) ≤ l2 * l3 := by nlinarith only [c.hc2.hl2, c.hc2.hl3]
        have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
        linarith only [hm, show (L : ℝ) * l2 / l1 * (l2 * l3) = (L : ℝ) * l2 ^ 2 * l3 / l1 by ring]
      have hA_le2 : (L : ℝ) * l2 * l3 / l1 ≤ (L : ℝ) * l2 ^ 2 * l3 / l1 := by
        have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (L : ℝ) * l2 * l3 / l1 by positivity)
        linarith only [hm, show (L : ℝ) * l2 * l3 / l1 * l2 = (L : ℝ) * l2 ^ 2 * l3 / l1 by ring]
      have hB_le1 : (p.W3 : ℝ) * l1 ≤ (p.W3 : ℝ) * l1 ^ 3 :=
        mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 3); simpa using this) hW3_pos.le
      have hB_le2 : (p.W3 : ℝ) * l1 * l2 * l3 ≤ (p.W3 : ℝ) * l1 ^ 3 := by
        have h23 : l2 * l3 ≤ l1 ^ 2 := by
          rw [sq]; exact mul_le_mul c.hc2.hl2_le_l1 (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le hl1_pos.le
        have hm := mul_le_mul_of_nonneg_left h23 (mul_nonneg hW3_pos.le hl1_pos.le)
        linarith only [hm, show (p.W3 : ℝ) * l1 * (l2 * l3) = (p.W3 : ℝ) * l1 * l2 * l3 by ring,
          show (p.W3 : ℝ) * l1 * l1 ^ 2 = (p.W3 : ℝ) * l1 ^ 3 by ring]
      set X1 := (L : ℝ) * l2 ^ 2 * l3 / l1
      set X2 := (p.W3 : ℝ) * l1 ^ 3
      have hX1_nn : 0 ≤ X1 := by positivity
      have hX2_nn : 0 ≤ X2 := by positivity
      have hX1_cm : X1 ≤ Cm * X1 := le_mul_of_one_le_left hX1_nn c.hc2.hCm1
      have hX2_cm : X2 ≤ Cm * X2 := le_mul_of_one_le_left hX2_nn c.hc2.hCm1
      have hCmX1 : 0 ≤ Cm * X1 := mul_nonneg hCm_nn hX1_nn
      have hCmX2 : 0 ≤ Cm * X2 := mul_nonneg hCm_nn hX2_nn
      have hsplit : (p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2 =
          (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) +
          2 * ((p.Q : ℝ) * (numW3 : ℝ) * (L_out : ℝ)) +
          (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) +
          ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) + (W : ℝ) ^ 2) := by ring
      rw [hsplit]
      linarith only [h1, h2, h3, h4, h5, hA_le, hA_le2, hB_le1, hB_le2, hX1_cm, hX2_cm, hCmX1, hCmX2,
        show 6 * 10 ^ 12 * (L : ℝ) * l2 / l1 = 6 * 10 ^ 12 * ((L : ℝ) * l2 / l1) by ring,
        show 2.4 * 10 ^ 4 * (p.W3 : ℝ) * l1 = 2.4 * 10 ^ 4 * ((p.W3 : ℝ) * l1) by ring,
        show 4 * 10 ^ 14 * (L : ℝ) * l2 ^ 2 * l3 / l1 = 4 * 10 ^ 14 * X1 by dsimp only [X1]; ring,
        show 1.6 * 10 ^ 6 * (p.W3 : ℝ) * l1 * l2 * l3 = 1.6 * 10 ^ 6 * ((p.W3 : ℝ) * l1 * l2 * l3) by ring,
        show 2 * 10 ^ 5 * (L : ℝ) * l2 * l3 / l1 = 2 * 10 ^ 5 * ((L : ℝ) * l2 * l3 / l1) by ring,
        show 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 3 = 10 ^ 11 * (Cm * X2) by dsimp only [X2]; ring,
        show 2 * 10 ^ 7 * (p.W3 : ℝ) * l1 ^ 3 = 2 * 10 ^ 7 * X2 by dsimp only [X2]; ring,
        show 10 ^ 16 * Cm * (X1 + X2) = 10 ^ 16 * (Cm * X1) + 10 ^ 16 * (Cm * X2) by ring]
    have hP5a : ((p.B1 : ℝ) + 1) * (10 ^ 16 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + (p.W3 : ℝ) * l1 ^ 3)) ≤
        3 * 10 ^ 20 * Cm * Tgt := by
      have hm := mul_le_mul_of_nonneg_right hB11 (show 0 ≤ 10 ^ 16 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + (p.W3 : ℝ) * l1 ^ 3) by positivity)
      have hrew : 10001 * l2 ^ 2 * (10 ^ 16 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + (p.W3 : ℝ) * l1 ^ 3)) =
          1.0001 * 10 ^ 20 * Cm * ((L : ℝ) * (l2 ^ 4 * l3 / l1)) +
          1.0001 * 10 ^ 20 * Cm * ((p.W3 : ℝ) * (l2 ^ 2 * l1 ^ 3)) := by ring
      have hc1 : (L : ℝ) * (l2 ^ 4 * l3 / l1) ≤ (L : ℝ) := by
        have h1' : l2 ^ 4 * l3 / l1 ≤ l2 ^ 6 / l1 :=
          div_le_div_of_nonneg_right (by
            have ha := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (pow_nonneg hl2_pos.le 4)
            have hb : l2 ^ 5 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide)
            linarith only [ha, hb, show l2 ^ 4 * l2 = l2 ^ 5 by ring]) hl1_pos.le
        exact mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans h1' hl2_6_div_l1)
      have hc2 : (p.W3 : ℝ) * (l2 ^ 2 * l1 ^ 3) ≤ (N : ℝ) / l1 ^ 3 := by
        have h5 : l2 ^ 2 * l1 ^ 3 ≤ l1 ^ 15 := by
          have ha : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
          have hb := mul_le_mul_of_nonneg_right ha (pow_nonneg hl1_pos.le 3)
          exact le_trans (by linarith only [hb, show l1 ^ 2 * l1 ^ 3 = l1 ^ 5 by ring] : l2 ^ 2 * l1 ^ 3 ≤ l1 ^ 5)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (mul_le_mul_of_nonneg_left h5 hW3_pos.le) hW3_poly
      have h1m := mul_le_mul_of_nonneg_left (le_trans hc1 hL_le_Tgt) (show 0 ≤ 1.0001 * 10 ^ 20 * Cm by positivity)
      have h2m := mul_le_mul_of_nonneg_left (le_trans hc2 hT3_le) (show 0 ≤ 1.0001 * 10 ^ 20 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hm, hrew, h1m, h2m, hCmT,
        show 1.0001 * 10 ^ 20 * Cm * Tgt = 1.0001 * 10 ^ 20 * (Cm * Tgt) by ring,
        show 3 * 10 ^ 20 * Cm * Tgt = 3 * 10 ^ 20 * (Cm * Tgt) by ring]
    have hP5b : ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 16 * Cm * Tgt := by
      have ha : (p.B1 : ℝ) * (numW1 : ℝ) ≤ 2 * 10 ^ 7 * (L : ℝ) * l2 ^ 2 / l1 := by
        have hm := mul_le_mul c.hc2.hB1_hi hnumW1 (Nat.cast_nonneg _) (by positivity)
        linarith only [hm, show 10000 * l2 ^ 2 * (2000 * (L : ℝ) / l1) = 2 * 10 ^ 7 * (L : ℝ) * l2 ^ 2 / l1 by ring]
      have hb := mul_le_mul (add_le_add ha c.hTmW_hi) hLout (Nat.cast_nonneg _) (by positivity)
      have hrew : (2 * 10 ^ 7 * (L : ℝ) * l2 ^ 2 / l1 + 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) =
          2 * 10 ^ 9 * ((L : ℝ) * (l2 ^ 3 * l3 / l1)) + 10 ^ 11 * Cm * (l1 * l2 ^ 2 * l3) := by ring
      have hc : (L : ℝ) * (l2 ^ 3 * l3 / l1) ≤ (L : ℝ) := by
        have h1' : l2 ^ 3 * l3 / l1 ≤ l2 ^ 6 / l1 :=
          div_le_div_of_nonneg_right (by
            have h4 := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (pow_nonneg hl2_pos.le 3)
            have h6 : l2 ^ 4 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide)
            linarith only [h4, h6, show l2 ^ 3 * l2 = l2 ^ 4 by ring]) hl1_pos.le
        exact mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans h1' hl2_6_div_l1)
      have hd' : l1 * l2 ^ 2 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
        rw [le_div_iff₀ (pow_pos hl1_pos 3)]
        have h1' : l1 * l2 ^ 2 * l3 * l1 ^ 3 ≤ l1 ^ 7 := by
          have ha' : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
          have hb' : l3 ≤ l1 := le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left ha' hl1_pos.le) hb' hl3_pos.le (by positivity)
          have hm2 := mul_le_mul_of_nonneg_right hm (pow_nonneg hl1_pos.le 3)
          linarith only [hm2, show l1 * l1 ^ 2 * l1 * l1 ^ 3 = l1 ^ 7 by ring]
        have h7 : l1 ^ 7 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [h1', h7, c.h150, hN4]
      have hL_cm : (L : ℝ) ≤ Cm * Tgt := le_trans hL_le_Tgt (le_mul_of_one_le_left hTgt_nn c.hc2.hCm1)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (show 0 ≤ 10 ^ 11 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hb, hrew, hc, hL_cm, hdm, hCmT,
        show 10 ^ 11 * Cm * Tgt = 10 ^ 11 * (Cm * Tgt) by ring,
        show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring]
    have hP5c : ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha : (numBad : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) ≤ 4 * 10 ^ 7 * l1 ^ 3 := by
        have h1 : (p.B2 : ℝ) + 1 ≤ 2 * l1 := by linarith only [c.hc2.hB2_hi, c.hc2.hl1]
        have h2 : (W : ℝ) + (L_fl : ℝ) ≤ 4010 * l1 := by linarith only [c.hW_hi, hLfl]
        have h3 := mul_le_mul (mul_le_mul h1 c.hW_hi (by positivity) (by positivity)) h2 (by positivity) (by positivity)
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
        linarith only [h3, hl3_nn, show 2 * l1 * (4000 * l1) * (4010 * l1) = 3208 * 10 ^ 4 * l1 ^ 3 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (4 * 10 ^ 7 * l1 ^ 3) =
          8 * 10 ^ 17 * ((N : ℝ) / l1 ^ 137 + l1 ^ 13) := by field_simp [hl1_ne]; ring
      have h13 : l1 ^ 13 ≤ (N : ℝ) / l1 ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have : l1 ^ 13 * l1 ^ 3 ≤ l1 ^ 150 := by
          rw [show l1 ^ 13 * l1 ^ 3 = l1 ^ 16 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [this, c.h150, hN4]
      have h137 := hPow_to_3 137 (by decide)
      have hd' : ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 8 * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (cpS cp : ℝ) + 1 ≤ 5 * l1 := by linarith only [hS_hi, c.hc2.hl1]
        have h2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : l1 ^ 3 ≤ l1 ^ 13 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [h3, h4, h13, hN3_nn, show 5 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 8 * 10 ^ 7 * l1 ^ 3 by ring]
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hc2.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [hc, hrew, h13, h137, hd', hN3_cm, hCmN3,
        show ((numBad : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ))) =
          ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) by ring,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have h5a := mul_le_mul_of_nonneg_left hinner (show 0 ≤ (p.B1 : ℝ) + 1 by positivity)
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 20) hCm_nn)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [h5a, hP5a, hP5b, hP5c, hT3m, hCmT,
      show 3 * 10 ^ 20 * Cm * Tgt = 3 * 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  have hcast : (mcTimeBudget M cp L x0 pairs W ρ1 ρ3 : ℝ) =
      ((K : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_rJ : ℝ)) +
      ((Ntot : ℝ) + (K : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ)) +
      ((p.B1 : ℝ) + 1) * ((K : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
        ((TmS2 : ℝ) + (p.Q : ℝ) * (W : ℝ) * (L_r1 : ℝ) + ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
          (TmW : ℝ) * (L_r1 : ℝ)) +
      ((p.B1 : ℝ) + 1) * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) +
      (((p.B1 : ℝ) + 1) *
          ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
              (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2) +
        ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) +
        ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2) := by
    unfold mcTimeBudget
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR2 : cpR2 cp = p.R2 := rfl
    have hcpPf2 : cpPf2 cp = p.irredF2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [K, Ntot, numW3, numW1, numBad, mcNumBad, chMax, L_N, L_r1, L_rJ, L_QJ, L_fl, L_out, TmS1, TmS2, TmW]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR2, hcpPf2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 33 * Cm * Tgt
  have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 24 + 10 ^ 20) hCm_nn)
  have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
  linarith only [hT1, hT2, hT3, hT4, hT5, hT3m, hCmT,
    show 10 ^ 24 * Cm * ((N : ℝ) / l1 ^ 3) + 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = (10 ^ 24 + 10 ^ 20) * Cm * ((N : ℝ) / l1 ^ 3) by ring,
    show (10 ^ 24 + 10 ^ 20) * Cm * Tgt = (10 ^ 24 + 10 ^ 20) * (Cm * Tgt) by ring,
    show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
    show 2 * 10 ^ 25 * Cm * Tgt = 2 * 10 ^ 25 * (Cm * Tgt) by ring,
    show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring,
    show 10 ^ 33 * Cm * Tgt = 10 ^ 33 * (Cm * Tgt) by ring]

set_option maxHeartbeats 1200000 in
/-- Master Theorem 1 bound on `mcSpaceBudget` for any recursive node `(X, L)` and outer pair list. -/
lemma thm1_mcSpaceBudget_le
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    (x0 : ℕ) (pairs : List (List ℕ × List ℕ))
    (hK : (pairs.length : ℝ) ≤ 2 * ((computeSieveParams N).K : ℝ))
    (hNtot : (((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) ≤
      20 * ((computeSieveParams N).K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2))
    (hNB : (mcNumBad (thm1OuterConvParams (computeSieveParams N) L) x0 pairs : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (mcSpaceBudget M (thm1OuterConvParams p L) L x0 pairs (thm1WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 20 * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  set p := computeSieveParams N
  set cp := thm1OuterConvParams p L
  set W := thm1WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set Stgt := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
  have hd := ctx_derived c.hc2; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, _,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, _, _, _, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < (computeSieveParams N).K by have := c.hK4; omega)
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by
      have : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [c.hc2.hl2]); linarith only [this]
    exact le_trans c.hK_hi (div_le_self hl1_pos.le h7)
  have hib := thm1_interval_conv_bounds c hinv; dsimp only at hib
  rcases hib with ⟨hL_4NK, hL_2N, hJ4n, _, _, _, hJ_hi, _, _, _, _⟩
  have hB3_eq : cpB3 cp = thm1ConvB3 p := rfl
  have hTmS1_hi : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 20 * Cm * (cpJ cp : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') := by
    rw [hB3_eq]; exact thm1_TmS1_le c Nat.one_le_two_pow hJ4n
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.2.2.2.2.1
    exact_mod_cast this
  have hS_nn : 0 ≤ Stgt := by positivity
  have hN_div_l1_le : (N : ℝ) / l1 ^ 3 ≤ Stgt := by
    have h1 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 ^ 2 :=
      div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hl1_pos) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
    have h2 : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
    linarith only [h1, h2]
  have hL_l2_l1_le : (L : ℝ) * l2 / l1 ≤ 4 * Stgt := by
    have h1 : (L : ℝ) * l2 / l1 ≤ 4 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_4NK hl2_pos.le) hl1_pos.le
      linarith only [hm, show 4 * (N : ℝ) / (p.K : ℝ) * l2 / l1 = 4 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) by ring]
    have h2 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
      linarith only [hm, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
    have h3 : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
    linarith only [h1, h2, h3]
  have hL_l2sq_l1_le : (L : ℝ) * l2 ^ 2 / l1 ≤ 4 * Stgt := by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_4NK (sq_nonneg l2)) hl1_pos.le
    have h3 : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
    linarith only [hm, h3, show 4 * (N : ℝ) / (p.K : ℝ) * l2 ^ 2 / l1 = 4 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) by ring]
  have hL_div_l1_le : (L : ℝ) / l1 ≤ 4 * Stgt := by
    have h1 : (L : ℝ) / l1 ≤ (L : ℝ) * l2 / l1 := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
      linarith only [hm, show (L : ℝ) / l1 * l2 = (L : ℝ) * l2 / l1 by ring]
    linarith only [h1, hL_l2_l1_le]
  have hW3_poly : (p.W3 : ℝ) * l1 ^ 15 ≤ Stgt := by
    have h1 : (p.W3 : ℝ) * l1 ^ 15 ≤ (N : ℝ) / l1 ^ 150 * l1 ^ 15 :=
      mul_le_mul_of_nonneg_right (le_trans c.hc2.hW3_N hN16) (pow_nonneg hl1_pos.le 15)
    have h2 : (N : ℝ) / l1 ^ 150 * l1 ^ 15 = (N : ℝ) / l1 ^ 135 := by field_simp [hl1_ne]
    have h3 : (N : ℝ) / l1 ^ 135 ≤ (N : ℝ) / l1 ^ 3 :=
      div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
    linarith only [h1, h2, h3, hN_div_l1_le]
  have hJ_W3 : (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hJ_hi hW3_pos.le
    have h2 : (10 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * (p.W3 : ℝ) =
        10 * (L : ℝ) * (1 / (p.B2 : ℝ)) + 4 * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 10 * (L : ℝ) by positivity)
    linarith only [h1, h3, show 10 * (L : ℝ) * (50000 * l2 / l1) = 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 by ring]
  have hQJ_le : (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ) := by
    have h1 : (p.Q : ℝ) * (cpJ cp : ℝ) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) * (2000 / l1) =
        10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 8000 * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 8000 * (p.W3 : ℝ) / l1 ≤ 4 * (p.W3 : ℝ) := by rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hc2.hl1, hW3_pos]
    linarith only [h2, h3, h4]
  have hW_hi : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
  have hQJW : (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) ≤ 2 * 10 ^ 13 * Stgt := by
    have h1 := mul_le_mul hQJ_le hW_hi (Nat.cast_nonneg _) (by positivity)
    have hrew : (10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 4 * (p.W3 : ℝ)) * (4000 * l1) =
        4 * 10 ^ 12 * ((L : ℝ) * l2 / l1) + 16000 * ((p.W3 : ℝ) * l1) := by field_simp [hl1_ne]; ring
    have h3 : (p.W3 : ℝ) * l1 ≤ Stgt := le_trans (mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 15); simpa using this) hW3_pos.le) hW3_poly
    linarith only [h1, hrew, hL_l2_l1_le, h3, hS_nn]
  have hKρ3JW : ((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) ≤ 10 ^ 12 * Stgt := by
    have hK4R : (4 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast c.hK4
    have hK1 : (pairs.length : ℝ) + 1 ≤ 3 * l1 := by linarith only [hK, hK4R, hK_le_l1]
    have h1 := mul_le_mul (mul_le_mul hK1 hrho3_1 (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left hW_hi (Nat.cast_nonneg (cpJ cp))) (by positivity) (by positivity)
    have hrew : 3 * l1 * (2 * (p.W3 : ℝ) / l1 ^ 12) * ((cpJ cp : ℝ) * (4000 * l1)) =
        24000 * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 := by field_simp [hl1_ne]; ring
    have h2 := mul_le_mul_of_nonneg_left hJ_W3 (show 0 ≤ 24000 / l1 ^ 10 by positivity)
    have hrew2 : 24000 / l1 ^ 10 * (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) =
        1.2 * 10 ^ 10 * ((L : ℝ) * l2 / l1 ^ 11) + 96000 * ((p.W3 : ℝ) / l1 ^ 10) := by field_simp [hl1_ne]; ring
    have h3 : (L : ℝ) * l2 / l1 ^ 11 ≤ 4 * Stgt := by
      have ha : (L : ℝ) * l2 / l1 ^ 11 ≤ (L : ℝ) * l2 / l1 :=
        div_le_div_of_nonneg_left (by positivity) hl1_pos (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 11); simpa using this)
      linarith only [ha, hL_l2_l1_le]
    have h4 : (p.W3 : ℝ) / l1 ^ 10 ≤ Stgt := by
      have h4a : (p.W3 : ℝ) / l1 ^ 10 ≤ (p.W3 : ℝ) * l1 ^ 15 := by
        rw [div_le_iff₀ (pow_pos hl1_pos 10)]
        have h25 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [c.hc2.hl1]) : (1 : ℝ) ≤ l1 ^ 25) hW3_pos.le
        linarith only [h25, show (p.W3 : ℝ) * l1 ^ 15 * l1 ^ 10 = (p.W3 : ℝ) * l1 ^ 25 by ring]
      linarith only [h4a, hW3_poly]
    have hrew3 : ((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) =
        ((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * ((cpJ cp : ℝ) * (W : ℝ)) := by ring
    have hrew4 : 24000 * ((cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 = 24000 / l1 ^ 10 * ((cpJ cp : ℝ) * (p.W3 : ℝ)) := by ring
    rw [hrew3]; linarith only [h1, hrew, hrew4, h2, hrew2, h3, h4, hS_nn]
  have hB1numW1 : (p.B1 : ℝ) * ((L / p.W1 : ℕ) : ℝ) ≤ 8 * 10 ^ 7 * Stgt := by
    have hnum : ((L / p.W1 : ℕ) : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
      have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
      have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
      linarith only [h1, h2, show (L : ℝ) * (1 / (p.W1 : ℝ)) = (L : ℝ) / (p.W1 : ℝ) by ring,
        show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
    have h1 := mul_le_mul c.hc2.hB1_hi hnum (Nat.cast_nonneg _) (by positivity)
    have hrew : 10000 * l2 ^ 2 * (2000 * (L : ℝ) / l1) = 2 * 10 ^ 7 * ((L : ℝ) * l2 ^ 2 / l1) := by ring
    linarith only [h1, hrew, hL_l2sq_l1_le, hS_nn]
  have hJB2 : (cpJ cp : ℝ) * (p.B2 : ℝ) ≤ 20 * (N : ℝ) / l1 ^ 3 + 4 * Stgt := by
    have h1 := mul_le_mul_of_nonneg_right hJ_hi hB2_pos.le
    have hrew : (10 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 4) * (p.B2 : ℝ) =
        10 * (L : ℝ) / (p.W3 : ℝ) + 4 * (p.B2 : ℝ) := by field_simp [hB2_ne]
    have h2 : 10 * (L : ℝ) / (p.W3 : ℝ) ≤ 20 * (N : ℝ) / l1 ^ 3 := by
      have hW3_3 : l1 ^ 3 ≤ (p.W3 : ℝ) := le_trans (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 20)) hW3_20
      exact div_le_div₀ (by positivity) (by linarith only [hL_2N]) (pow_pos hl1_pos 3) hW3_3
    have h3 : (p.B2 : ℝ) ≤ Stgt := by
      have hl1_N3 : l1 ≤ (N : ℝ) / l1 ^ 3 := by
        rw [le_div_iff₀ (pow_pos hl1_pos 3)]
        have h4 : l1 * l1 ^ 3 ≤ l1 ^ 150 := by
          rw [show l1 * l1 ^ 3 = l1 ^ 4 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [h4, c.h150, hN4]
      linarith only [c.hc2.hB2_hi, hl1_N3, hN_div_l1_le]
    linarith only [h1, hrew, h2, h3]
  have hQnumW3 : (p.Q : ℝ) * ((L / p.W3 : ℕ) : ℝ) ≤ 8000 * Stgt := by
    have hnum : ((L / p.W3 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W3 : ℝ) := by rw [le_div_iff₀ hW3_pos]; exact_mod_cast Nat.div_mul_le_self L p.W3
    have h1 := mul_le_mul_of_nonneg_left hnum hQ_pos.le
    have hrew : (p.Q : ℝ) * ((L : ℝ) / (p.W3 : ℝ)) = (L : ℝ) * (1 / (p.W1 : ℝ)) := by rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
    linarith only [h1, hrew, h2, hL_div_l1_le, show (L : ℝ) * (2000 / l1) = 2000 * ((L : ℝ) / l1) by ring, hS_nn]
  have hSmAll : ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) +
      (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) +
      (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 16 * Cm * Mp * Stgt := by
    have h1 : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 10 ^ 11 * Cm * Stgt := by
      have ha : l1 ^ (1 - κ') ≤ l1 := by
        calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_pos])
          _ = l1 := Real.rpow_one _
      have hb : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) ha (by positivity) (by positivity)
        linarith only [hTmS1_hi, this, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
      have hc : (cpJ cp : ℝ) * l1 ^ 2 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 3 + 4 * Stgt := by
        have hJ_le : (cpJ cp : ℝ) ≤ 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 21 + 4 := by
          have ha' : (cpJ cp : ℝ) = ((cpJ cp : ℝ) * (p.W3 : ℝ)) / (p.W3 : ℝ) := by field_simp [hW3_ne]
          rw [ha']
          have hb' := div_le_div_of_nonneg_right hJ_W3 hW3_pos.le
          have hc' : (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 + 4 * (p.W3 : ℝ)) / (p.W3 : ℝ) =
              5 * 10 ^ 5 * (L : ℝ) * l2 / (l1 * (p.W3 : ℝ)) + 4 := by field_simp [hW3_ne, hl1_ne]
          have hd' : 5 * 10 ^ 5 * (L : ℝ) * l2 / (l1 * (p.W3 : ℝ)) ≤ 5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 21 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have := mul_le_mul_of_nonneg_left hW3_20 hl1_pos.le; linarith only [this, show l1 * l1 ^ 20 = l1 ^ 21 by ring]
          linarith only [hb', hc', hd']
        have hmul := mul_le_mul_of_nonneg_right hJ_le (sq_nonneg l1)
        have hrew : (5 * 10 ^ 5 * (L : ℝ) * l2 / l1 ^ 21 + 4) * l1 ^ 2 =
            5 * 10 ^ 5 * ((L : ℝ) * l2) / l1 ^ 19 + 4 * l1 ^ 2 := by field_simp [hl1_ne]
        have h19 : 5 * 10 ^ 5 * ((L : ℝ) * l2) / l1 ^ 19 ≤ 10 ^ 6 * (N : ℝ) / l1 ^ 3 := by
          have hLl2 : (L : ℝ) * l2 ≤ 2 * (N : ℝ) * l1 := mul_le_mul hL_2N c.hc2.hl2_le_l1 hl2_pos.le (mul_nonneg (by norm_num) hN_pos.le)
          have h1' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLl2 (by norm_num : (0 : ℝ) ≤ 5 * 10 ^ 5)) (pow_nonneg hl1_pos.le 19)
          have h2' : 5 * 10 ^ 5 * (2 * (N : ℝ) * l1) / l1 ^ 19 = 10 ^ 6 * ((N : ℝ) / l1 ^ 18) := by field_simp [hl1_ne]; ring
          have h18_3 : (N : ℝ) / l1 ^ 18 ≤ (N : ℝ) / l1 ^ 3 :=
            div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
          linarith only [h1', h2', h18_3, show 10 ^ 6 * (N : ℝ) / l1 ^ 3 = 10 ^ 6 * ((N : ℝ) / l1 ^ 3) by ring]
        have hl2_S : l1 ^ 2 ≤ Stgt := by
          have hl2N : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := by
            rw [le_div_iff₀ (pow_pos hl1_pos 3)]
            have h5 : l1 ^ 2 * l1 ^ 3 ≤ l1 ^ 150 := by
              rw [show l1 ^ 2 * l1 ^ 3 = l1 ^ 5 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
            have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            linarith only [h5, c.h150, hN4]
          linarith only [hl2N, hN_div_l1_le]
        linarith only [hmul, hrew, h19, hl2_S]
      have h1a := mul_le_mul_of_nonneg_left hc (show 0 ≤ 6000 * Cm by positivity)
      have h1b : 10 ^ 6 * (N : ℝ) / l1 ^ 3 + 4 * Stgt ≤ (10 ^ 6 + 4) * Stgt := by
        linarith only [hN_div_l1_le, show 10 ^ 6 * (N : ℝ) / l1 ^ 3 = 10 ^ 6 * ((N : ℝ) / l1 ^ 3) by ring]
      have h1c := mul_le_mul_of_nonneg_left h1b (show 0 ≤ 6000 * Cm by positivity)
      have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
      linarith only [hb, h1a, h1c, hCmS,
        show 6000 * Cm * ((cpJ cp : ℝ) * l1 ^ 2) = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring,
        show 6000 * Cm * ((10 ^ 6 + 4) * Stgt) = 6000 * (10 ^ 6 + 4) * (Cm * Stgt) by ring,
        show 10 ^ 11 * Cm * Stgt = 10 ^ 11 * (Cm * Stgt) by ring]
    have h2 : (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) ≤ 10 ^ 9 * Cm * Stgt := by
      have ha : (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 ≤ 300 * (p.W3 : ℝ) * l1 ^ 15 := by
        have h1' : (thm1ConvB3 p : ℝ) * l2 * l3 ≤ 300 * l1 ^ 3 := by
          have hl23 : l2 * l3 ≤ l1 ^ 2 := by
            rw [sq]; exact mul_le_mul c.hc2.hl2_le_l1 (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le hl1_pos.le
          have hm := mul_le_mul c.hB3_hi hl23 (mul_nonneg hl2_pos.le hl3_pos.le) (mul_nonneg (by norm_num) hl1_pos.le)
          linarith only [hm, show (thm1ConvB3 p : ℝ) * (l2 * l3) = (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
            show 300 * l1 * l1 ^ 2 = 300 * l1 ^ 3 by ring]
        have h2' := mul_le_mul hQ_le_W3 (le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 15)) (by norm_num : (0 : ℝ) ≤ 300)))
          (by positivity) hW3_pos.le
        linarith only [h2', show (p.Q : ℝ) * ((thm1ConvB3 p : ℝ) * l2 * l3) = (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
          show (p.W3 : ℝ) * (300 * l1 ^ 15) = 300 * (p.W3 : ℝ) * l1 ^ 15 by ring]
      have haS : (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 ≤ 300 * Stgt := by
        linarith only [ha, hW3_poly, show 300 * (p.W3 : ℝ) * l1 ^ 15 = 300 * ((p.W3 : ℝ) * l1 ^ 15) by ring]
      have hmul := mul_le_mul_of_nonneg_left haS (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 10 ^ 5 * Cm)
      have hTm2 : (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) ≤ 10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
        rw [hB3_eq]; exact c.hTmS2_hi
      have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
      linarith only [hTm2, hmul, hCmS,
        show 10 ^ 5 * Cm * ((p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3) = 10 ^ 5 * Cm * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
        show 10 ^ 5 * Cm * (300 * Stgt) = 3 * 10 ^ 7 * (Cm * Stgt) by ring,
        show 10 ^ 9 * Cm * Stgt = 10 ^ 9 * (Cm * Stgt) by ring]
    have h3 : (mulTimeBound M (6000 * W) : ℝ) ≤ 10 ^ 9 * Cm * Stgt := by
      have ha : l1 * l2 ≤ Stgt := by
        have h1' : l1 * l2 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h2' : l1 * l2 * l1 ^ 3 ≤ l1 ^ 5 := by
            have := mul_le_mul_of_nonneg_left c.hc2.hl2_le_l1 hl1_pos.le
            have := mul_le_mul_of_nonneg_right this (pow_nonneg hl1_pos.le 3)
            linarith only [this, show l1 * l1 * l1 ^ 3 = l1 ^ 5 by ring]
          have h5 : l1 ^ 5 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [h2', h5, c.h150, hN4]
        linarith only [h1', hN_div_l1_le]
      have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ 10 ^ 9 * Cm by positivity)
      linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
    have hsum := add_le_add (add_le_add h1 h2) h3
    have hprod := mul_le_mul hsum c.hc2.hMp_ge (Nat.cast_nonneg _) (by positivity)
    have hCmMpS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
    linarith only [hprod, hCmMpS,
      show (10 ^ 11 * Cm * Stgt + 10 ^ 9 * Cm * Stgt + 10 ^ 9 * Cm * Stgt) * Mp = (10 ^ 11 + 2 * 10 ^ 9) * (Cm * Mp * Stgt) by ring,
      show 10 ^ 16 * Cm * Mp * Stgt = 10 ^ 16 * (Cm * Mp * Stgt) by ring]
  have hRest : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) +
      (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
      ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
      ((((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) * (W : ℝ) ≤
      10 ^ 16 * Stgt := by
    have h1 : ((((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 6 * Stgt := by
      have hK4R : (4 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast c.hK4
      have hK1 : (pairs.length : ℝ) + 1 ≤ 3 * l1 := by linarith only [hK, hK4R, hK_le_l1]
      have ha : (((pairs.map fun pr => pr.1.length + pr.2.length).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1 ≤ 23 * l1 * ((N : ℝ) / l1 ^ 150) := by
        have h1' : 20 * (p.K : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 * l1 * ((N : ℝ) / l1 ^ 150) :=
          mul_le_mul (by linarith only [hK_le_l1]) hN12 (by positivity) (by positivity)
        have h2' := mul_le_mul hK1 h1_div (by positivity) (by positivity)
        linarith only [hNtot, h1', h2']
      have hb := mul_le_mul ha hW_hi (Nat.cast_nonneg W) (by positivity)
      have hrew : 23 * l1 * ((N : ℝ) / l1 ^ 150) * (4000 * l1) = 92000 * ((N : ℝ) / l1 ^ 148) := by field_simp [hl1_ne]; ring
      have h148 : (N : ℝ) / l1 ^ 148 ≤ Stgt :=
        le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
      linarith only [hb, hrew, h148, hS_nn]
    have h2 : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) +
        (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) ≤ 10 ^ 8 * Stgt := by
      have hρQ : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) ≤ 2 * (p.W3 : ℝ) := by
        have h1' : (ρ1 : ℝ) + 1 ≤ 2 * (p.W1 : ℝ) := by
          have : (1 : ℝ) ≤ (p.W1 : ℝ) := by exact_mod_cast ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.1
          linarith only [hrho1_le, this]
        have hm := mul_le_mul_of_nonneg_right h1' hQ_pos.le
        have hQW : (p.W1 : ℝ) * (p.Q : ℝ) = (p.W3 : ℝ) := by
          change ((computeSieveParams N).W1 : ℝ) * ((computeSieveParams N).Q : ℝ) = ((computeSieveParams N).W3 : ℝ)
          rw [hQ_eq]; field_simp [show ((computeSieveParams N).W1 : ℝ) ≠ 0 from hW1_ne]
        linarith only [hm, hQW, show 2 * (p.W1 : ℝ) * (p.Q : ℝ) = 2 * ((p.W1 : ℝ) * (p.Q : ℝ)) by ring]
      have ha : ((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) ≤ 8000 * Stgt := by
        have hm := mul_le_mul hρQ hW_hi (Nat.cast_nonneg W) (by positivity)
        have hW3l1 : (p.W3 : ℝ) * l1 ≤ Stgt :=
          le_trans (mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 15); simpa using this) hW3_pos.le) hW3_poly
        linarith only [hm, hW3l1, show 2 * (p.W3 : ℝ) * (4000 * l1) = 8000 * ((p.W3 : ℝ) * l1) by ring]
      have hB1len : ((natEnc p.B1).length : ℝ) + 1 ≤ 2 * l1 ^ 2 := by
        have hB1_nat : (natEnc p.B1).length ≤ p.B1 := by rw [natEnc_length]; exact Nat.size_le.mpr Nat.lt_two_pow_self
        have hle : ((natEnc p.B1).length : ℝ) ≤ 10000 * l2 ^ 2 := le_trans (by exact_mod_cast hB1_nat) c.hc2.hB1_hi
        have h100 : 100 * l2 ≤ l1 := by
          have h3' : l2 ≤ 3 * l1 ^ ((1 : ℝ) / 3) := by
            have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl1_pos ((1 : ℝ) / 3))
            rw [Real.log_rpow hl1_pos] at this; change Real.log l1 ≤ 3 * l1 ^ ((1 : ℝ) / 3); linarith only [this]
          have h300 : 300 * l1 ^ ((1 : ℝ) / 3) ≤ l1 := by
            have hcube : (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 ≤ l1 ^ 3 := by
              have hc : (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 = 27 * 10 ^ 6 * l1 := by
                rw [mul_pow, ← Real.rpow_natCast (l1 ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hl1_pos.le]; norm_num; ring
              rw [hc]; have hsq : (27 * 10 ^ 6 : ℝ) ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
              nlinarith only [hsq, hl1_pos]
            by_contra hlt; push Not at hlt
            have hsq : l1 ^ 2 < (300 * l1 ^ ((1 : ℝ) / 3)) ^ 2 := by nlinarith only [hlt, hl1_pos]
            have hlt3 : l1 ^ 3 < (300 * l1 ^ ((1 : ℝ) / 3)) ^ 3 := by nlinarith only [hsq, hlt, hl1_pos]
            linarith only [hcube, hlt3]
          linarith only [h3', h300]
        have h2' : 10000 * l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [h100, c.hc2.hl2]
        nlinarith only [hle, h2', c.hc2.hl1]
      have hB1_l1 : (p.B1 : ℝ) ≤ 10000 * l1 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2_le_l1, c.hc2.hl2]
      have hb := mul_le_mul hB1_l1 hB1len (by positivity) (by positivity)
      have hR4' : (p.R4 : ℝ) ≤ 1000 * l1 := by linarith only [c.hc2.hR4_hi, c.hc2.hl2_le_l1]
      have hl4_S : l1 ^ 4 ≤ Stgt := by
        have h1' : l1 ^ 4 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h7 : l1 ^ 4 * l1 ^ 3 ≤ l1 ^ 150 := by
            rw [show l1 ^ 4 * l1 ^ 3 = l1 ^ 7 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [h7, c.h150, hN4]
        linarith only [h1', hN_div_l1_le]
      have hl1_4 : l1 ≤ l1 ^ 4 := by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 4); simpa using this
      linarith only [ha, hb, hR4', hl1_4, hl4_S, hS_nn,
        show 10000 * l1 ^ 2 * (2 * l1 ^ 2) = 20000 * l1 ^ 4 by ring]
    have h3 : ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 15 * Stgt := by
      have ha : (mcNumBad cp x0 pairs : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have := mul_le_mul (show (p.B2 : ℝ) + 1 ≤ 2 * l1 by linarith only [c.hc2.hB2_hi, c.hc2.hl1]) hW_hi (by positivity) (by positivity)
        linarith only [this, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (8000 * l1 ^ 2) =
          1.6 * 10 ^ 14 * ((N : ℝ) / l1 ^ 138 + l1 ^ 12) := by field_simp [hl1_ne]; ring
      have h138 : (N : ℝ) / l1 ^ 138 ≤ Stgt :=
        le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
      have h12 : l1 ^ 12 ≤ Stgt := by
        have h1' : l1 ^ 12 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h15 : l1 ^ 12 * l1 ^ 3 ≤ l1 ^ 150 := by
            rw [show l1 ^ 12 * l1 ^ 3 = l1 ^ 15 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [h15, c.h150, hN4]
        linarith only [h1', hN_div_l1_le]
      linarith only [hc, hrew, h138, h12, hS_nn,
        show ((mcNumBad cp x0 pairs : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ)) =
          ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) by ring]
    linarith only [h1, h2, h3, hS_nn]
  have hcast : (mcSpaceBudget M cp L x0 pairs W ρ1 ρ3 : ℝ) =
      2 * (((pairs.length : ℝ) + 1) * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ)) +
      2 * ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ)) +
      (cpJ cp : ℝ) * (p.B2 : ℝ) +
      (p.Q : ℝ) * ((L / p.W3 : ℕ) : ℝ) +
      (p.B1 : ℝ) * ((L / p.W1 : ℕ) : ℝ) +
      (((ρ1 : ℝ) + 1) * (p.Q : ℝ) * (W : ℝ) +
        (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
        ((mcNumBad cp x0 pairs : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
        ((((pairs.map (fun pr => pr.1.length + pr.2.length)).sum : ℕ) : ℝ) + (pairs.length : ℝ) + 1) * (W : ℝ)) +
      ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (2 * p.Q * cpB3 cp) : ℝ) +
        (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) := by
    unfold mcSpaceBudget
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [mcNumBad]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 20 * Cm * Mp * Stgt
  have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hc2.hCm1, c.hc2.hMp1]
  have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hS_nn hCM
  have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
  linarith only [hQJW, hKρ3JW, hB1numW1, hJB2, hQnumW3, hSmAll, hRest, hN_div_l1_le, hS_cm, hCmS,
    show 20 * (N : ℝ) / l1 ^ 3 = 20 * ((N : ℝ) / l1 ^ 3) by ring,
    show 10 ^ 16 * Cm * Mp * Stgt = 10 ^ 16 * (Cm * Mp * Stgt) by ring,
    show 10 ^ 20 * Cm * Mp * Stgt = 10 ^ 20 * (Cm * Mp * Stgt) by ring]

end Thm1ConvAIrreducible

end PrimeFinTM2.TM2.Main
