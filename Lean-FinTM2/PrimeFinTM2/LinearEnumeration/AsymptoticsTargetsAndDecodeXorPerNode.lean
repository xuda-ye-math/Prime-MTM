import PrimeFinTM2.LinearEnumeration.RecursiveEliminationCorrectnessAndCost
import PrimeFinTM2.GapEnumeration.AsymptoticsConvolutionOverAllSegments
import PrimeFinTM2.GapEnumeration.AsymptoticsEliminationOverAllIntervals
import PrimeFinTM2.GapEnumeration.AsymptoticsXorAndRepairPhases
import PrimeFinTM2.GapEnumeration.MachineAsymptoticTimeAndSpace

/-!
# Theorem 1: Target Functions, Recursion Context, and Per-Node Bounds of the Decode and XOR Frames

Establishes the foundation for Theorem 1's `O(N)` time and `O((N / log N) * exp(-(log 2 - ε) log₂ N / log₃ N))`
working-space bounds (`Paper/main.tex`, Section 6.3):

1. **Section 1 — Target Functions, Monotonicity & Bit-Length Sup Transfers**:
   - `thm1SpaceTarget ε N`
   - `thm1SpaceFn_mono`
   - `isBigO_sup_range_two_pow_linear` and `isBigO_sup_range_two_pow_thm1Space`
   - `isBigO_N_mul_l2_pow_div_K_l1`, `isBigO_N_div_polyLog_thm1Space`, `isBigO_N_div_logSq_thm1Space`,
     `isBigO_thm1Space_linear`, `isBigO_N_mul_l3_div_l2Sq_linear`.
2. **Section 2 — Canonical Context, Flag Bound, Gap-Stream Jensen & State-Length Bounds**:
   - `thm1CtxFor`, `thm1CtxFor_valid`
   - `eventually_recMaxFlagsBound_le`
   - `eventually_thm1_segPrimeGaps_bits_le`
   - `eventually_thm1_ctx_and_stateLen_le`
3. **Section 3 — Per-Node `recDecUpperT/S` and `recExXorUpperT/S` Bounds**:
   - `eventually_thm1_crowdedW2Blocks_card_le`
   - `eventually_thm1_recDecUpper_le`
   - `eventually_thm1_recExXorUpper_le`
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section Thm1AsympA
attribute [local irreducible] computeSieveParams mulTimeBound

/-! ## Section 1: Target Functions, Monotonicity & Bit-Length Sup Transfers -/

/-- Exact Theorem 1 working-space target function `((N / log N) * exp(-(log 2 - ε) log₂ N / log₃ N))`. -/
noncomputable def thm1SpaceTarget (ε : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) / Real.log (N : ℝ)) *
    Real.exp (-((Real.log 2 - ε) * Real.log (Real.log (N : ℝ)) /
      Real.log (Real.log (Real.log (N : ℝ)))))

/-- Monotonicity of `x ↦ (x / log x) * exp(-(c * log₂ x / log₃ x))` for `c ≤ 1` and `x ≥ e^{e^e}`. -/
lemma thm1SpaceFn_mono {c x y : ℝ} (hc : c ≤ 1)
    (hx : Real.exp (Real.exp (Real.exp 1)) ≤ x) (hxy : x ≤ y) :
    (x / Real.log x) * Real.exp (-(c * Real.log (Real.log x) / Real.log (Real.log (Real.log x)))) ≤
    (y / Real.log y) * Real.exp (-(c * Real.log (Real.log y) / Real.log (Real.log (Real.log y)))) := by
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr he1
  have he3 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp 1)) := Real.exp_lt_exp.mpr he2
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hlogx_ge : Real.exp (Real.exp 1) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogx_ge
  have hlogy_ge : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlogx_pos hlogy_ge
  have h2x_ge : Real.exp 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) hlogx_ge; rwa [Real.log_exp] at this
  have h2x_pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (Real.exp_pos 1) h2x_ge
  have h2y_ge : Real.log (Real.log x) ≤ Real.log (Real.log y) := Real.log_le_log hlogx_pos hlogy_ge
  have h2y_pos : 0 < Real.log (Real.log y) := lt_of_lt_of_le h2x_pos h2y_ge
  have h3x_ge : (1 : ℝ) ≤ Real.log (Real.log (Real.log x)) := by
    have := Real.log_le_log (Real.exp_pos 1) h2x_ge; rwa [Real.log_exp] at this
  have h3x_pos : 0 < Real.log (Real.log (Real.log x)) := by linarith
  have h3y_ge : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log (Real.log y)) :=
    Real.log_le_log h2x_pos h2y_ge
  have h3y_pos : 0 < Real.log (Real.log (Real.log y)) := lt_of_lt_of_le h3x_pos h3y_ge
  have hq_le : Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ≤
      Real.log (Real.log y) / Real.log (Real.log (Real.log y)) :=
    div_log_mono_of_exp_one_le h2x_ge h2y_ge
  have hq_diff : Real.log (Real.log y) / Real.log (Real.log (Real.log y)) -
      Real.log (Real.log x) / Real.log (Real.log (Real.log x)) ≤
      Real.log (Real.log y) - Real.log (Real.log x) := by
    have h1 : Real.log (Real.log y) / Real.log (Real.log (Real.log y)) ≤
        Real.log (Real.log y) / Real.log (Real.log (Real.log x)) :=
      div_le_div_of_nonneg_left h2y_pos.le h3x_pos h3y_ge
    have h2 : (Real.log (Real.log y) - Real.log (Real.log x)) / Real.log (Real.log (Real.log x)) ≤
        Real.log (Real.log y) - Real.log (Real.log x) :=
      div_le_self (by linarith) h3x_ge
    rw [sub_div] at h2; linarith
  have h2_le_1 : Real.log (Real.log y) - Real.log (Real.log x) ≤
      (Real.log y - Real.log x) / Real.log x := by
    rw [← Real.log_div hlogy_pos.ne' hlogx_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlogy_pos hlogx_pos)
    have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
      field_simp [hlogx_pos.ne']
    linarith
  have hhalf_log : Real.log (Real.log y) - Real.log (Real.log x) ≤ (Real.log y - Real.log x) / 2 := by
    have h2_le_lx : (2 : ℝ) ≤ Real.log x := by linarith [Real.exp_one_gt_d9]
    exact le_trans h2_le_1 (div_le_div_of_nonneg_left (by linarith) (by norm_num) h2_le_lx)
  have hlog_xy : Real.log y - Real.log x = Real.log (y / x) := (Real.log_div hy_pos.ne' hx_pos.ne').symm
  -- Rewrite LHS ≤ RHS via `log`: `log (y/x) - (log₂ y - log₂ x) ≥ c * (q(y) - q(x))`!
  -- Because `c ≤ 1`, `c * (q(y) - q(x)) ≤ q(y) - q(x) ≤ log₂ y - log₂ x`,
  -- so we only need `2 * (log₂ y - log₂ x) ≤ log y - log x` which IS `hhalf_log`!
  have hmain : c * (Real.log (Real.log y) / Real.log (Real.log (Real.log y)) -
      Real.log (Real.log x) / Real.log (Real.log (Real.log x))) +
      (Real.log (Real.log y) - Real.log (Real.log x)) ≤ Real.log y - Real.log x := by
    have h1 : c * (Real.log (Real.log y) / Real.log (Real.log (Real.log y)) -
        Real.log (Real.log x) / Real.log (Real.log (Real.log x))) ≤
        1 * (Real.log (Real.log y) / Real.log (Real.log (Real.log y)) -
          Real.log (Real.log x) / Real.log (Real.log (Real.log x))) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    linarith
  have hexp_le : Real.exp (Real.log x - Real.log (Real.log x) -
      c * Real.log (Real.log x) / Real.log (Real.log (Real.log x))) ≤
      Real.exp (Real.log y - Real.log (Real.log y) -
      c * Real.log (Real.log y) / Real.log (Real.log (Real.log y))) := by
    apply Real.exp_le_exp.mpr
    have hr1 : c * Real.log (Real.log y) / Real.log (Real.log (Real.log y)) -
        c * Real.log (Real.log x) / Real.log (Real.log (Real.log x)) =
        c * (Real.log (Real.log y) / Real.log (Real.log (Real.log y)) -
          Real.log (Real.log x) / Real.log (Real.log (Real.log x))) := by ring
    linarith
  have hlhs : (x / Real.log x) * Real.exp (-(c * Real.log (Real.log x) / Real.log (Real.log (Real.log x)))) =
      Real.exp (Real.log x - Real.log (Real.log x) - c * Real.log (Real.log x) / Real.log (Real.log (Real.log x))) := by
    rw [show Real.log x - Real.log (Real.log x) - c * Real.log (Real.log x) / Real.log (Real.log (Real.log x)) =
        (Real.log x - Real.log (Real.log x)) + -(c * Real.log (Real.log x) / Real.log (Real.log (Real.log x))) by ring,
      Real.exp_add, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hlogx_pos]
  have hrhs : (y / Real.log y) * Real.exp (-(c * Real.log (Real.log y) / Real.log (Real.log (Real.log y)))) =
      Real.exp (Real.log y - Real.log (Real.log y) - c * Real.log (Real.log y) / Real.log (Real.log (Real.log y))) := by
    rw [show Real.log y - Real.log (Real.log y) - c * Real.log (Real.log y) / Real.log (Real.log (Real.log y)) =
        (Real.log y - Real.log (Real.log y)) + -(c * Real.log (Real.log y) / Real.log (Real.log (Real.log y))) by ring,
      Real.exp_add, Real.exp_sub, Real.exp_log hy_pos, Real.exp_log hlogy_pos]
  rw [hlhs, hrhs]; exact hexp_le

/-- Sup-over-bit-length transfer for `O(N)` linear time! -/
theorem isBigO_sup_range_two_pow_linear {f : ℕ → ℕ}
    (hf : (fun N : ℕ => (f N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ))) :
    (fun N : ℕ => (((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup f : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)) := by
  refine isBigO_bitlen_linear_of_isBigO (T := fun k => (Finset.range (2 ^ k)).sup f) ?_
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  set C : ℝ := max C₀ 1
  set B₀ : ℕ := (Finset.range (N₀ + 1)).sup f
  refine IsBigO.of_bound (C + (B₀ : ℝ) + 1) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hne : (Finset.range (2 ^ k)).Nonempty := ⟨0, Finset.mem_range.mpr (by positivity)⟩
  rcases Finset.exists_mem_eq_sup (Finset.range (2 ^ k)) hne f with ⟨n, hn, hEq⟩
  rw [hEq]
  have hlt : n < 2 ^ k := Finset.mem_range.mp hn
  have h2k1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := k))
  by_cases hn0 : n ≤ N₀
  · have hle : f n ≤ B₀ := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    have hleR : (f n : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hle
    nlinarith [le_max_right C₀ 1]
  · have hfn := hN₀ n (by omega)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hfn
    have hnR : (n : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
    have hC0 : C₀ ≤ C := le_max_left _ _
    have hC1 : 1 ≤ C := le_max_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) B₀]

/-- Sup-over-bit-length transfer for Theorem 1 working space! -/
theorem isBigO_sup_range_two_pow_thm1Space {g : ℕ → ℕ}
    (hg : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => (g N : ℝ)) =O[atTop] thm1SpaceTarget ε)
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup g : ℕ) : ℝ)) =O[atTop]
      thm1SpaceTarget ε := by
  have hε0 : 0 < min ε (Real.log 2 / 2) := lt_min hε (by linarith [Real.log_two_gt_d9])
  set δ : ℝ := min ε (Real.log 2 / 2)
  have hδ_le : δ ≤ ε := min_le_left _ _
  have hδ_lt : δ < Real.log 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.log_two_gt_d9])
  have hSub : (fun N : ℕ => (((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup g : ℕ) : ℝ)) =O[atTop]
      thm1SpaceTarget δ := by
    refine isBigO_bitlen_thm1Space (S := fun k => (Finset.range (2 ^ k)).sup g) hε0 ?_
    obtain ⟨C₀, hC₀⟩ := (hg (δ / 2) (by linarith)).bound
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
    set C : ℝ := max C₀ 1
    set N1 : ℕ := max N₀ (Nat.ceil (Real.exp (Real.exp (Real.exp 1))) + 10)
    set B₀ : ℕ := (Finset.range (N1 + 1)).sup g
    have hTarget_atTop : Tendsto (fun k : ℕ => thm1SpaceTarget (δ / 2) (2 ^ k)) atTop atTop := by
      have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hpow_atTop : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun B => ⟨Nat.ceil (max B 0), fun k hk => ?_⟩
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : max B 0 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
        have h3 : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h1
        linarith [le_max_left B 0]
      have hsqrt : Tendsto (fun k : ℕ => Real.sqrt ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
        PrimeMTM.tendsto_sqrt_atTop.comp hpow_atTop
      refine tendsto_atTop_mono' atTop ?_ hsqrt
      filter_upwards [hpow_atTop.eventually (eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))),
        (Real.tendsto_log_atTop.comp hpow_atTop).eventually (eventually_ge_atTop 10),
        hpow_atTop.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound zero_lt_one)] with k hk hl1 hlo
      dsimp only [Function.comp_apply, thm1SpaceTarget] at hl1 hlo ⊢
      set M : ℝ := ((2 ^ k : ℕ) : ℝ)
      have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hk
      have hl1_pos : 0 < Real.log M := by linarith
      have h2_ge : Real.exp 1 ≤ Real.log (Real.log M) := by
        have h1 : Real.exp (Real.exp 1) ≤ Real.log M := by
          have := Real.log_le_log (Real.exp_pos _) hk; rwa [Real.log_exp] at this
        have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      have h3_ge : (1 : ℝ) ≤ Real.log (Real.log (Real.log M)) := by
        have := Real.log_le_log (Real.exp_pos 1) h2_ge; rwa [Real.log_exp] at this
      have hq_le : Real.log (Real.log M) / Real.log (Real.log (Real.log M)) ≤ Real.log (Real.log M) :=
        div_le_self (lt_of_lt_of_le (Real.exp_pos 1) h2_ge |>.le) h3_ge
      have hc_le : Real.log 2 - δ / 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hc_nn : 0 ≤ Real.log 2 - δ / 2 := by linarith
      have hexp_ge : (Real.log M)⁻¹ ≤ Real.exp (-((Real.log 2 - δ / 2) *
          Real.log (Real.log M) / Real.log (Real.log (Real.log M)))) := by
        conv_lhs => rw [← Real.exp_log hl1_pos, ← Real.exp_neg]
        apply Real.exp_le_exp.mpr
        have h1 : (Real.log 2 - δ / 2) * (Real.log (Real.log M) / Real.log (Real.log (Real.log M))) ≤
            1 * Real.log (Real.log M) :=
          mul_le_mul hc_le hq_le (div_nonneg (lt_of_lt_of_le (Real.exp_pos 1) h2_ge |>.le) (by linarith)) zero_le_one
        have hr : (Real.log 2 - δ / 2) * Real.log (Real.log M) / Real.log (Real.log (Real.log M)) =
            (Real.log 2 - δ / 2) * (Real.log (Real.log M) / Real.log (Real.log (Real.log M))) := by ring
        linarith
      rw [one_mul, Real.norm_of_nonneg hl1_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hM_pos.le _)] at hlo
      have hsq : (Real.log M) ^ 2 ≤ Real.sqrt M := by
        have h1 := pow_le_pow_left₀ hl1_pos.le hlo 2
        rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hM_pos.le] at h1
        norm_num at h1; rwa [Real.sqrt_eq_rpow]
      have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
      have h1 : Real.sqrt M ≤ M / (Real.log M) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hl1_pos 2)]
        calc Real.sqrt M * (Real.log M) ^ 2 ≤ Real.sqrt M * Real.sqrt M :=
              mul_le_mul_of_nonneg_left hsq hsqrt_pos.le
          _ = M := Real.mul_self_sqrt hM_pos.le
      calc Real.sqrt M ≤ M / (Real.log M) ^ 2 := h1
        _ = (M / Real.log M) * (Real.log M)⁻¹ := by field_simp [hl1_pos.ne']
        _ ≤ (M / Real.log M) * Real.exp (-((Real.log 2 - δ / 2) *
            Real.log (Real.log M) / Real.log (Real.log (Real.log M)))) :=
            mul_le_mul_of_nonneg_left hexp_ge (div_nonneg hM_pos.le hl1_pos.le)
    refine IsBigO.of_bound (C + 1) ?_
    filter_upwards [eventually_ge_atTop (Nat.log 2 N1 + 2),
      hTarget_atTop.eventually_gt_atTop (B₀ : ℝ)] with k hk hbig
    have h2k_ge : N1 ≤ 2 ^ k := by
      have h1 : N1 < 2 ^ (Nat.log 2 N1 + 1) := Nat.lt_pow_succ_log_self (by decide) N1
      have h2 : 2 ^ (Nat.log 2 N1 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2k_pos : 0 < 2 ^ k := Nat.one_le_two_pow
    have hTpos : 0 < thm1SpaceTarget (δ / 2) (2 ^ k) := by
      unfold thm1SpaceTarget
      have hM_ge : Real.exp (Real.exp (Real.exp 1)) ≤ ((2 ^ k : ℕ) : ℝ) := by
        have h1 : Real.exp (Real.exp (Real.exp 1)) ≤ (N1 : ℝ) := by
          have := Nat.le_ceil (Real.exp (Real.exp (Real.exp 1)))
          have h2 : Nat.ceil (Real.exp (Real.exp (Real.exp 1))) ≤ N1 := le_trans (Nat.le_add_right _ 10) (le_max_right _ _)
          exact le_trans this (by exact_mod_cast h2)
        exact le_trans h1 (by exact_mod_cast h2k_ge)
      have hl_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hM_ge
        rw [Real.log_exp] at this
        exact lt_of_lt_of_le (Real.exp_pos _) this
      positivity
    change ‖(((Finset.range (2 ^ k)).sup g : ℕ) : ℝ)‖ ≤ (C + 1) * ‖thm1SpaceTarget (δ / 2) (2 ^ k)‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hTpos.le]
    have hne : (Finset.range (2 ^ k)).Nonempty := ⟨0, Finset.mem_range.mpr h2k_pos⟩
    rcases Finset.exists_mem_eq_sup (Finset.range (2 ^ k)) hne g with ⟨n, hn, hEq⟩
    rw [hEq]
    have hlt : n < 2 ^ k := Finset.mem_range.mp hn
    by_cases hn1 : n ≤ N1
    · have hle : g n ≤ B₀ := Finset.le_sup (f := g) (Finset.mem_range.mpr (by omega))
      have hleR : (g n : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hle
      have hC1 : 1 ≤ C := le_max_right _ _
      nlinarith
    · have hn_gt_N1 : N1 < n := by omega
      have hgn := hN₀ n (le_trans (le_max_left _ _) hn_gt_N1.le)
      have hn_ge : Real.exp (Real.exp (Real.exp 1)) ≤ (n : ℝ) := by
        have h1 := Nat.le_ceil (Real.exp (Real.exp (Real.exp 1)))
        have h2 : Nat.ceil (Real.exp (Real.exp (Real.exp 1))) ≤ n := by
          have := le_max_right N₀ (Nat.ceil (Real.exp (Real.exp (Real.exp 1))) + 10); omega
        exact le_trans h1 (by exact_mod_cast h2)
      have hmono := thm1SpaceFn_mono (c := Real.log 2 - δ / 2) (by linarith [Real.log_two_lt_d9])
        hn_ge (by exact_mod_cast le_of_lt hlt : (n : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
      have hTnn : 0 ≤ thm1SpaceTarget (δ / 2) n := by
        unfold thm1SpaceTarget
        have h1 : 0 < Real.log (n : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) hn_ge
          rw [Real.log_exp] at this; exact lt_of_lt_of_le (Real.exp_pos _) this
        positivity
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hTnn] at hgn
      have hC0 : C₀ ≤ C := le_max_left _ _
      have hC1 : 1 ≤ C := le_max_right _ _
      change (g n : ℝ) ≤ C₀ * _ at hgn
      have h1 : (g n : ℝ) ≤ C * thm1SpaceTarget (δ / 2) n := le_trans hgn (mul_le_mul_of_nonneg_right hC0 hTnn)
      have h2 : C * thm1SpaceTarget (δ / 2) n ≤ C * thm1SpaceTarget (δ / 2) (2 ^ k) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
      nlinarith
  refine hSub.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 10),
    tendsto_natCast_log3.eventually (eventually_ge_atTop 2)] with N hN hl1 hl2 hl3
  dsimp only [thm1SpaceTarget, log1, log2, log3] at hl1 hl2 hl3 ⊢
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hq_nn : 0 ≤ Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))) := by positivity
  have hr1 : (Real.log 2 - ε) * Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))) =
      (Real.log 2 - ε) * (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))) := by ring
  have hr2 : (Real.log 2 - δ) * Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))) =
      (Real.log 2 - δ) * (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))) := by ring
  rw [hr1, hr2]
  have := mul_le_mul_of_nonneg_right (show Real.log 2 - ε ≤ Real.log 2 - δ by linarith) hq_nn
  linarith

/-- Key Theorem 1 space dominance: `N * (log₂ N)^a / (K₀ * log₁ N) = O(thm1SpaceTarget ε)` for any `a : ℝ`, `ε > 0`! -/
lemma isBigO_N_mul_l2_pow_div_K_l1 (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ a / (((computeSieveParams N).K : ℝ) * log1 (N : ℝ))) =O[atTop]
      thm1SpaceTarget ε := by
  have hrho := computeSieveParams_rhoW1_div_le (ε / 2) (by linarith)
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3_div_2 : Tendsto (fun N : ℕ => log3 (N : ℝ) / log2 (N : ℝ)) atTop (nhds 0) :=
    hdiv.comp tendsto_natCast_log2
  have h3sq_div_2 : Tendsto (fun N : ℕ => (log3 (N : ℝ)) ^ 2 / log2 (N : ℝ)) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact h2.comp tendsto_natCast_log2
  refine IsBigO.of_bound 128 ?_
  filter_upwards [eventually_thm1Params_basic, hrho,
    h3sq_div_2.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) / (|a| + 7)))] with N hbas hrh hsm
  dsimp only [Function.comp_apply, thm1SpaceTarget] at hbas hrh hsm ⊢
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := hbas.1; positivity
  have hl1_pos : 0 < l1 := by linarith only [hbas.2.1]
  have hl2_pos : 0 < l2 := by linarith only [hbas.2.2.1]
  have hl3_pos : 0 < l3 := by linarith only [hbas.2.2.2.1]
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < p.K by omega)
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by linarith only [hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbas.2.1]
  have hR1_pos : (0 : ℝ) < (p.R1 : ℝ) := by linarith only [hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbas.2.2.1]
  have hR1_hi : (p.R1 : ℝ) ≤ 2 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK_lo : (p.W1 : ℝ) / (2 * (PrimeMTM.rho p.W1 : ℝ) * (p.R1 : ℝ) ^ 6) ≤ (p.K : ℝ) :=
    hbas.2.2.2.2.2.2.2.1
  have hrho_pos : (0 : ℝ) < (PrimeMTM.rho p.W1 : ℝ) := by exact_mod_cast one_le_rho p.W1
  have hinvK : 1 / (p.K : ℝ) ≤ 128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 6 := by
    have h1 : (p.W1 : ℝ) / (128 * (PrimeMTM.rho p.W1 : ℝ) * l2 ^ 6) ≤ (p.K : ℝ) := by
      refine le_trans (div_le_div_of_nonneg_left hW1_pos.le (by positivity) ?_) hK_lo
      have hpow : (p.R1 : ℝ) ^ 6 ≤ (2 * l2) ^ 6 := pow_le_pow_left₀ hR1_pos.le hR1_hi 6
      have hr : (2 * l2) ^ 6 = 64 * l2 ^ 6 := by ring
      have hm := mul_le_mul_of_nonneg_left (hr ▸ hpow) (show (0 : ℝ) ≤ 2 * (PrimeMTM.rho p.W1 : ℝ) by positivity)
      linarith only [hm, show 2 * (PrimeMTM.rho p.W1 : ℝ) * (64 * l2 ^ 6) = 128 * (PrimeMTM.rho p.W1 : ℝ) * l2 ^ 6 by ring]
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hK_pos]
    have h2 : (p.W1 : ℝ) * 1 ≤ (p.K : ℝ) * (128 * (PrimeMTM.rho p.W1 : ℝ) * l2 ^ 6) := by linarith only [h1]
    have h3 : 1 ≤ 128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 6 * (p.K : ℝ) := by
      have hr : 128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 6 * (p.K : ℝ) =
          ((p.K : ℝ) * (128 * (PrimeMTM.rho p.W1 : ℝ) * l2 ^ 6)) / (p.W1 : ℝ) := by field_simp [hW1_pos.ne']
      rw [hr, le_div_iff₀ hW1_pos]; linarith only [h2]
    linarith only [h3]
  have hl2_ge1 : (1 : ℝ) ≤ l2 := by linarith only [hbas.2.2.1]
  have hl2_a6 : l2 ^ a * l2 ^ 6 ≤ Real.exp ((ε / 2) * l2 / l3) := by
    have h1 : l2 ^ a * l2 ^ 6 = l2 ^ (a + 6) := by
      rw [← Real.rpow_natCast l2 6, ← Real.rpow_add hl2_pos]; norm_cast
    rw [h1, Real.rpow_def_of_pos hl2_pos]
    apply Real.exp_le_exp.mpr
    have h2 : (|a| + 7) * l3 ^ 2 ≤ (ε / 2) * l2 := by
      have hlt := (div_lt_iff₀ hl2_pos).mp hsm
      have hden : (0 : ℝ) < |a| + 7 := by positivity
      have hm := mul_lt_mul_of_pos_left hlt hden
      have hr : (|a| + 7) * ((ε / 2) / (|a| + 7) * l2) = (ε / 2) * l2 := by field_simp [hden.ne']
      linarith only [hm, hr]
    have h3 : (a + 6) * l3 ≤ (|a| + 7) * l3 := by
      have : a + 6 ≤ |a| + 7 := by linarith [le_abs_self a]
      exact mul_le_mul_of_nonneg_right this hl3_pos.le
    have h4 : (|a| + 7) * l3 ≤ (ε / 2) * l2 / l3 := by
      rw [le_div_iff₀ hl3_pos]
      linarith only [h2, show (|a| + 7) * l3 * l3 = (|a| + 7) * l3 ^ 2 by ring]
    change l3 * (a + 6) ≤ (ε / 2) * l2 / l3
    linarith only [h3, h4, show l3 * (a + 6) = (a + 6) * l3 by ring]
  have hprod_exp : l2 ^ a * (1 / (p.K : ℝ)) ≤ 128 * Real.exp (-((Real.log 2 - ε) * l2 / l3)) := by
    have h1 : l2 ^ a * (1 / (p.K : ℝ)) ≤ l2 ^ a * (128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 6) :=
      mul_le_mul_of_nonneg_left hinvK (Real.rpow_nonneg hl2_pos.le a)
    have h2 : (PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ) ≤ Real.exp (-((Real.log 2 - ε / 2) * l2 / l3)) := hrh
    have h3 : 128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * (l2 ^ a * l2 ^ 6) ≤
        128 * Real.exp (-((Real.log 2 - ε / 2) * l2 / l3)) * Real.exp ((ε / 2) * l2 / l3) := by
      have hm1 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 128)
      exact mul_le_mul hm1 hl2_a6 (by positivity) (by positivity)
    have h3' : 128 * Real.exp (-((Real.log 2 - ε / 2) * l2 / l3)) * Real.exp ((ε / 2) * l2 / l3) =
        128 * Real.exp (-((Real.log 2 - ε) * l2 / l3)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith only [h1, h3, h3', show l2 ^ a * (128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 6) =
      128 * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * (l2 ^ a * l2 ^ 6) by ring]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hrew : (N : ℝ) * l2 ^ a / ((p.K : ℝ) * l1) = ((N : ℝ) / l1) * (l2 ^ a * (1 / (p.K : ℝ))) := by
    field_simp [hK_pos.ne', hl1_pos.ne']
  rw [hrew]
  have hm := mul_le_mul_of_nonneg_left hprod_exp (div_nonneg hN_pos.le hl1_pos.le)
  change ((N : ℝ) / l1) * (l2 ^ a * (1 / (p.K : ℝ))) ≤ 128 * (((N : ℝ) / l1) * Real.exp (-((Real.log 2 - ε) * l2 / l3)))
  linarith only [hm, show ((N : ℝ) / l1) * (128 * Real.exp (-((Real.log 2 - ε) * l2 / l3))) =
    128 * (((N : ℝ) / l1) * Real.exp (-((Real.log 2 - ε) * l2 / l3))) by ring]

/-- `N * (log₂ N)^a / (log₁ N)^b = O(thm1SpaceTarget ε)` for every `b > 1`, `a : ℝ`, `ε > 0`. -/
lemma isBigO_N_div_polyLog_thm1Space {a b ε : ℝ} (hb : 1 < b) (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ b) =O[atTop] thm1SpaceTarget ε := by
  have h1 := isBigO_N_div_polyLog_gapTime (a := a) (b := b - 1) (by linarith) hε
  refine IsBigO.of_bound 1 ?_
  obtain ⟨C, hC⟩ := h1.bound
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3_div_2 : Tendsto (fun N : ℕ => log3 (N : ℝ) / log2 (N : ℝ)) atTop (nhds 0) :=
    hdiv.comp tendsto_natCast_log2
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 20),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 20),
    tendsto_natCast_log3.eventually (eventually_ge_atTop (max 2 (2 * (|Real.log 2 - ε| + 1) / (b - 1)))),
    h3_div_2.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (b - 1) / (2 * (|a| + 1))))] with N hN hl1 hl2 hl3 hsm
  dsimp only [Function.comp_apply, thm1SpaceTarget] at hsm ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith
  have hl3_pos : 0 < log3 (N : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hl3)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hexp_eq : (log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ (b - 1) =
      Real.exp (a * log3 (N : ℝ) - (b - 1) * log2 (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hl2_pos, Real.rpow_def_of_pos hl1_pos, ← Real.exp_sub]
    dsimp only [log3, log2, log1]; congr 1; ring
  have hsplit : (N : ℝ) * (log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ b =
      ((N : ℝ) / log1 (N : ℝ)) * ((log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ (b - 1)) := by
    have hpow : (log1 (N : ℝ)) ^ b = log1 (N : ℝ) * (log1 (N : ℝ)) ^ (b - 1) := by
      conv_lhs => rw [show b = 1 + (b - 1) by ring, Real.rpow_add hl1_pos, Real.rpow_one]
    rw [hpow]; field_simp [hl1_pos.ne', (Real.rpow_pos_of_pos hl1_pos (b - 1)).ne']
  rw [hsplit, hexp_eq]
  change ((N : ℝ) / log1 (N : ℝ)) * Real.exp (a * log3 (N : ℝ) - (b - 1) * log2 (N : ℝ)) ≤
      ((N : ℝ) / log1 (N : ℝ)) * Real.exp (-((Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ)))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hb1 : 0 < b - 1 := by linarith
  have ha_le : a * log3 (N : ℝ) ≤ ((b - 1) / 2) * log2 (N : ℝ) := by
    have hlt := (div_lt_iff₀ hl2_pos).mp hsm
    have hden : 0 < 2 * (|a| + 1) := by positivity
    have h1' : (|a| + 1) * log3 (N : ℝ) ≤ ((b - 1) / 2) * log2 (N : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hlt (show 0 < |a| + 1 by positivity)
      have hr : (|a| + 1) * ((b - 1) / (2 * (|a| + 1)) * log2 (N : ℝ)) = ((b - 1) / 2) * log2 (N : ℝ) := by
        field_simp [(show 0 < |a| + 1 by positivity).ne']
      linarith only [hm, hr]
    have h2' : a * log3 (N : ℝ) ≤ (|a| + 1) * log3 (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) hl3_pos.le
    linarith only [h1', h2']
  have hc_le : |Real.log 2 - ε| * log2 (N : ℝ) / log3 (N : ℝ) ≤ ((b - 1) / 2) * log2 (N : ℝ) := by
    have h3ge : 2 * (|Real.log 2 - ε| + 1) / (b - 1) ≤ log3 (N : ℝ) := le_trans (le_max_right _ _) hl3
    have h1' : |Real.log 2 - ε| / log3 (N : ℝ) ≤ (b - 1) / 2 := by
      rw [div_le_div_iff₀ hl3_pos (by norm_num)]
      have hm := (div_le_iff₀ hb1).mp h3ge
      linarith only [hm]
    have hm := mul_le_mul_of_nonneg_right h1' hl2_pos.le
    linarith only [hm, show |Real.log 2 - ε| / log3 (N : ℝ) * log2 (N : ℝ) =
      |Real.log 2 - ε| * log2 (N : ℝ) / log3 (N : ℝ) by ring]
  have habs : (Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ) ≤ |Real.log 2 - ε| * log2 (N : ℝ) / log3 (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self (Real.log 2 - ε)) (div_nonneg hl2_pos.le hl3_pos.le)
    linarith only [this, show (Real.log 2 - ε) * (log2 (N : ℝ) / log3 (N : ℝ)) = (Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ) by ring,
      show |Real.log 2 - ε| * (log2 (N : ℝ) / log3 (N : ℝ)) = |Real.log 2 - ε| * log2 (N : ℝ) / log3 (N : ℝ) by ring]
  linarith only [ha_le, hc_le, habs]

lemma isBigO_N_div_logSq_thm1Space {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm1SpaceTarget ε := by
  have h := isBigO_N_div_polyLog_thm1Space (a := 0) (b := 2) (by norm_num) hε
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) h
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N _ _ _
  rw [Real.rpow_zero, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul]

lemma isBigO_thm1Space_linear {ε : ℝ} (_hε : 0 < ε) :
    thm1SpaceTarget ε =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  have hsub : thm1SpaceTarget (min ε (Real.log 2 / 2)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 10),
      tendsto_natCast_log3.eventually (eventually_ge_atTop 2)] with N hN hl1 hl2 hl3
    dsimp only [thm1SpaceTarget, log1, log2, log3] at hl1 hl2 hl3 ⊢
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 : (N : ℝ) / Real.log (N : ℝ) ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg _) (by linarith)
    have h2 : Real.exp (-((Real.log 2 - min ε (Real.log 2 / 2)) *
        Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ Real.log 2 - min ε (Real.log 2 / 2) := by linarith [min_le_right ε (Real.log 2 / 2), Real.log_two_gt_d9]
      have := mul_nonneg hpos (div_nonneg (by linarith : 0 ≤ Real.log (Real.log (N : ℝ))) (by linarith : 0 ≤ Real.log (Real.log (Real.log (N : ℝ)))))
      linarith only [this, show (Real.log 2 - min ε (Real.log 2 / 2)) * (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))) =
        (Real.log 2 - min ε (Real.log 2 / 2)) * Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))) by ring]
    calc ((N : ℝ) / Real.log (N : ℝ)) * Real.exp _ ≤ (N : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ = (N : ℝ) := mul_one _
  -- Note: for `ε ≥ log 2`, `exp((ε - log 2) l2 / l3) ≤ l1` eventually!
  refine IsBigO.of_bound 1 ?_
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 10),
    tendsto_natCast_log3.eventually (eventually_ge_atTop (max 2 (|Real.log 2 - ε| + 1)))] with N hN hl1 hl2 hl3
  dsimp only [thm1SpaceTarget, log1, log2, log3] at hl1 hl2 hl3 ⊢
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hexp_le : Real.exp (-((Real.log 2 - ε) * Real.log (Real.log (N : ℝ)) /
      Real.log (Real.log (Real.log (N : ℝ))))) ≤ Real.log (N : ℝ) := by
    have hl1_pos : 0 < Real.log (N : ℝ) := by linarith
    conv_rhs => rw [← Real.exp_log hl1_pos]
    apply Real.exp_le_exp.mpr
    have h3 : |Real.log 2 - ε| ≤ Real.log (Real.log (Real.log (N : ℝ))) := by linarith [le_max_right (2 : ℝ) (|Real.log 2 - ε| + 1)]
    have h1 : -(Real.log 2 - ε) ≤ Real.log (Real.log (Real.log (N : ℝ))) := le_trans (neg_le_abs _) h3
    have h2 : -(Real.log 2 - ε) / Real.log (Real.log (Real.log (N : ℝ))) ≤ 1 :=
      (div_le_one (lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hl3))).mpr h1
    have hm := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.log (Real.log (N : ℝ)))
    linarith only [hm, show -(Real.log 2 - ε) / Real.log (Real.log (Real.log (N : ℝ))) * Real.log (Real.log (N : ℝ)) =
      -((Real.log 2 - ε) * Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))) by ring]
  calc ((N : ℝ) / Real.log (N : ℝ)) * Real.exp _
      ≤ ((N : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (N : ℝ) := div_mul_cancel₀ _ (by linarith)

lemma isBigO_N_mul_l3_div_l2Sq_linear :
    (fun N : ℕ => (N : ℝ) * log3 (N : ℝ) / (log2 (N : ℝ)) ^ 2) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log2.eventually (eventually_ge_atTop 10)] with N hN hl2
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith
  have h3_le_2 : log3 (N : ℝ) ≤ log2 (N : ℝ) := by
    have := Real.log_le_sub_one_of_pos hl2_pos
    change log3 (N : ℝ) ≤ log2 (N : ℝ) - 1 at this; linarith
  have hl3_nn : 0 ≤ log3 (N : ℝ) := by
    change 0 ≤ Real.log (log2 (N : ℝ)); exact Real.log_nonneg (by linarith)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : log3 (N : ℝ) / (log2 (N : ℝ)) ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hl2_pos 2)]; nlinarith
  calc (N : ℝ) * log3 (N : ℝ) / (log2 (N : ℝ)) ^ 2 = (N : ℝ) * (log3 (N : ℝ) / (log2 (N : ℝ)) ^ 2) := by ring
    _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (N : ℝ) := mul_one _

/-! ## Section 2: Canonical Context, Overflow Bound, Gap-Stream Jensen & State Length -/

/-- Canonical Theorem 1 shared recursion context for `N`. -/
noncomputable def thm1CtxFor (N : ℕ) : RecCtx :=
  let p := computeSieveParams N
  let n' := thm1NPrime p
  ((p, genHigherPowerTriples n'),
   (batchPrimeCountsRun n' p.W2 (thm1BatchT p), (thm2OddPrimeState (2 * p.L0)).2))

lemma thm1CtxFor_valid {N : ℕ} (hN : thm1ThresholdN0 ≤ N) :
    RecCtxValid N (thm1CtxFor N) :=
  ⟨hN, rfl, rfl, rfl, rfl⟩

/-- Reusable eventual bound `(log₁ N)^k ≤ N^(1/4)` for any fixed `k ≥ 1`. -/
lemma eventually_log1_pow_le_rpow14 (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (4 * (k : ℝ)) by positivity)).bound zero_lt_one
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually hlo] with N _ hl1 h1
  simp only [one_mul] at h1
  have hl1_pos : 0 < Real.log (N : ℝ) := by change 2 ≤ Real.log (N : ℝ) at hl1; linarith
  rw [Real.norm_of_nonneg hl1_pos.le, Real.norm_of_nonneg (by positivity)] at h1
  have hpow := pow_le_pow_left₀ hl1_pos.le h1 k
  rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / (4 * (k : ℝ)))) k, ← Real.rpow_mul (Nat.cast_nonneg N)] at hpow
  have hexp : 1 / (4 * (k : ℝ)) * (k : ℝ) = 1 / 4 := by field_simp [hk_pos.ne']
  rw [hexp] at hpow; exact hpow

/-- Eventually `recMaxFlagsBound (computeSieveParams N) ≤ N / (log₁ N)^150`. -/
lemma eventually_recMaxFlagsBound_le :
    ∀ᶠ N : ℕ in atTop,
      (recMaxFlagsBound (computeSieveParams N) : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150 := by
  filter_upwards [eventually_thm1Params_basic, eventually_log1_pow_le_rpow14 150 (by decide)] with N hbas h150
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hB2_hi : (p.B2 : ℝ) ≤ l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_lo : l1 / 2000 ≤ (p.W1 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_hi : (p.W1 : ℝ) ≤ l1 / 500 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by linarith
  have hR4_lo : 142 * l2 ≤ (p.R4 : ℝ) := by
    have hdef : p.R4 = (3 * cParam + 22) * p.R1 := computeSieveParams_R4_eq N
    have hN1_ge : l1 ≤ (p.N1hat : ℝ) := computeSieveParams_N1hat_ge_log1 (by omega)
    have hN1_pos : 1 ≤ p.N1hat := by exact_mod_cast (show (1 : ℝ) ≤ (p.N1hat : ℝ) by linarith)
    have hN2_ge : Real.log (p.N1hat : ℝ) ≤ (p.N2hat : ℝ) := computeSieveParams_N2hat_ge_log hN1_pos
    have hl2_le : l2 ≤ Real.log (p.N1hat : ℝ) := Real.log_le_log hl1_pos hN1_ge
    have hN2_le_R1 : (p.N2hat : ℝ) ≤ (p.R1 : ℝ) := by exact_mod_cast computeSieveParams_N2hat_le_R1 N
    have hc142 : 3 * cParam + 22 = 142 := by decide
    rw [hdef, hc142]; push_cast; linarith only [hl2_le, hN2_ge, hN2_le_R1]
  have h2R4_lo : l1 ^ 98 ≤ (2 ^ p.R4 : ℝ) := by
    have h1 : l1 ^ 98 = Real.exp (98 * l2) := by
      have := (Real.exp_log (by positivity : 0 < l1 ^ 98)).symm
      rw [this, Real.log_pow]; dsimp only [l2, log2, l1, log1]; push_cast; ring_nf
    have h2 : (2 ^ p.R4 : ℝ) = Real.exp ((p.R4 : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h1, h2]; apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9; nlinarith only [hR4_lo, this, hl2]
  have hdiv_lo : l1 ^ 97 ≤ (2 ^ p.R4 : ℝ) / (p.W1 : ℝ) := by
    rw [le_div_iff₀ hW1_pos]
    have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith
    calc l1 ^ 97 * (p.W1 : ℝ) ≤ l1 ^ 97 * l1 := mul_le_mul_of_nonneg_left hW1_l1 (pow_nonneg hl1_pos.le 97)
      _ = l1 ^ 98 := by ring
      _ ≤ (2 ^ p.R4 : ℝ) := h2R4_lo
  have hsq_lo : l1 ^ 194 ≤ ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (pow_nonneg hl1_pos.le 97) hdiv_lo 2
    linarith only [this, show (l1 ^ 97) ^ 2 = l1 ^ 194 by ring]
  have h2n'_le : (2 * thm1NPrime p : ℝ) ≤ 4 * (N : ℝ) := by linarith
  have h2n'_pos : (0 : ℝ) < (2 * thm1NPrime p : ℝ) := by
    have := hbas.2.2.2.2.2.2.2.2.1; linarith
  have hlog2n : Real.log (2 * thm1NPrime p : ℝ) + 1 ≤ 2 * l1 := by
    have h1 : Real.log (2 * thm1NPrime p : ℝ) ≤ Real.log (4 * (N : ℝ)) := Real.log_le_log h2n'_pos h2n'_le
    have h2 : Real.log (4 * (N : ℝ)) = Real.log 4 + l1 := by rw [Real.log_mul (by norm_num) hN_pos.ne']; rfl
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h4e := pow_le_pow_left₀ (by norm_num) h2e 2
        rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    linarith only [h1, h2, hlog4, hl1]
  have hnum : 72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) * (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) ≤
      2304 * (N : ℝ) * l1 ^ 4 := by
    have hlog_nn : 0 ≤ Real.log (2 * thm1NPrime p : ℝ) + 1 := by
      have : (1 : ℝ) ≤ 2 * thm1NPrime p := by linarith [hbas.2.2.2.2.2.2.2.2.1, show (1000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      linarith [Real.log_nonneg this]
    have h1 := mul_le_mul h2n'_le (pow_le_pow_left₀ hlog_nn hlog2n 3) (pow_nonneg hlog_nn 3) (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hB2_hi (by norm_num : (0 : ℝ) ≤ 72)) h1
      (mul_nonneg h2n'_pos.le (pow_nonneg hlog_nn 3)) (by positivity)
    linarith only [h2, show 72 * l1 * (4 * (N : ℝ) * (2 * l1) ^ 3) = 2304 * (N : ℝ) * l1 ^ 4 by ring]
  have hfrac : 72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) * (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) /
      ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 ≤ 2304 * (N : ℝ) / l1 ^ 190 := by
    have h1 := div_le_div₀ (by positivity) hnum (pow_pos hl1_pos 194) hsq_lo
    have hrew : 2304 * (N : ℝ) * l1 ^ 4 / l1 ^ 194 = 2304 * (N : ℝ) / l1 ^ 190 := by field_simp [hl1_pos.ne']
    linarith only [h1, hrew]
  have hfl : (recMaxFlagsBound p : ℝ) ≤ 2304 * (N : ℝ) / l1 ^ 190 + 1 := by
    unfold recMaxFlagsBound; push_cast
    have h1 := Nat.floor_le (show 0 ≤ 72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) *
        (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) / ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 by
      have : (1 : ℝ) ≤ 2 * thm1NPrime p := by linarith [hbas.2.2.2.2.2.2.2.2.1, show (1000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      have := Real.log_nonneg this
      positivity)
    linarith only [h1, hfrac]
  have h2304 : 2304 * (N : ℝ) / l1 ^ 190 ≤ (N : ℝ) / (2 * l1 ^ 150) := by
    rw [div_le_div_iff₀ (pow_pos hl1_pos 190) (by positivity)]
    have h40 : (4608 : ℝ) ≤ l1 ^ 40 :=
      le_trans (by norm_num : (4608 : ℝ) ≤ (20000 : ℝ) ^ 40) (pow_le_pow_left₀ (by norm_num) hl1 40)
    have hm := mul_le_mul_of_nonneg_left h40 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 150))
    linarith only [hm, show (N : ℝ) * l1 ^ 150 * l1 ^ 40 = (N : ℝ) * l1 ^ 190 by ring]
  have h1_le : (1 : ℝ) ≤ (N : ℝ) / (2 * l1 ^ 150) := by
    rw [le_div_iff₀ (by positivity)]
    have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / 2 := by
      have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsq : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hN4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (4 : ℝ) ^ 4 ≤ (N : ℝ) := by linarith only [hN1000, show (4 : ℝ) ^ 4 = 256 by norm_num]
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
      have hx2 : (16 : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith only [hN4]
      have hx3 : (2 : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 := by
        nlinarith only [hN4, hx2, show ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = ((N : ℝ) ^ ((1 : ℝ) / 4)) * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 by ring]
      have hx4 : (N : ℝ) ^ ((1 : ℝ) / 4) * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = (N : ℝ) := by
        linarith only [hsq, show (N : ℝ) ^ ((1 : ℝ) / 4) * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 = ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 by ring]
      nlinarith only [hx3, hx4, hN4]
    linarith only [h150, hN14]
  have hsum : (N : ℝ) / (2 * l1 ^ 150) + (N : ℝ) / (2 * l1 ^ 150) = (N : ℝ) / l1 ^ 150 := by ring
  linarith only [hfl, h2304, h1_le, hsum]

set_option maxHeartbeats 1200000 in
/-- Uniform short-interval prime count & Jensen gap-stream bounds on EVERY recursive node `(X, L)`! -/
lemma eventually_thm1_segPrimeGaps_bits_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      (∀ s ∈ Finset.Ico 2 p.K, ∀ t ∈ recTuples p.K,
        let iv := recNodeInterval p s t
        let gs := segPrimeGaps iv.1 iv.2
        (gs.length : ℝ) ≤ C * (iv.2 : ℝ) / l1 ∧
        (gapStreamBits gs : ℝ) ≤ C * (iv.2 : ℝ) * l2 / l1 ∧
        (gapStreamSqBits gs : ℝ) ≤ C * (iv.2 : ℝ) * l2 ^ 2 / l1 ∧
        ((natListEnc gs).length : ℝ) ≤ C * (iv.2 : ℝ) * l2 / l1) ∧
      ((thm2OddPrimeState (2 * p.L0)).2.length : ℝ) ≤ C * (p.L0 : ℝ) / l1 ∧
      (gapStreamBits (thm2OddPrimeState (2 * p.L0)).2 : ℝ) ≤ C * (p.L0 : ℝ) * l2 / l1 ∧
      ((natListEnc (thm2OddPrimeState (2 * p.L0)).2).length : ℝ) ≤ C * (p.L0 : ℝ) * l2 / l1 := by
  obtain ⟨Cp, hCp1, hShort⟩ := primes_in_Ico_card_le
  obtain ⟨Cg, hCg1, hGapBase⟩ := gapStreamBits_primes_le
  obtain ⟨c1, _, c2, hc2, hCheb⟩ := chebyshev_primeCounting_bounds
  set C : ℝ := max (max (10 ^ 5 * Cp) (10 ^ 5 * Cg)) (10 ^ 5 * (c2 + 1))
  refine ⟨C, by dsimp only [C]; linarith [le_max_left (10 ^ 5 * Cp) (10 ^ 5 * Cg),
      le_max_left (max (10 ^ 5 * Cp) (10 ^ 5 * Cg)) (10 ^ 5 * (c2 + 1))], ?_⟩
  filter_upwards [eventually_thm1Params_basic, eventually_ge_atTop thm1ThresholdN0,
    eventually_log1_pow_le_rpow14 100 (by decide)] with N hbas hN0 h100
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_hi : (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) := hbas.2.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hL0_lo : (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have hden : (1 : ℝ) ≤ 7 * l2 ^ 6 := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith) (n := 6); linarith
    exact le_trans hK_hi (div_le_self hl1_pos.le hden)
  -- `L_t ≥ L0 / K0 ≥ N / K0^2 ≥ N / l1^2 ≥ N^(3/4)` so `L_t ≥ 10^6` and `log L_t ≥ l1 / 2`!
  have hN12_le_Lmin : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / (p.K : ℝ) ^ 2 := by
    have hK2 : (p.K : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (p.K : ℝ) ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le_l1 2
      have h2 : l1 ^ 2 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
      exact le_trans (le_trans h1 h2) h100
    rw [le_div_iff₀ (pow_pos hK_pos 2)]
    have hN14 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      rwa [Real.rpow_one] at h1
    exact le_trans (mul_le_mul_of_nonneg_left hK2 (by positivity)) hN14
  have hL0_ge_N12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (p.L0 : ℝ) := by
    have hK1 : (1 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast (show 1 ≤ p.K by omega)
    have h1 : (N : ℝ) / (p.K : ℝ) ^ 2 ≤ (N : ℝ) / (p.K : ℝ) :=
      div_le_div_of_nonneg_left hN_pos.le hK_pos (by nlinarith only [hK1])
    exact le_trans (le_trans hN12_le_Lmin h1) hL0_lo
  have hN12_big : (10 ^ 6 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (10 ^ 6 : ℝ) ≤ l1 ^ 100 :=
      le_trans (by norm_num : (10 ^ 6 : ℝ) ≤ (20000 : ℝ) ^ 100) (pow_le_pow_left₀ (by norm_num) hl1 100)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    linarith only [h1, h100, h2]
  have hlog_N12 : l1 / 2 ≤ Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [Real.log_rpow hN_pos]; dsimp only [l1, log1]; linarith
  have hctx := thm1CtxFor_valid hN0
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- Helper: `x ↦ x * (log(L/x + 2) + 2)` and `x ↦ x * (log(L/x + 2) + 2)^2` on `[1, B]`!
  have hC_Cp : 10 ^ 5 * Cp ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_Cg : 10 ^ 5 * Cg ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_c2 : 10 ^ 5 * (c2 + 1) ≤ C := le_max_right _ _
  constructor
  · intro s hs t ht
    have hs_lo : 2 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs_hi : s < p.K := (Finset.mem_Ico.mp hs).2
    have hinv := recNodeInterval_inv hctx hs_lo hs_hi ht
    set X := (recNodeInterval p s t).1
    set L := (recNodeInterval p s t).2
    set gs := segPrimeGaps X L
    have hL_ge_N12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
      have h1 : (p.L0 : ℝ) ≤ (L : ℝ) * (p.K : ℝ) := by exact_mod_cast hinv.hL_ge_L0_div_K
      have h2 : (N : ℝ) / (p.K : ℝ) ^ 2 ≤ (L : ℝ) := by
        rw [div_le_iff₀ (pow_pos hK_pos 2)]
        have h3 : (N : ℝ) ≤ (p.L0 : ℝ) * (p.K : ℝ) := (div_le_iff₀ hK_pos).mp hL0_lo
        nlinarith only [h1, h3, hK_pos]
      exact le_trans hN12_le_Lmin h2
    have hL_big : 10 ^ 6 ≤ L := by exact_mod_cast le_trans hN12_big hL_ge_N12
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hlogL_ge : l1 / 2 ≤ Real.log (L : ℝ) :=
      le_trans hlog_N12 (Real.log_le_log (by positivity) hL_ge_N12)
    have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
    -- 1. `gs.length ≤ 2 * Cp * L / l1`
    have hdec : gapDecode gs = (List.range' X L).filter (fun q => decide q.Prime) := by
      have hpw_r : (List.range' X L).Pairwise (· < ·) := by
        have hgen : ∀ (n a : ℕ), (List.range' a n).Pairwise (· < ·) := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro a; simp only [List.range'_succ, List.pairwise_cons]
            exact ⟨fun b hb => by rw [List.mem_range'_1] at hb; omega, ih (a + 1)⟩
        exact hgen L X
      unfold gs segPrimeGaps
      have hpos_all : ∀ q ∈ (List.range' X L).filter (fun q => decide q.Prime), 0 < q := fun q hq =>
        (of_decide_eq_true (List.mem_filter.mp hq).2).pos
      have hpw_f : ((List.range' X L).filter (fun q => decide q.Prime)).Pairwise (· < ·) :=
        hpw_r.filter _
      have heq := gapDecode_gapEncodeFromPrev_zero hpw_f hpos_all
      simpa using heq
    have hgs_len_eq : gs.length = ((Finset.Ico X (X + L)).filter Nat.Prime).card := by
      have h1 : gs.length = ((List.range' X L).filter (fun q => decide q.Prime)).length := by
        rw [← gapDecode_length gs, hdec]
      rw [h1]
      have hnd : ((List.range' X L).filter (fun q => decide q.Prime)).Nodup :=
        (List.nodup_range' (s := X) (n := L)).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext q; simp [List.mem_range'_1, Finset.mem_Ico]
    have hgs_len_le : (gs.length : ℝ) ≤ 2 * Cp * (L : ℝ) / l1 := by
      rw [hgs_len_eq]
      have hs1 := hShort X L hL_big
      have hdiv : (L : ℝ) / Real.log (L : ℝ) ≤ 2 * (L : ℝ) / l1 := by
        rw [div_le_div_iff₀ hlogL_pos hl1_pos]; nlinarith only [hlogL_ge, hL_pos]
      have hm := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ Cp)
      linarith only [hs1, hm, show Cp * (L : ℝ) / Real.log (L : ℝ) = Cp * ((L : ℝ) / Real.log (L : ℝ)) by ring,
        show Cp * (2 * (L : ℝ) / l1) = 2 * Cp * (L : ℝ) / l1 by ring]
    have hgs_mem : ∀ q ∈ gapDecode gs, X ≤ q ∧ q < X + L := by
      intro q hq
      rw [hdec, List.mem_filter, List.mem_range'_1] at hq
      exact hq.1
    have hgs_x0_bits : ∀ x₀ : ℕ, x₀ < X + L → ((scNatEnc x₀).length : ℝ) + 1 ≤ 4 * l1 := by
      intro x₀ hx₀
      have hle : x₀ ≤ 2 * N := by
        have h1 : (X + L : ℝ) ≤ (thm1NPrime p : ℝ) := by exact_mod_cast hinv.hXL_le_n'
        have : X + L ≤ 2 * N := by exact_mod_cast le_trans h1 hn'_hi
        omega
      have henc : (scNatEnc x₀).length ≤ (natEnc (2 * N)).length := natEnc_length_mono hle
      have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := 2 * N) (by omega)
      have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ l1 + 1 := by
        push_cast; rw [Real.log_mul (by norm_num) hN_pos.ne']
        change Real.log 2 + l1 ≤ l1 + 1; linarith [Real.log_two_lt_d9]
      have hdiv : Real.log ((2 * N : ℕ) : ℝ) / Real.log 2 ≤ 2 * (l1 + 1) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hcast : ((scNatEnc x₀).length : ℝ) ≤ ((natEnc (2 * N)).length : ℝ) := by exact_mod_cast henc
      linarith only [hcast, hlen, hdiv, hl1]
    have hL_div_l1_ge : 4 * l1 ≤ (L : ℝ) / l1 := by
      rw [le_div_iff₀ hl1_pos]
      have h1 : 4 * l1 ^ 2 ≤ l1 ^ 100 := by
        have ha : 4 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
        exact le_trans ha (pow_le_pow_right₀ (by linarith) (by decide))
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      linarith only [h1, h100, h2, hL_ge_N12, show 4 * l1 * l1 = 4 * l1 ^ 2 by ring]
    -- Helper: bound `m * (log(L / m + 2) + 2)` and `m * (log(L / m + 2) + 2)^2` for `m ≤ 2 * Cp * L / l1`!
    set M0 : ℝ := 2 * Cp * (L : ℝ) / l1
    have hM0_ge1 : 1 ≤ M0 := by
      have : (L : ℝ) / l1 ≥ 4 * l1 := hL_div_l1_ge
      have h2 : 2 * Cp * ((L : ℝ) / l1) ≥ 1 := by nlinarith only [hCp1, this, hl1]
      linarith only [h2, show 2 * Cp * ((L : ℝ) / l1) = M0 by dsimp only [M0]; ring]
    have hlog_l1_le : Real.log (l1 + 2) ≤ 2 * l2 := by
      have h1 : l1 + 2 ≤ l1 ^ 2 := by nlinarith only [hl1]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; change Real.log (l1 + 2) ≤ 2 * l2 at h2; exact h2
    -- 2. `gapStreamBits gs`
    have hbits_le : (gapStreamBits gs : ℝ) ≤ 40 * Cp * (L : ℝ) * l2 / l1 := by
      cases hgs : gs with
      | nil => simp only [gapStreamBits_nil, Nat.cast_zero]; positivity
      | cons x0 rest =>
        have hx0_lt : x0 < X + L := by
          have hmem : x0 ∈ gapDecode gs := by rw [hgs]; simp [gapDecode]
          exact (hgs_mem x0 hmem).2
        have hx0_b := hgs_x0_bits x0 hx0_lt
        cases hrest : rest with
        | nil =>
          simp only [gapStreamBits_cons, gapStreamBits_nil, add_zero, Nat.cast_add, Nat.cast_one]
          have h1 : 4 * l1 ≤ (L : ℝ) * l2 / l1 := by
            have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith) (div_nonneg hL_pos.le hl1_pos.le)
            linarith only [hL_div_l1_ge, this, show (L : ℝ) / l1 * l2 = (L : ℝ) * l2 / l1 by ring]
          have h2 : (L : ℝ) * l2 / l1 ≤ 40 * Cp * (L : ℝ) * l2 / l1 := by
            have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 40 * Cp by linarith) (by positivity : 0 ≤ (L : ℝ) * l2 / l1)
            linarith only [this, show 40 * Cp * ((L : ℝ) * l2 / l1) = 40 * Cp * (L : ℝ) * l2 / l1 by ring]
          linarith only [hx0_b, h1, h2]
        | cons d ds =>
          have hne : (d :: ds) ≠ [] := List.cons_ne_nil d ds
          have hj := gapStreamBits_le_jensen (x₀ := x0) (gs := d :: ds) (X := X) (X' := X + L) hne
            (by rw [← hrest, ← hgs]; exact hgs_mem)
          rw [Nat.add_sub_cancel_left] at hj
          set m : ℝ := ((d :: ds).length : ℝ)
          have hm_pos : 0 < m := by dsimp only [m]; exact_mod_cast (show 0 < (d :: ds).length by simp)
          have hm_le : m ≤ M0 := by
            have h1 : (d :: ds).length ≤ gs.length := by rw [hgs, hrest]; simp
            have h1R : m ≤ (gs.length : ℝ) := by dsimp only [m]; exact_mod_cast h1
            exact le_trans h1R hgs_len_le
          -- Split on `m ≤ L / l1^2` vs `m > L / l1^2`!
          have hterm : m * (Real.log ((L : ℝ) / m + 1) / Real.log 2 + 2) ≤ 30 * Cp * (L : ℝ) * l2 / l1 := by
            have hbr_nn : 0 ≤ Real.log ((L : ℝ) / m + 1) / Real.log 2 + 2 := by
              have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / m + 1 by linarith [div_nonneg hL_pos.le hm_pos.le])
              have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_ge]
              linarith [div_nonneg this hlog2_pos.le]
            by_cases hsm : m ≤ (L : ℝ) / l1 ^ 2
            · have hL_le_2N : (L : ℝ) ≤ 2 * (N : ℝ) := by
                have : L ≤ thm1NPrime p := le_trans (Nat.le_add_left L X) hinv.hXL_le_n'
                exact le_trans (by exact_mod_cast this) hn'_hi
              have hlog_m : Real.log ((L : ℝ) / m + 1) ≤ 2 * l1 := by
                have h1 : (L : ℝ) / m + 1 ≤ 4 * (N : ℝ) := by
                  have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (show 1 ≤ (d :: ds).length by simp)
                  have hdiv : (L : ℝ) / m ≤ (L : ℝ) := div_le_self hL_pos.le hm1
                  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
                  linarith only [hdiv, hL_le_2N, hN1]
                have h2 := Real.log_le_log (by positivity) h1
                rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
                have hlog4 : Real.log 4 ≤ 2 := by
                  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
                    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
                    have h4e := pow_le_pow_left₀ (by norm_num) h2e 2
                    rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
                  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
                    _ = 2 := Real.log_exp 2
                change Real.log ((L : ℝ) / m + 1) ≤ Real.log 4 + l1 at h2
                linarith only [h2, hlog4, hl1]
              have hbr : Real.log ((L : ℝ) / m + 1) / Real.log 2 + 2 ≤ 5 * l1 := by
                have h1 : Real.log ((L : ℝ) / m + 1) / Real.log 2 ≤ 4 * l1 := by
                  rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog_m, hlog2_ge, hl1_pos]
                linarith only [h1, hl1]
              have h1 := mul_le_mul hsm hbr hbr_nn (by positivity)
              have h2 : (L : ℝ) / l1 ^ 2 * (5 * l1) = 5 * (L : ℝ) / l1 := by field_simp [hl1_pos.ne']
              have h3 : 5 * (L : ℝ) / l1 ≤ 30 * Cp * (L : ℝ) * l2 / l1 := by
                have : (5 : ℝ) ≤ 30 * Cp * l2 := by nlinarith only [hCp1, hl2]
                have hm := mul_le_mul_of_nonneg_right this (div_nonneg hL_pos.le hl1_pos.le)
                linarith only [hm, show 5 * ((L : ℝ) / l1) = 5 * (L : ℝ) / l1 by ring,
                  show 30 * Cp * l2 * ((L : ℝ) / l1) = 30 * Cp * (L : ℝ) * l2 / l1 by ring]
              linarith only [h1, h2, h3]
            · push Not at hsm
              have hdiv_le : (L : ℝ) / m ≤ l1 ^ 2 := by
                rw [div_le_iff₀ hm_pos]
                have h1 := (div_lt_iff₀ (pow_pos hl1_pos 2)).mp hsm
                linarith only [h1]
              have hlog_le : Real.log ((L : ℝ) / m + 1) ≤ 3 * l2 := by
                have h1 : (L : ℝ) / m + 1 ≤ l1 ^ 3 := by nlinarith only [hdiv_le, hl1]
                have h2 := Real.log_le_log (by positivity) h1
                rw [Real.log_pow] at h2; push_cast at h2; change Real.log ((L : ℝ) / m + 1) ≤ 3 * l2 at h2; exact h2
              have hbr : Real.log ((L : ℝ) / m + 1) / Real.log 2 + 2 ≤ 7 * l2 := by
                have h1 : Real.log ((L : ℝ) / m + 1) / Real.log 2 ≤ 6 * l2 := by
                  rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog_le, hlog2_ge, hl2_pos]
                linarith only [h1, hl2]
              have h1 := mul_le_mul hm_le hbr hbr_nn (by positivity)
              have h14 : M0 * (7 * l2) = 14 * Cp * (L : ℝ) * l2 / l1 := by dsimp only [M0]; ring
              have hnn16 : (0 : ℝ) ≤ 16 * Cp * (L : ℝ) * l2 / l1 := by positivity
              have h30 : 14 * Cp * (L : ℝ) * l2 / l1 + 16 * Cp * (L : ℝ) * l2 / l1 = 30 * Cp * (L : ℝ) * l2 / l1 := by ring
              linarith only [h1, h14, hnn16, h30]
          have hx0_le : 4 * l1 ≤ 10 * Cp * (L : ℝ) * l2 / l1 := by
            have : (1 : ℝ) ≤ 10 * Cp * l2 := by nlinarith only [hCp1, hl2]
            have hm := mul_le_mul_of_nonneg_right this (div_nonneg hL_pos.le hl1_pos.le)
            linarith only [hL_div_l1_ge, hm, show 10 * Cp * l2 * ((L : ℝ) / l1) = 10 * Cp * (L : ℝ) * l2 / l1 by ring]
          linarith only [hj, hx0_b, hterm, hx0_le,
            show 10 * Cp * (L : ℝ) * l2 / l1 + 30 * Cp * (L : ℝ) * l2 / l1 = 40 * Cp * (L : ℝ) * l2 / l1 by ring]
    -- 3. `gapStreamSqBits gs`
    have hsq_le : (gapStreamSqBits gs : ℝ) ≤ 10 ^ 5 * Cp * (L : ℝ) * l2 ^ 2 / l1 := by
      have hj := gapStreamSqBits_le_jensen (X := X) (L := L) (gs := gs) hgs_mem
      dsimp only at hj
      set m : ℝ := ((max 1 gs.length : ℕ) : ℝ)
      have hm_ge1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast le_max_left 1 gs.length
      have hm_pos : 0 < m := by linarith
      have hm_le : m ≤ M0 := by
        dsimp only [m]; rw [Nat.cast_max]; simp only [Nat.cast_one]; exact max_le hM0_ge1 hgs_len_le
      by_cases hsm : m ≤ (L : ℝ) / l1 ^ 3
      · have hL_le_2N : (L : ℝ) ≤ 2 * (N : ℝ) := by
          have : L ≤ thm1NPrime p := le_trans (Nat.le_add_left L X) hinv.hXL_le_n'
          exact le_trans (by exact_mod_cast this) hn'_hi
        have hlog_m : Real.log ((L : ℝ) / m + 2) + 2 ≤ 2 * l1 := by
          have h1 : (L : ℝ) / m + 2 ≤ 4 * (N : ℝ) := by
            have hdiv : (L : ℝ) / m ≤ (L : ℝ) := div_le_self hL_pos.le hm_ge1
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
            linarith only [hdiv, hL_le_2N, hN1]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
          have hlog4 : Real.log 4 ≤ 2 := by
            have h4 : (4 : ℝ) ≤ Real.exp 2 := by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
              have h4e := pow_le_pow_left₀ (by norm_num) h2e 2
              rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
            calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
              _ = 2 := Real.log_exp 2
          change Real.log ((L : ℝ) / m + 2) ≤ Real.log 4 + l1 at h2
          linarith only [h2, hlog4, hl1]
        have hsq1 : (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 ≤ 4 * l1 ^ 2 := by
          have h1 := pow_le_pow_left₀ (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / m + 2 by linarith [div_nonneg hL_pos.le hm_pos.le])
            linarith) hlog_m 2
          linarith only [h1, show (2 * l1) ^ 2 = 4 * l1 ^ 2 by ring]
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 128)) hsq1 (by positivity) (by positivity)
        have hr : 128 * ((L : ℝ) / l1 ^ 3) * (4 * l1 ^ 2) = 512 * (L : ℝ) / l1 := by field_simp [hl1_pos.ne']; ring
        have h3 : 512 * (L : ℝ) / l1 ≤ 10 ^ 5 * Cp * (L : ℝ) * l2 ^ 2 / l1 := by
          have : (512 : ℝ) ≤ 10 ^ 5 * Cp * l2 ^ 2 := by nlinarith only [hCp1, hl2]
          have hm := mul_le_mul_of_nonneg_right this (div_nonneg hL_pos.le hl1_pos.le)
          linarith only [hm, show 512 * ((L : ℝ) / l1) = 512 * (L : ℝ) / l1 by ring,
            show 10 ^ 5 * Cp * l2 ^ 2 * ((L : ℝ) / l1) = 10 ^ 5 * Cp * (L : ℝ) * l2 ^ 2 / l1 by ring]
        linarith only [hj, h2, hr, h3, show 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 =
          (128 * m) * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 by ring]
      · push Not at hsm
        have hdiv_le : (L : ℝ) / m ≤ l1 ^ 3 := by
          rw [div_le_iff₀ hm_pos]; linarith [(div_lt_iff₀ (pow_pos hl1_pos 3)).mp hsm]
        have hlog_le : Real.log ((L : ℝ) / m + 2) + 2 ≤ 5 * l2 := by
          have h1 : (L : ℝ) / m + 2 ≤ l1 ^ 4 := by
            have hl1_3 : (2 : ℝ) ≤ l1 ^ 3 := by
              have h1' : (2 : ℝ) ≤ l1 ^ 1 := by linarith only [hl1]
              exact le_trans h1' (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
            have ha : l1 ^ 3 + 2 ≤ l1 ^ 4 := by
              have hb : 2 * l1 ^ 3 ≤ l1 * l1 ^ 3 := mul_le_mul_of_nonneg_right (by linarith only [hl1]) (pow_nonneg hl1_pos.le 3)
              linarith only [hl1_3, hb, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
            linarith only [hdiv_le, ha]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2; push_cast at h2; change Real.log ((L : ℝ) / m + 2) ≤ 4 * l2 at h2; linarith only [h2, hl2]
        have hsq1 : (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 ≤ 25 * l2 ^ 2 := by
          have h1 := pow_le_pow_left₀ (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / m + 2 by linarith [div_nonneg hL_pos.le hm_pos.le])
            linarith) hlog_le 2
          linarith only [h1, show (5 * l2) ^ 2 = 25 * l2 ^ 2 by ring]
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 128)) hsq1 (by positivity) (by positivity)
        have hr : 128 * M0 * (25 * l2 ^ 2) = 6400 * Cp * (L : ℝ) * l2 ^ 2 / l1 := by dsimp only [M0]; ring
        have hnn : (0 : ℝ) ≤ (10 ^ 5 - 6400) * Cp * (L : ℝ) * l2 ^ 2 / l1 := by positivity
        linarith only [hj, h2, hr, hnn,
          show 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 = (128 * m) * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 by ring,
          show 6400 * Cp * (L : ℝ) * l2 ^ 2 / l1 + (10 ^ 5 - 6400) * Cp * (L : ℝ) * l2 ^ 2 / l1 = 10 ^ 5 * Cp * (L : ℝ) * l2 ^ 2 / l1 by ring]
    -- 4. `(natListEnc gs).length = 2 * gapStreamBits gs`
    have henc_le : ((natListEnc gs).length : ℝ) ≤ 80 * Cp * (L : ℝ) * l2 / l1 := by
      have h1 : ((natListEnc gs).length : ℝ) = 2 * (gapStreamBits gs : ℝ) := by
        exact_mod_cast natListEnc_length_eq gs
      linarith only [h1, hbits_le, show 2 * (40 * Cp * (L : ℝ) * l2 / l1) = 80 * Cp * (L : ℝ) * l2 / l1 by ring]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (show 2 * Cp ≤ C by linarith) (div_nonneg hL_pos.le hl1_pos.le)
      linarith only [hgs_len_le, this, show 2 * Cp * ((L : ℝ) / l1) = 2 * Cp * (L : ℝ) / l1 by ring,
        show C * ((L : ℝ) / l1) = C * (L : ℝ) / l1 by ring]
    · have := mul_le_mul_of_nonneg_right (show 40 * Cp ≤ C by linarith) (by positivity : 0 ≤ (L : ℝ) * l2 / l1)
      linarith only [hbits_le, this, show 40 * Cp * ((L : ℝ) * l2 / l1) = 40 * Cp * (L : ℝ) * l2 / l1 by ring,
        show C * ((L : ℝ) * l2 / l1) = C * (L : ℝ) * l2 / l1 by ring]
    · have := mul_le_mul_of_nonneg_right hC_Cp (by positivity : 0 ≤ (L : ℝ) * l2 ^ 2 / l1)
      linarith only [hsq_le, this, show 10 ^ 5 * Cp * ((L : ℝ) * l2 ^ 2 / l1) = 10 ^ 5 * Cp * (L : ℝ) * l2 ^ 2 / l1 by ring,
        show C * ((L : ℝ) * l2 ^ 2 / l1) = C * (L : ℝ) * l2 ^ 2 / l1 by ring]
    · have := mul_le_mul_of_nonneg_right (show 80 * Cp ≤ C by linarith) (by positivity : 0 ≤ (L : ℝ) * l2 / l1)
      linarith only [henc_le, this, show 80 * Cp * ((L : ℝ) * l2 / l1) = 80 * Cp * (L : ℝ) * l2 / l1 by ring,
        show C * ((L : ℝ) * l2 / l1) = C * (L : ℝ) * l2 / l1 by ring]
  · -- Base prime tape `P_base = (thm2OddPrimeState (2 * p.L0)).2`
    set Pb := (thm2OddPrimeState (2 * p.L0)).2
    have hL0_pos : (0 : ℝ) < (p.L0 : ℝ) := lt_of_lt_of_le (by positivity) hL0_ge_N12
    have h2L0_ge4 : 4 ≤ 2 * p.L0 := by
      have : 10 ^ 6 ≤ p.L0 := by exact_mod_cast le_trans hN12_big hL0_ge_N12
      omega
    have h2L0_le_2N : (2 * p.L0 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (2 * p.L0 : ℝ) ≤ (thm1NPrime p : ℝ) := by
        have h1 : 2 * p.L0 ≤ p.K * p.L0 := Nat.mul_le_mul_right p.L0 (by omega)
        exact_mod_cast h1
      linarith only [this, hn'_hi]
    have hlog2L0_ge : l1 / 2 ≤ Real.log ((2 * p.L0 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((2 * p.L0 : ℕ) : ℝ) := by push_cast; linarith
      exact le_trans hlog_N12 (Real.log_le_log (by positivity) h1)
    have hlog2L0_pos : 0 < Real.log ((2 * p.L0 : ℕ) : ℝ) := by linarith
    have hPb_len : (Pb.length : ℝ) ≤ 4 * c2 * (p.L0 : ℝ) / l1 := by
      have hdec : gapDecode Pb = thm2OddPrimesBelow (2 * p.L0) := gapDecode_thm2OddPrimeState (2 * p.L0)
      have hlen_eq : Pb.length = (thm2OddPrimesBelow (2 * p.L0)).length := by
        rw [← hdec, gapDecode_length]
      have hle_pi : (thm2OddPrimesBelow (2 * p.L0)).length ≤ (primesUpTo (2 * p.L0)).length := by
        have hnd : (thm2OddPrimesBelow (2 * p.L0)).Nodup :=
          (thm2OddPrimesBelow_pairwise_lt (2 * p.L0)).nodup
        have hnd2 : (primesUpTo (2 * p.L0)).Nodup := by
          unfold primesUpTo; exact List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hnd2]
        refine Finset.card_le_card fun q hq => ?_
        rw [List.mem_toFinset, thm2OddPrimesBelow_mem_iff] at hq
        rw [List.mem_toFinset]; unfold primesUpTo
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hq.1⟩
      have hpi := (hCheb (2 * p.L0) (by omega)).2
      have hcast : (Pb.length : ℝ) ≤ c2 * (((2 * p.L0 : ℕ) : ℝ) / Real.log ((2 * p.L0 : ℕ) : ℝ)) := by
        have hleR : (Pb.length : ℝ) ≤ ((primesUpTo (2 * p.L0)).length : ℝ) := by exact_mod_cast (hlen_eq ▸ hle_pi)
        exact le_trans hleR (by simpa [mul_div_assoc] using hpi)
      have hdiv : ((2 * p.L0 : ℕ) : ℝ) / Real.log ((2 * p.L0 : ℕ) : ℝ) ≤ 4 * (p.L0 : ℝ) / l1 := by
        rw [div_le_div_iff₀ hlog2L0_pos hl1_pos]
        have hmul := mul_le_mul_of_nonneg_left hlog2L0_ge (show 0 ≤ 4 * (p.L0 : ℝ) by positivity)
        push_cast at hmul ⊢
        linarith only [hmul, show 4 * (p.L0 : ℝ) * (l1 / 2) = 2 * (p.L0 : ℝ) * l1 by ring]
      have hm := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ c2)
      linarith only [hcast, hm, show c2 * (4 * (p.L0 : ℝ) / l1) = 4 * c2 * (p.L0 : ℝ) / l1 by ring]
    have hPb_bits : (gapStreamBits Pb : ℝ) ≤ 20 * Cg * (p.L0 : ℝ) * l2 / l1 := by
      have hdec : gapDecode Pb = thm2OddPrimesBelow (2 * p.L0) := gapDecode_thm2OddPrimeState (2 * p.L0)
      have hpw : (gapDecode Pb).Pairwise (· < ·) := by rw [hdec]; exact thm2OddPrimesBelow_pairwise_lt _
      have hmem : ∀ q ∈ gapDecode Pb, q.Prime ∧ q < 2 * p.L0 := by
        intro q hq; rw [hdec, thm2OddPrimesBelow_mem_iff] at hq; exact ⟨hq.1, hq.2.2⟩
      have hg := hGapBase (2 * p.L0) Pb h2L0_ge4 hpw hmem
      have hlog2L0_hi : Real.log ((2 * p.L0 : ℕ) : ℝ) ≤ 2 * l1 := by
        have h1 : Real.log ((2 * p.L0 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by positivity) (by push_cast; exact h2L0_le_2N)
        rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
        change Real.log ((2 * p.L0 : ℕ) : ℝ) ≤ Real.log 2 + l1 at h1
        linarith only [h1, Real.log_two_lt_d9, hl1]
      have hll_hi : Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) ≤ 2 * l2 := by
        have h1 : Real.log ((2 * p.L0 : ℕ) : ℝ) + 2 ≤ l1 ^ 2 := by nlinarith only [hlog2L0_hi, hl1]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; simpa only [l2, log2, l1, log1, Nat.cast_ofNat] using h2
      have hterm1 : ((2 * p.L0 : ℕ) : ℝ) * Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) /
          Real.log ((2 * p.L0 : ℕ) : ℝ) ≤ 8 * (p.L0 : ℝ) * l2 / l1 := by
        have hnum : ((2 * p.L0 : ℕ) : ℝ) * Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) ≤ 4 * (p.L0 : ℝ) * l2 := by
          have hm := mul_le_mul_of_nonneg_left hll_hi (by positivity : 0 ≤ ((2 * p.L0 : ℕ) : ℝ))
          push_cast at hm ⊢
          linarith only [hm, show 2 * (p.L0 : ℝ) * (2 * l2) = 4 * (p.L0 : ℝ) * l2 by ring]
        calc ((2 * p.L0 : ℕ) : ℝ) * Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) / Real.log ((2 * p.L0 : ℕ) : ℝ)
            ≤ 4 * (p.L0 : ℝ) * l2 / (l1 / 2) := div_le_div₀ (by positivity) hnum (by positivity) hlog2L0_ge
          _ = 8 * (p.L0 : ℝ) * l2 / l1 := by ring
      have hterm2 : Real.log ((2 * p.L0 : ℕ) : ℝ) + 1 ≤ (p.L0 : ℝ) * l2 / l1 := by
        have h1 : 3 * l1 ≤ (p.L0 : ℝ) / l1 := by
          rw [le_div_iff₀ hl1_pos]
          have ha : 3 * l1 ^ 2 ≤ l1 ^ 100 := by
            have hb : 3 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
            exact le_trans hb (pow_le_pow_right₀ (by linarith) (by decide))
          have hc : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
          linarith only [ha, h100, hc, hL0_ge_N12, show 3 * l1 * l1 = 3 * l1 ^ 2 by ring]
        have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith) (div_nonneg hL0_pos.le hl1_pos.le)
        linarith only [hlog2L0_hi, hl1, h1, h2, show (p.L0 : ℝ) / l1 * l2 = (p.L0 : ℝ) * l2 / l1 by ring]
      have hsum : ((2 * p.L0 : ℕ) : ℝ) * Real.log (Real.log ((2 * p.L0 : ℕ) : ℝ) + 2) /
          Real.log ((2 * p.L0 : ℕ) : ℝ) + Real.log ((2 * p.L0 : ℕ) : ℝ) + 1 ≤ 9 * (p.L0 : ℝ) * l2 / l1 := by
        linarith only [hterm1, hterm2, show 8 * (p.L0 : ℝ) * l2 / l1 + (p.L0 : ℝ) * l2 / l1 = 9 * (p.L0 : ℝ) * l2 / l1 by ring]
      have hm := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ Cg)
      have hnn11 : (0 : ℝ) ≤ 11 * Cg * (p.L0 : ℝ) * l2 / l1 := by positivity
      linarith only [hg, hm, hnn11, show Cg * (9 * (p.L0 : ℝ) * l2 / l1) = 9 * Cg * (p.L0 : ℝ) * l2 / l1 by ring,
        show 9 * Cg * (p.L0 : ℝ) * l2 / l1 + 11 * Cg * (p.L0 : ℝ) * l2 / l1 = 20 * Cg * (p.L0 : ℝ) * l2 / l1 by ring]
    have hPb_enc : ((natListEnc Pb).length : ℝ) ≤ 40 * Cg * (p.L0 : ℝ) * l2 / l1 := by
      have h1 : ((natListEnc Pb).length : ℝ) = 2 * (gapStreamBits Pb : ℝ) := by
        exact_mod_cast natListEnc_length_eq Pb
      linarith only [h1, hPb_bits, show 2 * (20 * Cg * (p.L0 : ℝ) * l2 / l1) = 40 * Cg * (p.L0 : ℝ) * l2 / l1 by ring]
    refine ⟨?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (show 4 * c2 ≤ C by linarith) (div_nonneg hL0_pos.le hl1_pos.le)
      linarith only [hPb_len, this, show 4 * c2 * ((p.L0 : ℝ) / l1) = 4 * c2 * (p.L0 : ℝ) / l1 by ring,
        show C * ((p.L0 : ℝ) / l1) = C * (p.L0 : ℝ) / l1 by ring]
    · have := mul_le_mul_of_nonneg_right (show 20 * Cg ≤ C by linarith) (by positivity : 0 ≤ (p.L0 : ℝ) * l2 / l1)
      linarith only [hPb_bits, this, show 20 * Cg * ((p.L0 : ℝ) * l2 / l1) = 20 * Cg * (p.L0 : ℝ) * l2 / l1 by ring,
        show C * ((p.L0 : ℝ) * l2 / l1) = C * (p.L0 : ℝ) * l2 / l1 by ring]
    · have := mul_le_mul_of_nonneg_right (show 40 * Cg ≤ C by linarith) (by positivity : 0 ≤ (p.L0 : ℝ) * l2 / l1)
      linarith only [hPb_enc, this, show 40 * Cg * ((p.L0 : ℝ) * l2 / l1) = 40 * Cg * (p.L0 : ℝ) * l2 / l1 by ring,
        show C * ((p.L0 : ℝ) * l2 / l1) = C * (p.L0 : ℝ) * l2 / l1 by ring]

set_option maxHeartbeats 1200000 in
/-- Uniform bounds on `(recCtxEnc (thm1CtxFor N)).length` and `recStateLenBound (thm1CtxFor N) s`! -/
lemma eventually_thm1_ctx_and_stateLen_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ((recCtxEnc (thm1CtxFor N)).length : ℝ) ≤ C * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ∧
      ∀ s ∈ Finset.Ico 2 p.K,
        (recStateLenBound (thm1CtxFor N) s : ℝ) ≤ C * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  obtain ⟨Cs, hCs1, hSeg_ev⟩ := eventually_thm1_segPrimeGaps_bits_le
  obtain ⟨Cp, hCp⟩ := paramsEnc_computeSieveParams_length_le
  set C : ℝ := 10 ^ 12 * (Cs + (Cp : ℝ) + 1)
  refine ⟨C, by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) Cp], ?_⟩
  filter_upwards [eventually_thm1Params_basic, eventually_ge_atTop thm1ThresholdN0,
    eventually_recMaxFlagsBound_le, hSeg_ev, eventually_log1_pow_le_rpow14 100 (by decide)] with N hbas hN0 hFl hSeg h100
  set p := computeSieveParams N
  set ctx := thm1CtxFor N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hB1_hi : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_lo : l1 / 2000 ≤ (p.W1 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW2_lo : l1 ^ (2 * cParam + 11) ≤ (p.W2 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_hi : (thm1WorkW p : ℝ) ≤ 4000 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hctxV := thm1CtxFor_valid hN0
  -- 1. Bound each of the 4 components of `recCtxEnc ctx`:
  have hPar_le : ((paramsEnc p).length : ℝ) ≤ (Cp : ℝ) * (4 * l1 + 1) := by
    have h1 := hCp N
    have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := N) (by omega)
    have hlog2_ge : (0.5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog2_ge, hl1_pos]
    have hN_l : ((natEnc N).length : ℝ) ≤ 4 * l1 := by
      change ((encodingNatBool.encode N).length : ℝ) ≤ 4 * l1; dsimp only [l1, log1] at *; linarith only [hlen, hdiv, hl1]
    have hcast : ((paramsEnc p).length : ℝ) ≤ (Cp : ℝ) * (((natEnc N).length : ℝ) + 1) := by exact_mod_cast h1
    nlinarith only [hcast, hN_l, Nat.cast_nonneg (α := ℝ) Cp]
  have hHp_le : ((natListEnc ctx.1.2).length : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by
    have h1 : (natListEnc ctx.1.2).length ≤ 2 * ctx.1.2.length * (thm1WorkW p + 1) := by
      rw [natListEnc_length_eq]
      have hall : ∀ x ∈ ctx.1.2, (scNatEnc x).length ≤ thm1WorkW p := by
        intro x hx
        have hlt : x < thm1NPrime p :=
          genHigherPowerTriplesFromPrimes_lt (thm1NPrime p) (Model.primesUpTo (Nat.sqrt (thm1NPrime p))) x hx
        have hle := natEnc_length_mono (le_of_lt hlt)
        change (natEnc x).length ≤ thm1WorkW p
        unfold thm1WorkW thm1ConvBitN; clear * - hle; omega
      have hsum : gapStreamBits ctx.1.2 ≤ ctx.1.2.length * (thm1WorkW p + 1) := by
        have : ∀ xs : List ℕ, (∀ x ∈ xs, (scNatEnc x).length ≤ thm1WorkW p) →
            gapStreamBits xs ≤ xs.length * (thm1WorkW p + 1) := by
          intro xs hxs; induction xs with
          | nil => simp [gapStreamBits_nil]
          | cons y ys ih =>
            simp only [gapStreamBits_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz])); omega
        exact this ctx.1.2 hall
      have hr : 2 * ctx.1.2.length * (thm1WorkW p + 1) = 2 * (ctx.1.2.length * (thm1WorkW p + 1)) := by ring
      omega
    have hlen_hp : (ctx.1.2.length : ℝ) ≤ 48 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
      have hlen1 := genHigherPowerTriples_length_le (thm1NPrime p)
      have hsq : (Nat.sqrt (thm1NPrime p) : ℝ) + 1 ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have ha := natSqrt_cast_le_realSqrt (thm1NPrime p)
        have hb := Real.sqrt_le_sqrt hn'_hi
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at hb
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
        nlinarith only [ha, hb, hsq2, hN12]
      have hll : ((Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) + 8 : ℕ) : ℝ) ≤ l1 := by
        have h2' : (Nat.log 2 (thm1NPrime p + 2) : ℝ) ≤ 4 * l1 + 2 := by
          have ha := Nat.cast_le (α := ℝ).mpr (Nat.log_mono_right (b := 2) (Nat.le_succ (thm1NPrime p + 2)))
          have hb := natLog2_le_two_mul_log_add (x := thm1NPrime p + 2)
          have hc : ((thm1NPrime p + 2 : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
            push_cast; have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            nlinarith only [hn'_hi, hN1000]
          have hd := Real.log_le_log (by positivity) hc
          rw [Real.log_pow] at hd
          have hd' : Real.log (((thm1NPrime p + 2 : ℕ) : ℝ) + 2) ≤ 2 * l1 := by
            simpa only [l1, log1, Nat.cast_ofNat] using hd
          linarith only [ha, hb, hd']
        have h4a := Nat.cast_le (α := ℝ).mpr (Nat.log_mono_right (b := 2) (Nat.le_succ (Nat.log 2 (thm1NPrime p + 2) + 2)))
        have h4 := natLog2_le_two_mul_log_add (x := Nat.log 2 (thm1NPrime p + 2) + 2)
        have h5 : ((Nat.log 2 (thm1NPrime p + 2) + 2 : ℕ) : ℝ) + 2 ≤ 5 * l1 := by push_cast; linarith only [h2', hl1]
        have h6 : Real.log (((Nat.log 2 (thm1NPrime p + 2) + 2 : ℕ) : ℝ) + 2) ≤ 5 * l1 / 20 := by
          have ha := Real.log_le_log (by positivity) h5
          have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 * l1 / 100 by positivity)
          have h100l : Real.log 100 ≤ 100 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)]
          have hmul : Real.log (5 * l1) = Real.log 100 + Real.log (5 * l1 / 100) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [ha, hb, h100l, hmul, hl1]
        push_cast; linarith only [h4a, h4, h6, hl1]
      have hcast : (ctx.1.2.length : ℝ) ≤
          12 * ((Nat.sqrt (thm1NPrime p) : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (thm1NPrime p + 2) + 2) + 8 : ℕ) : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hlen1; simpa only [ctx, thm1CtxFor, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 12)) hll (Nat.cast_nonneg _) (by positivity)
      linarith only [hcast, hm, show 12 * (4 * (N : ℝ) ^ ((1 : ℝ) / 2)) * l1 = 48 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 by ring]
    have hcast : ((natListEnc ctx.1.2).length : ℝ) ≤ 2 * (ctx.1.2.length : ℝ) * ((thm1WorkW p : ℝ) + 1) := by
      exact_mod_cast h1
    have h2 : 2 * (ctx.1.2.length : ℝ) * ((thm1WorkW p : ℝ) + 1) ≤ 400000 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hlen_hp (by norm_num : (0 : ℝ) ≤ 2))
        (show (thm1WorkW p : ℝ) + 1 ≤ 4001 * l1 by linarith) (by positivity) (by positivity)
      linarith only [hm, show 2 * (48 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1) * (4001 * l1) =
        384096 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 by ring,
        show (0 : ℝ) ≤ 15904 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 by positivity]
    have h3 : 400000 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 2)]
      have ha : 400000 * l1 ^ 4 ≤ l1 ^ 100 := by
        have h400 : (400000 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hb : 400000 * l1 ^ 4 ≤ l1 ^ 6 := by
          have hm := mul_le_mul_of_nonneg_right h400 (pow_nonneg hl1_pos.le 4)
          linarith only [hm, show l1 ^ 2 * l1 ^ 4 = l1 ^ 6 by ring]
        exact le_trans hb (pow_le_pow_right₀ (by linarith) (by decide))
      have hb : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 2 + 1 / 4 ≤ 1)
        rwa [Real.rpow_one] at this
      have hc := mul_le_mul_of_nonneg_left (le_trans ha h100) (Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ))
      linarith only [hc, hb, show 400000 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 * l1 ^ 2 =
        (N : ℝ) ^ ((1 : ℝ) / 2) * (400000 * l1 ^ 4) by ring]
    linarith only [hcast, h2, h3]
  have hPi_le : ((natListEnc ctx.2.1).length : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by
    have hpi := hctxV.piBnd_spec; dsimp only at hpi
    have h1 : (natListEnc ctx.2.1).length ≤ 2 * ctx.2.1.length * (thm1WorkW p + 1) := by
      rw [natListEnc_length_eq]
      have hsum : gapStreamBits ctx.2.1 ≤ ctx.2.1.length * (thm1WorkW p + 1) := by
        have : ∀ xs : List ℕ, (∀ x ∈ xs, (natEnc x).length ≤ thm1WorkW p) →
            gapStreamBits xs ≤ xs.length * (thm1WorkW p + 1) := by
          intro xs hxs; induction xs with
          | nil => simp [gapStreamBits_nil]
          | cons y ys ih =>
            simp only [gapStreamBits_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz]))
            change (natEnc y).length + 1 + gapStreamBits ys ≤ _; omega
        exact this ctx.2.1 hpi.2.2.1
      have hr : 2 * ctx.2.1.length * (thm1WorkW p + 1) = 2 * (ctx.2.1.length * (thm1WorkW p + 1)) := by ring
      omega
    have hlen_pi : (ctx.2.1.length : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 := by
      rw [hpi.1]
      have hW2_pos : (0 : ℝ) < (p.W2 : ℝ) := lt_of_lt_of_le (by positivity) hW2_lo
      have hdiv : ((thm1NPrime p / p.W2 : ℕ) : ℝ) ≤ (thm1NPrime p : ℝ) / (p.W2 : ℝ) := by
        rw [le_div_iff₀ hW2_pos]; exact_mod_cast Nat.div_mul_le_self (thm1NPrime p) p.W2
      have hW2_91 : l1 ^ 91 ≤ (p.W2 : ℝ) := by simpa [cParam] using hW2_lo
      exact le_trans hdiv (div_le_div₀ (by positivity) hn'_hi (pow_pos hl1_pos 91) hW2_91)
    have hcast : ((natListEnc ctx.2.1).length : ℝ) ≤ 2 * (ctx.2.1.length : ℝ) * ((thm1WorkW p : ℝ) + 1) := by exact_mod_cast h1
    have h2 : 2 * (ctx.2.1.length : ℝ) * ((thm1WorkW p : ℝ) + 1) ≤ 20000 * (N : ℝ) / l1 ^ 90 := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hlen_pi (by norm_num : (0 : ℝ) ≤ 2))
        (show (thm1WorkW p : ℝ) + 1 ≤ 4001 * l1 by linarith) (by positivity) (by positivity)
      have hr : 2 * (2 * (N : ℝ) / l1 ^ 91) * (4001 * l1) = 16004 * (N : ℝ) / l1 ^ 90 := by field_simp [hl1_pos.ne']; ring
      have hnn3996 : (0 : ℝ) ≤ 3996 * (N : ℝ) / l1 ^ 90 := by positivity
      linarith only [hm, hr, hnn3996, show 16004 * (N : ℝ) / l1 ^ 90 + 3996 * (N : ℝ) / l1 ^ 90 = 20000 * (N : ℝ) / l1 ^ 90 by ring]
    have h3 : 20000 * (N : ℝ) / l1 ^ 90 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hl1_pos 90) (pow_pos hl1_pos 2)]
      have h88 : (20000 : ℝ) ≤ l1 ^ 88 := le_trans (by norm_num : (20000 : ℝ) ≤ (20000 : ℝ) ^ 88)
        (pow_le_pow_left₀ (by norm_num) hl1 88)
      have hm := mul_le_mul_of_nonneg_left h88 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 2))
      linarith only [hm, show (N : ℝ) * l1 ^ 2 * l1 ^ 88 = (N : ℝ) * l1 ^ 90 by ring]
    linarith only [hcast, h2, h3]
  have hPb_le : ((natListEnc ctx.2.2).length : ℝ) ≤ 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
    have h1 := hSeg.2.2.2
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_hi (by linarith : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
    have hr1 : Cs * (p.L0 : ℝ) * l2 / l1 = Cs * (p.L0 : ℝ) * (l2 / l1) := by ring
    have hr2 : Cs * (2 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by ring
    change ((natListEnc (thm2OddPrimeState (2 * p.L0)).2).length : ℝ) ≤ _
    linarith only [h1, h2, hr1, hr2]
  have hPar_tiny : (Cp : ℝ) * (4 * l1 + 1) ≤ ((Cp : ℝ) + 1) * ((N : ℝ) / l1 ^ 2) := by
    have h1 : 4 * l1 + 1 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 2)]
      have ha : (4 * l1 + 1) * l1 ^ 2 ≤ l1 ^ 100 := by
        have h41 : 4 * l1 + 1 ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hb : (4 * l1 + 1) * l1 ^ 2 ≤ l1 ^ 4 := by
          have hm := mul_le_mul_of_nonneg_right h41 (sq_nonneg l1)
          linarith only [hm, show l1 ^ 2 * l1 ^ 2 = l1 ^ 4 by ring]
        exact le_trans hb (pow_le_pow_right₀ (by linarith) (by decide))
      have hb : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        rwa [Real.rpow_one] at this
      linarith only [ha, h100, hb]
    have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) Cp)
    linarith only [hm, show (0 : ℝ) ≤ (N : ℝ) / l1 ^ 2 by positivity]
  have hCtx_le : ((recCtxEnc ctx).length : ℝ) ≤
      100 * (Cs + (Cp : ℝ) + 1) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
    have hlen : (recCtxEnc ctx).length =
        2 * (2 * (paramsEnc p).length + 2 + (natListEnc ctx.1.2).length) + 2 +
        (2 * (natListEnc ctx.2.1).length + 2 + (natListEnc ctx.2.2).length) := by
      have hgen : ∀ c : RecCtx, (recCtxEnc c).length =
          2 * (2 * (paramsEnc c.1.1).length + 2 + (natListEnc c.1.2).length) + 2 +
          (2 * (natListEnc c.2.1).length + 2 + (natListEnc c.2.2).length) := fun c => by
        unfold recCtxEnc
        rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
        rfl
      exact hgen ctx
    have hcast : ((recCtxEnc ctx).length : ℝ) =
        4 * ((paramsEnc p).length : ℝ) + 2 * ((natListEnc ctx.1.2).length : ℝ) +
        2 * ((natListEnc ctx.2.1).length : ℝ) + ((natListEnc ctx.2.2).length : ℝ) + 8 := by
      have h := congrArg (Nat.cast (R := ℝ)) hlen; push_cast at h; linarith only [h]
    have h8_le : (8 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 2)]
      have ha : 8 * l1 ^ 2 ≤ l1 ^ 100 := by
        have hb : 8 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
        exact le_trans hb (pow_le_pow_right₀ (by linarith) (by decide))
      have hb : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        rwa [Real.rpow_one] at this
      linarith only [ha, h100, hb]
    set A := (N : ℝ) * l2 / ((p.K : ℝ) * l1)
    set B := (N : ℝ) / l1 ^ 2
    have hA_nn : 0 ≤ A := by positivity
    have hB_nn : 0 ≤ B := by positivity
    have hCp_nn : (0 : ℝ) ≤ (Cp : ℝ) := Nat.cast_nonneg _
    have hParB : ((paramsEnc p).length : ℝ) ≤ ((Cp : ℝ) + 1) * B := le_trans hPar_le hPar_tiny
    have hA_s : 2 * Cs * A ≤ 100 * (Cs + (Cp : ℝ) + 1) * A := by
      have := mul_le_mul_of_nonneg_right (show 2 * Cs ≤ 100 * (Cs + (Cp : ℝ) + 1) by linarith only [hCs1, hCp_nn]) hA_nn
      exact this
    have hB_s : (4 * ((Cp : ℝ) + 1) + 5) * B ≤ 100 * (Cs + (Cp : ℝ) + 1) * B :=
      mul_le_mul_of_nonneg_right (show 4 * ((Cp : ℝ) + 1) + 5 ≤ 100 * (Cs + (Cp : ℝ) + 1) by linarith only [hCs1, hCp_nn]) hB_nn
    linarith only [hcast, hParB, hHp_le, hPi_le, hPb_le, h8_le, hA_s, hB_s,
      show 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) = 2 * Cs * A by dsimp only [A]; ring,
      show 100 * (Cs + (Cp : ℝ) + 1) * (A + B) = 100 * (Cs + (Cp : ℝ) + 1) * A + 100 * (Cs + (Cp : ℝ) + 1) * B by ring]
  -- 2. Bound `recStateLenBound ctx s` uniformly for all `s ∈ Finset.Ico 2 p.K`:
  refine ⟨?_, fun s hs => ?_⟩
  · have hnn : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (show 100 * (Cs + (Cp : ℝ) + 1) ≤ C by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) Cp]) hnn
    linarith only [hCtx_le, this]
  · have hW_sq_le : ((thm1WorkW p + 1) ^ 2 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by
      have h1 : (thm1WorkW p + 1 : ℝ) ^ 2 ≤ (4001 * l1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : (4001 * l1) ^ 2 * l1 ^ 2 ≤ l1 ^ 100 := by
        have ha : (4001 * l1) ^ 2 * l1 ^ 2 ≤ l1 ^ 6 := by
          have hr : (4001 * l1) ^ 2 * l1 ^ 2 = 16008001 * l1 ^ 4 := by ring
          have h16 : (16008001 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
          have hb : 16008001 * l1 ^ 4 ≤ l1 ^ 6 := by
            have hm := mul_le_mul_of_nonneg_right h16 (pow_nonneg hl1_pos.le 4)
            linarith only [hm, show l1 ^ 2 * l1 ^ 4 = l1 ^ 6 by ring]
          linarith only [hr, hb]
        exact le_trans ha (pow_le_pow_right₀ (by linarith) (by decide))
      have h3 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        rwa [Real.rpow_one] at this
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg l1)
      rw [le_div_iff₀ (pow_pos hl1_pos 2)]; linarith only [hm, h2, h100, h3]
    have hTape_le : (((p.L0 / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤
        10 ^ 8 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
      have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by linarith
      have hdiv : ((p.L0 / p.W1 : ℕ) : ℝ) ≤ (p.L0 : ℝ) / (p.W1 : ℝ) := by
        rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L0 p.W1
      have hdiv2 : (p.L0 : ℝ) / (p.W1 : ℝ) ≤ 4000 * (N : ℝ) / ((p.K : ℝ) * l1) := by
        have h1 := div_le_div₀ (by positivity) hL0_hi (by positivity) hW1_lo
        have hr : (2 * (N : ℝ) / (p.K : ℝ)) / (l1 / 2000) = 4000 * (N : ℝ) / ((p.K : ℝ) * l1) := by
          field_simp [hK_pos.ne', hl1_pos.ne']; ring
        linarith only [h1, hr]
      have hB1' : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [hB1_hi, hl2]
      have hm := mul_le_mul (show ((p.L0 / p.W1 : ℕ) : ℝ) + 1 ≤ 4000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hdiv, hdiv2])
        hB1' (by positivity) (by positivity)
      have h1_le : 10001 * l2 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
        have hl2_le : l2 ≤ l1 := by
          have := Real.log_le_sub_one_of_pos hl1_pos; change l2 ≤ l1 - 1 at this; linarith only [this]
        have h1 : 10001 * l2 ^ 2 * l1 ^ 2 ≤ l1 ^ 100 := by
          have ha : 10001 * l2 ^ 2 * l1 ^ 2 ≤ 10001 * l1 ^ 4 := by
            have := pow_le_pow_left₀ hl2_pos.le hl2_le 2
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 10001)) (sq_nonneg l1)
            linarith only [hm, show 10001 * l1 ^ 2 * l1 ^ 2 = 10001 * l1 ^ 4 by ring]
          have hb : 10001 * l1 ^ 4 ≤ l1 ^ 5 := by
            have hm := mul_le_mul_of_nonneg_right (show (10001 : ℝ) ≤ l1 by linarith only [hl1]) (pow_nonneg hl1_pos.le 4)
            linarith only [hm, show l1 * l1 ^ 4 = l1 ^ 5 by ring]
          exact le_trans (le_trans ha hb) (pow_le_pow_right₀ (by linarith) (by decide))
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
          rwa [Real.rpow_one] at this
        rw [le_div_iff₀ (pow_pos hl1_pos 2)]; linarith only [h1, h100, h2]
      push_cast
      have hr : (4000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (10001 * l2 ^ 2) =
          40004000 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) + 10001 * l2 ^ 2 := by ring
      have hnn1 : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      linarith only [hm, hr, h1_le, hnn1, hnn2]
    have hFl_term : (((thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1) + 1) : ℕ) : ℝ) ≤
        2 * (N : ℝ) / l1 ^ 2 := by
      have h1 : ((recMaxFlagsBound p : ℝ) * ((thm1WorkW p : ℝ) + 1) ^ 2) ≤ (N : ℝ) / l1 ^ 2 := by
        have hW2 : ((thm1WorkW p : ℝ) + 1) ^ 2 ≤ (4001 * l1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hm := mul_le_mul hFl hW2 (by positivity) (by positivity)
        have h148 : 4001 ^ 2 * (N : ℝ) / l1 ^ 148 ≤ (N : ℝ) / l1 ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hl1_pos 148) (pow_pos hl1_pos 2)]
          have ha : (4001 ^ 2 : ℝ) ≤ l1 ^ 146 :=
            le_trans (by norm_num : (4001 ^ 2 : ℝ) ≤ (20000 : ℝ) ^ 146) (pow_le_pow_left₀ (by norm_num) hl1 146)
          have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 2))
          linarith only [hb, show (N : ℝ) * l1 ^ 2 * l1 ^ 146 = (N : ℝ) * l1 ^ 148 by ring]
        have hr : (N : ℝ) / l1 ^ 150 * (4001 * l1) ^ 2 = 4001 ^ 2 * (N : ℝ) / l1 ^ 148 := by field_simp [hl1_pos.ne']
        linarith only [hm, hr, h148]
      have h2 : (thm1WorkW p : ℝ) + 1 ≤ (thm1WorkW p + 1 : ℝ) ^ 2 := by nlinarith
      push_cast
      linarith only [h1, h2, hW_sq_le,
        show (N : ℝ) / l1 ^ 2 + (N : ℝ) / l1 ^ 2 = 2 * (N : ℝ) / l1 ^ 2 by ring,
        show ((thm1WorkW p : ℝ) + 1) * ((recMaxFlagsBound p : ℝ) * ((thm1WorkW p : ℝ) + 1) + 1) =
          (recMaxFlagsBound p : ℝ) * ((thm1WorkW p : ℝ) + 1) ^ 2 + ((thm1WorkW p : ℝ) + 1) by ring]
    have hMaxGaps : (((recTuples p.K).sup (fun t =>
        (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length) : ℕ) : ℝ) ≤
        4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
      by_cases hne : (recTuples p.K).Nonempty
      · obtain ⟨t, ht, hEq⟩ := Finset.exists_mem_eq_sup (recTuples p.K) hne
          (fun t => (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length)
        rw [hEq]
        have h1 := (hSeg.1 s hs t ht).2.2.2
        have hinv := recNodeInterval_inv hctxV (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2 ht
        have hL_le : ((recNodeInterval p s t).2 : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
          have hK1 : 1 ≤ (computeSieveParams N).K := by change 1 ≤ p.K; omega
          have h2 : (recNodeInterval p s t).2 ≤ 2 * p.L0 :=
            le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hinv.hM_pos hinv.hM_pos)) (hinv.hL_le_two_L0 hK1)
          have h2R : ((recNodeInterval p s t).2 : ℝ) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast h2
          linarith only [h2R, hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by linarith : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
        linarith only [h1, hm, show Cs * (4 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring,
          show Cs * ((recNodeInterval p s t).2 : ℝ) * l2 / l1 = Cs * ((recNodeInterval p s t).2 : ℝ) * (l2 / l1) by ring]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; simp; positivity
    have hTail : (((natEnc (16 * p.K + 16)).length + (natEnc (thm1NPrime p)).length + 100 : ℕ) : ℝ) ≤
        (N : ℝ) / l1 ^ 2 := by
      have h1 : (natEnc (16 * p.K + 16)).length + (natEnc (thm1NPrime p)).length + 100 ≤ thm1WorkW p + 1 := by
        have hK_le : 16 * p.K + 16 ≤ 32 * thm1NPrime p := by
          have hL0 : 1 ≤ p.L0 := hctxV.guard_facts.2.1
          have : p.K ≤ thm1NPrime p := Nat.le_mul_of_pos_right p.K hL0
          omega
        have ha := natEnc_length_mono hK_le
        have hb : (natEnc (32 * thm1NPrime p)).length ≤ (natEnc (thm1NPrime p)).length + 6 := by
          have hlt : 32 * thm1NPrime p < 2 ^ ((natEnc (thm1NPrime p)).length + 6) := by
            have := TapeSubroutines.lt_two_pow_natEnc_length (thm1NPrime p)
            rw [pow_add]; omega
          rw [natEnc_length, Nat.size_le]; exact hlt
        unfold thm1WorkW thm1ConvBitN; clear * - ha hb; omega
      have h2 : (thm1WorkW p + 1 : ℝ) ≤ (thm1WorkW p + 1 : ℝ) ^ 2 := by nlinarith
      exact le_trans (by exact_mod_cast h1) (le_trans h2 hW_sq_le)
    have hL2_ge : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
      linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
    have hW1_le : (thm1WorkW p + 1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := le_trans (by nlinarith) hW_sq_le
    unfold recStateLenBound; dsimp only [ctx, thm1CtxFor]
    push_cast
    set A2 := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)
    set B2 := (N : ℝ) / l1 ^ 2
    have hA2_nn : 0 ≤ A2 := by positivity
    have hB2_nn : 0 ≤ B2 := by positivity
    have hCp_nn : (0 : ℝ) ≤ (Cp : ℝ) := Nat.cast_nonneg _
    have hSfac : (1 : ℝ) ≤ Cs + (Cp : ℝ) + 1 := by linarith only [hCs1, hCp_nn]
    have hCtx' : ((recCtxEnc ctx).length : ℝ) ≤ 100 * (Cs + (Cp : ℝ) + 1) * (A2 + B2) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hL2_ge (le_refl B2)) (show 0 ≤ 100 * (Cs + (Cp : ℝ) + 1) by linarith only [hSfac])
      exact le_trans hCtx_le this
    have hMG' : (((recTuples p.K).sup (fun t =>
        (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length) : ℕ) : ℝ) ≤
        4 * Cs * A2 := by
      have := mul_le_mul_of_nonneg_left hL2_ge (by linarith : 0 ≤ 4 * Cs)
      linarith only [hMaxGaps, this, show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
    have hMG_s : 4 * Cs * A2 ≤ 4 * (Cs + (Cp : ℝ) + 1) * (A2 + B2) := by
      have h1 := mul_le_mul_of_nonneg_right (show 4 * Cs ≤ 4 * (Cs + (Cp : ℝ) + 1) by linarith only [hCs1, hCp_nn]) hA2_nn
      have h2 : (0 : ℝ) ≤ 4 * (Cs + (Cp : ℝ) + 1) * B2 := by positivity
      linarith only [h1, h2, show 4 * (Cs + (Cp : ℝ) + 1) * (A2 + B2) = 4 * (Cs + (Cp : ℝ) + 1) * A2 + 4 * (Cs + (Cp : ℝ) + 1) * B2 by ring]
    have hAB_s : A2 + B2 ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) := le_mul_of_one_le_left (add_nonneg hA2_nn hB2_nn) hSfac
    have hB_le_AB : B2 ≤ A2 + B2 := le_add_of_nonneg_left hA2_nn
    have hsq_rw : ((thm1WorkW p : ℝ) + 1) * ((thm1WorkW p : ℝ) + 1) = ((thm1WorkW p + 1 : ℝ)) ^ 2 := by ring
    change 30 * (((recCtxEnc ctx).length : ℝ) +
      100 * ((thm1WorkW p : ℝ) + 1) * ((thm1WorkW p : ℝ) + 1) +
      (40 * (((p.L0 / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + 20 * ((thm1WorkW p : ℝ) + 1)) +
      10 * ((thm1WorkW p : ℝ) + 1) * ((recMaxFlagsBound p : ℝ) * ((thm1WorkW p : ℝ) + 1) + 1) +
      (((recTuples p.K).sup (fun t =>
        (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length) : ℕ) : ℝ) +
      ((natEnc (16 * p.K + 16)).length : ℝ) + ((natEnc (thm1NPrime p)).length : ℝ) + 100) ≤ C * (A2 + B2)
    push_cast at hTape_le hFl_term hTail
    have hFl_B : ((thm1WorkW p : ℝ) + 1) * ((recMaxFlagsBound p : ℝ) * ((thm1WorkW p : ℝ) + 1) + 1) ≤ 2 * B2 := by
      linarith only [hFl_term, show 2 * (N : ℝ) / l1 ^ 2 = 2 * B2 by dsimp only [B2]; ring]
    have h40T : 40 * (((p.L0 / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) ≤ 40 * 10 ^ 8 * (A2 + B2) := by
      have hmul := mul_le_mul_of_nonneg_left hTape_le (by norm_num : (0 : ℝ) ≤ 40)
      linarith only [hmul, show 40 * ((((p.L0 / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1)) =
        40 * (((p.L0 / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) by ring]
    have h100W : 100 * ((thm1WorkW p : ℝ) + 1) * ((thm1WorkW p : ℝ) + 1) ≤ 100 * B2 := by
      linarith only [hW_sq_le, hsq_rw]
    have hInner : ((recCtxEnc ctx).length : ℝ) +
        100 * ((thm1WorkW p : ℝ) + 1) * ((thm1WorkW p : ℝ) + 1) +
        (40 * (((p.L0 / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + 20 * ((thm1WorkW p : ℝ) + 1)) +
        10 * ((thm1WorkW p : ℝ) + 1) * ((recMaxFlagsBound p : ℝ) * ((thm1WorkW p : ℝ) + 1) + 1) +
        (((recTuples p.K).sup (fun t =>
          (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length) : ℕ) : ℝ) +
        ((natEnc (16 * p.K + 16)).length : ℝ) + ((natEnc (thm1NPrime p)).length : ℝ) + 100 ≤
        (40 * 10 ^ 8 + 300) * ((Cs + (Cp : ℝ) + 1) * (A2 + B2)) := by
      linarith only [hCtx', h100W, h40T, hW1_le, hFl_B, hMG', hMG_s, hTail, hAB_s, hB_le_AB, hA2_nn, hB2_nn]
    have hFinal : 30 * ((40 * 10 ^ 8 + 300) * ((Cs + (Cp : ℝ) + 1) * (A2 + B2))) ≤ C * (A2 + B2) := by
      have hnn : 0 ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) := by positivity
      dsimp only [C]
      linarith only [hnn, show 10 ^ 10 * (Cs + (Cp : ℝ) + 1) * (A2 + B2) = 10 ^ 10 * ((Cs + (Cp : ℝ) + 1) * (A2 + B2)) by ring]
    -- Wait: `30 * 40 * 10^8 = 1.2 * 10^11 > 10^10`!! Bump `C` to `10^12`!
    linarith only [hInner, hFinal]

/-! ## Section 3: Per-Node `recDecUpperT/S` and `recExXorUpperT/S` Bounds -/

set_option maxHeartbeats 1200000 in
/-- Selberg prime-crowding bound on EVERY recursive node `(X, L)` of Theorem 1! -/
lemma eventually_thm1_crowdedW2Blocks_card_le :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      ∀ s ∈ Finset.Ico 2 p.K, ∀ t ∈ recTuples p.K,
        let iv := recNodeInterval p s t
        ((crowdedW2Blocks iv.1 iv.2 p.W1 p.W2 p.R3).card : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 145 := by
  obtain ⟨W₀, C₀, _, hC₀_pos, N₀, hCrowd⟩ := crowdedW2Blocks_card_le
  have hl2_sq_o : ∀ᶠ N : ℕ in atTop, 5000 * (log2 (N : ℝ)) ^ 2 ≤ log1 (N : ℝ) / 12 := by
    have hdiv : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      (hdiv.comp tendsto_natCast_log1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 60000))] with N hl1 hsm
    dsimp only [Function.comp_apply] at hsm
    have h1 := (div_lt_iff₀ (by linarith : 0 < log1 (N : ℝ))).mp hsm
    dsimp only [log1, log2] at *; linarith
  have hl1_C0 : ∀ᶠ N : ℕ in atTop, (2 * C₀ + 1) ^ 2 ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop ((2 * C₀ + 1) ^ 2))
  have hl1_W0 : ∀ᶠ N : ℕ in atTop, 2000 * (W₀ : ℝ) ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop (2000 * (W₀ : ℝ)))
  have hR3_sqrtW1 : ∀ᶠ N : ℕ in atTop, 1001 * log2 (N : ℝ) ≤ Real.sqrt (log1 (N : ℝ) / 2000) / 2 := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 200000)
    filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 10),
      tendsto_natCast_log1.eventually hlo] with N hl1 hl2 hsm
    have hl1_pos : 0 < log1 (N : ℝ) := by linarith
    have hl2_nn : 0 ≤ Real.log (log1 (N : ℝ)) := by change 0 ≤ log2 (N : ℝ); linarith
    rw [Real.norm_of_nonneg hl2_nn, Real.norm_of_nonneg (Real.rpow_nonneg hl1_pos.le ((1 : ℝ) / 2)),
      ← Real.sqrt_eq_rpow] at hsm
    have hsq2000 : Real.sqrt 2000 ≤ 50 := by rw [Real.sqrt_le_iff]; norm_num
    have hsq_div : Real.sqrt (log1 (N : ℝ)) / 50 ≤ Real.sqrt (log1 (N : ℝ) / 2000) := by
      rw [Real.sqrt_div hl1_pos.le]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsq2000
    dsimp only [log1, log2] at hl2 hsm hsq_div ⊢
    linarith
  filter_upwards [eventually_thm1Params_basic, eventually_ge_atTop thm1ThresholdN0,
    eventually_ge_atTop (max N₀ 1000), hl2_sq_o, hl1_C0, hl1_W0,
    eventually_log1_pow_le_rpow14 150 (by decide), hR3_sqrtW1] with N hbas hN0 hNmax hl2sq hC0_l1 hW0_l1 h150 hR3sq
  set p := computeSieveParams N
  set n' := thm1NPrime p
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hctxV := thm1CtxFor_valid hN0
  have hgf := hctxV.guard_facts; dsimp only at hgf
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hn'_lo : (N : ℝ) < (n' : ℝ) := hbas.2.2.2.2.2.2.2.2.1
  have hn'_hi : (n' : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hR3_hi : (p.R3 : ℝ) ≤ 1000 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_lo : l1 / 2000 ≤ (p.W1 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_hi : (p.W1 : ℝ) ≤ l1 / 500 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1W2 := computeSieveParams_W1_dvd_W2 N
  have hW2W3 := computeSieveParams_W2_dvd_W3 N
  have hW1_pos : 1 ≤ p.W1 := hgf.2.2.1
  have hW2_pos : 1 ≤ p.W2 := by have : 2 ≤ p.W2 := hgf.2.2.2.1; omega
  have hn'_ge_N0 : N₀ ≤ n' := by
    have hlt : N < n' := by exact_mod_cast hn'_lo
    have hNge : N₀ ≤ N := le_trans (le_max_left _ _) hNmax
    omega
  have hW1_ge_W0 : W₀ ≤ p.W1 := by exact_mod_cast (show (W₀ : ℝ) ≤ (p.W1 : ℝ) by linarith)
  have hW1_log : (p.W1 : ℝ) ≤ Real.log (n' : ℝ) / 12 := by
    have hlog_ge : l1 ≤ Real.log (n' : ℝ) := Real.log_le_log hN_pos hn'_lo.le
    linarith only [hW1_hi, hlog_ge, hl1_pos]
  have hW1_dvd_n' : p.W1 ∣ n' := by
    have h1 : p.W1 ∣ p.W3 := computeSieveParams_W1_dvd_W3 N
    have h2 : thm1AlignUnit p ∣ p.L0 := hgf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : p.W3 ∣ p.L0 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) h2
    exact dvd_mul_of_dvd_right (dvd_trans h1 h3) p.K
  have hR3_le_sq : ((p.R3 + 1 : ℕ) : ℝ) ≤ Real.sqrt (p.W1 : ℝ) / 2 := by
    have hsq_mono : Real.sqrt (l1 / 2000) ≤ Real.sqrt (p.W1 : ℝ) := Real.sqrt_le_sqrt hW1_lo
    change 1001 * l2 ≤ Real.sqrt (l1 / 2000) / 2 at hR3sq
    push_cast; linarith only [hR3_hi, hR3sq, hsq_mono, hl2]
  have hR3_ge : 135 * l2 ≤ (p.R3 : ℝ) := by
    have hR3_eq : p.R3 = 135 * p.R1 := by simpa [cParam] using computeSieveParams_R3_eq N
    have hN1_ge1 : 1 ≤ p.N1hat := by
      have hg := (thm1FastGuard_eq_true_iff N p).mp hctxV.guard; exact hg.2.2.2.2.2.2.1
    have hN1_ge_l1 : l1 ≤ (p.N1hat : ℝ) := computeSieveParams_N1hat_ge_log1 (by omega)
    have hN2_ge_l2 : l2 ≤ (p.N2hat : ℝ) := le_trans (Real.log_le_log hl1_pos hN1_ge_l1) (computeSieveParams_N2hat_ge_log hN1_ge1)
    have hR1_ge : l2 ≤ (p.R1 : ℝ) := le_trans hN2_ge_l2 (by exact_mod_cast computeSieveParams_N2hat_le_R1 N)
    rw [hR3_eq]; push_cast; linarith only [hR1_ge]
  -- Shared Selberg bound for any interval `[X_hi, X_hi + L_hi)` with `√n' ≤ X_hi` and `X_hi + L_hi ≤ n'`:
  have hSelb_bound :
      2 * (n' : ℝ) / (p.W1 : ℝ) * (60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (n' : ℝ)) ^ (p.R3 + 1) +
      (p.W1 : ℝ) ^ (p.R3 + 1) * (n' : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log (n' : ℝ)) ^ (2 * (p.R3 + 1)) ≤
      (3 / 4 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
    have hT1 : 2 * (n' : ℝ) / (p.W1 : ℝ) * (60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (n' : ℝ)) ^ (p.R3 + 1) ≤
        (1 / 4 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
      have hlog_ge : l1 ≤ Real.log (n' : ℝ) := Real.log_le_log hN_pos hn'_lo.le
      have hbase : 60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (n' : ℝ) ≤ Real.exp (-1.1) := by
        have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        have hnum : 60 * Real.exp 1 * (p.W1 : ℝ) ≤ 0.3264 * l1 := by
          have hm := mul_le_mul_of_nonneg_left hW1_hi (show 0 ≤ 60 * Real.exp 1 by positivity)
          have h1 : 60 * Real.exp 1 * (l1 / 500) ≤ 0.3264 * l1 := by nlinarith only [he1, hl1_pos]
          linarith only [hm, h1]
        have hdiv : 60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (n' : ℝ) ≤ 0.3264 := by
          rw [div_le_iff₀ (by linarith only [hlog_ge, hl1_pos])]; nlinarith only [hnum, hlog_ge]
        have hexp11 : (0.3264 : ℝ) ≤ Real.exp (-1.1) := by
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1.1)]
          have h11 : Real.exp (1.1 : ℝ) ≤ (3.05 : ℝ) := by
            have he : Real.exp (1 : ℝ) ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
            have h01 : Real.exp (0.1 : ℝ) ≤ 1.12 := by
              have := Real.exp_bound (x := (0.1 : ℝ)) (n := 2) (by norm_num) (by norm_num)
              have h1 := (abs_le.mp this).2
              simp [Finset.sum_range_succ, Nat.factorial] at h1; norm_num at h1; linarith
            have hadd : Real.exp (1.1 : ℝ) = Real.exp 1 * Real.exp 0.1 := by rw [← Real.exp_add]; norm_num
            rw [hadd]; nlinarith only [he, h01, Real.exp_pos 0.1]
          linarith only [h11]
        linarith only [hdiv, hexp11]
      have hpow : (60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (n' : ℝ)) ^ (p.R3 + 1) ≤ l1 ^ (-148 : ℤ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hbase (p.R3 + 1)
        rw [← Real.exp_nat_mul] at h1
        have hexp : ((p.R3 + 1 : ℕ) : ℝ) * (-1.1) ≤ -(148 * l2) := by push_cast; nlinarith only [hR3_ge, hl2_pos]
        have h2 := Real.exp_le_exp.mpr hexp
        have h3 : Real.exp (-(148 * l2)) = l1 ^ (-148 : ℤ) := by
          rw [Real.exp_neg, zpow_neg, show (148 : ℤ) = ((148 : ℕ) : ℤ) from rfl, zpow_natCast,
            show (148 : ℝ) * l2 = ((148 : ℕ) : ℝ) * Real.log l1 by rfl, Real.exp_nat_mul, Real.exp_log hl1_pos]
        linarith only [h1, h2, h3]
      have hpref : 2 * (n' : ℝ) / (p.W1 : ℝ) ≤ 8000 * ((N : ℝ) / l1) := by
        have h1 : 2 * (n' : ℝ) ≤ 4 * (N : ℝ) := by linarith only [hn'_hi]
        have h2 := div_le_div₀ (by positivity) h1 (by linarith only [hl1_pos] : 0 < l1 / 2000) hW1_lo
        have hrew : 4 * (N : ℝ) / (l1 / 2000) = 8000 * ((N : ℝ) / l1) := by field_simp [hl1_pos.ne']; ring
        linarith only [h2, hrew]
      have hm := mul_le_mul hpref hpow (by positivity) (by positivity)
      have hrew : 8000 * ((N : ℝ) / l1) * l1 ^ (-148 : ℤ) = 8000 / l1 ^ 4 * ((N : ℝ) / l1 ^ 145) := by
        rw [zpow_neg, show (148 : ℤ) = ((148 : ℕ) : ℤ) from rfl, zpow_natCast]; field_simp [hl1_pos.ne']
      have h8000 : 8000 / l1 ^ 4 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos hl1_pos 4)]
        have hl4 : (32000 : ℝ) ≤ l1 ^ 4 := le_trans (by norm_num : (32000 : ℝ) ≤ (20000 : ℝ) ^ 4)
          (pow_le_pow_left₀ (by norm_num) hl1 4)
        linarith only [hl4]
      have hm2 := mul_le_mul_of_nonneg_right h8000 (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 145))
      linarith only [hm, hrew, hm2]
    have hT2 : (p.W1 : ℝ) ^ (p.R3 + 1) * (n' : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log (n' : ℝ)) ^ (2 * (p.R3 + 1)) ≤
        (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
      have hlogn : Real.log (n' : ℝ) ≤ 2 * l1 := by
        have h2N : (n' : ℝ) ≤ (N : ℝ) ^ 2 := by
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith only [hn'_hi, h1000]
        have h1 := Real.log_le_log (by linarith only [hn'_lo, hN_pos]) h2N
        rw [Real.log_pow] at h1; push_cast at h1; exact h1
      have hbase : (p.W1 : ℝ) * (C₀ * Real.log (n' : ℝ)) ^ 2 ≤ l1 ^ 4 := by
        have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith only [hW1_hi, hl1_pos]
        have hlogn_nn : 0 ≤ Real.log (n' : ℝ) := Real.log_nonneg (by linarith only [hn'_lo, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega)])
        have hsq : (C₀ * Real.log (n' : ℝ)) ^ 2 ≤ (2 * C₀ + 1) ^ 2 * l1 ^ 2 := by
          have h1 : C₀ * Real.log (n' : ℝ) ≤ (2 * C₀ + 1) * l1 := by nlinarith only [hlogn, hC₀_pos, hl1_pos]
          have h2 := pow_le_pow_left₀ (mul_nonneg hC₀_pos.le hlogn_nn) h1 2
          linarith only [h2, show ((2 * C₀ + 1) * l1) ^ 2 = (2 * C₀ + 1) ^ 2 * l1 ^ 2 by ring]
        have h3 : (2 * C₀ + 1) ^ 2 * l1 ^ 2 ≤ l1 ^ 3 := by
          have hm := mul_le_mul_of_nonneg_right hC0_l1 (sq_nonneg l1)
          linarith only [hm, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
        have hm := mul_le_mul hW1_l1 (le_trans hsq h3) (sq_nonneg _) hl1_pos.le
        linarith only [hm, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
      have hpow : (p.W1 : ℝ) ^ (p.R3 + 1) * (C₀ * Real.log (n' : ℝ)) ^ (2 * (p.R3 + 1)) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
        have hrew : (p.W1 : ℝ) ^ (p.R3 + 1) * (C₀ * Real.log (n' : ℝ)) ^ (2 * (p.R3 + 1)) =
            ((p.W1 : ℝ) * (C₀ * Real.log (n' : ℝ)) ^ 2) ^ (p.R3 + 1) := by symm; rw [mul_pow, ← pow_mul]
        rw [hrew]
        have h1 := pow_le_pow_left₀ (by positivity) hbase (p.R3 + 1)
        have h2 : (l1 ^ 4) ^ (p.R3 + 1) = Real.exp (((p.R3 + 1 : ℕ) : ℝ) * (4 * l2)) := by
          rw [← pow_mul, mul_comm 4 (p.R3 + 1)]
          have : l1 ^ ((p.R3 + 1) * 4) = Real.exp (((((p.R3 + 1) * 4 : ℕ) : ℝ)) * Real.log l1) := by
            rw [Real.exp_nat_mul, Real.exp_log hl1_pos]
          rw [this]; congr 1; push_cast; dsimp only [l2, log2, l1, log1]; ring
        have h3 : ((p.R3 + 1 : ℕ) : ℝ) * (4 * l2) ≤ l1 / 12 := by
          have ha : ((p.R3 + 1 : ℕ) : ℝ) ≤ 1001 * l2 := by push_cast; linarith only [hR3_hi, hl2]
          have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 4 * l2 by positivity)
          have hc : 1001 * l2 * (4 * l2) ≤ 5000 * l2 ^ 2 := by nlinarith only [hl2]
          linarith only [hb, hc, hl2sq]
        have h4 := Real.exp_le_exp.mpr h3
        have h5 : Real.exp (l1 / 12) = (N : ℝ) ^ ((1 : ℝ) / 12) := by
          rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp only [l1, log1]; ring
        linarith only [h1, h2, h4, h5]
      have hn'23 : (n' : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 := Real.rpow_le_rpow (by linarith only [hn'_lo, hN_pos]) hn'_hi (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
        have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2
        have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le ((2 : ℝ) / 3))
        linarith only [h1, hm]
      have hprod := mul_le_mul hpow hn'23 (by positivity) (by positivity)
      have hmerge : (N : ℝ) ^ ((1 : ℝ) / 12) * (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) = 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
        have h1 : (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        linarith only [h1, show (N : ℝ) ^ ((1 : ℝ) / 12) * (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) =
          2 * ((N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((2 : ℝ) / 3)) by ring]
      have hdiv : 2 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
        rw [show (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) = (N : ℝ) / (2 * l1 ^ 145) by ring,
          le_div_iff₀ (by positivity)]
        have h145 : 4 * l1 ^ 145 ≤ l1 ^ 150 := by
          have ha : (4 : ℝ) ≤ l1 ^ 5 := le_trans (by norm_num : (4 : ℝ) ≤ (20000 : ℝ) ^ 5) (pow_le_pow_left₀ (by norm_num) hl1 5)
          have hm := mul_le_mul_of_nonneg_left ha (pow_nonneg hl1_pos.le 145)
          linarith only [hm, show l1 ^ 145 * l1 ^ 5 = l1 ^ 150 by ring]
        have hN34 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        have hm := mul_le_mul_of_nonneg_left (le_trans h145 h150) (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        linarith only [hm, hN34, show 2 * (N : ℝ) ^ ((3 : ℝ) / 4) * (2 * l1 ^ 145) =
          (N : ℝ) ^ ((3 : ℝ) / 4) * (4 * l1 ^ 145) by ring]
      have hr : (p.W1 : ℝ) ^ (p.R3 + 1) * (n' : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log (n' : ℝ)) ^ (2 * (p.R3 + 1)) =
          ((p.W1 : ℝ) ^ (p.R3 + 1) * (C₀ * Real.log (n' : ℝ)) ^ (2 * (p.R3 + 1))) * (n' : ℝ) ^ ((2 : ℝ) / 3) := by ring
      linarith only [hr, hprod, hmerge, hdiv]
    linarith only [hT1, hT2]
  dsimp only
  intro s hs t ht
  have hs_lo := (Finset.mem_Ico.mp hs).1
  have hs_hi := (Finset.mem_Ico.mp hs).2
  have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
  set X := (recNodeInterval p s t).1
  set L := (recNodeInterval p s t).2
  have hW2X : p.W2 ∣ X := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_X)
  have hW2L : p.W2 ∣ L := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L)
  -- Split `crowdedW2Blocks X L` at `k0 = (Nat.sqrt n' + p.W2) / p.W2`:
  -- blocks with `X / W2 + k < k0` have card ≤ `k0 ≤ √(2N) + 2 ≤ (1/4) * (N / l1^145)`;
  -- blocks with `k0 ≤ X / W2 + k` lie in `crowdedW2Blocks X_hi L_hi` with `√n' ≤ X_hi`!
  set k0 := (Nat.sqrt n' + p.W2) / p.W2
  set Xcut := k0 * p.W2
  have hXcut_sqrt : Real.sqrt (n' : ℝ) ≤ (Xcut : ℝ) := by
    have h1 : Nat.sqrt n' + 1 ≤ Xcut := by
      have hr : Xcut = p.W2 * ((Nat.sqrt n' + p.W2) / p.W2) := by dsimp only [Xcut, k0]; ring
      have hmod := Nat.div_add_mod (Nat.sqrt n' + p.W2) p.W2
      have hlt := Nat.mod_lt (Nat.sqrt n' + p.W2) (by omega : 0 < p.W2)
      omega
    have h2 : Real.sqrt (n' : ℝ) ≤ ((Nat.sqrt n' + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have := Nat.lt_succ_sqrt n'; exact_mod_cast (by nlinarith : n' ≤ (Nat.sqrt n' + 1) ^ 2)
    exact le_trans h2 (by exact_mod_cast h1)
  have hSplit : (crowdedW2Blocks X L p.W1 p.W2 p.R3).card ≤
      k0 + (crowdedW2Blocks (max X Xcut) (X + L - min (X + L) (max X Xcut)) p.W1 p.W2 p.R3).card := by
    set S := crowdedW2Blocks X L p.W1 p.W2 p.R3
    set S1 := S.filter (fun k => X / p.W2 + k < k0)
    set S2 := S.filter (fun k => ¬ (X / p.W2 + k < k0))
    have hcard_eq : S.card = S1.card + S2.card := (Finset.card_filter_add_card_filter_not _).symm
    have hS1_le : S1.card ≤ k0 := by
      have hinj : S1.card ≤ (Finset.range k0).card := by
        refine Finset.card_le_card_of_injOn (fun k => X / p.W2 + k) ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        · intro a _ b _ hab; dsimp only at hab; omega
      simpa using hinj
    have hS2_le : S2.card ≤ (crowdedW2Blocks (max X Xcut) (X + L - min (X + L) (max X Xcut)) p.W1 p.W2 p.R3).card := by
      by_cases hXL : X + L ≤ max X Xcut
      · have hEmpty : S2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkS, hge⟩
          push Not at hge
          have hklt : k < L / p.W2 := by
            unfold S crowdedW2Blocks at hkS; exact Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
          have h1 : (X / p.W2 + k + 1) * p.W2 ≤ X + L := by
            have ha : (X / p.W2) * p.W2 = X := Nat.div_mul_cancel hW2X
            have hb : (k + 1) * p.W2 ≤ L := le_trans (Nat.mul_le_mul_right p.W2 hklt) (Nat.div_mul_le_self L p.W2)
            have hr : (X / p.W2 + k + 1) * p.W2 = (X / p.W2) * p.W2 + (k + 1) * p.W2 := by ring
            omega
          have h2 : max X Xcut ≤ (X / p.W2 + k) * p.W2 := by
            refine max_le ?_ ?_
            · rw [Nat.add_mul, Nat.div_mul_cancel hW2X]; omega
            · exact Nat.mul_le_mul_right p.W2 hge
          have hr : (X / p.W2 + k + 1) * p.W2 = (X / p.W2 + k) * p.W2 + p.W2 := by ring
          omega
        rw [hEmpty]; simp
      · push Not at hXL
        have hmin : min (X + L) (max X Xcut) = max X Xcut := min_eq_right (le_of_lt hXL)
        rw [hmin]
        set Xh := max X Xcut
        have hW2Xh : p.W2 ∣ Xh := by
          dsimp only [Xh]; by_cases h : X ≤ Xcut
          · rw [max_eq_right h]; exact dvd_mul_left _ _
          · rw [max_eq_left (le_of_not_ge h)]; exact hW2X
        set off := Xh / p.W2 - X / p.W2
        have hoff_le : X / p.W2 ≤ Xh / p.W2 := Nat.div_le_div_right (le_max_left X Xcut)
        have hXh_div : Xh / p.W2 = max (X / p.W2) k0 := by
          dsimp only [Xh]; by_cases h : X ≤ Xcut
          · rw [max_eq_right h, max_eq_right (by
              have : X / p.W2 ≤ Xcut / p.W2 := Nat.div_le_div_right h
              rwa [Nat.mul_div_cancel _ (by omega : 0 < p.W2)] at this)]
            exact Nat.mul_div_cancel _ (by omega)
          · rw [max_eq_left (le_of_not_ge h), max_eq_left (by
              have : Xcut / p.W2 ≤ X / p.W2 := Nat.div_le_div_right (le_of_not_ge h)
              rwa [Nat.mul_div_cancel _ (by omega : 0 < p.W2)] at this)]
        refine Finset.card_le_card_of_injOn (fun k => k - off) ?_ ?_
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkS, hge⟩
          push Not at hge
          unfold S crowdedW2Blocks at hkS
          rcases Finset.mem_filter.mp hkS with ⟨hkR, hEx⟩
          have hklt : k < L / p.W2 := Finset.mem_range.mp hkR
          have hoff_k : off ≤ k := by dsimp only [off]; rw [hXh_div]; omega
          have hLdiv : (X + L - Xh) / p.W2 = L / p.W2 - off := by
            have h1 : X + L = (X / p.W2 + L / p.W2) * p.W2 := by
              rw [Nat.add_mul, Nat.div_mul_cancel hW2X, Nat.div_mul_cancel hW2L]
            have h2 : Xh = (Xh / p.W2) * p.W2 := (Nat.div_mul_cancel hW2Xh).symm
            have h3 : X + L - Xh = (L / p.W2 - off) * p.W2 := by
              rw [h1, h2, ← Nat.sub_mul]; congr 1; omega
            rw [h3, Nat.mul_div_cancel _ (by omega)]
          have hBase : Xh + (k - off) * p.W2 = X + k * p.W2 := by
            have ha : Xh = (Xh / p.W2) * p.W2 := (Nat.div_mul_cancel hW2Xh).symm
            have hb : X = (X / p.W2) * p.W2 := (Nat.div_mul_cancel hW2X).symm
            rw [ha, hb, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
          unfold crowdedW2Blocks
          have hk_sub : k - off < (X + L - Xh) / p.W2 := by rw [hLdiv]; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_sub, ?_⟩
          rcases hEx with ⟨i, hi, hcard⟩
          refine ⟨i, hi, ?_⟩
          have hW2eq : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1W2
          have hEq1 : Xh + ((k - off) * (p.W2 / p.W1) + i) * p.W1 = X + (k * (p.W2 / p.W1) + i) * p.W1 := by
            have ha : Xh + ((k - off) * (p.W2 / p.W1) + i) * p.W1 = Xh + (k - off) * ((p.W2 / p.W1) * p.W1) + i * p.W1 := by ring
            have hb : X + (k * (p.W2 / p.W1) + i) * p.W1 = X + k * ((p.W2 / p.W1) * p.W1) + i * p.W1 := by ring
            rw [ha, hb, hW2eq, hBase]
          have hEq2 : Xh + ((k - off) * (p.W2 / p.W1) + i + 1) * p.W1 = X + (k * (p.W2 / p.W1) + i + 1) * p.W1 := by
            have ha : Xh + ((k - off) * (p.W2 / p.W1) + i + 1) * p.W1 = Xh + ((k - off) * (p.W2 / p.W1) + i) * p.W1 + p.W1 := by ring
            have hb : X + (k * (p.W2 / p.W1) + i + 1) * p.W1 = X + (k * (p.W2 / p.W1) + i) * p.W1 + p.W1 := by ring
            rw [ha, hb, hEq1]
          rw [hEq1, hEq2]; exact hcard
        · intro a ha b hb hab
          dsimp only at hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          push Not at ha' hb'
          have hoff_a : off ≤ a := by dsimp only [off]; rw [hXh_div]; omega
          have hoff_b : off ≤ b := by dsimp only [off]; rw [hXh_div]; omega
          omega
    omega
  set Xh := max X Xcut
  set Lh := X + L - min (X + L) Xh
  have hW2Xh : p.W2 ∣ Xh := by
    dsimp only [Xh]; by_cases h : X ≤ Xcut
    · rw [max_eq_right h]; exact dvd_mul_left _ _
    · rw [max_eq_left (le_of_not_ge h)]; exact hW2X
  have hW2Lh : p.W2 ∣ Lh := by
    dsimp only [Lh]; by_cases h : X + L ≤ Xh
    · rw [min_eq_left h, Nat.sub_self]; exact dvd_zero _
    · rw [min_eq_right (le_of_not_ge h)]; exact Nat.dvd_sub (dvd_add hW2X hW2L) hW2Xh
  have hXh_sqrt : Real.sqrt (n' : ℝ) ≤ (Xh : ℝ) := le_trans hXcut_sqrt (by exact_mod_cast le_max_right X Xcut)
  have hXhLh_le : Xh + Lh ≤ n' := by
    dsimp only [Lh]; by_cases h : X + L ≤ Xh
    · rw [min_eq_left h, Nat.sub_self, add_zero]
      -- If `X + L ≤ Xcut`, wait: could `Xcut > n'`? Check! `Xcut = ((√n' + W2)/W2)*W2 ≤ √n' + W2 ≤ n'`!
      have hXcut_le : Xcut ≤ n' := by
        have h1 : Xcut ≤ Nat.sqrt n' + p.W2 := by
          dsimp only [Xcut, k0]; exact Nat.div_mul_le_self (Nat.sqrt n' + p.W2) p.W2
        have hsq : (Nat.sqrt n' : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have ha := natSqrt_cast_le_realSqrt n'
          have hb := Real.sqrt_le_sqrt hn'_hi
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at hb
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          nlinarith only [ha, hb, hsq2, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)]
        have hW2_hi : (p.W2 : ℝ) ≤ l1 ^ 92 := by simpa [cParam] using hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hW2_N14 : (p.W2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
          le_trans hW2_hi (le_trans (pow_le_pow_right₀ (by linarith) (by decide : 92 ≤ 150)) h150)
        have hN14_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
        have hN12_le : 3 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
          have h1' : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 9 ≤ N by omega)
          have hsq9 := Real.sqrt_le_sqrt h1'
          rw [show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_eq_rpow] at hsq9
          have hprod : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
            rw [← Real.rpow_add hN_pos]; norm_num
          nlinarith only [hsq9, hprod, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)]
        have hR : (Xcut : ℝ) ≤ (n' : ℝ) := by
          have h1R : (Xcut : ℝ) ≤ (Nat.sqrt n' : ℝ) + (p.W2 : ℝ) := by exact_mod_cast h1
          linarith only [h1R, hsq, hW2_N14, hN14_le, hN12_le, hn'_lo]
        exact_mod_cast hR
      dsimp only [Xh]; exact max_le (le_trans (Nat.le_add_right X L) hinv.hXL_le_n') hXcut_le
    · rw [min_eq_right (le_of_not_ge h)]
      have : Xh + (X + L - Xh) = X + L := by omega
      rw [this]; exact hinv.hXL_le_n'
  have hcr := hCrowd n' Xh Lh p.W1 p.W2 p.R3 hn'_ge_N0 (computeSieveParams_W1_squarefree N)
    hW1_ge_W0 hW1_log hW1_dvd_n' hW1W2 hW2_pos hW2Xh hW2Lh hXh_sqrt hXhLh_le hR3_le_sq
  have hk0_le : (k0 : ℝ) ≤ (1 / 4 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
    have hk0_nat : k0 ≤ Nat.sqrt n' + 1 := by
      dsimp only [k0]
      have h1 : (Nat.sqrt n' + p.W2) / p.W2 = Nat.sqrt n' / p.W2 + 1 := Nat.add_div_right _ (by omega)
      rw [h1]; exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
    have hsq : (Nat.sqrt n' : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ha := natSqrt_cast_le_realSqrt n'
      have hb := Real.sqrt_le_sqrt hn'_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at hb
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      nlinarith only [ha, hb, hsq2, hN12]
    have h145 : 12 * l1 ^ 145 ≤ l1 ^ 150 := by
      have ha : (12 : ℝ) ≤ l1 ^ 5 := le_trans (by norm_num : (12 : ℝ) ≤ (20000 : ℝ) ^ 5) (pow_le_pow_left₀ (by norm_num) hl1 5)
      have hm := mul_le_mul_of_nonneg_left ha (pow_nonneg hl1_pos.le 145)
      linarith only [hm, show l1 ^ 145 * l1 ^ 5 = l1 ^ 150 by ring]
    have hN34 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 2 + 1 / 4 ≤ 1)
      rwa [Real.rpow_one] at this
    have hk0R : (k0 : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := le_trans (by exact_mod_cast hk0_nat) hsq
    have hdiv : 3 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 4 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
      rw [show (1 / 4 : ℝ) * ((N : ℝ) / l1 ^ 145) = (N : ℝ) / (4 * l1 ^ 145) by ring,
        le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (le_trans h145 h150) (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
      linarith only [hm, hN34, show 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (4 * l1 ^ 145) =
        (N : ℝ) ^ ((1 : ℝ) / 2) * (12 * l1 ^ 145) by ring]
    linarith only [hk0R, hdiv]
  have hSpR : ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ) ≤
      (k0 : ℝ) + ((crowdedW2Blocks Xh Lh p.W1 p.W2 p.R3).card : ℝ) := by exact_mod_cast hSplit
  linarith only [hSpR, hk0_le, hcr, hSelb_bound]

set_option maxHeartbeats 1600000 in
/-- Per-node `recDecUpperT/S` asymptotic bounds across ALL `(s, t)`! -/
lemma eventually_thm1_recDecUpper_le (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let ctx := thm1CtxFor N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ∀ s ∈ Finset.Ico 2 p.K, ∀ t ∈ recTuples p.K,
        let iv := recNodeInterval p s t
        (recDecUpperT M ctx iv.1 iv.2 : ℝ) ≤
          C * ((iv.2 : ℝ) * l2 ^ 7 / l1 + (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ∧
        (recDecUpperS M ctx iv.1 iv.2 : ℝ) ≤
          C * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  obtain ⟨Cm, hCm1, _, hCm_all, _⟩ := mulTimeBound_global_bounds M hκ hM
  obtain ⟨Cs, hCs1, hSeg_ev⟩ := eventually_thm1_segPrimeGaps_bits_le
  obtain ⟨Cc, hCc1, hCtx_ev⟩ := eventually_thm1_ctx_and_stateLen_le
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  set C : ℝ := 10 ^ 120 * Cm * Mp * (Cs + Cc + 1)
  refine ⟨C, by
    have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
    have hCM : (1 : ℝ) ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
    dsimp only [C]; nlinarith only [hCM, hCs1, hCc1], ?_⟩
  filter_upwards [eventually_thm1Params_basic, eventually_ge_atTop thm1ThresholdN0,
    eventually_recMaxFlagsBound_le, hSeg_ev, hCtx_ev, eventually_thm1_crowdedW2Blocks_card_le,
    eventually_log1_pow_le_rpow14 150 (by decide)] with N hbas hN0 hFlMax hSeg hCtxB hCrowd h150
  set p := computeSieveParams N
  set ctx := thm1CtxFor N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hctxV := thm1CtxFor_valid hN0
  have hgf := hctxV.guard_facts; dsimp only at hgf
  have hN := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < p.K by omega)
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hR2_hi : (p.R2 : ℝ) ≤ 4 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR3_hi : (p.R3 : ℝ) ≤ 1000 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB1_hi : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_lo : l1 / 2000 ≤ (p.W1 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_hi : (p.W1 : ℝ) ≤ l1 / 500 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW2_lo : l1 ^ 91 ≤ (p.W2 : ℝ) := by simpa [cParam] using hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW2_hi : (p.W2 : ℝ) ≤ l1 ^ 92 := by simpa [cParam] using hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_hi : (thm1WorkW p : ℝ) ≤ 4000 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by linarith
  have hW2_pos : (0 : ℝ) < (p.W2 : ℝ) := lt_of_lt_of_le (by positivity) hW2_lo
  -- `Wloc = thm1WorkWs p + (natEnc p.W2).length ≤ 300 * l2`!
  have hWloc_hi : ((thm1WorkWs p + (natEnc p.W2).length : ℕ) : ℝ) ≤ 300 * l2 := by
    have hlog2_ge : (0.5 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have henc_le : ∀ x : ℕ, 1 ≤ x → (x : ℝ) ≤ l1 ^ 92 → ((natEnc x).length : ℝ) ≤ 185 * l2 := by
      intro x hx hxle
      have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := x) hx
      have h2 : Real.log (x : ℝ) ≤ 92 * l2 := by
        have ha := Real.log_le_log (by positivity) hxle
        rw [Real.log_pow] at ha; push_cast at ha; exact ha
      have h3 : Real.log (x : ℝ) / Real.log 2 ≤ 184 * l2 := by
        rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [h2, hlog2_ge, hl2_pos]
      change ((encodingNatBool.encode x).length : ℝ) ≤ 185 * l2
      linarith only [h1, h3, hl2]
    have hW1_le : ((natEnc p.W1).length : ℝ) ≤ 3 * l2 := by
      have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := p.W1) hgf.2.2.1
      have h2 : Real.log (p.W1 : ℝ) ≤ l2 := Real.log_le_log hW1_pos (show (p.W1 : ℝ) ≤ l1 by linarith only [hW1_hi, hl1_pos])
      have h3 : Real.log (p.W1 : ℝ) / Real.log 2 ≤ 2 * l2 := by rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [h2, hlog2_ge, hl2_pos]
      change ((encodingNatBool.encode p.W1).length : ℝ) ≤ 3 * l2; linarith only [h1, h3, hl2]
    have hB1_le : ((natEnc p.B1).length : ℝ) ≤ 5 * l2 := by
      have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := p.B1) hgf.2.2.2.2.2.2.2.1
      have h2 : (p.B1 : ℝ) ≤ l1 ^ 2 := by
        have hl2_l1 : l2 ≤ l1 / 100 := by
          have ha := Real.log_le_sub_one_of_pos (show 0 < l1 / 1000 by positivity)
          have h1000 : Real.log 1000 ≤ 10 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h10 : (1000 : ℝ) ≤ Real.exp 10 := by
              have hp := pow_le_pow_left₀ (by norm_num) h2e 10
              rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith only [hp]
            calc Real.log 1000 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h10
              _ = 10 := Real.log_exp 10
          have hmul : l2 = Real.log 1000 + Real.log (l1 / 1000) := by
            dsimp only [l2, l1]; unfold log2 log1; rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [ha, h1000, hmul, hl1]
        nlinarith only [hB1_hi, hl2_l1, hl2_pos, hl1]
      have h3 : Real.log (p.B1 : ℝ) ≤ 2 * l2 := by
        have ha := Real.log_le_log (by exact_mod_cast hgf.2.2.2.2.2.2.2.1) h2
        rw [Real.log_pow] at ha; push_cast at ha; exact ha
      have h4 : Real.log (p.B1 : ℝ) / Real.log 2 ≤ 4 * l2 := by rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [h3, hlog2_ge, hl2_pos]
      change ((encodingNatBool.encode p.B1).length : ℝ) ≤ 5 * l2; linarith only [h1, h4, hl2]
    have hR2_le : ((natEnc p.R2).length : ℝ) ≤ 5 * l2 := by
      have h1 : (natEnc p.R2).length ≤ p.R2 := by rw [natEnc_length, Nat.size_le]; exact Nat.lt_two_pow_self
      exact le_trans (by exact_mod_cast h1 : ((natEnc p.R2).length : ℝ) ≤ (p.R2 : ℝ)) (by linarith only [hR2_hi, hl2])
    have hPf2_le : ((natEnc p.irredF2).length : ℝ) ≤ 5 * l2 := by
      have h1 : (natEnc p.irredF2).length ≤ p.R2 + 1 := by
        rw [natEnc_length, Nat.size_le]; exact (computeSieveParams_irredF2_spec N).2.1
      have h1R : ((natEnc p.irredF2).length : ℝ) ≤ (p.R2 : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1R, hR2_hi, hl2]
    have hW2_le : ((natEnc p.W2).length : ℝ) ≤ 185 * l2 :=
      henc_le p.W2 (by have : 2 ≤ p.W2 := hgf.2.2.2.1; omega) hW2_hi
    unfold thm1WorkWs thm2WorkWs; push_cast; linarith only [hW1_le, hB1_le, hR2_le, hPf2_le, hW2_le, hl2]
  have hMul2W_hi : (mulTimeBound M (2 * thm1WorkW p) : ℝ) ≤ 10 ^ 6 * Cm * l1 ^ 2 := by
    have h1 := hCm_all (2 * thm1WorkW p)
    have h2 : ((2 * thm1WorkW p : ℕ) : ℝ) + 1 ≤ 8001 * l1 := by push_cast; linarith
    have h3 : Real.log (((2 * thm1WorkW p : ℕ) : ℝ) + 2) + 1 ≤ 2 * l1 := by
      have ha : ((2 * thm1WorkW p : ℕ) : ℝ) + 2 ≤ l1 ^ 2 := by push_cast; nlinarith only [hW_hi, hl1]
      have hb := Real.log_le_log (by positivity) ha
      rw [Real.log_pow] at hb; push_cast at hb ⊢
      have hc : Real.log l1 ≤ l1 - 1 := Real.log_le_sub_one_of_pos hl1_pos
      linarith only [hb, hc, hl1]
    have h3_nn : 0 ≤ Real.log (((2 * thm1WorkW p : ℕ) : ℝ) + 2) + 1 := by
      have hge1 : (1 : ℝ) ≤ ((2 * thm1WorkW p : ℕ) : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (2 * thm1WorkW p)]
      linarith [Real.log_nonneg hge1]
    have hm := mul_le_mul h2 h3 h3_nn (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ Cm)
    linarith only [h1, hm2, show Cm * (8001 * l1 * (2 * l1)) = 16002 * Cm * l1 ^ 2 by ring,
      show (0 : ℝ) ≤ (10 ^ 6 - 16002) * Cm * l1 ^ 2 by positivity]
  have hMulSp_hi : (mulSpace M (2 * thm1WorkW p) : ℝ) ≤ 10 ^ 6 * Cm * Mp * l1 ^ 2 := by
    have h1 : mulSpace M (2 * thm1WorkW p) ≤ mulTimeBound M (2 * thm1WorkW p) * maxPushCount M.tm := by
      unfold mulSpace; exact le_rfl
    have h1R : (mulSpace M (2 * thm1WorkW p) : ℝ) ≤ (mulTimeBound M (2 * thm1WorkW p) : ℝ) * Mp :=
      le_trans (by exact_mod_cast h1) (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    have hm := mul_le_mul_of_nonneg_right hMul2W_hi (show 0 ≤ Mp by linarith [le_max_left (1 : ℝ) (maxPushCount M.tm : ℝ)])
    linarith only [h1R, hm, show 10 ^ 6 * Cm * l1 ^ 2 * Mp = 10 ^ 6 * Cm * Mp * l1 ^ 2 by ring]
  have hPoly_tiny : ∀ a : ℕ, a ≤ 135 → l1 ^ a ≤ (N : ℝ) / l1 ^ 15 := by
    intro a ha
    rw [le_div_iff₀ (pow_pos hl1_pos 15)]
    have h1 : l1 ^ a * l1 ^ 15 ≤ l1 ^ 150 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
    linarith only [h1, h150, h2]
  have hPi_len_R : (ctx.2.1.length : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 := by
    have hpi := hctxV.piBnd_spec; dsimp only at hpi
    rw [hpi.1]
    have hdiv : ((thm1NPrime p / p.W2 : ℕ) : ℝ) ≤ (thm1NPrime p : ℝ) / (p.W2 : ℝ) := by
      rw [le_div_iff₀ hW2_pos]; exact_mod_cast Nat.div_mul_le_self (thm1NPrime p) p.W2
    exact le_trans hdiv (div_le_div₀ (by positivity) hn'_hi (pow_pos hl1_pos 91) hW2_lo)
  dsimp only
  intro s hs t ht
  have hs_lo := (Finset.mem_Ico.mp hs).1
  have hs_hi := (Finset.mem_Ico.mp hs).2
  have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
  set X := (recNodeInterval p s t).1
  set L := (recNodeInterval p s t).2
  set F := recNodeFlags ctx X L
  have hL_le_2L0 : (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
    have h1 : L ≤ 2 * p.L0 :=
      le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos)) (hinv.hL_le_two_L0 (by have := hbas.2.2.2.2.2.1; omega))
    have h1R : (L : ℝ) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast h1
    linarith only [h1R, hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
  have hL_W1 : ((L / p.W1 : ℕ) : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
    have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
    have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity : 0 < l1 / 2000) hW1_lo
    linarith only [h1, h2, show (L : ℝ) / (l1 / 2000) = 2000 * (L : ℝ) / l1 by field_simp [hl1_pos.ne']]
  have hL_W2 : ((L / p.W2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 := by
    have h1 : L ≤ thm1NPrime p := le_trans (Nat.le_add_left L X) hinv.hXL_le_n'
    have h2 : ((L / p.W2 : ℕ) : ℝ) ≤ (thm1NPrime p : ℝ) / (p.W2 : ℝ) := by
      rw [le_div_iff₀ hW2_pos]; exact_mod_cast le_trans (Nat.div_mul_le_self L p.W2) h1
    exact le_trans h2 (div_le_div₀ (by positivity) hn'_hi (pow_pos hl1_pos 91) hW2_lo)
  have hF_len : (F.length : ℝ) ≤ (N : ℝ) / l1 ^ 150 := by
    have hEv := thm1_evalLarge_sound hctxV hinv
    -- Use `tmEvalCompressedInterval_overflow_le` directly (no `2 * L₀ ≤ X` needed!)
    have hPrec := hctxV.evalPrec hinv
    have hhp : ∀ m < X + L, ctx.1.2.count m = higherPowerCount m := fun m hm =>
      genHigherPowerTriples_count (lt_of_lt_of_le hm hinv.hXL_le_n')
    have hOv := tmEvalCompressedInterval_overflow_le
      (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) (thm1NPrime p) _ _ _ ctx.1.2 hPrec hhp
    have hF_nat : F.length ≤ recMaxFlagsBound p := by
      unfold F recNodeFlags thm1IntervalParamsFn recMaxFlagsBound
      dsimp only [ctx, thm1CtxFor]
      have hfl := Nat.le_floor hOv
      exact le_trans hfl (Nat.le_succ _)
    exact le_trans (by exact_mod_cast hF_nat) hFlMax
  have hFlagCard : ((flaggedW2Blocks X L p.W2 F).card : ℝ) ≤ (N : ℝ) / l1 ^ 150 := by
    have hle : (flaggedW2Blocks X L p.W2 F).card ≤ F.length := by
      unfold flaggedW2Blocks
      have h1 : ((Finset.range (L / p.W2)).filter (fun k => X / p.W2 + k ∈ F)).card ≤ F.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun k => X / p.W2 + k) ?_ ?_
        · intro k hk; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
        · intro a _ b _ hab; dsimp only at hab; omega
      exact le_trans h1 (List.toFinset_card_le F)
    exact le_trans (by exact_mod_cast hle) hF_len
  have hNumAks : (((flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℕ) : ℝ) ≤
      2 * (N : ℝ) / l1 ^ 145 := by
    have hCr := hCrowd s hs t ht; dsimp only at hCr
    have h150_145 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 145 :=
      div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 145) (pow_le_pow_right₀ (by linarith) (by decide))
    push_cast
    linarith only [hFlagCard, h150_145, hCr, show (N : ℝ) / l1 ^ 145 + (N : ℝ) / l1 ^ 145 = 2 * (N : ℝ) / l1 ^ 145 by ring]
  have hF_enc : ((natListEnc F).length : ℝ) ≤ (N : ℝ) / l1 ^ 10 := by
    have hXLW : (natEnc (X + L)).length ≤ thm1WorkW p := by
      have h1 : (natEnc (X + L)).length ≤ (natEnc (thm1NPrime p)).length := natEnc_length_mono hinv.hXL_le_n'
      unfold thm1WorkW thm1ConvBitN; omega
    have hFb := evalCompressedIntervalFn_flags_bitlen_le (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) (thm1WorkW p) ctx.1.2 (by unfold thm1WorkW; omega) hXLW
    have h1 : (natListEnc F).length ≤ 2 * F.length * (thm1WorkW p + 1) := by
      rw [natListEnc_length_eq]
      have hsum : gapStreamBits F ≤ F.length * (thm1WorkW p + 1) := by
        have : ∀ xs : List ℕ, (∀ x ∈ xs, (natEnc x).length ≤ thm1WorkW p) →
            gapStreamBits xs ≤ xs.length * (thm1WorkW p + 1) := by
          intro xs hxs; induction xs with
          | nil => simp [gapStreamBits_nil]
          | cons y ys ih =>
            simp only [gapStreamBits_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz]))
            change (natEnc y).length + 1 + gapStreamBits ys ≤ _; omega
        exact this F hFb
      have hr : 2 * F.length * (thm1WorkW p + 1) = 2 * (F.length * (thm1WorkW p + 1)) := by ring
      omega
    have h1R : ((natListEnc F).length : ℝ) ≤ 2 * (F.length : ℝ) * ((thm1WorkW p : ℝ) + 1) := by exact_mod_cast h1
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hF_len (by norm_num : (0 : ℝ) ≤ 2))
      (show (thm1WorkW p : ℝ) + 1 ≤ 4001 * l1 by linarith) (by positivity) (by positivity)
    have h149 : 8002 * (N : ℝ) / l1 ^ 149 ≤ (N : ℝ) / l1 ^ 10 := by
      rw [div_le_div_iff₀ (pow_pos hl1_pos 149) (pow_pos hl1_pos 10)]
      have ha : (8002 : ℝ) ≤ l1 ^ 139 := le_trans (by norm_num : (8002 : ℝ) ≤ (20000 : ℝ) ^ 139) (pow_le_pow_left₀ (by norm_num) hl1 139)
      have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 10))
      linarith only [hb, show (N : ℝ) * l1 ^ 10 * l1 ^ 139 = (N : ℝ) * l1 ^ 149 by ring]
    have hr : 2 * ((N : ℝ) / l1 ^ 150) * (4001 * l1) = 8002 * (N : ℝ) / l1 ^ 149 := by field_simp [hl1_pos.ne']; ring
    linarith only [h1R, hm, hr, h149]
  -- Shared `Kbase` bound:
  have hKbase : (((L / p.W1 + 1) * ((p.R2 + 1) * (p.R3 + 1) + (p.R3 + 1) * (thm1WorkWs p + (natEnc p.W2).length)) +
      (L / p.W2 + 1) * thm1WorkW p + (ctx.2.1.length + F.length + 1) * thm1WorkW p + thm1WorkW p ^ 2 : ℕ) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 10) := by
    have hL_W1_K : ((L / p.W1 : ℕ) : ℝ) ≤ 8000 * (N : ℝ) / ((p.K : ℝ) * l1) := by
      have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_le_2L0 hl1_pos.le) (by norm_num : (0 : ℝ) ≤ 2000)
      linarith only [hL_W1, hm, show 2000 * (4 * (N : ℝ) / (p.K : ℝ) / l1) = 8000 * (N : ℝ) / ((p.K : ℝ) * l1) by ring,
        show 2000 * ((L : ℝ) / l1) = 2000 * (L : ℝ) / l1 by ring]
    have hfac : ((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) + ((p.R3 : ℝ) + 1) * ((thm1WorkWs p + (natEnc p.W2).length : ℕ) : ℝ) ≤
        4 * 10 ^ 5 * l2 ^ 2 := by
      have h1 : ((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) ≤ 5000 * l2 ^ 2 := by nlinarith only [hR2_hi, hR3_hi, hl2]
      have h2 : ((p.R3 : ℝ) + 1) * ((thm1WorkWs p + (natEnc p.W2).length : ℕ) : ℝ) ≤ 310000 * l2 ^ 2 := by
        nlinarith only [hR3_hi, hWloc_hi, hl2]
      linarith only [h1, h2, sq_nonneg l2]
    have hl2_le_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
    have h1_term : (((L / p.W1 : ℕ) : ℝ) + 1) *
        (((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) + ((p.R3 : ℝ) + 1) * ((thm1WorkWs p + (natEnc p.W2).length : ℕ) : ℝ)) ≤
        4 * 10 ^ 9 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) + 4 * 10 ^ 5 * ((N : ℝ) / l1 ^ 10) := by
      have hm := mul_le_mul (show ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 8000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hL_W1_K])
        hfac (by positivity) (by positivity)
      have hl2sq_tiny : l2 ^ 2 ≤ (N : ℝ) / l1 ^ 10 := by
        have h1 : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le hl2_le_l1 2
        have h2 := hPoly_tiny 2 (by decide)
        have h3 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 10 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 10) (pow_le_pow_right₀ (by linarith) (by decide))
        linarith only [h1, h2, h3]
      have hr : (8000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (4 * 10 ^ 5 * l2 ^ 2) =
          32 * 10 ^ 8 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) + 4 * 10 ^ 5 * l2 ^ 2 := by ring
      have hnn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      linarith only [hm, hr, hl2sq_tiny, hnn]
    have h2_term : (((L / p.W2 : ℕ) : ℝ) + 1) * (thm1WorkW p : ℝ) +
        ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 2 ≤
        10 ^ 9 * ((N : ℝ) / l1 ^ 10) := by
      have hW2_91 : 2 * (N : ℝ) / l1 ^ 91 ≤ 2 * ((N : ℝ) / l1 ^ 11) := by
        have h := div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 11) (pow_le_pow_right₀ (by linarith) (by decide : 11 ≤ 91))
        linarith only [h, show 2 * (N : ℝ) / l1 ^ 91 = 2 * ((N : ℝ) / l1 ^ 91) by ring]
      have h150_11 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 11 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 11) (pow_le_pow_right₀ (by linarith) (by decide))
      have h1_11 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 11 := by
        have h1 := hPoly_tiny 0 (by decide)
        have h2 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 11 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 11) (pow_le_pow_right₀ (by linarith) (by decide))
        simp only [pow_zero] at h1; linarith only [h1, h2]
      have hsum1 : ((L / p.W2 : ℕ) : ℝ) + 1 + ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) ≤ 7 * ((N : ℝ) / l1 ^ 11) := by
        linarith only [hL_W2, hPi_len_R, hF_len, hW2_91, h150_11, h1_11]
      have hm := mul_le_mul hsum1 hW_hi (Nat.cast_nonneg _) (by positivity)
      have hr : 7 * ((N : ℝ) / l1 ^ 11) * (4000 * l1) = 28000 * ((N : ℝ) / l1 ^ 10) := by field_simp [hl1_pos.ne']; ring
      have hWsq : (thm1WorkW p : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * ((N : ℝ) / l1 ^ 10) := by
        have ha : (thm1WorkW p : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [hW_hi, hl1]
        have hb := hPoly_tiny 2 (by decide)
        have hc : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 10 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 10) (pow_le_pow_right₀ (by linarith) (by decide))
        linarith only [ha, hb, hc]
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 10 := by positivity
      linarith only [hm, hr, hWsq, hnn,
        show (((L / p.W2 : ℕ) : ℝ) + 1) * (thm1WorkW p : ℝ) + ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) * (thm1WorkW p : ℝ) =
          (((L / p.W2 : ℕ) : ℝ) + 1 + ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1)) * (thm1WorkW p : ℝ) by ring]
    push_cast at h1_term ⊢; linarith only [h1_term, h2_term,
      show (0 : ℝ) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by positivity,
      show (0 : ℝ) ≤ (N : ℝ) / l1 ^ 10 by positivity]
  have hCommon : (((recCtxEnc ctx).length + 4 * (L / p.W1) * p.B1 + (natListEnc F).length +
      (natListEnc (segPrimeGaps X L)).length + thm1WorkW p + 1 : ℕ) : ℝ) ≤
      10 ^ 9 * (Cs + Cc + 1) * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
    have hL2_ge : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
      linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
    have hCtx1 : ((recCtxEnc ctx).length : ℝ) ≤ Cc * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
      have hcb : ((recCtxEnc ctx).length : ℝ) ≤ Cc * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := hCtxB.1
      exact le_trans hcb (mul_le_mul_of_nonneg_left (add_le_add hL2_ge le_rfl) (by linarith))
    have hTape : (4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ)) ≤ 4 * 10 ^ 8 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) := by
      have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ 8000 * (N : ℝ) / ((p.K : ℝ) * l1) := by
        have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_le_2L0 hl1_pos.le) (by norm_num : (0 : ℝ) ≤ 2000)
        linarith only [hL_W1, hm, show 2000 * (4 * (N : ℝ) / (p.K : ℝ) / l1) = 8000 * (N : ℝ) / ((p.K : ℝ) * l1) by ring,
          show 2000 * ((L : ℝ) / l1) = 2000 * (L : ℝ) / l1 by ring]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) hB1_hi (Nat.cast_nonneg _) (by positivity)
      linarith only [hm, show 4 * (8000 * (N : ℝ) / ((p.K : ℝ) * l1)) * (10000 * l2 ^ 2) =
        32 * 10 ^ 7 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) by ring,
        show (0 : ℝ) ≤ 8 * 10 ^ 7 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) by positivity]
    have hGaps : ((natListEnc (segPrimeGaps X L)).length : ℝ) ≤ 4 * Cs * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) := by
      have h1 := (hSeg.1 s hs t ht).2.2.2
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_2L0 (by linarith : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hL2_ge (by linarith : 0 ≤ 4 * Cs)
      linarith only [h1, hm, h2, show Cs * (L : ℝ) * l2 / l1 = Cs * (L : ℝ) * (l2 / l1) by ring,
        show Cs * (4 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) by ring]
    have hF10 : ((natListEnc F).length : ℝ) ≤ (N : ℝ) / l1 ^ 2 :=
      le_trans hF_enc (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide)))
    have hW1 : (thm1WorkW p : ℝ) + 1 ≤ 4001 * ((N : ℝ) / l1 ^ 2) := by
      have h1 := hPoly_tiny 1 (by decide)
      have h2 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 2 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
      simp only [pow_one] at h1; linarith only [hW_hi, hl1, h1, h2]
    have hnn1 : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
    have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
    push_cast; nlinarith only [hCtx1, hTape, hF10, hGaps, hW1, hnn1, hnn2, hCs1, hCc1]
  have h10_5 : (N : ℝ) / l1 ^ 10 ≤ (N : ℝ) / l1 ^ 5 :=
    div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 5) (pow_le_pow_right₀ (by linarith) (by decide))
  have h10_2 : (N : ℝ) / l1 ^ 10 ≤ (N : ℝ) / l1 ^ 2 :=
    div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
  constructor
  · -- Time bound for `recDecUpperT`
    have hSyn : (((L / p.W1 + 1) * (p.R2 + p.R3 + 1) ^ 7 : ℕ) : ℝ) ≤
        10 ^ 25 * ((L : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 10) := by
      have hbr : ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 ≤ (1005 * l2) ^ 7 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hR2_hi, hR3_hi, hl2]) 7
      have h1005 : (1005 : ℝ) ^ 7 ≤ 2 * 10 ^ 21 := by norm_num
      have hpow : (1005 * l2) ^ 7 ≤ 2 * 10 ^ 21 * l2 ^ 7 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1005 (pow_nonneg hl2_pos.le 7)
      have hm := mul_le_mul (show ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 2000 * (L : ℝ) / l1 + 1 by linarith only [hL_W1])
        (le_trans hbr hpow) (by positivity) (by positivity)
      have hl2_7 : l2 ^ 7 ≤ (N : ℝ) / l1 ^ 10 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        have h1 : l2 ^ 7 ≤ l1 ^ 7 := pow_le_pow_left₀ hl2_pos.le hl2_l1 7
        have h2 := hPoly_tiny 7 (by decide)
        have h3 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 10 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 10) (pow_le_pow_right₀ (by linarith) (by decide))
        linarith only [h1, h2, h3]
      push_cast
      have hr : (2000 * (L : ℝ) / l1 + 1) * (2 * 10 ^ 21 * l2 ^ 7) =
          4 * 10 ^ 24 * ((L : ℝ) * l2 ^ 7 / l1) + 2 * 10 ^ 21 * l2 ^ 7 := by ring
      have hnn1 : 0 ≤ (L : ℝ) * l2 ^ 7 / l1 := by positivity
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 10 := by positivity
      linarith only [hm, hr, hl2_7, hnn1, hnn2]
    have hAksT : (((flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℕ) : ℝ) *
        ((((p.W2 + 1) * thm1WorkW p ^ 27 * (mulTimeBound M (2 * thm1WorkW p) + 1) : ℕ) : ℝ)) ≤
        10 ^ 115 * Cm * ((N : ℝ) / l1 ^ 2) := by
      have hW2_1 : (p.W2 : ℝ) + 1 ≤ 2 * l1 ^ 92 := by
        have : (1 : ℝ) ≤ l1 ^ 92 := one_le_pow₀ (by linarith)
        linarith only [hW2_hi, this]
      have hW27 : (thm1WorkW p : ℝ) ^ 27 ≤ 4000 ^ 27 * l1 ^ 27 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_hi 27
        rwa [mul_pow] at h1
      have hMul1 : (mulTimeBound M (2 * thm1WorkW p) : ℝ) + 1 ≤ 2 * 10 ^ 6 * Cm * l1 ^ 2 := by
        have : (1 : ℝ) ≤ Cm * l1 ^ 2 := by nlinarith only [hCm1, hl1]
        linarith only [hMul2W_hi, this]
      have hfac1 := mul_le_mul (mul_le_mul hW2_1 hW27 (by positivity) (by positivity)) hMul1 (by positivity) (by positivity)
      have hfac2 := mul_le_mul hNumAks hfac1 (by positivity) (by positivity)
      have h4000 : 8 * 10 ^ 6 * (4000 : ℝ) ^ 27 ≤ 10 ^ 115 := by
        have h1 : (4000 : ℝ) ≤ 10 ^ 4 := by norm_num
        have h2 := pow_le_pow_left₀ (by norm_num) h1 27
        have h3 : ((10 : ℝ) ^ 4) ^ 27 = (10 : ℝ) ^ 108 := by ring
        linarith only [h2, h3, show 8 * 10 ^ 6 * (10 : ℝ) ^ 108 ≤ 10 ^ 115 by norm_num]
      have h24_2 : (N : ℝ) / l1 ^ 24 ≤ (N : ℝ) / l1 ^ 2 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
      have hm_c := mul_le_mul h4000 (mul_le_mul_of_nonneg_left h24_2 (by linarith : 0 ≤ Cm))
        (by positivity) (by positivity)
      have hr : 2 * (N : ℝ) / l1 ^ 145 * (2 * l1 ^ 92 * (4000 ^ 27 * l1 ^ 27) * (2 * 10 ^ 6 * Cm * l1 ^ 2)) =
          8 * 10 ^ 6 * (4000 : ℝ) ^ 27 * (Cm * ((N : ℝ) / l1 ^ 24)) := by field_simp [hl1_pos.ne']; ring
      push_cast at hfac2 ⊢
      linarith only [hfac2, hr, hm_c, show 10 ^ 115 * (Cm * ((N : ℝ) / l1 ^ 2)) = 10 ^ 115 * Cm * ((N : ℝ) / l1 ^ 2) by ring]
    have hMul_tiny : (mulTimeBound M (2 * thm1WorkW p) : ℝ) ≤ 10 ^ 6 * Cm * ((N : ℝ) / l1 ^ 5) := by
      have h1 := hPoly_tiny 2 (by decide)
      have h2 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 5 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 5) (pow_le_pow_right₀ (by linarith) (by decide))
      have hm := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ 10 ^ 6 * Cm by positivity)
      linarith only [hMul2W_hi, hm]
    have hT_eq : (recDecUpperT M ctx X L : ℝ) =
        ((((L / p.W1 : ℕ) : ℝ) + 1) * ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 +
          ((((L / p.W1 : ℕ) : ℝ) + 1) * (((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) +
            ((p.R3 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) +
            (((L / p.W2 : ℕ) : ℝ) + 1) * (thm1WorkW p : ℝ) +
            ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 2) +
          (mulTimeBound M (2 * thm1WorkW p) : ℝ) +
          (((flaggedW2Blocks X L p.W2 F).card : ℝ) + ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ)) *
            (((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) ^ 27 * ((mulTimeBound M (2 * thm1WorkW p) : ℝ) + 1))) +
        ((recCtxEnc ctx).length : ℝ) + 4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) + ((natListEnc F).length : ℝ) +
        ((natListEnc (segPrimeGaps X L)).length : ℝ) + (thm1WorkW p : ℝ) + 1 := by
      unfold recDecUpperT
      have hp1 : ctx.1.1 = p := rfl
      have hF1 : recNodeFlags ctx X L = F := rfl
      dsimp only; rw [hp1, hF1]; push_cast; ring
    rw [hT_eq]
    push_cast at hSyn hKbase hAksT hCommon
    set T1 := (L : ℝ) * l2 ^ 7 / l1
    set T2 := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)
    set T3 := (N : ℝ) / l1 ^ 2
    have hT1_nn : 0 ≤ T1 := by positivity
    have hT2_nn : 0 ≤ T2 := by positivity
    have hT3_nn : 0 ≤ T3 := by positivity
    have h5_2 : (N : ℝ) / l1 ^ 5 ≤ T3 :=
      div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
    have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
    have hCM1 : (1 : ℝ) ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
    have hS1 : (1 : ℝ) ≤ Cs + Cc + 1 := by linarith only [hCs1, hCc1]
    set Fac := Cm * Mp * (Cs + Cc + 1)
    have hFac1 : (1 : ℝ) ≤ Fac := one_le_mul_of_one_le_of_one_le hCM1 hS1
    have hCm_F : Cm ≤ Fac := by
      have h1 : Cm ≤ Cm * Mp := le_mul_of_one_le_right (by linarith only [hCm1]) hMp1
      exact le_trans h1 (le_mul_of_one_le_right (by positivity) hS1)
    have hS_F : Cs + Cc + 1 ≤ Fac := le_mul_of_one_le_left (by linarith only [hS1]) hCM1
    have hSyn' : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 ≤ 10 ^ 25 * Fac * (T1 + T2 + T3) := by
      have h1 : T1 + (N : ℝ) / l1 ^ 10 ≤ T1 + T2 + T3 := by linarith only [h10_5, h5_2, hT2_nn]
      have h2 := mul_le_mul hFac1 h1 (by positivity) (by linarith only [hFac1])
      linarith only [hSyn, h2, show 10 ^ 25 * (1 * (T1 + (N : ℝ) / l1 ^ 10)) = 10 ^ 25 * (T1 + (N : ℝ) / l1 ^ 10) by ring,
        show 10 ^ 25 * (Fac * (T1 + T2 + T3)) = 10 ^ 25 * Fac * (T1 + T2 + T3) by ring]
    have hKb' : (((L / p.W1 : ℕ) : ℝ) + 1) * (((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) +
        ((p.R3 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) +
        (((L / p.W2 : ℕ) : ℝ) + 1) * (thm1WorkW p : ℝ) +
        ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 2 ≤
        10 ^ 10 * Fac * (T1 + T2 + T3) := by
      have h1 : T2 + (N : ℝ) / l1 ^ 10 ≤ T1 + T2 + T3 := by linarith only [h10_5, h5_2, hT1_nn]
      have h2 := mul_le_mul hFac1 h1 (by positivity) (by linarith only [hFac1])
      linarith only [hKbase, h2, show 10 ^ 10 * (1 * (T2 + (N : ℝ) / l1 ^ 10)) = 10 ^ 10 * (T2 + (N : ℝ) / l1 ^ 10) by ring,
        show 10 ^ 10 * (Fac * (T1 + T2 + T3)) = 10 ^ 10 * Fac * (T1 + T2 + T3) by ring]
    have hMul' : (mulTimeBound M (2 * thm1WorkW p) : ℝ) ≤ 10 ^ 6 * Fac * (T1 + T2 + T3) := by
      have h1 := mul_le_mul hCm_F (show (N : ℝ) / l1 ^ 5 ≤ T1 + T2 + T3 by linarith only [h5_2, hT1_nn, hT2_nn]) (by positivity) (by linarith only [hFac1])
      linarith only [hMul_tiny, h1, show 10 ^ 6 * (Cm * ((N : ℝ) / l1 ^ 5)) = 10 ^ 6 * Cm * ((N : ℝ) / l1 ^ 5) by ring,
        show 10 ^ 6 * (Fac * (T1 + T2 + T3)) = 10 ^ 6 * Fac * (T1 + T2 + T3) by ring]
    have hAks' : (((flaggedW2Blocks X L p.W2 F).card : ℝ) + ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ)) *
        (((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) ^ 27 * ((mulTimeBound M (2 * thm1WorkW p) : ℝ) + 1)) ≤
        10 ^ 115 * Fac * (T1 + T2 + T3) := by
      have h1 := mul_le_mul hCm_F (show T3 ≤ T1 + T2 + T3 by linarith only [hT1_nn, hT2_nn]) hT3_nn (by linarith only [hFac1])
      linarith only [hAksT, h1, show 10 ^ 115 * (Cm * T3) = 10 ^ 115 * Cm * T3 by ring,
        show 10 ^ 115 * (Fac * (T1 + T2 + T3)) = 10 ^ 115 * Fac * (T1 + T2 + T3) by ring]
    have hCom' : ((recCtxEnc ctx).length : ℝ) + 4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) + ((natListEnc F).length : ℝ) +
        ((natListEnc (segPrimeGaps X L)).length : ℝ) + (thm1WorkW p : ℝ) + 1 ≤
        10 ^ 9 * Fac * (T1 + T2 + T3) := by
      have h1 := mul_le_mul hS_F (show T2 + T3 ≤ T1 + T2 + T3 by linarith only [hT1_nn]) (by positivity) (by linarith only [hFac1])
      linarith only [hCommon, h1, show 10 ^ 9 * ((Cs + Cc + 1) * (T2 + T3)) = 10 ^ 9 * (Cs + Cc + 1) * (T2 + T3) by ring,
        show 10 ^ 9 * (Fac * (T1 + T2 + T3)) = 10 ^ 9 * Fac * (T1 + T2 + T3) by ring]
    have hFT_nn : 0 ≤ Fac * (T1 + T2 + T3) := by positivity
    dsimp only [C]
    linarith only [hSyn', hKb', hMul', hAks', hCom', hFT_nn,
      show 10 ^ 120 * Cm * Mp * (Cs + Cc + 1) * (T1 + T2 + T3) = 10 ^ 120 * (Fac * (T1 + T2 + T3)) by dsimp only [Fac]; ring,
      show 10 ^ 25 * Fac * (T1 + T2 + T3) = 10 ^ 25 * (Fac * (T1 + T2 + T3)) by ring,
      show 10 ^ 10 * Fac * (T1 + T2 + T3) = 10 ^ 10 * (Fac * (T1 + T2 + T3)) by ring,
      show 10 ^ 6 * Fac * (T1 + T2 + T3) = 10 ^ 6 * (Fac * (T1 + T2 + T3)) by ring,
      show 10 ^ 115 * Fac * (T1 + T2 + T3) = 10 ^ 115 * (Fac * (T1 + T2 + T3)) by ring,
      show 10 ^ 9 * Fac * (T1 + T2 + T3) = 10 ^ 9 * (Fac * (T1 + T2 + T3)) by ring]
  · -- Space bound for `recDecUpperS`
    have hExtraS : ((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 27 +
        (mulSpace M (2 * thm1WorkW p) : ℝ) +
        (((flaggedW2Blocks X L p.W2 F).card : ℝ) + ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ)) *
        (((p.W2 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) ≤
        10 ^ 10 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
      have hW2W : ((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) ≤ 8000 * ((N : ℝ) / l1 ^ 2) := by
        have h1 : ((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) ≤ 8000 * l1 ^ 93 := by
          have ha : (p.W2 : ℝ) + 1 ≤ 2 * l1 ^ 92 := by linarith only [hW2_hi, one_le_pow₀ (show (1 : ℝ) ≤ l1 by linarith) (n := 92)]
          have hm := mul_le_mul ha hW_hi (Nat.cast_nonneg _) (by positivity)
          linarith only [hm, show 2 * l1 ^ 92 * (4000 * l1) = 8000 * l1 ^ 93 by ring]
        have h2 := hPoly_tiny 93 (by decide)
        have h3 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 2 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
        linarith only [h1, h2, h3]
      have hW27 : (thm1WorkW p : ℝ) ^ 27 ≤ (N : ℝ) / l1 ^ 2 := by
        have h1 : (thm1WorkW p : ℝ) ^ 27 ≤ 4000 ^ 27 * l1 ^ 27 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_hi 27; rwa [mul_pow] at this
        have h2 : (4000 : ℝ) ^ 27 ≤ l1 ^ 25 := le_trans (by norm_num : (4000 : ℝ) ^ 27 ≤ (20000 : ℝ) ^ 25)
          (pow_le_pow_left₀ (by norm_num) hl1 25)
        have h3 : (thm1WorkW p : ℝ) ^ 27 ≤ l1 ^ 52 := by
          have hm := mul_le_mul_of_nonneg_right h2 (pow_nonneg hl1_pos.le 27)
          linarith only [h1, hm, show l1 ^ 25 * l1 ^ 27 = l1 ^ 52 by ring]
        have h4 := hPoly_tiny 52 (by decide)
        have h5 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 2 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
        linarith only [h3, h4, h5]
      have hMs : (mulSpace M (2 * thm1WorkW p) : ℝ) ≤ 10 ^ 6 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have h1 := hPoly_tiny 2 (by decide)
        have h2 : (N : ℝ) / l1 ^ 15 ≤ (N : ℝ) / l1 ^ 2 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith) (by decide))
        have hMp_nn : 0 ≤ Mp := le_trans zero_le_one (le_max_left _ _)
        have hm := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ 10 ^ 6 * Cm * Mp by positivity)
        linarith only [hMulSp_hi, hm]
      have hAksS : (((flaggedW2Blocks X L p.W2 F).card : ℝ) + ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ)) *
          (((p.W2 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) ≤ (N : ℝ) / l1 ^ 2 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        have h1 : ((p.W2 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ)) ≤ 600 * l1 ^ 93 := by
          have ha : (p.W2 : ℝ) + 1 ≤ 2 * l1 ^ 92 := by linarith only [hW2_hi, one_le_pow₀ (show (1 : ℝ) ≤ l1 by linarith) (n := 92)]
          have hb : (thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ) ≤ 300 * l1 := by push_cast at hWloc_hi; linarith only [hWloc_hi, hl2_l1]
          have hm := mul_le_mul ha hb (by positivity) (by positivity)
          linarith only [hm, show 2 * l1 ^ 92 * (300 * l1) = 600 * l1 ^ 93 by ring]
        push_cast at hNumAks
        have hm := mul_le_mul hNumAks h1 (by positivity) (by positivity)
        have hr : 2 * (N : ℝ) / l1 ^ 145 * (600 * l1 ^ 93) = 1200 * (N : ℝ) / l1 ^ 52 := by field_simp [hl1_pos.ne']; ring
        have h52 : 1200 * (N : ℝ) / l1 ^ 52 ≤ (N : ℝ) / l1 ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hl1_pos 52) (pow_pos hl1_pos 2)]
          have ha : (1200 : ℝ) ≤ l1 ^ 50 := le_trans (by norm_num : (1200 : ℝ) ≤ (20000 : ℝ) ^ 50) (pow_le_pow_left₀ (by norm_num) hl1 50)
          have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 2))
          linarith only [hb, show (N : ℝ) * l1 ^ 2 * l1 ^ 50 = (N : ℝ) * l1 ^ 52 by ring]
        linarith only [hm, hr, h52]
      have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
      have hCM1 : (1 : ℝ) ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      have hle_CM : (N : ℝ) / l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) := le_mul_of_one_le_left hnn hCM1
      linarith only [hW2W, hW27, hMs, hAksS, hle_CM, hnn,
        show 10 ^ 6 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 6 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 10 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 10 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
    have hS_eq : (recDecUpperS M ctx X L : ℝ) =
        ((((L / p.W1 : ℕ) : ℝ) + 1) * (((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) +
            ((p.R3 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) +
          (((L / p.W2 : ℕ) : ℝ) + 1) * (thm1WorkW p : ℝ) +
          ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 2 +
          ((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 27 + (mulSpace M (2 * thm1WorkW p) : ℝ) +
          (((flaggedW2Blocks X L p.W2 F).card : ℝ) + ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ)) *
            (((p.W2 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ)))) +
        ((recCtxEnc ctx).length : ℝ) + 4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) + ((natListEnc F).length : ℝ) +
        ((natListEnc (segPrimeGaps X L)).length : ℝ) + (thm1WorkW p : ℝ) + 1 := by
      unfold recDecUpperS
      have hp1 : ctx.1.1 = p := rfl
      have hF1 : recNodeFlags ctx X L = F := rfl
      dsimp only; rw [hp1, hF1]; push_cast; ring
    rw [hS_eq]
    push_cast at hKbase hCommon
    set S2 := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)
    set S3 := (N : ℝ) / l1 ^ 2
    have hS2_nn : 0 ≤ S2 := by positivity
    have hS3_nn : 0 ≤ S3 := by positivity
    have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
    have hCM1 : (1 : ℝ) ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
    have hS1 : (1 : ℝ) ≤ Cs + Cc + 1 := by linarith only [hCs1, hCc1]
    set Fac := Cm * Mp * (Cs + Cc + 1)
    have hFac1 : (1 : ℝ) ≤ Fac := one_le_mul_of_one_le_of_one_le hCM1 hS1
    have hCM_F : Cm * Mp ≤ Fac := le_mul_of_one_le_right (by positivity) hS1
    have hS_F : Cs + Cc + 1 ≤ Fac := le_mul_of_one_le_left (by linarith only [hS1]) hCM1
    have hKb' : (((L / p.W1 : ℕ) : ℝ) + 1) * (((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) +
        ((p.R3 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) +
        (((L / p.W2 : ℕ) : ℝ) + 1) * (thm1WorkW p : ℝ) +
        ((ctx.2.1.length : ℝ) + (F.length : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 2 ≤
        10 ^ 10 * Fac * (S2 + S3) := by
      have h1 := mul_le_mul hFac1 (show S2 + (N : ℝ) / l1 ^ 10 ≤ S2 + S3 by linarith only [h10_2]) (by positivity) (by linarith only [hFac1])
      linarith only [hKbase, h1, show 10 ^ 10 * (1 * (S2 + (N : ℝ) / l1 ^ 10)) = 10 ^ 10 * (S2 + (N : ℝ) / l1 ^ 10) by ring,
        show 10 ^ 10 * (Fac * (S2 + S3)) = 10 ^ 10 * Fac * (S2 + S3) by ring]
    have hEx' : ((p.W2 : ℝ) + 1) * (thm1WorkW p : ℝ) + (thm1WorkW p : ℝ) ^ 27 + (mulSpace M (2 * thm1WorkW p) : ℝ) +
        (((flaggedW2Blocks X L p.W2 F).card : ℝ) + ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ)) *
        (((p.W2 : ℝ) + 1) * ((thm1WorkWs p : ℝ) + ((natEnc p.W2).length : ℝ))) ≤
        10 ^ 10 * Fac * (S2 + S3) := by
      have h1 := mul_le_mul hCM_F (show S3 ≤ S2 + S3 by linarith only [hS2_nn]) hS3_nn (by linarith only [hFac1])
      linarith only [hExtraS, h1, show 10 ^ 10 * (Cm * Mp * S3) = 10 ^ 10 * Cm * Mp * S3 by ring,
        show 10 ^ 10 * (Fac * (S2 + S3)) = 10 ^ 10 * Fac * (S2 + S3) by ring]
    have hCom' : ((recCtxEnc ctx).length : ℝ) + 4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) + ((natListEnc F).length : ℝ) +
        ((natListEnc (segPrimeGaps X L)).length : ℝ) + (thm1WorkW p : ℝ) + 1 ≤
        10 ^ 9 * Fac * (S2 + S3) := by
      have h1 := mul_le_mul_of_nonneg_right hS_F (add_nonneg hS2_nn hS3_nn)
      linarith only [hCommon, h1, show 10 ^ 9 * ((Cs + Cc + 1) * (S2 + S3)) = 10 ^ 9 * (Cs + Cc + 1) * (S2 + S3) by ring,
        show 10 ^ 9 * (Fac * (S2 + S3)) = 10 ^ 9 * Fac * (S2 + S3) by ring]
    have hFS_nn : 0 ≤ Fac * (S2 + S3) := by positivity
    dsimp only [C]
    linarith only [hKb', hEx', hCom', hFS_nn,
      show 10 ^ 120 * Cm * Mp * (Cs + Cc + 1) * (S2 + S3) = 10 ^ 120 * (Fac * (S2 + S3)) by dsimp only [Fac]; ring,
      show 10 ^ 10 * Fac * (S2 + S3) = 10 ^ 10 * (Fac * (S2 + S3)) by ring,
      show 10 ^ 9 * Fac * (S2 + S3) = 10 ^ 9 * (Fac * (S2 + S3)) by ring]

set_option maxHeartbeats 1600000 in
/-- Per-child `recExXorUpperT/S` asymptotic bounds across ALL `(s, t, a)`!
Note that even WITHOUT any `1 / a²` decay on `gs`, `|{(t, a)}| < 2 * K₀` and `K₀ ≤ l1 / (7 * l2^6)`
already make the sum over all `(s, t, a)` equal `O(N / l2) = o(N)`! -/
lemma eventually_thm1_recExXorUpper_le (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let ctx := thm1CtxFor N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ∀ s ∈ Finset.Ico 2 p.K, ∀ t ∈ recTuples p.K,
        let iv := recNodeInterval p s t
        ∀ a ∈ oddStepsRange (thm1AM p.K t.prod),
          let ch := thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a
          let gs := if ch.1 + ch.2 ≤ 2 * p.L0 then ctx.2.2 else segPrimeGaps ch.1 ch.2
          (recExXorUpperT M p iv.1 iv.2 a gs : ℝ) ≤
            C * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ∧
          (recExXorUpperS M p iv.1 iv.2 a gs : ℝ) ≤
            C * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  obtain ⟨Cm, hCm1, _, hCm_all, hCm_K⟩ := mulTimeBound_global_bounds M hκ hM
  obtain ⟨Cs, hCs1, hSeg_ev⟩ := eventually_thm1_segPrimeGaps_bits_le
  obtain ⟨Cp, hCp⟩ := paramsEnc_computeSieveParams_length_le
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  set C : ℝ := 10 ^ 24 * Cm * Mp * (Cs + (Cp : ℝ) + 1)
  refine ⟨C, by
    have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
    have hCM : (1 : ℝ) ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
    have hCp_nn : (0 : ℝ) ≤ (Cp : ℝ) := Nat.cast_nonneg _
    dsimp only [C]; nlinarith only [hCM, hCs1, hCp_nn], ?_⟩
  filter_upwards [eventually_thm1Params_basic, eventually_ge_atTop thm1ThresholdN0,
    hSeg_ev, eventually_log1_pow_le_rpow14 150 (by decide)] with N hbas hN0 hSeg h150
  set p := computeSieveParams N
  set ctx := thm1CtxFor N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hctxV := thm1CtxFor_valid hN0
  have hgf := hctxV.guard_facts; dsimp only at hgf
  have hN := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hK_hi : (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) := hbas.2.2.2.2.2.2.1
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hR2_hi : (p.R2 : ℝ) ≤ 4 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB1_hi : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_lo : l1 / 2000 ≤ (p.W1 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_hi : (p.W1 : ℝ) ≤ l1 / 500 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW_hi : (thm1WorkW p : ℝ) ≤ 4000 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by linarith
  have hWs_hi : (thm1WorkWs p : ℝ) ≤ 50 * l2 := by
    have hlog2_ge : (0.5 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hW1_le : ((natEnc p.W1).length : ℝ) ≤ 3 * l2 := by
      have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := p.W1) hgf.2.2.1
      have h2 : Real.log (p.W1 : ℝ) ≤ l2 := Real.log_le_log hW1_pos (show (p.W1 : ℝ) ≤ l1 by linarith only [hW1_hi, hl1_pos])
      have h3 : Real.log (p.W1 : ℝ) / Real.log 2 ≤ 2 * l2 := by rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [h2, hlog2_ge, hl2_pos]
      change ((encodingNatBool.encode p.W1).length : ℝ) ≤ 3 * l2; linarith only [h1, h3, hl2]
    have hB1_le : ((natEnc p.B1).length : ℝ) ≤ 5 * l2 := by
      have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := p.B1) hgf.2.2.2.2.2.2.2.1
      have h2 : (p.B1 : ℝ) ≤ l1 ^ 2 := by
        have hl2_l1 : l2 ≤ l1 / 100 := by
          have ha := Real.log_le_sub_one_of_pos (show 0 < l1 / 1000 by positivity)
          have h1000 : Real.log 1000 ≤ 10 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h10 : (1000 : ℝ) ≤ Real.exp 10 := by
              have hp := pow_le_pow_left₀ (by norm_num) h2e 10
              rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith only [hp]
            calc Real.log 1000 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h10
              _ = 10 := Real.log_exp 10
          have hmul : l2 = Real.log 1000 + Real.log (l1 / 1000) := by
            dsimp only [l2, l1]; unfold log2 log1; rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [ha, h1000, hmul, hl1]
        nlinarith only [hB1_hi, hl2_l1, hl2_pos, hl1]
      have h3 : Real.log (p.B1 : ℝ) ≤ 2 * l2 := by
        have ha := Real.log_le_log (by exact_mod_cast hgf.2.2.2.2.2.2.2.1) h2
        rw [Real.log_pow] at ha; push_cast at ha; exact ha
      have h4 : Real.log (p.B1 : ℝ) / Real.log 2 ≤ 4 * l2 := by rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [h3, hlog2_ge, hl2_pos]
      change ((encodingNatBool.encode p.B1).length : ℝ) ≤ 5 * l2; linarith only [h1, h4, hl2]
    have hR2_le : ((natEnc p.R2).length : ℝ) ≤ 5 * l2 := by
      have h1 : (natEnc p.R2).length ≤ p.R2 := by rw [natEnc_length, Nat.size_le]; exact Nat.lt_two_pow_self
      exact le_trans (by exact_mod_cast h1 : ((natEnc p.R2).length : ℝ) ≤ (p.R2 : ℝ)) (by linarith only [hR2_hi, hl2])
    have hPf2_le : ((natEnc p.irredF2).length : ℝ) ≤ 5 * l2 := by
      have h1 : (natEnc p.irredF2).length ≤ p.R2 + 1 := by
        rw [natEnc_length, Nat.size_le]; exact (computeSieveParams_irredF2_spec N).2.1
      have h1R : ((natEnc p.irredF2).length : ℝ) ≤ (p.R2 : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1R, hR2_hi, hl2]
    unfold thm1WorkWs thm2WorkWs; push_cast; linarith only [hW1_le, hB1_le, hR2_le, hPf2_le, hl2]
  have hPoly_tiny : ∀ a : ℕ, a ≤ 100 → l1 ^ a ≤ (N : ℝ) / l1 ^ 2 := by
    intro a ha
    rw [le_div_iff₀ (pow_pos hl1_pos 2)]
    have h1 : l1 ^ a * l1 ^ 2 ≤ l1 ^ 150 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
    linarith only [h1, h150, h2]
  have hPar_le : ((paramsEnc p).length : ℝ) ≤ ((Cp : ℝ) + 1) * (4 * l1 + 1) := by
    have h1 := hCp N
    have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := N) (by omega)
    have hlog2_ge : (0.5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog2_ge, hl1_pos]
    have hN_l : ((natEnc N).length : ℝ) ≤ 4 * l1 := by
      change ((encodingNatBool.encode N).length : ℝ) ≤ 4 * l1; dsimp only [l1, log1] at *; linarith only [hlen, hdiv, hl1]
    have hcast : ((paramsEnc p).length : ℝ) ≤ (Cp : ℝ) * (((natEnc N).length : ℝ) + 1) := by exact_mod_cast h1
    nlinarith only [hcast, hN_l, Nat.cast_nonneg (α := ℝ) Cp, hl1]
  have hKmul := hCm_K (10 * thm1WorkW p + 10)
  obtain ⟨Km, hKm_le, hKm_mul⟩ := hKmul
  have hKm_l2 : (Km : ℝ) ≤ 2 * Cm * l2 := by
    have h1 : Real.log (((10 * thm1WorkW p + 10 : ℕ) : ℝ) + 2) + 2 ≤ 2 * l2 := by
      have hc : ((10 * thm1WorkW p + 10 : ℕ) : ℝ) + 2 ≤ 50000 * l1 := by push_cast; linarith only [hW_hi, hl1]
      have hd := Real.log_le_log (by positivity) hc
      rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hd
      have h50k : Real.log 50000 ≤ 20 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h16 : (50000 : ℝ) ≤ Real.exp 16 := by
          have hp := pow_le_pow_left₀ (by norm_num) h2e 16
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith only [hp]
        calc Real.log 50000 ≤ Real.log (Real.exp 16) := Real.log_le_log (by norm_num) h16
          _ = 16 := Real.log_exp 16
          _ ≤ 20 := by norm_num
      change Real.log (((10 * thm1WorkW p + 10 : ℕ) : ℝ) + 2) ≤ Real.log 50000 + l2 at hd
      linarith only [hd, h50k, hl2]
    have hm := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Cm)
    linarith only [hKm_le, hm]
  dsimp only
  intro s hs t ht a ha
  have hs_lo := (Finset.mem_Ico.mp hs).1
  have hs_hi := (Finset.mem_Ico.mp hs).2
  have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
  set X := (recNodeInterval p s t).1
  set L := (recNodeInterval p s t).2
  set ch := thm1ChildInterval (thm1AlignUnit p) X L a
  set gs := if ch.1 + ch.2 ≤ 2 * p.L0 then ctx.2.2 else segPrimeGaps ch.1 ch.2
  have ha_mem := mem_oddStepsRange.mp ha
  have hchild_mem : a :: t ∈ recTuples p.K :=
    child_mem_recTuples ht (by omega) ha_mem.1 ha_mem.2.1 ha_mem.2.2
  have hCh_eq : recNodeInterval p s (a :: t) = ch := rfl
  have hChInv := recNodeInterval_inv hctxV hs_lo hs_hi hchild_mem
  have hL_le_2L0 : (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
    have h1 : L ≤ 2 * p.L0 :=
      le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos)) (hinv.hL_le_two_L0 (by omega))
    have h1R : (L : ℝ) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast h1
    linarith only [h1R, hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
  have hChL_le_2L0 : (ch.2 : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
    have h1 : ch.2 ≤ 2 * p.L0 :=
      le_trans (Nat.le_mul_of_pos_right ch.2 (Nat.mul_pos hChInv.hM_pos hChInv.hM_pos)) (hChInv.hL_le_two_L0 (by omega))
    have h1R : (ch.2 : ℝ) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast h1
    linarith only [h1R, hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
  -- Bounds on `gs`: `gs.length ≤ 4 * Cs * N / (K * l1)`, `gapStreamBits gs ≤ 4 * Cs * N * l2 / (K * l1)`!
  have hgs_len : (gs.length : ℝ) ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) := by
    dsimp only [gs]; split_ifs
    · have h1 := hSeg.2.1
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_hi (by linarith : 0 ≤ Cs)) (inv_nonneg.mpr hl1_pos.le)
      change ((thm2OddPrimeState (2 * p.L0)).2.length : ℝ) ≤ _
      have hnn2 : (0 : ℝ) ≤ 2 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) := by positivity
      linarith only [h1, hm, hnn2, show Cs * (p.L0 : ℝ) / l1 = Cs * (p.L0 : ℝ) * l1⁻¹ by ring,
        show Cs * (2 * (N : ℝ) / (p.K : ℝ)) * l1⁻¹ = 2 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) by ring,
        show 2 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 2 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) = 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) by ring]
    · have h1 := (hSeg.1 s hs (a :: t) hchild_mem).1
      rw [hCh_eq] at h1
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChL_le_2L0 (by linarith : 0 ≤ Cs)) (inv_nonneg.mpr hl1_pos.le)
      linarith only [h1, hm, show Cs * (ch.2 : ℝ) / l1 = Cs * (ch.2 : ℝ) * l1⁻¹ by ring,
        show Cs * (4 * (N : ℝ) / (p.K : ℝ)) * l1⁻¹ = 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) by ring]
  have hgs_bits : (gapStreamBits gs : ℝ) ≤ 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
    dsimp only [gs]; split_ifs
    · have h1 := hSeg.2.2.1
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_hi (by linarith : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
      change (gapStreamBits (thm2OddPrimeState (2 * p.L0)).2 : ℝ) ≤ _
      have hnn2 : (0 : ℝ) ≤ 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
      linarith only [h1, hm, hnn2, show Cs * (p.L0 : ℝ) * l2 / l1 = Cs * (p.L0 : ℝ) * (l2 / l1) by ring,
        show Cs * (2 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring,
        show 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 2 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
    · have h1 := (hSeg.1 s hs (a :: t) hchild_mem).2.1
      rw [hCh_eq] at h1
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hChL_le_2L0 (by linarith : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
      linarith only [h1, hm, show Cs * (ch.2 : ℝ) * l2 / l1 = Cs * (ch.2 : ℝ) * (l2 / l1) by ring,
        show Cs * (4 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
  -- Bounds on `sc` and `E := extractRunGaps a X (X + L) gs`:
  set sc := scanRangeGaps (max 1 (ceilDiv X (a * a))) (ceilDiv (X + L) (a * a)) gs
  set E := extractRunGaps a X (X + L) gs
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have hden : (1 : ℝ) ≤ 7 * l2 ^ 6 := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith) (n := 6); linarith
    exact le_trans hK_hi (div_le_self hl1_pos.le hden)
  have ha_le_K : a ≤ p.K := by
    have h1 := (mem_recTuples.mp hchild_mem).2
    have h2 : a ≤ (a :: t).prod := by simp only [List.prod_cons]; exact Nat.le_mul_of_pos_right a hinv.hM_pos
    have h3 : (a :: t).prod ≤ (a :: t).prod * (a :: t).prod := Nat.le_mul_self _
    omega
  have hXLW : (natEnc (X + L)).length ≤ thm1WorkW p := by
    have h1 : (natEnc (X + L)).length ≤ (natEnc (thm1NPrime p)).length := natEnc_length_mono hinv.hXL_le_n'
    unfold thm1WorkW thm1ConvBitN; omega
  have haW : (natEnc a).length ≤ thm1WorkW p := by
    have h1 : (natEnc a).length ≤ (natEnc (thm1NPrime p)).length :=
      natEnc_length_mono (le_trans ha_le_K (Nat.le_mul_of_pos_right p.K hgf.2.1))
    unfold thm1WorkW thm1ConvBitN; omega
  have ha_bits : ((natEnc a).length : ℝ) ≤ 3 * l2 := by
    have h1 := encodeNatBool_length_le_log_div_log2_add_one (n := a) (by omega)
    have h2 : (a : ℝ) ≤ l1 := le_trans (by exact_mod_cast ha_le_K) hK_le_l1
    have h3 : Real.log (a : ℝ) ≤ l2 := Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) h2
    have hlog2_ge : (0.5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have h4 : Real.log (a : ℝ) / Real.log 2 ≤ 2 * l2 := by rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [h3, hlog2_ge, hl2_pos]
    change ((encodingNatBool.encode a).length : ℝ) ≤ 3 * l2; linarith only [h1, h4, hl2]
  have hsc_len : sc.length ≤ gs.length := by
    rw [← gapDecode_length sc, ← gapDecode_length gs]
    dsimp only [sc]
    rw [gapDecode_scanRangeGaps]
    exact List.length_filter_le _ _
  have hsc_bits : gapStreamBits sc ≤ gapStreamBits gs + 1 :=
    gapStreamBits_scanRangeGaps_le _ _ gs
  have hE_mem : ∀ x ∈ gapDecode E, X ≤ x ∧ x < X + L :=
    gapDecode_extractRunGaps_mem_Ico (by omega : 0 < a) gs
  have hE_len : E.length = sc.length := by
    unfold E extractRunGaps
    have ha0 : a ≠ 0 := by omega
    simp only [ha0, ↓reduceIte, List.length_map]; rfl
  have hsc_elem_le : ∀ x ∈ sc, x ≤ X + L := by
    have hgap_ge : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → ∃ y ∈ gapDecode xs, x ≤ y := by
      intro xs x hx
      cases xs with
      | nil => cases hx
      | cons x0 rest =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact ⟨x, by simp [gapDecode], le_rfl⟩
        · have haux : ∀ (prev : ℕ) (rs : List ℕ) (g : ℕ), g ∈ rs → ∃ y ∈ gapDecodeAux prev rs, g ≤ y := by
            intro prev rs; induction rs generalizing prev with
            | nil => intro _ h; cases h
            | cons d ds ih =>
              intro g hg; simp only [List.mem_cons] at hg
              rcases hg with rfl | hds
              · exact ⟨prev + g, by simp [gapDecodeAux], Nat.le_add_left g prev⟩
              · rcases ih (prev + d) g hds with ⟨y, hy, hgy⟩
                exact ⟨y, by simp [gapDecodeAux, hy], hgy⟩
          rcases haux x0 rest x hrest with ⟨y, hy, hxy⟩
          exact ⟨y, by simp [gapDecode, hy], hxy⟩
    intro x hx
    rcases hgap_ge sc x hx with ⟨y, hy, hxy⟩
    dsimp only [sc] at hy
    rw [gapDecode_scanRangeGaps, List.mem_filter] at hy
    have hy_lt : y < ceilDiv (X + L) (a * a) := (of_decide_eq_true hy.2).2
    have hcd : ceilDiv (X + L) (a * a) ≤ X + L + 1 := by
      unfold ceilDiv; have : 1 ≤ a * a := by nlinarith [ha_mem.2.1]
      have h1 : (X + L + a * a - 1) / (a * a) ≤ (X + L) / (a * a) + 1 := by
        have := Nat.add_div_right (X + L) (show 0 < a * a by omega)
        exact le_trans (Nat.div_le_div_right (by omega : X + L + a * a - 1 ≤ X + L + a * a)) (by omega)
      exact le_trans h1 (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
    omega
  have hE_len_R : (E.length : ℝ) ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) :=
    le_trans (by exact_mod_cast (hE_len ▸ hsc_len)) hgs_len
  have hE_bits_nat : gapStreamBits E ≤ sc.length * (2 * (natEnc a).length + 4) + gapStreamBits sc := by
    have hgen : ∀ (c : ℕ) (xs : List ℕ), gapStreamBits (xs.map (c * ·)) ≤
        xs.length * ((natEnc c).length + 2) + gapStreamBits xs := by
      intro c xs; induction xs with
      | nil => simp [gapStreamBits_nil]
      | cons y ys ih =>
        simp only [List.map_cons, gapStreamBits_cons, List.length_cons] at ih ⊢
        have hmul : (scNatEnc (c * y)).length ≤ (natEnc c).length + (scNatEnc y).length + 1 := by
          change (natEnc (c * y)).length ≤ (natEnc c).length + (natEnc y).length + 1
          have h1 : c * y < 2 ^ ((natEnc c).length + (natEnc y).length) := by
            rw [pow_add]; exact Nat.mul_lt_mul'' (TapeSubroutines.lt_two_pow_natEnc_length c) (TapeSubroutines.lt_two_pow_natEnc_length y)
          have h2 : (natEnc (c * y)).length ≤ (natEnc c).length + (natEnc y).length := by
            rw [natEnc_length, Nat.size_le]; exact h1
          omega
        have hr : (ys.length + 1) * ((natEnc c).length + 2) = ys.length * ((natEnc c).length + 2) + ((natEnc c).length + 2) := by ring
        omega
    have ha2 : (natEnc (a * a)).length ≤ 2 * (natEnc a).length + 2 := by
      have h1 : a * a < 2 ^ (2 * (natEnc a).length) := by
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' (TapeSubroutines.lt_two_pow_natEnc_length a) (TapeSubroutines.lt_two_pow_natEnc_length a)
      have h2 : (natEnc (a * a)).length ≤ 2 * (natEnc a).length := by rw [natEnc_length, Nat.size_le]; exact h1
      omega
    have hEeq : E = sc.map ((a * a) * ·) := by
      unfold E extractRunGaps; simp only [show a ≠ 0 by omega, ↓reduceIte]; rfl
    rw [hEeq]
    have h1 := hgen (a * a) sc
    have h2 : sc.length * ((natEnc (a * a)).length + 2) ≤ sc.length * (2 * (natEnc a).length + 4) :=
      Nat.mul_le_mul_left sc.length (by omega)
    omega
  have hE_bits_R : (gapStreamBits E : ℝ) ≤ 40 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by
    have hsc_bits_R : (gapStreamBits sc : ℝ) ≤ 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 4001 * l1 := by
      have h1 : (gapStreamBits sc : ℝ) ≤ (gapStreamBits gs : ℝ) + ((thm1WorkW p : ℝ) + 1) := by
        exact_mod_cast le_trans hsc_bits (by omega)
      linarith only [h1, hgs_bits, hW_hi, hl1]
    have h1 : (gapStreamBits E : ℝ) ≤ (sc.length : ℝ) * (2 * ((natEnc a).length : ℝ) + 4) + (gapStreamBits sc : ℝ) := by
      exact_mod_cast hE_bits_nat
    have hsc_len_R : (sc.length : ℝ) ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) := le_trans (by exact_mod_cast hsc_len) hgs_len
    have hm := mul_le_mul hsc_len_R (show 2 * ((natEnc a).length : ℝ) + 4 ≤ 7 * l2 by linarith only [ha_bits, hl2])
      (by positivity) (by positivity)
    have hW_tiny : 4001 * l1 ≤ (N : ℝ) / l1 ^ 2 := by
      have h1 := hPoly_tiny 2 (by decide)
      have h2 : 4001 * l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
      linarith only [h1, h2]
    have hnn8 : (0 : ℝ) ≤ 8 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
    linarith only [h1, hm, hsc_bits_R, hW_tiny, hnn8,
      show 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) * (7 * l2) = 28 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring,
      show 28 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) +
        8 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) = 40 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
  have hE_sq_R : (gapStreamSqBits E : ℝ) ≤ 10 ^ 5 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by
    have hj := gapStreamSqBits_le_jensen (X := X) (L := L) (gs := E) hE_mem
    dsimp only at hj
    set m : ℝ := ((max 1 E.length : ℕ) : ℝ)
    have hm_ge1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast le_max_left 1 E.length
    have hm_pos : 0 < m := by linarith
    set M0 : ℝ := 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1)
    have hM0_ge1 : 1 ≤ M0 := by
      have h1 : (p.K : ℝ) * l1 ≤ l1 ^ 2 := by nlinarith only [hK_le_l1, hl1_pos]
      have h2 : 1 ≤ (N : ℝ) / l1 ^ 2 := by
        have ha := hPoly_tiny 0 (by decide); simp only [pow_zero] at ha; exact ha
      have h3 : (N : ℝ) / l1 ^ 2 ≤ (N : ℝ) / ((p.K : ℝ) * l1) := div_le_div_of_nonneg_left hN_pos.le (by positivity) h1
      have : (1 : ℝ) ≤ 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := by nlinarith only [hCs1, h2, h3]
      linarith only [this, show 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) = M0 by dsimp only [M0]; ring]
    have hm_le : m ≤ M0 := by
      dsimp only [m]; rw [Nat.cast_max]; simp only [Nat.cast_one]; exact max_le hM0_ge1 hE_len_R
    by_cases hsm : m ≤ (N : ℝ) / l1 ^ 4
    · have hlog_m : Real.log ((L : ℝ) / m + 2) + 2 ≤ 2 * l1 := by
        have h1 : (L : ℝ) / m + 2 ≤ 4 * (N : ℝ) := by
          have hL2N : (L : ℝ) ≤ 2 * (N : ℝ) := by
            have : L ≤ thm1NPrime p := le_trans (Nat.le_add_left L X) hinv.hXL_le_n'
            exact le_trans (by exact_mod_cast this) hn'_hi
          have hdiv : (L : ℝ) / m ≤ (L : ℝ) := div_le_self (Nat.cast_nonneg L) hm_ge1
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          linarith only [hdiv, hL2N, hN1]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
        have hlog4 : Real.log 4 ≤ 2 := by
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h4e := pow_le_pow_left₀ (by norm_num) h2e 2
            rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
            _ = 2 := Real.log_exp 2
        change Real.log ((L : ℝ) / m + 2) ≤ Real.log 4 + l1 at h2; linarith only [h2, hlog4, hl1]
      have hsq1 : (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 ≤ 4 * l1 ^ 2 := by
        have h1 := pow_le_pow_left₀ (by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / m + 2 by linarith [div_nonneg (Nat.cast_nonneg L) hm_pos.le])
          linarith) hlog_m 2
        linarith only [h1, show (2 * l1) ^ 2 = 4 * l1 ^ 2 by ring]
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 128)) hsq1 (by positivity) (by positivity)
      have hr : 128 * ((N : ℝ) / l1 ^ 4) * (4 * l1 ^ 2) = 512 * ((N : ℝ) / l1 ^ 2) := by field_simp [hl1_pos.ne']; ring
      have h512 : 512 * ((N : ℝ) / l1 ^ 2) ≤ 10 ^ 5 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by
        have h1 : (N : ℝ) / l1 ^ 2 ≤ (N : ℝ) / ((p.K : ℝ) * l1) :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity) (by nlinarith only [hK_le_l1, hl1_pos])
        have h2 : 512 * ((N : ℝ) / ((p.K : ℝ) * l1)) ≤ 10 ^ 5 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
          have ha : (512 : ℝ) ≤ 10 ^ 5 * Cs * l2 ^ 2 := by nlinarith only [hCs1, hl2]
          have hm' := mul_le_mul_of_nonneg_right ha (show 0 ≤ (N : ℝ) / ((p.K : ℝ) * l1) by positivity)
          linarith only [hm', show 10 ^ 5 * Cs * l2 ^ 2 * ((N : ℝ) / ((p.K : ℝ) * l1)) = 10 ^ 5 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
        linarith only [h1, h2, show (0 : ℝ) ≤ (N : ℝ) / l1 ^ 2 by positivity]
      linarith only [hj, hm2, hr, h512, show 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 =
        (128 * m) * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 by ring]
    · push Not at hsm
      have hdiv_le : (L : ℝ) / m ≤ 2 * l1 ^ 4 := by
        have hL2N : (L : ℝ) ≤ 2 * (N : ℝ) := by
          have : L ≤ thm1NPrime p := le_trans (Nat.le_add_left L X) hinv.hXL_le_n'
          exact le_trans (by exact_mod_cast this) hn'_hi
        rw [div_le_iff₀ hm_pos]
        have h1 := (div_lt_iff₀ (pow_pos hl1_pos 4)).mp hsm
        nlinarith only [hL2N, h1]
      have hlog_le : Real.log ((L : ℝ) / m + 2) + 2 ≤ 6 * l2 := by
        have h1 : (L : ℝ) / m + 2 ≤ l1 ^ 5 := by
          have hl1_4 : (2 : ℝ) ≤ l1 ^ 4 :=
            le_trans (show (2 : ℝ) ≤ l1 ^ 1 by linarith only [hl1]) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
          have ha : 2 * l1 ^ 4 + 2 ≤ l1 ^ 5 := by
            have hb : 3 * l1 ^ 4 ≤ l1 * l1 ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hl1]) (pow_nonneg hl1_pos.le 4)
            linarith only [hl1_4, hb, show l1 * l1 ^ 4 = l1 ^ 5 by ring]
          linarith only [hdiv_le, ha]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; change Real.log ((L : ℝ) / m + 2) ≤ 5 * l2 at h2; linarith only [h2, hl2]
      have hsq1 : (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 ≤ 36 * l2 ^ 2 := by
        have h1 := pow_le_pow_left₀ (by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / m + 2 by linarith [div_nonneg (Nat.cast_nonneg L) hm_pos.le])
          linarith) hlog_le 2
        linarith only [h1, show (6 * l2) ^ 2 = 36 * l2 ^ 2 by ring]
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 128)) hsq1 (by positivity) (by positivity)
      have hr : 128 * M0 * (36 * l2 ^ 2) = 18432 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by dsimp only [M0]; ring
      have hnn1 : (0 : ℝ) ≤ (10 ^ 5 - 18432) * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      have hnn2 : (0 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by positivity
      linarith only [hj, hm2, hr, hnn1, hnn2,
        show 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 = (128 * m) * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 by ring,
        show 18432 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (10 ^ 5 - 18432) * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) =
          10 ^ 5 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
  -- Bound `scaleMulCost M a sc` via `hKm_mul`:
  have hScale_R : (scaleMulCost M a sc : ℝ) ≤ 100 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + Cm * ((N : ℝ) / l1 ^ 2) := by
    have hW_sc : ∀ d ∈ sc, 2 * (natEnc a).length + (natEnc d).length ≤ 10 * thm1WorkW p + 10 := by
      intro d hd
      have hda : (natEnc d).length ≤ thm1WorkW p := le_trans (natEnc_length_mono (hsc_elem_le d hd)) hXLW
      clear * - hda haW; omega
    have hnat : scaleMulCost M a sc ≤ Km * ((sc.length + 1) * (2 * (natEnc a).length + 2) + gapStreamBits sc) := by
      unfold scaleMulCost
      have htail : mulTimeBound M (2 * (natEnc a).length) ≤ Km * (2 * (natEnc a).length + 2) := by
        have h1 := hKm_mul (2 * (natEnc a).length) (by clear * - haW; omega)
        have h2 := Nat.mul_le_mul_left Km (show 2 * (natEnc a).length + 1 ≤ 2 * (natEnc a).length + 2 by omega)
        omega
      have hgen : ∀ xs : List ℕ, (∀ d ∈ xs, 2 * (natEnc a).length + (natEnc d).length ≤ 10 * thm1WorkW p + 10) →
          (xs.map fun g => mulTimeBound M (2 * (natEnc a).length + (natEnc g).length)).sum ≤
          Km * (xs.length * (2 * (natEnc a).length + 2) + gapStreamBits xs) := by
        intro xs hxs; induction xs with
        | nil => simp [gapStreamBits_nil]
        | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, gapStreamBits_cons] at ih ⊢
          have hd := hKm_mul (2 * (natEnc a).length + (natEnc d).length) (hxs d (by simp))
          have hrest := ih (fun z hz => hxs z (by simp [hz]))
          have hsc_eq : (scNatEnc d).length = (natEnc d).length := rfl
          rw [hsc_eq]
          have hr : Km * ((ds.length + 1) * (2 * (natEnc a).length + 2) + ((natEnc d).length + 1 + gapStreamBits ds)) =
              Km * (2 * (natEnc a).length + (natEnc d).length + 3) + Km * (ds.length * (2 * (natEnc a).length + 2) + gapStreamBits ds) := by ring
          have h3 : Km * (2 * (natEnc a).length + (natEnc d).length + 1) ≤ Km * (2 * (natEnc a).length + (natEnc d).length + 3) :=
            Nat.mul_le_mul_left Km (by omega)
          omega
      have h1 := hgen sc hW_sc
      have hr : Km * ((sc.length + 1) * (2 * (natEnc a).length + 2) + gapStreamBits sc) =
          Km * (sc.length * (2 * (natEnc a).length + 2) + gapStreamBits sc) + Km * (2 * (natEnc a).length + 2) := by ring
      omega
    have hnatR : (scaleMulCost M a sc : ℝ) ≤ (Km : ℝ) * (((sc.length : ℝ) + 1) * (2 * ((natEnc a).length : ℝ) + 2) + (gapStreamBits sc : ℝ)) := by
      exact_mod_cast hnat
    have hsc_len_R : (sc.length : ℝ) ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) := le_trans (by exact_mod_cast hsc_len) hgs_len
    have hsc_bits_R : (gapStreamBits sc : ℝ) ≤ 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 4001 * l1 := by
      have h1 : (gapStreamBits sc : ℝ) ≤ (gapStreamBits gs : ℝ) + ((thm1WorkW p : ℝ) + 1) := by exact_mod_cast le_trans hsc_bits (by omega)
      linarith only [h1, hgs_bits, hW_hi, hl1]
    have hbr : ((sc.length : ℝ) + 1) * (2 * ((natEnc a).length : ℝ) + 2) + (gapStreamBits sc : ℝ) ≤
        32 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 4010 * l1 := by
      have hm := mul_le_mul (show (sc.length : ℝ) + 1 ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hsc_len_R])
        (show 2 * ((natEnc a).length : ℝ) + 2 ≤ 7 * l2 by linarith only [ha_bits, hl2])
        (by positivity) (by positivity)
      have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
      linarith only [hm, hsc_bits_R, hl2_l1, hl1,
        show (4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (7 * l2) = 28 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 7 * l2 by ring,
        show 28 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) = 32 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
    have hm := mul_le_mul hKm_l2 hbr (by positivity) (by positivity)
    have htiny : 2 * Cm * l2 * (4010 * l1) ≤ Cm * ((N : ℝ) / l1 ^ 2) := by
      have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
      have h8k : (8020 : ℝ) ≤ l1 := by linarith only [hl1]
      have h1 : 8020 * l2 * l1 ≤ l1 ^ 3 := by
        have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul h8k hl2_l1 hl2_pos.le hl1_pos.le) hl1_pos.le
        linarith only [hm1, show l1 * l1 * l1 = l1 ^ 3 by ring]
      have h2 := hPoly_tiny 3 (by decide)
      have hm2 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by linarith : 0 ≤ Cm)
      linarith only [hm2, show 2 * Cm * l2 * (4010 * l1) = Cm * (8020 * l2 * l1) by ring]
    have hnn36 : (0 : ℝ) ≤ 36 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
    linarith only [hnatR, hm, htiny, hnn36,
      show 2 * Cm * l2 * (32 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + 4010 * l1) =
        64 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + 2 * Cm * l2 * (4010 * l1) by ring,
      show 64 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + 36 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) =
        100 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
  -- Now assemble `recExXorUpperT` and `recExXorUpperS`!
  have hL_W1_K : ((L / p.W1 : ℕ) : ℝ) ≤ 8000 * (N : ℝ) / ((p.K : ℝ) * l1) := by
    have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
    have h2 := div_le_div₀ (by positivity) hL_le_2L0 (by positivity) hW1_lo
    linarith only [h1, h2, show (4 * (N : ℝ) / (p.K : ℝ)) / (l1 / 2000) = 8000 * (N : ℝ) / ((p.K : ℝ) * l1) by
      field_simp [hK_pos.ne', hl1_pos.ne']; ring]
  have hLbit_le : (((natEnc a).length + (natEnc X).length + (natEnc (X + L)).length + 1 : ℕ) : ℝ) ≤ 10 ^ 4 * l1 := by
    have h2 : (natEnc (X + L)).length ≤ thm1ConvBitN p := le_trans (natEnc_length_mono hinv.hXL_le_n') (Nat.le_succ _)
    have h3 : (natEnc X).length ≤ thm1ConvBitN p := le_trans (natEnc_length_mono (Nat.le_add_right X L)) h2
    have hbitN : (thm1ConvBitN p : ℝ) ≤ 4 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
    push_cast; linarith only [ha_bits, hl2_l1, hbitN,
      (by exact_mod_cast h2 : ((natEnc (X + L)).length : ℝ) ≤ (thm1ConvBitN p : ℝ)),
      (by exact_mod_cast h3 : ((natEnc X).length : ℝ) ≤ (thm1ConvBitN p : ℝ)), hl1]
  have h1_N : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by have := hPoly_tiny 0 (by decide); simpa using this
  have hl1_2_N : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := hPoly_tiny 2 (by decide)
  have hl2_5_N : l2 ^ 5 ≤ (N : ℝ) / l1 ^ 2 := by
    have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
    exact le_trans (pow_le_pow_left₀ hl2_pos.le hl2_l1 5) (hPoly_tiny 5 (by decide))
  have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
  have hCp_nn : (0 : ℝ) ≤ (Cp : ℝ) := Nat.cast_nonneg _
  have hCM1 : (1 : ℝ) ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
  have hS1 : (1 : ℝ) ≤ Cs + (Cp : ℝ) + 1 := by linarith only [hCs1, hCp_nn]
  set Fac := Cm * Mp * (Cs + (Cp : ℝ) + 1)
  have hFac1 : (1 : ℝ) ≤ Fac := one_le_mul_of_one_le_of_one_le hCM1 hS1
  have hCs_F : Cs ≤ Fac := le_trans (show Cs ≤ Cs + (Cp : ℝ) + 1 by linarith only [hCp_nn]) (le_mul_of_one_le_left (by linarith only [hS1]) hCM1)
  have hS_F : Cs + (Cp : ℝ) + 1 ≤ Fac := le_mul_of_one_le_left (by linarith only [hS1]) hCM1
  have hCmCs_F : Cm * Cs ≤ Fac := by
    have h1 : Cm * Cs ≤ (Cm * Mp) * Cs := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hCm1]) hMp1) (by linarith only [hCs1])
    have h2 : (Cm * Mp) * Cs ≤ (Cm * Mp) * (Cs + (Cp : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith only [hCp_nn]) (by positivity)
    exact le_trans h1 h2
  have hCMCs_F : Cm * Mp * Cs ≤ Fac := mul_le_mul_of_nonneg_left (by linarith only [hCp_nn]) (by positivity)
  constructor
  · -- Time bound for `recExXorUpperT`
    set A5 := (N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1)
    set B2 := (N : ℝ) / l1 ^ 2
    have hA5_nn : 0 ≤ A5 := by positivity
    have hB2_nn : 0 ≤ B2 := by positivity
    have hAB_nn : 0 ≤ A5 + B2 := add_nonneg hA5_nn hB2_nn
    have hTermE : (((E.length + 1) * (p.B1 + 1) * thm1WorkWs p ^ 3 : ℕ) : ℝ) ≤
        10 ^ 10 * Cs * A5 + 2 * 10 ^ 9 * B2 := by
      have hB1W : ((p.B1 : ℝ) + 1) * (thm1WorkWs p : ℝ) ^ 3 ≤ 2 * 10 ^ 9 * l2 ^ 5 := by
        have h1 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [hB1_hi, hl2]
        have h2 : (thm1WorkWs p : ℝ) ^ 3 ≤ (50 * l2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWs_hi 3
        have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith only [hm, show 10001 * l2 ^ 2 * (50 * l2) ^ 3 = 1250125000 * l2 ^ 5 by ring,
          show (0 : ℝ) ≤ 749875000 * l2 ^ 5 by positivity]
      have hm := mul_le_mul (show (E.length : ℝ) + 1 ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hE_len_R])
        hB1W (by positivity) (by positivity)
      push_cast
      have hr : (4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (2 * 10 ^ 9 * l2 ^ 5) =
          8 * 10 ^ 9 * Cs * A5 + 2 * 10 ^ 9 * l2 ^ 5 := by dsimp only [A5]; ring
      have hnn : 0 ≤ Cs * A5 := by positivity
      linarith only [hm, hr, hl2_5_N, hnn, show (((E.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) * (thm1WorkWs p : ℝ) ^ 3) =
        ((E.length : ℝ) + 1) * (((p.B1 : ℝ) + 1) * (thm1WorkWs p : ℝ) ^ 3) by ring]
    have hL2_le5 : ∀ k : ℕ, k ≤ 5 → (N : ℝ) * l2 ^ k / ((p.K : ℝ) * l1) ≤ A5 := fun k hk =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hk) (Nat.cast_nonneg N)) (by positivity)
    have hL2_1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ A5 := by have h1 := hL2_le5 1 (by decide); simpa using h1
    have hL2_2 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) ≤ A5 := hL2_le5 2 (by decide)
    have hEB_Ws : (gapStreamBits E : ℝ) * (thm1WorkWs p : ℝ) ≤ 2100 * Cs * A5 := by
      have hm := mul_le_mul hE_bits_R hWs_hi (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hL2_2 (by linarith : 0 ≤ 2000 * Cs)
      have h4 : B2 * (50 * l2) ≤ 50 * A5 := by
        have ha : (N : ℝ) * l2 / l1 ^ 2 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hK_le_l1, hl1_pos])
        have hb : B2 * (50 * l2) = 50 * ((N : ℝ) * l2 / l1 ^ 2) := by dsimp only [B2]; ring
        linarith only [ha, hb, hL2_1]
      have h50 : 50 * A5 ≤ 50 * Cs * A5 := by
        have := mul_le_mul_of_nonneg_right (show (50 : ℝ) ≤ 50 * Cs by linarith only [hCs1]) hA5_nn; exact this
      have hnn50 : 0 ≤ 50 * Cs * A5 := by positivity
      linarith only [hm, h2, h4, h50, hnn50,
        show (40 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) + B2) * (50 * l2) =
          2000 * Cs * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) + B2 * (50 * l2) by ring,
        show 2000 * Cs * A5 + 50 * Cs * A5 + 50 * Cs * A5 = 2100 * Cs * A5 by ring]
    have hTapeB1 : (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤ 10 ^ 8 * A5 + 10 ^ 5 * B2 := by
      have hm := mul_le_mul (show ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 8000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hL_W1_K])
        (show (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 by nlinarith only [hB1_hi, hl2]) (by positivity) (by positivity)
      have hl2_2_N : l2 ^ 2 ≤ B2 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        exact le_trans (pow_le_pow_left₀ hl2_pos.le hl2_l1 2) (hPoly_tiny 2 (by decide))
      push_cast
      have hr : (8000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (10001 * l2 ^ 2) =
          80008000 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) + 10001 * l2 ^ 2 := by ring
      linarith only [hm, hr, hL2_2, hl2_2_N, hA5_nn, hB2_nn]
    have hErT : (extractRunTimeBound M a X (X + L) gs : ℝ) ≤ 10 ^ 22 * (Cm * Cs) * (A5 + B2) := by
      unfold extractRunTimeBound; dsimp only
      have hsc_len_R : (sc.length : ℝ) ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) := le_trans (by exact_mod_cast hsc_len) hgs_len
      have hsc_bits_R : (gapStreamBits sc : ℝ) ≤ 4 * Cs * A5 + B2 := by
        have h1 : (gapStreamBits sc : ℝ) ≤ (gapStreamBits gs : ℝ) + ((thm1WorkW p : ℝ) + 1) := by exact_mod_cast le_trans hsc_bits (by omega)
        have hW_t : (thm1WorkW p : ℝ) + 1 ≤ B2 := by
          have h2 : (thm1WorkW p : ℝ) + 1 ≤ l1 ^ 2 := by nlinarith only [hW_hi, hl1]
          linarith only [h2, hl1_2_N]
        have hgsA := mul_le_mul_of_nonneg_left hL2_1 (by linarith only [hCs1] : 0 ≤ 4 * Cs)
        linarith only [h1, hgs_bits, hgsA, hW_t,
          show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hsc_a : (sc.length : ℝ) * (2 * ((natEnc a).length : ℝ) + 1) ≤ 28 * Cs * A5 := by
        have hm := mul_le_mul hsc_len_R (show 2 * ((natEnc a).length : ℝ) + 1 ≤ 7 * l2 by linarith only [ha_bits, hl2])
          (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hL2_1 (by linarith : 0 ≤ 28 * Cs)
        linarith only [hm, h2, show 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) * (7 * l2) = 28 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) by ring]
      have hLsq : (((natEnc a).length + (natEnc X).length + (natEnc (X + L)).length + 1 : ℕ) : ℝ) ^ 2 ≤ 10 ^ 8 * B2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLbit_le 2
        linarith only [h1, hl1_2_N, show (10 ^ 4 * l1) ^ 2 = 10 ^ 8 * l1 ^ 2 by ring]
      have hCmCs1 : (1 : ℝ) ≤ Cm * Cs := one_le_mul_of_one_le_of_one_le hCm1 hCs1
      have hCs_CC : Cs ≤ Cm * Cs := le_mul_of_one_le_left (by linarith only [hCs1]) hCm1
      have hCm_CC : Cm ≤ Cm * Cs := le_mul_of_one_le_right (by linarith only [hCm1]) hCs1
      have hScale_CC : (scaleMulCost M a sc : ℝ) ≤ 100 * (Cm * Cs) * (A5 + B2) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_2 (show 0 ≤ 100 * Cm * Cs by positivity)
        have h2 := mul_le_mul_of_nonneg_right hCm_CC hB2_nn
        have h3 : (0 : ℝ) ≤ 99 * (Cm * Cs) * B2 := by positivity
        linarith only [hScale_R, h1, h2, h3,
          show 100 * Cm * Cs * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) = 100 * Cm * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring,
          show 100 * (Cm * Cs) * (A5 + B2) = 100 * Cm * Cs * A5 + (Cm * Cs) * B2 + 99 * (Cm * Cs) * B2 by ring]
      have hgs_CC : (gapStreamBits gs : ℝ) ≤ 4 * (Cm * Cs) * (A5 + B2) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_1 (show 0 ≤ 4 * Cs by linarith only [hCs1])
        have h2 := mul_le_mul_of_nonneg_right hCs_CC hA5_nn
        have h3 : (0 : ℝ) ≤ 4 * (Cm * Cs) * B2 := by positivity
        linarith only [hgs_bits, h1, h2, h3,
          show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring,
          show 4 * (Cm * Cs) * (A5 + B2) = 4 * (Cm * Cs * A5) + 4 * (Cm * Cs) * B2 by ring]
      have hsc_a_CC : (sc.length : ℝ) * (2 * ((natEnc a).length : ℝ) + 1) ≤ 28 * (Cm * Cs) * (A5 + B2) := by
        have h1 := mul_le_mul_of_nonneg_right hCs_CC hA5_nn
        have h2 : (0 : ℝ) ≤ 28 * (Cm * Cs) * B2 := by positivity
        linarith only [hsc_a, h1, h2, show 28 * (Cm * Cs) * (A5 + B2) = 28 * (Cm * Cs * A5) + 28 * (Cm * Cs) * B2 by ring]
      have hsc_b_CC : (gapStreamBits sc : ℝ) ≤ 4 * (Cm * Cs) * (A5 + B2) := by
        have h1 := mul_le_mul_of_nonneg_right hCs_CC hA5_nn
        have h2 := le_mul_of_one_le_left hB2_nn hCmCs1
        have h3 : (0 : ℝ) ≤ 3 * (Cm * Cs) * B2 := by positivity
        linarith only [hsc_bits_R, h1, h2, h3, show 4 * (Cm * Cs) * (A5 + B2) = 4 * (Cm * Cs * A5) + (Cm * Cs) * B2 + 3 * (Cm * Cs) * B2 by ring]
      have hB2_CC : B2 ≤ (Cm * Cs) * (A5 + B2) := le_trans (le_add_of_nonneg_left hA5_nn) (le_mul_of_one_le_left hAB_nn hCmCs1)
      have hCC_nn : 0 ≤ (Cm * Cs) * (A5 + B2) := by positivity
      push_cast at hLsq ⊢
      linarith only [hLsq, hgs_CC, h1_N, hScale_CC, hsc_a_CC, hsc_b_CC, hB2_CC, hCC_nn,
        show 10 ^ 22 * (Cm * Cs) * (A5 + B2) = 10 ^ 22 * ((Cm * Cs) * (A5 + B2)) by ring,
        show 100 * (Cm * Cs) * (A5 + B2) = 100 * ((Cm * Cs) * (A5 + B2)) by ring,
        show 28 * (Cm * Cs) * (A5 + B2) = 28 * ((Cm * Cs) * (A5 + B2)) by ring,
        show 4 * (Cm * Cs) * (A5 + B2) = 4 * ((Cm * Cs) * (A5 + B2)) by ring]
    have hMisc : (((paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
        4 * (L / p.W1) * p.B1 + (natListEnc gs).length + (natListEnc E).length + 1 + thm1WorkW p ^ 2 : ℕ) : ℝ) ≤
        10 ^ 9 * (Cs + (Cp : ℝ) + 1) * (A5 + B2) := by
      have hgs_enc : ((natListEnc gs).length : ℝ) = 2 * (gapStreamBits gs : ℝ) := by exact_mod_cast natListEnc_length_eq gs
      have hE_enc : ((natListEnc E).length : ℝ) = 2 * (gapStreamBits E : ℝ) := by exact_mod_cast natListEnc_length_eq E
      have hX_le : ((natEnc X).length : ℝ) ≤ 4000 * l1 := le_trans (by exact_mod_cast le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLW) hW_hi
      have hL_le : ((natEnc L).length : ℝ) ≤ 4000 * l1 := le_trans (by exact_mod_cast le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLW) hW_hi
      have ha_le : ((natEnc a).length : ℝ) ≤ 4000 * l1 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        linarith only [ha_bits, hl2_l1, hl1]
      have hWsq : (thm1WorkW p : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * B2 := by
        have h1 : (thm1WorkW p : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [hW_hi, hl1]
        linarith only [h1, hl1_2_N]
      have hPar_N : ((paramsEnc p).length : ℝ) ≤ ((Cp : ℝ) + 1) * B2 := by
        have h1 : 4 * l1 + 1 ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hm := mul_le_mul_of_nonneg_left (le_trans h1 hl1_2_N) (show 0 ≤ (Cp : ℝ) + 1 by linarith)
        linarith only [hPar_le, hm]
      have h4T : 4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) ≤ 4 * (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) := by
        push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) (L / p.W1), Nat.cast_nonneg (α := ℝ) p.B1]
      have hl1_N : 4000 * l1 ≤ B2 := by
        have h1 : 4000 * l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
        linarith only [h1, hl1_2_N]
      have hPar_S : ((paramsEnc p).length : ℝ) ≤ (Cs + (Cp : ℝ) + 1) * (A5 + B2) :=
        le_trans hPar_N (mul_le_mul (by linarith only [hCs1]) (le_add_of_nonneg_left hA5_nn) hB2_nn (by linarith only [hS1]))
      have hB2_S : B2 ≤ (Cs + (Cp : ℝ) + 1) * (A5 + B2) := le_trans (le_add_of_nonneg_left hA5_nn) (le_mul_of_one_le_left hAB_nn hS1)
      have hAB_S : A5 + B2 ≤ (Cs + (Cp : ℝ) + 1) * (A5 + B2) := le_mul_of_one_le_left hAB_nn hS1
      have hCsA_S : Cs * A5 ≤ (Cs + (Cp : ℝ) + 1) * (A5 + B2) :=
        mul_le_mul (by linarith only [hCp_nn]) (le_add_of_nonneg_right hB2_nn) hA5_nn (by linarith only [hS1])
      have hgs_S : (gapStreamBits gs : ℝ) ≤ 4 * ((Cs + (Cp : ℝ) + 1) * (A5 + B2)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_1 (show 0 ≤ 4 * Cs by linarith only [hCs1])
        linarith only [hgs_bits, h1, hCsA_S,
          show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hE_S : (gapStreamBits E : ℝ) ≤ 41 * ((Cs + (Cp : ℝ) + 1) * (A5 + B2)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_1 (show 0 ≤ 40 * Cs by linarith only [hCs1])
        linarith only [hE_bits_R, h1, hCsA_S, hB2_S,
          show 40 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 40 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hS_nn : 0 ≤ (Cs + (Cp : ℝ) + 1) * (A5 + B2) := by positivity
      push_cast at h4T hTapeB1 ⊢
      linarith only [hPar_S, hX_le, hL_le, ha_le, hl1_N, h4T, hTapeB1, hgs_enc, hgs_S, hE_enc, hE_S,
        h1_N, hWsq, hB2_S, hAB_S, hS_nn, hA5_nn, hB2_nn,
        show 10 ^ 9 * (Cs + (Cp : ℝ) + 1) * (A5 + B2) = 10 ^ 9 * ((Cs + (Cp : ℝ) + 1) * (A5 + B2)) by ring]
    unfold recExXorUpperT; dsimp only [E]
    push_cast at hTapeB1 hTermE hMisc ⊢
    have hF_nn : 0 ≤ Fac * (A5 + B2) := by positivity
    have hErT' : (extractRunTimeBound M a X (X + L) gs : ℝ) ≤ 10 ^ 22 * (Fac * (A5 + B2)) :=
      le_trans hErT (by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCmCs_F (by norm_num : (0 : ℝ) ≤ 10 ^ 22)) hAB_nn
        linarith only [hm, show 10 ^ 22 * Fac * (A5 + B2) = 10 ^ 22 * (Fac * (A5 + B2)) by ring])
    have hTape' : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) ≤ 10 ^ 8 * (Fac * (A5 + B2)) :=
      le_trans hTapeB1 (by
        have h1 : A5 + B2 ≤ Fac * (A5 + B2) := le_mul_of_one_le_left hAB_nn hFac1
        linarith only [h1, hA5_nn, hB2_nn])
    have hEsq' : (gapStreamSqBits E : ℝ) ≤ 2 * 10 ^ 5 * (Fac * (A5 + B2)) := by
      have h1 := mul_le_mul_of_nonneg_left hL2_2 (show 0 ≤ 10 ^ 5 * Cs by linarith only [hCs1])
      have h2 := mul_le_mul hCs_F (le_add_of_nonneg_right hB2_nn) hA5_nn (by linarith only [hFac1])
      have h3 : B2 ≤ Fac * (A5 + B2) := le_trans (le_add_of_nonneg_left hA5_nn) (le_mul_of_one_le_left hAB_nn hFac1)
      linarith only [hE_sq_R, h1, h2, h3, hF_nn,
        show 10 ^ 5 * Cs * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) = 10 ^ 5 * Cs * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring,
        show 10 ^ 5 * Cs * A5 = 10 ^ 5 * (Cs * A5) by ring]
    have hEBW' : (gapStreamBits E : ℝ) * (thm1WorkWs p : ℝ) ≤ 2100 * (Fac * (A5 + B2)) :=
      le_trans hEB_Ws (by
        have h1 := mul_le_mul hCs_F (le_add_of_nonneg_right hB2_nn) hA5_nn (by linarith only [hFac1])
        linarith only [h1, show 2100 * Cs * A5 = 2100 * (Cs * A5) by ring])
    have hTermE' : ((E.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) * (thm1WorkWs p : ℝ) ^ 3 ≤ 2 * 10 ^ 10 * (Fac * (A5 + B2)) := by
      have h1 := mul_le_mul hCs_F (le_add_of_nonneg_right hB2_nn) hA5_nn (by linarith only [hFac1])
      have h2 : B2 ≤ Fac * (A5 + B2) := le_trans (le_add_of_nonneg_left hA5_nn) (le_mul_of_one_le_left hAB_nn hFac1)
      linarith only [hTermE, h1, h2, hF_nn, show 10 ^ 10 * Cs * A5 = 10 ^ 10 * (Cs * A5) by ring]
    have hMisc' : ((paramsEnc p).length : ℝ) + ((natEnc X).length : ℝ) + ((natEnc L).length : ℝ) + ((natEnc a).length : ℝ) +
        4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) + ((natListEnc gs).length : ℝ) + ((natListEnc E).length : ℝ) + 1 + (thm1WorkW p : ℝ) ^ 2 ≤
        10 ^ 9 * (Fac * (A5 + B2)) :=
      le_trans hMisc (by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_F (by norm_num : (0 : ℝ) ≤ 10 ^ 9)) hAB_nn
        linarith only [hm, show 10 ^ 9 * Fac * (A5 + B2) = 10 ^ 9 * (Fac * (A5 + B2)) by ring])
    dsimp only [C]
    linarith only [hErT', hTape', hEsq', hEBW', hTermE', hMisc', hF_nn,
      show 10 ^ 24 * Cm * Mp * (Cs + (Cp : ℝ) + 1) * (A5 + B2) = 10 ^ 24 * (Fac * (A5 + B2)) by dsimp only [Fac]; ring]
  · -- Space bound for `recExXorUpperS`
    set A2 := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)
    set B2 := (N : ℝ) / l1 ^ 2
    have hA2_nn : 0 ≤ A2 := by positivity
    have hB2_nn : 0 ≤ B2 := by positivity
    have hAB_nn : 0 ≤ A2 + B2 := add_nonneg hA2_nn hB2_nn
    have hL2_12 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ A2 := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
      linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = A2 by dsimp only [A2]; ring]
    have hTapeB1 : (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤ 10 ^ 8 * A2 + 10 ^ 5 * B2 := by
      have hm := mul_le_mul (show ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 8000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hL_W1_K])
        (show (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 by nlinarith only [hB1_hi, hl2]) (by positivity) (by positivity)
      have hl2_2_N : l2 ^ 2 ≤ B2 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        exact le_trans (pow_le_pow_left₀ hl2_pos.le hl2_l1 2) (hPoly_tiny 2 (by decide))
      push_cast
      have hr : (8000 * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (10001 * l2 ^ 2) = 80008000 * A2 + 10001 * l2 ^ 2 := by dsimp only [A2]; ring
      linarith only [hm, hr, hl2_2_N, hA2_nn, hB2_nn]
    have hEB1 : (((E.length + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤ 10 ^ 5 * Cs * A2 + 10 ^ 5 * B2 := by
      have hm := mul_le_mul (show (E.length : ℝ) + 1 ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 1 by linarith only [hE_len_R])
        (show (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 by nlinarith only [hB1_hi, hl2]) (by positivity) (by positivity)
      have hl2_2_N : l2 ^ 2 ≤ B2 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        exact le_trans (pow_le_pow_left₀ hl2_pos.le hl2_l1 2) (hPoly_tiny 2 (by decide))
      push_cast
      have hr : (4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) + 1) * (10001 * l2 ^ 2) = 40004 * Cs * A2 + 10001 * l2 ^ 2 := by dsimp only [A2]; ring
      have hnn1 : 0 ≤ Cs * A2 := by positivity
      linarith only [hm, hr, hl2_2_N, hnn1, hB2_nn]
    have hB1Ws : (((p.B1 + 1) * thm1WorkWs p : ℕ) : ℝ) ≤ 10 ^ 6 * B2 := by
      have hm := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 by nlinarith only [hB1_hi, hl2]) hWs_hi (Nat.cast_nonneg _) (by positivity)
      have hl2_3 : l2 ^ 3 ≤ B2 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        exact le_trans (pow_le_pow_left₀ hl2_pos.le hl2_l1 3) (hPoly_tiny 3 (by decide))
      push_cast; linarith only [hm, hl2_3, show 10001 * l2 ^ 2 * (50 * l2) = 500050 * l2 ^ 3 by ring,
        show (0 : ℝ) ≤ 499950 * B2 by positivity]
    have hErS : (extractRunSpaceBound M a X (X + L) gs : ℝ) ≤ 10 ^ 12 * (Cm * Mp * Cs) * (A2 + B2) := by
      unfold extractRunSpaceBound; dsimp only
      have hmaxB : maxBitLen sc ≤ thm1WorkW p :=
        maxBitLen_le_of_forall fun x hx => le_trans (natEnc_length_mono (hsc_elem_le x hx)) hXLW
      have hW_le : 2 * (natEnc a).length + maxBitLen sc ≤ 3 * thm1WorkW p := by clear * - hmaxB haW; omega
      have hMs : (mulSpaceBound M (2 * (natEnc a).length + maxBitLen sc) : ℝ) ≤ 10 ^ 8 * (Cm * Mp) * B2 := by
        have h1 : mulSpaceBound M (2 * (natEnc a).length + maxBitLen sc) ≤
            mulTimeBound M (3 * thm1WorkW p) * maxPushCount M.tm + 42 * thm1WorkW p + 200 := by
          unfold mulSpaceBound
          have hmt := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M hW_le)
          omega
        have hmt : (mulTimeBound M (3 * thm1WorkW p) : ℝ) ≤ 10 ^ 7 * Cm * l1 ^ 2 := by
          have ha := hCm_all (3 * thm1WorkW p)
          have hb : ((3 * thm1WorkW p : ℕ) : ℝ) + 1 ≤ 12001 * l1 := by push_cast; linarith
          have hc : Real.log (((3 * thm1WorkW p : ℕ) : ℝ) + 2) + 1 ≤ 2 * l1 := by
            have h1' : ((3 * thm1WorkW p : ℕ) : ℝ) + 2 ≤ l1 ^ 2 := by push_cast; nlinarith only [hW_hi, hl1]
            have hpos' : (0 : ℝ) < ((3 * thm1WorkW p : ℕ) : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (3 * thm1WorkW p)]
            have h2' := Real.log_le_log hpos' h1'
            rw [Real.log_pow] at h2'; push_cast at h2' ⊢
            have h3' : Real.log l1 ≤ l1 - 1 := Real.log_le_sub_one_of_pos hl1_pos
            linarith only [h2', h3', hl1]
          have hc_nn : 0 ≤ Real.log (((3 * thm1WorkW p : ℕ) : ℝ) + 2) + 1 := by
            have hge1 : (1 : ℝ) ≤ ((3 * thm1WorkW p : ℕ) : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (3 * thm1WorkW p)]
            linarith [Real.log_nonneg hge1]
          have hm := mul_le_mul_of_nonneg_left (mul_le_mul hb hc hc_nn (by positivity)) (by linarith : 0 ≤ Cm)
          linarith only [ha, hm, show Cm * (12001 * l1 * (2 * l1)) = 24002 * Cm * l1 ^ 2 by ring,
            show (0 : ℝ) ≤ (10 ^ 7 - 24002) * Cm * l1 ^ 2 by positivity]
        have h1R : (mulSpaceBound M (2 * (natEnc a).length + maxBitLen sc) : ℝ) ≤
            (mulTimeBound M (3 * thm1WorkW p) : ℝ) * Mp + 42 * (thm1WorkW p : ℝ) + 200 := by
          have h2 : (mulSpaceBound M (2 * (natEnc a).length + maxBitLen sc) : ℝ) ≤
              (mulTimeBound M (3 * thm1WorkW p) : ℝ) * (maxPushCount M.tm : ℝ) + 42 * (thm1WorkW p : ℝ) + 200 := by
            exact_mod_cast h1
          have h3 := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (maxPushCount M.tm : ℝ)) (Nat.cast_nonneg (mulTimeBound M (3 * thm1WorkW p)))
          linarith only [h2, h3]
        have hW_tiny : 42 * (thm1WorkW p : ℝ) + 200 ≤ 10 * l1 ^ 2 := by nlinarith only [hW_hi, hl1]
        have hm := mul_le_mul_of_nonneg_right hmt (show 0 ≤ Mp by linarith)
        have hm2 := mul_le_mul_of_nonneg_left hl1_2_N (show 0 ≤ 10 ^ 7 * Cm * Mp by positivity)
        have hB2_CM : B2 ≤ (Cm * Mp) * B2 := le_mul_of_one_le_left hB2_nn hCM1
        have hCMB_nn : 0 ≤ (Cm * Mp) * B2 := by positivity
        linarith only [h1R, hm, hm2, hW_tiny, hl1_2_N, hB2_CM, hCMB_nn,
          show 10 ^ 7 * Cm * l1 ^ 2 * Mp = 10 ^ 7 * Cm * Mp * l1 ^ 2 by ring,
          show 10 ^ 7 * Cm * Mp * B2 = 10 ^ 7 * ((Cm * Mp) * B2) by ring,
          show 10 ^ 8 * (Cm * Mp) * B2 = 10 ^ 8 * ((Cm * Mp) * B2) by ring]
      have hsc_len_R : (sc.length : ℝ) ≤ 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) := le_trans (by exact_mod_cast hsc_len) hgs_len
      have hsc_bits_R : (gapStreamBits sc : ℝ) ≤ 4 * Cs * A2 + B2 := by
        have h1 : (gapStreamBits sc : ℝ) ≤ (gapStreamBits gs : ℝ) + ((thm1WorkW p : ℝ) + 1) := by exact_mod_cast le_trans hsc_bits (by omega)
        have hW_t : (thm1WorkW p : ℝ) + 1 ≤ B2 := by
          have h2 : (thm1WorkW p : ℝ) + 1 ≤ l1 ^ 2 := by nlinarith only [hW_hi, hl1]
          linarith only [h2, hl1_2_N]
        have hgsA := mul_le_mul_of_nonneg_left hL2_12 (show 0 ≤ 4 * Cs by linarith only [hCs1])
        linarith only [h1, hgs_bits, hgsA, hW_t,
          show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hsc_a : (sc.length : ℝ) * (2 * ((natEnc a).length : ℝ) + 1) ≤ 28 * Cs * A2 := by
        have hm := mul_le_mul hsc_len_R (show 2 * ((natEnc a).length : ℝ) + 1 ≤ 7 * l2 by linarith only [ha_bits, hl2])
          (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hL2_12 (by linarith : 0 ≤ 28 * Cs)
        linarith only [hm, h2, show 4 * Cs * (N : ℝ) / ((p.K : ℝ) * l1) * (7 * l2) = 28 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) by ring]
      have hLbit_N : (((natEnc a).length + (natEnc X).length + (natEnc (X + L)).length + 1 : ℕ) : ℝ) ≤ B2 := by
        have h1 : 10 ^ 4 * l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
        linarith only [hLbit_le, h1, hl1_2_N]
      have hW_N : ((2 * (natEnc a).length + maxBitLen sc : ℕ) : ℝ) ≤ B2 := by
        have h1 : ((2 * (natEnc a).length + maxBitLen sc : ℕ) : ℝ) ≤ 3 * (thm1WorkW p : ℝ) := by exact_mod_cast hW_le
        have h2 : 3 * (thm1WorkW p : ℝ) ≤ l1 ^ 2 := by nlinarith only [hW_hi, hl1]
        linarith only [h1, h2, hl1_2_N]
      have hCMCs1 : (1 : ℝ) ≤ Cm * Mp * Cs := one_le_mul_of_one_le_of_one_le hCM1 hCs1
      have hB2_T : B2 ≤ (Cm * Mp * Cs) * (A2 + B2) := le_trans (le_add_of_nonneg_left hA2_nn) (le_mul_of_one_le_left hAB_nn hCMCs1)
      have hCsA_T : Cs * A2 ≤ (Cm * Mp * Cs) * (A2 + B2) :=
        mul_le_mul (le_mul_of_one_le_left (by linarith only [hCs1]) hCM1) (le_add_of_nonneg_right hB2_nn) hA2_nn (by positivity)
      have hMs_T : (mulSpaceBound M (2 * (natEnc a).length + maxBitLen sc) : ℝ) ≤ 10 ^ 8 * ((Cm * Mp * Cs) * (A2 + B2)) := by
        have h1 := mul_le_mul (le_mul_of_one_le_right (by positivity : 0 ≤ Cm * Mp) hCs1) (le_add_of_nonneg_left hA2_nn) hB2_nn (by positivity)
        linarith only [hMs, h1, show 10 ^ 8 * (Cm * Mp) * B2 = 10 ^ 8 * ((Cm * Mp) * B2) by ring]
      have hgs_T : (gapStreamBits gs : ℝ) ≤ 4 * ((Cm * Mp * Cs) * (A2 + B2)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_12 (show 0 ≤ 4 * Cs by linarith only [hCs1])
        linarith only [hgs_bits, h1, hCsA_T,
          show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hT_nn : 0 ≤ (Cm * Mp * Cs) * (A2 + B2) := by positivity
      push_cast at hLbit_N hW_N ⊢
      linarith only [hLbit_N, hgs_T, h1_N, hMs_T, hsc_a, hsc_bits_R, hW_N, hB2_T, hCsA_T, hT_nn,
        show 10 ^ 12 * (Cm * Mp * Cs) * (A2 + B2) = 10 ^ 12 * ((Cm * Mp * Cs) * (A2 + B2)) by ring]
    have hMiscS : (((paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
        4 * (L / p.W1) * p.B1 + (natListEnc gs).length + (natListEnc E).length + 1 + thm1WorkW p : ℕ) : ℝ) ≤
        10 ^ 9 * (Cs + (Cp : ℝ) + 1) * (A2 + B2) := by
      have hgs_enc : ((natListEnc gs).length : ℝ) = 2 * (gapStreamBits gs : ℝ) := by exact_mod_cast natListEnc_length_eq gs
      have hE_enc : ((natListEnc E).length : ℝ) = 2 * (gapStreamBits E : ℝ) := by exact_mod_cast natListEnc_length_eq E
      have hX_le : ((natEnc X).length : ℝ) ≤ 4000 * l1 := le_trans (by exact_mod_cast le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLW) hW_hi
      have hL_le : ((natEnc L).length : ℝ) ≤ 4000 * l1 := le_trans (by exact_mod_cast le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLW) hW_hi
      have ha_le : ((natEnc a).length : ℝ) ≤ 4000 * l1 := by
        have hl2_l1 : l2 ≤ l1 := by linarith [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl]
        linarith only [ha_bits, hl2_l1, hl1]
      have hPar_N : ((paramsEnc p).length : ℝ) ≤ ((Cp : ℝ) + 1) * B2 := by
        have h1 : 4 * l1 + 1 ≤ l1 ^ 2 := by nlinarith only [hl1]
        have hm := mul_le_mul_of_nonneg_left (le_trans h1 hl1_2_N) (show 0 ≤ (Cp : ℝ) + 1 by linarith)
        linarith only [hPar_le, hm]
      have h4T : 4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) ≤ 4 * (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) := by
        push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) (L / p.W1), Nat.cast_nonneg (α := ℝ) p.B1]
      have hl1_N : 4000 * l1 ≤ B2 := by
        have h1 : 4000 * l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
        linarith only [h1, hl1_2_N]
      have hPar_S : ((paramsEnc p).length : ℝ) ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) :=
        le_trans hPar_N (mul_le_mul (by linarith only [hCs1]) (le_add_of_nonneg_left hA2_nn) hB2_nn (by linarith only [hS1]))
      have hB2_S : B2 ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) := le_trans (le_add_of_nonneg_left hA2_nn) (le_mul_of_one_le_left hAB_nn hS1)
      have hAB_S : A2 + B2 ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) := le_mul_of_one_le_left hAB_nn hS1
      have hCsA_S : Cs * A2 ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) :=
        mul_le_mul (by linarith only [hCp_nn]) (le_add_of_nonneg_right hB2_nn) hA2_nn (by linarith only [hS1])
      have hgs_S : (gapStreamBits gs : ℝ) ≤ 4 * ((Cs + (Cp : ℝ) + 1) * (A2 + B2)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_12 (show 0 ≤ 4 * Cs by linarith only [hCs1])
        linarith only [hgs_bits, h1, hCsA_S,
          show 4 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 4 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hE_S : (gapStreamBits E : ℝ) ≤ 41 * ((Cs + (Cp : ℝ) + 1) * (A2 + B2)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2_12 (show 0 ≤ 40 * Cs by linarith only [hCs1])
        linarith only [hE_bits_R, h1, hCsA_S, hB2_S,
          show 40 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 40 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
      have hS_nn : 0 ≤ (Cs + (Cp : ℝ) + 1) * (A2 + B2) := by positivity
      push_cast at h4T hTapeB1 ⊢
      linarith only [hPar_S, hX_le, hL_le, ha_le, hl1_N, hW_hi, h4T, hTapeB1, hgs_enc, hgs_S,
        hE_enc, hE_S, h1_N, hB2_S, hAB_S, hS_nn, hA2_nn, hB2_nn,
        show 10 ^ 9 * (Cs + (Cp : ℝ) + 1) * (A2 + B2) = 10 ^ 9 * ((Cs + (Cp : ℝ) + 1) * (A2 + B2)) by ring]
    unfold recExXorUpperS; dsimp only [E]
    push_cast at hTapeB1 hEB1 hB1Ws hMiscS ⊢
    have hF_nn : 0 ≤ Fac * (A2 + B2) := by positivity
    have hErS' : (extractRunSpaceBound M a X (X + L) gs : ℝ) ≤ 10 ^ 12 * (Fac * (A2 + B2)) :=
      le_trans hErS (by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCMCs_F (by norm_num : (0 : ℝ) ≤ 10 ^ 12)) hAB_nn
        linarith only [hm, show 10 ^ 12 * Fac * (A2 + B2) = 10 ^ 12 * (Fac * (A2 + B2)) by ring])
    have hTape' : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) ≤ 10 ^ 8 * (Fac * (A2 + B2)) :=
      le_trans hTapeB1 (by
        have h1 : A2 + B2 ≤ Fac * (A2 + B2) := le_mul_of_one_le_left hAB_nn hFac1
        linarith only [h1, hA2_nn, hB2_nn])
    have hEB' : (gapStreamBits E : ℝ) ≤ 41 * (Fac * (A2 + B2)) := by
      have h1 := mul_le_mul_of_nonneg_left hL2_12 (show 0 ≤ 40 * Cs by linarith only [hCs1])
      have h2 := mul_le_mul hCs_F (le_add_of_nonneg_right hB2_nn) hA2_nn (by linarith only [hFac1])
      have h3 : B2 ≤ Fac * (A2 + B2) := le_trans (le_add_of_nonneg_left hA2_nn) (le_mul_of_one_le_left hAB_nn hFac1)
      linarith only [hE_bits_R, h1, h2, h3,
        show 40 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 40 * Cs * (N : ℝ) * l2 / ((p.K : ℝ) * l1) by ring]
    have hEB1' : ((E.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) ≤ 2 * 10 ^ 5 * (Fac * (A2 + B2)) := by
      have h1 := mul_le_mul hCs_F (le_add_of_nonneg_right hB2_nn) hA2_nn (by linarith only [hFac1])
      have h2 : B2 ≤ Fac * (A2 + B2) := le_trans (le_add_of_nonneg_left hA2_nn) (le_mul_of_one_le_left hAB_nn hFac1)
      linarith only [hEB1, h1, h2, show 10 ^ 5 * Cs * A2 = 10 ^ 5 * (Cs * A2) by ring]
    have hB1Ws' : ((p.B1 : ℝ) + 1) * (thm1WorkWs p : ℝ) ≤ 10 ^ 6 * (Fac * (A2 + B2)) :=
      le_trans hB1Ws (by
        have h1 : B2 ≤ Fac * (A2 + B2) := le_trans (le_add_of_nonneg_left hA2_nn) (le_mul_of_one_le_left hAB_nn hFac1)
        linarith only [h1])
    have hMiscS' : ((paramsEnc p).length : ℝ) + ((natEnc X).length : ℝ) + ((natEnc L).length : ℝ) + ((natEnc a).length : ℝ) +
        4 * ((L / p.W1 : ℕ) : ℝ) * (p.B1 : ℝ) + ((natListEnc gs).length : ℝ) + ((natListEnc E).length : ℝ) + 1 + (thm1WorkW p : ℝ) ≤
        10 ^ 9 * (Fac * (A2 + B2)) :=
      le_trans hMiscS (by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_F (by norm_num : (0 : ℝ) ≤ 10 ^ 9)) hAB_nn
        linarith only [hm, show 10 ^ 9 * Fac * (A2 + B2) = 10 ^ 9 * (Fac * (A2 + B2)) by ring])
    dsimp only [C]
    linarith only [hErS', hTape', hEB', hEB1', hB1Ws', hMiscS', hF_nn,
      show 10 ^ 24 * Cm * Mp * (Cs + (Cp : ℝ) + 1) * (A2 + B2) = 10 ^ 24 * (Fac * (A2 + B2)) by dsimp only [Fac]; ring]

end Thm1AsympA

end PrimeFinTM2.TM2.Main
