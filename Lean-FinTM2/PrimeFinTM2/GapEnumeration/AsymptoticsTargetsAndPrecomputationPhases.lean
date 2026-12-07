import PrimeFinTM2.GapEnumeration.DerivedParametersAndPreconditions
import PrimeFinTM2.GapEnumeration.StreamOutputBridges
import PrimeFinTM2.PrimeCounting.BatchPrimeCounting
import PrimeFinTM2.CompressedConvolution.Generators.HigherPowerTriples
import PrimeFinTM2.CompressedConvolution.OddSquarePrimeIndicator
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength

/-!
# Theorem 2: Target Envelopes, Parameter Bounds, and the Precomputation Phases

Establishes the real-analytic `=O[atTop]` machinery for Theorem 2 and the bounds of batch prime
counting, higher-power triple generation and the small-prime sieve:
1. **Bit-length worst-case `Finset.range (2^k)` sup transfer**:
   - `isBigO_sup_range_two_pow_gapTime`: lifts any `∀ ε > 0, f =O thm2TimeTarget ε` bound on `ℕ`
     to `((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup f : ℝ) =O thm2TimeTarget ε`.
   - `isBigO_sup_range_two_pow_thm2Space`: lifts any `g =O thm2SpaceTarget` bound on `ℕ` to
     `((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup g : ℝ) =O thm2SpaceTarget`.
2. **Multiplier envelope & comparison lemmas**:
   - `mulTimeBound_global_bounds`: global `k * (log k)^(1 - κ)` and linear-log `K * (k + 1)`
     envelopes from `mulInTime_gives_mulTimeBound`.
   - `isBigO_N_div_polyLog_gapTime`, `isBigO_N_div_polyLog_thm2Space`,
     `isBigO_N_rpow_polyLog_div_logSq`, `isBigO_N_div_logSq_gapTime`, `isBigO_N_div_logSq_thm2Space`,
     `isBigO_rhoW1_polyLog_gapTime`.
   - `eventually_thm2Params_basic`: unified eventual bounds on `computeSieveParams N` and derived
     Theorem 2 parameters (`thm2BatchT`, `thm2SmallCutoffN0`, `thm2OuterConvParams`,
     `thm2NearConvParams`, `thm2WorkW`, `cpJ`, `rho(W₃)/W₃`, `W₂.divisors.card`).
3. **Batch prime counting, higher-power triples, small-prime sieve**:
   - `thm2_batchPrimeCount_isBigO`
   - `thm2_higherPower_and_smallSieve_isBigO`
-/

open Turing Computability Asymptotics Filter Real
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.PrimeCounting

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Target Envelopes & `Finset.range (2 ^ k)` Sup Transfer -/

/-- Theorem 2 worst-case time envelope at slack `ε > 0`. -/
noncomputable def thm2TimeTarget (ε : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * Real.exp (-((Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ)))

/-- Theorem 2 working-space envelope `N * log₂ N / log₁ N`. -/
noncomputable def thm2SpaceTarget (N : ℕ) : ℝ :=
  (N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ)

/-- Elementary monotonicity of `x ↦ x * exp(-c * log2 x / log3 x)` for `c ≤ 1` and `x ≥ exp(exp(e))`. -/
lemma thm2TimeFn_mono {c x y : ℝ} (hc : c ≤ 1) (hx : Real.exp (Real.exp (Real.exp 1)) ≤ x)
    (hxy : x ≤ y) :
    x * Real.exp (-(c * log2 x / log3 x)) ≤ y * Real.exp (-(c * log2 y / log3 y)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have h1x : Real.exp (Real.exp 1) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have h1x_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) h1x
  have h2x : Real.exp 1 ≤ log2 x := by
    dsimp only [log2]; have := Real.log_le_log (Real.exp_pos _) h1x; rwa [Real.log_exp] at this
  have h2x_pos : 0 < log2 x := lt_of_lt_of_le (Real.exp_pos _) h2x
  have h3x : 1 ≤ log3 x := by
    dsimp only [log3]; have := Real.log_le_log (Real.exp_pos _) h2x; rwa [Real.log_exp] at this
  have h1le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have h1y_pos : 0 < Real.log y := lt_of_lt_of_le h1x_pos h1le
  have h2le : log2 x ≤ log2 y := Real.log_le_log h1x_pos h1le
  have h2y_pos : 0 < log2 y := lt_of_lt_of_le h2x_pos h2le
  have h3le : log3 x ≤ log3 y := Real.log_le_log h2x_pos h2le
  have h3x_pos : 0 < log3 x := by linarith
  have h3y_pos : 0 < log3 y := by linarith
  have hlog2_diff : log2 y - log2 x ≤ Real.log y - Real.log x := by
    have hlog1_ge1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)]) h1x
    have hsub : log2 y - log2 x = Real.log (Real.log y / Real.log x) := by
      dsimp only [log2]; rw [Real.log_div h1y_pos.ne' h1x_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos h1y_pos h1x_pos)
    have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
      field_simp [h1x_pos.ne']
    have h3 : (Real.log y - Real.log x) / Real.log x ≤ Real.log y - Real.log x :=
      div_le_self (by linarith) hlog1_ge1
    linarith
  have hq_diff : log2 y / log3 y - log2 x / log3 x ≤ Real.log y - Real.log x := by
    have h1 : log2 y / log3 y ≤ log2 y / log3 x :=
      div_le_div_of_nonneg_left h2y_pos.le h3x_pos h3le
    have h2 : log2 y / log3 x - log2 x / log3 x = (log2 y - log2 x) / log3 x := by ring
    have h3 : (log2 y - log2 x) / log3 x ≤ log2 y - log2 x :=
      div_le_self (by linarith) h3x
    linarith
  have hq_nn : 0 ≤ log2 y / log3 y - log2 x / log3 x := by
    -- `t ↦ t / log t` is increasing on `[e, ∞)` via `log(t2/t1) ≤ t2/t1 - 1`
    have h1 : Real.log (log2 y / log2 x) ≤ log2 y / log2 x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h2y_pos h2x_pos)
    have h2 : log3 y - log3 x = Real.log (log2 y / log2 x) :=
      (Real.log_div h2y_pos.ne' h2x_pos.ne').symm
    have h3 : log2 x * (log3 y - log3 x) ≤ (log2 y - log2 x) * log3 x := by
      have ha : log2 x * (log2 y / log2 x - 1) = log2 y - log2 x := by field_simp [h2x_pos.ne']
      have hb : log2 x * (log3 y - log3 x) ≤ log2 y - log2 x := by
        rw [h2]
        calc log2 x * Real.log (log2 y / log2 x)
            ≤ log2 x * (log2 y / log2 x - 1) := mul_le_mul_of_nonneg_left h1 h2x_pos.le
          _ = log2 y - log2 x := ha
      nlinarith
    have h4 : log2 x * log3 y ≤ log2 y * log3 x := by linarith
    have h5 : log2 x / log3 x ≤ log2 y / log3 y := by
      rw [div_le_div_iff₀ h3x_pos h3y_pos]; linarith
    linarith
  have hc_diff : c * (log2 y / log3 y - log2 x / log3 x) ≤ Real.log y - Real.log x := by
    calc c * (log2 y / log3 y - log2 x / log3 x)
        ≤ 1 * (log2 y / log3 y - log2 x / log3 x) := mul_le_mul_of_nonneg_right hc hq_nn
      _ = log2 y / log3 y - log2 x / log3 x := one_mul _
      _ ≤ Real.log y - Real.log x := hq_diff
  have hexp : Real.exp (Real.log x - c * log2 x / log3 x) ≤
      Real.exp (Real.log y - c * log2 y / log3 y) := by
    apply Real.exp_le_exp.mpr
    have hr1 : c * log2 y / log3 y - c * log2 x / log3 x = c * (log2 y / log3 y - log2 x / log3 x) := by ring
    linarith
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hy_pos] at hexp
  simpa only [div_eq_mul_inv, ← Real.exp_neg] using hexp

/-- Elementary monotonicity of `x ↦ x * log2 x / log1 x` for `x ≥ exp(exp 1)`. -/
lemma thm2SpaceFn_mono {x y : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) (hxy : x ≤ y) :
    x * log2 x / log1 x ≤ y * log2 y / log1 y := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have h1x : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
  have h1x_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) h1x
  have h1le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have h1y_pos : 0 < Real.log y := lt_of_lt_of_le h1x_pos h1le
  have h2x : 1 ≤ log2 x := by
    dsimp only [log2]; have := Real.log_le_log (Real.exp_pos _) h1x; rwa [Real.log_exp] at this
  have h2le : log2 x ≤ log2 y := Real.log_le_log h1x_pos h1le
  have hxdiv : x / Real.log x ≤ y / Real.log y := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    rw [Real.log_div hy_pos.ne' hx_pos.ne'] at h1
    have h2 : x * (Real.log y - Real.log x) ≤ (y - x) * Real.log x := by
      have ha : x * (y / x - 1) = y - x := by field_simp [hx_pos.ne']
      have hb : x * (Real.log y - Real.log x) ≤ y - x := by
        calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx_pos.le
          _ = y - x := ha
      have h1ge1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h1x
      nlinarith
    rw [div_le_div_iff₀ h1x_pos h1y_pos]; linarith
  dsimp only [log1]
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul hxdiv h2le (by linarith) (div_nonneg hy_pos.le h1y_pos.le)

private lemma tendsto_two_pow_atTop : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_of_lt Nat.lt_two_pow_self) tendsto_id

/-- Lift a pointwise `=O[atTop] thm2TimeTarget ε` bound (for every `ε > 0`) on `f : ℕ → ℕ` to the
bit-length worst-case sup `(Finset.range (2 ^ (encodingNatBool.encode N).length)).sup f`. -/
theorem isBigO_sup_range_two_pow_gapTime {f : ℕ → ℕ}
    (hf : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => (f N : ℝ)) =O[atTop] thm2TimeTarget ε) :
    ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => (((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup f : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ =>
          (N : ℝ) * Real.exp (-((Real.log 2 - ε) *
            Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))))) := by
  intro ε hε
  refine isBigO_bitlen_gapTime (T := fun k => (Finset.range (2 ^ k)).sup f) hε ?_
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨C₀, hC₀⟩ := (hf (ε / 2) hε2).bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K₀ : ℕ := max (max N₀ 3) (Nat.ceil (Real.exp (Real.exp (Real.exp 1))) + 1)
  set B₀ : ℕ := (Finset.range (K₀ + 1)).sup f
  have h2k_atTop : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_two_pow_atTop
  have hTarget_atTop : Tendsto (fun k : ℕ => thm2TimeTarget (ε / 2) (2 ^ k)) atTop atTop := by
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
      PrimeMTM.tendsto_sqrt_atTop.comp h2k_atTop
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [(tendsto_log1_atTop.comp h2k_atTop).eventually_gt_atTop 10,
                    (tendsto_log2_atTop.comp h2k_atTop).eventually_gt_atTop 10,
                    (tendsto_log3_atTop.comp h2k_atTop).eventually_gt_atTop 2] with k hl1 hl2 hl3
    dsimp only [Function.comp_apply, thm2TimeTarget] at hl1 hl2 hl3 ⊢
    set X : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hX_pos : 0 < X := by positivity
    have hl1' : 10 < Real.log X := hl1
    have h1 : (Real.log 2 - ε / 2) * log2 X / log3 X ≤ Real.log X / 2 := by
      have hlog2_le : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hc : Real.log 2 - ε / 2 ≤ 1 := by linarith
      have hq : log2 X / log3 X ≤ log2 X := div_le_self (by linarith) (by linarith)
      have hl2X : log2 X ≤ Real.log X / 2 := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < Real.log X) (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div (by linarith : Real.log X ≠ 0) (by norm_num)] at h
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        dsimp only [log2]; linarith
      have hq_nn : 0 ≤ log2 X / log3 X := div_nonneg (by linarith) (by linarith)
      have hrew : (Real.log 2 - ε / 2) * log2 X / log3 X = (Real.log 2 - ε / 2) * (log2 X / log3 X) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hc hq_nn
      linarith
    have hexp : Real.exp (-(Real.log X / 2)) ≤ Real.exp (-((Real.log 2 - ε / 2) * log2 X / log3 X)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq : Real.sqrt X = X * Real.exp (-(Real.log X / 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
      have hX_eq : X = Real.exp (Real.log X) := (Real.exp_log hX_pos).symm
      conv_rhs => arg 1; rw [hX_eq]
      rw [← Real.exp_add]
      congr 1; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hexp hX_pos.le
  refine IsBigO.of_bound (C + 1) ?_
  filter_upwards [tendsto_two_pow_atTop.eventually_ge_atTop K₀,
                  hTarget_atTop.eventually_gt_atTop (B₀ : ℝ)] with k hkK hbig
  have hT_pos : 0 < thm2TimeTarget (ε / 2) (2 ^ k) := by
    unfold thm2TimeTarget; positivity
  have hcast_eq : ((2 ^ k : ℕ) : ℝ) * Real.exp (-((Real.log 2 - ε / 2) *
      Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) / Real.log (Real.log (Real.log ((2 ^ k : ℕ) : ℝ))))) =
      thm2TimeTarget (ε / 2) (2 ^ k) := rfl
  rw [hcast_eq, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hT_pos.le]
  have hne : (Finset.range (2 ^ k)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.one_le_two_pow)⟩
  rcases Finset.exists_mem_eq_sup (Finset.range (2 ^ k)) hne f with ⟨n, hn, hEq⟩
  rw [hEq]
  have hn_lt : n < 2 ^ k := Finset.mem_range.mp hn
  by_cases hnK : n ≤ K₀
  · have hle : f n ≤ B₀ := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    have hleR : (f n : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hle
    nlinarith
  · push Not at hnK
    have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 3) (le_max_left _ _)) hnK.le
    have hOn := hN₀ n hnN0
    have hTn_pos : 0 < thm2TimeTarget (ε / 2) n := by
      unfold thm2TimeTarget
      have : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hTn_pos.le] at hOn
    have hx_ge : Real.exp (Real.exp (Real.exp 1)) ≤ (n : ℝ) := by
      have h1 : Real.exp (Real.exp (Real.exp 1)) ≤ (Nat.ceil (Real.exp (Real.exp (Real.exp 1))) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp (Real.exp (Real.exp 1))) ≤ n := by
        have := le_max_right (max N₀ 3) (Nat.ceil (Real.exp (Real.exp (Real.exp 1))) + 1)
        omega
      exact le_trans h1 (by exact_mod_cast h2)
    have hmono : thm2TimeTarget (ε / 2) n ≤ thm2TimeTarget (ε / 2) (2 ^ k) := by
      unfold thm2TimeTarget
      have hc : Real.log 2 - ε / 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact thm2TimeFn_mono hc hx_ge (by exact_mod_cast hn_lt.le)
    have hC0_le : C₀ ≤ C := le_max_left _ _
    calc (f n : ℝ) ≤ C₀ * thm2TimeTarget (ε / 2) n := hOn
      _ ≤ C * thm2TimeTarget (ε / 2) n := mul_le_mul_of_nonneg_right hC0_le hTn_pos.le
      _ ≤ C * thm2TimeTarget (ε / 2) (2 ^ k) := mul_le_mul_of_nonneg_left hmono hC_pos.le
      _ ≤ (C + 1) * thm2TimeTarget (ε / 2) (2 ^ k) := by nlinarith

/-- Lift a pointwise `=O[atTop] thm2SpaceTarget` bound on `g : ℕ → ℕ` to the bit-length
worst-case sup `(Finset.range (2 ^ (encodingNatBool.encode N).length)).sup g`. -/
theorem isBigO_sup_range_two_pow_thm2Space {g : ℕ → ℕ}
    (hg : (fun N : ℕ => (g N : ℝ)) =O[atTop] thm2SpaceTarget) :
    (fun N : ℕ => (((Finset.range (2 ^ (encodingNatBool.encode N).length)).sup g : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
  refine isBigO_bitlen_thm2Space (S := fun k => (Finset.range (2 ^ k)).sup g) ?_
  obtain ⟨C₀, hC₀⟩ := hg.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K₀ : ℕ := max (max N₀ 4) (Nat.ceil (Real.exp (Real.exp 1)) + 1)
  set B₀ : ℕ := (Finset.range (K₀ + 1)).sup g
  have h2k_atTop : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_two_pow_atTop
  have hTarget_atTop : Tendsto (fun k : ℕ => thm2SpaceTarget (2 ^ k)) atTop atTop := by
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
      PrimeMTM.tendsto_sqrt_atTop.comp h2k_atTop
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [(tendsto_log1_atTop.comp h2k_atTop).eventually_gt_atTop 10,
                    (tendsto_log2_atTop.comp h2k_atTop).eventually_gt_atTop 2] with k hl1 hl2
    dsimp only [Function.comp_apply, thm2SpaceTarget, log1, log2] at hl1 hl2 ⊢
    set X : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hX_pos : 0 < X := by positivity
    have hlog_le : Real.log X ≤ 2 * Real.sqrt X := PrimeFinTM2.NumberTheory.log_le_two_mul_sqrt hX_pos
    rw [le_div_iff₀ (by linarith : 0 < Real.log X)]
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    calc Real.sqrt X * Real.log X ≤ Real.sqrt X * (2 * Real.sqrt X) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
      _ = 2 * X := by nlinarith
      _ ≤ X * Real.log (Real.log X) := by nlinarith
  refine IsBigO.of_bound (C + 1) ?_
  filter_upwards [tendsto_two_pow_atTop.eventually_ge_atTop K₀,
                  hTarget_atTop.eventually_gt_atTop (B₀ : ℝ)] with k hkK hbig
  have h2k_ge : Real.exp (Real.exp 1) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have h1 : Real.exp (Real.exp 1) ≤ (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp (Real.exp 1)) ≤ 2 ^ k := by
      have hmax : Nat.ceil (Real.exp (Real.exp 1)) + 1 ≤ K₀ := le_max_right _ _
      omega
    exact le_trans h1 (by exact_mod_cast h2)
  have hT_pos : 0 < thm2SpaceTarget (2 ^ k) := by
    unfold thm2SpaceTarget log1 log2
    have h1 : Real.exp 1 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h2k_ge; rwa [Real.log_exp] at this
    have h2 : 1 ≤ Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h0 : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1
    positivity
  have hcast_eq : ((2 ^ k : ℕ) : ℝ) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) /
      Real.log ((2 ^ k : ℕ) : ℝ) = thm2SpaceTarget (2 ^ k) := rfl
  rw [hcast_eq, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hT_pos.le]
  have hne : (Finset.range (2 ^ k)).Nonempty := ⟨0, Finset.mem_range.mpr Nat.one_le_two_pow⟩
  rcases Finset.exists_mem_eq_sup (Finset.range (2 ^ k)) hne g with ⟨n, hn, hEq⟩
  rw [hEq]
  have hn_lt : n < 2 ^ k := Finset.mem_range.mp hn
  by_cases hnK : n ≤ K₀
  · have hle : g n ≤ B₀ := Finset.le_sup (f := g) (Finset.mem_range.mpr (by omega))
    have hleR : (g n : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hle
    nlinarith
  · push Not at hnK
    have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 4) (le_max_left _ _)) hnK.le
    have hOn := hN₀ n hnN0
    have hx_ge : Real.exp (Real.exp 1) ≤ (n : ℝ) := by
      have h1 : Real.exp (Real.exp 1) ≤ (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp (Real.exp 1)) ≤ n := by
        have := le_max_right (max N₀ 4) (Nat.ceil (Real.exp (Real.exp 1)) + 1); omega
      exact le_trans h1 (by exact_mod_cast h2)
    have hTn_pos : 0 < thm2SpaceTarget n := by
      unfold thm2SpaceTarget log1 log2
      have h1 : Real.exp 1 ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
      have h2 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
        have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      have h0 : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1
      have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx_ge
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hTn_pos.le] at hOn
    have hmono : thm2SpaceTarget n ≤ thm2SpaceTarget (2 ^ k) :=
      thm2SpaceFn_mono hx_ge (by exact_mod_cast hn_lt.le)
    have hC0_le : C₀ ≤ C := le_max_left _ _
    calc (g n : ℝ) ≤ C₀ * thm2SpaceTarget n := hOn
      _ ≤ C * thm2SpaceTarget n := mul_le_mul_of_nonneg_right hC0_le hTn_pos.le
      _ ≤ C * thm2SpaceTarget (2 ^ k) := mul_le_mul_of_nonneg_left hmono hC_pos.le
      _ ≤ (C + 1) * thm2SpaceTarget (2 ^ k) := by nlinarith

/-! ## Section 2: Multiplier Envelopes & Analytic Comparison Lemmas -/

/-- Global multiplier bounds from `hM : mulTimeBound M k =O k * (log k)^(1 - κ)`. -/
lemma mulTimeBound_global_bounds (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧
      (∀ k : ℕ, 3 ≤ k →
        (mulTimeBound M k : ℝ) ≤ Cm * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) ∧
      (∀ k : ℕ,
        (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1)) ∧
      (∀ W : ℕ, ∃ K : ℕ, (K : ℝ) ≤ Cm * (Real.log ((W : ℝ) + 2) + 2) ∧
        ∀ k ≤ W, mulTimeBound M k ≤ K * (k + 1)) := by
  obtain ⟨C₀, hC₀⟩ := hM.bound
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hC₀
  set K1 : ℕ := max K₀ 3
  set B1 : ℝ := (mulTimeBound M K1 : ℝ)
  set C1 : ℝ := max (max C₀ 1) (B1 + 1)
  have hC1_ge1 : 1 ≤ C1 := le_trans (le_max_right C₀ 1) (le_max_left _ _)
  have hC1_geC0 : C₀ ≤ C1 := le_trans (le_max_left C₀ 1) (le_max_left _ _)
  have hC1_geB1 : B1 + 1 ≤ C1 := le_max_right _ _
  set M1 : ℝ := (Real.log (K1 : ℝ)) ^ |1 - κ| + 1
  have hM1_ge1 : 1 ≤ M1 := by
    have hK1_ge3 : (3 : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast (le_max_right K₀ 3)
    have hlogK1 : 0 ≤ Real.log (K1 : ℝ) := Real.log_nonneg (by linarith)
    have : 0 ≤ (Real.log (K1 : ℝ)) ^ |1 - κ| := Real.rpow_nonneg hlogK1 _
    linarith
  set Cm : ℝ := 2 * C1 * M1 + 2
  have hCm_ge1 : 1 ≤ Cm := by nlinarith
  refine ⟨Cm, hCm_ge1, ?_, ?_, ?_⟩
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := by
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hkR)
      rw [Real.log_exp] at h1; linarith
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
    by_cases hkK : K1 ≤ k
    · have hkK0 : K₀ ≤ k := le_trans (le_max_left K₀ 3) hkK
      have hb := hK₀ k hkK0
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hb
      have hnn : 0 ≤ (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ) := by positivity
      have hC0_Cm : C₀ ≤ Cm := by nlinarith
      calc (mulTimeBound M k : ℝ) ≤ C₀ * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := hb
        _ ≤ Cm * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := mul_le_mul_of_nonneg_right hC0_Cm hnn
        _ = Cm * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ) := by ring
    · push Not at hkK
      have hle : mulTimeBound M k ≤ mulTimeBound M K1 :=
        Finset.sup_mono (Finset.range_mono (by omega))
      have hleR : (mulTimeBound M k : ℝ) ≤ B1 := by dsimp only [B1]; exact_mod_cast hle
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (K1 : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast hkK.le)
      have hrpow_ge : ((Real.log (K1 : ℝ)) ^ |1 - κ|)⁻¹ ≤ (Real.log (k : ℝ)) ^ (1 - κ) := by
        have h1 : (Real.log (k : ℝ)) ^ (-|1 - κ|) ≤ (Real.log (k : ℝ)) ^ (1 - κ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (neg_abs_le (1 - κ))
        have h2 : (Real.log (k : ℝ)) ^ |1 - κ| ≤ (Real.log (K1 : ℝ)) ^ |1 - κ| :=
          Real.rpow_le_rpow hlog_pos.le hlog_le (abs_nonneg _)
        have h3 : ((Real.log (K1 : ℝ)) ^ |1 - κ|)⁻¹ ≤ ((Real.log (k : ℝ)) ^ |1 - κ|)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) h2
        rw [← Real.rpow_neg hlog_pos.le] at h3
        exact le_trans h3 h1
      have hM1_mul : 1 ≤ M1 * (Real.log (k : ℝ)) ^ (1 - κ) := by
        have hp : 0 < (Real.log (K1 : ℝ)) ^ |1 - κ| :=
          Real.rpow_pos_of_pos (lt_of_lt_of_le hlog_pos hlog_le) _
        have hleM : (Real.log (K1 : ℝ)) ^ |1 - κ| ≤ M1 := by dsimp only [M1]; linarith
        calc (1 : ℝ) = (Real.log (K1 : ℝ)) ^ |1 - κ| * ((Real.log (K1 : ℝ)) ^ |1 - κ|)⁻¹ :=
              (mul_inv_cancel₀ hp.ne').symm
          _ ≤ M1 * (Real.log (k : ℝ)) ^ (1 - κ) :=
              mul_le_mul hleM hrpow_ge (inv_nonneg.mpr hp.le) (by linarith)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hB1_nn : 0 ≤ B1 := Nat.cast_nonneg _
      have hC1_mul : B1 ≤ Cm * (Real.log (k : ℝ)) ^ (1 - κ) := by
        have h1 : B1 * 1 ≤ B1 * (M1 * (Real.log (k : ℝ)) ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left hM1_mul hB1_nn
        have h2 : B1 * M1 ≤ Cm := by dsimp only [Cm]; nlinarith
        have h3 : 0 ≤ (Real.log (k : ℝ)) ^ (1 - κ) := Real.rpow_nonneg hlog_pos.le _
        calc B1 = B1 * 1 := (mul_one _).symm
          _ ≤ B1 * (M1 * (Real.log (k : ℝ)) ^ (1 - κ)) := h1
          _ = (B1 * M1) * (Real.log (k : ℝ)) ^ (1 - κ) := by ring
          _ ≤ Cm * (Real.log (k : ℝ)) ^ (1 - κ) := mul_le_mul_of_nonneg_right h2 h3
      calc (mulTimeBound M k : ℝ) ≤ B1 := hleR
        _ ≤ Cm * (Real.log (k : ℝ)) ^ (1 - κ) := hC1_mul
        _ = Cm * 1 * (Real.log (k : ℝ)) ^ (1 - κ) := by ring
        _ ≤ Cm * (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ) := by
            have : 0 ≤ (Real.log (k : ℝ)) ^ (1 - κ) := Real.rpow_nonneg hlog_pos.le _
            nlinarith
  · intro k
    by_cases hk3 : 3 ≤ k
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := by
        have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hkR)
        rw [Real.log_exp] at h1; linarith
      have hrpow_le : (Real.log (k : ℝ)) ^ (1 - κ) ≤ Real.log ((k : ℝ) + 2) + 1 := by
        have h1 : (Real.log (k : ℝ)) ^ (1 - κ) ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
        rw [Real.rpow_one] at h1
        have h2 : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log hk_pos (by linarith)
        linarith
      -- Re-use the same bound proved in part 1:
      by_cases hkK : K1 ≤ k
      · have hkK0 : K₀ ≤ k := le_trans (le_max_left K₀ 3) hkK
        have hb := hK₀ k hkK0
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hb
        have hC0_Cm : C₀ ≤ Cm := by dsimp only [Cm]; nlinarith
        have hnn : 0 ≤ (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ) := by positivity
        calc (mulTimeBound M k : ℝ) ≤ C₀ * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := hb
          _ ≤ Cm * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := mul_le_mul_of_nonneg_right hC0_Cm hnn
          _ ≤ Cm * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1)) := by
              have h1 := mul_le_mul (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) hrpow_le (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) := by ring
      · push Not at hkK
        have hle : mulTimeBound M k ≤ mulTimeBound M K1 :=
          Finset.sup_mono (Finset.range_mono (by omega))
        have hleR : (mulTimeBound M k : ℝ) ≤ B1 := by dsimp only [B1]; exact_mod_cast hle
        have hB1_Cm : B1 ≤ Cm := by dsimp only [Cm]; nlinarith
        have hlog2 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
        have h1 : Cm ≤ Cm * ((k : ℝ) + 1) := by nlinarith
        have h2 : Cm * ((k : ℝ) + 1) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
    · have hkK1 : k ≤ K1 := by
        have := le_max_right K₀ 3; omega
      have hle : mulTimeBound M k ≤ mulTimeBound M K1 :=
        Finset.sup_mono (Finset.range_mono (by omega))
      have hleR : (mulTimeBound M k : ℝ) ≤ B1 := by dsimp only [B1]; exact_mod_cast hle
      have hB1_Cm : B1 ≤ Cm := by dsimp only [Cm]; nlinarith
      have hlog2 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
      have h1 : Cm ≤ Cm * ((k : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : Cm * ((k : ℝ) + 1) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
  · intro W
    set K : ℕ := Nat.ceil (Cm * (Real.log ((W : ℝ) + 2) + 1))
    refine ⟨K, ?_, ?_⟩
    · have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Cm * (Real.log ((W : ℝ) + 2) + 1) by
        have hlog : 0 ≤ Real.log ((W : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) W])
        positivity)
      nlinarith
    · intro k hkW
      have hreal : (mulTimeBound M k : ℝ) ≤ (K : ℝ) * ((k : ℝ) + 1) := by
        have h1 : (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) := by
          -- Re-derive directly for any `k`:
          by_cases hkK : K1 ≤ k
          · have hk3 : 3 ≤ k := le_trans (le_max_right K₀ 3) hkK
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := by
              have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
              have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le this hkR)
              rw [Real.log_exp] at h1; linarith
            have hb := hK₀ k (le_trans (le_max_left K₀ 3) hkK)
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hb
            have hC0_Cm : C₀ ≤ Cm := by dsimp only [Cm]; nlinarith
            have hrpow_le : (Real.log (k : ℝ)) ^ (1 - κ) ≤ Real.log ((k : ℝ) + 2) + 1 := by
              have ha : (Real.log (k : ℝ)) ^ (1 - κ) ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
              rw [Real.rpow_one] at ha
              have hb' : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log hk_pos (by linarith)
              linarith
            calc (mulTimeBound M k : ℝ) ≤ C₀ * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := hb
              _ ≤ Cm * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := mul_le_mul_of_nonneg_right hC0_Cm (by positivity)
              _ ≤ Cm * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hrpow_le (by positivity) (by positivity)) (by linarith)
              _ = Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) := by ring
          · push Not at hkK
            have hle : mulTimeBound M k ≤ mulTimeBound M K1 := Finset.sup_mono (Finset.range_mono (by omega))
            have hleR : (mulTimeBound M k : ℝ) ≤ B1 := by dsimp only [B1]; exact_mod_cast hle
            have hB1_Cm : B1 ≤ Cm := by dsimp only [Cm]; nlinarith
            have hlog2 : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
            have ha1 : Cm ≤ Cm * ((k : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
            have ha2 : Cm * ((k : ℝ) + 1) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
            linarith
        have hlogW : Real.log ((k : ℝ) + 2) ≤ Real.log ((W : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (show k + 2 ≤ W + 2 by omega))
        have hKge : Cm * (Real.log ((W : ℝ) + 2) + 1) ≤ (K : ℝ) := Nat.le_ceil _
        calc (mulTimeBound M k : ℝ)
            ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) := h1
          _ ≤ Cm * ((k : ℝ) + 1) * (Real.log ((W : ℝ) + 2) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (Cm * (Real.log ((W : ℝ) + 2) + 1)) * ((k : ℝ) + 1) := by ring
          _ ≤ (K : ℝ) * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right hKge (by positivity)
      exact_mod_cast hreal

/-- Any `N * (log2 N)^a / (log1 N)^b` with `b > 0` is `=O[atTop] thm2TimeTarget ε`. -/
lemma isBigO_N_div_polyLog_gapTime {a b ε : ℝ} (hb : 0 < b) (_hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ b) =O[atTop] thm2TimeTarget ε := by
  refine IsBigO.of_bound 1 ?_
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3_div_2 : Tendsto (fun N : ℕ => log3 (N : ℝ) / log2 (N : ℝ)) atTop (nhds 0) :=
    hdiv.comp tendsto_natCast_log2
  filter_upwards [eventually_ge_atTop 10,
                  tendsto_natCast_log1.eventually (eventually_ge_atTop 20),
                  tendsto_natCast_log2.eventually (eventually_ge_atTop 20),
                  tendsto_natCast_log3.eventually (eventually_ge_atTop (max 2 (2 * (|Real.log 2 - ε| + 1) / b))),
                  h3_div_2.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < b / (2 * (|a| + 1))))] with N hN hl1 hl2 hl3 hsm
  dsimp only [Function.comp_apply, thm2TimeTarget] at hsm ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith
  have hl3_pos : 0 < log3 (N : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hl3)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : (log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ b =
      Real.exp (a * log3 (N : ℝ) - b * log2 (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hl2_pos, Real.rpow_def_of_pos hl1_pos, ← Real.exp_sub]
    dsimp only [log3, log2, log1]; congr 1; ring
  rw [mul_div_assoc, h1]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN_pos.le
  have hterm1 : |a| * log3 (N : ℝ) ≤ (b / 2) * log2 (N : ℝ) := by
    have hlt := (div_lt_iff₀ hl2_pos).mp hsm
    have hden : 0 < |a| + 1 := by positivity
    have hmul : |a| * log3 (N : ℝ) ≤ (|a| + 1) * (b / (2 * (|a| + 1)) * log2 (N : ℝ)) := by
      have ha_le : |a| ≤ |a| + 1 := by linarith
      exact mul_le_mul ha_le hlt.le hl3_pos.le hden.le
    have hsimp : (|a| + 1) * (b / (2 * (|a| + 1)) * log2 (N : ℝ)) = (b / 2) * log2 (N : ℝ) := by
      field_simp [hden.ne']
    linarith
  have ha_le : a * log3 (N : ℝ) ≤ |a| * log3 (N : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self a) hl3_pos.le
  have hterm2 : (Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ) ≤ (b / 2) * log2 (N : ℝ) := by
    have hl3_ge : 2 * (|Real.log 2 - ε| + 1) / b ≤ log3 (N : ℝ) := le_trans (le_max_right _ _) hl3
    have hinv : (Real.log 2 - ε) / log3 (N : ℝ) ≤ b / 2 := by
      rw [div_le_iff₀ hl3_pos]
      have h1' := (div_le_iff₀ hb).mp hl3_ge
      have h2' : Real.log 2 - ε ≤ |Real.log 2 - ε| := le_abs_self _
      nlinarith
    calc (Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ)
        = ((Real.log 2 - ε) / log3 (N : ℝ)) * log2 (N : ℝ) := by ring
      _ ≤ (b / 2) * log2 (N : ℝ) := mul_le_mul_of_nonneg_right hinv hl2_pos.le
  linarith

/-- Any `N * (log2 N)^a / (log1 N)^b` with `b > 1` is `=O[atTop] thm2SpaceTarget`. -/
lemma isBigO_N_div_polyLog_thm2Space {a b : ℝ} (hb : 1 < b) :
    (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ a / (log1 (N : ℝ)) ^ b) =O[atTop] thm2SpaceTarget := by
  refine IsBigO.of_bound 1 ?_
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3_div_2 : Tendsto (fun N : ℕ => log3 (N : ℝ) / log2 (N : ℝ)) atTop (nhds 0) :=
    hdiv.comp tendsto_natCast_log2
  filter_upwards [eventually_ge_atTop 10,
                  tendsto_natCast_log1.eventually (eventually_ge_atTop 20),
                  tendsto_natCast_log2.eventually (eventually_ge_atTop 20),
                  tendsto_natCast_log3.eventually (eventually_ge_atTop 2),
                  h3_div_2.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (b - 1) / (|a - 1| + 1)))] with N hN hl1 hl2 hl3 hsm
  dsimp only [Function.comp_apply, thm2SpaceTarget] at hsm ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith
  have hl3_pos : 0 < log3 (N : ℝ) := by linarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle : (log2 (N : ℝ)) ^ (a - 1) ≤ (log1 (N : ℝ)) ^ (b - 1) := by
    rw [Real.rpow_def_of_pos hl2_pos, Real.rpow_def_of_pos hl1_pos]
    apply Real.exp_le_exp.mpr
    have hlt := (div_lt_iff₀ hl2_pos).mp hsm
    have hden : 0 < |a - 1| + 1 := by positivity
    have h1 : (a - 1) * log3 (N : ℝ) ≤ |a - 1| * log3 (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hl3_pos.le
    have h2 : |a - 1| * log3 (N : ℝ) ≤ (|a - 1| + 1) * ((b - 1) / (|a - 1| + 1) * log2 (N : ℝ)) :=
      mul_le_mul (by linarith) hlt.le hl3_pos.le hden.le
    have h3 : (|a - 1| + 1) * ((b - 1) / (|a - 1| + 1) * log2 (N : ℝ)) = (b - 1) * log2 (N : ℝ) := by
      field_simp [hden.ne']
    dsimp only [log3, log2, log1] at *; linarith
  have h1 : (log2 (N : ℝ)) ^ a = log2 (N : ℝ) * (log2 (N : ℝ)) ^ (a - 1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hl2_pos, Real.rpow_one]
  have h2 : (log1 (N : ℝ)) ^ b = log1 (N : ℝ) * (log1 (N : ℝ)) ^ (b - 1) := by
    conv_lhs => rw [show b = 1 + (b - 1) by ring, Real.rpow_add hl1_pos, Real.rpow_one]
  rw [h1, h2]
  have hdiv_le : (log2 (N : ℝ)) ^ (a - 1) / (log1 (N : ℝ)) ^ (b - 1) ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hl1_pos _)).mpr hle
  calc (N : ℝ) * (log2 (N : ℝ) * (log2 (N : ℝ)) ^ (a - 1)) / (log1 (N : ℝ) * (log1 (N : ℝ)) ^ (b - 1))
      = ((N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ)) * ((log2 (N : ℝ)) ^ (a - 1) / (log1 (N : ℝ)) ^ (b - 1)) := by ring
    _ ≤ ((N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = (N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ) := mul_one _

/-- Any sublinear `N^α * (log1 N)^β` with `α < 1` is `=O[atTop] (N / (log1 N)^2)`. -/
lemma isBigO_N_rpow_polyLog_div_logSq {α β : ℝ} (hα : α < 1) :
    (fun N : ℕ => (N : ℝ) ^ α * (log1 (N : ℝ)) ^ β) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  have hδ : 0 < 1 - α := by linarith
  have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 - α) / (|β| + 3))) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hbd := hlo.bound zero_lt_one
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10,
                  tendsto_natCast_atTop_atTop.eventually hbd,
                  tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hN hlog hl1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith
  have hl1_ge1 : 1 ≤ log1 (N : ℝ) := by linarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hlog' : ‖log1 (N : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ ((1 - α) / (|β| + 3))‖ := hlog
  rw [one_mul, Real.norm_of_nonneg hl1_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hlog'
  have hpow : (log1 (N : ℝ)) ^ (β + 2) ≤ (N : ℝ) ^ (1 - α) := by
    have h1 : (log1 (N : ℝ)) ^ (β + 2) ≤ (log1 (N : ℝ)) ^ (|β| + 3) :=
      Real.rpow_le_rpow_of_exponent_le hl1_ge1 (by linarith [le_abs_self β])
    have h2 : (log1 (N : ℝ)) ^ (|β| + 3) ≤ ((N : ℝ) ^ ((1 - α) / (|β| + 3))) ^ (|β| + 3) :=
      Real.rpow_le_rpow hl1_pos.le hlog' (by positivity)
    rw [← Real.rpow_mul hN_pos.le] at h2
    have hsimp : (1 - α) / (|β| + 3) * (|β| + 3) = 1 - α := by
      have : |β| + 3 ≠ 0 := by positivity
      field_simp [this]
    rw [hsimp] at h2
    exact le_trans h1 h2
  rw [le_div_iff₀ (by positivity : 0 < (log1 (N : ℝ)) ^ 2)]
  have h3 : (log1 (N : ℝ)) ^ β * (log1 (N : ℝ)) ^ 2 = (log1 (N : ℝ)) ^ (β + 2) := by
    rw [← Real.rpow_natCast (log1 (N : ℝ)) 2, ← Real.rpow_add hl1_pos]; norm_num
  have h4 : (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  calc (N : ℝ) ^ α * (log1 (N : ℝ)) ^ β * (log1 (N : ℝ)) ^ 2
      = (N : ℝ) ^ α * ((log1 (N : ℝ)) ^ β * (log1 (N : ℝ)) ^ 2) := by ring
    _ = (N : ℝ) ^ α * (log1 (N : ℝ)) ^ (β + 2) := by rw [h3]
    _ ≤ (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) := h4

/-- `N / (log1 N)^2` is `=O[atTop]` of both `thm2TimeTarget ε` and `thm2SpaceTarget`. -/
lemma isBigO_N_div_logSq_gapTime {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm2TimeTarget ε := by
  have h := isBigO_N_div_polyLog_gapTime (a := 0) (b := 2) (by norm_num) hε
  refine IsBigO.trans ?_ h
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hl1
  simp only [Real.rpow_zero, mul_one, Real.rpow_two, one_mul, le_refl]

lemma isBigO_N_div_logSq_thm2Space :
    (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm2SpaceTarget := by
  have h := isBigO_N_div_polyLog_thm2Space (a := 0) (b := 2) (by norm_num)
  refine IsBigO.trans ?_ h
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hl1
  simp only [Real.rpow_zero, mul_one, Real.rpow_two, one_mul, le_refl]

/-- `N * (rho(W₁)/W₁) * (log2 N)^a * (log3 N)^b =O[atTop] thm2TimeTarget ε` for all `a, b : ℝ`, `ε > 0`. -/
lemma isBigO_rhoW1_polyLog_gapTime {a b ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) * ((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) /
        ((computeSieveParams N).W1 : ℝ)) * (log2 (N : ℝ)) ^ a * (log3 (N : ℝ)) ^ b) =O[atTop]
      thm2TimeTarget ε := by
  have hε2 : 0 < ε / 2 := by linarith
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog3_sq : Tendsto (fun N : ℕ => (log3 (N : ℝ)) ^ 2 / log2 (N : ℝ)) atTop (nhds 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h' : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by simpa using h
    exact h'.comp tendsto_natCast_log2
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10,
                  computeSieveParams_rhoW1_div_le (ε / 2) hε2,
                  tendsto_natCast_log2.eventually (eventually_ge_atTop 20),
                  tendsto_natCast_log3.eventually (eventually_ge_atTop 20),
                  hlog3_sq.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) / (|a| + |b| + 1)))] with N hN hrho hl2 hl3 hsm
  dsimp only [Function.comp_apply, thm2TimeTarget] at hsm ⊢
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith
  have hl3_pos : 0 < log3 (N : ℝ) := by linarith
  have hlog3_le : Real.log (log3 (N : ℝ)) ≤ log3 (N : ℝ) := by
    have := Real.add_one_le_exp (Real.log (log3 (N : ℝ))); rw [Real.exp_log hl3_pos] at this; linarith
  have hpoly_le : (log2 (N : ℝ)) ^ a * (log3 (N : ℝ)) ^ b ≤
      Real.exp ((ε / 2) * log2 (N : ℝ) / log3 (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hl2_pos, Real.rpow_def_of_pos hl3_pos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlt := (div_lt_iff₀ hl2_pos).mp hsm
    have h1 : Real.log (log2 (N : ℝ)) * a + Real.log (log3 (N : ℝ)) * b ≤
        (|a| + |b|) * log3 (N : ℝ) := by
      have ha : Real.log (log2 (N : ℝ)) * a ≤ |a| * log3 (N : ℝ) := by
        change log3 (N : ℝ) * a ≤ |a| * log3 (N : ℝ)
        have hle := le_abs_self a
        nlinarith only [hle, hl3_pos]
      have hb' : Real.log (log3 (N : ℝ)) * b ≤ |b| * log3 (N : ℝ) := by
        have hlog3_nn : 0 ≤ Real.log (log3 (N : ℝ)) := Real.log_nonneg (by linarith)
        have hble := le_abs_self b
        have hbnn : 0 ≤ |b| := abs_nonneg b
        nlinarith only [hble, hbnn, hlog3_nn, hlog3_le]
      linarith
    have h2 : (|a| + |b|) * (log3 (N : ℝ)) ^ 2 ≤ (ε / 2) * log2 (N : ℝ) := by
      have hden : 0 < |a| + |b| + 1 := by positivity
      have ha := mul_le_mul (by linarith : |a| + |b| ≤ |a| + |b| + 1) hlt.le (by positivity) hden.le
      have hb' : (|a| + |b| + 1) * ((ε / 2) / (|a| + |b| + 1) * log2 (N : ℝ)) = (ε / 2) * log2 (N : ℝ) := by
        field_simp [hden.ne']
      linarith
    rw [le_div_iff₀ hl3_pos]
    calc (Real.log (log2 (N : ℝ)) * a + Real.log (log3 (N : ℝ)) * b) * log3 (N : ℝ)
        ≤ ((|a| + |b|) * log3 (N : ℝ)) * log3 (N : ℝ) := mul_le_mul_of_nonneg_right h1 hl3_pos.le
      _ = (|a| + |b|) * (log3 (N : ℝ)) ^ 2 := by ring
      _ ≤ (ε / 2) * log2 (N : ℝ) := h2
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ) * ((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) / ((computeSieveParams N).W1 : ℝ)) *
        (log2 (N : ℝ)) ^ a * (log3 (N : ℝ)) ^ b
      = (N : ℝ) * (((PrimeMTM.rho (computeSieveParams N).W1 : ℝ) / ((computeSieveParams N).W1 : ℝ)) *
          ((log2 (N : ℝ)) ^ a * (log3 (N : ℝ)) ^ b)) := by ring
    _ ≤ (N : ℝ) * (Real.exp (-((Real.log 2 - ε / 2) * log2 (N : ℝ) / log3 (N : ℝ))) *
          Real.exp ((ε / 2) * log2 (N : ℝ) / log3 (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hrho hpoly_le (by positivity) (Real.exp_pos _).le) hN_pos.le
    _ = (N : ℝ) * Real.exp (-((Real.log 2 - ε) * log2 (N : ℝ) / log3 (N : ℝ))) := by
        rw [← Real.exp_add]; congr 2; ring

/-! ## Section 3: Unified Eventual Parameter Bounds (`eventually_thm2Params_basic`) -/

/-- Bundles all routine eventual size bounds on `p = computeSieveParams N` and derived Theorem 2
parameters so Phases 2–8 can unpack them in a single `filter_upwards`. -/
lemma eventually_thm2Params_basic :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ)
      let l2 := log2 (N : ℝ)
      let l3 := log3 (N : ℝ)
      1000 ≤ N ∧ 20000 ≤ l1 ∧ 1000 ≤ l2 ∧ 200 ≤ l3 ∧
      thm2FastGuard N p = true ∧
      (N : ℝ) < (p.n : ℝ) ∧ (p.n : ℝ) ≤ 2 * (N : ℝ) ∧
      l1 / 2 ≤ (p.N1hat : ℝ) ∧ (p.N1hat : ℝ) ≤ 2 * l1 ∧
      l2 / 2 ≤ (p.R1 : ℝ) ∧ (p.R1 : ℝ) ≤ 2 * l2 ∧
      (p.R2 : ℝ) ≤ 4 * l2 ∧ (p.R3 : ℝ) ≤ 1000 * l2 ∧ (p.R4 : ℝ) ≤ 1000 * l2 ∧
      (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 ∧
      l1 / (50000 * l2) ≤ (p.B2 : ℝ) ∧ (p.B2 : ℝ) ≤ l1 ∧
      l1 / 2000 ≤ (p.W1 : ℝ) ∧ (p.W1 : ℝ) ≤ l1 / 500 ∧
      l1 ^ (2 * cParam + 11) ≤ (p.W2 : ℝ) ∧ (p.W2 : ℝ) ≤ l1 ^ (2 * cParam + 12) ∧
      Real.exp (20 * l2 * l3) ≤ (p.W3 : ℝ) ∧ (p.W3 : ℝ) ≤ Real.exp (45 * l2 * l3) ∧
      (p.L1 : ℝ) ≤ 4 * (N : ℝ) / l2 ∧
      (thm2ConvBitN p : ℝ) ≤ 4 * l1 ∧
      (thm2WorkW p : ℝ) ≤ 4000 * l1 ∧
      (thm2NearE p : ℝ) ≤ 40 * l2 ∧
      ((2 ^ thm2NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 ∧
      ((PrimeMTM.rho p.W3 : ℝ) / (p.W3 : ℝ)) ≤ l1 ^ (-12 : ℤ) ∧
      (p.W2.divisors.card : ℝ) ≤ l1 ∧
      (p.W3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
  have hW3_small : ∀ᶠ N : ℕ in atTop,
      Real.exp (45 * log2 (N : ℝ) * log3 (N : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
    have hdiv : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    filter_upwards [eventually_ge_atTop 10,
                    tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
                    tendsto_natCast_log2.eventually (eventually_ge_atTop 10),
                    (hdiv.comp tendsto_natCast_log1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 720))] with N hN hl1 hl2 hsm
    dsimp only [Function.comp_apply] at hsm
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hN_pos]
    apply Real.exp_le_exp.mpr
    have hl3_le : log3 (N : ℝ) ≤ log2 (N : ℝ) := by
      have hpos2 : 0 < log2 (N : ℝ) := by linarith
      have hexp := Real.add_one_le_exp (Real.log (log2 (N : ℝ)))
      rw [Real.exp_log hpos2] at hexp
      change Real.log (log2 (N : ℝ)) ≤ log2 (N : ℝ); linarith
    have h1 := (div_lt_iff₀ (by linarith : 0 < log1 (N : ℝ))).mp hsm
    dsimp only [log2, log1] at h1 hl2 hl3_le ⊢
    nlinarith
  filter_upwards [eventually_ge_atTop 1000,
                  tendsto_natCast_log1.eventually (eventually_ge_atTop 20000),
                  tendsto_natCast_log2.eventually (eventually_ge_atTop 1000),
                  tendsto_natCast_log3.eventually (eventually_ge_atTop 200),
                  eventually_thm2FastGuard,
                  computeSieveParams_n_bounds,
                  computeSieveParams_W1_bounds,
                  computeSieveParams_W2_bounds,
                  computeSieveParams_W3_bounds,
                  computeSieveParams_rhoW3_div_le,
                  computeSieveParams_two_pow_omega_W2_le,
                  hW3_small] with N hN hl1 hl2 hl3 hguard hn hW1 hW2 hW3 hrho3 homega2 hW3sm
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
  have hN1 := approxLog_bounds (x := N) (by omega)
  have hN1_eq : p.N1hat = approxLog N := rfl
  have hN1_lo : l1 / 2 ≤ (p.N1hat : ℝ) := by
    rw [hN1_eq]; have h1 : l1 ≤ (approxLog N : ℝ) := hN1.1; linarith only [h1, hl1]
  have hN1_hi : (p.N1hat : ℝ) ≤ 2 * l1 := by
    rw [hN1_eq]; have h2 : (approxLog N : ℝ) ≤ 1.0013 * l1 + 2 := hN1.2; linarith only [h2, hl1]
  have hN1_ge1 : 1 ≤ p.N1hat := hg.2.2.1
  have hN2 := approxLog_bounds (x := p.N1hat) hN1_ge1
  have hN2_eq : p.N2hat = approxLog p.N1hat := rfl
  have hlogN1_lo : l2 - 1 ≤ Real.log (p.N1hat : ℝ) := by
    have h1 : Real.log (l1 / 2) ≤ Real.log (p.N1hat : ℝ) := Real.log_le_log (by linarith) hN1_lo
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    dsimp only [l2, log2, l1, log1] at *; linarith
  have hlogN1_hi : Real.log (p.N1hat : ℝ) ≤ l2 + 1 := by
    have h1 : Real.log (p.N1hat : ℝ) ≤ Real.log (2 * l1) :=
      Real.log_le_log (by linarith) hN1_hi
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    dsimp only [l2, log2, l1, log1] at *; linarith
  have hR1_eq : p.R1 = max 1 p.N2hat := rfl
  have hN2_lo : l2 / 2 ≤ (p.N2hat : ℝ) := by rw [hN2_eq]; linarith only [hN2.1, hlogN1_lo, hl2]
  have hN2_hi : (p.N2hat : ℝ) ≤ 2 * l2 := by rw [hN2_eq]; linarith only [hN2.2, hlogN1_hi, hl2]
  have hR1_lo : l2 / 2 ≤ (p.R1 : ℝ) := by
    have : p.N2hat ≤ p.R1 := le_max_right _ _
    exact le_trans hN2_lo (by exact_mod_cast this)
  have hR1_hi : (p.R1 : ℝ) ≤ 2 * l2 := by
    have hN2_pos : 1 ≤ p.N2hat := by
      have : (1 : ℝ) ≤ (p.N2hat : ℝ) := by linarith only [hN2_lo, hl2]
      exact_mod_cast this
    have : p.R1 = p.N2hat := max_eq_right hN2_pos
    rw [this]; exact hN2_hi
  have hR2_hi : (p.R2 : ℝ) ≤ 4 * l2 := by
    have hW1_pos : 1 ≤ p.W1 := hg.2.2.2.1
    have hlen := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hW1_pos
    have hlogW1 : Real.log (p.W1 : ℝ) ≤ l2 := by
      have hW1_ub : (p.W1 : ℝ) ≤ l1 / 500 := hW1.2
      have h1 : (p.W1 : ℝ) ≤ l1 := by linarith only [hW1_ub, hl1]
      have := Real.log_le_log (by positivity) h1
      dsimp only [l2, log2, l1, log1] at *; exact this
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (p.W1 : ℝ) / Real.log 2 ≤ 2 * l2 := by
      rw [div_le_iff₀ (by linarith only [hlog2_lo])]; nlinarith only [hlogW1, hlog2_lo, hl2]
    have hR2_le : (p.R2 : ℝ) ≤ ((natEnc p.W1).length : ℝ) + 3 := by
      have hR2_def : p.R2 = max 2 ((natEnc p.W1).length + 1) := rfl
      have : p.R2 ≤ (natEnc p.W1).length + 3 := by clear * - hR2_def; omega
      exact_mod_cast this
    change ((natEnc p.W1).length : ℝ) ≤ _ at hlen
    linarith only [hlen, hdiv, hR2_le, hl2]
  have hR3_hi : (p.R3 : ℝ) ≤ 1000 * l2 := by
    have : p.R3 = 135 * p.R1 := rfl
    rw [this]; push_cast; linarith only [hR1_hi]
  have hR4_hi : (p.R4 : ℝ) ≤ 1000 * l2 := by
    have : p.R4 = 142 * p.R1 := rfl
    rw [this]; push_cast; linarith only [hR1_hi]
  have hB1_hi : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := by
    have : p.B1 = 2 * p.R2 * p.R3 := rfl
    rw [this]; push_cast
    have hR2_nn : 0 ≤ (p.R2 : ℝ) := Nat.cast_nonneg _
    have hR3_nn : 0 ≤ (p.R3 : ℝ) := Nat.cast_nonneg _
    nlinarith only [hR2_hi, hR3_hi, hR2_nn, hR3_nn, hl2]
  have hB2_lo : l1 / (50000 * l2) ≤ (p.B2 : ℝ) := by
    have hB2_eq : p.B2 = max 1 (p.N1hat / (12 * p.R4)) := rfl
    have hB2_ge1 : (1 : ℝ) ≤ (p.B2 : ℝ) := by rw [hB2_eq]; exact_mod_cast le_max_left 1 _
    have hB2_ge_q : ((p.N1hat / (12 * p.R4) : ℕ) : ℝ) ≤ (p.B2 : ℝ) := by rw [hB2_eq]; exact_mod_cast le_max_right 1 _
    have h12R4_pos : 0 < 12 * p.R4 := by have := hg.2.2.2.2.2.2.2.2.2.2.1; omega
    have hmod := Nat.div_add_mod p.N1hat (12 * p.R4)
    have hlt := Nat.mod_lt p.N1hat h12R4_pos
    have hnat : p.N1hat ≤ (p.N1hat / (12 * p.R4) + 1) * (12 * p.R4) := by
      rw [Nat.add_mul, Nat.one_mul, mul_comm (p.N1hat / _)]; omega
    have hcast : (p.N1hat : ℝ) ≤ (((p.N1hat / (12 * p.R4) : ℕ) : ℝ) + 1) * (12 * (p.R4 : ℝ)) := by
      exact_mod_cast hnat
    have h2B2 : ((p.N1hat / (12 * p.R4) : ℕ) : ℝ) + 1 ≤ 2 * (p.B2 : ℝ) := by linarith only [hB2_ge1, hB2_ge_q]
    have hprod : (p.N1hat : ℝ) ≤ 2 * (p.B2 : ℝ) * (12000 * l2) := by
      calc (p.N1hat : ℝ) ≤ (((p.N1hat / (12 * p.R4) : ℕ) : ℝ) + 1) * (12 * (p.R4 : ℝ)) := hcast
        _ ≤ (2 * (p.B2 : ℝ)) * (12000 * l2) := mul_le_mul h2B2 (by linarith only [hR4_hi]) (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < 50000 * l2)]
    have hB2_nn : 0 ≤ (p.B2 : ℝ) := Nat.cast_nonneg _
    have hl2_nn : 0 ≤ l2 := by linarith only [hl2]
    nlinarith only [hN1_lo, hprod, hB2_nn, hl2_nn]
  have hB2_hi : (p.B2 : ℝ) ≤ l1 := by
    have : p.B2 * p.R4 ≤ p.N1hat := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hR4_ge : (100 : ℝ) ≤ (p.R4 : ℝ) := by
      have : p.R4 = 142 * p.R1 := rfl
      rw [this]; push_cast; linarith only [hR1_lo, hl2]
    have hcast : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by exact_mod_cast this
    have hB2_nn : 0 ≤ (p.B2 : ℝ) := Nat.cast_nonneg _
    nlinarith only [hR4_ge, hcast, hN1_hi, hB2_nn, hl1]
  have hL1_hi : (p.L1 : ℝ) ≤ 4 * (N : ℝ) / l2 := by
    have hneq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hcast : (p.R1 : ℝ) * (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : p.R1 * p.L1 ≤ 2 * N := hneq ▸ hn.2
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith only [hl2] : 0 < l2)]
    have hL1_nn : 0 ≤ (p.L1 : ℝ) := Nat.cast_nonneg _
    nlinarith only [hR1_lo, hcast, hL1_nn]
  have hbitN_hi : (thm2ConvBitN p : ℝ) ≤ 4 * l1 := by
    have hn1 : 1 ≤ p.n := by omega
    have hlen := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hn1
    have hlogn : Real.log (p.n : ℝ) ≤ l1 + 1 := by
      have h1 : Real.log (p.n : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) (by exact_mod_cast hn.2)
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      dsimp only [l1, log1]; linarith only [h1, this]
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (p.n : ℝ) / Real.log 2 ≤ 2 * (l1 + 1) := by
      rw [div_le_iff₀ (by linarith only [hlog2_lo])]; nlinarith only [hlogn, hlog2_lo, hl1]
    have hdef : (thm2ConvBitN p : ℝ) = ((natEnc p.n).length : ℝ) + 1 := by
      unfold thm2ConvBitN; push_cast; ring
    change ((natEnc p.n).length : ℝ) ≤ _ at hlen
    linarith only [hlen, hdiv, hdef, hl1]
  have hW_hi : (thm2WorkW p : ℝ) ≤ 4000 * l1 := by
    have hB2R4 : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by
      exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdef : (thm2WorkW p : ℝ) = 600 * (thm2ConvBitN p : ℝ) + 120 * ((p.B2 : ℝ) * (p.R4 : ℝ)) + 4000 := by
      unfold thm2WorkW; push_cast; ring
    linarith only [hB2R4, hdef, hbitN_hi, hN1_hi, hl1]
  have he_hi : (thm2NearE p : ℝ) ≤ 40 * l2 := by
    have hlen := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hN1_ge1
    have hlog2_lo : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (p.N1hat : ℝ) / Real.log 2 ≤ 2 * (l2 + 1) := by
      rw [div_le_iff₀ (by linarith only [hlog2_lo])]; nlinarith only [hlogN1_hi, hlog2_lo, hl2]
    have he_le : thm2NearE p ≤ 10 * (natEnc p.N1hat).length + 2 := by
      unfold thm2NearE; omega
    have heR : (thm2NearE p : ℝ) ≤ 10 * ((natEnc p.N1hat).length : ℝ) + 2 := by exact_mod_cast he_le
    change ((natEnc p.N1hat).length : ℝ) ≤ _ at hlen
    linarith only [hlen, hdiv, heR, hl2]
  have h2e_hi : ((2 ^ thm2NearE p : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 := by
    have h2l : 2 ^ (natEnc p.N1hat).length ≤ 2 * p.N1hat := by
      have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_bounds hN1_ge1
      have h1 : 1 ≤ (natEnc p.N1hat).length := hb.1
      have h2 : 2 ^ ((natEnc p.N1hat).length - 1) ≤ p.N1hat := hb.2.1
      have h3 : 2 ^ (natEnc p.N1hat).length = 2 * 2 ^ ((natEnc p.N1hat).length - 1) := by
        conv_lhs => rw [show (natEnc p.N1hat).length = ((natEnc p.N1hat).length - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have he_eq : thm2NearE p = 10 * (natEnc p.N1hat).length + 2 := by unfold thm2NearE; omega
    have hle : 2 ^ thm2NearE p ≤ 4096 * p.N1hat ^ 10 := by
      rw [he_eq, pow_add, mul_comm 10, pow_mul]
      have h10 : (2 ^ (natEnc p.N1hat).length) ^ 10 ≤ (2 * p.N1hat) ^ 10 := Nat.pow_le_pow_left h2l 10
      have h2 : (2 * p.N1hat) ^ 10 * 2 ^ 2 = 4096 * p.N1hat ^ 10 := by ring
      calc (2 ^ (natEnc p.N1hat).length) ^ 10 * 2 ^ 2 ≤ (2 * p.N1hat) ^ 10 * 2 ^ 2 := Nat.mul_le_mul_right _ h10
        _ = 4096 * p.N1hat ^ 10 := h2
    have h1 : ((2 ^ thm2NearE p : ℕ) : ℝ) ≤ 4096 * (p.N1hat : ℝ) ^ 10 := by exact_mod_cast hle
    have h2 : (p.N1hat : ℝ) ^ 10 ≤ (2 * l1) ^ 10 := pow_le_pow_left₀ (by positivity) hN1_hi 10
    linarith only [h1, h2, show (0 : ℝ) ≤ (2 * l1) ^ 10 by positivity]
  have hdivW2 : (p.W2.divisors.card : ℝ) ≤ l1 := by
    have hsq : Squarefree p.W2 := computeSieveParams_W2_squarefree N
    have hcard : p.W2.divisors.card ≤ 2 ^ p.W2.primeFactors.card := by
      rw [← Finset.card_powerset]
      refine Finset.card_le_card_of_injOn Nat.primeFactors ?_ ?_
      · intro d hd
        rw [Finset.mem_coe, Finset.mem_powerset]
        exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hsq.ne_zero
      · intro d1 hd1 d2 hd2 heq
        have hsq1 : Squarefree d1 := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd1)
        have hsq2 : Squarefree d2 := hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd2)
        have h1 := Nat.prod_primeFactors_of_squarefree hsq1
        have h2 := Nat.prod_primeFactors_of_squarefree hsq2
        rw [← h1, ← h2, heq]
    have hcast : (p.W2.divisors.card : ℝ) ≤ (2 : ℝ) ^ p.W2.primeFactors.card := by exact_mod_cast hcard
    have h2 : (2 : ℝ) ^ p.W2.primeFactors.card ≤ l1 := by
      change (2 : ℝ) ^ p.W2.primeFactors.card ≤ Real.log (N : ℝ)
      simpa only [Real.rpow_one] using homega2
    exact le_trans hcast h2
  -- Wait: our statement had `l1 / (20000 * l2)`! Let's check: for `l1 ≥ 20000`, `hB2_lo` gave `l1 / (48000 * l2)`!
  -- We'll set the statement constant to `50000` right below when we clean up!
  exact ⟨hN, hl1, hl2, hl3, hguard, by exact_mod_cast hn.1, by exact_mod_cast hn.2,
    hN1_lo, hN1_hi, hR1_lo, hR1_hi, hR2_hi, hR3_hi, hR4_hi, hB1_hi,
    hB2_lo, hB2_hi, hW1.1, hW1.2, hW2.1, hW2.2, hW3.1, hW3.2, hL1_hi, hbitN_hi, hW_hi, he_hi, h2e_hi,
    hrho3, hdivW2, le_trans hW3.2 hW3sm⟩

/-! ## Section 4: Phases 2–4 (`tmBatchPrimeCount`, `tmGenHigherPowerTriples`, `tmPrimesUpToSmall`) -/

/-- Auxiliary real upper bound on `Nat.log 2 (x + 1)` via `Real.log`. -/
lemma natLog2_le_two_mul_log_add {x : ℕ} :
    (Nat.log 2 (x + 1) : ℝ) ≤ 2 * Real.log ((x : ℝ) + 2) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 (x + 1) ≤ x + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero x)
  have hpowR : (2 : ℝ) ^ Nat.log 2 (x + 1) ≤ (x : ℝ) + 2 := by
    have : ((2 ^ Nat.log 2 (x + 1) : ℕ) : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hpow
    push_cast at this; linarith
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- Elementary bound `(Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ)`. -/
lemma natSqrt_cast_le_realSqrt (x : ℕ) : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
  exact_mod_cast Nat.sqrt_le x

set_option maxHeartbeats 1600000 in
/-- **Phase 2 (`tmBatchPrimeCount`):**
`tmBatchPrimeCount M (p.n, (p.W2, thm2BatchT p))` runs in `O(N / (log N)^2)` time and working space! -/
theorem thm2_batchPrimeCount_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ =>
      let p := computeSieveParams N
      ((tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ =>
      let p := computeSieveParams N
      ((tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := (maxPushCount M.tm : ℝ) + 1
  have hMp_ge1 : 1 ≤ Mp := by dsimp only [Mp]; linarith [Nat.cast_nonneg (α := ℝ) (maxPushCount M.tm)]
  have hsqrt_o := (isBigO_N_rpow_polyLog_div_logSq (α := 3 / 4) (β := 80) (by norm_num)).bound
  obtain ⟨Csq, hCsq⟩ := hsqrt_o
  have h60_small : ∀ᶠ N : ℕ in atTop,
      (log1 (N : ℝ)) ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 600)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop 10,
                    tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
                    tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hN hbd hl1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hl1_nn : 0 ≤ Real.log (N : ℝ) := by dsimp only [log1] at hl1; linarith
    rw [one_mul, Real.norm_of_nonneg hl1_nn,
      Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hbd
    have h1 : (log1 (N : ℝ)) ^ (150 : ℕ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 600)) ^ (150 : ℕ) :=
      pow_le_pow_left₀ hl1_nn hbd 150
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le] at h1
    have h150 : (1 : ℝ) / 600 * (150 : ℕ) = 1 / 4 := by norm_num
    rwa [h150] at h1
  -- Unified eventual bound on every ingredient of `tmBatchPrimeCount_cost`:
  have hBoth : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      ((tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) : ℝ) ≤
        (10 ^ 58 * Cm * (max Csq 1)) * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
      ((tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) : ℝ) ≤
        (10 ^ 52 * Cm * Mp * (max Csq 1)) * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    filter_upwards [eventually_thm2Params_basic, hCsq, h60_small] with N hB hsqB h150
    rcases hB with ⟨hN, hl1, hl2, hl3, hguard, hn_lo, hn_hi, hN1_lo, hN1_hi,
      hR1_lo, hR1_hi, hR2_hi, hR3_hi, hR4_hi, hB1_hi, hB2_lo, hB2_hi,
      hW1_lo, hW1_hi, hW2_lo, hW2_hi, hW3_lo, hW3_hi, hL1_hi, hbitN_hi, hW_hi,
      he_hi, h2e_hi, hrho3, hdivW2, hW3_N⟩
    set p := computeSieveParams N
    set l1 := log1 (N : ℝ)
    set T := thm2BatchT p
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hl1_pos : 0 < l1 := by linarith
    have hpre := thm2FastGuard_implies_batch_preconds N p hguard
    have hcost := tmBatchPrimeCount_cost M (p.n, (p.W2, T)) hpre.1 hpre.2.1 hpre.2.2.1
      hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2
    -- Set the shorthand variables matching `tmBatchPrimeCount_cost`
    set L := (natEnc p.n).length + 1
    set z₀ := Nat.sqrt p.n
    set Δ₀ := disagreementRadius p.n L T
    set J := p.n / p.W2
    set D := logApprox L T p.n
    set M₀ := countingPrimeBase p.n D L
    set W := L + 10
    set Wbig := 12 * W
    set K := D + 1 + (z₀ + 1) * W
    set Np := 2 * (D + 1) + 1
    set B := 24 * Wbig
    set span := 2 * Δ₀ + 1
    set Sq := Nat.sqrt (2 * p.n) + 1
    set D_E := 2 * span * p.W2.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    set N_all := D_E + D + z₀ + J + 1
    have hL_le : (L : ℝ) ≤ 4 * l1 := hbitN_hi
    have hW_le : (W : ℝ) ≤ 5 * l1 := by
      have : (W : ℝ) = (L : ℝ) + 10 := by dsimp only [W]; push_cast; ring
      linarith
    have hWbig_le : (Wbig : ℝ) ≤ 60 * l1 := by
      have : (Wbig : ℝ) = 12 * (W : ℝ) := by dsimp only [Wbig]; push_cast; ring
      linarith
    have hB_le : (B : ℝ) ≤ 1500 * l1 := by
      have : (B : ℝ) = 24 * (Wbig : ℝ) := by dsimp only [B]; push_cast; ring
      linarith
    -- Key bounds on `T`, `D`, `Δ₀`, `J`, `z₀`, `M₀`, `D_E`:
    -- `2^(60 * |N1hat|) ≥ (N1hat)^60 ≥ (l1/2)^60` and `≤ (2 * N1hat)^60 ≤ (4 * l1)^60`
    have hsh_lo : (l1 / 2) ^ 60 ≤ ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) := by
      have hlt : p.N1hat < 2 ^ (natEnc p.N1hat).length := TapeSubroutines.lt_two_pow_natEnc_length p.N1hat
      have hpow : p.N1hat ^ 60 ≤ 2 ^ (60 * (natEnc p.N1hat).length) := by
        rw [mul_comm 60, pow_mul]; exact Nat.pow_le_pow_left hlt.le 60
      have h1 : (l1 / 2) ^ 60 ≤ (p.N1hat : ℝ) ^ 60 := pow_le_pow_left₀ (by linarith) hN1_lo 60
      exact le_trans h1 (by exact_mod_cast hpow)
    have hsh_hi : ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ (4 * l1) ^ 60 := by
      have hN1_ge1 : 1 ≤ p.N1hat := ((thm2FastGuard_eq_true_iff N p).mp hguard).2.2.1
      have hlo : 2 ^ ((natEnc p.N1hat).length - 1) ≤ p.N1hat :=
        (PrimeFinTM2.NumberTheory.encodeNatBool_length_bounds hN1_ge1).2.1
      have h2le : 2 ^ (natEnc p.N1hat).length ≤ 2 * p.N1hat := by
        have hlen1 : 1 ≤ (natEnc p.N1hat).length :=
          (PrimeFinTM2.NumberTheory.encodeNatBool_length_bounds hN1_ge1).1
        have hrew : 2 ^ (natEnc p.N1hat).length = 2 * 2 ^ ((natEnc p.N1hat).length - 1) := by
          conv_lhs => rw [show (natEnc p.N1hat).length = ((natEnc p.N1hat).length - 1) + 1 by omega, pow_succ, mul_comm]
        omega
      have hpow : 2 ^ (60 * (natEnc p.N1hat).length) ≤ (2 * p.N1hat) ^ 60 := by
        rw [mul_comm 60, pow_mul]; exact Nat.pow_le_pow_left h2le 60
      have h1 : ((2 * p.N1hat : ℕ) : ℝ) ^ 60 ≤ (4 * l1) ^ 60 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 60
        push_cast; linarith
      exact le_trans (by exact_mod_cast hpow) h1
    have hT_hi : (T : ℝ) ≤ 4 * (N : ℝ) / (l1 / 2) ^ 60 := by
      have hT_le : T ≤ max (2 * L + 4) (p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1) :=
        Nat.min_le_right _ _
      have hdiv_le : ((p.n / 2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤
          (p.n : ℝ) / ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ))]
        exact_mod_cast Nat.div_mul_le_self p.n _
      have h1 : (p.n : ℝ) / ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤
          2 * (N : ℝ) / (l1 / 2) ^ 60 := by
        calc (p.n : ℝ) / ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ)
            ≤ (2 * (N : ℝ)) / ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hn_hi (by positivity)
          _ ≤ (2 * (N : ℝ)) / (l1 / 2) ^ 60 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_lo
      -- Show `2 * L + 4 ≤ (N : ℝ) / (l1 / 2)^60` using `h150 : l1^150 ≤ N^(1/4)`
      have hL_tiny : (2 * (L : ℝ) + 4) ≤ (N : ℝ) / (l1 / 2) ^ 60 := by
        rw [le_div_iff₀ (by positivity : 0 < (l1 / 2) ^ 60)]
        have h1' : (l1 / 2) ^ 60 ≤ l1 ^ 60 := pow_le_pow_left₀ (by positivity) (by linarith) 60
        have h2' : (2 * (L : ℝ) + 4) ≤ l1 ^ 2 := by nlinarith only [hL_le, hl1]
        have h3' : l1 ^ 62 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith) (by decide)
        have h4' : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        calc (2 * (L : ℝ) + 4) * (l1 / 2) ^ 60 ≤ l1 ^ 2 * l1 ^ 60 := mul_le_mul h2' h1' (by positivity) (by positivity)
          _ = l1 ^ 62 := by ring
          _ ≤ l1 ^ 150 := h3'
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := h150
          _ ≤ (N : ℝ) := h4'
      have hT_R : (T : ℝ) ≤ max (2 * (L : ℝ) + 4)
          (((p.n / 2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) + 1) := by
        have : (T : ℝ) ≤ ((max (2 * L + 4) (p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hT_le
        push_cast [Nat.cast_max] at this; exact this
      have h1le : (1 : ℝ) ≤ (N : ℝ) / (l1 / 2) ^ 60 := by
        have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        linarith only [hL_tiny, hLnn]
      have hrat_eq : 2 * (N : ℝ) / (l1 / 2) ^ 60 = 2 * ((N : ℝ) / (l1 / 2) ^ 60) := by ring
      have hrat_eq4 : 4 * (N : ℝ) / (l1 / 2) ^ 60 = 4 * ((N : ℝ) / (l1 / 2) ^ 60) := by ring
      exact le_trans hT_R (max_le (by linarith only [hL_tiny, h1le, hrat_eq4])
        (by linarith only [hdiv_le, h1, h1le, hrat_eq, hrat_eq4]))
    have hT_lo : (N : ℝ) / (4 * l1) ^ 60 ≤ (T : ℝ) := by
      have hdiv_ge : (N : ℝ) / (4 * l1) ^ 60 ≤ ((p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1 : ℕ) : ℝ) := by
        have hsh_pos : 0 < 2 ^ (60 * (natEnc p.N1hat).length) := Nat.one_le_two_pow
        have hmod := Nat.div_add_mod p.n (2 ^ (60 * (natEnc p.N1hat).length))
        have hlt := Nat.mod_lt p.n hsh_pos
        have hnat : p.n ≤ (p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1) * 2 ^ (60 * (natEnc p.N1hat).length) := by
          rw [Nat.add_mul, Nat.one_mul, mul_comm (p.n / _)]; omega
        have hcast : (p.n : ℝ) ≤ ((p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1 : ℕ) : ℝ) *
            ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [div_le_iff₀ (by positivity : 0 < (4 * l1) ^ 60)]
        have h1 := mul_le_mul_of_nonneg_left hsh_hi (Nat.cast_nonneg (α := ℝ) (p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1))
        linarith only [hn_lo, hcast, h1]
      have hle_n : (N : ℝ) / (4 * l1) ^ 60 ≤ (p.n : ℝ) := by
        have h1 : 1 ≤ (4 * l1) ^ 60 := one_le_pow₀ (by linarith only [hl1])
        have h2 : (N : ℝ) / (4 * l1) ^ 60 ≤ (N : ℝ) := div_le_self (by positivity) h1
        linarith only [h2, hn_lo]
      have hT_ge : min (p.n : ℝ) ((p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
        have : min p.n (p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1) ≤ T := by
          unfold T thm2BatchT; exact min_le_min_left p.n (le_max_right _ _)
        have hcast : ((min p.n (p.n / 2 ^ (60 * (natEnc p.N1hat).length) + 1) : ℕ) : ℝ) ≤ (T : ℝ) :=
          Nat.cast_le.mpr this
        rw [Nat.cast_min] at hcast; exact hcast
      exact le_trans (le_min hle_n hdiv_ge) hT_ge
    have hD_le : (D : ℝ) ≤ 16 * (N : ℝ) * l1 / (l1 / 2) ^ 60 := by
      have h1 := logApprox_le_T_mul_log2_succ L T p.n
      have hlog : (Nat.log 2 p.n + 1 : ℝ) ≤ 4 * l1 := by
        have hle : Nat.log 2 p.n + 1 ≤ L := by
          have hn1 : 1 ≤ p.n := hpre.1
          have hpow : 2 ^ Nat.log 2 p.n ≤ p.n := Nat.pow_log_le_self 2 (by omega)
          have hlt : p.n < 2 ^ (natEnc p.n).length := TapeSubroutines.lt_two_pow_natEnc_length p.n
          have hlt2 : Nat.log 2 p.n < (natEnc p.n).length :=
            (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpow hlt)
          dsimp only [L]; omega
        exact le_trans (by exact_mod_cast hle) hL_le
      have hcast : (D : ℝ) ≤ (T : ℝ) * ((Nat.log 2 p.n : ℝ) + 1) := by
        have : (D : ℝ) ≤ ((T * (Nat.log 2 p.n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
        push_cast at this; exact this
      calc (D : ℝ) ≤ (T : ℝ) * ((Nat.log 2 p.n : ℝ) + 1) := hcast
        _ ≤ (4 * (N : ℝ) / (l1 / 2) ^ 60) * (4 * l1) := mul_le_mul hT_hi hlog (by positivity) (by positivity)
        _ = 16 * (N : ℝ) * l1 / (l1 / 2) ^ 60 := by ring
    -- Simplify `(l1 / 2)^60`: `16 * N * l1 / (l1 / 2)^60 = 16 * 2^60 * N / l1^59 ≤ 10^20 * N / l1^59`
    have hD_simp : (D : ℝ) ≤ 10 ^ 20 * (N : ℝ) / l1 ^ 59 := by
      have h260 : (16 : ℝ) * 2 ^ 60 ≤ 10 ^ 20 := by norm_num
      have hrew : 16 * (N : ℝ) * l1 / (l1 / 2) ^ 60 = (16 * 2 ^ 60) * ((N : ℝ) / l1 ^ 59) := by
        field_simp [hl1_pos.ne']
      rw [hrew] at hD_le
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
      calc (D : ℝ) ≤ (16 * 2 ^ 60) * ((N : ℝ) / l1 ^ 59) := hD_le
        _ ≤ 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := mul_le_mul_of_nonneg_right h260 hnn
        _ = 10 ^ 20 * (N : ℝ) / l1 ^ 59 := by ring
    have hΔ_le : (Δ₀ : ℝ) ≤ 10 ^ 38 * l1 ^ 61 := by
      have hdef : Δ₀ = (6 * p.n * (L + 1)) / T + 2 := rfl
      have hdiv : (((6 * p.n * (L + 1)) / T : ℕ) : ℝ) ≤ (6 * (p.n : ℝ) * ((L : ℝ) + 1)) / (T : ℝ) := by
        have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_lo, show (0 : ℝ) < (N : ℝ) / (4 * l1) ^ 60 by positivity]
        rw [le_div_iff₀ hTpos]
        have : ((6 * p.n * (L + 1)) / T) * T ≤ 6 * p.n * (L + 1) := Nat.div_mul_le_self _ _
        have hcast : (((6 * p.n * (L + 1)) / T : ℕ) : ℝ) * (T : ℝ) ≤ ((6 * p.n * (L + 1) : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at hcast; exact hcast
      have hnum : 6 * (p.n : ℝ) * ((L : ℝ) + 1) ≤ 60 * (N : ℝ) * l1 := by
        have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hpn_nn : (0 : ℝ) ≤ (p.n : ℝ) := Nat.cast_nonneg _
        nlinarith only [hn_hi, hL_le, hl1, hLnn, hpn_nn, hN_pos]
      have h1 : (6 * (p.n : ℝ) * ((L : ℝ) + 1)) / (T : ℝ) ≤ (60 * (N : ℝ) * l1) / ((N : ℝ) / (4 * l1) ^ 60) :=
        div_le_div₀ (by positivity) hnum (by positivity) hT_lo
      have h2 : (60 * (N : ℝ) * l1) / ((N : ℝ) / (4 * l1) ^ 60) = 60 * 4 ^ 60 * l1 ^ 61 := by
        field_simp [hN_pos.ne', hl1_pos.ne']
      have h3 : (60 : ℝ) * 4 ^ 60 + 2 ≤ 10 ^ 38 := by norm_num
      have hΔ_R : (Δ₀ : ℝ) = (((6 * p.n * (L + 1)) / T : ℕ) : ℝ) + 2 := by rw [hdef]; push_cast; ring
      have hl61 : (1 : ℝ) ≤ l1 ^ 61 := one_le_pow₀ (by linarith only [hl1])
      nlinarith only [hdiv, h1, h2, h3, hΔ_R, hl61]
    have hspan_le : (span : ℝ) ≤ 3 * 10 ^ 38 * l1 ^ 61 := by
      have hsp : (span : ℝ) = 2 * (Δ₀ : ℝ) + 1 := by dsimp only [span]; push_cast; ring
      have hl61 : (1 : ℝ) ≤ l1 ^ 61 := one_le_pow₀ (by linarith only [hl1])
      linarith only [hsp, hΔ_le, hl61]
    have hJ_le : (J : ℝ) ≤ 2 * (N : ℝ) / l1 ^ (2 * cParam + 11) := by
      have hW2_pos : 0 < (p.W2 : ℝ) := lt_of_lt_of_le (by positivity) hW2_lo
      have hdiv : (J : ℝ) ≤ (p.n : ℝ) / (p.W2 : ℝ) := by
        rw [le_div_iff₀ hW2_pos]
        exact_mod_cast Nat.div_mul_le_self p.n p.W2
      exact le_trans hdiv (div_le_div₀ (by positivity) hn_hi (by positivity) hW2_lo)
    have hW2_91 : (l1 : ℝ) ^ 91 ≤ l1 ^ (2 * cParam + 11) :=
      pow_le_pow_right₀ (by linarith only [hl1]) (by dsimp only [cParam]; decide)
    have hJ_91 : (J : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 :=
      le_trans hJ_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hW2_91)
    have hz0_le : (z₀ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (z₀ : ℝ) ≤ Real.sqrt (p.n : ℝ) := natSqrt_cast_le_realSqrt p.n
      have h2 : Real.sqrt (p.n : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hn_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hnn := Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)
      nlinarith only [h1, h2, hsq2, hnn]
    have hSq_le : (Sq : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.sqrt (2 * p.n) : ℝ) ≤ Real.sqrt ((2 * p.n : ℕ) : ℝ) := natSqrt_cast_le_realSqrt _
      have h2 : ((2 * p.n : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by push_cast; linarith only [hn_hi]
      have h3 : Real.sqrt ((2 * p.n : ℕ) : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow (N : ℝ)] at h3
      have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      have hSqR : (Sq : ℝ) = (Nat.sqrt (2 * p.n) : ℝ) + 1 := by dsimp only [Sq]; push_cast; ring
      linarith only [h1, h3, hN12, hSqR]
    -- Use `h150 : l1^150 ≤ N^(1/4)` to fold every `N^(1/2) * poly(l1)` and `N^(3/4) * poly(l1)` into `N / l1^59`!
    have hN34_le : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 80 ≤ (max Csq 1) * ((N : ℝ) / l1 ^ 2) := by
      have hsqB' : ‖(N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 80‖ ≤ Csq * ‖(N : ℝ) / l1 ^ 2‖ := by
        simpa only [show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hsqB
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsqB'
      have hle : Csq ≤ max Csq 1 := le_max_left _ _
      exact le_trans hsqB' (mul_le_mul_of_nonneg_right hle (by positivity))
    have hN12_div : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / l1 ^ 150 := by
      rw [le_div_iff₀ (by positivity : 0 < l1 ^ 150)]
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left h150 (by positivity)
      rw [← Real.rpow_add hN_pos] at h1
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      rw [Real.rpow_one] at h2; exact le_trans h1 h2
    have h1_div : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 150 := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      linarith only [this, hN12_div]
    have hD_E_le : (D_E : ℝ) ≤ 10 ^ 40 * (N : ℝ) / l1 ^ 28 := by
      have hlogSq : (Nat.log 2 Sq + 1 : ℝ) ≤ 5 * l1 := by
        have h1 := natLog2_le_two_mul_log_add (x := Sq)
        have h2 : Real.log ((Sq : ℝ) + 2) ≤ 2 * l1 := by
          have hlt : (Sq : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
            have hN12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            nlinarith only [hSq_le, hN12, hN1000]
          have hlg := Real.log_le_log (by positivity) hlt
          rw [Real.log_pow] at hlg; push_cast at hlg; change Real.log ((Sq : ℝ) + 2) ≤ 2 * Real.log (N : ℝ); linarith only [hlg]
        have h3 : (Nat.log 2 Sq : ℝ) ≤ (Nat.log 2 (Sq + 1) : ℝ) :=
          Nat.cast_le.mpr (Nat.log_mono_right (Nat.le_succ _))
        linarith only [h1, h2, h3, hl1]
      have hinner : (Sq : ℝ) + (J : ℝ) * ((Nat.log 2 Sq : ℝ) + 1) ≤ 13 * (N : ℝ) / l1 ^ 90 := by
        have h150_90 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 90 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h1 : (Sq : ℝ) ≤ 3 * (N : ℝ) / l1 ^ 90 := by
          have ha : (Sq : ℝ) ≤ 3 * ((N : ℝ) / l1 ^ 150) := by linarith only [hSq_le, hN12_div]
          linarith only [ha, h150_90, show 3 * (N : ℝ) / l1 ^ 90 = 3 * ((N : ℝ) / l1 ^ 90) by ring]
        have h2 : (J : ℝ) * ((Nat.log 2 Sq : ℝ) + 1) ≤ 10 * (N : ℝ) / l1 ^ 90 := by
          have ha := mul_le_mul hJ_91 hlogSq (by positivity) (by positivity)
          have hb : 2 * (N : ℝ) / l1 ^ 91 * (5 * l1) = 10 * (N : ℝ) / l1 ^ 90 := by
            field_simp [hl1_pos.ne']; ring
          linarith only [ha, hb]
        linarith only [h1, h2, show 3 * (N : ℝ) / l1 ^ 90 + 10 * (N : ℝ) / l1 ^ 90 = 13 * (N : ℝ) / l1 ^ 90 by ring]
      have hcast : (D_E : ℝ) = 2 * (span : ℝ) * (p.W2.divisors.card : ℝ) *
          ((Sq : ℝ) + (J : ℝ) * ((Nat.log 2 Sq : ℝ) + 1)) := by dsimp only [D_E]; push_cast; ring
      rw [hcast]
      have hprod : 2 * (span : ℝ) * (p.W2.divisors.card : ℝ) ≤ 6 * 10 ^ 38 * l1 ^ 62 := by
        have h1 := mul_le_mul (by linarith only [hspan_le] : 2 * (span : ℝ) ≤ 6 * 10 ^ 38 * l1 ^ 61) hdivW2 (by positivity) (by positivity)
        linarith only [h1, show 6 * 10 ^ 38 * l1 ^ 61 * l1 = 6 * 10 ^ 38 * l1 ^ 62 by ring]
      have htot := mul_le_mul hprod hinner (by positivity) (by positivity)
      have hrew : 6 * 10 ^ 38 * l1 ^ 62 * (13 * (N : ℝ) / l1 ^ 90) = 78 * 10 ^ 38 * ((N : ℝ) / l1 ^ 28) := by
        field_simp [hl1_pos.ne']; ring
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
      linarith only [htot, hrew, hnn, show 10 ^ 40 * (N : ℝ) / l1 ^ 28 = 10 ^ 40 * ((N : ℝ) / l1 ^ 28) by ring]
    -- Now every quantity (`M₀`, `D`, `K`, `Np`) is `≤ O(N / l1^59)`!
    have hM0_le : (M₀ : ℝ) ≤ 10 ^ 21 * (N : ℝ) / l1 ^ 59 := by
      have hdef : M₀ = max (2 * (D + 1)) (Nat.sqrt (8 * p.n * L) + 2) := rfl
      have h1_59' : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 59 := le_trans h1_div
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have h1 : (2 * ((D : ℝ) + 1)) ≤ 10 ^ 21 * (N : ℝ) / l1 ^ 59 := by
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
        linarith only [hD_simp, h1_59', hnn,
          show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring,
          show 10 ^ 21 * (N : ℝ) / l1 ^ 59 = 10 ^ 21 * ((N : ℝ) / l1 ^ 59) by ring]
      have h2 : ((Nat.sqrt (8 * p.n * L) + 2 : ℕ) : ℝ) ≤ 10 ^ 21 * (N : ℝ) / l1 ^ 59 := by
        have ha : (Nat.sqrt (8 * p.n * L) : ℝ) ≤ Real.sqrt ((8 * p.n * L : ℕ) : ℝ) := natSqrt_cast_le_realSqrt _
        have hb : ((8 * p.n * L : ℕ) : ℝ) ≤ 64 * (N : ℝ) * l1 := by
          push_cast
          have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          have hpnn : (0 : ℝ) ≤ (p.n : ℝ) := Nat.cast_nonneg _
          nlinarith only [hn_hi, hL_le, hLnn, hpnn, hl1, hN_pos]
        have hc : Real.sqrt ((8 * p.n * L : ℕ) : ℝ) ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
          calc Real.sqrt ((8 * p.n * L : ℕ) : ℝ) ≤ Real.sqrt (64 * (N : ℝ) * l1) := Real.sqrt_le_sqrt hb
            _ = 8 * Real.sqrt (N : ℝ) * Real.sqrt l1 := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 64 = 8 by norm_num]
            _ ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
                rw [Real.sqrt_eq_rpow (N : ℝ)]
                have hsq1 : Real.sqrt l1 ≤ l1 := by rw [Real.sqrt_le_left (by linarith only [hl1])]; nlinarith only [hl1]
                have hnn := Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)
                nlinarith only [hsq1, hnn]
        have hd : 8 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ≤ 8 * (N : ℝ) / l1 ^ 149 := by
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN12_div (by norm_num : (0 : ℝ) ≤ 8)) hl1_pos.le
          have hrew : 8 * ((N : ℝ) / l1 ^ 150) * l1 = 8 * (N : ℝ) / l1 ^ 149 := by field_simp [hl1_pos.ne']
          linarith only [hmul, hrew]
        have he : 8 * (N : ℝ) / l1 ^ 149 ≤ 8 * (N : ℝ) / l1 ^ 59 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
        push_cast
        linarith only [ha, hc, hd, he, h1_59', hnn,
          show 8 * (N : ℝ) / l1 ^ 59 = 8 * ((N : ℝ) / l1 ^ 59) by ring,
          show 10 ^ 21 * (N : ℝ) / l1 ^ 59 = 10 ^ 21 * ((N : ℝ) / l1 ^ 59) by ring]
      have hcast : (M₀ : ℝ) = max (2 * ((D : ℝ) + 1)) ((Nat.sqrt (8 * p.n * L) + 2 : ℕ) : ℝ) := by
        rw [hdef, Nat.cast_max]; push_cast; ring_nf
      rw [hcast]; exact max_le h1 h2
    have hK_le : (K : ℝ) ≤ 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 := by
      have h1 : ((z₀ : ℝ) + 1) * (W : ℝ) ≤ 15 * (N : ℝ) / l1 ^ 149 := by
        have ha : (z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) / l1 ^ 150 := by
          linarith only [hz0_le, hN12_div, h1_div, show 3 * (N : ℝ) / l1 ^ 150 = 3 * ((N : ℝ) / l1 ^ 150) by ring]
        have hb := mul_le_mul ha hW_le (Nat.cast_nonneg W) (by positivity)
        have hrew : 3 * (N : ℝ) / l1 ^ 150 * (5 * l1) = 15 * (N : ℝ) / l1 ^ 149 := by field_simp [hl1_pos.ne']; ring
        linarith only [hb, hrew]
      have h2 : 15 * (N : ℝ) / l1 ^ 149 ≤ 15 * (N : ℝ) / l1 ^ 59 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
      have h3 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 59 := le_trans h1_div
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have hcast : (K : ℝ) = (D : ℝ) + 1 + ((z₀ : ℝ) + 1) * (W : ℝ) := by dsimp only [K]; push_cast; ring
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
      linarith only [hcast, hD_simp, h1, h2, h3, hnn,
        show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring,
        show 15 * (N : ℝ) / l1 ^ 59 = 15 * ((N : ℝ) / l1 ^ 59) by ring,
        show 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
    have hNp_le : (Np : ℝ) ≤ 3 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 := by
      have h3 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 59 := le_trans h1_div
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have hcast : (Np : ℝ) = 2 * ((D : ℝ) + 1) + 1 := by dsimp only [Np]; push_cast; ring
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
      linarith only [hcast, hD_simp, h3, hnn,
        show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring,
        show 3 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 3 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
    have hNall_le : (N_all : ℝ) ≤ 2 * 10 ^ 40 * (N : ℝ) / l1 ^ 28 := by
      have h150_28 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 28 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
      have h1 : (z₀ : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 28 := by
        have hle := le_trans hN12_div h150_28
        linarith only [hz0_le, hle, show 2 * (N : ℝ) / l1 ^ 28 = 2 * ((N : ℝ) / l1 ^ 28) by ring]
      have h2 : (J : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 28 :=
        le_trans hJ_91 (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have h3 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 28 := le_trans h1_div h150_28
      have h4 : (D : ℝ) ≤ 10 ^ 20 * (N : ℝ) / l1 ^ 28 :=
        le_trans hD_simp (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have hcast : (N_all : ℝ) = (D_E : ℝ) + (D : ℝ) + (z₀ : ℝ) + (J : ℝ) + 1 := by dsimp only [N_all]; push_cast; ring
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
      linarith only [hcast, hD_E_le, h4, h1, h2, h3, hnn,
        show 10 ^ 40 * (N : ℝ) / l1 ^ 28 = 10 ^ 40 * ((N : ℝ) / l1 ^ 28) by ring,
        show 10 ^ 20 * (N : ℝ) / l1 ^ 28 = 10 ^ 20 * ((N : ℝ) / l1 ^ 28) by ring,
        show 2 * (N : ℝ) / l1 ^ 28 = 2 * ((N : ℝ) / l1 ^ 28) by ring,
        show 2 * 10 ^ 40 * (N : ℝ) / l1 ^ 28 = 2 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) by ring]
    -- Helper: `mulTimeBound M k ≤ Cm * (k + 1) * (log(k + 2) + 1)` on our small & large arguments
    have hMul_small : ∀ k : ℕ, (k : ℝ) ≤ 3000 * l1 → (mulTimeBound M k : ℝ) ≤ 4000 * Cm * l1 ^ 2 := by
      intro k hk
      have h1 := hM_lin k
      have hlog : Real.log ((k : ℝ) + 2) + 1 ≤ l1 := by
        have ha : Real.log ((k : ℝ) + 2) ≤ Real.log (3002 * l1) := Real.log_le_log (by positivity) (by linarith)
        have hb : Real.log (3002 * l1) ≤ 3002 * l1 / 10000 + 9 := by
          have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hl1] : 0 < 3002 * l1) (by norm_num : (0 : ℝ) < 10000))
          rw [Real.log_div (by linarith only [hl1]) (by norm_num)] at h2
          have hlog104 : Real.log 10000 ≤ 10 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h2e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
              rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) h2e 10
            norm_num at h10; linarith only [h10]
          linarith only [h2, hlog104]
        linarith only [ha, hb, hl1]
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) + 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
        linarith only [Real.log_nonneg this]
      have hCm_k : Cm * ((k : ℝ) + 1) ≤ Cm * (4000 * l1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hk, hl1]) (by linarith only [hCm1])
      calc (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1) := h1
        _ ≤ Cm * (4000 * l1) * l1 := mul_le_mul hCm_k hlog hlog_nn (by nlinarith only [hCm1, hl1])
        _ = 4000 * Cm * l1 ^ 2 := by ring
    have hMul_2NB : (mulTimeBound M (2 * Np * B) : ℝ) ≤ 10 ^ 26 * Cm * (N : ℝ) / l1 ^ 57 := by
      have hdiv58_nn : 0 ≤ (N : ℝ) / l1 ^ 58 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 58)
      have harg : ((2 * Np * B : ℕ) : ℝ) ≤ 10 ^ 24 * (N : ℝ) / l1 ^ 58 := by
        push_cast
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hNp_le (by norm_num : (0 : ℝ) ≤ 2)) hB_le
          (Nat.cast_nonneg B) (by positivity)
        have hrew : 2 * (3 * 10 ^ 20 * (N : ℝ) / l1 ^ 59) * (1500 * l1) = 9 * 10 ^ 23 * ((N : ℝ) / l1 ^ 58) := by
          field_simp [hl1_pos.ne']; ring
        have hrew2 : 10 ^ 24 * (N : ℝ) / l1 ^ 58 = 10 ^ 24 * ((N : ℝ) / l1 ^ 58) := by ring
        linarith only [h1, hrew, hrew2, hdiv58_nn]
      have hlog : Real.log (((2 * Np * B : ℕ) : ℝ) + 2) + 1 ≤ 4 * l1 := by
        have hle : ((2 * Np * B : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
          have ha : 10 ^ 24 ≤ l1 ^ 58 := by
            have h1' : (20000 : ℝ) ^ 58 ≤ l1 ^ 58 := pow_le_pow_left₀ (by norm_num) hl1 58
            have h2' : (10 ^ 24 : ℝ) ≤ (20000 : ℝ) ^ 58 := by norm_num
            linarith only [h1', h2']
          have hb : 10 ^ 24 * (N : ℝ) / l1 ^ 58 ≤ (N : ℝ) := by
            rw [div_le_iff₀ (pow_pos hl1_pos 58)]; nlinarith only [ha, hN_pos]
          have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith only [harg, hb, hN1000]
        have h2 := Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) (2 * Np * B)]) hle
        rw [Real.log_pow, Nat.cast_ofNat] at h2
        have h2' : Real.log (((2 * Np * B : ℕ) : ℝ) + 2) ≤ 2 * l1 := h2
        linarith only [h2', hl1]
      have h1 := hM_lin (2 * Np * B)
      have h1div : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 58 := le_trans h1_div
        (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 58) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have hlog_nn : 0 ≤ Real.log (((2 * Np * B : ℕ) : ℝ) + 2) + 1 := by
        have : (1 : ℝ) ≤ ((2 * Np * B : ℕ) : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) (2 * Np * B)]
        linarith only [Real.log_nonneg this]
      have hdiv57_nn : 0 ≤ (N : ℝ) / l1 ^ 57 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 57)
      have harg1 : ((2 * Np * B : ℕ) : ℝ) + 1 ≤ 2 * 10 ^ 24 * (N : ℝ) / l1 ^ 58 := by
        have ha : 10 ^ 24 * (N : ℝ) / l1 ^ 58 = 10 ^ 24 * ((N : ℝ) / l1 ^ 58) := by ring
        have hb : 2 * 10 ^ 24 * (N : ℝ) / l1 ^ 58 = 2 * 10 ^ 24 * ((N : ℝ) / l1 ^ 58) := by ring
        linarith only [harg, h1div, ha, hb]
      have h2div_nn : 0 ≤ 2 * 10 ^ 24 * (N : ℝ) / l1 ^ 58 := by
        rw [show 2 * 10 ^ 24 * (N : ℝ) / l1 ^ 58 = 2 * 10 ^ 24 * ((N : ℝ) / l1 ^ 58) by ring]
        linarith only [hdiv58_nn]
      calc (mulTimeBound M (2 * Np * B) : ℝ)
          ≤ Cm * (((2 * Np * B : ℕ) : ℝ) + 1) * (Real.log (((2 * Np * B : ℕ) : ℝ) + 2) + 1) := h1
        _ ≤ Cm * (2 * 10 ^ 24 * (N : ℝ) / l1 ^ 58) * (4 * l1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left harg1 (by linarith only [hCm1]))
              hlog hlog_nn (mul_nonneg (by linarith only [hCm1]) h2div_nn)
        _ = 8 * 10 ^ 24 * Cm * (N : ℝ) / l1 ^ 57 := by field_simp [hl1_pos.ne']; ring
        _ ≤ 10 ^ 26 * Cm * (N : ℝ) / l1 ^ 57 := by
            have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 57) := mul_nonneg (by linarith only [hCm1]) hdiv57_nn
            have ha : 8 * 10 ^ 24 * Cm * (N : ℝ) / l1 ^ 57 = 8 * 10 ^ 24 * (Cm * ((N : ℝ) / l1 ^ 57)) := by ring
            have hb : 10 ^ 26 * Cm * (N : ℝ) / l1 ^ 57 = 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 57)) := by ring
            linarith only [hnn, ha, hb]
    have hlogK_le : (Nat.log 2 (K + 1) + 2 : ℝ) ≤ 5 * l1 := by
      have h1 := natLog2_le_two_mul_log_add (x := K)
      have hle : (K : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
        have ha : (2 * 10 ^ 20 : ℝ) ≤ l1 ^ 59 := by
          have h1' : (20000 : ℝ) ^ 59 ≤ l1 ^ 59 := pow_le_pow_left₀ (by norm_num) hl1 59
          have h2' : (2 * 10 ^ 20 : ℝ) ≤ (20000 : ℝ) ^ 59 := by norm_num
          linarith only [h1', h2']
        have hb : 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 ≤ (N : ℝ) := by
          rw [div_le_iff₀ (pow_pos hl1_pos 59)]; nlinarith only [ha, hN_pos]
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith only [hK_le, hb, hN1000]
      have h2 := Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) K]) hle
      rw [Real.log_pow, Nat.cast_ofNat] at h2
      have h2' : Real.log ((K : ℝ) + 2) ≤ 2 * l1 := h2
      linarith only [h1, h2', hl1]
    have hlogNall_le : (Nat.log 2 (3 * N_all + 1) + 2 : ℝ) ≤ 5 * l1 := by
      have h1 := natLog2_le_two_mul_log_add (x := 3 * N_all)
      have hle : ((3 * N_all : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
        push_cast
        have ha : (6 * 10 ^ 40 : ℝ) ≤ l1 ^ 28 := by
          have h1' : (20000 : ℝ) ^ 28 ≤ l1 ^ 28 := pow_le_pow_left₀ (by norm_num) hl1 28
          have h2' : (6 * 10 ^ 40 : ℝ) ≤ (20000 : ℝ) ^ 28 := by norm_num
          linarith only [h1', h2']
        have hb : 6 * 10 ^ 40 * (N : ℝ) / l1 ^ 28 ≤ (N : ℝ) := by
          rw [div_le_iff₀ (pow_pos hl1_pos 28)]; nlinarith only [ha, hN_pos]
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h3N : 3 * (N_all : ℝ) ≤ 6 * 10 ^ 40 * (N : ℝ) / l1 ^ 28 := by
          linarith only [hNall_le, show 3 * (2 * 10 ^ 40 * (N : ℝ) / l1 ^ 28) = 6 * 10 ^ 40 * (N : ℝ) / l1 ^ 28 by ring]
        nlinarith only [h3N, hb, hN1000]
      have h2 := Real.log_le_log (by linarith only [Nat.cast_nonneg (α := ℝ) (3 * N_all)]) hle
      rw [Real.log_pow, Nat.cast_ofNat] at h2
      have h2' : Real.log (((3 * N_all : ℕ) : ℝ) + 2) ≤ 2 * l1 := h2
      linarith only [h1, h2', hl1]
    -- Combine all 5 time terms and 4 space terms cleanly!
    have h1_59 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 59 := le_trans h1_div
      (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 59) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
    have h59_to_2 : ∀ d : ℕ, 2 ≤ d → (N : ℝ) / l1 ^ d ≤ (N : ℝ) / l1 ^ 2 := fun d hd =>
      div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 2) (pow_le_pow_right₀ (by linarith only [hl1]) hd)
    have hM2Wb : (mulTimeBound M (2 * Wbig) : ℝ) ≤ 4000 * Cm * l1 ^ 2 :=
      hMul_small (2 * Wbig) (by push_cast; linarith only [hWbig_le, hl1])
    have hM10Wb : (mulTimeBound M (10 * Wbig + 60) : ℝ) ≤ 4000 * Cm * l1 ^ 2 :=
      hMul_small (10 * Wbig + 60) (by push_cast; linarith only [hWbig_le, hl1])
    have hM2B : (mulTimeBound M (2 * B) : ℝ) ≤ 4000 * Cm * l1 ^ 2 :=
      hMul_small (2 * B) (by push_cast; linarith only [hB_le, hl1])
    have hM200W : (mulTimeBound M (200 * W + 400) : ℝ) ≤ 4000 * Cm * l1 ^ 2 :=
      hMul_small (200 * W + 400) (by push_cast; linarith only [hW_le, hl1])
    have hCmax1 : (1 : ℝ) ≤ max Csq 1 := le_max_right _ _
    have hTnat : (tmBatchPrimeCount M).timeOf (p.n, (p.W2, T)) ≤
        10 ^ 17 * (z₀ + 1) * (Nat.sqrt z₀ + 1) * W ^ 2 +
        3 * 10 ^ 46 * (M₀ + 1) * Wbig ^ 27 * (mulTimeBound M (2 * Wbig) + 1) +
        3 * 10 ^ 39 *
          ((D + 1) * Wbig ^ 3 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
           (z₀ + 1) * Wbig ^ 2 * (mulTimeBound M (10 * Wbig + 60) + Wbig ^ 2) +
           K * (Wbig * mulTimeBound M (10 * Wbig + 60) + Wbig ^ 3 + Wbig * (Nat.log 2 (K + 1) + 2)) +
           Wbig ^ 2 * (mulTimeBound M (2 * Np * B) + Np * (B * mulTimeBound M (2 * B) + B ^ 3) + 3 * K)) +
        2 * 10 ^ 37 * ((z₀ + 1) * (span + 1) + D_E + J + 1) * W ^ 2 *
          (mulTimeBound M (200 * W + 400) + W ^ 2) +
        10 ^ 18 * (N_all + 1) * (Nat.log 2 (3 * N_all + 1) + 2) * W := hcost.1
    have hSnat : (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, T)) ≤
        10 ^ 41 * (Wbig ^ 27 + mulTimeBound M (2 * Wbig) * maxPushCount M.tm) +
        10 ^ 5 * (mulTimeBound M (2 * Np * B) * maxPushCount M.tm) +
        10 ^ 14 * (mulTimeBound M (200 * W + 400) * maxPushCount M.tm + Wbig ^ 2) +
        10 ^ 14 * (Np * B + K * Wbig + (z₀ + span + D_E + D + J + 1) * W) := hcost.2
    have hTcast : ((tmBatchPrimeCount M).timeOf (p.n, (p.W2, T)) : ℝ) ≤
        10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 +
        3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) +
        3 * 10 ^ 39 *
          (((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
           ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
           (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) +
           (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ))) +
        2 * 10 ^ 37 * (((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1) * (W : ℝ) ^ 2 *
          ((mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2) +
        10 ^ 18 * ((N_all : ℝ) + 1) * ((Nat.log 2 (3 * N_all + 1) : ℝ) + 2) * (W : ℝ) := by
      exact_mod_cast hTnat
    have hScast : ((tmBatchPrimeCount M).spaceOf (p.n, (p.W2, T)) : ℝ) ≤
        10 ^ 41 * ((Wbig : ℝ) ^ 27 + (mulTimeBound M (2 * Wbig) : ℝ) * (maxPushCount M.tm : ℝ)) +
        10 ^ 5 * ((mulTimeBound M (2 * Np * B) : ℝ) * (maxPushCount M.tm : ℝ)) +
        10 ^ 14 * ((mulTimeBound M (200 * W + 400) : ℝ) * (maxPushCount M.tm : ℝ) + (Wbig : ℝ) ^ 2) +
        10 ^ 14 * ((Np : ℝ) * (B : ℝ) + (K : ℝ) * (Wbig : ℝ) + ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ)) := by
      exact_mod_cast hSnat
    -- Bound each of the 5 time terms by `C_i * Cm * (max Csq 1) * (N / l1^2)`:
    have hT1 : 10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 ≤
        10 ^ 20 * (N : ℝ) / l1 ^ 2 := by
      have hprod : ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) ≤ 9 * (N : ℝ) / l1 ^ 150 := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        have ha : (z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have h12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
          linarith only [hz0_le, h12]
        have hb : (Nat.sqrt z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 : (Nat.sqrt z₀ : ℝ) ≤ Real.sqrt (z₀ : ℝ) := natSqrt_cast_le_realSqrt z₀
          have h2 : Real.sqrt (z₀ : ℝ) ≤ Real.sqrt (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hz0_le
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at h2
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          have h14 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
          have hmul4 : (1 : ℝ) / 2 * ((1 : ℝ) / 2) = 1 / 4 := by norm_num
          rw [hmul4] at h2
          have h3 : Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hsq2 (by linarith only [h14])
          linarith only [h1, h2, h3, h14]
        have hc := mul_le_mul ha hb (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        have hd : 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (3 * (N : ℝ) ^ ((1 : ℝ) / 4)) = 9 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          have hadd : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hN_pos]; norm_num
          calc 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (3 * (N : ℝ) ^ ((1 : ℝ) / 4))
              = 9 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = 9 * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hadd]
        have he : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / l1 ^ 150 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 150)]
          calc (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 150 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left h150 (Real.rpow_nonneg hN_pos.le _)
            _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        have h9 : 9 * ((N : ℝ) / l1 ^ 150) = 9 * (N : ℝ) / l1 ^ 150 := by ring
        linarith only [hc, hd, he, h9]
      have hW2 : (W : ℝ) ^ 2 ≤ 25 * l1 ^ 2 := by nlinarith only [hW_le, Nat.cast_nonneg (α := ℝ) W, hl1]
      have htot := mul_le_mul hprod hW2 (sq_nonneg _) (by positivity)
      have hrew : 9 * (N : ℝ) / l1 ^ 150 * (25 * l1 ^ 2) = 225 * ((N : ℝ) / l1 ^ 148) := by
        field_simp [hl1_pos.ne']; ring
      have h148 := h59_to_2 148 (by decide)
      have hrew2 : 10 ^ 20 * (N : ℝ) / l1 ^ 2 = 10 ^ 20 * ((N : ℝ) / l1 ^ 2) := by ring
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg l1)
      linarith only [htot, hrew, h148, hrew2, hnn2,
        show 10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 =
          10 ^ 17 * (((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2) by ring]
    have hT2 : 3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) ≤
        10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
      have hM01 : (M₀ : ℝ) + 1 ≤ 2 * 10 ^ 21 * (N : ℝ) / l1 ^ 59 := by
        have ha : 10 ^ 21 * (N : ℝ) / l1 ^ 59 = 10 ^ 21 * ((N : ℝ) / l1 ^ 59) := by ring
        have hb : 2 * 10 ^ 21 * (N : ℝ) / l1 ^ 59 = 2 * 10 ^ 21 * ((N : ℝ) / l1 ^ 59) := by ring
        linarith only [hM0_le, h1_59, ha, hb]
      have hMW : (mulTimeBound M (2 * Wbig) : ℝ) + 1 ≤ 5000 * Cm * l1 ^ 2 := by
        have h1 : (1 : ℝ) ≤ Cm * l1 ^ 2 := one_le_mul_of_one_le_of_one_le hCm1 (by nlinarith only [hl1])
        linarith only [hM2Wb, h1]
      have hW27' : (Wbig : ℝ) ^ 27 ≤ 60 ^ 27 * l1 ^ 27 := by
        calc (Wbig : ℝ) ^ 27 ≤ (60 * l1) ^ 27 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWbig_le 27
          _ = 60 ^ 27 * l1 ^ 27 := mul_pow _ _ _
      have h2 := mul_le_mul (mul_le_mul hM01 hW27' (pow_nonneg (Nat.cast_nonneg _) 27) (by positivity)) hMW
        (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
      have hbig28 : (3 * 10 ^ 46 : ℝ) * (2 * 10 ^ 21) * 60 ^ 27 * 5000 ≤ 10 ^ 10 * l1 ^ 28 := by
        have hnum : (3 * 10 ^ 46 : ℝ) * (2 * 10 ^ 21) * 60 ^ 27 * 5000 ≤ 10 ^ 10 * (20000 : ℝ) ^ 28 := by norm_num
        exact le_trans hnum (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl1 28) (by norm_num))
      have hrew3 : 3 * 10 ^ 46 * (2 * 10 ^ 21 * (N : ℝ) / l1 ^ 59 * (60 ^ 27 * l1 ^ 27) * (5000 * Cm * l1 ^ 2)) =
          ((3 * 10 ^ 46 * (2 * 10 ^ 21) * 60 ^ 27 * 5000) / l1 ^ 28) * (Cm * ((N : ℝ) / l1 ^ 2)) := by
        field_simp [hl1_pos.ne']
      have hdiv28 : (3 * 10 ^ 46 * (2 * 10 ^ 21) * 60 ^ 27 * 5000) / l1 ^ 28 ≤ 10 ^ 10 := by
        rw [div_le_iff₀ (pow_pos hl1_pos 28)]; exact hbig28
      have hmul3 : 3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) ≤
          3 * 10 ^ 46 * (2 * 10 ^ 21 * (N : ℝ) / l1 ^ 59 * (60 ^ 27 * l1 ^ 27) * (5000 * Cm * l1 ^ 2)) := by
        have h := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 46)
        linarith only [h,
          show 3 * 10 ^ 46 * (((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1)) =
            3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) by ring]
      rw [hrew3] at hmul3
      have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCm1]) (div_nonneg hN_pos.le (sq_nonneg l1))
      calc _ ≤ ((3 * 10 ^ 46 * (2 * 10 ^ 21) * 60 ^ 27 * 5000) / l1 ^ 28) * (Cm * ((N : ℝ) / l1 ^ 2)) := hmul3
        _ ≤ 10 ^ 10 * (Cm * ((N : ℝ) / l1 ^ 2)) := mul_le_mul_of_nonneg_right hdiv28 hnn
        _ ≤ 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
            linarith only [hnn, show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
    have hT3 : 3 * 10 ^ 39 *
          (((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
           ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
           (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) +
           (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ))) ≤
        10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
      have hWbig_nn : (0 : ℝ) ≤ (Wbig : ℝ) := Nat.cast_nonneg Wbig
      have hWb2 : (Wbig : ℝ) ^ 2 ≤ 3600 * l1 ^ 2 := by nlinarith only [hWbig_le, hWbig_nn, hl1]
      have hWb3 : (Wbig : ℝ) ^ 3 ≤ 216000 * l1 ^ 3 := by
        have h := pow_le_pow_left₀ hWbig_nn hWbig_le 3
        linarith only [h, show (60 * l1) ^ 3 = 216000 * l1 ^ 3 by ring]
      have hMW2 : (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2 ≤ 8000 * Cm * l1 ^ 2 := by
        have h1 : l1 ^ 2 ≤ Cm * l1 ^ 2 := by nlinarith only [hCm1, sq_nonneg l1]
        linarith only [hM10Wb, hWb2, h1]
      have hnn54 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 54) := mul_nonneg (by linarith only [hCm1]) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 54))
      have hA : ((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) ≤
          10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) := by
        have ha : (D : ℝ) + 1 ≤ 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 := by
          have h1 : 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := by ring
          have h2 : 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := by ring
          linarith only [hD_simp, h1_59, h1, h2]
        have h1 := mul_le_mul (mul_le_mul ha hWb3 (pow_nonneg hWbig_nn 3) (by positivity)) hMW2
          (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
        have hrew : 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 * (216000 * l1 ^ 3) * (8000 * Cm * l1 ^ 2) =
            3456 * 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 54)) := by field_simp [hl1_pos.ne']; ring
        have hrew2 : 10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) = 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by ring
        linarith only [h1, hrew, hrew2, hnn54]
      have hBc : ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) ≤
          10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) := by
        have ha : (z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) / l1 ^ 59 := by
          have h150_59 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 59 :=
            div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 59) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
          have h3 : 3 * (N : ℝ) / l1 ^ 59 = 3 * ((N : ℝ) / l1 ^ 59) := by ring
          linarith only [hz0_le, hN12_div, h150_59, h1_59, h3]
        have h1 := mul_le_mul (mul_le_mul ha hWb2 (sq_nonneg _) (by positivity)) hMW2
          (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
        have hrew : 3 * (N : ℝ) / l1 ^ 59 * (3600 * l1 ^ 2) * (8000 * Cm * l1 ^ 2) =
            864 * 10 ^ 5 * (Cm * ((N : ℝ) / l1 ^ 55)) := by field_simp [hl1_pos.ne']; ring
        have h55 : (N : ℝ) / l1 ^ 55 ≤ (N : ℝ) / l1 ^ 54 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 54) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h55c : Cm * ((N : ℝ) / l1 ^ 55) ≤ Cm * ((N : ℝ) / l1 ^ 54) :=
          mul_le_mul_of_nonneg_left h55 (by linarith only [hCm1])
        have hrew2 : 10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) = 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by ring
        linarith only [h1, hrew, h55c, hrew2, hnn54]
      have hCc : (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 +
            (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) ≤
          10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) := by
        have hbr : (Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 +
            (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2) ≤ 10 ^ 6 * Cm * l1 ^ 3 := by
          have ha : (Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) ≤ 240000 * Cm * l1 ^ 3 := by
            have h := mul_le_mul hWbig_le hM10Wb (Nat.cast_nonneg _) (by linarith only [hl1])
            linarith only [h, show 60 * l1 * (4000 * Cm * l1 ^ 2) = 240000 * Cm * l1 ^ 3 by ring]
          have hb : (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2) ≤ 300 * l1 ^ 2 := by
            have h := mul_le_mul hWbig_le hlogK_le (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by linarith only [hl1])
            linarith only [h, show 60 * l1 * (5 * l1) = 300 * l1 ^ 2 by ring]
          have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
          have hl3c : l1 ^ 3 ≤ Cm * l1 ^ 3 := by nlinarith only [hCm1, pow_nonneg hl1_pos.le 3]
          have hcl3_nn : 0 ≤ Cm * l1 ^ 3 := mul_nonneg (by linarith only [hCm1]) (pow_nonneg hl1_pos.le 3)
          linarith only [ha, hWb3, hb, hl23, hl3c, hcl3_nn,
            show 10 ^ 6 * Cm * l1 ^ 3 = 10 ^ 6 * (Cm * l1 ^ 3) by ring,
            show 240000 * Cm * l1 ^ 3 = 240000 * (Cm * l1 ^ 3) by ring]
        have h1 := mul_le_mul hK_le hbr
          (add_nonneg (add_nonneg (mul_nonneg hWbig_nn (Nat.cast_nonneg _)) (pow_nonneg hWbig_nn 3))
            (mul_nonneg hWbig_nn (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) (by positivity)
        have hrew : 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 * (10 ^ 6 * Cm * l1 ^ 3) =
            2 * 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 56)) := by field_simp [hl1_pos.ne']
        have h56 : (N : ℝ) / l1 ^ 56 ≤ (N : ℝ) / l1 ^ 54 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 54) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h56c : Cm * ((N : ℝ) / l1 ^ 56) ≤ Cm * ((N : ℝ) / l1 ^ 54) :=
          mul_le_mul_of_nonneg_left h56 (by linarith only [hCm1])
        have hrew2 : 10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) = 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by ring
        linarith only [h1, hrew, h56c, hrew2, hnn54]
      have hDc : (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) +
            (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ)) ≤
          10 ^ 36 * Cm * ((N : ℝ) / l1 ^ 54) := by
        have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
        have hB3 : (B : ℝ) ^ 3 ≤ 4 * 10 ^ 9 * l1 ^ 3 := by
          have h := pow_le_pow_left₀ hB_nn hB_le 3
          have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
          linarith only [h, hl3_nn, show (1500 * l1) ^ 3 = 3375 * 10 ^ 6 * l1 ^ 3 by ring]
        have hBM : (B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3 ≤ 10 ^ 10 * Cm * l1 ^ 3 := by
          have ha := mul_le_mul hB_le hM2B (Nat.cast_nonneg _) (by linarith only [hl1])
          have hrew : 1500 * l1 * (4000 * Cm * l1 ^ 2) = 6 * 10 ^ 6 * (Cm * l1 ^ 3) := by ring
          have hl3c : l1 ^ 3 ≤ Cm * l1 ^ 3 := by nlinarith only [hCm1, pow_nonneg hl1_pos.le 3]
          have hcl3 : 0 ≤ Cm * l1 ^ 3 := mul_nonneg (by linarith only [hCm1]) (pow_nonneg hl1_pos.le 3)
          linarith only [ha, hrew, hB3, hl3c, hcl3,
            show 10 ^ 10 * Cm * l1 ^ 3 = 10 ^ 10 * (Cm * l1 ^ 3) by ring]
        have hNpB : (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) ≤
            3 * 10 ^ 30 * Cm * ((N : ℝ) / l1 ^ 56) := by
          have h1 := mul_le_mul hNp_le hBM (add_nonneg (mul_nonneg hB_nn (Nat.cast_nonneg _)) (pow_nonneg hB_nn 3)) (by positivity)
          have hrew : 3 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 * (10 ^ 10 * Cm * l1 ^ 3) =
              3 * 10 ^ 30 * Cm * ((N : ℝ) / l1 ^ 56) := by field_simp [hl1_pos.ne']
          linarith only [h1, hrew]
        have h57 : (N : ℝ) / l1 ^ 57 ≤ (N : ℝ) / l1 ^ 56 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 56) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h59 : (N : ℝ) / l1 ^ 59 ≤ (N : ℝ) / l1 ^ 56 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 56) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have hsum : (mulTimeBound M (2 * Np * B) : ℝ) +
            (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ) ≤
            4 * 10 ^ 30 * Cm * ((N : ℝ) / l1 ^ 56) := by
          have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 56) := mul_nonneg (by linarith only [hCm1]) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 56))
          have ha : (mulTimeBound M (2 * Np * B) : ℝ) ≤ 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 56)) := by
            calc _ ≤ 10 ^ 26 * Cm * (N : ℝ) / l1 ^ 57 := hMul_2NB
              _ = 10 ^ 26 * Cm * ((N : ℝ) / l1 ^ 57) := by ring
              _ ≤ 10 ^ 26 * Cm * ((N : ℝ) / l1 ^ 56) := mul_le_mul_of_nonneg_left h57 (by linarith only [hCm1])
              _ = 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 56)) := by ring
          have hb : 3 * (K : ℝ) ≤ 6 * 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 56)) := by
            have h1 : 3 * (K : ℝ) ≤ 6 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := by
              linarith only [hK_le, show 3 * (2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59) = 6 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
            have h2 : (N : ℝ) / l1 ^ 59 ≤ Cm * ((N : ℝ) / l1 ^ 56) := by
              have hdiv_nn : 0 ≤ (N : ℝ) / l1 ^ 56 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 56)
              nlinarith only [h59, hCm1, hdiv_nn]
            linarith only [h1, h2]
          linarith only [ha, hNpB, hb, hnn,
            show 3 * 10 ^ 30 * Cm * ((N : ℝ) / l1 ^ 56) = 3 * 10 ^ 30 * (Cm * ((N : ℝ) / l1 ^ 56)) by ring,
            show 4 * 10 ^ 30 * Cm * ((N : ℝ) / l1 ^ 56) = 4 * 10 ^ 30 * (Cm * ((N : ℝ) / l1 ^ 56)) by ring]
        have h1 := mul_le_mul hWb2 hsum
          (add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hB_nn (Nat.cast_nonneg _)) (pow_nonneg hB_nn 3))))
            (by linarith only [Nat.cast_nonneg (α := ℝ) K])) (by positivity)
        have hrew : 3600 * l1 ^ 2 * (4 * 10 ^ 30 * Cm * ((N : ℝ) / l1 ^ 56)) =
            144 * 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by field_simp [hl1_pos.ne']; ring
        have hrew2 : 10 ^ 36 * Cm * ((N : ℝ) / l1 ^ 54) = 10 ^ 36 * (Cm * ((N : ℝ) / l1 ^ 54)) := by ring
        linarith only [h1, hrew, hrew2, hnn54]
      have hbig52 : (3 * 10 ^ 39 : ℝ) * (2 * 10 ^ 36) ≤ l1 ^ 52 := by
        have hnum : (3 * 10 ^ 39 : ℝ) * (2 * 10 ^ 36) ≤ (20000 : ℝ) ^ 52 := by norm_num
        exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hl1 52)
      have htot : 3 * 10 ^ 39 *
          (((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
           ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
           (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) +
           (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ))) ≤
          (3 * 10 ^ 39 * (2 * 10 ^ 36)) * (Cm * ((N : ℝ) / l1 ^ 54)) := by
        linarith only [hA, hBc, hCc, hDc, hnn54,
          show 10 ^ 32 * Cm * ((N : ℝ) / l1 ^ 54) = 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) by ring,
          show 10 ^ 36 * Cm * ((N : ℝ) / l1 ^ 54) = 10 ^ 36 * (Cm * ((N : ℝ) / l1 ^ 54)) by ring]
      have hdiv52 : (3 * 10 ^ 39 * (2 * 10 ^ 36)) * (Cm * ((N : ℝ) / l1 ^ 54)) ≤ Cm * ((N : ℝ) / l1 ^ 2) := by
        have hrew : (3 * 10 ^ 39 * (2 * 10 ^ 36)) * (Cm * ((N : ℝ) / l1 ^ 54)) =
            ((3 * 10 ^ 39 * (2 * 10 ^ 36)) / l1 ^ 52) * (Cm * ((N : ℝ) / l1 ^ 2)) := by
          field_simp [hl1_pos.ne']
        rw [hrew]
        have hle1 : (3 * 10 ^ 39 * (2 * 10 ^ 36)) / l1 ^ 52 ≤ 1 := (div_le_one (pow_pos hl1_pos 52)).mpr hbig52
        have hnn2 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCm1]) (div_nonneg hN_pos.le (sq_nonneg l1))
        nlinarith only [hle1, hnn2]
      have hnn2 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCm1]) (div_nonneg hN_pos.le (sq_nonneg l1))
      linarith only [htot, hdiv52, hnn2, show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
    have hT4 : 2 * 10 ^ 37 * (((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1) * (W : ℝ) ^ 2 *
          ((mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2) ≤
        10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
      have hzsp : ((z₀ : ℝ) + 1) * ((span : ℝ) + 1) ≤ 2 * 10 ^ 39 * (N : ℝ) / l1 ^ 89 := by
        have ha : (z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) / l1 ^ 150 := by
          have h3 : 3 * (N : ℝ) / l1 ^ 150 = 3 * ((N : ℝ) / l1 ^ 150) := by ring
          linarith only [hz0_le, hN12_div, h1_div, h3]
        have hb : (span : ℝ) + 1 ≤ 4 * 10 ^ 38 * l1 ^ 61 := by
          have h1 : (1 : ℝ) ≤ l1 ^ 61 := one_le_pow₀ (by linarith only [hl1])
          linarith only [hspan_le, h1]
        have hc := mul_le_mul ha hb (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        have hrew : 3 * (N : ℝ) / l1 ^ 150 * (4 * 10 ^ 38 * l1 ^ 61) = 12 * 10 ^ 38 * ((N : ℝ) / l1 ^ 89) := by
          field_simp [hl1_pos.ne']; ring
        have hrew2 : 2 * 10 ^ 39 * (N : ℝ) / l1 ^ 89 = 2 * 10 ^ 39 * ((N : ℝ) / l1 ^ 89) := by ring
        have hnn89 : 0 ≤ (N : ℝ) / l1 ^ 89 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 89)
        linarith only [hc, hrew, hrew2, hnn89]
      have h89_28 : (N : ℝ) / l1 ^ 89 ≤ (N : ℝ) / l1 ^ 28 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
      have h91_28 : (N : ℝ) / l1 ^ 91 ≤ (N : ℝ) / l1 ^ 28 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
      have h1_28 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 28 := le_trans h1_div
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have hbr : ((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1 ≤ 10 ^ 41 * ((N : ℝ) / l1 ^ 28) := by
        have h1 : (J : ℝ) ≤ 2 * ((N : ℝ) / l1 ^ 28) :=
          le_trans (by rw [← mul_div_assoc]; exact hJ_91) (mul_le_mul_of_nonneg_left h91_28 (by norm_num))
        have h2 : 2 * 10 ^ 39 * (N : ℝ) / l1 ^ 89 ≤ 2 * 10 ^ 39 * ((N : ℝ) / l1 ^ 28) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h89_28 (by norm_num)
        have h3 : (D_E : ℝ) ≤ 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by rw [← mul_div_assoc]; exact hD_E_le
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 28)
        linarith only [hzsp, h1, h2, h3, h1_28, hnn]
      have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      have hW2 : (W : ℝ) ^ 2 ≤ 25 * l1 ^ 2 := by nlinarith only [hW_le, hW_nn, hl1]
      have hMW : (mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2 ≤ 5000 * Cm * l1 ^ 2 := by nlinarith only [hM200W, hW2, hCm1, hl1]
      have hbr_nn : 0 ≤ 10 ^ 41 * ((N : ℝ) / l1 ^ 28) := mul_nonneg (by norm_num) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 28))
      have h1 := mul_le_mul (mul_le_mul hbr hW2 (sq_nonneg _) hbr_nn) hMW
        (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (mul_nonneg hbr_nn (mul_nonneg (by norm_num) (sq_nonneg l1)))
      have hrew : 2 * 10 ^ 37 * (10 ^ 41 * ((N : ℝ) / l1 ^ 28) * (25 * l1 ^ 2) * (5000 * Cm * l1 ^ 2)) =
          ((25 * 10 ^ 82) / l1 ^ 22) * (Cm * ((N : ℝ) / l1 ^ 2)) := by field_simp [hl1_pos.ne']; ring
      have hbig22 : (25 * 10 ^ 82 : ℝ) ≤ l1 ^ 22 := by
        have hnum : (25 * 10 ^ 82 : ℝ) ≤ (20000 : ℝ) ^ 22 := by norm_num
        exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hl1 22)
      have hle1 : (25 * 10 ^ 82) / l1 ^ 22 ≤ 1 := (div_le_one (by positivity)).mpr hbig22
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 37)
      rw [hrew] at hmul
      have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := by positivity
      nlinarith only [hmul, hle1, hnn]
    have hT5 : 10 ^ 18 * ((N_all : ℝ) + 1) * ((Nat.log 2 (3 * N_all + 1) : ℝ) + 2) * (W : ℝ) ≤
        10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
      have h1_28 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 28 := le_trans h1_div
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)))
      have ha : (N_all : ℝ) + 1 ≤ 3 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
        linarith only [hNall_le, h1_28, hnn,
          show 2 * 10 ^ 40 * (N : ℝ) / l1 ^ 28 = 2 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) by ring]
      have h1 := mul_le_mul (mul_le_mul ha hlogNall_le (by positivity) (by positivity)) hW_le (by positivity) (by positivity)
      have hrew : 10 ^ 18 * (3 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) * (5 * l1) * (5 * l1)) =
          ((75 * 10 ^ 58) / l1 ^ 24) * ((N : ℝ) / l1 ^ 2) := by field_simp [hl1_pos.ne']; ring
      have hbig24 : (75 * 10 ^ 58 : ℝ) ≤ l1 ^ 24 := by
        have hnum : (75 * 10 ^ 58 : ℝ) ≤ (20000 : ℝ) ^ 24 := by norm_num
        exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hl1 24)
      have hle1 : (75 * 10 ^ 58) / l1 ^ 24 ≤ 1 := (div_le_one (by positivity)).mpr hbig24
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 ^ 18)
      rw [hrew] at hmul
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      nlinarith only [hmul, hle1, hnn, hCm1]
    -- Space bound (4 terms):
    have hCmMp : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp_ge1
    have hnn2_cm : 0 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCmMp]) (div_nonneg hN_pos.le (sq_nonneg l1))
    have hS1 : 10 ^ 41 * ((Wbig : ℝ) ^ 27 + (mulTimeBound M (2 * Wbig) : ℝ) * (maxPushCount M.tm : ℝ)) ≤
        10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
      have hW27 : (Wbig : ℝ) ^ 27 ≤ 60 ^ 27 * l1 ^ 27 := by
        calc (Wbig : ℝ) ^ 27 ≤ (60 * l1) ^ 27 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWbig_le 27
          _ = 60 ^ 27 * l1 ^ 27 := mul_pow _ _ _
      have hbig121 : (60 : ℝ) ^ 27 ≤ l1 ^ 121 := by
        have hnum : (60 : ℝ) ^ 27 ≤ (20000 : ℝ) ^ 121 := by norm_num
        exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hl1 121)
      have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      have hW27_N : (Wbig : ℝ) ^ 27 ≤ (N : ℝ) / l1 ^ 2 := by
        have h1 : 60 ^ 27 * l1 ^ 27 ≤ l1 ^ 148 := by
          calc 60 ^ 27 * l1 ^ 27 ≤ l1 ^ 121 * l1 ^ 27 := mul_le_mul_of_nonneg_right hbig121 (pow_nonneg hl1_pos.le 27)
            _ = l1 ^ 148 := by ring
        have h2 : l1 ^ 148 ≤ (N : ℝ) / l1 ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
          calc l1 ^ 148 * l1 ^ 2 = l1 ^ 150 := by ring
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := h150
            _ ≤ (N : ℝ) := hN4
        exact le_trans hW27 (le_trans h1 h2)
      have hMW_N : (mulTimeBound M (2 * Wbig) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 4000 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have ha : (mulTimeBound M (2 * Wbig) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 4000 * Cm * Mp * l1 ^ 2 := by
          have h := mul_le_mul hM2Wb (by dsimp only [Mp]; linarith only [] : (maxPushCount M.tm : ℝ) ≤ Mp)
            (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
          linarith only [h, show 4000 * Cm * l1 ^ 2 * Mp = 4000 * Cm * Mp * l1 ^ 2 by ring]
        have hb : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
          have h4 : l1 ^ 4 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          calc l1 ^ 2 * l1 ^ 2 = l1 ^ 4 := by ring
            _ ≤ l1 ^ 150 := h4
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := h150
            _ ≤ (N : ℝ) := hN4
        have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4000 * Cm * Mp by linarith only [hCmMp])
        linarith only [ha, hc]
      have hW27_cm : (Wbig : ℝ) ^ 27 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) :=
        le_trans hW27_N (by have h := mul_le_mul_of_nonneg_right hCmMp (div_nonneg hN_pos.le (sq_nonneg l1)); linarith only [h])
      linarith only [hW27_cm, hMW_N, hnn2_cm,
        show 4000 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 4000 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
    have hS2 : 10 ^ 5 * ((mulTimeBound M (2 * Np * B) : ℝ) * (maxPushCount M.tm : ℝ)) ≤
        10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
      have h1 := mul_le_mul hMul_2NB (by dsimp only [Mp]; linarith only [] : (maxPushCount M.tm : ℝ) ≤ Mp)
        (Nat.cast_nonneg _) (by positivity)
      have h57 := h59_to_2 57 (by decide)
      have hrew : 10 ^ 26 * Cm * (N : ℝ) / l1 ^ 57 * Mp = 10 ^ 26 * (Cm * Mp * ((N : ℝ) / l1 ^ 57)) := by ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_left h57 (show 0 ≤ 10 ^ 26 * (Cm * Mp) by linarith only [hCmMp])
      linarith only [h1, h2, hnn2_cm,
        show 10 ^ 26 * (Cm * Mp) * ((N : ℝ) / l1 ^ 57) = 10 ^ 26 * (Cm * Mp * ((N : ℝ) / l1 ^ 57)) by ring,
        show 10 ^ 26 * (Cm * Mp) * ((N : ℝ) / l1 ^ 2) = 10 ^ 26 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
    have hS3 : 10 ^ 14 * ((mulTimeBound M (200 * W + 400) : ℝ) * (maxPushCount M.tm : ℝ) + (Wbig : ℝ) ^ 2) ≤
        10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
      have hl2_N : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
        have h4 : l1 ^ 4 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        calc l1 ^ 2 * l1 ^ 2 = l1 ^ 4 := by ring
          _ ≤ l1 ^ 150 := h4
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := h150
          _ ≤ (N : ℝ) := hN4
      have ha : (mulTimeBound M (200 * W + 400) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 4000 * Cm * Mp * l1 ^ 2 := by
        have h := mul_le_mul hM200W (by dsimp only [Mp]; linarith only [] : (maxPushCount M.tm : ℝ) ≤ Mp)
          (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
        linarith only [h, show 4000 * Cm * l1 ^ 2 * Mp = 4000 * Cm * Mp * l1 ^ 2 by ring]
      have hb : (Wbig : ℝ) ^ 2 ≤ 3600 * l1 ^ 2 := by nlinarith only [hWbig_le, Nat.cast_nonneg (α := ℝ) Wbig, hl1]
      have hbc : (Wbig : ℝ) ^ 2 ≤ 3600 * (Cm * Mp * l1 ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hCmMp (sq_nonneg l1); linarith only [hb, h]
      have hcm_l2 : Cm * Mp * l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) :=
        mul_le_mul_of_nonneg_left hl2_N (by linarith only [hCmMp])
      linarith only [ha, hbc, hcm_l2, hnn2_cm,
        show 4000 * Cm * Mp * l1 ^ 2 = 4000 * (Cm * Mp * l1 ^ 2) by ring,
        show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
    have hS4 : 10 ^ 14 * ((Np : ℝ) * (B : ℝ) + (K : ℝ) * (Wbig : ℝ) +
          ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ)) ≤
        10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
      have hnn58 : 0 ≤ (N : ℝ) / l1 ^ 58 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 58)
      have hNpB : (Np : ℝ) * (B : ℝ) ≤ 5 * 10 ^ 23 * ((N : ℝ) / l1 ^ 58) := by
        have h1 := mul_le_mul hNp_le hB_le (Nat.cast_nonneg _) (by positivity)
        have hrew : 3 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 * (1500 * l1) = 45 * 10 ^ 22 * ((N : ℝ) / l1 ^ 58) := by
          field_simp [hl1_pos.ne']; ring
        linarith only [h1, hrew, hnn58]
      have hKW : (K : ℝ) * (Wbig : ℝ) ≤ 2 * 10 ^ 22 * ((N : ℝ) / l1 ^ 58) := by
        have h1 := mul_le_mul hK_le hWbig_le (Nat.cast_nonneg _) (by positivity)
        have hrew : 2 * 10 ^ 20 * (N : ℝ) / l1 ^ 59 * (60 * l1) = 12 * 10 ^ 21 * ((N : ℝ) / l1 ^ 58) := by
          field_simp [hl1_pos.ne']; ring
        linarith only [h1, hrew, hnn58]
      have hspan_N : (span : ℝ) ≤ 3 * 10 ^ 38 * ((N : ℝ) / l1 ^ 59) := by
        have ha : l1 ^ 61 ≤ (N : ℝ) / l1 ^ 59 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 59)]
          have h120 : l1 ^ 120 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          calc l1 ^ 61 * l1 ^ 59 = l1 ^ 120 := by ring
            _ ≤ l1 ^ 150 := h120
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := h150
            _ ≤ (N : ℝ) := hN4
        exact le_trans hspan_le (mul_le_mul_of_nonneg_left ha (by norm_num))
      have hsum28 : ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) ≤
          2 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
        have h59_28 : (N : ℝ) / l1 ^ 59 ≤ (N : ℝ) / l1 ^ 28 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 28) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h150_28 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 28 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 28) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h91_28 : (N : ℝ) / l1 ^ 91 ≤ (N : ℝ) / l1 ^ 28 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 28) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
        have h1 : (z₀ : ℝ) ≤ 2 * ((N : ℝ) / l1 ^ 28) := by
          have hle := le_trans hN12_div h150_28
          linarith only [hz0_le, hle]
        have h2 : (J : ℝ) ≤ 2 * ((N : ℝ) / l1 ^ 28) :=
          le_trans (by rw [← mul_div_assoc]; exact hJ_91) (mul_le_mul_of_nonneg_left h91_28 (by norm_num))
        have h3 : (D_E : ℝ) ≤ 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by rw [← mul_div_assoc]; exact hD_E_le
        have h4 : (D : ℝ) ≤ 10 ^ 20 * ((N : ℝ) / l1 ^ 28) :=
          le_trans (by rw [← mul_div_assoc]; exact hD_simp) (mul_le_mul_of_nonneg_left h59_28 (by norm_num))
        have h5 : (span : ℝ) ≤ 3 * 10 ^ 38 * ((N : ℝ) / l1 ^ 28) :=
          le_trans hspan_N (mul_le_mul_of_nonneg_left h59_28 (by norm_num))
        have h6 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 28 := le_trans h1_59 h59_28
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 28)
        linarith only [h1, h2, h3, h4, h5, h6, hnn]
      have hlast : ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ) ≤
          10 ^ 41 * ((N : ℝ) / l1 ^ 27) := by
        have h1 := mul_le_mul hsum28 hW_le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 28)))
        have hrew : 2 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) * (5 * l1) = 10 ^ 41 * ((N : ℝ) / l1 ^ 27) := by
          field_simp [hl1_pos.ne']; ring
        linarith only [h1, hrew]
      have h58_27 : (N : ℝ) / l1 ^ 58 ≤ (N : ℝ) / l1 ^ 27 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 27) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
      have hbig25 : (10 ^ 14 : ℝ) * (2 * 10 ^ 41) ≤ l1 ^ 25 := by
        have hnum : (10 ^ 14 : ℝ) * (2 * 10 ^ 41) ≤ (20000 : ℝ) ^ 25 := by norm_num
        exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hl1 25)
      have hdiv25 : (10 ^ 14 * (2 * 10 ^ 41)) * ((N : ℝ) / l1 ^ 27) ≤ (N : ℝ) / l1 ^ 2 := by
        have hrew : (10 ^ 14 * (2 * 10 ^ 41)) * ((N : ℝ) / l1 ^ 27) =
            ((10 ^ 14 * (2 * 10 ^ 41)) / l1 ^ 25) * ((N : ℝ) / l1 ^ 2) := by field_simp [hl1_pos.ne']
        rw [hrew]
        have hle1 : (10 ^ 14 * (2 * 10 ^ 41)) / l1 ^ 25 ≤ 1 := (div_le_one (pow_pos hl1_pos 25)).mpr hbig25
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg l1)
        nlinarith only [hle1, hnn]
      have hNpB27 : (Np : ℝ) * (B : ℝ) ≤ 5 * 10 ^ 23 * ((N : ℝ) / l1 ^ 27) :=
        le_trans hNpB (mul_le_mul_of_nonneg_left h58_27 (by norm_num))
      have hKW27 : (K : ℝ) * (Wbig : ℝ) ≤ 2 * 10 ^ 22 * ((N : ℝ) / l1 ^ 27) :=
        le_trans hKW (mul_le_mul_of_nonneg_left h58_27 (by norm_num))
      have hnn27 : 0 ≤ (N : ℝ) / l1 ^ 27 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 27)
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg l1)
      have h1 : 10 ^ 14 * ((Np : ℝ) * (B : ℝ) + (K : ℝ) * (Wbig : ℝ) +
            ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ)) ≤
          (10 ^ 14 * (2 * 10 ^ 41)) * ((N : ℝ) / l1 ^ 27) := by
        linarith only [hNpB27, hKW27, hlast, hnn27]
      have hcm2 : (N : ℝ) / l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hCmMp hnn2; linarith only [h]
      linarith only [h1, hdiv25, hcm2, hnn2_cm,
        show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
    have hTsum : ((tmBatchPrimeCount M).timeOf (p.n, (p.W2, T)) : ℝ) ≤
        10 ^ 58 * Cm * max Csq 1 * ((N : ℝ) / l1 ^ 2) := by
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg l1)
      have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCm1]) hnn2
      have h1 : Cm * ((N : ℝ) / l1 ^ 2) ≤ Cm * ((N : ℝ) / l1 ^ 2) * max Csq 1 := by
        have h := mul_le_mul_of_nonneg_left hCmax1 hnn; linarith only [h]
      have hT1' : 10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 ≤
          10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 2)) := by
        have h := mul_le_mul_of_nonneg_right hCm1 hnn2
        linarith only [hT1, h, show 10 ^ 20 * (N : ℝ) / l1 ^ 2 = 10 ^ 20 * ((N : ℝ) / l1 ^ 2) by ring]
      linarith only [hTcast, hT1', hT2, hT3, hT4, hT5, h1, hnn,
        show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 58 * Cm * max Csq 1 * ((N : ℝ) / l1 ^ 2) = 10 ^ 58 * (Cm * ((N : ℝ) / l1 ^ 2) * max Csq 1) by ring]
    have hSsum : ((tmBatchPrimeCount M).spaceOf (p.n, (p.W2, T)) : ℝ) ≤
        10 ^ 52 * Cm * Mp * max Csq 1 * ((N : ℝ) / l1 ^ 2) := by
      have h1 : Cm * Mp * ((N : ℝ) / l1 ^ 2) ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) * max Csq 1 := by
        have h := mul_le_mul_of_nonneg_left hCmax1 hnn2_cm; linarith only [h]
      linarith only [hScast, hS1, hS2, hS3, hS4, h1, hnn2_cm,
        show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 52 * Cm * Mp * max Csq 1 * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * Mp * ((N : ℝ) / l1 ^ 2) * max Csq 1) by ring]
    exact ⟨hTsum, hSsum⟩
  refine ⟨IsBigO.of_bound (10 ^ 58 * Cm * max Csq 1) ?_, IsBigO.of_bound (10 ^ 52 * Cm * Mp * max Csq 1) ?_⟩
  · filter_upwards [hBoth, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hN hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hN.1
  · filter_upwards [hBoth, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N hN hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hN.2

set_option maxHeartbeats 800000 in
/-- **Phase 3 (`tmGenHigherPowerTriples`) & Phase 4 (`tmPrimesUpToSmall`):**
Both `tmGenHigherPowerTriples M p.n` and `tmPrimesUpToSmall (thm2SmallCutoffN0 p - 1)` run in
`O(N / (log N)^2)` time and working space! -/
theorem thm2_higherPower_and_smallSieve_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmGenHigherPowerTriples M).timeOf (computeSieveParams N).n : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmGenHigherPowerTriples M).spaceOf (computeSieveParams N).n : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => (tmPrimesUpToSmall.timeOf (thm2SmallCutoffN0 (computeSieveParams N) - 1) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => (tmPrimesUpToSmall.spaceOf (thm2SmallCutoffN0 (computeSieveParams N) - 1) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Chp, hChp⟩ := tmGenHigherPowerTriples_bounds M
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := (maxPushCount M.tm : ℝ) + 1
  have hMp_ge1 : 1 ≤ Mp := by dsimp only [Mp]; linarith [Nat.cast_nonneg (α := ℝ) (maxPushCount M.tm)]
  have hSub := isBigO_N_rpow_polyLog_div_logSq (α := 7 / 8) (β := 6) (by norm_num)
  have hAll : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ)
      let B := (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6
      ((tmGenHigherPowerTriples M).timeOf p.n : ℝ) ≤ (10 ^ 6 * ((Chp : ℝ) + 1) * Cm) * B ∧
      ((tmGenHigherPowerTriples M).spaceOf p.n : ℝ) ≤ (10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp) * B ∧
      (tmPrimesUpToSmall.timeOf (thm2SmallCutoffN0 p - 1) : ℝ) ≤ (10 ^ 17) * B ∧
      (tmPrimesUpToSmall.spaceOf (thm2SmallCutoffN0 p - 1) : ℝ) ≤ (10 ^ 8) * B := by
    filter_upwards [eventually_thm2Params_basic] with N hB
    rcases hB with ⟨hN, hl1, hl2, hl3, hguard, hn_lo, hn_hi, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hbitN_hi, _, _, _, _, _, hW3_N⟩
    set p := computeSieveParams N
    set l1 := log1 (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    set W := thm2ConvBitN p
    have hW_ge1 : 1 ≤ W := by unfold W thm2ConvBitN; omega
    have hW_le : (W : ℝ) ≤ 4 * l1 := hbitN_hi
    have hhp := hChp p.n W hW_ge1 (by unfold W thm2ConvBitN; omega)
    have hsqn : (Nat.sqrt p.n : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt p.n
      have h2 : Real.sqrt (p.n : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hn_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
      have h2le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hnn := Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)
      nlinarith only [h1, h2, h2le, hnn]
    have hqrtn : (Nat.sqrt (Nat.sqrt p.n) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := natSqrt_cast_le_realSqrt (Nat.sqrt p.n)
      have h2 : Real.sqrt (Nat.sqrt p.n : ℝ) ≤ Real.sqrt (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hsqn
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at h2
      have h2le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hmul : (1 : ℝ) / 2 * ((1 : ℝ) / 2) = 1 / 4 := by norm_num
      rw [hmul] at h2
      have hnn := Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)
      nlinarith only [h1, h2, h2le, hnn]
    have hN2_le : (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8 ≤ 5 * l1 := by
      have h1 : Nat.log 2 (Nat.log 2 (p.n + 2) + 2) ≤ Nat.log 2 (p.n + 2) + 2 := Nat.log_le_self _ _
      have h2 : (Nat.log 2 (p.n + 2) : ℝ) ≤ 2 * Real.log ((p.n : ℝ) + 3) := by
        have hlg := natLog2_le_two_mul_log_add (x := p.n + 1)
        have hcast : ((p.n + 1 : ℕ) : ℝ) + 2 = (p.n : ℝ) + 3 := by push_cast; ring
        rw [hcast] at hlg; exact hlg
      have h3 : Real.log ((p.n : ℝ) + 3) ≤ 2 * l1 := by
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hlt : (p.n : ℝ) + 3 ≤ (N : ℝ) ^ 2 := by nlinarith only [hn_hi, hN1000]
        have hlog := Real.log_le_log (by positivity) hlt
        rw [Real.log_pow] at hlog; push_cast at hlog; change Real.log ((p.n : ℝ) + 3) ≤ 2 * Real.log (N : ℝ); linarith only [hlog]
      have hcast : (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8 ≤
          (Nat.log 2 (p.n + 2) : ℝ) + 10 := by
        have : (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) ≤ (Nat.log 2 (p.n + 2) : ℝ) + 2 := by exact_mod_cast h1
        linarith only [this]
      linarith only [h2, h3, hcast, hl1]
    have hMul8W : (mulTimeBound M (8 * W) : ℝ) ≤ 100 * Cm * l1 ^ 2 := by
      have h1 := hM_lin (8 * W)
      have hlog : Real.log (((8 * W : ℕ) : ℝ) + 2) + 1 ≤ l1 := by
        have ha : ((8 * W : ℕ) : ℝ) + 2 ≤ 34 * l1 := by push_cast; linarith only [hW_le, hl1]
        have hb : Real.log (34 * l1) ≤ 34 * l1 / 1000 + 8 := by
          have := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hl1] : 0 < 34 * l1) (by norm_num : (0 : ℝ) < 1000))
          rw [Real.log_div (by linarith only [hl1]) (by norm_num)] at this
          have h1000 : Real.log 1000 ≤ 8 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h2e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h8 : (2.7 : ℝ) ^ 8 ≤ Real.exp 8 := by
              rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) h2e 8
            norm_num at h8; linarith
          linarith only [this, h1000]
        have hlg_le := Real.log_le_log (by positivity) ha
        linarith only [hlg_le, hb, hl1]
      have h2 : ((8 * W : ℕ) : ℝ) + 1 ≤ 34 * l1 := by push_cast; linarith only [hW_le, hl1]
      have hlog_nn : 0 ≤ Real.log (((8 * W : ℕ) : ℝ) + 2) + 1 := by
        have : 0 ≤ Real.log (((8 * W : ℕ) : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (8 * W)])
        linarith only [this]
      calc (mulTimeBound M (8 * W) : ℝ) ≤ Cm * (((8 * W : ℕ) : ℝ) + 1) * (Real.log (((8 * W : ℕ) : ℝ) + 2) + 1) := h1
        _ ≤ Cm * (34 * l1) * l1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith only [hCm1])) hlog hlog_nn (by nlinarith only [hCm1, hl1])
        _ ≤ 100 * Cm * l1 ^ 2 := by nlinarith only [hCm1, hl1]
    have hpow_le : ∀ α : ℝ, α ≤ 7 / 8 → (N : ℝ) ^ α ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := fun α hα =>
      Real.rpow_le_rpow_of_exponent_le hN1 hα
    have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hN78_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := Real.one_le_rpow hN1 (by norm_num)
    have hhpT : ((tmGenHigherPowerTriples M).timeOf p.n : ℝ) ≤
        10 ^ 6 * ((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
      have hcast : ((tmGenHigherPowerTriples M).timeOf p.n : ℝ) ≤
          (Chp : ℝ) * (((Nat.sqrt p.n : ℝ) + 1) * (((Nat.sqrt (Nat.sqrt p.n) : ℝ) + 1) * (W : ℝ) ^ 2 +
            ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8)) *
              ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
            ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2)) := by
        have h := Nat.cast_le (α := ℝ).mpr hhp.1; push_cast at h; exact h
      have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      have hW2_le : (W : ℝ) ^ 2 ≤ 16 * l1 ^ 2 := by nlinarith only [hW_le, hW_nn, hl1]
      have h1 : (Nat.sqrt p.n : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsqn, hN12_ge1]
      have h2 : ((Nat.sqrt (Nat.sqrt p.n) : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 48 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := by
        have ha : (Nat.sqrt (Nat.sqrt p.n) : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [hqrtn, hN14_ge1]
        have hc := mul_le_mul ha hW2_le (by positivity) (by positivity)
        linarith only [hc, show 3 * (N : ℝ) ^ ((1 : ℝ) / 4) * (16 * l1 ^ 2) = 48 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 by ring]
      have h3 : ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8)) *
            ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) ≤ 1200 * Cm * l1 ^ 3 := by
        have ha : (W : ℝ) + ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) ≤ 10 * l1 := by linarith only [hW_le, hN2_le, hl1]
        have hb : (mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2 ≤ 120 * Cm * l1 ^ 2 := by nlinarith only [hMul8W, hW2_le, hCm1, hl1]
        have hc := mul_le_mul ha hb (by positivity) (by linarith only [hl1])
        linarith only [hc, show 10 * l1 * (120 * Cm * l1 ^ 2) = 1200 * Cm * l1 ^ 3 by ring]
      have h4 : ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2 ≤ 80 * l1 ^ 3 := by
        have hb := mul_le_mul hN2_le hW2_le (by positivity) (by linarith only [hl1])
        linarith only [hb, show 5 * l1 * (16 * l1 ^ 2) = 80 * l1 ^ 3 by ring]
      have hbr : ((Nat.sqrt (Nat.sqrt p.n) : ℝ) + 1) * (W : ℝ) ^ 2 +
            ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8)) *
              ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
            ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2 ≤
          1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
        have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
        have hN14_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg (by linarith only [hl1]) 3
        have ht1 : 48 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ 48 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
          have ha : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 :=
            mul_le_mul_of_nonneg_left hl23 hN14_nn
          have hb : 48 * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) ≤ 48 * Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) :=
            mul_le_mul_of_nonneg_right (by linarith only [hCm1]) (mul_nonneg hN14_nn hl3_nn)
          linarith only [ha, hb]
        have ht2 : (1200 * Cm + 80) * l1 ^ 3 ≤ 1280 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
          have ha : 1 * l1 ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := mul_le_mul_of_nonneg_right hN14_ge1 hl3_nn
          have hb : (1200 * Cm + 80) * l1 ^ 3 ≤ 1280 * Cm * l1 ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith only [hCm1]) hl3_nn
          have hc : 1280 * Cm * l1 ^ 3 ≤ 1280 * Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith only [ha]) (by linarith only [hCm1])
          linarith only [hb, hc]
        have ht3 : 48 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 + 1280 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤
            1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
          have hnn : 0 ≤ Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := mul_nonneg (mul_nonneg (by linarith only [hCm1]) hN14_nn) hl3_nn
          linarith only [hnn]
        linarith only [h2, h3, h4, ht1, ht2, ht3]
      have hbr_nn : 0 ≤ ((Nat.sqrt (Nat.sqrt p.n) : ℝ) + 1) * (W : ℝ) ^ 2 +
            ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8)) *
              ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
            ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2 := by
        have h_a : (0 : ℝ) ≤ (Nat.sqrt (Nat.sqrt p.n) : ℝ) + 1 := by positivity
        have h_b : (0 : ℝ) ≤ (W : ℝ) ^ 2 := sq_nonneg _
        have h_c : (0 : ℝ) ≤ (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8 := by positivity
        have h_d : (0 : ℝ) ≤ (mulTimeBound M (8 * W) : ℝ) := Nat.cast_nonneg _
        nlinarith only [h_a, h_b, h_c, h_d, hW_nn]
      have hprod := mul_le_mul h1 hbr hbr_nn (by positivity)
      have hrew : 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) =
          4200 * Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) := by
        have hadd : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3)
            = 4200 * Cm * (((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) * l1 ^ 3) := by ring
          _ = 4200 * Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) := by rw [hadd]
      have h34_78 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        mul_le_mul (hpow_le (3 / 4) (by norm_num)) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)) (by positivity) (by positivity)
      have hChp_le : (Chp : ℝ) ≤ (Chp : ℝ) + 1 := by linarith
      calc ((tmGenHigherPowerTriples M).timeOf p.n : ℝ)
          ≤ (Chp : ℝ) * (4200 * Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3)) :=
            le_trans hcast (mul_le_mul_of_nonneg_left (hrew ▸ hprod) (Nat.cast_nonneg _))
        _ ≤ ((Chp : ℝ) + 1) * (4200 * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) :=
            mul_le_mul hChp_le (mul_le_mul_of_nonneg_left h34_78 (by linarith only [hCm1])) (by positivity) (by positivity)
        _ ≤ 10 ^ 6 * ((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
            have hnn : 0 ≤ ((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith only [hCm1])) (mul_nonneg (by positivity) (pow_nonneg (by linarith only [hl1]) 6))
            linarith only [hnn]
    have hhpS : ((tmGenHigherPowerTriples M).spaceOf p.n : ℝ) ≤
        10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
      have hcast : ((tmGenHigherPowerTriples M).spaceOf p.n : ℝ) ≤
          (Chp : ℝ) * (((Nat.sqrt p.n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) +
            (W : ℝ) ^ 2 + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr hhp.2.1; push_cast at h; exact h
      have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      have h1 : ((Nat.sqrt p.n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) ≤
          60 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 := by
        have ha : (Nat.sqrt p.n : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsqn, hN12_ge1]
        have hN2_nn : (0 : ℝ) ≤ (Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
        have hsq_nn : (0 : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        have hab := mul_le_mul ha hN2_le hN2_nn hsq_nn
        have hb := mul_le_mul hab hW_le hW_nn (mul_nonneg hsq_nn (by linarith only [hl1]))
        linarith only [hb, show 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (5 * l1) * (4 * l1) = 60 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 by ring]
      have h2 : (W : ℝ) ^ 2 ≤ 16 * l1 ^ 2 := by nlinarith only [hW_le, hW_nn, hl1]
      have h3 : (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 100 * Cm * Mp * l1 ^ 2 := by
        have := mul_le_mul hMul8W (by dsimp only [Mp]; linarith : (maxPushCount M.tm : ℝ) ≤ Mp) (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
        linarith only [this, show 100 * Cm * l1 ^ 2 * Mp = 100 * Cm * Mp * l1 ^ 2 by ring]
      have hbr : ((Nat.sqrt p.n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (p.n + 2) + 2) : ℝ) + 8) * (W : ℝ) +
            (W : ℝ) ^ 2 + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤
          200 * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
        have h12_78 : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
          mul_le_mul (hpow_le (1 / 2) (by norm_num)) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)) (by positivity) (by positivity)
        have hl2_nn : 0 ≤ l1 ^ 2 := sq_nonneg l1
        have hl2_78 : l1 ^ 2 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
          le_trans (by nlinarith only [hN12_ge1, hl2_nn] : l1 ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2) h12_78
        have hCmMp : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp_ge1
        have hBnn : 0 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 := mul_nonneg (by positivity) (pow_nonneg (by linarith only [hl1]) 6)
        have ha : (60 + 16) * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) ≤ 76 * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
          have := mul_le_mul_of_nonneg_right hCmMp hBnn; linarith only [this]
        have hb : 100 * Cm * Mp * l1 ^ 2 ≤ 100 * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) :=
          mul_le_mul_of_nonneg_left hl2_78 (by linarith only [hCmMp])
        linarith only [h1, h2, h3, h12_78, hl2_78, ha, hb, hBnn, hCmMp]
      have hChp_le : (Chp : ℝ) ≤ (Chp : ℝ) + 1 := by linarith
      calc ((tmGenHigherPowerTriples M).spaceOf p.n : ℝ)
          ≤ (Chp : ℝ) * (200 * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) :=
            le_trans hcast (mul_le_mul_of_nonneg_left hbr (Nat.cast_nonneg _))
        _ ≤ 10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
            have hBnn : 0 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 := mul_nonneg (by positivity) (pow_nonneg (by linarith only [hl1]) 6)
            have hCmMp : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp_ge1
            have hnn : 0 ≤ Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := mul_nonneg (by linarith only [hCmMp]) hBnn
            have h1 := mul_le_mul_of_nonneg_right hChp_le (show 0 ≤ 200 * (Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) by linarith only [hnn])
            have h2 : 0 ≤ ((Chp : ℝ) + 1) * (Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) := mul_nonneg (by positivity) hnn
            linarith only [h1, h2]
    -- Phase 4: `n₀ = thm2SmallCutoffN0 p ≤ (√p.n + 4) + W₃ ≤ 4 * N^(9/16)`!
    set m0 := thm2SmallCutoffN0 p - 1
    have hm0_le : (m0 : ℝ) ≤ 4 * (N : ℝ) ^ ((9 : ℝ) / 16) := by
      have hW3_pos : 1 ≤ p.W3 := ((thm2FastGuard_eq_true_iff N p).mp hguard).2.2.2.2.2.1
      have hn0_def : thm2SmallCutoffN0 p = ((max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) / p.W3) * p.W3 := by
        unfold thm2SmallCutoffN0; simp [Nat.ne_of_gt hW3_pos]
      have hnat : m0 ≤ Nat.sqrt p.n + 3 + p.W3 := by
        have h1 : ((max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) / p.W3) * p.W3 ≤ max 3 (Nat.sqrt p.n + 1) + p.W3 - 1 :=
          Nat.div_mul_le_self _ _
        rw [← hn0_def] at h1
        dsimp only [m0]; omega
      have hcast : (m0 : ℝ) ≤ (Nat.sqrt p.n : ℝ) + 3 + (p.W3 : ℝ) := by exact_mod_cast hnat
      have h12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h16 : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h1_916 : (1 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.one_le_rpow hN1 (by norm_num)
      have hN916_ge3 : (3 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := by
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h3 : (3 : ℝ) ^ 2 ≤ (1000 : ℝ) := by norm_num
        have hsq : (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hN_pos.le]; linarith only [h3, hN1000]
        linarith only [hsq, h12]
      linarith only [hcast, hsqn, hW3_N, h12, h16, hN916_ge3]
    have hsq_m0 : (Nat.sqrt m0 : ℝ) ≤ 2 * (N : ℝ) ^ ((9 : ℝ) / 32) := by
      have h1 := natSqrt_cast_le_realSqrt m0
      have h2 := Real.sqrt_le_sqrt hm0_le
      have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow ((N : ℝ) ^ ((9 : ℝ) / 16)),
        ← Real.rpow_mul hN_pos.le] at h2
      have hmul : (9 : ℝ) / 16 * ((1 : ℝ) / 2) = 9 / 32 := by norm_num
      rw [hmul] at h2; exact le_trans h1 h2
    have hlen_m0 : ((natEnc m0).length : ℝ) + 1 ≤ 4 * l1 := by
      have hm0_le_n : m0 ≤ p.n := by
        have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
        have h1 : thm2SmallCutoffN0 p < p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : p.L1 ≤ p.n := by
          have heq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hR1 : 1 ≤ p.R1 := hg.2.2.2.2.2.2.2.1
          rw [heq]; exact Nat.le_mul_of_pos_left p.L1 hR1
        dsimp only [m0]; omega
      have hle : (natEnc m0).length + 1 ≤ thm2ConvBitN p := by
        unfold thm2ConvBitN; have := natEnc_length_mono hm0_le_n; omega
      exact le_trans (by exact_mod_cast hle) hbitN_hi
    have hsmT : (tmPrimesUpToSmall.timeOf m0 : ℝ) ≤ 10 ^ 17 * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
      have h0 := tmPrimesUpToSmall_timeOf_le m0
      have hcast : (tmPrimesUpToSmall.timeOf m0 : ℝ) ≤
          80000000000000 * (((m0 : ℝ) + 1) * (((Nat.sqrt m0 : ℝ) + 1) * (((natEnc m0).length : ℝ) + 1) ^ 2 + 1)) := by
        have h : (tmPrimesUpToSmall.timeOf m0 : ℝ) ≤
            80000000000000 * ((m0 : ℝ) + 1) * ((Nat.sqrt m0 : ℝ) + 1) * (((natEnc m0).length : ℝ) + 1) ^ 2 + 80000000000000 := by
          exact_mod_cast h0
        have hm0_nn : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg m0
        linarith only [h, hm0_nn]
      have h916_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.one_le_rpow hN1 (by norm_num)
      have h932_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 32) := Real.one_le_rpow hN1 (by norm_num)
      have ha : (m0 : ℝ) + 1 ≤ 5 * (N : ℝ) ^ ((9 : ℝ) / 16) := by linarith only [hm0_le, h916_ge1]
      have hb : ((Nat.sqrt m0 : ℝ) + 1) * (((natEnc m0).length : ℝ) + 1) ^ 2 + 1 ≤ 50 * (N : ℝ) ^ ((9 : ℝ) / 32) * l1 ^ 2 := by
        have h1 : (Nat.sqrt m0 : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((9 : ℝ) / 32) := by linarith only [hsq_m0, h932_ge1]
        have hlen_nn : (0 : ℝ) ≤ ((natEnc m0).length : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
        have h2 : (((natEnc m0).length : ℝ) + 1) ^ 2 ≤ 16 * l1 ^ 2 := by nlinarith only [hlen_m0, hlen_nn, hl1]
        have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by linarith only [h932_ge1])
        have h4 : (1 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 32) * l1 ^ 2 := by
          have hl1_sq : (1 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
          exact one_le_mul_of_one_le_of_one_le h932_ge1 hl1_sq
        have hrew : 3 * (N : ℝ) ^ ((9 : ℝ) / 32) * (16 * l1 ^ 2) = 48 * (N : ℝ) ^ ((9 : ℝ) / 32) * l1 ^ 2 := by ring
        have hnn : 0 ≤ (N : ℝ) ^ ((9 : ℝ) / 32) * l1 ^ 2 := by linarith only [h4]
        linarith only [h3, h4, hrew, hnn]
      have hbn : 0 ≤ ((Nat.sqrt m0 : ℝ) + 1) * (((natEnc m0).length : ℝ) + 1) ^ 2 + 1 :=
        add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (sq_nonneg _)) (by norm_num)
      have hc := mul_le_mul ha hb hbn (by linarith only [h916_ge1])
      have hrew : 5 * (N : ℝ) ^ ((9 : ℝ) / 16) * (50 * (N : ℝ) ^ ((9 : ℝ) / 32) * l1 ^ 2) =
          250 * ((N : ℝ) ^ ((27 : ℝ) / 32) * l1 ^ 2) := by
        have hadd : (N : ℝ) ^ ((9 : ℝ) / 16) * (N : ℝ) ^ ((9 : ℝ) / 32) = (N : ℝ) ^ ((27 : ℝ) / 32) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc 5 * (N : ℝ) ^ ((9 : ℝ) / 16) * (50 * (N : ℝ) ^ ((9 : ℝ) / 32) * l1 ^ 2)
            = 250 * (((N : ℝ) ^ ((9 : ℝ) / 16) * (N : ℝ) ^ ((9 : ℝ) / 32)) * l1 ^ 2) := by ring
          _ = 250 * ((N : ℝ) ^ ((27 : ℝ) / 32) * l1 ^ 2) := by rw [hadd]
      have h27 : (N : ℝ) ^ ((27 : ℝ) / 32) * l1 ^ 2 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        mul_le_mul (hpow_le (27 / 32) (by norm_num)) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
          (sq_nonneg l1) (Real.rpow_nonneg hN_pos.le _)
      have hBnn : 0 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 := mul_nonneg (Real.rpow_nonneg hN_pos.le _) (pow_nonneg (by linarith only [hl1]) 6)
      linarith only [hcast, hc, hrew, h27, hBnn]
    have hsmS : (tmPrimesUpToSmall.spaceOf m0 : ℝ) ≤ 10 ^ 8 * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
      have h0 := tmPrimesUpToSmall_spaceOf_le m0
      have hcast : (tmPrimesUpToSmall.spaceOf m0 : ℝ) ≤
          126004 * (((m0 : ℝ) + 1) * (((natEnc m0).length : ℝ) + 1) + 1) := by
        have h : (tmPrimesUpToSmall.spaceOf m0 : ℝ) ≤
            126004 * ((m0 : ℝ) + 1) * (((natEnc m0).length : ℝ) + 1) + 126004 := by exact_mod_cast h0
        linarith only [h]
      have h916_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.one_le_rpow hN1 (by norm_num)
      have ha : (m0 : ℝ) + 1 ≤ 5 * (N : ℝ) ^ ((9 : ℝ) / 16) := by linarith only [hm0_le, h916_ge1]
      have hlen_nn : (0 : ℝ) ≤ ((natEnc m0).length : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
      have hb := mul_le_mul ha hlen_m0 hlen_nn (by linarith only [h916_ge1])
      have hl1_6 : l1 ≤ l1 ^ 6 := by
        calc l1 = l1 ^ 1 := (pow_one l1).symm
          _ ≤ l1 ^ 6 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      have h916 : (N : ℝ) ^ ((9 : ℝ) / 16) * l1 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        mul_le_mul (hpow_le (9 / 16) (by norm_num)) hl1_6 (by linarith only [hl1]) (Real.rpow_nonneg hN_pos.le _)
      have h1B : (1 : ℝ) ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        one_le_mul_of_one_le_of_one_le hN78_ge1 (one_le_pow₀ (by linarith only [hl1]))
      have hrew : 5 * (N : ℝ) ^ ((9 : ℝ) / 16) * (4 * l1) = 20 * ((N : ℝ) ^ ((9 : ℝ) / 16) * l1) := by ring
      linarith only [hcast, hb, hrew, h916, h1B]
    exact ⟨hhpT, hhpS, hsmT, hsmS⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine IsBigO.trans (IsBigO.of_bound (10 ^ 6 * ((Chp : ℝ) + 1) * Cm) ?_) hSub
    filter_upwards [hAll, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h.1
  · refine IsBigO.trans (IsBigO.of_bound (10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp) ?_) hSub
    filter_upwards [hAll, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h.2.1
  · refine IsBigO.trans (IsBigO.of_bound (10 ^ 17) ?_) hSub
    filter_upwards [hAll, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h.2.2.1
  · refine IsBigO.trans (IsBigO.of_bound (10 ^ 8) ?_) hSub
    filter_upwards [hAll, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h.2.2.2

end PrimeFinTM2.TM2.Main

