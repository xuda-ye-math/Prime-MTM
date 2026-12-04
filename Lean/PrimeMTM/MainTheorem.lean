import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Abstract Asymptotic Cost Assembly and Parameter Margins
(Section 2: Theorems 1–2 & Remark 1; Section 3: integer log approximant; Section 4.3: Prop. 1)

Formalizes the abstract asymptotic reductions and parameter margins of `Paper/main.tex`
(without formalizing a Turing machine model or tape-level execution semantics):
1. `power_saving_dominates_log2_pow`: for every fixed `κ > 0` and every `m : ℕ`,
   `(log log M)^m ≤ (log (M + 2))^κ` eventually.
2. **Abstract Cost Assembly (`theorem_linear_prime_enumeration`)**: given abstract stage-cost
   functions `T_conv`, `T_out`, `T_aux` with `T_conv = O(N (log log N)^m / (log (√N + 2))^κ)`
   (`κ > 0`), `T_out = O(N)`, and `T_aux = o(N)`, proves `T_conv + T_out + T_aux = O(N)`.
3. **Instantiations (Theorem 1 & Remark 1)**:
   - `theorem_linear_openai_kappa`: OpenAI Sept. 23, 2026 (`κ = 2 ^ (-182 : ℤ)`);
   - `theorem_linear_platypii_kappa`: `platypii/integer-mult-bounds-lean` (`κ = 4223103985 / 2^46`);
   - `theorem_linear_crocswap_kappa`: `CrocSwap/integer-mult-bounds` (`κ = 363005817 / 10^11`).
4. **Working Space Profile (`segmented_space_isLittleO_linear`)**: `N * log log N / log N = o(N)` (Eq. (2.1)).
5. **Gap-Output Profile (`gap_output_time_isLittleO_linear`, `stage2_dominates_power_saving`)**:
   - `N * exp (-α * log log N / log log log N) = o(N)` for every `α > 0` (Eq. (2.2));
   - `N * (log log N)^m / (log N)^κ = o(N * exp (-α * log log N / log log log N))` for every
     `κ > 0` and `α > 0`, proving Stage 2 dominates Stage 3 in Theorem 2 and Remark 1.
6. **Parameter Margins (`overflow_exponent_margin`, `log2_integer_upper_approx`)**:
   - Proposition 1 overflow exponent margin `(2 log 2)(3 c + 22) - (3 c + 18) > c + 11` for `c ≥ 2`;
   - Section 3 integer upper approximant `N₁ ≤ ⌈q⁺ ⌈log₂ N⌉⌉ ≤ N₁ + 2`.
-/

open Filter Asymptotics Real

namespace PrimeMTM

/-- Iterated natural logarithms `N₁ = log N`, `N₂ = log N₁`, `N₃ = log N₂` (Eq. (3.1)). -/
noncomputable def log1 (x : ℝ) : ℝ := Real.log x
noncomputable def log2 (x : ℝ) : ℝ := Real.log (Real.log x)
noncomputable def log3 (x : ℝ) : ℝ := Real.log (Real.log (Real.log x))

/-- Segmented working space `N * log log N / log N` (Theorems 1 & 2, Eq. (2.1)). -/
noncomputable def segmentedSpace (x : ℝ) : ℝ :=
  x * log2 x / log1 x

/-- Gap-output sublinear time profile `N * exp (-α * N₂ / N₃)` (Theorem 2, Eq. (2.2)). -/
noncomputable def gapTimeProfile (α x : ℝ) : ℝ :=
  x * Real.exp (-(α * (log2 x / log3 x)))

lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx => ?_⟩
  have h1 : Real.sqrt (max 0 b ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_sq (le_max_left 0 b)] at h1
  exact le_trans (le_max_right 0 b) h1

lemma tendsto_log1_atTop : Tendsto log1 atTop atTop := Real.tendsto_log_atTop
lemma tendsto_log2_atTop : Tendsto log2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
lemma tendsto_log3_atTop : Tendsto log3 atTop atTop := Real.tendsto_log_atTop.comp tendsto_log2_atTop

/-- Comparing `log2 (√x)` and `log2 x`: eventually `0 < log2 (√x)` and `log2 x ≤ 2 * log2 (√x)`. -/
lemma log2_le_two_mul_log2_sqrt :
    ∀ᶠ x : ℝ in atTop, 0 < log2 (Real.sqrt x) ∧ log2 x ≤ 2 * log2 (Real.sqrt x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
                  tendsto_log2_atTop.eventually_gt_atTop (2 * Real.log 2),
                  eventually_gt_atTop (1 : ℝ)] with x hxL hxll hx1
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hlog2_sqrt : log2 (Real.sqrt x) = log2 x - Real.log 2 := by
    unfold log2
    rw [hlog_sqrt, Real.log_div (by linarith) (by norm_num)]
  rw [hlog2_sqrt]
  exact ⟨by linarith, by linarith⟩

/-- For any `κ > 0` and any `m : ℕ`, `(log log M)^m ≤ (log (M + 2))^κ` eventually. -/
theorem power_saving_dominates_log2_pow {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∀ᶠ M : ℝ in atTop, (log2 M) ^ m ≤ (Real.log (M + 2)) ^ κ := by
  rcases m with _ | k
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
                    eventually_gt_atTop (1 : ℝ)] with M hL hM1
    simp only [pow_zero]
    have h1 : (1 : ℝ) ≤ Real.log (M + 2) := by
      have := Real.log_le_log (by linarith) (by linarith : M ≤ M + 2)
      linarith
    exact Real.one_le_rpow h1 hκ.le
  · have hpos : 0 < κ / ((k + 1 : ℕ) : ℝ) := div_pos hκ (by positivity)
    have hlo : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (κ / ((k + 1 : ℕ) : ℝ))) :=
      isLittleO_log_rpow_atTop hpos
    have hev : ∀ᶠ y : ℝ in atTop, ‖Real.log y‖ ≤ 1 * ‖y ^ (κ / ((k + 1 : ℕ) : ℝ))‖ :=
      hlo.bound zero_lt_one
    filter_upwards [Real.tendsto_log_atTop.eventually hev,
                    tendsto_log1_atTop.eventually_gt_atTop (1 : ℝ),
                    tendsto_log2_atTop.eventually_gt_atTop (0 : ℝ),
                    eventually_gt_atTop (1 : ℝ)] with M hlog_le h1 hllpos hM1
    have hLpos : 0 < Real.log M := lt_trans zero_lt_one h1
    have h1' : log2 M ≤ (Real.log M) ^ (κ / ((k + 1 : ℕ) : ℝ)) := by
      have hnorm1 : ‖Real.log (Real.log M)‖ = log2 M := Real.norm_of_nonneg hllpos.le
      have hnorm2 : ‖(Real.log M) ^ (κ / ((k + 1 : ℕ) : ℝ))‖ =
          (Real.log M) ^ (κ / ((k + 1 : ℕ) : ℝ)) :=
        Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)
      rw [one_mul, hnorm1, hnorm2] at hlog_le
      exact hlog_le
    have hpow_le : (log2 M) ^ (k + 1) ≤ (Real.log M) ^ κ := by
      have hle := pow_le_pow_left₀ hllpos.le h1' (k + 1)
      have hrpow : ((Real.log M) ^ (κ / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = (Real.log M) ^ κ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hne]
      rwa [hrpow] at hle
    have hlog_mono : (Real.log M) ^ κ ≤ (Real.log (M + 2)) ^ κ :=
      Real.rpow_le_rpow hLpos.le (Real.log_le_log (by linarith) (by linarith)) hκ.le
    exact le_trans hpow_le hlog_mono

/-- **Black-Box Integer Multiplication Reduction:**
If `T_conv = O(N * (log log N)^m / ψ(√N))`, `T_out = O(N)`, and `T_aux = o(N)` with
`ψ(M) = (log (M + 2))^κ` (`κ > 0`), then total bit time `T_conv + T_out + T_aux = O(N)`. -/
theorem theorem_linear_prime_enumeration
    {κ : ℝ} (hκ : 0 < κ) (m : ℕ)
    {T_conv T_out T_aux : ℝ → ℝ}
    (h_conv : T_conv =O[atTop] (fun N => N * (log2 N) ^ m / (Real.log (Real.sqrt N + 2)) ^ κ))
    (h_out : T_out =O[atTop] (fun N => N))
    (h_aux : T_aux =o[atTop] (fun N => N)) :
    (fun N => T_conv N + T_out N + T_aux N) =O[atTop] (fun N => N) := by
  have hconv_O : T_conv =O[atTop] (fun N => N) := by
    refine h_conv.trans (IsBigO.of_bound ((2 : ℝ) ^ m) ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ),
                    log2_le_two_mul_log2_sqrt,
                    tendsto_log2_atTop.eventually_gt_atTop (0 : ℝ),
                    tendsto_sqrt_atTop.eventually (power_saving_dominates_log2_pow hκ m)] with
        N hN ⟨h2s_pos, h2_le⟩ h2N_pos hdom
    have hden_pos : 0 < (Real.log (Real.sqrt N + 2)) ^ κ := by
      have hpow_pos : 0 < (log2 (Real.sqrt N)) ^ m := pow_pos h2s_pos m
      exact lt_of_lt_of_le hpow_pos hdom
    have hnum_le : (log2 N) ^ m ≤ (2 : ℝ) ^ m * (Real.log (Real.sqrt N + 2)) ^ κ := by
      calc (log2 N) ^ m
          ≤ (2 * log2 (Real.sqrt N)) ^ m := pow_le_pow_left₀ h2N_pos.le h2_le m
        _ = (2 : ℝ) ^ m * (log2 (Real.sqrt N)) ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (Real.log (Real.sqrt N + 2)) ^ κ :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
    have hfrac_le : (log2 N) ^ m / (Real.log (Real.sqrt N + 2)) ^ κ ≤ (2 : ℝ) ^ m := by
      rw [div_le_iff₀ hden_pos]
      exact hnum_le
    have hnonneg : 0 ≤ N * (log2 N) ^ m / (Real.log (Real.sqrt N + 2)) ^ κ := by positivity
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by linarith)]
    calc N * (log2 N) ^ m / (Real.log (Real.sqrt N + 2)) ^ κ
        = N * ((log2 N) ^ m / (Real.log (Real.sqrt N + 2)) ^ κ) := by ring
      _ ≤ N * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hfrac_le (by linarith)
      _ = (2 : ℝ) ^ m * N := by ring
  exact (hconv_O.add h_out).add h_aux.isBigO

/-- **Theorem 1 (Instantiated at OpenAI Sept. 23, 2026 `κ = 2 ^ (-182)`):** -/
theorem theorem_linear_openai_kappa
    {T_conv T_out T_aux : ℝ → ℝ}
    (h_conv : T_conv =O[atTop]
      (fun N => N * (log2 N) ^ 4 / (Real.log (Real.sqrt N + 2)) ^ ((2 : ℝ) ^ (-182 : ℤ))))
    (h_out : T_out =O[atTop] (fun N => N))
    (h_aux : T_aux =o[atTop] (fun N => N)) :
    (fun N => T_conv N + T_out N + T_aux N) =O[atTop] (fun N => N) :=
  theorem_linear_prime_enumeration (by positivity) 4 h_conv h_out h_aux

/-- **Remark 1 (Instantiated at `platypii/integer-mult-bounds-lean` `κ = 4223103985 / 2^46`):** -/
theorem theorem_linear_platypii_kappa
    {T_conv T_out T_aux : ℝ → ℝ}
    (h_conv : T_conv =O[atTop]
      (fun N => N * (log2 N) ^ 4 / (Real.log (Real.sqrt N + 2)) ^ ((4223103985 : ℝ) / (2 : ℝ) ^ 46)))
    (h_out : T_out =O[atTop] (fun N => N))
    (h_aux : T_aux =o[atTop] (fun N => N)) :
    (fun N => T_conv N + T_out N + T_aux N) =O[atTop] (fun N => N) :=
  theorem_linear_prime_enumeration (by positivity) 4 h_conv h_out h_aux

/-- **Remark 1 (Instantiated at `CrocSwap/integer-mult-bounds` `κ = 363005817 / 10^11`):** -/
theorem theorem_linear_crocswap_kappa
    {T_conv T_out T_aux : ℝ → ℝ}
    (h_conv : T_conv =O[atTop]
      (fun N => N * (log2 N) ^ 4 / (Real.log (Real.sqrt N + 2)) ^ ((363005817 : ℝ) / (10 : ℝ) ^ 11)))
    (h_out : T_out =O[atTop] (fun N => N))
    (h_aux : T_aux =o[atTop] (fun N => N)) :
    (fun N => T_conv N + T_out N + T_aux N) =O[atTop] (fun N => N) :=
  theorem_linear_prime_enumeration (by positivity) 4 h_conv h_out h_aux

/-- **Theorems 1 & 2 Working Space (`Eq. (2.1)`):**
`N * log log N / log N = o(N)`. -/
theorem segmented_space_isLittleO_linear :
    segmentedSpace =o[atTop] (fun N : ℝ => N) := by
  have hlo : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev := hlo.bound hε
  filter_upwards [Real.tendsto_log_atTop.eventually hev,
                  tendsto_log1_atTop.eventually_gt_atTop (1 : ℝ),
                  tendsto_log2_atTop.eventually_gt_atTop (0 : ℝ),
                  eventually_gt_atTop (0 : ℝ)] with N hlog_le h1 h2 hN
  have hLpos : 0 < Real.log N := lt_trans zero_lt_one h1
  have hnorm1 : ‖Real.log (Real.log N)‖ = log2 N := Real.norm_of_nonneg h2.le
  have hnorm2 : ‖(Real.log N) ^ (1 : ℝ)‖ = Real.log N := by
    rw [Real.rpow_one, Real.norm_of_nonneg hLpos.le]
  rw [hnorm1, hnorm2] at hlog_le
  have hsp_nonneg : 0 ≤ segmentedSpace N := by
    unfold segmentedSpace log1; positivity
  rw [Real.norm_of_nonneg hsp_nonneg, Real.norm_of_nonneg hN.le]
  unfold segmentedSpace log1
  rw [div_le_iff₀ hLpos]
  calc N * log2 N ≤ N * (ε * Real.log N) := mul_le_mul_of_nonneg_left hlog_le hN.le
    _ = ε * N * Real.log N := by ring

/-- Helper: `log2 x / log3 x → ∞` as `x → ∞`. -/
lemma tendsto_log2_div_log3_atTop :
    Tendsto (fun x : ℝ => log2 x / log3 x) atTop atTop := by
  have hlo : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  refine tendsto_atTop_atTop.mpr fun B => ?_
  set ε : ℝ := (max B 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
  have hev := hlo.bound hε
  have hev' : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (log2 x)‖ ≤ ε * ‖(log2 x) ^ (1 : ℝ)‖ ∧ 0 < log2 x ∧ 0 < log3 x := by
    filter_upwards [tendsto_log2_atTop.eventually hev,
                    tendsto_log2_atTop.eventually_gt_atTop (0 : ℝ),
                    tendsto_log3_atTop.eventually_gt_atTop (0 : ℝ)] with x hx h2 h3
    exact ⟨hx, h2, h3⟩
  rcases eventually_atTop.mp hev' with ⟨M, hM⟩
  refine ⟨M, fun x hx => ?_⟩
  rcases hM x hx with ⟨hle, h2, h3⟩
  have hnorm1 : ‖Real.log (log2 x)‖ = log3 x := Real.norm_of_nonneg h3.le
  have hnorm2 : ‖(log2 x) ^ (1 : ℝ)‖ = log2 x := by
    rw [Real.rpow_one, Real.norm_of_nonneg h2.le]
  rw [hnorm1, hnorm2] at hle
  have hB_le : B ≤ max B 1 := le_max_left B 1
  have hM1_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hdiv : max B 1 ≤ log2 x / log3 x := by
    rw [le_div_iff₀ h3]
    have hmul : max B 1 * log3 x ≤ max B 1 * (ε * log2 x) :=
      mul_le_mul_of_nonneg_left hle hM1_pos.le
    dsimp [ε] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM1_pos), one_mul] at hmul
    exact hmul
  exact le_trans hB_le hdiv

/-- **Theorem 2 (`Eq. (2.2)` Strictly Sublinear Gap-Encoded Output):**
For every `α > 0`, `N * exp (-α * log log N / log log log N) = o(N)`. -/
theorem gap_output_time_isLittleO_linear {α : ℝ} (hα : 0 < α) :
    gapTimeProfile α =o[atTop] (fun N : ℝ => N) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun x : ℝ => α * (log2 x / log3 x)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_log2_div_log3_atTop
  filter_upwards [htend.eventually_gt_atTop (Real.log (ε⁻¹)),
                  eventually_gt_atTop (0 : ℝ)] with N hgt hN
  have hnonneg : 0 ≤ gapTimeProfile α N := by
    unfold gapTimeProfile; positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hN.le]
  unfold gapTimeProfile
  have hexp_le : Real.exp (-(α * (log2 N / log3 N))) ≤ ε := by
    have h1 : Real.exp (-(α * (log2 N / log3 N))) ≤ Real.exp (-(Real.log (ε⁻¹))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(Real.log (ε⁻¹))) = ε := by
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hε), inv_inv]
    linarith
  calc N * Real.exp (-(α * (log2 N / log3 N)))
      ≤ N * ε := mul_le_mul_of_nonneg_left hexp_le hN.le
    _ = ε * N := by ring

/-- **Remark 1 (Stage 2 Dominates Stage 3 for Every Fixed `κ > 0`):**
For every `κ > 0`, `α > 0`, and `m : ℕ`,
`N * (log log N)^m / (log N)^κ = o(N * exp (-α * log log N / log log log N))`. -/
theorem stage2_dominates_power_saving {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (m : ℕ) :
    (fun N : ℝ => N * (log2 N) ^ m / (log1 N) ^ κ) =o[atTop] gapTimeProfile α := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (2 : ℝ),
                  tendsto_log1_atTop.eventually_gt_atTop (2 : ℝ),
                  tendsto_log2_atTop.eventually_gt_atTop (1 : ℝ),
                  tendsto_log3_atTop.eventually_gt_atTop (2 * α / κ + 1),
                  power_saving_dominates_log2_pow (κ := κ / 8) (by linarith) m,
                  (tendsto_rpow_atTop (by linarith : (0 : ℝ) < κ / 4)).comp tendsto_log1_atTop
                    |>.eventually_gt_atTop (ε⁻¹)] with N hN hL2 h2_gt1 h3_gt hdom hbig
  have hL2' : 2 < Real.log N := hL2
  have hLpos : 0 < Real.log N := by linarith
  have h2pos : 0 < log2 N := lt_trans zero_lt_one h2_gt1
  have h3pos : 0 < log3 N := by
    have : 0 < 2 * α / κ + 1 := by positivity
    linarith
  -- Step 1: `α * log2 N / log3 N ≤ (κ / 2) * log2 N`, so `exp (α * N₂ / N₃) ≤ N₁ ^ (κ / 2)`.
  have hexp_bound : Real.exp (α * (log2 N / log3 N)) ≤ (Real.log N) ^ (κ / 2) := by
    have hdiv_le : α / log3 N ≤ κ / 2 := by
      rw [div_le_iff₀ h3pos]
      have h1 : 2 * α / κ < log3 N := by linarith
      have h2 := (div_lt_iff₀ hκ).mp h1
      linarith
    have hmul_le : α * (log2 N / log3 N) ≤ (κ / 2) * log2 N := by
      calc α * (log2 N / log3 N) = (α / log3 N) * log2 N := by ring
        _ ≤ (κ / 2) * log2 N := mul_le_mul_of_nonneg_right hdiv_le h2pos.le
    calc Real.exp (α * (log2 N / log3 N))
        ≤ Real.exp ((κ / 2) * log2 N) := Real.exp_le_exp.mpr hmul_le
      _ = Real.exp (Real.log (Real.log N) * (κ / 2)) := by unfold log2; ring_nf
      _ = (Real.log N) ^ (κ / 2) := (Real.rpow_def_of_pos hLpos (κ / 2)).symm
  -- Step 2: `N + 2 ≤ N^2` and `2 * log N ≤ (log N)^2`, so `(log2 N)^m ≤ (log N)^(κ / 4)`.
  have hlog2m_le : (log2 N) ^ m ≤ (Real.log N) ^ (κ / 4) := by
    have hNsq : N + 2 ≤ N ^ 2 := by nlinarith
    have hlog_le : Real.log (N + 2) ≤ (Real.log N) ^ (2 : ℝ) := by
      have h1 : Real.log (N + 2) ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) hNsq
      have h2 : Real.log (N ^ 2) = 2 * Real.log N := by
        rw [Real.log_pow]; norm_num
      have h3 : 2 * Real.log N ≤ (Real.log N) ^ 2 := by nlinarith
      rw [Real.rpow_two]
      linarith
    have hlogN2_pos : 0 < Real.log (N + 2) := Real.log_pos (by linarith)
    calc (log2 N) ^ m
        ≤ (Real.log (N + 2)) ^ (κ / 8) := hdom
      _ ≤ ((Real.log N) ^ (2 : ℝ)) ^ (κ / 8) :=
          Real.rpow_le_rpow hlogN2_pos.le hlog_le (by linarith)
      _ = (Real.log N) ^ (κ / 4) := by
          rw [← Real.rpow_mul hLpos.le]; congr 1; ring
  -- Step 3: Combine `(log2 N)^m * exp (α * N₂ / N₃) ≤ N₁^(3κ/4) = N₁^κ / N₁^(κ/4) ≤ ε * N₁^κ`.
  have hsplit : (Real.log N) ^ κ =
      ((Real.log N) ^ (κ / 4) * (Real.log N) ^ (κ / 2)) * (Real.log N) ^ (κ / 4) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; ring
  have hε_mul : (1 : ℝ) ≤ ε * (Real.log N) ^ (κ / 4) := by
    have hbig' : ε⁻¹ < (Real.log N) ^ (κ / 4) := hbig
    have h2 : ε * ε⁻¹ < ε * (Real.log N) ^ (κ / 4) := mul_lt_mul_of_pos_left hbig' hε
    rw [mul_inv_cancel₀ (ne_of_gt hε)] at h2
    exact h2.le
  have hprod_le : (log2 N) ^ m * Real.exp (α * (log2 N / log3 N)) ≤ ε * (Real.log N) ^ κ := by
    have h1 : (log2 N) ^ m * Real.exp (α * (log2 N / log3 N)) ≤
        (Real.log N) ^ (κ / 4) * (Real.log N) ^ (κ / 2) :=
      mul_le_mul hlog2m_le hexp_bound (by positivity) (by positivity)
    have hp34 : 0 ≤ (Real.log N) ^ (κ / 4) * (Real.log N) ^ (κ / 2) := by positivity
    calc (log2 N) ^ m * Real.exp (α * (log2 N / log3 N))
        ≤ ((Real.log N) ^ (κ / 4) * (Real.log N) ^ (κ / 2)) * 1 := by linarith
      _ ≤ ((Real.log N) ^ (κ / 4) * (Real.log N) ^ (κ / 2)) * (ε * (Real.log N) ^ (κ / 4)) :=
          mul_le_mul_of_nonneg_left hε_mul hp34
      _ = ε * (((Real.log N) ^ (κ / 4) * (Real.log N) ^ (κ / 2)) * (Real.log N) ^ (κ / 4)) := by ring
      _ = ε * (Real.log N) ^ κ := by rw [← hsplit]
  have hLκ_pos : 0 < (Real.log N) ^ κ := Real.rpow_pos_of_pos hLpos κ
  have hexp_pos : 0 < Real.exp (α * (log2 N / log3 N)) := Real.exp_pos _
  have hnorm_lhs : ‖N * (log2 N) ^ m / (log1 N) ^ κ‖ = N * (log2 N) ^ m / (Real.log N) ^ κ := by
    unfold log1; exact Real.norm_of_nonneg (by positivity)
  have hnorm_rhs : ‖gapTimeProfile α N‖ = N * Real.exp (-(α * (log2 N / log3 N))) := by
    unfold gapTimeProfile; exact Real.norm_of_nonneg (by positivity)
  rw [hnorm_lhs, hnorm_rhs, div_le_iff₀ hLκ_pos]
  have hrew : ε * (N * Real.exp (-(α * (log2 N / log3 N)))) * (Real.log N) ^ κ =
      N * (ε * (Real.log N) ^ κ) * (Real.exp (α * (log2 N / log3 N)))⁻¹ := by
    rw [Real.exp_neg]; ring
  rw [hrew, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
  calc N * (log2 N) ^ m * Real.exp (α * (log2 N / log3 N))
      = N * ((log2 N) ^ m * Real.exp (α * (log2 N / log3 N))) := by ring
    _ ≤ N * (ε * (Real.log N) ^ κ) := mul_le_mul_of_nonneg_left hprod_le (by linarith)

/-- **Proposition 1, Eqs. (4.11) & (4.15) (Single-Exponent Overflow Margin):**
For every fixed integer `c ≥ 2`, `(2 * log 2) * (3 * c + 22) - (3 * c + 18) > c + 11`.
This guarantees that AKS repair of all flagged `W₂`-blocks in Proposition 1(b) takes
`o(N / N₁^2)` bit operations using the single exponent `c` and `R₄ = ⌈(3 c + 22) N₂⌉`. -/
theorem overflow_exponent_margin {c : ℕ} (hc : 2 ≤ c) :
    (c : ℝ) + 11 < (2 * Real.log 2) * (3 * (c : ℝ) + 22) - (3 * (c : ℝ) + 18) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpos : (0 : ℝ) < 3 * (c : ℝ) + 22 := by linarith
  have hmul : (4 / 3 : ℝ) * (3 * (c : ℝ) + 22) < (2 * Real.log 2) * (3 * (c : ℝ) + 22) := by
    nlinarith
  linarith

/-- **Section 3 (Integer Upper Approximant of `N₁ = log N`):**
If `k = ⌈log₂ N⌉ ≥ 1` satisfies `log N ≤ k * log 2 < log N + log 2` and `q⁺` satisfies
`log 2 ≤ q⁺ ≤ log 2 + 1 / (4 k)`, then `widehat{N}₁ := ⌈q⁺ k⌉₊` satisfies
`log N ≤ widehat{N}₁ ≤ log N + 2`. -/
theorem log2_integer_upper_approx {k : ℕ} (hk : 1 ≤ k) {q_hi N : ℝ}
    (hq_lo : Real.log 2 ≤ q_hi) (hq_hi : q_hi ≤ Real.log 2 + 1 / (4 * (k : ℝ)))
    (hN_lo : Real.log N ≤ (k : ℝ) * Real.log 2)
    (hN_hi : (k : ℝ) * Real.log 2 < Real.log N + Real.log 2) :
    Real.log N ≤ (⌈q_hi * (k : ℝ)⌉₊ : ℝ) ∧ (⌈q_hi * (k : ℝ)⌉₊ : ℝ) ≤ Real.log N + 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    have h := Real.log_two_lt_d9
    linarith
  have hprod_lo : (k : ℝ) * Real.log 2 ≤ q_hi * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_right hq_lo hk_pos.le
    linarith
  have hprod_nonneg : 0 ≤ q_hi * (k : ℝ) := by
    have : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg hk_pos.le hlog2_pos.le
    linarith
  have hprod_hi : q_hi * (k : ℝ) ≤ (k : ℝ) * Real.log 2 + 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hq_hi hk_pos.le
    have h2 : (Real.log 2 + 1 / (4 * (k : ℝ))) * (k : ℝ) = (k : ℝ) * Real.log 2 + 1 / 4 := by
      field_simp
    linarith
  have hceil_ge : q_hi * (k : ℝ) ≤ (⌈q_hi * (k : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceil_lt : (⌈q_hi * (k : ℝ)⌉₊ : ℝ) < q_hi * (k : ℝ) + 1 := Nat.ceil_lt_add_one hprod_nonneg
  exact ⟨by linarith, by linarith⟩

/-- **Theorems 1 & 2 (`Eqs. (2.1) & (2.3)` Strictly `o(N / log N)` Working Space):**
For every `α > 0`, `(N / log N) * exp (-α * log log N / log log log N) = o(N / log N)`.
In particular, Theorem 1 uses strictly fewer than one bit of working space per prime on average. -/
theorem sub_prime_count_space_isLittleO {α : ℝ} (hα : 0 < α) :
    (fun N : ℝ => (N / log1 N) * Real.exp (-(α * (log2 N / log3 N)))) =o[atTop]
      (fun N : ℝ => N / log1 N) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun x : ℝ => α * (log2 x / log3 x)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_log2_div_log3_atTop
  filter_upwards [htend.eventually_gt_atTop (Real.log (ε⁻¹)),
                  tendsto_log1_atTop.eventually_gt_atTop (0 : ℝ),
                  eventually_gt_atTop (0 : ℝ)] with N hgt hL hN
  have hq : 0 ≤ N / log1 N := div_nonneg hN.le hL.le
  have hexp_pos : 0 ≤ Real.exp (-(α * (log2 N / log3 N))) := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hq hexp_pos), Real.norm_of_nonneg hq]
  have hexp_le : Real.exp (-(α * (log2 N / log3 N))) ≤ ε := by
    have h1 : Real.exp (-(α * (log2 N / log3 N))) ≤ Real.exp (-(Real.log (ε⁻¹))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(Real.log (ε⁻¹))) = ε := by
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hε), inv_inv]
    linarith
  calc (N / log1 N) * Real.exp (-(α * (log2 N / log3 N)))
      ≤ (N / log1 N) * ε := mul_le_mul_of_nonneg_left hexp_le hq
    _ = ε * (N / log1 N) := by ring

/-- **Theorem 2 (`Eqs. (2.2)–(2.3)` Time–Space Tradeoff Profiles):**
For every `θ ∈ (0, 1)` and `α > 0`, the gap-encoded time profile is `o(N)` and the working-space
profile is simultaneously `o(N / log N)`. -/
theorem tradeoff_time_space_profiles {θ α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) :
    (gapTimeProfile ((1 - θ) * α) =o[atTop] (fun N : ℝ => N)) ∧
    ((fun N : ℝ => (N / log1 N) * Real.exp (-((θ * α) * (log2 N / log3 N)))) =o[atTop]
      (fun N : ℝ => N / log1 N)) :=
  ⟨gap_output_time_isLittleO_linear (mul_pos (sub_pos.mpr hθ1) hα),
   sub_prime_count_space_isLittleO (mul_pos hθ0 hα)⟩

/-- **Section 6.3, Eq. (6.8) (`K_max` Stage 2 Vanishing Bound):**
With `K_max ≤ W₁ / (ρ * R₁^6)` and `R₁ ≥ N₂ > 0`, Stage 2 at `K = K_max` satisfies
`K_max * (ρ / W₁) * N₂^4 * N₃ ≤ N₃ / N₂^2`, and `log3 N / (log2 N)^2 = o(1)`. -/
theorem Kmax_stage2_vanishes :
    (∀ {Kmax W1 rho R1 N2 N3 : ℝ}, 0 < W1 → 0 < rho → 0 < N2 → N2 ≤ R1 → 0 ≤ N3 →
      Kmax ≤ W1 / (rho * R1 ^ 6) →
      Kmax * (rho / W1) * N2 ^ 4 * N3 ≤ N3 / N2 ^ 2) ∧
    ((fun N : ℝ => log3 N / (log2 N) ^ 2) =o[atTop] (fun _ : ℝ => (1 : ℝ))) := by
  constructor
  · intro Kmax W1 rho R1 N2 N3 hW1 hrho hN2 hR1 hN3 hK
    have hR1_pos : 0 < R1 := lt_of_lt_of_le hN2 hR1
    have hpow_le : N2 ^ 6 ≤ R1 ^ 6 := pow_le_pow_left₀ hN2.le hR1 6
    have h1 : Kmax * (rho / W1) ≤ 1 / R1 ^ 6 := by
      have hmul := mul_le_mul_of_nonneg_right hK (div_nonneg hrho.le hW1.le)
      have hsimp : W1 / (rho * R1 ^ 6) * (rho / W1) = 1 / R1 ^ 6 := by field_simp
      linarith
    have h2 : 1 / R1 ^ 6 ≤ 1 / N2 ^ 6 :=
      one_div_le_one_div_of_le (pow_pos hN2 6) hpow_le
    have h3 : Kmax * (rho / W1) ≤ 1 / N2 ^ 6 := le_trans h1 h2
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hN2.le 4) hN3)
    have hsimp2 : (1 / N2 ^ 6) * (N2 ^ 4 * N3) = N3 / N2 ^ 2 := by field_simp
    linarith
  · have hlo : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (2 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hev := hlo.bound hε
    filter_upwards [tendsto_log2_atTop.eventually hev,
                    tendsto_log2_atTop.eventually_gt_atTop (0 : ℝ),
                    tendsto_log3_atTop.eventually_gt_atTop (0 : ℝ)] with N hle h2 h3
    have hnorm1 : ‖Real.log (log2 N)‖ = log3 N := Real.norm_of_nonneg h3.le
    have hnorm2 : ‖(log2 N) ^ (2 : ℝ)‖ = (log2 N) ^ 2 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h2.le _), Real.rpow_two]
    rw [hnorm1, hnorm2] at hle
    have hq_nonneg : 0 ≤ log3 N / (log2 N) ^ 2 := div_nonneg h3.le (sq_nonneg _)
    rw [Real.norm_of_nonneg hq_nonneg, Real.norm_of_nonneg zero_le_one, mul_one]
    exact (div_le_iff₀ (sq_pos_of_pos h2)).mpr (by linarith)

end PrimeMTM
