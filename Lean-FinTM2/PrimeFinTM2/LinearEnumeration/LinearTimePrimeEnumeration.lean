import PrimeFinTM2.LinearEnumeration.StreamingMachineAndCorrectness
import PrimeFinTM2.StackMachine.StrictInputOutput
import PrimeFinTM2.LinearEnumeration.TimeLowerBoundFromOutputLength

/-!
# Theorem 1 on `Turing.FinTM2`

Proves the reduction to a sub-`n log n` multiplier

```lean
theorem linearTimePrimeEnumeration_of_multiplier : PrimeFinTM2.Model.LinearTimePrimeEnumerationOfMultiplier
```

proving Theorem 1 (`thm:linear`, Eq. (2.1)) of `Paper/main.tex` on Mathlib's deterministic
multi-stack Turing machine model `Turing.FinTM2`:

Given any `κ > 0` and any `FinTM2` integer multiplier running in time `O(n (log n)^{1 - κ})`, there
exists a `FinTM2` with the strict input and output discipline (`TM2IODiscipline`) that, given `N` in
binary, enumerates all primes `p ≤ N` in ascending binary order
(`encodeNatList (Model.primesUpTo N)`) with worst-case cost, for every `ε > 0`:
- time `Θ(N)` bit operations: `O(N)` is proved here and `Ω(N)` is
  `primesUpTo_finTM2_time_lower_bound` of `TimeLowerBoundFromOutputLength.lean`, and
- space `O((N / log N) · exp(-(log 2 - ε) · log log N / log log log N))` bits.
-/

open Turing Computability StateTransition Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.PrimeCounting PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Elementary `O(thm1SpaceTarget ε)` & `O(N)` Helpers -/

private lemma eventually_natEnc_le_four_log1 :
    ∀ᶠ N : ℕ in atTop, ∀ q ≤ 2 * N + 2, ((natEnc q).length : ℝ) ≤ 5 * log1 (N : ℝ) := by
  filter_upwards [eventually_thm1Params_basic] with N hbas q hq
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ log1 (N : ℝ) := hbas.2.1
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith only [hl1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq1 : (natEnc q).length ≤ (natEnc (2 * N + 2)).length := natEnc_length_mono hq
  have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := 2 * N + 2) (by omega)
  have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h3N : ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by push_cast; linarith only [show (1000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  have hlog : Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ log1 (N : ℝ) + 2 := by
    have h1 := Real.log_le_log (by positivity) h3N
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    change Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) + 2
    linarith only [h1, h4]
  have hdiv : Real.log ((2 * N + 2 : ℕ) : ℝ) / Real.log 2 ≤ 2 * (log1 (N : ℝ) + 2) := by
    rw [div_le_iff₀ (by linarith only [hlog2])]
    nlinarith only [hlog, hlog2, hl1_pos]
  have hcast : ((natEnc q).length : ℝ) ≤ ((encodingNatBool.encode (2 * N + 2)).length : ℝ) := by exact_mod_cast hq1
  linarith only [hcast, hlen, hdiv, hl1]

private lemma eventually_thm1ChunkSize_le_two_N_add_two :
    ∀ᶠ N : ℕ in atTop, thm1ChunkSize (computeSieveParams N) ≤ 2 * N + 2 := by
  filter_upwards [eventually_thm1Params_basic, eventually_log2_pow_le_log1 10] with N hbas hl2_10
  set p := computeSieveParams N; set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hg := (thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1
  have hR1_le : p.R1 ≤ p.N1hat := by
    have h1 : (p.R1 : ℝ) ≤ 2 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : l1 / 2 ≤ (p.N1hat : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : l2 ^ 2 ≤ l2 ^ 10 := pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 10)
    have h4 : 4 * l2 ≤ l2 ^ 2 := by nlinarith only [hl2]
    have hR : (p.R1 : ℝ) ≤ (p.N1hat : ℝ) := by linarith only [h1, h2, h3, h4, hl2_10]
    exact_mod_cast hR
  have hsq : p.R1 * p.R1 ≤ p.N1hat * p.N1hat := Nat.mul_le_mul hR1_le hR1_le
  have hdiv : p.L0 * (p.R1 * p.R1) / (p.N1hat * p.N1hat) ≤ p.L0 := by
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm (p.N1hat * p.N1hat)]
    exact Nat.mul_le_mul_left p.L0 hsq
  have hkC_le : thm1ChunkSize p ≤ p.L0 := by
    unfold thm1ChunkSize; exact max_le (by omega) hdiv
  omega

private lemma isBigO_thm1Space_sum_helper {a : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ =>
      (N : ℝ) * (log2 (N : ℝ)) ^ a / (((computeSieveParams N).K : ℝ) * log1 (N : ℝ)) +
      (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm1SpaceTarget ε := by
  have h1 := isBigO_N_mul_l2_pow_div_K_l1 (a := (a : ℝ)) hε
  have h1' : (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ a / (((computeSieveParams N).K : ℝ) * log1 (N : ℝ))) =O[atTop]
      thm1SpaceTarget ε := by
    refine h1.congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
    dsimp only; rw [Real.rpow_natCast]
  exact h1'.add (isBigO_N_div_logSq_thm1Space hε)

private lemma isBigO_initDerived_div_logSq (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmThm1InitDerived M).timeOf (computeSieveParams N) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmThm1InitDerived M).spaceOf (computeSieveParams N) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Cd, hCd⟩ := tmThm1InitDerived_bounds M
  obtain ⟨Cp, hCp⟩ := paramsEnc_computeSieveParams_length_le
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
  have hBoth : ∀ᶠ N : ℕ in atTop,
      ((tmThm1InitDerived M).timeOf (computeSieveParams N) : ℝ) ≤
        10 ^ 12 * ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
      ((tmThm1InitDerived M).spaceOf (computeSieveParams N) : ℝ) ≤
        10 ^ 12 * ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    filter_upwards [eventually_thm1Params_basic, eventually_log1_pow_le_rpow14 100 (by decide),
      eventually_natEnc_le_four_log1] with N hbas h100 hbit
    set p := computeSieveParams N
    set l1 := log1 (N : ℝ)
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    set L := (paramsEnc p).length + 1
    have hL_le : (L : ℝ) ≤ 10 * ((Cp : ℝ) + 1) * l1 := by
      have h1 : (paramsEnc p).length ≤ Cp * ((natEnc N).length + 1) := hCp N
      have h2 := hbit N (by omega)
      have hcast : (L : ℝ) ≤ (Cp : ℝ) * (((natEnc N).length : ℝ) + 1) + 1 := by exact_mod_cast (Nat.succ_le_succ h1)
      nlinarith only [hcast, h2, hl1, Nat.cast_nonneg (α := ℝ) Cp]
    have h200L : ((200 * L : ℕ) : ℝ) ≤ 2000 * ((Cp : ℝ) + 1) * l1 := by push_cast; linarith only [hL_le]
    have hCp1_nn : (0 : ℝ) ≤ (Cp : ℝ) + 1 := add_nonneg (Nat.cast_nonneg Cp) zero_le_one
    have hCm_nn : (0 : ℝ) ≤ Cm := le_trans zero_le_one hCm1
    have hmul : (mulTimeBound M (200 * L) : ℝ) ≤ 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 := by
      have hml := hM_lin (200 * L)
      have h200L_nn : (0 : ℝ) ≤ ((200 * L : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlog : Real.log (((200 * L : ℕ) : ℝ) + 2) + 1 ≤ (((200 * L : ℕ) : ℝ) + 2) := by
        linarith only [Real.log_le_sub_one_of_pos (show 0 < ((200 * L : ℕ) : ℝ) + 2 by linarith only [h200L_nn])]
      have hprod : (((200 * L : ℕ) : ℝ) + 1) * (Real.log (((200 * L : ℕ) : ℝ) + 2) + 1) ≤
          (3000 * ((Cp : ℝ) + 1) * l1) ^ 2 := by
        have ha : ((200 * L : ℕ) : ℝ) + 1 ≤ 3000 * ((Cp : ℝ) + 1) * l1 := by nlinarith only [h200L, hl1, Nat.cast_nonneg (α := ℝ) Cp]
        have hb : Real.log (((200 * L : ℕ) : ℝ) + 2) + 1 ≤ 3000 * ((Cp : ℝ) + 1) * l1 := by
          have : ((200 * L : ℕ) : ℝ) + 2 ≤ 3000 * ((Cp : ℝ) + 1) * l1 := by nlinarith only [h200L, hl1, Nat.cast_nonneg (α := ℝ) Cp]
          linarith only [hlog, this]
        have h3000_nn : 0 ≤ 3000 * ((Cp : ℝ) + 1) * l1 :=
          mul_nonneg (mul_nonneg (by norm_num) hCp1_nn) hl1_pos.le
        have hm := mul_le_mul ha hb (add_nonneg (Real.log_nonneg (by linarith only [h200L_nn])) zero_le_one) h3000_nn
        linarith only [hm, show (3000 * ((Cp : ℝ) + 1) * l1) * (3000 * ((Cp : ℝ) + 1) * l1) = (3000 * ((Cp : ℝ) + 1) * l1) ^ 2 by ring]
      have hm := mul_le_mul_of_nonneg_left hprod hCm_nn
      have hsq_nn : 0 ≤ ((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hCm_nn) (sq_nonneg _)
      linarith only [hml, hm, hsq_nn,
        show Cm * (3000 * ((Cp : ℝ) + 1) * l1) ^ 2 = 9 * 10 ^ 6 * (((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2) by ring,
        show 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 = 10 ^ 8 * (((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2) by ring,
        show Cm * (((200 * L : ℕ) : ℝ) + 1) * (Real.log (((200 * L : ℕ) : ℝ) + 2) + 1) =
          Cm * ((((200 * L : ℕ) : ℝ) + 1) * (Real.log (((200 * L : ℕ) : ℝ) + 2) + 1)) by ring]
    have hl4_N : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
      have h4 : l1 ^ 4 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      linarith only [h4, h100, hN14, show l1 ^ 2 * l1 ^ 2 = l1 ^ 4 by ring]
    have hb := hCd p; dsimp only at hb
    have hL2 : (L : ℝ) ^ 2 ≤ 100 * ((Cp : ℝ) + 1) ^ 2 * l1 ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
      linarith only [h, show (10 * ((Cp : ℝ) + 1) * l1) ^ 2 = 100 * ((Cp : ℝ) + 1) ^ 2 * l1 ^ 2 by ring]
    have hL1 : (L : ℝ) ≤ 10 * ((Cp : ℝ) + 1) ^ 2 * l1 ^ 2 := by
      have ha : (Cp : ℝ) + 1 ≤ ((Cp : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) Cp]
      have hb' : l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
      have hm := mul_le_mul ha hb' hl1_pos.le (sq_nonneg _)
      linarith only [hL_le, hm, show 10 * ((Cp : ℝ) + 1) * l1 = 10 * (((Cp : ℝ) + 1) * l1) by ring,
        show 10 * ((Cp : ℝ) + 1) ^ 2 * l1 ^ 2 = 10 * (((Cp : ℝ) + 1) ^ 2 * l1 ^ 2) by ring]
    have hCd_le : (Cd : ℝ) ≤ (Cd : ℝ) + 1 := by linarith
    have hNdiv_nn : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg _)
    refine ⟨?_, ?_⟩
    · have hcast : ((tmThm1InitDerived M).timeOf p : ℝ) ≤ (Cd : ℝ) * ((L : ℝ) ^ 2 + (mulTimeBound M (200 * L) : ℝ)) := by exact_mod_cast hb.1
      have hsum : (L : ℝ) ^ 2 + (mulTimeBound M (200 * L) : ℝ) ≤ 2 * 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have ha : 100 * ((Cp : ℝ) + 1) ^ 2 * l1 ^ 2 ≤ 100 * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hl4_N (show 0 ≤ 100 * ((Cp : ℝ) + 1) ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
          have h2 := le_mul_of_one_le_right (show 0 ≤ 100 * ((Cp : ℝ) + 1) ^ 2 * ((N : ℝ) / l1 ^ 2) from
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hNdiv_nn) hCm1
          linarith only [h1, h2, show 100 * ((Cp : ℝ) + 1) ^ 2 * ((N : ℝ) / l1 ^ 2) * Cm = 100 * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2) by ring]
        have hb' := mul_le_mul_of_nonneg_left hl4_N (show 0 ≤ 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm from
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCm_nn)
        have hnn : 0 ≤ ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) hCm_nn) hNdiv_nn
        linarith only [hL2, ha, hmul, hb', hnn]
      have hCd1_nn : (0 : ℝ) ≤ (Cd : ℝ) + 1 := add_nonneg (Nat.cast_nonneg Cd) zero_le_one
      have hm := mul_le_mul hCd_le hsum (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hCd1_nn
      have hnn : 0 ≤ ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCd1_nn (sq_nonneg _)) hCm_nn) hNdiv_nn
      linarith only [hcast, hm, hnn,
        show ((Cd : ℝ) + 1) * (2 * 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2)) =
          2 * 10 ^ 8 * (((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 12 * ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2) =
          10 ^ 12 * (((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * ((N : ℝ) / l1 ^ 2)) by ring]
    · have hcast : ((tmThm1InitDerived M).spaceOf p : ℝ) ≤ (Cd : ℝ) * ((L : ℝ) + (mulTimeBound M (200 * L) : ℝ) * (maxPushCount M.tm : ℝ)) := by exact_mod_cast hb.2.1
      have hMp_ge : (maxPushCount M.tm : ℝ) ≤ Mp := le_max_right _ _
      have hMp_nn : (0 : ℝ) ≤ Mp := le_trans zero_le_one hMp1
      have hCM1 : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
      have hsum : (L : ℝ) + (mulTimeBound M (200 * L) : ℝ) * (maxPushCount M.tm : ℝ) ≤
          2 * 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have ha : 10 * ((Cp : ℝ) + 1) ^ 2 * l1 ^ 2 ≤ 10 * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hl4_N (show 0 ≤ 10 * ((Cp : ℝ) + 1) ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
          have h2 := le_mul_of_one_le_right (show 0 ≤ 10 * ((Cp : ℝ) + 1) ^ 2 * ((N : ℝ) / l1 ^ 2) from
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hNdiv_nn) hCM1
          linarith only [h1, h2, show 10 * ((Cp : ℝ) + 1) ^ 2 * ((N : ℝ) / l1 ^ 2) * (Cm * Mp) = 10 * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2) by ring]
        have hb' : (mulTimeBound M (200 * L) : ℝ) * (maxPushCount M.tm : ℝ) ≤
            10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 * Mp :=
          mul_le_mul hmul hMp_ge (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCm_nn) (sq_nonneg _))
        have hb'' := mul_le_mul_of_nonneg_left hl4_N (show 0 ≤ 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp from
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCm_nn) hMp_nn)
        have hnn : 0 ≤ ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hCm_nn) hMp_nn) hNdiv_nn
        linarith only [hL1, ha, hb', hb'', hnn,
          show 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 * Mp = 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * l1 ^ 2 by ring]
      have hCd1_nn : (0 : ℝ) ≤ (Cd : ℝ) + 1 := add_nonneg (Nat.cast_nonneg Cd) zero_le_one
      have hm := mul_le_mul hCd_le hsum (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hCd1_nn
      have hnn : 0 ≤ ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd1_nn (sq_nonneg _)) hCm_nn) hMp_nn) hNdiv_nn
      linarith only [hcast, hm, hnn,
        show ((Cd : ℝ) + 1) * (2 * 10 ^ 8 * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2)) =
          2 * 10 ^ 8 * (((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 12 * ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2) =
          10 ^ 12 * (((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
  refine ⟨IsBigO.of_bound (10 ^ 12 * ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm) ?_,
    IsBigO.of_bound (10 ^ 12 * ((Cd : ℝ) + 1) * ((Cp : ℝ) + 1) ^ 2 * Cm * Mp) ?_⟩
  · filter_upwards [hBoth] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) (sq_nonneg _))]
    exact hN.1
  · filter_upwards [hBoth] with N hN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) (sq_nonneg _))]
    exact hN.2

/-! ## Section 2: Asymptotic Bounds for `tmThm1Init M` and Streaming Phase -/

/-- Initialization time `(tmThm1Init M).timeOf N` is `O(N)`. -/
theorem tmThm1Init_time_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmThm1Init M).timeOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  obtain ⟨Ci, hCi1, hCi⟩ := tmThm1Init_fast_bounds M
  obtain ⟨Cctx, hCctx_pos, hCtx_ev⟩ := eventually_thm1_ctx_and_stateLen_le
  obtain ⟨Cst, hCst1, hSt_ev⟩ := eventually_thm1_streaming_chunk_bounds
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hSpLin := isBigO_thm1Space_linear hε0
  have hDivLin : (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] (fun N : ℕ => (N : ℝ)) :=
    (isBigO_N_div_logSq_thm1Space hε0).trans hSpLin
  have h1 := (thm1_computeParams_isBigO M hκ hM).1.trans hDivLin
  have h2 := (isBigO_initDerived_div_logSq M hκ hM).1.trans hDivLin
  have h3 := thm1_baseTape_time_isBigO M hκ hM
  have h4 := (thm1_higherPower_isBigO M hκ hM).1.trans hDivLin
  have h5 := (thm1_batchPrimeCount_isBigO M hκ hM).1.trans hDivLin
  have h6 : (fun N : ℕ =>
      let p := computeSieveParams N
      let n' := thm1NPrime p; let T := thm1BatchT p
      ((recCtxEnc (thm1CtxFor N)).length : ℝ) + ((natEnc N).length : ℝ) +
      ((natEnc (thm1ChunkSize p)).length : ℝ) + ((natEnc p.K).length : ℝ) +
      ((natEnc p.L0).length : ℝ) + ((natEnc n').length : ℝ) + ((natEnc T).length : ℝ) +
      ((natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length : ℝ) + 1) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
    have hTarget := (isBigO_thm1Space_sum_helper (a := 1) hε0).trans hSpLin
    refine IsBigO.trans (IsBigO.of_bound (100 * (Cctx + Cst + 1)) ?_) hTarget
    filter_upwards [eventually_thm1Params_basic, hCtx_ev, hSt_ev, eventually_natEnc_le_four_log1,
      eventually_log1_pow_le_rpow14 100 (by decide), eventually_thm1ChunkSize_le_two_N_add_two] with N hbas hCtx hSt hbit h100 hChunk_le
    dsimp only at hCtx hSt ⊢
    set p := computeSieveParams N; set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl2 : 1000 ≤ l2 := hbas.2.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hl2_pos : 0 < l2 := by linarith only [hl2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < p.K by omega)
    have hg := (thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1
    have hn'_eq : thm1NPrime p = p.K * p.L0 := rfl
    have hK_le : p.K ≤ 2 * N + 2 := le_trans (Nat.le_mul_of_pos_right p.K (by omega : 0 < p.L0)) (by omega)
    have hL0_le : p.L0 ≤ 2 * N + 2 := by omega
    have hn'_le : thm1NPrime p ≤ 2 * N + 2 := by omega
    have hT_le : thm1BatchT p ≤ 2 * N + 2 := le_trans hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    have hBaseLen : ((natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length : ℝ) ≤ 2 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      rw [natListEnc_length_eq]; push_cast; linarith only [hSt.2.1]
    have hl1_div : l1 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
      have h3 : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      linarith only [h3, h100, hN14, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
    have h1_nn : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
    have h2_nn : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg _)
    rw [Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg, zero_le_one]),
        Real.norm_of_nonneg (by simp only [pow_one]; exact add_nonneg h1_nn h2_nn)]
    have hA := hCtx.1
    have hB1 := hbit N (by omega); have hB2 := hbit (thm1ChunkSize p) hChunk_le
    have hB3 := hbit p.K hK_le; have hB4 := hbit p.L0 hL0_le
    have hB5 := hbit (thm1NPrime p) hn'_le; have hB6 := hbit (thm1BatchT p) hT_le
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := le_trans (by linarith only [hl1]) hl1_div
    simp only [pow_one]
    nlinarith only [hA, hBaseLen, hB1, hB2, hB3, hB4, hB5, hB6, hl1_div, h1_le, h1_nn, h2_nn, hCctx_pos, hCst1]
  have hSum := ((((h1.add h2).add h3).add h4).add h5).add h6
  refine IsBigO.trans (IsBigO.of_bound (Ci : ℝ) ?_) hSum
  filter_upwards [eventually_ge_atTop thm1ThresholdN0] with N hN
  have hbd := (hCi hN).1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg, zero_le_one])]
  have hcast := Nat.cast_le (α := ℝ).mpr hbd
  push_cast at hcast ⊢
  linarith only [hcast]

/-- Initialization working space `(tmThm1Init M).spaceOf N` is `O(thm1SpaceTarget ε)` for every `ε > 0`. -/
theorem tmThm1Init_space_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((tmThm1Init M).spaceOf N : ℝ)) =O[atTop] thm1SpaceTarget ε := by
  obtain ⟨Ci, hCi1, hCi⟩ := tmThm1Init_fast_bounds M
  obtain ⟨Cctx, hCctx_pos, hCtx_ev⟩ := eventually_thm1_ctx_and_stateLen_le
  obtain ⟨Cst, hCst1, hSt_ev⟩ := eventually_thm1_streaming_chunk_bounds
  have hDivSp := isBigO_N_div_logSq_thm1Space hε
  have h1 := (thm1_computeParams_isBigO M hκ hM).2.trans hDivSp
  have h2 := (isBigO_initDerived_div_logSq M hκ hM).2.trans hDivSp
  have h3 := thm1_baseTape_space_isBigO M hκ hM hε
  have h4 := (thm1_higherPower_isBigO M hκ hM).2.trans hDivSp
  have h5 := (thm1_batchPrimeCount_isBigO M hκ hM).2.trans hDivSp
  have h6 : (fun N : ℕ =>
      let p := computeSieveParams N
      let n' := thm1NPrime p; let T := thm1BatchT p
      ((recCtxEnc (thm1CtxFor N)).length : ℝ) + ((natEnc N).length : ℝ) +
      ((natEnc (thm1ChunkSize p)).length : ℝ) + ((natEnc p.K).length : ℝ) +
      ((natEnc p.L0).length : ℝ) + ((natEnc n').length : ℝ) + ((natEnc T).length : ℝ) +
      ((natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length : ℝ) + 1) =O[atTop] thm1SpaceTarget ε := by
    have hTarget := isBigO_thm1Space_sum_helper (a := 1) hε
    refine IsBigO.trans (IsBigO.of_bound (100 * (Cctx + Cst + 1)) ?_) hTarget
    filter_upwards [eventually_thm1Params_basic, hCtx_ev, hSt_ev, eventually_natEnc_le_four_log1,
      eventually_log1_pow_le_rpow14 100 (by decide), eventually_thm1ChunkSize_le_two_N_add_two] with N hbas hCtx hSt hbit h100 hChunk_le
    dsimp only at hCtx hSt ⊢
    set p := computeSieveParams N; set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl2 : 1000 ≤ l2 := hbas.2.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hl2_pos : 0 < l2 := by linarith only [hl2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < p.K by omega)
    have hg := (thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1
    have hn'_eq : thm1NPrime p = p.K * p.L0 := rfl
    have hK_le : p.K ≤ 2 * N + 2 := le_trans (Nat.le_mul_of_pos_right p.K (by omega : 0 < p.L0)) (by omega)
    have hL0_le : p.L0 ≤ 2 * N + 2 := by omega
    have hn'_le : thm1NPrime p ≤ 2 * N + 2 := by omega
    have hT_le : thm1BatchT p ≤ 2 * N + 2 := le_trans hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    have hBaseLen : ((natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length : ℝ) ≤ 2 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      rw [natListEnc_length_eq]; push_cast; linarith only [hSt.2.1]
    have hl1_div : l1 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
      have h3 : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      linarith only [h3, h100, hN14, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
    have h1_nn : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
    have h2_nn : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg _)
    rw [Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg, zero_le_one]),
        Real.norm_of_nonneg (by simp only [pow_one]; exact add_nonneg h1_nn h2_nn)]
    have hA := hCtx.1
    have hB1 := hbit N (by omega); have hB2 := hbit (thm1ChunkSize p) hChunk_le
    have hB3 := hbit p.K hK_le; have hB4 := hbit p.L0 hL0_le
    have hB5 := hbit (thm1NPrime p) hn'_le; have hB6 := hbit (thm1BatchT p) hT_le
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := le_trans (by linarith only [hl1]) hl1_div
    simp only [pow_one]
    nlinarith only [hA, hBaseLen, hB1, hB2, hB3, hB4, hB5, hB6, hl1_div, h1_le, h1_nn, h2_nn, hCctx_pos, hCst1]
  have hSum := ((((h1.add h2).add h3).add h4).add h5).add h6
  refine IsBigO.trans (IsBigO.of_bound (Ci : ℝ) ?_) hSum
  filter_upwards [eventually_ge_atTop thm1ThresholdN0] with N hN
  have hbd := (hCi hN).2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg, zero_le_one])]
  have hcast := Nat.cast_le (α := ℝ).mpr hbd
  push_cast at hcast ⊢
  linarith only [hcast]

/-- Initial state encoding length `(thm1StreamStEnc (thm1StreamInit N)).length` is `O(thm1SpaceTarget ε)`. -/
lemma thm1StreamInit_enc_length_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((thm1StreamStEnc (thm1StreamInit N)).length : ℝ)) =O[atTop] thm1SpaceTarget ε := by
  obtain ⟨Cctx, hCctx_pos, hCtx_ev⟩ := eventually_thm1_ctx_and_stateLen_le
  have hTarget := isBigO_thm1Space_sum_helper (a := 1) hε
  refine IsBigO.trans (IsBigO.of_bound (100 * (Cctx + 1)) ?_) hTarget
  filter_upwards [eventually_ge_atTop thm1ThresholdN0, eventually_thm1Params_basic, hCtx_ev,
    eventually_natEnc_le_four_log1, eventually_log1_pow_le_rpow14 100 (by decide),
    eventually_thm1ChunkSize_le_two_N_add_two] with N hN0 hbas hCtx hbit h100 hChunk_le
  dsimp only at hCtx ⊢
  set p := computeSieveParams N; set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < p.K by omega)
  have hg := (thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1
  have hn'_eq : thm1NPrime p = p.K * p.L0 := rfl
  have hK_le : p.K ≤ 2 * N + 2 := le_trans (Nat.le_mul_of_pos_right p.K (by omega : 0 < p.L0)) (by omega)
  have hLen : (thm1StreamStEnc (thm1StreamInit N)).length ≤
      4 * (natEnc N).length + 4 * (natEnc (thm1ChunkSize p)).length + 2 * (natEnc p.K).length +
      2 * (recCtxEnc (thm1CtxFor N)).length + 20 := by
    unfold thm1StreamInit; simp only [hN0, ↓reduceIte]
    dsimp only [thm1StreamStEnc, nat2Enc, p]; simp only [pairBitEnc_length, listBitEnc, List.length_nil]; omega
  have hl1_div : l1 ≤ (N : ℝ) / l1 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
    have h3 : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
    have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    linarith only [h3, h100, hN14, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
  have h1_le : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := le_trans (by linarith only [hl1]) hl1_div
  have hcast : ((thm1StreamStEnc (thm1StreamInit N)).length : ℝ) ≤
      4 * ((natEnc N).length : ℝ) + 4 * ((natEnc (thm1ChunkSize p)).length : ℝ) +
      2 * ((natEnc p.K).length : ℝ) + 2 * ((recCtxEnc (thm1CtxFor N)).length : ℝ) + 20 := by exact_mod_cast hLen
  have hB1 := hbit N (by omega); have hB2 := hbit (thm1ChunkSize p) hChunk_le; have hB3 := hbit p.K hK_le
  have h1_nn : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
  have h2_nn : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by simp only [pow_one]; exact add_nonneg h1_nn h2_nn)]
  simp only [pow_one]
  nlinarith only [hcast, hCtx.1, hB1, hB2, hB3, hl1_div, h1_le, h1_nn, h2_nn, hCctx_pos]

set_option maxHeartbeats 400000 in
/-- Streaming phase total time `tFn N = O(N)` from the flat per-input time bound. -/
private lemma thm1_streamPhase_time_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    (Ctr : ℕ) (tFn : ℕ → ℕ)
    (hBoundT : ∀ N : ℕ, thm1ThresholdN0 ≤ N →
      let p := computeSieveParams N
      let ctx := thm1CtxFor N
      let kC := thm1ChunkSize p
      let baseGaps := primeGapsUpTo (2 * p.L0 - 1)
      let segGsRaw := fun s => segPrimeGaps (s * p.L0) p.L0
      let segGs := fun s => scanRangeGaps 0 (N + 1) (segGsRaw s)
      let W := (natEnc N).length + (natEnc kC).length + 2
      let maxSegBits := max (natListEnc baseGaps).length
        ((Finset.Ico 2 p.K).sup (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length))
      let maxChunks := max (chunkLinear kC baseGaps).length
        ((Finset.Ico 2 p.K).sup (fun s => (chunkLinear kC (segGs s)).length))
      let totalChunks := (chunkLinear kC baseGaps).length +
        ∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length
      let stateLen := (thm1StreamStEnc (thm1StreamInit N)).length + 6 * maxSegBits + 4 * maxChunks * (W + 4) + 100
      tFn N ≤ Ctr * (
        (encodeNatList (Model.primesUpTo N)).length +
        (totalChunks + p.K + 2) * (stateLen + W + 1) +
        ∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) +
        ∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
        tmPrepGapChunks.timeOf (kC, baseGaps) +
        ∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) +
        p.K * maxSegBits)) :
    (fun N : ℕ => (tFn N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
    obtain ⟨Cp_gc, hCp_gc1, hPrep⟩ := tmPrepGapChunks_bounds
    obtain ⟨Crec, hCrec1, hRec_ev⟩ := eventually_thm1_recElim_bounds M hκ hM
    obtain ⟨Cctx, hCctx_pos, hCtx_ev⟩ := eventually_thm1_ctx_and_stateLen_le
    obtain ⟨Cst, hCst1, hSt_ev⟩ := eventually_thm1_streaming_chunk_bounds
    set Ctot : ℝ := 10 ^ 12 * (Ctr : ℝ) * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2
    refine IsBigO.of_bound Ctot ?_
    filter_upwards [eventually_ge_atTop thm1ThresholdN0, eventually_thm1Params_basic, hRec_ev, hCtx_ev,
      hSt_ev, eventually_thm1ChunkSize_bounds, eventually_thm1ChunkSize_le_two_N_add_two, eventually_natEnc_le_four_log1,
      eventually_log1_pow_le_rpow14 100 (by decide), eventually_log2_pow_le_log1 10] with N hN0 hbas hRec hCtx hSt hCh hChunk_le hbit h100 hl2_10
    dsimp only at hRec hCtx hSt hCh ⊢
    have hbd := hBoundT N hN0
    clear hBoundT
    set p := computeSieveParams N; set ctx := thm1CtxFor N; set kC := thm1ChunkSize p
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    set baseGaps := primeGapsUpTo (2 * p.L0 - 1)
    set segGsRaw := fun s => segPrimeGaps (s * p.L0) p.L0
    set segGs := fun s => scanRangeGaps 0 (N + 1) (segGsRaw s)
    set W := (natEnc N).length + (natEnc kC).length + 2
    set maxSegBits := max (natListEnc baseGaps).length
      ((Finset.Ico 2 p.K).sup (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length))
    set maxChunks := max (chunkLinear kC baseGaps).length
      ((Finset.Ico 2 p.K).sup (fun s => (chunkLinear kC (segGs s)).length))
    set totalChunks := (chunkLinear kC baseGaps).length +
      ∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length
    set stateLen := (thm1StreamStEnc (thm1StreamInit N)).length + 6 * maxSegBits + 4 * maxChunks * (W + 4) + 100
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl2 : 1000 ≤ l2 := hbas.2.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hl2_pos : 0 < l2 := by linarith only [hl2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
    have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
    have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
      have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have := one_le_pow₀ (by linarith only [hl2] : (1 : ℝ) ≤ l2) (n := 6); linarith only [this]
      exact le_trans hbas.2.2.2.2.2.2.1 (div_le_self hl1_pos.le h7)
    have hg := (thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1
    have hCst_nn : (0 : ℝ) ≤ Cst := le_trans zero_le_one hCst1
    have hSeg_nn : (0 : ℝ) ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
    have hDiv_nn : (0 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg _)
    have hL1L2_nn : (0 : ℝ) ≤ l1 / l2 ^ 2 := div_nonneg hl1_pos.le (sq_nonneg _)
    have hW_le : (W : ℝ) ≤ 12 * l1 := by
      have h1 := hbit N (by omega); have h2 := hbit kC hChunk_le
      dsimp only [W]; push_cast; linarith only [h1, h2, hl1]
    have hl1_div : l1 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
      have h3 : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      linarith only [h3, h100, hN14, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
    have hl1_le_seg : l1 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
      have h1 : (N : ℝ) / l1 ^ 2 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hl1_pos) (mul_pos hK_pos hl1_pos)]
        have h2 : (p.K : ℝ) * l1 ≤ l1 ^ 2 * l2 := by
          have ha := mul_le_mul_of_nonneg_right hK_le_l1 hl1_pos.le
          have hb := le_mul_of_one_le_right (sq_nonneg l1) (by linarith only [hl2] : (1 : ℝ) ≤ l2)
          linarith only [ha, hb, show l1 * l1 = l1 ^ 2 by ring]
        nlinarith only [h2, hN_pos]
      exact le_trans hl1_div h1
    have hSeg_len_le : ∀ s ∈ Finset.Ico 2 p.K, (segGs s).length ≤ (segGsRaw s).length := by
      intro s _
      have h1 : (segGs s).length = (gapDecode (segGs s)).length := by
        have haux : ∀ prev l, (gapDecodeAux prev l).length = l.length := by
          intro prev l; induction l generalizing prev with
          | nil => rfl | cons g r ih => simp [gapDecodeAux, ih]
        cases h : segGs s with | nil => rfl | cons g r => simp [gapDecode, haux]
      have h2 : (segGsRaw s).length = (gapDecode (segGsRaw s)).length := by
        have haux : ∀ prev l, (gapDecodeAux prev l).length = l.length := by
          intro prev l; induction l generalizing prev with
          | nil => rfl | cons g r ih => simp [gapDecodeAux, ih]
        cases h : segGsRaw s with | nil => rfl | cons g r => simp [gapDecode, haux]
      rw [h1, h2]; dsimp only [segGs]; rw [gapDecode_scanRangeGaps]; exact List.length_filter_le _ _
    have hScan_t : ∀ s ∈ Finset.Ico 2 p.K,
        (tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) : ℝ) ≤ 4 * 10 ^ 6 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      intro s hs
      have ht := tmScanRangeGaps_timeOf_le 0 (N + 1) (segGsRaw s)
      have h0 : (scNatEnc 0).length = 0 := rfl
      have hsc : (scNatEnc (N + 1)).length = (natEnc (N + 1)).length := rfl
      rw [h0, hsc, zero_add] at ht
      have hcast : (tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) : ℝ) ≤
          460000 * (((natEnc (N + 1)).length : ℝ) + (gapStreamBits (segGsRaw s) : ℝ) + 1) := by exact_mod_cast ht
      have hNp1 := hbit (N + 1) (by omega)
      have hgs := (hSt.2.2.2.1 s hs).2.1
      nlinarith only [hcast, hNp1, hgs, hl1_le_seg, hl1, hCst1, hSeg_nn]
    have hSeg_bits : ∀ s ∈ Finset.Ico 2 p.K,
        ((natListEnc (segGsRaw s)).length : ℝ) + ((natListEnc (segGs s)).length : ℝ) ≤
          2 * 10 ^ 4 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      intro s hs
      have h1 : ((natListEnc (segGsRaw s)).length : ℝ) ≤ 2 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
        rw [natListEnc_length_eq]; push_cast; linarith only [(hSt.2.2.2.1 s hs).2.1]
      have h2_nat : (natListEnc (segGs s)).length ≤ tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)) :=
        tm2Spec_output_length_le_spaceOf tmScanRangeGaps (0, (N + 1, segGsRaw s))
      have hsp := tmScanRangeGaps_spaceOf_le 0 (N + 1) (segGsRaw s)
      have h0 : (scNatEnc 0).length = 0 := rfl
      have hsc : (scNatEnc (N + 1)).length = (natEnc (N + 1)).length := rfl
      rw [h0, hsc, zero_add] at hsp
      have hcast : ((natListEnc (segGs s)).length : ℝ) ≤
          1400 * (((natEnc (N + 1)).length : ℝ) + (gapStreamBits (segGsRaw s) : ℝ) + 1) := by
        exact_mod_cast le_trans h2_nat hsp
      have hNp1 := hbit (N + 1) (by omega)
      have hgs := (hSt.2.2.2.1 s hs).2.1
      nlinarith only [h1, hcast, hNp1, hgs, hl1_le_seg, hl1, hCst1, hSeg_nn]
    have hMaxSegBits : (maxSegBits : ℝ) ≤ 2 * 10 ^ 4 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      dsimp only [maxSegBits]; rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [natListEnc_length_eq]; push_cast
        have hnn : 0 ≤ Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := mul_nonneg hCst_nn hSeg_nn
        linarith only [hSt.2.1, hnn]
      · have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
        obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne
          (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length)
        rw [hsup, Nat.cast_add]; exact hSeg_bits s0 hs0
    have hChunkCnt_seg : ∀ s ∈ Finset.Ico 2 p.K, ((chunkLinear kC (segGs s)).length : ℝ) ≤ 2 * Cst * (l1 / l2 ^ 2) := by
      intro s hs
      have h1 := chunkLinear_length_le_div_succ hCh.1 (segGs s)
      have h2 := Nat.div_le_div_right (c := kC) (hSeg_len_le s hs)
      have h3 : ((segGsRaw s).length / kC : ℕ) ≤ (chunkLinear kC (segGsRaw s)).length := by
        have hfl := congrArg List.length (chunkLinear_flatten hCh.1 (segGsRaw s))
        have hsum : (chunkLinear kC (segGsRaw s)).flatten.length ≤ (chunkLinear kC (segGsRaw s)).length * kC := by
          have : ∀ ls : List (List ℕ), (∀ c ∈ ls, c.length ≤ kC) → ls.flatten.length ≤ ls.length * kC := by
            intro ls hls; induction ls with
            | nil => simp
            | cons a as ih =>
              simp only [List.flatten_cons, List.length_append, List.length_cons]
              have h1' := hls a List.mem_cons_self
              have h2' := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
              nlinarith
          exact this _ (chunkLinear_mem_length_le hCh.1 (segGsRaw s))
        rw [hfl] at hsum
        exact Nat.div_le_of_le_mul (by rwa [mul_comm])
      have hcast : ((chunkLinear kC (segGs s)).length : ℝ) ≤ ((chunkLinear kC (segGsRaw s)).length : ℝ) + 1 := by exact_mod_cast (by omega : (chunkLinear kC (segGs s)).length ≤ (chunkLinear kC (segGsRaw s)).length + 1)
      have h1_le : (1 : ℝ) ≤ l1 / l2 ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hl2_pos)]
        exact le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 10)) hl2_10
      have hraw := (hSt.2.2.2.1 s hs).2.2
      nlinarith only [hcast, hraw, h1_le, hCst1]
    have hMaxChunks : (maxChunks : ℝ) ≤ 2 * Cst * (l1 / l2 ^ 2) := by
      dsimp only [maxChunks]; rw [Nat.cast_max]
      refine max_le (by
        have hnn : 0 ≤ Cst * (l1 / l2 ^ 2) := mul_nonneg hCst_nn hL1L2_nn
        linarith only [hSt.2.2.1, hnn]) ?_
      have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne (fun s => (chunkLinear kC (segGs s)).length)
      rw [hsup]; exact hChunkCnt_seg s0 hs0
    have hTotalChunks : (totalChunks : ℝ) ≤ 4 * Cst * ((p.K : ℝ) * l1 / l2 ^ 2) := by
      dsimp only [totalChunks]; push_cast
      have hsum := Finset.sum_le_sum hChunkCnt_seg
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum
      have hcard : ((p.K - 2 : ℕ) : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast Nat.sub_le p.K 2
      have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * Cst * (l1 / l2 ^ 2) from mul_nonneg (mul_nonneg (by norm_num) hCst_nn) hL1L2_nn)
      have h1K : (1 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast (show 1 ≤ p.K by omega)
      have hb : Cst * (l1 / l2 ^ 2) ≤ Cst * ((p.K : ℝ) * l1 / l2 ^ 2) := by
        have := le_mul_of_one_le_left (mul_nonneg hCst_nn hL1L2_nn) h1K
        linarith only [this, show (p.K : ℝ) * (Cst * (l1 / l2 ^ 2)) = Cst * ((p.K : ℝ) * l1 / l2 ^ 2) by ring]
      have hnn : 0 ≤ Cst * ((p.K : ℝ) * l1 / l2 ^ 2) := mul_nonneg hCst_nn (div_nonneg (mul_nonneg hK_pos.le hl1_pos.le) (sq_nonneg _))
      linarith only [hSt.2.2.1, hsum, hm, hb, hnn,
        show (p.K : ℝ) * (2 * Cst * (l1 / l2 ^ 2)) = 2 * (Cst * ((p.K : ℝ) * l1 / l2 ^ 2)) by ring]
    have hStateLen : (stateLen : ℝ) ≤ 2 * 10 ^ 5 * (Cctx + Cst + 1) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
      have hinit_len : ((thm1StreamStEnc (thm1StreamInit N)).length : ℝ) ≤
          4 * ((natEnc N).length : ℝ) + 4 * ((natEnc kC).length : ℝ) + 2 * ((natEnc p.K).length : ℝ) +
          2 * ((recCtxEnc ctx).length : ℝ) + 20 := by
        have hnat : (thm1StreamStEnc (thm1StreamInit N)).length ≤
            4 * (natEnc N).length + 4 * (natEnc kC).length + 2 * (natEnc p.K).length +
            2 * (recCtxEnc ctx).length + 20 := by
          unfold thm1StreamInit; simp only [hN0, ↓reduceIte]
          dsimp only [thm1StreamStEnc, nat2Enc, p, ctx, kC]; simp only [pairBitEnc_length, listBitEnc, List.length_nil]; omega
        exact_mod_cast hnat
      have hn'_eq : thm1NPrime p = p.K * p.L0 := rfl
      have hK_le' : p.K ≤ 2 * N + 2 := le_trans (Nat.le_mul_of_pos_right p.K (by omega : 0 < p.L0)) (by omega)
      have hMW : 4 * (maxChunks : ℝ) * ((W : ℝ) + 4) ≤ 200 * Cst * ((N : ℝ) / l1 ^ 2) := by
        have hm := mul_le_mul hMaxChunks (show (W : ℝ) + 4 ≤ 13 * l1 by linarith only [hW_le, hl1])
          (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) hCst_nn) hL1L2_nn)
        have hl2_le : l1 ^ 2 / l2 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
          have h1 : l1 ^ 2 / l2 ^ 2 ≤ l1 ^ 2 := div_le_self (sq_nonneg l1) (by nlinarith only [hl2])
          have h2 : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
            have h4 : l1 ^ 4 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
            have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
            linarith only [h4, h100, hN14, show l1 ^ 2 * l1 ^ 2 = l1 ^ 4 by ring]
          exact le_trans h1 h2
        have hm2 := mul_le_mul_of_nonneg_left hl2_le (show 0 ≤ 104 * Cst from mul_nonneg (by norm_num) hCst_nn)
        have hnn : 0 ≤ Cst * ((N : ℝ) / l1 ^ 2) := mul_nonneg hCst_nn hDiv_nn
        linarith only [hm, hm2, hnn,
          show 4 * (2 * Cst * (l1 / l2 ^ 2)) * (13 * l1) = 104 * Cst * (l1 ^ 2 / l2 ^ 2) by ring]
      have h1_le : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := le_trans (by linarith only [hl1]) hl1_div
      have hB1 := hbit N (by omega); have hB2 := hbit kC hChunk_le; have hB3 := hbit p.K hK_le'
      dsimp only [stateLen]; push_cast
      nlinarith only [hinit_len, hCtx.1, hMaxSegBits, hMW, hB1, hB2, hB3, hl1_div, h1_le, hSeg_nn, hDiv_nn, hCctx_pos, hCst1]
    -- Bound each of the 7 terms in `hbd` by `O(N)`!
    have hT1 : ((encodeNatList (Model.primesUpTo N)).length : ℝ) ≤ 6 * (N : ℝ) :=
      PrimeFinTM2.NumberTheory.encodeNatList_primesUpTo_le_six_mul N
    have hT2 : (((totalChunks + p.K + 2) * (stateLen + W + 1) : ℕ) : ℝ) ≤
        5 * 10 ^ 6 * (Cctx + Cst + 1) ^ 2 * (N : ℝ) := by
      have hF1 : ((totalChunks + p.K + 2 : ℕ) : ℝ) ≤ 8 * Cst * ((p.K : ℝ) * l1 / l2 ^ 2) := by
        have h1_le : (1 : ℝ) ≤ l1 / l2 ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hl2_pos)]
          exact le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 10)) hl2_10
        have hK_le_kl : (p.K : ℝ) ≤ (p.K : ℝ) * l1 / l2 ^ 2 := by
          have := le_mul_of_one_le_right hK_pos.le h1_le
          linarith only [this, show (p.K : ℝ) * (l1 / l2 ^ 2) = (p.K : ℝ) * l1 / l2 ^ 2 by ring]
        have h2_le : (2 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast (show 2 ≤ p.K by omega)
        push_cast; nlinarith only [hTotalChunks, hK_le_kl, h2_le, hCst1]
      have hF2 : ((stateLen + W + 1 : ℕ) : ℝ) ≤ 25 * 10 ^ 4 * (Cctx + Cst + 1) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
        have h1_le : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := le_trans (by linarith only [hl1]) hl1_div
        push_cast; nlinarith only [hStateLen, hW_le, hl1_div, h1_le, hSeg_nn, hDiv_nn, hCctx_pos, hCst1]
      have hProd : ((p.K : ℝ) * l1 / l2 ^ 2) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ≤ 2 * (N : ℝ) := by
        have hrew : ((p.K : ℝ) * l1 / l2 ^ 2) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) =
            (N : ℝ) / l2 + (p.K : ℝ) * (N : ℝ) / (l1 * l2 ^ 2) := by
          field_simp [hK_pos.ne', hl1_pos.ne', hl2_pos.ne']
        rw [hrew]
        have ha : (N : ℝ) / l2 ≤ (N : ℝ) := div_le_self hN_pos.le (by linarith only [hl2])
        have hb : (p.K : ℝ) * (N : ℝ) / (l1 * l2 ^ 2) ≤ (N : ℝ) := by
          rw [div_le_iff₀ (mul_pos hl1_pos (sq_pos_of_pos hl2_pos))]
          have h1 : (p.K : ℝ) ≤ l1 * l2 ^ 2 := le_trans hK_le_l1 (le_mul_of_one_le_right hl1_pos.le (by nlinarith only [hl2]))
          nlinarith only [h1, hN_pos]
        linarith only [ha, hb]
      have hm := mul_le_mul hF1 hF2 (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hCst_nn) (div_nonneg (mul_nonneg hK_pos.le hl1_pos.le) (sq_nonneg _)))
      push_cast at hm ⊢
      have hhm := mul_le_mul_of_nonneg_left hProd (show 0 ≤ 8 * Cst * (25 * 10 ^ 4 * (Cctx + Cst + 1)) from
        mul_nonneg (mul_nonneg (by norm_num) hCst_nn) (mul_nonneg (by norm_num) (by linarith only [hCctx_pos, hCst1])))
      have hCst_le : Cst ≤ Cctx + Cst + 1 := by linarith only [hCctx_pos]
      have hC_mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCst_le (show 0 ≤ Cctx + Cst + 1 by linarith only [hCctx_pos, hCst1])) hN_pos.le
      have hnn : 0 ≤ (Cctx + Cst + 1) ^ 2 * (N : ℝ) := mul_nonneg (sq_nonneg _) hN_pos.le
      linarith only [hm, hhm, hC_mul, hnn,
        show 8 * Cst * ((p.K : ℝ) * l1 / l2 ^ 2) * (25 * 10 ^ 4 * (Cctx + Cst + 1) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) =
          8 * Cst * (25 * 10 ^ 4 * (Cctx + Cst + 1)) * (((p.K : ℝ) * l1 / l2 ^ 2) * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) by ring,
        show 8 * Cst * (25 * 10 ^ 4 * (Cctx + Cst + 1)) * (2 * (N : ℝ)) = 4 * 10 ^ 6 * (Cst * (Cctx + Cst + 1) * (N : ℝ)) by ring,
        show (Cctx + Cst + 1) * (Cctx + Cst + 1) * (N : ℝ) = (Cctx + Cst + 1) ^ 2 * (N : ℝ) by ring]
    have hNK_nn : (0 : ℝ) ≤ (N : ℝ) / (p.K : ℝ) := div_nonneg hN_pos.le hK_pos.le
    have hT4 : ((∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) : ℕ) : ℝ) ≤ 4 * 10 ^ 6 * Cst * (N : ℝ) := by
      rw [Nat.cast_sum]
      have h1 := Finset.sum_le_sum hScan_t
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at h1
      have hcard : ((p.K - 2 : ℕ) : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast Nat.sub_le p.K 2
      have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4 * 10 ^ 6 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) from
        mul_nonneg (mul_nonneg (by norm_num) hCst_nn) hSeg_nn)
      have hrew : (p.K : ℝ) * (4 * 10 ^ 6 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) = 4 * 10 ^ 6 * Cst * ((N : ℝ) * (l2 / l1)) := by
        field_simp [hK_pos.ne', hl1_pos.ne']
      have hl21 : l2 / l1 ≤ 1 := (div_le_one hl1_pos).mpr (by linarith only [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl])
      have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN_pos.le hl21) (show 0 ≤ 4 * 10 ^ 6 * Cst from mul_nonneg (by norm_num) hCst_nn)
      linarith only [h1, hm, hrew, h3]
    have hPrep_seg : ∀ (gs : List ℕ), gs.foldl (· + ·) 0 ≤ N →
        (gs.length : ℝ) ≤ Cst * ((N : ℝ) / ((p.K : ℝ) * l1)) →
        ((chunkLinear kC gs).length : ℝ) ≤ 2 * Cst * (l1 / l2 ^ 2) →
        ((natListEnc gs).length : ℝ) ≤ 2 * 10 ^ 4 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) →
        (tmPrepGapChunks.timeOf (kC, gs) : ℝ) ≤ 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * ((N : ℝ) / (p.K : ℝ)) := by
      intro gs hfold hgl hcm hgb
      have hpb := (hPrep kC gs hCh.1).1
      have hcast : (tmPrepGapChunks.timeOf (kC, gs) : ℝ) ≤
          (Cp_gc : ℝ) * (((gs.length : ℝ) + ((chunkLinear kC gs).length : ℝ) + 1) *
            (((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1) + ((natListEnc gs).length : ℝ) + 1) := by
        exact_mod_cast hpb
      have hWgs : ((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1 ≤ 12 * l1 := by
        have ha := hbit (gs.foldl (· + ·) 0) (by omega); have hb := hbit kC hChunk_le; linarith only [ha, hb, hl1]
      have hcm_le : ((chunkLinear kC gs).length : ℝ) ≤ 2 * Cst * ((N : ℝ) / ((p.K : ℝ) * l1)) := by
        have h1 : l1 / l2 ^ 2 ≤ (N : ℝ) / ((p.K : ℝ) * l1) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hl2_pos) (mul_pos hK_pos hl1_pos)]
          have h2 : l1 * ((p.K : ℝ) * l1) ≤ (N : ℝ) := by
            have ha : (p.K : ℝ) * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hK_le_l1, sq_nonneg l1]
            have hb : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
            have hc : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
            linarith only [ha, hb, h100, hc, show l1 * ((p.K : ℝ) * l1) = (p.K : ℝ) * l1 ^ 2 by ring]
          have h3 := le_mul_of_one_le_right hN_pos.le (by nlinarith only [hl2] : (1 : ℝ) ≤ l2 ^ 2)
          linarith only [h2, h3]
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Cst from mul_nonneg (by norm_num) hCst_nn)
        linarith only [hcm, hm]
      have h1_le : (1 : ℝ) ≤ (N : ℝ) / ((p.K : ℝ) * l1) := by
        have h1 : (1 : ℝ) ≤ l1 / l2 ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hl2_pos)]
          exact le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 10)) hl2_10
        have h2 : l1 / l2 ^ 2 ≤ (N : ℝ) / ((p.K : ℝ) * l1) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hl2_pos) (mul_pos hK_pos hl1_pos)]
          have h3 : (p.K : ℝ) * l1 ^ 2 ≤ (N : ℝ) := by
            have ha : (p.K : ℝ) * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hK_le_l1, sq_nonneg l1]
            have hb : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
            have hc : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
            linarith only [ha, hb, h100, hc]
          have h4 := le_mul_of_one_le_right hN_pos.le (by nlinarith only [hl2] : (1 : ℝ) ≤ l2 ^ 2)
          linarith only [h3, h4, show l1 * ((p.K : ℝ) * l1) = (p.K : ℝ) * l1 ^ 2 by ring]
        exact le_trans h1 h2
      have hprod : ((gs.length : ℝ) + ((chunkLinear kC gs).length : ℝ) + 1) *
          (((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1) ≤ 48 * Cst * ((N : ℝ) / (p.K : ℝ)) := by
        have hsum1 : (gs.length : ℝ) + ((chunkLinear kC gs).length : ℝ) + 1 ≤ 4 * Cst * ((N : ℝ) / ((p.K : ℝ) * l1)) := by
          nlinarith only [hgl, hcm_le, h1_le, hCst1]
        have hm := mul_le_mul hsum1 hWgs
          (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
          (mul_nonneg (mul_nonneg (by norm_num) hCst_nn) (div_nonneg hN_pos.le (mul_nonneg hK_pos.le hl1_pos.le)))
        have hrew : 4 * Cst * ((N : ℝ) / ((p.K : ℝ) * l1)) * (12 * l1) = 48 * Cst * ((N : ℝ) / (p.K : ℝ)) := by
          field_simp [hK_pos.ne', hl1_pos.ne']; ring
        linarith only [hm, hrew]
      have hgb' : ((natListEnc gs).length : ℝ) ≤ 2 * 10 ^ 4 * Cst * ((N : ℝ) / (p.K : ℝ)) := by
        have hl21 : l2 / l1 ≤ 1 := (div_le_one hl1_pos).mpr (by linarith only [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl])
        have hrew : (N : ℝ) * l2 / ((p.K : ℝ) * l1) = ((N : ℝ) / (p.K : ℝ)) * (l2 / l1) := by field_simp [hK_pos.ne', hl1_pos.ne']
        have h1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) / (p.K : ℝ) := by rw [hrew]; exact mul_le_of_le_one_right hNK_nn hl21
        have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * 10 ^ 4 * Cst from mul_nonneg (by norm_num) hCst_nn)
        linarith only [hgb, hm]
      have h1_NK : (1 : ℝ) ≤ (N : ℝ) / (p.K : ℝ) := le_trans h1_le (by
        have hrew : (N : ℝ) / ((p.K : ℝ) * l1) = ((N : ℝ) / (p.K : ℝ)) / l1 := by field_simp [hK_pos.ne', hl1_pos.ne']
        rw [hrew]; exact div_le_self hNK_nn (by linarith only [hl1]))
      have htot : ((gs.length : ℝ) + ((chunkLinear kC gs).length : ℝ) + 1) *
          (((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1) +
          ((natListEnc gs).length : ℝ) + 1 ≤ 3 * 10 ^ 4 * Cst * ((N : ℝ) / (p.K : ℝ)) := by
        have hnn : 0 ≤ Cst * ((N : ℝ) / (p.K : ℝ)) := mul_nonneg hCst_nn hNK_nn
        nlinarith only [hprod, hgb', h1_NK, hCst1, hnn]
      have hm := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg (α := ℝ) Cp_gc)
      linarith only [hcast, hm, show (Cp_gc : ℝ) * (3 * 10 ^ 4 * Cst * ((N : ℝ) / (p.K : ℝ))) = 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * ((N : ℝ) / (p.K : ℝ)) by ring]
    have hBase_fold : baseGaps.foldl (· + ·) 0 ≤ N := by
      have haux : ∀ prev gs, prev ≤ N → (∀ q ∈ gapDecodeAux prev gs, q ≤ N) → gs.foldl (· + ·) prev ≤ N := by
        intro prev gs; induction gs generalizing prev with
        | nil => intro hp _; exact hp
        | cons g r ih =>
          intro _ hq; simp only [List.foldl_cons]
          exact ih (prev + g) (hq (prev + g) (by simp [gapDecodeAux])) (fun x hx => hq x (by simp [gapDecodeAux, hx]))
      refine haux 0 baseGaps (Nat.zero_le N) fun q hq => ?_
      have h0 : gapDecodeAux 0 baseGaps = gapDecode baseGaps := by cases baseGaps <;> simp [gapDecodeAux, gapDecode]
      rw [h0] at hq
      have hdec : gapDecode baseGaps = Model.primesUpTo (2 * p.L0 - 1) := Model.gapDecode_primeGapsUpTo (2 * p.L0 - 1)
      rw [hdec] at hq
      have := (Model.mem_primesUpTo.mp hq).1; have := hg.2.2.2.2.2.1; omega
    have hT5 : (tmPrepGapChunks.timeOf (kC, baseGaps) : ℝ) ≤ 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * (N : ℝ) := by
      have h1 := hPrep_seg baseGaps hBase_fold hSt.1
        (by have hnn : 0 ≤ Cst * (l1 / l2 ^ 2) := mul_nonneg hCst_nn hL1L2_nn; linarith only [hSt.2.2.1, hnn])
        (by rw [natListEnc_length_eq]; push_cast; have hnn : 0 ≤ Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) :=
              mul_nonneg hCst_nn hSeg_nn; linarith only [hSt.2.1, hnn])
      have hNK : (N : ℝ) / (p.K : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le (by exact_mod_cast (show 1 ≤ p.K by omega))
      have hm := mul_le_mul_of_nonneg_left hNK (show 0 ≤ 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst from mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCst_nn)
      linarith only [h1, hm]
    have hT6 : ((∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) : ℕ) : ℝ) ≤ 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * (N : ℝ) := by
      rw [Nat.cast_sum]
      have hpt : ∀ s ∈ Finset.Ico 2 p.K, (tmPrepGapChunks.timeOf (kC, segGs s) : ℝ) ≤ 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * ((N : ℝ) / (p.K : ℝ)) := by
        intro s hs
        have hfold : (segGs s).foldl (· + ·) 0 ≤ N := by
          have haux : ∀ prev gs, prev ≤ N → (∀ q ∈ gapDecodeAux prev gs, q ≤ N) → gs.foldl (· + ·) prev ≤ N := by
            intro prev gs; induction gs generalizing prev with
            | nil => intro hp _; exact hp
            | cons g r ih =>
              intro _ hq; simp only [List.foldl_cons]
              exact ih (prev + g) (hq (prev + g) (by simp [gapDecodeAux])) (fun x hx => hq x (by simp [gapDecodeAux, hx]))
          refine haux 0 (segGs s) (Nat.zero_le N) fun q hq => ?_
          have h0 : gapDecodeAux 0 (segGs s) = gapDecode (segGs s) := by cases segGs s <;> simp [gapDecodeAux, gapDecode]
          rw [h0] at hq; dsimp only [segGs] at hq; rw [gapDecode_scanRangeGaps, List.mem_filter] at hq
          have := of_decide_eq_true hq.2; omega
        have hlen : ((segGs s).length : ℝ) ≤ Cst * ((N : ℝ) / ((p.K : ℝ) * l1)) :=
          le_trans (by exact_mod_cast hSeg_len_le s hs) (hSt.2.2.2.1 s hs).1
        have hbits : ((natListEnc (segGs s)).length : ℝ) ≤ 2 * 10 ^ 4 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) :=
          le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) (natListEnc (segGsRaw s)).length]) (hSeg_bits s hs)
        exact hPrep_seg (segGs s) hfold hlen (hChunkCnt_seg s hs) hbits
      have hsum := Finset.sum_le_sum hpt
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum
      have hcard : ((p.K - 2 : ℕ) : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast Nat.sub_le p.K 2
      have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * ((N : ℝ) / (p.K : ℝ)) from
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCst_nn) hNK_nn)
      have hrew : (p.K : ℝ) * (3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * ((N : ℝ) / (p.K : ℝ))) = 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * (N : ℝ) := by
        field_simp [hK_pos.ne']
      linarith only [hsum, hm, hrew]
    have hT7 : ((p.K * maxSegBits : ℕ) : ℝ) ≤ 2 * 10 ^ 4 * Cst * (N : ℝ) := by
      push_cast
      have hm := mul_le_mul_of_nonneg_left hMaxSegBits hK_pos.le
      have hrew : (p.K : ℝ) * (2 * 10 ^ 4 * Cst * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) = 2 * 10 ^ 4 * Cst * ((N : ℝ) * (l2 / l1)) := by
        field_simp [hK_pos.ne', hl1_pos.ne']
      have hl21 : l2 / l1 ≤ 1 := (div_le_one hl1_pos).mpr (by linarith only [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl])
      have h3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN_pos.le hl21) (show 0 ≤ 2 * 10 ^ 4 * Cst from mul_nonneg (by norm_num) hCst_nn)
      linarith only [hm, hrew, h3]
    have hbd' : tFn N ≤ Ctr * (
        (encodeNatList (Model.primesUpTo N)).length +
        (totalChunks + p.K + 2) * (stateLen + W + 1) +
        ∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) +
        ∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
        tmPrepGapChunks.timeOf (kC, baseGaps) +
        ∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) +
        p.K * maxSegBits) := hbd
    have hcast : (tFn N : ℝ) ≤ (Ctr : ℝ) * (
        ((encodeNatList (Model.primesUpTo N)).length : ℝ) +
        (((totalChunks + p.K + 2 : ℕ) : ℝ) * ((stateLen + W + 1 : ℕ) : ℝ)) +
        ((∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) : ℕ) : ℝ) +
        ((∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) : ℕ) : ℝ) +
        (tmPrepGapChunks.timeOf (kC, baseGaps) : ℝ) +
        ((∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) : ℕ) : ℝ) +
        ((p.K * maxSegBits : ℕ) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hbd'
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul] at h
      exact h
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hN_pos.le]
    have hsum : ((encodeNatList (Model.primesUpTo N)).length : ℝ) +
        (((totalChunks + p.K + 2 : ℕ) : ℝ) * ((stateLen + W + 1 : ℕ) : ℝ)) +
        ((∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) : ℕ) : ℝ) +
        ((∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) : ℕ) : ℝ) +
        (tmPrepGapChunks.timeOf (kC, baseGaps) : ℝ) +
        ((∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) : ℕ) : ℝ) +
        ((p.K * maxSegBits : ℕ) : ℝ) ≤
        10 ^ 12 * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ) := by
      have hS1 : 1 ≤ Crec + Cctx + Cst + 1 := by linarith only [hCrec1, hCctx_pos, hCst1]
      have hS_sq : Crec + Cctx + Cst + 1 ≤ (Crec + Cctx + Cst + 1) ^ 2 := by nlinarith only [hS1]
      have hCp1 : (1 : ℝ) ≤ (Cp_gc : ℝ) := by exact_mod_cast hCp_gc1
      have hCrec_le : Crec ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 := by
        have h1 : Crec ≤ (Crec + Cctx + Cst + 1) ^ 2 := by linarith only [hS_sq, hCctx_pos, hCst1]
        exact le_trans h1 (le_mul_of_one_le_left (sq_nonneg _) hCp1)
      have hCst_le : Cst ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 := by
        have h1 : Cst ≤ (Crec + Cctx + Cst + 1) ^ 2 := by linarith only [hS_sq, hCrec1, hCctx_pos]
        exact le_trans h1 (le_mul_of_one_le_left (sq_nonneg _) hCp1)
      have hCpCst_le : (Cp_gc : ℝ) * Cst ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hS_sq, hCrec1, hCctx_pos]) (Nat.cast_nonneg _)
      have hCC2_le : (Cctx + Cst + 1) ^ 2 ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 := by
        have h1 : (Cctx + Cst + 1) ^ 2 ≤ (Crec + Cctx + Cst + 1) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hCctx_pos, hCst1]) (by linarith only [hCrec1]) 2
        exact le_trans h1 (le_mul_of_one_le_left (sq_nonneg _) hCp1)
      have h1_le : (1 : ℝ) ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 :=
        le_trans (by nlinarith only [hS1]) (le_mul_of_one_le_left (sq_nonneg _) hCp1)
      have hB : 0 ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hN_pos.le
      have hRec1 : ((∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) : ℕ) : ℝ) ≤
          (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ) :=
        le_trans hRec.1 (mul_le_mul_of_nonneg_right hCrec_le hN_pos.le)
      have hT2' : (((totalChunks + p.K + 2 : ℕ) : ℝ) * ((stateLen + W + 1 : ℕ) : ℝ)) ≤
          5 * 10 ^ 6 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hCC2_le hN_pos.le
        push_cast at hT2 ⊢
        linarith only [hT2, hm, show 5 * 10 ^ 6 * (Cctx + Cst + 1) ^ 2 * (N : ℝ) = 5 * 10 ^ 6 * ((Cctx + Cst + 1) ^ 2 * (N : ℝ)) by ring]
      have hT4' : ((∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) : ℕ) : ℝ) ≤
          4 * 10 ^ 6 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hCst_le hN_pos.le
        linarith only [hT4, hm, show 4 * 10 ^ 6 * Cst * (N : ℝ) = 4 * 10 ^ 6 * (Cst * (N : ℝ)) by ring]
      have hT5' : (tmPrepGapChunks.timeOf (kC, baseGaps) : ℝ) ≤
          3 * 10 ^ 4 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hCpCst_le hN_pos.le
        linarith only [hT5, hm, show 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * (N : ℝ) = 3 * 10 ^ 4 * ((Cp_gc : ℝ) * Cst * (N : ℝ)) by ring]
      have hT6' : ((∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) : ℕ) : ℝ) ≤
          3 * 10 ^ 4 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hCpCst_le hN_pos.le
        linarith only [hT6, hm, show 3 * 10 ^ 4 * (Cp_gc : ℝ) * Cst * (N : ℝ) = 3 * 10 ^ 4 * ((Cp_gc : ℝ) * Cst * (N : ℝ)) by ring]
      have hT7' : ((p.K * maxSegBits : ℕ) : ℝ) ≤
          2 * 10 ^ 4 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hCst_le hN_pos.le
        linarith only [hT7, hm, show 2 * 10 ^ 4 * Cst * (N : ℝ) = 2 * 10 ^ 4 * (Cst * (N : ℝ)) by ring]
      have hT1' : ((encodeNatList (Model.primesUpTo N)).length : ℝ) ≤
          6 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right h1_le hN_pos.le
        linarith only [hT1, hm]
      linarith only [hT1', hT2', hRec1, hT4', hT5', hT6', hT7', hB,
        show 10 ^ 12 * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ) =
          10 ^ 12 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) by ring]
    have hm := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) Ctr)
    linarith only [hcast, hm,
      show (Ctr : ℝ) * (10 ^ 12 * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) ^ 2 * (N : ℝ)) = Ctot * (N : ℝ) by dsimp only [Ctot]; ring]
set_option maxHeartbeats 400000 in
/-- Streaming phase peak working space `spFn N = O(thm1SpaceTarget ε)` from the flat space bound. -/
private lemma thm1_streamPhase_space_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    (Ctr : ℕ) (spFn : ℕ → ℕ)
    (hBoundS : ∀ N : ℕ, thm1ThresholdN0 ≤ N →
      let p := computeSieveParams N
      let ctx := thm1CtxFor N
      let kC := thm1ChunkSize p
      let baseGaps := primeGapsUpTo (2 * p.L0 - 1)
      let segGsRaw := fun s => segPrimeGaps (s * p.L0) p.L0
      let segGs := fun s => scanRangeGaps 0 (N + 1) (segGsRaw s)
      let W := (natEnc N).length + (natEnc kC).length + 2
      let maxSegBits := max (natListEnc baseGaps).length
        ((Finset.Ico 2 p.K).sup (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length))
      let maxChunks := max (chunkLinear kC baseGaps).length
        ((Finset.Ico 2 p.K).sup (fun s => (chunkLinear kC (segGs s)).length))
      let stateLen := (thm1StreamStEnc (thm1StreamInit N)).length + 6 * maxSegBits + 4 * maxChunks * (W + 4) + 100
      spFn N ≤ Ctr * (
        stateLen + (kC + 1) * W +
        (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
        (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
        tmPrepGapChunks.spaceOf (kC, baseGaps) +
        (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
        maxSegBits))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (spFn N : ℝ)) =O[atTop] thm1SpaceTarget ε := by
    obtain ⟨Cp_gc, hCp_gc1, hPrep⟩ := tmPrepGapChunks_bounds
    obtain ⟨Crec, hCrec1, hRec_ev⟩ := eventually_thm1_recElim_bounds M hκ hM
    obtain ⟨Cctx, hCctx_pos, hCtx_ev⟩ := eventually_thm1_ctx_and_stateLen_le
    obtain ⟨Cst, hCst1, hSt_ev⟩ := eventually_thm1_streaming_chunk_bounds
    have hTarget := isBigO_thm1Space_sum_helper (a := 3) hε
    set Csp : ℝ := 10 ^ 12 * (Ctr : ℝ) * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1)
    refine IsBigO.trans (IsBigO.of_bound Csp ?_) hTarget
    filter_upwards [eventually_ge_atTop thm1ThresholdN0, eventually_thm1Params_basic, hRec_ev, hCtx_ev,
      hSt_ev, eventually_thm1ChunkSize_bounds, eventually_thm1ChunkSize_le_two_N_add_two, eventually_natEnc_le_four_log1,
      eventually_log1_pow_le_rpow14 100 (by decide), eventually_log2_pow_le_log1 10] with N hN0 hbas hRec hCtx hSt hCh hChunk_le hbit h100 hl2_10
    dsimp only at hRec hCtx hSt hCh ⊢
    have hbd := hBoundS N hN0
    clear hBoundS
    set p := computeSieveParams N; set ctx := thm1CtxFor N; set kC := thm1ChunkSize p
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    set baseGaps := primeGapsUpTo (2 * p.L0 - 1)
    set segGsRaw := fun s => segPrimeGaps (s * p.L0) p.L0
    set segGs := fun s => scanRangeGaps 0 (N + 1) (segGsRaw s)
    set W := (natEnc N).length + (natEnc kC).length + 2
    set maxSegBits := max (natListEnc baseGaps).length
      ((Finset.Ico 2 p.K).sup (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length))
    set maxChunks := max (chunkLinear kC baseGaps).length
      ((Finset.Ico 2 p.K).sup (fun s => (chunkLinear kC (segGs s)).length))
    set stateLen := (thm1StreamStEnc (thm1StreamInit N)).length + 6 * maxSegBits + 4 * maxChunks * (W + 4) + 100
    set Stgt : ℝ := (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl2 : 1000 ≤ l2 := hbas.2.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hl2_pos : 0 < l2 := by linarith only [hl2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
    have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
    have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
      have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have := one_le_pow₀ (by linarith only [hl2] : (1 : ℝ) ≤ l2) (n := 6); linarith only [this]
      exact le_trans hbas.2.2.2.2.2.2.1 (div_le_self hl1_pos.le h7)
    have hg := (thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1
    have hCst_nn : (0 : ℝ) ≤ Cst := le_trans zero_le_one hCst1
    have hDiv_nn : (0 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg _)
    have hL1L2_nn : (0 : ℝ) ≤ l1 / l2 ^ 2 := div_nonneg hl1_pos.le (sq_nonneg _)
    have hW_le : (W : ℝ) ≤ 12 * l1 := by
      have h1 := hbit N (by omega); have h2 := hbit kC hChunk_le
      dsimp only [W]; push_cast; linarith only [h1, h2, hl1]
    have hl1_div : l1 ≤ (N : ℝ) / l1 ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
      have h3 : l1 ^ 3 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
      linarith only [h3, h100, hN14, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
    have hS1_S : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ Stgt := by
      have h1 : l2 ≤ l2 ^ 3 := by simpa [pow_one] using pow_le_pow_right₀ (by linarith only [hl2] : (1 : ℝ) ≤ l2) (by decide : 1 ≤ 3)
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
      dsimp only [Stgt]; linarith only [h2, hDiv_nn]
    have hS2_S : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) ≤ Stgt := by
      have h1 : l2 ^ 2 ≤ l2 ^ 3 := pow_le_pow_right₀ (by linarith only [hl2] : (1 : ℝ) ≤ l2) (by decide : 2 ≤ 3)
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
      dsimp only [Stgt]; linarith only [h2, hDiv_nn]
    have hN2_S : (N : ℝ) / l1 ^ 2 ≤ Stgt := by
      have h3 : 0 ≤ (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) :=
        div_nonneg (mul_nonneg hN_pos.le (pow_nonneg hl2_pos.le 3)) (mul_nonneg hK_pos.le hl1_pos.le)
      dsimp only [Stgt]; linarith only [h3]
    have hStgt_nn : 0 ≤ Stgt := le_trans hDiv_nn hN2_S
    have hSeg_len_le : ∀ s ∈ Finset.Ico 2 p.K, (segGs s).length ≤ (segGsRaw s).length := by
      intro s _
      have h1 : (segGs s).length = (gapDecode (segGs s)).length := by
        have haux : ∀ prev l, (gapDecodeAux prev l).length = l.length := by
          intro prev l; induction l generalizing prev with | nil => rfl | cons g r ih => simp [gapDecodeAux, ih]
        cases h : segGs s with | nil => rfl | cons g r => simp [gapDecode, haux]
      have h2 : (segGsRaw s).length = (gapDecode (segGsRaw s)).length := by
        have haux : ∀ prev l, (gapDecodeAux prev l).length = l.length := by
          intro prev l; induction l generalizing prev with | nil => rfl | cons g r ih => simp [gapDecodeAux, ih]
        cases h : segGsRaw s with | nil => rfl | cons g r => simp [gapDecode, haux]
      rw [h1, h2]; dsimp only [segGs]; rw [gapDecode_scanRangeGaps]; exact List.length_filter_le _ _
    have hScan_s : ∀ s ∈ Finset.Ico 2 p.K,
        (tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)) : ℝ) ≤ 10 ^ 4 * Cst * Stgt := by
      intro s hs
      have hsp := tmScanRangeGaps_spaceOf_le 0 (N + 1) (segGsRaw s)
      have h0 : (scNatEnc 0).length = 0 := rfl
      have hsc : (scNatEnc (N + 1)).length = (natEnc (N + 1)).length := rfl
      rw [h0, hsc, zero_add] at hsp
      have hcast : (tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)) : ℝ) ≤
          1400 * (((natEnc (N + 1)).length : ℝ) + (gapStreamBits (segGsRaw s) : ℝ) + 1) := by exact_mod_cast hsp
      have hNp1 := hbit (N + 1) (by omega)
      have hgs := (hSt.2.2.2.1 s hs).2.1
      have h1_S : (1 : ℝ) ≤ Stgt := le_trans (by linarith only [hl1]) (le_trans hl1_div hN2_S)
      nlinarith only [hcast, hNp1, hgs, hl1_div, hN2_S, hS1_S, h1_S, hCst1, hStgt_nn]
    have hSeg_bits : ∀ s ∈ Finset.Ico 2 p.K,
        ((natListEnc (segGsRaw s)).length : ℝ) + ((natListEnc (segGs s)).length : ℝ) ≤ 2 * 10 ^ 4 * Cst * Stgt := by
      intro s hs
      have h1 : ((natListEnc (segGsRaw s)).length : ℝ) ≤ 2 * Cst * Stgt := by
        rw [natListEnc_length_eq]; push_cast
        have := mul_le_mul_of_nonneg_left hS1_S (show 0 ≤ 2 * Cst from mul_nonneg (by norm_num) hCst_nn)
        linarith only [(hSt.2.2.2.1 s hs).2.1, this]
      have h2_nat : (natListEnc (segGs s)).length ≤ tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)) :=
        tm2Spec_output_length_le_spaceOf tmScanRangeGaps (0, (N + 1, segGsRaw s))
      have h2 : ((natListEnc (segGs s)).length : ℝ) ≤ 10 ^ 4 * Cst * Stgt :=
        le_trans (by exact_mod_cast h2_nat) (hScan_s s hs)
      nlinarith only [h1, h2, hCst1, hStgt_nn]
    have hMaxSegBits : (maxSegBits : ℝ) ≤ 2 * 10 ^ 4 * Cst * Stgt := by
      dsimp only [maxSegBits]; rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [natListEnc_length_eq]; push_cast
        have := mul_le_mul_of_nonneg_left hS1_S (show 0 ≤ 2 * Cst from mul_nonneg (by norm_num) hCst_nn)
        nlinarith only [hSt.2.1, this, hCst1, hStgt_nn]
      · have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
        obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne
          (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length)
        rw [hsup, Nat.cast_add]; exact hSeg_bits s0 hs0
    have hChunkCnt_seg : ∀ s ∈ Finset.Ico 2 p.K, ((chunkLinear kC (segGs s)).length : ℝ) ≤ 2 * Cst * (l1 / l2 ^ 2) := by
      intro s hs
      have h1 := chunkLinear_length_le_div_succ hCh.1 (segGs s)
      have h2 := Nat.div_le_div_right (c := kC) (hSeg_len_le s hs)
      have h3 : ((segGsRaw s).length / kC : ℕ) ≤ (chunkLinear kC (segGsRaw s)).length := by
        have hfl := congrArg List.length (chunkLinear_flatten hCh.1 (segGsRaw s))
        have hsum : (chunkLinear kC (segGsRaw s)).flatten.length ≤ (chunkLinear kC (segGsRaw s)).length * kC := by
          have : ∀ ls : List (List ℕ), (∀ c ∈ ls, c.length ≤ kC) → ls.flatten.length ≤ ls.length * kC := by
            intro ls hls; induction ls with
            | nil => simp
            | cons a as ih =>
              simp only [List.flatten_cons, List.length_append, List.length_cons]
              have h1' := hls a List.mem_cons_self
              have h2' := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
              nlinarith
          exact this _ (chunkLinear_mem_length_le hCh.1 (segGsRaw s))
        rw [hfl] at hsum; exact Nat.div_le_of_le_mul (by rwa [mul_comm])
      have hcast : ((chunkLinear kC (segGs s)).length : ℝ) ≤ ((chunkLinear kC (segGsRaw s)).length : ℝ) + 1 := by exact_mod_cast (by omega : (chunkLinear kC (segGs s)).length ≤ (chunkLinear kC (segGsRaw s)).length + 1)
      have h1_le : (1 : ℝ) ≤ l1 / l2 ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hl2_pos)]
        exact le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 10)) hl2_10
      nlinarith only [hcast, (hSt.2.2.2.1 s hs).2.2, h1_le, hCst1]
    have hMaxChunks : (maxChunks : ℝ) ≤ 2 * Cst * (l1 / l2 ^ 2) := by
      dsimp only [maxChunks]; rw [Nat.cast_max]
      refine max_le (by
        have hnn : 0 ≤ Cst * (l1 / l2 ^ 2) := mul_nonneg hCst_nn hL1L2_nn
        linarith only [hSt.2.2.1, hnn]) ?_
      have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne (fun s => (chunkLinear kC (segGs s)).length)
      rw [hsup]; exact hChunkCnt_seg s0 hs0
    have hl2_div_S : l1 ^ 2 / l2 ^ 2 ≤ Stgt := by
      have h1 : l1 ^ 2 / l2 ^ 2 ≤ l1 ^ 2 := div_le_self (sq_nonneg l1) (by nlinarith only [hl2])
      have h2 : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
        have h4 : l1 ^ 4 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        linarith only [h4, h100, hN14, show l1 ^ 2 * l1 ^ 2 = l1 ^ 4 by ring]
      exact le_trans (le_trans h1 h2) hN2_S
    have hStateLen : (stateLen : ℝ) ≤ 2 * 10 ^ 5 * (Cctx + Cst + 1) * Stgt := by
      have hinit_len : ((thm1StreamStEnc (thm1StreamInit N)).length : ℝ) ≤
          4 * ((natEnc N).length : ℝ) + 4 * ((natEnc kC).length : ℝ) + 2 * ((natEnc p.K).length : ℝ) +
          2 * ((recCtxEnc ctx).length : ℝ) + 20 := by
        have hnat : (thm1StreamStEnc (thm1StreamInit N)).length ≤
            4 * (natEnc N).length + 4 * (natEnc kC).length + 2 * (natEnc p.K).length +
            2 * (recCtxEnc ctx).length + 20 := by
          unfold thm1StreamInit; simp only [hN0, ↓reduceIte]
          dsimp only [thm1StreamStEnc, nat2Enc, p, ctx, kC]; simp only [pairBitEnc_length, listBitEnc, List.length_nil]; omega
        exact_mod_cast hnat
      have hn'_eq : thm1NPrime p = p.K * p.L0 := rfl
      have hK_le' : p.K ≤ 2 * N + 2 := le_trans (Nat.le_mul_of_pos_right p.K (by omega : 0 < p.L0)) (by omega)
      have hMW : 4 * (maxChunks : ℝ) * ((W : ℝ) + 4) ≤ 200 * Cst * Stgt := by
        have hm := mul_le_mul hMaxChunks (show (W : ℝ) + 4 ≤ 13 * l1 by linarith only [hW_le, hl1])
          (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (mul_nonneg (by norm_num) hCst_nn) hL1L2_nn)
        have hm2 := mul_le_mul_of_nonneg_left hl2_div_S (show 0 ≤ 104 * Cst from mul_nonneg (by norm_num) hCst_nn)
        nlinarith only [hm, hm2, hCst1, hStgt_nn,
          show 4 * (2 * Cst * (l1 / l2 ^ 2)) * (13 * l1) = 104 * Cst * (l1 ^ 2 / l2 ^ 2) by ring]
      have h1_S : (1 : ℝ) ≤ Stgt := le_trans (by linarith only [hl1]) (le_trans hl1_div hN2_S)
      have hB1 := hbit N (by omega); have hB2 := hbit kC hChunk_le; have hB3 := hbit p.K hK_le'
      dsimp only [stateLen]; push_cast
      nlinarith only [hinit_len, hCtx.1, hMaxSegBits, hMW, hB1, hB2, hB3, hl1_div, hN2_S, hS1_S, h1_S, hCctx_pos, hCst1, hStgt_nn]
    have hkCW_le : (((kC + 1) * W : ℕ) : ℝ) ≤ 1000 * Stgt := by
      push_cast
      have h2k : (kC : ℝ) + 1 ≤ 64 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) := by
        have h1' : (1 : ℝ) ≤ (kC : ℝ) := by exact_mod_cast hCh.1
        linarith only [h1', hCh.2.2, show 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = 32 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) by ring]
      have hm := mul_le_mul h2k hW_le (Nat.cast_nonneg W)
        (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hN_pos.le (sq_nonneg _)) (mul_nonneg hK_pos.le (sq_nonneg _))))
      have hrew : 64 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) * (12 * l1) = 768 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) := by
        field_simp [hK_pos.ne', hl1_pos.ne']; ring
      linarith only [hm, hrew, hS2_S, hStgt_nn]
    have hPrep_s : ∀ (gs : List ℕ), gs.foldl (· + ·) 0 ≤ N →
        ((chunkLinear kC gs).length : ℝ) ≤ 2 * Cst * (l1 / l2 ^ 2) →
        ((natListEnc gs).length : ℝ) ≤ 2 * 10 ^ 4 * Cst * Stgt →
        (tmPrepGapChunks.spaceOf (kC, gs) : ℝ) ≤ 10 ^ 5 * (Cp_gc : ℝ) * Cst * Stgt := by
      intro gs hfold hcm hgb
      have hpb := (hPrep kC gs hCh.1).2
      have hcast : (tmPrepGapChunks.spaceOf (kC, gs) : ℝ) ≤
          (Cp_gc : ℝ) * ((((chunkLinear kC gs).length : ℝ) + 1) *
            (((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1) + ((natListEnc gs).length : ℝ) + 1) := by
        exact_mod_cast hpb
      have hWgs : ((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1 ≤ 12 * l1 := by
        have ha := hbit (gs.foldl (· + ·) 0) (by omega); have hb := hbit kC hChunk_le; linarith only [ha, hb, hl1]
      have h1_le : (1 : ℝ) ≤ l1 / l2 ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hl2_pos)]
        exact le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 10)) hl2_10
      have hprod : (((chunkLinear kC gs).length : ℝ) + 1) *
          (((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1) ≤ 36 * Cst * Stgt := by
        have hsum1 : ((chunkLinear kC gs).length : ℝ) + 1 ≤ 3 * Cst * (l1 / l2 ^ 2) := by nlinarith only [hcm, h1_le, hCst1]
        have hm := mul_le_mul hsum1 hWgs
          (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
          (mul_nonneg (mul_nonneg (by norm_num) hCst_nn) hL1L2_nn)
        have hm2 := mul_le_mul_of_nonneg_left hl2_div_S (show 0 ≤ 36 * Cst from mul_nonneg (by norm_num) hCst_nn)
        linarith only [hm, hm2, show 3 * Cst * (l1 / l2 ^ 2) * (12 * l1) = 36 * Cst * (l1 ^ 2 / l2 ^ 2) by ring]
      have h1_S : (1 : ℝ) ≤ Stgt := le_trans (by linarith only [hl1]) (le_trans hl1_div hN2_S)
      have htot : (((chunkLinear kC gs).length : ℝ) + 1) *
          (((natEnc (gs.foldl (· + ·) 0)).length : ℝ) + ((natEnc kC).length : ℝ) + 1) +
          ((natListEnc gs).length : ℝ) + 1 ≤ 10 ^ 5 * Cst * Stgt := by
        have hnn : 0 ≤ Cst * Stgt := mul_nonneg hCst_nn hStgt_nn
        nlinarith only [hprod, hgb, h1_S, hCst1, hnn]
      have hm := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg (α := ℝ) Cp_gc)
      linarith only [hcast, hm, show (Cp_gc : ℝ) * (10 ^ 5 * Cst * Stgt) = 10 ^ 5 * (Cp_gc : ℝ) * Cst * Stgt by ring]
    have hBase_fold : baseGaps.foldl (· + ·) 0 ≤ N := by
      have haux : ∀ prev gs, prev ≤ N → (∀ q ∈ gapDecodeAux prev gs, q ≤ N) → gs.foldl (· + ·) prev ≤ N := by
        intro prev gs; induction gs generalizing prev with
        | nil => intro hp _; exact hp
        | cons g r ih =>
          intro _ hq; simp only [List.foldl_cons]
          exact ih (prev + g) (hq (prev + g) (by simp [gapDecodeAux])) (fun x hx => hq x (by simp [gapDecodeAux, hx]))
      refine haux 0 baseGaps (Nat.zero_le N) fun q hq => ?_
      have h0 : gapDecodeAux 0 baseGaps = gapDecode baseGaps := by cases baseGaps <;> simp [gapDecodeAux, gapDecode]
      rw [h0] at hq
      have hdec : gapDecode baseGaps = Model.primesUpTo (2 * p.L0 - 1) := Model.gapDecode_primeGapsUpTo (2 * p.L0 - 1)
      rw [hdec] at hq
      have := (Model.mem_primesUpTo.mp hq).1; have := hg.2.2.2.2.2.1; omega
    have hS_scan : (((Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) : ℕ) : ℝ) ≤ 10 ^ 4 * Cst * Stgt := by
      have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)))
      rw [hsup]; exact hScan_s s0 hs0
    have hS_prepBase : (tmPrepGapChunks.spaceOf (kC, baseGaps) : ℝ) ≤ 10 ^ 5 * (Cp_gc : ℝ) * Cst * Stgt :=
      hPrep_s baseGaps hBase_fold
        (by have hnn : 0 ≤ Cst * (l1 / l2 ^ 2) := mul_nonneg hCst_nn hL1L2_nn; linarith only [hSt.2.2.1, hnn])
        (by rw [natListEnc_length_eq]; push_cast; have := mul_le_mul_of_nonneg_left hS1_S (show 0 ≤ 2 * Cst from mul_nonneg (by norm_num) hCst_nn); nlinarith only [hSt.2.1, this, hCst1, hStgt_nn])
    have hS_prepSeg : (((Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) : ℕ) : ℝ) ≤ 10 ^ 5 * (Cp_gc : ℝ) * Cst * Stgt := by
      have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne (fun s => tmPrepGapChunks.spaceOf (kC, segGs s))
      rw [hsup]
      have hfold : (segGs s0).foldl (· + ·) 0 ≤ N := by
        have haux : ∀ prev gs, prev ≤ N → (∀ q ∈ gapDecodeAux prev gs, q ≤ N) → gs.foldl (· + ·) prev ≤ N := by
          intro prev gs; induction gs generalizing prev with
          | nil => intro hp _; exact hp
          | cons g r ih =>
            intro _ hq; simp only [List.foldl_cons]
            exact ih (prev + g) (hq (prev + g) (by simp [gapDecodeAux])) (fun x hx => hq x (by simp [gapDecodeAux, hx]))
        refine haux 0 (segGs s0) (Nat.zero_le N) fun q hq => ?_
        have h0 : gapDecodeAux 0 (segGs s0) = gapDecode (segGs s0) := by cases segGs s0 <;> simp [gapDecodeAux, gapDecode]
        rw [h0] at hq; dsimp only [segGs] at hq; rw [gapDecode_scanRangeGaps, List.mem_filter] at hq
        have := of_decide_eq_true hq.2; omega
      have hbits : ((natListEnc (segGs s0)).length : ℝ) ≤ 2 * 10 ^ 4 * Cst * Stgt :=
        le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) (natListEnc (segGsRaw s0)).length]) (hSeg_bits s0 hs0)
      exact hPrep_s (segGs s0) hfold (hChunkCnt_seg s0 hs0) hbits
    have hbd' : spFn N ≤ Ctr * (
        stateLen + (kC + 1) * W +
        (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
        (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
        tmPrepGapChunks.spaceOf (kC, baseGaps) +
        (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
        maxSegBits) := hbd
    have hcast : (spFn N : ℝ) ≤ (Ctr : ℝ) * (
        (stateLen : ℝ) + (((kC + 1) * W : ℕ) : ℝ) +
        (((Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) : ℕ) : ℝ) +
        (((Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) : ℕ) : ℝ) +
        (tmPrepGapChunks.spaceOf (kC, baseGaps) : ℝ) +
        (((Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) : ℕ) : ℝ) +
        (maxSegBits : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hbd'
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h
      exact h
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hStgt_nn]
    have hCp1 : (1 : ℝ) ≤ (Cp_gc : ℝ) := by exact_mod_cast hCp_gc1
    have hS1 : (1 : ℝ) ≤ Crec + Cctx + Cst + 1 := by linarith only [hCrec1, hCctx_pos, hCst1]
    have hB : 0 ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hS1])) hStgt_nn
    have hState' : (stateLen : ℝ) ≤ 2 * 10 ^ 5 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) := by
      have h1 : Cctx + Cst + 1 ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) :=
        le_trans (by linarith only [hCrec1]) (le_mul_of_one_le_left (by linarith only [hS1]) hCp1)
      have hm := mul_le_mul_of_nonneg_right h1 hStgt_nn
      linarith only [hStateLen, hm, show 2 * 10 ^ 5 * (Cctx + Cst + 1) * Stgt = 2 * 10 ^ 5 * ((Cctx + Cst + 1) * Stgt) by ring]
    have hkCW' : (((kC + 1) * W : ℕ) : ℝ) ≤ 1000 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) := by
      have h1 : (1 : ℝ) ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) := one_le_mul_of_one_le_of_one_le hCp1 hS1
      have hm := mul_le_mul_of_nonneg_right h1 hStgt_nn
      linarith only [hkCW_le, hm]
    have hRec' : (((Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) : ℕ) : ℝ) ≤
        (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt := by
      have h1 : Crec ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) :=
        le_trans (by linarith only [hCctx_pos, hCst1]) (le_mul_of_one_le_left (by linarith only [hS1]) hCp1)
      exact le_trans hRec.2 (mul_le_mul_of_nonneg_right h1 hStgt_nn)
    have hScan' : (((Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) : ℕ) : ℝ) ≤
        10 ^ 4 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) := by
      have h1 : Cst ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) :=
        le_trans (by linarith only [hCrec1, hCctx_pos]) (le_mul_of_one_le_left (by linarith only [hS1]) hCp1)
      have hm := mul_le_mul_of_nonneg_right h1 hStgt_nn
      linarith only [hS_scan, hm, show 10 ^ 4 * Cst * Stgt = 10 ^ 4 * (Cst * Stgt) by ring]
    have hPB' : (tmPrepGapChunks.spaceOf (kC, baseGaps) : ℝ) ≤ 10 ^ 5 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) := by
      have h1 : (Cp_gc : ℝ) * Cst ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hCrec1, hCctx_pos]) (Nat.cast_nonneg _)
      have hm := mul_le_mul_of_nonneg_right h1 hStgt_nn
      linarith only [hS_prepBase, hm, show 10 ^ 5 * (Cp_gc : ℝ) * Cst * Stgt = 10 ^ 5 * ((Cp_gc : ℝ) * Cst * Stgt) by ring]
    have hPS' : (((Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) : ℕ) : ℝ) ≤
        10 ^ 5 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) := by
      have h1 : (Cp_gc : ℝ) * Cst ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hCrec1, hCctx_pos]) (Nat.cast_nonneg _)
      have hm := mul_le_mul_of_nonneg_right h1 hStgt_nn
      linarith only [hS_prepSeg, hm, show 10 ^ 5 * (Cp_gc : ℝ) * Cst * Stgt = 10 ^ 5 * ((Cp_gc : ℝ) * Cst * Stgt) by ring]
    have hMSB' : (maxSegBits : ℝ) ≤ 2 * 10 ^ 4 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) := by
      have h1 : Cst ≤ (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) :=
        le_trans (by linarith only [hCrec1, hCctx_pos]) (le_mul_of_one_le_left (by linarith only [hS1]) hCp1)
      have hm := mul_le_mul_of_nonneg_right h1 hStgt_nn
      linarith only [hMaxSegBits, hm, show 2 * 10 ^ 4 * Cst * Stgt = 2 * 10 ^ 4 * (Cst * Stgt) by ring]
    have hsum : (stateLen : ℝ) + (((kC + 1) * W : ℕ) : ℝ) +
        (((Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) : ℕ) : ℝ) +
        (((Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) : ℕ) : ℝ) +
        (tmPrepGapChunks.spaceOf (kC, baseGaps) : ℝ) +
        (((Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) : ℕ) : ℝ) +
        (maxSegBits : ℝ) ≤
        10 ^ 12 * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt := by
      linarith only [hState', hkCW', hRec', hScan', hPB', hPS', hMSB', hB,
        show 10 ^ 12 * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt = 10 ^ 12 * ((Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) by ring]
    have hm := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) Ctr)
    linarith only [hcast, hm,
      show (Ctr : ℝ) * (10 ^ 12 * (Cp_gc : ℝ) * (Crec + Cctx + Cst + 1) * Stgt) = Csp * Stgt by dsimp only [Csp]; ring]

/-- Streaming phase total time & peak working space from `thm1_streamTrace_exists M`. -/
theorem thm1_streamPhase_asymptotics (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ stepTotalT stepPeakS : Thm1StreamState → ℕ,
      (∀ N, StreamTrace thm1StreamStepFn
        (fun st => 2 * (tmThm1StreamStep M).timeOf st +
          2 * (match thm1StreamStepFn st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
          4 * (match thm1StreamStepFn st with | .inl (st', _) => (thm1StreamStEnc st').length | .inr _ => 0) + 16)
        (fun st => max ((tmThm1StreamStep M).spaceOf st)
          (match thm1StreamStepFn st with | .inl (st', _) => (thm1StreamStEnc st').length | .inr _ => 0))
        (thm1StreamInit N) (encodeNatList (Model.primesUpTo N))
        (stepTotalT (thm1StreamInit N)) (stepPeakS (thm1StreamInit N))) ∧
      (fun N : ℕ => (stepTotalT (thm1StreamInit N) : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => (stepPeakS (thm1StreamInit N) : ℝ)) =O[atTop] thm1SpaceTarget ε) := by
  obtain ⟨Ctr, _, hTr⟩ := thm1_streamTrace_exists M
  choose tFn spFn hTrace hBound using hTr
  let stepTotalT : Thm1StreamState → ℕ := fun st => tFn st.1.1
  let stepPeakS : Thm1StreamState → ℕ := fun st => spFn st.1.1
  have hInitN : ∀ N, (thm1StreamInit N).1.1 = N := fun N => by
    unfold thm1StreamInit; split_ifs <;> rfl
  refine ⟨stepTotalT, stepPeakS, fun N => by
    dsimp only [stepTotalT, stepPeakS]; rw [hInitN N]
    exact hTrace N, ?_, ?_⟩
  · have hT := thm1_streamPhase_time_isBigO M hκ hM Ctr tFn (fun N hN0 => (hBound N hN0).1)
    exact hT.congr' (Eventually.of_forall fun N => by dsimp only [stepTotalT]; rw [hInitN N]) EventuallyEq.rfl
  · intro ε hε
    have hS := thm1_streamPhase_space_isBigO M hκ hM Ctr spFn (fun N hN0 => (hBound N hN0).2) hε
    exact hS.congr' (Eventually.of_forall fun N => by dsimp only [stepPeakS]; rw [hInitN N]) EventuallyEq.rfl

/-! ## Section 3: Top-Level Streaming `FinTM2` Assembly & `linearTimePrimeEnumeration_of_multiplier` -/

/-- **Theorem 1 on `Turing.FinTM2` (parametric in `SubNLogNMul`):**
if there exist `κ > 0` and a `FinTM2` integer multiplier running in time `O(n (log n)^{1 - κ})`,
then there exists a `FinTM2` with the strict input and output discipline (`TM2IODiscipline`) that,
given `N` in binary, enumerates all primes `p ≤ N` in ascending binary order
(`encodeNatList (Model.primesUpTo N)`) with worst-case cost, for every `ε > 0`: time `Θ(N)` bit
operations and space `O((N / log N) · exp(-(log 2 - ε) · log log N / log log log N))` bits. -/
theorem linearTimePrimeEnumeration_of_multiplier : PrimeFinTM2.Model.LinearTimePrimeEnumerationOfMultiplier := by
  rintro ⟨κ, hκ, hMul⟩
  obtain ⟨M, hM⟩ := mulInTime_gives_mulTimeBound hκ hMul
  obtain ⟨stepTotalT, stepPeakS, hTrace, hStepT_O, hStepS_O⟩ := thm1_streamPhase_asymptotics M hκ hM
  let totalT : ℕ → ℕ := fun N =>
    2 * (tmThm1Init M).timeOf N + 4 * (encodingNatBool.encode N).length +
    4 * (thm1StreamStEnc (thm1StreamInit N)).length + stepTotalT (thm1StreamInit N) + 16
  let peakS : ℕ → ℕ := fun N =>
    max ((tmThm1Init M).spaceOf N) (max (stepPeakS (thm1StreamInit N))
      (max (encodingNatBool.encode N).length (thm1StreamStEnc (thm1StreamInit N)).length)) + 1
  let time : ℕ → ℕ := fun k => (Finset.range (2 ^ k)).sup totalT
  let space : ℕ → ℕ := fun k => (Finset.range (2 ^ k)).sup peakS
  have hMem : ∀ N : ℕ, N ∈ Finset.range (2 ^ (encodingNatBool.encode N).length) := fun N =>
    Finset.mem_range.mpr (TapeSubroutines.lt_two_pow_natEnc_length N)
  let res := streamOutStrictIO_to_natList Model.primesUpTo (tmThm1Init M) (tmThm1StreamStep M)
    stepTotalT stepPeakS
    (fun N => by convert hTrace N using 1 <;> (funext st; cases thm1StreamStepFn st <;> rfl))
    time space
    (fun N => Finset.le_sup (f := totalT) (hMem N))
    (fun N => Finset.le_sup (f := peakS) (hMem N))
  refine ⟨res.1, res.2.down, ⟨?_, primesUpTo_finTM2_time_lower_bound res.1.toTM2ComputableInTime⟩, ?_⟩
  · -- Time `O(N)` (paired with `primesUpTo_finTM2_time_lower_bound` for `Θ(N)`):
    refine isBigO_sup_range_two_pow_linear ?_
    have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hInitT := tmThm1Init_time_isBigO M hκ hM
    have hStEnc := (thm1StreamInit_enc_length_isBigO hε0).trans (isBigO_thm1Space_linear hε0)
    have hNat : (fun N : ℕ => ((encodingNatBool.encode N).length : ℝ) + 16) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
      refine IsBigO.of_bound 20 ?_
      filter_upwards [eventually_thm1Params_basic, eventually_natEnc_le_four_log1] with N hbas hbit
      have hN : 1000 ≤ N := hbas.1
      have hl1 : 20000 ≤ log1 (N : ℝ) := hbas.2.1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have h1 : log1 (N : ℝ) ≤ (N : ℝ) := by
        change Real.log (N : ℝ) ≤ (N : ℝ); linarith only [Real.log_le_sub_one_of_pos hN_pos]
      have h2 := hbit N (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hN_pos.le]
      change ((natEnc N).length : ℝ) + 16 ≤ 20 * (N : ℝ)
      linarith only [h1, h2, hl1]
    have hSum := ((hInitT.add hStEnc).add hStepT_O).add hNat
    refine IsBigO.trans (IsBigO.of_bound 8 ?_) hSum
    filter_upwards with N
    dsimp only [totalT]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg])]
    push_cast; linarith
  · -- Working space `O(thm1SpaceTarget ε)` for every `ε > 0`:
    intro ε hε
    refine isBigO_sup_range_two_pow_thm1Space (fun δ hδ => ?_) hε
    have hInitS := tmThm1Init_space_isBigO M hκ hM hδ
    have hStEnc := thm1StreamInit_enc_length_isBigO hδ
    have hStepS := hStepS_O δ hδ
    have hNat : (fun N : ℕ => ((encodingNatBool.encode N).length : ℝ) + 1) =O[atTop] thm1SpaceTarget δ := by
      refine IsBigO.trans (IsBigO.of_bound 10 ?_) (isBigO_N_div_logSq_thm1Space hδ)
      filter_upwards [eventually_thm1Params_basic, eventually_natEnc_le_four_log1,
        eventually_log1_pow_le_rpow14 100 (by decide)] with N hbas hbit h100
      have hN : 1000 ≤ N := hbas.1
      have hl1 : 20000 ≤ log1 (N : ℝ) := hbas.2.1
      have hl1_pos : 0 < log1 (N : ℝ) := by linarith only [hl1]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hl1_div : log1 (N : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
        have h3 : (log1 (N : ℝ)) ^ 3 ≤ (log1 (N : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        have hN14 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
        linarith only [h3, h100, hN14, show log1 (N : ℝ) * (log1 (N : ℝ)) ^ 2 = (log1 (N : ℝ)) ^ 3 by ring]
      have h2 := hbit N (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (div_nonneg hN_pos.le (sq_nonneg _))]
      change ((natEnc N).length : ℝ) + 1 ≤ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 2)
      linarith only [h2, hl1_div, hl1]
    have hSum := ((hInitS.add hStepS).add hStEnc).add hNat
    refine IsBigO.trans (IsBigO.of_bound 2 ?_) hSum
    filter_upwards with N
    dsimp only [peakS]
    have hle : (max ((tmThm1Init M).spaceOf N) (max (stepPeakS (thm1StreamInit N))
        (max (encodingNatBool.encode N).length (thm1StreamStEnc (thm1StreamInit N)).length)) + 1 : ℕ) ≤
        (tmThm1Init M).spaceOf N + stepPeakS (thm1StreamInit N) +
        (thm1StreamStEnc (thm1StreamInit N)).length + ((encodingNatBool.encode N).length + 1) := by omega
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by apply_rules [add_nonneg, Nat.cast_nonneg, zero_le_one])]
    have hcast := Nat.cast_le (α := ℝ).mpr hle
    push_cast at hcast ⊢
    linarith only [hcast]

end PrimeFinTM2.TM2.Main
