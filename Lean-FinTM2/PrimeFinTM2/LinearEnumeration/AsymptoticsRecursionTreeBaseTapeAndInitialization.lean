import PrimeFinTM2.LinearEnumeration.AsymptoticsFrameEntryPerRecursionNode
import PrimeFinTM2.GapEnumeration.SublinearTimeGapEnumeration

/-!
# Theorem 1: Totals for the Recursion Tree, the Base Prime Tape, Initialization and Chunking

Aggregates the Theorem 1 phase bounds used in `LinearTimePrimeEnumeration.lean` (`Paper/main.tex`, Section 6.3):

1. **Section 1 — Recursion-Tree Aggregation (`tmRecElim M`)**:
   - `recTuples_children_card_sum_lt`: `∑ t ∈ recTuples K₀, (oddStepsRange (thm1AM K₀ t.prod)).card < 2 * K₀`.
   - `eventually_thm1_recElim_bounds`, `thm1_recElim_time_sum_isBigO`, `thm1_recElim_space_sup_isBigO`.
2. **Section 2 — Base Prime Tape (`tmTheorem2Gaps M (2 * p.L0 - 1)`)**:
   - `tendsto_two_mul_L0_sub_one_atTop`
   - `thm1_baseTape_time_isBigO`, `thm1_baseTape_space_isBigO`.
3. **Section 3 — Initialization Machines (`tmComputeSieveParams`, `tmBatchPrimeCount`, `tmGenHigherPowerTriples`)**:
   - `thm1_computeParams_isBigO`
   - `thm1_batchPrimeCount_isBigO`
   - `thm1_higherPower_isBigO`
4. **Section 4 — Streaming Chunk Size (`thm1ChunkSize`) & Segment-Chunking Asymptotics**:
   - `eventually_thm1ChunkSize_bounds`
   - `chunkLinear_length_le_div_succ`, `chunkLinear_mem_length_le`
   - `eventually_thm1_streaming_chunk_bounds`
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section Thm1AsympIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-! ## Section 1: Recursion-Tree Aggregation for `tmRecElim M` -/

/-- The total number of `(t, a)` odd-multiplier child edges across ALL `t ∈ recTuples K₀`
is strictly less than `2 * K₀`, via the injective map `(t, a) ↦ a :: t` into `recTuples K₀`. -/
lemma recTuples_children_card_sum_lt {K0 : ℕ} (hK : 1 ≤ K0) :
    ∑ t ∈ recTuples K0, (oddStepsRange (thm1AM K0 t.prod)).card < 2 * K0 := by
  have hsig : ∑ t ∈ recTuples K0, (oddStepsRange (thm1AM K0 t.prod)).card =
      ((recTuples K0).sigma (fun t => oddStepsRange (thm1AM K0 t.prod))).card :=
    (Finset.card_sigma _ _).symm
  rw [hsig]
  have hinj : ((recTuples K0).sigma (fun t => oddStepsRange (thm1AM K0 t.prod))).card ≤
      (recTuples K0).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2 :: x.1) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_sigma] at hx
      have ha := mem_oddStepsRange.mp hx.2
      exact Finset.mem_coe.mpr (child_mem_recTuples hx.1 hK ha.1 ha.2.1 ha.2.2)
    · intro x _ y _ hxy
      have hcons := List.cons.inj hxy
      exact Sigma.ext hcons.2 (heq_of_eq hcons.1)
  exact lt_of_le_of_lt hinj (recTuples_sum_and_card hK).2

/-- Eventually `(log₂ N)^k ≤ log₁ N` for any fixed `k : ℕ`. -/
lemma eventually_log2_pow_le_log1 (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (log2 (N : ℝ)) ^ k ≤ log1 (N : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)).bound zero_lt_one
  filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log1.eventually hlo] with N hl1 h1
  simp only [one_mul] at h1
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith only [hl1]
  have hl2_nn : 0 ≤ log2 (N : ℝ) := Real.log_nonneg (by change (1 : ℝ) ≤ log1 (N : ℝ); linarith only [hl1])
  change ‖log2 (N : ℝ)‖ ≤ ‖(log1 (N : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))‖ at h1
  rw [Real.norm_of_nonneg hl2_nn, Real.norm_of_nonneg (Real.rpow_nonneg hl1_pos.le _)] at h1
  have hpow : (log2 (N : ℝ)) ^ k ≤ ((log1 (N : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ k :=
    pow_le_pow_left₀ hl2_nn h1 k
  rw [← Real.rpow_natCast ((log1 (N : ℝ)) ^ _), ← Real.rpow_mul hl1_pos.le] at hpow
  have hexp : (1 : ℝ) / ((k : ℝ) + 1) * (k : ℝ) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hk_pos]; linarith
  have h2 : (log1 (N : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1) * (k : ℝ)) ≤ (log1 (N : ℝ)) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  rw [Real.rpow_one] at h2
  exact le_trans hpow h2

/-- Helper: `tmNatMul M` cost on inputs whose bit-lengths sum to `≤ 10 * l1`. -/
private lemma thm1_natMul_small_bounds (M : MulSpec) (Cm Mp l1 : ℝ) (hCm1 : 1 ≤ Cm) (hMp1 : 1 ≤ Mp)
    (hMp_ge : (maxPushCount M.tm : ℝ) ≤ Mp) (hl1 : 20000 ≤ l1)
    (hM_all : ∀ k : ℕ, (mulTimeBound M k : ℝ) ≤ Cm * ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + 1))
    {a b : ℕ} (hab : ((natEnc a).length : ℝ) + ((natEnc b).length : ℝ) ≤ 10 * l1) :
    ((tmNatMul M).timeOf (a, b) : ℝ) ≤ 1000 * Cm * l1 ^ 2 ∧
    ((tmNatMul M).spaceOf (a, b) : ℝ) ≤ 1000 * Cm * Mp * l1 ^ 2 := by
  set k := (natEnc a).length + (natEnc b).length
  have hk_le : (k : ℝ) ≤ 10 * l1 := by dsimp only [k]; push_cast; exact hab
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hlog : Real.log ((k : ℝ) + 2) + 1 ≤ l1 := by
    have h1 : (k : ℝ) + 2 ≤ 12 * l1 := by linarith only [hk_le, hl1]
    have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num)) h1
    rw [Real.log_mul (by norm_num) hl1_pos.ne'] at h2
    have h12 : Real.log 12 ≤ 4 := by
      have : (12 : ℝ) ≤ Real.exp 4 := by
        have h4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
      calc Real.log 12 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
        _ = 4 := Real.log_exp 4
    have hll : Real.log l1 ≤ l1 / 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < l1 / 10 by positivity)
      have h10 : Real.log 10 ≤ 4 := by
        have : (10 : ℝ) ≤ Real.exp 4 := by
          have h4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 4
          rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
        calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
          _ = 4 := Real.log_exp 4
      have hmul : Real.log l1 = Real.log 10 + Real.log (l1 / 10) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      linarith only [this, h10, hmul, hl1]
    linarith only [h2, h12, hll, hl1]
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) + 1 :=
    add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])) zero_le_one
  have hM_k : (M.time k : ℝ) ≤ 20 * Cm * l1 ^ 2 := by
    have h0 : (M.time k : ℝ) ≤ (mulTimeBound M k : ℝ) := Nat.cast_le.mpr (le_mulTimeBound M le_rfl)
    have h1 := hM_all k
    have h2 : (k : ℝ) + 1 ≤ 11 * l1 := by linarith only [hk_le, hl1]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith only [hCm1] : 0 ≤ Cm)) hlog hlog_nn (by nlinarith only [hCm1, hl1])
    have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
    linarith only [h0, h1, hm, hnn, show Cm * (11 * l1) * l1 = 11 * (Cm * l1 ^ 2) by ring,
      show 20 * Cm * l1 ^ 2 = 20 * (Cm * l1 ^ 2) by ring]
  have ht := tmNatMul_timeOf_le M (a, b)
  have hs := tmNatMul_spaceOf_le M (a, b)
  have htR : ((tmNatMul M).timeOf (a, b) : ℝ) ≤ 2 * (M.time k : ℝ) + 32 * ((k : ℝ) + 1) + 50 := by
    have h := (Nat.cast_le (α := ℝ)).mpr ht; dsimp only [k]; push_cast at h ⊢; exact h
  have hsR : ((tmNatMul M).spaceOf (a, b) : ℝ) ≤ (M.time k : ℝ) * (maxPushCount M.tm : ℝ) + 14 * ((k : ℝ) + 1) + 12 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hs; dsimp only [k]; push_cast at h ⊢; exact h
  have hl1_sq : l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
  have h1_sq : (1 : ℝ) ≤ l1 ^ 2 := by nlinarith only [hl1]
  have hCm_sq : l1 ^ 2 ≤ Cm * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) hCm1
  have hCM_sq : l1 ^ 2 ≤ Cm * Mp * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) (one_le_mul_of_one_le_of_one_le hCm1 hMp1)
  have hnn1 : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
  have hnn2 : 0 ≤ Cm * Mp * l1 ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hCm1]) (by linarith only [hMp1])) (sq_nonneg l1)
  refine ⟨?_, ?_⟩
  · linarith only [htR, hM_k, hk_le, hl1_sq, h1_sq, hCm_sq, hnn1]
  · have hm := mul_le_mul hM_k hMp_ge (Nat.cast_nonneg _) (by linarith only [hnn1])
    linarith only [hsR, hm, hk_le, hl1_sq, h1_sq, hCM_sq, hnn2,
      show 20 * Cm * l1 ^ 2 * Mp = 20 * (Cm * Mp * l1 ^ 2) by ring,
      show 1000 * Cm * Mp * l1 ^ 2 = 1000 * (Cm * Mp * l1 ^ 2) by ring]

set_option maxHeartbeats 1600000 in
/-- **Master Theorem 1 Recursion-Tree Aggregated Time & Space Bounds:**
Summing `(tmRecElim M).timeOf (thm1CtxFor N, s)` over all segments `s ∈ [2, K₀)` gives `O(N)`,
and the peak `(tmRecElim M).spaceOf (thm1CtxFor N, s)` over all `s ∈ [2, K₀)` is
`O(N * (log₂ N)^3 / (K₀ * log₁ N) + N / (log₁ N)^2)`. -/
theorem eventually_thm1_recElim_bounds (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ((∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (thm1CtxFor N, s) : ℕ) : ℝ) ≤ C * (N : ℝ) ∧
      (((Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (thm1CtxFor N, s)) : ℕ) : ℝ) ≤
        C * ((N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  obtain ⟨Cre, hCre1, hCre⟩ := tmRecElim_cost_bounds M
  obtain ⟨Cch, hCch⟩ := tmThm1ChildInterval_bounds M
  obtain ⟨Cm, hCm1, _, hM_all, _⟩ := mulTimeBound_global_bounds M hκ hM
  obtain ⟨Cel, hCel_pos, hEl_ev⟩ := eventually_thm1_recEvalLarge_le (M := M) hκ hM
  obtain ⟨Cdec, hCdec1, hDec_ev⟩ := eventually_thm1_recDecUpper_le M hκ hM
  obtain ⟨Cex, hCex1, hEx_ev⟩ := eventually_thm1_recExXorUpper_le M hκ hM
  obtain ⟨Cst, hCst1, hSt_ev⟩ := eventually_thm1_ctx_and_stateLen_le
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
  have hMp_ge : (maxPushCount M.tm : ℝ) ≤ Mp := le_max_right _ _
  set Cbase : ℝ := (Cre : ℝ) * (Cel + Cdec + Cex + Cst + ((Cch : ℝ) + 1) * Cm * Mp + 1)
  set C : ℝ := 10 ^ 10 * Cbase
  have hCbase1 : (1 : ℝ) ≤ Cbase := by
    have hCreR : (1 : ℝ) ≤ (Cre : ℝ) := by exact_mod_cast hCre1
    have hsum1 : (1 : ℝ) ≤ Cel + Cdec + Cex + Cst + ((Cch : ℝ) + 1) * Cm * Mp + 1 := by
      have h1 : (0 : ℝ) ≤ ((Cch : ℝ) + 1) * Cm * Mp :=
        mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) (by linarith only [hMp1])
      linarith only [hCel_pos, hCdec1, hCex1, hCst1, h1]
    exact one_le_mul_of_one_le_of_one_le hCreR hsum1
  refine ⟨C, by dsimp only [C]; linarith only [hCbase1], ?_⟩
  filter_upwards [eventually_thm1Params_basic, eventually_ge_atTop thm1ThresholdN0,
    hEl_ev, hDec_ev, hEx_ev, hSt_ev, eventually_log1_pow_le_rpow14 100 (by decide),
    eventually_log2_pow_le_log1 8] with N hbas hN0 hEl hDec hEx hSt h100 hl2_8
  dsimp only at hEl hDec hEx hSt ⊢
  set p := computeSieveParams N
  set ctx := thm1CtxFor N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hctxV : RecCtxValid N ctx := thm1CtxFor_valid hN0
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hK_hi : (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) := hbas.2.2.2.2.2.2.1
  have hn'_hi : (thm1NPrime p : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hbitN_hi : (thm1ConvBitN p : ℝ) ≤ 4 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have := one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith only [hl2]) (n := 6); linarith only [this]
    exact le_trans hK_hi (div_le_self hl1_pos.le h7)
  have hl2_7_le_l1 : l2 ^ 7 ≤ l1 :=
    le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 7 ≤ 8)) hl2_8
  have hK_l2_5 : (p.K : ℝ) * l2 ^ 5 ≤ l1 := by
    have h1 := mul_le_mul_of_nonneg_right hK_hi (pow_nonneg hl2_pos.le 5)
    have h2 : l1 / (7 * l2 ^ 6) * l2 ^ 5 = l1 / (7 * l2) := by field_simp [hl2_pos.ne']
    rw [h2] at h1
    exact le_trans h1 (div_le_self hl1_pos.le (by linarith only [hl2]))
  have hl1_2_N2 : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
    have h4 : l1 ^ 4 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
    have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith only [h4, h100, hN4, show l1 ^ 2 * l1 ^ 2 = l1 ^ 4 by ring]
  have hbit_le : ∀ x : ℕ, x ≤ thm1NPrime p → ((natEnc x).length : ℝ) ≤ 4 * l1 := fun x hx =>
    le_trans ((Nat.cast_le (α := ℝ)).mpr (le_trans (natEnc_length_mono hx) (Nat.le_succ _))) hbitN_hi
  have hB2_le_n' : p.B2 ≤ thm1NPrime p := by
    have h1 : p.B2 ≤ thm1AlignUnit p := by
      unfold thm1AlignUnit; have hW3 : 1 ≤ p.W3 := hctxV.guard_facts.2.2.2.2.1; nlinarith
    have h2 : thm1AlignUnit p ≤ p.L0 := Nat.le_of_dvd hctxV.guard_facts.2.1 hctxV.guard_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_left p.L0 (by omega : 0 < p.K))
  have hW3_le_n' : p.W3 ≤ thm1NPrime p := by
    have h1 : p.W3 ≤ thm1AlignUnit p := by
      unfold thm1AlignUnit; have hB2 : 1 ≤ p.B2 := hctxV.guard_facts.2.2.2.2.2.2.2.2.1; nlinarith
    have h2 : thm1AlignUnit p ≤ p.L0 := Nat.le_of_dvd hctxV.guard_facts.2.1 hctxV.guard_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_left p.L0 (by omega : 0 < p.K))
  have hU_le_n' : thm1AlignUnit p ≤ thm1NPrime p := by
    have h2 : thm1AlignUnit p ≤ p.L0 := Nat.le_of_dvd hctxV.guard_facts.2.1 hctxV.guard_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact le_trans h2 (Nat.le_mul_of_pos_left p.L0 (by omega : 0 < p.K))
  -- Uniform bound on `tmThm1ChildInterval` on any arguments `≤ thm1NPrime p`:
  have hCh_bd : ∀ U a X L_iv : ℕ, U ≤ thm1NPrime p → a ≤ thm1NPrime p → X ≤ thm1NPrime p → L_iv ≤ thm1NPrime p →
      ((tmThm1ChildInterval M).timeOf ((U, a), (X, L_iv)) : ℝ) ≤ 10 ^ 6 * ((Cch : ℝ) + 1) * Cm * l1 ^ 2 ∧
      ((tmThm1ChildInterval M).spaceOf ((U, a), (X, L_iv)) : ℝ) ≤ 10 ^ 6 * ((Cch : ℝ) + 1) * Cm * Mp * l1 ^ 2 := by
    intro U a X L_iv hU ha hX hL
    have hb := hCch U a X L_iv; dsimp only at hb
    set Llen := (pairBitEnc nat2Enc nat2Enc ((U, a), (X, L_iv))).length + 1
    have hLlen : (Llen : ℝ) ≤ 100 * l1 := by
      dsimp only [Llen, nat2Enc]; simp only [pairBitEnc_length]; push_cast
      linarith only [hbit_le U hU, hbit_le a ha, hbit_le X hX, hbit_le L_iv hL, hl1]
    have hLsq : (Llen : ℝ) ^ 2 ≤ 10 ^ 4 * l1 ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg Llen) hLlen 2
      linarith only [this, show (100 * l1) ^ 2 = 10 ^ 4 * l1 ^ 2 by ring]
    have hM200 : (mulTimeBound M (200 * Llen) : ℝ) ≤ 10 ^ 5 * Cm * l1 ^ 2 := by
      have h1 := hM_all (200 * Llen)
      have h200 : ((200 * Llen : ℕ) : ℝ) + 1 ≤ 30000 * l1 := by push_cast; linarith only [hLlen, hl1]
      have hlog : Real.log (((200 * Llen : ℕ) : ℝ) + 2) + 1 ≤ l1 := by
        have ha' : ((200 * Llen : ℕ) : ℝ) + 2 ≤ 40000 * l1 := by push_cast; linarith only [hLlen, hl1]
        have hlg := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) ha'
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hlg
        have h40k : Real.log 40000 ≤ 12 := by
          have : (40000 : ℝ) ≤ Real.exp 12 := by
            have h12 := pow_le_pow_left₀ (by norm_num) (show (2.5 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 12
            rw [← Real.exp_nat_mul] at h12; norm_num at h12; linarith only [h12]
          calc Real.log 40000 ≤ Real.log (Real.exp 12) := Real.log_le_log (by norm_num) this
            _ = 12 := Real.log_exp 12
        have hll : Real.log l1 ≤ l1 / 2 := by
          have := Real.log_le_sub_one_of_pos (show 0 < l1 / 10 by positivity)
          have h10 : Real.log 10 ≤ 4 := by
            have : (10 : ℝ) ≤ Real.exp 4 := by
              have h4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 4
              rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
            calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
              _ = 4 := Real.log_exp 4
          have hmul : Real.log l1 = Real.log 10 + Real.log (l1 / 10) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [this, h10, hmul, hl1]
        linarith only [hlg, h40k, hll, hl1]
      have hlog_nn : 0 ≤ Real.log (((200 * Llen : ℕ) : ℝ) + 2) + 1 :=
        add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (200 * Llen)])) zero_le_one
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h200 (by linarith only [hCm1] : 0 ≤ Cm)) hlog hlog_nn (by nlinarith only [hCm1, hl1])
      have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
      linarith only [h1, hm, hnn, show Cm * (30000 * l1) * l1 = 30000 * (Cm * l1 ^ 2) by ring,
        show 10 ^ 5 * Cm * l1 ^ 2 = 10 ^ 5 * (Cm * l1 ^ 2) by ring]
    have hCch_le : (Cch : ℝ) ≤ (Cch : ℝ) + 1 := by linarith only
    have hCch_nn : 0 ≤ (Cch : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    refine ⟨?_, ?_⟩
    · have hcast : ((tmThm1ChildInterval M).timeOf ((U, a), (X, L_iv)) : ℝ) ≤
          (Cch : ℝ) * ((Llen : ℝ) ^ 2 + (mulTimeBound M (200 * Llen) : ℝ)) := by exact_mod_cast hb.1
      have h1 : (Llen : ℝ) ^ 2 + (mulTimeBound M (200 * Llen) : ℝ) ≤ 2 * 10 ^ 5 * Cm * l1 ^ 2 := by
        have hCm_sq : l1 ^ 2 ≤ Cm * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) hCm1
        have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
        linarith only [hLsq, hM200, hCm_sq, hnn]
      have hm := mul_le_mul hCch_le h1 (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hCch_nn
      have hnn : 0 ≤ ((Cch : ℝ) + 1) * Cm * l1 ^ 2 := mul_nonneg (mul_nonneg hCch_nn (by linarith only [hCm1])) (sq_nonneg l1)
      linarith only [hcast, hm, hnn,
        show ((Cch : ℝ) + 1) * (2 * 10 ^ 5 * Cm * l1 ^ 2) = 2 * 10 ^ 5 * (((Cch : ℝ) + 1) * Cm * l1 ^ 2) by ring,
        show 10 ^ 6 * ((Cch : ℝ) + 1) * Cm * l1 ^ 2 = 10 ^ 6 * (((Cch : ℝ) + 1) * Cm * l1 ^ 2) by ring]
    · have hcast : ((tmThm1ChildInterval M).spaceOf ((U, a), (X, L_iv)) : ℝ) ≤
          (Cch : ℝ) * ((Llen : ℝ) + (mulTimeBound M (200 * Llen) : ℝ) * (maxPushCount M.tm : ℝ)) := by exact_mod_cast hb.2.1
      have h1 : (Llen : ℝ) + (mulTimeBound M (200 * Llen) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 2 * 10 ^ 5 * Cm * Mp * l1 ^ 2 := by
        have hMmp := mul_le_mul hM200 hMp_ge (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hCm1])) (sq_nonneg l1))
        have hL_sq : l1 ≤ Cm * Mp * l1 ^ 2 := le_trans (by nlinarith only [hl1]) (le_mul_of_one_le_left (sq_nonneg l1) (one_le_mul_of_one_le_of_one_le hCm1 hMp1))
        have hnn : 0 ≤ Cm * Mp * l1 ^ 2 := mul_nonneg (mul_nonneg (by linarith only [hCm1]) (by linarith only [hMp1])) (sq_nonneg l1)
        linarith only [hLlen, hMmp, hL_sq, hnn,
          show 10 ^ 5 * Cm * l1 ^ 2 * Mp = 10 ^ 5 * (Cm * Mp * l1 ^ 2) by ring,
          show 2 * 10 ^ 5 * Cm * Mp * l1 ^ 2 = 2 * 10 ^ 5 * (Cm * Mp * l1 ^ 2) by ring]
      have hm := mul_le_mul hCch_le h1 (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hCch_nn
      have hnn : 0 ≤ ((Cch : ℝ) + 1) * Cm * Mp * l1 ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hCch_nn (by linarith only [hCm1])) (by linarith only [hMp1])) (sq_nonneg l1)
      linarith only [hcast, hm, hnn,
        show ((Cch : ℝ) + 1) * (2 * 10 ^ 5 * Cm * Mp * l1 ^ 2) = 2 * 10 ^ 5 * (((Cch : ℝ) + 1) * Cm * Mp * l1 ^ 2) by ring,
        show 10 ^ 6 * ((Cch : ℝ) + 1) * Cm * Mp * l1 ^ 2 = 10 ^ 6 * (((Cch : ℝ) + 1) * Cm * Mp * l1 ^ 2) by ring]
  -- Shared constant shorthand `Cfac`
  set Cfac : ℝ := Cel + Cdec + Cex + Cst + ((Cch : ℝ) + 1) * Cm * Mp + 1
  have hCfac1 : (1 : ℝ) ≤ Cfac := by
    have h1 : (0 : ℝ) ≤ ((Cch : ℝ) + 1) * Cm * Mp :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) (by linarith only [hMp1])
    dsimp only [Cfac]; linarith only [hCel_pos, hCdec1, hCex1, hCst1, h1]
  have hCel_F : Cel ≤ Cfac := by
    have h1 : (0 : ℝ) ≤ ((Cch : ℝ) + 1) * Cm * Mp :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) (by linarith only [hMp1])
    dsimp only [Cfac]; linarith only [hCdec1, hCex1, hCst1, h1]
  have hCdec_F : Cdec ≤ Cfac := by
    have h1 : (0 : ℝ) ≤ ((Cch : ℝ) + 1) * Cm * Mp :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) (by linarith only [hMp1])
    dsimp only [Cfac]; linarith only [hCel_pos, hCex1, hCst1, h1]
  have hCex_F : Cex ≤ Cfac := by
    have h1 : (0 : ℝ) ≤ ((Cch : ℝ) + 1) * Cm * Mp :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) (by linarith only [hMp1])
    dsimp only [Cfac]; linarith only [hCel_pos, hCdec1, hCst1, h1]
  have hCst_F : Cst ≤ Cfac := by
    have h1 : (0 : ℝ) ≤ ((Cch : ℝ) + 1) * Cm * Mp :=
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) (by linarith only [hMp1])
    dsimp only [Cfac]; linarith only [hCel_pos, hCdec1, hCex1, h1]
  have hChCM_F : ((Cch : ℝ) + 1) * Cm * Mp ≤ Cfac := by
    dsimp only [Cfac]; linarith only [hCel_pos, hCdec1, hCex1, hCst1]
  have hChCm_F : ((Cch : ℝ) + 1) * Cm ≤ Cfac :=
    le_trans (le_mul_of_one_le_right (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith only [hCm1])) hMp1) hChCM_F
  have hCmMp_F : Cm * Mp ≤ Cfac := by
    have h1 : Cm * Mp ≤ ((Cch : ℝ) + 1) * Cm * Mp := by
      have := le_mul_of_one_le_left (mul_nonneg (by linarith only [hCm1]) (by linarith only [hMp1])) (show (1 : ℝ) ≤ (Cch : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) Cch])
      linarith only [this, show ((Cch : ℝ) + 1) * (Cm * Mp) = ((Cch : ℝ) + 1) * Cm * Mp by ring]
    exact le_trans h1 hChCM_F
  have hCm_F : Cm ≤ Cfac := le_trans (le_mul_of_one_le_right (by linarith only [hCm1]) hMp1) hCmMp_F
  -- Per-segment bounds for every `s ∈ Finset.Ico 2 p.K`:
  have hSeg : ∀ s ∈ Finset.Ico 2 p.K,
      ((tmRecElim M).timeOf (ctx, s) : ℝ) ≤ 10 ^ 10 * Cbase * ((N : ℝ) / (p.K : ℝ)) ∧
      ((tmRecElim M).spaceOf (ctx, s) : ℝ) ≤ 10 ^ 10 * Cbase * ((N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
    intro s hs
    have hs_lo : 2 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs_hi : s < p.K := (Finset.mem_Ico.mp hs).2
    have hCost := hCre hctxV hs_lo hs_hi; dsimp only at hCost
    have hMul_sL0 : ((tmNatMul M).timeOf (s, p.L0) : ℝ) ≤ 1000 * Cm * l1 ^ 2 ∧
        ((tmNatMul M).spaceOf (s, p.L0) : ℝ) ≤ 1000 * Cm * Mp * l1 ^ 2 := by
      refine thm1_natMul_small_bounds M Cm Mp l1 hCm1 hMp1 hMp_ge hl1 hM_all ?_
      have hs_n' : s ≤ thm1NPrime p := le_trans (le_of_lt hs_hi) (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1)
      have hL0_n' : p.L0 ≤ thm1NPrime p := Nat.le_mul_of_pos_left p.L0 (by omega)
      linarith only [hbit_le s hs_n', hbit_le p.L0 hL0_n', hl1]
    set Stgt : ℝ := (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
    have hStgt_nn : 0 ≤ Stgt := by dsimp only [Stgt]; positivity
    have hN2_S : (N : ℝ) / l1 ^ 2 ≤ Stgt := by
      have : 0 ≤ (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) := by positivity
      dsimp only [Stgt]; linarith only [this]
    have hS2_S : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≤ Stgt := by
      have h1 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 3)) hN_pos.le) (by positivity)
      dsimp only [Stgt]; linarith only [h1]
    have hSt_s : (recStateLenBound ctx s : ℝ) ≤ Cfac * Stgt :=
      le_trans (hSt.2 s hs) (mul_le_mul hCst_F hS2_S (by positivity) (by linarith only [hCfac1]))
    have hTreeSum : ∑ t ∈ recTuples p.K, (1 : ℝ) / ((t.prod : ℝ) ^ 2) ≤ 18 / 13 :=
      (recTuples_sum_and_card (by omega)).1
    have hTreeCard : ((recTuples p.K).card : ℝ) ≤ 2 * (p.K : ℝ) := by
      exact_mod_cast le_of_lt (recTuples_sum_and_card (by omega)).2
    have hChildCard : ((∑ t ∈ recTuples p.K, (oddStepsRange (thm1AM p.K t.prod)).card : ℕ) : ℝ) ≤ 2 * (p.K : ℝ) := by
      exact_mod_cast le_of_lt (recTuples_children_card_sum_lt (by omega))
    -- 1. Tree sum of `recNodeOracleTime M ctx s t`
    have hNodeT_sum : ((∑ t ∈ recTuples p.K, recNodeOracleTime M ctx s t : ℕ) : ℝ) ≤
        10 ^ 8 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
      have hPerNode : ∀ t ∈ recTuples p.K,
          (recNodeOracleTime M ctx s t : ℝ) ≤
            10 * Cfac * ((N : ℝ) / (p.K : ℝ)) * (1 / (t.prod : ℝ) ^ 2) +
            10 * Cfac * ((N : ℝ) * l2 / l1) * (1 / (t.prod : ℝ) ^ 2) +
            4 * Cfac * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) +
            ((oddStepsRange (thm1AM p.K t.prod)).card : ℝ) *
              (2 * 10 ^ 6 * Cfac * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) := by
        intro t ht
        set iv := recNodeInterval p s t
        have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
        have hM_pos : (0 : ℝ) < (t.prod : ℝ) := by exact_mod_cast hinv.hM_pos
        have hL_bd : (iv.2 : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) := by
          have h1 : (iv.2 : ℝ) * (t.prod : ℝ) ^ 2 ≤ 2 * (p.L0 : ℝ) := by
            have := hinv.hL_le_two_L0 (le_trans (by decide : 1 ≤ 4) hK4)
            have hc : (iv.2 : ℝ) * ((t.prod : ℝ) * (t.prod : ℝ)) ≤ 2 * (p.L0 : ℝ) := by exact_mod_cast this
            linarith only [hc, show (iv.2 : ℝ) * ((t.prod : ℝ) * (t.prod : ℝ)) = (iv.2 : ℝ) * (t.prod : ℝ) ^ 2 by ring]
          have h2 : 2 * (p.L0 : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
            linarith only [hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]
          have h3 := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mpr (le_trans h1 h2)
          linarith only [h3, show 4 * (N : ℝ) / (p.K : ℝ) / (t.prod : ℝ) ^ 2 = 4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) by ring]
        have hXL_bd : ((iv.1 + iv.2 : ℕ) : ℝ) ≤ 4 * (N : ℝ) * (1 / (t.prod : ℝ) ^ 2) := by
          have h1 : ((iv.1 + iv.2 : ℕ) : ℝ) * (t.prod : ℝ) ^ 2 ≤ 2 * (thm1NPrime p : ℝ) := by
            have := hinv.hXL_le_two_n' (le_trans (by decide : 1 ≤ 4) hK4)
            have hc : ((iv.1 + iv.2 : ℕ) : ℝ) * ((t.prod : ℝ) * (t.prod : ℝ)) ≤ 2 * (thm1NPrime p : ℝ) := by exact_mod_cast this
            linarith only [hc, show ((iv.1 + iv.2 : ℕ) : ℝ) * ((t.prod : ℝ) * (t.prod : ℝ)) = ((iv.1 + iv.2 : ℕ) : ℝ) * (t.prod : ℝ) ^ 2 by ring]
          have h2 : 2 * (thm1NPrime p : ℝ) ≤ 4 * (N : ℝ) := by linarith only [hn'_hi]
          have h3 := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mpr (le_trans h1 h2)
          linarith only [h3, show 4 * (N : ℝ) / (t.prod : ℝ) ^ 2 = 4 * (N : ℝ) * (1 / (t.prod : ℝ) ^ 2) by ring]
        have hEl_t : ((tmRecEvalLarge M).timeOf (ctx, ((iv.1, iv.2), t.prod)) : ℝ) ≤
            Cfac * (4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) +
              4 * (N : ℝ) * l2 / l1 * (1 / (t.prod : ℝ) ^ 2) +
              (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
          have h1 := (hEl s hs t ht).1
          have hXL_l2 : ((iv.1 + iv.2 : ℕ) : ℝ) * l2 / l1 ≤ 4 * (N : ℝ) * l2 / l1 * (1 / (t.prod : ℝ) ^ 2) := by
            have hm := mul_le_mul_of_nonneg_right hXL_bd (div_nonneg hl2_pos.le hl1_pos.le)
            linarith only [hm, show ((iv.1 + iv.2 : ℕ) : ℝ) * (l2 / l1) = ((iv.1 + iv.2 : ℕ) : ℝ) * l2 / l1 by ring,
              show 4 * (N : ℝ) * (1 / (t.prod : ℝ) ^ 2) * (l2 / l1) = 4 * (N : ℝ) * l2 / l1 * (1 / (t.prod : ℝ) ^ 2) by ring]
          have hl2_12 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
            have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [hl2]) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
            linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
          have hsum : (iv.2 : ℝ) + ((iv.1 + iv.2 : ℕ) : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≤
              4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) + 4 * (N : ℝ) * l2 / l1 * (1 / (t.prod : ℝ) ^ 2) +
              (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by
            linarith only [hL_bd, hXL_l2, hl2_12]
          exact le_trans h1 (mul_le_mul hCel_F hsum (by positivity) (by linarith only [hCfac1]))
        have hDec_t : (recDecUpperT M ctx iv.1 iv.2 : ℝ) ≤
            Cfac * (4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) +
              (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
          have h1 := (hDec s hs t ht).1
          have hL7 : (iv.2 : ℝ) * l2 ^ 7 / l1 ≤ 4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) := by
            have ha : (iv.2 : ℝ) * l2 ^ 7 / l1 ≤ (iv.2 : ℝ) := by
              have := mul_le_of_le_one_right (Nat.cast_nonneg iv.2) ((div_le_one hl1_pos).mpr hl2_7_le_l1)
              linarith only [this, show (iv.2 : ℝ) * (l2 ^ 7 / l1) = (iv.2 : ℝ) * l2 ^ 7 / l1 by ring]
            linarith only [ha, hL_bd]
          exact le_trans h1 (mul_le_mul hCdec_F (by linarith only [hL7]) (by positivity) (by linarith only [hCfac1]))
        have hChild_t : ((∑ a ∈ oddStepsRange (thm1AM p.K t.prod),
            let ch := thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a
            (tmNatMul M).timeOf (p.B2, p.W3) +
            (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, a), (iv.1, iv.2)) +
            (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperT M p iv.1 iv.2 a ctx.2.2
             else (tmNatMul M).timeOf (t.prod, a) + recExXorUpperT M p iv.1 iv.2 a (segPrimeGaps ch.1 ch.2)) : ℕ) : ℝ) ≤
            ((oddStepsRange (thm1AM p.K t.prod)).card : ℝ) *
              (2 * 10 ^ 6 * Cfac * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) := by
          rw [Nat.cast_sum]
          refine le_trans (Finset.sum_le_sum fun a ha => ?_) (by rw [Finset.sum_const, nsmul_eq_mul])
          have ha_mem := mem_oddStepsRange.mp ha
          have ha_le_n' : a ≤ thm1NPrime p := by
            have hMa := thm1AM_branch_lt (by omega : 1 ≤ p.K) hinv.hM_pos ha_mem.2.1 ha_mem.2.2
            have ha_le_K : a ≤ p.K := le_trans (Nat.le_mul_of_pos_left a hinv.hM_pos) (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hMa.le)
            exact le_trans ha_le_K (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1)
          have hM_le_n' : t.prod ≤ thm1NPrime p := by
            have hlt : t.prod * t.prod < p.K := hinv.hM_sq_lt
            have h1 : t.prod ≤ p.K := by nlinarith
            exact le_trans h1 (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1)
          have hBW := (thm1_natMul_small_bounds M Cm Mp l1 (a := p.B2) (b := p.W3) hCm1 hMp1 hMp_ge hl1 hM_all
            (by linarith only [hbit_le p.B2 hB2_le_n', hbit_le p.W3 hW3_le_n', hl1])).1
          have hCh := (hCh_bd (thm1AlignUnit p) a iv.1 iv.2 hU_le_n' ha_le_n'
            (le_trans (Nat.le_add_right _ _) hinv.hXL_le_n') (le_trans (Nat.le_add_left _ _) hinv.hXL_le_n')).1
          have hMa := (thm1_natMul_small_bounds M Cm Mp l1 (a := t.prod) (b := a) hCm1 hMp1 hMp_ge hl1 hM_all
            (by linarith only [hbit_le t.prod hM_le_n', hbit_le a ha_le_n', hl1])).1
          have hEx_a := (hEx s hs t ht a ha).1
          set T5 := (N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
          have hT5_nn : 0 ≤ T5 := by dsimp only [T5]; positivity
          have hN2_T5 : (N : ℝ) / l1 ^ 2 ≤ T5 := by
            have : 0 ≤ (N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) := by positivity
            dsimp only [T5]; linarith only [this]
          have hl2_T5 : l1 ^ 2 ≤ T5 := le_trans hl1_2_N2 hN2_T5
          have h1 : ((tmNatMul M).timeOf (p.B2, p.W3) : ℝ) ≤ 1000 * Cfac * T5 :=
            le_trans hBW (by
              have hm := mul_le_mul hCm_F hl2_T5 (sq_nonneg l1) (by linarith only [hCfac1])
              linarith only [hm, show 1000 * Cm * l1 ^ 2 = 1000 * (Cm * l1 ^ 2) by ring,
                show 1000 * Cfac * T5 = 1000 * (Cfac * T5) by ring])
          have h2 : ((tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, a), (iv.1, iv.2)) : ℝ) ≤ 10 ^ 6 * Cfac * T5 :=
            le_trans hCh (by
              have hm := mul_le_mul hChCm_F hl2_T5 (sq_nonneg l1) (by linarith only [hCfac1])
              linarith only [hm, show 10 ^ 6 * ((Cch : ℝ) + 1) * Cm * l1 ^ 2 = 10 ^ 6 * ((((Cch : ℝ) + 1) * Cm) * l1 ^ 2) by ring,
                show 10 ^ 6 * Cfac * T5 = 10 ^ 6 * (Cfac * T5) by ring])
          have h3 : ((tmNatMul M).timeOf (t.prod, a) : ℝ) ≤ 1000 * Cfac * T5 :=
            le_trans hMa (by
              have hm := mul_le_mul hCm_F hl2_T5 (sq_nonneg l1) (by linarith only [hCfac1])
              linarith only [hm, show 1000 * Cm * l1 ^ 2 = 1000 * (Cm * l1 ^ 2) by ring,
                show 1000 * Cfac * T5 = 1000 * (Cfac * T5) by ring])
          have h4 : (recExXorUpperT M p iv.1 iv.2 a
              (if (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).1 + (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).2 ≤ 2 * p.L0
               then ctx.2.2 else segPrimeGaps (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).1 (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).2) : ℝ) ≤
              Cfac * T5 :=
            le_trans hEx_a (mul_le_mul_of_nonneg_right hCex_F hT5_nn)
          have hFT5 : 0 ≤ Cfac * T5 := mul_nonneg (by linarith only [hCfac1]) hT5_nn
          dsimp only
          split_ifs with hle
          · simp only [hle, ↓reduceIte] at h4
            push_cast
            linarith only [h1, h2, h4, hFT5,
              show 1000 * Cfac * T5 = 1000 * (Cfac * T5) by ring,
              show 10 ^ 6 * Cfac * T5 = 10 ^ 6 * (Cfac * T5) by ring,
              show 2 * 10 ^ 6 * Cfac * T5 = 2 * 10 ^ 6 * (Cfac * T5) by ring]
          · simp only [hle, ↓reduceIte] at h4
            push_cast
            linarith only [h1, h2, h3, h4, hFT5,
              show 1000 * Cfac * T5 = 1000 * (Cfac * T5) by ring,
              show 10 ^ 6 * Cfac * T5 = 10 ^ 6 * (Cfac * T5) by ring,
              show 2 * 10 ^ 6 * Cfac * T5 = 2 * 10 ^ 6 * (Cfac * T5) by ring]
        have hEq : (recNodeOracleTime M ctx s t : ℝ) =
            ((tmRecEvalLarge M).timeOf (ctx, ((iv.1, iv.2), t.prod)) : ℝ) +
            (recDecUpperT M ctx iv.1 iv.2 : ℝ) +
            ((∑ a ∈ oddStepsRange (thm1AM p.K t.prod),
              let ch := thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a
              (tmNatMul M).timeOf (p.B2, p.W3) +
              (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, a), (iv.1, iv.2)) +
              (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperT M p iv.1 iv.2 a ctx.2.2
               else (tmNatMul M).timeOf (t.prod, a) + recExXorUpperT M p iv.1 iv.2 a (segPrimeGaps ch.1 ch.2)) : ℕ) : ℝ) := by
          unfold recNodeOracleTime; dsimp only [iv]; rw [hctxV.hp_eq]; push_cast; rfl
        rw [hEq]
        have hnn1 : 0 ≤ Cfac * ((N : ℝ) / (p.K : ℝ)) * (1 / (t.prod : ℝ) ^ 2) := by positivity
        have hnn2 : 0 ≤ Cfac * ((N : ℝ) * l2 / l1) * (1 / (t.prod : ℝ) ^ 2) := by positivity
        have hnn3 : 0 ≤ Cfac * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by positivity
        linarith only [hEl_t, hDec_t, hChild_t, hnn1, hnn2, hnn3,
          show Cfac * (4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) + 4 * (N : ℝ) * l2 / l1 * (1 / (t.prod : ℝ) ^ 2) +
            (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) =
            4 * (Cfac * ((N : ℝ) / (p.K : ℝ)) * (1 / (t.prod : ℝ) ^ 2)) +
            4 * (Cfac * ((N : ℝ) * l2 / l1) * (1 / (t.prod : ℝ) ^ 2)) +
            Cfac * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) by ring,
          show Cfac * (4 * (N : ℝ) / (p.K : ℝ) * (1 / (t.prod : ℝ) ^ 2) +
            (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) =
            4 * (Cfac * ((N : ℝ) / (p.K : ℝ)) * (1 / (t.prod : ℝ) ^ 2)) +
            Cfac * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) by ring,
          show 10 * Cfac * ((N : ℝ) / (p.K : ℝ)) * (1 / (t.prod : ℝ) ^ 2) = 10 * (Cfac * ((N : ℝ) / (p.K : ℝ)) * (1 / (t.prod : ℝ) ^ 2)) by ring,
          show 10 * Cfac * ((N : ℝ) * l2 / l1) * (1 / (t.prod : ℝ) ^ 2) = 10 * (Cfac * ((N : ℝ) * l2 / l1) * (1 / (t.prod : ℝ) ^ 2)) by ring]
      rw [Nat.cast_sum]
      have hSum := Finset.sum_le_sum hPerNode
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hSum
      have hSum1 : 10 * Cfac * ((N : ℝ) / (p.K : ℝ)) * ∑ t ∈ recTuples p.K, (1 : ℝ) / (t.prod : ℝ) ^ 2 ≤
          20 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left (le_trans hTreeSum (by norm_num : (18 : ℝ) / 13 ≤ 2)) (show 0 ≤ 10 * Cfac * ((N : ℝ) / (p.K : ℝ)) by positivity)
        linarith only [hm]
      have hSum2 : 10 * Cfac * ((N : ℝ) * l2 / l1) * ∑ t ∈ recTuples p.K, (1 : ℝ) / (t.prod : ℝ) ^ 2 ≤
          20 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have hKl2 : (N : ℝ) * l2 / l1 ≤ (N : ℝ) / (p.K : ℝ) := by
          rw [div_le_div_iff₀ hl1_pos hK_pos]
          have h1 : (p.K : ℝ) * l2 ≤ l1 := le_trans (mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ l2 by linarith only [hl2]) (by decide : 1 ≤ 5); simpa using this) hK_pos.le) hK_l2_5
          nlinarith only [h1, hN_pos]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hKl2 (show 0 ≤ 10 * Cfac by linarith only [hCfac1]))
          (le_trans hTreeSum (by norm_num : (18 : ℝ) / 13 ≤ 2)) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        linarith only [hm]
      have hK_T5 : (p.K : ℝ) * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ≤ 2 * ((N : ℝ) / (p.K : ℝ)) := by
        have ha : (p.K : ℝ) * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1)) ≤ (N : ℝ) / (p.K : ℝ) := by
          have hr : (p.K : ℝ) * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1)) = (N : ℝ) * l2 ^ 5 / l1 := by field_simp [hK_pos.ne', hl1_pos.ne']
          rw [hr, div_le_div_iff₀ hl1_pos hK_pos]
          nlinarith only [hK_l2_5, hN_pos]
        have hb : (p.K : ℝ) * ((N : ℝ) / l1 ^ 2) ≤ (N : ℝ) / (p.K : ℝ) := by
          rw [show (p.K : ℝ) * ((N : ℝ) / l1 ^ 2) = (p.K : ℝ) * (N : ℝ) / l1 ^ 2 by ring,
            div_le_div_iff₀ (sq_pos_of_pos hl1_pos) hK_pos]
          have hK2 : (p.K : ℝ) ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le_l1 2
          nlinarith only [hK2, hN_pos]
        linarith only [ha, hb]
      have hSum3 : ((recTuples p.K).card : ℝ) * (4 * Cfac * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) ≤
          16 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have h25 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≤ (N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 5)) hN_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
          linarith only [this]
        have hm := mul_le_mul hTreeCard (mul_le_mul_of_nonneg_left h25 (show 0 ≤ 4 * Cfac by linarith only [hCfac1])) (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hK_T5 (show 0 ≤ 8 * Cfac by linarith only [hCfac1])
        linarith only [hm, hm2,
          show 2 * (p.K : ℝ) * (4 * Cfac * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) =
            8 * Cfac * ((p.K : ℝ) * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) by ring]
      have hSum4 : (∑ t ∈ recTuples p.K, ((oddStepsRange (thm1AM p.K t.prod)).card : ℝ)) *
            (2 * 10 ^ 6 * Cfac * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) ≤
          8 * 10 ^ 6 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have hch : ∑ t ∈ recTuples p.K, ((oddStepsRange (thm1AM p.K t.prod)).card : ℝ) ≤ 2 * (p.K : ℝ) := by
          rw [← Nat.cast_sum]; exact hChildCard
        have hm := mul_le_mul_of_nonneg_right hch (show 0 ≤ 2 * 10 ^ 6 * Cfac * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hK_T5 (show 0 ≤ 4 * 10 ^ 6 * Cfac by linarith only [hCfac1])
        linarith only [hm, hm2,
          show 2 * (p.K : ℝ) * (2 * 10 ^ 6 * Cfac * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) =
            4 * 10 ^ 6 * Cfac * ((p.K : ℝ) * ((N : ℝ) * l2 ^ 5 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) by ring]
      have hnn : 0 ≤ Cfac * ((N : ℝ) / (p.K : ℝ)) := by positivity
      linarith only [hSum, hSum1, hSum2, hSum3, hSum4, hnn]
    -- 2. Peak `recNodeOracleSpace M ctx s t` over `t ∈ recTuples p.K`
    have hNodeS_sup : (((recTuples p.K).sup (recNodeOracleSpace M ctx s) : ℕ) : ℝ) ≤
        2 * 10 ^ 6 * Cfac * Stgt := by
      have hEach : ∀ t ∈ recTuples p.K, (recNodeOracleSpace M ctx s t : ℝ) ≤ 2 * 10 ^ 6 * Cfac * Stgt := by
        intro t ht
        set iv := recNodeInterval p s t
        have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
        have hEl_s : ((tmRecEvalLarge M).spaceOf (ctx, ((iv.1, iv.2), t.prod)) : ℝ) ≤ Cfac * Stgt :=
          le_trans (hEl s hs t ht).2 (mul_le_mul_of_nonneg_right hCel_F hStgt_nn)
        have hDec_s : (recDecUpperS M ctx iv.1 iv.2 : ℝ) ≤ Cfac * Stgt :=
          le_trans (hDec s hs t ht).2 (mul_le_mul hCdec_F hS2_S (by positivity) (by linarith only [hCfac1]))
        have hCh_s : (((oddStepsRange (thm1AM p.K t.prod)).sup (fun a =>
            let ch := thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a
            (tmNatMul M).spaceOf (p.B2, p.W3) +
            (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, a), (iv.1, iv.2)) +
            (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperS M p iv.1 iv.2 a ctx.2.2
             else (tmNatMul M).spaceOf (t.prod, a) + recExXorUpperS M p iv.1 iv.2 a (segPrimeGaps ch.1 ch.2))) : ℕ) : ℝ) ≤
            2 * 10 ^ 6 * Cfac * Stgt := by
          have hzero : (0 : ℝ) ≤ 2 * 10 ^ 6 * Cfac * Stgt := mul_nonneg (by linarith only [hCfac1]) hStgt_nn
          have hAll : ∀ a ∈ oddStepsRange (thm1AM p.K t.prod),
              (((tmNatMul M).spaceOf (p.B2, p.W3) +
                (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, a), (iv.1, iv.2)) +
                (if (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).1 + (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).2 ≤ 2 * p.L0
                 then recExXorUpperS M p iv.1 iv.2 a ctx.2.2
                 else (tmNatMul M).spaceOf (t.prod, a) + recExXorUpperS M p iv.1 iv.2 a (segPrimeGaps (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).1 (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).2)) : ℕ) : ℝ) ≤
              2 * 10 ^ 6 * Cfac * Stgt := by
            intro a ha
            have ha_mem := mem_oddStepsRange.mp ha
            have ha_le_n' : a ≤ thm1NPrime p := by
              have hMa := thm1AM_branch_lt (by omega : 1 ≤ p.K) hinv.hM_pos ha_mem.2.1 ha_mem.2.2
              have ha_le_K : a ≤ p.K := le_trans (Nat.le_mul_of_pos_left a hinv.hM_pos) (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) hMa.le)
              exact le_trans ha_le_K (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1)
            have hM_le_n' : t.prod ≤ thm1NPrime p := by
              have hlt : t.prod * t.prod < p.K := hinv.hM_sq_lt
              have h1 : t.prod ≤ p.K := by nlinarith
              exact le_trans h1 (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1)
            have hBW := (thm1_natMul_small_bounds M Cm Mp l1 (a := p.B2) (b := p.W3) hCm1 hMp1 hMp_ge hl1 hM_all
              (by linarith only [hbit_le p.B2 hB2_le_n', hbit_le p.W3 hW3_le_n', hl1])).2
            have hCh := (hCh_bd (thm1AlignUnit p) a iv.1 iv.2 hU_le_n' ha_le_n'
              (le_trans (Nat.le_add_right _ _) hinv.hXL_le_n') (le_trans (Nat.le_add_left _ _) hinv.hXL_le_n')).2
            have hMa := (thm1_natMul_small_bounds M Cm Mp l1 (a := t.prod) (b := a) hCm1 hMp1 hMp_ge hl1 hM_all
              (by linarith only [hbit_le t.prod hM_le_n', hbit_le a ha_le_n', hl1])).2
            have hEx_a := (hEx s hs t ht a ha).2
            have hl2_S : l1 ^ 2 ≤ Stgt := le_trans hl1_2_N2 hN2_S
            have h1 : ((tmNatMul M).spaceOf (p.B2, p.W3) : ℝ) ≤ 1000 * Cfac * Stgt :=
              le_trans hBW (by
                have hm := mul_le_mul hCmMp_F hl2_S (sq_nonneg l1) (by linarith only [hCfac1])
                linarith only [hm, show 1000 * Cm * Mp * l1 ^ 2 = 1000 * ((Cm * Mp) * l1 ^ 2) by ring,
                  show 1000 * Cfac * Stgt = 1000 * (Cfac * Stgt) by ring])
            have h2 : ((tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, a), (iv.1, iv.2)) : ℝ) ≤ 10 ^ 6 * Cfac * Stgt :=
              le_trans hCh (by
                have hm := mul_le_mul hChCM_F hl2_S (sq_nonneg l1) (by linarith only [hCfac1])
                linarith only [hm, show 10 ^ 6 * ((Cch : ℝ) + 1) * Cm * Mp * l1 ^ 2 = 10 ^ 6 * ((((Cch : ℝ) + 1) * Cm * Mp) * l1 ^ 2) by ring,
                  show 10 ^ 6 * Cfac * Stgt = 10 ^ 6 * (Cfac * Stgt) by ring])
            have h3 : ((tmNatMul M).spaceOf (t.prod, a) : ℝ) ≤ 1000 * Cfac * Stgt :=
              le_trans hMa (by
                have hm := mul_le_mul hCmMp_F hl2_S (sq_nonneg l1) (by linarith only [hCfac1])
                linarith only [hm, show 1000 * Cm * Mp * l1 ^ 2 = 1000 * ((Cm * Mp) * l1 ^ 2) by ring,
                  show 1000 * Cfac * Stgt = 1000 * (Cfac * Stgt) by ring])
            have h4 : (recExXorUpperS M p iv.1 iv.2 a
                (if (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).1 + (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).2 ≤ 2 * p.L0
                 then ctx.2.2 else segPrimeGaps (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).1 (thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a).2) : ℝ) ≤
                Cfac * Stgt :=
              le_trans hEx_a (mul_le_mul hCex_F hS2_S (by positivity) (by linarith only [hCfac1]))
            have hFS : 0 ≤ Cfac * Stgt := mul_nonneg (by linarith only [hCfac1]) hStgt_nn
            split_ifs with hle
            · simp only [hle, ↓reduceIte] at h4; push_cast
              linarith only [h1, h2, h4, hFS,
                show 1000 * Cfac * Stgt = 1000 * (Cfac * Stgt) by ring,
                show 10 ^ 6 * Cfac * Stgt = 10 ^ 6 * (Cfac * Stgt) by ring,
                show 2 * 10 ^ 6 * Cfac * Stgt = 2 * 10 ^ 6 * (Cfac * Stgt) by ring]
            · simp only [hle, ↓reduceIte] at h4; push_cast
              linarith only [h1, h2, h3, h4, hFS,
                show 1000 * Cfac * Stgt = 1000 * (Cfac * Stgt) by ring,
                show 10 ^ 6 * Cfac * Stgt = 10 ^ 6 * (Cfac * Stgt) by ring,
                show 2 * 10 ^ 6 * Cfac * Stgt = 2 * 10 ^ 6 * (Cfac * Stgt) by ring]
          rcases (oddStepsRange (thm1AM p.K t.prod)).eq_empty_or_nonempty with hemp | hne
          · rw [hemp]; simp [hzero]
          · obtain ⟨a0, ha0, hsup⟩ := Finset.exists_mem_eq_sup (oddStepsRange (thm1AM p.K t.prod)) hne (fun a : ℕ =>
              let ch := thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a
              (tmNatMul M).spaceOf (p.B2, p.W3) +
              (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, a), (iv.1, iv.2)) +
              (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperS M p iv.1 iv.2 a ctx.2.2
               else (tmNatMul M).spaceOf (t.prod, a) + recExXorUpperS M p iv.1 iv.2 a (segPrimeGaps ch.1 ch.2)))
            rw [hsup]; exact hAll a0 ha0
        have hEq : (recNodeOracleSpace M ctx s t : ℝ) =
            max ((tmRecEvalLarge M).spaceOf (ctx, ((iv.1, iv.2), t.prod)) : ℝ)
              (max (recDecUpperS M ctx iv.1 iv.2 : ℝ)
                (((oddStepsRange (thm1AM p.K t.prod)).sup (fun a =>
                  let ch := thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a
                  (tmNatMul M).spaceOf (p.B2, p.W3) +
                  (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, a), (iv.1, iv.2)) +
                  (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperS M p iv.1 iv.2 a ctx.2.2
                   else (tmNatMul M).spaceOf (t.prod, a) + recExXorUpperS M p iv.1 iv.2 a (segPrimeGaps ch.1 ch.2))) : ℕ) : ℝ)) := by
          unfold recNodeOracleSpace; dsimp only [iv]; rw [hctxV.hp_eq, Nat.cast_max, Nat.cast_max]
        rw [hEq]
        have hFS : 0 ≤ Cfac * Stgt := mul_nonneg (by linarith only [hCfac1]) hStgt_nn
        exact max_le (by linarith only [hEl_s, hFS]) (max_le (by linarith only [hDec_s, hFS]) hCh_s)
      have hne : (recTuples p.K).Nonempty := ⟨[], by rw [mem_recTuples]; simp; omega⟩
      obtain ⟨t0, ht0, hsup⟩ := Finset.exists_mem_eq_sup (recTuples p.K) hne (recNodeOracleSpace M ctx s)
      rw [hsup]; exact hEach t0 ht0
    -- 3. Combine into `tmRecElim` per-segment time and space!
    refine ⟨?_, ?_⟩
    · have hcast : ((tmRecElim M).timeOf (ctx, s) : ℝ) ≤
          (Cre : ℝ) * (((tmNatMul M).timeOf (s, p.L0) : ℝ) + (p.K : ℝ) * (recStateLenBound ctx s : ℝ) +
            ((∑ t ∈ recTuples p.K, recNodeOracleTime M ctx s t : ℕ) : ℝ)) := by exact_mod_cast hCost.1
      have hMul_N : ((tmNatMul M).timeOf (s, p.L0) : ℝ) ≤ 1000 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have hl2_NK : l1 ^ 2 ≤ (N : ℝ) / (p.K : ℝ) :=
          le_trans hl1_2_N2 (div_le_div_of_nonneg_left hN_pos.le hK_pos (le_trans hK_le_l1 (by nlinarith only [hl1])))
        have hm := mul_le_mul hCm_F hl2_NK (sq_nonneg l1) (by linarith only [hCfac1])
        linarith only [hMul_sL0.1, hm, show 1000 * Cm * l1 ^ 2 = 1000 * (Cm * l1 ^ 2) by ring,
          show 1000 * Cfac * ((N : ℝ) / (p.K : ℝ)) = 1000 * (Cfac * ((N : ℝ) / (p.K : ℝ))) by ring]
      have hKSt_N : (p.K : ℝ) * (recStateLenBound ctx s : ℝ) ≤ 2 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have hKSt : (p.K : ℝ) * Stgt ≤ 2 * ((N : ℝ) / (p.K : ℝ)) := by
          have ha : (p.K : ℝ) * ((N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1)) ≤ (N : ℝ) / (p.K : ℝ) := by
            have hr : (p.K : ℝ) * ((N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1)) = (N : ℝ) * l2 ^ 3 / l1 := by field_simp [hK_pos.ne', hl1_pos.ne']
            rw [hr, div_le_div_iff₀ hl1_pos hK_pos]
            have h1 : (p.K : ℝ) * l2 ^ 3 ≤ l1 := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 3 ≤ 5)) hK_pos.le) hK_l2_5
            nlinarith only [h1, hN_pos]
          have hb : (p.K : ℝ) * ((N : ℝ) / l1 ^ 2) ≤ (N : ℝ) / (p.K : ℝ) := by
            rw [show (p.K : ℝ) * ((N : ℝ) / l1 ^ 2) = (p.K : ℝ) * (N : ℝ) / l1 ^ 2 by ring,
              div_le_div_iff₀ (sq_pos_of_pos hl1_pos) hK_pos]
            have hK2 : (p.K : ℝ) ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hK_pos.le hK_le_l1 2
            nlinarith only [hK2, hN_pos]
          dsimp only [Stgt]; linarith only [ha, hb]
        have hm := mul_le_mul_of_nonneg_left hSt_s hK_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hKSt (by linarith only [hCfac1] : 0 ≤ Cfac)
        linarith only [hm, hm2, show (p.K : ℝ) * (Cfac * Stgt) = Cfac * ((p.K : ℝ) * Stgt) by ring]
      have hsum : ((tmNatMul M).timeOf (s, p.L0) : ℝ) + (p.K : ℝ) * (recStateLenBound ctx s : ℝ) +
          ((∑ t ∈ recTuples p.K, recNodeOracleTime M ctx s t : ℕ) : ℝ) ≤ 10 ^ 10 * Cfac * ((N : ℝ) / (p.K : ℝ)) := by
        have hnn : 0 ≤ Cfac * ((N : ℝ) / (p.K : ℝ)) := by positivity
        linarith only [hMul_N, hKSt_N, hNodeT_sum, hnn]
      have hm := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) Cre)
      linarith only [hcast, hm, show (Cre : ℝ) * (10 ^ 10 * Cfac * ((N : ℝ) / (p.K : ℝ))) = 10 ^ 10 * Cbase * ((N : ℝ) / (p.K : ℝ)) by dsimp only [Cbase, Cfac]; ring]
    · have hcast : ((tmRecElim M).spaceOf (ctx, s) : ℝ) ≤
          (Cre : ℝ) * (((tmNatMul M).spaceOf (s, p.L0) : ℝ) + (recStateLenBound ctx s : ℝ) +
            (((recTuples p.K).sup (recNodeOracleSpace M ctx s) : ℕ) : ℝ)) := by exact_mod_cast hCost.2
      have hMul_S : ((tmNatMul M).spaceOf (s, p.L0) : ℝ) ≤ 1000 * Cfac * Stgt := by
        have hm := mul_le_mul hCmMp_F (le_trans hl1_2_N2 hN2_S) (sq_nonneg l1) (by linarith only [hCfac1])
        linarith only [hMul_sL0.2, hm, show 1000 * Cm * Mp * l1 ^ 2 = 1000 * ((Cm * Mp) * l1 ^ 2) by ring,
          show 1000 * Cfac * Stgt = 1000 * (Cfac * Stgt) by ring]
      have hsum : ((tmNatMul M).spaceOf (s, p.L0) : ℝ) + (recStateLenBound ctx s : ℝ) +
          (((recTuples p.K).sup (recNodeOracleSpace M ctx s) : ℕ) : ℝ) ≤ 10 ^ 10 * Cfac * Stgt := by
        have hnn : 0 ≤ Cfac * Stgt := mul_nonneg (by linarith only [hCfac1]) hStgt_nn
        linarith only [hMul_S, hSt_s, hNodeS_sup, hnn]
      have hm := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) Cre)
      linarith only [hcast, hm, show (Cre : ℝ) * (10 ^ 10 * Cfac * Stgt) = 10 ^ 10 * Cbase * Stgt by dsimp only [Cbase, Cfac]; ring]
  -- Aggregate over `s ∈ Finset.Ico 2 p.K`:
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_sum]
    have h1 := Finset.sum_le_sum fun s hs => (hSeg s hs).1
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at h1
    have hcard : ((p.K - 2 : ℕ) : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast Nat.sub_le p.K 2
    have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 10 ^ 10 * Cbase * ((N : ℝ) / (p.K : ℝ)) by positivity)
    have hr : (p.K : ℝ) * (10 ^ 10 * Cbase * ((N : ℝ) / (p.K : ℝ))) = C * (N : ℝ) := by
      dsimp only [C]; field_simp [hK_pos.ne']
    linarith only [h1, hm, hr]
  · have hne : (Finset.Ico 2 p.K).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨s0, hs0, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 2 p.K) hne (fun s => (tmRecElim M).spaceOf (ctx, s))
    rw [hsup]; exact (hSeg s0 hs0).2

/-- Total time across all recursive segments `s ∈ [2, K₀)` is `O(N)`. -/
theorem thm1_recElim_time_sum_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((∑ s ∈ Finset.Ico 2 (computeSieveParams N).K,
        (tmRecElim M).timeOf (thm1CtxFor N, s) : ℕ) : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  obtain ⟨C, _, hEv⟩ := eventually_thm1_recElim_bounds M hκ hM
  refine IsBigO.of_bound C ?_
  filter_upwards [hEv] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hN.1

/-- Peak working space across all recursive segments `s ∈ [2, K₀)` is `O(thm1SpaceTarget ε)` for every `ε > 0`. -/
theorem thm1_recElim_space_sup_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (((Finset.Ico 2 (computeSieveParams N).K).sup
        (fun s => (tmRecElim M).spaceOf (thm1CtxFor N, s)) : ℕ) : ℝ)) =O[atTop] thm1SpaceTarget ε := by
  obtain ⟨C, hC1, hEv⟩ := eventually_thm1_recElim_bounds M hκ hM
  have h1 := isBigO_N_mul_l2_pow_div_K_l1 (a := 3) hε
  have h2 := isBigO_N_div_logSq_thm1Space hε
  have hSum : (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ (3 : ℕ) / (((computeSieveParams N).K : ℝ) * log1 (N : ℝ)) +
      (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm1SpaceTarget ε := by
    have h1' : (fun N : ℕ => (N : ℝ) * (log2 (N : ℝ)) ^ (3 : ℕ) / (((computeSieveParams N).K : ℝ) * log1 (N : ℝ))) =O[atTop]
        thm1SpaceTarget ε := by
      refine h1.congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
      dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h1'.add h2
  refine IsBigO.trans (IsBigO.of_bound C ?_) hSum
  filter_upwards [hEv, eventually_thm1Params_basic] with N hN hbas
  have hK_pos : (0 : ℝ) < ((computeSieveParams N).K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < (computeSieveParams N).K by omega)
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith only [hbas.2.1]
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith only [hbas.2.2.1]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hN.2

/-! ## Section 2: Base Prime Tape (`tmTheorem2Gaps M (2 * p.L0 - 1)`) -/

/-- `2 * (computeSieveParams N).L0 - 1 → ∞` as `N → ∞` (in fact `≥ √N`). -/
lemma eventually_two_mul_L0_sub_one_bounds :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((2 * p.L0 - 1 : ℕ) : ℝ) ∧
      ((2 * p.L0 - 1 : ℕ) : ℝ) ≤ (N : ℝ) ∧
      ((2 * p.L0 - 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := by
  filter_upwards [eventually_thm1Params_basic, eventually_log1_pow_le_rpow14 100 (by decide)] with N hbas h100
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hK_hi : (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) := hbas.2.2.2.2.2.2.1
  have hL0_lo : (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have h2L0_le_N : 2 * p.L0 ≤ N := ((thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1).2.2.2.2.2.1
  have hL0_ge1 : 1 ≤ p.L0 := by have := ((thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1).2.2.2.2.1; omega
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have := one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith only [hl2]) (n := 6); linarith only [this]
    exact le_trans hK_hi (div_le_self (by linarith only [hl1]) h7)
  have hNK_ge : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / (p.K : ℝ) := by
    rw [le_div_iff₀ hK_pos]
    have hK_N14 : (p.K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : l1 ≤ l1 ^ 100 := by
        have h := pow_le_pow_right₀ (by linarith only [hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 100)
        rwa [pow_one] at h
      exact le_trans (le_trans hK_le_l1 h1) h100
    have hm := mul_le_mul_of_nonneg_left hK_N14 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
    rw [← Real.rpow_add hN_pos] at hm
    have h34 : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith only [hm, h34]
  have hsub : ((2 * p.L0 - 1 : ℕ) : ℝ) = 2 * (p.L0 : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub]; linarith only [hNK_ge, hL0_lo, hN12_ge1]
  · exact_mod_cast le_trans (Nat.sub_le (2 * p.L0) 1) h2L0_le_N
  · rw [hsub]
    linarith only [hL0_hi, show 2 * (2 * (N : ℝ) / (p.K : ℝ)) = 4 * (N : ℝ) / (p.K : ℝ) by ring]

lemma tendsto_two_mul_L0_sub_one_atTop :
    Tendsto (fun N : ℕ => 2 * (computeSieveParams N).L0 - 1) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B => ?_
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp eventually_two_mul_L0_sub_one_bounds
  refine ⟨max N1 (B * B), fun N hN => ?_⟩
  have h1 := (hN1 N (le_trans (le_max_left _ _) hN)).1
  have hB : (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg B) (Nat.cast_nonneg N)]
    exact_mod_cast (by have := le_trans (le_max_right N1 (B * B)) hN; nlinarith : B ^ 2 ≤ N)
  exact_mod_cast le_trans hB h1

/-- Computing the base prime tape `[0, 2 L₀)` via `tmTheorem2Gaps M` takes `O(N)` time (in fact `o(N)`). -/
theorem thm1_baseTape_time_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmTheorem2Gaps M).timeOf (2 * (computeSieveParams N).L0 - 1) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)) := by
  have hε : 0 < Real.log 2 / 2 := by linarith [Real.log_two_gt_d9]
  have hT2 := (tmTheorem2Gaps_time_isBigO hκ hM hε).comp_tendsto tendsto_two_mul_L0_sub_one_atTop
  refine hT2.trans (IsBigO.of_bound 1 ?_)
  have h2L0_log := (tendsto_natCast_log2.comp tendsto_two_mul_L0_sub_one_atTop).eventually (eventually_ge_atTop 2)
  have h3L0_log := (tendsto_natCast_log3.comp tendsto_two_mul_L0_sub_one_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_two_mul_L0_sub_one_bounds, h2L0_log, h3L0_log] with N hB hl2 hl3
  dsimp only [Function.comp_apply, thm2TimeTarget] at hl2 hl3 ⊢
  set m := 2 * (computeSieveParams N).L0 - 1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hexp : Real.exp (-((Real.log 2 - Real.log 2 / 2) * Real.log (Real.log (m : ℝ)) /
      Real.log (Real.log (Real.log (m : ℝ))))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpos : 0 ≤ (Real.log 2 - Real.log 2 / 2) * Real.log (Real.log (m : ℝ)) /
        Real.log (Real.log (Real.log (m : ℝ))) :=
      div_nonneg (mul_nonneg (by linarith [Real.log_two_gt_d9]) (by change 2 ≤ Real.log (Real.log (m : ℝ)) at hl2; linarith))
        (by change 1 ≤ Real.log (Real.log (Real.log (m : ℝ))) at hl3; linarith)
    linarith only [hpos]
  calc (m : ℝ) * Real.exp _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg m)
    _ = (m : ℝ) := mul_one _
    _ ≤ (N : ℝ) := hB.2.1

/-- Computing the base prime tape `[0, 2 L₀)` via `tmTheorem2Gaps M` uses
`O(thm1SpaceTarget ε)` working space for every `ε > 0`. -/
theorem thm1_baseTape_space_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((tmTheorem2Gaps M).spaceOf (2 * (computeSieveParams N).L0 - 1) : ℝ)) =O[atTop]
      thm1SpaceTarget ε := by
  have hS2 := (tmTheorem2Gaps_space_isBigO hκ hM).comp_tendsto tendsto_two_mul_L0_sub_one_atTop
  have hK1 := isBigO_N_mul_l2_pow_div_K_l1 (a := 1) hε
  have hK1' : (fun N : ℕ => (N : ℝ) * log2 (N : ℝ) / (((computeSieveParams N).K : ℝ) * log1 (N : ℝ))) =O[atTop]
      thm1SpaceTarget ε := by
    refine hK1.congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
    dsimp only; rw [Real.rpow_one]
  refine hS2.trans (IsBigO.trans (IsBigO.of_bound 8 ?_) hK1')
  filter_upwards [eventually_thm1Params_basic, eventually_two_mul_L0_sub_one_bounds] with N hbas hB
  dsimp only [Function.comp_apply, thm2SpaceTarget]
  set p := computeSieveParams N
  set m := 2 * p.L0 - 1
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := hbas.1; positivity
  have hl1_pos : 0 < l1 := by linarith only [hbas.2.1]
  have hl2_pos : 0 < l2 := by linarith only [hbas.2.2.1]
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := hbas.2.2.2.2.2.1; exact_mod_cast (show 0 < p.K by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hB.1
  have hlogm_ge : l1 / 2 ≤ log1 (m : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hB.1
    rw [Real.log_rpow hN_pos] at h1
    change Real.log (N : ℝ) / 2 ≤ Real.log (m : ℝ); linarith only [h1]
  have hlogm_pos : 0 < log1 (m : ℝ) := by linarith only [hlogm_ge, hl1_pos]
  have hlogm_le : log1 (m : ℝ) ≤ l1 := Real.log_le_log hm_pos hB.2.1
  have hlog2m_le : log2 (m : ℝ) ≤ l2 := Real.log_le_log hlogm_pos hlogm_le
  have hlog2m_nn : 0 ≤ log2 (m : ℝ) := by
    apply Real.log_nonneg; change (1 : ℝ) ≤ log1 (m : ℝ); linarith only [hlogm_ge, hbas.2.1]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (m : ℝ) * log2 (m : ℝ) / log1 (m : ℝ)
      ≤ (4 * (N : ℝ) / (p.K : ℝ)) * l2 / (l1 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul hB.2.2 hlog2m_le hlog2m_nn (by positivity))
          (by linarith only [hl1_pos]) hlogm_ge
    _ = 8 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by field_simp [hK_pos.ne', hl1_pos.ne']; ring

/-! ## Section 3: Initialization Machines (`tmComputeSieveParams`, `tmBatchPrimeCount`, `tmGenHigherPowerTriples`) -/

/-- `tmComputeSieveParams M N` runs in `O(N / (log₁ N)^2)` time and space. -/
theorem thm1_computeParams_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmComputeSieveParams M).timeOf N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmComputeSieveParams M).spaceOf N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Ct, hCt⟩ := tmComputeSieveParams_timeOf_le M
  obtain ⟨Cs, hCs⟩ := tmComputeSieveParams_spaceOf_le M
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
  have hBoth : ∀ᶠ N : ℕ in atTop,
      ((tmComputeSieveParams M).timeOf N : ℝ) ≤ 10 ^ 12 * ((Ct : ℝ) + 1) * Cm * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
      ((tmComputeSieveParams M).spaceOf N : ℝ) ≤ 10 ^ 10 * ((Cs : ℝ) + 1) * Cm * Mp * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    filter_upwards [eventually_thm1Params_basic, eventually_log1_pow_le_rpow14 100 (by decide)] with N hbas h100
    set l1 := log1 (N : ℝ)
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    set L := (natEnc N).length + 1
    have hL_le : (L : ℝ) ≤ 4 * l1 := by
      have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := N) (by omega)
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by rw [div_le_iff₀ (by linarith only [hlog2])]; nlinarith only [hlog2, hl1_pos]
      have h1 : ((natEnc N).length : ℝ) ≤ 2 * l1 + 1 := by
        change ((encodingNatBool.encode N).length : ℝ) ≤ 2 * Real.log (N : ℝ) + 1
        change Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) at hdiv
        linarith only [hlen, hdiv]
      dsimp only [L]; push_cast; linarith only [h1, hl1]
    have hM5k : (mulTimeBound M (5000 * L) : ℝ) ≤ 10 ^ 5 * Cm * l1 ^ 2 := by
      have h1 := hM_lin (5000 * L)
      have h5 : ((5000 * L : ℕ) : ℝ) + 1 ≤ 21000 * l1 := by push_cast; linarith only [hL_le, hl1]
      have hlog : Real.log (((5000 * L : ℕ) : ℝ) + 2) + 1 ≤ l1 := by
        have ha : ((5000 * L : ℕ) : ℝ) + 2 ≤ 30000 * l1 := by push_cast; linarith only [hL_le, hl1]
        have hlg := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) ha
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hlg
        have h30k : Real.log 30000 ≤ 12 := by
          have : (30000 : ℝ) ≤ Real.exp 12 := by
            have h12 := pow_le_pow_left₀ (by norm_num) (show (2.5 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 12
            rw [← Real.exp_nat_mul] at h12; norm_num at h12; linarith only [h12]
          calc Real.log 30000 ≤ Real.log (Real.exp 12) := Real.log_le_log (by norm_num) this
            _ = 12 := Real.log_exp 12
        have hll : Real.log l1 ≤ l1 / 2 := by
          have := Real.log_le_sub_one_of_pos (show 0 < l1 / 10 by positivity)
          have h10 : Real.log 10 ≤ 4 := by
            have : (10 : ℝ) ≤ Real.exp 4 := by
              have h4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 4
              rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
            calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
              _ = 4 := Real.log_exp 4
          have hmul : Real.log l1 = Real.log 10 + Real.log (l1 / 10) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [this, h10, hmul, hl1]
        linarith only [hlg, h30k, hll, hl1]
      have hlog_nn : 0 ≤ Real.log (((5000 * L : ℕ) : ℝ) + 2) + 1 :=
        add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (5000 * L)])) zero_le_one
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h5 (by linarith only [hCm1] : 0 ≤ Cm)) hlog hlog_nn (by nlinarith only [hCm1, hl1])
      have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
      linarith only [h1, hm, hnn, show Cm * (21000 * l1) * l1 = 21000 * (Cm * l1 ^ 2) by ring,
        show 10 ^ 5 * Cm * l1 ^ 2 = 10 ^ 5 * (Cm * l1 ^ 2) by ring]
    have hl1_poly : ∀ k : ℕ, k ≤ 10 → l1 ^ k ≤ (N : ℝ) / l1 ^ 2 := fun k hk => by
      rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
      have h1 : l1 ^ k * l1 ^ 2 ≤ l1 ^ 100 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hl1]) (by omega)
      have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith only [h1, h100, hN4]
    refine ⟨?_, ?_⟩
    · have ht : ((tmComputeSieveParams M).timeOf N : ℝ) ≤ (Ct : ℝ) * ((L : ℝ) ^ 8 + (L : ℝ) * (mulTimeBound M (5000 * L) : ℝ)) := by
        exact_mod_cast hCt N
      have hL8 : (L : ℝ) ^ 8 ≤ 4 ^ 8 * l1 ^ 8 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 8
        linarith only [this, show (4 * l1) ^ 8 = 4 ^ 8 * l1 ^ 8 by ring]
      have hLM : (L : ℝ) * (mulTimeBound M (5000 * L) : ℝ) ≤ 4 * 10 ^ 5 * Cm * l1 ^ 3 := by
        have hm := mul_le_mul hL_le hM5k (Nat.cast_nonneg _) (by linarith only [hl1])
        linarith only [hm, show 4 * l1 * (10 ^ 5 * Cm * l1 ^ 2) = 4 * 10 ^ 5 * Cm * l1 ^ 3 by ring]
      have hbr : (L : ℝ) ^ 8 + (L : ℝ) * (mulTimeBound M (5000 * L) : ℝ) ≤ 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have ha := mul_le_mul_of_nonneg_left (hl1_poly 8 (by decide)) (by norm_num : (0 : ℝ) ≤ 4 ^ 8)
        have ha' := le_mul_of_one_le_right (show 0 ≤ 4 ^ 8 * ((N : ℝ) / l1 ^ 2) by positivity) hCm1
        have hb := mul_le_mul_of_nonneg_left (hl1_poly 3 (by decide)) (show 0 ≤ 4 * 10 ^ 5 * Cm by linarith only [hCm1])
        have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCm1]) (div_nonneg hN_pos.le (sq_nonneg l1))
        linarith only [hL8, hLM, ha, ha', hb, hnn,
          show 4 ^ 8 * ((N : ℝ) / l1 ^ 2) * Cm = 4 ^ 8 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring,
          show 4 * 10 ^ 5 * Cm * ((N : ℝ) / l1 ^ 2) = 4 * 10 ^ 5 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring,
          show 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
      have hm := mul_le_mul (show (Ct : ℝ) ≤ (Ct : ℝ) + 1 by linarith only) hbr
        (add_nonneg (pow_nonneg (Nat.cast_nonneg _) 8) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      linarith only [ht, hm, show ((Ct : ℝ) + 1) * (10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 2)) = 10 ^ 12 * ((Ct : ℝ) + 1) * Cm * ((N : ℝ) / l1 ^ 2) by ring]
    · have hs : ((tmComputeSieveParams M).spaceOf N : ℝ) ≤ (Cs : ℝ) * ((L : ℝ) ^ 2 + (mulTimeBound M (5000 * L) : ℝ) * (maxPushCount M.tm : ℝ)) := by
        exact_mod_cast hCs N
      have hL2 : (L : ℝ) ^ 2 ≤ 16 * l1 ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 2
        linarith only [this, show (4 * l1) ^ 2 = 16 * l1 ^ 2 by ring]
      have hMmp := mul_le_mul hM5k (le_max_right (1 : ℝ) (maxPushCount M.tm : ℝ)) (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
      have hbr : (L : ℝ) ^ 2 + (mulTimeBound M (5000 * L) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 10 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have ha := mul_le_mul_of_nonneg_left (hl1_poly 2 (by decide)) (by norm_num : (0 : ℝ) ≤ 16)
        have ha' := le_mul_of_one_le_right (show 0 ≤ 16 * ((N : ℝ) / l1 ^ 2) by positivity) (one_le_mul_of_one_le_of_one_le hCm1 hMp1)
        have hb := mul_le_mul_of_nonneg_left (hl1_poly 2 (by decide)) (show 0 ≤ 10 ^ 5 * Cm * Mp by nlinarith only [hCm1, hMp1])
        have hnn : 0 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) := mul_nonneg (mul_nonneg (by linarith only [hCm1]) (by linarith only [hMp1])) (div_nonneg hN_pos.le (sq_nonneg l1))
        linarith only [hL2, hMmp, ha, ha', hb, hnn,
          show 10 ^ 5 * Cm * l1 ^ 2 * Mp = 10 ^ 5 * Cm * Mp * l1 ^ 2 by ring,
          show 16 * ((N : ℝ) / l1 ^ 2) * (Cm * Mp) = 16 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
          show 10 ^ 5 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 5 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
          show 10 ^ 10 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 10 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
      have hm := mul_le_mul (show (Cs : ℝ) ≤ (Cs : ℝ) + 1 by linarith only) hbr
        (add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      linarith only [hs, hm, show ((Cs : ℝ) + 1) * (10 ^ 10 * Cm * Mp * ((N : ℝ) / l1 ^ 2)) = 10 ^ 10 * ((Cs : ℝ) + 1) * Cm * Mp * ((N : ℝ) / l1 ^ 2) by ring]
  refine ⟨IsBigO.of_bound (10 ^ 12 * ((Ct : ℝ) + 1) * Cm) ?_, IsBigO.of_bound (10 ^ 10 * ((Cs : ℝ) + 1) * Cm * Mp) ?_⟩
  · filter_upwards [hBoth, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; exact h.1
  · filter_upwards [hBoth, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; exact h.2

set_option maxHeartbeats 1200000 in
/-- `tmGenHigherPowerTriples M (thm1NPrime p)` runs in `O(N / (log₁ N)^2)` time and space. -/
theorem thm1_higherPower_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmGenHigherPowerTriples M).timeOf (thm1NPrime (computeSieveParams N)) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmGenHigherPowerTriples M).spaceOf (thm1NPrime (computeSieveParams N)) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Chp, hChp⟩ := tmGenHigherPowerTriples_bounds M
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
  have hSub := isBigO_N_rpow_polyLog_div_logSq (α := 7 / 8) (β := 6) (by norm_num)
  have hAll : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ)
      let B := (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6
      ((tmGenHigherPowerTriples M).timeOf (thm1NPrime p) : ℝ) ≤ (10 ^ 6 * ((Chp : ℝ) + 1) * Cm) * B ∧
      ((tmGenHigherPowerTriples M).spaceOf (thm1NPrime p) : ℝ) ≤ (10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp) * B := by
    filter_upwards [eventually_thm1Params_basic] with N hbas
    set p := computeSieveParams N
    set n' := thm1NPrime p
    set l1 := log1 (N : ℝ)
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hn'_hi : (n' : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
    set W := thm1ConvBitN p
    have hW_ge1 : 1 ≤ W := by unfold W thm1ConvBitN; omega
    have hW_le : (W : ℝ) ≤ 4 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hhp := hChp n' W hW_ge1 (by dsimp only [W, thm1ConvBitN, n']; omega)
    have hsqn : (Nat.sqrt n' : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt n'
      have h2 : Real.sqrt (n' : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hn'_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
      have h2le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith only [h1, h2, h2le, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)]
    have hqrtn : (Nat.sqrt (Nat.sqrt n') : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := natSqrt_cast_le_realSqrt (Nat.sqrt n')
      have h2 : Real.sqrt (Nat.sqrt n' : ℝ) ≤ Real.sqrt (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := Real.sqrt_le_sqrt hsqn
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at h2
      have h2le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hmul : (1 : ℝ) / 2 * ((1 : ℝ) / 2) = 1 / 4 := by norm_num
      rw [hmul] at h2
      nlinarith only [h1, h2, h2le, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)]
    have hN2_le : (Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8 ≤ 5 * l1 := by
      have h1 : Nat.log 2 (Nat.log 2 (n' + 2) + 2) ≤ Nat.log 2 (n' + 2) + 2 := Nat.log_le_self _ _
      have h2 : (Nat.log 2 (n' + 2) : ℝ) ≤ 2 * Real.log ((n' : ℝ) + 3) := by
        have hlg := natLog2_le_two_mul_log_add (x := n' + 1)
        have hcast : ((n' + 1 : ℕ) : ℝ) + 2 = (n' : ℝ) + 3 := by push_cast; ring
        rw [hcast] at hlg; exact hlg
      have h3 : Real.log ((n' : ℝ) + 3) ≤ 2 * l1 := by
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hlt : (n' : ℝ) + 3 ≤ (N : ℝ) ^ 2 := by nlinarith only [hn'_hi, hN1000]
        have hlog := Real.log_le_log (by positivity) hlt
        rw [Real.log_pow] at hlog; push_cast at hlog; change Real.log ((n' : ℝ) + 3) ≤ 2 * Real.log (N : ℝ); linarith only [hlog]
      have hcast : (Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8 ≤ (Nat.log 2 (n' + 2) : ℝ) + 10 := by
        have : (Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) ≤ (Nat.log 2 (n' + 2) : ℝ) + 2 := by exact_mod_cast h1
        linarith only [this]
      linarith only [h2, h3, hcast, hl1]
    have hMul8W : (mulTimeBound M (8 * W) : ℝ) ≤ 100 * Cm * l1 ^ 2 := by
      have h1 := hM_lin (8 * W)
      have h8 : ((8 * W : ℕ) : ℝ) + 1 ≤ 40 * l1 := by push_cast; linarith only [hW_le, hl1]
      have hlog : Real.log (((8 * W : ℕ) : ℝ) + 2) + 1 ≤ l1 := by
        have ha : ((8 * W : ℕ) : ℝ) + 2 ≤ 50 * l1 := by push_cast; linarith only [hW_le, hl1]
        have hlg := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) ha
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hlg
        have h50 : Real.log 50 ≤ 6 := by
          have : (50 : ℝ) ≤ Real.exp 6 := by
            have h6 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 6
            rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith only [h6]
          calc Real.log 50 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) this
            _ = 6 := Real.log_exp 6
        have hll : Real.log l1 ≤ l1 / 2 := by
          have := Real.log_le_sub_one_of_pos (show 0 < l1 / 10 by positivity)
          have h10 : Real.log 10 ≤ 4 := by
            have : (10 : ℝ) ≤ Real.exp 4 := by
              have h4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 4
              rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
            calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
              _ = 4 := Real.log_exp 4
          have hmul : Real.log l1 = Real.log 10 + Real.log (l1 / 10) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [this, h10, hmul, hl1]
        linarith only [hlg, h50, hll, hl1]
      have hlog_nn : 0 ≤ Real.log (((8 * W : ℕ) : ℝ) + 2) + 1 :=
        add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (8 * W)])) zero_le_one
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h8 (by linarith only [hCm1] : 0 ≤ Cm)) hlog hlog_nn (by nlinarith only [hCm1, hl1])
      have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
      linarith only [h1, hm, hnn, show Cm * (40 * l1) * l1 = 40 * (Cm * l1 ^ 2) by ring,
        show 100 * Cm * l1 ^ 2 = 100 * (Cm * l1 ^ 2) by ring]
    have hN12_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hpow_le : ∀ a : ℝ, a ≤ 7 / 8 → (N : ℝ) ^ a ≤ (N : ℝ) ^ ((7 : ℝ) / 8) := fun a ha =>
      Real.rpow_le_rpow_of_exponent_le hN1 ha
    have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
    have hW2_le : (W : ℝ) ^ 2 ≤ 16 * l1 ^ 2 := by nlinarith only [hW_le, hW_nn, hl1]
    have hChp_le : (Chp : ℝ) ≤ (Chp : ℝ) + 1 := by linarith only
    refine ⟨?_, ?_⟩
    · have hcast : ((tmGenHigherPowerTriples M).timeOf n' : ℝ) ≤
          (Chp : ℝ) * (((Nat.sqrt n' : ℝ) + 1) * (((Nat.sqrt (Nat.sqrt n') : ℝ) + 1) * (W : ℝ) ^ 2 +
            ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8)) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
            ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2)) := by
        have h := Nat.cast_le (α := ℝ).mpr hhp.1; push_cast at h; exact h
      have h1 : (Nat.sqrt n' : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsqn, hN12_ge1]
      have h2 : ((Nat.sqrt (Nat.sqrt n') : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 48 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 := by
        have hm := mul_le_mul (show (Nat.sqrt (Nat.sqrt n') : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) by linarith only [hqrtn, hN14_ge1])
          hW2_le (sq_nonneg _) (by positivity)
        linarith only [hm, show 3 * (N : ℝ) ^ ((1 : ℝ) / 4) * (16 * l1 ^ 2) = 48 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 by ring]
      have h3 : ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8)) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) ≤ 1200 * Cm * l1 ^ 3 := by
        have hm := mul_le_mul (show (W : ℝ) + ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) ≤ 10 * l1 by linarith only [hW_le, hN2_le, hl1])
          (show (mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2 ≤ 120 * Cm * l1 ^ 2 by nlinarith only [hMul8W, hW2_le, hCm1, hl1])
          (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by linarith only [hl1])
        linarith only [hm, show 10 * l1 * (120 * Cm * l1 ^ 2) = 1200 * Cm * l1 ^ 3 by ring]
      have h4 : ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2 ≤ 80 * l1 ^ 3 := by
        have hm := mul_le_mul hN2_le hW2_le (sq_nonneg _) (by linarith only [hl1])
        linarith only [hm, show 5 * l1 * (16 * l1 ^ 2) = 80 * l1 ^ 3 by ring]
      have hbr : ((Nat.sqrt (Nat.sqrt n') : ℝ) + 1) * (W : ℝ) ^ 2 +
          ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8)) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
          ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2 ≤ 1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
        have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
        have hN14_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hN_pos.le _
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
        have ht1 : 48 * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ 48 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
          have ha := mul_le_mul_of_nonneg_left hl23 hN14_nn
          have hb := le_mul_of_one_le_left (mul_nonneg hN14_nn hl3_nn) hCm1
          linarith only [ha, hb, show Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 by ring]
        have ht2 : (1200 * Cm + 80) * l1 ^ 3 ≤ 1280 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := by
          have ha := mul_le_mul_of_nonneg_right hN14_ge1 hl3_nn
          have hb := mul_le_mul_of_nonneg_right (show 1200 * Cm + 80 ≤ 1280 * Cm by linarith only [hCm1]) hl3_nn
          have hc := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1280 * Cm by linarith only [hCm1])
          linarith only [hb, hc, show 1280 * Cm * (1 * l1 ^ 3) = 1280 * Cm * l1 ^ 3 by ring,
            show 1280 * Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) = 1280 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 by ring]
        have hnn : 0 ≤ Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 := mul_nonneg (mul_nonneg (by linarith only [hCm1]) hN14_nn) hl3_nn
        linarith only [h2, h3, h4, ht1, ht2, hnn]
      have hbr_nn : 0 ≤ ((Nat.sqrt (Nat.sqrt n') : ℝ) + 1) * (W : ℝ) ^ 2 +
          ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8)) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
          ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2 :=
        add_nonneg (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (sq_nonneg _))
          (mul_nonneg (add_nonneg hW_nn (add_nonneg (Nat.cast_nonneg _) (by norm_num))) (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))
          (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (sq_nonneg _))
      have hprod := mul_le_mul h1 hbr hbr_nn (by positivity)
      have hrew : 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3) =
          4200 * Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) := by
        have hadd : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hN_pos]; norm_num
        calc 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (1400 * Cm * (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3)
            = 4200 * Cm * (((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) * l1 ^ 3) := by ring
          _ = 4200 * Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) := by rw [hadd]
      have h34_78 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        mul_le_mul (hpow_le (3 / 4) (by norm_num)) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)) (pow_nonneg hl1_pos.le 3) (Real.rpow_nonneg hN_pos.le _)
      have hinner : ((Nat.sqrt n' : ℝ) + 1) * (((Nat.sqrt (Nat.sqrt n') : ℝ) + 1) * (W : ℝ) ^ 2 +
          ((W : ℝ) + ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8)) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ^ 2) +
          ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) ^ 2) ≤ 4200 * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) :=
        le_trans hprod (by rw [hrew]; exact mul_le_mul_of_nonneg_left h34_78 (by linarith only [hCm1]))
      have hm := mul_le_mul hChp_le hinner (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hbr_nn) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      have hnn : 0 ≤ ((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by positivity
      linarith only [hcast, hm, hnn,
        show ((Chp : ℝ) + 1) * (4200 * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) = 4200 * (((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) by ring,
        show 10 ^ 6 * ((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) = 10 ^ 6 * (((Chp : ℝ) + 1) * Cm * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) by ring]
    · have hcast : ((tmGenHigherPowerTriples M).spaceOf n' : ℝ) ≤
          (Chp : ℝ) * (((Nat.sqrt n' : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) +
            (W : ℝ) ^ 2 + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr hhp.2.1; push_cast at h; exact h
      have h1 : ((Nat.sqrt n' : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) ≤ 60 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 := by
        have ha : (Nat.sqrt n' : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hsqn, hN12_ge1]
        have hab := mul_le_mul ha hN2_le (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        have hb := mul_le_mul hab hW_le (Nat.cast_nonneg W) (by positivity)
        linarith only [hb, show 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (5 * l1) * (4 * l1) = 60 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 by ring]
      have h3 : (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 100 * Cm * Mp * l1 ^ 2 := by
        have hm := mul_le_mul hMul8W (le_max_right (1 : ℝ) (maxPushCount M.tm : ℝ)) (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
        linarith only [hm, show 100 * Cm * l1 ^ 2 * Mp = 100 * Cm * Mp * l1 ^ 2 by ring]
      have h12_78 : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ^ 2 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        mul_le_mul (hpow_le (1 / 2) (by norm_num)) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide)) (sq_nonneg l1) (Real.rpow_nonneg hN_pos.le _)
      have hl2_78 : l1 ^ 2 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 :=
        le_trans (le_mul_of_one_le_left (sq_nonneg l1) hN12_ge1) h12_78
      have hCM1 : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
      have hBnn : 0 ≤ (N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6 := by positivity
      have hbr : ((Nat.sqrt n' : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) +
          (W : ℝ) ^ 2 + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 200 * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by
        have ha := le_mul_of_one_le_left hBnn hCM1
        have hb := mul_le_mul_of_nonneg_left hl2_78 (show 0 ≤ 100 * Cm * Mp by linarith only [hCM1])
        have hnn : 0 ≤ Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := mul_nonneg (by linarith only [hCM1]) hBnn
        linarith only [h1, hW2_le, h3, h12_78, hl2_78, ha, hb, hnn]
      have hbr_nn : 0 ≤ ((Nat.sqrt n' : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 (n' + 2) + 2) : ℝ) + 8) * (W : ℝ) +
          (W : ℝ) ^ 2 + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) (by norm_num))) hW_nn) (sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hm := mul_le_mul hChp_le hbr hbr_nn (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      have hnn : 0 ≤ ((Chp : ℝ) + 1) * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) := by positivity
      linarith only [hcast, hm, hnn,
        show ((Chp : ℝ) + 1) * (200 * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) = 200 * (((Chp : ℝ) + 1) * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) by ring,
        show 10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6) = 10 ^ 6 * (((Chp : ℝ) + 1) * Cm * Mp * ((N : ℝ) ^ ((7 : ℝ) / 8) * l1 ^ 6)) by ring]
  refine ⟨IsBigO.trans (IsBigO.of_bound (10 ^ 6 * ((Chp : ℝ) + 1) * Cm) ?_) hSub,
    IsBigO.trans (IsBigO.of_bound (10 ^ 6 * ((Chp : ℝ) + 1) * Cm * Mp) ?_) hSub⟩
  · filter_upwards [hAll, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h.1
  · filter_upwards [hAll, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h.2

set_option maxHeartbeats 1600000 in
/-- `tmBatchPrimeCount M (thm1NPrime p, (p.W2, thm1BatchT p))` runs in `O(N / (log₁ N)^2)` time and space. -/
theorem thm1_batchPrimeCount_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ =>
      let p := computeSieveParams N
      ((tmBatchPrimeCount M).timeOf (thm1NPrime p, (p.W2, thm1BatchT p)) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ =>
      let p := computeSieveParams N
      ((tmBatchPrimeCount M).spaceOf (thm1NPrime p, (p.W2, thm1BatchT p)) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := max 1 (maxPushCount M.tm : ℝ)
  have hMp1 : (1 : ℝ) ≤ Mp := le_max_left _ _
  have hBoth : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      ((tmBatchPrimeCount M).timeOf (thm1NPrime p, (p.W2, thm1BatchT p)) : ℝ) ≤
        10 ^ 58 * Cm * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
      ((tmBatchPrimeCount M).spaceOf (thm1NPrime p, (p.W2, thm1BatchT p)) : ℝ) ≤
        10 ^ 52 * Cm * Mp * ((N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    filter_upwards [eventually_thm1Params_basic, eventually_log1_pow_le_rpow14 150 (by decide)] with N hbas h150
    set p := computeSieveParams N
    set n' := thm1NPrime p
    set l1 := log1 (N : ℝ)
    set T := thm1BatchT p
    have hN : 1000 ≤ N := hbas.1
    have hl1 : 20000 ≤ l1 := hbas.2.1
    have hguard : thm1FastGuard N p = true := hbas.2.2.2.2.1
    have hn'_lo : (N : ℝ) < (n' : ℝ) := hbas.2.2.2.2.2.2.2.2.1
    have hn'_hi : (n' : ℝ) ≤ 2 * (N : ℝ) := hbas.2.2.2.2.2.2.2.2.2.1
    have hN1_lo : l1 / 2 ≤ (p.N1hat : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hN1_hi : (p.N1hat : ℝ) ≤ 2 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW2_lo : l1 ^ (2 * cParam + 11) ≤ (p.W2 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbitN_hi : (thm1ConvBitN p : ℝ) ≤ 4 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdivW2 : (p.W2.divisors.card : ℝ) ≤ l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hl1_pos : 0 < l1 := by linarith only [hl1]
    have hpre := thm1FastGuard_implies_batch_preconds N p hguard
    have hcost := tmBatchPrimeCount_cost M (n', (p.W2, T)) hpre.1 hpre.2.1 hpre.2.2.1
      hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2
    set L := (natEnc n').length + 1
    set z₀ := Nat.sqrt n'
    set Δ₀ := disagreementRadius n' L T
    set J := n' / p.W2
    set D := logApprox L T n'
    set M₀ := countingPrimeBase n' D L
    set W := L + 10
    set Wbig := 12 * W
    set K := D + 1 + (z₀ + 1) * W
    set Np := 2 * (D + 1) + 1
    set B := 24 * Wbig
    set span := 2 * Δ₀ + 1
    set Sq := Nat.sqrt (2 * n') + 1
    set D_E := 2 * span * p.W2.divisors.card * (Sq + J * (Nat.log 2 Sq + 1))
    set N_all := D_E + D + z₀ + J + 1
    have hL_le : (L : ℝ) ≤ 4 * l1 := hbitN_hi
    have hW_le : (W : ℝ) ≤ 5 * l1 := by dsimp only [W]; push_cast; linarith only [hL_le, hl1]
    have hWbig_le : (Wbig : ℝ) ≤ 60 * l1 := by dsimp only [Wbig]; push_cast; linarith only [hW_le]
    have hB_le : (B : ℝ) ≤ 1500 * l1 := by dsimp only [B]; push_cast; linarith only [hWbig_le]
    have hN12_div : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / l1 ^ 150 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 150)]
      have hm := mul_le_mul_of_nonneg_left h150 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
      rw [← Real.rpow_add hN_pos] at hm
      have h34 : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith only [hm, h34]
    have hN34_div : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / l1 ^ 150 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 150)]
      have hm := mul_le_mul_of_nonneg_left h150 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      rw [← Real.rpow_add hN_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at hm
      exact hm
    have h1_div : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 150 := le_trans (Real.one_le_rpow hN1 (by norm_num)) hN12_div
    have hdiv_mono : ∀ a b : ℕ, a ≤ b → (N : ℝ) / l1 ^ b ≤ (N : ℝ) / l1 ^ a := fun a b hab =>
      div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos a) (pow_le_pow_right₀ (by linarith only [hl1]) hab)
    have hsh_lo : (l1 / 2) ^ 60 ≤ ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) := by
      have hlt : p.N1hat < 2 ^ (natEnc p.N1hat).length := TapeSubroutines.lt_two_pow_natEnc_length p.N1hat
      have hpow : p.N1hat ^ 60 ≤ 2 ^ (60 * (natEnc p.N1hat).length) := by
        rw [mul_comm 60, pow_mul]; exact Nat.pow_le_pow_left hlt.le 60
      exact le_trans (pow_le_pow_left₀ (by linarith only [hl1]) hN1_lo 60) (by exact_mod_cast hpow)
    have hsh_hi : ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ (4 * l1) ^ 60 := by
      have hN1_ge1 : 1 ≤ p.N1hat := ((thm1FastGuard_eq_true_iff N p).mp hguard).2.2.2.2.2.2.1
      have hb := encodeNatBool_length_bounds hN1_ge1
      have hb1 : 1 ≤ (natEnc p.N1hat).length := hb.1
      have hb2 : 2 ^ ((natEnc p.N1hat).length - 1) ≤ p.N1hat := hb.2.1
      have h2le : 2 ^ (natEnc p.N1hat).length ≤ 2 * p.N1hat := by
        have hrew : 2 ^ (natEnc p.N1hat).length = 2 * 2 ^ ((natEnc p.N1hat).length - 1) := by
          conv_lhs => rw [show (natEnc p.N1hat).length = ((natEnc p.N1hat).length - 1) + 1 by omega, pow_succ, mul_comm]
        omega
      have hpow : 2 ^ (60 * (natEnc p.N1hat).length) ≤ (2 * p.N1hat) ^ 60 := by
        rw [mul_comm 60, pow_mul]; exact Nat.pow_le_pow_left h2le 60
      have hcast : ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ (2 * (p.N1hat : ℝ)) ^ 60 := by
        have h := (Nat.cast_le (α := ℝ)).mpr hpow
        rw [Nat.cast_pow (2 * p.N1hat) 60, Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      exact le_trans hcast (pow_le_pow_left₀ (by positivity) (by linarith only [hN1_hi]) 60)
    have hT_hi : (T : ℝ) ≤ 4 * (N : ℝ) / (l1 / 2) ^ 60 := by
      have hT_le : T ≤ max (2 * L + 4) (n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1) := Nat.min_le_right _ _
      have hdiv_le : ((n' / 2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ (n' : ℝ) / ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n' _
      have h1 : (n' : ℝ) / ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (l1 / 2) ^ 60 :=
        le_trans (div_le_div_of_nonneg_right hn'_hi (by positivity)) (div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_lo)
      have hL_tiny : (2 * (L : ℝ) + 4) ≤ (N : ℝ) / (l1 / 2) ^ 60 := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : (l1 / 2) ^ 60 ≤ l1 ^ 60 := pow_le_pow_left₀ (by positivity) (by linarith only [hl1]) 60
        have h2' : 2 * (L : ℝ) + 4 ≤ l1 ^ 2 := by nlinarith only [hL_le, hl1]
        have h3' : l1 ^ 62 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        have h4' : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        calc (2 * (L : ℝ) + 4) * (l1 / 2) ^ 60 ≤ l1 ^ 2 * l1 ^ 60 := mul_le_mul h2' h1' (by positivity) (by positivity)
          _ = l1 ^ 62 := by ring
          _ ≤ (N : ℝ) := le_trans (le_trans h3' h150) h4'
      have h1le : (1 : ℝ) ≤ (N : ℝ) / (l1 / 2) ^ 60 := by linarith only [hL_tiny, Nat.cast_nonneg (α := ℝ) L]
      have hT_R : (T : ℝ) ≤ max (2 * (L : ℝ) + 4) (((n' / 2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) + 1) := by
        have h : (T : ℝ) ≤ ((max (2 * L + 4) (n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hT_le
        push_cast [Nat.cast_max] at h; exact h
      exact le_trans hT_R (max_le (by linarith only [hL_tiny, h1le, show 4 * (N : ℝ) / (l1 / 2) ^ 60 = 4 * ((N : ℝ) / (l1 / 2) ^ 60) by ring])
        (by linarith only [hdiv_le, h1, h1le, show 2 * (N : ℝ) / (l1 / 2) ^ 60 = 2 * ((N : ℝ) / (l1 / 2) ^ 60) by ring,
          show 4 * (N : ℝ) / (l1 / 2) ^ 60 = 4 * ((N : ℝ) / (l1 / 2) ^ 60) by ring]))
    have hT_lo : (N : ℝ) / (4 * l1) ^ 60 ≤ (T : ℝ) := by
      have hdiv_ge : (N : ℝ) / (4 * l1) ^ 60 ≤ ((n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1 : ℕ) : ℝ) := by
        have hnat : n' ≤ (n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1) * 2 ^ (60 * (natEnc p.N1hat).length) := by
          have hsh_pos : 0 < 2 ^ (60 * (natEnc p.N1hat).length) := Nat.one_le_two_pow
          have hmod := Nat.div_add_mod n' (2 ^ (60 * (natEnc p.N1hat).length))
          have hlt := Nat.mod_lt n' hsh_pos
          rw [Nat.add_mul, Nat.one_mul, mul_comm (n' / _)]; omega
        have hcast : (n' : ℝ) ≤ ((n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1 : ℕ) : ℝ) * ((2 ^ (60 * (natEnc p.N1hat).length) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hsh_hi (Nat.cast_nonneg (α := ℝ) (n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1))
        linarith only [hn'_lo, hcast, h1]
      have hle_n : (N : ℝ) / (4 * l1) ^ 60 ≤ (n' : ℝ) :=
        le_trans (div_le_self hN_pos.le (one_le_pow₀ (by linarith only [hl1]))) hn'_lo.le
      have hT_ge : min (n' : ℝ) ((n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
        have h : min n' (n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1) ≤ T := by
          unfold T thm1BatchT; exact min_le_min_left n' (le_max_right _ _)
        have hc : ((min n' (n' / 2 ^ (60 * (natEnc p.N1hat).length) + 1) : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr h
        rwa [Nat.cast_min] at hc
      exact le_trans (le_min hle_n hdiv_ge) hT_ge
    have hD_simp : (D : ℝ) ≤ 10 ^ 20 * (N : ℝ) / l1 ^ 59 := by
      have h1 := logApprox_le_T_mul_log2_succ L T n'
      have hlog : (Nat.log 2 n' + 1 : ℝ) ≤ 4 * l1 := by
        have hle : Nat.log 2 n' + 1 ≤ L := by
          have hpow : 2 ^ Nat.log 2 n' ≤ n' := Nat.pow_log_le_self 2 (by have := hpre.1; omega)
          have hlt := TapeSubroutines.lt_two_pow_natEnc_length n'
          have hlt2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpow hlt)
          dsimp only [L]; omega
        exact le_trans (by exact_mod_cast hle) hL_le
      have hcast : (D : ℝ) ≤ (T : ℝ) * ((Nat.log 2 n' : ℝ) + 1) := by
        have h : (D : ℝ) ≤ ((T * (Nat.log 2 n' + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1; push_cast at h; exact h
      have h2 := le_trans hcast (mul_le_mul hT_hi hlog (by positivity) (by positivity))
      have hrew : 4 * (N : ℝ) / (l1 / 2) ^ 60 * (4 * l1) = (16 * 2 ^ 60) * ((N : ℝ) / l1 ^ 59) := by field_simp [hl1_pos.ne']; ring
      rw [hrew] at h2
      have h260 : (16 : ℝ) * 2 ^ 60 ≤ 10 ^ 20 := by norm_num
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
      linarith only [h2, mul_le_mul_of_nonneg_right h260 hnn, show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
    have hspan_le : (span : ℝ) ≤ 3 * 10 ^ 38 * l1 ^ 61 := by
      have hdef : Δ₀ = (6 * n' * (L + 1)) / T + 2 := rfl
      have hdiv : (((6 * n' * (L + 1)) / T : ℕ) : ℝ) ≤ (6 * (n' : ℝ) * ((L : ℝ) + 1)) / (T : ℝ) := by
        have hTpos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_lo
        rw [le_div_iff₀ hTpos]
        have h : (((6 * n' * (L + 1)) / T : ℕ) : ℝ) * (T : ℝ) ≤ ((6 * n' * (L + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ _
        push_cast at h; exact h
      have hnum : 6 * (n' : ℝ) * ((L : ℝ) + 1) ≤ 60 * (N : ℝ) * l1 := by nlinarith only [hn'_hi, hL_le, hl1, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) n', hN_pos]
      have h1 := le_trans hdiv (div_le_div₀ (by positivity) hnum (by positivity) hT_lo)
      have h2 : (60 * (N : ℝ) * l1) / ((N : ℝ) / (4 * l1) ^ 60) = 60 * 4 ^ 60 * l1 ^ 61 := by field_simp [hN_pos.ne', hl1_pos.ne']
      have h3 : (60 : ℝ) * 4 ^ 60 + 2 ≤ 10 ^ 38 := by norm_num
      have hl61 : (1 : ℝ) ≤ l1 ^ 61 := one_le_pow₀ (by linarith only [hl1])
      have hΔR : (Δ₀ : ℝ) = (((6 * n' * (L + 1)) / T : ℕ) : ℝ) + 2 := by rw [hdef]; push_cast; ring
      have hsp : (span : ℝ) = 2 * (Δ₀ : ℝ) + 1 := by dsimp only [span]; push_cast; ring
      nlinarith only [h1, h2, h3, hΔR, hsp, hl61]
    have hJ_91 : (J : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 := by
      have hW2_pos : 0 < (p.W2 : ℝ) := lt_of_lt_of_le (by positivity) hW2_lo
      have hdiv : (J : ℝ) ≤ (n' : ℝ) / (p.W2 : ℝ) := by rw [le_div_iff₀ hW2_pos]; exact_mod_cast Nat.div_mul_le_self n' p.W2
      exact le_trans (le_trans hdiv (div_le_div₀ (by positivity) hn'_hi (by positivity) hW2_lo))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [hl1]) (by dsimp only [cParam]; decide)))
    have hz0_le : (z₀ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt n'
      have h2 := Real.sqrt_le_sqrt hn'_hi
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith only [h1, h2, hsq2, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)]
    have hSq_le : (Sq : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt (2 * n')
      have h2 := Real.sqrt_le_sqrt (show ((2 * n' : ℕ) : ℝ) ≤ 4 * (N : ℝ) by push_cast; linarith only [hn'_hi])
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow (N : ℝ)] at h2
      have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
      dsimp only [Sq]; push_cast; linarith only [h1, h2, hN12]
    have hD_E_le : (D_E : ℝ) ≤ 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
      have hlogSq : (Nat.log 2 Sq + 1 : ℝ) ≤ 5 * l1 := by
        have h1 := natLog2_le_two_mul_log_add (x := Sq)
        have hlt : (Sq : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
          have hN12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith only [hSq_le, hN12, hN1000]
        have hlg := Real.log_le_log (by positivity) hlt
        rw [Real.log_pow] at hlg; push_cast at hlg; change Real.log ((Sq : ℝ) + 2) ≤ 2 * l1 at hlg
        have h3 : (Nat.log 2 Sq : ℝ) ≤ (Nat.log 2 (Sq + 1) : ℝ) := Nat.cast_le.mpr (Nat.log_mono_right (Nat.le_succ _))
        linarith only [h1, hlg, h3, hl1]
      have hinner : (Sq : ℝ) + (J : ℝ) * ((Nat.log 2 Sq : ℝ) + 1) ≤ 13 * ((N : ℝ) / l1 ^ 90) := by
        have h1 : (Sq : ℝ) ≤ 3 * ((N : ℝ) / l1 ^ 90) := le_trans (by linarith only [hSq_le, hN12_div]) (mul_le_mul_of_nonneg_left (hdiv_mono 90 150 (by decide)) (by norm_num))
        have h2 : (J : ℝ) * ((Nat.log 2 Sq : ℝ) + 1) ≤ 10 * ((N : ℝ) / l1 ^ 90) := by
          have ha := mul_le_mul hJ_91 hlogSq (by positivity) (by positivity)
          have hb : 2 * (N : ℝ) / l1 ^ 91 * (5 * l1) = 10 * ((N : ℝ) / l1 ^ 90) := by field_simp [hl1_pos.ne']; ring
          linarith only [ha, hb]
        linarith only [h1, h2]
      have hprod : 2 * (span : ℝ) * (p.W2.divisors.card : ℝ) ≤ 6 * 10 ^ 38 * l1 ^ 62 := by
        have hm := mul_le_mul (show 2 * (span : ℝ) ≤ 6 * 10 ^ 38 * l1 ^ 61 by linarith only [hspan_le]) hdivW2 (Nat.cast_nonneg _) (by positivity)
        linarith only [hm, show 6 * 10 ^ 38 * l1 ^ 61 * l1 = 6 * 10 ^ 38 * l1 ^ 62 by ring]
      have htot := mul_le_mul hprod hinner (by positivity) (by positivity)
      have hrew : 6 * 10 ^ 38 * l1 ^ 62 * (13 * ((N : ℝ) / l1 ^ 90)) = 78 * 10 ^ 38 * ((N : ℝ) / l1 ^ 28) := by field_simp [hl1_pos.ne']; ring
      have hcast : (D_E : ℝ) = 2 * (span : ℝ) * (p.W2.divisors.card : ℝ) * ((Sq : ℝ) + (J : ℝ) * ((Nat.log 2 Sq : ℝ) + 1)) := by dsimp only [D_E]; push_cast; ring
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
      linarith only [hcast, htot, hrew, hnn]
    have hM0_le : (M₀ : ℝ) ≤ 10 ^ 21 * ((N : ℝ) / l1 ^ 59) := by
      have h1_59 := le_trans h1_div (hdiv_mono 59 150 (by decide))
      have h1 : 2 * ((D : ℝ) + 1) ≤ 10 ^ 21 * ((N : ℝ) / l1 ^ 59) := by
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
        linarith only [hD_simp, h1_59, hnn, show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
      have h2 : ((Nat.sqrt (8 * n' * L) + 2 : ℕ) : ℝ) ≤ 10 ^ 21 * ((N : ℝ) / l1 ^ 59) := by
        have ha := natSqrt_cast_le_realSqrt (8 * n' * L)
        have hb : ((8 * n' * L : ℕ) : ℝ) ≤ 64 * (N : ℝ) * l1 := by push_cast; nlinarith only [hn'_hi, hL_le, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) n', hl1, hN_pos]
        have hc : Real.sqrt ((8 * n' * L : ℕ) : ℝ) ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
          calc Real.sqrt ((8 * n' * L : ℕ) : ℝ) ≤ Real.sqrt (64 * (N : ℝ) * l1) := Real.sqrt_le_sqrt hb
            _ = 8 * Real.sqrt (N : ℝ) * Real.sqrt l1 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 64 = 8 by norm_num]
            _ ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 := by
                rw [Real.sqrt_eq_rpow (N : ℝ)]
                have hsq1 : Real.sqrt l1 ≤ l1 := by rw [Real.sqrt_le_left hl1_pos.le]; nlinarith only [hl1]
                nlinarith only [hsq1, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)]
        have hd : 8 * (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ≤ 8 * ((N : ℝ) / l1 ^ 59) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN12_div (by norm_num : (0 : ℝ) ≤ 8)) hl1_pos.le
          have hrew : 8 * ((N : ℝ) / l1 ^ 150) * l1 = 8 * ((N : ℝ) / l1 ^ 149) := by field_simp [hl1_pos.ne']
          have h149 := hdiv_mono 59 149 (by decide)
          linarith only [hm, hrew, h149]
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
        push_cast; linarith only [ha, hc, hd, h1_59, hnn]
      have hcast : (M₀ : ℝ) = max (2 * ((D : ℝ) + 1)) ((Nat.sqrt (8 * n' * L) + 2 : ℕ) : ℝ) := by
        dsimp only [M₀, countingPrimeBase]; rw [Nat.cast_max]; push_cast; ring_nf
      rw [hcast]; exact max_le h1 h2
    have hK_le : (K : ℝ) ≤ 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := by
      have h1_59 := le_trans h1_div (hdiv_mono 59 150 (by decide))
      have ha : ((z₀ : ℝ) + 1) * (W : ℝ) ≤ 15 * ((N : ℝ) / l1 ^ 59) := by
        have h1 : (z₀ : ℝ) + 1 ≤ 3 * ((N : ℝ) / l1 ^ 150) := by linarith only [hz0_le, hN12_div, h1_div]
        have hm := mul_le_mul h1 hW_le (Nat.cast_nonneg W) (by positivity)
        have hrew : 3 * ((N : ℝ) / l1 ^ 150) * (5 * l1) = 15 * ((N : ℝ) / l1 ^ 149) := by field_simp [hl1_pos.ne']; ring
        have h149 := hdiv_mono 59 149 (by decide)
        linarith only [hm, hrew, h149]
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
      dsimp only [K]; push_cast
      linarith only [hD_simp, ha, h1_59, hnn, show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
    have hNp_le : (Np : ℝ) ≤ 3 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := by
      have h1_59 := le_trans h1_div (hdiv_mono 59 150 (by decide))
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
      dsimp only [Np]; push_cast
      linarith only [hD_simp, h1_59, hnn, show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
    have hNall_le : (N_all : ℝ) ≤ 2 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
      have h1_28 := le_trans h1_div (hdiv_mono 28 150 (by decide))
      have hD_28 : (D : ℝ) ≤ 10 ^ 20 * ((N : ℝ) / l1 ^ 28) := by
        have := hdiv_mono 28 59 (by decide)
        linarith only [hD_simp, this, show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
      have hz_28 : (z₀ : ℝ) ≤ 2 * ((N : ℝ) / l1 ^ 28) := by
        have := le_trans hN12_div (hdiv_mono 28 150 (by decide)); linarith only [hz0_le, this]
      have hJ_28 : (J : ℝ) ≤ 2 * ((N : ℝ) / l1 ^ 28) := by
        have := hdiv_mono 28 91 (by decide)
        linarith only [hJ_91, this, show 2 * (N : ℝ) / l1 ^ 91 = 2 * ((N : ℝ) / l1 ^ 91) by ring]
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
      dsimp only [N_all]; push_cast; linarith only [hD_E_le, hD_28, hz_28, hJ_28, h1_28, hnn]
    have hMul_small : ∀ k : ℕ, (k : ℝ) ≤ 3000 * l1 → (mulTimeBound M k : ℝ) ≤ 4000 * Cm * l1 ^ 2 := by
      intro k hk
      have h1 := hM_lin k
      have hlog : Real.log ((k : ℝ) + 2) + 1 ≤ l1 := by
        have ha := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num)) (show (k : ℝ) + 2 ≤ 3002 * l1 by linarith only [hk, hl1])
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at ha
        have h3k : Real.log 3002 ≤ 10 := by
          have : (3002 : ℝ) ≤ Real.exp 10 := by
            have h10 := pow_le_pow_left₀ (by norm_num) (show (2.5 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 10
            rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith only [h10]
          calc Real.log 3002 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
            _ = 10 := Real.log_exp 10
        have hll : Real.log l1 ≤ l1 / 2 := by
          have := Real.log_le_sub_one_of_pos (show 0 < l1 / 10 by positivity)
          have h10 : Real.log 10 ≤ 4 := by
            have : (10 : ℝ) ≤ Real.exp 4 := by
              have h4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]) 4
              rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith only [h4]
            calc Real.log 10 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
              _ = 4 := Real.log_exp 4
          have hmul : Real.log l1 = Real.log 10 + Real.log (l1 / 10) := by
            rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          linarith only [this, h10, hmul, hl1]
        linarith only [ha, h3k, hll, hl1]
      have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) + 1 := add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])) zero_le_one
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (show (k : ℝ) + 1 ≤ 4000 * l1 by linarith only [hk, hl1]) (by linarith only [hCm1] : 0 ≤ Cm)) hlog hlog_nn (by nlinarith only [hCm1, hl1])
      linarith only [h1, hm, show Cm * (4000 * l1) * l1 = 4000 * Cm * l1 ^ 2 by ring]
    have hMul_2NB : (mulTimeBound M (2 * Np * B) : ℝ) ≤ 10 ^ 26 * Cm * ((N : ℝ) / l1 ^ 57) := by
      have harg : ((2 * Np * B : ℕ) : ℝ) ≤ 10 ^ 24 * ((N : ℝ) / l1 ^ 58) := by
        push_cast
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hNp_le (by norm_num : (0 : ℝ) ≤ 2)) hB_le (Nat.cast_nonneg B) (by positivity)
        have hrew : 2 * (3 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59)) * (1500 * l1) = 9 * 10 ^ 23 * ((N : ℝ) / l1 ^ 58) := by field_simp [hl1_pos.ne']; ring
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 58 := by positivity
        linarith only [hm, hrew, hnn]
      have hlog : Real.log (((2 * Np * B : ℕ) : ℝ) + 2) + 1 ≤ 4 * l1 := by
        have ha : (10 ^ 24 : ℝ) ≤ l1 ^ 58 := le_trans (by norm_num : (10 ^ 24 : ℝ) ≤ (20000 : ℝ) ^ 58) (pow_le_pow_left₀ (by norm_num) hl1 58)
        have hb : 10 ^ 24 * ((N : ℝ) / l1 ^ 58) ≤ (N : ℝ) := by
          have : 10 ^ 24 / l1 ^ 58 ≤ 1 := (div_le_one (pow_pos hl1_pos 58)).mpr ha
          nlinarith only [this, hN_pos, show 10 ^ 24 * ((N : ℝ) / l1 ^ 58) = (10 ^ 24 / l1 ^ 58) * (N : ℝ) by ring]
        have hle : ((2 * Np * B : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
          have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith only [harg, hb, hN1000]
        have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) hle
        rw [Real.log_pow, Nat.cast_ofNat] at h2; change Real.log (((2 * Np * B : ℕ) : ℝ) + 2) ≤ 2 * l1 at h2; linarith only [h2, hl1]
      have h1_58 := le_trans h1_div (hdiv_mono 58 150 (by decide))
      have harg1 : ((2 * Np * B : ℕ) : ℝ) + 1 ≤ 2 * 10 ^ 24 * ((N : ℝ) / l1 ^ 58) := by
        have hnn : 0 ≤ (N : ℝ) / l1 ^ 58 := by positivity
        linarith only [harg, h1_58, hnn]
      have hlog_nn : 0 ≤ Real.log (((2 * Np * B : ℕ) : ℝ) + 2) + 1 := add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (2 * Np * B)])) zero_le_one
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left harg1 (by linarith only [hCm1] : 0 ≤ Cm)) hlog hlog_nn (by positivity)
      have hrew : Cm * (2 * 10 ^ 24 * ((N : ℝ) / l1 ^ 58)) * (4 * l1) = 8 * 10 ^ 24 * (Cm * ((N : ℝ) / l1 ^ 57)) := by field_simp [hl1_pos.ne']; ring
      have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 57) := by positivity
      linarith only [hM_lin (2 * Np * B), hm, hrew, hnn, show 10 ^ 26 * Cm * ((N : ℝ) / l1 ^ 57) = 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 57)) by ring]
    have hlogK_le : (Nat.log 2 (K + 1) : ℝ) + 2 ≤ 5 * l1 := by
      have ha : (2 * 10 ^ 20 : ℝ) ≤ l1 ^ 59 := le_trans (by norm_num : (2 * 10 ^ 20 : ℝ) ≤ (20000 : ℝ) ^ 59) (pow_le_pow_left₀ (by norm_num) hl1 59)
      have hb : 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) ≤ (N : ℝ) := by
        have : 2 * 10 ^ 20 / l1 ^ 59 ≤ 1 := (div_le_one (pow_pos hl1_pos 59)).mpr ha
        nlinarith only [this, hN_pos, show 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) = (2 * 10 ^ 20 / l1 ^ 59) * (N : ℝ) by ring]
      have hle : (K : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith only [hK_le, hb, hN1000]
      have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) hle
      rw [Real.log_pow, Nat.cast_ofNat] at h2; change Real.log ((K : ℝ) + 2) ≤ 2 * l1 at h2
      linarith only [natLog2_le_two_mul_log_add (x := K), h2, hl1]
    have hlogNall_le : (Nat.log 2 (3 * N_all + 1) : ℝ) + 2 ≤ 5 * l1 := by
      have ha : (6 * 10 ^ 40 : ℝ) ≤ l1 ^ 28 := le_trans (by norm_num : (6 * 10 ^ 40 : ℝ) ≤ (20000 : ℝ) ^ 28) (pow_le_pow_left₀ (by norm_num) hl1 28)
      have hb : 6 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) ≤ (N : ℝ) := by
        have : 6 * 10 ^ 40 / l1 ^ 28 ≤ 1 := (div_le_one (pow_pos hl1_pos 28)).mpr ha
        nlinarith only [this, hN_pos, show 6 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) = (6 * 10 ^ 40 / l1 ^ 28) * (N : ℝ) by ring]
      have hle : ((3 * N_all : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
        push_cast
        have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith only [hNall_le, hb, hN1000]
      have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)) hle
      rw [Real.log_pow, Nat.cast_ofNat] at h2; change Real.log (((3 * N_all : ℕ) : ℝ) + 2) ≤ 2 * l1 at h2
      linarith only [natLog2_le_two_mul_log_add (x := 3 * N_all), h2, hl1]
    have hM2Wb := hMul_small (2 * Wbig) (by push_cast; linarith only [hWbig_le, hl1])
    have hM10Wb := hMul_small (10 * Wbig + 60) (by push_cast; linarith only [hWbig_le, hl1])
    have hM2B := hMul_small (2 * B) (by push_cast; linarith only [hB_le, hl1])
    have hM200W := hMul_small (200 * W + 400) (by push_cast; linarith only [hW_le, hl1])
    have h1_59 := le_trans h1_div (hdiv_mono 59 150 (by decide))
    have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := div_nonneg hN_pos.le (sq_nonneg l1)
    have hnn2_c : 0 ≤ Cm * ((N : ℝ) / l1 ^ 2) := mul_nonneg (by linarith only [hCm1]) hnn2
    have hnn2_cm : 0 ≤ Cm * Mp * ((N : ℝ) / l1 ^ 2) := mul_nonneg (mul_nonneg (by linarith only [hCm1]) (by linarith only [hMp1])) hnn2
    -- Collapse `((N : ℝ) / l1^a) * l1^b ≤ (N : ℝ) / l1^2` cleanly:
    have hPolyDrop : ∀ (a b : ℕ), b + 2 ≤ a → ((N : ℝ) / l1 ^ a) * l1 ^ b ≤ (N : ℝ) / l1 ^ 2 := fun a b hab => by
      have hr : ((N : ℝ) / l1 ^ a) * l1 ^ b = (N : ℝ) / l1 ^ (a - b) := by
        have : l1 ^ a = l1 ^ (a - b) * l1 ^ b := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [this]; field_simp [(pow_pos hl1_pos b).ne', (pow_pos hl1_pos (a - b)).ne']
      rw [hr]; exact hdiv_mono 2 (a - b) (by omega)
    -- Bound all 5 time terms and 4 space terms cleanly:
    refine ⟨?_, ?_⟩
    · have hTcast : ((tmBatchPrimeCount M).timeOf (n', (p.W2, T)) : ℝ) ≤
          10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 +
          3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) +
          3 * 10 ^ 39 *
            (((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
             ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
             (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) +
             (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ))) +
          2 * 10 ^ 37 * (((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1) * (W : ℝ) ^ 2 *
            ((mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2) +
          10 ^ 18 * ((N_all : ℝ) + 1) * ((Nat.log 2 (3 * N_all + 1) : ℝ) + 2) * (W : ℝ) := by exact_mod_cast hcost.1
      have hT1 : 10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have ha : (z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hz0_le, Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hb : (Nat.sqrt z₀ : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 := natSqrt_cast_le_realSqrt z₀
          have h2 := Real.sqrt_le_sqrt hz0_le
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at h2
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          have h14 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
          have hmul : (1 : ℝ) / 2 * ((1 : ℝ) / 2) = 1 / 4 := by norm_num
          rw [hmul] at h2; nlinarith only [h1, h2, hsq2, h14]
        have hW2 : (W : ℝ) ^ 2 ≤ 25 * l1 ^ 2 := by nlinarith only [hW_le, Nat.cast_nonneg (α := ℝ) W, hl1]
        have hm1 := mul_le_mul ha hb (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by positivity)
        have h34 : 3 * (N : ℝ) ^ ((1 : ℝ) / 2) * (3 * (N : ℝ) ^ ((1 : ℝ) / 4)) = 9 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          have hadd : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hN_pos]; norm_num
          calc _ = 9 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
            _ = 9 * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hadd]
        rw [h34] at hm1
        have hm2 := mul_le_mul hm1 hW2 (sq_nonneg _) (by positivity)
        have hdrop := hPolyDrop 150 2 (by decide)
        have hm3 := mul_le_mul_of_nonneg_right hN34_div (sq_nonneg l1)
        have hCm2 := le_mul_of_one_le_left hnn2 hCm1
        linarith only [hm2, hm3, hdrop, hCm2, hnn2_c,
          show 10 ^ 17 * ((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2 = 10 ^ 17 * (((z₀ : ℝ) + 1) * ((Nat.sqrt z₀ : ℝ) + 1) * (W : ℝ) ^ 2) by ring,
          show 9 * (N : ℝ) ^ ((3 : ℝ) / 4) * (25 * l1 ^ 2) = 225 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
          show 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 25 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
      have hT2 : 3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) ≤ 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have hM1 : (M₀ : ℝ) + 1 ≤ 2 * 10 ^ 21 * ((N : ℝ) / l1 ^ 59) := by
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
          linarith only [hM0_le, h1_59, hnn]
        have hW27 : (Wbig : ℝ) ^ 27 ≤ 60 ^ 27 * l1 ^ 27 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg Wbig) hWbig_le 27
          linarith only [this, show (60 * l1) ^ 27 = 60 ^ 27 * l1 ^ 27 by ring]
        have hMb : (mulTimeBound M (2 * Wbig) : ℝ) + 1 ≤ 5000 * Cm * l1 ^ 2 := by
          have h1 : (1 : ℝ) ≤ Cm * l1 ^ 2 := by nlinarith only [hCm1, hl1]
          linarith only [hM2Wb, h1]
        have hm1 := mul_le_mul hM1 hW27 (pow_nonneg (Nat.cast_nonneg _) 27) (by positivity)
        have hm2 := mul_le_mul hm1 hMb (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by positivity)
        have hbig : (3 * 10 ^ 46 : ℝ) * (2 * 10 ^ 21 * 60 ^ 27 * 5000) ≤ l1 ^ 28 := by
          have hnum : (3 * 10 ^ 46 : ℝ) * (2 * 10 ^ 21 * 60 ^ 27 * 5000) ≤ (20000 : ℝ) ^ 28 := by norm_num
          exact le_trans hnum (pow_le_pow_left₀ (by norm_num) hl1 28)
        have hrew : 3 * 10 ^ 46 * (2 * 10 ^ 21 * ((N : ℝ) / l1 ^ 59) * (60 ^ 27 * l1 ^ 27) * (5000 * Cm * l1 ^ 2)) =
            ((3 * 10 ^ 46 * (2 * 10 ^ 21 * 60 ^ 27 * 5000)) / l1 ^ 28) * (Cm * ((N : ℝ) / l1 ^ 2)) := by field_simp [hl1_pos.ne']
        have hle1 : (3 * 10 ^ 46 * (2 * 10 ^ 21 * 60 ^ 27 * 5000)) / l1 ^ 28 ≤ 1 := (div_le_one (pow_pos hl1_pos 28)).mpr hbig
        have hm3 := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 46)
        rw [hrew] at hm3
        nlinarith only [hm3, hle1, hnn2_c,
          show 3 * 10 ^ 46 * ((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1) =
            3 * 10 ^ 46 * (((M₀ : ℝ) + 1) * (Wbig : ℝ) ^ 27 * ((mulTimeBound M (2 * Wbig) : ℝ) + 1)) by ring,
          show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
      have hT3 : 3 * 10 ^ 39 *
            (((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
             ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) +
             (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) +
             (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ))) ≤
          10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have hWb2 : (Wbig : ℝ) ^ 2 ≤ 3600 * l1 ^ 2 := by nlinarith only [hWbig_le, Nat.cast_nonneg (α := ℝ) Wbig, hl1]
        have hWb3 : (Wbig : ℝ) ^ 3 ≤ 216000 * l1 ^ 3 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg Wbig) hWbig_le 3
          linarith only [this, show (60 * l1) ^ 3 = 216000 * l1 ^ 3 by ring]
        have hB3 : (B : ℝ) ^ 3 ≤ 4 * 10 ^ 9 * l1 ^ 3 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le 3
          have hnn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
          linarith only [this, hnn, show (1500 * l1) ^ 3 = 3.375 * 10 ^ 9 * l1 ^ 3 by ring]
        have hM10W2 : (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2 ≤ 10 ^ 4 * Cm * l1 ^ 2 := by
          have hCm2 := le_mul_of_one_le_left (sq_nonneg l1) hCm1
          linarith only [hM10Wb, hWb2, hCm2]
        have hA : ((D : ℝ) + 1) * (Wbig : ℝ) ^ 3 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) ≤ 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by
          have hD1 : (D : ℝ) + 1 ≤ 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) := by
            have hnn : 0 ≤ (N : ℝ) / l1 ^ 59 := by positivity
            linarith only [hD_simp, h1_59, hnn, show 10 ^ 20 * (N : ℝ) / l1 ^ 59 = 10 ^ 20 * ((N : ℝ) / l1 ^ 59) by ring]
          have hm := mul_le_mul (mul_le_mul hD1 hWb3 (pow_nonneg (Nat.cast_nonneg _) 3) (by positivity)) hM10W2 (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
          have hr : 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) * (216000 * l1 ^ 3) * (10 ^ 4 * Cm * l1 ^ 2) = 4.32 * 10 ^ 29 * (Cm * ((N : ℝ) / l1 ^ 54)) := by field_simp [hl1_pos.ne']; ring
          have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 54) := by positivity
          linarith only [hm, hr, hnn]
        have hBc : ((z₀ : ℝ) + 1) * (Wbig : ℝ) ^ 2 * ((mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 2) ≤ 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by
          have hz1 : (z₀ : ℝ) + 1 ≤ 3 * ((N : ℝ) / l1 ^ 59) := le_trans (by linarith only [hz0_le, hN12_div, h1_div]) (mul_le_mul_of_nonneg_left (hdiv_mono 59 150 (by decide)) (by norm_num))
          have hm := mul_le_mul (mul_le_mul hz1 hWb2 (sq_nonneg _) (by positivity)) hM10W2 (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
          have hr : 3 * ((N : ℝ) / l1 ^ 59) * (3600 * l1 ^ 2) * (10 ^ 4 * Cm * l1 ^ 2) = 1.08 * 10 ^ 8 * (Cm * ((N : ℝ) / l1 ^ 55)) := by field_simp [hl1_pos.ne']; ring
          have h55 := mul_le_mul_of_nonneg_left (hdiv_mono 54 55 (by decide)) (by linarith only [hCm1] : 0 ≤ Cm)
          have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 54) := by positivity
          linarith only [hm, hr, h55, hnn]
        have hCc : (K : ℝ) * ((Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2)) ≤
            10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by
          have h1 := mul_le_mul hWbig_le hM10Wb (Nat.cast_nonneg _) (by linarith only [hl1])
          have h2 := mul_le_mul hWbig_le hlogK_le (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by linarith only [hl1])
          have hCm3 : l1 ^ 3 ≤ Cm * l1 ^ 3 := le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hCm1
          have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1]
          have hbr : (Wbig : ℝ) * (mulTimeBound M (10 * Wbig + 60) : ℝ) + (Wbig : ℝ) ^ 3 + (Wbig : ℝ) * ((Nat.log 2 (K + 1) : ℝ) + 2) ≤ 10 ^ 6 * Cm * l1 ^ 3 := by
            have hnn : 0 ≤ Cm * l1 ^ 3 := by positivity
            linarith only [h1, hWb3, h2, hCm3, hl23, hnn, show 60 * l1 * (4000 * Cm * l1 ^ 2) = 240000 * (Cm * l1 ^ 3) by ring,
              show 60 * l1 * (5 * l1) = 300 * l1 ^ 2 by ring, show 10 ^ 6 * Cm * l1 ^ 3 = 10 ^ 6 * (Cm * l1 ^ 3) by ring]
          have hm := mul_le_mul hK_le hbr (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 3)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) (by positivity)
          have hr : 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) * (10 ^ 6 * Cm * l1 ^ 3) = 2 * 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 56)) := by field_simp [hl1_pos.ne']
          have h56 := mul_le_mul_of_nonneg_left (hdiv_mono 54 56 (by decide)) (by linarith only [hCm1] : 0 ≤ Cm)
          have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 54) := by positivity
          linarith only [hm, hr, h56, hnn]
        have hDc : (Wbig : ℝ) ^ 2 * ((mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ)) ≤
            10 ^ 36 * (Cm * ((N : ℝ) / l1 ^ 54)) := by
          have hBM : (B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3 ≤ 10 ^ 10 * Cm * l1 ^ 3 := by
            have hm := mul_le_mul hB_le hM2B (Nat.cast_nonneg _) (by linarith only [hl1])
            have hCm3 := le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hCm1
            have hnn : 0 ≤ Cm * l1 ^ 3 := by positivity
            linarith only [hm, hB3, hCm3, hnn, show 1500 * l1 * (4000 * Cm * l1 ^ 2) = 6 * 10 ^ 6 * (Cm * l1 ^ 3) by ring,
              show 10 ^ 10 * Cm * l1 ^ 3 = 10 ^ 10 * (Cm * l1 ^ 3) by ring]
          have hNpB : (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) ≤ 3 * 10 ^ 30 * (Cm * ((N : ℝ) / l1 ^ 56)) := by
            have hm := mul_le_mul hNp_le hBM (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 3)) (by positivity)
            have hr : 3 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) * (10 ^ 10 * Cm * l1 ^ 3) = 3 * 10 ^ 30 * (Cm * ((N : ℝ) / l1 ^ 56)) := by field_simp [hl1_pos.ne']
            linarith only [hm, hr]
          have hsum : (mulTimeBound M (2 * Np * B) : ℝ) + (Np : ℝ) * ((B : ℝ) * (mulTimeBound M (2 * B) : ℝ) + (B : ℝ) ^ 3) + 3 * (K : ℝ) ≤
              4 * 10 ^ 30 * (Cm * ((N : ℝ) / l1 ^ 56)) := by
            have ha := mul_le_mul_of_nonneg_left (hdiv_mono 56 57 (by decide)) (show 0 ≤ 10 ^ 26 * Cm by linarith only [hCm1])
            have hb := mul_le_mul_of_nonneg_left (hdiv_mono 56 59 (by decide)) (show 0 ≤ 2 * 10 ^ 20 by norm_num)
            have hc := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) / l1 ^ 56 by positivity) hCm1
            have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 56) := by positivity
            linarith only [hMul_2NB, ha, hNpB, hK_le, hb, hc, hnn,
              show 10 ^ 26 * Cm * ((N : ℝ) / l1 ^ 56) = 10 ^ 26 * (Cm * ((N : ℝ) / l1 ^ 56)) by ring]
          have hm := mul_le_mul hWb2 hsum (add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 3)))) (by linarith only [Nat.cast_nonneg (α := ℝ) K])) (by positivity)
          have hr : 3600 * l1 ^ 2 * (4 * 10 ^ 30 * (Cm * ((N : ℝ) / l1 ^ 56))) = 144 * 10 ^ 32 * (Cm * ((N : ℝ) / l1 ^ 54)) := by field_simp [hl1_pos.ne']; ring
          have hnn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 54) := by positivity
          linarith only [hm, hr, hnn]
        have hbig : (3 * 10 ^ 39 : ℝ) * (2 * 10 ^ 36) ≤ l1 ^ 52 :=
          le_trans (by norm_num : (3 * 10 ^ 39 : ℝ) * (2 * 10 ^ 36) ≤ (20000 : ℝ) ^ 52) (pow_le_pow_left₀ (by norm_num) hl1 52)
        have hrew : (3 * 10 ^ 39 * (2 * 10 ^ 36)) * (Cm * ((N : ℝ) / l1 ^ 54)) =
            ((3 * 10 ^ 39 * (2 * 10 ^ 36)) / l1 ^ 52) * (Cm * ((N : ℝ) / l1 ^ 2)) := by field_simp [hl1_pos.ne']
        have hle1 : (3 * 10 ^ 39 * (2 * 10 ^ 36)) / l1 ^ 52 ≤ 1 := (div_le_one (pow_pos hl1_pos 52)).mpr hbig
        have hnn54 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 54) := by positivity
        nlinarith only [hA, hBc, hCc, hDc, hrew, hle1, hnn54, hnn2_c,
          show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
      have hT4 : 2 * 10 ^ 37 * (((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1) * (W : ℝ) ^ 2 *
            ((mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2) ≤ 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have hW2 : (W : ℝ) ^ 2 ≤ 25 * l1 ^ 2 := by nlinarith only [hW_le, Nat.cast_nonneg (α := ℝ) W, hl1]
        have hzsp : ((z₀ : ℝ) + 1) * ((span : ℝ) + 1) ≤ 2 * 10 ^ 39 * ((N : ℝ) / l1 ^ 28) := by
          have ha : (z₀ : ℝ) + 1 ≤ 3 * ((N : ℝ) / l1 ^ 150) := by linarith only [hz0_le, hN12_div, h1_div]
          have hb : (span : ℝ) + 1 ≤ 4 * 10 ^ 38 * l1 ^ 61 := by linarith only [hspan_le, one_le_pow₀ (show (1 : ℝ) ≤ l1 by linarith only [hl1]) (n := 61)]
          have hc := mul_le_mul ha hb (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by positivity)
          have hr : 3 * ((N : ℝ) / l1 ^ 150) * (4 * 10 ^ 38 * l1 ^ 61) = 12 * 10 ^ 38 * ((N : ℝ) / l1 ^ 89) := by field_simp [hl1_pos.ne']; ring
          have h89 := hdiv_mono 28 89 (by decide)
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
          linarith only [hc, hr, h89, hnn]
        have hJ_28 : (J : ℝ) ≤ 2 * ((N : ℝ) / l1 ^ 28) := by
          have := hdiv_mono 28 91 (by decide)
          linarith only [hJ_91, this, show 2 * (N : ℝ) / l1 ^ 91 = 2 * ((N : ℝ) / l1 ^ 91) by ring]
        have h1_28 := le_trans h1_div (hdiv_mono 28 150 (by decide))
        have hbr : ((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1 ≤ 10 ^ 41 * ((N : ℝ) / l1 ^ 28) := by
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
          linarith only [hzsp, hD_E_le, hJ_28, h1_28, hnn]
        have hM200' : (mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2 ≤ 5000 * Cm * l1 ^ 2 := by
          have hCm2 := le_mul_of_one_le_left (sq_nonneg l1) hCm1; linarith only [hM200W, hW2, hCm2]
        have hm1 := mul_le_mul (mul_le_mul hbr hW2 (sq_nonneg _) (by positivity)) hM200' (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
        have hr : 2 * 10 ^ 37 * (10 ^ 41 * ((N : ℝ) / l1 ^ 28) * (25 * l1 ^ 2) * (5000 * Cm * l1 ^ 2)) =
            ((2 * 10 ^ 37 * (10 ^ 41 * 25 * 5000)) / l1 ^ 22) * (Cm * ((N : ℝ) / l1 ^ 2)) := by field_simp [hl1_pos.ne']
        have hbig : (2 * 10 ^ 37 : ℝ) * (10 ^ 41 * 25 * 5000) ≤ l1 ^ 22 :=
          le_trans (by norm_num : (2 * 10 ^ 37 : ℝ) * (10 ^ 41 * 25 * 5000) ≤ (20000 : ℝ) ^ 22) (pow_le_pow_left₀ (by norm_num) hl1 22)
        have hle1 : (2 * 10 ^ 37 * (10 ^ 41 * 25 * 5000)) / l1 ^ 22 ≤ 1 := (div_le_one (pow_pos hl1_pos 22)).mpr hbig
        have hm2 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 37)
        rw [hr] at hm2
        nlinarith only [hm2, hle1, hnn2_c,
          show 2 * 10 ^ 37 * (((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1) * (W : ℝ) ^ 2 * ((mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2) =
            2 * 10 ^ 37 * ((((z₀ : ℝ) + 1) * ((span : ℝ) + 1) + (D_E : ℝ) + (J : ℝ) + 1) * (W : ℝ) ^ 2 * ((mulTimeBound M (200 * W + 400) : ℝ) + (W : ℝ) ^ 2)) by ring,
          show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
      have hT5 : 10 ^ 18 * ((N_all : ℝ) + 1) * ((Nat.log 2 (3 * N_all + 1) : ℝ) + 2) * (W : ℝ) ≤ 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) := by
        have h1_28 := le_trans h1_div (hdiv_mono 28 150 (by decide))
        have hNa1 : (N_all : ℝ) + 1 ≤ 3 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
          linarith only [hNall_le, h1_28, hnn]
        have hm := mul_le_mul (mul_le_mul hNa1 hlogNall_le (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)) hW_le (Nat.cast_nonneg W) (by positivity)
        have hr : 10 ^ 18 * (3 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) * (5 * l1) * (5 * l1)) =
            ((10 ^ 18 * (3 * 10 ^ 40 * 25)) / l1 ^ 24) * ((N : ℝ) / l1 ^ 2) := by field_simp [hl1_pos.ne']; ring
        have hbig : (10 ^ 18 : ℝ) * (3 * 10 ^ 40 * 25) ≤ l1 ^ 24 :=
          le_trans (by norm_num : (10 ^ 18 : ℝ) * (3 * 10 ^ 40 * 25) ≤ (20000 : ℝ) ^ 24) (pow_le_pow_left₀ (by norm_num) hl1 24)
        have hle1 : (10 ^ 18 * (3 * 10 ^ 40 * 25)) / l1 ^ 24 ≤ 1 := (div_le_one (pow_pos hl1_pos 24)).mpr hbig
        have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10 ^ 18)
        rw [hr] at hm2
        have hCm2 := le_mul_of_one_le_left hnn2 hCm1
        nlinarith only [hm2, hle1, hCm2, hnn2, hnn2_c,
          show 10 ^ 18 * ((N_all : ℝ) + 1) * ((Nat.log 2 (3 * N_all + 1) : ℝ) + 2) * (W : ℝ) =
            10 ^ 18 * (((N_all : ℝ) + 1) * ((Nat.log 2 (3 * N_all + 1) : ℝ) + 2) * (W : ℝ)) by ring,
          show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
      linarith only [hTcast, hT1, hT2, hT3, hT4, hT5, hnn2_c,
        show 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 25 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 52 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 58 * Cm * ((N : ℝ) / l1 ^ 2) = 10 ^ 58 * (Cm * ((N : ℝ) / l1 ^ 2)) by ring]
    · have hScast : ((tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) : ℝ) ≤
          10 ^ 41 * ((Wbig : ℝ) ^ 27 + (mulTimeBound M (2 * Wbig) : ℝ) * (maxPushCount M.tm : ℝ)) +
          10 ^ 5 * ((mulTimeBound M (2 * Np * B) : ℝ) * (maxPushCount M.tm : ℝ)) +
          10 ^ 14 * ((mulTimeBound M (200 * W + 400) : ℝ) * (maxPushCount M.tm : ℝ) + (Wbig : ℝ) ^ 2) +
          10 ^ 14 * ((Np : ℝ) * (B : ℝ) + (K : ℝ) * (Wbig : ℝ) + ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ)) := by exact_mod_cast hcost.2
      have hCM1 : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
      have hl_poly : ∀ k : ℕ, k ≤ 30 → l1 ^ k ≤ (N : ℝ) / l1 ^ 2 := fun k hk => by
        rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
        have h1 : l1 ^ k * l1 ^ 2 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hl1]) (by omega)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [h1, h150, hN4]
      have hS1 : 10 ^ 41 * ((Wbig : ℝ) ^ 27 + (mulTimeBound M (2 * Wbig) : ℝ) * (maxPushCount M.tm : ℝ)) ≤ 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have hW27 : (Wbig : ℝ) ^ 27 ≤ 60 ^ 27 * l1 ^ 27 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg Wbig) hWbig_le 27
          linarith only [this, show (60 * l1) ^ 27 = 60 ^ 27 * l1 ^ 27 by ring]
        have h60 : (60 : ℝ) ^ 27 ≤ l1 ^ 12 := le_trans (by norm_num : (60 : ℝ) ^ 27 ≤ (20000 : ℝ) ^ 12) (pow_le_pow_left₀ (by norm_num) hl1 12)
        have hW27' : (Wbig : ℝ) ^ 27 ≤ (N : ℝ) / l1 ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hl1_pos)]
          have h1 : (Wbig : ℝ) ^ 27 * l1 ^ 2 ≤ l1 ^ 41 := by
            have hm := mul_le_mul_of_nonneg_right h60 (pow_nonneg hl1_pos.le 29)
            have h2 := mul_le_mul_of_nonneg_right hW27 (sq_nonneg l1)
            linarith only [hm, h2, show 60 ^ 27 * l1 ^ 27 * l1 ^ 2 = 60 ^ 27 * l1 ^ 29 by ring, show l1 ^ 12 * l1 ^ 29 = l1 ^ 41 by ring]
          have h41 : l1 ^ 41 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [h1, h41, h150, hN4]
        have hMmp := mul_le_mul hM2Wb (le_max_right (1 : ℝ) (maxPushCount M.tm : ℝ)) (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
        have hm2 := mul_le_mul_of_nonneg_left (hl_poly 2 (by decide)) (show 0 ≤ 4000 * Cm * Mp by linarith only [hCM1])
        have hcm2 := le_mul_of_one_le_left hnn2 hCM1
        linarith only [hW27', hMmp, hm2, hcm2, hnn2_cm,
          show 4000 * Cm * l1 ^ 2 * Mp = 4000 * Cm * Mp * l1 ^ 2 by ring,
          show 4000 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 4000 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
          show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
      have hS2 : 10 ^ 5 * ((mulTimeBound M (2 * Np * B) : ℝ) * (maxPushCount M.tm : ℝ)) ≤ 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have hMmp := mul_le_mul hMul_2NB (le_max_right (1 : ℝ) (maxPushCount M.tm : ℝ)) (Nat.cast_nonneg _) (by positivity)
        have h57 := mul_le_mul_of_nonneg_left (hdiv_mono 2 57 (by decide)) (show 0 ≤ 10 ^ 26 * Cm * Mp by linarith only [hCM1])
        linarith only [hMmp, h57, hnn2_cm,
          show 10 ^ 26 * Cm * ((N : ℝ) / l1 ^ 57) * Mp = 10 ^ 26 * Cm * Mp * ((N : ℝ) / l1 ^ 57) by ring,
          show 10 ^ 26 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 26 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
          show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
      have hS3 : 10 ^ 14 * ((mulTimeBound M (200 * W + 400) : ℝ) * (maxPushCount M.tm : ℝ) + (Wbig : ℝ) ^ 2) ≤ 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have hWb2 : (Wbig : ℝ) ^ 2 ≤ 3600 * l1 ^ 2 := by nlinarith only [hWbig_le, Nat.cast_nonneg (α := ℝ) Wbig, hl1]
        have hMmp := mul_le_mul hM200W (le_max_right (1 : ℝ) (maxPushCount M.tm : ℝ)) (Nat.cast_nonneg _) (by nlinarith only [hCm1, hl1])
        have hm2 := mul_le_mul_of_nonneg_left (hl_poly 2 (by decide)) (show 0 ≤ 4000 * Cm * Mp by linarith only [hCM1])
        have hcm2 := le_mul_of_one_le_left hnn2 hCM1
        have hWb_N := mul_le_mul_of_nonneg_left (hl_poly 2 (by decide)) (by norm_num : (0 : ℝ) ≤ 3600)
        linarith only [hWb2, hWb_N, hMmp, hm2, hcm2, hnn2_cm,
          show 4000 * Cm * l1 ^ 2 * Mp = 4000 * Cm * Mp * l1 ^ 2 by ring,
          show 4000 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 4000 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
          show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
      have hS4 : 10 ^ 14 * ((Np : ℝ) * (B : ℝ) + (K : ℝ) * (Wbig : ℝ) + ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ)) ≤
          10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) := by
        have hNpB : (Np : ℝ) * (B : ℝ) ≤ 5 * 10 ^ 23 * ((N : ℝ) / l1 ^ 27) := by
          have hm := mul_le_mul hNp_le hB_le (Nat.cast_nonneg B) (by positivity)
          have hr : 3 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) * (1500 * l1) = 4.5 * 10 ^ 23 * ((N : ℝ) / l1 ^ 58) := by field_simp [hl1_pos.ne']; ring
          have h58 := hdiv_mono 27 58 (by decide)
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 27 := by positivity
          linarith only [hm, hr, h58, hnn]
        have hKW : (K : ℝ) * (Wbig : ℝ) ≤ 2 * 10 ^ 22 * ((N : ℝ) / l1 ^ 27) := by
          have hm := mul_le_mul hK_le hWbig_le (Nat.cast_nonneg Wbig) (by positivity)
          have hr : 2 * 10 ^ 20 * ((N : ℝ) / l1 ^ 59) * (60 * l1) = 1.2 * 10 ^ 22 * ((N : ℝ) / l1 ^ 58) := by field_simp [hl1_pos.ne']; ring
          have h58 := hdiv_mono 27 58 (by decide)
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 27 := by positivity
          linarith only [hm, hr, h58, hnn]
        have hsp_28 : (span : ℝ) ≤ 3 * 10 ^ 38 * ((N : ℝ) / l1 ^ 28) := by
          have hl61 : l1 ^ 61 ≤ (N : ℝ) / l1 ^ 28 := by
            rw [le_div_iff₀ (pow_pos hl1_pos 28)]
            have h1 : l1 ^ 61 * l1 ^ 28 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
            have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            linarith only [h1, h150, hN4]
          have hm := mul_le_mul_of_nonneg_left hl61 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 38)
          linarith only [hspan_le, hm]
        have hbr : (z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1 ≤ 3 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
          have h1 : (z₀ : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1 ≤ 2 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) := by
            have hEq : (N_all : ℝ) = (D_E : ℝ) + (D : ℝ) + (z₀ : ℝ) + (J : ℝ) + 1 := by dsimp only [N_all]; push_cast; ring
            linarith only [hNall_le, hEq]
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 28 := by positivity
          linarith only [h1, hsp_28, hnn]
        have hlast : ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ) ≤ 2 * 10 ^ 41 * ((N : ℝ) / l1 ^ 27) := by
          have hm := mul_le_mul hbr hW_le (Nat.cast_nonneg W) (by positivity)
          have hr : 3 * 10 ^ 40 * ((N : ℝ) / l1 ^ 28) * (5 * l1) = 1.5 * 10 ^ 41 * ((N : ℝ) / l1 ^ 27) := by field_simp [hl1_pos.ne']; ring
          have hnn : 0 ≤ (N : ℝ) / l1 ^ 27 := by positivity
          linarith only [hm, hr, hnn]
        have hbig : (10 ^ 14 : ℝ) * (3 * 10 ^ 41) ≤ l1 ^ 25 :=
          le_trans (by norm_num : (10 ^ 14 : ℝ) * (3 * 10 ^ 41) ≤ (20000 : ℝ) ^ 25) (pow_le_pow_left₀ (by norm_num) hl1 25)
        have hrew : (10 ^ 14 * (3 * 10 ^ 41)) * ((N : ℝ) / l1 ^ 27) = ((10 ^ 14 * (3 * 10 ^ 41)) / l1 ^ 25) * ((N : ℝ) / l1 ^ 2) := by field_simp [hl1_pos.ne']
        have hle1 : (10 ^ 14 * (3 * 10 ^ 41)) / l1 ^ 25 ≤ 1 := (div_le_one (pow_pos hl1_pos 25)).mpr hbig
        have hcm2 := le_mul_of_one_le_left hnn2 hCM1
        have hnn27 : 0 ≤ (N : ℝ) / l1 ^ 27 := by positivity
        have htot : 10 ^ 14 * ((Np : ℝ) * (B : ℝ) + (K : ℝ) * (Wbig : ℝ) + ((z₀ : ℝ) + (span : ℝ) + (D_E : ℝ) + (D : ℝ) + (J : ℝ) + 1) * (W : ℝ)) ≤
            (10 ^ 14 * (3 * 10 ^ 41)) * ((N : ℝ) / l1 ^ 27) := by linarith only [hNpB, hKW, hlast, hnn27]
        rw [hrew] at htot
        nlinarith only [htot, hle1, hcm2, hnn2, hnn2_cm,
          show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
      linarith only [hScast, hS1, hS2, hS3, hS4, hnn2_cm,
        show 10 ^ 48 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 48 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring,
        show 10 ^ 52 * Cm * Mp * ((N : ℝ) / l1 ^ 2) = 10 ^ 52 * (Cm * Mp * ((N : ℝ) / l1 ^ 2)) by ring]
  refine ⟨IsBigO.of_bound (10 ^ 58 * Cm) ?_, IsBigO.of_bound (10 ^ 52 * Cm * Mp) ?_⟩
  · filter_upwards [hBoth, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; exact h.1
  · filter_upwards [hBoth, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; exact h.2

/-! ## Section 4: Streaming Chunk Size (`thm1ChunkSize`) & Segment-Chunking Bounds -/

lemma chunkLinear_length_le_div_succ {α : Type} {c : ℕ} (hc : 0 < c) :
    ∀ (xs : List α), (chunkLinear c xs).length ≤ xs.length / c + 1 := by
  intro xs
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp [chunkLinear_nil]
    | cons x rest =>
      rw [chunkLinear_of_pos_ne_nil hc (List.cons_ne_nil x rest), List.length_cons]
      by_cases hlt : (x :: rest).length < c
      · have hdrop : (x :: rest).drop c = [] := List.drop_eq_nil_of_le (le_of_lt hlt)
        rw [hdrop, chunkLinear_nil, List.length_nil]
        exact Nat.le_add_left 1 _
      · push Not at hlt
        have hlen_drop : ((x :: rest).drop c).length = (x :: rest).length - c := List.length_drop
        have hrec := ih ((x :: rest).drop c).length (by rw [hlen_drop, ← hn]; omega) ((x :: rest).drop c) rfl
        have hdiv : (x :: rest).length / c = ((x :: rest).length - c) / c + 1 := by
          have := Nat.div_eq_sub_div hc hlt; omega
        rw [hlen_drop] at hrec; rw [← hn, hdiv]; omega

lemma chunkLinear_mem_length_le {α : Type} {c : ℕ} (hc : 0 < c) :
    ∀ (xs : List α), ∀ ch ∈ chunkLinear c xs, ch.length ≤ c := by
  intro xs
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp [chunkLinear_nil]
    | cons x rest =>
      rw [chunkLinear_of_pos_ne_nil hc (List.cons_ne_nil x rest)]
      intro ch hch
      rcases List.mem_cons.mp hch with rfl | hrest
      · exact List.length_take_le c (x :: rest)
      · have hlen_drop : ((x :: rest).drop c).length < n := by rw [List.length_drop, ← hn]; simp; omega
        exact ih _ hlen_drop _ rfl ch hrest

/-- Eventually `thm1ChunkSize p = Θ(N * l2^2 / (K₀ * l1^2))` and `≥ 1`. -/
lemma eventually_thm1ChunkSize_bounds :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      1 ≤ thm1ChunkSize p ∧
      (1 / 32 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) ≤ (thm1ChunkSize p : ℝ) ∧
      (thm1ChunkSize p : ℝ) ≤ 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) := by
  filter_upwards [eventually_thm1Params_basic, eventually_log1_pow_le_rpow14 100 (by decide)] with N hbas h100
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hK_hi : (p.K : ℝ) ≤ l1 / (7 * l2 ^ 6) := hbas.2.2.2.2.2.2.1
  have hL0_lo : (N : ℝ) / (p.K : ℝ) ≤ (p.L0 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.1
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have hN1_lo : l1 / 2 ≤ (p.N1hat : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN1_hi : (p.N1hat : ℝ) ≤ 2 * l1 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lo : l2 / 2 ≤ (p.R1 : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_hi : (p.R1 : ℝ) ≤ 2 * l2 := hbas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN1_pos : 1 ≤ p.N1hat := ((thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1).2.2.2.2.2.2.1
  have hdef : thm1ChunkSize p = max 1 ((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat)) := by
    unfold thm1ChunkSize; simp [Nat.ne_of_gt hN1_pos]
  have hbig : (64 : ℝ) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
      have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have := one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith only [hl2]) (n := 6); linarith only [this]
      exact le_trans hK_hi (div_le_self hl1_pos.le h7)
    have h1 : 64 * ((p.K : ℝ) * l1 ^ 2) ≤ l1 ^ 100 := by
      have ha : 64 * ((p.K : ℝ) * l1 ^ 2) ≤ 64 * l1 ^ 3 := by nlinarith only [hK_le_l1, hl1_pos]
      have hb : 64 * l1 ^ 3 ≤ l1 ^ 4 := by
        have h64 : (64 : ℝ) ≤ l1 := by linarith only [hl1]
        have hm := mul_le_mul_of_nonneg_right h64 (pow_nonneg hl1_pos.le 3)
        linarith only [hm, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
      exact le_trans (le_trans ha hb) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
    have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have h2 : (N : ℝ) ≤ (N : ℝ) * l2 ^ 2 := le_mul_of_one_le_right hN_pos.le (one_le_pow₀ (by linarith only [hl2]))
    linarith only [h1, h100, hN4, h2]
  have hden_pos : (0 : ℝ) < (p.N1hat : ℝ) * (p.N1hat : ℝ) := by exact_mod_cast Nat.mul_pos hN1_pos hN1_pos
  have hq_lo : (1 / 16 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) - 1 ≤
      (((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) := by
    have hmod : p.L0 * (p.R1 * p.R1) < ((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) + 1) * (p.N1hat * p.N1hat) := by
      have h1 := Nat.div_add_mod (p.L0 * (p.R1 * p.R1)) (p.N1hat * p.N1hat)
      have h2 := Nat.mod_lt (p.L0 * (p.R1 * p.R1)) (Nat.mul_pos hN1_pos hN1_pos)
      rw [Nat.add_mul, Nat.one_mul, mul_comm (_ / _)]; omega
    have hcast : (p.L0 : ℝ) * ((p.R1 : ℝ) * (p.R1 : ℝ)) ≤
        ((((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) + 1) * ((p.N1hat : ℝ) * (p.N1hat : ℝ)) := by
      exact_mod_cast le_of_lt hmod
    have hnum_lo : (1 / 4 : ℝ) * (N : ℝ) * l2 ^ 2 / (p.K : ℝ) ≤ (p.L0 : ℝ) * ((p.R1 : ℝ) * (p.R1 : ℝ)) := by
      have hr2 : l2 ^ 2 / 4 ≤ (p.R1 : ℝ) * (p.R1 : ℝ) := by nlinarith only [hR1_lo, hl2_pos]
      have hm := mul_le_mul hL0_lo hr2 (by positivity) (Nat.cast_nonneg _)
      linarith only [hm, show (N : ℝ) / (p.K : ℝ) * (l2 ^ 2 / 4) = (1 / 4 : ℝ) * (N : ℝ) * l2 ^ 2 / (p.K : ℝ) by ring]
    have hden_hi : (p.N1hat : ℝ) * (p.N1hat : ℝ) ≤ 4 * l1 ^ 2 := by nlinarith only [hN1_hi, Nat.cast_nonneg (α := ℝ) p.N1hat, hl1_pos]
    have hdiv : (1 / 16 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) ≤
        ((((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) + 1) := by
      have h1 : ((1 / 4 : ℝ) * (N : ℝ) * l2 ^ 2 / (p.K : ℝ)) / (4 * l1 ^ 2) ≤
          ((p.L0 : ℝ) * ((p.R1 : ℝ) * (p.R1 : ℝ))) / ((p.N1hat : ℝ) * (p.N1hat : ℝ)) :=
        div_le_div₀ (by positivity) hnum_lo hden_pos hden_hi
      have h2 : ((p.L0 : ℝ) * ((p.R1 : ℝ) * (p.R1 : ℝ))) / ((p.N1hat : ℝ) * (p.N1hat : ℝ)) ≤
          ((((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) + 1) :=
        (div_le_iff₀ hden_pos).mpr hcast
      have hr : ((1 / 4 : ℝ) * (N : ℝ) * l2 ^ 2 / (p.K : ℝ)) / (4 * l1 ^ 2) =
          (1 / 16 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) := by field_simp [hK_pos.ne', hl1_pos.ne']; ring
      linarith only [h1, h2, hr]
    linarith only [hdiv]
  have hq_hi : (((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) ≤
      32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) := by
    have hdiv : (((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) ≤
        ((p.L0 : ℝ) * ((p.R1 : ℝ) * (p.R1 : ℝ))) / ((p.N1hat : ℝ) * (p.N1hat : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; exact_mod_cast Nat.div_mul_le_self _ _
    have hnum_hi : (p.L0 : ℝ) * ((p.R1 : ℝ) * (p.R1 : ℝ)) ≤ 8 * (N : ℝ) * l2 ^ 2 / (p.K : ℝ) := by
      have hr2 : (p.R1 : ℝ) * (p.R1 : ℝ) ≤ 4 * l2 ^ 2 := by nlinarith only [hR1_hi, Nat.cast_nonneg (α := ℝ) p.R1, hl2_pos]
      have hm := mul_le_mul hL0_hi hr2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      linarith only [hm, show 2 * (N : ℝ) / (p.K : ℝ) * (4 * l2 ^ 2) = 8 * (N : ℝ) * l2 ^ 2 / (p.K : ℝ) by ring]
    have hden_lo : l1 ^ 2 / 4 ≤ (p.N1hat : ℝ) * (p.N1hat : ℝ) := by nlinarith only [hN1_lo, hl1_pos]
    have h2 := div_le_div₀ (by positivity) hnum_hi (by positivity : 0 < l1 ^ 2 / 4) hden_lo
    have hr : (8 * (N : ℝ) * l2 ^ 2 / (p.K : ℝ)) / (l1 ^ 2 / 4) = 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) := by
      field_simp [hK_pos.ne', hl1_pos.ne']; ring
    linarith only [hdiv, h2, hr]
  refine ⟨by rw [hdef]; exact le_max_left _ _, ?_, ?_⟩
  · have hge : (((p.L0 * (p.R1 * p.R1)) / (p.N1hat * p.N1hat) : ℕ) : ℝ) ≤ (thm1ChunkSize p : ℝ) := by
      rw [hdef]; exact_mod_cast le_max_right 1 _
    linarith only [hge, hq_lo, hbig,
      show (1 / 16 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = (1 / 16 : ℝ) * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) by ring,
      show (1 / 32 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = (1 / 32 : ℝ) * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) by ring]
  · rw [hdef, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hbig, show 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = 32 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) by ring]) hq_hi

/-- Combined streaming-output chunk bounds for `kChunk := thm1ChunkSize p`:
uniformly over the base tape `[0, 2 L₀)` and every segment `[s L₀, (s + 1) L₀)` (`2 ≤ s < K₀`):
- number of chunks per segment `≤ C * l1 / l2^2`,
- decoded binary output length per chunk `≤ C * N * l2^2 / (K₀ * l1)`,
- segment gap-stream bit-length `≤ C * N * l2 / (K₀ * l1)`,
- total segment chunks × state size is `O(N)`. -/
theorem eventually_thm1_streaming_chunk_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      let kC := thm1ChunkSize p
      -- 1. Base segment `primeGapsUpTo (2 * p.L0 - 1)`
      ((primeGapsUpTo (2 * p.L0 - 1)).length : ℝ) ≤ C * ((N : ℝ) / ((p.K : ℝ) * l1)) ∧
      (gapStreamBits (primeGapsUpTo (2 * p.L0 - 1)) : ℝ) ≤ C * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) ∧
      ((chunkLinear kC (primeGapsUpTo (2 * p.L0 - 1))).length : ℝ) ≤ C * (l1 / l2 ^ 2) ∧
      -- 2. Every recursive segment `s ∈ [2, K₀)`
      (∀ s ∈ Finset.Ico 2 p.K,
        let gs := segPrimeGaps (s * p.L0) p.L0
        (gs.length : ℝ) ≤ C * ((N : ℝ) / ((p.K : ℝ) * l1)) ∧
        (gapStreamBits gs : ℝ) ≤ C * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) ∧
        ((chunkLinear kC gs).length : ℝ) ≤ C * (l1 / l2 ^ 2)) ∧
      -- 3. Any chunk of length `≤ kC` whose decoded elements are `≤ N` has binary output `≤ C * N * l2^2 / (K₀ * l1)`
      (∀ (prev : ℕ) (ch : List ℕ), ch.length ≤ kC → (∀ q ∈ gapDecodeAux prev ch, q ≤ N) →
        ((encodeNatList (gapDecodeAux prev ch)).length : ℝ) ≤ C * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1))) := by
  obtain ⟨Cs, hCs1, hSeg_ev⟩ := eventually_thm1_segPrimeGaps_bits_le
  set C : ℝ := 10 ^ 5 * Cs
  refine ⟨C, by dsimp only [C]; linarith only [hCs1], ?_⟩
  filter_upwards [eventually_thm1Params_basic, hSeg_ev, eventually_thm1ChunkSize_bounds,
    eventually_log2_pow_le_log1 4] with N hbas hSeg hChunk hl2_4
  dsimp only at hSeg hChunk ⊢
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  set kC := thm1ChunkSize p
  have hN : 1000 ≤ N := hbas.1
  have hl1 : 20000 ≤ l1 := hbas.2.1
  have hl2 : 1000 ≤ l2 := hbas.2.2.1
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hK4 : 4 ≤ p.K := hbas.2.2.2.2.2.1
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < p.K by omega)
  have hL0_hi : (p.L0 : ℝ) ≤ 2 * (N : ℝ) / (p.K : ℝ) := hbas.2.2.2.2.2.2.2.2.2.2.2.1
  have h2L0_ge4 : 4 ≤ 2 * p.L0 := ((thm1FastGuard_eq_true_iff N p).mp hbas.2.2.2.2.1).2.2.2.2.1
  have hbitN : ∀ q ≤ N, ((natEnc q).length : ℝ) ≤ 4 * l1 := fun q hq => by
    have h1 := le_trans (natEnc_length_mono hq) (le_rfl)
    have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := N) (by omega)
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by rw [div_le_iff₀ (by linarith only [hlog2])]; nlinarith only [hlog2, hl1_pos]
    have hcast : ((natEnc q).length : ℝ) ≤ ((encodingNatBool.encode N).length : ℝ) := by exact_mod_cast h1
    change Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) at hdiv
    change 20000 ≤ Real.log (N : ℝ) at hl1
    change ((natEnc q).length : ℝ) ≤ 4 * Real.log (N : ℝ)
    linarith only [hcast, hlen, hdiv, hl1]
  have hl1_div_l2sq_ge1 : (1 : ℝ) ≤ l1 / l2 ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hl2_pos)]
    exact le_trans (pow_le_pow_right₀ (by linarith only [hl2]) (by decide : 2 ≤ 4)) hl2_4
  -- Relate `primeGapsUpTo (2 * p.L0 - 1)` to `(thm2OddPrimeState (2 * p.L0)).2`:
  -- `2 * p.L0 - 1 ≥ 3`, so `primesUpTo (2 * p.L0 - 1) = 2 :: thm2OddPrimesBelow (2 * p.L0)`!
  have hBase_rel : (primeGapsUpTo (2 * p.L0 - 1)).length ≤ (thm2OddPrimeState (2 * p.L0)).2.length + 1 ∧
      gapStreamBits (primeGapsUpTo (2 * p.L0 - 1)) ≤ gapStreamBits (thm2OddPrimeState (2 * p.L0)).2 + 10 := by
    have hps_eq : Model.primesUpTo (2 * p.L0 - 1) = 2 :: thm2OddPrimesBelow (2 * p.L0) := by
      have hpw1 : (Model.primesUpTo (2 * p.L0 - 1)).Pairwise (· < ·) := by
        unfold Model.primesUpTo
        have hrg : ∀ n, (List.range n).Pairwise (· < ·) := fun _ => List.pairwise_lt_range
        exact (hrg _).filter _
      have hpw2 : (2 :: thm2OddPrimesBelow (2 * p.L0)).Pairwise (· < ·) := by
        rw [List.pairwise_cons]
        exact ⟨fun q hq => by have := thm2OddPrimesBelow_mem_iff.mp hq; omega, thm2OddPrimesBelow_pairwise_lt _⟩
      refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) hpw1 hpw2 fun q => ?_
      rw [Model.mem_primesUpTo, List.mem_cons, thm2OddPrimesBelow_mem_iff]
      constructor
      · rintro ⟨hqle, hqp⟩
        by_cases hq2 : q = 2
        · exact Or.inl hq2
        · exact Or.inr ⟨hqp, by have := hqp.two_le; omega, by omega⟩
      · rintro (rfl | ⟨hqp, _, hqlt⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, hqp⟩
    have hpg : primeGapsUpTo (2 * p.L0 - 1) = (gapEncodeFromPrev 0 (2 :: thm2OddPrimesBelow (2 * p.L0))).2 := by
      unfold primeGapsUpTo; rw [hps_eq]; simp [gapEncodeFromPrev]
    have h3 : 3 ∈ thm2OddPrimesBelow (2 * p.L0) := thm2OddPrimesBelow_mem_iff.mpr ⟨Nat.prime_three, le_rfl, by omega⟩
    cases hodd : thm2OddPrimesBelow (2 * p.L0) with
    | nil => rw [hodd] at h3; simp at h3
    | cons p0 rest =>
      have hp0_eq : p0 = 3 := by
        have hpw := thm2OddPrimesBelow_pairwise_lt (2 * p.L0)
        rw [hodd, List.pairwise_cons] at hpw
        have hp0_mem : p0 ∈ thm2OddPrimesBelow (2 * p.L0) := by rw [hodd]; exact List.mem_cons_self
        have hp0_ge3 : 3 ≤ p0 := (thm2OddPrimesBelow_mem_iff.mp hp0_mem).2.1
        rw [hodd, List.mem_cons] at h3
        rcases h3 with h3eq | h3rest
        · omega
        · have := hpw.1 3 h3rest; omega
      subst hp0_eq
      have h1 : primeGapsUpTo (2 * p.L0 - 1) = 2 :: 1 :: gapEncodeAux 3 rest := by
        rw [hpg, hodd]; simp [gapEncodeFromPrev, gapEncodeAux]
      have h2 : (thm2OddPrimeState (2 * p.L0)).2 = 3 :: gapEncodeAux 3 rest := by
        unfold thm2OddPrimeState; rw [hodd]; rfl
      rw [h1, h2]
      simp only [List.length_cons, gapStreamBits_cons]
      have hsc2 : (scNatEnc 2).length = 2 := rfl
      have hsc1 : (scNatEnc 1).length = 1 := rfl
      have hsc3 : (scNatEnc 3).length = 2 := rfl
      omega
  have hNumChunks : ∀ gs : List ℕ, (gs.length : ℝ) ≤ 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) →
      ((chunkLinear kC gs).length : ℝ) ≤ C * (l1 / l2 ^ 2) := fun gs hlen => by
    have hdiv : ((gs.length / kC : ℕ) : ℝ) ≤ (gs.length : ℝ) / (kC : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hChunk.1 : (0 : ℝ) < (kC : ℝ))]
      exact_mod_cast Nat.div_mul_le_self gs.length kC
    have hq := div_le_div₀ (by positivity) hlen (by positivity : 0 < (1 / 32 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) hChunk.2.1
    have hrew : (4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) / ((1 / 32 : ℝ) * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) =
        128 * Cs * (l1 / l2 ^ 2) := by field_simp [hN_pos.ne', hK_pos.ne', hl1_pos.ne', hl2_pos.ne']; ring
    have hc1 : ((chunkLinear kC gs).length : ℝ) ≤ ((gs.length / kC : ℕ) : ℝ) + 1 := by
      exact_mod_cast chunkLinear_length_le_div_succ hChunk.1 gs
    have hnn : 0 ≤ Cs * (l1 / l2 ^ 2) := by positivity
    have h1_le_Cs : (1 : ℝ) ≤ Cs * (l1 / l2 ^ 2) := one_le_mul_of_one_le_of_one_le hCs1 hl1_div_l2sq_ge1
    dsimp only [C]
    linarith only [hc1, hdiv, hq, hrew, h1_le_Cs, hnn,
      show 128 * Cs * (l1 / l2 ^ 2) = 128 * (Cs * (l1 / l2 ^ 2)) by ring,
      show 10 ^ 5 * Cs * (l1 / l2 ^ 2) = 10 ^ 5 * (Cs * (l1 / l2 ^ 2)) by ring]
  have hBase_len : ((primeGapsUpTo (2 * p.L0 - 1)).length : ℝ) ≤ 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := by
    have h1 : ((primeGapsUpTo (2 * p.L0 - 1)).length : ℝ) ≤ ((thm2OddPrimeState (2 * p.L0)).2.length : ℝ) + 1 := by exact_mod_cast hBase_rel.1
    have h2 : Cs * (p.L0 : ℝ) / l1 ≤ 2 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := by
      have hm := mul_le_mul_of_nonneg_left hL0_hi (by linarith only [hCs1] : 0 ≤ Cs)
      have hd := div_le_div_of_nonneg_right hm hl1_pos.le
      linarith only [hd, show Cs * (2 * (N : ℝ) / (p.K : ℝ)) / l1 = 2 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) by ring]
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / ((p.K : ℝ) * l1) := by
      rw [one_le_div (mul_pos hK_pos hl1_pos)]
      have hK_le : (p.K : ℝ) ≤ l1 := by
        have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have := one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith only [hl2]) (n := 6); linarith only [this]
        exact le_trans hbas.2.2.2.2.2.2.1 (div_le_self hl1_pos.le h7)
      have hL1_2 : l1 ^ 2 ≤ (N : ℝ) := by
        have hl1_r : 0 ≤ Real.log (N : ℝ) := by change 0 ≤ l1; linarith only [hl1]
        have h4r : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 4))
          rw [Real.log_rpow hN_pos] at this; linarith only [this]
        have hsq2 : (Real.log (N : ℝ)) ^ 2 ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1' := pow_le_pow_left₀ hl1_r h4r 2
          have hsq : (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]; norm_num
          linarith only [h1', hsq]
        have h16 : 16 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
          have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hsq16 : (16 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hN_pos.le]; linarith only [hN1000]
          have hm := mul_le_mul_of_nonneg_right hsq16 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
          rw [← Real.rpow_add hN_pos] at hm; norm_num at hm; linarith only [hm]
        change (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ); linarith only [hsq2, h16]
      nlinarith only [hK_le, hL1_2, hl1_pos]
    have h1_Cs : (1 : ℝ) ≤ Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := one_le_mul_of_one_le_of_one_le hCs1 h1_le
    linarith only [h1, hSeg.2.1, h2, h1_Cs,
      show 2 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) = 2 * (Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) by ring,
      show 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) = 4 * (Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) by ring]
  have hBase_bits : (gapStreamBits (primeGapsUpTo (2 * p.L0 - 1)) : ℝ) ≤ C * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
    have h1 : (gapStreamBits (primeGapsUpTo (2 * p.L0 - 1)) : ℝ) ≤ (gapStreamBits (thm2OddPrimeState (2 * p.L0)).2 : ℝ) + 10 := by exact_mod_cast hBase_rel.2
    have h2 : Cs * (p.L0 : ℝ) * l2 / l1 ≤ 2 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_hi (by linarith only [hCs1] : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
      linarith only [hm, show Cs * (p.L0 : ℝ) * (l2 / l1) = Cs * (p.L0 : ℝ) * l2 / l1 by ring,
        show Cs * (2 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 2 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) by ring]
    have h10 : (10 : ℝ) ≤ 10 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      have h1' : (1 : ℝ) ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
        -- Directly from `hChunk.2.2`: `1 ≤ kC ≤ 32 * (N * l2 / (K * l1)) * (l2 / l1)` and `32 * l2 / l1 ≤ 1`!
        have hck1 : (1 : ℝ) ≤ (kC : ℝ) := by exact_mod_cast hChunk.1
        have h32 := le_trans hck1 hChunk.2.2
        have h1l : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by
          have hrew1 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) * (l2 / l1) := by
            field_simp [hK_pos.ne', hl1_pos.ne']
          rw [hrew1]
          have hl21 : l2 / l1 ≤ 1 := (div_le_one hl1_pos).mpr (by linarith only [Real.log_le_sub_one_of_pos hl1_pos, show Real.log l1 = l2 from rfl])
          exact mul_le_of_le_one_right (by positivity) hl21
        have : (1 : ℝ) ≤ 32 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
          linarith only [h32, h1l, show 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = 32 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2)) by ring]
        -- And `l2 ≥ 1000`, `kC ≥ 1` gives `N * l2 / (K * l1) ≥ l1 / (32 * l2) ≥ 1`!
        have h32' : (1 : ℝ) ≤ 32 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) * (l2 / l1) := by
          linarith only [h32, show 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) = 32 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) * (l2 / l1) by field_simp [hK_pos.ne', hl1_pos.ne']]
        have hl2_32 : 32 * (l2 / l1) ≤ 1 := by
          have h1'' : 32 * l2 ≤ l1 := by
            have ha : 32 * l2 ≤ l2 ^ 2 := by nlinarith only [hl2]
            have hb : l2 ^ 2 ≤ l2 ^ 4 := pow_le_pow_right₀ (by linarith only [hl2]) (by decide)
            linarith only [ha, hb, hl2_4]
          have : 32 * (l2 / l1) = (32 * l2) / l1 := by ring
          rw [this, div_le_one hl1_pos]; exact h1''
        nlinarith only [h32', hl2_32, show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity]
      nlinarith only [h1', hCs1]
    have hnn : 0 ≤ Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by positivity
    dsimp only [C]
    linarith only [h1, hSeg.2.2.1, h2, h10, hnn,
      show 2 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 2 * (Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) by ring,
      show 10 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 10 * (Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) by ring,
      show 10 ^ 5 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 10 ^ 5 * (Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) by ring]
  refine ⟨by linarith only [hBase_len, show 0 ≤ Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) by positivity],
    hBase_bits, hNumChunks _ hBase_len, ?_, ?_⟩
  · intro s hs
    have hnil : ([] : List ℕ) ∈ recTuples p.K := by rw [mem_recTuples]; simp; omega
    have hS := hSeg.1 s hs [] hnil
    simp only [recNodeInterval] at hS
    have hlen : ((segPrimeGaps (s * p.L0) p.L0).length : ℝ) ≤ 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_hi (by linarith only [hCs1] : 0 ≤ Cs)) hl1_pos.le
      have hnn : 0 ≤ Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := by positivity
      linarith only [hS.1, hm, hnn,
        show Cs * (2 * (N : ℝ) / (p.K : ℝ)) / l1 = 2 * (Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) by ring,
        show 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) = 4 * (Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) by ring]
    have hbits : (gapStreamBits (segPrimeGaps (s * p.L0) p.L0) : ℝ) ≤ C * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_hi (by linarith only [hCs1] : 0 ≤ Cs)) (div_nonneg hl2_pos.le hl1_pos.le)
      have hnn : 0 ≤ Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) := by positivity
      dsimp only [C]
      linarith only [hS.2.1, hm, hnn,
        show Cs * (p.L0 : ℝ) * (l2 / l1) = Cs * (p.L0 : ℝ) * l2 / l1 by ring,
        show Cs * (2 * (N : ℝ) / (p.K : ℝ)) * (l2 / l1) = 2 * (Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) by ring,
        show 10 ^ 5 * Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) = 10 ^ 5 * (Cs * ((N : ℝ) * l2 / ((p.K : ℝ) * l1))) by ring]
    refine ⟨?_, hbits, hNumChunks _ hlen⟩
    have hnn : 0 ≤ Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) := by positivity
    dsimp only [C]
    linarith only [hlen, hnn,
      show 4 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) = 4 * (Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) by ring,
      show 10 ^ 5 * Cs * ((N : ℝ) / ((p.K : ℝ) * l1)) = 10 ^ 5 * (Cs * ((N : ℝ) / ((p.K : ℝ) * l1))) by ring]
  · intro prev ch hch hleN
    have hsum : ((encodeNatList (gapDecodeAux prev ch)).length : ℝ) ≤ (ch.length : ℝ) * (4 * l1 + 1) := by
      rw [encodeNatList_length]
      have hmap : ∀ xs : List ℕ, (∀ q ∈ xs, q ≤ N) → ((xs.map (fun q => (encodingNatBool.encode q).length + 1)).sum : ℝ) ≤ (xs.length : ℝ) * (4 * l1 + 1) := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hx : ((encodingNatBool.encode x).length : ℝ) ≤ 4 * l1 := hbitN x (hxs x List.mem_cons_self)
          have hih := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
          linarith only [hx, hih, show ((rest.length : ℝ) + 1) * (4 * l1 + 1) = (rest.length : ℝ) * (4 * l1 + 1) + (4 * l1 + 1) by ring]
      have hlen_dec : (gapDecodeAux prev ch).length = ch.length := gapDecodeAux_length prev ch
      have h1 := hmap (gapDecodeAux prev ch) hleN
      rwa [hlen_dec] at h1
    have hchR : (ch.length : ℝ) ≤ 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) :=
      le_trans (by exact_mod_cast hch) hChunk.2.2
    have hm := mul_le_mul hchR (show 4 * l1 + 1 ≤ 5 * l1 by linarith only [hl1]) (by linarith only [hl1]) (by positivity)
    have hrew : 32 * (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1 ^ 2) * (5 * l1) = 160 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) := by
      field_simp [hK_pos.ne', hl1_pos.ne']; ring
    have hnn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
    have hCs_nn : 160 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) ≤ C * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hCs1]) hnn
    linarith only [hsum, hm, hrew, hCs_nn]

end Thm1AsympIrreducible

end PrimeFinTM2.TM2.Main
