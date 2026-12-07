import PrimeFinTM2.GapEnumeration.AsymptoticsEliminationIntervalsAndDyadicBands

/-!
# Theorem 2: Total Time and Peak Space of the Amortized Elimination over All Intervals

Bounds the large-multiplier elimination (`largeMultElim_bounds`), assembles the master per-interval
bound (`thm2_elim_per_interval_bounds`), and proves the aggregated Phase 6 `=O[atTop]` theorem
(`thm2_elim_time_space_isBigO`).
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section ElimAsympBIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

set_option maxHeartbeats 1200000 in
/-- Large-multiplier elimination bounds (`largeElimTimeBound`, `largeElimSpaceBound`, and output
`gapStreamBits`) for `bCut = max 3 (Nat.sqrt (Nat.sqrt X'))`. -/
private lemma largeMultElim_bounds
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    {X L : ℕ} {P_0 : List ℕ}
    (hX'_le : X + L ≤ (computeSieveParams N).n)
    (hpw0 : (gapDecode P_0).Pairwise (· < ·))
    (hPrime0 : ∀ p ∈ gapDecode P_0, p.Prime)
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 48 * (natEnc (X + L)).length + 48, mulTimeBound M k ≤ K * (k + 1)) :
    let X' := X + L
    let bCut := max 3 (Nat.sqrt (Nat.sqrt X'))
    let l1 := log1 (N : ℝ)
    (largeElimTimeBound M bCut X X' P_0 : ℝ) ≤
      10 ^ 20 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 + 10 ^ 9 * ((gapStreamBits P_0 : ℝ) + 1) ∧
    (largeElimSpaceBound M bCut X X' P_0 : ℝ) ≤
      10 ^ 12 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 + 10 ^ 4 * ((gapStreamBits P_0 : ℝ) + 1) ∧
    (gapStreamBits (largeMultElim bCut X X' P_0) : ℝ) ≤
      10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
  set X' := X + L
  set bCut := max 3 (Nat.sqrt (Nat.sqrt X'))
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hX'_R : (X' : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX'_le) c.hn_hi
  have hbCut3 : 3 ≤ bCut := le_max_left _ _
  have hbCut_sq_ge : Nat.sqrt X' < 2 * (bCut * bCut) := by
    have h1 : Nat.sqrt X' < (bCut + 1) * (bCut + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_sqrt (Nat.sqrt X')) (Nat.mul_le_mul (Nat.succ_le_succ (le_max_right _ _)) (Nat.succ_le_succ (le_max_right _ _)))
    have h2 : (bCut + 1) * (bCut + 1) ≤ 2 * (bCut * bCut) := by nlinarith only [hbCut3]
    omega
  set Pmax := ceilDiv X' (bCut * bCut)
  have hPmax_le : (Pmax : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : Pmax ≤ X' / (bCut * bCut) + 1 := by
      unfold Pmax ceilDiv; have hb2 : 0 < bCut * bCut := by nlinarith
      have hd := Nat.div_add_mod X' (bCut * bCut); have hm := Nat.mod_lt X' hb2
      have : X' + bCut * bCut - 1 < (bCut * bCut) * (X' / (bCut * bCut) + 2) := by
        have hr : (bCut * bCut) * (X' / (bCut * bCut) + 2) = (bCut * bCut) * (X' / (bCut * bCut)) + 2 * (bCut * bCut) := by ring
        omega
      have := Nat.div_lt_of_lt_mul this; omega
    by_cases hX0 : X' = 0
    · have h0 : Pmax = 0 := by unfold Pmax ceilDiv; rw [hX0, zero_add]; have hb2 : 1 ≤ bCut * bCut := (by nlinarith); exact Nat.div_eq_of_lt (by omega)
      rw [h0]; simp; positivity
    · have hX'_pos : (0 : ℝ) < (X' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
      have hden_ge : Real.sqrt (X' : ℝ) / 2 ≤ ((bCut * bCut : ℕ) : ℝ) := by
        have hsq_lt : (X' : ℝ) < ((Nat.sqrt X' + 1 : ℕ) : ℝ) ^ 2 := by
          have := Nat.lt_succ_sqrt X'; exact_mod_cast (by nlinarith : X' < (Nat.sqrt X' + 1) ^ 2)
        have hsq_le : Real.sqrt (X' : ℝ) ≤ (Nat.sqrt X' : ℝ) + 1 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by push_cast at hsq_lt; linarith only [hsq_lt]⟩
        have hnat : Nat.sqrt X' + 1 ≤ 2 * (bCut * bCut) := hbCut_sq_ge
        have hcast : (Nat.sqrt X' : ℝ) + 1 ≤ 2 * ((bCut * bCut : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hsq_le, hcast]
      have hdiv_le : ((X' / (bCut * bCut) : ℕ) : ℝ) ≤ 2 * Real.sqrt (X' : ℝ) := by
        have ha : ((X' / (bCut * bCut) : ℕ) : ℝ) ≤ (X' : ℝ) / ((bCut * bCut : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X' (bCut * bCut)
        have hsq_pos : 0 < Real.sqrt (X' : ℝ) := Real.sqrt_pos.mpr hX'_pos
        have hb : (X' : ℝ) / ((bCut * bCut : ℕ) : ℝ) ≤ (X' : ℝ) / (Real.sqrt (X' : ℝ) / 2) :=
          div_le_div_of_nonneg_left hX'_pos.le (by positivity) hden_ge
        have hc : (X' : ℝ) / (Real.sqrt (X' : ℝ) / 2) = 2 * Real.sqrt (X' : ℝ) := by
          rw [div_eq_iff (by positivity)]
          have := Real.mul_self_sqrt hX'_pos.le; linarith only [this]
        linarith only [ha, hb, hc]
      have hsqX' : Real.sqrt (X' : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h2 := Real.sqrt_le_sqrt hX'_R
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
        linarith only [h2, hm]
      have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
      have hcast : (Pmax : ℝ) ≤ ((X' / (bCut * bCut) : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith only [hcast, hdiv_le, hsqX', hN12]
  set P_large := scanRangeGaps 0 Pmax P_0
  set primes := gapDecode P_large
  set raw := primes.flatMap (largeMultsForPrime bCut X X')
  have hpr_mem : ∀ p ∈ primes, 1 ≤ p ∧ p < Pmax := by
    intro p hp; dsimp only [primes, P_large] at hp; rw [gapDecode_scanRangeGaps] at hp
    have hf := List.mem_filter.mp hp
    exact ⟨(hPrime0 p hf.1).one_le, (of_decide_eq_true hf.2).2⟩
  have hpr_pw : primes.Pairwise (· < ·) := by
    dsimp only [primes, P_large]; rw [gapDecode_scanRangeGaps]; exact hpw0.filter _
  have hpr_nodup : primes.Nodup := hpr_pw.imp (fun {a b} h => Nat.ne_of_lt h)
  have hpr_sub : primes.toFinset ⊆ Finset.Icc 1 Pmax := by
    intro p hp; have h := hpr_mem p (List.mem_toFinset.mp hp); rw [Finset.mem_Icc]; omega
  have hpr_len : (primes.length : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : primes.length ≤ Pmax := by
      rw [← List.toFinset_card_of_nodup hpr_nodup]
      exact le_trans (Finset.card_le_card hpr_sub) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast h1) hPmax_le
  -- Bound `raw.length ≤ 16 * N^(3/4)` using `∑_{p=1}^M 1/√p ≤ 2 √M`
  have hraw_len : (raw.length : ℝ) ≤ 24 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsum_inv_sqrt : ∀ M0 : ℕ, ∑ p ∈ Finset.Icc 1 M0, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (M0 : ℝ) := by
      intro M0; induction M0 with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hdiff : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
          have hmul : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
            have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
            have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
            nlinarith
          have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            have := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)); linarith
          have hpos_s : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by linarith [Real.sqrt_nonneg (k : ℝ)]
          rw [div_le_iff₀ hk1_pos]
          have hsub : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) = 1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
            rw [eq_div_iff hpos_s.ne']; exact hmul
          rw [show 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) by ring, hsub, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos_s]
          nlinarith
        linarith
    have hpt : ∀ p ∈ primes, ((largeMultsForPrime bCut X X' p).length : ℝ) ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) + 1 := by
      intro p hp
      have hp1 : 1 ≤ p := (hpr_mem p hp).1
      have hlen1 : (largeMultsForPrime bCut X X' p).length ≤ Nat.sqrt (X' / p) + 1 := by
        unfold largeMultsForPrime; split_ifs
        · simp
        · rw [List.length_map]
          have h1 := (elim_oddRange_length_le (max (bCut + 1) (ceilSqrt (ceilDiv X p))) (Nat.sqrt ((X' - 1) / p))).2
          have h2 : Nat.sqrt ((X' - 1) / p) ≤ Nat.sqrt (X' / p) := Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.sub_le X' 1))
          omega
      have hcast : ((largeMultsForPrime bCut X X' p).length : ℝ) ≤ (Nat.sqrt (X' / p) : ℝ) + 1 := by exact_mod_cast hlen1
      have hsq : (Nat.sqrt (X' / p) : ℝ) ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
        have h1 := natSqrt_cast_le_realSqrt (X' / p)
        have h2 : ((X' / p : ℕ) : ℝ) ≤ (X' : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X' p
        calc (Nat.sqrt (X' / p) : ℝ) ≤ Real.sqrt ((X' / p : ℕ) : ℝ) := h1
          _ ≤ Real.sqrt ((X' : ℝ) / (p : ℝ)) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt (X' : ℝ) / Real.sqrt (p : ℝ) := Real.sqrt_div (Nat.cast_nonneg X') _
          _ = Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by ring
      linarith only [hcast, hsq]
    have hlen_eq : (raw.length : ℝ) = ∑ p ∈ primes.toFinset, ((largeMultsForPrime bCut X X' p).length : ℝ) := by
      dsimp only [raw]; rw [List.length_flatMap]
      have h1 : (((primes.map (fun p => (largeMultsForPrime bCut X X' p).length)).sum : ℕ) : ℝ) =
          (primes.map (fun p => ((largeMultsForPrime bCut X X' p).length : ℝ))).sum := by
        clear * -; induction primes with
        | nil => simp
        | cons a as ih => simp [ih]
      rw [h1, ← List.sum_toFinset _ hpr_nodup]
    rw [hlen_eq]
    have h1 := Finset.sum_le_sum fun p hp => hpt p (List.mem_toFinset.mp hp)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hpr_sub (fun _ _ _ => by positivity : ∀ p ∈ Finset.Icc 1 Pmax, p ∉ primes.toFinset → 0 ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) + 1)
    have h2R : ∑ p ∈ Finset.Icc 1 Pmax, (Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) + 1) =
        Real.sqrt (X' : ℝ) * ∑ p ∈ Finset.Icc 1 Pmax, ((1 : ℝ) / Real.sqrt (p : ℝ)) + (Pmax : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      simp
    rw [h2R] at h2
    have hsqX' : Real.sqrt (X' : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ha := Real.sqrt_le_sqrt hX'_R
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at ha
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
      linarith only [ha, hm]
    have hsqP : Real.sqrt (Pmax : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have ha := Real.sqrt_le_sqrt hPmax_le
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hN_pos.le] at ha
      norm_num at ha
      have hsq6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
      have hm := mul_le_mul_of_nonneg_right hsq6 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
      linarith only [ha, hm]
    have hadd : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have h12_34 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hmul_sum := mul_le_mul_of_nonneg_left (hsum_inv_sqrt Pmax) (Real.sqrt_nonneg (X' : ℝ))
    have hmul_2 := mul_le_mul hsqX' (mul_le_mul_of_nonneg_left hsqP (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by positivity)
    linarith only [h1, h2, hmul_sum, hmul_2, hadd, hPmax_le, h12_34,
      show 2 * (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * (3 * (N : ℝ) ^ ((1 : ℝ) / 4))) = 12 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) by ring]
  -- Element bit-length bounds for `primes`, `raw`, `L`
  have hlenX' : ((natEnc X').length : ℝ) ≤ 4 * l1 := by
    have h1 : (natEnc X').length ≤ thm2ConvBitN (computeSieveParams N) := by
      unfold thm2ConvBitN; have := natEnc_length_mono hX'_le; omega
    exact le_trans (by exact_mod_cast h1) (ctx_bitN_hi c)
  have hL_le : (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 13 * l1 := by
    have hb_le : (natEnc bCut).length ≤ (natEnc X').length + 3 := by
      have : bCut ≤ X' + 3 := by dsimp only [bCut]; have := Nat.sqrt_le_self (Nat.sqrt X'); have := Nat.sqrt_le_self X'; omega
      have h1 := natEnc_length_mono this
      have h2 := natEnc_length_add_le X' 3
      have h3 : (natEnc 3).length = 2 := rfl
      omega
    have hx_le : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hcast : (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 3 * ((natEnc X').length : ℝ) + 4 := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hl1]
  have hpr_elem : ∀ p ∈ primes, (scNatEnc p).length + 1 ≤ (natEnc X').length + 1 := fun p hp => by
    have hlt : p < Pmax := (hpr_mem p hp).2
    have hP_le : Pmax ≤ X' := by
      dsimp only [Pmax, ceilDiv]; have hb2 : 1 ≤ bCut * bCut := by nlinarith
      have hle1 : X' + bCut * bCut ≤ (bCut * bCut) * (X' + 1) := by nlinarith
      have hlt1 : X' + bCut * bCut - 1 < (bCut * bCut) * (X' + 1) := by omega
      have := Nat.div_lt_of_lt_mul hlt1; omega
    have hsc : (scNatEnc p).length = (natEnc p).length := rfl
    have := natEnc_length_mono (le_trans hlt.le hP_le); omega
  have hraw_elem : ∀ m ∈ raw, (scNatEnc m).length + 1 ≤ (natEnc X').length + 1 := by
    intro m hm; dsimp only [raw] at hm; rcases List.mem_flatMap.mp hm with ⟨p, _, hmp⟩
    unfold largeMultsForPrime at hmp; split_ifs at hmp
    · cases hmp
    · rcases List.mem_map.mp hmp with ⟨a, ha, rfl⟩
      have ha_le : a ≤ Nat.sqrt ((X' - 1) / p) := (mem_oddRange.mp ha).2.2
      have hsq : a * a ≤ (X' - 1) / p := le_trans (Nat.mul_le_mul ha_le ha_le) (Nat.sqrt_le _)
      have hmul : a * a * p ≤ X' - 1 := le_trans (Nat.mul_le_mul_right p hsq) (Nat.div_mul_le_self (X' - 1) p)
      have hsc : (scNatEnc (a * a * p)).length = (natEnc (a * a * p)).length := rfl
      have := natEnc_length_mono (le_trans hmul (Nat.sub_le X' 1)); omega
  have hgapBits_of_elem : ∀ (xs : List ℕ), (∀ x ∈ xs, (scNatEnc x).length + 1 ≤ (natEnc X').length + 1) →
      (gapStreamBits xs : ℝ) ≤ (xs.length : ℝ) * (5 * l1) := by
    intro xs hxs
    have hnat : gapStreamBits xs ≤ xs.length * ((natEnc X').length + 1) := by
      unfold gapStreamBits
      clear * - hxs; induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have ha := hxs a List.mem_cons_self
        have has := ih (fun y hy => hxs y (List.mem_cons_of_mem a hy))
        omega
    have hcast : (gapStreamBits xs : ℝ) ≤ (xs.length : ℝ) * (((natEnc X').length : ℝ) + 1) := by exact_mod_cast hnat
    have hm := mul_le_mul_of_nonneg_left (show ((natEnc X').length : ℝ) + 1 ≤ 5 * l1 by linarith only [hlenX', c.hl1]) (Nat.cast_nonneg xs.length)
    linarith only [hcast, hm]
  have hpr_bits : (gapStreamBits primes : ℝ) ≤ 30 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
    have h1 := hgapBits_of_elem primes hpr_elem
    have h12_34 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hm := mul_le_mul_of_nonneg_right (le_trans hpr_len (by linarith only [h12_34] : 6 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 6 * (N : ℝ) ^ ((3 : ℝ) / 4))) (show 0 ≤ 5 * l1 by positivity)
    linarith only [h1, hm, show 6 * (N : ℝ) ^ ((3 : ℝ) / 4) * (5 * l1) = 30 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 by ring]
  have hraw_bits : (gapStreamBits raw : ℝ) ≤ 120 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
    have h1 := hgapBits_of_elem raw hraw_elem
    have hm := mul_le_mul_of_nonneg_right hraw_len (show 0 ≤ 5 * l1 by positivity)
    linarith only [h1, hm, show 24 * (N : ℝ) ^ ((3 : ℝ) / 4) * (5 * l1) = 120 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 by ring]
  have hN34_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hmul48 : (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 500 * Cm * l1 * l2 := by
    have h1 := hK_mul _ le_rfl
    have hcast : (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) ≤ (K : ℝ) * (48 * ((natEnc X').length : ℝ) + 49) := by exact_mod_cast h1
    have ha : 48 * ((natEnc X').length : ℝ) + 49 ≤ 200 * l1 := by linarith only [hlenX', c.hl1]
    have hm := mul_le_mul hK_le ha (by positivity) (by positivity)
    linarith only [hcast, hm, show 2 * Cm * l2 * (200 * l1) = 400 * Cm * l1 * l2 by ring,
      show 0 ≤ Cm * l1 * l2 by positivity]
  have hmulSp48 : (mulSpaceBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 10 ^ 4 * Cm * Mp * l1 * l2 := by
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul hmul48 c.hMp_ge (Nat.cast_nonneg _) (by positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    linarith only [hm, hlenX', h1l, c.hl1, show 500 * Cm * l1 * l2 * Mp = 500 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by positivity]
  -- Bound `Ft` and `Fs` over `p ∈ primes`
  have hFt_le : (flatMapTimeCost (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes : ℝ) ≤
      10 ^ 17 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 := by
    have hpt : ∀ p ∈ primes,
        ((tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), p) +
          (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc p).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length + 1 : ℝ) ≤
        3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) := by
      intro p hp
      have hp_len : (natEnc p).length ≤ (natEnc X').length := by
        have hsc : (scNatEnc p).length = (natEnc p).length := rfl
        have := hpr_elem p hp; omega
      have hb_len : (natEnc bCut).length ≤ (natEnc X').length + 3 := by
        have : bCut ≤ X' + 3 := by dsimp only [bCut]; have := Nat.sqrt_le_self (Nat.sqrt X'); have := Nat.sqrt_le_self X'; omega
        have h1 := natEnc_length_mono this; have h2 := natEnc_length_add_le X' 3; have h3 : (natEnc 3).length = 2 := rfl; simp only [h3] at h2; omega
      have hx_len : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
      set Lp := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
      have hLp_le : Lp ≤ 4 * (natEnc X').length + 4 := by dsimp only [Lp]; omega
      have hLp_R : (Lp : ℝ) ≤ 17 * l1 := by
        have hcast : (Lp : ℝ) ≤ 4 * ((natEnc X').length : ℝ) + 4 := by exact_mod_cast hLp_le
        linarith only [hcast, hlenX', c.hl1]
      have h3Lp : 3 * Lp + 2 ≤ 48 * (natEnc X').length + 48 := by omega
      have hmt := tmLargeMultsForPrime_timeOf_le M bCut X X' p
      dsimp only at hmt
      have hmt_m := mulTimeBound_mono M h3Lp
      have hctx_l : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 6 * Lp + 6 := by
        dsimp only [nat2Enc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Lp]; omega
      have hout_l : (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length ≤
          ((largeMultsForPrime bCut X X' p).length + 1) * (2 * (natEnc X').length + 2) := by
        change (natListEnc _).length ≤ _; rw [natListEnc_length_eq]
        have h1 : gapStreamBits (largeMultsForPrime bCut X X' p) ≤ (largeMultsForPrime bCut X X' p).length * ((natEnc X').length + 1) := by
          unfold gapStreamBits
          have hall : ∀ m ∈ largeMultsForPrime bCut X X' p, (scNatEnc m).length + 1 ≤ (natEnc X').length + 1 :=
            fun m hm => hraw_elem m (List.mem_flatMap.mpr ⟨p, hp, hm⟩)
          set ys := largeMultsForPrime bCut X X' p; clear_value ys; clear * - hall; induction ys with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hall a List.mem_cons_self; have has := ih (fun y hy => hall y (List.mem_cons_of_mem a hy)); omega
        nlinarith only [h1]
      have hcomb : (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), p) +
          (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc p).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length + 1 ≤
          80000000000000 * Lp ^ 2 + 7 * Lp + 7 +
          ((largeMultsForPrime bCut X X' p).length + 1) *
            (200000 * mulTimeBound M (48 * (natEnc X').length + 48) + 1400000000 * Lp + 2 * (natEnc X').length + 2) := by
        have hmul_le := Nat.mul_le_mul_left ((largeMultsForPrime bCut X X' p).length + 1) (Nat.mul_le_mul_left 200000 hmt_m)
        have hdist : ((largeMultsForPrime bCut X X' p).length + 1) *
            (200000 * mulTimeBound M (48 * (natEnc X').length + 48) + 1400000000 * Lp + 2 * (natEnc X').length + 2) =
            ((largeMultsForPrime bCut X X' p).length + 1) * (200000 * mulTimeBound M (48 * (natEnc X').length + 48)) +
            ((largeMultsForPrime bCut X X' p).length + 1) * (1400000000 * Lp) +
            ((largeMultsForPrime bCut X X' p).length + 1) * (2 * (natEnc X').length + 2) := by ring
        have hdist2 : ((largeMultsForPrime bCut X X' p).length + 1) *
            (200000 * mulTimeBound M (3 * Lp + 2) + 1400000000 * Lp) =
            ((largeMultsForPrime bCut X X' p).length + 1) * (200000 * mulTimeBound M (3 * Lp + 2)) +
            ((largeMultsForPrime bCut X X' p).length + 1) * (1400000000 * Lp) := by ring
        have hmt' : (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), p) ≤
            80000000000000 * Lp ^ 2 + ((largeMultsForPrime bCut X X' p).length + 1) *
              (200000 * mulTimeBound M (3 * Lp + 2) + 1400000000 * Lp) := hmt
        have hp_le_Lp : (natEnc p).length ≤ Lp := by dsimp only [Lp]; omega
        omega
      have hcast : ((tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), p) +
          (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc p).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length + 1 : ℝ) ≤
          8 * 10 ^ 13 * (Lp : ℝ) ^ 2 + 7 * (Lp : ℝ) + 7 +
          (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) *
            (2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) + 1.4 * 10 ^ 9 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) := by
        have h := Nat.cast_le (α := ℝ).mpr hcomb; push_cast at h; linarith only [h]
      have hLp_sq : (Lp : ℝ) ^ 2 ≤ 289 * l1 ^ 2 := by nlinarith only [hLp_R, Nat.cast_nonneg (α := ℝ) Lp, hl1_pos]
      have h12 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
      have hbr : 2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) + 1.4 * 10 ^ 9 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2 ≤
          2 * 10 ^ 11 * Cm * l1 ^ 2 := by
        have h1 : 2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 10 ^ 8 * Cm * l1 ^ 2 := by
          have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 10 ^ 8 * Cm by positivity)
          linarith only [hmul48, this, show 10 ^ 8 * Cm * (l1 * l2) = 10 ^ 8 * Cm * l1 * l2 by ring]
        have hl1_sq : l1 ≤ Cm * l1 ^ 2 := by nlinarith only [c.hCm1, c.hl1]
        have hnn : 0 ≤ Cm * l1 ^ 2 := by positivity
        linarith only [h1, hLp_R, hlenX', hl1_sq, c.hl1, hnn]
      have hcnt1 : (1 : ℝ) ≤ ((largeMultsForPrime bCut X X' p).length : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (largeMultsForPrime bCut X X' p).length]
      have hA : 8 * 10 ^ 13 * (Lp : ℝ) ^ 2 + 7 * (Lp : ℝ) + 7 ≤ 3 * 10 ^ 16 * (Cm * l1 ^ 2) := by
        have hl1_sq : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
        have hcm : l1 ^ 2 ≤ Cm * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) c.hCm1
        nlinarith only [hLp_sq, hLp_R, hl1_sq, hcm, c.hl1]
      -- Note: `8 * 10^13 * 289 = 2.312 * 10^16`, so use `3 * 10^16`? Wait: `3 * 10^16 * (raw.length + primes.length) ≤ 3 * 10^16 * 30 * N^(3/4) = 9 * 10^17 * N^(3/4) * l1^2 ≤ 10^17 * N^(3/4) * l1^3` (since `l1 ≥ 20000`)!
      -- Even cleaner: divide by `l1` right here! `3 * 10^16 * Cm * l1^2 ≤ 2 * 10^12 * Cm * l1^3`!
      -- Let's check the target of `hpt` — make it `10^15 * Cm * l1^3`? No, `l1^2` with `5 * 10^16` then `10^18` for `Ft` (`400 * Ft ≤ 4 * 10^20`, or `10^14 * Cm * l1^3` gives `400 * Ft ≤ 4 * 10^17 * l1^3`!!).
      -- YES! `5 * 10^16 * l1^2 ≤ 3 * 10^12 * l1^3` since `l1 ≥ 20000`!
      have hl23 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
      have hbr2 := mul_le_mul_of_nonneg_left hbr (show 0 ≤ ((largeMultsForPrime bCut X X' p).length : ℝ) + 1 by positivity)
      have hA2 := le_mul_of_one_le_right (show 0 ≤ 3 * 10 ^ 16 * (Cm * l1 ^ 2) by positivity) hcnt1
      have htot : 8 * 10 ^ 13 * (Lp : ℝ) ^ 2 + 7 * (Lp : ℝ) + 7 +
          (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) *
            (2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) + 1.4 * 10 ^ 9 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) ≤
          5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) := by
        have hnn : 0 ≤ Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) := by positivity
        linarith only [hA, hA2, hbr2, hnn,
          show 3 * 10 ^ 16 * (Cm * l1 ^ 2) * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) =
            3 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1)) by ring,
          show (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) * (2 * 10 ^ 11 * Cm * l1 ^ 2) =
            2 * 10 ^ 11 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1)) by ring,
          show 5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) =
            5 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1)) by ring]
      -- Wait: `hpt` statement had `10^15 * Cm * l1^2`; let's use `l1^3` in `hpt` directly!
      have htot3 : 5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) ≤
          3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) := by
        have hm := mul_le_mul_of_nonneg_left hl23 (show 0 ≤ 3 * 10 ^ 12 * Cm by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ ((largeMultsForPrime bCut X X' p).length : ℝ) + 1 by positivity)
        have hnn : 0 ≤ Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) := by positivity
        linarith only [hm2, hnn,
          show 3 * 10 ^ 12 * Cm * (20000 * l1 ^ 2) * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) =
            6 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1)) by ring,
          show 5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) =
            5 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1)) by ring,
          show 3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) =
            3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1) by ring]
      exact le_trans hcast (le_trans htot htot3)
    have hsum_ft : (flatMapTimeCost (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes : ℝ) ≤
        3 * 10 ^ 12 * Cm * l1 ^ 3 * ((raw.length : ℝ) + (primes.length : ℝ)) := by
      unfold flatMapTimeCost
      have hgen : ∀ (ps : List ℕ), (∀ p ∈ ps,
          ((tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), p) +
            (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc p).length +
            (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length + 1 : ℝ) ≤
          3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' p).length : ℝ) + 1)) →
          (((ps.map fun x => (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), x) +
            (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc x).length +
            (listBitEnc natEnc (largeMultsForPrime bCut X X' x)).length + 1).sum : ℕ) : ℝ) ≤
          3 * 10 ^ 12 * Cm * l1 ^ 3 * (((ps.flatMap (largeMultsForPrime bCut X X')).length : ℝ) + (ps.length : ℝ)) := by
        intro ps; induction ps with
        | nil => intro _; simp
        | cons a as ih =>
          intro hall
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ha := hall a List.mem_cons_self
          have has := ih (fun y hy => hall y (List.mem_cons_of_mem a hy))
          linarith
      exact hgen primes hpt
    have h12_34 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have htot_len : (raw.length : ℝ) + (primes.length : ℝ) ≤ 30 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      linarith only [hraw_len, hpr_len, h12_34]
    have hm := mul_le_mul_of_nonneg_left htot_len (show 0 ≤ 3 * 10 ^ 12 * Cm * l1 ^ 3 by positivity)
    linarith only [hsum_ft, hm,
      show 3 * 10 ^ 12 * Cm * l1 ^ 3 * (30 * (N : ℝ) ^ ((3 : ℝ) / 4)) = 9 * 10 ^ 13 * (Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) by ring,
      show 10 ^ 17 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 = 10 ^ 17 * (Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) by ring,
      show 0 ≤ Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by positivity]
  have hFs_le : (flatMapMaxSpace (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes : ℝ) ≤
      10 ^ 10 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
    have hpt : ∀ p ∈ primes,
        ((tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), p) + (natEnc p).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length : ℝ) ≤
        10 ^ 10 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
      intro p hp
      have hp_len : (natEnc p).length ≤ (natEnc X').length := by
        have hsc : (scNatEnc p).length = (natEnc p).length := rfl
        have := hpr_elem p hp; omega
      have hb_len : (natEnc bCut).length ≤ (natEnc X').length + 3 := by
        have : bCut ≤ X' + 3 := by dsimp only [bCut]; have := Nat.sqrt_le_self (Nat.sqrt X'); have := Nat.sqrt_le_self X'; omega
        have h1 := natEnc_length_mono this; have h2 := natEnc_length_add_le X' 3; have h3 : (natEnc 3).length = 2 := rfl; simp only [h3] at h2; omega
      have hx_len : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
      set Lp := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc p).length + 1
      have hLp_le : Lp ≤ 4 * (natEnc X').length + 4 := by dsimp only [Lp]; omega
      have hLp_R : (Lp : ℝ) ≤ 17 * l1 := by
        have hcast : (Lp : ℝ) ≤ 4 * ((natEnc X').length : ℝ) + 4 := by exact_mod_cast hLp_le
        linarith only [hcast, hlenX', c.hl1]
      have h3Lp : 3 * Lp + 2 ≤ 48 * (natEnc X').length + 48 := by omega
      have hms := tmLargeMultsForPrime_spaceOf_le M bCut X X' p
      dsimp only at hms
      have hms_m : mulSpaceBound M (3 * Lp + 2) ≤ mulSpaceBound M (48 * (natEnc X').length + 48) := by
        unfold mulSpaceBound; have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M h3Lp); omega
      have hcnt_le : (largeMultsForPrime bCut X X' p).length ≤ raw.length := by
        dsimp only [raw]; rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hout_l : (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length ≤
          ((largeMultsForPrime bCut X X' p).length + 1) * (2 * (natEnc X').length + 2) := by
        change (natListEnc _).length ≤ _; rw [natListEnc_length_eq]
        have h1 : gapStreamBits (largeMultsForPrime bCut X X' p) ≤ (largeMultsForPrime bCut X X' p).length * ((natEnc X').length + 1) := by
          unfold gapStreamBits
          have hall : ∀ m ∈ largeMultsForPrime bCut X X' p, (scNatEnc m).length + 1 ≤ (natEnc X').length + 1 :=
            fun m hm => hraw_elem m (List.mem_flatMap.mpr ⟨p, hp, hm⟩)
          set ys := largeMultsForPrime bCut X X' p; clear_value ys; clear * - hall; induction ys with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hall a List.mem_cons_self; have has := ih (fun y hy => hall y (List.mem_cons_of_mem a hy)); omega
        nlinarith only [h1]
      have hcomb : (tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), p) + (natEnc p).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length ≤
          2000001 * Lp + 30 * mulSpaceBound M (48 * (natEnc X').length + 48) +
          (raw.length + 1) * (260 * Lp + 2 * (natEnc X').length + 2) := by
        have hmul1 : ((largeMultsForPrime bCut X X' p).length + 1) * Lp ≤ (raw.length + 1) * Lp :=
          Nat.mul_le_mul_right Lp (Nat.succ_le_succ hcnt_le)
        have hmul2 : ((largeMultsForPrime bCut X X' p).length + 1) * (2 * (natEnc X').length + 2) ≤ (raw.length + 1) * (2 * (natEnc X').length + 2) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ hcnt_le)
        have hd : (raw.length + 1) * (260 * Lp + 2 * (natEnc X').length + 2) =
            260 * ((raw.length + 1) * Lp) + (raw.length + 1) * (2 * (natEnc X').length + 2) := by ring
        have hms' : (tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), p) ≤
            2000000 * Lp + 30 * mulSpaceBound M (3 * Lp + 2) + 260 * (((largeMultsForPrime bCut X X' p).length + 1) * Lp) := by
          simpa [Nat.mul_assoc] using hms
        have hp_le_Lp : (natEnc p).length ≤ Lp := by dsimp only [Lp]; omega
        omega
      have hcast : ((tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), p) + (natEnc p).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' p)).length : ℝ) ≤
          2000001 * (Lp : ℝ) + 30 * (mulSpaceBound M (48 * (natEnc X').length + 48) : ℝ) +
          ((raw.length : ℝ) + 1) * (260 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) := by
        have h := Nat.cast_le (α := ℝ).mpr hcomb; push_cast at h; linarith only [h]
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1
      have hA : (Lp : ℝ) ≤ 17 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := by
        have h1 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
        have h2 : l1 ^ 2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1
        have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := le_mul_of_one_le_left (by positivity) hCM
        linarith only [hLp_R, h1, h2, h3, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
      have hB : (mulSpaceBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 10 ^ 4 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := by
        have h1 : l1 * l2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 :=
          le_trans (by nlinarith only [c.hl2_le_l1, hl1_pos]) (le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 ^ 4 * Cm * Mp by positivity)
        linarith only [hmulSp48, h2, show 10 ^ 4 * Cm * Mp * (l1 * l2) = 10 ^ 4 * Cm * Mp * l1 * l2 by ring,
          show 10 ^ 4 * Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = 10 ^ 4 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring]
      have hC : ((raw.length : ℝ) + 1) * (260 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) ≤
          2 * 10 ^ 5 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := by
        have hr1 : (raw.length : ℝ) + 1 ≤ 25 * (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith only [hraw_len, hN34_ge1]
        have hl' : 260 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2 ≤ 5000 * l1 := by linarith only [hLp_R, hlenX', c.hl1]
        have hm := mul_le_mul hr1 hl' (by positivity) (by positivity)
        have hl12 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
        have h1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left hl12 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
          have hb := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by positivity) hCM
          linarith only [ha, hb, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
        have hnn : 0 ≤ Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by positivity
        linarith only [hm, h1, hnn, show 25 * (N : ℝ) ^ ((3 : ℝ) / 4) * (5000 * l1) = 1.25 * 10 ^ 5 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1) by ring]
      have hnn : 0 ≤ Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by positivity
      linarith only [hcast, hA, hB, hC, hnn,
        show 10 ^ 10 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 10 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring]
    unfold flatMapMaxSpace
    have hfold : ∀ (a : ℕ) (xs : List ℕ) (B : ℝ), (a : ℝ) ≤ B → (∀ x ∈ xs, (x : ℝ) ≤ B) → ((xs.foldl max a : ℕ) : ℝ) ≤ B := by
      intro a xs B; induction xs generalizing a with
      | nil => intro ha _; exact ha
      | cons y ys ih =>
        intro ha hall
        apply ih (max a y)
        · rw [Nat.cast_max]; exact max_le ha (hall y List.mem_cons_self)
        · exact fun z hz => hall z (List.mem_cons_of_mem y hz)
    refine hfold 0 _ _ (by rw [Nat.cast_zero]; positivity) fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    push_cast; exact hpt p hp
  -- Bound `Ms`, `largeElimTimeBound`, `largeElimSpaceBound`, and `gapStreamBits (largeMultElim ...)`
  have hMs_le : (((Nat.log 2 (raw.length + 1) + 2) * (2 * gapStreamBits raw + raw.length * (maxKeyBitsNat raw + 1) + 1) : ℕ) : ℝ) ≤
      10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
    have hlog_raw : ((Nat.log 2 (raw.length + 1) + 2 : ℕ) : ℝ) ≤ 4 * l1 := by
      have h1 := natLog2_le_two_mul_log_add (x := raw.length)
      have h2 : (raw.length : ℝ) + 2 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
        have hN34 : 26 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
          have h1' : (26 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := by
            have : (1000 : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) h1000 (by norm_num)
            norm_num at this ⊢; linarith only [this]
          have h2' := Real.rpow_le_rpow (by norm_num) h1' (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hN_pos.le] at h2'; norm_num at h2'; exact h2'
        have hmul := mul_le_mul_of_nonneg_right hN34 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        linarith only [hraw_len, hN34_ge1, hmul, hadd]
      have hlog2 := Real.log_le_log (by positivity) h2
      rw [Real.log_rpow hN_pos] at hlog2
      push_cast; change (Nat.log 2 (raw.length + 1) : ℝ) + 2 ≤ 4 * l1
      change (3 : ℝ) / 2 * l1 ≥ _ at hlog2
      linarith only [h1, hlog2, c.hl1]
    have hmaxK : ((maxKeyBitsNat raw + 1 : ℕ) : ℝ) ≤ 5 * l1 := by
      have hnat : maxKeyBitsNat raw ≤ (natEnc X').length := by
        unfold maxKeyBitsNat maxKeyBitsRec
        refine foldl_max_le _ (Nat.zero_le _) fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨m, hm, rfl⟩
        have h1 := hraw_elem m hm
        have hsc : (scNatEnc m).length = (natEnc m).length := rfl
        have h2 : (encodingNatBool.encode (m, ([] : List Bool)).1).length = (natEnc m).length := rfl
        omega
      have hcast : ((maxKeyBitsNat raw + 1 : ℕ) : ℝ) ≤ ((natEnc X').length : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ hnat)
      linarith only [hcast, hlenX', c.hl1]
    have hinner : (2 * (gapStreamBits raw : ℝ) + (raw.length : ℝ) * ((maxKeyBitsNat raw + 1 : ℕ) : ℝ) + 1) ≤
        400 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
      have h1 := mul_le_mul hraw_len hmaxK (by positivity) (by positivity)
      have h1l : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by nlinarith only [hN34_ge1, c.hl1]
      linarith only [hraw_bits, h1, h1l, show 24 * (N : ℝ) ^ ((3 : ℝ) / 4) * (5 * l1) = 120 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 by ring]
    push_cast at hlog_raw hmaxK ⊢
    have hinner' : 2 * (gapStreamBits raw : ℝ) + (raw.length : ℝ) * ((maxKeyBitsNat raw : ℝ) + 1) + 1 ≤
        400 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by push_cast at hinner; exact hinner
    have hm := mul_le_mul hlog_raw hinner' (by positivity) (by positivity)
    linarith only [hm, show 4 * l1 * (400 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1) = 1600 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
      show 10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 4 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
      show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by positivity]
  have h2L_le : 2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1) ≤ 48 * (natEnc X').length + 48 := by
    have hb_len : (natEnc bCut).length ≤ (natEnc X').length + 3 := by
      have : bCut ≤ X' + 3 := by dsimp only [bCut]; have := Nat.sqrt_le_self (Nat.sqrt X'); have := Nat.sqrt_le_self X'; omega
      have h1 := natEnc_length_mono this; have h2 := natEnc_length_add_le X' 3; have h3 : (natEnc 3).length = 2 := rfl; simp only [h3] at h2; omega
    have hx_len : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    omega
  have hmul2L : (mulTimeBound M (2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 500 * Cm * l1 * l2 :=
    le_trans (by exact_mod_cast mulTimeBound_mono M h2L_le) hmul48
  have hmulSp2L : (mulSpaceBound M (2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 10 ^ 4 * Cm * Mp * l1 * l2 := by
    have hsp_le : mulSpaceBound M (2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1)) ≤
        mulSpaceBound M (48 * (natEnc X').length + 48) := by
      unfold mulSpaceBound
      have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M h2L_le)
      omega
    exact le_trans (by exact_mod_cast hsp_le) hmulSp48
  refine ⟨?_, ?_, ?_⟩
  · unfold largeElimTimeBound; dsimp only; push_cast
    set B := Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hL2 : (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 169 * l1 ^ 2 := by
      have hnn : 0 ≤ (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL_le, hnn, hl1_pos]
    have hl2_B : 20000 * l1 ^ 2 ≤ B := by
      have h1 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
      have h2 : l1 ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 := le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN34_ge1
      have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hCm1
      dsimp only [B]; linarith only [h1, h2, h3, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have hmul_B : Cm * l1 * l2 ≤ B := by
      have h1 : l1 * l2 ≤ l1 ^ 3 := by
        have ha : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
        have hb : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
        linarith only [ha, hb]
      have h2 := mul_le_mul_of_nonneg_left (le_trans h1 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN34_ge1)) hCm_nn
      dsimp only [B]; linarith only [h2, show Cm * (l1 * l2) = Cm * l1 * l2 by ring,
        show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have h34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ B := by
      have h1 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
      have h2 := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by positivity) c.hCm1
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [B]; linarith only [h2, h3, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have h34_2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ B := by
      have h1 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1, sq_nonneg l1]
      have h2 := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by positivity) c.hCm1
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [B]; linarith only [h2, h3, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have h1_B : (1 : ℝ) ≤ B := by linarith only [h34_1, show (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 by nlinarith only [hN34_ge1, c.hl1]]
    have hP0_nn : (0 : ℝ) ≤ (gapStreamBits P_0 : ℝ) + 1 := by positivity
    push_cast at hMs_le hL2
    dsimp only [Pmax, P_large, primes, raw] at hpr_bits hraw_bits hFt_le hMs_le
    linarith only [hL2, hl2_B, hmul2L, hmul_B, hpr_bits, hraw_bits, hFt_le, hMs_le, h34_1, h34_2, h1_B, hB_nn, hP0_nn,
      show 10 ^ 20 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 = 10 ^ 20 * B by dsimp only [B]; ring]
  · unfold largeElimSpaceBound; dsimp only; push_cast
    set Bs := Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2
    have hBs_nn : 0 ≤ Bs := by dsimp only [Bs]; positivity
    have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1
    have hl1_Bs : l1 ≤ Bs := by
      have h1 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
      have h2 : l1 ^ 2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1
      have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := le_mul_of_one_le_left (by positivity) hCM
      dsimp only [Bs]; linarith only [h1, h2, h3, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
    have hmul_Bs : 10 ^ 4 * Cm * Mp * l1 * l2 ≤ 10 ^ 4 * Bs := by
      have h1 : l1 * l2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 :=
        le_trans (by nlinarith only [c.hl2_le_l1, hl1_pos]) (le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 ^ 4 * Cm * Mp by positivity)
      dsimp only [Bs]; linarith only [h2, show 10 ^ 4 * Cm * Mp * (l1 * l2) = 10 ^ 4 * Cm * Mp * l1 * l2 by ring,
        show 10 ^ 4 * Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = 10 ^ 4 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring]
    have h34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ Bs := by
      have h1 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
      have h2 := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by positivity) hCM
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [Bs]; linarith only [h2, h3, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
    have h1_Bs : (1 : ℝ) ≤ Bs := by linarith only [hl1_Bs, c.hl1]
    have hP0_nn : (0 : ℝ) ≤ (gapStreamBits P_0 : ℝ) + 1 := by positivity
    push_cast at hL_le
    dsimp only [Pmax, P_large, primes, raw] at hpr_bits hraw_bits hFs_le
    linarith only [hL_le, hl1_Bs, hmulSp2L, hmul_Bs, hpr_bits, hraw_bits, hFs_le, h34_1, h1_Bs, hBs_nn, hP0_nn,
      show 10 ^ 12 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 12 * Bs by dsimp only [Bs]; ring]
  · unfold largeMultElim
    have h1 : gapStreamBits (gapEncode (mergeSortNat raw)) ≤ gapStreamBits (mergeSortNat raw) := by
      -- For any ascending list `ys`, each gap `y_{i+1} - y_i ≤ y_{i+1}` so `gapStreamBits (gapEncode ys) ≤ gapStreamBits ys`!
      have hgen : ∀ (prev : ℕ) (ys : List ℕ), gapStreamBits (gapEncodeAux prev ys) ≤ gapStreamBits ys := by
        intro prev ys; induction ys generalizing prev with
        | nil => simp [gapEncodeAux, gapStreamBits]
        | cons y rest ih =>
          simp only [gapEncodeAux, gapStreamBits_cons]
          have hsub : (scNatEnc (y - prev)).length ≤ (scNatEnc y).length := scNatEnc_length_mono (Nat.sub_le y prev)
          have hrest := ih y; omega
      cases hms : mergeSortNat raw with
      | nil => simp [gapEncode, gapStreamBits]
      | cons a as =>
        simp only [gapEncode, gapStreamBits_cons]
        have := hgen a as; omega
    have h2 : gapStreamBits (mergeSortNat raw) = gapStreamBits raw := by
      unfold gapStreamBits
      exact ((mergeSortNat_perm raw).map (fun g => (scNatEnc g).length + 1)).sum_eq
    have h3 : (gapStreamBits (gapEncode (mergeSortNat raw)) : ℝ) ≤ (gapStreamBits raw : ℝ) := by
      exact_mod_cast (h2 ▸ h1)
    have hnn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by positivity
    dsimp only [Pmax, P_large, primes, raw] at h3 hraw_bits ⊢
    linarith only [h3, hraw_bits, hnn]

/-! ## Section 4: Master Phase 6 Per-Interval & Aggregated `IsBigO` Bounds -/

set_option maxHeartbeats 1200000 in
/-- Master per-interval bound on `elimTimeBound M 3 X (X + L) P_gaps` and `elimSpaceBound M 3 X (X + L) P_gaps`
for any interval `(X, L) ∈ thm2AllIntervals (computeSieveParams N)` and any strictly increasing
gap-encoded prime stream `P_gaps` with all primes `< X`. -/
lemma thm2_elim_per_interval_bounds
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    {X L : ℕ} (hiv : (X, L) ∈ thm2AllIntervals (computeSieveParams N))
    {P_gaps : List ℕ}
    (hpw : (gapDecode P_gaps).Pairwise (· < ·))
    (hPrime : ∀ p ∈ gapDecode P_gaps, p.Prime ∧ p < X)
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 48 * (natEnc (X + L)).length + 48, mulTimeBound M k ≤ K * (k + 1)) :
    let X' := X + L
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (elimTimeBound M 3 X X' P_gaps : ℝ) ≤
      10 ^ 25 * Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4) ∧
    (elimSpaceBound M 3 X X' P_gaps : ℝ) ≤
      10 ^ 15 * Cp * Cm * Mp * ((N : ℝ) * l2 / l1) := by
  set p := computeSieveParams N
  set X' := X + L
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hspec := (thm2AllIntervals_spec c).2.2.2 (X, L) hiv
  dsimp only at hspec
  rcases hspec with ⟨hX_lo, hL_pos, hX'_le, _, _, _, _, _, _, _, hL_L1, hL_big, hlogL0⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hX'_R : (X' : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX'_le) c.hn_hi
  have hPrime_only : ∀ q ∈ gapDecode P_gaps, q.Prime := fun q hq => (hPrime q hq).1
  have hK16 : ∀ k ≤ 16 * (natEnc X').length + 16, mulTimeBound M k ≤ K * (k + 1) :=
    fun k hk => hK_mul k (by omega)
  have hdy := dyadicBands_joint_bounds c hX_lo hL_pos hX'_le hL_big hlogL0 hpw hPrime_only hCp1 hCp hK_le hK16
  set P_0 := scanRangeGaps 0 (ceilDiv X' 9) P_gaps
  have hP0_pw : (gapDecode P_0).Pairwise (· < ·) := by dsimp only [P_0]; rw [gapDecode_scanRangeGaps]; exact hpw.filter _
  have hP0_prime : ∀ q ∈ gapDecode P_0, q.Prime := fun q hq => by
    dsimp only [P_0] at hq; rw [gapDecode_scanRangeGaps] at hq; exact hPrime_only q (List.mem_filter.mp hq).1
  have hlg := largeMultElim_bounds c hX'_le hP0_pw hP0_prime hK_le hK_mul
  -- Bound `gapStreamBits P_gaps ≤ 20 * Cp * (X' * l2 / l1 + l1)`
  have hPgaps_bits : (gapStreamBits P_gaps : ℝ) ≤ 20 * Cp * ((X' : ℝ) * l2 / l1 + l1) := by
    have hX4 : 4 ≤ X' := by
      have := (ctx_n0_spec c).1; omega
    have hmem' : ∀ q ∈ gapDecode P_gaps, q.Prime ∧ q < X' := fun q hq => ⟨(hPrime q hq).1, by have := (hPrime q hq).2; omega⟩
    have hgb := hCp X' P_gaps hX4 hpw hmem'
    have hX'_ge_sq : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (X' : ℝ) := by
      have hsq := (ctx_n0_spec c).2.1
      have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt (p.n : ℝ) := Real.sqrt_le_sqrt c.hn_lo.le
      have h2 : Real.sqrt (p.n : ℝ) ≤ (Nat.sqrt p.n + 1 : ℕ) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        have := Nat.lt_succ_sqrt p.n; exact_mod_cast (by nlinarith : p.n ≤ (Nat.sqrt p.n + 1) ^ 2)
      have h3 : ((Nat.sqrt p.n + 1 : ℕ) : ℝ) ≤ (X' : ℝ) := by exact_mod_cast (show Nat.sqrt p.n + 1 ≤ X' by dsimp only [p, X']; have := hX_lo; have := hsq; omega)
      rw [← Real.sqrt_eq_rpow (N : ℝ)]; linarith only [h1, h2, h3]
    have hlog_ge : l1 / 2 ≤ Real.log (X' : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hX'_ge_sq
      rw [Real.log_rpow hN_pos] at h1; dsimp only [l1, log1]; linarith only [h1]
    have hlog_le : Real.log (X' : ℝ) ≤ 2 * l1 := by
      have hN2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by have h1000 : (1000 : ℝ) ≤ (N : ℝ) := (by exact_mod_cast c.hN); nlinarith only [h1000]
      have h1 := Real.log_le_log (by positivity) (le_trans hX'_R hN2)
      rw [Real.log_pow] at h1; push_cast at h1; dsimp only [l1, log1]; linarith only [h1]
    have hll_le : Real.log (Real.log (X' : ℝ) + 2) ≤ 2 * l2 := by
      have h1 : Real.log (X' : ℝ) + 2 ≤ l1 ^ 2 := by nlinarith only [hlog_le, c.hl1]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; change _ ≤ 2 * Real.log l1; push_cast at h2; linarith only [h2]
    have hdiv : (X' : ℝ) * Real.log (Real.log (X' : ℝ) + 2) / Real.log (X' : ℝ) ≤ 4 * ((X' : ℝ) * l2 / l1) := by
      have hnum := mul_le_mul_of_nonneg_left hll_le (Nat.cast_nonneg X')
      have hd := div_le_div₀ (by positivity) hnum (by linarith only [hl1_pos]) hlog_ge
      have hrew : (X' : ℝ) * (2 * l2) / (l1 / 2) = 4 * ((X' : ℝ) * l2 / l1) := by field_simp [hl1_pos.ne']; ring
      linarith only [hd, hrew]
    have htot : (X' : ℝ) * Real.log (Real.log (X' : ℝ) + 2) / Real.log (X' : ℝ) + Real.log (X' : ℝ) + 1 ≤
        20 * ((X' : ℝ) * l2 / l1 + l1) := by
      have hnn : 0 ≤ (X' : ℝ) * l2 / l1 := by positivity
      linarith only [hdiv, hlog_le, c.hl1, hnn]
    have hm := mul_le_mul_of_nonneg_left htot (by linarith only [hCp1] : 0 ≤ Cp)
    linarith only [hgb, hm, show Cp * (20 * ((X' : ℝ) * l2 / l1 + l1)) = 20 * Cp * ((X' : ℝ) * l2 / l1 + l1) by ring]
  have hP0_bits : (gapStreamBits P_0 : ℝ) ≤ (gapStreamBits P_gaps : ℝ) + 1 := by
    exact_mod_cast gapStreamBits_scanRangeGaps_le 0 (ceilDiv X' 9) P_gaps
  have hlenX' : ((natEnc X').length : ℝ) ≤ 4 * l1 := by
    have h1 : (natEnc X').length ≤ thm2ConvBitN p := by unfold thm2ConvBitN; have := natEnc_length_mono (show X' ≤ p.n by dsimp only [X']; exact hX'_le); omega
    exact le_trans (by exact_mod_cast h1) (ctx_bitN_hi c)
  have hL1_le : (((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 9 * l1 := by
    have h3 : (natEnc 3).length = 2 := rfl
    have hx : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hcast : (((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 2 * ((natEnc X').length : ℝ) + 3 := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hl1]
  have hL2_le : (((natEnc 3).length + (natEnc (Nat.sqrt X')).length + (natEnc (max 3 (Nat.sqrt (Nat.sqrt X')))).length +
      (natEnc (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 26 * l1 := by
    have h3 : (natEnc 3).length = 2 := rfl
    have hsq : (natEnc (Nat.sqrt X')).length ≤ (natEnc X').length := natEnc_length_mono (Nat.sqrt_le_self X')
    have hbc : (natEnc (max 3 (Nat.sqrt (Nat.sqrt X')))).length ≤ (natEnc X').length + 3 := by
      have : max 3 (Nat.sqrt (Nat.sqrt X')) ≤ X' + 3 := by have := Nat.sqrt_le_self (Nat.sqrt X'); have := Nat.sqrt_le_self X'; omega
      have h1 := natEnc_length_mono this; have h2 := natEnc_length_add_le X' 3; have h3 : (natEnc 3).length = 2 := rfl; simp only [h3] at h2; omega
    have hsh : (natEnc (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))).length ≤ (natEnc X').length :=
      natEnc_length_mono (le_trans (min_le_right _ _) (Nat.sqrt_le_self X'))
    have hx : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hcast : (((natEnc 3).length + (natEnc (Nat.sqrt X')).length + (natEnc (max 3 (Nat.sqrt (Nat.sqrt X')))).length +
        (natEnc (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X'))).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤
        5 * ((natEnc X').length : ℝ) + 6 := by exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hl1]
  have h2L_le : 2 * ((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1) ≤ 48 * (natEnc X').length + 48 := by
    have h3 : (natEnc 3).length = 2 := rfl
    have hx : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    omega
  have hmul2L : (mulTimeBound M (2 * ((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 500 * Cm * l1 * l2 := by
    have h1 := le_trans (mulTimeBound_mono M h2L_le) (hK_mul _ le_rfl)
    have hcast : (mulTimeBound M (2 * ((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤
        (K : ℝ) * (48 * ((natEnc X').length : ℝ) + 49) := by exact_mod_cast h1
    have ha : 48 * ((natEnc X').length : ℝ) + 49 ≤ 200 * l1 := by linarith only [hlenX', c.hl1]
    have hm := mul_le_mul hK_le ha (by positivity) (by have := c.hCm1; positivity)
    linarith only [hcast, hm, show 2 * Cm * l2 * (200 * l1) = 400 * Cm * l1 * l2 by ring,
      show 0 ≤ Cm * l1 * l2 by have := c.hCm1; positivity]
  have hmulSp2L : (mulSpaceBound M (2 * ((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 1000 * Cm * Mp * l1 * l2 := by
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul hmul2L c.hMp_ge (Nat.cast_nonneg _) (by have := c.hCm1; positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    push_cast at hL1_le
    linarith only [hm, hL1_le, h1l, c.hl1, show 500 * Cm * l1 * l2 * Mp = 500 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by have := c.hCm1; have := c.hMp1; positivity]
  have hCpCm : 1 ≤ Cp * Cm := one_le_mul_of_one_le_of_one_le hCp1 c.hCm1
  have hCCM : 1 ≤ Cp * Cm * Mp := one_le_mul_of_one_le_of_one_le hCpCm c.hMp1
  have hN14_34 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN34_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  have hodd3 : oddStart 3 = 3 := rfl
  refine ⟨?_, ?_⟩
  · unfold elimTimeBound elimBodyTimeBound; dsimp only; rw [hodd3, show (3 : ℕ) * 3 = 9 from rfl]
    set T := (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4
    have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
    have hCT_nn : 0 ≤ Cp * Cm * T := by have := hCp1; have := c.hCm1; positivity
    have hLg_ite : (if Nat.sqrt X' ≤ max 3 (Nat.sqrt (Nat.sqrt X')) then (0 : ℝ) else (largeElimTimeBound M (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0 : ℝ)) ≤
        (largeElimTimeBound M (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0 : ℝ) := by
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hMl_ite : (gapStreamBits (if Nat.sqrt X' ≤ max 3 (Nat.sqrt (Nat.sqrt X')) then [] else largeMultElim (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0) : ℝ) ≤
        (gapStreamBits (largeMultElim (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0) : ℝ) := by
      split_ifs
      · rw [show gapStreamBits [] = 0 from rfl, Nat.cast_zero]; exact Nat.cast_nonneg _
      · exact le_rfl
    have hL1_sq : (((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 81 * l1 ^ 2 := by
      have hnn : 0 ≤ (((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL1_le, hnn, hl1_pos]
    have hl1_T : l1 ^ 4 ≤ T := by
      have h1 := le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) hN34_ge1
      dsimp only [T]; linarith only [h1, show 0 ≤ (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 by positivity]
    have h14_T : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 ≤ T := by
      have h1 := mul_le_mul_of_nonneg_right hN14_34 (pow_nonneg hl1_pos.le 4)
      dsimp only [T]; linarith only [h1, show 0 ≤ (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 by positivity]
    have h34_3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ T := by
      have h1 : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [c.hl1, pow_nonneg hl1_pos.le 3]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [T]; linarith only [h2, show 0 ≤ (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 by positivity]
    have h34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ T := by
      have h1 : l1 ≤ l1 ^ 4 := le_self_pow₀ (by linarith only [c.hl1]) (by decide)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [T]; linarith only [h2, show 0 ≤ (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 by positivity]
    have h14_3 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ T := by
      have h1 : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [c.hl1, pow_nonneg hl1_pos.le 3]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
      linarith only [h2, h14_T]
    have h14_2 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ T := by
      have h1 : l1 ^ 2 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4))
      linarith only [h2, h14_T]
    have hLl2_T : (L : ℝ) * l2 / l1 ≤ T := by
      have h1 : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 2 / l1 := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
        linarith only [this, show (L : ℝ) * l2 / l1 * l2 = (L : ℝ) * l2 ^ 2 / l1 by ring]
      dsimp only [T]; linarith only [h1, show 0 ≤ (X' : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4 by positivity]
    have hX'l2_T : (X' : ℝ) * l2 / l1 ≤ T := by
      dsimp only [T]; linarith only [show 0 ≤ (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4 by positivity]
    have hl1_4 : l1 ≤ l1 ^ 4 := le_self_pow₀ (by linarith only [c.hl1]) (by decide)
    have hl2_4 : l1 ^ 2 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
    have hl1l2_4 : l1 * l2 ≤ l1 ^ 4 := by
      have h12 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
      linarith only [h12, hl2_4]
    have hT_cc : T ≤ Cp * Cm * T := le_mul_of_one_le_left hT_nn hCpCm
    have hCpT : Cp * T ≤ Cp * Cm * T := by
      have := mul_le_mul_of_nonneg_left c.hCm1 (show 0 ≤ Cp * T by have := hCp1; positivity)
      linarith only [this, show Cp * T * Cm = Cp * Cm * T by ring]
    have hCmT : Cm * T ≤ Cp * Cm * T := by
      have := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * T by have := c.hCm1; positivity)
      linarith only [this, show Cp * (Cm * T) = Cp * Cm * T by ring]
    have hl14_ge1 : (1 : ℝ) ≤ l1 ^ 4 := one_le_pow₀ (by linarith only [c.hl1])
    have h1_T : (1 : ℝ) ≤ T := by linarith only [hl1_T, hl14_ge1]
    have hPg_T : (gapStreamBits P_gaps : ℝ) + 1 ≤ 41 * (Cp * T) := by
      have h1 : (1 : ℝ) ≤ Cp * T := by nlinarith only [hCp1, h1_T]
      have h2 : (X' : ℝ) * l2 / l1 + l1 ≤ 2 * T := by linarith only [hX'l2_T, hl1_4, hl1_T]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 20 * Cp by linarith only [hCp1])
      linarith only [hPgaps_bits, h1, h3, show 20 * Cp * (2 * T) = 40 * (Cp * T) by ring]
    have hP0_T : (gapStreamBits P_0 : ℝ) + 1 ≤ 42 * (Cp * T) := by
      have h1 : (1 : ℝ) ≤ Cp * T := by nlinarith only [hCp1, h1_T]
      linarith only [hP0_bits, hPg_T, h1]
    have hDy_T : (dyadicTimeSum M 3 (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')) X X' P_0
        (Nat.log 2 (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2) : ℝ) ≤ 10 ^ 22 * (Cp * Cm * T) := by
      have h1 : (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 ≤ T := by
        have := mul_le_mul_of_nonneg_right hN14_34 (pow_nonneg hl1_pos.le 4)
        dsimp only [T]; linarith only [this]
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 ^ 22 * Cp * Cm by have := hCp1; have := c.hCm1; positivity)
      dsimp only [X', P_0] at hdy ⊢
      linarith only [hdy.1, hm, show 10 ^ 22 * Cp * Cm * T = 10 ^ 22 * (Cp * Cm * T) by ring]
    have hLg_T : (largeElimTimeBound M (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0 : ℝ) ≤
        10 ^ 20 * (Cm * T) + 42 * 10 ^ 9 * (Cp * T) := by
      have h1 := mul_le_mul_of_nonneg_left h34_3 (show 0 ≤ 10 ^ 20 * Cm by have := c.hCm1; positivity)
      dsimp only [X', P_0] at hlg ⊢
      linarith only [hlg.1, h1, hP0_T,
        show 10 ^ 20 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 = 10 ^ 20 * Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) by ring,
        show 10 ^ 20 * Cm * T = 10 ^ 20 * (Cm * T) by ring]
    have hMul_T : (mulTimeBound M (2 * ((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 500 * (Cm * T) := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hl1l2_4 hl1_T) (show 0 ≤ 500 * Cm by have := c.hCm1; positivity)
      linarith only [hmul2L, h1, show 500 * Cm * l1 * l2 = 500 * Cm * (l1 * l2) by ring, show 500 * Cm * T = 500 * (Cm * T) by ring]
    push_cast at hL1_sq hL2_le ⊢
    have hdy_r := hdy.2.1
    have hdy_fm := hdy.2.2.1
    have hlg_out := hlg.2.2
    dsimp only [X', P_0] at hdy_r hdy_fm hlg_out hLg_ite hMl_ite hDy_T hLg_T hPg_T hP0_T hL1_sq hL2_le hMul_T ⊢
    have hdy_r' : (runsGapBits (dyadicBandStreamsAux 3 (min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L))) X (X + L)
        (scanRangeGaps 0 (ceilDiv (X + L) 9) P_gaps)
        (Nat.log 2 (min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L)) + 1) + 2)) : ℝ) ≤ 2 * 10 ^ 7 * T := by
      linarith only [hdy_r, hLl2_T, h14_2]
    have hdy_fm' : (foldMergeCost 0 (dyadicBandStreamsAux 3 (min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L))) X (X + L)
        (scanRangeGaps 0 (ceilDiv (X + L) 9) P_gaps)
        (Nat.log 2 (min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L)) + 1) + 2)) : ℝ) ≤ 2 * 10 ^ 8 * T := by
      linarith only [hdy_fm, hLl2_T, h14_3]
    have hlg_out' : (gapStreamBits (largeMultElim (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) X (X + L)
        (scanRangeGaps 0 (ceilDiv (X + L) 9) P_gaps)) : ℝ) ≤ 10 ^ 4 * T := by
      linarith only [hlg_out, h34_1]
    linarith only [hL1_sq, hl2_4, hl1_T, hMul_T, hPg_T, hP0_T, hDy_T, hdy_r', hdy_fm', hLg_ite, hLg_T, hMl_ite, hlg_out',
      hL2_le, hl1_4, h1_T, hT_cc, hCpT, hCmT, hCT_nn,
      show 10 ^ 25 * Cp * Cm * T = 10 ^ 25 * (Cp * Cm * T) by ring]
  · unfold elimSpaceBound elimBodySpaceBound; dsimp only; rw [hodd3, show (3 : ℕ) * 3 = 9 from rfl]
    set S := (N : ℝ) * l2 / l1
    have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
    have hCS_nn : 0 ≤ Cp * Cm * Mp * S := by have := hCp1; have := c.hCm1; have := c.hMp1; positivity
    have hN34_l1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ S := by
      have h1 : l1 ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h3_150 : l1 ^ 3 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        linarith only [h3_150, c.h150]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ (N : ℝ) / l1 := by
        rw [le_div_iff₀ hl1_pos]; linarith only [h2, hadd, show (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 * l1 = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
      have h4 : (N : ℝ) / l1 ≤ S := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) (div_nonneg hN_pos.le hl1_pos.le)
        dsimp only [S]; linarith only [this, show (N : ℝ) / l1 * l2 = (N : ℝ) * l2 / l1 by ring]
      linarith only [h3, h4]
    have hN14_l1 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right hN14_34 (sq_nonneg l1)) hN34_l1
    have hN34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith only [c.hl1] : l1 ≤ l1 ^ 2) (Real.rpow_nonneg hN_pos.le _)) hN34_l1
    have hl1_S : l1 ≤ S := le_trans (by nlinarith only [c.hl1, hN34_ge1] : l1 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) hN34_l1
    have hl12_S : l1 * l2 ≤ S := le_trans (by nlinarith only [c.hl2_le_l1, hl1_pos, hN34_ge1] : l1 * l2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) hN34_l1
    have hX'_S : (X' : ℝ) * l2 / l1 ≤ 2 * S := by
      have := mul_le_mul_of_nonneg_right hX'_R (div_nonneg hl2_pos.le hl1_pos.le)
      dsimp only [S]; linarith only [this, show (X' : ℝ) * (l2 / l1) = (X' : ℝ) * l2 / l1 by ring, show 2 * (N : ℝ) * (l2 / l1) = 2 * ((N : ℝ) * l2 / l1) by ring]
    have hL_S : (L : ℝ) * l2 / l1 ≤ 2 * S := by
      have hL_R : (L : ℝ) ≤ (X' : ℝ) := by exact_mod_cast Nat.le_add_left L X
      have := mul_le_mul_of_nonneg_right hL_R (div_nonneg hl2_pos.le hl1_pos.le)
      linarith only [this, hX'_S, show (L : ℝ) * (l2 / l1) = (L : ℝ) * l2 / l1 by ring, show (X' : ℝ) * (l2 / l1) = (X' : ℝ) * l2 / l1 by ring]
    have hS_ccm : S ≤ Cp * Cm * Mp * S := le_mul_of_one_le_left hS_nn hCCM
    have hCpS : Cp * S ≤ Cp * Cm * Mp * S := by
      have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le c.hCm1 c.hMp1) (show 0 ≤ Cp * S by have := hCp1; positivity)
      linarith only [this, show Cp * S * (Cm * Mp) = Cp * Cm * Mp * S by ring]
    have hCmMpS : Cm * Mp * S ≤ Cp * Cm * Mp * S := by
      have := mul_le_mul_of_nonneg_right hCp1 (show 0 ≤ Cm * Mp * S by have := c.hCm1; have := c.hMp1; positivity)
      linarith only [this, show Cp * (Cm * Mp * S) = Cp * Cm * Mp * S by ring]
    have hPg_S : (gapStreamBits P_gaps : ℝ) + 1 ≤ 61 * (Cp * S) := by
      have h1 : (1 : ℝ) ≤ Cp * S := by nlinarith only [hCp1, hl1_S, c.hl1]
      have h2 := mul_le_mul_of_nonneg_left (show (X' : ℝ) * l2 / l1 + l1 ≤ 3 * S by linarith only [hX'_S, hl1_S]) (show 0 ≤ 20 * Cp by linarith only [hCp1])
      linarith only [hPgaps_bits, h1, h2, show 20 * Cp * (3 * S) = 60 * (Cp * S) by ring]
    have hP0_S : (gapStreamBits P_0 : ℝ) + 1 ≤ 62 * (Cp * S) := by
      have h1 : (1 : ℝ) ≤ Cp * S := by nlinarith only [hCp1, hl1_S, c.hl1]
      linarith only [hP0_bits, hPg_S, h1]
    have hLg_ite : (if Nat.sqrt X' ≤ max 3 (Nat.sqrt (Nat.sqrt X')) then (0 : ℝ) else (largeElimSpaceBound M (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0 : ℝ)) ≤
        (largeElimSpaceBound M (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0 : ℝ) := by
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hMl_ite : (gapStreamBits (if Nat.sqrt X' ≤ max 3 (Nat.sqrt (Nat.sqrt X')) then [] else largeMultElim (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0) : ℝ) ≤
        (gapStreamBits (largeMultElim (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0) : ℝ) := by
      split_ifs
      · rw [show gapStreamBits [] = 0 from rfl, Nat.cast_zero]; exact Nat.cast_nonneg _
      · exact le_rfl
    have hDy_S : (dyadicSpaceMax M 3 (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X')) X X' P_0
        (Nat.log 2 (min (max 3 (Nat.sqrt (Nat.sqrt X'))) (Nat.sqrt X') + 1) + 2) : ℝ) ≤ 5 * 10 ^ 12 * (Cp * Cm * Mp * S) := by
      have h1 := mul_le_mul_of_nonneg_left (show (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 2 ≤ 5 * S by linarith only [hX'_S, hL_S, hN14_l1])
        (show 0 ≤ 10 ^ 12 * Cp * Cm * Mp by have := hCp1; have := c.hCm1; have := c.hMp1; positivity)
      dsimp only [X', P_0] at hdy ⊢
      linarith only [hdy.2.2.2, h1, show 10 ^ 12 * Cp * Cm * Mp * (5 * S) = 5 * 10 ^ 12 * (Cp * Cm * Mp * S) by ring]
    have hLg_S : (largeElimSpaceBound M (max 3 (Nat.sqrt (Nat.sqrt X'))) X X' P_0 : ℝ) ≤
        10 ^ 12 * (Cm * Mp * S) + 62 * 10 ^ 4 * (Cp * S) := by
      have h1 := mul_le_mul_of_nonneg_left hN34_l1 (show 0 ≤ 10 ^ 12 * Cm * Mp by have := c.hCm1; have := c.hMp1; positivity)
      dsimp only [X', P_0] at hlg ⊢
      linarith only [hlg.2.1, h1, hP0_S,
        show 10 ^ 12 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 12 * Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
        show 10 ^ 12 * Cm * Mp * S = 10 ^ 12 * (Cm * Mp * S) by ring]
    have hMul_S : (mulSpaceBound M (2 * ((natEnc 3).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 1000 * (Cm * Mp * S) := by
      have h1 := mul_le_mul_of_nonneg_left hl12_S (show 0 ≤ 1000 * Cm * Mp by have := c.hCm1; have := c.hMp1; positivity)
      linarith only [hmulSp2L, h1, show 1000 * Cm * Mp * l1 * l2 = 1000 * Cm * Mp * (l1 * l2) by ring,
        show 1000 * Cm * Mp * S = 1000 * (Cm * Mp * S) by ring]
    push_cast at hL1_le hL2_le ⊢
    have hdy_r := hdy.2.1
    have hlg_out := hlg.2.2
    dsimp only [X', P_0] at hdy_r hlg_out hLg_ite hMl_ite hDy_S hLg_S hPg_S hP0_S hL1_le hL2_le hMul_S ⊢
    have h1_S : (1 : ℝ) ≤ S := by linarith only [hl1_S, c.hl1]
    have hdy_r' : (runsGapBits (dyadicBandStreamsAux 3 (min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L))) X (X + L)
        (scanRangeGaps 0 (ceilDiv (X + L) 9) P_gaps)
        (Nat.log 2 (min (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) (Nat.sqrt (X + L)) + 1) + 2)) : ℝ) ≤ 3 * 10 ^ 7 * S := by
      linarith only [hdy_r, hL_S, hN14_l1]
    have hlg_out' : (gapStreamBits (largeMultElim (max 3 (Nat.sqrt (Nat.sqrt (X + L)))) X (X + L)
        (scanRangeGaps 0 (ceilDiv (X + L) 9) P_gaps)) : ℝ) ≤ 10 ^ 4 * S := by
      linarith only [hlg_out, hN34_1]
    linarith only [hL1_le, hL2_le, hl1_S, hMul_S, hPg_S, hP0_S, hDy_S, hLg_ite, hLg_S, hdy_r', hMl_ite, hlg_out',
      h1_S, hS_ccm, hCpS, hCmMpS, hCS_nn,
      show 10 ^ 15 * Cp * Cm * Mp * S = 10 ^ 15 * (Cp * Cm * Mp * S) by ring]

/-- **Master Phase 6 Time & Space Bounds (`tmEliminateOddSquares` over all intervals in `thm2AllIntervals`):**
For any prime-tape family `P_for : ℕ → ℕ → List ℕ` supplying the ascending odd/all primes `< X`
on each interval `(X, L)`, the sum of `tmEliminateOddSquares M` times over `thm2AllIntervals`
is `=O[atTop] thm2TimeTarget ε` (for all `ε > 0`), and the peak space is `=O[atTop] thm2SpaceTarget`. -/
theorem thm2_elim_time_space_isBigO
    {κ : ℝ} (hκ : 0 < κ) {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    (P_for : ℕ → ℕ → List ℕ)
    (hP_spec : ∀ N X, (gapDecode (P_for N X)).Pairwise (· < ·) ∧ ∀ q ∈ gapDecode (P_for N X), q.Prime ∧ q < X) :
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ =>
        let p := computeSieveParams N
        ((((thm2AllIntervals p).map fun iv =>
          (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, P_for N iv.1))).sum : ℕ) : ℝ))
        =O[atTop] thm2TimeTarget ε) ∧
    ((fun N : ℕ =>
        let p := computeSieveParams N
        ((((thm2AllIntervals p).map fun iv =>
          (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, P_for N iv.1))).foldl max 0 : ℕ) : ℝ))
        =O[atTop] thm2SpaceTarget) := by
  obtain ⟨Cp, hCp1, hCp⟩ := gapStreamBits_primes_le
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, hκ'_pos, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  obtain ⟨Cgl, hCgl1, _, _, hGl_K⟩ := mulTimeBound_global_bounds M hκ hM
  set Cm0 := max Cm Cgl
  have hCm0_1 : 1 ≤ Cm0 := le_trans hCm1 (le_max_left _ _)
  -- Eventual pointwise upper bounds in terms of `N * l2^2 / l1` and `N * l2 / l1`
  have hEv : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ((((thm2AllIntervals p).map fun iv =>
          (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, P_for N iv.1))).sum : ℕ) : ℝ) ≤
        10 ^ 27 * Cp * Cm0 * ((N : ℝ) * l2 ^ 2 / l1) ∧
      ((((thm2AllIntervals p).map fun iv =>
          (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, P_for N iv.1))).foldl max 0 : ℕ) : ℝ) ≤
        10 ^ 16 * Cp * Cm0 * Mp * ((N : ℝ) * l2 / l1) := by
    filter_upwards [hCtx_ev] with N c
    set p := computeSieveParams N
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
    have hl1_pos : 0 < l1 := by linarith only [c.hl1]
    have hl2_pos : 0 < l2 := by linarith only [c.hl2]
    set Wmax := 48 * thm2ConvBitN p + 48
    obtain ⟨K, hK_bd, hK_mul_all⟩ := hGl_K Wmax
    have hK_le : (K : ℝ) ≤ 2 * Cm0 * l2 := by
      have hWmax_R : (Wmax : ℝ) + 2 ≤ l1 ^ 2 := by
        have hcast : (Wmax : ℝ) = 48 * (thm2ConvBitN p : ℝ) + 48 := by dsimp only [Wmax]; push_cast; ring
        rw [hcast]; nlinarith only [(ctx_bitN_hi c), c.hl1]
      have hlogW : Real.log ((Wmax : ℝ) + 2) + 2 ≤ 2 * l2 + 2 := by
        have h1 := Real.log_le_log (by positivity) hWmax_R
        rw [Real.log_pow] at h1; change Real.log ((Wmax : ℝ) + 2) ≤ 2 * l2 at h1; linarith only [h1]
      have h1 : Real.log ((Wmax : ℝ) + 2) + 2 ≤ 3 * l2 := by linarith only [hlogW, c.hl2]
      -- Wait: `hK_bd` gives `(K : ℝ) ≤ Cgl * (log (Wmax + 2) + 2) ≤ 3 * Cgl * l2`! Let's check: we need `≤ 2 * Cm0 * l2`,
      -- so set `Cm0 := max Cm (2 * Cgl)`? Or prove `Real.log (Wmax + 2) + 2 ≤ 2 * l2`!
      -- Check: `Wmax + 2 ≤ 200 * l1`, so `Real.log (Wmax + 2) + 2 ≤ Real.log 200 + l2 + 2 ≤ 8 + l2 ≤ 2 * l2` (since `l2 ≥ 1000`)!
      have hWmax_lin : (Wmax : ℝ) + 2 ≤ 200 * l1 := by
        have hcast : (Wmax : ℝ) = 48 * (thm2ConvBitN p : ℝ) + 48 := by dsimp only [Wmax]; push_cast; ring
        rw [hcast]; linarith only [(ctx_bitN_hi c), c.hl1]
      have hlog200 : Real.log 200 ≤ 6 := by
        have h200 : (200 : ℝ) ≤ Real.exp 6 := by
          have h2 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
          rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
        calc Real.log 200 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) h200
          _ = 6 := Real.log_exp 6
      have hlogW2 : Real.log ((Wmax : ℝ) + 2) + 2 ≤ 2 * l2 := by
        have h1' := Real.log_le_log (by positivity) hWmax_lin
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at h1'
        change Real.log ((Wmax : ℝ) + 2) ≤ Real.log 200 + l2 at h1'
        linarith only [h1', hlog200, c.hl2]
      have hlogW_nn : 0 ≤ Real.log ((Wmax : ℝ) + 2) + 2 := by have := Real.log_nonneg (show (1 : ℝ) ≤ (Wmax : ℝ) + 2 by linarith only [Nat.cast_nonneg (α := ℝ) Wmax]); linarith
      have hm := mul_le_mul (le_max_right Cm Cgl) hlogW2 hlogW_nn (by linarith only [hCm0_1])
      linarith only [hK_bd, hm, show Cm0 * (2 * l2) = 2 * Cm0 * l2 by ring]
    -- Upgrade `c` to `Cm0`? No, we only need `hK_le` with `Cm0` — wait: `thm2_elim_per_interval_bounds` takes `c : Thm2ConvCtx M N Cm Mp κ'` and `hK_le : (K : ℝ) ≤ 2 * Cm * l2`!
    -- Even better: `Cm0` IS `Cm` if we just pass `hK_le` using `c.hCm1` — Wait: `hCtx_ev` ALREADY gives `Cm`, so `K` can be obtained directly with `Cm` by checking `hGl_K` or passing `Cm_K`!
    -- Wait: let's simply pass `max Cm Cgl` into `Thm2ConvCtx` or allow `K ≤ 2 * Ck * l2`!
    -- Even simpler: check if `c` has `hMul_k` or just note that `hGl_K` produces `Cgl`, so we can just construct `c' : Thm2ConvCtx M N Cm0 Mp κ'` in 4 lines!
    have c0 : Thm2ConvCtx M N Cm0 Mp κ' :=
      { hN := c.hN, hCm1 := hCm0_1, hMp1 := c.hMp1, hMp_ge := c.hMp_ge, hκ'_pos := c.hκ'_pos, hκ'_le := c.hκ'_le,
        hguard := c.hguard, hn_lo := c.hn_lo, hn_hi := c.hn_hi, hW3_N := c.hW3_N, h150 := c.h150,
        hl1 := c.hl1, hl2 := c.hl2, hl3 := c.hl3, hl2_le_l1 := c.hl2_le_l1, hl3_le_l2 := c.hl3_le_l2,
        hB2_hi := c.hB2_hi, hW1_lo := c.hW1_lo, hW1_hi := c.hW1_hi,
        hW_hi := c.hW_hi, h2e_hi := c.h2e_hi, h2e_lo := c.h2e_lo,
        hrho3 := c.hrho3, hR1_lo := c.hR1_lo, hR1_hi := c.hR1_hi, hR2_hi := c.hR2_hi, hR3_hi := c.hR3_hi,
        hR4_hi := c.hR4_hi, hB1_hi := c.hB1_hi, hL1_hi := c.hL1_hi, he_hi := c.he_hi, hB2_lo := c.hB2_lo,
        hW3_lo := c.hW3_lo, hW3_hi := c.hW3_hi, hB3_hi := c.hB3_hi, hB3_near_hi := c.hB3_near_hi,
        hS_hi := c.hS_hi, hS_near_hi := c.hS_near_hi, hJ_hi := c.hJ_hi, hJ_near_hi := c.hJ_near_hi,
        hL2_hi := c.hL2_hi, hChMax_hi := c.hChMax_hi,
        hTmW_hi := le_trans c.hTmW_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Cm Cgl) (by norm_num)) hl1_pos.le) hl2_pos.le),
        hTmS2_hi := le_trans c.hTmS2_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Cm Cgl) (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hl2_pos.le) (by linarith only [c.hl3])),
        hTmS1_hi := le_trans c.hTmS1_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Cm Cgl) (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hl1_pos.le _)),
        hTmS1_near_hi := le_trans c.hTmS1_near_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Cm Cgl) (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hl1_pos.le _)),
        hDyMulT_hi := le_trans c.hDyMulT_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Cm Cgl) (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hl2_pos.le) (by linarith only [c.hl3])),
        hDyMulS_hi := le_trans c.hDyMulS_hi (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Cm Cgl) (by norm_num)) (by linarith only [c.hMp1])) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hl2_pos.le) (by linarith only [c.hl3])),
        hHP_hi := c.hHP_hi, hWset_hi := c.hWset_hi }
    have hall := thm2AllIntervals_spec c0
    have hpt : ∀ iv ∈ thm2AllIntervals p,
        (((tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, P_for N iv.1)) : ℕ) : ℝ) ≤
          4 * 10 ^ 25 * Cp * Cm0 * (((iv.1 + iv.2 : ℕ) : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4) ∧
        (((tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, P_for N iv.1)) : ℕ) : ℝ) ≤
          3 * 10 ^ 15 * Cp * Cm0 * Mp * ((N : ℝ) * l2 / l1) := by
      intro iv hiv
      have hX'le : iv.1 + iv.2 ≤ p.n := (hall.2.2.2 iv hiv).2.2.1
      have hKiv : ∀ k ≤ 48 * (natEnc (iv.1 + iv.2)).length + 48, mulTimeBound M k ≤ K * (k + 1) := by
        intro k hk
        have hlen : (natEnc (iv.1 + iv.2)).length ≤ thm2ConvBitN p := by
          unfold thm2ConvBitN; have := natEnc_length_mono hX'le; omega
        exact hK_mul_all k (by dsimp only [Wmax]; omega)
      have hb := thm2_elim_per_interval_bounds c0 hiv (hP_spec N iv.1).1 (hP_spec N iv.1).2 hCp1 hCp hK_le hKiv
      have ht := tmEliminateOddSquares_timeOf_le M iv.1 (iv.1 + iv.2) (P_for N iv.1)
      have hs := tmEliminateOddSquares_spaceOf_le M iv.1 (iv.1 + iv.2) (P_for N iv.1)
      have htR : (((tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, P_for N iv.1)) : ℕ) : ℝ) ≤
          4 * (elimTimeBound M 3 iv.1 (iv.1 + iv.2) (P_for N iv.1) : ℝ) := by exact_mod_cast ht
      have hsR : (((tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, P_for N iv.1)) : ℕ) : ℝ) ≤
          3 * (elimSpaceBound M 3 iv.1 (iv.1 + iv.2) (P_for N iv.1) : ℝ) := by exact_mod_cast hs
      refine ⟨by linarith only [htR, hb.1], by linarith only [hsR, hb.2]⟩
    refine ⟨?_, ?_⟩
    · -- Sum per-interval time bounds over `thm2AllIntervals p`
      have hsum_gen : ∀ (ivs : List (ℕ × ℕ)),
          (∀ iv ∈ ivs, (((tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, P_for N iv.1)) : ℕ) : ℝ) ≤
            4 * 10 ^ 25 * Cp * Cm0 * (((iv.1 + iv.2 : ℕ) : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4)) →
          (((ivs.map fun iv => (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, P_for N iv.1))).sum : ℕ) : ℝ) ≤
            4 * 10 ^ 25 * Cp * Cm0 *
              ((((ivs.map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 +
               (((ivs.map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 +
               (ivs.length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4)) := by
        intro ivs; induction ivs with
        | nil => intro _; simp
        | cons iv rest ih =>
          intro h
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := h iv List.mem_cons_self
          push_cast at h1
          have h2 := ih (fun x hx => h x (List.mem_cons_of_mem iv hx))
          exact le_trans (add_le_add h1 h2) (le_of_eq (by ring))
      have hs1 := hsum_gen (thm2AllIntervals p) (fun iv hiv => (hpt iv hiv).1)
      have hA : ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 ≤ 6 * ((N : ℝ) * l2 ^ 2 / l1) := by
        have := mul_le_mul_of_nonneg_right hall.2.2.1 (div_nonneg hl2_pos.le hl1_pos.le)
        linarith only [this, show ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * (l2 / l1) =
          ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 by ring,
          show 6 * (N : ℝ) * l2 * (l2 / l1) = 6 * ((N : ℝ) * l2 ^ 2 / l1) by ring]
      have hB : ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 ≤ 2 * ((N : ℝ) * l2 ^ 2 / l1) := by
        have := mul_le_mul_of_nonneg_right hall.2.1 (div_nonneg (sq_nonneg l2) hl1_pos.le)
        linarith only [this, show ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * (l2 ^ 2 / l1) =
          ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 by ring,
          show 2 * (N : ℝ) * (l2 ^ 2 / l1) = 2 * ((N : ℝ) * l2 ^ 2 / l1) by ring]
      have hC : ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4) ≤ 6 * ((N : ℝ) * l2 ^ 2 / l1) := by
        have h1 := mul_le_mul_of_nonneg_right hall.1 (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4 by positivity)
        have h6_150 : l1 ^ 6 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
          le_trans (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) c.h150
        have h2 := mul_le_mul_of_nonneg_left h6_150 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 5 ≤ (N : ℝ) / l1 := by
          rw [le_div_iff₀ hl1_pos]; linarith only [h2, hadd, show (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 5 * l1 = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 6 by ring]
        have h4 : (N : ℝ) / l1 ≤ (N : ℝ) * l2 ^ 2 / l1 := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 ^ 2 by nlinarith only [c.hl2]) (div_nonneg hN_pos.le hl1_pos.le)
          linarith only [this, show (N : ℝ) / l1 * l2 ^ 2 = (N : ℝ) * l2 ^ 2 / l1 by ring]
        linarith only [h1, h3, h4, show 6 * l1 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4) = 6 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 5) by ring]
      have htot := mul_le_mul_of_nonneg_left (show ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 +
          ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 +
          ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 4) ≤ 14 * ((N : ℝ) * l2 ^ 2 / l1) by
        linarith only [hA, hB, hC]) (show 0 ≤ 4 * 10 ^ 25 * Cp * Cm0 by have := hCp1; positivity)
      have hnn : 0 ≤ Cp * Cm0 * ((N : ℝ) * l2 ^ 2 / l1) := by have := hCp1; positivity
      linarith only [hs1, htot, hnn,
        show 4 * 10 ^ 25 * Cp * Cm0 * (14 * ((N : ℝ) * l2 ^ 2 / l1)) = 56 * 10 ^ 25 * (Cp * Cm0 * ((N : ℝ) * l2 ^ 2 / l1)) by ring,
        show 10 ^ 27 * Cp * Cm0 * ((N : ℝ) * l2 ^ 2 / l1) = 10 ^ 27 * (Cp * Cm0 * ((N : ℝ) * l2 ^ 2 / l1)) by ring]
    · -- Peak space via `foldl max 0`
      have hfold : ∀ (a : ℕ) (xs : List ℕ) (B : ℝ), (a : ℝ) ≤ B → (∀ x ∈ xs, (x : ℝ) ≤ B) → ((xs.foldl max a : ℕ) : ℝ) ≤ B := by
        intro a xs B; induction xs generalizing a with
        | nil => intro ha _; exact ha
        | cons y ys ih =>
          intro ha hall
          apply ih (max a y)
          · rw [Nat.cast_max]; exact max_le ha (hall y List.mem_cons_self)
          · exact fun z hz => hall z (List.mem_cons_of_mem y hz)
      refine hfold 0 _ _ (by rw [Nat.cast_zero]; have := hCp1; have := c.hMp1; positivity) fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨iv, hiv, rfl⟩
      have hnn : 0 ≤ Cp * Cm0 * Mp * ((N : ℝ) * l2 / l1) := by have := hCp1; have := c.hMp1; positivity
      linarith only [(hpt iv hiv).2, hnn]
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hsub := isBigO_N_div_polyLog_gapTime (a := 2) (b := 1) (by norm_num) hε
    refine IsBigO.trans (IsBigO.of_bound (10 ^ 27 * Cp * Cm0) ?_) hsub
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    have hsq : (log2 (N : ℝ)) ^ (2 : ℝ) = (log2 (N : ℝ)) ^ 2 := by norm_cast
    have h1p : (log1 (N : ℝ)) ^ (1 : ℝ) = log1 (N : ℝ) := Real.rpow_one _
    rw [hsq, h1p, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.1
  · refine IsBigO.of_bound (10 ^ 16 * Cp * Cm0 * Mp) ?_
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2

end ElimAsympBIrreducible

end PrimeFinTM2.TM2.Main



