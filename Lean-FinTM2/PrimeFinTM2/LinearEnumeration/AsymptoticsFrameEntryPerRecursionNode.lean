import PrimeFinTM2.LinearEnumeration.AsymptoticsEliminationDyadicBands

/-!
# Theorem 1: Per-Node Bounds of Large-Multiplier Elimination and of the Frame Entry `tmRecEvalLarge M`

Proves:
1. `thm1_largeMultElim_bounds`: bounds `largeElimTimeBound`, `largeElimSpaceBound`, and output
   `gapStreamBits` for `bCut = max aStart (Nat.sqrt (Nat.sqrt X'))` on any recursive node `(X, L)`.
2. `thm1_elimOddSquares_bounds`: master per-node bound on `tmEliminateOddSquaresFrom M` and
   `gapStreamBits (elimOddSquaresFrom A X (X + L) P_base)`.
3. `eventually_thm1_recEvalLarge_le`: master per-node bound on `tmRecEvalLarge M` combining
   `tmThm1IntervalParams`, `tmEvalCompressedInterval`, `tmThm1AM`, `tmEliminateOddSquaresFrom`,
   and `tmXorGapStreamIntoTape` (with Jensen `gapStreamSqBits_le_jensen` on `E_large`).
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section Thm1ElimBIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-! ## Section 1: Large-Multiplier Elimination (`largeMultElim`) -/

set_option maxHeartbeats 1600000 in
/-- Large-multiplier elimination bounds (`largeElimTimeBound`, `largeElimSpaceBound`, and output
`gapStreamBits`) for `bCut = max aStart (Nat.sqrt (Nat.sqrt X'))` on any Theorem 1 node `(X, L)`. -/
lemma thm1_largeMultElim_bounds
    {M : MulSpec} {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    {P_0 : List ℕ}
    (hpw0 : (gapDecode P_0).Pairwise (· < ·))
    (hPrime0 : ∀ q ∈ gapDecode P_0, q.Prime)
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 48 * (natEnc (X + L)).length + 48, mulTimeBound M k ≤ K * (k + 1)) :
    let p := computeSieveParams N
    let X' := X + L
    let bCut := max (oddStart (thm1AM p.K M_val)) (Nat.sqrt (Nat.sqrt X'))
    let l1 := log1 (N : ℝ)
    (largeElimTimeBound M bCut X X' P_0 : ℝ) ≤
      10 ^ 20 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 + 10 ^ 9 * ((gapStreamBits P_0 : ℝ) + 1) ∧
    (largeElimSpaceBound M bCut X X' P_0 : ℝ) ≤
      10 ^ 12 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 + 10 ^ 4 * ((gapStreamBits P_0 : ℝ) + 1) ∧
    (gapStreamBits (largeMultElim bCut X X' P_0) : ℝ) ≤
      10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
  set p := computeSieveParams N
  set X' := X + L
  set aStart := oddStart (thm1AM p.K M_val)
  set bCut := max aStart (Nat.sqrt (Nat.sqrt X'))
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hf := thm1_elim_interval_facts c hinv; dsimp only at hf
  rcases hf with ⟨_, hX'_le, hX'_R, _, _, _, _, _, haStart3, _, _, hmax_eq, _, _, _, hlenX'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hbCut3 : 3 ≤ bCut := le_trans haStart3 (le_max_left _ _)
  have hbCut_sq_ge : Nat.sqrt X' < 2 * (bCut * bCut) := by
    have h1 : Nat.sqrt X' < (bCut + 1) * (bCut + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_sqrt (Nat.sqrt X')) (Nat.mul_le_mul (Nat.succ_le_succ (le_max_right _ _)) (Nat.succ_le_succ (le_max_right _ _)))
    have h2 : (bCut + 1) * (bCut + 1) ≤ 2 * (bCut * bCut) := by nlinarith only [hbCut3]
    omega
  set Pmax := ceilDiv X' (bCut * bCut)
  have hPmax_le : (Pmax : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : Pmax ≤ X' / (bCut * bCut) + 1 := by
      unfold Pmax ceilDiv; have hb2 : 0 < bCut * bCut := Nat.mul_pos (by omega) (by omega)
      have hd := Nat.div_add_mod X' (bCut * bCut); have hm := Nat.mod_lt X' hb2
      have : X' + bCut * bCut - 1 < (bCut * bCut) * (X' / (bCut * bCut) + 2) := by
        have hr : (bCut * bCut) * (X' / (bCut * bCut) + 2) = (bCut * bCut) * (X' / (bCut * bCut)) + 2 * (bCut * bCut) := by ring
        omega
      have := Nat.div_lt_of_lt_mul this; omega
    by_cases hX0 : X' = 0
    · have h0 : Pmax = 0 := by unfold Pmax ceilDiv; rw [hX0, zero_add]; have hb2 : 1 ≤ bCut * bCut := Nat.mul_pos (by omega) (by omega); exact Nat.div_eq_of_lt (by omega)
      rw [h0]; simp; positivity
    · have hX'_pos : (0 : ℝ) < (X' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
      have hden_ge : Real.sqrt (X' : ℝ) / 2 ≤ ((bCut * bCut : ℕ) : ℝ) := by
        have hsq_lt : (X' : ℝ) < ((Nat.sqrt X' + 1 : ℕ) : ℝ) ^ 2 := by
          have hlt := Nat.lt_succ_sqrt X'
          exact_mod_cast (by clear * - hlt; nlinarith : X' < (Nat.sqrt X' + 1) ^ 2)
        have hsq_le : Real.sqrt (X' : ℝ) ≤ (Nat.sqrt X' : ℝ) + 1 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by push_cast at hsq_lt; linarith only [hsq_lt]⟩
        have hcast : (Nat.sqrt X' : ℝ) + 1 ≤ 2 * ((bCut * bCut : ℕ) : ℝ) := by exact_mod_cast hbCut_sq_ge
        linarith only [hsq_le, hcast]
      have hdiv_le : ((X' / (bCut * bCut) : ℕ) : ℝ) ≤ 2 * Real.sqrt (X' : ℝ) := by
        have ha : ((X' / (bCut * bCut) : ℕ) : ℝ) ≤ (X' : ℝ) / ((bCut * bCut : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X' (bCut * bCut)
        have hsq_pos : 0 < Real.sqrt (X' : ℝ) := Real.sqrt_pos.mpr hX'_pos
        have hb : (X' : ℝ) / ((bCut * bCut : ℕ) : ℝ) ≤ (X' : ℝ) / (Real.sqrt (X' : ℝ) / 2) :=
          div_le_div_of_nonneg_left hX'_pos.le (by positivity) hden_ge
        have hc : (X' : ℝ) / (Real.sqrt (X' : ℝ) / 2) = 2 * Real.sqrt (X' : ℝ) := by
          rw [div_eq_iff (by positivity)]; have := Real.mul_self_sqrt hX'_pos.le; linarith only [this]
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
  have hpr_mem : ∀ q ∈ primes, 1 ≤ q ∧ q < Pmax := by
    intro q hq; dsimp only [primes, P_large] at hq; rw [gapDecode_scanRangeGaps] at hq
    have hf' := List.mem_filter.mp hq
    exact ⟨(hPrime0 q hf'.1).one_le, (of_decide_eq_true hf'.2).2⟩
  have hpr_pw : primes.Pairwise (· < ·) := by
    dsimp only [primes, P_large]; rw [gapDecode_scanRangeGaps]; exact hpw0.filter _
  have hpr_nodup : primes.Nodup := hpr_pw.imp (fun {a b} h => Nat.ne_of_lt h)
  have hpr_sub : primes.toFinset ⊆ Finset.Icc 1 Pmax := by
    intro q hq; have h := hpr_mem q (List.mem_toFinset.mp hq); rw [Finset.mem_Icc]; omega
  have hpr_len : (primes.length : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : primes.length ≤ Pmax := by
      rw [← List.toFinset_card_of_nodup hpr_nodup]
      exact le_trans (Finset.card_le_card hpr_sub) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast h1) hPmax_le
  have hraw_len : (raw.length : ℝ) ≤ 24 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hsum_inv_sqrt : ∀ M0 : ℕ, ∑ q ∈ Finset.Icc 1 M0, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (M0 : ℝ) := by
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
            clear * - h1 h2; nlinarith
          have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            have hsq := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
            linarith only [hsq]
          have hpos_s : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by linarith only [hk1_pos, Real.sqrt_nonneg (k : ℝ)]
          rw [div_le_iff₀ hk1_pos]
          have hsub : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) = 1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
            rw [eq_div_iff hpos_s.ne']; exact hmul
          rw [show 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) by ring, hsub, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos_s]
          linarith only [hle]
        linarith only [ih, hdiff]
    have hpt : ∀ q ∈ primes, ((largeMultsForPrime bCut X X' q).length : ℝ) ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (q : ℝ)) + 1 := by
      intro q hq
      have hq1 : 1 ≤ q := (hpr_mem q hq).1
      have hlen1 : (largeMultsForPrime bCut X X' q).length ≤ Nat.sqrt (X' / q) + 1 := by
        unfold largeMultsForPrime; split_ifs
        · simp
        · rw [List.length_map]
          have h1 := (elim_oddRange_length_le (max (bCut + 1) (ceilSqrt (ceilDiv X q))) (Nat.sqrt ((X' - 1) / q))).2
          have h2 : Nat.sqrt ((X' - 1) / q) ≤ Nat.sqrt (X' / q) := Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.sub_le X' 1))
          omega
      have hcast : ((largeMultsForPrime bCut X X' q).length : ℝ) ≤ (Nat.sqrt (X' / q) : ℝ) + 1 := by exact_mod_cast hlen1
      have hsq : (Nat.sqrt (X' / q) : ℝ) ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (q : ℝ)) := by
        have h1 := natSqrt_cast_le_realSqrt (X' / q)
        have h2 : ((X' / q : ℕ) : ℝ) ≤ (X' : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X' q
        calc (Nat.sqrt (X' / q) : ℝ) ≤ Real.sqrt ((X' / q : ℕ) : ℝ) := h1
          _ ≤ Real.sqrt ((X' : ℝ) / (q : ℝ)) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt (X' : ℝ) / Real.sqrt (q : ℝ) := Real.sqrt_div (Nat.cast_nonneg X') _
          _ = Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (q : ℝ)) := by ring
      linarith only [hcast, hsq]
    have hlen_eq : (raw.length : ℝ) = ∑ q ∈ primes.toFinset, ((largeMultsForPrime bCut X X' q).length : ℝ) := by
      dsimp only [raw]; rw [List.length_flatMap]
      have h1 : (((primes.map (fun q => (largeMultsForPrime bCut X X' q).length)).sum : ℕ) : ℝ) =
          (primes.map (fun q => ((largeMultsForPrime bCut X X' q).length : ℝ))).sum := by
        clear * -; induction primes with
        | nil => simp
        | cons a as ih => simp [ih]
      rw [h1, ← List.sum_toFinset _ hpr_nodup]
    rw [hlen_eq]
    have h1 := Finset.sum_le_sum fun q hq => hpt q (List.mem_toFinset.mp hq)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hpr_sub (fun _ _ _ => by positivity : ∀ q ∈ Finset.Icc 1 Pmax, q ∉ primes.toFinset → 0 ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (q : ℝ)) + 1)
    have h2R : ∑ q ∈ Finset.Icc 1 Pmax, (Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (q : ℝ)) + 1) =
        Real.sqrt (X' : ℝ) * ∑ q ∈ Finset.Icc 1 Pmax, ((1 : ℝ) / Real.sqrt (q : ℝ)) + (Pmax : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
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
    have h12_34 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hmul_sum := mul_le_mul_of_nonneg_left (hsum_inv_sqrt Pmax) (Real.sqrt_nonneg (X' : ℝ))
    have hmul_2 := mul_le_mul hsqX' (mul_le_mul_of_nonneg_left hsqP (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by positivity)
    linarith only [h1, h2, hmul_sum, hmul_2, hadd, hPmax_le, h12_34,
      show 2 * (N : ℝ) ^ ((1 : ℝ) / 2) * (2 * (3 * (N : ℝ) ^ ((1 : ℝ) / 4))) = 12 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) by ring]
  have hbCut_le_X' : bCut ≤ X' := by
    dsimp only [bCut]; rw [hmax_eq]; exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have hb_len : (natEnc bCut).length ≤ (natEnc X').length := natEnc_length_mono hbCut_le_X'
  have hx_len : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
  have hL_le : (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 13 * l1 := by
    have hcast : (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 3 * ((natEnc X').length : ℝ) + 1 := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hc2.hl1]
  have hpr_elem : ∀ q ∈ primes, (scNatEnc q).length + 1 ≤ (natEnc X').length + 1 := fun q hq => by
    have hlt : q < Pmax := (hpr_mem q hq).2
    have hP_le : Pmax ≤ X' := by
      dsimp only [Pmax, ceilDiv]
      have hb2 : 1 ≤ bCut * bCut := Nat.mul_pos (by omega) (by omega)
      have hle1 : X' + bCut * bCut ≤ (bCut * bCut) * (X' + 1) := by clear * - hb2; nlinarith
      have hlt1 : X' + bCut * bCut - 1 < (bCut * bCut) * (X' + 1) := by omega
      have := Nat.div_lt_of_lt_mul hlt1; omega
    have hsc : (scNatEnc q).length = (natEnc q).length := rfl
    have := natEnc_length_mono (le_trans hlt.le hP_le); omega
  have hraw_elem : ∀ m ∈ raw, (scNatEnc m).length + 1 ≤ (natEnc X').length + 1 := by
    intro m hm; dsimp only [raw] at hm; rcases List.mem_flatMap.mp hm with ⟨q, _, hmq⟩
    unfold largeMultsForPrime at hmq; split_ifs at hmq
    · cases hmq
    · rcases List.mem_map.mp hmq with ⟨a, ha, rfl⟩
      have ha_le : a ≤ Nat.sqrt ((X' - 1) / q) := (mem_oddRange.mp ha).2.2
      have hsq : a * a ≤ (X' - 1) / q := le_trans (Nat.mul_le_mul ha_le ha_le) (Nat.sqrt_le _)
      have hmul : a * a * q ≤ X' - 1 := le_trans (Nat.mul_le_mul_right q hsq) (Nat.div_mul_le_self (X' - 1) q)
      have hsc : (scNatEnc (a * a * q)).length = (natEnc (a * a * q)).length := rfl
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
        have ha := hxs a List.mem_cons_self; have has := ih (fun y hy => hxs y (List.mem_cons_of_mem a hy)); omega
    have hcast : (gapStreamBits xs : ℝ) ≤ (xs.length : ℝ) * (((natEnc X').length : ℝ) + 1) := by exact_mod_cast hnat
    have hm := mul_le_mul_of_nonneg_left (show ((natEnc X').length : ℝ) + 1 ≤ 5 * l1 by linarith only [hlenX', c.hc2.hl1]) (Nat.cast_nonneg xs.length)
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
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hmul48 : (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 500 * Cm * l1 * l2 := by
    have h1 := hK_mul _ le_rfl
    have hcast : (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) ≤ (K : ℝ) * (48 * ((natEnc X').length : ℝ) + 49) := by exact_mod_cast h1
    have ha : 48 * ((natEnc X').length : ℝ) + 49 ≤ 200 * l1 := by linarith only [hlenX', c.hc2.hl1]
    have hm := mul_le_mul hK_le ha (by positivity) (by positivity)
    linarith only [hcast, hm, show 2 * Cm * l2 * (200 * l1) = 400 * Cm * l1 * l2 by ring,
      show 0 ≤ Cm * l1 * l2 by positivity]
  have hmulSp48 : (mulSpaceBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 10 ^ 4 * Cm * Mp * l1 * l2 := by
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul hmul48 c.hc2.hMp_ge (Nat.cast_nonneg _) (by positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hc2.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    linarith only [hm, hlenX', h1l, c.hc2.hl1, show 500 * Cm * l1 * l2 * Mp = 500 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by positivity]
  have hFt_le : (flatMapTimeCost (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes : ℝ) ≤
      10 ^ 17 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 := by
    have hpt : ∀ q ∈ primes,
        ((tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), q) +
          (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc q).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length + 1 : ℝ) ≤
        3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) := by
      intro q hq
      have hq_len : (natEnc q).length ≤ (natEnc X').length := by
        have hsc : (scNatEnc q).length = (natEnc q).length := rfl; have := hpr_elem q hq; omega
      set Lp := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc q).length + 1
      have hLp_le : Lp ≤ 4 * (natEnc X').length + 1 := by dsimp only [Lp]; omega
      have hLp_R : (Lp : ℝ) ≤ 17 * l1 := by
        have hcast : (Lp : ℝ) ≤ 4 * ((natEnc X').length : ℝ) + 1 := by exact_mod_cast hLp_le
        linarith only [hcast, hlenX', c.hc2.hl1]
      have h3Lp : 3 * Lp + 2 ≤ 48 * (natEnc X').length + 48 := by omega
      have hmt := tmLargeMultsForPrime_timeOf_le M bCut X X' q; dsimp only at hmt
      have hmt_m := mulTimeBound_mono M h3Lp
      have hctx_l : (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length ≤ 6 * Lp + 6 := by
        dsimp only [nat2Enc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only [Lp]; omega
      have hout_l : (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length ≤
          ((largeMultsForPrime bCut X X' q).length + 1) * (2 * (natEnc X').length + 2) := by
        change (natListEnc _).length ≤ _; rw [natListEnc_length_eq]
        have h1 : gapStreamBits (largeMultsForPrime bCut X X' q) ≤ (largeMultsForPrime bCut X X' q).length * ((natEnc X').length + 1) := by
          unfold gapStreamBits
          have hall : ∀ m ∈ largeMultsForPrime bCut X X' q, (scNatEnc m).length + 1 ≤ (natEnc X').length + 1 :=
            fun m hm => hraw_elem m (List.mem_flatMap.mpr ⟨q, hq, hm⟩)
          set ys := largeMultsForPrime bCut X X' q; clear_value ys; clear * - hall; induction ys with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hall a List.mem_cons_self; have has := ih (fun y hy => hall y (List.mem_cons_of_mem a hy)); omega
        nlinarith only [h1]
      have hcomb : (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), q) +
          (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc q).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length + 1 ≤
          80000000000000 * Lp ^ 2 + 7 * Lp + 7 +
          ((largeMultsForPrime bCut X X' q).length + 1) *
            (200000 * mulTimeBound M (48 * (natEnc X').length + 48) + 1400000000 * Lp + 2 * (natEnc X').length + 2) := by
        have hmul_le := Nat.mul_le_mul_left ((largeMultsForPrime bCut X X' q).length + 1) (Nat.mul_le_mul_left 200000 hmt_m)
        have hdist : ((largeMultsForPrime bCut X X' q).length + 1) *
            (200000 * mulTimeBound M (48 * (natEnc X').length + 48) + 1400000000 * Lp + 2 * (natEnc X').length + 2) =
            ((largeMultsForPrime bCut X X' q).length + 1) * (200000 * mulTimeBound M (48 * (natEnc X').length + 48)) +
            ((largeMultsForPrime bCut X X' q).length + 1) * (1400000000 * Lp) +
            ((largeMultsForPrime bCut X X' q).length + 1) * (2 * (natEnc X').length + 2) := by ring
        have hdist2 : ((largeMultsForPrime bCut X X' q).length + 1) *
            (200000 * mulTimeBound M (3 * Lp + 2) + 1400000000 * Lp) =
            ((largeMultsForPrime bCut X X' q).length + 1) * (200000 * mulTimeBound M (3 * Lp + 2)) +
            ((largeMultsForPrime bCut X X' q).length + 1) * (1400000000 * Lp) := by ring
        have hq_le_Lp : (natEnc q).length ≤ Lp := by dsimp only [Lp]; omega
        change (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), q) ≤
          80000000000000 * Lp ^ 2 + ((largeMultsForPrime bCut X X' q).length + 1) *
            (200000 * mulTimeBound M (3 * Lp + 2) + 1400000000 * Lp) at hmt
        omega
      have hcast : ((tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), q) +
          (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc q).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length + 1 : ℝ) ≤
          8 * 10 ^ 13 * (Lp : ℝ) ^ 2 + 7 * (Lp : ℝ) + 7 +
          (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) *
            (2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) + 1.4 * 10 ^ 9 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) := by
        have h := Nat.cast_le (α := ℝ).mpr hcomb; push_cast at h; linarith only [h]
      have hLp_sq : (Lp : ℝ) ^ 2 ≤ 289 * l1 ^ 2 := by nlinarith only [hLp_R, Nat.cast_nonneg (α := ℝ) Lp, hl1_pos]
      have h12 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
      have hbr : 2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) + 1.4 * 10 ^ 9 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2 ≤
          2 * 10 ^ 11 * Cm * l1 ^ 2 := by
        have h1 : 2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 10 ^ 8 * Cm * l1 ^ 2 := by
          have := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 10 ^ 8 * Cm by positivity)
          linarith only [hmul48, this, show 10 ^ 8 * Cm * (l1 * l2) = 10 ^ 8 * Cm * l1 * l2 by ring]
        have hl1_sq : l1 ≤ Cm * l1 ^ 2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl1]
        have hnn : 0 ≤ Cm * l1 ^ 2 := by positivity
        linarith only [h1, hLp_R, hlenX', hl1_sq, c.hc2.hl1, hnn]
      have hcnt1 : (1 : ℝ) ≤ ((largeMultsForPrime bCut X X' q).length : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (largeMultsForPrime bCut X X' q).length]
      have hA : 8 * 10 ^ 13 * (Lp : ℝ) ^ 2 + 7 * (Lp : ℝ) + 7 ≤ 3 * 10 ^ 16 * (Cm * l1 ^ 2) := by
        have hl1_sq : l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
        have hcm : l1 ^ 2 ≤ Cm * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) c.hc2.hCm1
        nlinarith only [hLp_sq, hLp_R, hl1_sq, hcm, c.hc2.hl1]
      have hl23 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
      have hbr2 := mul_le_mul_of_nonneg_left hbr (show 0 ≤ ((largeMultsForPrime bCut X X' q).length : ℝ) + 1 by positivity)
      have hA2 := le_mul_of_one_le_right (show 0 ≤ 3 * 10 ^ 16 * (Cm * l1 ^ 2) by positivity) hcnt1
      have htot : 8 * 10 ^ 13 * (Lp : ℝ) ^ 2 + 7 * (Lp : ℝ) + 7 +
          (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) *
            (2 * 10 ^ 5 * (mulTimeBound M (48 * (natEnc X').length + 48) : ℝ) + 1.4 * 10 ^ 9 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) ≤
          5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) := by
        have hnn : 0 ≤ Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) := by positivity
        linarith only [hA, hA2, hbr2, hnn,
          show 3 * 10 ^ 16 * (Cm * l1 ^ 2) * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) =
            3 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1)) by ring,
          show (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) * (2 * 10 ^ 11 * Cm * l1 ^ 2) =
            2 * 10 ^ 11 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1)) by ring,
          show 5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) =
            5 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1)) by ring]
      have htot3 : 5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) ≤
          3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) := by
        have hm := mul_le_mul_of_nonneg_left hl23 (show 0 ≤ 3 * 10 ^ 12 * Cm by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ ((largeMultsForPrime bCut X X' q).length : ℝ) + 1 by positivity)
        have hnn : 0 ≤ Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) := by positivity
        linarith only [hm2, hnn,
          show 3 * 10 ^ 12 * Cm * (20000 * l1 ^ 2) * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) =
            6 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1)) by ring,
          show 5 * 10 ^ 16 * Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) =
            5 * 10 ^ 16 * (Cm * l1 ^ 2 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1)) by ring,
          show 3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) =
            3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1) by ring]
      exact le_trans hcast (le_trans htot htot3)
    have hsum_ft : (flatMapTimeCost (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes : ℝ) ≤
        3 * 10 ^ 12 * Cm * l1 ^ 3 * ((raw.length : ℝ) + (primes.length : ℝ)) := by
      unfold flatMapTimeCost
      have hgen : ∀ (ps : List ℕ), (∀ q ∈ ps,
          ((tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), q) +
            (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc q).length +
            (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length + 1 : ℝ) ≤
          3 * 10 ^ 12 * Cm * l1 ^ 3 * (((largeMultsForPrime bCut X X' q).length : ℝ) + 1)) →
          (((ps.map fun x => (tmLargeMultsForPrime M).timeOf ((bCut, (X, X')), x) +
            (pairBitEnc natEnc nat2Enc (bCut, (X, X'))).length + (natEnc x).length +
            (listBitEnc natEnc (largeMultsForPrime bCut X X' x)).length + 1).sum : ℕ) : ℝ) ≤
          3 * 10 ^ 12 * Cm * l1 ^ 3 * (((ps.flatMap (largeMultsForPrime bCut X X')).length : ℝ) + (ps.length : ℝ)) := by
        intro ps; induction ps with
        | nil => intro _; simp
        | cons a as ih =>
          intro hall; simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ha := hall a List.mem_cons_self; have has := ih (fun y hy => hall y (List.mem_cons_of_mem a hy)); linarith
      exact hgen primes hpt
    have h12_34 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have htot_len : (raw.length : ℝ) + (primes.length : ℝ) ≤ 30 * (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith only [hraw_len, hpr_len, h12_34]
    have hm := mul_le_mul_of_nonneg_left htot_len (show 0 ≤ 3 * 10 ^ 12 * Cm * l1 ^ 3 by positivity)
    linarith only [hsum_ft, hm,
      show 3 * 10 ^ 12 * Cm * l1 ^ 3 * (30 * (N : ℝ) ^ ((3 : ℝ) / 4)) = 9 * 10 ^ 13 * (Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) by ring,
      show 10 ^ 17 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 = 10 ^ 17 * (Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) by ring,
      show 0 ≤ Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by positivity]
  have hFs_le : (flatMapMaxSpace (pairBitEnc natEnc nat2Enc) natEnc natEnc (tmLargeMultsForPrime M) (bCut, (X, X')) primes : ℝ) ≤
      10 ^ 10 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
    have hpt : ∀ q ∈ primes,
        ((tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), q) + (natEnc q).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length : ℝ) ≤
        10 ^ 10 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
      intro q hq
      have hq_len : (natEnc q).length ≤ (natEnc X').length := by
        have hsc : (scNatEnc q).length = (natEnc q).length := rfl; have := hpr_elem q hq; omega
      set Lp := (natEnc bCut).length + (natEnc X).length + (natEnc X').length + (natEnc q).length + 1
      have hLp_le : Lp ≤ 4 * (natEnc X').length + 1 := by dsimp only [Lp]; omega
      have hLp_R : (Lp : ℝ) ≤ 17 * l1 := by
        have hcast : (Lp : ℝ) ≤ 4 * ((natEnc X').length : ℝ) + 1 := by exact_mod_cast hLp_le
        linarith only [hcast, hlenX', c.hc2.hl1]
      have h3Lp : 3 * Lp + 2 ≤ 48 * (natEnc X').length + 48 := by omega
      have hms := tmLargeMultsForPrime_spaceOf_le M bCut X X' q; dsimp only at hms
      have hms_m : mulSpaceBound M (3 * Lp + 2) ≤ mulSpaceBound M (48 * (natEnc X').length + 48) := by
        unfold mulSpaceBound; have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M h3Lp); omega
      have hcnt_le : (largeMultsForPrime bCut X X' q).length ≤ raw.length := by
        dsimp only [raw]; rw [List.length_flatMap]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hout_l : (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length ≤
          ((largeMultsForPrime bCut X X' q).length + 1) * (2 * (natEnc X').length + 2) := by
        change (natListEnc _).length ≤ _; rw [natListEnc_length_eq]
        have h1 : gapStreamBits (largeMultsForPrime bCut X X' q) ≤ (largeMultsForPrime bCut X X' q).length * ((natEnc X').length + 1) := by
          unfold gapStreamBits
          have hall : ∀ m ∈ largeMultsForPrime bCut X X' q, (scNatEnc m).length + 1 ≤ (natEnc X').length + 1 :=
            fun m hm => hraw_elem m (List.mem_flatMap.mpr ⟨q, hq, hm⟩)
          set ys := largeMultsForPrime bCut X X' q; clear_value ys; clear * - hall; induction ys with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hall a List.mem_cons_self; have has := ih (fun y hy => hall y (List.mem_cons_of_mem a hy)); omega
        nlinarith only [h1]
      have hcomb : (tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), q) + (natEnc q).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length ≤
          2000001 * Lp + 30 * mulSpaceBound M (48 * (natEnc X').length + 48) +
          (raw.length + 1) * (260 * Lp + 2 * (natEnc X').length + 2) := by
        have hcnt1 : (largeMultsForPrime bCut X X' q).length + 1 ≤ raw.length + 1 := by omega
        have hmul1 := Nat.mul_le_mul_right Lp hcnt1
        have hmul2 := Nat.mul_le_mul_right (2 * (natEnc X').length + 2) hcnt1
        have hd : (raw.length + 1) * (260 * Lp + 2 * (natEnc X').length + 2) =
            260 * ((raw.length + 1) * Lp) + (raw.length + 1) * (2 * (natEnc X').length + 2) := by ring
        have hms' : (tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), q) ≤
            2000000 * Lp + 30 * mulSpaceBound M (3 * Lp + 2) + 260 * (((largeMultsForPrime bCut X X' q).length + 1) * Lp) := by
          change (tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), q) ≤
            2000000 * Lp + 30 * mulSpaceBound M (3 * Lp + 2) + 260 * ((largeMultsForPrime bCut X X' q).length + 1) * Lp at hms
          simpa [Nat.mul_assoc] using hms
        have hq_le_Lp : (natEnc q).length ≤ Lp := by dsimp only [Lp]; omega
        omega
      have hcast : ((tmLargeMultsForPrime M).spaceOf ((bCut, (X, X')), q) + (natEnc q).length +
          (listBitEnc natEnc (largeMultsForPrime bCut X X' q)).length : ℝ) ≤
          2000001 * (Lp : ℝ) + 30 * (mulSpaceBound M (48 * (natEnc X').length + 48) : ℝ) +
          ((raw.length : ℝ) + 1) * (260 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) := by
        have h := Nat.cast_le (α := ℝ).mpr hcomb; push_cast at h; linarith only [h]
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1
      have hA : (Lp : ℝ) ≤ 17 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := by
        have h1 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
        have h2 : l1 ^ 2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1
        have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := le_mul_of_one_le_left (by positivity) hCM
        linarith only [hLp_R, h1, h2, h3, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
      have hB : (mulSpaceBound M (48 * (natEnc X').length + 48) : ℝ) ≤ 10 ^ 4 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := by
        have h1 : l1 * l2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 :=
          le_trans (by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]) (le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 ^ 4 * Cm * Mp by positivity)
        linarith only [hmulSp48, h2, show 10 ^ 4 * Cm * Mp * (l1 * l2) = 10 ^ 4 * Cm * Mp * l1 * l2 by ring,
          show 10 ^ 4 * Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = 10 ^ 4 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring]
      have hC : ((raw.length : ℝ) + 1) * (260 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2) ≤
          2 * 10 ^ 5 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := by
        have hr1 : (raw.length : ℝ) + 1 ≤ 25 * (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith only [hraw_len, hN34_ge1]
        have hl' : 260 * (Lp : ℝ) + 2 * ((natEnc X').length : ℝ) + 2 ≤ 5000 * l1 := by linarith only [hLp_R, hlenX', c.hc2.hl1]
        have hm := mul_le_mul hr1 hl' (by positivity) (by positivity)
        have hl12 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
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
        intro ha hall; apply ih (max a y)
        · rw [Nat.cast_max]; exact max_le ha (hall y List.mem_cons_self)
        · exact fun z hz => hall z (List.mem_cons_of_mem y hz)
    refine hfold 0 _ _ (by rw [Nat.cast_zero]; positivity) fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    push_cast; exact hpt q hq
  have hMs_le : (((Nat.log 2 (raw.length + 1) + 2) * (2 * gapStreamBits raw + raw.length * (maxKeyBitsNat raw + 1) + 1) : ℕ) : ℝ) ≤
      10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := by
    have hlog_raw : ((Nat.log 2 (raw.length + 1) + 2 : ℕ) : ℝ) ≤ 4 * l1 := by
      have h1 := natLog2_le_two_mul_log_add (x := raw.length)
      have h2 : (raw.length : ℝ) + 2 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
        have hN34 : 26 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hc2.hN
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
      linarith only [h1, hlog2, c.hc2.hl1]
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
      linarith only [hcast, hlenX', c.hc2.hl1]
    have hinner : (2 * (gapStreamBits raw : ℝ) + (raw.length : ℝ) * ((maxKeyBitsNat raw + 1 : ℕ) : ℝ) + 1) ≤
        400 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
      have h1 := mul_le_mul hraw_len hmaxK (by positivity) (by positivity)
      have h1l : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by nlinarith only [hN34_ge1, c.hc2.hl1]
      linarith only [hraw_bits, h1, h1l, show 24 * (N : ℝ) ^ ((3 : ℝ) / 4) * (5 * l1) = 120 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 by ring]
    push_cast at hlog_raw hmaxK ⊢
    have hinner' : 2 * (gapStreamBits raw : ℝ) + (raw.length : ℝ) * ((maxKeyBitsNat raw : ℝ) + 1) + 1 ≤
        400 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by push_cast at hinner; exact hinner
    have hm := mul_le_mul hlog_raw hinner' (by positivity) (by positivity)
    linarith only [hm, show 4 * l1 * (400 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1) = 1600 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
      show 10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 4 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
      show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by positivity]
  have h2L_le : 2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1) ≤ 48 * (natEnc X').length + 48 := by omega
  have hmul2L : (mulTimeBound M (2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 500 * Cm * l1 * l2 :=
    le_trans (by exact_mod_cast mulTimeBound_mono M h2L_le) hmul48
  have hmulSp2L : (mulSpaceBound M (2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 10 ^ 4 * Cm * Mp * l1 * l2 := by
    have hsp_le : mulSpaceBound M (2 * ((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1)) ≤
        mulSpaceBound M (48 * (natEnc X').length + 48) := by
      unfold mulSpaceBound; have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M h2L_le); omega
    exact le_trans (by exact_mod_cast hsp_le) hmulSp48
  refine ⟨?_, ?_, ?_⟩
  · unfold largeElimTimeBound; dsimp only; push_cast
    set B := Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hL2 : (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 169 * l1 ^ 2 := by
      have hnn : 0 ≤ (((natEnc bCut).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL_le, hnn, hl1_pos]
    have hl2_B : 20000 * l1 ^ 2 ≤ B := by
      have h1 : 20000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
      have h2 : l1 ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 := le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN34_ge1
      have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hc2.hCm1
      dsimp only [B]; linarith only [h1, h2, h3, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have hmul_B : Cm * l1 * l2 ≤ B := by
      have h1 : l1 * l2 ≤ l1 ^ 3 := by
        have ha : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
        have hb : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
        linarith only [ha, hb]
      have h2 := mul_le_mul_of_nonneg_left (le_trans h1 (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 3) hN34_ge1)) hCm_nn
      dsimp only [B]; linarith only [h2, show Cm * (l1 * l2) = Cm * l1 * l2 by ring,
        show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have h34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ B := by
      have h1 : l1 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
      have h2 := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by positivity) c.hc2.hCm1
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [B]; linarith only [h2, h3, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have h34_2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ B := by
      have h1 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
      have h2 := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by positivity) c.hc2.hCm1
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [B]; linarith only [h2, h3, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring]
    have h1_B : (1 : ℝ) ≤ B := by linarith only [h34_1, show (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 by nlinarith only [hN34_ge1, c.hc2.hl1]]
    have hP0_nn : (0 : ℝ) ≤ (gapStreamBits P_0 : ℝ) + 1 := by positivity
    push_cast at hMs_le hL2
    dsimp only [Pmax, P_large, primes, raw] at hpr_bits hraw_bits hFt_le hMs_le
    linarith only [hL2, hl2_B, hmul2L, hmul_B, hpr_bits, hraw_bits, hFt_le, hMs_le, h34_1, h34_2, h1_B, hB_nn, hP0_nn,
      show 10 ^ 20 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 = 10 ^ 20 * B by dsimp only [B]; ring]
  · unfold largeElimSpaceBound; dsimp only; push_cast
    set Bs := Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2
    have hBs_nn : 0 ≤ Bs := by dsimp only [Bs]; positivity
    have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1
    have hl1_Bs : l1 ≤ Bs := by
      have h1 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
      have h2 : l1 ^ 2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 := le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1
      have h3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) := le_mul_of_one_le_left (by positivity) hCM
      dsimp only [Bs]; linarith only [h1, h2, h3, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
    have hmul_Bs : 10 ^ 4 * Cm * Mp * l1 * l2 ≤ 10 ^ 4 * Bs := by
      have h1 : l1 * l2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 :=
        le_trans (by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]) (le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10 ^ 4 * Cm * Mp by positivity)
      dsimp only [Bs]; linarith only [h2, show 10 ^ 4 * Cm * Mp * (l1 * l2) = 10 ^ 4 * Cm * Mp * l1 * l2 by ring,
        show 10 ^ 4 * Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = 10 ^ 4 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring]
    have h34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ Bs := by
      have h1 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
      have h2 := le_mul_of_one_le_left (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by positivity) hCM
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      dsimp only [Bs]; linarith only [h2, h3, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
    have h1_Bs : (1 : ℝ) ≤ Bs := by linarith only [hl1_Bs, c.hc2.hl1]
    have hP0_nn : (0 : ℝ) ≤ (gapStreamBits P_0 : ℝ) + 1 := by positivity
    push_cast at hL_le
    dsimp only [Pmax, P_large, primes, raw] at hpr_bits hraw_bits hFs_le
    linarith only [hL_le, hl1_Bs, hmulSp2L, hmul_Bs, hpr_bits, hraw_bits, hFs_le, h34_1, h1_Bs, hBs_nn, hP0_nn,
      show 10 ^ 12 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 12 * Bs by dsimp only [Bs]; ring]
  · unfold largeMultElim
    have h1 : gapStreamBits (gapEncode (mergeSortNat raw)) ≤ gapStreamBits (mergeSortNat raw) := by
      have hgen : ∀ (prev : ℕ) (ys : List ℕ), gapStreamBits (gapEncodeAux prev ys) ≤ gapStreamBits ys := by
        intro prev ys; induction ys generalizing prev with
        | nil => simp [gapEncodeAux, gapStreamBits]
        | cons y rest ih =>
          simp only [gapEncodeAux, gapStreamBits_cons]
          have hsub : (scNatEnc (y - prev)).length ≤ (scNatEnc y).length := scNatEnc_length_mono (Nat.sub_le y prev)
          have hrest := ih y; omega
      cases hms : mergeSortNat raw with
      | nil => simp [gapEncode, gapStreamBits]
      | cons a as => simp only [gapEncode, gapStreamBits_cons]; have := hgen a as; omega
    have h2 : gapStreamBits (mergeSortNat raw) = gapStreamBits raw := by
      unfold gapStreamBits
      exact ((mergeSortNat_perm raw).map (fun g => (scNatEnc g).length + 1)).sum_eq
    have h3 : (gapStreamBits (gapEncode (mergeSortNat raw)) : ℝ) ≤ (gapStreamBits raw : ℝ) := by exact_mod_cast (h2 ▸ h1)
    have hnn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by positivity
    dsimp only [Pmax, P_large, primes, raw] at h3 hraw_bits ⊢
    linarith only [h3, hraw_bits, hnn]

/-! ## Section 2: Master Per-Node `tmEliminateOddSquaresFrom M` Bound -/

/-- Helper: `gapStreamBits (bands.foldl mergeTwoGapStreams acc) ≤ gapStreamBits acc + runsGapBits bands`. -/
private lemma gapStreamBits_foldl_merge_le (acc : List ℕ) (bands : List (List ℕ)) :
    gapStreamBits (bands.foldl mergeTwoGapStreams acc) ≤ gapStreamBits acc + runsGapBits bands := by
  induction bands generalizing acc with
  | nil => simp [runsGapBits]
  | cons b bs ih =>
    simp only [List.foldl_cons, runsGapBits_cons]
    have h1 := ih (mergeTwoGapStreams acc b)
    have h2 := gapStreamBits_mergeTwoGapStreams_le_sum acc b
    omega

set_option maxHeartbeats 1600000 in
/-- Master per-node bound on `tmEliminateOddSquaresFrom M` and its output `gapStreamBits`
for any Theorem 1 recursive node `(X, L)` and base prime stream `P_base` with primes `< 2 * p.L0`. -/
lemma thm1_elimOddSquares_bounds
    {M : MulSpec} {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    {P_base : List ℕ}
    (hpw : (gapDecode P_base).Pairwise (· < ·))
    (hPrime : ∀ q ∈ gapDecode P_base, q.Prime ∧ q < 2 * (computeSieveParams N).L0)
    {Cp : ℝ} (hCp1 : 1 ≤ Cp)
    (hCp : ∀ (U : ℕ) (gs : List ℕ), 4 ≤ U → (gapDecode gs).Pairwise (· < ·) →
      (∀ p ∈ gapDecode gs, p.Prime ∧ p < U) →
      (gapStreamBits gs : ℝ) ≤ Cp * ((U : ℝ) * Real.log (Real.log (U : ℝ) + 2) / Real.log (U : ℝ) + Real.log (U : ℝ) + 1))
    {K : ℕ} (hK_le : (K : ℝ) ≤ 2 * Cm * log2 (N : ℝ))
    (hK_mul : ∀ k ≤ 48 * (natEnc (X + L)).length + 48, mulTimeBound M k ≤ K * (k + 1)) :
    let p := computeSieveParams N
    let X' := X + L
    let A := thm1AM p.K M_val
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    ((tmEliminateOddSquaresFrom M).timeOf (A, (X, (X', P_base))) : ℝ) ≤
      10 ^ 25 * Cp * Cm * ((X' : ℝ) * l2 / l1 + (L : ℝ) + (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 3) ∧
    ((tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X', P_base))) : ℝ) ≤
      10 ^ 16 * Cp * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ∧
    (gapStreamBits (elimOddSquaresFrom A X X' P_base) : ℝ) ≤
      10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) := by
  set p := computeSieveParams N
  set X' := X + L
  set A := thm1AM p.K M_val
  set aStart := oddStart A
  set sqRoot := Nat.sqrt X'
  set bCut := max aStart (Nat.sqrt sqRoot)
  set smallHi := min bCut sqRoot
  set P_0 := scanRangeGaps 0 (ceilDiv X' (aStart * aStart)) P_base
  set fuel := Nat.log 2 (smallHi + 1) + 2
  set bands := dyadicBandStreamsAux aStart smallHi X X' P_0 fuel
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hf := thm1_elim_interval_facts c hinv; dsimp only at hf
  rcases hf with ⟨_, hX'_le, hX'_R, hL_4NK, _, _, _, _, haStart3, _, haStart_le_sq4, hmax_eq, _, _, _, hlenX'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := c.hK4; positivity
  have hK16 : ∀ k ≤ 16 * (natEnc X').length + 16, mulTimeBound M k ≤ K * (k + 1) := fun k hk => hK_mul k (by omega)
  have hdy := thm1_dyadicBands_joint_bounds c hinv hpw hPrime hCp1 hCp hK_le hK16
  dsimp only at hdy
  have hP0_pw : (gapDecode P_0).Pairwise (· < ·) := by dsimp only [P_0]; rw [gapDecode_scanRangeGaps]; exact hpw.filter _
  have hP0_prime : ∀ q ∈ gapDecode P_0, q.Prime := fun q hq => by
    dsimp only [P_0] at hq; rw [gapDecode_scanRangeGaps] at hq; exact (hPrime q (List.mem_filter.mp hq).1).1
  have hlg := thm1_largeMultElim_bounds c hinv hP0_pw hP0_prime hK_le hK_mul
  dsimp only at hlg
  have hPbase_bits : (gapStreamBits P_base : ℝ) ≤ 100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) :=
    thm1_basePrimeStream_bits_le c hCp1 hCp hpw hPrime
  have hP0_bits : (gapStreamBits P_0 : ℝ) ≤ (gapStreamBits P_base : ℝ) + 1 := by
    exact_mod_cast gapStreamBits_scanRangeGaps_le 0 (ceilDiv X' (aStart * aStart)) P_base
  have hA_le_X' : A ≤ X' := by
    have h1 : A ≤ aStart := by dsimp only [aStart]; unfold oddStart; split_ifs <;> omega
    exact le_trans h1 (le_trans haStart_le_sq4 (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)))
  have haStart_le_X' : aStart ≤ X' := le_trans haStart_le_sq4 (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _))
  have hbCut_le_X' : bCut ≤ X' := by dsimp only [bCut]; rw [hmax_eq]; exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have hsm_le_X' : smallHi ≤ X' := le_trans (min_le_right _ _) (Nat.sqrt_le_self _)
  have hL1_le : (((natEnc A).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 13 * l1 := by
    have h1 : (natEnc A).length ≤ (natEnc X').length := natEnc_length_mono hA_le_X'
    have h2 : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hcast : (((natEnc A).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 3 * ((natEnc X').length : ℝ) + 1 := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hc2.hl1]
  have hL2_le : (((natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
      (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 25 * l1 := by
    have h1 : (natEnc aStart).length ≤ (natEnc X').length := natEnc_length_mono haStart_le_X'
    have h2 : (natEnc sqRoot).length ≤ (natEnc X').length := natEnc_length_mono (Nat.sqrt_le_self X')
    have h3 : (natEnc bCut).length ≤ (natEnc X').length := natEnc_length_mono hbCut_le_X'
    have h4 : (natEnc smallHi).length ≤ (natEnc X').length := natEnc_length_mono hsm_le_X'
    have h5 : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    have hcast : (((natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
        (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ≤ 6 * ((natEnc X').length : ℝ) + 1 := by
      exact_mod_cast (by omega : _ ≤ _)
    linarith only [hcast, hlenX', c.hc2.hl1]
  have h2L_le : 2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1) ≤ 48 * (natEnc X').length + 48 := by
    have h1 : (natEnc A).length ≤ (natEnc X').length := natEnc_length_mono hA_le_X'
    have h2 : (natEnc X).length ≤ (natEnc X').length := natEnc_length_mono (Nat.le_add_right X L)
    omega
  have hmul2L : (mulTimeBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 500 * Cm * l1 * l2 := by
    have h1 := le_trans (mulTimeBound_mono M h2L_le) (hK_mul _ le_rfl)
    have hcast : (mulTimeBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤
        (K : ℝ) * (48 * ((natEnc X').length : ℝ) + 49) := by exact_mod_cast h1
    have ha : 48 * ((natEnc X').length : ℝ) + 49 ≤ 200 * l1 := by linarith only [hlenX', c.hc2.hl1]
    have hm := mul_le_mul hK_le ha (by positivity) (by have := c.hc2.hCm1; positivity)
    linarith only [hcast, hm, show 2 * Cm * l2 * (200 * l1) = 400 * Cm * l1 * l2 by ring,
      show 0 ≤ Cm * l1 * l2 by have := c.hc2.hCm1; positivity]
  have hmulSp2L : (mulSpaceBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 1000 * Cm * Mp * l1 * l2 := by
    unfold mulSpaceBound; push_cast
    have hm := mul_le_mul hmul2L c.hc2.hMp_ge (Nat.cast_nonneg _) (by have := c.hc2.hCm1; positivity)
    have h1l : l1 ≤ Cm * Mp * l1 * l2 := by
      have hCM : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1
      have h12 : l1 ≤ l1 * l2 := le_mul_of_one_le_right hl1_pos.le (by linarith only [c.hc2.hl2])
      have h3' := le_mul_of_one_le_left (mul_nonneg hl1_pos.le hl2_pos.le) hCM
      linarith only [h12, h3', show Cm * Mp * (l1 * l2) = Cm * Mp * l1 * l2 by ring]
    push_cast at hL1_le
    linarith only [hm, hL1_le, h1l, c.hc2.hl1, show 500 * Cm * l1 * l2 * Mp = 500 * Cm * Mp * l1 * l2 by ring,
      show 0 ≤ Cm * Mp * l1 * l2 by have := c.hc2.hCm1; have := c.hc2.hMp1; positivity]
  -- Useful helper inequalities connecting `N^(1/4) * l1^5`, `N^(3/4) * l1^3`, `l1^k`, `L * l2^3 / l1` to targets
  have hN34_div : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 5 ≤ (N : ℝ) / l1 ^ 3 := by
    rw [le_div_iff₀ (pow_pos hl1_pos 3)]
    have h8 : l1 ^ 5 * l1 ^ 3 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
    have hm := mul_le_mul_of_nonneg_left (le_trans h8 c.h150) (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
    have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    linarith only [hm, hadd, show (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 5 * l1 ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 ^ 5 * l1 ^ 3) by ring]
  have hN14_34 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hN14_5_div : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5 ≤ (N : ℝ) / l1 ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_right hN14_34 (pow_nonneg hl1_pos.le 5)) hN34_div
  have hN34_3_div : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) / l1 ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 5)) (Real.rpow_nonneg hN_pos.le _)) hN34_div
  have hN34_2_div : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ (N : ℝ) / l1 ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 2 ≤ 5)) (Real.rpow_nonneg hN_pos.le _)) hN34_div
  have hN34_1_div : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ (N : ℝ) / l1 ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 5); simpa using this) (Real.rpow_nonneg hN_pos.le _)) hN34_div
  have hN14_3_div : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) / l1 ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 5)) (Real.rpow_nonneg hN_pos.le _)) hN14_5_div
  have hN14_4_div : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 ≤ (N : ℝ) / l1 ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 4 ≤ 5)) (Real.rpow_nonneg hN_pos.le _)) hN14_5_div
  have hN34_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
  have hl1_2_div : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := le_trans (le_mul_of_one_le_left (sq_nonneg l1) hN34_ge1) hN34_2_div
  have hl1_1_div : l1 ≤ (N : ℝ) / l1 ^ 3 := le_trans (le_mul_of_one_le_left hl1_pos.le hN34_ge1) hN34_1_div
  have hL_l2_3_le : (L : ℝ) * l2 ^ 3 / l1 ≤ (L : ℝ) := by
    have h1 : l2 ^ 3 ≤ l1 := by
      have ha : l2 ^ 3 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide)
      have hb : l1 ^ κ' ≤ l1 := by
        calc l1 ^ κ' ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_le])
          _ = l1 := Real.rpow_one _
      linarith only [ha, c.hl2_6_le_k, hb]
    have h2 : l2 ^ 3 / l1 ≤ 1 := (div_le_one hl1_pos).mpr h1
    have h3 := mul_le_of_le_one_right (Nat.cast_nonneg L) h2
    linarith only [h3, show (L : ℝ) * (l2 ^ 3 / l1) = (L : ℝ) * l2 ^ 3 / l1 by ring]
  have hL_l2_1_le : (L : ℝ) * l2 / l1 ≤ (L : ℝ) := by
    have h1 : l2 ≤ l2 ^ 3 := by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl2] : (1 : ℝ) ≤ l2) (by decide : 1 ≤ 3); simpa using this
    have h2 : (L : ℝ) * l2 / l1 ≤ (L : ℝ) * l2 ^ 3 / l1 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)) hl1_pos.le
    linarith only [h2, hL_l2_3_le]
  have hCpCm : 1 ≤ Cp * Cm := one_le_mul_of_one_le_of_one_le hCp1 c.hc2.hCm1
  have hCCM : 1 ≤ Cp * Cm * Mp := one_le_mul_of_one_le_of_one_le hCpCm c.hc2.hMp1
  have hCp_nn : 0 ≤ Cp := by linarith only [hCp1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hMlg_bits : ((if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) ≤
      10 ^ 4 * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
    split_ifs
    · simp; positivity
    · exact hlg.2.2
  refine ⟨?_, ?_, ?_⟩
  · -- Time bound
    change ((tmEliminateOddSquaresFrom M).timeOf (A, (X, (X', P_base))) : ℝ) ≤ _
    refine le_trans ((Nat.cast_le (α := ℝ)).mpr (tmEliminateOddSquaresFrom_timeOf_le M A X X' P_base)) ?_
    unfold elimTimeBound elimBodyTimeBound; dsimp only
    set T := (X' : ℝ) * l2 / l1 + (L : ℝ) + (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 3
    have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
    have hN3_T : (N : ℝ) / l1 ^ 3 ≤ T := by
      have h1 : 0 ≤ (X' : ℝ) * l2 / l1 + (L : ℝ) + (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
      dsimp only [T]; linarith only [h1]
    have hL_T : (L : ℝ) ≤ T := by
      have h1 : 0 ≤ (X' : ℝ) * l2 / l1 := by positivity
      have h2 : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 3 := by positivity
      dsimp only [T]; linarith only [h1, h2]
    have hPbase_T : (gapStreamBits P_base : ℝ) + 1 ≤ 101 * Cp * T := by
      have hsum : (N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1 ≤ T := by
        have h1 : 0 ≤ (X' : ℝ) * l2 / l1 + (L : ℝ) := by positivity
        dsimp only [T]; linarith only [h1, hl1_1_div]
      have h1T : (1 : ℝ) ≤ Cp * T := by
        have h1 : (1 : ℝ) ≤ T := by linarith only [c.hc2.hl1, hl1_1_div, hN3_T]
        nlinarith only [hCp1, h1]
      have hm := mul_le_mul_of_nonneg_left hsum hCp_nn
      linarith only [hPbase_bits, hm, h1T,
        show 100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) = 100 * (Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1)) by ring,
        show 101 * Cp * T = 100 * (Cp * T) + Cp * T by ring]
    have hP0_T : (gapStreamBits P_0 : ℝ) + 1 ≤ 102 * Cp * T := by
      have h1T : (1 : ℝ) ≤ Cp * T := by
        have h1 : (1 : ℝ) ≤ T := by linarith only [c.hc2.hl1, hl1_1_div, hN3_T]
        nlinarith only [hCp1, h1]
      linarith only [hP0_bits, hPbase_T, h1T]
    have hdy_T : (dyadicTimeSum M aStart smallHi X X' P_0 fuel : ℝ) ≤ 10 ^ 22 * Cp * Cm * T := by
      have h1 : (X' : ℝ) * l2 / l1 + (L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 5 ≤ T := by
        have hnn : 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
        dsimp only [T]; linarith only [hL_l2_3_le, hN14_5_div, hnn]
      exact le_trans hdy.1 (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hfm_T : (foldMergeCost 0 bands : ℝ) ≤ 10 ^ 8 * T := by
      have h1 : (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 ≤ 2 * T := by
        linarith only [hL_l2_1_le, hL_T, hN14_4_div, hN3_T]
      have h2 : 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) ≤ 2 * 10 ^ 8 * T := by linarith only [h1]
      have h3 : (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 ≤ T := by
        have hnn : 0 ≤ (X' : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
        dsimp only [T]; linarith only [hL_l2_1_le, hN14_4_div, hnn]
      exact le_trans hdy.2.2.1 (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have hrb_T : (runsGapBits bands : ℝ) ≤ 10 ^ 7 * T := by
      have h3 : (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ T := by
        have hnn : 0 ≤ (X' : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
        dsimp only [T]; linarith only [hL_l2_1_le, hN14_3_div, hnn]
      exact le_trans hdy.2.1 (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have hlg_T : ((if sqRoot ≤ bCut then 0 else largeElimTimeBound M bCut X X' P_0 : ℕ) : ℝ) ≤
        2 * 10 ^ 20 * Cp * Cm * T := by
      split_ifs
      · simp; positivity
      · have h1 : Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 ≤ Cp * Cm * T := by
          have ha := mul_le_mul_of_nonneg_left (le_trans hN34_3_div hN3_T) hCm_nn
          have hb := le_mul_of_one_le_left (mul_nonneg hCm_nn hT_nn) hCp1
          linarith only [ha, hb, show Cm * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) = Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 by ring,
            show Cp * (Cm * T) = Cp * Cm * T by ring]
        have h2 : Cp * T ≤ Cp * Cm * T := by
          have := le_mul_of_one_le_right (mul_nonneg hCp_nn hT_nn) c.hc2.hCm1
          linarith only [this, show Cp * T * Cm = Cp * Cm * T by ring]
        have hnn : 0 ≤ Cp * Cm * T := by positivity
        linarith only [hlg.1, h1, hP0_T, h2, hnn,
          show 10 ^ 20 * Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3 = 10 ^ 20 * (Cm * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 3) by ring,
          show 2 * 10 ^ 20 * Cp * Cm * T = 2 * 10 ^ 20 * (Cp * Cm * T) by ring]
    have hL1sq : (((natEnc A).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 169 * T := by
      have hsq : (((natEnc A).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) ^ 2 ≤ 169 * l1 ^ 2 := by
        have hnn : 0 ≤ (((natEnc A).length + (natEnc X).length + (natEnc X').length + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith only [hL1_le, hnn, hl1_pos]
      linarith only [hsq, hl1_2_div, hN3_T]
    have hmul2L_T : (mulTimeBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤ 500 * Cp * Cm * T := by
      have h1 : l1 * l2 ≤ T := le_trans (by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]) (le_trans hl1_2_div hN3_T)
      have h2 := mul_le_mul_of_nonneg_left h1 hCm_nn
      have h3 := le_mul_of_one_le_left (mul_nonneg hCm_nn hT_nn) hCp1
      linarith only [hmul2L, h2, h3, show 500 * Cm * l1 * l2 = 500 * (Cm * (l1 * l2)) by ring,
        show Cp * (Cm * T) = Cp * Cm * T by ring]
    have hT_cc : T ≤ Cp * Cm * T := le_mul_of_one_le_left hT_nn hCpCm
    have hCpT_cc : Cp * T ≤ Cp * Cm * T := by
      have := le_mul_of_one_le_right (mul_nonneg hCp_nn hT_nn) c.hc2.hCm1
      linarith only [this, show Cp * T * Cm = Cp * Cm * T by ring]
    have h1_T : (1 : ℝ) ≤ T := by linarith only [c.hc2.hl1, hl1_1_div, hN3_T]
    have hMlg_T : ((if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) ≤ 10 ^ 4 * T := by
      linarith only [hMlg_bits, hN34_1_div, hN3_T]
    have hCC_nn : 0 ≤ Cp * Cm * T := by positivity
    have hMlg_eq : (gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) : ℝ) =
        ((if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) := by
      split_ifs <;> simp [gapStreamBits]
    change ((1200000000000000 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1) ^ 2 +
        25000 * mulTimeBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) +
        250000000 * (gapStreamBits P_base + 1) +
        3 * (20 * dyadicTimeSum M aStart smallHi X X' P_0 fuel +
         6000 * foldMergeCost 0 bands +
         20 * (if sqRoot ≤ bCut then 0 else largeElimTimeBound M bCut X X' P_0) +
         1500000 * ((natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
           (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1) +
         300000 * (gapStreamBits P_0 + 1) +
         2000 * (runsGapBits bands +
           gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) + 1)) : ℕ) : ℝ) ≤ _
    push_cast at hL1sq hL2_le ⊢
    rw [hMlg_eq]
    have hMlg_T' : ((if sqRoot ≤ bCut then (0 : ℕ) else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) ≤ 10 ^ 4 * T := hMlg_T
    have hlg_T' : (if sqRoot ≤ bCut then (0 : ℝ) else (largeElimTimeBound M bCut X X' P_0 : ℝ)) ≤ 2 * 10 ^ 20 * Cp * Cm * T := by
      have h := hlg_T; push_cast at h; exact h
    have hdy_T' : (dyadicTimeSum M aStart smallHi X X' P_0 fuel : ℝ) ≤ 10 ^ 22 * (Cp * Cm * T) := by
      linarith only [hdy_T, show 10 ^ 22 * Cp * Cm * T = 10 ^ 22 * (Cp * Cm * T) by ring]
    linarith only [hL1sq, hmul2L_T, hPbase_T, hdy_T', hfm_T, hlg_T', hL2_le, hl1_1_div, hN3_T, hP0_T, hrb_T, hMlg_T', h1_T, hT_cc, hCpT_cc, hCC_nn,
      show 2 * 10 ^ 20 * Cp * Cm * T = 2 * 10 ^ 20 * (Cp * Cm * T) by ring,
      show 500 * Cp * Cm * T = 500 * (Cp * Cm * T) by ring,
      show 10 ^ 25 * Cp * Cm * T = 10 ^ 25 * (Cp * Cm * T) by ring]
  · -- Space bound
    change ((tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X', P_base))) : ℝ) ≤ _
    refine le_trans ((Nat.cast_le (α := ℝ)).mpr (tmEliminateOddSquaresFrom_spaceOf_le M A X X' P_base)) ?_
    unfold elimSpaceBound elimBodySpaceBound; dsimp only
    set St := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
    have hSt_nn : 0 ≤ St := by dsimp only [St]; positivity
    have hN3_St : (N : ℝ) / l1 ^ 3 ≤ St := by
      have h1 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 ^ 2 :=
        div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hl1_pos) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
      have hnn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
      dsimp only [St]; linarith only [h1, hnn]
    have hL_l2_St : (L : ℝ) * l2 / l1 ≤ 4 * St := by
      have hm := mul_le_mul_of_nonneg_right hL_4NK (div_nonneg hl2_pos.le hl1_pos.le)
      have h1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
        linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      dsimp only [St]
      linarith only [hm, h1, hnn, show 4 * (N : ℝ) / (p.K : ℝ) * (l2 / l1) = 4 * ((N : ℝ) * l2 / ((p.K : ℝ) * l1)) by ring,
        show (L : ℝ) * (l2 / l1) = (L : ℝ) * l2 / l1 by ring]
    have hPbase_St : (gapStreamBits P_base : ℝ) + 1 ≤ 101 * Cp * St := by
      have h1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1 ≤ St := by
        have ha : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (N : ℝ) * l2 / ((p.K : ℝ) * l1) by positivity)
          linarith only [this, show (N : ℝ) * l2 / ((p.K : ℝ) * l1) * l2 = (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) by ring]
        have hb : l1 ≤ (N : ℝ) / l1 ^ 2 :=
          le_trans hl1_1_div (div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hl1_pos) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
        dsimp only [St]; linarith only [ha, hb]
      have h1St : (1 : ℝ) ≤ Cp * St := by
        have : (1 : ℝ) ≤ St := by linarith only [c.hc2.hl1, hl1_1_div, hN3_St]
        nlinarith only [hCp1, this]
      have hm := mul_le_mul_of_nonneg_left h1 hCp_nn
      linarith only [hPbase_bits, hm, h1St,
        show 100 * Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1) = 100 * (Cp * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + l1)) by ring,
        show 101 * Cp * St = 100 * (Cp * St) + Cp * St by ring]
    have hP0_St : (gapStreamBits P_0 : ℝ) + 1 ≤ 102 * Cp * St := by
      have h1St : (1 : ℝ) ≤ Cp * St := by
        have : (1 : ℝ) ≤ St := by linarith only [c.hc2.hl1, hl1_1_div, hN3_St]
        nlinarith only [hCp1, this]
      linarith only [hP0_bits, hPbase_St, h1St]
    have hdy_St : (dyadicSpaceMax M aStart smallHi X X' P_0 fuel : ℝ) ≤ 10 ^ 13 * Cp * Cm * Mp * St := by
      have h1 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ St := by
        have ha : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) / l1 ^ 2 :=
          le_trans hN14_3_div (div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hl1_pos) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
        dsimp only [St]; linarith only [ha]
      exact le_trans hdy.2.2.2 (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hlg_St : ((if sqRoot ≤ bCut then 0 else largeElimSpaceBound M bCut X X' P_0 : ℕ) : ℝ) ≤
        2 * 10 ^ 12 * Cp * Cm * Mp * St := by
      split_ifs
      · simp; positivity
      · have h1 : Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 ≤ Cp * Cm * Mp * St := by
          have ha := mul_le_mul_of_nonneg_left (le_trans hN34_2_div hN3_St) (mul_nonneg hCm_nn hMp_nn)
          have hb := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCm_nn hMp_nn) hSt_nn) hCp1
          linarith only [ha, hb, show Cm * Mp * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) = Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring,
            show Cp * (Cm * Mp * St) = Cp * Cm * Mp * St by ring]
        have h2 : Cp * St ≤ Cp * Cm * Mp * St := by
          have := le_mul_of_one_le_right (mul_nonneg hCp_nn hSt_nn) (one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1)
          linarith only [this, show Cp * St * (Cm * Mp) = Cp * Cm * Mp * St by ring]
        have hnn : 0 ≤ Cp * Cm * Mp * St := by positivity
        linarith only [hlg.2.1, h1, hP0_St, h2, hnn,
          show 10 ^ 12 * Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 = 10 ^ 12 * (Cm * Mp * (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2) by ring,
          show 2 * 10 ^ 12 * Cp * Cm * Mp * St = 2 * 10 ^ 12 * (Cp * Cm * Mp * St) by ring]
    have hrb_St : (runsGapBits bands : ℝ) ≤ 5 * 10 ^ 7 * St := by
      have h1 : (L : ℝ) * l2 / l1 + (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ 5 * St := by
        linarith only [hL_l2_St, hN14_3_div, hN3_St]
      linarith only [hdy.2.1, h1]
    have hMlg_St : ((if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) ≤ 10 ^ 4 * St := by
      linarith only [hMlg_bits, hN34_1_div, hN3_St]
    have hmulSp_St : (mulSpaceBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) : ℝ) ≤
        1000 * Cp * Cm * Mp * St := by
      have h1 : l1 * l2 ≤ St := le_trans (by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]) (le_trans hl1_2_div hN3_St)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCm_nn hMp_nn)
      have h3 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCm_nn hMp_nn) hSt_nn) hCp1
      linarith only [hmulSp2L, h2, h3, show 1000 * Cm * Mp * l1 * l2 = 1000 * (Cm * Mp * (l1 * l2)) by ring,
        show Cp * (Cm * Mp * St) = Cp * Cm * Mp * St by ring]
    have hSt_ccm : St ≤ Cp * Cm * Mp * St := le_mul_of_one_le_left hSt_nn hCCM
    have hCpSt_ccm : Cp * St ≤ Cp * Cm * Mp * St := by
      have := le_mul_of_one_le_right (mul_nonneg hCp_nn hSt_nn) (one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1)
      linarith only [this, show Cp * St * (Cm * Mp) = Cp * Cm * Mp * St by ring]
    have h1_St : (1 : ℝ) ≤ St := by linarith only [c.hc2.hl1, hl1_1_div, hN3_St]
    have hCCM_nn : 0 ≤ Cp * Cm * Mp * St := by positivity
    have hMlg_eq : (gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) : ℝ) =
        ((if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) := by
      split_ifs <;> simp [gapStreamBits]
    change ((2500000 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1) +
        2 * mulSpaceBound M (2 * ((natEnc A).length + (natEnc X).length + (natEnc X').length + 1)) +
        6000 * (gapStreamBits P_base + 1) +
        2 * (2 * dyadicSpaceMax M aStart smallHi X X' P_0 fuel +
         2 * (if sqRoot ≤ bCut then 0 else largeElimSpaceBound M bCut X X' P_0) +
         7000 * ((natEnc aStart).length + (natEnc sqRoot).length + (natEnc bCut).length +
           (natEnc smallHi).length + (natEnc X).length + (natEnc X').length + 1) +
         2000 * (gapStreamBits P_0 + 1) +
         300 * (runsGapBits bands +
           gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) + 1)) : ℕ) : ℝ) ≤ _
    push_cast at hL1_le hL2_le ⊢
    rw [hMlg_eq]
    have hlg_St' : (if sqRoot ≤ bCut then (0 : ℝ) else (largeElimSpaceBound M bCut X X' P_0 : ℝ)) ≤
        2 * 10 ^ 12 * Cp * Cm * Mp * St := by
      have h := hlg_St; push_cast at h; exact h
    linarith only [hL1_le, hL2_le, hl1_1_div, hN3_St, hmulSp_St, hPbase_St, hdy_St, hlg_St', hP0_St, hrb_St, hMlg_St, h1_St,
      hSt_ccm, hCpSt_ccm, hCCM_nn,
      show 1000 * Cp * Cm * Mp * St = 1000 * (Cp * Cm * Mp * St) by ring,
      show 10 ^ 13 * Cp * Cm * Mp * St = 10 ^ 13 * (Cp * Cm * Mp * St) by ring,
      show 2 * 10 ^ 12 * Cp * Cm * Mp * St = 2 * 10 ^ 12 * (Cp * Cm * Mp * St) by ring,
      show 10 ^ 16 * Cp * Cm * Mp * St = 10 ^ 16 * (Cp * Cm * Mp * St) by ring]
  · -- Output `gapStreamBits` bound
    have h1 : gapStreamBits (elimOddSquaresFrom A X X' P_base) ≤
        runsGapBits bands + (if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0)) := by
      unfold elimOddSquaresFrom; dsimp only
      have hmg := gapStreamBits_mergeTwoGapStreams_le_sum (bands.foldl mergeTwoGapStreams [])
        (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0)
      have hfl := gapStreamBits_foldl_merge_le [] bands
      simp only [gapStreamBits_nil, zero_add] at hfl
      have hif : gapStreamBits (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0) =
          if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) := by
        split_ifs <;> simp [gapStreamBits]
      rw [hif] at hmg
      change gapStreamBits (mergeTwoGapStreams (bands.foldl mergeTwoGapStreams [])
        (if sqRoot ≤ bCut then [] else largeMultElim bCut X X' P_0)) ≤ _
      omega
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
      have h2l : l1 ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1' : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have h2' : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith only [h1', c.h150, h2']
      have hm := mul_le_mul_of_nonneg_left h2l (mul_nonneg (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 4)) hl1_pos.le)
      have hadd : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      rw [show (N : ℝ) ^ ((1 : ℝ) / 4) * l1 * (N : ℝ) ^ ((1 : ℝ) / 2) =
        ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2)) * l1 by ring, hadd] at hm
      linarith only [hm, show (N : ℝ) ^ ((1 : ℝ) / 4) * l1 * l1 ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 3 by ring]
    have hcast : (gapStreamBits (elimOddSquaresFrom A X X' P_base) : ℝ) ≤
        (runsGapBits bands : ℝ) + ((if sqRoot ≤ bCut then 0 else gapStreamBits (largeMultElim bCut X X' P_0) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hnn1 : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
    have hnn2 : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by positivity
    linarith only [hcast, hdy.2.1, h2, hMlg_bits, hnn1, hnn2]

/-! ## Section 3: Master Per-Node `tmRecEvalLarge M` Bound -/

/-- Pure helper bounding `gapStreamSqBits E` for ANY gap stream `E` supported in `[X, X + L)`,
completely detached from `elimOddSquaresFrom` so `cases E` incurs zero `whnf` overhead. -/
private lemma thm1_gapStreamSqBits_elim_le {N X L : ℕ} {E : List ℕ}
    (hN1 : (1 : ℝ) ≤ (N : ℝ)) (hl1 : 20000 ≤ log1 (N : ℝ)) (hl2 : 1000 ≤ log2 (N : ℝ))
    (hl2_le_l1 : log2 (N : ℝ) ≤ log1 (N : ℝ))
    (hL2N : (L : ℝ) ≤ 2 * (N : ℝ))
    (hN34_div3 : (N : ℝ) ^ ((3 : ℝ) / 4) * (log1 (N : ℝ)) ^ 10 ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 3)
    (hN3_N2 : (N : ℝ) / (log1 (N : ℝ)) ^ 3 ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 2)
    (hE_mem : ∀ x ∈ gapDecode E, X ≤ x ∧ x < X + L)
    (hE_len_R : (E.length : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * log2 (N : ℝ) / log1 (N : ℝ) + (N : ℝ) ^ ((3 : ℝ) / 4) * log1 (N : ℝ))) :
    (gapStreamSqBits E : ℝ) ≤ 10 ^ 13 * ((L : ℝ) * (log2 (N : ℝ)) ^ 3 / log1 (N : ℝ) + (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1]
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hJ := gapStreamSqBits_le_jensen (X := X) (L := L) hE_mem
  cases E with
  | nil => simp [gapStreamSqBits]; positivity
  | cons e0 es =>
    set m : ℝ := ((e0 :: es).length : ℝ)
    have hElen_pos : 0 < m := by dsimp only [m]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith only [Nat.cast_nonneg (α := ℝ) es.length]
    have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith only [Nat.cast_nonneg (α := ℝ) es.length]
    have hj : (gapStreamSqBits (e0 :: es) : ℝ) ≤ 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 := by
      have hlen_e : (max 1 (e0 :: es).length : ℕ) = (e0 :: es).length := by simp
      dsimp only at hJ; rw [hlen_e] at hJ; exact hJ
    by_cases hsm : m ≤ (N : ℝ) / l1 ^ 4
    · have hlog_m : Real.log ((L : ℝ) / m + 2) + 2 ≤ 2 * l1 := by
        have h1 : (L : ℝ) / m + 2 ≤ 4 * (N : ℝ) := by
          have := div_le_self (Nat.cast_nonneg L) hm1
          have hN2 : (2 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hN1]
          linarith only [this, hL2N, hN2]
        have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg L) hElen_pos.le) (by norm_num)) h1
        rw [Real.log_mul (by norm_num) hN_pos.ne'] at h2
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            have h4e := pow_le_pow_left₀ (by norm_num) h2e 2
            rw [← Real.exp_nat_mul] at h4e; norm_num at h4e; linarith only [h4e]
          calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        change Real.log ((L : ℝ) / m + 2) ≤ Real.log 4 + l1 at h2; linarith only [h2, hlog4, hl1]
      have hsq1 : (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 ≤ 4 * l1 ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (L : ℝ) / m + 2 := by linarith only [div_nonneg (Nat.cast_nonneg L) hElen_pos.le]
        have h1 := pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hge1) (by norm_num)) hlog_m 2
        linarith only [h1, show (2 * l1) ^ 2 = 4 * l1 ^ 2 by ring]
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 128)) hsq1 (sq_nonneg _) (by positivity)
      have hr : 128 * ((N : ℝ) / l1 ^ 4) * (4 * l1 ^ 2) = 512 * ((N : ℝ) / l1 ^ 2) := by field_simp [hl1_pos.ne']; ring
      have hnn1 : 0 ≤ (L : ℝ) * l2 ^ 3 / l1 := by positivity
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      linarith only [hj, hm2, hr, hnn1, hnn2,
        show 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 = (128 * m) * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 by ring]
    · push Not at hsm
      have hdiv_le : (L : ℝ) / m ≤ 2 * l1 ^ 4 := by
        rw [div_le_iff₀ hElen_pos]
        have h1 := (div_lt_iff₀ (pow_pos hl1_pos 4)).mp hsm
        nlinarith only [hL2N, h1]
      have hlog_le : Real.log ((L : ℝ) / m + 2) + 2 ≤ 6 * l2 := by
        have h1 : (L : ℝ) / m + 2 ≤ l1 ^ 5 := by
          have hl4 : (2 : ℝ) ≤ l1 ^ 4 := le_trans (show (2 : ℝ) ≤ l1 ^ 1 by simp; linarith only [hl1]) (pow_le_pow_right₀ (by linarith only [hl1]) (by decide))
          have hb : 3 * l1 ^ 4 ≤ l1 * l1 ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hl1]) (pow_nonneg hl1_pos.le 4)
          linarith only [hdiv_le, hl4, hb, show l1 * l1 ^ 4 = l1 ^ 5 by ring]
        have h2 := Real.log_le_log (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg L) hElen_pos.le) (by norm_num)) h1
        rw [Real.log_pow] at h2; push_cast at h2; change Real.log ((L : ℝ) / m + 2) ≤ 5 * l2 at h2; linarith only [h2, hl2]
      have hsq1 : (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 ≤ 36 * l2 ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (L : ℝ) / m + 2 := by linarith only [div_nonneg (Nat.cast_nonneg L) hElen_pos.le]
        have h1 := pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hge1) (by norm_num)) hlog_le 2
        linarith only [h1, show (6 * l2) ^ 2 = 36 * l2 ^ 2 by ring]
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hE_len_R (by norm_num : (0 : ℝ) ≤ 128)) hsq1 (sq_nonneg _) (by positivity)
      have hN34_l2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 2 ≤ (N : ℝ) / l1 ^ 2 := by
        have h1 : l1 * l2 ^ 2 ≤ l1 ^ 10 := by
          have ha : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le hl2_le_l1 2
          have hb : l1 * l2 ^ 2 ≤ l1 ^ 3 := by nlinarith only [ha, hl1_pos]
          have hc : l1 ^ 3 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          linarith only [hb, hc]
        have hm' := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        have h2 := le_trans hm' (le_trans hN34_div3 hN3_N2)
        linarith only [h2, show (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 * l2 ^ 2) = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 2 by ring]
      have hnn1 : 0 ≤ (L : ℝ) * l2 ^ 3 / l1 := by positivity
      have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      linarith only [hj, hm2, hN34_l2, hnn1, hnn2,
        show 128 * m * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 = (128 * m) * (Real.log ((L : ℝ) / m + 2) + 2) ^ 2 by ring,
        show 128 * (10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1)) * (36 * l2 ^ 2) =
          4.608 * 10 ^ 11 * ((L : ℝ) * l2 ^ 3 / l1) + 4.608 * 10 ^ 11 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 2) by ring]

section RecEvalLargeIrreducible
/-- Standalone algebraic helper bounding `tmXorGapStreamIntoTape` time & space in a clean context
without heavy `let`-bound terms (`seg`, `E`, `xIn`, `Csum`). -/
private lemma thm1_recEvalLarge_xor_bounds
    {N X L W1 B1 R2 irred W Ws Cxor : ℕ} {l1 l2 Csum Tgt Stgt : ℝ}
    {T0 : FlatSyndromeTape} {E : List ℕ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hl1 : 20000 ≤ l1) (hl2 : 1000 ≤ l2) (hl2_le_l1 : l2 ≤ l1)
    (hCsum1 : 1 ≤ Csum) (hCxor_S : (Cxor : ℝ) ≤ Csum)
    (hTgt_nn : 0 ≤ Tgt) (hStgt_nn : 0 ≤ Stgt)
    (hW_hi : (W : ℝ) ≤ 4000 * l1) (hWs_hi : (Ws : ℝ) ≤ 50 * l2)
    (hB1_hi : (B1 : ℝ) ≤ 10000 * l2 ^ 2)
    (hl1_poly : ∀ k ≤ 30, l1 ^ k ≤ (N : ℝ) / l1 ^ 3)
    (hN34_div3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 10 ≤ (N : ℝ) / l1 ^ 3)
    (hN3_T : (N : ℝ) / l1 ^ 3 ≤ Tgt) (hN2_T : (N : ℝ) / l1 ^ 2 ≤ Tgt)
    (hN3_S : (N : ℝ) / l1 ^ 3 ≤ Stgt)
    (hL_l2k_T : ∀ k ≤ 6, (L : ℝ) * l2 ^ k / l1 ≤ Tgt)
    (hL_l2k_S : ∀ k ≤ 3, (L : ℝ) * l2 ^ k / l1 ≤ 4 * Stgt)
    (hTape_bd : (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 3))
    (hE_bits_le : (gapStreamBits E : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1))
    (hE_len_R : (E.length : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1))
    (hE_sq : (gapStreamSqBits E : ℝ) ≤ 10 ^ 13 * ((L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) / l1 ^ 2))
    (hXor : tmXorGapStreamIntoTape.timeOf (T0, (((X, (L, W1)), (B1, (R2, irred))), E)) ≤
        Cxor * ((L / W1 + 1) * (B1 + 1) + W ^ 2 + gapStreamSqBits E + gapStreamBits E * Ws +
          (E.length + 1) * (B1 + 1) * Ws ^ 3) ∧
      tmXorGapStreamIntoTape.spaceOf (T0, (((X, (L, W1)), (B1, (R2, irred))), E)) ≤
        Cxor * ((L / W1 + 1) * (B1 + 1) + W + gapStreamBits E + (E.length + 1) * (B1 + 1) + (B1 + 1) * Ws)) :
    (tmXorGapStreamIntoTape.timeOf (T0, (((X, (L, W1)), (B1, (R2, irred))), E)) : ℝ) ≤ 10 ^ 19 * Csum * Tgt ∧
    (tmXorGapStreamIntoTape.spaceOf (T0, (((X, (L, W1)), (B1, (R2, irred))), E)) : ℝ) ≤ 10 ^ 14 * Csum * Stgt := by
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hCsum_nn : 0 ≤ Csum := by linarith only [hCsum1]
  have hE_rhs_nn : 0 ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) :=
    mul_nonneg (by norm_num) (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg L) hl2_pos.le) hl1_pos.le)
      (mul_nonneg (Real.rpow_nonneg hN_pos.le _) hl1_pos.le))
  refine ⟨?_, ?_⟩
  · have hcast : (tmXorGapStreamIntoTape.timeOf (T0, (((X, (L, W1)), (B1, (R2, irred))), E)) : ℝ) ≤
        (Cxor : ℝ) * ((((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) + (W : ℝ) ^ 2 +
          (gapStreamSqBits E : ℝ) + (gapStreamBits E : ℝ) * (Ws : ℝ) +
          ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3) := by exact_mod_cast hXor.1
    have hWsq : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * Tgt := by
      have h1 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [hW_hi, Nat.cast_nonneg (α := ℝ) W]
      linarith only [h1, hl1_poly 2 (by decide), hN3_T]
    have hE_Ws : (gapStreamBits E : ℝ) * (Ws : ℝ) ≤ 10 ^ 10 * Tgt := by
      have hm := mul_le_mul hE_bits_le hWs_hi (Nat.cast_nonneg _) hE_rhs_nn
      have hN34_l2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ≤ (N : ℝ) / l1 ^ 3 := by
        have h1 : l1 * l2 ≤ l1 ^ 10 := by
          have ha : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [hl2_le_l1, hl1_pos]
          have hb : l1 ^ 2 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          linarith only [ha, hb]
        have hm' := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        linarith only [hm', hN34_div3, show (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 * l2) = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 by ring]
      have h2 := hL_l2k_T 2 (by decide)
      linarith only [hm, h2, hN34_l2, hN3_T, hTgt_nn,
        show 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) * (50 * l2) =
          5 * 10 ^ 9 * ((L : ℝ) * l2 ^ 2 / l1) + 5 * 10 ^ 9 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2) by ring]
    have hE_B1Ws : ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 ≤ 10 ^ 18 * Tgt := by
      have hB1W : ((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 ≤ 2 * 10 ^ 9 * l2 ^ 5 := by
        have h1 : (B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [hB1_hi, hl2]
        have h2 : (Ws : ℝ) ^ 3 ≤ (50 * l2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWs_hi 3
        have hm := mul_le_mul h1 h2 (pow_nonneg (Nat.cast_nonneg _) 3) (mul_nonneg (by norm_num) (sq_nonneg l2))
        have hnn : 0 ≤ l2 ^ 5 := pow_nonneg hl2_pos.le 5
        linarith only [hm, hnn, show 10001 * l2 ^ 2 * (50 * l2) ^ 3 = 1.250125 * 10 ^ 9 * l2 ^ 5 by ring]
      have hm := mul_le_mul (show (E.length : ℝ) + 1 ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) + 1 by linarith only [hE_len_R])
        hB1W (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg (Nat.cast_nonneg _) 3)) (add_nonneg hE_rhs_nn zero_le_one)
      have h6 := hL_l2k_T 6 (by decide)
      have hl5 : l2 ^ 5 ≤ (N : ℝ) / l1 ^ 3 := le_trans (pow_le_pow_left₀ hl2_pos.le hl2_le_l1 5) (hl1_poly 5 (by decide))
      have hN34_l5 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 5 ≤ (N : ℝ) / l1 ^ 3 := by
        have h1 : l1 * l2 ^ 5 ≤ l1 ^ 10 := by
          have ha : l2 ^ 5 ≤ l1 ^ 5 := pow_le_pow_left₀ hl2_pos.le hl2_le_l1 5
          have hb := mul_le_mul_of_nonneg_left ha hl1_pos.le
          have hc : l1 ^ 6 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          linarith only [hb, hc, show l1 * l1 ^ 5 = l1 ^ 6 by ring]
        have hm' := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        linarith only [hm', hN34_div3, show (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 * l2 ^ 5) = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 5 by ring]
      linarith only [hm, h6, hl5, hN34_l5, hN3_T, hTgt_nn,
        show ((E.length : ℝ) + 1) * (((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3) = ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 by ring,
        show (10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) + 1) * (2 * 10 ^ 9 * l2 ^ 5) =
          2 * 10 ^ 17 * ((L : ℝ) * l2 ^ 6 / l1) + 2 * 10 ^ 17 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 5) + 2 * 10 ^ 9 * l2 ^ 5 by ring]
    have hSq_T : (gapStreamSqBits E : ℝ) ≤ 2 * 10 ^ 13 * Tgt := by
      linarith only [hE_sq, hL_l2k_T 3 (by decide), hN2_T]
    have hTape_T : (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) ≤ 2 * 10 ^ 8 * Tgt := by
      linarith only [hTape_bd, hL_l2k_T 2 (by decide), hN3_T]
    have hsum : (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) + (W : ℝ) ^ 2 + (gapStreamSqBits E : ℝ) +
        (gapStreamBits E : ℝ) * (Ws : ℝ) + ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 ≤
        10 ^ 19 * Tgt := by linarith only [hTape_T, hWsq, hSq_T, hE_Ws, hE_B1Ws, hTgt_nn]
    have hsum_nn : 0 ≤ (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) + (W : ℝ) ^ 2 + (gapStreamSqBits E : ℝ) +
        (gapStreamBits E : ℝ) * (Ws : ℝ) + ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
          (pow_nonneg (Nat.cast_nonneg _) 3))
    have hm := mul_le_mul hCxor_S hsum hsum_nn hCsum_nn
    linarith only [hcast, hm, show Csum * (10 ^ 19 * Tgt) = 10 ^ 19 * Csum * Tgt by ring]
  · have hcast : (tmXorGapStreamIntoTape.spaceOf (T0, (((X, (L, W1)), (B1, (R2, irred))), E)) : ℝ) ≤
        (Cxor : ℝ) * ((((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) + (W : ℝ) +
          (gapStreamBits E : ℝ) + ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) + ((B1 : ℝ) + 1) * (Ws : ℝ)) := by exact_mod_cast hXor.2
    have hW_S : (W : ℝ) ≤ 4000 * Stgt := by
      have h1 : l1 ≤ (N : ℝ) / l1 ^ 3 := by have h := hl1_poly 1 (by decide); rwa [pow_one] at h
      linarith only [hW_hi, h1, hN3_S]
    have hE_S : (gapStreamBits E : ℝ) ≤ 5 * 10 ^ 8 * Stgt := by
      have hN34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ (N : ℝ) / l1 ^ 3 :=
        le_trans (mul_le_mul_of_nonneg_left (by have h := pow_le_pow_right₀ (by linarith only [hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 10); rwa [pow_one] at h) (Real.rpow_nonneg hN_pos.le _)) hN34_div3
      have h1 := hL_l2k_S 1 (by decide); rw [pow_one] at h1
      linarith only [hE_bits_le, h1, hN34_1, hN3_S]
    have hEB1_S : ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) ≤ 10 ^ 13 * Stgt := by
      have hB11 : (B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [hB1_hi, hl2]
      have hm := mul_le_mul (show (E.length : ℝ) + 1 ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) + 1 by linarith only [hE_len_R])
        hB11 (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg hE_rhs_nn zero_le_one)
      have h3 := hL_l2k_S 3 (by decide)
      have hl2_2 : l2 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := le_trans (pow_le_pow_left₀ hl2_pos.le hl2_le_l1 2) (hl1_poly 2 (by decide))
      have hN34_l2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := by
        have h1 : l1 * l2 ^ 2 ≤ l1 ^ 10 := by
          have ha : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le hl2_le_l1 2
          have hb : l1 * l2 ^ 2 ≤ l1 ^ 3 := by nlinarith only [ha, hl1_pos]
          have hc : l1 ^ 3 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
          linarith only [hb, hc]
        have hm' := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
        linarith only [hm', hN34_div3, show (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 * l2 ^ 2) = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 2 by ring]
      linarith only [hm, h3, hl2_2, hN34_l2, hN3_S, hStgt_nn,
        show (10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) + 1) * (10001 * l2 ^ 2) =
          1.0001 * 10 ^ 12 * ((L : ℝ) * l2 ^ 3 / l1) + 1.0001 * 10 ^ 12 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 2) + 10001 * l2 ^ 2 by ring]
    have hB1Ws_S : ((B1 : ℝ) + 1) * (Ws : ℝ) ≤ 10 ^ 6 * Stgt := by
      have hm := mul_le_mul (show (B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 by nlinarith only [hB1_hi, hl2]) hWs_hi (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg l2))
      have hl3 : l2 ^ 3 ≤ (N : ℝ) / l1 ^ 3 := le_trans (pow_le_pow_left₀ hl2_pos.le hl2_le_l1 3) (hl1_poly 3 (by decide))
      linarith only [hm, hl3, hN3_S, hStgt_nn, show 10001 * l2 ^ 2 * (50 * l2) = 500050 * l2 ^ 3 by ring]
    have hTape_S : (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) ≤ 5 * 10 ^ 8 * Stgt := by
      linarith only [hTape_bd, hL_l2k_S 2 (by decide), hN3_S]
    have hsum : (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) + (W : ℝ) + (gapStreamBits E : ℝ) +
        ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) + ((B1 : ℝ) + 1) * (Ws : ℝ) ≤ 10 ^ 14 * Stgt := by
      linarith only [hTape_S, hW_S, hE_S, hEB1_S, hB1Ws_S, hStgt_nn]
    have hsum_nn : 0 ≤ (((L / W1 + 1) * (B1 + 1) : ℕ) : ℝ) + (W : ℝ) + (gapStreamBits E : ℝ) +
        ((E.length : ℝ) + 1) * ((B1 : ℝ) + 1) + ((B1 : ℝ) + 1) * (Ws : ℝ) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one)))
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _))
    have hm := mul_le_mul hCxor_S hsum hsum_nn hCsum_nn
    linarith only [hcast, hm, show Csum * (10 ^ 14 * Stgt) = 10 ^ 14 * Csum * Stgt by ring]

attribute [local irreducible] evalCompressedIntervalFn elimOddSquaresFrom xorGapStreamIntoTapeFn

set_option maxHeartbeats 1600000 in
/-- **Master Theorem 1 Mode-0 (`tmRecEvalLarge M`) Bound:**
Uniformly across all segments `s ∈ [2, K₀)` and all recursion tuples `t ∈ recTuples K₀`,
`tmRecEvalLarge M` runs in time `O(L_t + (X_t + L_t) * l2 / l1 + N * l2 / (K₀ * l1) + N / l1^2)`
and working space `O(N * l2^3 / (K₀ * l1) + N / l1^2)`. -/
theorem eventually_thm1_recEvalLarge_le
    {M : MulSpec} {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ∀ s ∈ Finset.Ico 2 p.K, ∀ t ∈ recTuples p.K,
        let iv := recNodeInterval p s t
        ((tmRecEvalLarge M).timeOf (thm1CtxFor N, ((iv.1, iv.2), t.prod)) : ℝ) ≤
          C * ((iv.2 : ℝ) + ((iv.1 + iv.2 : ℕ) : ℝ) * l2 / l1 +
               (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) ∧
        ((tmRecEvalLarge M).spaceOf (thm1CtxFor N, ((iv.1, iv.2), t.prod)) : ℝ) ≤
          C * ((N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  obtain ⟨Crel, hCrel⟩ := tmRecEvalLarge_bounds M
  obtain ⟨Civp, hCivp⟩ := tmThm1IntervalParams_bounds M
  obtain ⟨Cam, hCam⟩ := tmThm1AM_bounds M
  obtain ⟨Cxor, hCxor⟩ := tmXorGapStreamIntoTape_bounds
  obtain ⟨Cpar, hCpar⟩ := paramsEnc_computeSieveParams_length_le
  obtain ⟨Cev, hCev_pos, hEv_ev⟩ := eventually_thm1_evalCompressedInterval_le hκ hM
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm1ConvCtx hκ hM
  obtain ⟨Cp, hCp1, hCp⟩ := gapStreamBits_primes_le
  obtain ⟨Cctx, hCctx_pos, hCtxLen_ev⟩ := eventually_thm1_ctx_and_stateLen_le
  set Cfl : ℝ := 1
  have hCfl_pos : (0 : ℝ) < Cfl := zero_lt_one
  have hFl_ev := eventually_recMaxFlagsBound_le
  set Kbig : ℝ := 10 ^ 29 * ((Crel : ℝ) + 1) * ((Civp : ℝ) + (Cam : ℝ) + (Cxor : ℝ) + (Cpar : ℝ) + Cev + Cctx + Cfl + 1) ^ 3 * Cp * Cm * Mp
  have hCpar_ev : ∀ᶠ N : ℕ in atTop, (Cpar : ℝ) + 1 ≤ log1 (N : ℝ) := by
    have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (Filter.Tendsto.eventually_ge_atTop h ((Cpar : ℝ) + 1))
  refine ⟨Kbig, by positivity, ?_⟩
  filter_upwards [hCtx_ev, hEv_ev, hCtxLen_ev, hFl_ev, hCpar_ev] with N c hEv hCtxL hFl hCpar_le
  dsimp only at hEv hCtxL hFl ⊢
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  set ctx := thm1CtxFor N
  have hctxV : RecCtxValid N ctx := thm1CtxFor_valid c.hN0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hc2.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hc2.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hc2.hl2]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hc2.hN; exact_mod_cast (show 1 ≤ N by omega)
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by have := c.hK4; positivity
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by have : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [c.hc2.hl2]); linarith
    exact le_trans c.hK_hi (div_le_self hl1_pos.le h7)
  have hW_pos : 1 ≤ thm1WorkW p := by unfold thm1WorkW; omega
  have hWs_pos : 1 ≤ thm1WorkWs p := by unfold thm1WorkWs thm2WorkWs; omega
  have hWsW : thm1WorkWs p ≤ thm1WorkW p :=
    ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWs_hi : (thm1WorkWs p : ℝ) ≤ 50 * l2 := by
    have h1 := c.hc2.hW1_hi; have h2 := c.hc2.hB1_hi; have h3 := c.hc2.hR2_hi
    have hlW1 : ((natEnc p.W1).length : ℝ) ≤ 5 * l2 := by
      have hsc := scNatEnc_length_real_le_log2 p.W1
      have hle : (p.W1 : ℝ) + 1 ≤ l1 ^ 2 := by nlinarith only [h1, c.hc2.hl1]
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hlog; push_cast at hlog; change Real.log ((p.W1 : ℝ) + 1) ≤ 2 * l2 at hlog
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log ((p.W1 : ℝ) + 1) / Real.log 2 ≤ 4 * l2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hlog, hlog2_ge, hl2_pos]
      change ((scNatEnc p.W1).length : ℝ) ≤ _; linarith only [hsc, hdiv, c.hc2.hl2]
    have hlB1 : ((natEnc p.B1).length : ℝ) ≤ 7 * l2 := by
      have hsc := scNatEnc_length_real_le_log2 p.B1
      have hle : (p.B1 : ℝ) + 1 ≤ l1 ^ 3 := by
        have ha : (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 := by nlinarith only [h2, c.hc2.hl2_le_l1, c.hc2.hl2]
        have hb : 10001 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
        linarith only [ha, hb]
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at hlog; push_cast at hlog; change Real.log ((p.B1 : ℝ) + 1) ≤ 3 * l2 at hlog
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log ((p.B1 : ℝ) + 1) / Real.log 2 ≤ 6 * l2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith only [hlog, hlog2_ge, hl2_pos]
      change ((scNatEnc p.B1).length : ℝ) ≤ _; linarith only [hsc, hdiv, c.hc2.hl2]
    have hlR2 : ((natEnc p.R2).length : ℝ) ≤ 5 * l2 := by
      have h1' : (natEnc p.R2).length ≤ p.R2 := by rw [natEnc_length, Nat.size_le]; exact Nat.lt_two_pow_self
      exact le_trans ((Nat.cast_le (α := ℝ)).mpr h1') (by linarith only [h3, c.hc2.hl2])
    have hlIr : ((natEnc p.irredF2).length : ℝ) ≤ 5 * l2 := by
      have h4 : (natEnc p.irredF2).length ≤ p.R2 + 1 := by
        rw [natEnc_length, Nat.size_le]; exact (computeSieveParams_irredF2_spec N).2.1
      have hcast : ((natEnc p.irredF2).length : ℝ) ≤ (p.R2 : ℝ) + 1 := by exact_mod_cast h4
      linarith only [hcast, h3, c.hc2.hl2]
    unfold thm1WorkWs thm2WorkWs; push_cast; linarith only [hlW1, hlB1, hlR2, hlIr, c.hc2.hl2]
  have hPar_le : ((paramsEnc p).length : ℝ) ≤ ((Cpar : ℝ) + 1) * (4 * l1 + 1) := by
    have h1 := hCpar N
    have hlen := encodeNatBool_length_le_log_div_log2_add_one (n := N) (by have := c.hc2.hN; omega)
    have hlog2_ge : (0.5 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog2_ge, hl1_pos]
    have hN_l : ((natEnc N).length : ℝ) ≤ 4 * l1 := by
      have hl1' : 20000 ≤ Real.log (N : ℝ) := c.hc2.hl1
      change ((encodingNatBool.encode N).length : ℝ) ≤ 4 * Real.log (N : ℝ)
      change Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) at hdiv
      linarith only [hlen, hdiv, hl1']
    have hcast : ((paramsEnc p).length : ℝ) ≤ (Cpar : ℝ) * (((natEnc N).length : ℝ) + 1) := by exact_mod_cast h1
    nlinarith only [hcast, hN_l, Nat.cast_nonneg (α := ℝ) Cpar, c.hc2.hl1]
  obtain ⟨Km, hKm_le, hKm_mul⟩ := c.hCm_K (48 * thm1ConvBitN p + 48)
  have hKm_2l2 : (Km : ℝ) ≤ 2 * Cm * l2 := by
    have h1 : ((48 * thm1ConvBitN p + 48 : ℕ) : ℝ) + 2 ≤ 200 * l1 := by push_cast; linarith only [c.hbitN_hi, c.hc2.hl1]
    have hlog1 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hlog1
    have hlog200 : Real.log 200 ≤ 6 := by
      have : (200 : ℝ) ≤ Real.exp 6 := by
        have h6 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
        rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith only [h6]
      calc Real.log 200 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) this
        _ = 6 := Real.log_exp 6
    have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
    have hlog_eq : Real.log l1 = l2 := rfl
    have hm := mul_le_mul_of_nonneg_left (show Real.log (((48 * thm1ConvBitN p + 48 : ℕ) : ℝ) + 2) + 2 ≤ 2 * l2 by
      linarith only [hlog1, hlog200, hlog_eq, c.hc2.hl2]) hCm_nn
    linarith only [hKm_le, hm, show Cm * (2 * l2) = 2 * Cm * l2 by ring]
  have hPbase_pw : (gapDecode ctx.2.2).Pairwise (· < ·) := by
    rw [hctxV.hPb_eq, gapDecode_thm2OddPrimeState]; exact thm2OddPrimesBelow_pairwise_lt (2 * p.L0)
  have hPbase_pr : ∀ q ∈ gapDecode ctx.2.2, q.Prime ∧ q < 2 * p.L0 := fun q hq => by
    rw [hctxV.hPb_eq, gapDecode_thm2OddPrimeState, thm2OddPrimesBelow_mem_iff] at hq; exact ⟨hq.1, hq.2.2⟩
  have hl1_poly : ∀ k : ℕ, k ≤ 30 → l1 ^ k ≤ (N : ℝ) / l1 ^ 3 := fun k hk => by
    rw [le_div_iff₀ (pow_pos hl1_pos 3)]
    have h1 : l1 ^ k * l1 ^ 3 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by omega)
    have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith only [h1, c.h150, hN4]
  have hN34_div3 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 10 ≤ (N : ℝ) / l1 ^ 3 := by
    rw [le_div_iff₀ (pow_pos hl1_pos 3)]
    have h1 : l1 ^ 10 * l1 ^ 3 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
    have hm := mul_le_mul_of_nonneg_left (le_trans h1 c.h150) (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
    have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    linarith only [hm, hadd, show (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 10 * l1 ^ 3 = (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 ^ 10 * l1 ^ 3) by ring]
  intro s hs t ht
  have hs_lo : 2 ≤ s := (Finset.mem_Ico.mp hs).1
  have hs_hi : s < p.K := (Finset.mem_Ico.mp hs).2
  set iv := recNodeInterval p s t
  set X := iv.1; set L := iv.2; set M_val := t.prod
  have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
  have hEv_node := hEv s hs t ht
  have hKm_node : ∀ k ≤ 48 * (natEnc (X + L)).length + 48, mulTimeBound M k ≤ Km * (k + 1) := fun k hk =>
    hKm_mul k (le_trans hk (by
      have hXL : (natEnc (X + L)).length ≤ (natEnc (thm1NPrime p)).length := natEnc_length_mono hinv.hXL_le_n'
      unfold thm1ConvBitN; clear * - hXL; omega))
  have hElim := thm1_elimOddSquares_bounds c hinv hPbase_pw hPbase_pr hCp1 hCp hKm_2l2 hKm_node
  dsimp only at hElim
  set A := thm1AM p.K M_val
  set E := elimOddSquaresFrom A X (X + L) ctx.2.2
  set Tgt := (L : ℝ) + ((X + L : ℕ) : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
  set Stgt := (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
  have hTgt_nn : 0 ≤ Tgt := by dsimp only [Tgt]; positivity
  have hStgt_nn : 0 ≤ Stgt := by dsimp only [Stgt]; positivity
  have hN3_N2 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 ^ 2 :=
    div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hl1_pos) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
  have hN2_T : (N : ℝ) / l1 ^ 2 ≤ Tgt := by
    have : 0 ≤ (L : ℝ) + ((X + L : ℕ) : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) := by positivity
    dsimp only [Tgt]; linarith only [this]
  have hN2_S : (N : ℝ) / l1 ^ 2 ≤ Stgt := by
    have : 0 ≤ (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) := by positivity
    dsimp only [Stgt]; linarith only [this]
  have hN3_T : (N : ℝ) / l1 ^ 3 ≤ Tgt := le_trans hN3_N2 hN2_T
  have hN3_S : (N : ℝ) / l1 ^ 3 ≤ Stgt := le_trans hN3_N2 hN2_S
  have hL_4NK : (L : ℝ) ≤ 4 * (N : ℝ) / (p.K : ℝ) := (thm1_elim_interval_facts c hinv).2.2.2.1
  have hL_l2k_S : ∀ k : ℕ, k ≤ 3 → (L : ℝ) * l2 ^ k / l1 ≤ 4 * Stgt := fun k hk => by
    have h1 := mul_le_mul_of_nonneg_right hL_4NK (div_nonneg (pow_nonneg hl2_pos.le k) hl1_pos.le)
    have h2 : l2 ^ k ≤ l2 ^ 3 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) hk
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hN_pos.le)) (mul_nonneg hK_pos.le hl1_pos.le)
    have hnn : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
    dsimp only [Stgt]
    linarith only [h1, h3, hnn,
      show 4 * (N : ℝ) / (p.K : ℝ) * (l2 ^ k / l1) = 4 * (N : ℝ) * l2 ^ k / ((p.K : ℝ) * l1) by ring,
      show (L : ℝ) * (l2 ^ k / l1) = (L : ℝ) * l2 ^ k / l1 by ring,
      show 4 * (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) = 4 * ((N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1)) by ring]
  have hL_l2k_T : ∀ k : ℕ, k ≤ 6 → (L : ℝ) * l2 ^ k / l1 ≤ Tgt := fun k hk => by
    have h1 : l2 ^ k ≤ l1 := by
      have ha : l2 ^ k ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) hk
      have hb : l1 ^ κ' ≤ l1 := by
        calc l1 ^ κ' ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_le])
          _ = l1 := Real.rpow_one _
      linarith only [ha, c.hl2_6_le_k, hb]
    have h2 := mul_le_of_le_one_right (Nat.cast_nonneg L) ((div_le_one hl1_pos).mpr h1)
    have hnn : 0 ≤ ((X + L : ℕ) : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by positivity
    dsimp only [Tgt]; linarith only [h2, hnn, show (L : ℝ) * (l2 ^ k / l1) = (L : ℝ) * l2 ^ k / l1 by ring]
  have hS2_S3 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≤ Stgt := by
    have h1 : (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide : 2 ≤ 3)) hN_pos.le) (by positivity)
    dsimp only [Stgt]; linarith only [h1]
  have hCpar1 : (1 : ℝ) ≤ (Cpar : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) Cpar]
  obtain ⟨Csum, hCsum_def⟩ : ∃ Csum : ℝ, Csum = (Civp : ℝ) + (Cam : ℝ) + (Cxor : ℝ) + (Cpar : ℝ) + Cev + Cctx + Cfl + 1 := ⟨_, rfl⟩
  have hCsum1 : (1 : ℝ) ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Civp, Nat.cast_nonneg (α := ℝ) Cam, Nat.cast_nonneg (α := ℝ) Cxor,
      Nat.cast_nonneg (α := ℝ) Cpar, hCev_pos, hCctx_pos, hCfl_pos]
  have hCpar_S0 : (Cpar : ℝ) + 1 ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Civp, Nat.cast_nonneg (α := ℝ) Cam, Nat.cast_nonneg (α := ℝ) Cxor,
      hCev_pos, hCctx_pos, hCfl_pos]
  have hCivp_S0 : (Civp : ℝ) ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Cpar, Nat.cast_nonneg (α := ℝ) Cam, Nat.cast_nonneg (α := ℝ) Cxor,
      hCev_pos, hCctx_pos, hCfl_pos]
  have hCam_S0 : (Cam : ℝ) ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Cpar, Nat.cast_nonneg (α := ℝ) Civp, Nat.cast_nonneg (α := ℝ) Cxor,
      hCev_pos, hCctx_pos, hCfl_pos]
  have hCxor_S0 : (Cxor : ℝ) ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Cpar, Nat.cast_nonneg (α := ℝ) Civp, Nat.cast_nonneg (α := ℝ) Cam,
      hCev_pos, hCctx_pos, hCfl_pos]
  have hCctx_S0 : Cctx ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Cpar, Nat.cast_nonneg (α := ℝ) Civp, Nat.cast_nonneg (α := ℝ) Cam,
      Nat.cast_nonneg (α := ℝ) Cxor, hCev_pos, hCfl_pos]
  have hCev_S0 : Cev ≤ Csum := by
    rw [hCsum_def]
    linarith only [Nat.cast_nonneg (α := ℝ) Cpar, Nat.cast_nonneg (α := ℝ) Civp, Nat.cast_nonneg (α := ℝ) Cam,
      Nat.cast_nonneg (α := ℝ) Cxor, hCctx_pos, hCfl_pos]
  -- Helper: any `a ≤ 10^4 * (Cpar+1) * l1` has `mulTimeBound M (200 * a) ≤ 10^8 * (Cpar+1) * Cm * l1^2`!
  have hPolyMul : ∀ (L0 : ℕ), (L0 : ℝ) ≤ 10 ^ 4 * ((Cpar : ℝ) + 1) * l1 →
      (mulTimeBound M (200 * L0) : ℝ) ≤ 10 ^ 8 * ((Cpar : ℝ) + 1) * Cm * l1 ^ 2 := by
    intro L0 hL0
    have h1 := c.hCm_all (200 * L0)
    have h200 : ((200 * L0 : ℕ) : ℝ) + 1 ≤ 3 * 10 ^ 6 * ((Cpar : ℝ) + 1) * l1 := by
      push_cast; nlinarith only [hL0, c.hc2.hl1, hCpar1]
    have hlog : Real.log (((200 * L0 : ℕ) : ℝ) + 2) + 1 ≤ l1 := by
      have hle2 : ((200 * L0 : ℕ) : ℝ) + 2 ≤ 4 * 10 ^ 6 * l1 ^ 2 := by
        have hC := mul_le_mul_of_nonneg_right hCpar_le hl1_pos.le
        have h2' : 3 * 10 ^ 6 * ((Cpar : ℝ) + 1) * l1 ≤ 3 * 10 ^ 6 * l1 ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 6)
          linarith only [hm, show 3 * 10 ^ 6 * (((Cpar : ℝ) + 1) * l1) = 3 * 10 ^ 6 * ((Cpar : ℝ) + 1) * l1 by ring,
            show 3 * 10 ^ 6 * (l1 * l1) = 3 * 10 ^ 6 * l1 ^ 2 by ring]
        nlinarith only [h200, h2', c.hc2.hl1]
      have hlog_m := Real.log_le_log (by positivity) hle2
      rw [Real.log_mul (by norm_num) (pow_pos hl1_pos 2).ne', Real.log_pow] at hlog_m
      have hlog46 : Real.log (4 * 10 ^ 6 : ℝ) ≤ 20 := by
        have : (4 * 10 ^ 6 : ℝ) ≤ Real.exp 20 := by
          have h2 : (2.7 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 20
          rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
        calc Real.log (4 * 10 ^ 6 : ℝ) ≤ Real.log (Real.exp 20) := Real.log_le_log (by norm_num) this
          _ = 20 := Real.log_exp 20
      have hlogl1 : Real.log l1 ≤ l1 / 10 := by
        have h100 : Real.log 100 ≤ 5 := by
          have : (100 : ℝ) ≤ Real.exp 5 := by
            have h5 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
            rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith only [h5]
          calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) this
            _ = 5 := Real.log_exp 5
        have hdiv : Real.log l1 = Real.log (l1 / 100) + Real.log 100 := by
          have heq : l1 = (l1 / 100) * 100 := by ring
          conv_lhs => rw [heq]
          rw [Real.log_mul (by linarith only [c.hc2.hl1]) (by norm_num)]
        have hle := Real.log_le_sub_one_of_pos (show 0 < l1 / 100 by linarith only [c.hc2.hl1])
        linarith only [hdiv, hle, h100, c.hc2.hl1]
      rw [Nat.cast_ofNat] at hlog_m; linarith only [hlog_m, hlog46, hlogl1, c.hc2.hl1]
    have hlog_nn : 0 ≤ Real.log (((200 * L0 : ℕ) : ℝ) + 2) + 1 :=
      add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (200 * L0)])) zero_le_one
    have hm := mul_le_mul h200 hlog hlog_nn (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm (by linarith only [c.hc2.hCm1] : 0 ≤ Cm)
    linarith only [h1, hm2, show Cm * (3 * 10 ^ 6 * ((Cpar : ℝ) + 1) * l1 * l1) = 3 * 10 ^ 6 * ((Cpar : ℝ) + 1) * Cm * l1 ^ 2 by ring,
      show 0 ≤ ((Cpar : ℝ) + 1) * Cm * l1 ^ 2 by positivity,
      show Cm * (((200 * L0 : ℕ) : ℝ) + 1) * (Real.log (((200 * L0 : ℕ) : ℝ) + 2) + 1) =
        Cm * ((((200 * L0 : ℕ) : ℝ) + 1) * (Real.log (((200 * L0 : ℕ) : ℝ) + 2) + 1)) by ring]
  -- 1. `tmThm1IntervalParams M (p, L)` & `tmThm1AM M (p.K, M_val)` bounds
  have hCsum_nn : 0 ≤ Csum := by linarith only [hCsum1]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hCpar1_nn : 0 ≤ (Cpar : ℝ) + 1 := add_nonneg (Nat.cast_nonneg Cpar) zero_le_one
  have hNl3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := div_nonneg (Nat.cast_nonneg N) (pow_nonneg hl1_pos.le 3)
  have hCM1 : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le c.hc2.hCm1 c.hc2.hMp1
  have hPolyBox : ∀ (C0 L0 : ℕ), (C0 : ℝ) ≤ Csum → (L0 : ℝ) ≤ 10 ^ 4 * ((Cpar : ℝ) + 1) * l1 →
      (C0 : ℝ) * ((L0 : ℝ) ^ 2 + (mulTimeBound M (200 * L0) : ℝ)) ≤ 10 ^ 10 * Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3) ∧
      (C0 : ℝ) * ((L0 : ℝ) + (mulTimeBound M (200 * L0) : ℝ) * (maxPushCount M.tm : ℝ)) ≤ 10 ^ 10 * Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3) ∧
      (C0 : ℝ) * (L0 : ℝ) ≤ 10 ^ 5 * Csum ^ 2 * ((N : ℝ) / l1 ^ 3) := by
    intro C0 L0 hC0_S hL0_len
    have hmul := hPolyMul L0 hL0_len
    have hL0_sq : (L0 : ℝ) ^ 2 ≤ 10 ^ 8 * ((Cpar : ℝ) + 1) ^ 2 * l1 ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg L0) hL0_len 2
      linarith only [hsq, show (10 ^ 4 * ((Cpar : ℝ) + 1) * l1) ^ 2 = 10 ^ 8 * ((Cpar : ℝ) + 1) ^ 2 * l1 ^ 2 by ring]
    have h2l3 := hl1_poly 2 (by decide)
    have h1l3 : l1 ≤ (N : ℝ) / l1 ^ 3 := by have h := hl1_poly 1 (by decide); rwa [pow_one] at h
    have hC2 : ((Cpar : ℝ) + 1) ^ 2 ≤ Csum ^ 2 := pow_le_pow_left₀ hCpar1_nn hCpar_S0 2
    have hC1 : (Cpar : ℝ) + 1 ≤ Csum ^ 2 := le_trans hCpar_S0 (by nlinarith only [hCsum1])
    have hCS2_nn : 0 ≤ Csum ^ 2 := sq_nonneg Csum
    have hCS3_nn : 0 ≤ Csum ^ 3 := pow_nonneg hCsum_nn 3
    have h10_8_CS2 : 0 ≤ 10 ^ 8 * Csum ^ 2 := mul_nonneg (by norm_num) hCS2_nn
    have h10_4_CS2 : 0 ≤ 10 ^ 4 * Csum ^ 2 := mul_nonneg (by norm_num) hCS2_nn
    have hA_t : 10 ^ 8 * ((Cpar : ℝ) + 1) ^ 2 * l1 ^ 2 ≤ 10 ^ 8 * Csum ^ 2 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hC2 (by norm_num : (0 : ℝ) ≤ 10 ^ 8)) h2l3 (sq_nonneg l1) h10_8_CS2
      have hm2 := le_mul_of_one_le_right (mul_nonneg h10_8_CS2 hNl3_nn) c.hc2.hCm1
      linarith only [hm1, hm2, show 10 ^ 8 * Csum ^ 2 * ((N : ℝ) / l1 ^ 3) * Cm = 10 ^ 8 * Csum ^ 2 * Cm * ((N : ℝ) / l1 ^ 3) by ring]
    have hB_t : 10 ^ 8 * ((Cpar : ℝ) + 1) * Cm * l1 ^ 2 ≤ 10 ^ 8 * Csum ^ 2 * Cm * ((N : ℝ) / l1 ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ) ≤ 10 ^ 8)) hCm_nn)
        h2l3 (sq_nonneg l1) (mul_nonneg h10_8_CS2 hCm_nn)
    have h1_t : (L0 : ℝ) ^ 2 + (mulTimeBound M (200 * L0) : ℝ) ≤ 2 * 10 ^ 8 * Csum ^ 2 * Cm * ((N : ℝ) / l1 ^ 3) :=
      by linarith only [hL0_sq, hA_t, hmul, hB_t]
    have hA_s : (L0 : ℝ) ≤ 10 ^ 4 * Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3) := by
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ) ≤ 10 ^ 4)) h1l3 hl1_pos.le h10_4_CS2
      have hm2 := le_mul_of_one_le_right (mul_nonneg h10_4_CS2 hNl3_nn) hCM1
      linarith only [hL0_len, hm1, hm2, show 10 ^ 4 * Csum ^ 2 * ((N : ℝ) / l1 ^ 3) * (Cm * Mp) = 10 ^ 4 * Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3) by ring]
    have hB_s : (mulTimeBound M (200 * L0) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 8 * Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3) := by
      have hm1 := mul_le_mul hmul c.hc2.hMp_ge (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCpar1_nn) hCm_nn) (sq_nonneg l1))
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by norm_num : (0 : ℝ) ≤ 10 ^ 8))
        (mul_nonneg hCm_nn hMp_nn)) h2l3 (sq_nonneg l1) (mul_nonneg h10_8_CS2 (mul_nonneg hCm_nn hMp_nn))
      linarith only [hm1, hm2,
        show 10 ^ 8 * ((Cpar : ℝ) + 1) * Cm * l1 ^ 2 * Mp = 10 ^ 8 * ((Cpar : ℝ) + 1) * (Cm * Mp) * l1 ^ 2 by ring,
        show 10 ^ 8 * Csum ^ 2 * (Cm * Mp) * ((N : ℝ) / l1 ^ 3) = 10 ^ 8 * Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3) by ring]
    have hnn_s2 : 0 ≤ Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCS2_nn hCm_nn) hMp_nn) hNl3_nn
    have h1_s : (L0 : ℝ) + (mulTimeBound M (200 * L0) : ℝ) * (maxPushCount M.tm : ℝ) ≤
        2 * 10 ^ 8 * Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3) := by linarith only [hA_s, hB_s, hnn_s2]
    have hmt := mul_le_mul hC0_S h1_t (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hCsum_nn
    have hms := mul_le_mul hC0_S h1_s (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hCsum_nn
    have hmo := mul_le_mul hC0_S (le_trans hL0_len (mul_le_mul (mul_le_mul_of_nonneg_left hCpar_S0 (by norm_num : (0 : ℝ) ≤ 10 ^ 4))
      h1l3 hl1_pos.le (mul_nonneg (by norm_num) hCsum_nn))) (Nat.cast_nonneg L0) hCsum_nn
    have hnn_t3 : 0 ≤ Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg (mul_nonneg hCS3_nn hCm_nn) hNl3_nn
    have hnn_s3 : 0 ≤ Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3) := mul_nonneg (mul_nonneg (mul_nonneg hCS3_nn hCm_nn) hMp_nn) hNl3_nn
    have hnn_o2 : 0 ≤ Csum ^ 2 * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCS2_nn hNl3_nn
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hmt, hnn_t3,
        show Csum * (2 * 10 ^ 8 * Csum ^ 2 * Cm * ((N : ℝ) / l1 ^ 3)) = 2 * 10 ^ 8 * (Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 10 * Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 10 * (Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    · linarith only [hms, hnn_s3,
        show Csum * (2 * 10 ^ 8 * Csum ^ 2 * Cm * Mp * ((N : ℝ) / l1 ^ 3)) = 2 * 10 ^ 8 * (Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 10 * Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3) = 10 ^ 10 * (Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3)) by ring]
    · linarith only [hmo, hnn_o2,
        show Csum * (10 ^ 4 * Csum * ((N : ℝ) / l1 ^ 3)) = 10 ^ 4 * (Csum ^ 2 * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 5 * Csum ^ 2 * ((N : ℝ) / l1 ^ 3) = 10 ^ 5 * (Csum ^ 2 * ((N : ℝ) / l1 ^ 3)) by ring]
  have hIvp_len : (((pairBitEnc paramsEnc natEnc (p, L)).length + 1 : ℕ) : ℝ) ≤ 10 ^ 4 * ((Cpar : ℝ) + 1) * l1 := by
    rw [Nat.cast_add, Nat.cast_one, pairBitEnc_length]; push_cast
    have hLlen : ((natEnc L).length : ℝ) ≤ 4 * l1 :=
      le_trans (by exact_mod_cast le_trans (natEnc_length_mono (le_trans (Nat.le_add_left L X) hinv.hXL_le_n')) (Nat.le_succ _)) c.hbitN_hi
    nlinarith only [hPar_le, hLlen, c.hc2.hl1, hCpar1]
  have hIvp_ts : ((tmThm1IntervalParams M).timeOf (p, L) : ℝ) ≤ 10 ^ 10 * Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3) ∧
      ((tmThm1IntervalParams M).spaceOf (p, L) : ℝ) ≤ 10 ^ 10 * Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3) ∧
      ((thm1IvParamsEnc (thm1IntervalParamsFn (p, L))).length : ℝ) ≤ 10 ^ 5 * Csum ^ 2 * ((N : ℝ) / l1 ^ 3) := by
    have hb := hCivp p L; dsimp only at hb
    have hbox := hPolyBox Civp ((pairBitEnc paramsEnc natEnc (p, L)).length + 1) hCivp_S0 hIvp_len
    exact ⟨le_trans (by exact_mod_cast hb.1) hbox.1, le_trans (by exact_mod_cast hb.2.1) hbox.2.1,
      le_trans (by exact_mod_cast hb.2.2) hbox.2.2⟩
  have hAM_len : (((nat2Enc (p.K, M_val)).length + 1 : ℕ) : ℝ) ≤ 10 ^ 4 * ((Cpar : ℝ) + 1) * l1 := by
    rw [Nat.cast_add, Nat.cast_one]; dsimp only [nat2Enc]; rw [pairBitEnc_length]; push_cast
    have hKlen : ((natEnc p.K).length : ℝ) ≤ 4 * l1 :=
      le_trans (by exact_mod_cast le_trans (natEnc_length_mono (le_trans (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1) le_rfl)) (Nat.le_succ _)) c.hbitN_hi
    have hMlen : ((natEnc M_val).length : ℝ) ≤ 4 * l1 := by
      have hMle : M_val ≤ p.K := by have hlt : M_val * M_val < p.K := hinv.hM_sq_lt; clear * - hlt; nlinarith
      exact le_trans (by exact_mod_cast le_trans (natEnc_length_mono (le_trans hMle (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1))) (Nat.le_succ _)) c.hbitN_hi
    nlinarith only [hKlen, hMlen, c.hc2.hl1, hCpar1]
  have hAM_ts : ((tmThm1AM M).timeOf (p.K, M_val) : ℝ) ≤ 10 ^ 10 * Csum ^ 3 * Cm * ((N : ℝ) / l1 ^ 3) ∧
      ((tmThm1AM M).spaceOf (p.K, M_val) : ℝ) ≤ 10 ^ 10 * Csum ^ 3 * Cm * Mp * ((N : ℝ) / l1 ^ 3) := by
    have hb := hCam p.K M_val; dsimp only at hb
    have hbox := hPolyBox Cam ((nat2Enc (p.K, M_val)).length + 1) hCam_S0 hAM_len
    exact ⟨le_trans (by exact_mod_cast hb.1) hbox.1, le_trans (by exact_mod_cast hb.2.1) hbox.2.1⟩
  -- 2. `tmXorGapStreamIntoTape` bound on `E := elimOddSquaresFrom A X (X + L) ctx.2.2`
  set ivp := thm1IntervalParamsFn (p, L)
  set segIn : EvalIntervalIn := ((ivp.1, ((X, L), ivp.2)), ctx.1.2)
  set seg := evalCompressedIntervalFn segIn
  set xIn : PointXorIn := (seg.1, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
  have hW1_pos_nat : 1 ≤ p.W1 := hctxV.guard_facts.2.2.1
  have hW1_dvd_L : p.W1 ∣ L := dvd_trans hctxV.guard_facts.2.2.2.2.2.2.2.2.2.2.2.1
    (dvd_trans hctxV.guard_facts.2.2.2.2.2.2.2.2.2.2.2.2.1 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L))
  have hPrec := hctxV.evalPrec hinv
  have hhp : ∀ m < X + L, ctx.1.2.count m = higherPowerCount m := fun m hm => by
    rw [hctxV.hhp_eq]
    exact genHigherPowerTriples_count (lt_of_lt_of_le hm hinv.hXL_le_n')
  have hT0len : seg.1.length = (L / p.W1) * p.B1 :=
    (tmEvalCompressedInterval_correct (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) (thm1NPrime p) _ _ _ ctx.1.2 hPrec hhp).2.1
  have hXLW : (natEnc (X + L)).length ≤ thm1WorkW p := by
    have h1 : (natEnc (X + L)).length ≤ (natEnc (thm1NPrime p)).length := natEnc_length_mono hinv.hXL_le_n'
    unfold thm1WorkW thm1ConvBitN; clear * - h1; omega
  have hE_mem : ∀ x ∈ gapDecode E, X ≤ x ∧ x < X + L := gapDecode_elimOddSquaresFrom_mem_Ico A X (X + L) ctx.2.2
  have hXor := hCxor X L p.W1 p.B1 p.R2 p.irredF2 (thm1WorkW p) (thm1WorkWs p) seg.1 E
    hW_pos hWs_pos hWsW hW1_pos_nat hW1_dvd_L hT0len
    (le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLW)
    (le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLW) hXLW
    (by unfold thm1WorkWs thm2WorkWs; omega) (by unfold thm1WorkWs thm2WorkWs; omega)
    (by unfold thm1WorkWs thm2WorkWs; omega) (by unfold thm1WorkWs thm2WorkWs; omega) hE_mem
  have hE_len_le_bits : E.length ≤ gapStreamBits E := by
    have hgen : ∀ xs : List ℕ, xs.length ≤ gapStreamBits xs := by
      intro xs; unfold gapStreamBits
      induction xs with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact hgen E
  have hE_bits_le : (gapStreamBits E : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) := hElim.2.2
  have hE_len_R : (E.length : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * l2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l1) :=
    le_trans (by exact_mod_cast hE_len_le_bits) hE_bits_le
  -- Bound `gapStreamSqBits E` via `thm1_gapStreamSqBits_elim_le`!
  have hE_sq : (gapStreamSqBits E : ℝ) ≤ 10 ^ 13 * ((L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) / l1 ^ 2) :=
    thm1_gapStreamSqBits_elim_le hN1 c.hc2.hl1 c.hc2.hl2 c.hc2.hl2_le_l1
      (le_trans (by exact_mod_cast le_trans (Nat.le_add_left L X) hinv.hXL_le_n') c.hn'_hi)
      hN34_div3 hN3_N2 hE_mem hE_len_R
  have hLW1_le : ((L / p.W1 : ℕ) : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
    have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hW1_pos_nat)]; exact_mod_cast Nat.div_mul_le_self L p.W1
    have hW1_inv := (ctx_derived c.hc2).2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
    linarith only [h1, h2, show (L : ℝ) * (1 / (p.W1 : ℝ)) = (L : ℝ) / (p.W1 : ℝ) by ring,
      show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
  have hTape_bd : (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤ 10 ^ 8 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 3) := by
    have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2]
    have hm := mul_le_mul (show ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 2000 * (L : ℝ) / l1 + 1 by linarith only [hLW1_le]) hB11
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg L)) hl1_pos.le) zero_le_one)
    have hl2_2 : l2 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := le_trans (pow_le_pow_left₀ hl2_pos.le c.hc2.hl2_le_l1 2) (hl1_poly 2 (by decide))
    push_cast
    have hnn1 : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := div_nonneg (mul_nonneg (Nat.cast_nonneg L) (sq_nonneg l2)) hl1_pos.le
    have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 3 := hNl3_nn
    linarith only [hm, hl2_2, hnn1, hnn2,
      show (2000 * (L : ℝ) / l1 + 1) * (10001 * l2 ^ 2) = 2.0002 * 10 ^ 7 * ((L : ℝ) * l2 ^ 2 / l1) + 10001 * l2 ^ 2 by ring]
  have hXor_TS := thm1_recEvalLarge_xor_bounds hN_pos c.hc2.hl1 c.hc2.hl2 c.hc2.hl2_le_l1
    hCsum1 hCxor_S0 hTgt_nn hStgt_nn c.hW_hi hWs_hi c.hc2.hB1_hi hl1_poly hN34_div3
    hN3_T hN2_T hN3_S hL_l2k_T hL_l2k_S hTape_bd hE_bits_le hE_len_R hE_sq hXor
  have hXor_T : (tmXorGapStreamIntoTape.timeOf xIn : ℝ) ≤ 10 ^ 19 * Csum * Tgt := hXor_TS.1
  have hXor_S : (tmXorGapStreamIntoTape.spaceOf xIn : ℝ) ≤ 10 ^ 14 * Csum * Stgt := hXor_TS.2
  -- 3. `Len` term in `tmRecEvalLarge_bounds`
  have hLen_bd :
      let Len := (recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
        (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
        (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1
      (Len : ℝ) ≤ 10 ^ 12 * Csum ^ 2 * Tgt ∧ (Len : ℝ) ≤ 10 ^ 12 * Csum ^ 2 * Stgt := by
    intro Len
    have hCtx_len : ((recCtxEnc ctx).length : ℝ) ≤ Csum * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
      have hC : Cctx ≤ Csum := hCctx_S0
      have h1 := hCtxL.1
      have h2 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≥ 0 :=
        add_nonneg (div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)) (div_nonneg hN_pos.le (sq_nonneg l1))
      have hm := mul_le_mul_of_nonneg_right hC h2
      linarith only [h1, hm]
    have hIn_len : ((recEvalInEnc (ctx, ((X, L), M_val))).length : ℝ) ≤
        4 * Csum * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) + 500 * l1 := by
      have hlen_eq : (recEvalInEnc (ctx, ((X, L), M_val))).length =
          2 * (recCtxEnc ctx).length + 2 + (2 * (2 * (natEnc X).length + 2 + (natEnc L).length) + 2 + (natEnc M_val).length) := by
        have h1 := pairBitEnc_length recCtxEnc (pairBitEnc nat2Enc natEnc) (ctx, ((X, L), M_val))
        have h2 := pairBitEnc_length nat2Enc natEnc ((X, L), M_val)
        have h3 := pairBitEnc_length natEnc natEnc (X, L)
        change (pairBitEnc recCtxEnc (pairBitEnc nat2Enc natEnc) (ctx, ((X, L), M_val))).length = _
        rw [h1, h2, h3]
      rw [hlen_eq]
      have hX_l : ((natEnc X).length : ℝ) ≤ 4 * l1 := le_trans (by exact_mod_cast le_trans (natEnc_length_mono (le_trans (Nat.le_add_right X L) hinv.hXL_le_n')) (Nat.le_succ _)) c.hbitN_hi
      have hL_l : ((natEnc L).length : ℝ) ≤ 4 * l1 := le_trans (by exact_mod_cast le_trans (natEnc_length_mono (le_trans (Nat.le_add_left L X) hinv.hXL_le_n')) (Nat.le_succ _)) c.hbitN_hi
      have hM_l : ((natEnc M_val).length : ℝ) ≤ 4 * l1 := by
        have hMle : M_val ≤ p.K := by have hlt : M_val * M_val < p.K := hinv.hM_sq_lt; clear * - hlt; nlinarith
        exact le_trans (by exact_mod_cast le_trans (natEnc_length_mono (le_trans hMle (Nat.le_mul_of_pos_right p.K hctxV.guard_facts.2.1))) (Nat.le_succ _)) c.hbitN_hi
      have hCtx_nn : 0 ≤ Csum * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) :=
        mul_nonneg (by linarith only [hCsum1]) (add_nonneg (div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)) (div_nonneg hN_pos.le (sq_nonneg l1)))
      push_cast
      linarith only [hCtx_len, hCtx_nn, hX_l, hL_l, hM_l, c.hc2.hl1,
        show 4 * Csum * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) =
          4 * (Csum * ((N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) by ring]
    have hSeg_len : ((evalIntervalOutEnc seg).length : ℝ) ≤
        20 * (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) + 10 ^ 5 * Csum * ((N : ℝ) / l1 ^ 3) := by
      dsimp only [evalIntervalOutEnc]
      rw [pairBitEnc_length, flatSyndromeTapeEnc_length, hT0len]
      have hF_le : (listBitEnc natEnc seg.2).length ≤ recMaxFlagsBound p * (2 * thm1WorkW p + 2) := by
        have hF_len : seg.2.length ≤ recMaxFlagsBound p := by
          have hOv := tmEvalCompressedInterval_overflow_le (thm1OuterConvParams p L) (thm1NearConvParams p L)
            X L (thm1NearE p) (thm1NearL2 p L) (thm1NPrime p) _ _ _ ctx.1.2 hPrec hhp
          change (seg.2.length : ℝ) ≤
            72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) * (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) /
              ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 at hOv
          have hlt := Nat.lt_floor_add_one
            (72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) * (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) /
              ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2)
          have hleR : (seg.2.length : ℝ) ≤ (recMaxFlagsBound p : ℝ) := by
            unfold recMaxFlagsBound; push_cast; linarith only [hOv, hlt]
          exact_mod_cast hleR
        have hF_bits : ∀ f ∈ seg.2, (natEnc f).length ≤ thm1WorkW p :=
          evalCompressedIntervalFn_flags_bitlen_le (thm1OuterConvParams p L) (thm1NearConvParams p L)
            X L (thm1NearE p) (thm1NearL2 p L) (thm1WorkW p) ctx.1.2 hW_pos hXLW
        have hgen : ∀ xs : List ℕ, (∀ f ∈ xs, (natEnc f).length ≤ thm1WorkW p) → (listBitEnc natEnc xs).length ≤ xs.length * (2 * thm1WorkW p + 2) := by
          intro xs hxs; induction xs with
          | nil => simp [listBitEnc]
          | cons a as ih =>
            simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil, Nat.add_mul, one_mul]
            have ha := hxs a (by simp); have has := ih (fun z hz => hxs z (by simp [hz])); omega
        exact le_trans (hgen seg.2 hF_bits) (Nat.mul_le_mul_right _ hF_len)
      have hF_R : ((listBitEnc natEnc seg.2).length : ℝ) ≤ 10 ^ 4 * Csum * ((N : ℝ) / l1 ^ 3) := by
        have hcast : ((listBitEnc natEnc seg.2).length : ℝ) ≤ (recMaxFlagsBound p : ℝ) * (2 * (thm1WorkW p : ℝ) + 2) := by exact_mod_cast hF_le
        have hFl_S : (recMaxFlagsBound p : ℝ) ≤ Csum * ((N : ℝ) / l1 ^ 130) := by
          have h150_130 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 130 :=
            div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 130) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
          have hm := le_mul_of_one_le_left (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 130)) hCsum1
          linarith only [hFl, h150_130, hm]
        have hW2 : 2 * (thm1WorkW p : ℝ) + 2 ≤ 8001 * l1 := by linarith only [c.hW_hi, c.hc2.hl1]
        have hm := mul_le_mul hFl_S hW2 (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num)) (mul_nonneg (by linarith only [hCsum1]) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 130)))
        have hrew : Csum * ((N : ℝ) / l1 ^ 130) * (8001 * l1) = 8001 * Csum * ((N : ℝ) / l1 ^ 129) := by field_simp [hl1_pos.ne']
        have h129 : (N : ℝ) / l1 ^ 129 ≤ (N : ℝ) / l1 ^ 3 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        have hm2 := mul_le_mul_of_nonneg_left h129 (show 0 ≤ 8001 * Csum by linarith only [hCsum1])
        have hnn : 0 ≤ Csum * ((N : ℝ) / l1 ^ 3) := mul_nonneg (by linarith only [hCsum1]) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
        linarith only [hcast, hm, hrew, hm2, hnn]
      have h8T : ((2 * (4 * (L / p.W1 * p.B1)) : ℕ) : ℝ) ≤ 8 * (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) := by
        have hmul := Nat.mul_le_mul (Nat.le_add_right (L / p.W1) 1) (Nat.le_add_right p.B1 1)
        have hnat : 2 * (4 * (L / p.W1 * p.B1)) ≤ 8 * ((L / p.W1 + 1) * (p.B1 + 1)) := by clear * - hmul; omega
        exact_mod_cast hnat
      have h2C : (2 : ℝ) ≤ Csum * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (2 : ℝ) ≤ (N : ℝ) / l1 ^ 3 := by have := hl1_poly 1 (by decide); rw [pow_one] at this; linarith only [this, c.hc2.hl1]
        exact le_trans h1 (le_mul_of_one_le_left (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hCsum1)
      have hnn1 : (0 : ℝ) ≤ (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ Csum * ((N : ℝ) / l1 ^ 3) := mul_nonneg (by linarith only [hCsum1]) (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
      linarith only [h8T, hF_R, h2C, hnn1, hnn2]
    have hT1_len : ((flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length : ℝ) ≤
        4 * (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) := by
      rw [flatSyndromeTapeEnc_length, (tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2 hW1_pos_nat hW1_dvd_L seg.1 hT0len E hE_mem).1]
      push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) (L / p.W1), Nat.cast_nonneg (α := ℝ) p.B1]
    have hA_len : ((natEnc A).length : ℝ) ≤ 4 * l1 := by
      have hA_le_n' : A ≤ thm1NPrime p := by
        have h1 : oddStart A ≤ (X + L).sqrt.sqrt := (thm1_elim_interval_facts c hinv).2.2.2.2.2.2.2.2.2.2.1
        have h2 : A ≤ oddStart A := by unfold oddStart; split_ifs <;> omega
        have h3 : (X + L).sqrt.sqrt ≤ X + L := le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
        have h4 : X + L ≤ thm1NPrime p := hinv.hXL_le_n'
        exact le_trans (le_trans h2 h1) (le_trans h3 h4)
      exact le_trans ((Nat.cast_le (α := ℝ)).mpr (le_trans (natEnc_length_mono hA_le_n') (Nat.le_succ _))) c.hbitN_hi
    have hE_enc : ((listBitEnc natEnc E).length : ℝ) = 2 * (gapStreamBits E : ℝ) := by
      change ((natListEnc E).length : ℝ) = _; exact_mod_cast natListEnc_length_eq E
    have h1l3 : l1 ≤ (N : ℝ) / l1 ^ 3 := by have h := hl1_poly 1 (by decide); rwa [pow_one] at h
    have hN34_1 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ (N : ℝ) / l1 ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left (by have h := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 10); rwa [pow_one] at h) (Real.rpow_nonneg hN_pos.le _)) hN34_div3
    have hCsum_2 : Csum ≤ Csum ^ 2 := by nlinarith only [hCsum1]
    have h1_S2 : (1 : ℝ) ≤ Csum ^ 2 := by nlinarith only [hCsum1]
    dsimp only [Len]; push_cast
    refine ⟨?_, ?_⟩
    · have hCtx_T : (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≤ Tgt := by
        have : 0 ≤ (L : ℝ) + ((X + L : ℕ) : ℝ) * l2 / l1 := add_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hl2_pos.le) hl1_pos.le)
        dsimp only [Tgt]; linarith only [this]
      have hTape_T : (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤ 2 * 10 ^ 8 * Tgt := by
        linarith only [hTape_bd, hL_l2k_T 2 (by decide), hN3_T]
      have hE_T : (gapStreamBits E : ℝ) ≤ 2 * 10 ^ 8 * Tgt := by
        have h1 := hL_l2k_T 1 (by decide); rw [pow_one] at h1
        linarith only [hE_bits_le, h1, hN34_1, hN3_T]
      have h1T : (1 : ℝ) ≤ Tgt := by linarith only [c.hc2.hl1, h1l3, hN3_T]
      have hCS2_T : Csum * Tgt ≤ Csum ^ 2 * Tgt := mul_le_mul_of_nonneg_right hCsum_2 hTgt_nn
      have hT_CS2 : Tgt ≤ Csum ^ 2 * Tgt := le_mul_of_one_le_left hTgt_nn h1_S2
      have hC_nn : 0 ≤ Csum ^ 2 * Tgt := mul_nonneg (sq_nonneg _) hTgt_nn
      linarith only [hIn_len, hCtx_T, hIvp_ts.2.2, hSeg_len, hA_len, hE_enc, hE_T, hT1_len, hTape_T, h1l3, hN3_T, h1T,
        mul_le_mul_of_nonneg_left hCtx_T (show 0 ≤ 4 * Csum by linarith only [hCsum1]),
        mul_le_mul_of_nonneg_left hN3_T (show 0 ≤ 10 ^ 5 * Csum ^ 2 by nlinarith only [hCsum1]),
        mul_le_mul_of_nonneg_left hN3_T (show 0 ≤ 10 ^ 5 * Csum by linarith only [hCsum1]),
        hCS2_T, hT_CS2, hC_nn,
        show 10 ^ 12 * Csum ^ 2 * Tgt = 10 ^ 12 * (Csum ^ 2 * Tgt) by ring]
    · have hCtx_S : (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 ≤ Stgt := by
        have h1 : (N : ℝ) * l2 / ((p.K : ℝ) * l1) ≤ (N : ℝ) * l2 ^ 3 / ((p.K : ℝ) * l1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by have h := pow_le_pow_right₀ (by linarith only [c.hc2.hl2] : (1 : ℝ) ≤ l2) (by decide : 1 ≤ 3); rwa [pow_one] at h) hN_pos.le) (mul_nonneg hK_pos.le hl1_pos.le)
        dsimp only [Stgt]; linarith only [h1]
      have hTape_S : (((L / p.W1 + 1) * (p.B1 + 1) : ℕ) : ℝ) ≤ 5 * 10 ^ 8 * Stgt := by
        linarith only [hTape_bd, hL_l2k_S 2 (by decide), hN3_S]
      have hE_S : (gapStreamBits E : ℝ) ≤ 5 * 10 ^ 8 * Stgt := by
        have h1 := hL_l2k_S 1 (by decide); rw [pow_one] at h1
        linarith only [hE_bits_le, h1, hN34_1, hN3_S]
      have h1S : (1 : ℝ) ≤ Stgt := by linarith only [c.hc2.hl1, h1l3, hN3_S]
      have hCS2_S : Csum * Stgt ≤ Csum ^ 2 * Stgt := mul_le_mul_of_nonneg_right hCsum_2 hStgt_nn
      have hS_CS2 : Stgt ≤ Csum ^ 2 * Stgt := le_mul_of_one_le_left hStgt_nn h1_S2
      have hC_nn : 0 ≤ Csum ^ 2 * Stgt := mul_nonneg (sq_nonneg _) hStgt_nn
      linarith only [hIn_len, hCtx_S, hIvp_ts.2.2, hSeg_len, hA_len, hE_enc, hE_S, hT1_len, hTape_S, h1l3, hN3_S, h1S,
        mul_le_mul_of_nonneg_left hCtx_S (show 0 ≤ 4 * Csum by linarith only [hCsum1]),
        mul_le_mul_of_nonneg_left hN3_S (show 0 ≤ 10 ^ 5 * Csum ^ 2 by nlinarith only [hCsum1]),
        mul_le_mul_of_nonneg_left hN3_S (show 0 ≤ 10 ^ 5 * Csum by linarith only [hCsum1]),
        hCS2_S, hS_CS2, hC_nn,
        show 10 ^ 12 * Csum ^ 2 * Stgt = 10 ^ 12 * (Csum ^ 2 * Stgt) by ring]
  -- 4. Assemble via `tmRecEvalLarge_bounds M`!
  have hRel := hCrel (ctx, ((X, L), M_val))
  dsimp only at hRel
  have hEv_T : ((tmEvalCompressedInterval M).timeOf segIn : ℝ) ≤ Csum * Tgt := by
    have h1 : (L : ℝ) + (N : ℝ) / l1 ^ 3 ≤ Tgt := by
      have : 0 ≤ ((X + L : ℕ) : ℝ) * l2 / l1 + (N : ℝ) * l2 / ((p.K : ℝ) * l1) :=
        add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hl2_pos.le) hl1_pos.le)
          (div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) (mul_nonneg hK_pos.le hl1_pos.le))
      dsimp only [Tgt]; linarith only [hN3_N2, this]
    exact le_trans hEv_node.1 (mul_le_mul hCev_S0 h1 (add_nonneg (Nat.cast_nonneg L) hNl3_nn) hCsum_nn)
  have hEv_S : ((tmEvalCompressedInterval M).spaceOf segIn : ℝ) ≤ Csum * Stgt := by
    have hS2_nn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 :=
      add_nonneg (div_nonneg (mul_nonneg hN_pos.le (sq_nonneg l2)) (mul_nonneg hK_pos.le hl1_pos.le))
        (div_nonneg hN_pos.le (sq_nonneg l1))
    exact le_trans hEv_node.2 (mul_le_mul hCev_S0 hS2_S3 hS2_nn hCsum_nn)
  have hElim_T : ((tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, ctx.2.2))) : ℝ) ≤ 10 ^ 25 * Cp * Cm * Tgt := by
    have h1 : ((X + L : ℕ) : ℝ) * l2 / l1 + (L : ℝ) + (N : ℝ) * l2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 3 ≤ Tgt := by
      dsimp only [Tgt]; linarith only [hN3_N2]
    exact le_trans hElim.1 (mul_le_mul_of_nonneg_left h1 (by have := c.hc2.hCm1; positivity))
  have hElim_S : ((tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, ctx.2.2))) : ℝ) ≤ 10 ^ 16 * Cp * Cm * Mp * Stgt :=
    le_trans hElim.2.1 (mul_le_mul_of_nonneg_left hS2_S3 (by have := c.hc2.hCm1; have := c.hc2.hMp1; positivity))
  have hCsum_le3 : Csum ≤ Csum ^ 3 := by
    have h1 := pow_le_pow_right₀ hCsum1 (by decide : 1 ≤ 3); rwa [pow_one] at h1
  have hCsum2_le3 : Csum ^ 2 ≤ Csum ^ 3 := pow_le_pow_right₀ hCsum1 (by decide : 2 ≤ 3)
  have h1_le3 : (1 : ℝ) ≤ Csum ^ 3 := one_le_pow₀ hCsum1
  have hCpCm1 : 1 ≤ Cp * Cm := one_le_mul_of_one_le_of_one_le hCp1 c.hc2.hCm1
  have hCCM1 : 1 ≤ Cp * Cm * Mp := one_le_mul_of_one_le_of_one_le hCpCm1 c.hc2.hMp1
  have hCpMp1 : 1 ≤ Cp * Mp := one_le_mul_of_one_le_of_one_le hCp1 c.hc2.hMp1
  set Fac := Csum ^ 3 * Cp * Cm * Mp
  have hCS3_nn : 0 ≤ Csum ^ 3 := pow_nonneg hCsum_nn 3
  have hCp_nn : 0 ≤ Cp := by linarith only [hCp1]
  have hFac_nn : 0 ≤ Fac := mul_nonneg (mul_nonneg (mul_nonneg hCS3_nn hCp_nn) hCm_nn) hMp_nn
  have hC3Cm_F : Csum ^ 3 * Cm ≤ Fac := by
    have := le_mul_of_one_le_right (mul_nonneg hCS3_nn hCm_nn) hCpMp1
    dsimp only [Fac]; linarith only [this, show Csum ^ 3 * Cm * (Cp * Mp) = Csum ^ 3 * Cp * Cm * Mp by ring]
  have hC3CM_F : Csum ^ 3 * Cm * Mp ≤ Fac := by
    have := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hCS3_nn hCm_nn) hMp_nn) hCp1
    dsimp only [Fac]; linarith only [this, show Csum ^ 3 * Cm * Mp * Cp = Csum ^ 3 * Cp * Cm * Mp by ring]
  have hCC_F : Cp * Cm ≤ Fac := by
    have h1 := le_mul_of_one_le_right (mul_nonneg hCp_nn hCm_nn) c.hc2.hMp1
    have h2 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCp_nn hCm_nn) hMp_nn) h1_le3
    dsimp only [Fac]; linarith only [h1, h2, show Csum ^ 3 * (Cp * Cm * Mp) = Csum ^ 3 * Cp * Cm * Mp by ring]
  have hCCM_F : Cp * Cm * Mp ≤ Fac := by
    have h2 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hCp_nn hCm_nn) hMp_nn) h1_le3
    dsimp only [Fac]; linarith only [h2, show Csum ^ 3 * (Cp * Cm * Mp) = Csum ^ 3 * Cp * Cm * Mp by ring]
  have hCS3_F : Csum ^ 3 ≤ Fac := by
    have h := le_mul_of_one_le_right hCS3_nn hCCM1
    dsimp only [Fac]; linarith only [h, show Csum ^ 3 * (Cp * Cm * Mp) = Csum ^ 3 * Cp * Cm * Mp by ring]
  have hC1_F : Csum ≤ Fac := le_trans hCsum_le3 hCS3_F
  have hC2_F : Csum ^ 2 ≤ Fac := le_trans hCsum2_le3 hCS3_F
  refine ⟨?_, ?_⟩
  · have hcast : ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) : ℝ) ≤
        (Crel : ℝ) * (((tmThm1IntervalParams M).timeOf (p, L) : ℝ) +
          ((tmEvalCompressedInterval M).timeOf segIn : ℝ) +
          ((tmThm1AM M).timeOf (p.K, M_val) : ℝ) +
          ((tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, ctx.2.2))) : ℝ) +
          (tmXorGapStreamIntoTape.timeOf xIn : ℝ) +
          (((recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
            (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
            (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1 : ℕ) : ℝ)) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hRel.1
      rw [Nat.cast_mul] at h
      iterate 5 rw [Nat.cast_add] at h
      exact h
    have hsum : ((tmThm1IntervalParams M).timeOf (p, L) : ℝ) + ((tmEvalCompressedInterval M).timeOf segIn : ℝ) +
        ((tmThm1AM M).timeOf (p.K, M_val) : ℝ) + ((tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, ctx.2.2))) : ℝ) +
        (tmXorGapStreamIntoTape.timeOf xIn : ℝ) +
        (((recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
          (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
          (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1 : ℕ) : ℝ) ≤
        10 ^ 29 * Fac * Tgt := by
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)
      have h10F_nn : 0 ≤ 10 ^ 10 * Fac := mul_nonneg (by norm_num) hFac_nn
      have h10C3Cm : 10 ^ 10 * Csum ^ 3 * Cm ≤ 10 ^ 10 * Fac := by
        have hm := mul_le_mul_of_nonneg_left hC3Cm_F (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
        linarith only [hm, show 10 ^ 10 * (Csum ^ 3 * Cm) = 10 ^ 10 * Csum ^ 3 * Cm by ring]
      have h25CC : 10 ^ 25 * Cp * Cm ≤ 10 ^ 25 * Fac := by
        have hm := mul_le_mul_of_nonneg_left hCC_F (by norm_num : (0 : ℝ) ≤ 10 ^ 25)
        linarith only [hm, show 10 ^ 25 * (Cp * Cm) = 10 ^ 25 * Cp * Cm by ring]
      have h19C1 : 10 ^ 19 * Csum ≤ 10 ^ 19 * Fac := mul_le_mul_of_nonneg_left hC1_F (by norm_num)
      have h12C2 : 10 ^ 12 * Csum ^ 2 ≤ 10 ^ 12 * Fac := mul_le_mul_of_nonneg_left hC2_F (by norm_num)
      have h1 := le_trans hIvp_ts.1 (mul_le_mul h10C3Cm hN3_T hN3_nn h10F_nn)
      have h2 := le_trans hEv_T (mul_le_mul_of_nonneg_right hC1_F hTgt_nn)
      have h3 := le_trans hAM_ts.1 (mul_le_mul h10C3Cm hN3_T hN3_nn h10F_nn)
      have h4 := le_trans hElim_T (mul_le_mul_of_nonneg_right h25CC hTgt_nn)
      have h5 := le_trans hXor_T (mul_le_mul_of_nonneg_right h19C1 hTgt_nn)
      have h6 := le_trans hLen_bd.1 (mul_le_mul_of_nonneg_right h12C2 hTgt_nn)
      have hFT : 0 ≤ Fac * Tgt := mul_nonneg hFac_nn hTgt_nn
      linarith only [h1, h2, h3, h4, h5, h6, hFT,
        show 10 ^ 10 * Fac * Tgt = 10 ^ 10 * (Fac * Tgt) by ring,
        show 10 ^ 25 * Fac * Tgt = 10 ^ 25 * (Fac * Tgt) by ring,
        show 10 ^ 19 * Fac * Tgt = 10 ^ 19 * (Fac * Tgt) by ring,
        show 10 ^ 12 * Fac * Tgt = 10 ^ 12 * (Fac * Tgt) by ring,
        show 10 ^ 29 * Fac * Tgt = 10 ^ 29 * (Fac * Tgt) by ring]
    have hsum_nn : 0 ≤ ((tmThm1IntervalParams M).timeOf (p, L) : ℝ) + ((tmEvalCompressedInterval M).timeOf segIn : ℝ) +
        ((tmThm1AM M).timeOf (p.K, M_val) : ℝ) + ((tmEliminateOddSquaresFrom M).timeOf (A, (X, (X + L, ctx.2.2))) : ℝ) +
        (tmXorGapStreamIntoTape.timeOf xIn : ℝ) +
        (((recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
          (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
          (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1 : ℕ) : ℝ) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hm := mul_le_mul (show (Crel : ℝ) ≤ (Crel : ℝ) + 1 by linarith only) hsum hsum_nn (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    linarith only [hcast, hm, show ((Crel : ℝ) + 1) * (10 ^ 29 * Fac * Tgt) = Kbig * Tgt by dsimp only [Kbig, Fac]; rw [hCsum_def]; ring]
  · have hcast : ((tmRecEvalLarge M).spaceOf (ctx, ((X, L), M_val)) : ℝ) ≤
        (Crel : ℝ) * (((tmThm1IntervalParams M).spaceOf (p, L) : ℝ) +
          ((tmEvalCompressedInterval M).spaceOf segIn : ℝ) +
          ((tmThm1AM M).spaceOf (p.K, M_val) : ℝ) +
          ((tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, ctx.2.2))) : ℝ) +
          (tmXorGapStreamIntoTape.spaceOf xIn : ℝ) +
          (((recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
            (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
            (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1 : ℕ) : ℝ)) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hRel.2
      rw [Nat.cast_mul] at h
      iterate 5 rw [Nat.cast_add] at h
      exact h
    have hsum : ((tmThm1IntervalParams M).spaceOf (p, L) : ℝ) + ((tmEvalCompressedInterval M).spaceOf segIn : ℝ) +
        ((tmThm1AM M).spaceOf (p.K, M_val) : ℝ) + ((tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, ctx.2.2))) : ℝ) +
        (tmXorGapStreamIntoTape.spaceOf xIn : ℝ) +
        (((recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
          (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
          (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1 : ℕ) : ℝ) ≤
        10 ^ 29 * Fac * Stgt := by
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)
      have h10F_nn : 0 ≤ 10 ^ 10 * Fac := mul_nonneg (by norm_num) hFac_nn
      have h10C3CM : 10 ^ 10 * Csum ^ 3 * Cm * Mp ≤ 10 ^ 10 * Fac := by
        have hm := mul_le_mul_of_nonneg_left hC3CM_F (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
        linarith only [hm, show 10 ^ 10 * (Csum ^ 3 * Cm * Mp) = 10 ^ 10 * Csum ^ 3 * Cm * Mp by ring]
      have h16CCM : 10 ^ 16 * Cp * Cm * Mp ≤ 10 ^ 16 * Fac := by
        have hm := mul_le_mul_of_nonneg_left hCCM_F (by norm_num : (0 : ℝ) ≤ 10 ^ 16)
        linarith only [hm, show 10 ^ 16 * (Cp * Cm * Mp) = 10 ^ 16 * Cp * Cm * Mp by ring]
      have h14C1 : 10 ^ 14 * Csum ≤ 10 ^ 14 * Fac := mul_le_mul_of_nonneg_left hC1_F (by norm_num)
      have h12C2 : 10 ^ 12 * Csum ^ 2 ≤ 10 ^ 12 * Fac := mul_le_mul_of_nonneg_left hC2_F (by norm_num)
      have h1 := le_trans hIvp_ts.2.1 (mul_le_mul h10C3CM hN3_S hN3_nn h10F_nn)
      have h2 := le_trans hEv_S (mul_le_mul_of_nonneg_right hC1_F hStgt_nn)
      have h3 := le_trans hAM_ts.2 (mul_le_mul h10C3CM hN3_S hN3_nn h10F_nn)
      have h4 := le_trans hElim_S (mul_le_mul_of_nonneg_right h16CCM hStgt_nn)
      have h5 := le_trans hXor_S (mul_le_mul_of_nonneg_right h14C1 hStgt_nn)
      have h6 := le_trans hLen_bd.2 (mul_le_mul_of_nonneg_right h12C2 hStgt_nn)
      have hFS : 0 ≤ Fac * Stgt := mul_nonneg hFac_nn hStgt_nn
      linarith only [h1, h2, h3, h4, h5, h6, hFS,
        show 10 ^ 10 * Fac * Stgt = 10 ^ 10 * (Fac * Stgt) by ring,
        show 10 ^ 16 * Fac * Stgt = 10 ^ 16 * (Fac * Stgt) by ring,
        show 10 ^ 14 * Fac * Stgt = 10 ^ 14 * (Fac * Stgt) by ring,
        show 10 ^ 12 * Fac * Stgt = 10 ^ 12 * (Fac * Stgt) by ring,
        show 10 ^ 29 * Fac * Stgt = 10 ^ 29 * (Fac * Stgt) by ring]
    have hsum_nn : 0 ≤ ((tmThm1IntervalParams M).spaceOf (p, L) : ℝ) + ((tmEvalCompressedInterval M).spaceOf segIn : ℝ) +
        ((tmThm1AM M).spaceOf (p.K, M_val) : ℝ) + ((tmEliminateOddSquaresFrom M).spaceOf (A, (X, (X + L, ctx.2.2))) : ℝ) +
        (tmXorGapStreamIntoTape.spaceOf xIn : ℝ) +
        (((recEvalInEnc (ctx, ((X, L), M_val))).length + (thm1IvParamsEnc ivp).length +
          (evalIntervalOutEnc seg).length + (natEnc A).length + (listBitEnc natEnc E).length +
          (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn xIn)).length + 1 : ℕ) : ℝ) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hm := mul_le_mul (show (Crel : ℝ) ≤ (Crel : ℝ) + 1 by linarith only) hsum hsum_nn (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    linarith only [hcast, hm, show ((Crel : ℝ) + 1) * (10 ^ 29 * Fac * Stgt) = Kbig * Stgt by dsimp only [Kbig, Fac]; rw [hCsum_def]; ring]

end RecEvalLargeIrreducible

end Thm1ElimBIrreducible

end PrimeFinTM2.TM2.Main
