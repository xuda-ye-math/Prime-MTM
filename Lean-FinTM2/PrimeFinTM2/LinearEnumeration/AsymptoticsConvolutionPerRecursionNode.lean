import PrimeFinTM2.LinearEnumeration.AsymptoticsConvolutionContextAndOuterBudgets

/-!
# Theorem 1: Per-Node Bounds of the Near-Diagonal `H₃` Part and of `tmEvalCompressedInterval`

Proves the Theorem 1 per-node bounds on `h3NearBT`, `h3NearBS`, `evalIntervalBT`, and
`evalIntervalBS` for every recursive node `(X, L) = recNodeInterval p s t`, and packages them
via `tmEvalCompressedInterval_bounds` into `eventually_thm1_evalCompressedInterval_le`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section Thm1ConvBIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

set_option maxHeartbeats 6000000 in
/-- Master Theorem 1 bound on `h3NearBT` for any recursive node `(X, L)`. -/
lemma thm1_h3NearBT_le
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    (yI : ℕ)
    (hNB : (h3NearNumBad (thm1NearConvParams (computeSieveParams N) L) X L yI
      (thm1NearE (computeSieveParams N)) (thm1NearL2 (computeSieveParams N) L) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ)
    (h3NearBT M (thm1NearConvParams p L) X L yI (thm1NearE p) (thm1NearL2 p L)
      (thm1WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 33 * Cm * ((L : ℝ) + (N : ℝ) / l1 ^ 3) := by
  set p := computeSieveParams N
  set cp := thm1NearConvParams p L
  set e := thm1NearE p; set L2 := thm1NearL2 p L; set W := thm1WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h : ℝ := ((2 ^ e : ℕ) : ℝ)
  set Tgt := (L : ℝ) + (N : ℝ) / l1 ^ 3
  have hd := ctx_derived c.hc2; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, hh_pos,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, hl1_k, _, hrho1_1, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  change 0 < h at hh_pos
  change (ρ3 : ℝ) + 1 ≤ 2 * (p.W3 : ℝ) / l1 ^ 12 at hrho3_1
  have hh1 : (1 : ℝ) ≤ h := by dsimp only [h]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ e)
  have hlq := ctx_logQ_Lout_le c.hc2; dsimp only at hlq
  have hib := thm1_interval_conv_bounds c hinv; dsimp only at hib
  rcases hib with ⟨_, hL_2N, _, hJn4n, _, hSn_hi, _, hJ_near_hi, hL2_le_2L, h2eL2_le, _⟩
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hTgt_nn : 0 ≤ Tgt := by positivity
  have hL_le_Tgt : (L : ℝ) ≤ Tgt := by
    have h0 : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    dsimp only [Tgt]; linarith only [h0]
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have h0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    dsimp only [Tgt]; linarith only [h0]
  have hPow_to_3 : ∀ d0 : ℕ, 3 ≤ d0 → (N : ℝ) / l1 ^ d0 ≤ (N : ℝ) / l1 ^ 3 := fun d0 hd0 =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) hd0)
  have hl2_6_div_k : l2 ^ 6 / l1 ^ κ' ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hl1_pos _)).mpr c.hl2_6_le_k
  have hl2_6_div_l1 : l2 ^ 6 / l1 ≤ 1 :=
    le_trans (div_le_div_of_nonneg_left (pow_nonneg hl2_pos.le 6) (Real.rpow_pos_of_pos hl1_pos _) hl1_k) hl2_6_div_k
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.2.2.2.2.1
    exact_mod_cast this
  have hB3_eq : cpB3 cp = thm1ConvB3 p := rfl
  have hTmS1_hi : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 20 * Cm * (cpJ cp : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') := by
    rw [hB3_eq]; exact thm1_TmS1_le c Nat.one_le_two_pow hJn4n
  have hh_l1 : h ≤ 10 ^ 7 * l1 ^ 10 := by
    have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
    have h2e : h ≤ 8192 * (2 * l1) ^ 10 := c.hc2.h2e_hi
    linarith only [h2e, this, pow_nonneg hl1_pos.le 10]
  have hhW3_poly : h * (p.W3 : ℝ) * l1 ^ 20 ≤ (N : ℝ) / l1 ^ 3 := by
    have ha : h * (p.W3 : ℝ) * l1 ^ 20 ≤ 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 := by
      have h1 := mul_le_mul hh_l1 (le_trans c.hc2.hW3_N hN16) (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hl1_pos.le 20)
      linarith only [h2, show 10 ^ 7 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) * l1 ^ 20 = 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 by ring]
    have hrew : 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 = 10 ^ 7 * ((N : ℝ) / l1 ^ 120) := by field_simp [hl1_ne]
    have h120 : 10 ^ 7 * ((N : ℝ) / l1 ^ 120) ≤ (N : ℝ) / l1 ^ 3 := by
      have h7 : (10 ^ 7 : ℝ) ≤ l1 ^ 117 := le_trans (by norm_num : (10 ^ 7 : ℝ) ≤ (20000 : ℝ) ^ 117) (pow_le_pow_left₀ (by norm_num) c.hc2.hl1 117)
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hl1_pos 120) (pow_pos hl1_pos 3)]
      have hmul := mul_le_mul_of_nonneg_left h7 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hmul, show (N : ℝ) * l1 ^ 3 * l1 ^ 117 = (N : ℝ) * l1 ^ 120 by ring,
        show 10 ^ 7 * (N : ℝ) * l1 ^ 3 = (N : ℝ) * l1 ^ 3 * 10 ^ 7 by ring]
    linarith only [ha, hrew, h120]
  have hhJ_W3 : h * (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hJ_near_hi hW3_pos.le
    have h2 : (32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) * (p.W3 : ℝ) =
        32 * (L : ℝ) * (1 / (p.B2 : ℝ)) + 16 * h * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 32 * (L : ℝ) by positivity)
    linarith only [h1, h3, show 32 * (L : ℝ) * (50000 * l2 / l1) = 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 by ring]
  have hhQJ_le : h * (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ) := by
    have h1 : h * (p.Q : ℝ) * (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hhJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (2000 / l1) =
        3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 32000 * h * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 32000 * h * (p.W3 : ℝ) / l1 ≤ 16 * h * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hc2.hl1, mul_nonneg hh_pos.le hW3_pos.le]
    linarith only [h2, h3, h4]
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2]
  have hrho1_div_W1 : (ρ1 : ℝ) / (p.W1 : ℝ) ≤ 16 / l2 ^ 6 := by
    have hK4R : (4 : ℝ) ≤ (p.K : ℝ) := by exact_mod_cast c.hK4
    have hR1_6 : l2 ^ 6 / 64 ≤ (p.R1 : ℝ) ^ 6 := by
      have h1 := pow_le_pow_left₀ (by positivity) c.hc2.hR1_lo 6
      linarith only [h1, show (l2 / 2) ^ 6 = l2 ^ 6 / 64 by ring]
    rw [div_le_div_iff₀ hW1_pos (pow_pos hl2_pos 6)]
    have h1 : (ρ1 : ℝ) * (l2 ^ 6 / 16) ≤ (p.K : ℝ) * (ρ1 : ℝ) * (p.R1 : ℝ) ^ 6 := by
      have ha := mul_le_mul hK4R hR1_6 (by positivity) (by positivity)
      have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg ρ1)
      linarith only [hb, show (ρ1 : ℝ) * (4 * (l2 ^ 6 / 64)) = (ρ1 : ℝ) * (l2 ^ 6 / 16) by ring,
        show (ρ1 : ℝ) * ((p.K : ℝ) * (p.R1 : ℝ) ^ 6) = (p.K : ℝ) * (ρ1 : ℝ) * (p.R1 : ℝ) ^ 6 by ring]
    linarith only [h1, c.hK_mul_rho,
      show (ρ1 : ℝ) * (l2 ^ 6 / 16) = (ρ1 : ℝ) * l2 ^ 6 / 16 by ring]
  have hhc_le : h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 1.6 * 10 ^ 4 * (L : ℝ) / l1 := by
    have h1 : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ (L2 : ℝ) / (2 * (p.W1 : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (p.W1 : ℝ))]
      have hcast : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) * ((p.W1 + p.W1 : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast Nat.div_mul_le_self L2 (p.W1 + p.W1)
      push_cast at hcast; linarith only [hcast]
    have h2eL2 : h * (L2 : ℝ) ≤ 16 * (L : ℝ) := by
      have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * L : ℕ) : ℝ) := by exact_mod_cast h2eL2_le
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
    have h3 : h * ((L2 : ℝ) / (2 * (p.W1 : ℝ))) = (h * (L2 : ℝ)) / 2 * (1 / (p.W1 : ℝ)) := by ring
    rw [h3] at h2
    have h4 := mul_le_mul (show (h * (L2 : ℝ)) / 2 ≤ 8 * (L : ℝ) by linarith only [h2eL2]) hW1_inv (by positivity) (by positivity)
    linarith only [h2, h4, show 8 * (L : ℝ) * (2000 / l1) = 1.6 * 10 ^ 4 * (L : ℝ) / l1 by ring]
  have hhQnumW3 : h * (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 6.4 * 10 ^ 4 * (L : ℝ) / l1 := by
    have h1 : (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 2 * (L2 : ℝ) / (p.W3 : ℝ) := by
      rw [le_div_iff₀ hW3_pos]
      have hcast : (((L2 + L2) / p.W3 : ℕ) : ℝ) * (p.W3 : ℝ) ≤ ((L2 + L2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (L2 + L2) p.W3
      push_cast at hcast; linarith only [hcast]
    have h2eL2 : h * (L2 : ℝ) ≤ 16 * (L : ℝ) := by
      have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * L : ℕ) : ℝ) := by exact_mod_cast h2eL2_le
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ h * (p.Q : ℝ) by positivity)
    have h3 : h * (p.Q : ℝ) * (2 * (L2 : ℝ) / (p.W3 : ℝ)) = 2 * (h * (L2 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
    rw [h3] at h2
    have h4 := mul_le_mul (show 2 * (h * (L2 : ℝ)) ≤ 32 * (L : ℝ) by linarith only [h2eL2]) hW1_inv (by positivity) (by positivity)
    linarith only [h2, h4, show 32 * (L : ℝ) * (2000 / l1) = 6.4 * 10 ^ 4 * (L : ℝ) / l1 by ring]
  have hnumW1 : ((L / p.W1 : ℕ) : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
    have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
    linarith only [h1, h2, show (L : ℝ) * (1 / (p.W1 : ℝ)) = (L : ℝ) / (p.W1 : ℝ) by ring,
      show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
  set numW1 := L / p.W1; set cc := L2 / (p.W1 + p.W1); set numW3 := (L2 + L2) / p.W3
  set Nblk := Nat.sqrt L2 + 3
  set chMax := stage2ChCostMax p.W1 p.B1 p.R2 p.irredF2
  set L_N := Nat.log 2 (Nblk + 1) + 2
  set L_rJ := Nat.log 2 (cpJ cp + 1) + Nat.log 2 (ρ3 + 1) + 2
  set L_hJ := Nat.log 2 (2 ^ e + 1) + Nat.log 2 (cpJ cp + 1) + 3
  set L_hr := Nat.log 2 (2 * 2 ^ e * (ρ3 + 1) + 1) + 2
  set L_QJ := Nat.log 2 (p.Q + 1) + 4
  set L_out := (natEnc p.B1).length + (natEnc p.Q).length + 4
  set TmS1 := mulTimeBound M (3 * cpJ cp * cpB3 cp)
  set TmW := mulTimeBound M (6000 * W)
  set numBadTot := h3NearNumBad cp X L yI e L2
  set L_fl := Nat.log 2 (2 * p.B2 * numBadTot + 1) + 2
  have hLQJ : (L_QJ : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_QJ]; push_cast; exact hlq.1
  have hLout : (L_out : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_out]; push_cast; exact hlq.2.1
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
  have hN10 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hc2.hN
  have hNsq : (10 ^ 12 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hNbig]
  have hNcb : (10 ^ 12 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNsq, hNbig]
  have hlog_bd : (L_N : ℝ) ≤ 10 * l1 ∧ (L_rJ : ℝ) ≤ 20 * l1 ∧ (L_hJ : ℝ) ≤ 21 * l1 ∧
      (L_hr : ℝ) ≤ 10 * l1 ∧ (L_fl : ℝ) ≤ 10 * l1 := by
    have hL2_le_N : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : (L2 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hL2_le_2L
      linarith only [h1, hL_2N]
    have hJ_le_8N : (cpJ cp : ℝ) ≤ 8 * (N : ℝ) := by
      have h1 : (cpJ cp : ℝ) ≤ 4 * (thm1NPrime p : ℝ) := by exact_mod_cast hJn4n
      linarith only [h1, c.hn'_hi]
    have hW3_le_N : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans c.hc2.hW3_N (by
      calc (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _)
    have hρ3_le_N : (ρ3 : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast rho_le_self ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.1) hW3_le_N
    have hh_le_N : h ≤ (N : ℝ) := by
      have h1 : 10 ^ 7 * l1 ^ 10 ≤ (N : ℝ) := by
        have ha : (10 ^ 7 : ℝ) ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
        have hb := mul_le_mul_of_nonneg_right ha (pow_nonneg hl1_pos.le 10)
        have hc : l1 ^ 12 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [hb, hc, c.h150, hN4, show l1 ^ 2 * l1 ^ 10 = l1 ^ 12 by ring]
      linarith only [hh_l1, h1]
    have hN4_big : 100 * (N : ℝ) ^ 2 + 100 * (N : ℝ) + 100 ≤ (N : ℝ) ^ 4 := by
      nlinarith only [hNsq, hNcb, hNbig]
    have hLN : (L_N : ℝ) ≤ 10 * l1 := by
      dsimp only [L_N, Nblk]; push_cast
      refine natLog2_add_le_four_l1 c.hc2.hl1 ?_
      have h1 : (Nat.sqrt L2 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast Nat.sqrt_le_self L2
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      nlinarith only [h1, hL2_le_N, hN4_big, hNsq, hNbig]
    have hLrJ : (L_rJ : ℝ) ≤ 20 * l1 := by
      have ha := natLog2_add_le_four_l1 c.hc2.hl1 (x := cpJ cp + 1) (by push_cast; nlinarith only [hJ_le_8N, hN4_big, hNsq, hNbig])
      have hb := natLog2_add_le_four_l1 c.hc2.hl1 (x := ρ3 + 1) (by push_cast; nlinarith only [hρ3_le_N, hN4_big, hNsq, hNbig])
      dsimp only [L_rJ]; push_cast; linarith only [ha, hb]
    have hLhJ : (L_hJ : ℝ) ≤ 21 * l1 := by
      have ha := natLog2_add_le_four_l1 c.hc2.hl1 (x := 2 ^ e + 1) (by
        have h2eN : ((2 ^ e : ℕ) : ℝ) ≤ (N : ℝ) := hh_le_N
        rw [Nat.cast_add, Nat.cast_one]; nlinarith only [h2eN, hN4_big, hNsq, hNbig])
      have hb := natLog2_add_le_four_l1 c.hc2.hl1 (x := cpJ cp + 1) (by push_cast; nlinarith only [hJ_le_8N, hN4_big, hNsq, hNbig])
      dsimp only [L_hJ]; push_cast; linarith only [ha, hb, c.hc2.hl1]
    have hLhr : (L_hr : ℝ) ≤ 10 * l1 := by
      dsimp only [L_hr]; push_cast
      refine natLog2_add_le_four_l1 c.hc2.hl1 ?_
      have h2eN : ((2 ^ e : ℕ) : ℝ) ≤ (N : ℝ) := hh_le_N
      have hm := mul_le_mul h2eN (show (ρ3 : ℝ) + 1 ≤ 2 * (N : ℝ) by linarith only [hρ3_le_N, hNbig]) (by positivity) hN_pos.le
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]; nlinarith only [hm, hN4_big, hNsq, hNbig]
    have hLfl : (L_fl : ℝ) ≤ 10 * l1 := by
      dsimp only [L_fl]; push_cast
      refine natLog2_add_le_four_l1 c.hc2.hl1 ?_
      have hnb_N : (numBadTot : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
        have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl1]))
        have hb : l1 ^ 10 ≤ (N : ℝ) := by
          have h1 : l1 ^ 10 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [h1, c.h150, hN4]
        linarith only [hNB, ha, hb]
      have hl1_N : l1 ≤ (N : ℝ) := by
        have h := Real.add_one_le_exp (Real.log (N : ℝ)); rw [Real.exp_log hN_pos] at h
        change l1 + 1 ≤ (N : ℝ) at h; linarith only [h]
      have hprod := mul_le_mul (le_trans c.hc2.hB2_hi hl1_N) hnb_N (Nat.cast_nonneg _) hN_pos.le
      push_cast; nlinarith only [hprod, hNsq, hNcb, hNbig]
    exact ⟨hLN, hLrJ, hLhJ, hLhr, hLfl⟩
  have hTmW_l12 : (TmW : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 2 := by
    have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left c.hc2.hl2_le_l1 (show 0 ≤ 10 ^ 9 * Cm * l1 by positivity)
      linarith only [hm, show 10 ^ 9 * Cm * l1 * l1 = 10 ^ 9 * Cm * l1 ^ 2 by ring]
    have h2 : 4000 * l1 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl1]
    linarith only [c.hTmW_hi, c.hW_hi, h1, h2]
  have hW_poly : ∀ k : ℕ, k ≤ 30 → l1 ^ k ≤ (N : ℝ) / l1 ^ 3 := fun k hk => by
    rw [le_div_iff₀ (pow_pos hl1_pos 3)]
    have h1 : l1 ^ k * l1 ^ 3 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by omega)
    have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hN10]) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith only [h1, c.h150, hN4]
  -- Group 1: Stage 1 & transpose overhead `≤ 10^25 * Cm * (N / l1^3)`
  have hG1 :
      ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 +
      h * (((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
          (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) +
        ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ))) +
      ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) ≤ 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have h1a : ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 8 * ((N : ℝ) / l1 ^ 3) := by
      have ha : (cpS cp : ℝ) + 1 ≤ 5 * l1 := by linarith only [hSn_hi, c.hc2.hl1]
      have hb : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have h3 := hW_poly 3 (by decide)
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      linarith only [hc, h3, hN3_nn, show 5 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 8 * 10 ^ 7 * l1 ^ 3 by ring]
    have h1b : h * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
        (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) ≤ 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hJ1 : (1 : ℝ) ≤ (cpJ cp : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ cpJ cp)
      have hTm1 : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
        have ha : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) ha (Real.rpow_nonneg hl1_pos.le _) (by positivity)
        linarith only [hTmS1_hi, hm, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
      have hbr : (TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) + (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ) ≤
          10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
        have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hTmW_l12 (Nat.cast_nonneg (cpJ cp)))
          (show (L_rJ : ℝ) + (L_hJ : ℝ) ≤ 41 * l1 by linarith only [hlog_bd.2.1, hlog_bd.2.2.1]) (by positivity) (by positivity)
        have hW2 : (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ) ≤ 2 * 10 ^ 7 * l1 ^ 2 := by
          have ha : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
          have hb := mul_le_mul c.hW_hi hlog_bd.2.2.2.1 (Nat.cast_nonneg _) (by positivity)
          linarith only [ha, hb, show 4000 * l1 * (10 * l1) = 40000 * l1 ^ 2 by ring, sq_nonneg l1]
        have h1_cJ : (1 : ℝ) ≤ Cm * (cpJ cp : ℝ) * l1 :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c.hc2.hCm1 hJ1) (by linarith only [c.hc2.hl1])
        have hW2' : 2 * 10 ^ 7 * l1 ^ 2 ≤ 2 * 10 ^ 7 * (Cm * (cpJ cp : ℝ) * l1 ^ 3) := by
          have hm := mul_le_mul_of_nonneg_left h1_cJ (show 0 ≤ 2 * 10 ^ 7 * l1 ^ 2 by positivity)
          linarith only [hm, show 2 * 10 ^ 7 * l1 ^ 2 * (Cm * (cpJ cp : ℝ) * l1) = 2 * 10 ^ 7 * (Cm * (cpJ cp : ℝ) * l1 ^ 3) by ring]
        have h23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1]
        have hTm1' := mul_le_mul_of_nonneg_left h23 (show 0 ≤ 6000 * Cm * (cpJ cp : ℝ) by positivity)
        have hnn : 0 ≤ Cm * (cpJ cp : ℝ) * l1 ^ 3 := by positivity
        linarith only [hTm1, hTm1', hm1, hW2, hW2', hnn,
          show (cpJ cp : ℝ) * (2 * 10 ^ 9 * Cm * l1 ^ 2) * (41 * l1) = 8.2 * 10 ^ 10 * (Cm * (cpJ cp : ℝ) * l1 ^ 3) by ring,
          show 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 3 = 6000 * (Cm * (cpJ cp : ℝ) * l1 ^ 3) by ring,
          show 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3 = 10 ^ 11 * (Cm * (cpJ cp : ℝ) * l1 ^ 3) by ring]
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hrho3_1 hh_pos.le) hbr (by positivity) (by positivity)
      have hrew : h * (2 * (p.W3 : ℝ) / l1 ^ 12) * (10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3) =
          2 * 10 ^ 11 * Cm * ((h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 9) := by field_simp [hl1_ne]
      have hJW3' : (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 9 ≤ 3.2 * 10 ^ 6 * (N : ℝ) / l1 ^ 9 + 16 * (N : ℝ) / l1 ^ 3 := by
        have ha := div_le_div_of_nonneg_right hhJ_W3 (pow_nonneg hl1_pos.le 9)
        have hb : (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / l1 ^ 9 =
            1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 ^ 10 + 16 * (h * (p.W3 : ℝ) / l1 ^ 9) := by field_simp [hl1_ne]
        have hc : 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 ^ 10 ≤ 3.2 * 10 ^ 6 * (N : ℝ) / l1 ^ 9 := by
          have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hL_2N c.hc2.hl2_le_l1 hl2_pos.le (mul_nonneg (by norm_num) hN_pos.le)) (by norm_num : (0 : ℝ) ≤ 1.6 * 10 ^ 6)) (pow_nonneg hl1_pos.le 10)
          have hr : 1.6 * 10 ^ 6 * (2 * (N : ℝ) * l1) / l1 ^ 10 = 3.2 * 10 ^ 6 * (N : ℝ) / l1 ^ 9 := by field_simp [hl1_ne]; ring
          linarith only [hm, hr, show 1.6 * 10 ^ 6 * ((L : ℝ) * l2) / l1 ^ 10 = 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 ^ 10 by ring]
        have hd' : h * (p.W3 : ℝ) / l1 ^ 9 ≤ (N : ℝ) / l1 ^ 3 := by
          have ha' : h * (p.W3 : ℝ) / l1 ^ 9 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
            rw [div_le_iff₀ (pow_pos hl1_pos 9)]
            have h29 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [c.hc2.hl1]) : (1 : ℝ) ≤ l1 ^ 29) (mul_nonneg hh_pos.le hW3_pos.le)
            linarith only [h29, show h * (p.W3 : ℝ) * l1 ^ 20 * l1 ^ 9 = h * (p.W3 : ℝ) * l1 ^ 29 by ring]
          linarith only [ha', hhW3_poly]
        linarith only [ha, hb, hc, hd', show 16 * (N : ℝ) / l1 ^ 3 = 16 * ((N : ℝ) / l1 ^ 3) by ring]
      have h9to3 := hPow_to_3 9 (by decide)
      have hsum1 : 3.2 * 10 ^ 6 * (N : ℝ) / l1 ^ 9 + 16 * (N : ℝ) / l1 ^ 3 ≤ (3.2 * 10 ^ 6 + 16) * ((N : ℝ) / l1 ^ 3) := by
        linarith only [h9to3, show 3.2 * 10 ^ 6 * (N : ℝ) / l1 ^ 9 = 3.2 * 10 ^ 6 * ((N : ℝ) / l1 ^ 9) by ring,
          show 16 * (N : ℝ) / l1 ^ 3 = 16 * ((N : ℝ) / l1 ^ 3) by ring]
      have hm := mul_le_mul_of_nonneg_left (le_trans hJW3' hsum1) (show 0 ≤ 2 * 10 ^ 11 * Cm by positivity)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hprod, hrew, hm, hN3_nn,
        show 2 * 10 ^ 11 * Cm * ((3.2 * 10 ^ 6 + 16) * ((N : ℝ) / l1 ^ 3)) = 2 * 10 ^ 11 * (3.2 * 10 ^ 6 + 16) * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 22 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have h1c : h * ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ)) ≤ 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hNblk_le : (Nblk : ℝ) + 1 ≤ 6 * ((N : ℝ) / l1 ^ 150) := by
        have h1 := natSqrt_cast_le_realSqrt L2
        have h2 : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
          have : (L2 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hL2_le_2L
          linarith only [this, hL_2N]
        have h3 := Real.sqrt_le_sqrt h2
        have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
        dsimp only [Nblk]; push_cast; linarith only [h1, h3, hN12, h1_div]
      have hbr : (L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 3 := by
        have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
        have ha := mul_le_mul hlog_bd.1 hW2 (by positivity) (by positivity)
        have ha' : (L_N : ℝ) * (W : ℝ) ^ 2 ≤ 1.6 * 10 ^ 8 * Cm * l1 ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left c.hc2.hCm1 (show 0 ≤ 1.6 * 10 ^ 8 * l1 ^ 3 by positivity)
          linarith only [ha, hm, show 10 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 1.6 * 10 ^ 8 * l1 ^ 3 by ring,
            show 1.6 * 10 ^ 8 * l1 ^ 3 * Cm = 1.6 * 10 ^ 8 * Cm * l1 ^ 3 by ring]
        have hb : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 ^ 3 := by
          have h1' : l1 * l2 ≤ l1 ^ 3 := by
            have ha' : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]
            have hb' : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hc2.hl1, sq_nonneg l1]
            linarith only [ha', hb']
          have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 10 ^ 9 * Cm by positivity)
          linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
        have hnn : 0 ≤ Cm * l1 ^ 3 := by positivity
        linarith only [ha', hb, hnn]
      have hprod := mul_le_mul (mul_le_mul hh_l1 hNblk_le (by positivity) (by positivity)) hbr (by positivity) (by positivity)
      have hrew : 10 ^ 7 * l1 ^ 10 * (6 * ((N : ℝ) / l1 ^ 150)) * (2 * 10 ^ 9 * Cm * l1 ^ 3) =
          1.2 * 10 ^ 17 * Cm * ((N : ℝ) / l1 ^ 137) := by field_simp [hl1_ne]; ring
      have h137 := mul_le_mul_of_nonneg_left (hPow_to_3 137 (by decide)) (show 0 ≤ 1.2 * 10 ^ 17 * Cm by positivity)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hprod, hrew, h137, hN3_nn,
        show 1.2 * 10 ^ 17 * Cm * ((N : ℝ) / l1 ^ 3) = 1.2 * 10 ^ 17 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 22 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have h1d : ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) ≤ 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hJ_le : (cpJ cp : ℝ) + 1 ≤ 4 * 10 ^ 6 * (N : ℝ) / l1 ^ 20 + 17 := by
        have h1 : (cpJ cp : ℝ) ≤ (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) := by
          rw [le_div_iff₀ (mul_pos hh_pos hW3_pos)]; linarith only [show (cpJ cp : ℝ) * (h * (p.W3 : ℝ)) = h * (cpJ cp : ℝ) * (p.W3 : ℝ) by ring]
        have h2 := div_le_div_of_nonneg_right hhJ_W3 (mul_nonneg hh_pos.le hW3_pos.le)
        have hrew : (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) =
            1.6 * 10 ^ 6 * (L : ℝ) * l2 / (l1 * h * (p.W3 : ℝ)) + 16 := by field_simp [hl1_ne, hh_pos.ne', hW3_ne]
        have h3 : 1.6 * 10 ^ 6 * (L : ℝ) * l2 / (l1 * h * (p.W3 : ℝ)) ≤ 4 * 10 ^ 6 * (N : ℝ) / l1 ^ 20 := by
          have hden : l1 ^ 21 ≤ l1 * h * (p.W3 : ℝ) := by
            have ha : l1 * 1 * l1 ^ 20 ≤ l1 * h * (p.W3 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hh1 hl1_pos.le) hW3_20 (pow_nonneg hl1_pos.le 20) (by positivity)
            linarith only [ha, show l1 * 1 * l1 ^ 20 = l1 ^ 21 by ring]
          have hnum : 1.6 * 10 ^ 6 * (L : ℝ) * l2 ≤ 4 * 10 ^ 6 * (N : ℝ) * l1 := by
            have hm := mul_le_mul hL_2N c.hc2.hl2_le_l1 hl2_pos.le (mul_nonneg (by norm_num) hN_pos.le)
            have hnn : 0 ≤ (N : ℝ) * l1 := by positivity
            linarith only [hm, hnn, show 1.6 * 10 ^ 6 * (L : ℝ) * l2 = 1.6 * 10 ^ 6 * ((L : ℝ) * l2) by ring]
          have hdiv := div_le_div₀ (by positivity) hnum (pow_pos hl1_pos 21) hden
          have hr : 4 * 10 ^ 6 * (N : ℝ) * l1 / l1 ^ 21 = 4 * 10 ^ 6 * (N : ℝ) / l1 ^ 20 := by field_simp [hl1_ne]
          linarith only [hdiv, hr]
        linarith only [h1, h2, hrew, h3]
      have hLT : (L_hJ : ℝ) * (TmW : ℝ) ≤ 2.1 * 10 ^ 10 * Cm * l1 ^ 3 := by
        have h1 : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left c.hc2.hl2_le_l1 (show 0 ≤ 10 ^ 9 * Cm * l1 by positivity)
          linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * l1 * l1 = 10 ^ 9 * Cm * l1 ^ 2 by ring]
        have hm := mul_le_mul hlog_bd.2.2.1 h1 (Nat.cast_nonneg TmW) (by positivity)
        linarith only [hm, show 21 * l1 * (10 ^ 9 * Cm * l1 ^ 2) = 2.1 * 10 ^ 10 * Cm * l1 ^ 3 by ring]
      have hm := mul_le_mul hJ_le hLT (by positivity) (by positivity)
      have hrew : (4 * 10 ^ 6 * (N : ℝ) / l1 ^ 20 + 17) * (2.1 * 10 ^ 10 * Cm * l1 ^ 3) =
          8.4 * 10 ^ 16 * Cm * ((N : ℝ) / l1 ^ 17) + 3.57 * 10 ^ 11 * Cm * l1 ^ 3 := by field_simp [hl1_ne]; ring
      have h17 := mul_le_mul_of_nonneg_left (hPow_to_3 17 (by decide)) (show 0 ≤ 8.4 * 10 ^ 16 * Cm by positivity)
      have h3 := mul_le_mul_of_nonneg_left (hW_poly 3 (by decide)) (show 0 ≤ 3.57 * 10 ^ 11 * Cm by positivity)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hm, hrew, h17, h3, hN3_nn,
        show ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) = ((cpJ cp : ℝ) + 1) * ((L_hJ : ℝ) * (TmW : ℝ)) by ring,
        show 8.4 * 10 ^ 16 * Cm * ((N : ℝ) / l1 ^ 3) = 8.4 * 10 ^ 16 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 3.57 * 10 ^ 11 * Cm * ((N : ℝ) / l1 ^ 3) = 3.57 * 10 ^ 11 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 22 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hc2.hCm1
    have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := by positivity
    linarith only [h1a, h1b, h1c, h1d, hN3_cm, hCmN3,
      show h * (((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
          (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) + ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ))) =
        h * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
          (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) + h * ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ)) by ring,
      show 10 ^ 22 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 22 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 25 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  -- Group 2: Stage 2 dyadic multiplication `≤ 10^26 * Cm * Tgt`
  have hG2 :
      ((p.B1 : ℝ) + 1) *
        ((cpJ cp : ℝ) * (((ρ1 : ℝ) + 1) * (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
            (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
            (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
          ((e : ℝ) + 2) * h * (TmW : ℝ)) +
        ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) ≤ 10 ^ 26 * Cm * Tgt := by
    have he1 : (e : ℝ) + 1 ≤ 41 * l2 := by have : (e : ℝ) ≤ 40 * l2 := c.hc2.he_hi; linarith only [this, c.hc2.hl2]
    have he2 : (e : ℝ) + 2 ≤ 42 * l2 := by have : (e : ℝ) ≤ 40 * l2 := c.hc2.he_hi; linarith only [this, c.hc2.hl2]
    -- Subterm A: `(B1 + 1) * J * (ρ1 + 1) * (e * DyMulT)`
    have h2A : ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) * ((e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ)) ≤
        10 ^ 24 * Cm * Tgt := by
      have hDy : (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) ≤ 3 * 10 ^ 7 * Cm * h * (p.Q : ℝ) * l1 * l2 * l3 := by
        have ha : (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) ≤ 10 ^ 5 * Cm * h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
          rw [hB3_eq]; exact c.hDyMulT_hi
        have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 10 ^ 5 * Cm * h * (p.Q : ℝ) by positivity)) (show 0 ≤ l2 * l3 by positivity)
        linarith only [ha, hb, show 10 ^ 5 * Cm * h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * (l2 * l3) = 10 ^ 5 * Cm * h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
          show 10 ^ 5 * Cm * h * (p.Q : ℝ) * (300 * l1) * (l2 * l3) = 3 * 10 ^ 7 * Cm * h * (p.Q : ℝ) * l1 * l2 * l3 by ring]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hB11 (Nat.cast_nonneg (cpJ cp))) hrho1_1 (by positivity) (by positivity))
        (mul_le_mul (show (e : ℝ) ≤ 40 * l2 from c.hc2.he_hi) hDy (by positivity) (by positivity)) (by positivity) (by positivity)
      have hrew : 10001 * l2 ^ 2 * (cpJ cp : ℝ) * (2 * (ρ1 : ℝ)) * (40 * l2 * (3 * 10 ^ 7 * Cm * h * (p.Q : ℝ) * l1 * l2 * l3)) =
          2.40024 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 4 * l3 := by
        rw [hQ_eq]; field_simp [hW1_ne]; ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hrho1_div_W1 (show 0 ≤ 2.40024 * 10 ^ 13 * Cm by positivity)) hhJ_W3 (by positivity) (by positivity))
        (show 0 ≤ l1 * l2 ^ 4 * l3 by positivity)
      have hrew2 : 2.40024 * 10 ^ 13 * Cm * (16 / l2 ^ 6) * (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (l1 * l2 ^ 4 * l3) =
          6.1446144 * 10 ^ 20 * Cm * ((L : ℝ) * (l3 / l2)) + 6.1446144 * 10 ^ 15 * Cm * ((h * (p.W3 : ℝ)) * (l1 * l3 / l2 ^ 2)) := by
        field_simp [hl1_ne, hl2_ne]; ring
      have h3 : (L : ℝ) * (l3 / l2) ≤ (L : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg L) ((div_le_one hl2_pos).mpr c.hc2.hl3_le_l2)
      have h4 : (h * (p.W3 : ℝ)) * (l1 * l3 / l2 ^ 2) ≤ (N : ℝ) / l1 ^ 3 := by
        have ha : l1 * l3 / l2 ^ 2 ≤ l1 ^ 20 := by
          have hb : l1 * l3 / l2 ^ 2 ≤ l1 * l3 := div_le_self (by positivity) (one_le_pow₀ (by linarith only [c.hc2.hl2]))
          have hc : l1 * l3 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl3_le_l2, c.hc2.hl2_le_l1, hl1_pos]
          exact le_trans hb (le_trans hc (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
        exact le_trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      have hm1 := mul_le_mul_of_nonneg_left (le_trans h3 hL_le_Tgt) (show 0 ≤ 6.1446144 * 10 ^ 20 * Cm by positivity)
      have hm2 := mul_le_mul_of_nonneg_left (le_trans h4 hT3_le) (show 0 ≤ 6.1446144 * 10 ^ 15 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [h1, h2, hrew2, hm1, hm2, hCmT,
        show 2.40024 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (l1 * l2 ^ 4 * l3) =
          2.40024 * 10 ^ 13 * Cm * ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 4 * l3 by ring,
        show 6.1446144 * 10 ^ 20 * Cm * Tgt = 6.1446144 * 10 ^ 20 * (Cm * Tgt) by ring,
        show 6.1446144 * 10 ^ 15 * Cm * Tgt = 6.1446144 * 10 ^ 15 * (Cm * Tgt) by ring,
        show 10 ^ 24 * Cm * Tgt = 10 ^ 24 * (Cm * Tgt) by ring]
    -- Subterm B: `(B1 + 1) * J * (ρ1 + 1) * (h * (ρ3 + 1) * (W^2 + chMax) + e * (e + 1) * (h * Q * W + h * TmW))`
    have h2B : ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
        (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
          (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) ≤ 2 * 10 ^ 25 * Cm * Tgt := by
      have hinner : h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
          (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ)) ≤
          2 * 10 ^ 13 * Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3 + h * (p.W3 : ℝ) / l1 ^ 10) := by
        have ha : h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) ≤ 4 * 10 ^ 7 * Cm * (h * (p.W3 : ℝ) / l1 ^ 10) := by
          have hW2c : (W : ℝ) ^ 2 + (chMax : ℝ) ≤ 1.7 * 10 ^ 7 * l1 ^ 2 := by
            nlinarith only [c.hW_hi, c.hc2.hChMax_hi, Nat.cast_nonneg (α := ℝ) W]
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hrho3_1 hh_pos.le) hW2c (by positivity) (by positivity)
          have hr : h * (2 * (p.W3 : ℝ) / l1 ^ 12) * (1.7 * 10 ^ 7 * l1 ^ 2) = 3.4 * 10 ^ 7 * (h * (p.W3 : ℝ) / l1 ^ 10) := by
            field_simp [hl1_ne]; ring
          have hcm := le_mul_of_one_le_left (show 0 ≤ h * (p.W3 : ℝ) / l1 ^ 10 by positivity) c.hc2.hCm1
          have hnn : 0 ≤ Cm * (h * (p.W3 : ℝ) / l1 ^ 10) := by positivity
          linarith only [hm, hr, hcm, hnn,
            show 4 * 10 ^ 7 * Cm * (h * (p.W3 : ℝ) / l1 ^ 10) = 4 * 10 ^ 7 * (Cm * (h * (p.W3 : ℝ) / l1 ^ 10)) by ring]
        have hb : (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ)) ≤
            2 * 10 ^ 12 * Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3) := by
          have he2' : (e : ℝ) * ((e : ℝ) + 1) ≤ 1640 * l2 ^ 2 := by
            have := mul_le_mul (show (e : ℝ) ≤ 40 * l2 from c.hc2.he_hi) he1 (by positivity) (by positivity)
            linarith only [this, show 40 * l2 * (41 * l2) = 1640 * l2 ^ 2 by ring]
          have hQ1 : (1 : ℝ) ≤ (p.Q : ℝ) := by exact_mod_cast ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.1
          have hQW : h * (p.Q : ℝ) * (W : ℝ) ≤ 4000 * Cm * (h * (p.Q : ℝ) * l1 * l2) := by
            have hm := mul_le_mul_of_nonneg_left c.hW_hi (show 0 ≤ h * (p.Q : ℝ) by positivity)
            have h1' : (1 : ℝ) ≤ Cm * l2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl2]
            have hm2 := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 4000 * (h * (p.Q : ℝ) * l1) by positivity)
            linarith only [hm, hm2, show h * (p.Q : ℝ) * (4000 * l1) = 4000 * (h * (p.Q : ℝ) * l1) by ring,
              show 4000 * (h * (p.Q : ℝ) * l1) * (Cm * l2) = 4000 * Cm * (h * (p.Q : ℝ) * l1 * l2) by ring]
          have hTm : h * (TmW : ℝ) ≤ 10 ^ 9 * Cm * (h * (p.Q : ℝ) * l1 * l2) := by
            have hm := mul_le_mul_of_nonneg_left c.hTmW_hi hh_pos.le
            have hm2 := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ 10 ^ 9 * Cm * h * l1 * l2 by positivity)
            linarith only [hm, hm2, show h * (10 ^ 9 * Cm * l1 * l2) = 10 ^ 9 * Cm * h * l1 * l2 by ring,
              show 10 ^ 9 * Cm * h * l1 * l2 * (p.Q : ℝ) = 10 ^ 9 * Cm * (h * (p.Q : ℝ) * l1 * l2) by ring]
          have hsum : h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ) ≤ 1.000004 * 10 ^ 9 * Cm * (h * (p.Q : ℝ) * l1 * l2) := by
            have hnn : 0 ≤ Cm * (h * (p.Q : ℝ) * l1 * l2) := by positivity
            linarith only [hQW, hTm, hnn]
          have hprod := mul_le_mul he2' hsum (by positivity) (by positivity)
          have hnn : 0 ≤ Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3) := by positivity
          linarith only [hprod, hnn,
            show 1640 * l2 ^ 2 * (1.000004 * 10 ^ 9 * Cm * (h * (p.Q : ℝ) * l1 * l2)) = 1.64000656 * 10 ^ 12 * (Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3)) by ring,
            show 2 * 10 ^ 12 * Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3) = 2 * 10 ^ 12 * (Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3)) by ring]
        have hnn1 : 0 ≤ Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3) := by positivity
        have hnn2 : 0 ≤ Cm * (h * (p.W3 : ℝ) / l1 ^ 10) := by positivity
        linarith only [ha, hb, hnn1, hnn2,
          show 2 * 10 ^ 13 * Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3 + h * (p.W3 : ℝ) / l1 ^ 10) =
            2 * 10 ^ 13 * (Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3)) + 2 * 10 ^ 13 * (Cm * (h * (p.W3 : ℝ) / l1 ^ 10)) by ring]
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hB11 (Nat.cast_nonneg (cpJ cp))) hrho1_1 (by positivity) (by positivity))
        hinner (by positivity) (by positivity)
      have hrew : 10001 * l2 ^ 2 * (cpJ cp : ℝ) * (2 * (ρ1 : ℝ)) * (2 * 10 ^ 13 * Cm * (h * (p.Q : ℝ) * l1 * l2 ^ 3 + h * (p.W3 : ℝ) / l1 ^ 10)) =
          4.0004 * 10 ^ 17 * Cm * (((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 5) +
          4.0004 * 10 ^ 17 * Cm * ((ρ1 : ℝ) * l2 ^ 2 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10) := by
        rw [hQ_eq]; field_simp [hW1_ne, hl1_ne]; ring
      rw [hrew] at h1
      have h2a : ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 5 ≤ 2.6 * 10 ^ 7 * Tgt := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul hrho1_div_W1 hhJ_W3 (by positivity) (by positivity)) (show 0 ≤ l1 * l2 ^ 5 by positivity)
        have hr : 16 / l2 ^ 6 * (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (l1 * l2 ^ 5) =
            2.56 * 10 ^ 7 * (L : ℝ) + 256 * ((h * (p.W3 : ℝ)) * (l1 / l2)) := by field_simp [hl1_ne, hl2_ne]; ring
        have hW : (h * (p.W3 : ℝ)) * (l1 / l2) ≤ (N : ℝ) / l1 ^ 3 := by
          have ha : l1 / l2 ≤ l1 ^ 20 := le_trans (div_le_self hl1_pos.le (by linarith only [c.hc2.hl2]))
            (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 20); simpa using this)
          exact le_trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
        linarith only [hm, hr, hW, hL_le_Tgt, hT3_le, hTgt_nn,
          show ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (l1 * l2 ^ 5) =
            ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 5 by ring]
      have h2b : (ρ1 : ℝ) * l2 ^ 2 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 ≤ 4 * 10 ^ 6 * Tgt := by
        have hrho_l1 : (ρ1 : ℝ) ≤ l1 := le_trans hrho1_le (by linarith only [c.hc2.hW1_hi, c.hc2.hl1])
        have hm := div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hrho_l1 (sq_nonneg l2)) hhJ_W3 (by positivity) (by positivity)) (pow_nonneg hl1_pos.le 10)
        have hr : l1 * l2 ^ 2 * (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / l1 ^ 10 =
            1.6 * 10 ^ 6 * ((L : ℝ) * (l2 ^ 3 / l1 ^ 10)) + 16 * ((h * (p.W3 : ℝ)) * (l2 ^ 2 / l1 ^ 9)) := by field_simp [hl1_ne]
        have hc1 : (L : ℝ) * (l2 ^ 3 / l1 ^ 10) ≤ (L : ℝ) := by
          have ha : l2 ^ 3 / l1 ^ 10 ≤ 1 := (div_le_one (pow_pos hl1_pos 10)).mpr
            (le_trans (pow_le_pow_left₀ hl2_pos.le c.hc2.hl2_le_l1 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
          exact mul_le_of_le_one_right (Nat.cast_nonneg L) ha
        have hc2 : (h * (p.W3 : ℝ)) * (l2 ^ 2 / l1 ^ 9) ≤ (N : ℝ) / l1 ^ 3 := by
          have ha : l2 ^ 2 / l1 ^ 9 ≤ l1 ^ 20 := le_trans (div_le_self (sq_nonneg l2) (one_le_pow₀ (by linarith only [c.hc2.hl1])))
            (le_trans (pow_le_pow_left₀ hl2_pos.le c.hc2.hl2_le_l1 2) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
          exact le_trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
        linarith only [hm, hr, hc1, hc2, hL_le_Tgt, hT3_le, hTgt_nn]
      have hm1 := mul_le_mul_of_nonneg_left h2a (show 0 ≤ 4.0004 * 10 ^ 17 * Cm by positivity)
      have hm2 := mul_le_mul_of_nonneg_left h2b (show 0 ≤ 4.0004 * 10 ^ 17 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [h1, hm1, hm2, hCmT,
        show 4.0004 * 10 ^ 17 * Cm * (2.6 * 10 ^ 7 * Tgt) = 4.0004 * 2.6 * 10 ^ 24 * (Cm * Tgt) by ring,
        show 4.0004 * 10 ^ 17 * Cm * (4 * 10 ^ 6 * Tgt) = 4.0004 * 4 * 10 ^ 23 * (Cm * Tgt) by ring,
        show 2 * 10 ^ 25 * Cm * Tgt = 2 * 10 ^ 25 * (Cm * Tgt) by ring]
    -- Subterm C: `(B1 + 1) * (((e + 2) * h * J * TmW) + ((e + 2) * J * h * Q * W))`
    have h2C : ((p.B1 : ℝ) + 1) * ((cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) +
        ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) ≤ 2 * 10 ^ 24 * Cm * Tgt := by
      have hQ1 : (1 : ℝ) ≤ (p.Q : ℝ) := by exact_mod_cast ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.1
      have hbr : (cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) + ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ) ≤
          5 * 10 ^ 10 * Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 := by
        have h1 : (TmW : ℝ) + (W : ℝ) ≤ 1.1 * 10 ^ 9 * Cm * l1 * l2 := by
          have h4 : (4000 : ℝ) ≤ 0.1 * 10 ^ 9 * Cm * l2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl2]
          have hW' := mul_le_mul_of_nonneg_right h4 hl1_pos.le
          linarith only [c.hTmW_hi, c.hW_hi, hW', show 0.1 * 10 ^ 9 * Cm * l2 * l1 = 0.1 * 10 ^ 9 * Cm * l1 * l2 by ring]
        have h2 : (cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) + ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ) ≤
            ((e : ℝ) + 2) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * ((TmW : ℝ) + (W : ℝ)) := by
          have ha := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ ((e : ℝ) + 2) * h * (cpJ cp : ℝ) * (TmW : ℝ) by positivity)
          linarith only [ha,
            show ((e : ℝ) + 2) * h * (cpJ cp : ℝ) * (TmW : ℝ) = (cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) by ring,
            show ((e : ℝ) + 2) * h * (cpJ cp : ℝ) * (TmW : ℝ) * (p.Q : ℝ) + ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ) =
              ((e : ℝ) + 2) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * ((TmW : ℝ) + (W : ℝ)) by ring]
        have h3 := mul_le_mul (mul_le_mul_of_nonneg_right he2 (show 0 ≤ h * (p.Q : ℝ) * (cpJ cp : ℝ) by positivity)) h1 (by positivity) (by positivity)
        have hnn : 0 ≤ Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 := by positivity
        linarith only [h2, h3, hnn,
          show 42 * l2 * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (1.1 * 10 ^ 9 * Cm * l1 * l2) = 4.62 * 10 ^ 10 * (Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2) by ring,
          show 5 * 10 ^ 10 * Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 = 5 * 10 ^ 10 * (Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2) by ring]
      have hm := mul_le_mul hB11 hbr (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhQJ_le (show 0 ≤ 5.0005 * 10 ^ 14 * Cm by positivity)) (show 0 ≤ l1 * l2 ^ 4 by positivity)
      have hr1 : 10001 * l2 ^ 2 * (5 * 10 ^ 10 * Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2) =
          5.0005 * 10 ^ 14 * Cm * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l2 ^ 4) := by ring
      have hr2 : 5.0005 * 10 ^ 14 * Cm * (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (l1 * l2 ^ 4) =
          1.60016 * 10 ^ 24 * Cm * ((L : ℝ) * (l2 ^ 5 / l1)) + 8.0008 * 10 ^ 15 * Cm * ((h * (p.W3 : ℝ)) * (l1 * l2 ^ 4)) := by
        field_simp [hl1_ne]; ring
      have hc1 : (L : ℝ) * (l2 ^ 5 / l1) ≤ (L : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide : 5 ≤ 6)) hl1_pos.le) hl2_6_div_l1)
      have hc2 : (h * (p.W3 : ℝ)) * (l1 * l2 ^ 4) ≤ (N : ℝ) / l1 ^ 3 := by
        have ha : l1 * l2 ^ 4 ≤ l1 ^ 20 := by
          have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl2_pos.le c.hc2.hl2_le_l1 4) hl1_pos.le
          exact le_trans (by linarith only [hb, show l1 * l1 ^ 4 = l1 ^ 5 by ring] : l1 * l2 ^ 4 ≤ l1 ^ 5)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      have h1m := mul_le_mul_of_nonneg_left (le_trans hc1 hL_le_Tgt) (show 0 ≤ 1.60016 * 10 ^ 24 * Cm by positivity)
      have h2m := mul_le_mul_of_nonneg_left (le_trans hc2 hT3_le) (show 0 ≤ 8.0008 * 10 ^ 15 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hm, hr1, hm2, hr2, h1m, h2m, hCmT,
        show 1.60016 * 10 ^ 24 * Cm * Tgt = 1.60016 * 10 ^ 24 * (Cm * Tgt) by ring,
        show 8.0008 * 10 ^ 15 * Cm * Tgt = 8.0008 * 10 ^ 15 * (Cm * Tgt) by ring,
        show 2 * 10 ^ 24 * Cm * Tgt = 2 * 10 ^ 24 * (Cm * Tgt) by ring]
    have hsplit : ((p.B1 : ℝ) + 1) *
        ((cpJ cp : ℝ) * (((ρ1 : ℝ) + 1) * (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
            (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
            (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
          ((e : ℝ) + 2) * h * (TmW : ℝ)) +
        ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) =
        ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) * ((e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ)) +
        ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
          (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) + (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
        ((p.B1 : ℝ) + 1) * ((cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) + ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) := by ring
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    rw [hsplit]
    linarith only [h2A, h2B, h2C, hCmT,
      show 10 ^ 24 * Cm * Tgt = 10 ^ 24 * (Cm * Tgt) by ring,
      show 2 * 10 ^ 24 * Cm * Tgt = 2 * 10 ^ 24 * (Cm * Tgt) by ring,
      show 2 * 10 ^ 25 * Cm * Tgt = 2 * 10 ^ 25 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  -- Group 3: `(B1 + 1) * h * Q * (TmS1 + J * (TmW + W) * L_QJ) ≤ 10^26 * Cm * Tgt`
  have hG3 : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) ≤
      10 ^ 26 * Cm * Tgt := by
    have h1 : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) (Real.rpow_nonneg hl1_pos.le (1 - κ'))
      linarith only [hTmS1_hi, this, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 ^ (1 - κ') = 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') by ring]
    have h2 : (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ) ≤ 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 := by
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 * l2 := by
        have h4 : (4000 : ℝ) ≤ 10 ^ 9 * Cm * l2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl2]
        have hW' := mul_le_mul_of_nonneg_right h4 hl1_pos.le
        linarith only [c.hTmW_hi, c.hW_hi, hW', show 10 ^ 9 * Cm * l2 * l1 = 10 ^ 9 * Cm * l1 * l2 by ring]
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp))) hLQJ (by positivity) (by positivity)
      linarith only [hb, show (cpJ cp : ℝ) * (2 * 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) = 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 by ring]
    have hP1 : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) ≤ 10 ^ 19 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l1 ^ (1 - κ')) := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 6000 * Cm by positivity)) hhQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l1 ^ (1 - κ') by positivity)
      have hb : 6000 * Cm * (10001 * l2 ^ 2) * (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          1.920192 * 10 ^ 17 * Cm * ((L : ℝ) * (l2 ^ 3 * (l1 ^ (1 - κ') / l1))) +
          9.60096 * 10 ^ 8 * Cm * ((h * (p.W3 : ℝ)) * (l2 ^ 2 * l1 * l1 ^ (1 - κ'))) := by field_simp [hl1_ne]; ring
      have hpow_simp : l1 ^ (1 - κ') / l1 = 1 / l1 ^ κ' := by
        rw [Real.rpow_sub hl1_pos, Real.rpow_one, div_div, mul_comm, ← div_div, div_self hl1_ne]
      have hc : (L : ℝ) * (l2 ^ 3 * (l1 ^ (1 - κ') / l1)) ≤ (L : ℝ) := by
        rw [hpow_simp, mul_one_div]
        exact mul_le_of_le_one_right (Nat.cast_nonneg L)
          (le_trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide : 3 ≤ 6)) (Real.rpow_nonneg hl1_pos.le _)) hl2_6_div_k)
      have hd' : (h * (p.W3 : ℝ)) * (l2 ^ 2 * l1 * l1 ^ (1 - κ')) ≤ (N : ℝ) / l1 ^ 3 := by
        have h1' : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have h2' : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 20 := by
          have h22 : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_right h22 hl1_pos.le) h1' (Real.rpow_nonneg hl1_pos.le _) (by positivity)
          exact le_trans (by linarith only [h4, show l1 ^ 2 * l1 * l1 = l1 ^ 4 by ring] : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 4)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (mul_le_mul_of_nonneg_left h2' (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hL_le_Tgt) (show 0 ≤ 1.920192 * 10 ^ 17 * Cm by positivity)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (show 0 ≤ 9.60096 * 10 ^ 8 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 1.920192 * 10 ^ 17 * Cm * Tgt = 1.920192 * 10 ^ 17 * (Cm * Tgt) by ring,
        show 9.60096 * 10 ^ 8 * Cm * Tgt = 9.60096 * 10 ^ 8 * (Cm * Tgt) by ring,
        show 10 ^ 19 * Cm * Tgt = 10 ^ 19 * (Cm * Tgt) by ring]
    have hP2 : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) ≤ 10 ^ 25 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l2 ^ 2 * l3) := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 2 * 10 ^ 11 * Cm by positivity)) hhQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l2 ^ 2 * l3 by positivity)
      have hb : 2 * 10 ^ 11 * Cm * (10001 * l2 ^ 2) * (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (l1 * l2 ^ 2 * l3) =
          6.40064 * 10 ^ 24 * Cm * ((L : ℝ) * (l2 ^ 5 * l3 / l1)) +
          3.20032 * 10 ^ 16 * Cm * ((h * (p.W3 : ℝ)) * (l2 ^ 4 * l1 * l3)) := by field_simp [hl1_ne]; ring
      have hc : (L : ℝ) * (l2 ^ 5 * l3 / l1) ≤ (L : ℝ) := by
        have h1' : l2 ^ 5 * l3 / l1 ≤ l2 ^ 6 / l1 :=
          div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (pow_nonneg hl2_pos.le 5); linarith only [this, show l2 ^ 5 * l2 = l2 ^ 6 by ring]) hl1_pos.le
        exact mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans h1' hl2_6_div_l1)
      have hd' : (h * (p.W3 : ℝ)) * (l2 ^ 4 * l1 * l3) ≤ (N : ℝ) / l1 ^ 3 := by
        have h2' : l2 ^ 4 * l1 * l3 ≤ l1 ^ 20 := by
          have h4 := pow_le_pow_left₀ hl2_pos.le c.hc2.hl2_le_l1 4
          have h3 : l3 ≤ l1 := le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1
          have hm := mul_le_mul (mul_le_mul_of_nonneg_right h4 hl1_pos.le) h3 hl3_pos.le (by positivity)
          exact le_trans (by linarith only [hm, show l1 ^ 4 * l1 * l1 = l1 ^ 6 by ring] : l2 ^ 4 * l1 * l3 ≤ l1 ^ 6)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (mul_le_mul_of_nonneg_left h2' (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hL_le_Tgt) (show 0 ≤ 6.40064 * 10 ^ 24 * Cm by positivity)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (show 0 ≤ 3.20032 * 10 ^ 16 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 6.40064 * 10 ^ 24 * Cm * Tgt = 6.40064 * 10 ^ 24 * (Cm * Tgt) by ring,
        show 3.20032 * 10 ^ 16 * Cm * Tgt = 3.20032 * 10 ^ 16 * (Cm * Tgt) by ring,
        show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring]
    have hfull := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) by positivity)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hfull, hP1, hP2, hCmT,
      show ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') + 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
        ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) +
        ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) by ring,
      show 10 ^ 19 * Cm * Tgt = 10 ^ 19 * (Cm * Tgt) by ring,
      show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  -- Group 4: Stage 4 + decode + flag-merge + output terms `≤ 10^26 * Cm * Tgt`
  have hG4 :
      h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) +
      ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
      ((p.B1 : ℝ) + 1) * (h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2 + (cc : ℝ)) +
        (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ))) +
      ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 26 * Cm * Tgt := by
    have hB2R4W : (p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ) ≤ 6000 * l1 := by
      have hg := (thm1FastGuard_eq_true_iff N p).mp c.hguard
      have hB2R4 : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ 2 * l1 := by
        have h1 : p.B2 * p.R4 ≤ p.N1hat := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : (p.N1hat : ℝ) ≤ 2 * l1 := (thm1ThresholdN0_spec c.hN0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact le_trans (by exact_mod_cast h1) h2
      have hR4 : (p.R4 : ℝ) ≤ 1000 * l1 := by linarith only [c.hc2.hR4_hi, c.hc2.hl2_le_l1]
      linarith only [hB2R4, hR4, c.hc2.hB2_hi, c.hW_hi, c.hc2.hl1]
    have hB2len : (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) ≤ 3 * l1 ^ 2 := by
      have hle : (natEnc p.B2).length ≤ p.B2 := by rw [natEnc_length]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      have h1 : ((natEnc p.B2).length : ℝ) + 1 ≤ 3 * l1 := by
        have hcast : ((natEnc p.B2).length : ℝ) ≤ (p.B2 : ℝ) := by exact_mod_cast hle
        linarith only [hcast, c.hc2.hB2_hi, c.hc2.hl1]
      have hm := mul_le_mul c.hc2.hB2_hi h1 (by positivity) hl1_pos.le
      linarith only [hm, show l1 * (3 * l1) = 3 * l1 ^ 2 by ring]
    have hinner :
        h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2 + (cc : ℝ)) +
        (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ)) ≤
        10 ^ 17 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + h * (p.W3 : ℝ) * l1 ^ 4) := by
      have h1 : h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) ≤
          2 * 10 ^ 13 * (L : ℝ) * l2 / l1 + 10 ^ 5 * h * (p.W3 : ℝ) * l1 := by
        have hm := mul_le_mul hhQJ_le hB2R4W (by positivity) (by positivity)
        have hr : (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (6000 * l1) =
            1.92 * 10 ^ 13 * ((L : ℝ) * l2 / l1) + 9.6 * 10 ^ 4 * (h * (p.W3 : ℝ) * l1) := by field_simp [hl1_ne]; ring
        have hnn1 : 0 ≤ (L : ℝ) * l2 / l1 := by positivity
        have hnn2 : 0 ≤ h * (p.W3 : ℝ) * l1 := by positivity
        linarith only [hm, hr, hnn1, hnn2,
          show 2 * 10 ^ 13 * (L : ℝ) * l2 / l1 = 2 * 10 ^ 13 * ((L : ℝ) * l2 / l1) by ring,
          show 10 ^ 5 * h * (p.W3 : ℝ) * l1 = 10 ^ 5 * (h * (p.W3 : ℝ) * l1) by ring]
      have h2 : h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) ≤
          1.3 * 10 ^ 15 * (L : ℝ) * l2 ^ 2 * l3 / l1 + 6.4 * 10 ^ 6 * h * (p.W3 : ℝ) * l1 * l2 * l3 := by
        have hm := mul_le_mul (mul_le_mul hhQJ_le c.hW_hi (Nat.cast_nonneg W) (by positivity)) hLout (Nat.cast_nonneg L_out) (by positivity)
        have hr : (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (4000 * l1) * (100 * l2 * l3) =
            1.28 * 10 ^ 15 * (L : ℝ) * l2 ^ 2 * l3 / l1 + 6.4 * 10 ^ 6 * h * (p.W3 : ℝ) * l1 * l2 * l3 := by field_simp [hl1_ne]; ring
        have hnn : 0 ≤ (L : ℝ) * l2 ^ 2 * l3 / l1 := by positivity
        linarith only [hm, hr, hnn,
          show 1.28 * 10 ^ 15 * (L : ℝ) * l2 ^ 2 * l3 / l1 = 1.28 * 10 ^ 15 * ((L : ℝ) * l2 ^ 2 * l3 / l1) by ring,
          show 1.3 * 10 ^ 15 * (L : ℝ) * l2 ^ 2 * l3 / l1 = 1.3 * 10 ^ 15 * ((L : ℝ) * l2 ^ 2 * l3 / l1) by ring]
      have h3 : h * (p.Q : ℝ) * (numW3 : ℝ) * (L_out : ℝ) ≤ 6.4 * 10 ^ 6 * (L : ℝ) * l2 * l3 / l1 := by
        have hm := mul_le_mul hhQnumW3 hLout (Nat.cast_nonneg L_out) (by positivity)
        linarith only [hm, show 6.4 * 10 ^ 4 * (L : ℝ) / l1 * (100 * l2 * l3) = 6.4 * 10 ^ 6 * (L : ℝ) * l2 * l3 / l1 by ring]
      have h4 : h * (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) ≤ 10 ^ 11 * Cm * (h * (p.W3 : ℝ) * l1 ^ 4) := by
        have hm := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hQ_le_W3 hh_pos.le) c.hTmW_hi (Nat.cast_nonneg TmW) (by positivity)) hLout (Nat.cast_nonneg L_out) (by positivity)
        have hl : l1 * l2 * (l2 * l3) ≤ l1 ^ 4 := by
          have ha : l2 * l2 * l3 ≤ l1 ^ 3 := by
            have h1' : l2 * l2 ≤ l1 ^ 2 := by rw [sq]; exact mul_le_mul c.hc2.hl2_le_l1 c.hc2.hl2_le_l1 hl2_pos.le hl1_pos.le
            have h2' := mul_le_mul h1' (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le (sq_nonneg l1)
            linarith only [h2', show l1 ^ 2 * l1 = l1 ^ 3 by ring]
          have hm2 := mul_le_mul_of_nonneg_left ha hl1_pos.le
          linarith only [hm2, show l1 * (l2 * l2 * l3) = l1 * l2 * (l2 * l3) by ring, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
        have hm2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 10 ^ 11 * Cm * (h * (p.W3 : ℝ)) by positivity)
        linarith only [hm, hm2, show h * (p.W3 : ℝ) * (10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) = 10 ^ 11 * Cm * (h * (p.W3 : ℝ)) * (l1 * l2 * (l2 * l3)) by ring,
          show 10 ^ 11 * Cm * (h * (p.W3 : ℝ)) * l1 ^ 4 = 10 ^ 11 * Cm * (h * (p.W3 : ℝ) * l1 ^ 4) by ring]
      have h5 : h * ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) + (W : ℝ) ^ 2) + (W : ℝ) ≤
          3 * 10 ^ 7 * (h * (p.W3 : ℝ) * l1 ^ 4) := by
        have ha : (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ) ≤ 103 * l1 ^ 2 := by
          have hLout_l1 : (L_out : ℝ) ≤ 100 * l1 ^ 2 := by
            have := mul_le_mul c.hc2.hl2_le_l1 (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le hl1_pos.le
            linarith only [hLout, this, show l1 * l1 = l1 ^ 2 by ring]
          linarith only [hB2len, hLout_l1]
        have hW3_1 : (1 : ℝ) ≤ (p.W3 : ℝ) := by exact_mod_cast ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.1
        have h12 : l1 ^ 2 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hb := mul_le_mul (mul_le_mul_of_nonneg_left hQ_le_W3 hh_pos.le) ha (by positivity) (by positivity)
        have hW2 : h * (W : ℝ) ^ 2 + (W : ℝ) ≤ 2 * 10 ^ 7 * (h * (p.W3 : ℝ) * l1 ^ 4) := by
          have hWsq : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
          have hW1' : (W : ℝ) ≤ 4000 * l1 ^ 2 := by nlinarith only [c.hW_hi, c.hc2.hl1]
          have h1' := mul_le_mul_of_nonneg_left hWsq hh_pos.le
          have h2' := mul_le_mul_of_nonneg_left hh1 (Nat.cast_nonneg W)
          have h3' : h * (W : ℝ) ^ 2 + (W : ℝ) ≤ 2 * 10 ^ 7 * (h * l1 ^ 2) := by
            have hnn : 0 ≤ h * l1 ^ 2 := by positivity
            linarith only [h1', h2', hW1', hnn, mul_le_mul_of_nonneg_left hW1' hh_pos.le,
              show h * (16 * 10 ^ 6 * l1 ^ 2) = 16 * 10 ^ 6 * (h * l1 ^ 2) by ring,
              show h * (4000 * l1 ^ 2) = 4000 * (h * l1 ^ 2) by ring]
          have h4' : h * l1 ^ 2 ≤ h * (p.W3 : ℝ) * l1 ^ 4 := by
            have hm := mul_le_mul hW3_1 h12 (sq_nonneg l1) hW3_pos.le
            have hm2 := mul_le_mul_of_nonneg_left hm hh_pos.le
            linarith only [hm2, show h * (1 * l1 ^ 2) = h * l1 ^ 2 by ring, show h * ((p.W3 : ℝ) * l1 ^ 4) = h * (p.W3 : ℝ) * l1 ^ 4 by ring]
          linarith only [h3', h4']
        have h24 : h * (p.W3 : ℝ) * (103 * l1 ^ 2) ≤ 103 * (h * (p.W3 : ℝ) * l1 ^ 4) := by
          have hm := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 103 * (h * (p.W3 : ℝ)) by positivity)
          linarith only [hm, show 103 * (h * (p.W3 : ℝ)) * l1 ^ 2 = h * (p.W3 : ℝ) * (103 * l1 ^ 2) by ring,
            show 103 * (h * (p.W3 : ℝ)) * l1 ^ 4 = 103 * (h * (p.W3 : ℝ) * l1 ^ 4) by ring]
        have hnn : 0 ≤ h * (p.W3 : ℝ) * l1 ^ 4 := by positivity
        linarith only [hb, h24, hW2, hnn,
          show h * ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) + (W : ℝ) ^ 2) + (W : ℝ) =
            h * (p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) + (h * (W : ℝ) ^ 2 + (W : ℝ)) by ring]
      set X1 := (L : ℝ) * l2 ^ 2 * l3 / l1
      set X2 := h * (p.W3 : ℝ) * l1 ^ 4
      have hX1_nn : 0 ≤ X1 := by positivity
      have hX2_nn : 0 ≤ X2 := by positivity
      have hA_le1 : (L : ℝ) / l1 ≤ X1 := by
        have h1' : (1 : ℝ) ≤ l2 ^ 2 * l3 := by nlinarith only [c.hc2.hl2, c.hc2.hl3]
        have hm := mul_le_mul_of_nonneg_left h1' (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
        linarith only [hm, show (L : ℝ) / l1 * (l2 ^ 2 * l3) = X1 by dsimp only [X1]; ring]
      have hA_le2 : (L : ℝ) * l2 / l1 ≤ X1 := by
        have h1' : (1 : ℝ) ≤ l2 * l3 := by nlinarith only [c.hc2.hl2, c.hc2.hl3]
        have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (L : ℝ) * l2 / l1 by positivity)
        linarith only [hm, show (L : ℝ) * l2 / l1 * (l2 * l3) = X1 by dsimp only [X1]; ring]
      have hA_le3 : (L : ℝ) * l2 * l3 / l1 ≤ X1 := by
        have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ l2 by linarith only [c.hc2.hl2]) (show 0 ≤ (L : ℝ) * l2 * l3 / l1 by positivity)
        linarith only [hm, show (L : ℝ) * l2 * l3 / l1 * l2 = X1 by dsimp only [X1]; ring]
      have hB_le1 : h * (p.W3 : ℝ) * l1 ≤ X2 :=
        mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 4); simpa using this) (mul_nonneg hh_pos.le hW3_pos.le)
      have hB_le2 : h * (p.W3 : ℝ) * l1 * l2 * l3 ≤ X2 := by
        have h23 : l2 * l3 ≤ l1 ^ 3 := by
          have ha : l2 * l3 ≤ l1 ^ 2 := by rw [sq]; exact mul_le_mul c.hc2.hl2_le_l1 (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le hl1_pos.le
          exact le_trans ha (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        have hm := mul_le_mul_of_nonneg_left h23 (show 0 ≤ h * (p.W3 : ℝ) * l1 by positivity)
        linarith only [hm, show h * (p.W3 : ℝ) * l1 * (l2 * l3) = h * (p.W3 : ℝ) * l1 * l2 * l3 by ring,
          show h * (p.W3 : ℝ) * l1 * l1 ^ 3 = X2 by dsimp only [X2]; ring]
      have hX1_cm : X1 ≤ Cm * X1 := le_mul_of_one_le_left hX1_nn c.hc2.hCm1
      have hX2_cm : X2 ≤ Cm * X2 := le_mul_of_one_le_left hX2_nn c.hc2.hCm1
      have hCmX1 : 0 ≤ Cm * X1 := mul_nonneg hCm_nn hX1_nn
      have hCmX2 : 0 ≤ Cm * X2 := mul_nonneg hCm_nn hX2_nn
      have hsplit : h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2 + (cc : ℝ)) + (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ)) =
          h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) +
          2 * (h * (p.Q : ℝ) * (numW3 : ℝ) * (L_out : ℝ)) +
          h * (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) +
          (h * ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) + (W : ℝ) ^ 2) + (W : ℝ)) +
          2 * (h * (cc : ℝ)) + (numW1 : ℝ) := by ring
      rw [hsplit]
      linarith only [h1, h2, h3, h4, h5, hhc_le, hnumW1, hA_le1, hA_le2, hA_le3, hB_le1, hB_le2,
        hX1_cm, hX2_cm, hCmX1, hCmX2,
        show 2 * 10 ^ 13 * (L : ℝ) * l2 / l1 = 2 * 10 ^ 13 * ((L : ℝ) * l2 / l1) by ring,
        show 10 ^ 5 * h * (p.W3 : ℝ) * l1 = 10 ^ 5 * (h * (p.W3 : ℝ) * l1) by ring,
        show 1.3 * 10 ^ 15 * (L : ℝ) * l2 ^ 2 * l3 / l1 = 1.3 * 10 ^ 15 * X1 by dsimp only [X1]; ring,
        show 6.4 * 10 ^ 6 * h * (p.W3 : ℝ) * l1 * l2 * l3 = 6.4 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 * l2 * l3) by ring,
        show 6.4 * 10 ^ 6 * (L : ℝ) * l2 * l3 / l1 = 6.4 * 10 ^ 6 * ((L : ℝ) * l2 * l3 / l1) by ring,
        show 1.6 * 10 ^ 4 * (L : ℝ) / l1 = 1.6 * 10 ^ 4 * ((L : ℝ) / l1) by ring,
        show 2000 * (L : ℝ) / l1 = 2000 * ((L : ℝ) / l1) by ring,
        show 10 ^ 11 * Cm * X2 = 10 ^ 11 * (Cm * X2) by ring,
        show 10 ^ 17 * Cm * (X1 + X2) = 10 ^ 17 * (Cm * X1) + 10 ^ 17 * (Cm * X2) by ring]
    have hP4a : ((p.B1 : ℝ) + 1) * (10 ^ 17 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + h * (p.W3 : ℝ) * l1 ^ 4)) ≤
        3 * 10 ^ 21 * Cm * Tgt := by
      have hm := mul_le_mul_of_nonneg_right hB11 (show 0 ≤ 10 ^ 17 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + h * (p.W3 : ℝ) * l1 ^ 4) by positivity)
      have hr : 10001 * l2 ^ 2 * (10 ^ 17 * Cm * ((L : ℝ) * l2 ^ 2 * l3 / l1 + h * (p.W3 : ℝ) * l1 ^ 4)) =
          1.0001 * 10 ^ 21 * Cm * ((L : ℝ) * (l2 ^ 4 * l3 / l1)) +
          1.0001 * 10 ^ 21 * Cm * ((h * (p.W3 : ℝ)) * (l2 ^ 2 * l1 ^ 4)) := by ring
      have hc1 : (L : ℝ) * (l2 ^ 4 * l3 / l1) ≤ (L : ℝ) := by
        have ha : l2 ^ 4 * l3 / l1 ≤ l2 ^ 6 / l1 :=
          div_le_div_of_nonneg_right (by
            have h5 := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (pow_nonneg hl2_pos.le 4)
            have h6 : l2 ^ 5 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide)
            linarith only [h5, h6, show l2 ^ 4 * l2 = l2 ^ 5 by ring]) hl1_pos.le
        exact mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans ha hl2_6_div_l1)
      have hc2 : (h * (p.W3 : ℝ)) * (l2 ^ 2 * l1 ^ 4) ≤ (N : ℝ) / l1 ^ 3 := by
        have h6 : l2 ^ 2 * l1 ^ 4 ≤ l1 ^ 20 := by
          have ha : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
          have hb := mul_le_mul_of_nonneg_right ha (pow_nonneg hl1_pos.le 4)
          exact le_trans (by linarith only [hb, show l1 ^ 2 * l1 ^ 4 = l1 ^ 6 by ring] : l2 ^ 2 * l1 ^ 4 ≤ l1 ^ 6)
            (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        exact le_trans (mul_le_mul_of_nonneg_left h6 (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      have h1m := mul_le_mul_of_nonneg_left (le_trans hc1 hL_le_Tgt) (show 0 ≤ 1.0001 * 10 ^ 21 * Cm by positivity)
      have h2m := mul_le_mul_of_nonneg_left (le_trans hc2 hT3_le) (show 0 ≤ 1.0001 * 10 ^ 21 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hm, hr, h1m, h2m, hCmT,
        show 1.0001 * 10 ^ 21 * Cm * Tgt = 1.0001 * 10 ^ 21 * (Cm * Tgt) by ring,
        show 3 * 10 ^ 21 * Cm * Tgt = 3 * 10 ^ 21 * (Cm * Tgt) by ring]
    have hP4b : h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) ≤
        10 ^ 20 * Cm * Tgt := by
      have ha : h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) ≤
          2 * 10 ^ 13 * ((L : ℝ) * (l2 / l1)) + 10 ^ 5 * ((h * (p.W3 : ℝ)) * l1) := by
        have hm := mul_le_mul hhQJ_le hB2R4W (by positivity) (by positivity)
        have hr : (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (6000 * l1) =
            1.92 * 10 ^ 13 * ((L : ℝ) * (l2 / l1)) + 9.6 * 10 ^ 4 * ((h * (p.W3 : ℝ)) * l1) := by field_simp [hl1_ne]; ring
        have hnn1 : 0 ≤ (L : ℝ) * (l2 / l1) := by positivity
        have hnn2 : 0 ≤ (h * (p.W3 : ℝ)) * l1 := by positivity
        linarith only [hm, hr, hnn1, hnn2]
      have hb : (L : ℝ) * (l2 / l1) ≤ (L : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg L) ((div_le_one hl1_pos).mpr c.hc2.hl2_le_l1)
      have hc : (h * (p.W3 : ℝ)) * l1 ≤ (N : ℝ) / l1 ^ 3 :=
        le_trans (mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 20); simpa using this) (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      have hd' : h * (TmW : ℝ) ≤ 10 ^ 16 * Cm * ((N : ℝ) / l1 ^ 3) := by
        have hm := mul_le_mul hh_l1 c.hTmW_hi (Nat.cast_nonneg TmW) (by positivity)
        have hl12 : l1 ^ 10 * (l1 * l2) ≤ l1 ^ 12 := by
          have := mul_le_mul_of_nonneg_left c.hc2.hl2_le_l1 (pow_nonneg hl1_pos.le 11)
          linarith only [this, show l1 ^ 11 * l2 = l1 ^ 10 * (l1 * l2) by ring, show l1 ^ 11 * l1 = l1 ^ 12 by ring]
        have hm2 := mul_le_mul_of_nonneg_left (le_trans hl12 (hW_poly 12 (by decide))) (show 0 ≤ 10 ^ 16 * Cm by positivity)
        linarith only [hm, hm2, show 10 ^ 7 * l1 ^ 10 * (10 ^ 9 * Cm * l1 * l2) = 10 ^ 16 * Cm * (l1 ^ 10 * (l1 * l2)) by ring]
      have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hc2.hCm1
      have hT3m := mul_le_mul_of_nonneg_left hT3_le (show 0 ≤ 10 ^ 16 * Cm by positivity)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [ha, hb, hc, hd', hL_le_Tgt, hT3_le, hT_cm, hT3m, hCmT,
        show h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) =
          h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + h * (TmW : ℝ) by ring,
        show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring,
        show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring]
    have hP4c : ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 21 * Cm * Tgt := by
      have ha : (numBadTot : ℝ) + h + 1 ≤ 3 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB, hh_l1, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) ≤ 4 * 10 ^ 7 * l1 ^ 3 := by
        have h1 : (p.B2 : ℝ) + 1 ≤ 2 * l1 := by linarith only [c.hc2.hB2_hi, c.hc2.hl1]
        have h2 : (W : ℝ) + (L_fl : ℝ) ≤ 4010 * l1 := by linarith only [c.hW_hi, hlog_bd.2.2.2.2]
        have h3 := mul_le_mul (mul_le_mul h1 c.hW_hi (by positivity) (by positivity)) h2 (by positivity) (by positivity)
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
        linarith only [h3, hl3_nn, show 2 * l1 * (4000 * l1) * (4010 * l1) = 3208 * 10 ^ 4 * l1 ^ 3 by ring]
      have hnb := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 3 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (4 * 10 ^ 7 * l1 ^ 3) =
          1.2 * 10 ^ 18 * ((N : ℝ) / l1 ^ 137 + l1 ^ 13) := by field_simp [hl1_ne]; ring
      have h137 := hPow_to_3 137 (by decide)
      have h13 := hW_poly 13 (by decide)
      have hB1out : ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 16 * Cm * Tgt := by
        have h1' : (p.B1 : ℝ) * (numW1 : ℝ) ≤ 2 * 10 ^ 7 * (L : ℝ) * l2 ^ 2 / l1 := by
          have hm := mul_le_mul c.hc2.hB1_hi hnumW1 (Nat.cast_nonneg _) (by positivity)
          linarith only [hm, show 10000 * l2 ^ 2 * (2000 * (L : ℝ) / l1) = 2 * 10 ^ 7 * (L : ℝ) * l2 ^ 2 / l1 by ring]
        have h2' := mul_le_mul (add_le_add h1' c.hTmW_hi) hLout (Nat.cast_nonneg _) (by positivity)
        have hr' : (2 * 10 ^ 7 * (L : ℝ) * l2 ^ 2 / l1 + 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) =
            2 * 10 ^ 9 * ((L : ℝ) * (l2 ^ 3 * l3 / l1)) + 10 ^ 11 * Cm * (l1 * l2 ^ 2 * l3) := by ring
        have hc : (L : ℝ) * (l2 ^ 3 * l3 / l1) ≤ (L : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg L) (le_trans (div_le_div_of_nonneg_right (by
            have h4 := mul_le_mul_of_nonneg_left c.hc2.hl3_le_l2 (pow_nonneg hl2_pos.le 3)
            have h6 : l2 ^ 4 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide)
            linarith only [h4, h6, show l2 ^ 3 * l2 = l2 ^ 4 by ring]) hl1_pos.le) hl2_6_div_l1)
        have hd'' : l1 * l2 ^ 2 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
          have h4 : l1 * l2 ^ 2 * l3 ≤ l1 ^ 4 := by
            have ha' : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl2_le_l1, c.hc2.hl2]
            have hm := mul_le_mul (mul_le_mul_of_nonneg_left ha' hl1_pos.le) (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le (by positivity)
            linarith only [hm, show l1 * l1 ^ 2 * l1 = l1 ^ 4 by ring]
          exact le_trans h4 (hW_poly 4 (by decide))
        have hL_cm : (L : ℝ) ≤ Cm * Tgt := le_trans hL_le_Tgt (le_mul_of_one_le_left hTgt_nn c.hc2.hCm1)
        have hdm := mul_le_mul_of_nonneg_left (le_trans hd'' hT3_le) (show 0 ≤ 10 ^ 11 * Cm by positivity)
        have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
        linarith only [h2', hr', hc, hL_cm, hdm, hCmT,
          show 10 ^ 11 * Cm * Tgt = 10 ^ 11 * (Cm * Tgt) by ring,
          show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring]
      have hT_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * Tgt := le_trans hT3_le (le_mul_of_one_le_left hTgt_nn c.hc2.hCm1)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hnb, hrew, h137, h13, hB1out, hT_cm, hCmT,
        show ((numBadTot : ℝ) + h + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ))) =
          ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) by ring,
        show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring,
        show 10 ^ 21 * Cm * Tgt = 10 ^ 21 * (Cm * Tgt) by ring]
    have h4a := mul_le_mul_of_nonneg_left hinner (show 0 ≤ (p.B1 : ℝ) + 1 by positivity)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [h4a, hP4a, hP4b, hP4c, hCmT,
      show 3 * 10 ^ 21 * Cm * Tgt = 3 * 10 ^ 21 * (Cm * Tgt) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 21 * Cm * Tgt = 10 ^ 21 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  have hcast : (h3NearBT M cp X L yI e L2 W ρ1 ρ3 : ℝ) =
      (((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 +
        h * (((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
            (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) +
          ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ))) +
        ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ)) +
      (((p.B1 : ℝ) + 1) *
        ((cpJ cp : ℝ) * (((ρ1 : ℝ) + 1) * (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
            (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
            (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
          ((e : ℝ) + 2) * h * (TmW : ℝ)) +
        ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ))) +
      (((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ))) +
      (h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) +
        ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((p.B1 : ℝ) + 1) * (h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2 + (cc : ℝ)) +
          (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ))) +
        ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ)) := by
    unfold h3NearBT
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR2 : cpR2 cp = p.R2 := rfl
    have hcpPf2 : cpPf2 cp = p.irredF2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [h, numW1, cc, numW3, Nblk, chMax, L_N, L_rJ, L_hJ, L_hr, L_QJ, L_out, TmS1, TmW, numBadTot, L_fl]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR2, hcpPf2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 33 * Cm * Tgt
  have hT3m := mul_le_mul_of_nonneg_left hT3_le (show 0 ≤ 10 ^ 25 * Cm by positivity)
  have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
  linarith only [hG1, hG2, hG3, hG4, hT3m, hCmT,
    show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
    show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring,
    show 10 ^ 33 * Cm * Tgt = 10 ^ 33 * (Cm * Tgt) by ring]

set_option maxHeartbeats 1200000 in
/-- Master Theorem 1 bound on `h3NearBS` for any recursive node `(X, L)`. -/
lemma thm1_h3NearBS_le
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val)
    (yI : ℕ)
    (hNB : (h3NearNumBad (thm1NearConvParams (computeSieveParams N) L) X L yI
      (thm1NearE (computeSieveParams N)) (thm1NearL2 (computeSieveParams N) L) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (h3NearBS M (thm1NearConvParams p L) X L yI (thm1NearE p) (thm1NearL2 p L)
      (thm1WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 20 * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  set p := computeSieveParams N
  set cp := thm1NearConvParams p L
  set e := thm1NearE p; set L2 := thm1NearL2 p L; set W := thm1WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h : ℝ := ((2 ^ e : ℕ) : ℝ)
  set Stgt := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
  have hd := ctx_derived c.hc2; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, hh_pos,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, _, _, _, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  change 0 < h at hh_pos
  change (ρ3 : ℝ) + 1 ≤ 2 * (p.W3 : ℝ) / l1 ^ 12 at hrho3_1
  have hh1 : (1 : ℝ) ≤ h := by dsimp only [h]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ e)
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < (computeSieveParams N).K by have := c.hK4; omega)
  have hib := thm1_interval_conv_bounds c hinv; dsimp only at hib
  rcases hib with ⟨hL_4NK, hL_2N, _, hJn4n, _, _, _, hJ_near_hi, hL2_le_2L, h2eL2_le, _⟩
  have hB3_eq : cpB3 cp = thm1ConvB3 p := rfl
  have hTmS1_hi : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 20 * Cm * (cpJ cp : ℝ) * (thm1ConvB3 p : ℝ) * l1 ^ (1 - κ') := by
    rw [hB3_eq]; exact thm1_TmS1_le c Nat.one_le_two_pow hJn4n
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
  have hh_l1 : h ≤ 10 ^ 7 * l1 ^ 10 := by
    have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
    have h2e : h ≤ 8192 * (2 * l1) ^ 10 := c.hc2.h2e_hi
    linarith only [h2e, this, pow_nonneg hl1_pos.le 10]
  have hhW3_poly : h * (p.W3 : ℝ) * l1 ^ 20 ≤ Stgt := by
    have ha : h * (p.W3 : ℝ) * l1 ^ 20 ≤ 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul hh_l1 (le_trans c.hc2.hW3_N hN16) (Nat.cast_nonneg _) (by positivity)) (pow_nonneg hl1_pos.le 20)
      linarith only [this, show 10 ^ 7 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) * l1 ^ 20 = 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 by ring]
    have hrew : 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 = 10 ^ 7 * ((N : ℝ) / l1 ^ 120) := by field_simp [hl1_ne]
    have h120 : 10 ^ 7 * ((N : ℝ) / l1 ^ 120) ≤ (N : ℝ) / l1 ^ 3 := by
      have h7 : (10 ^ 7 : ℝ) ≤ l1 ^ 117 := le_trans (by norm_num : (10 ^ 7 : ℝ) ≤ (20000 : ℝ) ^ 117) (pow_le_pow_left₀ (by norm_num) c.hc2.hl1 117)
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hl1_pos 120) (pow_pos hl1_pos 3)]
      have hmul := mul_le_mul_of_nonneg_left h7 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hmul, show (N : ℝ) * l1 ^ 3 * l1 ^ 117 = (N : ℝ) * l1 ^ 120 by ring,
        show 10 ^ 7 * (N : ℝ) * l1 ^ 3 = (N : ℝ) * l1 ^ 3 * 10 ^ 7 by ring]
    linarith only [ha, hrew, h120, hN_div_l1_le]
  have hhJ_W3 : h * (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hJ_near_hi hW3_pos.le
    have h2 : (32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) * (p.W3 : ℝ) =
        32 * (L : ℝ) * (1 / (p.B2 : ℝ)) + 16 * h * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 32 * (L : ℝ) by positivity)
    linarith only [h1, h3, show 32 * (L : ℝ) * (50000 * l2 / l1) = 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 by ring]
  have hhQJ_le : h * (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ) := by
    have h1 : h * (p.Q : ℝ) * (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hhJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (2000 / l1) =
        3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 32000 * h * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 32000 * h * (p.W3 : ℝ) / l1 ≤ 16 * h * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hc2.hl1, mul_nonneg hh_pos.le hW3_pos.le]
    linarith only [h2, h3, h4]
  have hW_poly_S : ∀ k : ℕ, k ≤ 30 → l1 ^ k ≤ Stgt := fun k hk => by
    have h1 : l1 ^ k ≤ (N : ℝ) / l1 ^ 3 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 3)]
      have h2 : l1 ^ k * l1 ^ 3 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by omega)
      have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith only [h2, c.h150, hN4]
    linarith only [h1, hN_div_l1_le]
  have hS1 : h * (((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) + (p.Q : ℝ) * (cpJ cp : ℝ) + ((Nat.sqrt L2 : ℝ) + 3) + 1) * (W : ℝ) +
      h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 10 ^ 15 * Stgt := by
    have ha : h * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) ≤ 10 ^ 12 * Stgt := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hrho3_1 hh_pos.le) (mul_le_mul_of_nonneg_left c.hW_hi (Nat.cast_nonneg (cpJ cp))) (by positivity) (by positivity)
      have hrew : h * (2 * (p.W3 : ℝ) / l1 ^ 12) * ((cpJ cp : ℝ) * (4000 * l1)) = 8000 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 11 := by field_simp [hl1_ne]; ring
      have h2 := mul_le_mul_of_nonneg_left hhJ_W3 (show 0 ≤ 8000 / l1 ^ 11 by positivity)
      have hrew2 : 8000 / l1 ^ 11 * (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) =
          1.28 * 10 ^ 10 * ((L : ℝ) * l2 / l1 ^ 12) + 128000 * (h * (p.W3 : ℝ) / l1 ^ 11) := by field_simp [hl1_ne]; ring
      have h3 : (L : ℝ) * l2 / l1 ^ 12 ≤ 4 * Stgt := by
        have h12 : (L : ℝ) * l2 / l1 ^ 12 ≤ (L : ℝ) * l2 / l1 :=
          div_le_div_of_nonneg_left (by positivity) hl1_pos (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 12); simpa using this)
        linarith only [h12, hL_l2_l1_le]
      have h4 : h * (p.W3 : ℝ) / l1 ^ 11 ≤ Stgt := by
        have h4a : h * (p.W3 : ℝ) / l1 ^ 11 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
          rw [div_le_iff₀ (pow_pos hl1_pos 11)]
          have h31 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [c.hc2.hl1]) : (1 : ℝ) ≤ l1 ^ 31) (mul_nonneg hh_pos.le hW3_pos.le)
          linarith only [h31, show h * (p.W3 : ℝ) * l1 ^ 20 * l1 ^ 11 = h * (p.W3 : ℝ) * l1 ^ 31 by ring]
        linarith only [h4a, hhW3_poly]
      have hrew3 : h * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) = h * ((ρ3 : ℝ) + 1) * ((cpJ cp : ℝ) * (W : ℝ)) := by ring
      have hrew4 : 8000 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 11 = 8000 / l1 ^ 11 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) := by ring
      rw [hrew3]; linarith only [h1, hrew, hrew4, h2, hrew2, h3, h4, hS_nn]
    have hb : h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) ≤ 10 ^ 14 * Stgt := by
      have h1 := mul_le_mul hhQJ_le c.hW_hi (Nat.cast_nonneg _) (by positivity)
      have hrew : (3.2 * 10 ^ 9 * (L : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (4000 * l1) =
          1.28 * 10 ^ 13 * ((L : ℝ) * l2 / l1) + 64000 * (h * (p.W3 : ℝ) * l1) := by field_simp [hl1_ne]; ring
      have h3 : h * (p.W3 : ℝ) * l1 ≤ Stgt :=
        le_trans (mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 20); simpa using this) (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      linarith only [h1, hrew, hL_l2_l1_le, h3, hS_nn]
    have hc : h * ((Nat.sqrt L2 : ℝ) + 4) * (W : ℝ) ≤ 10 ^ 12 * Stgt := by
      have hsq : (Nat.sqrt L2 : ℝ) + 4 ≤ 6 * ((N : ℝ) / l1 ^ 150) := by
        have h1 := natSqrt_cast_le_realSqrt L2
        have h2 : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
          have : (L2 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hL2_le_2L
          linarith only [this, hL_2N]
        have h3 := Real.sqrt_le_sqrt h2
        have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
        linarith only [h1, h3, hN12, h1_div]
      have h1 := mul_le_mul (mul_le_mul hh_l1 hsq (by positivity) (by positivity)) c.hW_hi (Nat.cast_nonneg _) (by positivity)
      have hrew : 10 ^ 7 * l1 ^ 10 * (6 * ((N : ℝ) / l1 ^ 150)) * (4000 * l1) = 2.4 * 10 ^ 11 * ((N : ℝ) / l1 ^ 139) := by field_simp [hl1_ne]; ring
      have h139 : (N : ℝ) / l1 ^ 139 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 139))) hN_div_l1_le
      linarith only [h1, hrew, h139, hS_nn]
    have hd' : h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 10 ^ 5 * Stgt := by
      have h1 : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ (L2 : ℝ) / (2 * (p.W1 : ℝ)) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * (p.W1 : ℝ))]
        have hcast : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) * ((p.W1 + p.W1 : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast Nat.div_mul_le_self L2 (p.W1 + p.W1)
        push_cast at hcast; linarith only [hcast]
      have h2eL2 : h * (L2 : ℝ) ≤ 16 * (L : ℝ) := by
        have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * L : ℕ) : ℝ) := by exact_mod_cast h2eL2_le
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
      have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
      have h3 : h * ((L2 : ℝ) / (2 * (p.W1 : ℝ))) = (h * (L2 : ℝ)) / 2 * (1 / (p.W1 : ℝ)) := by ring
      rw [h3] at h2
      have h4 := mul_le_mul (show (h * (L2 : ℝ)) / 2 ≤ 8 * (L : ℝ) by linarith only [h2eL2]) hW1_inv (by positivity) (by positivity)
      linarith only [h2, h4, hL_div_l1_le, show 8 * (L : ℝ) * (2000 / l1) = 1.6 * 10 ^ 4 * ((L : ℝ) / l1) by ring, hS_nn]
    have hsplit : h * (((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) + (p.Q : ℝ) * (cpJ cp : ℝ) + ((Nat.sqrt L2 : ℝ) + 3) + 1) * (W : ℝ) =
        h * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) + h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) +
        h * ((Nat.sqrt L2 : ℝ) + 4) * (W : ℝ) := by ring
    rw [hsplit]; linarith only [ha, hb, hc, hd', hS_nn]
  have hS2 : ((ρ1 : ℝ) + 1) * (W : ℝ) + (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) +
      (cpJ cp : ℝ) * (p.B2 : ℝ) + (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) +
      (p.B1 : ℝ) * ((L / p.W1 : ℕ) : ℝ) + (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
      ((h3NearNumBad cp X L yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
      ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) ≤
      10 ^ 18 * Cm * Mp * Stgt := by
    have h1 : ((ρ1 : ℝ) + 1) * (W : ℝ) + (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) ≤ 10 ^ 10 * Stgt := by
      have ha : ((ρ1 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have hm := mul_le_mul (show (ρ1 : ℝ) + 1 ≤ 2 * l1 by linarith only [hrho1_le, c.hc2.hW1_hi, c.hc2.hl1]) c.hW_hi (by positivity) (by positivity)
        linarith only [hm, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hb : (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) ≤ 2 * 10 ^ 8 * l1 ^ 4 := by
        have hB1_l1 : (p.B1 : ℝ) ≤ 10000 * l1 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2_le_l1, c.hc2.hl2]
        have hB1_nat : (natEnc p.B1).length ≤ p.B1 := by rw [natEnc_length]; exact Nat.size_le.mpr Nat.lt_two_pow_self
        have hlen : ((natEnc p.B1).length : ℝ) + 1 ≤ 10001 * l1 ^ 2 := by
          have : ((natEnc p.B1).length : ℝ) ≤ (p.B1 : ℝ) := by exact_mod_cast hB1_nat
          nlinarith only [this, hB1_l1, c.hc2.hl1]
        have hm := mul_le_mul hB1_l1 hlen (by positivity) (by positivity)
        have hl4_nn : 0 ≤ l1 ^ 4 := pow_nonneg hl1_pos.le 4
        linarith only [hm, hl4_nn, show 10000 * l1 ^ 2 * (10001 * l1 ^ 2) = 1.0001 * 10 ^ 8 * l1 ^ 4 by ring]
      have hc : (p.R4 : ℝ) ≤ 1000 * l1 := by linarith only [c.hc2.hR4_hi, c.hc2.hl2_le_l1]
      linarith only [ha, hb, hc, hW_poly_S 1 (by decide), hW_poly_S 2 (by decide), hW_poly_S 4 (by decide), hS_nn,
        show l1 ^ 1 = l1 by ring]
    have h2 : (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) ≤ 10 ^ 9 * Cm * Mp * Stgt := by
      have ha : (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) ≤ 10 ^ 5 * Cm * Mp * h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 := by
        rw [hB3_eq]; exact c.hDyMulS_hi
      have hb : h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 ≤ 300 * (h * (p.W3 : ℝ) * l1 ^ 20) := by
        have h1' : (thm1ConvB3 p : ℝ) * l2 * l3 ≤ 300 * l1 ^ 3 := by
          have hl23 : l2 * l3 ≤ l1 ^ 2 := by rw [sq]; exact mul_le_mul c.hc2.hl2_le_l1 (le_trans c.hc2.hl3_le_l2 c.hc2.hl2_le_l1) hl3_pos.le hl1_pos.le
          have hm := mul_le_mul c.hB3_hi hl23 (by positivity) (by positivity)
          linarith only [hm, show (thm1ConvB3 p : ℝ) * (l2 * l3) = (thm1ConvB3 p : ℝ) * l2 * l3 by ring, show 300 * l1 * l1 ^ 2 = 300 * l1 ^ 3 by ring]
        have h2' := mul_le_mul (mul_le_mul_of_nonneg_left hQ_le_W3 hh_pos.le)
          (le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 20)) (by norm_num : (0 : ℝ) ≤ 300)))
          (by positivity) (by positivity)
        linarith only [h2', show h * (p.Q : ℝ) * ((thm1ConvB3 p : ℝ) * l2 * l3) = h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
          show h * (p.W3 : ℝ) * (300 * l1 ^ 20) = 300 * (h * (p.W3 : ℝ) * l1 ^ 20) by ring]
      have hm := mul_le_mul_of_nonneg_left (le_trans hb (mul_le_mul_of_nonneg_left hhW3_poly (by norm_num))) (show 0 ≤ 10 ^ 5 * Cm * Mp by positivity)
      have hCmS : 0 ≤ Cm * Mp * Stgt := by positivity
      linarith only [ha, hm, hCmS,
        show 10 ^ 5 * Cm * Mp * (h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3) = 10 ^ 5 * Cm * Mp * h * (p.Q : ℝ) * (thm1ConvB3 p : ℝ) * l2 * l3 by ring,
        show 10 ^ 5 * Cm * Mp * (300 * Stgt) = 3 * 10 ^ 7 * (Cm * Mp * Stgt) by ring,
        show 10 ^ 9 * Cm * Mp * Stgt = 10 ^ 9 * (Cm * Mp * Stgt) by ring]
    have h3 : (cpJ cp : ℝ) * (p.B2 : ℝ) + (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) +
        (p.B1 : ℝ) * ((L / p.W1 : ℕ) : ℝ) ≤ 10 ^ 8 * Stgt := by
      have ha : (cpJ cp : ℝ) * (p.B2 : ℝ) ≤ 100 * Stgt := by
        have h1' : (cpJ cp : ℝ) ≤ 32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 := by
          have := div_le_div_of_nonneg_right hJ_near_hi hh_pos.le
          have hr1 : h * (cpJ cp : ℝ) / h = (cpJ cp : ℝ) := mul_div_cancel_left₀ _ hh_pos.ne'
          have hr2 : (32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) / h =
              32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ) * h) + 16 := by field_simp [hh_pos.ne', hB2_ne, hW3_ne]
          have hd' : 32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ) * h) ≤ 32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hB2_pos hW3_pos)
              (by have := mul_le_mul_of_nonneg_left hh1 (mul_nonneg hB2_pos.le hW3_pos.le); linarith only [this])
          linarith only [this, hr1, hr2, hd']
        have hm := mul_le_mul_of_nonneg_right h1' hB2_pos.le
        have hr : (32 * (L : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16) * (p.B2 : ℝ) = 32 * (L : ℝ) / (p.W3 : ℝ) + 16 * (p.B2 : ℝ) := by field_simp [hB2_ne]
        have hL3 : 32 * (L : ℝ) / (p.W3 : ℝ) ≤ 64 * Stgt := by
          have hW3_3 : l1 ^ 3 ≤ (p.W3 : ℝ) := le_trans (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 3 ≤ 20)) hW3_20
          have hdiv := div_le_div₀ (by positivity) (show 32 * (L : ℝ) ≤ 64 * (N : ℝ) by linarith only [hL_2N]) (pow_pos hl1_pos 3) hW3_3
          linarith only [hdiv, hN_div_l1_le, show 64 * (N : ℝ) / l1 ^ 3 = 64 * ((N : ℝ) / l1 ^ 3) by ring]
        have hB2_S : (p.B2 : ℝ) ≤ Stgt := le_trans c.hc2.hB2_hi (by simpa using hW_poly_S 1 (by decide))
        linarith only [hm, hr, hL3, hB2_S, hS_nn]
      have hb : (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 10 ^ 5 * Stgt := by
        have h1' : (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 4 * (L : ℝ) / (p.W3 : ℝ) := by
          rw [le_div_iff₀ hW3_pos]
          have hcast : (((L2 + L2) / p.W3 : ℕ) : ℝ) * (p.W3 : ℝ) ≤ ((L2 + L2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (L2 + L2) p.W3
          have hL2_R : (L2 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hL2_le_2L
          push_cast at hcast; linarith only [hcast, hL2_R]
        have hm := mul_le_mul_of_nonneg_left h1' hQ_pos.le
        have hr : (p.Q : ℝ) * (4 * (L : ℝ) / (p.W3 : ℝ)) = 4 * (L : ℝ) * (1 / (p.W1 : ℝ)) := by rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
        have hm2 := mul_le_mul_of_nonneg_left hW1_inv (show 0 ≤ 4 * (L : ℝ) by positivity)
        linarith only [hm, hr, hm2, hL_div_l1_le, show 4 * (L : ℝ) * (2000 / l1) = 8000 * ((L : ℝ) / l1) by ring, hS_nn]
      have hc : (p.B1 : ℝ) * ((L / p.W1 : ℕ) : ℝ) ≤ 8 * 10 ^ 7 * Stgt := by
        have hnum : ((L / p.W1 : ℕ) : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
          have h1' : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
          have h2' := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
          linarith only [h1', h2', show (L : ℝ) * (1 / (p.W1 : ℝ)) = (L : ℝ) / (p.W1 : ℝ) by ring,
            show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
        have hm := mul_le_mul c.hc2.hB1_hi hnum (Nat.cast_nonneg _) (by positivity)
        linarith only [hm, hL_l2sq_l1_le, show 10000 * l2 ^ 2 * (2000 * (L : ℝ) / l1) = 2 * 10 ^ 7 * ((L : ℝ) * l2 ^ 2 / l1) by ring, hS_nn]
      linarith only [ha, hb, hc, hS_nn]
    have h4 : ((h3NearNumBad cp X L yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 16 * Stgt := by
      have ha : (h3NearNumBad cp X L yI e L2 : ℝ) + h + 1 ≤ 3 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB, hh_l1, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have hm := mul_le_mul (show (p.B2 : ℝ) + 1 ≤ 2 * l1 by linarith only [c.hc2.hB2_hi, c.hc2.hl1]) c.hW_hi (by positivity) (by positivity)
        linarith only [hm, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hr : 3 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (8000 * l1 ^ 2) = 2.4 * 10 ^ 14 * ((N : ℝ) / l1 ^ 138 + l1 ^ 12) := by field_simp [hl1_ne]; ring
      have h138 : (N : ℝ) / l1 ^ 138 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
      have h12 := hW_poly_S 12 (by decide)
      linarith only [hc, hr, h138, h12, hS_nn,
        show ((h3NearNumBad cp X L yI e L2 : ℝ) + h + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ)) =
          ((h3NearNumBad cp X L yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) by ring]
    have h5 : ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) ≤
        10 ^ 12 * Cm * Mp * Stgt := by
      have ha : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 10 ^ 11 * Cm * Stgt := by
        have h1' : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hc2.hl1]) (by linarith only [c.hc2.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have h2' : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) h1' (Real.rpow_nonneg hl1_pos.le _) (by positivity)
          linarith only [hTmS1_hi, hm, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
        have hJ_le : (cpJ cp : ℝ) * l1 ^ 2 ≤ 4 * 10 ^ 6 * Stgt := by
          have hJ' : (cpJ cp : ℝ) ≤ 1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 ^ 21 + 16 := by
            have h1'' : (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) := by field_simp [hh_pos.ne', hW3_ne]
            rw [h1'']
            have h2'' := div_le_div_of_nonneg_right hhJ_W3 (mul_nonneg hh_pos.le hW3_pos.le)
            have hr'' : (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) =
                1.6 * 10 ^ 6 * (L : ℝ) * l2 / (l1 * h * (p.W3 : ℝ)) + 16 := by field_simp [hl1_ne, hh_pos.ne', hW3_ne]
            have hden : l1 ^ 21 ≤ l1 * h * (p.W3 : ℝ) := by
              have := mul_le_mul (mul_le_mul_of_nonneg_left hh1 hl1_pos.le) hW3_20 (pow_nonneg hl1_pos.le 20) (by positivity)
              linarith only [this, show l1 * 1 * l1 ^ 20 = l1 ^ 21 by ring]
            have hd'' := div_le_div_of_nonneg_left (show 0 ≤ 1.6 * 10 ^ 6 * (L : ℝ) * l2 by positivity) (pow_pos hl1_pos 21) hden
            linarith only [h2'', hr'', hd'']
          have hm := mul_le_mul_of_nonneg_right hJ' (sq_nonneg l1)
          have hr : (1.6 * 10 ^ 6 * (L : ℝ) * l2 / l1 ^ 21 + 16) * l1 ^ 2 = 1.6 * 10 ^ 6 * ((L : ℝ) * l2) / l1 ^ 19 + 16 * l1 ^ 2 := by field_simp [hl1_ne]
          have h19 : 1.6 * 10 ^ 6 * ((L : ℝ) * l2) / l1 ^ 19 ≤ 3.2 * 10 ^ 6 * Stgt := by
            have hLl2 := mul_le_mul hL_2N c.hc2.hl2_le_l1 hl2_pos.le (mul_nonneg (by norm_num) hN_pos.le)
            have hm' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLl2 (by norm_num : (0 : ℝ) ≤ 1.6 * 10 ^ 6)) (pow_nonneg hl1_pos.le 19)
            have hr' : 1.6 * 10 ^ 6 * (2 * (N : ℝ) * l1) / l1 ^ 19 = 3.2 * 10 ^ 6 * ((N : ℝ) / l1 ^ 18) := by field_simp [hl1_ne]; ring
            have h18 : (N : ℝ) / l1 ^ 18 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
            linarith only [hm', hr', h18]
          linarith only [hm, hr, h19, hW_poly_S 2 (by decide), hS_nn]
        have hm := mul_le_mul_of_nonneg_left hJ_le (show 0 ≤ 6000 * Cm by positivity)
        have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
        linarith only [h2', hm, hCmS,
          show 6000 * Cm * ((cpJ cp : ℝ) * l1 ^ 2) = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring,
          show 6000 * Cm * (4 * 10 ^ 6 * Stgt) = 2.4 * 10 ^ 10 * (Cm * Stgt) by ring,
          show 10 ^ 11 * Cm * Stgt = 10 ^ 11 * (Cm * Stgt) by ring]
      have hb : (mulTimeBound M (6000 * W) : ℝ) ≤ 10 ^ 9 * Cm * Stgt := by
        have hl12 : l1 * l2 ≤ Stgt := le_trans (by nlinarith only [c.hc2.hl2_le_l1, hl1_pos] : l1 * l2 ≤ l1 ^ 2) (hW_poly_S 2 (by decide))
        have hm := mul_le_mul_of_nonneg_left hl12 (show 0 ≤ 10 ^ 9 * Cm by positivity)
        linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
      have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
      have hc := mul_le_mul (show (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ) ≤ 2 * 10 ^ 11 * Cm * Stgt by linarith only [ha, hb, hCmS]) c.hc2.hMp_ge (Nat.cast_nonneg _) (by positivity)
      have hCMpS : 0 ≤ Cm * Mp * Stgt := by positivity
      linarith only [hc, hCMpS, show 2 * 10 ^ 11 * Cm * Stgt * Mp = 2 * 10 ^ 11 * (Cm * Mp * Stgt) by ring,
        show 10 ^ 12 * Cm * Mp * Stgt = 10 ^ 12 * (Cm * Mp * Stgt) by ring]
    have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hc2.hCm1, c.hc2.hMp1]
    have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hS_nn hCM
    have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
    linarith only [h1, h2, h3, h4, h5, hS_cm, hCmS,
      show 10 ^ 9 * Cm * Mp * Stgt = 10 ^ 9 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 12 * Cm * Mp * Stgt = 10 ^ 12 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 18 * Cm * Mp * Stgt = 10 ^ 18 * (Cm * Mp * Stgt) by ring]
  have hcast : (h3NearBS M cp X L yI e L2 W ρ1 ρ3 : ℝ) =
      (h * (((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) + (p.Q : ℝ) * (cpJ cp : ℝ) + ((Nat.sqrt L2 : ℝ) + 3) + 1) * (W : ℝ) +
        h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ)) +
      (((ρ1 : ℝ) + 1) * (W : ℝ) + (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) +
        (cpJ cp : ℝ) * (p.B2 : ℝ) + (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) +
        (p.B1 : ℝ) * ((L / p.W1 : ℕ) : ℝ) + (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
        ((h3NearNumBad cp X L yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
        ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ)) := by
    unfold h3NearBS
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [h]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 20 * Cm * Mp * Stgt
  have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hc2.hCm1, c.hc2.hMp1]
  have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hS_nn hCM
  have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
  linarith only [hS1, hS2, hS_cm, hCmS,
    show 10 ^ 18 * Cm * Mp * Stgt = 10 ^ 18 * (Cm * Mp * Stgt) by ring,
    show 10 ^ 20 * Cm * Mp * Stgt = 10 ^ 20 * (Cm * Mp * Stgt) by ring]

/-! ## Section 2: Master Per-Node `evalIntervalBT` / `evalIntervalBS` & `tmEvalCompressedInterval` Bounds -/

set_option maxHeartbeats 6000000 in
/-- Master Theorem 1 per-node bound on `evalIntervalBT` and `evalIntervalBS` for every recursive
node `(X, L)` satisfying `RecInv`. -/
lemma thm1_evalInterval_bt_bs_le
    {M N Cm Mp κ'} (c : Thm1ConvCtx M N Cm Mp κ')
    {s d X L M_val : ℕ} (hinv : RecInv (computeSieveParams N) s d X L M_val) :
    let p := computeSieveParams N
    let cp := thm1OuterConvParams p L
    let cpNear := thm1NearConvParams p L
    let e := thm1NearE p
    let L2 := thm1NearL2 p L
    let W := thm1WorkW p
    let ρ1 := PrimeMTM.rho p.W1
    let ρ3 := PrimeMTM.rho p.W3
    let hp := genHigherPowerTriples (thm1NPrime p)
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hp : ℝ) ≤
      10 ^ 34 * Cm * ((L : ℝ) + (N : ℝ) / l1 ^ 3) ∧
    (evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hp : ℝ) ≤
      10 ^ 22 * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  set p := computeSieveParams N
  set cp := thm1OuterConvParams p L; set cpNear := thm1NearConvParams p L
  set e := thm1NearE p; set L2 := thm1NearL2 p L; set W := thm1WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set hp := genHigherPowerTriples (thm1NPrime p)
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  set Tgt := (L : ℝ) + (N : ℝ) / l1 ^ 3
  set Stgt := (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2
  have hd := ctx_derived c.hc2; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, _, hW1_pos, _, _, _, _,
    _, _, hW1_inv, _, hN12, _, h1_div, hl1_k, _, _, _, _⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hc2.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hc2.hMp1]
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := by exact_mod_cast (show 0 < (computeSieveParams N).K by have := c.hK4; omega)
  have hK_le_l1 : (p.K : ℝ) ≤ l1 := by
    have h7 : (1 : ℝ) ≤ 7 * l2 ^ 6 := by
      have : (1 : ℝ) ≤ l2 ^ 6 := one_le_pow₀ (by linarith only [c.hc2.hl2]); linarith only [this]
    exact le_trans c.hK_hi (div_le_self hl1_pos.le h7)
  have hib := thm1_interval_conv_bounds c hinv; dsimp only at hib
  rcases hib with ⟨hL_4NK, hL_2N, _, _, _, _, _, _, _, _, hL2_hi⟩
  have hTgt_nn : 0 ≤ Tgt := by positivity
  have hStgt_nn : 0 ≤ Stgt := by positivity
  have hL_le_Tgt : (L : ℝ) ≤ Tgt := by
    have h0 : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    dsimp only [Tgt]; linarith only [h0]
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have h0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    dsimp only [Tgt]; linarith only [h0]
  have hN_div_l1_le : (N : ℝ) / l1 ^ 3 ≤ Stgt := by
    have h1 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 ^ 2 :=
      div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hl1_pos) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
    have h2 : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) := by positivity
    linarith only [h1, h2]
  have hNB_real : (evalIntervalNumBad cp cpNear X L e L2 : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
    have hL_lo : p.L0 ≤ L * p.K := hinv.hL_ge_L0_div_K
    have hL_le2 : L ≤ 2 * p.L0 :=
      le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos))
        (hinv.hL_le_two_L0 (show 1 ≤ (computeSieveParams N).K by have := c.hK4; omega))
    have hPrec := thm1FastGuard_implies_evalPrec N c.hguard hinv.hU_X hinv.hU_L hinv.hL_ge_U
      hL_lo hL_le2 hinv.hXL_le_n' hinv.hX_lt_KL
    have hNB_nat := evalIntervalNumBad_le_witnesses cp cpNear X L e L2 (thm1NPrime p) _ _ _ hPrec
    have hcast : (evalIntervalNumBad cp cpNear X L e L2 : ℝ) ≤
        (20 + 8 * ((2 ^ e : ℕ) : ℝ)) * (((Finset.Icc 1 (2 * thm1NPrime p)).filter
          (fun m => 2 ^ p.R4 ≤ p.W1 * PrimeMTM.tau m)).card : ℝ) + 2 * ((2 ^ e : ℕ) : ℝ) + 1 := by
      have h := Nat.cast_le (α := ℝ).mpr hNB_nat
      have hR4 : cpR4 cp = p.R4 := rfl
      have hW1 : cpW1 cp = p.W1 := rfl
      rw [hR4, hW1] at h
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
    have hh_l1 : ((2 ^ e : ℕ) : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
      have h2e : ((2 ^ e : ℕ) : ℝ) ≤ 8192 * (2 * l1) ^ 10 := c.hc2.h2e_hi
      have hrew : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
      linarith only [h2e, hrew, pow_nonneg hl1_pos.le 10]
    have h1 : 20 + 8 * ((2 ^ e : ℕ) : ℝ) ≤ 10 ^ 8 * l1 ^ 10 := by
      have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
      linarith only [hh_l1, h1l]
    have h2 := mul_le_mul h1 c.hWset_hi (Nat.cast_nonneg _) (by positivity)
    have hrew : 10 ^ 8 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) = 10 ^ 8 * ((N : ℝ) / l1 ^ 140) := by field_simp [hl1_ne]
    have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
    have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
    linarith only [hcast, h2, hrew, hh_l1, h1l, hN140]
  have hNB_sub :
      (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0 : ℕ) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0 : ℕ) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0 : ℕ) ≤ evalIntervalNumBad cp cpNear X L e L2 ∧
      h3NearNumBad cpNear X L ((if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L) e L2 ≤ evalIntervalNumBad cp cpNear X L e L2 := by
    unfold evalIntervalNumBad; dsimp only
    generalize (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 4 X L) else 0) = a1
    generalize mcNumBad cp ((X / L) * L) (h12BoundaryPair 4 X L) = a2
    generalize (if L ≤ X then mcNumBad cp (X - L) (h12InteriorPairs 2 X L) else 0) = a3
    generalize mcNumBad cp ((X / L) * L) (h12BoundaryPair 2 X L) = a4
    generalize (if 2 * L ≤ 2 * X then mcNumBad cp (X - L / 2) (h3OffDiagPairs X L) else 0) = a5
    generalize h3NearNumBad cpNear X L ((if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L) e L2 = a6
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hpairs := thm1_outerPairs_size_bounds c hinv; dsimp only at hpairs
  have hZ_T : (0 : ℝ) ≤ 10 ^ 33 * Cm * Tgt := by positivity
  have hZ_S : (0 : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by positivity
  have hM1T : ((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 33 * Cm * Tgt := by
    split_ifs with hLX
    · have h := hNB_sub.1; simp only [hLX, ↓reduceIte] at h
      exact thm1_mcTimeBudget_le c hinv (X - L) (h12InteriorPairs 4 X L) hpairs.1 hpairs.2.1 (le_trans (Nat.cast_le.mpr h) hNB_real)
    · simp only [Nat.cast_zero]; exact hZ_T
  have hM1S : ((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by
    split_ifs with hLX
    · have h := hNB_sub.1; simp only [hLX, ↓reduceIte] at h
      exact thm1_mcSpaceBudget_le c hinv (X - L) (h12InteriorPairs 4 X L) hpairs.1 hpairs.2.1 (le_trans (Nat.cast_le.mpr h) hNB_real)
    · simp only [Nat.cast_zero]; exact hZ_S
  have hM2T := thm1_mcTimeBudget_le c hinv ((X / L) * L) (h12BoundaryPair 4 X L) hpairs.2.2.1 hpairs.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.1) hNB_real)
  have hM2S := thm1_mcSpaceBudget_le c hinv ((X / L) * L) (h12BoundaryPair 4 X L) hpairs.2.2.1 hpairs.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.1) hNB_real)
  have hM3T : ((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 33 * Cm * Tgt := by
    split_ifs with hLX
    · have h := hNB_sub.2.2.1; simp only [hLX, ↓reduceIte] at h
      exact thm1_mcTimeBudget_le c hinv (X - L) (h12InteriorPairs 2 X L) hpairs.2.2.2.2.1 hpairs.2.2.2.2.2.1 (le_trans (Nat.cast_le.mpr h) hNB_real)
    · simp only [Nat.cast_zero]; exact hZ_T
  have hM3S : ((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by
    split_ifs with hLX
    · have h := hNB_sub.2.2.1; simp only [hLX, ↓reduceIte] at h
      exact thm1_mcSpaceBudget_le c hinv (X - L) (h12InteriorPairs 2 X L) hpairs.2.2.2.2.1 hpairs.2.2.2.2.2.1 (le_trans (Nat.cast_le.mpr h) hNB_real)
    · simp only [Nat.cast_zero]; exact hZ_S
  have hM4T := thm1_mcTimeBudget_le c hinv ((X / L) * L) (h12BoundaryPair 2 X L) hpairs.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.1) hNB_real)
  have hM4S := thm1_mcSpaceBudget_le c hinv ((X / L) * L) (h12BoundaryPair 2 X L) hpairs.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.1
    (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.1) hNB_real)
  have hM5T : ((if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 33 * Cm * Tgt := by
    split_ifs with h2LX
    · have h := hNB_sub.2.2.2.2.1; simp only [h2LX, ↓reduceIte] at h
      exact thm1_mcTimeBudget_le c hinv (X - L / 2) (h3OffDiagPairs X L) hpairs.2.2.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.2.2 (le_trans (Nat.cast_le.mpr h) hNB_real)
    · simp only [Nat.cast_zero]; exact hZ_T
  have hM5S : ((if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) ≤ 10 ^ 20 * Cm * Mp * Stgt := by
    split_ifs with h2LX
    · have h := hNB_sub.2.2.2.2.1; simp only [h2LX, ↓reduceIte] at h
      exact thm1_mcSpaceBudget_le c hinv (X - L / 2) (h3OffDiagPairs X L) hpairs.2.2.2.2.2.2.2.2.1 hpairs.2.2.2.2.2.2.2.2.2 (le_trans (Nat.cast_le.mpr h) hNB_real)
    · simp only [Nat.cast_zero]; exact hZ_S
  set yI := (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L
  have hM6T := thm1_h3NearBT_le c hinv yI (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.2.2) hNB_real)
  have hM6S := thm1_h3NearBS_le c hinv yI (le_trans (Nat.cast_le.mpr hNB_sub.2.2.2.2.2) hNB_real)
  -- Remaining outer glue terms of `evalIntervalBT` and `evalIntervalBS`:
  set numW1 := L / p.W1
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set h := 2 ^ e
  set S12 := Nat.sqrt (X + L) + X / L + 1
  set S3 := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  set D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
  set Pdiag := 32 * D + 1; set Php := hp.length + 1
  set numBad := evalIntervalNumBad cp cpNear X L e L2
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2]
  have hnumW1 : (numW1 : ℝ) ≤ 2000 * (L : ℝ) / l1 := by
    have h1 : (numW1 : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self L p.W1
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg L)
    linarith only [h1, h2, show (L : ℝ) * (1 / (p.W1 : ℝ)) = (L : ℝ) / (p.W1 : ℝ) by ring,
      show (L : ℝ) * (2000 / l1) = 2000 * (L : ℝ) / l1 by ring]
  have hl1_poly : ∀ k : ℕ, k ≤ 30 → l1 ^ k ≤ (N : ℝ) / l1 ^ 3 := fun k hk => by
    rw [le_div_iff₀ (pow_pos hl1_pos 3)]
    have h1 : l1 ^ k * l1 ^ 3 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by omega)
    have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    linarith only [h1, c.h150, hN4]
  have hInit_TB : (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) ≤ 10 ^ 10 * Tgt ∧
      (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) ≤ 10 ^ 10 * Stgt := by
    have h1 : (numW1 : ℝ) * ((p.B1 : ℝ) + 1) ≤ 3 * 10 ^ 7 * ((L : ℝ) * l2 ^ 2 / l1) := by
      have hm := mul_le_mul hnumW1 hB11 (by positivity) (by positivity)
      have hnn : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
      linarith only [hm, hnn, show 2000 * (L : ℝ) / l1 * (10001 * l2 ^ 2) = 20002000 * ((L : ℝ) * l2 ^ 2 / l1) by ring]
    have h2 : ((p.B1 : ℝ) + 1) * (1 + (W : ℝ)) ≤ 10 ^ 8 * l1 ^ 3 := by
      have ha : (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 := by nlinarith only [hB11, c.hc2.hl2_le_l1, c.hc2.hl2]
      have hb : 1 + (W : ℝ) ≤ 4001 * l1 := by linarith only [c.hW_hi, c.hc2.hl1]
      have hm := mul_le_mul ha hb (by positivity) (by positivity)
      have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
      linarith only [hm, hl3_nn, show 10001 * l1 ^ 2 * (4001 * l1) = 40014001 * l1 ^ 3 by ring]
    have h3 := hl1_poly 3 (by decide)
    have hT : (L : ℝ) * l2 ^ 2 / l1 ≤ Tgt := by
      have hle1 : l2 ^ 2 / l1 ≤ 1 := by
        have h26 : l2 ^ 2 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hc2.hl2]) (by decide)
        have hdiv := div_le_div_of_nonneg_right h26 hl1_pos.le
        have h6 := le_trans (div_le_div_of_nonneg_left (pow_nonneg hl2_pos.le 6) (Real.rpow_pos_of_pos hl1_pos _) hl1_k)
          ((div_le_one (Real.rpow_pos_of_pos hl1_pos _)).mpr c.hl2_6_le_k)
        linarith only [hdiv, h6]
      have hm := mul_le_of_le_one_right (Nat.cast_nonneg L) hle1
      linarith only [hm, hL_le_Tgt, show (L : ℝ) * (l2 ^ 2 / l1) = (L : ℝ) * l2 ^ 2 / l1 by ring]
    have hS : (L : ℝ) * l2 ^ 2 / l1 ≤ 4 * Stgt := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL_4NK (sq_nonneg l2)) hl1_pos.le
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 2 := by positivity
      linarith only [hm, hnn, show 4 * (N : ℝ) / (p.K : ℝ) * l2 ^ 2 / l1 = 4 * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1)) by ring]
    have hrew : ((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ) =
        (numW1 : ℝ) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (1 + (W : ℝ)) := by ring
    rw [hrew]
    exact ⟨by linarith only [h1, h2, h3, hT, hT3_le, hTgt_nn], by linarith only [h1, h2, h3, hS, hN_div_l1_le, hStgt_nn]⟩
  have hS12_S3 : (S12 : ℝ) ≤ 10 * ((N : ℝ) / l1 ^ 150) ∧ (S3 : ℝ) ≤ 10 * ((N : ℝ) / l1 ^ 150) ∧
      ((X / L : ℕ) : ℝ) + 1 ≤ 2 * l1 ∧ (jLimit : ℝ) + 1 ≤ 3 * l1 := by
    have hL_pos : 0 < L := lt_of_lt_of_le ((thm1FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinv.hL_ge_U
    have hXL_div : X / L < p.K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hinv.hX_lt_KL)
    have h2XL_div : (2 * X) / L < 2 * p.K :=
      Nat.div_lt_of_lt_mul (by
        have h1 := hinv.hX_lt_KL
        have h2 : L * (2 * p.K) = 2 * (p.K * L) := by ring
        omega)
    have hj_le : jLimit ≤ 2 * p.K := by dsimp only [jLimit]; split_ifs <;> omega
    have hXL_R : ((X / L : ℕ) : ℝ) ≤ l1 := le_trans (by exact_mod_cast le_of_lt hXL_div) hK_le_l1
    have hj_R : (jLimit : ℝ) ≤ 2 * l1 := by
      have : (jLimit : ℝ) ≤ 2 * (p.K : ℝ) := by exact_mod_cast hj_le
      linarith only [this, hK_le_l1]
    have hsq1 : (Nat.sqrt (X + L) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt (X + L)
      have h2 : ((X + L : ℕ) : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hinv.hXL_le_n') c.hn'_hi
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h3
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hm := mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2))
      linarith only [h1, h3, hm]
    have hsq2 : (Nat.sqrt (2 * X + 2 * L) : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := natSqrt_cast_le_realSqrt (2 * X + 2 * L)
      have h2 : ((2 * X + 2 * L : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        have : 2 * X + 2 * L ≤ 2 * thm1NPrime p := by have := hinv.hXL_le_n'; omega
        have : ((2 * X + 2 * L : ℕ) : ℝ) ≤ 2 * (thm1NPrime p : ℝ) := by exact_mod_cast this
        linarith only [this, c.hn'_hi]
      have h3 := Real.sqrt_le_sqrt h2
      have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
      linarith only [h1, h3]
    have hl1_div : l1 ≤ (N : ℝ) / l1 ^ 150 := by
      rw [le_div_iff₀ (pow_pos hl1_pos 150)]
      have ha : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := le_trans (by have := pow_le_pow_right₀ (by linarith only [c.hc2.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 150); simpa using this) c.h150
      have h1 := mul_le_mul ha c.h150 (pow_nonneg hl1_pos.le 150) (Real.rpow_nonneg hN_pos.le _)
      rw [← Real.rpow_add hN_pos] at h1
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
      rw [Real.rpow_one] at h2; linarith only [h1, h2]
    refine ⟨?_, ?_, by linarith only [hXL_R, c.hc2.hl1], by linarith only [hj_R, c.hc2.hl1]⟩
    · dsimp only [S12]; push_cast; linarith only [hsq1, hXL_R, hN12, hl1_div, h1_div]
    · dsimp only [S3]; push_cast; linarith only [hsq2, hj_R, hN12, hl1_div, h1_div]
  have hD_9 : (D : ℝ) ≤ 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 9) := by
    have hlogh : ((Nat.log 2 (h + 1) : ℕ) : ℝ) + 2 ≤ 42 * l2 := by
      have h1 : Nat.log 2 (2 ^ e + 1) ≤ e + 1 := by
        have hlt : 2 ^ e + 1 < 2 ^ (e + 2) := by
          have : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
          have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega
        exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hlt)
      have hcast : ((Nat.log 2 (2 ^ e + 1) : ℕ) : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast h1
      have he_hi : (e : ℝ) ≤ 40 * l2 := c.hc2.he_hi
      dsimp only [h]; linarith only [hcast, he_hi, c.hc2.hl2]
    have hL2_s : (L2 : ℝ) ≤ 2.1 * 10 ^ 4 * ((N : ℝ) / l1 ^ 10) := by
      have h2e_lo : (l1 / 2) ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := c.hc2.h2e_lo
      have h1 : 8 * (L : ℝ) / ((2 ^ e : ℕ) : ℝ) ≤ 16 * 1024 * ((N : ℝ) / l1 ^ 10) := by
        have ha := div_le_div₀ (by positivity) (show 8 * (L : ℝ) ≤ 16 * (N : ℝ) by linarith only [hL_2N]) (pow_pos (by linarith only [c.hc2.hl1] : 0 < l1 / 2) 10) h2e_lo
        have hr : 16 * (N : ℝ) / (l1 / 2) ^ 10 = 16 * 1024 * ((N : ℝ) / l1 ^ 10) := by field_simp [hl1_ne]; ring
        linarith only [ha, hr]
      have h2 : 4 * (p.B2 : ℝ) * (p.W3 : ℝ) ≤ 4 * ((N : ℝ) / l1 ^ 10) := by
        have hm := mul_le_mul c.hc2.hB2_hi c.hc2.hW3_N (Nat.cast_nonneg _) hl1_pos.le
        have h16 : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) / l1 ^ 11 :=
          le_trans (le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)) hN12)
            (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 11) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide : 11 ≤ 150)))
        have hm2 := mul_le_mul_of_nonneg_left h16 (show 0 ≤ 4 * l1 by positivity)
        have hr : 4 * l1 * ((N : ℝ) / l1 ^ 11) = 4 * ((N : ℝ) / l1 ^ 10) := by field_simp [hl1_ne]
        linarith only [hm, hm2, hr, show 4 * ((p.B2 : ℝ) * (p.W3 : ℝ)) = 4 * (p.B2 : ℝ) * (p.W3 : ℝ) by ring,
          show 4 * (l1 * (N : ℝ) ^ ((1 : ℝ) / 16)) = 4 * l1 * (N : ℝ) ^ ((1 : ℝ) / 16) by ring]
      have hnn : 0 ≤ (N : ℝ) / l1 ^ 10 := by positivity
      linarith only [hL2_hi, h1, h2, hnn]
    have hm := mul_le_mul hL2_s hlogh (by positivity) (by positivity)
    have hrew : 2.1 * 10 ^ 4 * ((N : ℝ) / l1 ^ 10) * (42 * l2) = 8.82 * 10 ^ 5 * ((N : ℝ) * l2 / l1 ^ 10) := by ring
    have hl2_l1 : (N : ℝ) * l2 / l1 ^ 10 ≤ (N : ℝ) / l1 ^ 9 := by
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c.hc2.hl2_le_l1 hN_pos.le) (pow_nonneg hl1_pos.le 10)
      have hr : (N : ℝ) * l1 / l1 ^ 10 = (N : ℝ) / l1 ^ 9 := by field_simp [hl1_ne]
      linarith only [h1, hr]
    have hh_tiny : (h : ℝ) + 1 ≤ 2 * 10 ^ 7 * ((N : ℝ) / l1 ^ 9) := by
      have h2e : (h : ℝ) ≤ 10 ^ 7 * l1 ^ 10 := by
        have h2e' : (h : ℝ) ≤ 8192 * (2 * l1) ^ 10 := c.hc2.h2e_hi
        have hr : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
        linarith only [h2e', hr, pow_nonneg hl1_pos.le 10]
      have h10 : l1 ^ 10 ≤ (N : ℝ) / l1 ^ 9 := by
        rw [le_div_iff₀ (pow_pos hl1_pos 9)]
        have h19 : l1 ^ 10 * l1 ^ 9 ≤ l1 ^ 150 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hc2.hN; omega)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [h19, c.h150, hN4]
      have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
      linarith only [h2e, h10, h1l]
    have hnn : 0 ≤ (N : ℝ) / l1 ^ 9 := by positivity
    have hD_eq : (D : ℝ) = (L2 : ℝ) * (((Nat.log 2 (h + 1) : ℕ) : ℝ) + 2) + ((h : ℝ) + 1) := by dsimp only [D]; push_cast; ring
    rw [hD_eq]; linarith only [hm, hrew, hl2_l1, hh_tiny, hnn]
  -- Wait: for `hRest_T`, `Pdiag * ((B1 + 1) * W^3) ≈ (N / l1^9) * l2^2 * l1^3 = N * l2^2 / l1^6 ≤ N / l1^4 ≤ N / l1^3`!
  -- Let's bound `hRest_T` and `hRest_S` cleanly!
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
  have hW3 : (W : ℝ) ^ 3 ≤ 6.4 * 10 ^ 10 * l1 ^ 3 := by
    have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
    have h3 := mul_le_mul hW2 c.hW_hi (Nat.cast_nonneg W) (by positivity)
    linarith only [h3, show (W : ℝ) ^ 2 * (W : ℝ) = (W : ℝ) ^ 3 by ring, show 16 * 10 ^ 6 * l1 ^ 2 * (4000 * l1) = 6.4 * 10 ^ 10 * l1 ^ 3 by ring]
  have hM8 : (mulTimeBound M (8 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 :=
    le_trans (Nat.cast_le.mpr (mulTimeBound_mono M (by omega : 8 * W ≤ 6000 * W))) c.hTmW_hi
  have hM4 : (mulTimeBound M (4 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 :=
    le_trans (Nat.cast_le.mpr (mulTimeBound_mono M (by omega : 4 * W ≤ 6000 * W))) c.hTmW_hi
  have hM8W : (mulTimeBound M (8 * W) : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 2 := by
    have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left c.hc2.hl2_le_l1 (show 0 ≤ 10 ^ 9 * Cm * l1 by positivity)
      linarith only [hm, show 10 ^ 9 * Cm * l1 * l1 = 10 ^ 9 * Cm * l1 ^ 2 by ring]
    have h2 : 4000 * l1 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hc2.hCm1, c.hc2.hl1]
    linarith only [hM8, c.hW_hi, h1, h2]
  have hM4W : (mulTimeBound M (4 * W) : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 2 := by
    have h1 : (mulTimeBound M (4 * W) : ℝ) ≤ (mulTimeBound M (8 * W) : ℝ) := by exact_mod_cast mulTimeBound_mono M (by omega : 4 * W ≤ 8 * W)
    linarith only [h1, hM8W]
  have hPdiag_le : (Pdiag : ℝ) ≤ 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 9) := by
    have h1 : (Pdiag : ℝ) = 32 * (D : ℝ) + 1 := by dsimp only [Pdiag]; push_cast; ring
    have h2 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 9 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 9) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
    linarith only [h1, hD_9, h2]
  have hPhp_le : (Php : ℝ) ≤ 25 * ((N : ℝ) / l1 ^ 149) := by
    have h1 : (Php : ℝ) = (hp.length : ℝ) + 1 := by dsimp only [Php]; push_cast; ring
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) * l1 ≤ (N : ℝ) / l1 ^ 149 := by
      have := mul_le_mul_of_nonneg_right hN12 hl1_pos.le
      have hrew : (N : ℝ) / l1 ^ 150 * l1 = (N : ℝ) / l1 ^ 149 := by field_simp [hl1_ne]
      linarith only [this, hrew]
    have h3 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 149 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)))
    linarith only [h1, h2, h3, c.hHP_hi]
  have hlogPdiag : ((Nat.log 2 Pdiag : ℕ) : ℝ) + 2 ≤ 10 * l1 := by
    have h1 : (Pdiag : ℝ) ≤ (N : ℝ) ^ 4 := by
      have h2 : (N : ℝ) / l1 ^ 9 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl1]))
      nlinarith only [hPdiag_le, h2, hNcb, hNbig]
    exact le_trans (by have := Nat.cast_le (α := ℝ).mpr (Nat.log_mono_right (b := 2) (Nat.le_succ Pdiag)); linarith only [this])
      (natLog2_add_le_four_l1 c.hc2.hl1 (x := Pdiag) h1)
  have hlogPhp : ((Nat.log 2 Php : ℕ) : ℝ) + 2 ≤ 10 * l1 := by
    have h1 : (Php : ℝ) ≤ (N : ℝ) ^ 4 := by
      have h2 : (N : ℝ) / l1 ^ 149 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl1]))
      nlinarith only [hPhp_le, h2, hNcb, hNbig]
    exact le_trans (by have := Nat.cast_le (α := ℝ).mpr (Nat.log_mono_right (b := 2) (Nat.le_succ Php)); linarith only [this])
      (natLog2_add_le_four_l1 c.hc2.hl1 (x := Php) h1)
  have hlogNB : ((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2 ≤ 10 * l1 := by
    have hnb_N : (numBad : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
      have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl1]))
      have hb : l1 ^ 10 ≤ (N : ℝ) := le_trans (hl1_poly 10 (by decide)) (div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hc2.hl1])))
      linarith only [hNB_real, ha, hb]
    have hl1_N : l1 ≤ (N : ℝ) := by
      have h := Real.add_one_le_exp (Real.log (N : ℝ)); rw [Real.exp_log hN_pos] at h
      change l1 + 1 ≤ (N : ℝ) at h; linarith only [h]
    have h1 : (((numBad + 1) * (p.B2 + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 := by
      have hB2N : (p.B2 : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith only [c.hc2.hB2_hi, hl1_N, hNbig]
      have hm := mul_le_mul (show (numBad : ℝ) + 1 ≤ 3 * 10 ^ 10 * (N : ℝ) by linarith only [hnb_N, hNbig]) hB2N (by positivity) (by positivity)
      push_cast; nlinarith only [hm, hNsq, hNcb, hNbig]
    exact natLog2_add_le_four_l1 c.hc2.hl1 (x := (numBad + 1) * (p.B2 + 1) + 1) h1
  have hRest_T :
      ((S12 : ℝ) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ)) + (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2) +
      ((S3 : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2) +
      ((D : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((h : ℝ) + 1) * (W : ℝ) ^ 2) +
      (Pdiag : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2)) +
      (Php : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2)) +
      ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤
      10 ^ 29 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
    have hP1 : ((S12 : ℝ) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ)) + (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2) +
        ((S3 : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2) ≤ 10 ^ 13 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha := mul_le_mul hS12_S3.1 hM8W (by positivity) (by positivity)
      have hb := mul_le_mul hS12_S3.2.1 hM4W (by positivity) (by positivity)
      have hc := mul_le_mul (show (((X / L : ℕ) : ℝ) + 1) + ((jLimit : ℝ) + 1) ≤ 5 * l1 by linarith only [hS12_S3.2.2.1, hS12_S3.2.2.2]) hW2 (by positivity) (by positivity)
      have h148 : (N : ℝ) / l1 ^ 148 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
      have h3 := hl1_poly 3 (by decide)
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hc2.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := by positivity
      have hr : 10 * ((N : ℝ) / l1 ^ 150) * (2 * 10 ^ 9 * Cm * l1 ^ 2) = 2 * 10 ^ 10 * (Cm * ((N : ℝ) / l1 ^ 148)) := by field_simp [hl1_ne]
      have h148m := mul_le_mul_of_nonneg_left h148 hCm_nn
      linarith only [ha, hb, hc, hr, h148m, h3, hN3_cm, hCmN3,
        show (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2 + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2 =
          ((((X / L : ℕ) : ℝ) + 1) + ((jLimit : ℝ) + 1)) * (W : ℝ) ^ 2 by ring,
        show 5 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 8 * 10 ^ 7 * l1 ^ 3 by ring,
        show 10 ^ 13 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 13 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP2 : (D : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((h : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 19 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha := mul_le_mul hD_9 hM4W (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 9) * (2 * 10 ^ 9 * Cm * l1 ^ 2) = 4 * 10 ^ 17 * (Cm * ((N : ℝ) / l1 ^ 7)) := by field_simp [hl1_ne]; ring
      have h7 : (N : ℝ) / l1 ^ 7 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
      have hb : ((h : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 4 * 10 ^ 14 * ((N : ℝ) / l1 ^ 3) := by
        have h2e : (h : ℝ) + 1 ≤ 2 * 10 ^ 7 * l1 ^ 10 := by
          have h2e' : (h : ℝ) ≤ 8192 * (2 * l1) ^ 10 := c.hc2.h2e_hi
          have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
          linarith only [h2e', h1l, show 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 by ring]
        have hm := mul_le_mul h2e hW2 (by positivity) (by positivity)
        have h12 := hl1_poly 12 (by decide)
        linarith only [hm, h12, show 2 * 10 ^ 7 * l1 ^ 10 * (16 * 10 ^ 6 * l1 ^ 2) = 3.2 * 10 ^ 14 * l1 ^ 12 by ring,
          show 0 ≤ (N : ℝ) / l1 ^ 3 by positivity]
      have h7m := mul_le_mul_of_nonneg_left h7 hCm_nn
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hc2.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := by positivity
      linarith only [ha, hrew, h7m, hb, hN3_cm, hCmN3,
        show 10 ^ 19 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 19 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hbr : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2) ≤ 10 ^ 15 * l1 ^ 5 := by
      have ha : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 ≤ 7 * 10 ^ 14 * l1 ^ 5 := by
        have hm := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 by nlinarith only [hB11, c.hc2.hl2_le_l1, c.hc2.hl2]) hW3 (by positivity) (by positivity)
        have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
        linarith only [hm, hl5_nn, show 10001 * l1 ^ 2 * (6.4 * 10 ^ 10 * l1 ^ 3) = 6.40064 * 10 ^ 14 * l1 ^ 5 by ring]
      have hb : (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2) ≤ 40000 * l1 ^ 5 := by
        have hm := mul_le_mul c.hW_hi hlogPdiag (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
        have h25 : l1 ^ 2 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
        linarith only [hm, h25, show 4000 * l1 * (10 * l1) = 40000 * l1 ^ 2 by ring]
      have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
      linarith only [ha, hb, hl5_nn]
    have hP3 : (Pdiag : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2)) ≤
        10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hm := mul_le_mul hPdiag_le hbr (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (Nat.cast_nonneg _) 3)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) (by positivity)
      have hr : 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 9) * (10 ^ 15 * l1 ^ 5) = 7 * 10 ^ 24 * ((N : ℝ) / l1 ^ 4) := by field_simp [hl1_ne]
      have h4 : (N : ℝ) / l1 ^ 4 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hc2.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := by positivity
      linarith only [hm, hr, h4, hN3_cm, hCmN3, show 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 25 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP4 : (Php : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2)) +
        ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤
        10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hbr2 : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2) ≤ 10 ^ 15 * l1 ^ 5 := by
        have ha : ((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 ≤ 7 * 10 ^ 14 * l1 ^ 5 := by
          have hm := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 by nlinarith only [hB11, c.hc2.hl2_le_l1, c.hc2.hl2]) hW3 (by positivity) (by positivity)
          have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
          linarith only [hm, hl5_nn, show 10001 * l1 ^ 2 * (6.4 * 10 ^ 10 * l1 ^ 3) = 6.40064 * 10 ^ 14 * l1 ^ 5 by ring]
        have hb : (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2) ≤ 40000 * l1 ^ 5 := by
          have hm := mul_le_mul c.hW_hi hlogPhp (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
          have h25 : l1 ^ 2 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide)
          linarith only [hm, h25, show 4000 * l1 * (10 * l1) = 40000 * l1 ^ 2 by ring]
        have hl5_nn : 0 ≤ l1 ^ 5 := pow_nonneg hl1_pos.le 5
        linarith only [ha, hb, hl5_nn]
      have ha := mul_le_mul hPhp_le hbr2 (add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (Nat.cast_nonneg _) 3)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))) (by positivity)
      have hr1 : 25 * ((N : ℝ) / l1 ^ 149) * (10 ^ 15 * l1 ^ 5) = 25 * 10 ^ 15 * ((N : ℝ) / l1 ^ 144) := by field_simp [hl1_ne]
      have h144 : (N : ℝ) / l1 ^ 144 ≤ (N : ℝ) / l1 ^ 3 :=
        div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
      have hnb1 : ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤
          10 ^ 18 * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (numBad : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
          have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
          have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
          linarith only [hNB_real, h1l, hN140]
        have h2 : ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) ≤ 80000 * l1 ^ 3 := by
          have hm := mul_le_mul (mul_le_mul (show (p.B2 : ℝ) + 1 ≤ 2 * l1 by linarith only [c.hc2.hB2_hi, c.hc2.hl1]) c.hW_hi (Nat.cast_nonneg _) (by positivity)) hlogNB (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by positivity)
          linarith only [hm, show 2 * l1 * (4000 * l1) * (10 * l1) = 80000 * l1 ^ 3 by ring]
        have h3 := mul_le_mul h1 h2 (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) (by norm_num))) (by positivity)
        have hr2 : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (80000 * l1 ^ 3) = 1.6 * 10 ^ 15 * ((N : ℝ) / l1 ^ 137 + l1 ^ 13) := by field_simp [hl1_ne]; ring
        have h137 : (N : ℝ) / l1 ^ 137 ≤ (N : ℝ) / l1 ^ 3 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))
        have h13 := hl1_poly 13 (by decide)
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [h3, hr2, h137, h13, hN3_nn,
          show ((numBad : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2)) =
            ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2) by ring]
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left (by positivity) c.hc2.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := by positivity
      linarith only [ha, hr1, h144, hnb1, hN3_cm, hCmN3, show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := by positivity
    linarith only [hP1, hP2, hP3, hP4, hCmN3,
      show 10 ^ 13 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 13 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 19 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 19 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 25 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 29 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 29 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  have hRest_S :
      ((S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ)) +
      ((D : ℝ) * (W : ℝ) + (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
      ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤
      10 ^ 19 * Cm * Mp * Stgt := by
    have hB1W : (p.B1 : ℝ) + (W : ℝ) ≤ 1.5 * 10 ^ 4 * l1 ^ 2 := by
      have h1 : (p.B1 : ℝ) ≤ 10000 * l1 ^ 2 := by nlinarith only [c.hc2.hB1_hi, c.hc2.hl2_le_l1, c.hc2.hl2]
      have h2 : l1 ≤ l1 ^ 2 := by nlinarith only [c.hc2.hl1]
      linarith only [h1, h2, c.hW_hi, sq_nonneg l1]
    have h1 : (S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤
        2 * 10 ^ 9 * Cm * Mp * Stgt := by
      have ha := mul_le_mul (show (S12 : ℝ) + (S3 : ℝ) ≤ 20 * ((N : ℝ) / l1 ^ 150) by linarith only [hS12_S3.1, hS12_S3.2.1]) c.hW_hi (by positivity) (by positivity)
      have hrew : 20 * ((N : ℝ) / l1 ^ 150) * (4000 * l1) = 80000 * ((N : ℝ) / l1 ^ 149) := by field_simp [hl1_ne]; ring
      have h149 : (N : ℝ) / l1 ^ 149 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
      have hb : (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 9 * Cm * Mp * Stgt := by
        have h1' : l1 * l2 ≤ Stgt := le_trans (le_trans (by nlinarith only [c.hc2.hl2_le_l1, hl1_pos]) (hl1_poly 2 (by decide))) hN_div_l1_le
        have h2' := mul_le_mul hM8 c.hc2.hMp_ge (Nat.cast_nonneg _) (by positivity)
        have h3' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 10 ^ 9 * Cm * Mp by positivity)
        linarith only [h2', h3', show 10 ^ 9 * Cm * l1 * l2 * Mp = 10 ^ 9 * Cm * Mp * (l1 * l2) by ring]
      have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hc2.hCm1, c.hc2.hMp1]
      have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hStgt_nn hCM
      have hCmS : 0 ≤ Cm * Mp * Stgt := by positivity
      linarith only [ha, hrew, h149, hb, hS_cm, hCmS,
        show ((S12 : ℝ) + (S3 : ℝ)) * (W : ℝ) = (S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) by ring,
        show 10 ^ 9 * Cm * Mp * Stgt = 10 ^ 9 * (Cm * Mp * Stgt) by ring,
        show 2 * 10 ^ 9 * Cm * Mp * Stgt = 2 * 10 ^ 9 * (Cm * Mp * Stgt) by ring]
    have h2 : (D : ℝ) * (W : ℝ) + (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + ((p.B1 : ℝ) + 1) * (W : ℝ) ≤
        10 ^ 16 * Stgt := by
      have ha : (D : ℝ) * (W : ℝ) ≤ 8 * 10 ^ 11 * Stgt := by
        have := mul_le_mul hD_9 c.hW_hi (by positivity) (by positivity)
        have hrew : 2 * 10 ^ 8 * ((N : ℝ) / l1 ^ 9) * (4000 * l1) = 8 * 10 ^ 11 * ((N : ℝ) / l1 ^ 8) := by field_simp [hl1_ne]; ring
        have h8 : (N : ℝ) / l1 ^ 8 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
        linarith only [this, hrew, h8]
      have hb : (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) ≤ 2 * 10 ^ 14 * Stgt := by
        have := mul_le_mul hPdiag_le hB1W (by positivity) (by positivity)
        have hrew : 7 * 10 ^ 9 * ((N : ℝ) / l1 ^ 9) * (1.5 * 10 ^ 4 * l1 ^ 2) = 1.05 * 10 ^ 14 * ((N : ℝ) / l1 ^ 7) := by field_simp [hl1_ne]; ring
        have h7 : (N : ℝ) / l1 ^ 7 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
        linarith only [this, hrew, h7, hStgt_nn]
      have hc : (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) ≤ 10 ^ 6 * Stgt := by
        have := mul_le_mul hPhp_le hB1W (by positivity) (by positivity)
        have hrew : 25 * ((N : ℝ) / l1 ^ 149) * (1.5 * 10 ^ 4 * l1 ^ 2) = 3.75 * 10 ^ 5 * ((N : ℝ) / l1 ^ 147) := by field_simp [hl1_ne]; ring
        have h147 : (N : ℝ) / l1 ^ 147 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
        linarith only [this, hrew, h147, hStgt_nn]
      have hd' : ((p.B1 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 8 * Stgt := by
        have := mul_le_mul (show (p.B1 : ℝ) + 1 ≤ 10001 * l1 ^ 2 by nlinarith only [hB11, c.hc2.hl2_le_l1, c.hc2.hl2]) c.hW_hi (by positivity) (by positivity)
        have h3 := le_trans (hl1_poly 3 (by decide)) hN_div_l1_le
        linarith only [this, h3, hStgt_nn, show 10001 * l1 ^ 2 * (4000 * l1) = 40004000 * l1 ^ 3 by ring]
      linarith only [ha, hb, hc, hd', hStgt_nn]
    have h3 : ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 15 * Stgt := by
      have ha : (numBad : ℝ) + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hc2.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB_real, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have := mul_le_mul (show (p.B2 : ℝ) + 1 ≤ 2 * l1 by linarith only [c.hc2.hB2_hi, c.hc2.hl1]) c.hW_hi (by positivity) (by positivity)
        linarith only [this, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (8000 * l1 ^ 2) = 1.6 * 10 ^ 14 * ((N : ℝ) / l1 ^ 138 + l1 ^ 12) := by field_simp [hl1_ne]; ring
      have h138 : (N : ℝ) / l1 ^ 138 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hc2.hl1]) (by decide))) hN_div_l1_le
      have h12 : l1 ^ 12 ≤ Stgt := le_trans (hl1_poly 12 (by decide)) hN_div_l1_le
      linarith only [hc, hrew, h138, h12, hStgt_nn,
        show ((numBad : ℝ) + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ)) = ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) by ring]
    have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hc2.hCm1, c.hc2.hMp1]
    have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hStgt_nn hCM
    have hCmS : 0 ≤ Cm * Mp * Stgt := by positivity
    linarith only [h1, h2, h3, hS_cm, hCmS,
      show 2 * 10 ^ 9 * Cm * Mp * Stgt = 2 * 10 ^ 9 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 19 * Cm * Mp * Stgt = 10 ^ 19 * (Cm * Mp * Stgt) by ring]
  have hcastT : (evalIntervalBT M cp cpNear X L e L2 W ρ1 ρ3 hp : ℝ) =
      (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
      (((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 : ℝ) +
       ((if L ≤ X then mcTimeBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcTimeBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 : ℝ) +
       ((if 2 * L ≤ 2 * X then mcTimeBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (h3NearBT M cpNear X L yI e L2 W ρ1 ρ3 : ℝ)) +
      (((S12 : ℝ) * ((mulTimeBound M (8 * W) : ℝ) + (W : ℝ)) + (((X / L : ℕ) : ℝ) + 1) * (W : ℝ) ^ 2) +
       ((S3 : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((jLimit : ℝ) + 1) * (W : ℝ) ^ 2) +
       ((D : ℝ) * ((mulTimeBound M (4 * W) : ℝ) + (W : ℝ)) + ((h : ℝ) + 1) * (W : ℝ) ^ 2) +
       (Pdiag : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Pdiag : ℕ) : ℝ) + 2)) +
       (Php : ℝ) * (((p.B1 : ℝ) + 1) * (W : ℝ) ^ 3 + (W : ℝ) * (((Nat.log 2 Php : ℕ) : ℝ) + 2)) +
       ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * (((Nat.log 2 ((numBad + 1) * (p.B2 + 1) + 1) : ℕ) : ℝ) + 2)) := by
    unfold evalIntervalBT
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    dsimp only [numW1, jLimit, yI, h, S12, S3, D, Pdiag, Php, numBad]
    rw [hcpW1, hcpB1, hcpB2]; push_cast; ring
  have hcastS : (evalIntervalBS M cp cpNear X L e L2 W ρ1 ρ3 hp : ℝ) =
      (((numW1 : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
      (((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 4 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 4 X L) W ρ1 ρ3 : ℝ) +
       ((if L ≤ X then mcSpaceBudget M cp L (X - L) (h12InteriorPairs 2 X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (mcSpaceBudget M cp L ((X / L) * L) (h12BoundaryPair 2 X L) W ρ1 ρ3 : ℝ) +
       ((if 2 * L ≤ 2 * X then mcSpaceBudget M cp L (X - L / 2) (h3OffDiagPairs X L) W ρ1 ρ3 else 0 : ℕ) : ℝ) +
       (h3NearBS M cpNear X L yI e L2 W ρ1 ρ3 : ℝ)) +
      (((S12 : ℝ) * (W : ℝ) + (S3 : ℝ) * (W : ℝ) + (mulTimeBound M (8 * W) : ℝ) * (maxPushCount M.tm : ℝ)) +
       ((D : ℝ) * (W : ℝ) + (Pdiag : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + (Php : ℝ) * ((p.B1 : ℝ) + (W : ℝ)) + ((p.B1 : ℝ) + 1) * (W : ℝ)) +
       ((numBad : ℝ) + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ)) := by
    unfold evalIntervalBS
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    dsimp only [numW1, jLimit, yI, h, S12, S3, D, Pdiag, Php, numBad]
    rw [hcpW1, hcpB1, hcpB2]; push_cast; ring
  have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hc2.hCm1, c.hc2.hMp1]
  refine ⟨?_, ?_⟩
  · rw [hcastT]
    change _ ≤ 10 ^ 34 * Cm * Tgt
    have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hc2.hCm1
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (show 0 ≤ 10 ^ 29 * Cm by positivity)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
    linarith only [hInit_TB.1, hM1T, hM2T, hM3T, hM4T, hM5T, hM6T, hRest_T, hT_cm, hT3m, hCmT,
      show 10 ^ 33 * Cm * Tgt = 10 ^ 33 * (Cm * Tgt) by ring,
      show 10 ^ 29 * Cm * Tgt = 10 ^ 29 * (Cm * Tgt) by ring,
      show 10 ^ 34 * Cm * Tgt = 10 ^ 34 * (Cm * Tgt) by ring]
  · rw [hcastS]
    change _ ≤ 10 ^ 22 * Cm * Mp * Stgt
    have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hStgt_nn hCM
    have hCmS : 0 ≤ Cm * Mp * Stgt := by positivity
    linarith only [hInit_TB.2, hM1S, hM2S, hM3S, hM4S, hM5S, hM6S, hRest_S, hS_cm, hCmS,
      show 10 ^ 20 * Cm * Mp * Stgt = 10 ^ 20 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 19 * Cm * Mp * Stgt = 10 ^ 19 * (Cm * Mp * Stgt) by ring,
      show 10 ^ 22 * Cm * Mp * Stgt = 10 ^ 22 * (Cm * Mp * Stgt) by ring]

/-- **Master Theorem 1 Compressed Convolution Bound (`tmEvalCompressedInterval M`):**
Uniformly across all segments `s ∈ [2, K₀)` and all recursion tuples `t ∈ recTuples K₀`,
`tmEvalCompressedInterval M` runs in time `O(L_t + N / (log N)^3)` and working space
`O(N * (log log N)^2 / (K₀ * log N) + N / (log N)^2)`. -/
theorem eventually_thm1_evalCompressedInterval_le
    {M : MulSpec} {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      let hp := genHigherPowerTriples (thm1NPrime p)
      ∀ s ∈ Finset.Ico 2 p.K, ∀ t ∈ recTuples p.K,
        let iv := recNodeInterval p s t
        let cp := thm1OuterConvParams p iv.2
        let cpNear := thm1NearConvParams p iv.2
        ((tmEvalCompressedInterval M).timeOf
            (((cp, cpNear), ((iv.1, iv.2), (thm1NearE p, thm1NearL2 p iv.2))), hp) : ℝ) ≤
          C * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) ∧
        ((tmEvalCompressedInterval M).spaceOf
            (((cp, cpNear), ((iv.1, iv.2), (thm1NearE p, thm1NearL2 p iv.2))), hp) : ℝ) ≤
          C * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by
  obtain ⟨Cint, hCint⟩ := tmEvalCompressedInterval_bounds M
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm1ConvCtx hκ hM
  set C : ℝ := 10 ^ 34 * ((Cint : ℝ) + 1) * Cm * Mp
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hCtx_ev] with N c
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  set hp := genHigherPowerTriples (thm1NPrime p)
  have hctxV : RecCtxValid N (thm1CtxFor N) := thm1CtxFor_valid c.hN0
  dsimp only
  intro s hs t ht
  have hs_lo : 2 ≤ s := (Finset.mem_Ico.mp hs).1
  have hs_hi : s < p.K := (Finset.mem_Ico.mp hs).2
  set iv := recNodeInterval p s t
  have hinv := recNodeInterval_inv hctxV hs_lo hs_hi ht
  have hH := hctxV.evalSizeHyp hinv
  have hint := hCint (thm1OuterConvParams p iv.2) (thm1NearConvParams p iv.2) iv.1 iv.2
    (thm1NearE p) (thm1NearL2 p iv.2) (thm1WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp hH
  have hbt := thm1_evalInterval_bt_bs_le c hinv; dsimp only at hbt
  have hCint_le : (Cint : ℝ) ≤ (Cint : ℝ) + 1 := by linarith
  have hT_R : (((tmEvalCompressedInterval M).timeOf
      (((thm1OuterConvParams p iv.2, thm1NearConvParams p iv.2), ((iv.1, iv.2), (thm1NearE p, thm1NearL2 p iv.2))), hp) : ℕ) : ℝ) ≤
      (Cint : ℝ) * (evalIntervalBT M (thm1OuterConvParams p iv.2) (thm1NearConvParams p iv.2) iv.1 iv.2
        (thm1NearE p) (thm1NearL2 p iv.2) (thm1WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp : ℝ) := by
    exact_mod_cast hint.1
  have hS_R : (((tmEvalCompressedInterval M).spaceOf
      (((thm1OuterConvParams p iv.2, thm1NearConvParams p iv.2), ((iv.1, iv.2), (thm1NearE p, thm1NearL2 p iv.2))), hp) : ℕ) : ℝ) ≤
      (Cint : ℝ) * (evalIntervalBS M (thm1OuterConvParams p iv.2) (thm1NearConvParams p iv.2) iv.1 iv.2
        (thm1NearE p) (thm1NearL2 p iv.2) (thm1WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) hp : ℝ) := by
    exact_mod_cast hint.2
  have hTgt_nn : 0 ≤ (iv.2 : ℝ) + (N : ℝ) / l1 ^ 3 := by have := c.hc2.hN; have := c.hc2.hl1; positivity
  have hStgt_nn : 0 ≤ (N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2 := by
    have := c.hc2.hN; have := c.hc2.hl1; have := c.hc2.hl2; positivity
  refine ⟨?_, ?_⟩
  · have h1 := le_trans hT_R (mul_le_mul hCint_le hbt.1 (Nat.cast_nonneg _) (by positivity))
    have h2 : 10 ^ 34 * ((Cint : ℝ) + 1) * Cm * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) ≤ C * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) := by
      have hm := mul_le_mul_of_nonneg_left hMp1 (show 0 ≤ 10 ^ 34 * ((Cint : ℝ) + 1) * Cm * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) by positivity)
      dsimp only [C]; linarith only [hm,
        show 10 ^ 34 * ((Cint : ℝ) + 1) * Cm * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) * Mp =
          10 ^ 34 * ((Cint : ℝ) + 1) * Cm * Mp * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) by ring]
    linarith only [h1, h2,
      show ((Cint : ℝ) + 1) * (10 ^ 34 * Cm * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3)) =
        10 ^ 34 * ((Cint : ℝ) + 1) * Cm * ((iv.2 : ℝ) + (N : ℝ) / l1 ^ 3) by ring]
  · have h1 := le_trans hS_R (mul_le_mul hCint_le hbt.2 (Nat.cast_nonneg _) (by positivity))
    have hnn : 0 ≤ ((Cint : ℝ) + 1) * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) := by positivity
    dsimp only [C]
    linarith only [h1, hnn,
      show ((Cint : ℝ) + 1) * (10 ^ 22 * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) =
        10 ^ 22 * (((Cint : ℝ) + 1) * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) by ring,
      show 10 ^ 34 * ((Cint : ℝ) + 1) * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2) =
        10 ^ 34 * (((Cint : ℝ) + 1) * Cm * Mp * ((N : ℝ) * l2 ^ 2 / ((p.K : ℝ) * l1) + (N : ℝ) / l1 ^ 2)) by ring]

end Thm1ConvBIrreducible

end PrimeFinTM2.TM2.Main
