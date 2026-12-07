import PrimeFinTM2.GapEnumeration.AsymptoticsConvolutionOverflowAndOuterBudgets

/-!
# Theorem 2: Time and Space of the Near-Diagonal Part of `H₃` on One Segment

Proves `thm2_h3NearBT_le` and `thm2_h3NearBS_le`, the bounds on `h3NearBT` and `h3NearBS` under
`Thm2ConvCtx`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section ConvAsympIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

set_option maxHeartbeats 2400000 in
private lemma thm2_h3NearBT_G12
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    (X yI : ℕ)
    (hNB : (h3NearNumBad (thm2NearConvParams (computeSieveParams N)) X (computeSieveParams N).L1 yI
      (thm2NearE (computeSieveParams N)) (thm2NearL2 (computeSieveParams N)) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let cp := thm2NearConvParams p
    let e := thm2NearE p
    let L2 := thm2NearL2 p
    let W := thm2WorkW p
    let ρ1 := PrimeMTM.rho p.W1
    let ρ3 := PrimeMTM.rho p.W3
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    let h : ℝ := ((2 ^ e : ℕ) : ℝ)
    let Nblk := Nat.sqrt L2 + 3
    let chMax := stage2ChCostMax p.W1 p.B1 p.R2 p.irredF2
    let L_N := Nat.log 2 (Nblk + 1) + 2
    let L_rJ := Nat.log 2 (cpJ cp + 1) + Nat.log 2 (ρ3 + 1) + 2
    let L_hJ := Nat.log 2 (2 ^ e + 1) + Nat.log 2 (cpJ cp + 1) + 3
    let L_hr := Nat.log 2 (2 * 2 ^ e * (ρ3 + 1) + 1) + 2
    let TmS1 := mulTimeBound M (3 * cpJ cp * cpB3 cp)
    let TmW := mulTimeBound M (6000 * W)
    let Tgt : ℝ := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
    (((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 +
      h * (((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
          (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) +
        ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ))) +
      ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) ≤ 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3)) ∧
    (((p.B1 : ℝ) + 1) *
      ((cpJ cp : ℝ) * (((ρ1 : ℝ) + 1) * (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
          (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
          (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
        ((e : ℝ) + 2) * h * (TmW : ℝ)) +
      ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) ≤ 10 ^ 26 * Cm * Tgt) := by
  set p := computeSieveParams N
  set cp := thm2NearConvParams p
  set e := thm2NearE p; set L2 := thm2NearL2 p; set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h : ℝ := ((2 ^ e : ℕ) : ℝ)
  set Tgt := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, hh_pos,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, hl1_k, hL1_k, hrho1_1, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hlq := ctx_logQ_Lout_le c; dsimp only at hlq
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.1
    exact_mod_cast this
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by positivity
    linarith
  have hT2_le : (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 := by positivity
    have : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    linarith
  have hT1_le : (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3 := by positivity
    linarith
  have hPow_to_3 : ∀ d : ℕ, 3 ≤ d → (N : ℝ) / l1 ^ d ≤ (N : ℝ) / l1 ^ 3 := fun d hd =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith [c.hl1]) hd)
  have hh_l1 : h ≤ 10 ^ 7 * l1 ^ 10 := by
    have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
    linarith [c.h2e_hi]
  have hhW3_poly : h * (p.W3 : ℝ) * l1 ^ 20 ≤ (N : ℝ) / l1 ^ 3 := by
    have ha : h * (p.W3 : ℝ) * l1 ^ 20 ≤ 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 := by
      have h1 := mul_le_mul hh_l1 (le_trans c.hW3_N hN16) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ l1 ^ 20 by positivity)
      linarith [show 10 ^ 7 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) * l1 ^ 20 = 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 by ring]
    have hrew : 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 = 10 ^ 7 * ((N : ℝ) / l1 ^ 120) := by
      field_simp [hl1_ne]
    have h120 : 10 ^ 7 * ((N : ℝ) / l1 ^ 120) ≤ (N : ℝ) / l1 ^ 3 := by
      have h7 : (10 ^ 7 : ℝ) ≤ l1 ^ 117 := by
        have : (10 ^ 7 : ℝ) ≤ (20000 : ℝ) ^ 117 := by norm_num
        exact le_trans this (pow_le_pow_left₀ (by norm_num) c.hl1 117)
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hl1_pos 120) (pow_pos hl1_pos 3)]
      have hmul := mul_le_mul_of_nonneg_left h7 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hmul, show (N : ℝ) * l1 ^ 3 * l1 ^ 117 = (N : ℝ) * l1 ^ 120 by ring,
        show 10 ^ 7 * (N : ℝ) * l1 ^ 3 = (N : ℝ) * l1 ^ 3 * 10 ^ 7 by ring]
    linarith only [ha, hrew, h120]
  have hL1_le_N : (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : 4 * (N : ℝ) / l2 ≤ 2 * (N : ℝ) := by rw [div_le_iff₀ hl2_pos]; nlinarith only [c.hl2, hN_pos]
    linarith only [c.hL1_hi, this]
  have hhJ_W3 : h * (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right c.hJ_near_hi hW3_pos.le
    have h2 : (32 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) * (p.W3 : ℝ) =
        32 * (p.L1 : ℝ) * (1 / (p.B2 : ℝ)) + 16 * h * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 32 * (p.L1 : ℝ) by positivity)
    linarith only [h1, h3, show 32 * (p.L1 : ℝ) * (50000 * l2 / l1) = 1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 by ring]
  have hhQJ_le : h * (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ) := by
    have h1 : h * (p.Q : ℝ) * (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hhJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (2000 / l1) =
        3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 32000 * h * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 32000 * h * (p.W3 : ℝ) / l1 ≤ 16 * h * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hl1, mul_nonneg hh_pos.le hW3_pos.le]
    linarith only [h2, h3, h4]
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hB1_hi, c.hl2]
  have hhc_le : h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 1.6 * 10 ^ 4 * (p.L1 : ℝ) / l1 := by
    have h1 : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ (L2 : ℝ) / (2 * (p.W1 : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (p.W1 : ℝ))]
      have := Nat.div_mul_le_self L2 (p.W1 + p.W1)
      have hcast : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) * ((p.W1 + p.W1 : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h2eL2 : h * (L2 : ℝ) ≤ 16 * (p.L1 : ℝ) := by
      have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * p.L1 : ℕ) : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.1
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
    have h3 : h * ((L2 : ℝ) / (2 * (p.W1 : ℝ))) = (h * (L2 : ℝ)) / 2 * (1 / (p.W1 : ℝ)) := by ring
    rw [h3] at h2
    have h4 := mul_le_mul (show (h * (L2 : ℝ)) / 2 ≤ 8 * (p.L1 : ℝ) by linarith) hW1_inv (by positivity) (by positivity)
    linarith [show 8 * (p.L1 : ℝ) * (2000 / l1) = 1.6 * 10 ^ 4 * (p.L1 : ℝ) / l1 by ring]
  have hhQnumW3 : h * (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 6.4 * 10 ^ 4 * (p.L1 : ℝ) / l1 := by
    have h1 : (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 2 * (L2 : ℝ) / (p.W3 : ℝ) := by
      rw [le_div_iff₀ hW3_pos]
      have := Nat.div_mul_le_self (L2 + L2) p.W3
      have hcast : (((L2 + L2) / p.W3 : ℕ) : ℝ) * (p.W3 : ℝ) ≤ ((L2 + L2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h2eL2 : h * (L2 : ℝ) ≤ 16 * (p.L1 : ℝ) := by
      have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * p.L1 : ℕ) : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.1
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ h * (p.Q : ℝ) by positivity)
    have h3 : h * (p.Q : ℝ) * (2 * (L2 : ℝ) / (p.W3 : ℝ)) = 2 * (h * (L2 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
    rw [h3] at h2
    have h4 := mul_le_mul (show 2 * (h * (L2 : ℝ)) ≤ 32 * (p.L1 : ℝ) by linarith) hW1_inv (by positivity) (by positivity)
    linarith [show 32 * (p.L1 : ℝ) * (2000 / l1) = 6.4 * 10 ^ 4 * (p.L1 : ℝ) / l1 by ring]
  have hnumW1 : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
    have h1 : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
    linarith only [h1, h2, show (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) = (p.L1 : ℝ) / (p.W1 : ℝ) by ring, show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
  set numW1 := p.L1 / p.W1; set cc := L2 / (p.W1 + p.W1); set numW3 := (L2 + L2) / p.W3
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
  set numBadTot := h3NearNumBad cp X p.L1 yI e L2
  set L_fl := Nat.log 2 (2 * p.B2 * numBadTot + 1) + 2
  have hLQJ : (L_QJ : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_QJ]; push_cast; exact hlq.1
  have hLout : (L_out : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_out]; push_cast; exact hlq.2.1
  -- Logarithmic factors are all `≤ 30 * l1`:
  have hNbig : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by
    have h20 : (10 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
    have hp : (10 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) h20 20
    rw [← Real.exp_nat_mul] at hp
    have hp' : (10 : ℝ) ^ 20 ≤ Real.exp 200 := by
      have : ((20 : ℕ) : ℝ) * 10 = 200 := by norm_num
      rwa [this] at hp
    have he : Real.exp 200 ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 20000 ≤ (N : ℝ) := le_trans (Real.exp_le_exp.mpr c.hl1) (le_of_eq (Real.exp_log hN_pos))
    have h3 : (10 ^ 12 : ℝ) ≤ 10 ^ 20 := by norm_num
    linarith only [h3, hp', he, h2]
  have hlog_bd : (L_N : ℝ) ≤ 10 * l1 ∧ (L_rJ : ℝ) ≤ 20 * l1 ∧ (L_hJ : ℝ) ≤ 21 * l1 ∧
      (L_hr : ℝ) ≤ 10 * l1 ∧ (L_fl : ℝ) ≤ 10 * l1 := by
    have hNsq : (10 ^ 12 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hNbig]
    have hNcb : (10 ^ 12 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNsq, hNbig]
    have hN4_ge : (10 ^ 12 : ℝ) ^ 3 * (N : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith only [hNcb, hN_pos]
    have hL2_le_N : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : (L2 : ℝ) ≤ 2 * (p.L1 : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.1
      linarith only [h1, hL1_le_N]
    have hJ_le_8N : (cpJ cp : ℝ) ≤ 8 * (N : ℝ) := by
      have h1 : (cpJ cp : ℝ) ≤ 4 * (p.n : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.2.2
      have hn : (p.n : ℝ) ≤ 2 * (N : ℝ) := c.hn_hi
      linarith only [h1, hn]
    have h2e_le_2N : ((2 ^ e : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : ((2 ^ e : ℕ) : ℝ) ≤ (p.n : ℝ) := Nat.cast_le.mpr (ctx_guard_facts c).1
      have hn : (p.n : ℝ) ≤ 2 * (N : ℝ) := c.hn_hi
      linarith only [h1, hn]
    have hρ3_le_N : (ρ3 : ℝ) ≤ (N : ℝ) := by
      have hW3_ge1 : 1 ≤ p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
      have h1 : (ρ3 : ℝ) ≤ (p.W3 : ℝ) := by exact_mod_cast rho_le_self hW3_ge1
      have h2 : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans c.hW3_N (by
        calc (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _)
      linarith only [h1, h2]
    have hN1 : (L_N : ℝ) ≤ 10 * l1 := by
      dsimp only [L_N]; push_cast
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hsq : (Nat.sqrt L2 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast Nat.sqrt_le_self L2
      dsimp only [Nblk]; push_cast; linarith only [hsq, hL2_le_N, hNbig, hN4_ge]
    have hJ1 : ((Nat.log 2 (cpJ cp + 1) : ℝ) + 2) ≤ 10 * l1 :=
      natLog2_add_le_four_l1 c.hl1 (by push_cast; linarith only [hJ_le_8N, hNbig, hN4_ge])
    have hr1 : ((Nat.log 2 (ρ3 + 1) : ℝ) + 2) ≤ 10 * l1 :=
      natLog2_add_le_four_l1 c.hl1 (by push_cast; linarith only [hρ3_le_N, hNbig, hN4_ge])
    have h2e_pow : (2 : ℝ) ^ e ≤ 2 * (N : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2e_le_2N
    have hh1 : ((Nat.log 2 (2 ^ e + 1) : ℝ) + 2) ≤ 10 * l1 :=
      natLog2_add_le_four_l1 c.hl1 (by push_cast; linarith only [h2e_pow, hNbig, hN4_ge])
    have hhr1 : (L_hr : ℝ) ≤ 10 * l1 := by
      dsimp only [L_hr]; push_cast
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hmul : 2 * (2 : ℝ) ^ e * ((ρ3 : ℝ) + 1) ≤ 4 * (N : ℝ) * ((N : ℝ) + 1) := by
        have h1 : 2 * (2 : ℝ) ^ e ≤ 4 * (N : ℝ) := by linarith only [h2e_pow]
        have h2 : (ρ3 : ℝ) + 1 ≤ (N : ℝ) + 1 := by linarith only [hρ3_le_N]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hN2 : 4 * (N : ℝ) * ((N : ℝ) + 1) + 1 ≤ (N : ℝ) ^ 4 := by
        have ha : 4 * (N : ℝ) * ((N : ℝ) + 1) ≤ 8 * (N : ℝ) ^ 2 := by nlinarith only [hNbig]
        nlinarith only [ha, hNsq, hNbig, hN4_ge]
      push_cast; linarith only [hmul, hN2]
    have hfl1 : (L_fl : ℝ) ≤ 10 * l1 := by
      dsimp only [L_fl]; push_cast
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hnb_N : (numBadTot : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
        have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1]))
        have hb : l1 ^ 10 ≤ (N : ℝ) := by
          have h10 : l1 ^ 10 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
          linarith only [h10, h150, hN4]
        have hNB' : (numBadTot : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := hNB
        linarith only [hNB', ha, hb]
      have hl1_N : l1 ≤ (N : ℝ) := by
        have h := Real.add_one_le_exp l1
        have heq : Real.exp l1 = (N : ℝ) := Real.exp_log hN_pos
        linarith only [h, heq]
      have ha : (p.B2 : ℝ) * (numBadTot : ℝ) ≤ (N : ℝ) * (2 * 10 ^ 10 * (N : ℝ)) :=
        mul_le_mul (le_trans c.hB2_hi hl1_N) hnb_N (Nat.cast_nonneg _) hN_pos.le
      have hN2 : 2 * ((N : ℝ) * (2 * 10 ^ 10 * (N : ℝ))) + 1 ≤ (N : ℝ) ^ 4 := by
        nlinarith only [hNsq, hNbig, hN4_ge]
      push_cast; linarith only [ha, hN2]
    exact ⟨hN1, by dsimp only [L_rJ]; push_cast; linarith only [hJ1, hr1],
      by dsimp only [L_hJ]; push_cast; linarith only [hh1, hJ1, c.hl1], hhr1, hfl1⟩
  -- Group 1: `(cpS + 1) * W^2 + h * ((ρ3 + 1) * (...) + (Nblk + 1) * (...)) + (J + 1) * L_hJ * TmW`
  have hG1 : ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 +
      h * (((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
          (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) +
        ((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ))) +
      ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) ≤
      10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) := by
    have hTmS1' : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
      have ha : l1 ^ (1 - κ') ≤ l1 := by
        calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [c.hl1]) (by linarith [c.hκ'_pos])
          _ = l1 := Real.rpow_one _
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_near_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) ha (by positivity) (by positivity)
      linarith [c.hTmS1_near_hi, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
    have hJ1 : (1 : ℝ) ≤ (cpJ cp : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ cpJ cp)
    have hS1_inner : (TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
        (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ) ≤ 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
      have hTmW' : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := c.hTmW_hi
      have hW' : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
      have hl21 : l2 ≤ l1 := c.hl2_le_l1
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 1.5 * 10 ^ 9 * Cm * l1 ^ 2 := by
        have hpre : 0 ≤ 10 ^ 9 * Cm * l1 := mul_nonneg (mul_nonneg (by norm_num) hCm_nn) hl1_pos.le
        have h1 : 10 ^ 9 * Cm * l1 * l2 ≤ 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [hl21, hpre]
        have h2 : 4000 * l1 ≤ 0.5 * 10 ^ 9 * Cm * l1 ^ 2 := by nlinarith only [c.hCm1, c.hl1]
        linarith only [hTmW', hW', h1, h2]
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp)))
        (by linarith only [hlog_bd.2.1, hlog_bd.2.2.1] : (L_rJ : ℝ) + (L_hJ : ℝ) ≤ 41 * l1)
        (add_nonneg (Nat.cast_nonneg L_rJ) (Nat.cast_nonneg L_hJ))
        (mul_nonneg (Nat.cast_nonneg (cpJ cp)) (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (sq_nonneg l1)))
      have hc : (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ) ≤ 1.7 * 10 ^ 7 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
        have hWsq : (W : ℝ) ^ 2 ≤ 1.6 * 10 ^ 7 * l1 ^ 2 := by nlinarith only [hW', Nat.cast_nonneg (α := ℝ) W]
        have hWhr : (W : ℝ) * (L_hr : ℝ) ≤ 4 * 10 ^ 4 * l1 ^ 2 := by
          have hm := mul_le_mul hW' hlog_bd.2.2.2.1 (Nat.cast_nonneg L_hr) (mul_nonneg (by norm_num) hl1_pos.le)
          linarith only [hm, show 4000 * l1 * (10 * l1) = 4 * 10 ^ 4 * l1 ^ 2 by ring]
        have h1 : (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ) ≤ 1.7 * 10 ^ 7 * l1 ^ 2 := by
          linarith only [hWsq, hWhr, sq_nonneg l1]
        have h2 : l1 ^ 2 ≤ Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
          have hCmJ : (1 : ℝ) ≤ Cm * (cpJ cp : ℝ) := by nlinarith only [c.hCm1, hJ1]
          have hCmJl : (1 : ℝ) ≤ Cm * (cpJ cp : ℝ) * l1 := by nlinarith only [hCmJ, c.hl1]
          have hm := mul_le_mul_of_nonneg_right hCmJl (sq_nonneg l1)
          linarith only [hm, show Cm * (cpJ cp : ℝ) * l1 * l1 ^ 2 = Cm * (cpJ cp : ℝ) * l1 ^ 3 by ring]
        linarith only [h1, h2, show 1.7 * 10 ^ 7 * (Cm * (cpJ cp : ℝ) * l1 ^ 3) = 1.7 * 10 ^ 7 * Cm * (cpJ cp : ℝ) * l1 ^ 3 by ring]
      have hd' : 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 3 := by
        have hl23 : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1]
        exact mul_le_mul_of_nonneg_left hl23 (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) (Nat.cast_nonneg _))
      have hnn : 0 ≤ Cm * (cpJ cp : ℝ) * l1 ^ 3 := mul_nonneg (mul_nonneg hCm_nn (Nat.cast_nonneg _)) (pow_nonneg hl1_pos.le 3)
      linarith only [hTmS1', hb, hc, hd', hnn,
        show (cpJ cp : ℝ) * (1.5 * 10 ^ 9 * Cm * l1 ^ 2) * (41 * l1) = 6.15 * 10 ^ 10 * Cm * (cpJ cp : ℝ) * l1 ^ 3 by ring]
    have hP1a : h * ((ρ3 : ℝ) + 1) * (10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3) ≤ 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho3_1 hh_pos.le) (show 0 ≤ 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3 by positivity)
      have hrew : h * (2 * (p.W3 : ℝ) / l1 ^ 12) * (10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 ^ 3) =
          2 * 10 ^ 11 * Cm * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 9 := by field_simp [hl1_ne]
      have hb := mul_le_mul_of_nonneg_left hhJ_W3 (show 0 ≤ 2 * 10 ^ 11 * Cm / l1 ^ 9 by positivity)
      have hrew2 : 2 * 10 ^ 11 * Cm / l1 ^ 9 * (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) =
          3.2 * 10 ^ 17 * Cm * ((p.L1 : ℝ) * l2 / l1 ^ 10) + 3.2 * 10 ^ 12 * Cm * (h * (p.W3 : ℝ) / l1 ^ 9) := by
        field_simp [hl1_ne]; ring
      have hc : (p.L1 : ℝ) * l2 / l1 ^ 10 ≤ 4 * ((N : ℝ) / l1 ^ 3) := by
        have h1 : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith
        calc (p.L1 : ℝ) * l2 / l1 ^ 10 ≤ 4 * (N : ℝ) / l1 ^ 10 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 4 * ((N : ℝ) / l1 ^ 10) := by ring
          _ ≤ 4 * ((N : ℝ) / l1 ^ 3) := mul_le_mul_of_nonneg_left (hPow_to_3 10 (by decide)) (by norm_num)
      have hd' : h * (p.W3 : ℝ) / l1 ^ 9 ≤ (N : ℝ) / l1 ^ 3 := by
        have : h * (p.W3 : ℝ) / l1 ^ 9 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ l1 ^ 29 := one_le_pow₀ (by linarith [c.hl1])
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ h * (p.W3 : ℝ) by positivity)
          linarith [show h * (p.W3 : ℝ) * l1 ^ 20 * l1 ^ 9 = h * (p.W3 : ℝ) * l1 ^ 29 by ring]
        linarith
      have hrew3 : 2 * 10 ^ 11 * Cm * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 9 =
          2 * 10 ^ 11 * Cm / l1 ^ 9 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) := by ring
      have hcm := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.2 * 10 ^ 17) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left hd' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.2 * 10 ^ 12) hCm_nn)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [ha, hrew, hrew3, hb, hrew2, hcm, hdm, hN3_nn,
        show 3.2 * 10 ^ 17 * Cm * (4 * ((N : ℝ) / l1 ^ 3)) = 12.8 * 10 ^ 17 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 3.2 * 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) = 3.2 * 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP1b : h * (((Nblk : ℝ) + 1) * ((L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ))) ≤ 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hNblk : (Nblk : ℝ) + 1 ≤ 6 * ((N : ℝ) / l1 ^ 150) := by
        have hL2_le : L2 ≤ 2 * p.L1 := (ctx_guard_facts c).2.1
        have hsq : (Nat.sqrt L2 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 := natSqrt_cast_le_realSqrt L2
          have h2 : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
            have h2a : (L2 : ℝ) ≤ 2 * (p.L1 : ℝ) := by exact_mod_cast hL2_le
            linarith only [h2a, hL1_le_N]
          have h3 := Real.sqrt_le_sqrt h2
          have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
          linarith only [h1, h3]
        dsimp only [Nblk]; push_cast; linarith only [hsq, hN12, h1_div]
      have hbr : (L_N : ℝ) * (W : ℝ) ^ 2 + (TmW : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 ^ 3 := by
        have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
        have h1 := mul_le_mul hlog_bd.1 hW2 (by positivity) (by positivity)
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
        have h1cm : (L_N : ℝ) * (W : ℝ) ^ 2 ≤ 1.6 * 10 ^ 8 * Cm * l1 ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left c.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.6 * 10 ^ 8) hl3_nn)
          linarith only [h1, hm, show 10 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 1.6 * 10 ^ 8 * l1 ^ 3 by ring,
            show 1.6 * 10 ^ 8 * l1 ^ 3 * Cm = 1.6 * 10 ^ 8 * Cm * l1 ^ 3 by ring]
        have h2 : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 ^ 3 := by
          have hl2l1 : l1 * l2 ≤ l1 ^ 3 := by
            have ha' : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
            have hb' : l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [c.hl1]
            linarith only [ha', hb']
          have hm := mul_le_mul_of_nonneg_left hl2l1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn)
          linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
        have hCml3 : 0 ≤ Cm * l1 ^ 3 := mul_nonneg hCm_nn hl3_nn
        linarith only [h1cm, h2, hCml3]
      have h1 := mul_le_mul hh_l1 (mul_le_mul hNblk hbr (by positivity) (by positivity)) (by positivity) (by positivity)
      have hrew : 10 ^ 7 * l1 ^ 10 * (6 * ((N : ℝ) / l1 ^ 150) * (2 * 10 ^ 9 * Cm * l1 ^ 3)) =
          12 * 10 ^ 16 * Cm * ((N : ℝ) / l1 ^ 137) := by field_simp [hl1_ne]; ring
      have h137 := mul_le_mul_of_nonneg_left (hPow_to_3 137 (by decide)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12 * 10 ^ 16) hCm_nn)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [h1, hrew, h137, hN3_nn,
        show 12 * 10 ^ 16 * Cm * ((N : ℝ) / l1 ^ 3) = 12 * 10 ^ 16 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP1c : ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 + ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) ≤
        10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have h1 : ((cpS cp : ℝ) + 1) * (W : ℝ) ^ 2 ≤ 10 ^ 8 * ((N : ℝ) / l1 ^ 3) := by
        have ha : (cpS cp : ℝ) + 1 ≤ 5 * l1 := by linarith only [c.hS_near_hi, c.hl1]
        have hb : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
        have hc := mul_le_mul ha hb (by positivity) (by positivity)
        have hd' : l1 ^ 3 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (by positivity)]
          have : l1 ^ 3 * l1 ^ 3 ≤ l1 ^ 150 := by rw [show l1 ^ 3 * l1 ^ 3 = l1 ^ 6 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith only [this, c.h150, hN4]
        have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
        linarith only [hc, hd', hN3_nn, show 5 * l1 * (16 * 10 ^ 6 * l1 ^ 2) = 8 * 10 ^ 7 * l1 ^ 3 by ring]
      have hJ_small : (cpJ cp : ℝ) + 1 ≤ 2 * (N : ℝ) / l1 ^ 10 + 17 := by
        have hh_ne : h ≠ 0 := ne_of_gt hh_pos
        have ha : (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) := by field_simp [hh_ne, hW3_ne]
        rw [ha]
        have hb := div_le_div_of_nonneg_right hhJ_W3 (show 0 ≤ h * (p.W3 : ℝ) by positivity)
        have hrew : (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) =
            1.6 * 10 ^ 6 * ((p.L1 : ℝ) * l2) / (l1 * h * (p.W3 : ℝ)) + 16 := by field_simp [hh_ne, hW3_ne, hl1_ne]
        have hc : 1.6 * 10 ^ 6 * ((p.L1 : ℝ) * l2) / (l1 * h * (p.W3 : ℝ)) ≤ 2 * (N : ℝ) / l1 ^ 10 := by
          have h1' : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith only [this]
          have h2' : 6.4 * 10 ^ 6 * l1 ^ 10 ≤ l1 * h * (p.W3 : ℝ) := by
            have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr Nat.one_le_two_pow
            have hW3' : 6.4 * 10 ^ 6 * l1 ^ 9 ≤ (p.W3 : ℝ) := by
              have : (6.4 * 10 ^ 6 : ℝ) ≤ l1 ^ 11 := by
                have : (6.4 * 10 ^ 6 : ℝ) ≤ (20000 : ℝ) ^ 11 := by norm_num
                exact le_trans this (pow_le_pow_left₀ (by norm_num) c.hl1 11)
              have := mul_le_mul_of_nonneg_right this (show 0 ≤ l1 ^ 9 by positivity)
              linarith only [this, hW3_20, show l1 ^ 11 * l1 ^ 9 = l1 ^ 20 by ring]
            have := mul_le_mul (mul_le_mul_of_nonneg_left hh1 hl1_pos.le) hW3' (by positivity) (by positivity)
            linarith only [this, show l1 * 1 * (6.4 * 10 ^ 6 * l1 ^ 9) = 6.4 * 10 ^ 6 * l1 ^ 10 by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h3a := mul_le_mul (show 1.6 * 10 ^ 6 * ((p.L1 : ℝ) * l2) ≤ 6.4 * 10 ^ 6 * (N : ℝ) by linarith only [h1']) (le_refl (l1 ^ 10)) (by positivity) (by positivity)
          have h3' := mul_le_mul_of_nonneg_left h2' hN_pos.le
          have hN_nn : 0 ≤ (N : ℝ) * (l1 * h * (p.W3 : ℝ)) := by positivity
          linarith only [h3a, h3', hN_nn, show 6.4 * 10 ^ 6 * (N : ℝ) * l1 ^ 10 = (N : ℝ) * (6.4 * 10 ^ 6 * l1 ^ 10) by ring,
            show 2 * (N : ℝ) * (l1 * h * (p.W3 : ℝ)) = 2 * ((N : ℝ) * (l1 * h * (p.W3 : ℝ))) by ring]
        linarith only [hb, hrew, hc]
      have h2 : ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) ≤ 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) := by
        have ha : (cpJ cp : ℝ) + 1 ≤ 19 * ((N : ℝ) / l1 ^ 10) := by
          have : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 10 := le_trans h1_div (div_le_div_of_nonneg_left hN_pos.le (by positivity) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 10 ≤ 150)))
          linarith only [hJ_small, this, show 2 * (N : ℝ) / l1 ^ 10 = 2 * ((N : ℝ) / l1 ^ 10) by ring]
        have hb : (L_hJ : ℝ) * (TmW : ℝ) ≤ 2.1 * 10 ^ 10 * Cm * l1 ^ 3 := by
          have hTmW_l1 : (TmW : ℝ) ≤ 10 ^ 9 * Cm * l1 ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left c.hl2_le_l1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn) hl1_pos.le)
            linarith only [c.hTmW_hi, hm, show 10 ^ 9 * Cm * l1 * l1 = 10 ^ 9 * Cm * l1 ^ 2 by ring]
          have := mul_le_mul hlog_bd.2.2.1 hTmW_l1 (by positivity) (by positivity)
          linarith only [this, show 21 * l1 * (10 ^ 9 * Cm * l1 ^ 2) = 2.1 * 10 ^ 10 * Cm * l1 ^ 3 by ring]
        have hc := mul_le_mul ha hb (by positivity) (by positivity)
        have hrew : 19 * ((N : ℝ) / l1 ^ 10) * (2.1 * 10 ^ 10 * Cm * l1 ^ 3) =
            3.99 * 10 ^ 11 * Cm * ((N : ℝ) / l1 ^ 7) := by field_simp [hl1_ne]; ring
        have h7 := mul_le_mul_of_nonneg_left (hPow_to_3 7 (by decide)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.99 * 10 ^ 11) hCm_nn)
        have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
        linarith only [hc, hrew, h7, hN3_nn,
          show ((cpJ cp : ℝ) + 1) * ((L_hJ : ℝ) * (TmW : ℝ)) = ((cpJ cp : ℝ) + 1) * (L_hJ : ℝ) * (TmW : ℝ) by ring,
          show 3.99 * 10 ^ 11 * Cm * ((N : ℝ) / l1 ^ 3) = 3.99 * 10 ^ 11 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
          show 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
      have hN3_nn : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
      have hN3_cm : (N : ℝ) / l1 ^ 3 ≤ Cm * ((N : ℝ) / l1 ^ 3) := le_mul_of_one_le_left hN3_nn c.hCm1
      have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn hN3_nn
      linarith only [h1, h2, hN3_cm, hCmN3,
        show 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP1a' := mul_le_mul_of_nonneg_left hS1_inner (show 0 ≤ h * ((ρ3 : ℝ) + 1) by positivity)
    have hCmN3 : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
    rw [mul_add]
    linarith only [hP1a', hP1a, hP1b, hP1c, hCmN3,
      show h * (((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
            (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ))) =
        h * ((ρ3 : ℝ) + 1) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * ((L_rJ : ℝ) + (L_hJ : ℝ)) +
            (W : ℝ) ^ 2 + (W : ℝ) * (L_hr : ℝ)) by ring,
      show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
      show 10 ^ 25 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 25 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
  -- Group 2: `(B1 + 1) * (J * ((ρ1 + 1) * (h * (ρ3 + 1) * (W^2 + chMax) + e * dyadicMaxLevelMulTime + e * (e + 1) * (h * Q * W + h * TmW)) + (e + 2) * h * TmW) + (e + 2) * J * h * Q * W)`
  have hG2 : ((p.B1 : ℝ) + 1) *
      ((cpJ cp : ℝ) * (((ρ1 : ℝ) + 1) * (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
          (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
          (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
        ((e : ℝ) + 2) * h * (TmW : ℝ)) +
      ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) ≤
      10 ^ 26 * Cm * Tgt := by
    have he1 : (e : ℝ) + 1 ≤ 41 * l2 := by linarith only [c.he_hi, c.hl2]
    have he2 : (e : ℝ) + 2 ≤ 42 * l2 := by linarith only [c.he_hi, c.hl2]
    have hA : (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
        (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ)) ≤
        2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 := by
      have h1 : (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) ≤
          1.2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 := by
        have ha := mul_le_mul c.he_hi c.hDyMulT_hi (by positivity) (by positivity)
        have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_near_hi (show 0 ≤ 40 * l2 * (10 ^ 5 * Cm * h * (p.Q : ℝ)) by positivity)) (show 0 ≤ l2 * l3 by positivity)
        linarith only [ha, hb, show 40 * l2 * (10 ^ 5 * Cm * h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3) =
                    40 * l2 * (10 ^ 5 * Cm * h * (p.Q : ℝ)) * (cpB3 cp : ℝ) * (l2 * l3) by ring,
                  show 40 * l2 * (10 ^ 5 * Cm * h * (p.Q : ℝ)) * (300 * l1) * (l2 * l3) =
                    1.2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 by ring]
      have h2 : (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ)) ≤
          10 ^ 7 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 := by
        have ha := mul_le_mul (mul_le_mul c.he_hi he1 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left c.hW_hi (show 0 ≤ h * (p.Q : ℝ) by positivity)) (by positivity) (by positivity)
        have hcm : (1 : ℝ) ≤ Cm * l3 := by nlinarith only [c.hCm1, c.hl3]
        have hb := mul_le_mul_of_nonneg_left hcm (show 0 ≤ 40 * l2 * (41 * l2) * (h * (p.Q : ℝ) * (4000 * l1)) by positivity)
        have hnn : 0 ≤ Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 := by positivity
        linarith only [ha, hb, hnn,
          show 40 * l2 * (41 * l2) * (h * (p.Q : ℝ) * (4000 * l1)) * (Cm * l3) =
            6.56 * 10 ^ 6 * (Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) by ring,
          show 10 ^ 7 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 =
            10 ^ 7 * (Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) by ring]
      have hnn : 0 ≤ Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 := by positivity
      linarith only [h1, h2, hnn,
        show 1.2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 = 1.2 * 10 ^ 9 * (Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) by ring,
        show 10 ^ 7 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 = 10 ^ 7 * (Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) by ring,
        show 2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3 = 2 * 10 ^ 9 * (Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) by ring]
    have hB : h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
        (e : ℝ) * ((e : ℝ) + 1) * (h * (TmW : ℝ)) ≤
        4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 := by
      have hW2c : (W : ℝ) ^ 2 + (chMax : ℝ) ≤ 1.7 * 10 ^ 7 * l1 ^ 2 := by nlinarith only [c.hW_hi, c.hChMax_hi, Nat.cast_nonneg (α := ℝ) W]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hrho3_1 hh_pos.le) hW2c (by positivity) (by positivity)
      have h1' : h * (2 * (p.W3 : ℝ) / l1 ^ 12) * (1.7 * 10 ^ 7 * l1 ^ 2) = 3.4 * 10 ^ 7 * h * (p.W3 : ℝ) / l1 ^ 10 := by
        field_simp [hl1_ne]; ring
      have h2 : (e : ℝ) * ((e : ℝ) + 1) * (h * (TmW : ℝ)) ≤ 10 ^ 6 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 := by
        have ha : (e : ℝ) * ((e : ℝ) + 1) * (TmW : ℝ) ≤ 2 * 10 ^ 12 * Cm * l1 * l2 ^ 3 := by
          have hm := mul_le_mul (mul_le_mul c.he_hi he1 (by positivity) (by positivity)) c.hTmW_hi (by positivity) (by positivity)
          have hnn : 0 ≤ Cm * l1 * l2 ^ 3 := by positivity
          linarith only [hm, hnn, show 40 * l2 * (41 * l2) * (10 ^ 9 * Cm * l1 * l2) = 1.64 * 10 ^ 12 * (Cm * l1 * l2 ^ 3) by ring,
            show 2 * 10 ^ 12 * Cm * l1 * l2 ^ 3 = 2 * 10 ^ 12 * (Cm * l1 * l2 ^ 3) by ring]
        have hb : 2 * 10 ^ 12 * l1 * l2 ^ 3 * l1 ^ 10 ≤ 10 ^ 6 * (p.W3 : ℝ) := by
          have h14 : l1 * l2 ^ 3 * l1 ^ 10 ≤ l1 ^ 14 := by
            have : l2 ^ 3 ≤ l1 ^ 3 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 3
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hl1_pos.le) (show 0 ≤ l1 ^ 10 by positivity)
            linarith [show l1 * l1 ^ 3 * l1 ^ 10 = l1 ^ 14 by ring]
          have hnum : (2 * 10 ^ 12 : ℝ) ≤ 10 ^ 6 * (20000 : ℝ) ^ 6 := by norm_num
          have h6 : (2 * 10 ^ 12 : ℝ) ≤ 10 ^ 6 * l1 ^ 6 := le_trans hnum (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) c.hl1 6) (by positivity))
          have := mul_le_mul h6 h14 (by positivity) (by positivity)
          linarith [show 10 ^ 6 * l1 ^ 6 * l1 ^ 14 = 10 ^ 6 * l1 ^ 20 by ring, hW3_20]
        rw [le_div_iff₀ (by positivity)]
        have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ Cm * h by positivity)
        have hd' := mul_le_mul_of_nonneg_left ha hh_pos.le
        have he' := mul_le_mul_of_nonneg_right hd' (show 0 ≤ l1 ^ 10 by positivity)
        linarith [show h * ((e : ℝ) * ((e : ℝ) + 1) * (TmW : ℝ)) * l1 ^ 10 = (e : ℝ) * ((e : ℝ) + 1) * (h * (TmW : ℝ)) * l1 ^ 10 by ring,
                  show h * (2 * 10 ^ 12 * Cm * l1 * l2 ^ 3) * l1 ^ 10 = Cm * h * (2 * 10 ^ 12 * l1 * l2 ^ 3 * l1 ^ 10) by ring,
                  show Cm * h * (10 ^ 6 * (p.W3 : ℝ)) = 10 ^ 6 * Cm * h * (p.W3 : ℝ) by ring]
      have hW310_nn : 0 ≤ h * (p.W3 : ℝ) / l1 ^ 10 := by positivity
      have h1cm : 3.4 * 10 ^ 7 * h * (p.W3 : ℝ) / l1 ^ 10 ≤ 3.4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 := by
        have hm := mul_le_mul_of_nonneg_left c.hCm1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.4 * 10 ^ 7) hW310_nn)
        linarith only [hm, show 3.4 * 10 ^ 7 * (h * (p.W3 : ℝ) / l1 ^ 10) * 1 = 3.4 * 10 ^ 7 * h * (p.W3 : ℝ) / l1 ^ 10 by ring,
          show 3.4 * 10 ^ 7 * (h * (p.W3 : ℝ) / l1 ^ 10) * Cm = 3.4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 by ring]
      have hCmW310 : 0 ≤ Cm * h * (p.W3 : ℝ) / l1 ^ 10 := by positivity
      linarith only [h1, h1', h1cm, h2, hCmW310,
        show 3.4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 = 3.4 * 10 ^ 7 * (Cm * h * (p.W3 : ℝ) / l1 ^ 10) by ring,
        show 10 ^ 6 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 = 10 ^ 6 * (Cm * h * (p.W3 : ℝ) / l1 ^ 10) by ring,
        show 4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10 = 4 * 10 ^ 7 * (Cm * h * (p.W3 : ℝ) / l1 ^ 10) by ring]
    have hP2a : ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) * (2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) ≤
        10 ^ 23 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) * (2 * 10 ^ 9 * Cm * h * (p.Q : ℝ) * l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 9 * Cm * ((p.B1 : ℝ) + 1) * (((ρ1 : ℝ) + 1) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 2 * l3 := by
        rw [hQ_eq]; field_simp [hW1_ne]; ring
      rw [hrew]
      have hrat : ((ρ1 : ℝ) + 1) / (p.W1 : ℝ) ≤ 2 * ((ρ1 : ℝ) / (p.W1 : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hrho1_1 hW1_pos.le
      have hpre := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 2 * 10 ^ 9 * Cm by positivity)) hrat (by positivity) (by positivity)) hhJ_W3 (by positivity) (by positivity)
      have htot := mul_le_mul_of_nonneg_right hpre (show 0 ≤ l1 * l2 ^ 2 * l3 by positivity)
      have hrew2 : 2 * 10 ^ 9 * Cm * (10001 * l2 ^ 2) * (2 * ((ρ1 : ℝ) / (p.W1 : ℝ))) *
          (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (l1 * l2 ^ 2 * l3) =
          640064 * 10 ^ 14 * Cm * ((p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3) +
          640064 * 10 ^ 9 * Cm * (((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3)) := by
        field_simp [hl1_ne]; ring
      have hd' : ((ρ1 : ℝ) / (p.W1 : ℝ)) * (h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3) ≤ (N : ℝ) / l1 ^ 3 := by
        have hr1 : (ρ1 : ℝ) / (p.W1 : ℝ) ≤ 1 := (div_le_one hW1_pos).mpr hrho1_le
        have hpoly : l1 * l2 ^ 4 * l3 ≤ l1 ^ 20 := by
          have ha' : l2 ^ 4 ≤ l1 ^ 4 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 4
          have hb' : l3 ≤ l1 := le_trans c.hl3_le_l2 c.hl2_le_l1
          have hc' := mul_le_mul (mul_le_mul_of_nonneg_left ha' hl1_pos.le) hb' hl3_pos.le (by positivity)
          exact le_trans (by linarith only [hc', show l1 * l1 ^ 4 * l1 = l1 ^ 6 by ring]) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 6 ≤ 20))
        have h1' : h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
          have := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ h * (p.W3 : ℝ) by positivity)
          linarith only [this, show h * (p.W3 : ℝ) * (l1 * l2 ^ 4 * l3) = h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 by ring]
        have h2' := mul_le_mul hr1 (le_trans h1' hhW3_poly) (by positivity) (by norm_num)
        linarith only [h2']
      have hT1m := mul_le_mul_of_nonneg_left hT1_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 640064 * 10 ^ 14) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 640064 * 10 ^ 9) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
      linarith only [htot, hrew2, hT1m, hdm, hCmT,
        show 2 * 10 ^ 9 * Cm * ((p.B1 : ℝ) + 1) * (((ρ1 : ℝ) + 1) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 9 * Cm * ((p.B1 : ℝ) + 1) * (((ρ1 : ℝ) + 1) / (p.W1 : ℝ)) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * l1 * l2 ^ 2 * l3 by ring,
        show 640064 * 10 ^ 14 * Cm * Tgt = 640064 * 10 ^ 14 * (Cm * Tgt) by ring,
        show 640064 * 10 ^ 9 * Cm * Tgt = 640064 * 10 ^ 9 * (Cm * Tgt) by ring,
        show 10 ^ 23 * Cm * Tgt = 10 ^ 23 * (Cm * Tgt) by ring]
    have hP2b : ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) * (4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10) ≤
        10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) := by
      have hrho_l1 : (ρ1 : ℝ) + 1 ≤ 2 * l1 := by linarith only [hrho1_le, c.hW1_hi, c.hl1]
      have hrew : ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) * (4 * 10 ^ 7 * Cm * h * (p.W3 : ℝ) / l1 ^ 10) =
          4 * 10 ^ 7 * Cm * ((p.B1 : ℝ) + 1) * ((ρ1 : ℝ) + 1) * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 10 := by ring
      rw [hrew]
      have ha := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 4 * 10 ^ 7 * Cm by positivity)) hrho_l1 (by positivity) (by positivity)) hhJ_W3 (by positivity) (by positivity)
      have hb := div_le_div_of_nonneg_right ha (show 0 ≤ l1 ^ 10 by positivity)
      have hrew2 : 4 * 10 ^ 7 * Cm * (10001 * l2 ^ 2) * (2 * l1) * (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / l1 ^ 10 =
          1280128 * 10 ^ 12 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 ^ 10) +
          1280128 * 10 ^ 7 * Cm * (h * (p.W3 : ℝ) * l2 ^ 2 / l1 ^ 9) := by field_simp [hl1_ne]; ring
      have hc : (p.L1 : ℝ) * l2 ^ 3 / l1 ^ 10 ≤ 4 * ((N : ℝ) / l1 ^ 3) := by
        have h1' : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith only [this]
        have h2' : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
        have h3' := div_le_div_of_nonneg_right (mul_le_mul h1' h2' (by positivity) (by positivity)) (show 0 ≤ l1 ^ 10 by positivity)
        have h4' : 4 * (N : ℝ) * l1 ^ 2 / l1 ^ 10 = 4 * ((N : ℝ) / l1 ^ 8) := by field_simp [hl1_ne]
        have h8 := hPow_to_3 8 (by decide)
        linarith only [h3', h4', h8, show ((p.L1 : ℝ) * l2 * l2 ^ 2) / l1 ^ 10 = (p.L1 : ℝ) * l2 ^ 3 / l1 ^ 10 by ring]
      have hd' : h * (p.W3 : ℝ) * l2 ^ 2 / l1 ^ 9 ≤ (N : ℝ) / l1 ^ 3 := by
        have : h * (p.W3 : ℝ) * l2 ^ 2 / l1 ^ 9 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
          rw [div_le_iff₀ (by positivity)]
          have : l2 ^ 2 ≤ l1 ^ 29 := le_trans (by nlinarith only [c.hl2_le_l1, c.hl2]) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 2 ≤ 29))
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ h * (p.W3 : ℝ) by positivity)
          linarith only [this, show h * (p.W3 : ℝ) * l1 ^ 20 * l1 ^ 9 = h * (p.W3 : ℝ) * l1 ^ 29 by ring]
        linarith only [this, hhW3_poly]
      have hcm := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1280128 * 10 ^ 12) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left hd' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1280128 * 10 ^ 7) hCm_nn)
      have hN3_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 3) := mul_nonneg hCm_nn (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hb, hrew2, hcm, hdm, hN3_nn,
        show 1280128 * 10 ^ 12 * Cm * (4 * ((N : ℝ) / l1 ^ 3)) = 5120512 * 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 1280128 * 10 ^ 7 * Cm * ((N : ℝ) / l1 ^ 3) = 1280128 * 10 ^ 7 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring,
        show 10 ^ 20 * Cm * ((N : ℝ) / l1 ^ 3) = 10 ^ 20 * (Cm * ((N : ℝ) / l1 ^ 3)) by ring]
    have hP2c : ((p.B1 : ℝ) + 1) * (((cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ))) +
        ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) ≤ 10 ^ 20 * Cm * Tgt := by
      have hW3_ge1 : (1 : ℝ) ≤ (p.W3 : ℝ) := by
        exact_mod_cast ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
      have h2 : ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ) ≤
          6 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 2 / l1) + 3 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 * l2) := by
        have hrew : ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ) =
            ((e : ℝ) + 2) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (W : ℝ) := by ring
        rw [hrew]
        have ha := mul_le_mul (mul_le_mul he2 hhQJ_le (by positivity) (by positivity)) c.hW_hi (by positivity) (by positivity)
        have hrew2 : 42 * l2 * (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (4000 * l1) =
            5.376 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 2 / l1) + 2.688 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 * l2) := by
          field_simp [hl1_ne]; ring
        have hnn1 : 0 ≤ (p.L1 : ℝ) * l2 ^ 2 / l1 := by positivity
        have hnn2 : 0 ≤ h * (p.W3 : ℝ) * l1 * l2 := by positivity
        linarith only [ha, hrew2, hnn1, hnn2]
      have h1_strong : (cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) ≤ 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 5) := by
        have ha : ((e : ℝ) + 2) * (TmW : ℝ) ≤ 4.2 * 10 ^ 10 * Cm * l1 * l2 ^ 2 := by
          have := mul_le_mul he2 c.hTmW_hi (by positivity) (by positivity)
          linarith only [this, show 42 * l2 * (10 ^ 9 * Cm * l1 * l2) = 4.2 * 10 ^ 10 * Cm * l1 * l2 ^ 2 by ring]
        have hb : (cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ)) =
            (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (((e : ℝ) + 2) * (TmW : ℝ)) / (p.W3 : ℝ) := by
          field_simp [hW3_ne]
        rw [hb]
        have hc := div_le_div_of_nonneg_right (mul_le_mul hhJ_W3 ha (by positivity) (by positivity)) hW3_pos.le
        have hd' : (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (4.2 * 10 ^ 10 * Cm * l1 * l2 ^ 2) / (p.W3 : ℝ) =
            6.72 * 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / (p.W3 : ℝ)) + 6.72 * 10 ^ 11 * Cm * (h * l1 * l2 ^ 2) := by
          field_simp [hW3_ne, hl1_ne]; ring
        have h18_4 : (p.L1 : ℝ) * l2 ^ 3 / (p.W3 : ℝ) ≤ 4 * ((N : ℝ) / l1 ^ 18) := by
          have h1' : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith only [this]
          have h2' : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
          have h3' := div_le_div₀ (by positivity) (mul_le_mul h1' h2' (by positivity) (by positivity)) (by positivity) hW3_20
          have h4' : 4 * (N : ℝ) * l1 ^ 2 / l1 ^ 20 = 4 * ((N : ℝ) / l1 ^ 18) := by field_simp [hl1_ne]
          linarith only [h3', h4', show ((p.L1 : ℝ) * l2 * l2 ^ 2) / (p.W3 : ℝ) = (p.L1 : ℝ) * l2 ^ 3 / (p.W3 : ℝ) by ring]
        have hbig13 : (6.72 * 10 ^ 16 : ℝ) * 4 ≤ l1 ^ 13 := by
          have : (6.72 * 10 ^ 16 : ℝ) * 4 ≤ (20000 : ℝ) ^ 13 := by norm_num
          exact le_trans this (pow_le_pow_left₀ (by norm_num) c.hl1 13)
        have hpart1 : 6.72 * 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / (p.W3 : ℝ)) ≤ Cm * ((N : ℝ) / l1 ^ 5) := by
          have ha' := mul_le_mul_of_nonneg_left h18_4 (show 0 ≤ 6.72 * 10 ^ 16 * Cm by positivity)
          have hrew' : 6.72 * 10 ^ 16 * Cm * (4 * ((N : ℝ) / l1 ^ 18)) =
              ((6.72 * 10 ^ 16 * 4) / l1 ^ 13) * (Cm * ((N : ℝ) / l1 ^ 5)) := by field_simp [hl1_ne]
          have hle1 : (6.72 * 10 ^ 16 * 4) / l1 ^ 13 ≤ 1 := (div_le_one (by positivity)).mpr hbig13
          have hm := mul_le_mul_of_nonneg_right hle1 (show 0 ≤ Cm * ((N : ℝ) / l1 ^ 5) by positivity)
          linarith only [ha', hrew', hm]
        have he2' : h * l1 * l2 ^ 2 ≤ (N : ℝ) / l1 ^ 5 := by
          have h2' : l1 * l2 ^ 2 * l1 ^ 2 ≤ l1 ^ 20 := by
            have : l1 * l2 ^ 2 * l1 ^ 2 ≤ l1 ^ 5 := by
              have : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hl1_pos.le) (show 0 ≤ l1 ^ 2 by positivity)
              linarith only [this, show l1 * l1 ^ 2 * l1 ^ 2 = l1 ^ 5 by ring]
            exact le_trans this (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 5 ≤ 20))
          rw [le_div_iff₀ (by positivity)]
          have h3' : h * l1 * l2 ^ 2 * l1 ^ 2 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hW3_ge1 hh_pos.le) h2' (by positivity) (by positivity)
            linarith only [this, show h * 1 * (l1 * l2 ^ 2 * l1 ^ 2) = h * l1 * l2 ^ 2 * l1 ^ 2 by ring]
          have h4' := le_trans h3' hhW3_poly
          have h5' := (le_div_iff₀ (by positivity)).mp h4'
          linarith only [h5', show h * l1 * l2 ^ 2 * l1 ^ 2 * l1 ^ 3 = h * l1 * l2 ^ 2 * l1 ^ 5 by ring]
        have he2m := mul_le_mul_of_nonneg_left he2' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6.72 * 10 ^ 11) hCm_nn)
        have hN5_nn : 0 ≤ Cm * ((N : ℝ) / l1 ^ 5) := by positivity
        linarith only [hc, hd', hpart1, he2m, hN5_nn,
          show 6.72 * 10 ^ 11 * Cm * ((N : ℝ) / l1 ^ 5) = 6.72 * 10 ^ 11 * (Cm * ((N : ℝ) / l1 ^ 5)) by ring,
          show 10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 5) = 10 ^ 12 * (Cm * ((N : ℝ) / l1 ^ 5)) by ring]
      have h3' := mul_le_mul hB11 (add_le_add h1_strong h2) (by positivity) (by positivity)
      have hrew : 10001 * l2 ^ 2 * (10 ^ 12 * Cm * ((N : ℝ) / l1 ^ 5) +
          (6 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 2 / l1) + 3 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 * l2))) =
          10001 * 10 ^ 12 * Cm * (l2 ^ 2 * ((N : ℝ) / l1 ^ 5)) +
          60006 * 10 ^ 14 * ((p.L1 : ℝ) * l2 ^ 4 / l1) +
          30003 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 * l2 ^ 3) := by ring
      have ha' : l2 ^ 2 * ((N : ℝ) / l1 ^ 5) ≤ (N : ℝ) / l1 ^ 3 := by
        have : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ (N : ℝ) / l1 ^ 5 by positivity)
        have hrew' : l1 ^ 2 * ((N : ℝ) / l1 ^ 5) = (N : ℝ) / l1 ^ 3 := by field_simp [hl1_ne]
        linarith only [this, hrew']
      have hb' : (p.L1 : ℝ) * l2 ^ 4 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        calc (p.L1 : ℝ) * l2 ^ 4 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 4 ≤ 6)) (Nat.cast_nonneg _)) hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hc' : h * (p.W3 : ℝ) * l1 * l2 ^ 3 ≤ (N : ℝ) / l1 ^ 3 := by
        have : l1 * l2 ^ 3 ≤ l1 ^ 20 := by
          have : l1 * l2 ^ 3 ≤ l1 ^ 4 := by
            have hl3 : l2 ^ 3 ≤ l1 ^ 3 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 3
            have hm := mul_le_mul_of_nonneg_left hl3 hl1_pos.le
            linarith only [hm, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
          exact le_trans this (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 4 ≤ 20))
        exact le_trans (by have := mul_le_mul_of_nonneg_left this (show 0 ≤ h * (p.W3 : ℝ) by positivity); linarith only [this, show h * (p.W3 : ℝ) * (l1 * l2 ^ 3) = h * (p.W3 : ℝ) * l1 * l2 ^ 3 by ring]) hhW3_poly
      have hTgt_nn : 0 ≤ Tgt := le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le
      have ham := mul_le_mul_of_nonneg_left (le_trans ha' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10001 * 10 ^ 12) hCm_nn)
      have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hCm1
      have hbm : (p.L1 : ℝ) * l2 ^ 4 / l1 ≤ Cm * Tgt := le_trans (le_trans hb' hT2_le) hT_cm
      have hcm : h * (p.W3 : ℝ) * l1 * l2 ^ 3 ≤ Cm * Tgt := le_trans (le_trans hc' hT3_le) hT_cm
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [h3', hrew, ham, hbm, hcm, hCmT,
        show 10001 * 10 ^ 12 * Cm * Tgt = 10001 * 10 ^ 12 * (Cm * Tgt) by ring,
        show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring]
    have hsplit : ((p.B1 : ℝ) + 1) *
        ((cpJ cp : ℝ) * (((ρ1 : ℝ) + 1) * (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
            (e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
            (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ) + h * (TmW : ℝ))) +
          ((e : ℝ) + 2) * h * (TmW : ℝ)) +
        ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) =
        ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) *
          (((e : ℝ) * (dyadicMaxLevelMulTime M p.Q e (cpB3 cp) : ℝ) +
            (e : ℝ) * ((e : ℝ) + 1) * (h * (p.Q : ℝ) * (W : ℝ))) +
          (h * ((ρ3 : ℝ) + 1) * ((W : ℝ) ^ 2 + (chMax : ℝ)) +
            (e : ℝ) * ((e : ℝ) + 1) * (h * (TmW : ℝ)))) +
        ((p.B1 : ℝ) + 1) * (((cpJ cp : ℝ) * (((e : ℝ) + 2) * h * (TmW : ℝ))) +
          ((e : ℝ) + 2) * (cpJ cp : ℝ) * h * (p.Q : ℝ) * (W : ℝ)) := by ring
    rw [hsplit]
    have hAB := mul_le_mul_of_nonneg_left (add_le_add hA hB) (show 0 ≤ ((p.B1 : ℝ) + 1) * (cpJ cp : ℝ) * ((ρ1 : ℝ) + 1) by positivity)
    rw [mul_add] at hAB
    have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 20) hCm_nn)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
    linarith only [hAB, hP2a, hP2b, hP2c, hT3m, hCmT,
      show 10 ^ 23 * Cm * Tgt = 10 ^ 23 * (Cm * Tgt) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  exact ⟨hG1, hG2⟩

set_option maxHeartbeats 2400000 in
private lemma thm2_h3NearBT_G34
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    (X yI : ℕ)
    (hNB : (h3NearNumBad (thm2NearConvParams (computeSieveParams N)) X (computeSieveParams N).L1 yI
      (thm2NearE (computeSieveParams N)) (thm2NearL2 (computeSieveParams N)) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let cp := thm2NearConvParams p
    let e := thm2NearE p
    let L2 := thm2NearL2 p
    let W := thm2WorkW p
    let ρ1 := PrimeMTM.rho p.W1
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    let h : ℝ := ((2 ^ e : ℕ) : ℝ)
    let numW1 := p.L1 / p.W1
    let cc := L2 / (p.W1 + p.W1)
    let numW3 := (L2 + L2) / p.W3
    let L_QJ := Nat.log 2 (p.Q + 1) + 4
    let L_out := (natEnc p.B1).length + (natEnc p.Q).length + 4
    let TmS1 := mulTimeBound M (3 * cpJ cp * cpB3 cp)
    let TmW := mulTimeBound M (6000 * W)
    let numBadTot := h3NearNumBad cp X p.L1 yI e L2
    let L_fl := Nat.log 2 (2 * p.B2 * numBadTot + 1) + 2
    let Tgt : ℝ := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
    (((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) ≤
      10 ^ 26 * Cm * Tgt) ∧
    (h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) +
      ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
      ((p.B1 : ℝ) + 1) * (h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2 + (cc : ℝ)) +
        (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ))) +
      ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 26 * Cm * Tgt) := by
  set p := computeSieveParams N
  set cp := thm2NearConvParams p
  set e := thm2NearE p; set L2 := thm2NearL2 p; set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h : ℝ := ((2 ^ e : ℕ) : ℝ)
  set Tgt := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, hh_pos,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, hl1_k, hL1_k, hrho1_1, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hlq := ctx_logQ_Lout_le c; dsimp only at hlq
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.1
    exact_mod_cast this
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by positivity
    linarith
  have hT2_le : (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 := by positivity
    have : 0 ≤ (N : ℝ) / l1 ^ 3 := by positivity
    linarith
  have hT1_le : (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 ≤ Tgt := by
    have : 0 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3 := by positivity
    linarith
  have hPow_to_3 : ∀ d : ℕ, 3 ≤ d → (N : ℝ) / l1 ^ d ≤ (N : ℝ) / l1 ^ 3 := fun d hd =>
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by linarith [c.hl1]) hd)
  have hh_l1 : h ≤ 10 ^ 7 * l1 ^ 10 := by
    have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
    linarith [c.h2e_hi]
  have hhW3_poly : h * (p.W3 : ℝ) * l1 ^ 20 ≤ (N : ℝ) / l1 ^ 3 := by
    have ha : h * (p.W3 : ℝ) * l1 ^ 20 ≤ 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 := by
      have h1 := mul_le_mul hh_l1 (le_trans c.hW3_N hN16) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ l1 ^ 20 by positivity)
      linarith [show 10 ^ 7 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) * l1 ^ 20 = 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 by ring]
    have hrew : 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 = 10 ^ 7 * ((N : ℝ) / l1 ^ 120) := by
      field_simp [hl1_ne]
    have h120 : 10 ^ 7 * ((N : ℝ) / l1 ^ 120) ≤ (N : ℝ) / l1 ^ 3 := by
      have h7 : (10 ^ 7 : ℝ) ≤ l1 ^ 117 := by
        have : (10 ^ 7 : ℝ) ≤ (20000 : ℝ) ^ 117 := by norm_num
        exact le_trans this (pow_le_pow_left₀ (by norm_num) c.hl1 117)
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hl1_pos 120) (pow_pos hl1_pos 3)]
      have hmul := mul_le_mul_of_nonneg_left h7 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hmul, show (N : ℝ) * l1 ^ 3 * l1 ^ 117 = (N : ℝ) * l1 ^ 120 by ring,
        show 10 ^ 7 * (N : ℝ) * l1 ^ 3 = (N : ℝ) * l1 ^ 3 * 10 ^ 7 by ring]
    linarith only [ha, hrew, h120]
  have hL1_le_N : (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : 4 * (N : ℝ) / l2 ≤ 2 * (N : ℝ) := by rw [div_le_iff₀ hl2_pos]; nlinarith only [c.hl2, hN_pos]
    linarith only [c.hL1_hi, this]
  have hhJ_W3 : h * (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right c.hJ_near_hi hW3_pos.le
    have h2 : (32 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) * (p.W3 : ℝ) =
        32 * (p.L1 : ℝ) * (1 / (p.B2 : ℝ)) + 16 * h * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 32 * (p.L1 : ℝ) by positivity)
    linarith only [h1, h3, show 32 * (p.L1 : ℝ) * (50000 * l2 / l1) = 1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 by ring]
  have hhQJ_le : h * (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ) := by
    have h1 : h * (p.Q : ℝ) * (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hhJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (2000 / l1) =
        3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 32000 * h * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 32000 * h * (p.W3 : ℝ) / l1 ≤ 16 * h * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hl1, mul_nonneg hh_pos.le hW3_pos.le]
    linarith only [h2, h3, h4]
  have hB11 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by nlinarith only [c.hB1_hi, c.hl2]
  have hhc_le : h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 1.6 * 10 ^ 4 * (p.L1 : ℝ) / l1 := by
    have h1 : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ (L2 : ℝ) / (2 * (p.W1 : ℝ)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (p.W1 : ℝ))]
      have := Nat.div_mul_le_self L2 (p.W1 + p.W1)
      have hcast : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) * ((p.W1 + p.W1 : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h2eL2 : h * (L2 : ℝ) ≤ 16 * (p.L1 : ℝ) := by
      have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * p.L1 : ℕ) : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.1
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
    have h3 : h * ((L2 : ℝ) / (2 * (p.W1 : ℝ))) = (h * (L2 : ℝ)) / 2 * (1 / (p.W1 : ℝ)) := by ring
    rw [h3] at h2
    have h4 := mul_le_mul (show (h * (L2 : ℝ)) / 2 ≤ 8 * (p.L1 : ℝ) by linarith) hW1_inv (by positivity) (by positivity)
    linarith [show 8 * (p.L1 : ℝ) * (2000 / l1) = 1.6 * 10 ^ 4 * (p.L1 : ℝ) / l1 by ring]
  have hhQnumW3 : h * (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 6.4 * 10 ^ 4 * (p.L1 : ℝ) / l1 := by
    have h1 : (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 2 * (L2 : ℝ) / (p.W3 : ℝ) := by
      rw [le_div_iff₀ hW3_pos]
      have := Nat.div_mul_le_self (L2 + L2) p.W3
      have hcast : (((L2 + L2) / p.W3 : ℕ) : ℝ) * (p.W3 : ℝ) ≤ ((L2 + L2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h2eL2 : h * (L2 : ℝ) ≤ 16 * (p.L1 : ℝ) := by
      have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * p.L1 : ℕ) : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.1
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ h * (p.Q : ℝ) by positivity)
    have h3 : h * (p.Q : ℝ) * (2 * (L2 : ℝ) / (p.W3 : ℝ)) = 2 * (h * (L2 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
    rw [h3] at h2
    have h4 := mul_le_mul (show 2 * (h * (L2 : ℝ)) ≤ 32 * (p.L1 : ℝ) by linarith) hW1_inv (by positivity) (by positivity)
    linarith [show 32 * (p.L1 : ℝ) * (2000 / l1) = 6.4 * 10 ^ 4 * (p.L1 : ℝ) / l1 by ring]
  have hnumW1 : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
    have h1 : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
    have h2 := mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
    linarith only [h1, h2, show (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) = (p.L1 : ℝ) / (p.W1 : ℝ) by ring, show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
  set numW1 := p.L1 / p.W1; set cc := L2 / (p.W1 + p.W1); set numW3 := (L2 + L2) / p.W3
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
  set numBadTot := h3NearNumBad cp X p.L1 yI e L2
  set L_fl := Nat.log 2 (2 * p.B2 * numBadTot + 1) + 2
  have hLQJ : (L_QJ : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_QJ]; push_cast; exact hlq.1
  have hLout : (L_out : ℝ) ≤ 100 * l2 * l3 := by dsimp only [L_out]; push_cast; exact hlq.2.1
  -- Logarithmic factors are all `≤ 30 * l1`:
  have hNbig : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by
    have h20 : (10 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
    have hp : (10 : ℝ) ^ 20 ≤ (Real.exp 10) ^ 20 := pow_le_pow_left₀ (by norm_num) h20 20
    rw [← Real.exp_nat_mul] at hp
    have hp' : (10 : ℝ) ^ 20 ≤ Real.exp 200 := by
      have : ((20 : ℕ) : ℝ) * 10 = 200 := by norm_num
      rwa [this] at hp
    have he : Real.exp 200 ≤ Real.exp 20000 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 20000 ≤ (N : ℝ) := le_trans (Real.exp_le_exp.mpr c.hl1) (le_of_eq (Real.exp_log hN_pos))
    have h3 : (10 ^ 12 : ℝ) ≤ 10 ^ 20 := by norm_num
    linarith only [h3, hp', he, h2]
  have hlog_bd : (L_N : ℝ) ≤ 10 * l1 ∧ (L_rJ : ℝ) ≤ 20 * l1 ∧ (L_hJ : ℝ) ≤ 21 * l1 ∧
      (L_hr : ℝ) ≤ 10 * l1 ∧ (L_fl : ℝ) ≤ 10 * l1 := by
    have hNsq : (10 ^ 12 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hNbig]
    have hNcb : (10 ^ 12 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by nlinarith only [hNsq, hNbig]
    have hN4_ge : (10 ^ 12 : ℝ) ^ 3 * (N : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith only [hNcb, hN_pos]
    have hL2_le_N : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : (L2 : ℝ) ≤ 2 * (p.L1 : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.1
      linarith only [h1, hL1_le_N]
    have hJ_le_8N : (cpJ cp : ℝ) ≤ 8 * (N : ℝ) := by
      have h1 : (cpJ cp : ℝ) ≤ 4 * (p.n : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.2.2
      have hn : (p.n : ℝ) ≤ 2 * (N : ℝ) := c.hn_hi
      linarith only [h1, hn]
    have h2e_le_2N : ((2 ^ e : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : ((2 ^ e : ℕ) : ℝ) ≤ (p.n : ℝ) := Nat.cast_le.mpr (ctx_guard_facts c).1
      have hn : (p.n : ℝ) ≤ 2 * (N : ℝ) := c.hn_hi
      linarith only [h1, hn]
    have hρ3_le_N : (ρ3 : ℝ) ≤ (N : ℝ) := by
      have hW3_ge1 : 1 ≤ p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
      have h1 : (ρ3 : ℝ) ≤ (p.W3 : ℝ) := by exact_mod_cast rho_le_self hW3_ge1
      have h2 : (p.W3 : ℝ) ≤ (N : ℝ) := le_trans c.hW3_N (by
        calc (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _)
      linarith only [h1, h2]
    have hN1 : (L_N : ℝ) ≤ 10 * l1 := by
      dsimp only [L_N]; push_cast
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hsq : (Nat.sqrt L2 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast Nat.sqrt_le_self L2
      dsimp only [Nblk]; push_cast; linarith only [hsq, hL2_le_N, hNbig, hN4_ge]
    have hJ1 : ((Nat.log 2 (cpJ cp + 1) : ℝ) + 2) ≤ 10 * l1 :=
      natLog2_add_le_four_l1 c.hl1 (by push_cast; linarith only [hJ_le_8N, hNbig, hN4_ge])
    have hr1 : ((Nat.log 2 (ρ3 + 1) : ℝ) + 2) ≤ 10 * l1 :=
      natLog2_add_le_four_l1 c.hl1 (by push_cast; linarith only [hρ3_le_N, hNbig, hN4_ge])
    have h2e_pow : (2 : ℝ) ^ e ≤ 2 * (N : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2e_le_2N
    have hh1 : ((Nat.log 2 (2 ^ e + 1) : ℝ) + 2) ≤ 10 * l1 :=
      natLog2_add_le_four_l1 c.hl1 (by push_cast; linarith only [h2e_pow, hNbig, hN4_ge])
    have hhr1 : (L_hr : ℝ) ≤ 10 * l1 := by
      dsimp only [L_hr]; push_cast
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hmul : 2 * (2 : ℝ) ^ e * ((ρ3 : ℝ) + 1) ≤ 4 * (N : ℝ) * ((N : ℝ) + 1) := by
        have h1 : 2 * (2 : ℝ) ^ e ≤ 4 * (N : ℝ) := by linarith only [h2e_pow]
        have h2 : (ρ3 : ℝ) + 1 ≤ (N : ℝ) + 1 := by linarith only [hρ3_le_N]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hN2 : 4 * (N : ℝ) * ((N : ℝ) + 1) + 1 ≤ (N : ℝ) ^ 4 := by
        have ha : 4 * (N : ℝ) * ((N : ℝ) + 1) ≤ 8 * (N : ℝ) ^ 2 := by nlinarith only [hNbig]
        nlinarith only [ha, hNsq, hNbig, hN4_ge]
      push_cast; linarith only [hmul, hN2]
    have hfl1 : (L_fl : ℝ) ≤ 10 * l1 := by
      dsimp only [L_fl]; push_cast
      refine natLog2_add_le_four_l1 c.hl1 ?_
      have hnb_N : (numBadTot : ℝ) ≤ 2 * 10 ^ 10 * (N : ℝ) := by
        have ha : (N : ℝ) / l1 ^ 140 ≤ (N : ℝ) := div_le_self hN_pos.le (one_le_pow₀ (by linarith only [c.hl1]))
        have hb : l1 ^ 10 ≤ (N : ℝ) := by
          have h10 : l1 ^ 10 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
          linarith only [h10, h150, hN4]
        have hNB' : (numBadTot : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := hNB
        linarith only [hNB', ha, hb]
      have hl1_N : l1 ≤ (N : ℝ) := by
        have h := Real.add_one_le_exp l1
        have heq : Real.exp l1 = (N : ℝ) := Real.exp_log hN_pos
        linarith only [h, heq]
      have ha : (p.B2 : ℝ) * (numBadTot : ℝ) ≤ (N : ℝ) * (2 * 10 ^ 10 * (N : ℝ)) :=
        mul_le_mul (le_trans c.hB2_hi hl1_N) hnb_N (Nat.cast_nonneg _) hN_pos.le
      have hN2 : 2 * ((N : ℝ) * (2 * 10 ^ 10 * (N : ℝ))) + 1 ≤ (N : ℝ) ^ 4 := by
        nlinarith only [hNsq, hNbig, hN4_ge]
      push_cast; linarith only [ha, hN2]
    exact ⟨hN1, by dsimp only [L_rJ]; push_cast; linarith only [hJ1, hr1],
      by dsimp only [L_hJ]; push_cast; linarith only [hh1, hJ1, c.hl1], hhr1, hfl1⟩
  -- Group 3: `(B1 + 1) * h * Q * (TmS1 + J * (TmW + W) * L_QJ)`
  have hG3 : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) ≤
      10 ^ 26 * Cm * Tgt := by
    have h1 : (TmS1 : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c.hB3_near_hi (show 0 ≤ 20 * Cm * (cpJ cp : ℝ) by positivity)) (Real.rpow_nonneg hl1_pos.le (1 - κ'))
      linarith [c.hTmS1_near_hi, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 ^ (1 - κ') = 6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') by ring]
    have h2 : (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ) ≤ 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 := by
      have ha : (TmW : ℝ) + (W : ℝ) ≤ 2 * 10 ^ 9 * Cm * l1 * l2 := by
        have h4 : (4000 : ℝ) ≤ 10 ^ 9 * Cm * l2 := by nlinarith only [c.hCm1, c.hl2]
        have hW' : (W : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := by
          have hm := mul_le_mul_of_nonneg_right h4 hl1_pos.le
          linarith only [c.hW_hi, hm, show 10 ^ 9 * Cm * l2 * l1 = 10 ^ 9 * Cm * l1 * l2 by ring]
        linarith only [c.hTmW_hi, hW']
      have hb := mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (cpJ cp))) hLQJ (by positivity) (by positivity)
      linarith only [hb, show (cpJ cp : ℝ) * (2 * 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) = 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3 by ring]
    have hP3a : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) ≤ 10 ^ 20 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l1 ^ (1 - κ') := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 6000 * Cm by positivity)) hhQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l1 ^ (1 - κ') by positivity)
      have hb : 6000 * Cm * (10001 * l2 ^ 2) * (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          192019.2 * 10 ^ 12 * Cm * ((p.L1 : ℝ) * l2 ^ 3 * (l1 ^ (1 - κ') / l1)) +
          960096 * 10 ^ 3 * Cm * (h * (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ')) := by field_simp [hl1_ne]; ring
      have hpow_simp : l1 ^ (1 - κ') / l1 = 1 / l1 ^ κ' := by
        have hl1_p : 0 < l1 := hl1_pos
        rw [Real.rpow_sub hl1_p, Real.rpow_one]; field_simp [hl1_ne, (Real.rpow_pos_of_pos hl1_p κ').ne']
      have hc : (p.L1 : ℝ) * l2 ^ 3 * (l1 ^ (1 - κ') / l1) ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        rw [hpow_simp, mul_one_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [c.hl2]) (by decide : 3 ≤ 6)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hl1_pos.le _)
      have hd' : h * (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ (N : ℝ) / l1 ^ 3 := by
        have h1' : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [c.hl1]) (by linarith [c.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have h2' : l2 ^ 2 * l1 * l1 ^ (1 - κ') ≤ l1 ^ 20 := by
          have : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
          have := mul_le_mul (mul_le_mul_of_nonneg_right this hl1_pos.le) h1' (Real.rpow_nonneg hl1_pos.le _) (by positivity)
          exact le_trans (by linarith [show l1 ^ 2 * l1 * l1 = l1 ^ 4 by ring]) (pow_le_pow_right₀ (by linarith [c.hl1]) (by decide : 4 ≤ 20))
        exact le_trans (by have := mul_le_mul_of_nonneg_left h2' (show 0 ≤ h * (p.W3 : ℝ) by positivity); linarith only [this, show h * (p.W3 : ℝ) * (l2 ^ 2 * l1 * l1 ^ (1 - κ')) = h * (p.W3 : ℝ) * l2 ^ 2 * l1 * l1 ^ (1 - κ') by ring]) hhW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 192019.2 * 10 ^ 12) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 960096 * 10 ^ 3) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 6000 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l1 ^ (1 - κ')) =
          6000 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l1 ^ (1 - κ') by ring,
        show 192019.2 * 10 ^ 12 * Cm * Tgt = 192019.2 * 10 ^ 12 * (Cm * Tgt) by ring,
        show 960096 * 10 ^ 3 * Cm * Tgt = 960096 * 10 ^ 3 * (Cm * Tgt) by ring,
        show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring]
    have hP3b : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) ≤ 10 ^ 25 * Cm * Tgt := by
      have hrew : ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 * l3 := by ring
      rw [hrew]
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hB11 (show 0 ≤ 2 * 10 ^ 11 * Cm by positivity)) hhQJ_le (by positivity) (by positivity)) (show 0 ≤ l1 * l2 ^ 2 * l3 by positivity)
      have hb : 2 * 10 ^ 11 * Cm * (10001 * l2 ^ 2) * (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (l1 * l2 ^ 2 * l3) =
          64006.4 * 10 ^ 20 * Cm * ((p.L1 : ℝ) * l2 ^ 5 * l3 / l1) +
          320032 * 10 ^ 11 * Cm * (h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3) := by field_simp [hl1_ne]; ring
      have hc : (p.L1 : ℝ) * l2 ^ 5 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        have hnum : (p.L1 : ℝ) * l2 ^ 5 * l3 ≤ (p.L1 : ℝ) * l2 ^ 6 := by
          have := mul_le_mul_of_nonneg_left c.hl3_le_l2 (show 0 ≤ (p.L1 : ℝ) * l2 ^ 5 by positivity)
          linarith only [this, show (p.L1 : ℝ) * l2 ^ 5 * l2 = (p.L1 : ℝ) * l2 ^ 6 by ring]
        calc (p.L1 : ℝ) * l2 ^ 5 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 := div_le_div_of_nonneg_right hnum hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hd' : h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
        have hpoly : l1 * l2 ^ 4 * l3 ≤ l1 ^ 20 := by
          have ha' : l2 ^ 4 ≤ l1 ^ 4 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 4
          have hb' : l3 ≤ l1 := le_trans c.hl3_le_l2 c.hl2_le_l1
          have hc' := mul_le_mul (mul_le_mul_of_nonneg_left ha' hl1_pos.le) hb' hl3_pos.le (by positivity)
          exact le_trans (by linarith only [hc', show l1 * l1 ^ 4 * l1 = l1 ^ 6 by ring]) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 6 ≤ 20))
        exact le_trans (by have := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ h * (p.W3 : ℝ) by positivity); linarith only [this, show h * (p.W3 : ℝ) * (l1 * l2 ^ 4 * l3) = h * (p.W3 : ℝ) * l1 * l2 ^ 4 * l3 by ring]) hhW3_poly
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64006.4 * 10 ^ 20) hCm_nn)
      have hdm := mul_le_mul_of_nonneg_left (le_trans hd' hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 320032 * 10 ^ 11) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
      linarith only [ha, hb, hcm, hdm, hCmT,
        show 2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * (l1 * l2 ^ 2 * l3) =
          2 * 10 ^ 11 * Cm * ((p.B1 : ℝ) + 1) * (h * (p.Q : ℝ) * (cpJ cp : ℝ)) * l1 * l2 ^ 2 * l3 by ring,
        show 64006.4 * 10 ^ 20 * Cm * Tgt = 64006.4 * 10 ^ 20 * (Cm * Tgt) by ring,
        show 320032 * 10 ^ 11 * Cm * Tgt = 320032 * 10 ^ 11 * (Cm * Tgt) by ring,
        show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring]
    have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) by positivity)
    rw [mul_add] at hsum
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
    linarith only [hsum, hP3a, hP3b, hCmT,
      show ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * ((TmS1 : ℝ) + (cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) =
        ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (TmS1 : ℝ) + ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * ((cpJ cp : ℝ) * ((TmW : ℝ) + (W : ℝ)) * (L_QJ : ℝ)) by ring,
      show ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ') + 2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) =
        ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (6000 * Cm * (cpJ cp : ℝ) * l1 * l1 ^ (1 - κ')) +
        ((p.B1 : ℝ) + 1) * h * (p.Q : ℝ) * (2 * 10 ^ 11 * Cm * (cpJ cp : ℝ) * l1 * l2 ^ 2 * l3) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  -- Group 4: remaining companion/channel Stage 4 & transpose terms
  have hG4 : h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) +
      ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
      ((p.B1 : ℝ) + 1) * (h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2 + (cc : ℝ)) +
        (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ))) +
      ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤
      10 ^ 26 * Cm * Tgt := by
    have hB2R4 : (p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ) ≤ 6000 * l1 := by
      have ha : (p.B2 : ℝ) * (p.R4 : ℝ) ≤ (p.N1hat : ℝ) := by
        exact_mod_cast ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hN1h : (p.N1hat : ℝ) ≤ 2 * l1 := computeSieveParams_N1hat_le_two_log1 c.hN
      have hB2' : (p.B2 : ℝ) ≤ l1 := c.hB2_hi
      have hR4' : (p.R4 : ℝ) ≤ 1000 * l2 := c.hR4_hi
      have hW' : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
      have hl21 : l2 ≤ l1 := c.hl2_le_l1
      linarith only [ha, hN1h, hB2', hR4', hW', hl21,
        show (p.B2 : ℝ) * ((p.R4 : ℝ) + 1) = (p.B2 : ℝ) * (p.R4 : ℝ) + (p.B2 : ℝ) by ring]
    have hB2len : (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) ≤ 10 * l1 ^ 2 := by
      have hl : ((natEnc p.B2).length : ℝ) + 1 ≤ 10 * l1 := by
        have hB2_1 : 1 ≤ p.B2 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.1
        have hb := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one hB2_1
        have hlog : Real.log (p.B2 : ℝ) ≤ l2 := by
          dsimp only [l2, log2, l1, log1]; exact Real.log_le_log (by positivity) c.hB2_hi
        have hdiv : Real.log (p.B2 : ℝ) / Real.log 2 ≤ 2 * l2 := by
          rw [div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < Real.log 2)]
          have hlt2 := Real.log_two_gt_d9; nlinarith only [hlog, hlt2, c.hl2]
        change ((natEnc p.B2).length : ℝ) ≤ _ at hb; linarith only [hb, hdiv, c.hl2_le_l1, c.hl1]
      have hB2' : (p.B2 : ℝ) ≤ l1 := c.hB2_hi
      have hm := mul_le_mul hB2' hl (by positivity) hl1_pos.le
      linarith only [hm, show l1 * (10 * l1) = 10 * l1 ^ 2 by ring]
    have h1_W3 : (1 : ℝ) ≤ (p.W3 : ℝ) := by
      exact_mod_cast ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
    have hCh_inner : h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
            (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
          ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
          (W : ℝ) ^ 2 + (cc : ℝ)) + (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ)) ≤
        10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + h * (p.W3 : ℝ) * l1 ^ 5) := by
      have ha : h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) ≤
          2 * 10 ^ 13 * (p.L1 : ℝ) * l2 / l1 + 10 ^ 5 * h * (p.W3 : ℝ) * l1 := by
        have h1 := mul_le_mul hhQJ_le hB2R4 (by positivity) (by positivity)
        have hrew : (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (6000 * l1) =
            1.92 * 10 ^ 13 * ((p.L1 : ℝ) * l2 / l1) + 96000 * (h * (p.W3 : ℝ) * l1) := by field_simp [hl1_ne]; ring
        have hnn1 : 0 ≤ (p.L1 : ℝ) * l2 / l1 := by positivity
        have hnn2 : 0 ≤ h * (p.W3 : ℝ) * l1 := by positivity
        linarith only [h1, hrew, hnn1, hnn2,
          show 2 * 10 ^ 13 * (p.L1 : ℝ) * l2 / l1 = 2 * 10 ^ 13 * ((p.L1 : ℝ) * l2 / l1) by ring,
          show 10 ^ 5 * h * (p.W3 : ℝ) * l1 = 10 ^ 5 * (h * (p.W3 : ℝ) * l1) by ring]
      have hb : h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) ≤
          2 * 10 ^ 15 * (p.L1 : ℝ) * l2 ^ 3 / l1 + 7 * 10 ^ 6 * h * (p.W3 : ℝ) * l1 ^ 3 := by
        have h1 := mul_le_mul (mul_le_mul hhQJ_le c.hW_hi (by positivity) (by positivity)) hLout (by positivity) (by positivity)
        have hrew : (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (4000 * l1) * (100 * l2 * l3) =
            1.28 * 10 ^ 15 * ((p.L1 : ℝ) * l2 ^ 2 * l3 / l1) + 6.4 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 * l2 * l3) := by
          field_simp [hl1_ne]; ring
        have h2 : (p.L1 : ℝ) * l2 ^ 2 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 :=
          div_le_div_of_nonneg_right (by nlinarith only [c.hl3_le_l2, show 0 ≤ (p.L1 : ℝ) * l2 ^ 2 by positivity]) hl1_pos.le
        have h3 : h * (p.W3 : ℝ) * l1 * l2 * l3 ≤ h * (p.W3 : ℝ) * l1 ^ 3 := by
          have : l2 * l3 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3]
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ h * (p.W3 : ℝ) * l1 by positivity)
          linarith only [this, show h * (p.W3 : ℝ) * l1 * (l2 * l3) = h * (p.W3 : ℝ) * l1 * l2 * l3 by ring,
            show h * (p.W3 : ℝ) * l1 * l1 ^ 2 = h * (p.W3 : ℝ) * l1 ^ 3 by ring]
        have hnn1 : 0 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 := by positivity
        have hnn2 : 0 ≤ h * (p.W3 : ℝ) * l1 ^ 3 := by positivity
        linarith only [h1, hrew, h2, h3, hnn1, hnn2,
          show 2 * 10 ^ 15 * (p.L1 : ℝ) * l2 ^ 3 / l1 = 2 * 10 ^ 15 * ((p.L1 : ℝ) * l2 ^ 3 / l1) by ring,
          show 7 * 10 ^ 6 * h * (p.W3 : ℝ) * l1 ^ 3 = 7 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 ^ 3) by ring]
      have hc : 2 * (h * (p.Q : ℝ) * (numW3 : ℝ)) * (L_out : ℝ) + 2 * (h * (cc : ℝ)) + (numW1 : ℝ) ≤
          2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 := by
        have h1 := mul_le_mul (show 2 * (h * (p.Q : ℝ) * (numW3 : ℝ)) ≤ 1.28 * 10 ^ 5 * (p.L1 : ℝ) / l1 by linarith only [hhQnumW3, show 2 * (6.4 * 10 ^ 4 * (p.L1 : ℝ) / l1) = 1.28 * 10 ^ 5 * (p.L1 : ℝ) / l1 by ring]) hLout (by positivity) (by positivity)
        have h2 : 1.28 * 10 ^ 5 * (p.L1 : ℝ) / l1 * (100 * l2 * l3) ≤ 1.28 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 := by
          have : l2 * l3 ≤ l2 ^ 2 := by nlinarith only [c.hl3_le_l2, c.hl2]
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1.28 * 10 ^ 7 * (p.L1 : ℝ) / l1 by positivity)
          linarith only [this, show 1.28 * 10 ^ 7 * (p.L1 : ℝ) / l1 * (l2 * l3) = 1.28 * 10 ^ 5 * (p.L1 : ℝ) / l1 * (100 * l2 * l3) by ring,
                    show 1.28 * 10 ^ 7 * (p.L1 : ℝ) / l1 * l2 ^ 2 = 1.28 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 by ring]
        have h3 : (p.L1 : ℝ) / l1 ≤ (p.L1 : ℝ) * l2 ^ 2 / l1 :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith only [c.hl2])) hl1_pos.le
        have hnn : 0 ≤ (p.L1 : ℝ) * l2 ^ 2 / l1 := by positivity
        linarith only [h1, h2, h3, hhc_le, hnumW1, hnn,
          show 1.6 * 10 ^ 4 * (p.L1 : ℝ) / l1 = 1.6 * 10 ^ 4 * ((p.L1 : ℝ) / l1) by ring,
          show 2000 * (p.L1 : ℝ) / l1 = 2000 * ((p.L1 : ℝ) / l1) by ring,
          show 1.28 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 = 1.28 * 10 ^ 7 * ((p.L1 : ℝ) * l2 ^ 2 / l1) by ring,
          show 2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 = 2 * 10 ^ 7 * ((p.L1 : ℝ) * l2 ^ 2 / l1) by ring]
      have hd1 : h * ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) +
          (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) + (W : ℝ) ^ 2) + (W : ℝ) ≤
          10 ^ 12 * Cm * h * (p.W3 : ℝ) * l1 ^ 5 := by
        have h1 : (p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) ≤ 110 * (p.W3 : ℝ) * l1 ^ 2 := by
          have : (L_out : ℝ) ≤ 100 * l1 ^ 2 := by nlinarith only [hLout, c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3]
          exact le_trans (mul_le_mul hQ_le_W3 (by linarith only [hB2len, this] : _ ≤ 110 * l1 ^ 2) (by positivity) hW3_pos.le) (by ring_nf; exact le_rfl)
        have h2 : (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) ≤ 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 4 := by
          have ha' := mul_le_mul (mul_le_mul hQ_le_W3 c.hTmW_hi (by positivity) hW3_pos.le) hLout (by positivity) (by positivity)
          have hb' : l1 * l2 * (l2 * l3) ≤ l1 ^ 4 := by
            have : l2 * l3 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3]
            have := mul_le_mul_of_nonneg_left (mul_le_mul c.hl2_le_l1 this (by positivity) hl1_pos.le) hl1_pos.le
            linarith only [this, show l1 * (l1 * l1 ^ 2) = l1 ^ 4 by ring]
          have := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 10 ^ 11 * Cm * (p.W3 : ℝ) by positivity)
          linarith only [ha', this, show 10 ^ 11 * Cm * (p.W3 : ℝ) * (l1 * l2 * (l2 * l3)) = (p.W3 : ℝ) * (10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) by ring]
        have h3 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 2 := by
          have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W]
          have hm := mul_le_mul_of_nonneg_right h1_W3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 * 10 ^ 6) (sq_nonneg l1))
          linarith only [hW2, hm, show (p.W3 : ℝ) * (16 * 10 ^ 6 * l1 ^ 2) = 16 * 10 ^ 6 * (p.W3 : ℝ) * l1 ^ 2 by ring]
        have h4 : (W : ℝ) ≤ 4000 * h * (p.W3 : ℝ) * l1 ^ 5 := by
          have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr Nat.one_le_two_pow
          have hl15 : l1 ≤ l1 ^ 5 := by have : l1 ^ 1 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide); simpa using this
          have : l1 ≤ h * (p.W3 : ℝ) * l1 ^ 5 := by
            have := mul_le_mul (mul_le_mul hh1 h1_W3 (by norm_num) hh_pos.le) hl15 hl1_pos.le (by positivity)
            linarith only [this]
          linarith only [c.hW_hi, this]
        have hl25 : l1 ^ 2 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hl45 : l1 ^ 4 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hsum_h := mul_le_mul_of_nonneg_left (show (p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) +
            (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) + (W : ℝ) ^ 2 ≤ 2 * 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 5 by
          have ha5 : (p.W3 : ℝ) * l1 ^ 2 ≤ (p.W3 : ℝ) * l1 ^ 5 := mul_le_mul_of_nonneg_left hl25 hW3_pos.le
          have hb5 : (p.W3 : ℝ) * l1 ^ 4 ≤ (p.W3 : ℝ) * l1 ^ 5 := mul_le_mul_of_nonneg_left hl45 hW3_pos.le
          have hcm1 : (p.W3 : ℝ) * l1 ^ 5 ≤ Cm * ((p.W3 : ℝ) * l1 ^ 5) := le_mul_of_one_le_left (by positivity) c.hCm1
          have hb5m := mul_le_mul_of_nonneg_left hb5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 11) hCm_nn)
          have hCmW35 : 0 ≤ Cm * (p.W3 : ℝ) * l1 ^ 5 := by positivity
          linarith only [h1, h2, h3, ha5, hb5m, hcm1, hCmW35,
            show 10 ^ 11 * Cm * ((p.W3 : ℝ) * l1 ^ 4) = 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 4 by ring,
            show 10 ^ 11 * Cm * ((p.W3 : ℝ) * l1 ^ 5) = 10 ^ 11 * (Cm * (p.W3 : ℝ) * l1 ^ 5) by ring,
            show Cm * ((p.W3 : ℝ) * l1 ^ 5) = Cm * (p.W3 : ℝ) * l1 ^ 5 by ring,
            show 2 * 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 5 = 2 * 10 ^ 11 * (Cm * (p.W3 : ℝ) * l1 ^ 5) by ring]) hh_pos.le
        have hhW35_cm : h * (p.W3 : ℝ) * l1 ^ 5 ≤ Cm * (h * (p.W3 : ℝ) * l1 ^ 5) := le_mul_of_one_le_left (by positivity) c.hCm1
        have hCmhW35 : 0 ≤ Cm * h * (p.W3 : ℝ) * l1 ^ 5 := by positivity
        linarith only [hsum_h, h4, hhW35_cm, hCmhW35,
          show h * (2 * 10 ^ 11 * Cm * (p.W3 : ℝ) * l1 ^ 5) = 2 * 10 ^ 11 * (Cm * h * (p.W3 : ℝ) * l1 ^ 5) by ring,
          show 4000 * h * (p.W3 : ℝ) * l1 ^ 5 = 4000 * (h * (p.W3 : ℝ) * l1 ^ 5) by ring,
          show Cm * (h * (p.W3 : ℝ) * l1 ^ 5) = Cm * h * (p.W3 : ℝ) * l1 ^ 5 by ring,
          show 10 ^ 12 * Cm * h * (p.W3 : ℝ) * l1 ^ 5 = 10 ^ 12 * (Cm * h * (p.W3 : ℝ) * l1 ^ 5) by ring]
      have hsub1 : (p.L1 : ℝ) * l2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by have : l2 ^ 1 ≤ l2 ^ 3 := pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide); simpa only [pow_one] using this) (Nat.cast_nonneg _)) hl1_pos.le
      have hsub2 : (p.L1 : ℝ) * l2 ^ 2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 3 / l1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 2 ≤ 3)) (Nat.cast_nonneg _)) hl1_pos.le
      have hsub3 : h * (p.W3 : ℝ) * l1 ≤ h * (p.W3 : ℝ) * l1 ^ 5 :=
        mul_le_mul_of_nonneg_left (by have : l1 ^ 1 ≤ l1 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide); simpa using this) (by positivity)
      have hsub4 : h * (p.W3 : ℝ) * l1 ^ 3 ≤ h * (p.W3 : ℝ) * l1 ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) (by positivity)
      have hrew : h * ((p.Q : ℝ) * ((cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
              (p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + ((numW3 : ℝ) + 1) * (L_out : ℝ)) +
            ((p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) + (p.Q : ℝ) * (numW3 : ℝ) + (p.Q : ℝ) * (TmW : ℝ)) * (L_out : ℝ) +
            (W : ℝ) ^ 2 + (cc : ℝ)) + (h * (cc : ℝ) + (numW1 : ℝ) + (W : ℝ)) =
          h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) +
          h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) * (L_out : ℝ) +
          (2 * (h * (p.Q : ℝ) * (numW3 : ℝ)) * (L_out : ℝ) + 2 * (h * (cc : ℝ)) + (numW1 : ℝ)) +
          (h * ((p.Q : ℝ) * ((p.B2 : ℝ) * (((natEnc p.B2).length : ℝ) + 1) + (L_out : ℝ)) +
            (p.Q : ℝ) * (TmW : ℝ) * (L_out : ℝ) + (W : ℝ) ^ 2) + (W : ℝ)) := by ring
      have hL1_cm : (p.L1 : ℝ) * l2 ^ 3 / l1 ≤ Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1) := le_mul_of_one_le_left (by positivity) c.hCm1
      have hW3_cm : h * (p.W3 : ℝ) * l1 ^ 5 ≤ Cm * (h * (p.W3 : ℝ) * l1 ^ 5) := le_mul_of_one_le_left (by positivity) c.hCm1
      have hL1_nn : 0 ≤ Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1) := by positivity
      have hW3_nn : 0 ≤ Cm * (h * (p.W3 : ℝ) * l1 ^ 5) := by positivity
      rw [hrew]
      linarith only [ha, hb, hc, hd1, hsub1, hsub2, hsub3, hsub4, hL1_cm, hW3_cm, hL1_nn, hW3_nn,
        show 2 * 10 ^ 13 * (p.L1 : ℝ) * l2 / l1 = 2 * 10 ^ 13 * ((p.L1 : ℝ) * l2 / l1) by ring,
        show 2 * 10 ^ 15 * (p.L1 : ℝ) * l2 ^ 3 / l1 = 2 * 10 ^ 15 * ((p.L1 : ℝ) * l2 ^ 3 / l1) by ring,
        show 2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 = 2 * 10 ^ 7 * ((p.L1 : ℝ) * l2 ^ 2 / l1) by ring,
        show 10 ^ 5 * h * (p.W3 : ℝ) * l1 = 10 ^ 5 * (h * (p.W3 : ℝ) * l1) by ring,
        show 7 * 10 ^ 6 * h * (p.W3 : ℝ) * l1 ^ 3 = 7 * 10 ^ 6 * (h * (p.W3 : ℝ) * l1 ^ 3) by ring,
        show 10 ^ 12 * Cm * h * (p.W3 : ℝ) * l1 ^ 5 = 10 ^ 12 * (Cm * (h * (p.W3 : ℝ) * l1 ^ 5)) by ring,
        show 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + h * (p.W3 : ℝ) * l1 ^ 5) =
          10 ^ 16 * (Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1)) + 10 ^ 16 * (Cm * (h * (p.W3 : ℝ) * l1 ^ 5)) by ring]
    have hP4a : ((p.B1 : ℝ) + 1) * (10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + h * (p.W3 : ℝ) * l1 ^ 5)) ≤
        3 * 10 ^ 20 * Cm * Tgt := by
      have h1 := mul_le_mul_of_nonneg_right hB11 (show 0 ≤ 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + h * (p.W3 : ℝ) * l1 ^ 5) by positivity)
      have hrew : 10001 * l2 ^ 2 * (10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 3 / l1 + h * (p.W3 : ℝ) * l1 ^ 5)) =
          10001 * 10 ^ 16 * Cm * ((p.L1 : ℝ) * l2 ^ 5 / l1) + 10001 * 10 ^ 16 * Cm * (h * (p.W3 : ℝ) * l2 ^ 2 * l1 ^ 5) := by ring
      have hb : (p.L1 : ℝ) * l2 ^ 5 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        calc (p.L1 : ℝ) * l2 ^ 5 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 5 ≤ 6)) (Nat.cast_nonneg _)) hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hc : h * (p.W3 : ℝ) * l2 ^ 2 * l1 ^ 5 ≤ (N : ℝ) / l1 ^ 3 := by
        have : l2 ^ 2 * l1 ^ 5 ≤ l1 ^ 20 := by
          have : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ l1 ^ 5 by positivity)
          exact le_trans (by linarith only [this, show l1 ^ 2 * l1 ^ 5 = l1 ^ 7 by ring]) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 7 ≤ 20))
        exact le_trans (by have := mul_le_mul_of_nonneg_left this (show 0 ≤ h * (p.W3 : ℝ) by positivity); linarith only [this, show h * (p.W3 : ℝ) * (l2 ^ 2 * l1 ^ 5) = h * (p.W3 : ℝ) * l2 ^ 2 * l1 ^ 5 by ring]) hhW3_poly
      have hbm := mul_le_mul_of_nonneg_left (le_trans hb hT2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10001 * 10 ^ 16) hCm_nn)
      have hcm := mul_le_mul_of_nonneg_left (le_trans hc hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10001 * 10 ^ 16) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
      linarith only [h1, hrew, hbm, hcm, hCmT,
        show 10001 * 10 ^ 16 * Cm * Tgt = 10001 * 10 ^ 16 * (Cm * Tgt) by ring,
        show 3 * 10 ^ 20 * Cm * Tgt = 3 * 10 ^ 20 * (Cm * Tgt) by ring]
    have hP4b : h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) + (TmW : ℝ)) ≤
        10 ^ 20 * Cm * Tgt := by
      have ha : h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) ≤
          2 * 10 ^ 13 * ((p.L1 : ℝ) * l2 / l1) + 10 ^ 5 * (h * (p.W3 : ℝ) * l1) := by
        have h1 := mul_le_mul hhQJ_le hB2R4 (by positivity) (by positivity)
        have hrew : (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (6000 * l1) =
            1.92 * 10 ^ 13 * ((p.L1 : ℝ) * l2 / l1) + 96000 * (h * (p.W3 : ℝ) * l1) := by field_simp [hl1_ne]; ring
        have hnn1 : 0 ≤ (p.L1 : ℝ) * l2 / l1 := by positivity
        have hnn2 : 0 ≤ h * (p.W3 : ℝ) * l1 := by positivity
        linarith only [h1, hrew, hnn1, hnn2]
      have hb : h * (TmW : ℝ) ≤ 10 ^ 9 * Cm * ((N : ℝ) / l1 ^ 3) := by
        have h1 := mul_le_mul_of_nonneg_left c.hTmW_hi hh_pos.le
        have h2 : h * l1 * l2 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
          have : l1 * l2 ≤ l1 ^ 20 := le_trans (by nlinarith only [c.hl2_le_l1, hl1_pos]) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 2 ≤ 20))
          have := mul_le_mul (mul_le_mul_of_nonneg_left h1_W3 hh_pos.le) this (by positivity) (by positivity)
          linarith only [this, show h * 1 * (l1 * l2) = h * l1 * l2 by ring]
        have := mul_le_mul_of_nonneg_left (le_trans h2 hhW3_poly) (show 0 ≤ 10 ^ 9 * Cm by positivity)
        linarith only [h1, this, show h * (10 ^ 9 * Cm * l1 * l2) = 10 ^ 9 * Cm * (h * l1 * l2) by ring]
      have hc : (p.L1 : ℝ) * l2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
        calc (p.L1 : ℝ) * l2 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by have : l2 ^ 1 ≤ l2 ^ 6 := pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide); simpa using this) (Nat.cast_nonneg _)) hl1_pos.le
          _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
      have hd' : h * (p.W3 : ℝ) * l1 ≤ (N : ℝ) / l1 ^ 3 :=
        le_trans (mul_le_mul_of_nonneg_left (by have : l1 ^ 1 ≤ l1 ^ 20 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide); simpa using this) (by positivity)) hhW3_poly
      have hTgt_nn : 0 ≤ Tgt := le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le
      have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hCm1
      have hbm := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hCm_nn)
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      rw [mul_add]
      linarith only [ha, hb, hc, hd', hT2_le, hT3_le, hT_cm, hbm, hCmT,
        show h * ((p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ))) =
          h * (p.Q : ℝ) * (cpJ cp : ℝ) * ((p.B2 : ℝ) * ((p.R4 : ℝ) + 1) + (p.R4 : ℝ) + (W : ℝ)) by ring,
        show 10 ^ 9 * Cm * Tgt = 10 ^ 9 * (Cm * Tgt) by ring,
        show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring]
    have hP4c : ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) +
        ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 20 * Cm * Tgt := by
      have ha : (numBadTot : ℝ) + h + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB, hh_l1, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) ≤ 4 * 10 ^ 7 * l1 ^ 3 := by
        have h1 : (p.B2 : ℝ) + 1 ≤ 2 * l1 := by linarith only [c.hB2_hi, c.hl1]
        have h2 : (W : ℝ) + (L_fl : ℝ) ≤ 4010 * l1 := by linarith only [c.hW_hi, hlog_bd.2.2.2.2]
        have h3 := mul_le_mul (mul_le_mul h1 c.hW_hi (by positivity) (by positivity)) h2 (by positivity) (by positivity)
        have hl3_nn : 0 ≤ l1 ^ 3 := pow_nonneg hl1_pos.le 3
        linarith only [h3, hl3_nn, show 2 * l1 * (4000 * l1) * (4010 * l1) = 3208 * 10 ^ 4 * l1 ^ 3 by ring]
      have hnb1 := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew1 : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (4 * 10 ^ 7 * l1 ^ 3) =
          8 * 10 ^ 17 * ((N : ℝ) / l1 ^ 137 + l1 ^ 13) := by field_simp [hl1_ne]; ring
      have h13 : l1 ^ 13 ≤ (N : ℝ) / l1 ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have : l1 ^ 13 * l1 ^ 3 ≤ l1 ^ 150 := by rw [show l1 ^ 13 * l1 ^ 3 = l1 ^ 16 by ring]; exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [this, c.h150, hN4]
      have h137 := hPow_to_3 137 (by decide)
      have hbw1 : ((p.B1 : ℝ) * (numW1 : ℝ) + (TmW : ℝ)) * (L_out : ℝ) ≤ 10 ^ 16 * Cm * Tgt := by
        have h1 : (p.B1 : ℝ) * (numW1 : ℝ) ≤ 2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 := by
          have := mul_le_mul c.hB1_hi hnumW1 (by positivity) (by positivity)
          linarith only [this, show 10000 * l2 ^ 2 * (2000 * (p.L1 : ℝ) / l1) = 2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 by ring]
        have h2 := mul_le_mul (add_le_add h1 c.hTmW_hi) hLout (by positivity) (by positivity)
        have hrew2 : (2 * 10 ^ 7 * (p.L1 : ℝ) * l2 ^ 2 / l1 + 10 ^ 9 * Cm * l1 * l2) * (100 * l2 * l3) =
            2 * 10 ^ 9 * ((p.L1 : ℝ) * l2 ^ 3 * l3 / l1) + 10 ^ 11 * Cm * (l1 * l2 ^ 2 * l3) := by ring
        have h3 : (p.L1 : ℝ) * l2 ^ 3 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := by
          have : l2 ^ 3 * l3 ≤ l2 ^ 6 := le_trans (by nlinarith only [c.hl3_le_l2, show 0 ≤ l2 ^ 3 by positivity]) (pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide : 4 ≤ 6))
          calc (p.L1 : ℝ) * l2 ^ 3 * l3 / l1 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 :=
                div_le_div_of_nonneg_right (by have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg p.L1); linarith only [this, show (p.L1 : ℝ) * (l2 ^ 3 * l3) = (p.L1 : ℝ) * l2 ^ 3 * l3 by ring]) hl1_pos.le
            _ ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' :=
                div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hl1_pos _) hl1_k
        have h4 : l1 * l2 ^ 2 * l3 ≤ (N : ℝ) / l1 ^ 3 := by
          have h1' : l1 * l2 ^ 2 * l3 ≤ l1 ^ 4 := by
            have hl2sq : l2 ^ 2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, c.hl2]
            have h23 := mul_le_mul hl2sq (le_trans c.hl3_le_l2 c.hl2_le_l1) hl3_pos.le (sq_nonneg l1)
            have hm := mul_le_mul_of_nonneg_left h23 hl1_pos.le
            linarith only [hm, show l1 * (l2 ^ 2 * l3) = l1 * l2 ^ 2 * l3 by ring, show l1 * (l1 ^ 2 * l1) = l1 ^ 4 by ring]
          have h413 : l1 ^ 4 ≤ l1 ^ 13 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [h1', h413, h13]
        have hTgt_nn : 0 ≤ Tgt := le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le
        have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hCm1
        have h4m := mul_le_mul_of_nonneg_left (le_trans h4 hT3_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 11) hCm_nn)
        have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
        linarith only [h2, hrew2, h3, hT2_le, hT_cm, h4m, hCmT,
          show 10 ^ 11 * Cm * Tgt = 10 ^ 11 * (Cm * Tgt) by ring,
          show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring]
      have hTgt_nn : 0 ≤ Tgt := le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le
      have hT_cm : Tgt ≤ Cm * Tgt := le_mul_of_one_le_left hTgt_nn c.hCm1
      have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
      linarith only [hnb1, hrew1, h13, h137, hbw1, hT3_le, hT_cm, hCmT,
        show ((numBadTot : ℝ) + h + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ))) =
          ((numBadTot : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) + (L_fl : ℝ)) by ring,
        show 10 ^ 16 * Cm * Tgt = 10 ^ 16 * (Cm * Tgt) by ring,
        show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring]
    have h4a := mul_le_mul_of_nonneg_left hCh_inner (show 0 ≤ (p.B1 : ℝ) + 1 by positivity)
    have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn (le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le)
    linarith only [h4a, hP4a, hP4b, hP4c, hCmT,
      show 3 * 10 ^ 20 * Cm * Tgt = 3 * 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 20 * Cm * Tgt = 10 ^ 20 * (Cm * Tgt) by ring,
      show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring]
  exact ⟨hG3, hG4⟩

set_option maxHeartbeats 2400000 in
/-- Master bound on `h3NearBT` for any segment `s < p.R1`. -/
lemma thm2_h3NearBT_le
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    (X yI : ℕ)
    (hNB : (h3NearNumBad (thm2NearConvParams (computeSieveParams N)) X (computeSieveParams N).L1 yI
      (thm2NearE (computeSieveParams N)) (thm2NearL2 (computeSieveParams N)) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ); let l3 := log3 (N : ℝ)
    (h3NearBT M (thm2NearConvParams p) X p.L1 yI (thm2NearE p) (thm2NearL2 p)
      (thm2WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 32 * Cm * ((p.L1 : ℝ) * ((PrimeMTM.rho p.W1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 +
        (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3) := by
  set p := computeSieveParams N
  set cp := thm2NearConvParams p
  set e := thm2NearE p; set L2 := thm2NearL2 p; set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h : ℝ := ((2 ^ e : ℕ) : ℝ)
  set Tgt := (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 + (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' + (N : ℝ) / l1 ^ 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
  have hl1_pos : 0 < l1 := by linarith only [c.hl1]
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hl3_pos : 0 < l3 := by linarith only [c.hl3]
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hT3_le : (N : ℝ) / l1 ^ 3 ≤ Tgt := by
    dsimp only [Tgt]
    have h1 : 0 ≤ (p.L1 : ℝ) * ((ρ1 : ℝ) / (p.W1 : ℝ)) * l2 ^ 5 * l3 := by positivity
    have h2 : 0 ≤ (p.L1 : ℝ) * l2 ^ 6 / l1 ^ κ' := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hl2_pos.le 6)) (Real.rpow_nonneg hl1_pos.le κ')
    linarith only [h1, h2]
  set numW1 := p.L1 / p.W1; set cc := L2 / (p.W1 + p.W1); set numW3 := (L2 + L2) / p.W3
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
  set numBadTot := h3NearNumBad cp X p.L1 yI e L2
  set L_fl := Nat.log 2 (2 * p.B2 * numBadTot + 1) + 2
  obtain ⟨hG1, hG2⟩ := thm2_h3NearBT_G12 c X yI hNB
  obtain ⟨hG3, hG4⟩ := thm2_h3NearBT_G34 c X yI hNB
  have hcast : (h3NearBT M cp X p.L1 yI e L2 W ρ1 ρ3 : ℝ) =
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
    have hcpW3 : cpW3 cp = p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [h, numW1, cc, numW3, Nblk, chMax, L_N, L_rJ, L_hJ, L_hr, L_QJ, L_out, TmS1, TmW, numBadTot, L_fl]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR2, hcpPf2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 32 * Cm * Tgt
  have hTgt_nn : 0 ≤ Tgt := le_trans (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3)) hT3_le
  have hT3m := mul_le_mul_of_nonneg_left hT3_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 25) hCm_nn)
  have hCmT : 0 ≤ Cm * Tgt := mul_nonneg hCm_nn hTgt_nn
  linarith only [hG1, hG2, hG3, hG4, hT3m, hCmT,
    show 10 ^ 25 * Cm * Tgt = 10 ^ 25 * (Cm * Tgt) by ring,
    show 10 ^ 26 * Cm * Tgt = 10 ^ 26 * (Cm * Tgt) by ring,
    show 10 ^ 32 * Cm * Tgt = 10 ^ 32 * (Cm * Tgt) by ring]

set_option maxHeartbeats 1200000 in
/-- Master bound on `h3NearBS` for any segment `s < p.R1`. -/
lemma thm2_h3NearBS_le
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ')
    (X yI : ℕ)
    (hNB : (h3NearNumBad (thm2NearConvParams (computeSieveParams N)) X (computeSieveParams N).L1 yI
      (thm2NearE (computeSieveParams N)) (thm2NearL2 (computeSieveParams N)) : ℝ) ≤
      10 ^ 10 * ((N : ℝ) / (log1 (N : ℝ)) ^ 140 + (log1 (N : ℝ)) ^ 10)) :
    let p := computeSieveParams N
    let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
    (h3NearBS M (thm2NearConvParams p) X p.L1 yI (thm2NearE p) (thm2NearL2 p)
      (thm2WorkW p) (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) : ℝ) ≤
      10 ^ 20 * Cm * Mp * ((N : ℝ) * l2 / l1) := by
  set p := computeSieveParams N
  set cp := thm2NearConvParams p
  set e := thm2NearE p; set L2 := thm2NearL2 p; set W := thm2WorkW p
  set ρ1 := PrimeMTM.rho p.W1; set ρ3 := PrimeMTM.rho p.W3
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set l3 := log3 (N : ℝ)
  set h : ℝ := ((2 ^ e : ℕ) : ℝ)
  set Stgt := (N : ℝ) * l2 / l1
  have hd := ctx_derived c; dsimp only at hd
  rcases hd with ⟨hN_pos, hl1_pos, hl2_pos, hl3_pos, hW1_pos, hQ_pos, hB2_pos, hW3_pos, hh_pos,
    hQ_eq, hB2_inv, hW1_inv, hW3_20, hN12, hN16, h1_div, _, _, _, hrho1_le, hrho3_1⟩
  have hl1_ne : l1 ≠ 0 := ne_of_gt hl1_pos
  have hl2_ne : l2 ≠ 0 := ne_of_gt hl2_pos
  have hW1_ne : (p.W1 : ℝ) ≠ 0 := ne_of_gt hW1_pos
  have hW3_ne : (p.W3 : ℝ) ≠ 0 := ne_of_gt hW3_pos
  have hB2_ne : (p.B2 : ℝ) ≠ 0 := ne_of_gt hB2_pos
  have hCm_nn : 0 ≤ Cm := by linarith only [c.hCm1]
  have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
  have hQ_le_W3 : (p.Q : ℝ) ≤ (p.W3 : ℝ) := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    have : p.Q ≤ p.W3 := by rw [← hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right p.Q hg.2.2.2.1
    exact_mod_cast this
  have hL1_le : (p.L1 : ℝ) * l2 ≤ 4 * (N : ℝ) := by have := (le_div_iff₀ hl2_pos).mp c.hL1_hi; linarith
  have hN_div_l1_le : (N : ℝ) / l1 ^ 3 ≤ Stgt := by
    have hl1_3 : l1 ≤ l1 ^ 3 := by
      calc l1 = l1 ^ 1 := (pow_one l1).symm
        _ ≤ l1 ^ 3 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
    have h1 : (N : ℝ) / l1 ^ 3 ≤ (N : ℝ) / l1 := div_le_div_of_nonneg_left hN_pos.le hl1_pos hl1_3
    have h2 : (N : ℝ) / l1 ≤ Stgt := by
      rw [show Stgt = ((N : ℝ) / l1) * l2 by dsimp only [Stgt]; ring]
      exact le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2])
    linarith only [h1, h2]
  have hh_l1 : h ≤ 10 ^ 7 * l1 ^ 10 := by
    have : 8192 * (2 * l1) ^ 10 = 8388608 * l1 ^ 10 := by ring
    linarith only [c.h2e_hi, this, pow_nonneg hl1_pos.le 10]
  have hhW3_poly : h * (p.W3 : ℝ) * l1 ^ 20 ≤ Stgt := by
    have ha : h * (p.W3 : ℝ) * l1 ^ 20 ≤ 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul hh_l1 (le_trans c.hW3_N hN16) (Nat.cast_nonneg _) (by positivity)) (pow_nonneg hl1_pos.le 20)
      linarith only [this, show 10 ^ 7 * l1 ^ 10 * ((N : ℝ) / l1 ^ 150) * l1 ^ 20 = 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 by ring]
    have hrew : 10 ^ 7 * ((N : ℝ) / l1 ^ 150) * l1 ^ 30 = 10 ^ 7 * ((N : ℝ) / l1 ^ 120) := by field_simp [hl1_ne]
    have h120 : 10 ^ 7 * ((N : ℝ) / l1 ^ 120) ≤ (N : ℝ) / l1 ^ 3 := by
      have h7 : (10 ^ 7 : ℝ) ≤ l1 ^ 117 := le_trans (by norm_num : (10 ^ 7 : ℝ) ≤ (20000 : ℝ) ^ 117) (pow_le_pow_left₀ (by norm_num) c.hl1 117)
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hl1_pos 120) (pow_pos hl1_pos 3)]
      have hmul := mul_le_mul_of_nonneg_left h7 (mul_nonneg hN_pos.le (pow_nonneg hl1_pos.le 3))
      linarith only [hmul, show (N : ℝ) * l1 ^ 3 * l1 ^ 117 = (N : ℝ) * l1 ^ 120 by ring,
        show 10 ^ 7 * (N : ℝ) * l1 ^ 3 = (N : ℝ) * l1 ^ 3 * 10 ^ 7 by ring]
    linarith only [ha, hrew, h120, hN_div_l1_le]
  have hhJ_W3 : h * (cpJ cp : ℝ) * (p.W3 : ℝ) ≤ 1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right c.hJ_near_hi hW3_pos.le
    have h2 : (32 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) * (p.W3 : ℝ) =
        32 * (p.L1 : ℝ) * (1 / (p.B2 : ℝ)) + 16 * h * (p.W3 : ℝ) := by field_simp [hW3_ne, hB2_ne]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB2_inv (show 0 ≤ 32 * (p.L1 : ℝ) by positivity)
    linarith only [h1, h3, show 32 * (p.L1 : ℝ) * (50000 * l2 / l1) = 1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 by ring]
  have hhQJ_le : h * (p.Q : ℝ) * (cpJ cp : ℝ) ≤ 3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ) := by
    have h1 : h * (p.Q : ℝ) * (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) * (1 / (p.W1 : ℝ)) := by
      rw [hQ_eq]; field_simp [hW1_ne]; ring
    rw [h1]
    have h2 := mul_le_mul hhJ_W3 hW1_inv (by positivity) (by positivity)
    have h3 : (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) * (2000 / l1) =
        3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 32000 * h * (p.W3 : ℝ) / l1 := by field_simp [hl1_ne]; ring
    have h4 : 32000 * h * (p.W3 : ℝ) / l1 ≤ 16 * h * (p.W3 : ℝ) := by
      rw [div_le_iff₀ hl1_pos]; nlinarith only [c.hl1, mul_nonneg hh_pos.le hW3_pos.le]
    linarith only [h2, h3, h4]
  have h1_W3 : (1 : ℝ) ≤ (p.W3 : ℝ) := by
    exact_mod_cast ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.1
  have hW_hi : (W : ℝ) ≤ 4000 * l1 := c.hW_hi
  have hS_nn : 0 ≤ Stgt := div_nonneg (mul_nonneg hN_pos.le hl2_pos.le) hl1_pos.le
  -- Term 1: `h * ((ρ3 + 1) * J + Q * J + Nblk + 1) * W + h * c`
  have hS1 : h * (((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) + (p.Q : ℝ) * (cpJ cp : ℝ) + ((Nat.sqrt L2 : ℝ) + 3) + 1) * (W : ℝ) +
      h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 10 ^ 15 * Stgt := by
    have ha : h * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) ≤ 10 ^ 12 * Stgt := by
      have hrho3_1' : (ρ3 : ℝ) + 1 ≤ 2 * (p.W3 : ℝ) / l1 ^ 12 := hrho3_1
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hrho3_1' hh_pos.le) (mul_le_mul_of_nonneg_left hW_hi (Nat.cast_nonneg (cpJ cp))) (by positivity) (by positivity)
      have hrew : h * (2 * (p.W3 : ℝ) / l1 ^ 12) * ((cpJ cp : ℝ) * (4000 * l1)) =
          8000 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 11 := by field_simp [hl1_ne]; ring
      have h2 := mul_le_mul_of_nonneg_left hhJ_W3 (show 0 ≤ 8000 / l1 ^ 11 by positivity)
      have hrew2 : 8000 / l1 ^ 11 * (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) =
          1.28 * 10 ^ 10 * (((p.L1 : ℝ) * l2) / l1 ^ 12) + 128000 * (h * (p.W3 : ℝ) / l1 ^ 11) := by field_simp [hl1_ne]; ring
      have h3 : ((p.L1 : ℝ) * l2) / l1 ^ 12 ≤ 4 * Stgt := by
        have h3a := div_le_div_of_nonneg_right hL1_le (pow_nonneg hl1_pos.le 12)
        have h12 : (N : ℝ) / l1 ^ 12 ≤ (N : ℝ) / l1 ^ 3 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
        linarith only [h3a, h12, hN_div_l1_le, show 4 * (N : ℝ) / l1 ^ 12 = 4 * ((N : ℝ) / l1 ^ 12) by ring]
      have h4 : h * (p.W3 : ℝ) / l1 ^ 11 ≤ Stgt := by
        have h4a : h * (p.W3 : ℝ) / l1 ^ 11 ≤ h * (p.W3 : ℝ) * l1 ^ 20 := by
          rw [div_le_iff₀ (pow_pos hl1_pos 11)]
          have h31 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [c.hl1]) : (1 : ℝ) ≤ l1 ^ 31) (mul_nonneg hh_pos.le hW3_pos.le)
          linarith only [h31, show h * (p.W3 : ℝ) * l1 ^ 20 * l1 ^ 11 = h * (p.W3 : ℝ) * l1 ^ 31 by ring]
        linarith only [h4a, hhW3_poly]
      have hrew3 : h * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) = h * ((ρ3 : ℝ) + 1) * ((cpJ cp : ℝ) * (W : ℝ)) := by ring
      have hrew4 : 8000 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / l1 ^ 11 = 8000 / l1 ^ 11 * (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) := by ring
      rw [hrew3]; linarith only [h1, hrew, hrew4, h2, hrew2, h3, h4, hS_nn]
    have hb : h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) ≤ 10 ^ 14 * Stgt := by
      have h1 := mul_le_mul hhQJ_le hW_hi (Nat.cast_nonneg _) (by positivity)
      have hrew : (3.2 * 10 ^ 9 * (p.L1 : ℝ) * l2 / l1 ^ 2 + 16 * h * (p.W3 : ℝ)) * (4000 * l1) =
          1.28 * 10 ^ 13 * (((p.L1 : ℝ) * l2) / l1) + 64000 * (h * (p.W3 : ℝ) * l1) := by field_simp [hl1_ne]; ring
      have h2 : ((p.L1 : ℝ) * l2) / l1 ≤ 4 * Stgt := by
        have h2a := div_le_div_of_nonneg_right hL1_le hl1_pos.le
        have h2b : (N : ℝ) / l1 ≤ Stgt := by
          rw [show Stgt = ((N : ℝ) / l1) * l2 by dsimp only [Stgt]; ring]
          exact le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2])
        linarith only [h2a, h2b, show 4 * (N : ℝ) / l1 = 4 * ((N : ℝ) / l1) by ring]
      have h3 : h * (p.W3 : ℝ) * l1 ≤ Stgt :=
        le_trans (mul_le_mul_of_nonneg_left (by have h := pow_le_pow_right₀ (by linarith only [c.hl1] : (1 : ℝ) ≤ l1) (by decide : 1 ≤ 20); simpa only [pow_one] using h) (mul_nonneg hh_pos.le hW3_pos.le)) hhW3_poly
      linarith only [h1, hrew, h2, h3, hS_nn]
    have hc : h * ((Nat.sqrt L2 : ℝ) + 4) * (W : ℝ) ≤ 10 ^ 12 * Stgt := by
      have hL2_le : L2 ≤ 2 * p.L1 := (ctx_guard_facts c).2.1
      have hsq : (Nat.sqrt L2 : ℝ) + 4 ≤ 6 * ((N : ℝ) / l1 ^ 150) := by
        have h1 := natSqrt_cast_le_realSqrt L2
        have h2 : (L2 : ℝ) ≤ 4 * (N : ℝ) := by
          have h2a : (L2 : ℝ) ≤ 2 * (p.L1 : ℝ) := by exact_mod_cast hL2_le
          have h2b : (p.L1 : ℝ) ≤ 2 * (N : ℝ) := by
            have hb4 : (4 : ℝ) ≤ l2 := by linarith only [c.hl2]
            nlinarith only [hL1_le, hb4, Nat.cast_nonneg (α := ℝ) p.L1]
          linarith only [h2a, h2b]
        have h3 := Real.sqrt_le_sqrt h2
        have hsq4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow (N : ℝ)] at h3
        have hN12' : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / l1 ^ 150 := hN12
        have h1_div' : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 150 := h1_div
        linarith only [h1, h3, hN12', h1_div']
      have h1 := mul_le_mul (mul_le_mul hh_l1 hsq (by positivity) (by positivity)) hW_hi (Nat.cast_nonneg _) (by positivity)
      have hrew : 10 ^ 7 * l1 ^ 10 * (6 * ((N : ℝ) / l1 ^ 150)) * (4000 * l1) = 2.4 * 10 ^ 11 * ((N : ℝ) / l1 ^ 139) := by
        field_simp [hl1_ne]; ring
      have h139 : (N : ℝ) / l1 ^ 139 ≤ Stgt := le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 139))) hN_div_l1_le
      linarith only [h1, hrew, h139, hS_nn]
    have hd' : h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ 1.6 * 10 ^ 4 * Stgt := by
      have h1 : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) ≤ (L2 : ℝ) / (2 * (p.W1 : ℝ)) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * (p.W1 : ℝ))]
        have := Nat.div_mul_le_self L2 (p.W1 + p.W1)
        have hcast : ((L2 / (p.W1 + p.W1) : ℕ) : ℝ) * ((p.W1 + p.W1 : ℕ) : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith only [hcast]
      have h2eL2 : h * (L2 : ℝ) ≤ 16 * (p.L1 : ℝ) := by
        have hnat : ((2 ^ e * L2 : ℕ) : ℝ) ≤ ((16 * p.L1 : ℕ) : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.2.1
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat
      have h2 := mul_le_mul_of_nonneg_left h1 hh_pos.le
      have h3 : h * ((L2 : ℝ) / (2 * (p.W1 : ℝ))) = (h * (L2 : ℝ)) / 2 * (1 / (p.W1 : ℝ)) := by ring
      rw [h3] at h2
      have h4 := mul_le_mul (show (h * (L2 : ℝ)) / 2 ≤ 8 * (p.L1 : ℝ) by linarith only [h2eL2]) hW1_inv (by positivity) (by positivity)
      have h5 : (p.L1 : ℝ) / l1 ≤ Stgt := by
        have hL1Nl2 : (p.L1 : ℝ) ≤ (N : ℝ) * l2 := by
          have hb4 : (4 : ℝ) ≤ l2 := by linarith only [c.hl2]
          have hL1N : (p.L1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hL1_le, hb4, Nat.cast_nonneg (α := ℝ) p.L1]
          nlinarith only [hL1N, hb4, hN_pos]
        exact div_le_div_of_nonneg_right hL1Nl2 hl1_pos.le
      linarith only [h2, h4, h5, show 8 * (p.L1 : ℝ) * (2000 / l1) = 1.6 * 10 ^ 4 * ((p.L1 : ℝ) / l1) by ring]
    have hsplit : h * (((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) + (p.Q : ℝ) * (cpJ cp : ℝ) + ((Nat.sqrt L2 : ℝ) + 3) + 1) * (W : ℝ) =
        h * ((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) * (W : ℝ) + h * (p.Q : ℝ) * (cpJ cp : ℝ) * (W : ℝ) +
        h * ((Nat.sqrt L2 : ℝ) + 4) * (W : ℝ) := by ring
    rw [hsplit]; linarith only [ha, hb, hc, hd', hS_nn]
  -- Term 2: `(ρ1 + 1) * W + dyadicMaxLevelMulSpace + J * B2 + Q * numW3 + B1 * numW1 + B1 * |B1| + R4 + (numBadTot + h + 1) * (B2 + 1) * W + (TmS1 + TmW) * Mp`
  have hS2 : ((ρ1 : ℝ) + 1) * (W : ℝ) + (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) +
      (cpJ cp : ℝ) * (p.B2 : ℝ) + (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) +
      (p.B1 : ℝ) * ((p.L1 / p.W1 : ℕ) : ℝ) + (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
      ((h3NearNumBad cp X p.L1 yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
      ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) ≤
      10 ^ 18 * Cm * Mp * Stgt := by
    have h1 : ((ρ1 : ℝ) + 1) * (W : ℝ) + (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) ≤ 10 ^ 7 * Stgt := by
      have ha : ((ρ1 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have := mul_le_mul (show (ρ1 : ℝ) + 1 ≤ 2 * l1 by linarith [hrho1_le, c.hW1_hi, c.hl1]) c.hW_hi (by positivity) (by positivity)
        linarith [show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hlen : ((natEnc p.B1).length : ℝ) + 1 ≤ 100 * l1 ^ 2 := by
        have hL := (ctx_logQ_Lout_le c).2.1
        nlinarith only [hL, c.hl2_le_l1, c.hl3_le_l2, c.hl2, c.hl3, Nat.cast_nonneg (α := ℝ) (natEnc p.Q).length]
      have hb : (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) ≤ 10 ^ 6 * l1 ^ 4 + 1000 * l1 := by
        have hB1_l1 : (p.B1 : ℝ) ≤ 10000 * l1 ^ 2 := by
          have hl2sq : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 2
          have hB1' : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := c.hB1_hi
          linarith only [hB1', hl2sq]
        have h1' := mul_le_mul hB1_l1 hlen (by positivity) (by positivity)
        have hR4' : (p.R4 : ℝ) ≤ 1000 * l2 := c.hR4_hi
        have hl21 : l2 ≤ l1 := c.hl2_le_l1
        linarith only [h1', hR4', hl21, show 10000 * l1 ^ 2 * (100 * l1 ^ 2) = 10 ^ 6 * l1 ^ 4 by ring]
      have hc : l1 ^ 4 ≤ Stgt := by
        have : l1 ^ 4 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (by positivity)]
          have : l1 ^ 4 * l1 ^ 3 ≤ l1 ^ 150 := by rw [show l1 ^ 4 * l1 ^ 3 = l1 ^ 7 by ring]; exact pow_le_pow_right₀ (by linarith [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          linarith [c.h150]
        linarith
      have hl14 : l1 ≤ l1 ^ 4 := by have : l1 ^ 1 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith [c.hl1]) (by decide); simpa using this
      have hl24 : l1 ^ 2 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith [c.hl1]) (by decide)
      linarith
    have h2 : (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) ≤ 3 * 10 ^ 7 * Cm * Mp * Stgt := by
      have ha : h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 ≤ 300 * (h * (p.W3 : ℝ) * l1 ^ 20) := by
        have h1' : (cpB3 cp : ℝ) * l2 * l3 ≤ 300 * l1 ^ 20 := by
          have hl23 : l2 * l3 ≤ l1 ^ 2 := by
            rw [sq]; exact mul_le_mul c.hl2_le_l1 (le_trans c.hl3_le_l2 c.hl2_le_l1) hl3_pos.le hl1_pos.le
          have hm := mul_le_mul c.hB3_near_hi hl23 (mul_nonneg hl2_pos.le hl3_pos.le) (mul_nonneg (by norm_num) hl1_pos.le)
          have h320 : l1 ^ 3 ≤ l1 ^ 20 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [hm, h320, show (cpB3 cp : ℝ) * (l2 * l3) = (cpB3 cp : ℝ) * l2 * l3 by ring,
            show 300 * l1 * l1 ^ 2 = 300 * l1 ^ 3 by ring]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hQ_le_W3 hh_pos.le) h1'
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hl2_pos.le) hl3_pos.le) (mul_nonneg hh_pos.le hW3_pos.le)
        linarith only [hm, show h * (p.Q : ℝ) * ((cpB3 cp : ℝ) * l2 * l3) = h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 by ring,
                  show h * (p.W3 : ℝ) * (300 * l1 ^ 20) = 300 * (h * (p.W3 : ℝ) * l1 ^ 20) by ring]
      have haS : h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 ≤ 300 * Stgt := by
        linarith only [ha, hhW3_poly]
      have hm := mul_le_mul_of_nonneg_left haS (mul_nonneg (mul_nonneg (by norm_num) hCm_nn) hMp_nn : 0 ≤ 10 ^ 5 * Cm * Mp)
      have hDy : (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) ≤ 10 ^ 5 * Cm * Mp * h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 := c.hDyMulS_hi
      linarith only [hDy, hm, show 10 ^ 5 * Cm * Mp * (h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3) =
        10 ^ 5 * Cm * Mp * h * (p.Q : ℝ) * (cpB3 cp : ℝ) * l2 * l3 by ring,
        show 10 ^ 5 * Cm * Mp * (300 * Stgt) = 3 * 10 ^ 7 * Cm * Mp * Stgt by ring]
    have h3 : (cpJ cp : ℝ) * (p.B2 : ℝ) + (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) +
        (p.B1 : ℝ) * ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 10 ^ 8 * Stgt := by
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      have ha : (cpJ cp : ℝ) * (p.B2 : ℝ) ≤ 50 * Stgt := by
        have h1' : (cpJ cp : ℝ) * (p.B2 : ℝ) = (h * (cpJ cp : ℝ)) * (p.B2 : ℝ) / h := by field_simp [hh_ne]
        rw [h1']
        have h2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c.hJ_near_hi hB2_pos.le) hh_pos.le
        have hrew : (32 * (p.L1 : ℝ) / ((p.B2 : ℝ) * (p.W3 : ℝ)) + 16 * h) * (p.B2 : ℝ) / h =
            32 * (p.L1 : ℝ) / (h * (p.W3 : ℝ)) + 16 * (p.B2 : ℝ) := by field_simp [hh_ne, hB2_ne]
        have h3' : 32 * (p.L1 : ℝ) / (h * (p.W3 : ℝ)) ≤ 32 * Stgt := by
          have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr Nat.one_le_two_pow
          have hW3_3 : l1 ^ 3 ≤ h * (p.W3 : ℝ) := by
            have h320 : l1 ^ 3 ≤ (p.W3 : ℝ) := le_trans (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 20)) hW3_20
            exact le_trans h320 (le_mul_of_one_le_left hW3_pos.le hh1)
          have hL1N : (p.L1 : ℝ) ≤ (N : ℝ) := by
            have hb4 : (4 : ℝ) ≤ l2 := by linarith only [c.hl2]
            nlinarith only [hL1_le, hb4, Nat.cast_nonneg (α := ℝ) p.L1]
          have hdiv := div_le_div₀ (by positivity) (by linarith only [hL1N] : 32 * (p.L1 : ℝ) ≤ 32 * (N : ℝ)) (pow_pos hl1_pos 3) hW3_3
          linarith only [hdiv, hN_div_l1_le, show 32 * (N : ℝ) / l1 ^ 3 = 32 * ((N : ℝ) / l1 ^ 3) by ring]
        have h4' : (p.B2 : ℝ) ≤ Stgt := by
          have hl1N : l1 ≤ (N : ℝ) / l1 ^ 3 := by
            rw [le_div_iff₀ (pow_pos hl1_pos 3)]
            have h4 : l1 * l1 ^ 3 ≤ l1 ^ 150 := by
              rw [show l1 * l1 ^ 3 = l1 ^ 4 by ring]
              exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
            linarith only [h4, h150, hN4]
          have hB2' : (p.B2 : ℝ) ≤ l1 := c.hB2_hi
          linarith only [hB2', hl1N, hN_div_l1_le]
        linarith only [h2', hrew, h3', h4', hS_nn]
      have hb : (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 10 ^ 5 * Stgt := by
        have h1' : (((L2 + L2) / p.W3 : ℕ) : ℝ) ≤ 2 * (L2 : ℝ) / (p.W3 : ℝ) := by
          rw [le_div_iff₀ hW3_pos]
          have := Nat.div_mul_le_self (L2 + L2) p.W3
          have hcast : (((L2 + L2) / p.W3 : ℕ) : ℝ) * (p.W3 : ℝ) ≤ ((L2 + L2 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith only [hcast]
        have h2' := mul_le_mul_of_nonneg_left h1' hQ_pos.le
        have hrew : (p.Q : ℝ) * (2 * (L2 : ℝ) / (p.W3 : ℝ)) = 2 * (L2 : ℝ) * (1 / (p.W1 : ℝ)) := by
          rw [hQ_eq]; field_simp [hW1_ne, hW3_ne]; ring
        have hL2_le : (L2 : ℝ) ≤ 2 * (p.L1 : ℝ) := by exact_mod_cast (ctx_guard_facts c).2.1
        have h3' := mul_le_mul (by linarith only [hL2_le] : 2 * (L2 : ℝ) ≤ 4 * (p.L1 : ℝ)) hW1_inv (by positivity) (by positivity)
        have h4' : (p.L1 : ℝ) / l1 ≤ Stgt := by
          have hb4 : (4 : ℝ) ≤ l2 := by linarith only [c.hl2]
          have hL1N : (p.L1 : ℝ) ≤ (N : ℝ) := by nlinarith only [hL1_le, hb4, Nat.cast_nonneg (α := ℝ) p.L1]
          have hL1Nl2 : (p.L1 : ℝ) ≤ (N : ℝ) * l2 := by nlinarith only [hL1N, hb4, hN_pos]
          exact div_le_div_of_nonneg_right hL1Nl2 hl1_pos.le
        linarith only [h2', hrew, h3', h4', hS_nn, show 4 * (p.L1 : ℝ) * (2000 / l1) = 8000 * ((p.L1 : ℝ) / l1) by ring]
      have hc : (p.B1 : ℝ) * ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 8 * 10 ^ 7 * Stgt := by
        have hnum : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 2000 * (p.L1 : ℝ) / l1 := by
          have h1' : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
            rw [le_div_iff₀ hW1_pos]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
          have h2' : (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) ≤ (p.L1 : ℝ) * (2000 / l1) :=
            mul_le_mul_of_nonneg_left hW1_inv (Nat.cast_nonneg p.L1)
          linarith only [h1', h2', show (p.L1 : ℝ) * (1 / (p.W1 : ℝ)) = (p.L1 : ℝ) / (p.W1 : ℝ) by ring,
            show (p.L1 : ℝ) * (2000 / l1) = 2000 * (p.L1 : ℝ) / l1 by ring]
        have hB1' : (p.B1 : ℝ) ≤ 10000 * l2 ^ 2 := c.hB1_hi
        have h1' := mul_le_mul hB1' hnum (Nat.cast_nonneg _) (by positivity)
        have hrew : 10000 * l2 ^ 2 * (2000 * (p.L1 : ℝ) / l1) = 2 * 10 ^ 7 * (((p.L1 : ℝ) * l2) * l2 / l1) := by ring
        have h2' : ((p.L1 : ℝ) * l2) * l2 / l1 ≤ 4 * Stgt := by
          have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL1_le hl2_pos.le) hl1_pos.le
          linarith only [h, show 4 * (N : ℝ) * l2 / l1 = 4 * Stgt by dsimp only [Stgt]; ring]
        linarith only [h1', hrew, h2', hS_nn]
      linarith only [ha, hb, hc, hS_nn]
    have h4 : ((h3NearNumBad cp X p.L1 yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 15 * Stgt := by
      have ha : (h3NearNumBad cp X p.L1 yI e L2 : ℝ) + h + 1 ≤ 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := by
        have h1l : (1 : ℝ) ≤ l1 ^ 10 := one_le_pow₀ (by linarith only [c.hl1])
        have hNB' : (h3NearNumBad cp X p.L1 yI e L2 : ℝ) ≤ 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) := hNB
        have hN140 : 0 ≤ (N : ℝ) / l1 ^ 140 := div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 140)
        linarith only [hNB', hh_l1, h1l, hN140]
      have hb : ((p.B2 : ℝ) + 1) * (W : ℝ) ≤ 8000 * l1 ^ 2 := by
        have hB2' : (p.B2 : ℝ) + 1 ≤ 2 * l1 := by have h := c.hB2_hi; linarith only [h, c.hl1]
        have hm := mul_le_mul hB2' hW_hi (Nat.cast_nonneg W) (by linarith only [hl1_pos])
        linarith only [hm, show 2 * l1 * (4000 * l1) = 8000 * l1 ^ 2 by ring]
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      have hrew : 2 * 10 ^ 10 * ((N : ℝ) / l1 ^ 140 + l1 ^ 10) * (8000 * l1 ^ 2) =
          1.6 * 10 ^ 14 * ((N : ℝ) / l1 ^ 138 + l1 ^ 12) := by field_simp [hl1_ne]; ring
      have h138 : (N : ℝ) / l1 ^ 138 ≤ Stgt :=
        le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 138))) hN_div_l1_le
      have h12 : l1 ^ 12 ≤ Stgt := by
        have h12N : l1 ^ 12 ≤ (N : ℝ) / l1 ^ 3 := by
          rw [le_div_iff₀ (pow_pos hl1_pos 3)]
          have h15 : l1 ^ 12 * l1 ^ 3 ≤ l1 ^ 150 := by
            rw [show l1 ^ 12 * l1 ^ 3 = l1 ^ 15 by ring]
            exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
          linarith only [h15, h150, hN4]
        linarith only [h12N, hN_div_l1_le]
      have hrew_l : ((h3NearNumBad cp X p.L1 yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) =
          ((h3NearNumBad cp X p.L1 yI e L2 : ℝ) + h + 1) * (((p.B2 : ℝ) + 1) * (W : ℝ)) := by ring
      linarith only [hrew_l, hc, hrew, h138, h12, hS_nn]
    have h5 : ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ) ≤
        10 ^ 12 * Cm * Mp * Stgt := by
      have ha : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 10 ^ 11 * Cm * Stgt := by
        have h1' : l1 ^ (1 - κ') ≤ l1 := by
          calc l1 ^ (1 - κ') ≤ l1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [c.hl1]) (by linarith only [c.hκ'_pos])
            _ = l1 := Real.rpow_one _
        have h2' : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 := by
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left c.hB3_near_hi (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hCm_nn) (Nat.cast_nonneg (cpJ cp))))
            h1' (Real.rpow_nonneg hl1_pos.le (1 - κ')) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hCm_nn) (Nat.cast_nonneg (cpJ cp))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 300) hl1_pos.le))
          have hTm : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) ≤ 20 * Cm * (cpJ cp : ℝ) * (cpB3 cp : ℝ) * l1 ^ (1 - κ') := c.hTmS1_near_hi
          linarith only [hTm, hm, show 20 * Cm * (cpJ cp : ℝ) * (300 * l1) * l1 = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring]
        have hJ_le : (cpJ cp : ℝ) * l1 ^ 2 ≤ 1.6 * 10 ^ 7 * Stgt := by
          have hh_ne : h ≠ 0 := ne_of_gt hh_pos
          have ha' : (cpJ cp : ℝ) = (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) := by field_simp [hh_ne, hW3_ne]
          rw [ha']
          have hb' := div_le_div_of_nonneg_right hhJ_W3 (mul_nonneg hh_pos.le hW3_pos.le)
          have hrew : (1.6 * 10 ^ 6 * (p.L1 : ℝ) * l2 / l1 + 16 * h * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) =
              1.6 * 10 ^ 6 * ((p.L1 : ℝ) * l2) / (l1 * h * (p.W3 : ℝ)) + 16 := by field_simp [hh_ne, hW3_ne, hl1_ne]
          have hh1 : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr Nat.one_le_two_pow
          have hden : l1 ^ 21 ≤ l1 * h * (p.W3 : ℝ) := by
            have hm := mul_le_mul (mul_le_mul_of_nonneg_left hh1 hl1_pos.le) hW3_20 (pow_nonneg hl1_pos.le 20) (mul_nonneg hl1_pos.le hh_pos.le)
            linarith only [hm, show l1 * 1 * l1 ^ 20 = l1 ^ 21 by ring]
          have hc' : 1.6 * 10 ^ 6 * ((p.L1 : ℝ) * l2) / (l1 * h * (p.W3 : ℝ)) ≤ 6.4 * 10 ^ 6 * (N : ℝ) / l1 ^ 21 := by
            exact div_le_div₀ (by positivity) (by linarith only [hL1_le] : 1.6 * 10 ^ 6 * ((p.L1 : ℝ) * l2) ≤ 6.4 * 10 ^ 6 * (N : ℝ)) (pow_pos hl1_pos 21) hden
          have hJ_bd : (h * (cpJ cp : ℝ) * (p.W3 : ℝ)) / (h * (p.W3 : ℝ)) ≤ 6.4 * 10 ^ 6 * (N : ℝ) / l1 ^ 21 + 16 := by
            linarith only [hb', hrew, hc']
          have hd' := mul_le_mul_of_nonneg_right hJ_bd (sq_nonneg l1)
          have hrew2 : (6.4 * 10 ^ 6 * (N : ℝ) / l1 ^ 21 + 16) * l1 ^ 2 = 6.4 * 10 ^ 6 * ((N : ℝ) / l1 ^ 19) + 16 * l1 ^ 2 := by
            field_simp [hl1_ne]
          have h19 : (N : ℝ) / l1 ^ 19 ≤ Stgt :=
            le_trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 3) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide : 3 ≤ 19))) hN_div_l1_le
          have hl2S : l1 ^ 2 ≤ Stgt := by
            have hl2N : l1 ^ 2 ≤ (N : ℝ) / l1 ^ 3 := by
              rw [le_div_iff₀ (pow_pos hl1_pos 3)]
              have h5 : l1 ^ 2 * l1 ^ 3 ≤ l1 ^ 150 := by
                rw [show l1 ^ 2 * l1 ^ 3 = l1 ^ 5 by ring]
                exact pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
              have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
                calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
                  _ = (N : ℝ) := Real.rpow_one _
              have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
              linarith only [h5, h150, hN4]
            linarith only [hl2N, hN_div_l1_le]
          linarith only [hd', hrew2, h19, hl2S, hS_nn]
        have hm := mul_le_mul_of_nonneg_left hJ_le (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 6000 * Cm)
        have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
        linarith only [h2', hm, hCmS,
          show 6000 * Cm * ((cpJ cp : ℝ) * l1 ^ 2) = 6000 * Cm * (cpJ cp : ℝ) * l1 ^ 2 by ring,
          show 6000 * Cm * (1.6 * 10 ^ 7 * Stgt) = 9.6 * 10 ^ 10 * (Cm * Stgt) by ring,
          show 10 ^ 11 * Cm * Stgt = 10 ^ 11 * (Cm * Stgt) by ring]
      have hb : (mulTimeBound M (6000 * W) : ℝ) ≤ 10 ^ 9 * Cm * Stgt := by
        have hl12 : l1 * l2 ≤ Stgt := by
          have hl12N : l1 * l2 ≤ (N : ℝ) / l1 ^ 3 := by
            rw [le_div_iff₀ (pow_pos hl1_pos 3)]
            have h1 : l1 * l2 * l1 ^ 3 ≤ l1 ^ 5 := by
              have hm := mul_le_mul_of_nonneg_left c.hl2_le_l1 (pow_nonneg hl1_pos.le 4)
              linarith only [hm, show l1 * l2 * l1 ^ 3 = l1 ^ 4 * l2 by ring, show l1 ^ 4 * l1 = l1 ^ 5 by ring]
            have h5 : l1 ^ 5 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by have := c.hN; omega)) (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            have h150 : l1 ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := c.h150
            linarith only [h1, h5, h150, hN4]
          linarith only [hl12N, hN_div_l1_le]
        have hm := mul_le_mul_of_nonneg_left hl12 (mul_nonneg (by norm_num) hCm_nn : 0 ≤ 10 ^ 9 * Cm)
        have hTmW' : (mulTimeBound M (6000 * W) : ℝ) ≤ 10 ^ 9 * Cm * l1 * l2 := c.hTmW_hi
        linarith only [hTmW', hm, show 10 ^ 9 * Cm * (l1 * l2) = 10 ^ 9 * Cm * l1 * l2 by ring]
      have hCmS : 0 ≤ Cm * Stgt := mul_nonneg hCm_nn hS_nn
      have hsum_le : (mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ) ≤ 2 * 10 ^ 11 * Cm * Stgt := by
        linarith only [ha, hb, hCmS]
      have hc := mul_le_mul hsum_le c.hMp_ge (Nat.cast_nonneg _) (by positivity)
      have hCMpS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
      linarith only [hc, hCMpS, show 2 * 10 ^ 11 * Cm * Stgt * Mp = 2 * 10 ^ 11 * Cm * Mp * Stgt by ring]
    have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hCm1, c.hMp1]
    nlinarith only [h1, h2, h3, h4, h5, hS_nn, hCM]
  have hcast : (h3NearBS M cp X p.L1 yI e L2 W ρ1 ρ3 : ℝ) =
      (h * (((ρ3 : ℝ) + 1) * (cpJ cp : ℝ) + (p.Q : ℝ) * (cpJ cp : ℝ) + ((Nat.sqrt L2 : ℝ) + 3) + 1) * (W : ℝ) +
        h * ((L2 / (p.W1 + p.W1) : ℕ) : ℝ)) +
      (((ρ1 : ℝ) + 1) * (W : ℝ) + (dyadicMaxLevelMulSpace M p.Q e (cpB3 cp) : ℝ) +
        (cpJ cp : ℝ) * (p.B2 : ℝ) + (p.Q : ℝ) * (((L2 + L2) / p.W3 : ℕ) : ℝ) +
        (p.B1 : ℝ) * ((p.L1 / p.W1 : ℕ) : ℝ) + (p.B1 : ℝ) * (((natEnc p.B1).length : ℝ) + 1) + (p.R4 : ℝ) +
        ((h3NearNumBad cp X p.L1 yI e L2 : ℝ) + h + 1) * ((p.B2 : ℝ) + 1) * (W : ℝ) +
        ((mulTimeBound M (3 * cpJ cp * cpB3 cp) : ℝ) + (mulTimeBound M (6000 * W) : ℝ)) * (maxPushCount M.tm : ℝ)) := by
    unfold h3NearBS
    have hcpW1 : cpW1 cp = p.W1 := rfl
    have hcpQ : cpQ cp = p.Q := rfl
    have hcpB1 : cpB1 cp = p.B1 := rfl
    have hcpB2 : cpB2 cp = p.B2 := rfl
    have hcpR4 : cpR4 cp = p.R4 := rfl
    have hcpW3 : cpW3 cp = p.W3 := ((thm2FastGuard_eq_true_iff N p).mp c.hguard).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [h]
    rw [hcpW1, hcpQ, hcpB1, hcpB2, hcpR4, hcpW3]
    push_cast; ring
  dsimp only; rw [hcast]
  change _ ≤ 10 ^ 20 * Cm * Mp * Stgt
  have hCM : (1 : ℝ) ≤ Cm * Mp := by nlinarith only [c.hCm1, c.hMp1]
  have hS_cm : Stgt ≤ Cm * Mp * Stgt := le_mul_of_one_le_left hS_nn hCM
  have hCmS : 0 ≤ Cm * Mp * Stgt := mul_nonneg (mul_nonneg hCm_nn hMp_nn) hS_nn
  linarith only [hS1, hS2, hS_cm, hCmS,
    show 10 ^ 18 * Cm * Mp * Stgt = 10 ^ 18 * (Cm * Mp * Stgt) by ring,
    show 10 ^ 20 * Cm * Mp * Stgt = 10 ^ 20 * (Cm * Mp * Stgt) by ring]


end ConvAsympIrreducible

end PrimeFinTM2.TM2.Main
