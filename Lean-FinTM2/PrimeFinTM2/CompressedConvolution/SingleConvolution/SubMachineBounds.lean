import PrimeFinTM2.CompressedConvolution.SingleConvolution.Machine

/-!
# Compressed Shifted Convolutions (Lemma 9 & Remark 4) — Bounds of the Sub-Machines

Imports `Machine.lean` (which defines and proves exact algebraic
correctness & overflow-witness bounds for `tmMultiPairConv M`, `tmMultiPairConvXor M`, and
`tmSingleConv M`) and proves the time and working-space bounds of their
sub-machines, on which `ChannelLoopAndTopLevelBounds.lean` builds the bounds of Lemma 9
(Eq. (4.8)) and Remark 4 (Eq. (4.18)) of `Paper/main.tex`.
-/

open Turing Computability StateTransition PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.CompressedConvolution

namespace PrimeFinTM2.TM2.CompressedConvolution

lemma multiConvParamsEnc_length (cp : ConvParams) (X L x0 : ℕ) :
    (multiConvParamsEnc (cp, (X, (L, x0)))).length =
      2 * (convParamsEnc cp).length + 2 * (natEnc X).length +
      2 * (natEnc L).length + (natEnc x0).length + 6 := by
  have h1 := pairBitEnc_length convParamsEnc (pairBitEnc natEnc nat2Enc) (cp, (X, (L, x0)))
  have h2 := pairBitEnc_length natEnc nat2Enc (X, (L, x0))
  have h3 := pairBitEnc_length natEnc natEnc (L, x0)
  dsimp only [multiConvParamsEnc, nat2Enc] at h1 h2 h3 ⊢
  omega

lemma tmComputeOmega_bounds :
    ∃ C : ℕ, ∀ (cp : ConvParams) (W : ℕ),
      4 ≤ cpB cp → 2 ≤ cpS cp →
      (convParamsEnc cp).length + 4 * cpB cp + cpS cp + 50 ≤ W →
      tmComputeOmega.timeOf cp ≤ C * ((cpS cp + 1) * W ^ 2) ∧
      tmComputeOmega.spaceOf cp ≤ C * W ∧
      (fxComplexEnc (omegaOfCp cp)).length ≤ W := by
  rcases isLinM_tmCpB with ⟨Cb, hCb⟩
  rcases isLinM_tmCpS with ⟨Cs, hCs⟩
  rcases isLinM_tmNatPairToFx with ⟨Cfx, hCfx⟩
  set Cbase := Cb + Cs + Cfx + 1
  refine ⟨10 ^ 18 * Cbase, fun cp W hB hs hW => ?_⟩
  have hcpL : (convParamsEnc cp).length ≤ W := by omega
  have hBL : (natEnc (cpB cp)).length ≤ W := by
    have : (natEnc (cpB cp)).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpB]; simp only [pairBitEnc_length]; omega
    omega
  have hsL : (natEnc (cpS cp)).length ≤ W := by
    have : (natEnc (cpS cp)).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpS]; simp only [pairBitEnc_length]; omega
    omega
  have hW_pos : 1 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hW_sW2 : W ≤ (cpS cp + 1) * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hBT_C : (cpS cp + 1) * W ^ 2 ≤ Cbase * ((cpS cp + 1) * W ^ 2) := Nat.le_mul_of_pos_left _ hC1
  have hW_C : W ≤ Cbase * W := Nat.le_mul_of_pos_left W hC1
  have hOm := halfAngleFixed_natAbs_lt_pow3 hB hs
  have hOmL : (fxComplexEnc (omegaOfCp cp)).length ≤ W := le_trans hOm.2.2 (by omega)
  have hPairL : (nat2Enc (halfAngleFixed (2 ^ cpB cp) (cpS cp))).length ≤ W := by
    have h1 : (natEnc (halfAngleFixed (2 ^ cpB cp) (cpS cp)).1).length ≤ cpB cp + 3 := by
      rw [natEnc_length, Nat.size_le]; exact hOm.1
    have h2 : (natEnc (halfAngleFixed (2 ^ cpB cp) (cpS cp)).2).length ≤ cpB cp + 3 := by
      rw [natEnc_length, Nat.size_le]; exact hOm.2.1
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega
  have hBb := hCb cp trivial; dsimp only at hBb
  have hSb := hCs cp trivial; dsimp only at hSb
  have hB_t : tmCpB.timeOf cp ≤ 2 * (Cbase * W) := by
    have : Cb * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * W) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by omega)
    have : Cbase * (2 * W) = 2 * (Cbase * W) := by ring
    exact le_trans hBb.1 (by omega)
  have hB_s : tmCpB.spaceOf cp ≤ 2 * (Cbase * W) := by
    have : Cb * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * W) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by omega)
    have : Cbase * (2 * W) = 2 * (Cbase * W) := by ring
    exact le_trans hBb.2.1 (by omega)
  have hS_t : tmCpS.timeOf cp ≤ 2 * (Cbase * W) := by
    have : Cs * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * W) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by omega)
    have : Cbase * (2 * W) = 2 * (Cbase * W) := by ring
    exact le_trans hSb.1 (by omega)
  have hS_s : tmCpS.spaceOf cp ≤ 2 * (Cbase * W) := by
    have : Cs * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * W) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by omega)
    have : Cbase * (2 * W) = 2 * (Cbase * W) := by ring
    exact le_trans hSb.2.1 (by omega)
  have ⟨hBS_t, hBS_s, hBS_o⟩ := tm_pair_ts tmCpB tmCpS cp hB_t hB_s hS_t hS_s hcpL hBL hsL
  have hHA_t : tmHalfAngleOmega.timeOf (cpB cp, cpS cp) ≤ 6 * 10 ^ 15 * ((cpS cp + 1) * W ^ 2) := by
    have h0 := tmHalfAngleOmega_timeOf_le (cpB cp, cpS cp); dsimp only at h0
    have hSL_le : (natEnc (cpS cp)).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, cpS]; simp only [pairBitEnc_length]; omega
    have h1 : (cpB cp + (natEnc (cpS cp)).length + 4) ^ 2 ≤ W ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (cpS cp + 1) * (cpB cp + (natEnc (cpS cp)).length + 4) ^ 2 ≤ (cpS cp + 1) * W ^ 2 :=
      Nat.mul_le_mul_left _ h1
    have hpos : 1 ≤ (cpS cp + 1) * W ^ 2 := by nlinarith only [hW_pos]
    linarith only [h0, h2, hpos]
  have hHA_s : tmHalfAngleOmega.spaceOf (cpB cp, cpS cp) ≤ 4 * 10 ^ 7 * W := by
    have h0 := tmHalfAngleOmega_spaceOf_le (cpB cp, cpS cp); dsimp only at h0; omega
  have hBS_t' : (TM2Spec.pair tmCpB tmCpS).timeOf cp ≤ 50 * (Cbase * ((cpS cp + 1) * W ^ 2)) := by
    have h1 : Cbase * W ≤ Cbase * ((cpS cp + 1) * W ^ 2) := Nat.mul_le_mul_left Cbase hW_sW2
    linarith only [hBS_t, h1, hW_sW2, hBT_C, hW_pos]
  have ⟨hO1_t, hO1_s⟩ := tm_comp_ts (TM2Spec.pair tmCpB tmCpS) tmHalfAngleOmega cp hBS_t' hBS_s hHA_t hHA_s hcpL hBS_o hPairL
  have hFx := hCfx (halfAngleFixed (2 ^ cpB cp) (cpS cp)) trivial; dsimp only at hFx
  have hFx_t : tmNatPairToFx.timeOf (halfAngleFixed (2 ^ cpB cp) (cpS cp)) ≤ 2 * (Cbase * W) := by
    have : Cfx * ((nat2Enc (halfAngleFixed (2 ^ cpB cp) (cpS cp))).length + 1) ≤ Cbase * (2 * W) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by omega)
    have : Cbase * (2 * W) = 2 * (Cbase * W) := by ring
    exact le_trans hFx.1 (by omega)
  have hFx_s : tmNatPairToFx.spaceOf (halfAngleFixed (2 ^ cpB cp) (cpS cp)) ≤ 2 * (Cbase * W) := by
    have : Cfx * ((nat2Enc (halfAngleFixed (2 ^ cpB cp) (cpS cp))).length + 1) ≤ Cbase * (2 * W) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by omega)
    have : Cbase * (2 * W) = 2 * (Cbase * W) := by ring
    exact le_trans hFx.2.1 (by omega)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ tmNatPairToFx cp hO1_t hO1_s hFx_t hFx_s hcpL hPairL hOmL
  have hdistT : 10 ^ 18 * Cbase * ((cpS cp + 1) * W ^ 2) = 10 ^ 18 * (Cbase * ((cpS cp + 1) * W ^ 2)) := by ring
  have hdistS : 10 ^ 18 * Cbase * W = 10 ^ 18 * (Cbase * W) := by ring
  have hCW_BT : Cbase * W ≤ Cbase * ((cpS cp + 1) * W ^ 2) := Nat.mul_le_mul_left Cbase hW_sW2
  refine ⟨?_, ?_, hOmL⟩
  · dsimp only [tmComputeOmega]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, hCW_BT, hW_sW2, hBT_C, hW_pos]
  · dsimp only [tmComputeOmega]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hW_C, hW_pos]

attribute [local irreducible] tmComputeOmega

lemma tmStage4ParamsOf_bounds :
    ∃ C : ℕ, ∀ (p : MultiConvParams) (W : ℕ),
      (convParamsEnc p.1).length + cpS p.1 + 20 ≤ W →
      (natEnc p.2.1).length ≤ W → (natEnc p.2.2.1).length ≤ W → (natEnc p.2.2.2).length ≤ W →
      tmStage4CompParamsOf.timeOf p ≤ C * W ∧ tmStage4CompParamsOf.spaceOf p ≤ C * W ∧
      tmStage4ChanParamsOf.timeOf p ≤ C * W ∧ tmStage4ChanParamsOf.spaceOf p ≤ C * W := by
  have hP1 := hasTSO_fst convParamsEnc (pairBitEnc natEnc nat2Enc)
  have hP2 := hasTSO_snd convParamsEnc (pairBitEnc natEnc nat2Enc)
  have hW1 := hasTSOOn_comp (fun _ _ => trivial) hP1 isLinM_tmCpW1
  have hW2 := hasTSOOn_comp (fun _ _ => trivial) hP1 isLinM_tmCpW2
  have hQ  := hasTSOOn_comp (fun _ _ => trivial) hP1 isLinM_tmCpQ
  have hB2 := hasTSOOn_comp (fun _ _ => trivial) hP1 isLinM_tmCpB2
  have hR4 := hasTSOOn_comp (fun _ _ => trivial) hP1 isLinM_tmCpR4
  have hJ  := hasTSOOn_comp (fun _ _ => trivial) hP1 hasTSO_tmCpJ
  have hComp := hasTSOOn_congr _ stage4CompParamsOf_eq_comp
    (hasTSOOn_pair (hasTSOOn_pair (hasTSOOn_pair hW1 hW2) (hasTSOOn_pair hQ hB2))
      (hasTSOOn_pair (hasTSOOn_pair hR4 hJ) hP2))
  have hX := hasTSOOn_comp (fun _ _ => trivial) hP2 (hasTSO_fst natEnc nat2Enc)
  have hLx := hasTSOOn_comp (fun _ _ => trivial) hP2 (hasTSO_snd natEnc nat2Enc)
  have hChan := hasTSOOn_congr _ stage4ChanParamsOf_eq_comp
    (hasTSOOn_pair (hasTSOOn_pair (hasTSOOn_pair hW1 hQ) (hasTSOOn_pair hB2 hR4))
      (hasTSOOn_pair (hasTSOOn_pair hJ hX) hLx))
  rcases hComp with ⟨C1, hC1⟩
  rcases hChan with ⟨C2, hC2⟩
  refine ⟨2000 * (C1 + C2 + 1), fun p W hcp hX hL hx0 => ?_⟩
  rcases p with ⟨cp, X, L, x0⟩
  have h1 := hC1 (cp, (X, (L, x0))) trivial; dsimp only at h1
  have h2 := hC2 (cp, (X, (L, x0))) trivial; dsimp only at h2
  have hpL : (multiConvParamsEnc (cp, (X, (L, x0)))).length ≤ 10 * W := by
    simp only [multiConvParamsEnc, nat2Enc, pairBitEnc_length] at hcp hX hL hx0 ⊢; omega
  -- Pull clean linear bounds directly from `h1` & `h2`!
  have h1_t : tmStage4CompParamsOf.timeOf (cp, (X, (L, x0))) ≤ C1 * (800 * W) := by
    refine le_trans h1.1 (Nat.mul_le_mul_left C1 ?_)
    simp only [nat2Enc, pairBitEnc_length] at hcp hX hL hx0 ⊢; omega
  have h1_s : tmStage4CompParamsOf.spaceOf (cp, (X, (L, x0))) ≤ C1 * (800 * W) := by
    refine le_trans h1.2.1 (Nat.mul_le_mul_left C1 ?_)
    simp only [nat2Enc, pairBitEnc_length] at hcp hX hL hx0 ⊢; omega
  have h2_t : tmStage4ChanParamsOf.timeOf (cp, (X, (L, x0))) ≤ C2 * (800 * W) := by
    refine le_trans h2.1 (Nat.mul_le_mul_left C2 ?_)
    simp only [nat2Enc, pairBitEnc_length] at hcp hX hL hx0 ⊢; omega
  have h2_s : tmStage4ChanParamsOf.spaceOf (cp, (X, (L, x0))) ≤ C2 * (800 * W) := by
    refine le_trans h2.2.1 (Nat.mul_le_mul_left C2 ?_)
    simp only [nat2Enc, pairBitEnc_length] at hcp hX hL hx0 ⊢; omega
  have hmul : 2000 * (C1 + C2 + 1) * W = 2000 * (C1 * W) + 2000 * (C2 * W) + 2000 * W := by ring
  have hm1 : C1 * (800 * W) = 800 * (C1 * W) := by ring
  have hm2 : C2 * (800 * W) = 800 * (C2 * W) := by ring
  exact ⟨by omega, by omega, by omega, by omega⟩

attribute [local irreducible] tmStage4CompParamsOf tmStage4ChanParamsOf

set_option maxHeartbeats 800000 in
/-- Complexity & output bounds for `tmMultiStage1 M` across `K` pairs. -/
lemma tmMultiStage1_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (isW : Bool) (ω : FxComplex) (pairs : List (List ℕ × List ℕ)) (W ρ3 : ℕ),
      1 ≤ cpW1 cp → 1 ≤ cpQ cp → 1 ≤ cpB2 cp → 1 ≤ cpP cp → cpP cp ≤ cpJ cp →
      (convParamsEnc cp).length + cpB cp + cpB3 cp + cpS cp + cpB2 cp * cpR4 cp + 100 ≤ W →
      3 * cpB3 cp + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      (∀ j < 2 * cpJ cp, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
        (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W) →
      (∀ pr ∈ pairs,
        (∀ x ∈ pr.1, (natEnc x).length ≤ W ∧ x < cpP cp * cpB2 cp * cpW3 cp) ∧
        (∀ y ∈ pr.2, (natEnc y).length ≤ W ∧ y < cpP cp * cpB2 cp * cpW3 cp) ∧
        2 * (cpB cp + (natEnc (if isW then (pr.1.map fun x => 2 ^ (cpR4 cp * ((x / cpW3 cp) % cpB2 cp))).sum else pr.1.length)).length) + 10 ≤ W ∧
        2 * (cpB cp + (natEnc (if isW then (pr.2.map fun y => 2 ^ (cpR4 cp * ((y / cpW3 cp) % cpB2 cp))).sum else pr.2.length)).length) + 10 ≤ W ∧
        (stage1PairFastFn ((cp, isW), (ω, pr))).1.1.length ≤ ρ3 ∧
        (stage1PairFastFn ((cp, isW), (ω, pr))).2.1.length ≤ ρ3) →
      let q : MultiS1Ctx × List (List ℕ × List ℕ) := (((cp, isW), ω), pairs)
      let res := multiStage1Fn q
      let K := pairs.length
      let Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
      let J := cpJ cp; let B3 := cpB3 cp
      let L_N := Nat.log 2 (Ntot + 1) + 2
      let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
      (tmMultiStage1 M).timeOf q ≤
        C * ((K + 1) * (ρ3 + 1) * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_rJ) +
          (Ntot + K + 1) * (L_N * W ^ 2 + mulTimeBound M (48 * W))) ∧
      (tmMultiStage1 M).spaceOf q ≤
        C * ((K + 1) * (ρ3 + 1) * J * W + mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
          mulTimeBound M (48 * W) * maxPushCount M.tm + (Ntot + K + 1) * W) ∧
      (listBitEnc stage1PairOutEnc res).length ≤ C * ((K + 1) * (ρ3 + 1) * J * W) ∧
      res.length = K ∧
      (∀ sp ∈ res,
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp ∧ (natEnc tag).length ≤ 24 * W) ∧
        sp.1.2.length = J ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ 12 * W + 18) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp ∧ (natEnc tag).length ≤ 24 * W) ∧
        sp.2.2.length = J ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ 12 * W + 18)) := by
  obtain ⟨Cp1, hCp1⟩ := tmConvStage1Pair_bounds M
  obtain ⟨Ch1, hCh1⟩ := tmConvStage1Half_bounds M
  set Cbase := Cp1 + Ch1 + 1
  refine ⟨10 ^ 6 * Cbase, fun cp isW ω pairs W ρ3 hW1 hQ hB2 hP hPJ hW hB3W hω hch hpairs => ?_⟩
  dsimp only
  set ctx : MultiS1Ctx := ((cp, isW), ω)
  set q := (ctx, pairs)
  set K := pairs.length
  set Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  set J := cpJ cp; set B3 := cpB3 cp
  set L_N := Nat.log 2 (Ntot + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  set Tp := mulTimeBound M (3 * J * B3); set T2 := mulTimeBound M (2 * W); set T48 := mulTimeBound M (48 * W)
  set Sp := Tp * maxPushCount M.tm; set S48 := T48 * maxPushCount M.tm
  set BT := (K + 1) * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (Ntot + K + 1) * (L_N * W ^ 2 + T48)
  set BS := (K + 1) * (ρ3 + 1) * J * W + Sp + S48 + (Ntot + K + 1) * W
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW_pos : 1 ≤ W := by omega
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hctxL : (multiS1CtxEnc ctx).length ≤ 10 * W := by
    dsimp only [multiS1CtxEnc, ctx]
    rw [pairBitEnc_length, pairBitEnc_length]; simp only [boolBitEnc, List.length_singleton]; omega
  -- Helper: single-step bound on `tmMultiStage1Step M` for any `pr ∈ pairs`
  have hStep : ∀ pr ∈ pairs,
      let npr := pr.1.length + pr.2.length
      (tmMultiStage1Step M).timeOf (ctx, pr) ≤
        20000 * Cbase * ((ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (npr + 1) * (L_N * W ^ 2 + T48)) ∧
      (tmMultiStage1Step M).spaceOf (ctx, pr) ≤
        20000 * Cbase * ((ρ3 + 1) * J * W + Sp + S48 + (npr + 1) * W) ∧
      (stage1PairOutEnc (stage1PairFastFn ((cp, isW), (ω, pr)))).length ≤ Cbase * ((ρ3 + 1) * J * W) ∧
      (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * ((npr + 1) * W) := by
    intro pr hpr
    have hp := hpairs pr hpr
    set npr := pr.1.length + pr.2.length
    have hnpr_le : npr ≤ Ntot := by
      have hmem : npr ∈ pairs.map fun p => p.1.length + p.2.length := List.mem_map.mpr ⟨pr, hpr, rfl⟩
      exact List.le_sum_of_mem hmem
    have hLn_le : Nat.log 2 (npr + 1) + 2 ≤ L_N := by
      have := Nat.log_mono_right (b := 2) (show npr + 1 ≤ Ntot + 1 by omega); dsimp only [L_N]; omega
    have hbp := hCp1 cp isW ω pr.1 pr.2 W ρ3 hW1 hQ hB2 hP hPJ hW hB3W hω hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hch hp.2.2.2.2.1 hp.2.2.2.2.2
    dsimp only at hbp
    have hxsL : (listBitEnc natEnc pr.1).length ≤ 3 * ((npr + 1) * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc W pr.1 (fun x hx => (hp.1 x hx).1)
      calc _ ≤ pr.1.length * (2 * W + 2) := h1
        _ ≤ (npr + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * ((npr + 1) * W) := by ring
    have hysL : (listBitEnc natEnc pr.2).length ≤ 3 * ((npr + 1) * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc W pr.2 (fun y hy => (hp.2.1 y hy).1)
      calc _ ≤ pr.2.length * (2 * W + 2) := h1
        _ ≤ (npr + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3 * ((npr + 1) * W) := by ring
    have hprL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * ((npr + 1) * W) := by
      rw [pairBitEnc_length]
      have h1 : 2 ≤ (npr + 1) * W := by nlinarith only [hW100]
      linarith only [hxsL, hysL, h1]
    have hinL : (pairBitEnc multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (ctx, pr)).length ≤
        32 * ((npr + 1) * W) := by
      rw [pairBitEnc_length]; dsimp only
      have : W ≤ (npr + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos npr); omega
    have hCpWL : (pairBitEnc convParamsEnc boolBitEnc (cp, isW)).length ≤ 3 * W := by
      rw [pairBitEnc_length]; simp [boolBitEnc]; omega
    let mCtx := TM2Spec.fst multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
    let mPr := TM2Spec.snd multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
    let mCpW := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc convParamsEnc boolBitEnc) fxComplexEnc)
    let mOm := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc convParamsEnc boolBitEnc) fxComplexEnc)
    have ⟨hCx_t, hCx_s⟩ := tm_fst_ts _ _ (ctx, pr) hctxL hprL
    have ⟨hPr_t, hPr_s⟩ := tm_snd_ts _ _ (ctx, pr) hctxL hprL
    have ⟨hCwf_t, hCwf_s⟩ := tm_fst_ts _ _ ctx hCpWL hω
    have ⟨hOmf_t, hOmf_s⟩ := tm_snd_ts _ _ ctx hCpWL hω
    have ⟨hCw_t, hCw_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) (ctx, pr) hCx_t hCx_s hCwf_t hCwf_s hinL hctxL hCpWL
    have ⟨hOm_t, hOm_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) (ctx, pr) hCx_t hCx_s hOmf_t hOmf_s hinL hctxL hω
    have ⟨hOP_t, hOP_s, hOP_o⟩ := tm_pair_ts mOm mPr (ctx, pr) hOm_t hOm_s hPr_t hPr_s hinL hω hprL
    have ⟨hIn1_t, hIn1_s, hIn1_o⟩ := tm_pair_ts mCpW _ (ctx, pr) hCw_t hCw_s hOP_t hOP_s hinL hCpWL hOP_o
    set sBT := (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (npr + 1) * (L_N * W ^ 2 + T48)
    set sBS := (ρ3 + 1) * J * W + Sp + S48 + (npr + 1) * W
    have hs1_t : (tmConvStage1Pair M).timeOf ((cp, isW), (ω, pr)) ≤ Cbase * sBT := by
      refine le_trans hbp.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) ?_)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLn_le) _)) _
    have hs1_s : (tmConvStage1Pair M).spaceOf ((cp, isW), (ω, pr)) ≤ Cbase * sBS :=
      le_trans hbp.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))
    have hs1_o : (stage1PairOutEnc (stage1PairFastFn ((cp, isW), (ω, pr)))).length ≤ Cbase * ((ρ3 + 1) * J * W) :=
      le_trans hbp.2.2.2.2 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))
    have ⟨hS1_t, hS1_s⟩ := tm_comp_ts _ (tmConvStage1Pair M) (ctx, pr) hIn1_t hIn1_s hs1_t hs1_s hinL hIn1_o hs1_o
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx _ (ctx, pr) hCx_t hCx_s hS1_t hS1_s hinL hctxL hs1_o
    have hW_npr : W ≤ (npr + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos npr)
    have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
    have hnprW_sBT : (npr + 1) * W ≤ sBT := by
      have ha : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
      have hb : (npr + 1) * W ≤ (npr + 1) * (L_N * W ^ 2 + T48) := Nat.mul_le_mul_left _ (by omega)
      dsimp only [sBT]; omega
    have hrJW_sBT : (ρ3 + 1) * J * W ≤ sBT := by
      have ha : J * W ≤ J * (T2 + W) * L_rJ :=
        le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W T2)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
      have hb : (ρ3 + 1) * (J * W) ≤ (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) :=
        Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
      have hc : (ρ3 + 1) * (J * W) = (ρ3 + 1) * J * W := by ring
      dsimp only [sBT]; omega
    have hCo_sBT : Cbase * ((ρ3 + 1) * J * W) ≤ Cbase * sBT := Nat.mul_le_mul_left Cbase hrJW_sBT
    have hCo_sBS : Cbase * ((ρ3 + 1) * J * W) ≤ Cbase * sBS := Nat.mul_le_mul_left Cbase (by dsimp only [sBS]; omega)
    have h1_sBT : sBT ≤ Cbase * sBT := Nat.le_mul_of_pos_left _ hC1
    have h1_sBS : sBS ≤ Cbase * sBS := Nat.le_mul_of_pos_left _ hC1
    have hnprW_sBS : (npr + 1) * W ≤ sBS := by dsimp only [sBS]; omega
    have hpos_sBS : 1 ≤ sBS := le_trans (Nat.mul_pos (Nat.succ_pos npr) hW_pos) hnprW_sBS
    have hpos_sBT : 1 ≤ sBT := le_trans (Nat.mul_pos (Nat.succ_pos npr) hW_pos) hnprW_sBT
    have hdT : 20000 * Cbase * sBT = 20000 * (Cbase * sBT) := by ring
    have hdS : 20000 * Cbase * sBS = 20000 * (Cbase * sBS) := by ring
    refine ⟨?_, ?_, hs1_o, hprL⟩
    · change (TM2Spec.pair mCtx (TM2Spec.comp (TM2Spec.pair mCpW (TM2Spec.pair mOm mPr)) (tmConvStage1Pair M))).timeOf (ctx, pr) ≤ 20000 * Cbase * sBT
      linarith only [hAll_t, hdT, hCo_sBT, hW_npr, hnprW_sBT, h1_sBT, hpos_sBT]
    · change (TM2Spec.pair mCtx (TM2Spec.comp (TM2Spec.pair mCpW (TM2Spec.pair mOm mPr)) (tmConvStage1Pair M))).spaceOf (ctx, pr) ≤ 20000 * Cbase * sBS
      linarith only [hAll_s, hdS, hCo_sBS, hW_npr, hnprW_sBS, h1_sBS, hpos_sBS]
  -- Scan map induction over `pairs`!
  have hScan : ∀ (ls : List (List ℕ × List ℕ)), (∀ pr ∈ ls, pr ∈ pairs) →
      let nls := (ls.map fun pr => pr.1.length + pr.2.length).sum
      listScanTime (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2))))
        (fun p => 2 * (tmMultiStage1Step M).timeOf p +
          6 * (multiS1CtxEnc p.1).length + 8 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) p.2).length +
          18 * (multiS1CtxEnc p.1).length + 6 * (stage1PairOutEnc (stage1PairFastFn (p.1.1, (p.1.2, p.2)))).length + 52)
        ctx ls ≤
        60000 * Cbase * (ls.length * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (nls + ls.length) * (L_N * W ^ 2 + T48)) ∧
      listScanSpace (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2))))
        (fun p => (tmMultiStage1Step M).spaceOf p +
          4 * (multiS1CtxEnc p.1).length + 2 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) p.2).length +
          4 * (multiS1CtxEnc p.1).length + 2 * (stage1PairOutEnc (stage1PairFastFn (p.1.1, (p.1.2, p.2)))).length + 12)
        ctx ls ≤
        60000 * Cbase * ((ρ3 + 1) * J * W + Sp + S48 + (Ntot + 1) * W) ∧
      (listBitEnc stage1PairOutEnc (listScanMap (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2)))) ctx ls)).length ≤
        3 * Cbase * (ls.length * ((ρ3 + 1) * J * W)) ∧
      (pairListEnc ls).length ≤ 25 * ((nls + ls.length) * W) := by
    intro ls; induction ls with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc, pairListEnc]
    | cons pr rest ih =>
      intro hls
      have hpr := hls pr List.mem_cons_self
      have hst := hStep pr hpr
      have hrec := ih (fun x hx => hls x (List.mem_cons_of_mem pr hx))
      set npr := pr.1.length + pr.2.length
      set nrest := (rest.map fun p => p.1.length + p.2.length).sum
      have hnpr_le : npr ≤ Ntot := List.le_sum_of_mem (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
      have hconsOut : (listBitEnc stage1PairOutEnc (stage1PairFastFn (ctx.1, (ctx.2, pr)) ::
          listScanMap (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2)))) ctx rest)).length =
          2 * (stage1PairOutEnc (stage1PairFastFn (ctx.1, (ctx.2, pr)))).length + 2 +
            (listBitEnc stage1PairOutEnc (listScanMap (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2)))) ctx rest)).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      have hconsIn : (pairListEnc (pr :: rest)).length =
          2 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length + 2 + (pairListEnc rest).length := by
        simp only [pairListEnc, listBitEnc_length, List.map_cons, List.sum_cons]
      simp only [listScanTime, listScanSpace, listScanMap, List.length_cons, List.map_cons, List.sum_cons]
      have hrJW_pos : 100 ≤ (ρ3 + 1) * J * W := by
        have h1 : 1 ≤ (ρ3 + 1) * J := Nat.mul_pos (Nat.succ_pos ρ3) hJ1
        nlinarith only [h1, hW100]
      have hrJW_T : (ρ3 + 1) * J * W ≤ (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) := by
        have ha : J * W ≤ J * (T2 + W) * L_rJ :=
          le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W T2)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
        have hb : (ρ3 + 1) * (J * W) ≤ (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) :=
          Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
        have hc : (ρ3 + 1) * (J * W) = (ρ3 + 1) * J * W := by ring
        linarith only [hb, hc]
      have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
      have hnprW_T : (npr + 1) * W ≤ (npr + 1) * (L_N * W ^ 2 + T48) :=
        Nat.mul_le_mul_left _ (by have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega)); omega)
      have hst3 : (stage1PairOutEnc (stage1PairFastFn (ctx.1, (ctx.2, pr)))).length ≤ Cbase * ((ρ3 + 1) * J * W) := hst.2.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · set uT := (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (npr + 1) * (L_N * W ^ 2 + T48)
        have h1 : 60000 * Cbase * ((rest.length + 1) * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) +
            (npr + nrest + (rest.length + 1)) * (L_N * W ^ 2 + T48)) =
            60000 * (Cbase * uT) +
              60000 * Cbase * (rest.length * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (nrest + rest.length) * (L_N * W ^ 2 + T48)) := by
          dsimp only [uT]; ring
        have h2 : 20000 * Cbase * uT = 20000 * (Cbase * uT) := by ring
        have h3 : Cbase * ((ρ3 + 1) * J * W) ≤ Cbase * uT := Nat.mul_le_mul_left Cbase (by dsimp only [uT]; omega)
        have h4 : uT ≤ Cbase * uT := Nat.le_mul_of_pos_left _ hC1
        have h5 : W ≤ (npr + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos npr)
        have h7 : (npr + 1) * W ≤ uT := le_trans hnprW_T (Nat.le_add_left _ _)
        have h6 : 1 ≤ uT := le_trans (Nat.mul_pos (Nat.succ_pos npr) hW_pos) h7
        have hst1 : (tmMultiStage1Step M).timeOf (ctx, pr) ≤ 20000 * (Cbase * uT) := h2 ▸ hst.1
        have hst4 : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * uT :=
          le_trans hst.2.2.2 (Nat.mul_le_mul_left 10 h7)
        have hrec1 := hrec.1
        dsimp only [npr, nrest] at h1 hrec1 ⊢
        linarith only [hst1, hst3, hst4, hrec1, hctxL, h1, h3, h4, h5, h6, h7]
      · refine max_le ?_ hrec.2.1
        set uS := (ρ3 + 1) * J * W + Sp + S48 + (Ntot + 1) * W
        have h1 : (ρ3 + 1) * J * W + Sp + S48 + (npr + 1) * W ≤ uS := by
          have : (npr + 1) * W ≤ (Ntot + 1) * W := Nat.mul_le_mul_right W (by omega)
          dsimp only [uS]; omega
        have h2 : 20000 * Cbase * ((ρ3 + 1) * J * W + Sp + S48 + (npr + 1) * W) ≤ 20000 * (Cbase * uS) := by
          have := Nat.mul_le_mul_left (20000 * Cbase) h1; linarith only [this]
        have h3 : Cbase * ((ρ3 + 1) * J * W) ≤ Cbase * uS := Nat.mul_le_mul_left Cbase (by dsimp only [uS]; omega)
        have h4 : uS ≤ Cbase * uS := Nat.le_mul_of_pos_left _ hC1
        have hNW_uS : (Ntot + 1) * W ≤ uS := by dsimp only [uS]; omega
        have h5 : (npr + 1) * W ≤ uS := le_trans (Nat.mul_le_mul_right W (by omega)) hNW_uS
        have h6 : W ≤ uS := le_trans (Nat.le_mul_of_pos_left W (Nat.succ_pos Ntot)) hNW_uS
        have h7 : 1 ≤ uS := le_trans hW_pos h6
        have hd : 60000 * Cbase * uS = 60000 * (Cbase * uS) := by ring
        have hst4 : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * uS :=
          le_trans hst.2.2.2 (Nat.mul_le_mul_left 10 h5)
        linarith only [hst.2.1, hst3, hst4, hctxL, h2, h3, h4, h5, h6, h7, hd]
      · rw [hconsOut]
        have h1 : 3 * Cbase * ((rest.length + 1) * ((ρ3 + 1) * J * W)) =
            3 * (Cbase * ((ρ3 + 1) * J * W)) + 3 * Cbase * (rest.length * ((ρ3 + 1) * J * W)) := by ring
        have h2 : 2 ≤ Cbase * ((ρ3 + 1) * J * W) := by nlinarith only [hC1, hrJW_pos]
        linarith only [hst3, hrec.2.2.1, h1, h2]
      · rw [hconsIn]
        have h1 : 25 * ((npr + nrest + (rest.length + 1)) * W) =
            25 * ((npr + 1) * W) + 25 * ((nrest + rest.length) * W) := by ring
        have h2 : 2 ≤ (npr + 1) * W := by nlinarith only [hW100]
        have hst4 : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * ((npr + 1) * W) := hst.2.2.2
        have hrec4 := hrec.2.2.2
        dsimp only [npr, nrest] at h1 h2 hst4 hrec4 ⊢
        linarith only [hst4, hrec4, h1, h2]
  have hS := hScan pairs (fun _ h => h)
  have hPairsL : (pairListEnc pairs).length ≤ 25 * ((Ntot + K + 1) * W) := by
    have h1 : (Ntot + K) * W ≤ (Ntot + K + 1) * W := Nat.mul_le_mul_right W (by omega)
    have hS4 := hS.2.2.2; dsimp only [Ntot, K] at hS4 ⊢
    linarith only [hS4, h1]
  have hOutL : (listBitEnc stage1PairOutEnc (multiStage1Fn q)).length ≤ 3 * Cbase * ((K + 1) * (ρ3 + 1) * J * W) := by
    rw [← multiStage1Fn_eq_comp]
    have h1 : K * ((ρ3 + 1) * J * W) ≤ (K + 1) * (ρ3 + 1) * J * W := by
      have := Nat.mul_le_mul_right ((ρ3 + 1) * J * W) (Nat.le_succ K); nlinarith
    exact le_trans hS.2.2.1 (Nat.mul_le_mul_left _ h1)
  have hInL : (pairBitEnc multiS1CtxEnc pairListEnc q).length ≤ 50 * ((Ntot + K + 1) * W) := by
    rw [pairBitEnc_length]; dsimp only [q]
    have : W ≤ (Ntot + K + 1) * W := Nat.le_mul_of_pos_left W (by omega); omega
  have hSM_t := tmListScanMap_timeOf_le multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
    stage1PairOutEnc _ (tmMultiStage1Step M) q
  have hSM_s := tmListScanMap_spaceOf_le multiS1CtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
    stage1PairOutEnc _ (tmMultiStage1Step M) q
  dsimp only [q] at hSM_t hSM_s
  have hW_NKW : W ≤ (Ntot + K + 1) * W := Nat.le_mul_of_pos_left W (by omega)
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hNKW_BT : (Ntot + K + 1) * W ≤ BT := by
    have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
    have : (Ntot + K + 1) * W ≤ (Ntot + K + 1) * (L_N * W ^ 2 + T48) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [BT]; omega
  have hKrJW_BT : (K + 1) * (ρ3 + 1) * J * W ≤ BT := by
    have ha : J * W ≤ J * (T2 + W) * L_rJ :=
      le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W T2)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
    have hb : (K + 1) * (ρ3 + 1) * (J * W) ≤ (K + 1) * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) :=
      Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
    have hc : (K + 1) * (ρ3 + 1) * (J * W) = (K + 1) * (ρ3 + 1) * J * W := by ring
    dsimp only [BT]; omega
  have h1_BT : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left _ hC1
  have h1_BS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left _ hC1
  have hNKW_BS : (Ntot + K + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hpos_BS : 1 ≤ BS := le_trans hW_pos (le_trans hW_NKW hNKW_BS)
  have hpos_BT : 1 ≤ BT := le_trans hW_pos (le_trans hW_NKW hNKW_BT)
  have hS1_BT : 60000 * Cbase * (K * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (Ntot + K) * (L_N * W ^ 2 + T48)) ≤ 60000 * (Cbase * BT) := by
    have h1 : K * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) + (Ntot + K) * (L_N * W ^ 2 + T48) ≤ BT := by
      have ha : K * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) ≤ (K + 1) * (ρ3 + 1) * (Tp + J * (T2 + W) * L_rJ) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ K))
      have hb : (Ntot + K) * (L_N * W ^ 2 + T48) ≤ (Ntot + K + 1) * (L_N * W ^ 2 + T48) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      dsimp only [BT]; omega
    have h2 := Nat.mul_le_mul_left (60000 * Cbase) h1
    linarith only [h2]
  have hS2_BS : 60000 * Cbase * ((ρ3 + 1) * J * W + Sp + S48 + (Ntot + 1) * W) ≤ 60000 * (Cbase * BS) := by
    have ha : (ρ3 + 1) * J * W ≤ (K + 1) * (ρ3 + 1) * J * W := by
      have : (ρ3 + 1) * J * W = 1 * ((ρ3 + 1) * J * W) := (one_mul _).symm
      calc _ = 1 * ((ρ3 + 1) * J * W) := this
        _ ≤ (K + 1) * ((ρ3 + 1) * J * W) := Nat.mul_le_mul_right _ (Nat.succ_pos K)
        _ = (K + 1) * (ρ3 + 1) * J * W := by ring
    have hb : (Ntot + 1) * W ≤ (Ntot + K + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h1 : (ρ3 + 1) * J * W + Sp + S48 + (Ntot + 1) * W ≤ BS := by dsimp only [BS]; omega
    have h2 := Nat.mul_le_mul_left (60000 * Cbase) h1
    linarith only [h2]
  have hOutL_BT : (listBitEnc stage1PairOutEnc (listScanMap (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2)))) ctx pairs)).length ≤ 3 * (Cbase * BT) := by
    have heq := multiStage1Fn_eq_comp (ctx, pairs)
    dsimp only at heq; rw [heq]
    have h1 := Nat.mul_le_mul_left (3 * Cbase) hKrJW_BT
    have h2 : 3 * Cbase * BT = 3 * (Cbase * BT) := by ring
    linarith only [hOutL, h1, h2]
  have hOutL_BS : (listBitEnc stage1PairOutEnc (listScanMap (fun p : MultiS1Ctx × (List ℕ × List ℕ) => (p.1, stage1PairFastFn (p.1.1, (p.1.2, p.2)))) ctx pairs)).length ≤ 3 * (Cbase * BS) := by
    have heq := multiStage1Fn_eq_comp (ctx, pairs)
    dsimp only at heq; rw [heq]
    have h1 := Nat.mul_le_mul_left (3 * Cbase) (by dsimp only [BS]; omega : (K + 1) * (ρ3 + 1) * J * W ≤ BS)
    have h2 : 3 * Cbase * BS = 3 * (Cbase * BS) := by ring
    linarith only [hOutL, h1, h2]
  have hdistT : 10 ^ 6 * Cbase * BT = 10 ^ 6 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 6 * Cbase * BS = 10 ^ 6 * (Cbase * BS) := by ring
  have hdistO : 10 ^ 6 * Cbase * ((K + 1) * (ρ3 + 1) * J * W) = 10 ^ 6 * (Cbase * ((K + 1) * (ρ3 + 1) * J * W)) := by ring
  have hOutL' : (listBitEnc stage1PairOutEnc (multiStage1Fn q)).length ≤ 3 * (Cbase * ((K + 1) * (ρ3 + 1) * J * W)) := by
    have hass : 3 * Cbase * ((K + 1) * (ρ3 + 1) * J * W) = 3 * (Cbase * ((K + 1) * (ρ3 + 1) * J * W)) := by ring
    linarith only [hOutL, hass]
  refine ⟨?_, ?_, by linarith only [hOutL', hdistO], by show (multiStage1Fn q).length = pairs.length; simp [multiStage1Fn, q], ?_⟩
  · dsimp only [tmMultiStage1]; rw [tmSpecCongr_timeOf]
    have hS1 := hS.1; dsimp only [K, Ntot] at hS1_BT
    linarith only [hSM_t, hS1, hS1_BT, hInL, hctxL, hPairsL, hOutL_BT, hW_NKW, hNKW_BT, h1_BT, hpos_BT, hdistT]
  · dsimp only [tmMultiStage1]; rw [tmSpecCongr_spaceOf]
    linarith only [hSM_s, hS.2.1, hS2_BS, hInL, hctxL, hPairsL, hOutL_BS, hW_NKW, hNKW_BS, h1_BS, hpos_BS, hdistS]
  · intro sp hsp
    rcases List.mem_map.mp hsp with ⟨pr, hpr, rfl⟩
    have hp := hpairs pr hpr
    have hbx := hCh1 cp true isW ω pr.1 W hW1 hQ hB2 hP hPJ hW hB3W hω (fun x hx => (hp.1 x hx).1) (fun x hx => (hp.1 x hx).2) hp.2.2.1 hch
    have hby := hCh1 cp false isW ω pr.2 W hW1 hQ hB2 hP hPJ hW hB3W hω (fun y hy => (hp.2.1 y hy).1) (fun y hy => (hp.2.1 y hy).2) hp.2.2.2.1 hch
    dsimp only [stage1PairFastFn] at hbx hby ⊢
    -- Structural pairwise / `< cpW3 cp` come directly from `stage1Pack_spec` via `stage1HalfFn`!
    have hpw_lt : ∀ (isX : Bool) (xs : List ℕ), (∀ x ∈ xs, x < cpP cp * cpB2 cp * cpW3 cp) →
        let r := stage1HalfFn cp isX isW ω xs
        r.1.Pairwise (· < ·) ∧ (∀ tag ∈ r.1, tag < cpW3 cp) := by
      intro isX xs hxs_lt
      unfold stage1HalfFn; dsimp only
      set recs := xs.map (stage1MakeRec (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpP cp) isX isW)
      set sorted := mergeSortNatPair recs
      set kv := stage1Collapse sorted
      obtain ⟨hkv_pw, hkv_mem, _⟩ := stage1Collapse_spec sorted (mergeSortNatPair_sorted recs)
      obtain ⟨htags_pw, htags_mem, _, _, _⟩ := stage1Pack_spec hP kv hkv_pw
      refine ⟨htags_pw, fun tag htag => ?_⟩
      obtain ⟨p_kv, hp_kv, hp_div⟩ := htags_mem tag htag
      obtain ⟨q_s, hq_s, hq_key⟩ := hkv_mem p_kv hp_kv
      rcases List.mem_map.mp ((mergeSortNatPair_perm recs).subset hq_s) with ⟨x, hx, heq⟩
      have hW3_pos : 0 < cpW3 cp := Nat.mul_pos hQ hW1
      have hdiv : (stage1MakeRec (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpP cp) isX isW x).1 / cpP cp =
          stage1Tag isX (cpW1 cp) (cpQ cp) (x % cpW3 cp) := by
        unfold stage1MakeRec; dsimp only
        rw [Nat.mul_comm (stage1Tag isX (cpW1 cp) (cpQ cp) (x % (cpQ cp * cpW1 cp))) (cpP cp),
            Nat.mul_add_div hP,
            Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by
              have hxlt := hxs_lt x hx
              dsimp only [cpW3] at hxlt
              have hmul : cpP cp * cpB2 cp * (cpQ cp * cpW1 cp) = cpQ cp * cpW1 cp * (cpB2 cp * cpP cp) := by ring
              omega))), add_zero]
        rfl
      rw [← hp_div, ← hq_key, ← congrArg Prod.fst heq, hdiv]
      exact stage1Tag_lt hW1 (Nat.mod_lt x hW3_pos)
    have hpx := hpw_lt true pr.1 (fun x hx => (hp.1 x hx).2)
    have hpy := hpw_lt false pr.2 (fun y hy => (hp.2.1 y hy).2)
    rw [← hbx.2.2.1] at hpx; rw [← hby.2.2.1] at hpy
    exact ⟨hpx.1, fun tag ht => ⟨hpx.2 tag ht, hbx.2.2.2.2.2.1 tag ht⟩,
           hbx.2.2.2.1, hbx.2.2.2.2.1,
           hpy.1, fun tag ht => ⟨hpy.2 tag ht, hby.2.2.2.2.2.1 tag ht⟩,
           hby.2.2.2.1, hby.2.2.2.2.1⟩

attribute [local irreducible] tmMultiStage1Step tmMultiStage1

/-- Uniform upper bound on `stage2ChCost W1 R2 Pf2 t` for all `t ≤ B1`. -/
def stage2ChCostMax (W1 B1 R2 P_f2 : ℕ) : ℕ :=
  ((natEnc B1).length + 1) *
    ((natEnc W1).length + (natEnc R2).length + (natEnc P_f2).length + 2) ^ 2 +
    ((natEnc B1).length + 1) ^ 2 + 1

lemma stage2ChCost_le_max {W1 B1 R2 P_f2 t : ℕ} (ht : t ≤ B1) :
    stage2ChCost W1 R2 P_f2 t ≤ stage2ChCostMax W1 B1 R2 P_f2 := by
  have htl : (natEnc t).length ≤ (natEnc B1).length := natEnc_length_mono ht
  unfold stage2ChCost stage2ChCostMax
  have h1 : ((natEnc t).length + 1) * ((natEnc W1).length + (natEnc R2).length + (natEnc P_f2).length + 2) ^ 2 ≤
      ((natEnc B1).length + 1) * ((natEnc W1).length + (natEnc R2).length + (natEnc P_f2).length + 2) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : ((natEnc t).length + 1) ^ 2 ≤ ((natEnc B1).length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Helper: extract Stage 2 `natAbs ≤ 2 ^ (13 * W)` from `(fxComplexEnc z).length ≤ 12 * W + 18` (`100 ≤ W`). -/
private lemma fxComplex_natAbs_le_pow13 {z : FxComplex} {W : ℕ}
    (hW : 100 ≤ W) (hz : (fxComplexEnc z).length ≤ 12 * W + 18) :
    z.1.natAbs ≤ 2 ^ (13 * W) ∧ z.2.natAbs ≤ 2 ^ (13 * W) := by
  dsimp only [fxComplexEnc] at hz
  rw [pairBitEnc_length, intBitEnc_length, intBitEnc_length] at hz
  have h1 : z.1.natAbs < 2 ^ (13 * W) := by
    rw [← Nat.size_le, ← natEnc_length]; omega
  have h2 : z.2.natAbs < 2 ^ (13 * W) := by
    rw [← Nat.size_le, ← natEnc_length]; omega
  exact ⟨le_of_lt h1, le_of_lt h2⟩

/-- Helper: bound `3 * (natEnc (W1 * 2 ^ (13 * W))).length + 20 ≤ 50 * W` when `(natEnc W1).length ≤ W` and `100 ≤ W`. -/
private lemma stage2_W2_hyp {W1 W : ℕ} (hW : 100 ≤ W) (hW1L : (natEnc W1).length ≤ W) :
    3 * (natEnc (W1 * 2 ^ (13 * W))).length + 20 ≤ 50 * W := by
  have h1 := natEnc_length_mul_le W1 (2 ^ (13 * W))
  have h2 : (natEnc (2 ^ (13 * W))).length = 13 * W + 1 := by rw [natEnc_length, Nat.size_pow]
  omega

lemma hasTSO_tmNatDiv_sc :
    HasTSO (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => (natEnc p.1).length + 1) tmNatDiv := by
  refine ⟨10 ^ 9, fun p _ => ?_⟩
  dsimp only
  set N := (natEnc p.1).length + (natEnc p.2).length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNsq : 1 ≤ N ^ 2 := by nlinarith only [hN1]
  have ht := tmNatDiv_timeOf_le p
  have hs := tmNatDiv_spaceOf_le p
  have ho := natEnc_length_div_le p.1 p.2
  dsimp only [N] at hN1 hNsq ⊢
  exact ⟨by nlinarith only [ht, hNsq], by nlinarith only [hs, hN1], by omega⟩

lemma stage3Fn_length_eq (q : Stage3In) :
    (stage3Fn q).length = 2 * cpQ q.1.1 * cpJ q.1.1 := by
  unfold stage3Fn; dsimp only
  set Q := cpQ q.1.1; set J := cpJ q.1.1
  set trans := matTransposeD (0, 0) J (2 * Q) q.2.flatten
  have htr : trans.length = (2 * Q) * J := matTransposeD_length ..
  rw [chunkExactFast_eq_chunkExact _ htr]
  have hrow : ∀ r ∈ (chunkExact (2 * Q) J trans).map (stage3RowFn ((cpB q.1.1, cpB3 q.1.1), (cpS q.1.1, q.1.2))),
      r.length = J := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩
    unfold chunkExact at hrow
    rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩
    have hi' := List.mem_range.mp hi
    have hrl : ((trans.drop (i * J)).take J).length = J := by
      rw [List.length_take, List.length_drop, htr]
      have h1 : (i + 1) * J ≤ (2 * Q) * J := Nat.mul_le_mul_right J hi'
      have h2 : (i + 1) * J = i * J + J := by ring
      omega
    unfold stage3RowFn; dsimp only
    rw [List.length_map, bluesteinIDFTFn_length, hrl]
  have hgen : ∀ (l : List (List ℕ)), (∀ r ∈ l, r.length = J) → l.flatten.length = l.length * J := by
    intro l; induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro h; simp only [List.flatten_cons, List.length_append, List.length_cons,
        h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; ring
  rw [hgen _ hrow, List.length_map, chunkExact_length]

lemma stage4Flags_raw_bounds (cp : ConvParams) (X L x0 W : ℕ) (I_comp E_comp : List ℕ)
    (hW : 1 ≤ W) (hXhi : (natEnc (X + L)).length ≤ W)
    (hI : I_comp.length = 2 * cpQ cp * cpJ cp) (hE : E_comp.length = 2 * cpQ cp * cpJ cp) :
    let rawF := stage4CompanionFn (stage4CompParamsOf (cp, (X, (L, x0))), (I_comp, E_comp))
    let numBad := (stage4BadBases (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) x0 I_comp E_comp).length
    rawF.length ≤ 2 * cpB2 cp * numBad ∧
    (∀ f ∈ rawF, (natEnc f).length ≤ W) ∧
    (listBitEnc natEnc rawF).length ≤ 16 * ((numBad + 1) * (cpB2 cp + 1) * W) ∧
    (listBitEnc natEnc (sortDedupNat rawF)).length ≤ 16 * ((numBad + 1) * (cpB2 cp + 1) * W) := by
  intro rawF numBad
  have hJ1 : 1 ≤ cpJ cp := by dsimp only [cpJ]; exact Nat.one_le_two_pow
  have hrawF_eq : rawF = stage4FlagsFromCompanion (cpW1 cp) (cpW2 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) X L x0 I_comp E_comp :=
    stage4CompanionFn_eq hJ1 hI hE
  have hrawF_len : rawF.length ≤ 2 * cpB2 cp * numBad := by
    rw [hrawF_eq]; dsimp only [numBad]
    unfold stage4FlagsFromCompanion stage4BadBases
    have hflat_le : ∀ {α : Type} (l : List α) (f g : α → List ℕ) (c : ℕ),
        (∀ x ∈ l, (f x).length ≤ c * (g x).length) → (l.flatMap f).length ≤ c * (l.flatMap g).length := by
      intro α l f g c h; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
        exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))
    refine hflat_le _ _ _ (2 * cpB2 cp) fun r _ => hflat_le _ _ _ (2 * cpB2 cp) fun k _ => ?_
    dsimp only
    cases (carryDetectFn (cpR4 cp, (2 * cpB2 cp, (I_comp.getD (r * cpJ cp + k) 0, E_comp.getD (r * cpJ cp + k) 0)))).1
    · simp
    · simp only [↓reduceIte, List.length_singleton, mul_one]
      exact le_trans (List.length_filterMap_le _ _) (by simp)
  have hrawF_el : ∀ f ∈ rawF, (natEnc f).length ≤ W := by
    intro f hf; rw [hrawF_eq] at hf
    unfold stage4FlagsFromCompanion at hf
    rcases List.mem_flatMap.mp hf with ⟨r, _, hf1⟩
    rcases List.mem_flatMap.mp hf1 with ⟨k, _, hf2⟩
    dsimp only at hf2
    cases hc : (carryDetectFn (cpR4 cp, (2 * cpB2 cp, (I_comp.getD (r * cpJ cp + k) 0, E_comp.getD (r * cpJ cp + k) 0)))).1
    · rw [hc] at hf2; simp at hf2
    · rw [hc] at hf2; simp only [↓reduceIte] at hf2
      rcases List.mem_filterMap.mp hf2 with ⟨j, _, hj⟩
      split_ifs at hj with hpos
      simp only [Option.some.injEq] at hj; subst hj
      exact le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_mono (le_of_lt hpos.2)) hXhi)
  have henc : ∀ (l : List ℕ), l.length ≤ 2 * cpB2 cp * numBad → (∀ f ∈ l, (natEnc f).length ≤ W) →
      (listBitEnc natEnc l).length ≤ 16 * ((numBad + 1) * (cpB2 cp + 1) * W) := by
    intro l hl hel
    have h1 := listBitEnc_length_le_uniform natEnc W l hel
    have h2 : l.length * (2 * W + 2) ≤ (2 * cpB2 cp * numBad) * (4 * W) := Nat.mul_le_mul hl (by omega)
    have h3 : 2 * cpB2 cp * numBad ≤ 2 * ((numBad + 1) * (cpB2 cp + 1)) := by nlinarith
    have h4 : (2 * cpB2 cp * numBad) * (4 * W) ≤ (2 * ((numBad + 1) * (cpB2 cp + 1))) * (4 * W) :=
      Nat.mul_le_mul_right (4 * W) h3
    have h5 : (2 * ((numBad + 1) * (cpB2 cp + 1))) * (4 * W) = 8 * ((numBad + 1) * (cpB2 cp + 1) * W) := by ring
    linarith only [h1, h2, h4, h5]
  exact ⟨hrawF_len, hrawF_el, henc rawF hrawF_len hrawF_el,
    henc (sortDedupNat rawF) (le_trans (sortDedupNat_length_le rawF) hrawF_len)
      (fun f hf => hrawF_el f ((sortDedupNat_mem rawF f).mp hf))⟩

abbrev mcBT (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (_X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)) : ℕ :=
  let ω := omegaOfCp cp
  let s1W := multiStage1Fn (((cp, true), ω), pairs)
  let s1U := multiStage1Fn (((cp, false), ω), pairs)
  let I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
  let E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
  let K := pairs.length
  let Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW3 := L / cpW3 cp; let numW1 := L / W1
  let numBad := (stage4BadBases W1 Q B2 R4 J x0 I_comp E_comp).length
  let chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  let L_N := Nat.log 2 (Ntot + 1) + 2
  let L_r1 := Nat.log 2 (ρ1 + 1) + 2
  let L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  let L_QJ := Nat.log 2 (Q + 1) + 4
  let L_fl := Nat.log 2 (2 * B2 * numBad + 1) + 2
  let L_out := (natEnc B1).length + (natEnc Q).length + 4
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmS2 := mulTimeBound M (2 * Q * B3)
  let TmW := mulTimeBound M (6000 * W)
  (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
    (Ntot + K + 1) * (L_N * W ^ 2 + TmW) +
    (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
    (B1 * numW1 + TmW) * L_out +
    (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
    (cpS cp + 1) * W ^ 2

abbrev mcBS (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (_X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)) : ℕ :=
  let ω := omegaOfCp cp
  let s1W := multiStage1Fn (((cp, true), ω), pairs)
  let s1U := multiStage1Fn (((cp, false), ω), pairs)
  let I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
  let E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
  let K := pairs.length
  let Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW3 := L / cpW3 cp; let numW1 := L / W1
  let numBad := (stage4BadBases W1 Q B2 R4 J x0 I_comp E_comp).length
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmS2 := mulTimeBound M (2 * Q * B3)
  let TmW := mulTimeBound M (6000 * W)
  (K + 1) * (ρ3 + 1) * J * W +
    ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W +
    Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
    (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W +
    (TmS1 + TmS2 + TmW) * maxPushCount M.tm

abbrev mcChBT (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (cp : ConvParams) (L W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)) : ℕ :=
  let K := pairs.length
  let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp; let B2 := cpB2 cp
  let R4 := cpR4 cp; let J := cpJ cp; let B3 := cpB3 cp
  let numW3 := L / cpW3 cp
  let chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  let L_r1 := Nat.log 2 (ρ1 + 1) + 2
  let L_QJ := Nat.log 2 (Q + 1) + 4
  let L_out := (natEnc B1).length + (natEnc Q).length + 4
  let TmS1 := mulTimeBound M (3 * J * B3)
  let TmS2 := mulTimeBound M (2 * Q * B3)
  let TmW := mulTimeBound M (6000 * W)
  (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2)

set_option maxHeartbeats 600000 in
lemma multiConv_s123_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)),
      MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3 →
      let ω := omegaOfCp cp
      let K := pairs.length
      let W1 := cpW1 cp; let Q := cpQ cp; let B1 := cpB1 cp
      let J := cpJ cp; let B3 := cpB3 cp
      let chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
      let L_r1 := Nat.log 2 (ρ1 + 1) + 2
      let L_QJ := Nat.log 2 (Q + 1) + 4
      let TmS1 := mulTimeBound M (3 * J * B3)
      let TmS2 := mulTimeBound M (2 * Q * B3)
      let TmW := mulTimeBound M (6000 * W)
      let BT := mcBT M cp X L x0 W ρ1 ρ3 pairs
      let BS := mcBS M cp X L x0 W ρ1 ρ3 pairs
      (tmComputeOmega.timeOf cp ≤ C * ((cpS cp + 1) * W ^ 2) ∧
       tmComputeOmega.spaceOf cp ≤ C * W ∧
       (fxComplexEnc ω).length ≤ W) ∧
      (∀ isW : Bool,
        let s1 := multiStage1Fn (((cp, isW), ω), pairs)
        (tmMultiStage1 M).timeOf (((cp, isW), ω), pairs) ≤ C * BT ∧
        (tmMultiStage1 M).spaceOf (((cp, isW), ω), pairs) ≤ C * BS ∧
        (listBitEnc stage1PairOutEnc s1).length ≤ C * ((K + 1) * (ρ3 + 1) * J * W)) ∧
      (∀ (isW : Bool) (t : ℕ), t ≤ B1 →
        let s1 := multiStage1Fn (((cp, isW), ω), pairs)
        let Z := stage2AccumFn (cp, t) s1
        let I := stage3Fn ((cp, ω), Z)
        (tmConvStage2Accum M).timeOf ((cp, t), s1) ≤
          10 ^ 5 * C * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) ∧
        (tmConvStage2Accum M).spaceOf ((cp, t), s1) ≤ 100 * C * BS ∧
        (tmConvStage3 M).timeOf ((cp, ω), Z) ≤ 100 * C * (Q * (TmS1 + J * (TmW + W) * L_QJ)) ∧
        (tmConvStage3 M).spaceOf ((cp, ω), Z) ≤ 100 * C * BS ∧
        I.length = 2 * Q * J ∧
        (∀ x ∈ I, (natEnc x).length ≤ 1400 * W) ∧
        (listBitEnc (listBitEnc fxComplexEnc) Z).length ≤ 1400 * (Q * J * W) ∧
        (listBitEnc natEnc I).length ≤ 6000 * (Q * J * W)) := by
  obtain ⟨Com, hCom⟩ := tmComputeOmega_bounds
  obtain ⟨Cs1, hCs1⟩ := tmMultiStage1_bounds M
  obtain ⟨Cs2, hCs2⟩ := tmConvStage2Accum_bounds M
  obtain ⟨Cs3, hCs3⟩ := tmConvStage3_bounds M
  set Cbase := Com + Cs1 + Cs2 + Cs3 + 1
  refine ⟨Cbase, by dsimp only [Cbase]; omega, fun cp X L x0 W ρ1 ρ3 pairs hH => ?_⟩
  dsimp only
  set p : MultiConvParams := (cp, (X, (L, x0)))
  set q : MultiConvIn := (p, pairs)
  set ω := omegaOfCp cp
  set s1W := multiStage1Fn (((cp, true), ω), pairs)
  set s1U := multiStage1Fn (((cp, false), ω), pairs)
  set Z_compW := stage2AccumFn (cp, cpB1 cp) s1W
  set Z_compU := stage2AccumFn (cp, cpB1 cp) s1U
  set I_comp := stage3Fn ((cp, ω), Z_compW)
  set E_comp := stage3Fn ((cp, ω), Z_compU)
  set K := pairs.length
  set Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set numW3 := L / cpW3 cp; set numW1 := L / W1
  set numBad := (stage4BadBases W1 Q B2 R4 J x0 I_comp E_comp).length
  set chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  set L_N := Nat.log 2 (Ntot + 1) + 2
  set L_r1 := Nat.log 2 (ρ1 + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  set L_QJ := Nat.log 2 (Q + 1) + 4
  set L_fl := Nat.log 2 (2 * B2 * numBad + 1) + 2
  set L_out := (natEnc B1).length + (natEnc Q).length + 4
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmS2 := mulTimeBound M (2 * Q * B3)
  set TmW := mulTimeBound M (6000 * W)
  set SmAll := (TmS1 + TmS2 + TmW) * maxPushCount M.tm
  set BT := (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
    (Ntot + K + 1) * (L_N * W ^ 2 + TmW) +
    (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
    (B1 * numW1 + TmW) * L_out +
    (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
    (cpS cp + 1) * W ^ 2
  set BS := (K + 1) * (ρ3 + 1) * J * W +
    ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W +
    Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
    (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W + SmAll
  -- Basic positivity & budget dominance facts
  have hW1 := hH.hW1; have hQ := hH.hQ; have hB1 := hH.hB1; have hB2 := hH.hB2
  have hP := hH.hP; have hPJ := hH.hPJ; have hB := hH.hB; have hs := hH.hs
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW_pos : 1 ≤ W := by omega
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS hC1
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hW_BT : W ≤ BT := by
    have : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [BT]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega)) (by dsimp only [BS]; omega : (Ntot + K + 1) * W ≤ BS)
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hBS_W_QJW : Q * J * W ≤ BS := by dsimp only [BS]; omega
  have hBT_QJW : Q * J * W ≤ BT := by
    have ha : Q * J * W ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    have hb : (Q * J * W + Q * numW3 + Q * TmW) * L_out ≤ (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
        (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos B1))
    dsimp only [BT]; omega
  have hKrJW_BS : (K + 1) * (ρ3 + 1) * J * W ≤ BS := by dsimp only [BS]; omega
  have hKrJW_BT : (K + 1) * (ρ3 + 1) * J * W ≤ BT := by
    have ha : J * W ≤ J * (TmW + W) * L_rJ :=
      le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
    have hb : (K + 1) * (ρ3 + 1) * (J * W) ≤ (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) :=
      Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
    have hc : (K + 1) * (ρ3 + 1) * (J * W) = (K + 1) * (ρ3 + 1) * J * W := by ring
    dsimp only [BT]; omega
  have hNKW_BS : (Ntot + K + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hNKW_BT : (Ntot + K + 1) * W ≤ BT := by
    have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
    have : (Ntot + K + 1) * W ≤ (Ntot + K + 1) * (L_N * W ^ 2 + TmW) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [BT]; omega
  have hB1N1_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
  have hB1N1_BT : B1 * numW1 ≤ BT := by
    have : B1 * numW1 ≤ (B1 * numW1 + TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [BT]; omega
  have hBadW_BS : (numBad + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hBadW_BT : (numBad + 1) * (B2 + 1) * W ≤ BT := by
    have : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W * (W + L_fl) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [BT]; omega
  -- Bit-lengths of `cp` fields and scaled Stage-2/3/4 widths `W2 := 100 * W`, `W4 := 1400 * W`!
  have hcpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
  have hcpFields : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length + (natEnc R4).length +
      (natEnc (cpP cp)).length + (natEnc (cpS cp)).length + (natEnc (cpB cp)).length + (natEnc B3).length +
      (natEnc B1).length + (natEnc (cpR2 cp)).length + (natEnc (cpPf2 cp)).length + (natEnc (cpW2 cp)).length ≤ W := by
    have hraw : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length + (natEnc R4).length +
        (natEnc (cpP cp)).length + (natEnc (cpS cp)).length + (natEnc (cpB cp)).length + (natEnc B3).length +
        (natEnc B1).length + (natEnc (cpR2 cp)).length + (natEnc (cpPf2 cp)).length + (natEnc (cpW2 cp)).length ≤
        (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, W1, Q, B2, R4, B3, B1,
        cpW1, cpQ, cpB2, cpR4, cpP, cpS, cpB, cpB3, cpB1, cpR2, cpPf2, cpW2]
      simp only [pairBitEnc_length]; omega
    omega
  have hJL : (natEnc J).length ≤ W := by
    dsimp only [J, cpJ]; rw [natEnc_length, Nat.size_pow]; have := hH.hW_base; omega
  have hXL := hH.hX_W; have hLL := hH.hL_W; have hx0L := hH.hx0_W
  have hNumW1L : (natEnc numW1).length ≤ W := le_trans (natEnc_length_div_le L W1) hLL
  have hNumW3L : (natEnc numW3).length ≤ W := le_trans (natEnc_length_div_le L (cpW3 cp)) hLL
  have hpL : (multiConvParamsEnc p).length ≤ 10 * W := by
    dsimp only [p]; rw [multiConvParamsEnc_length]; omega
  have hPairsL : (pairListEnc pairs).length ≤ 25 * ((Ntot + K + 1) * W) := by
    have hgen : ∀ (ls : List (List ℕ × List ℕ)), (∀ pr ∈ ls, pr ∈ pairs) →
        (pairListEnc ls).length ≤ 25 * (((ls.map fun pr => pr.1.length + pr.2.length).sum + ls.length) * W) := by
      intro ls; induction ls with
      | nil => intro _; simp [pairListEnc, listBitEnc]
      | cons pr rest ih =>
        intro hls
        have hp := hH.hpairs_W pr (hls pr List.mem_cons_self)
        set npr := pr.1.length + pr.2.length
        have hxsL : (listBitEnc natEnc pr.1).length ≤ 3 * ((npr + 1) * W) := by
          have h1 := listBitEnc_length_le_uniform natEnc W pr.1 (fun x hx => (hp.1 x hx).1)
          calc _ ≤ pr.1.length * (2 * W + 2) := h1
            _ ≤ (npr + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 3 * ((npr + 1) * W) := by ring
        have hysL : (listBitEnc natEnc pr.2).length ≤ 3 * ((npr + 1) * W) := by
          have h1 := listBitEnc_length_le_uniform natEnc W pr.2 (fun y hy => (hp.2.1 y hy).1)
          calc _ ≤ pr.2.length * (2 * W + 2) := h1
            _ ≤ (npr + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 3 * ((npr + 1) * W) := by ring
        have hprL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * ((npr + 1) * W) := by
          rw [pairBitEnc_length]
          have h1 : 2 ≤ (npr + 1) * W := by nlinarith only [hW100]
          linarith only [hxsL, hysL, h1]
        have hrec := ih (fun x hx => hls x (List.mem_cons_of_mem pr hx))
        have hcons : (pairListEnc (pr :: rest)).length = 2 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length + 2 + (pairListEnc rest).length := by
          simp only [pairListEnc, listBitEnc_length, List.map_cons, List.sum_cons]
        rw [hcons]; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 : 25 * ((npr + (rest.map fun pr => pr.1.length + pr.2.length).sum + (rest.length + 1)) * W) =
            25 * ((npr + 1) * W) + 25 * (((rest.map fun pr => pr.1.length + pr.2.length).sum + rest.length) * W) := by ring
        have h2 : 2 ≤ (npr + 1) * W := by nlinarith only [hW100]
        dsimp only [npr] at h1 h2 hprL ⊢
        linarith only [hprL, hrec, h1, h2]
    have h1 := hgen pairs (fun _ h => h)
    have h2 : (Ntot + K) * W ≤ (Ntot + K + 1) * W := Nat.mul_le_mul_right W (by omega)
    dsimp only [Ntot, K] at h2 ⊢
    linarith only [h1, h2]
  have hInL : (multiConvInEnc q).length ≤ 50 * ((Ntot + K + 1) * W) := by
    dsimp only [multiConvInEnc, q]; rw [pairBitEnc_length]; dsimp only
    have h1 : W ≤ (Ntot + K + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    have h2 : 1 ≤ (Ntot + K + 1) * W := le_trans hW_pos h1
    linarith only [hpL, hPairsL, h1, h2]
  -- 1. `tmComputeOmega` + chirp bounds
  have hOmB := hCom cp W hB hs (by have := hH.hW_base; omega)
  have hOmL : (fxComplexEnc ω).length ≤ W := hOmB.2.2
  have hChW : ∀ j < 2 * J, (fxComplexEnc (chirpState (cpB cp) ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState (cpB cp) ω j).2).length ≤ W := fun j hj => by
    have h := chirpState_natAbs_and_enc hB hs hH.hBJ false j hj
    have := hH.hW_base; exact ⟨le_trans h.2.2.2.2.1 (by omega), le_trans h.2.2.2.2.2 (by omega)⟩
  have hChC : ∀ j < 2 * J, (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).1).length ≤ 100 * W ∧
      (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).2).length ≤ 100 * W := fun j hj => by
    have h := chirpState_natAbs_and_enc hB hs hH.hBJ true j hj
    have := hH.hW_base; exact ⟨le_trans h.2.2.2.2.1 (by omega), le_trans h.2.2.2.2.2 (by omega)⟩
  -- 2. Stage 1 weighted & unweighted bounds (`tmMultiStage1 M`)
  have hS1_any : ∀ isW : Bool,
      let res := multiStage1Fn (((cp, isW), ω), pairs)
      (tmMultiStage1 M).timeOf (((cp, isW), ω), pairs) ≤ Cbase * BT ∧
      (tmMultiStage1 M).spaceOf (((cp, isW), ω), pairs) ≤ Cbase * BS ∧
      (listBitEnc stage1PairOutEnc res).length ≤ Cbase * ((K + 1) * (ρ3 + 1) * J * W) ∧
      res.length = K ∧
      (∀ sp ∈ res,
        sp.1.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.1.1, tag < cpW3 cp ∧ (natEnc tag).length ≤ 100 * W) ∧
        sp.1.2.length = J ∧ (∀ sl ∈ sp.1.2, sl.length = sp.1.1.length ∧ ∀ z ∈ sl, (fxComplexEnc z).length ≤ 100 * W) ∧
        sp.2.1.Pairwise (· < ·) ∧ (∀ tag ∈ sp.2.1, tag < cpW3 cp ∧ (natEnc tag).length ≤ 100 * W) ∧
        sp.2.2.length = J ∧ (∀ sl ∈ sp.2.2, sl.length = sp.2.1.length ∧ ∀ z ∈ sl, z.1.natAbs ≤ 2 ^ (13 * W) ∧ z.2.natAbs ≤ 2 ^ (13 * W)) ∧
        (stage2PackUTags Q sp.1.1).length ≤ ρ1 ∧ sp.1.1.length ≤ ρ3 ∧ sp.2.1.length ≤ ρ3) := by
    intro isW
    have h := hCs1 cp isW ω pairs W ρ3 hW1 hQ hB2 hP hPJ
      (by have := hH.hW_base; omega) (by have := hH.hW_base; omega) hOmL hChW
      (fun pr hpr => by
        have hp := hH.hpairs_W pr hpr; have hr := hH.hρ pr hpr isW
        refine ⟨hp.1, hp.2.1, ?_, ?_, hr.1, hr.2.1⟩ <;> (cases isW <;> simp [hp]))
    dsimp only at h
    have hT2_W : mulTimeBound M (2 * W) ≤ TmW := mulTimeBound_mono M (by omega)
    have hT48_W : mulTimeBound M (48 * W) ≤ TmW := mulTimeBound_mono M (by omega)
    have ht : (tmMultiStage1 M).timeOf (((cp, isW), ω), pairs) ≤ Cbase * BT := by
      refine le_trans h.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) ?_)
      have h1 : (K + 1) * (ρ3 + 1) * (TmS1 + J * (mulTimeBound M (2 * W) + W) * L_rJ) ≤
          (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _)
      have h2 : (Ntot + K + 1) * (L_N * W ^ 2 + mulTimeBound M (48 * W)) ≤ (Ntot + K + 1) * (L_N * W ^ 2 + TmW) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) + (Ntot + K + 1) * (L_N * W ^ 2 + TmW) ≤ BT := by
        dsimp only [BT]; omega
      exact le_trans (Nat.add_le_add h1 h2) h3
    have hs_b : (tmMultiStage1 M).spaceOf (((cp, isW), ω), pairs) ≤ Cbase * BS := by
      refine le_trans h.2.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) ?_)
      have hsp12 : TmS1 * maxPushCount M.tm + mulTimeBound M (48 * W) * maxPushCount M.tm ≤ SmAll := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have h3 : (K + 1) * (ρ3 + 1) * J * W + SmAll + (Ntot + K + 1) * W ≤ BS := by dsimp only [BS]; omega
      have h4 : (K + 1) * (ρ3 + 1) * J * W + TmS1 * maxPushCount M.tm +
          mulTimeBound M (48 * W) * maxPushCount M.tm + (Ntot + K + 1) * W ≤
          (K + 1) * (ρ3 + 1) * J * W + SmAll + (Ntot + K + 1) * W := by omega
      exact le_trans h4 h3
    have ho : (listBitEnc stage1PairOutEnc (multiStage1Fn (((cp, isW), ω), pairs))).length ≤
        Cbase * ((K + 1) * (ρ3 + 1) * J * W) :=
      le_trans h.2.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))
    refine ⟨ht, hs_b, ho, h.2.2.2.1, fun sp hsp => ?_⟩
    have hsp' := h.2.2.2.2 sp hsp
    rcases List.mem_map.mp hsp with ⟨pr, hpr, rfl⟩
    have hr := hH.hρ pr hpr isW
    exact ⟨hsp'.1, fun tag ht => ⟨(hsp'.2.1 tag ht).1, le_trans (hsp'.2.1 tag ht).2 (by omega)⟩,
           hsp'.2.2.1, fun sl hsl => ⟨(hsp'.2.2.2.1 sl hsl).1, fun z hz => le_trans ((hsp'.2.2.2.1 sl hsl).2 z hz) (by omega)⟩,
           hsp'.2.2.2.2.1, fun tag ht => ⟨(hsp'.2.2.2.2.2.1 tag ht).1, le_trans (hsp'.2.2.2.2.2.1 tag ht).2 (by omega)⟩,
           hsp'.2.2.2.2.2.2.1, fun sl hsl => ⟨(hsp'.2.2.2.2.2.2.2 sl hsl).1, fun z hz =>
             fxComplex_natAbs_le_pow13 hW100 ((hsp'.2.2.2.2.2.2.2 sl hsl).2 z hz)⟩,
           hr.2.2, hr.1, hr.2.1⟩
  have hS1W := hS1_any true
  have hS1U := hS1_any false
  -- 3. Uniform Stage 2 + Stage 3 bounds for any `t ≤ B1` and `isW : Bool` (at `W2 = 100 * W`)!
  have hS23_any : ∀ (isW : Bool) (t : ℕ), t ≤ B1 →
      let s1 := multiStage1Fn (((cp, isW), ω), pairs)
      let Z := stage2AccumFn (cp, t) s1
      let I := stage3Fn ((cp, ω), Z)
      (tmConvStage2Accum M).timeOf ((cp, t), s1) ≤
        10 ^ 5 * Cbase * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) ∧
      (tmConvStage2Accum M).spaceOf ((cp, t), s1) ≤ 100 * Cbase * BS ∧
      (tmConvStage3 M).timeOf ((cp, ω), Z) ≤ 100 * Cbase * (Q * (TmS1 + J * (TmW + W) * L_QJ)) ∧
      (tmConvStage3 M).spaceOf ((cp, ω), Z) ≤ 100 * Cbase * BS ∧
      I.length = 2 * Q * J ∧
      (∀ x ∈ I, (natEnc x).length ≤ 1400 * W) ∧
      (listBitEnc (listBitEnc fxComplexEnc) Z).length ≤ 1400 * (Q * J * W) ∧
      (listBitEnc natEnc I).length ≤ 6000 * (Q * J * W) := by
    intro isW t ht s1 Z I
    have hS1 := hS1_any isW
    have htl : (natEnc t).length ≤ W := le_trans (natEnc_length_mono ht) (by omega)
    have hW2_h1 : (convParamsEnc cp).length + (natEnc t).length + cpB cp + B3 + cpS cp + 12 * B3 +
        6 * (natEnc ((s1.length + 1) * W1 + 1)).length + 120 ≤ 100 * W := by
      rw [hS1.2.2.2.1]; have := hH.hW_base; dsimp only [K, W1, B3] at this ⊢; omega
    have hW2_h2 : 3 * (natEnc (W1 * 2 ^ (13 * W))).length + 20 ≤ 100 * W :=
      le_trans (stage2_W2_hyp hW100 (by omega)) (by omega)
    have h2 := hCs2 cp t s1 (2 ^ (13 * W)) (100 * W) ρ1 ρ3 hW1 hQ hW2_h1 hW2_h2 hS1.2.2.2.2
    dsimp only at h2
    rw [hS1.2.2.2.1] at h2
    have hT200 : mulTimeBound M (2 * (100 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
    have hch_le : stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t ≤ chMax := stage2ChCost_le_max ht
    have h2_t : (tmConvStage2Accum M).timeOf ((cp, t), s1) ≤
        10 ^ 5 * Cbase * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) := by
      have hinner : TmS2 + Q * (100 * W) * L_r1 + (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) +
          mulTimeBound M (2 * (100 * W)) * L_r1 ≤
          10 ^ 5 * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) := by
        have ha : Q * (100 * W) * L_r1 = 100 * (Q * W * L_r1) := by ring
        have hb : (100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t ≤ 10 ^ 4 * (W ^ 2 + chMax) := by
          have : (100 * W) ^ 2 = 10 ^ 4 * W ^ 2 := by ring
          omega
        have hc : (ρ3 + 1) * ((100 * W) ^ 2 + stage2ChCost W1 (cpR2 cp) (cpPf2 cp) t) ≤
            10 ^ 4 * ((ρ3 + 1) * (W ^ 2 + chMax)) := by
          calc _ ≤ (ρ3 + 1) * (10 ^ 4 * (W ^ 2 + chMax)) := Nat.mul_le_mul_left _ hb
            _ = 10 ^ 4 * ((ρ3 + 1) * (W ^ 2 + chMax)) := by ring
        have hd : mulTimeBound M (2 * (100 * W)) * L_r1 ≤ TmW * L_r1 := Nat.mul_le_mul_right _ hT200
        omega
      have h1 : Cs2 * ((K + 1) * J * (ρ1 + 1) * _) ≤ Cbase * ((K + 1) * J * (ρ1 + 1) * (10 ^ 5 * _)) :=
        Nat.mul_le_mul (by dsimp only [Cbase]; omega) (Nat.mul_le_mul_left _ hinner)
      have hrew : Cbase * ((K + 1) * J * (ρ1 + 1) * (10 ^ 5 * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1))) =
          10 ^ 5 * Cbase * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) := by ring
      exact le_trans h2.1 (hrew ▸ h1)
    have h2_s : (tmConvStage2Accum M).spaceOf ((cp, t), s1) ≤ 100 * Cbase * BS := by
      have hsp1 : TmS2 * maxPushCount M.tm ≤ SmAll := Nat.mul_le_mul_right _ (by omega)
      have hsp2 : mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm ≤ SmAll :=
        Nat.mul_le_mul_right _ (le_trans hT200 (by omega))
      have hsp3 : ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * (100 * W) =
          100 * (((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W) := by ring
      have hinner : TmS2 * maxPushCount M.tm + mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm +
          ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * (100 * W) ≤ 100 * BS := by
        have h12 : SmAll + ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W ≤ BS := by dsimp only [BS]; omega
        have hsp12 : TmS2 * maxPushCount M.tm + mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm ≤ SmAll := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        linarith only [hsp12, hsp3, h12]
      have h1 : Cs2 * _ ≤ Cbase * (100 * BS) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) hinner
      have hrew : Cbase * (100 * BS) = 100 * Cbase * BS := by ring
      exact le_trans h2.2.1 (hrew ▸ h1)
    -- Stage 3 at `W2 = 100 * W`!
    have h3 := hCs3 cp ω Z (100 * W) hQ (by have := hH.hW_base; omega) (by have := hH.hW_base; omega)
      (le_trans hOmL (by omega)) h2.2.2.1 h2.2.2.2 hChC
    dsimp only at h3
    have h3_t : (tmConvStage3 M).timeOf ((cp, ω), Z) ≤ 100 * Cbase * (Q * (TmS1 + J * (TmW + W) * L_QJ)) := by
      have hinner : TmS1 + J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ ≤
          100 * (TmS1 + J * (TmW + W) * L_QJ) := by
        have ha : mulTimeBound M (2 * (100 * W)) + 100 * W ≤ 100 * (TmW + W) := by omega
        have hb : J * (mulTimeBound M (2 * (100 * W)) + 100 * W) * L_QJ ≤ 100 * (J * (TmW + W) * L_QJ) := by
          calc _ ≤ J * (100 * (TmW + W)) * L_QJ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
            _ = 100 * (J * (TmW + W) * L_QJ) := by ring
        omega
      have h1 : Cs3 * (Q * _) ≤ Cbase * (Q * (100 * (TmS1 + J * (TmW + W) * L_QJ))) :=
        Nat.mul_le_mul (by dsimp only [Cbase]; omega) (Nat.mul_le_mul_left Q hinner)
      have hrew : Cbase * (Q * (100 * (TmS1 + J * (TmW + W) * L_QJ))) = 100 * Cbase * (Q * (TmS1 + J * (TmW + W) * L_QJ)) := by ring
      exact le_trans h3.1 (hrew ▸ h1)
    have h3_s : (tmConvStage3 M).spaceOf ((cp, ω), Z) ≤ 100 * Cbase * BS := by
      have hsp12 : TmS1 * maxPushCount M.tm + mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm ≤ SmAll := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hsp3 : Q * J * (100 * W) = 100 * (Q * J * W) := by ring
      have h12 : SmAll + Q * J * W ≤ BS := by dsimp only [BS]; omega
      have hinner : TmS1 * maxPushCount M.tm + mulTimeBound M (2 * (100 * W)) * maxPushCount M.tm + Q * J * (100 * W) ≤
          100 * BS := by linarith only [hsp12, hsp3, h12]
      have h1 : Cs3 * _ ≤ Cbase * (100 * BS) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) hinner
      have hrew : Cbase * (100 * BS) = 100 * Cbase * BS := by ring
      exact le_trans h3.2.1 (hrew ▸ h1)
    have hZL : (listBitEnc (listBitEnc fxComplexEnc) Z).length ≤ 1400 * (Q * J * W) := by
      have hr : ∀ row ∈ Z, (listBitEnc fxComplexEnc row).length ≤ 600 * (Q * W) := fun row hrow => by
        have h1 := listBitEnc_length_le_uniform fxComplexEnc (100 * W) row (h2.2.2.2 row hrow).2
        rw [(h2.2.2.2 row hrow).1] at h1
        calc _ ≤ (2 * Q) * (300 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
          _ = 600 * (Q * W) := by ring
      have h1 := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) (600 * (Q * W)) Z hr
      rw [h2.2.2.1] at h1
      have hQW1 : 1 ≤ Q * W := Nat.mul_pos hQ hW_pos
      calc _ ≤ J * (1400 * (Q * W)) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 1400 * (Q * J * W) := by ring
    have hIel : ∀ x ∈ I, (natEnc x).length ≤ 1400 * W := fun x hx =>
      le_trans (h3.2.2.2 x hx) (by omega)
    have hIL : (listBitEnc natEnc I).length ≤ 6000 * (Q * J * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc (1400 * W) I hIel
      rw [h3.2.2.1] at h1
      calc _ ≤ (2 * Q * J) * (2 * (1400 * W) + 2) := h1
        _ ≤ (2 * Q * J) * (3000 * W) := Nat.mul_le_mul_left _ (by omega)
        _ = 6000 * (Q * J * W) := by ring
    exact ⟨h2_t, h2_s, h3_t, h3_s, h3.2.2.1, hIel, hZL, hIL⟩
  refine ⟨⟨le_trans hOmB.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
    le_trans hOmB.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)), hOmL⟩,
    fun isW => ⟨(hS1_any isW).1, (hS1_any isW).2.1, (hS1_any isW).2.2.1⟩, hS23_any⟩

set_option maxHeartbeats 600000 in
lemma tmMultiCompanion_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)),
      MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3 →
      let p : MultiConvParams := (cp, (X, (L, x0)))
      let ω := omegaOfCp cp
      let s1W := multiStage1Fn (((cp, true), ω), pairs)
      let s1U := multiStage1Fn (((cp, false), ω), pairs)
      let I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
      let E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
      let numBad := (stage4BadBases (cpW1 cp) (cpQ cp) (cpB2 cp) (cpR4 cp) (cpJ cp) x0 I_comp E_comp).length
      (tmMultiCompanion M).timeOf (p, (ω, (s1W, pairs))) ≤ C * mcBT M cp X L x0 W ρ1 ρ3 pairs ∧
      (tmMultiCompanion M).spaceOf (p, (ω, (s1W, pairs))) ≤ C * mcBS M cp X L x0 W ρ1 ρ3 pairs ∧
      (listBitEnc natEnc (multiCompanionFn (p, (ω, (s1W, pairs))))).length ≤
        16 * ((numBad + 1) * (cpB2 cp + 1) * W) := by
  obtain ⟨Cs123, _, hCs123⟩ := multiConv_s123_bounds M
  obtain ⟨Cpar, hCpar⟩ := tmStage4ParamsOf_bounds
  obtain ⟨Cs4c, hCs4c⟩ := tmStage4Companion_bounds M
  obtain ⟨Csd, hCsd⟩ := tmSortDedupNat_bounds
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  set Cbase := Cs123 + Cpar + Cs4c + Csd + Cb1 + 1
  refine ⟨10 ^ 10 * Cbase, fun cp X L x0 W ρ1 ρ3 pairs hH => ?_⟩
  dsimp only
  set p : MultiConvParams := (cp, (X, (L, x0)))
  set q : MultiConvIn := (p, pairs)
  set ω := omegaOfCp cp
  set s1W := multiStage1Fn (((cp, true), ω), pairs)
  set s1U := multiStage1Fn (((cp, false), ω), pairs)
  set Z_compW := stage2AccumFn (cp, cpB1 cp) s1W
  set Z_compU := stage2AccumFn (cp, cpB1 cp) s1U
  set I_comp := stage3Fn ((cp, ω), Z_compW)
  set E_comp := stage3Fn ((cp, ω), Z_compU)
  set K := pairs.length
  set Ntot := (pairs.map fun pr => pr.1.length + pr.2.length).sum
  set W1 := cpW1 cp; set Q := cpQ cp; set B1 := cpB1 cp; set B2 := cpB2 cp
  set R4 := cpR4 cp; set J := cpJ cp; set B3 := cpB3 cp
  set numW3 := L / cpW3 cp; set numW1 := L / W1
  set numBad := (stage4BadBases W1 Q B2 R4 J x0 I_comp E_comp).length
  set chMax := stage2ChCostMax W1 B1 (cpR2 cp) (cpPf2 cp)
  set L_N := Nat.log 2 (Ntot + 1) + 2
  set L_r1 := Nat.log 2 (ρ1 + 1) + 2
  set L_rJ := Nat.log 2 (J + 1) + Nat.log 2 (ρ3 + 1) + 2
  set L_QJ := Nat.log 2 (Q + 1) + 4
  set L_fl := Nat.log 2 (2 * B2 * numBad + 1) + 2
  set L_out := (natEnc B1).length + (natEnc Q).length + 4
  set TmS1 := mulTimeBound M (3 * J * B3)
  set TmS2 := mulTimeBound M (2 * Q * B3)
  set TmW := mulTimeBound M (6000 * W)
  set SmAll := (TmS1 + TmS2 + TmW) * maxPushCount M.tm
  set BT := (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
    (Ntot + K + 1) * (L_N * W ^ 2 + TmW) +
    (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
    (B1 * numW1 + TmW) * L_out +
    (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
    (cpS cp + 1) * W ^ 2
  set BS := (K + 1) * (ρ3 + 1) * J * W +
    ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W +
    Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
    (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W + SmAll
  -- Basic positivity & budget dominance facts
  have hW1 := hH.hW1; have hQ := hH.hQ; have hB1 := hH.hB1; have hB2 := hH.hB2
  have hP := hH.hP; have hPJ := hH.hPJ; have hB := hH.hB; have hs := hH.hs
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by have := hH.hW_base; omega
  have hW_pos : 1 ≤ W := by omega
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS hC1
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hW_BT : W ≤ BT := by
    have : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [BT]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega)) (by dsimp only [BS]; omega : (Ntot + K + 1) * W ≤ BS)
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hBS_W_QJW : Q * J * W ≤ BS := by dsimp only [BS]; omega
  have hBT_QJW : Q * J * W ≤ BT := by
    have ha : Q * J * W ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    have hb : (Q * J * W + Q * numW3 + Q * TmW) * L_out ≤ (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
        (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos B1))
    dsimp only [BT]; omega
  have hKrJW_BS : (K + 1) * (ρ3 + 1) * J * W ≤ BS := by dsimp only [BS]; omega
  have hKrJW_BT : (K + 1) * (ρ3 + 1) * J * W ≤ BT := by
    have ha : J * W ≤ J * (TmW + W) * L_rJ :=
      le_trans (Nat.mul_le_mul_left J (Nat.le_add_left W TmW)) (Nat.le_mul_of_pos_right _ (by dsimp only [L_rJ]; omega))
    have hb : (K + 1) * (ρ3 + 1) * (J * W) ≤ (K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) :=
      Nat.mul_le_mul_left _ (le_trans ha (Nat.le_add_left _ _))
    have hc : (K + 1) * (ρ3 + 1) * (J * W) = (K + 1) * (ρ3 + 1) * J * W := by ring
    dsimp only [BT]; omega
  have hNKW_BS : (Ntot + K + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hNKW_BT : (Ntot + K + 1) * W ≤ BT := by
    have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
    have : (Ntot + K + 1) * W ≤ (Ntot + K + 1) * (L_N * W ^ 2 + TmW) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [BT]; omega
  have hB1N1_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
  have hB1N1_BT : B1 * numW1 ≤ BT := by
    have : B1 * numW1 ≤ (B1 * numW1 + TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [BT]; omega
  have hBadW_BS : (numBad + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hBadW_BT : (numBad + 1) * (B2 + 1) * W ≤ BT := by
    have : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W * (W + L_fl) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [BT]; omega
  -- Bit-lengths of `cp` fields and scaled Stage-2/3/4 widths `W2 := 100 * W`, `W4 := 1400 * W`!
  have hcpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
  have hcpFields : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length + (natEnc R4).length +
      (natEnc (cpP cp)).length + (natEnc (cpS cp)).length + (natEnc (cpB cp)).length + (natEnc B3).length +
      (natEnc B1).length + (natEnc (cpR2 cp)).length + (natEnc (cpPf2 cp)).length + (natEnc (cpW2 cp)).length ≤ W := by
    have hraw : (natEnc W1).length + (natEnc Q).length + (natEnc B2).length + (natEnc R4).length +
        (natEnc (cpP cp)).length + (natEnc (cpS cp)).length + (natEnc (cpB cp)).length + (natEnc B3).length +
        (natEnc B1).length + (natEnc (cpR2 cp)).length + (natEnc (cpPf2 cp)).length + (natEnc (cpW2 cp)).length ≤
        (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, W1, Q, B2, R4, B3, B1,
        cpW1, cpQ, cpB2, cpR4, cpP, cpS, cpB, cpB3, cpB1, cpR2, cpPf2, cpW2]
      simp only [pairBitEnc_length]; omega
    omega
  have hJL : (natEnc J).length ≤ W := by
    dsimp only [J, cpJ]; rw [natEnc_length, Nat.size_pow]; have := hH.hW_base; omega
  have hXL := hH.hX_W; have hLL := hH.hL_W; have hx0L := hH.hx0_W
  have hNumW1L : (natEnc numW1).length ≤ W := le_trans (natEnc_length_div_le L W1) hLL
  have hNumW3L : (natEnc numW3).length ≤ W := le_trans (natEnc_length_div_le L (cpW3 cp)) hLL
  have hpL : (multiConvParamsEnc p).length ≤ 10 * W := by
    dsimp only [p]; rw [multiConvParamsEnc_length]; omega
  have hPairsL : (pairListEnc pairs).length ≤ 25 * ((Ntot + K + 1) * W) := by
    have hgen : ∀ (ls : List (List ℕ × List ℕ)), (∀ pr ∈ ls, pr ∈ pairs) →
        (pairListEnc ls).length ≤ 25 * (((ls.map fun pr => pr.1.length + pr.2.length).sum + ls.length) * W) := by
      intro ls; induction ls with
      | nil => intro _; simp [pairListEnc, listBitEnc]
      | cons pr rest ih =>
        intro hls
        have hp := hH.hpairs_W pr (hls pr List.mem_cons_self)
        set npr := pr.1.length + pr.2.length
        have hxsL : (listBitEnc natEnc pr.1).length ≤ 3 * ((npr + 1) * W) := by
          have h1 := listBitEnc_length_le_uniform natEnc W pr.1 (fun x hx => (hp.1 x hx).1)
          calc _ ≤ pr.1.length * (2 * W + 2) := h1
            _ ≤ (npr + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 3 * ((npr + 1) * W) := by ring
        have hysL : (listBitEnc natEnc pr.2).length ≤ 3 * ((npr + 1) * W) := by
          have h1 := listBitEnc_length_le_uniform natEnc W pr.2 (fun y hy => (hp.2.1 y hy).1)
          calc _ ≤ pr.2.length * (2 * W + 2) := h1
            _ ≤ (npr + 1) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
            _ = 3 * ((npr + 1) * W) := by ring
        have hprL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * ((npr + 1) * W) := by
          rw [pairBitEnc_length]
          have h1 : 2 ≤ (npr + 1) * W := by nlinarith only [hW100]
          linarith only [hxsL, hysL, h1]
        have hrec := ih (fun x hx => hls x (List.mem_cons_of_mem pr hx))
        have hcons : (pairListEnc (pr :: rest)).length = 2 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length + 2 + (pairListEnc rest).length := by
          simp only [pairListEnc, listBitEnc_length, List.map_cons, List.sum_cons]
        rw [hcons]; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 : 25 * ((npr + (rest.map fun pr => pr.1.length + pr.2.length).sum + (rest.length + 1)) * W) =
            25 * ((npr + 1) * W) + 25 * (((rest.map fun pr => pr.1.length + pr.2.length).sum + rest.length) * W) := by ring
        have h2 : 2 ≤ (npr + 1) * W := by nlinarith only [hW100]
        dsimp only [npr] at h1 h2 hprL ⊢
        linarith only [hprL, hrec, h1, h2]
    have h1 := hgen pairs (fun _ h => h)
    have h2 : (Ntot + K) * W ≤ (Ntot + K + 1) * W := Nat.mul_le_mul_right W (by omega)
    dsimp only [Ntot, K] at h2 ⊢
    linarith only [h1, h2]
  have hInL : (multiConvInEnc q).length ≤ 50 * ((Ntot + K + 1) * W) := by
    dsimp only [multiConvInEnc, q]; rw [pairBitEnc_length]; dsimp only
    have h1 : W ≤ (Ntot + K + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    have h2 : 1 ≤ (Ntot + K + 1) * W := le_trans hW_pos h1
    linarith only [hpL, hPairsL, h1, h2]
  have h123 := hCs123 cp X L x0 W ρ1 ρ3 pairs hH
  dsimp only at h123
  have hOmL : (fxComplexEnc ω).length ≤ W := h123.1.2.2
  have hS1W_raw := h123.2.1 true
  have hS1U_raw := h123.2.1 false
  have hS1W : (tmMultiStage1 M).timeOf (((cp, true), ω), pairs) ≤ Cbase * BT ∧
      (tmMultiStage1 M).spaceOf (((cp, true), ω), pairs) ≤ Cbase * BS ∧
      (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * ((K + 1) * (ρ3 + 1) * J * W) :=
    ⟨le_trans hS1W_raw.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.2 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))⟩
  have hS1U : (tmMultiStage1 M).timeOf (((cp, false), ω), pairs) ≤ Cbase * BT ∧
      (tmMultiStage1 M).spaceOf (((cp, false), ω), pairs) ≤ Cbase * BS ∧
      (listBitEnc stage1PairOutEnc s1U).length ≤ Cbase * ((K + 1) * (ρ3 + 1) * J * W) :=
    ⟨le_trans hS1U_raw.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1U_raw.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1U_raw.2.2 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))⟩
  have hS23_any : ∀ (isW : Bool) (t : ℕ), t ≤ B1 →
      let s1 := multiStage1Fn (((cp, isW), ω), pairs)
      let Z := stage2AccumFn (cp, t) s1
      let I := stage3Fn ((cp, ω), Z)
      (tmConvStage2Accum M).timeOf ((cp, t), s1) ≤
        10 ^ 5 * Cbase * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) ∧
      (tmConvStage2Accum M).spaceOf ((cp, t), s1) ≤ 100 * Cbase * BS ∧
      (tmConvStage3 M).timeOf ((cp, ω), Z) ≤ 100 * Cbase * (Q * (TmS1 + J * (TmW + W) * L_QJ)) ∧
      (tmConvStage3 M).spaceOf ((cp, ω), Z) ≤ 100 * Cbase * BS ∧
      I.length = 2 * Q * J ∧
      (∀ x ∈ I, (natEnc x).length ≤ 1400 * W) ∧
      (listBitEnc (listBitEnc fxComplexEnc) Z).length ≤ 1400 * (Q * J * W) ∧
      (listBitEnc natEnc I).length ≤ 6000 * (Q * J * W) := fun isW t ht => by
    have h := h123.2.2 isW t ht
    exact ⟨le_trans h.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [Cbase]; omega))),
           le_trans h.2.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [Cbase]; omega))),
           le_trans h.2.2.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [Cbase]; omega))),
           le_trans h.2.2.2.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [Cbase]; omega))),
           h.2.2.2.2⟩
  have hParB := hCpar p W (by change (convParamsEnc cp).length + cpS cp + 20 ≤ W; have := hH.hW_base; omega) hXL hLL hx0L
  have hCompP_L : (stage4CompParamsEnc (stage4CompParamsOf p)).length ≤ 100 * W := by
    simp only [stage4CompParamsEnc, stage4CompParamsOf, p, nat2Enc, pairBitEnc_length]
    dsimp only [W1, Q, B2, R4, J] at hcpFields hJL; omega
  have hChanP_L : (stage4ChanParamsEnc (stage4ChanParamsOf p)).length ≤ 100 * W := by
    simp only [stage4ChanParamsEnc, stage4ChanParamsOf, p, nat4Enc, nat2Enc, pairBitEnc_length]
    dsimp only [W1, Q, B2, R4, J] at hcpFields hJL; omega
  have hComp_b : (tmMultiCompanion M).timeOf (p, (ω, (s1W, pairs))) ≤ 10 ^ 10 * (Cbase * BT) ∧
      (tmMultiCompanion M).spaceOf (p, (ω, (s1W, pairs))) ≤ 10 ^ 8 * (Cbase * BS) ∧
      (listBitEnc natEnc (multiCompanionFn (p, (ω, (s1W, pairs))))).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
    set qC : MultiCompIn := (p, (ω, (s1W, pairs)))
    have h23W := hS23_any true B1 le_rfl
    have h23U := hS23_any false B1 le_rfl
    -- Stage 4 Companion at `W4 = 1400 * W`!
    have h4c := hCs4c W1 (cpW2 cp) Q B2 R4 J X L x0 (1400 * W) I_comp E_comp hQ hJ1 (by omega)
      h23W.2.2.2.2.1 h23U.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (le_trans hH.hW3_W (by omega)) (le_trans hH.hB2W3_W (by omega))
      (le_trans hH.hXhi_W (by omega)) (le_trans hH.hMaxPos_W (by omega))
      h23W.2.2.2.2.2.1 h23U.2.2.2.2.2.1
    dsimp only at h4c
    have hT5600 : mulTimeBound M (4 * (1400 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
    have h4c_t : (tmStage4Companion M).timeOf (stage4CompParamsOf p, (I_comp, E_comp)) ≤ 3 * 10 ^ 6 * (Cbase * BT) := by
      have h1 : Q * J * (B2 * (R4 + 1) + R4 + 1400 * W) ≤ 1400 * (Q * (J * (B2 * (R4 + 1) + R4 + W))) := by
        have : Q * J * (B2 * (R4 + 1) + R4 + 1400 * W) ≤ Q * J * (1400 * (B2 * (R4 + 1) + R4 + W)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hrew : Q * J * (1400 * (B2 * (R4 + 1) + R4 + W)) = 1400 * (Q * (J * (B2 * (R4 + 1) + R4 + W))) := by ring
        omega
      have h1' : Q * (J * (B2 * (R4 + 1) + R4 + W)) ≤ BT := by
        have ha : Q * (J * (B2 * (R4 + 1) + R4 + W)) ≤ Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) :=
          Nat.mul_le_mul_left Q (by omega)
        have ha2 : Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) ≤
            Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
              (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2 := by omega
        have hb : _ ≤ (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)
        have hc : (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) ≤ BT := by dsimp only [BT]; omega
        exact le_trans ha (le_trans ha2 (le_trans hb hc))
      have h2 : (numBad + 1) * (B2 + 1) * (1400 * W) ^ 2 ≤ 2 * 10 ^ 6 * BT := by
        have ha : (1400 * W) ^ 2 = 1960000 * (W * W) := by ring
        have hb : (numBad + 1) * (B2 + 1) * (W * W) ≤ (numBad + 1) * (B2 + 1) * W * (W + L_fl) := by
          calc (numBad + 1) * (B2 + 1) * (W * W) = (numBad + 1) * (B2 + 1) * W * W := by ring
            _ ≤ (numBad + 1) * (B2 + 1) * W * (W + L_fl) := Nat.mul_le_mul_left _ (Nat.le_add_right W L_fl)
        have hc : (numBad + 1) * (B2 + 1) * W * (W + L_fl) ≤ BT := by dsimp only [BT]; omega
        rw [ha]; nlinarith only [hb, hc]
      have h3 : mulTimeBound M (4 * (1400 * W)) ≤ BT := by
        have : TmW ≤ (Ntot + K + 1) * (L_N * W ^ 2 + TmW) :=
          le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
        dsimp only [BT]; omega
      have htot : Q * J * (B2 * (R4 + 1) + R4 + 1400 * W) + (numBad + 1) * (B2 + 1) * (1400 * W) ^ 2 +
          mulTimeBound M (4 * (1400 * W)) ≤ 3 * 10 ^ 6 * BT := by omega
      have hmul := Nat.mul_le_mul (show Cs4c ≤ Cbase by dsimp only [Cbase]; omega) htot
      have hrew : Cbase * (3 * 10 ^ 6 * BT) = 3 * 10 ^ 6 * (Cbase * BT) := by ring
      exact le_trans h4c.1 (hrew ▸ hmul)
    have h4c_s : (tmStage4Companion M).spaceOf (stage4CompParamsOf p, (I_comp, E_comp)) ≤ 3000 * (Cbase * BS) := by
      have hsp : mulTimeBound M (4 * (1400 * W)) * maxPushCount M.tm ≤ SmAll :=
        Nat.mul_le_mul_right _ (le_trans hT5600 (by omega))
      have h1 : Q * J * (1400 * W) = 1400 * (Q * J * W) := by ring
      have h2 : (numBad + 1) * (B2 + 1) * (1400 * W) = 1400 * ((numBad + 1) * (B2 + 1) * W) := by ring
      have hB2_BS : B2 ≤ BS := le_trans (Nat.le_mul_of_pos_left B2 hJ1) (by dsimp only [BS]; omega)
      have hR4_BS : R4 ≤ BS := by dsimp only [BS]; omega
      have hSm_BS : SmAll ≤ BS := by dsimp only [BS]; omega
      have htot : Q * J * (1400 * W) + (numBad + 1) * (B2 + 1) * (1400 * W) + R4 + B2 +
          mulTimeBound M (4 * (1400 * W)) * maxPushCount M.tm ≤ 3000 * BS := by
        linarith only [h1, h2, hBS_W_QJW, hBadW_BS, hR4_BS, hB2_BS, hsp, hSm_BS]
      have hmul := Nat.mul_le_mul (show Cs4c ≤ Cbase by dsimp only [Cbase]; omega) htot
      have hrew : Cbase * (3000 * BS) = 3000 * (Cbase * BS) := by ring
      exact le_trans h4c.2 (hrew ▸ hmul)
    -- Raw flags properties for `tmSortDedupNat` via `stage4Flags_raw_bounds`:
    set rawF := stage4CompanionFn (stage4CompParamsOf p, (I_comp, E_comp))
    have hRFB := stage4Flags_raw_bounds cp X L x0 W I_comp E_comp hW_pos hH.hXhi_W h23W.2.2.2.2.1 h23U.2.2.2.2.1
    dsimp only at hRFB
    have hrawF_len : rawF.length ≤ 2 * B2 * numBad := hRFB.1
    have hrawF_el : ∀ f ∈ rawF, (natEnc f).length ≤ W := hRFB.2.1
    have hrawF_L : (listBitEnc natEnc rawF).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := hRFB.2.2.1
    have hSD := hCsd rawF W hW_pos hrawF_el; dsimp only at hSD
    have hSD_t : tmSortDedupNat.timeOf rawF ≤ 4 * (Cbase * BT) := by
      have hlog : Nat.log 2 (rawF.length + 1) + 2 ≤ L_fl := by
        have := Nat.log_mono_right (b := 2) (show rawF.length + 1 ≤ 2 * B2 * numBad + 1 by omega)
        dsimp only [L_fl]; omega
      have ha : rawF.length + 1 ≤ 4 * ((numBad + 1) * (B2 + 1)) := by nlinarith only [hrawF_len]
      have h1 : (rawF.length + 1) * W * (Nat.log 2 (rawF.length + 1) + 2) ≤ 4 * ((numBad + 1) * (B2 + 1) * W * (W + L_fl)) := by
        have hb : (rawF.length + 1) * W ≤ 4 * ((numBad + 1) * (B2 + 1) * W) := by
          calc (rawF.length + 1) * W ≤ 4 * ((numBad + 1) * (B2 + 1)) * W := Nat.mul_le_mul_right W ha
            _ = 4 * ((numBad + 1) * (B2 + 1) * W) := by ring
        have hc := Nat.mul_le_mul hb (show Nat.log 2 (rawF.length + 1) + 2 ≤ W + L_fl by omega)
        linarith only [hc]
      have h2 : (numBad + 1) * (B2 + 1) * W * (W + L_fl) ≤ BT := by dsimp only [BT]; omega
      have h3 : Csd * (4 * BT) ≤ Cbase * (4 * BT) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
      have h4 : Cbase * (4 * BT) = 4 * (Cbase * BT) := by ring
      exact le_trans hSD.1 (le_trans (Nat.mul_le_mul_left Csd (by linarith only [h1, h2])) (h4 ▸ h3))
    have hSD_s : tmSortDedupNat.spaceOf rawF ≤ 4 * (Cbase * BS) := by
      have ha : rawF.length + 1 ≤ 4 * ((numBad + 1) * (B2 + 1)) := by nlinarith only [hrawF_len]
      have hb : (rawF.length + 1) * W ≤ 4 * BS := by
        calc (rawF.length + 1) * W ≤ 4 * ((numBad + 1) * (B2 + 1)) * W := Nat.mul_le_mul_right W ha
          _ = 4 * ((numBad + 1) * (B2 + 1) * W) := by ring
          _ ≤ 4 * BS := Nat.mul_le_mul_left 4 hBadW_BS
      have h3 : Csd * (4 * BS) ≤ Cbase * (4 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
      have h4 : Cbase * (4 * BS) = 4 * (Cbase * BS) := by ring
      exact le_trans hSD.2.1 (le_trans (Nat.mul_le_mul_left Csd hb) (h4 ▸ h3))
    have hOutF_L : (listBitEnc natEnc (sortDedupNat rawF)).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) :=
      hRFB.2.2.2
    -- Chain `tmMultiCompanion M` submachines on `qC`!
    have hS1W_L : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BS :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
    have hS1U_L : (listBitEnc stage1PairOutEnc s1U).length ≤ Cbase * BS :=
      le_trans hS1U.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
    have hS1W_L_T : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BT :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BT)
    have hS1U_L_T : (listBitEnc stage1PairOutEnc s1U).length ≤ Cbase * BT :=
      le_trans hS1U.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BT)
    have hS1P_L_S : (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc (s1W, pairs)).length ≤ 30 * (Cbase * BS) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hS1W_L, hPairsL, hNKW_BS, hBS_C, h1_BS]
    have hS1P_L_T : (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc (s1W, pairs)).length ≤ 30 * (Cbase * BT) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hS1W_L_T, hPairsL, hNKW_BT, hBT_C, h1_BT]
    have hRC_L_S : (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc) (ω, (s1W, pairs))).length ≤ 35 * (Cbase * BS) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hOmL, hS1P_L_S, hW_BS, hBS_C, h1_BS]
    have hRC_L_T : (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc) (ω, (s1W, pairs))).length ≤ 35 * (Cbase * BT) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hOmL, hS1P_L_T, hW_BT, hBT_C, h1_BT]
    have hInC_L_S : (multiCompInEnc qC).length ≤ 60 * (Cbase * BS) := by
      dsimp only [multiCompInEnc, qC]; rw [pairBitEnc_length]; dsimp only; linarith only [hpL, hRC_L_S, hW_BS, hBS_C, h1_BS]
    have hInC_L_T : (multiCompInEnc qC).length ≤ 60 * (Cbase * BT) := by
      dsimp only [multiCompInEnc, qC]; rw [pairBitEnc_length]; dsimp only; linarith only [hpL, hRC_L_T, hW_BT, hBT_C, h1_BT]
    -- Collapse `h23W`/`h23U` time to `BT`:
    have h2W_t : (tmConvStage2Accum M).timeOf ((cp, B1), s1W) ≤ 10 ^ 5 * (Cbase * BT) := by
      have hle : (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) ≤ BT := by
        have h1 : (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) ≤
            (B1 + 1) * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)
        have h2 : (B1 + 1) * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) =
            (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) := by ring
        dsimp only [BT]; omega
      have h3 := Nat.mul_le_mul_left (10 ^ 5 * Cbase) hle
      linarith only [h23W.1, h3]
    have h2U_t : (tmConvStage2Accum M).timeOf ((cp, B1), s1U) ≤ 10 ^ 5 * (Cbase * BT) := by
      have hle : (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) ≤ BT := by
        have h1 : (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) ≤
            (B1 + 1) * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)
        have h2 : (B1 + 1) * ((K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) =
            (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) := by ring
        dsimp only [BT]; omega
      have h3 := Nat.mul_le_mul_left (10 ^ 5 * Cbase) hle
      linarith only [h23U.1, h3]
    have h3W_t : (tmConvStage3 M).timeOf ((cp, ω), Z_compW) ≤ 100 * (Cbase * BT) := by
      have hle : Q * (TmS1 + J * (TmW + W) * L_QJ) ≤ BT := by
        have h1 : Q * (TmS1 + J * (TmW + W) * L_QJ) ≤ (B1 + 1) * (Q * (TmS1 + J * (TmW + W) * L_QJ)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)
        have h2 : (B1 + 1) * (Q * (TmS1 + J * (TmW + W) * L_QJ)) = (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) := by ring
        dsimp only [BT]; omega
      have h3 := Nat.mul_le_mul_left (100 * Cbase) hle
      linarith only [h23W.2.2.1, h3]
    have h3U_t : (tmConvStage3 M).timeOf ((cp, ω), Z_compU) ≤ 100 * (Cbase * BT) := by
      have hle : Q * (TmS1 + J * (TmW + W) * L_QJ) ≤ BT := by
        have h1 : Q * (TmS1 + J * (TmW + W) * L_QJ) ≤ (B1 + 1) * (Q * (TmS1 + J * (TmW + W) * L_QJ)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)
        have h2 : (B1 + 1) * (Q * (TmS1 + J * (TmW + W) * L_QJ)) = (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) := by ring
        dsimp only [BT]; omega
      have h3 := Nat.mul_le_mul_left (100 * Cbase) hle
      linarith only [h23U.2.2.1, h3]
    -- Flat combinator chain for `tmMultiCompanion M`
    let mP := TM2Spec.fst multiConvParamsEnc
      (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
    let mR := TM2Spec.snd multiConvParamsEnc
      (pairBitEnc fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
    let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
    let mB1 := TM2Spec.comp mCp tmCpB1
    let mOm := TM2Spec.comp mR (TM2Spec.fst fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
    let mS1P := TM2Spec.comp mR (TM2Spec.snd fxComplexEnc (pairBitEnc (listBitEnc stage1PairOutEnc) pairListEnc))
    let mS1W := TM2Spec.comp mS1P (TM2Spec.fst (listBitEnc stage1PairOutEnc) pairListEnc)
    let mPairs := TM2Spec.comp mS1P (TM2Spec.snd (listBitEnc stage1PairOutEnc) pairListEnc)
    let mZ_W := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mB1) mS1W) (tmConvStage2Accum M)
    let mI := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ_W) (tmConvStage3 M)
    let mF := TM2Spec.const multiCompInEnc boolBitEnc false
    let mS1U := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp mF) mOm) mPairs) (tmMultiStage1 M)
    let mZ_U := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mB1) mS1U) (tmConvStage2Accum M)
    let mE := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ_U) (tmConvStage3 M)
    let mCPar := TM2Spec.comp mP tmStage4CompParamsOf
    let mRawF := TM2Spec.comp (TM2Spec.pair mCPar (TM2Spec.pair mI mE)) (tmStage4Companion M)
    have hp2L : (pairBitEnc natEnc nat2Enc p.2).length ≤ 6 * W := by change (pairBitEnc natEnc nat2Enc (X, (L, x0))).length ≤ 6 * W; simp only [nat2Enc, pairBitEnc_length]; omega
    have hB1L : (natEnc B1).length ≤ W := by omega
    have ⟨hP_t, _⟩ := tm_fst_ts _ _ qC hpL hRC_L_T; have ⟨_, hP_s⟩ := tm_fst_ts _ _ qC hpL hRC_L_S
    have ⟨hR_t, _⟩ := tm_snd_ts _ _ qC hpL hRC_L_T; have ⟨_, hR_s⟩ := tm_snd_ts _ _ qC hpL hRC_L_S
    have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc (pairBitEnc natEnc nat2Enc) p hcpL hp2L
    have ⟨hCp_t0, _⟩ := tm_comp_ts mP (TM2Spec.fst _ _) qC hP_t hP_s hCpf_t hCpf_s hInC_L_T hpL hcpL
    have ⟨_, hCp_s0⟩ := tm_comp_ts mP (TM2Spec.fst _ _) qC hP_t hP_s hCpf_t hCpf_s hInC_L_S hpL hcpL
    have hCp_t : mCp.timeOf qC ≤ 600 * (Cbase * BT) := by linarith only [hCp_t0, hW_BT, hBT_C, h1_BT]
    have hCp_s : mCp.spaceOf qC ≤ 400 * (Cbase * BS) := by linarith only [hCp_s0, hW_BS, hBS_C, h1_BS]
    have hB1b := hCb1 cp trivial; dsimp only at hB1b
    have hB1f_t : tmCpB1.timeOf cp ≤ 2 * (Cbase * BT) := by
      have h1 : Cb1 * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * BT) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hcpL, hW_BT, h1_BT])
      have h2 : Cbase * (2 * BT) = 2 * (Cbase * BT) := by ring
      exact le_trans hB1b.1 (by omega)
    have hB1f_s : tmCpB1.spaceOf cp ≤ 2 * (Cbase * BS) := by
      have h1 : Cb1 * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * BS) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hcpL, hW_BS, h1_BS])
      have h2 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
      exact le_trans hB1b.2.1 (by omega)
    have ⟨hB1_t0, _⟩ := tm_comp_ts mCp tmCpB1 qC hCp_t hCp_s hB1f_t hB1f_s hInC_L_T hcpL hB1L
    have ⟨_, hB1_s0⟩ := tm_comp_ts mCp tmCpB1 qC hCp_t hCp_s hB1f_t hB1f_s hInC_L_S hcpL hB1L
    have hB1_t : mB1.timeOf qC ≤ 2000 * (Cbase * BT) := by linarith only [hB1_t0, hW_BT, hBT_C, h1_BT]
    have hB1_s : mB1.spaceOf qC ≤ 600 * (Cbase * BS) := by linarith only [hB1_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hOmf_t, _⟩ := tm_fst_ts fxComplexEnc _ (ω, (s1W, pairs)) hOmL hS1P_L_T
    have ⟨_, hOmf_s⟩ := tm_fst_ts fxComplexEnc _ (ω, (s1W, pairs)) hOmL hS1P_L_S
    have ⟨hS1Pf_t, _⟩ := tm_snd_ts fxComplexEnc _ (ω, (s1W, pairs)) hOmL hS1P_L_T
    have ⟨_, hS1Pf_s⟩ := tm_snd_ts fxComplexEnc _ (ω, (s1W, pairs)) hOmL hS1P_L_S
    have ⟨hOm_t0, _⟩ := tm_comp_ts mR (TM2Spec.fst _ _) qC hR_t hR_s hOmf_t hOmf_s hInC_L_T hRC_L_T hOmL
    have ⟨_, hOm_s0⟩ := tm_comp_ts mR (TM2Spec.fst _ _) qC hR_t hR_s hOmf_t hOmf_s hInC_L_S hRC_L_S hOmL
    have ⟨hS1P_t0, _⟩ := tm_comp_ts mR (TM2Spec.snd _ _) qC hR_t hR_s hS1Pf_t hS1Pf_s hInC_L_T hRC_L_T hS1P_L_T
    have ⟨_, hS1P_s0⟩ := tm_comp_ts mR (TM2Spec.snd _ _) qC hR_t hR_s hS1Pf_t hS1Pf_s hInC_L_S hRC_L_S hS1P_L_S
    have hOm_t : mOm.timeOf qC ≤ 1000 * (Cbase * BT) := by linarith only [hOm_t0, hW_BT, hBT_C, h1_BT]
    have hOm_s : mOm.spaceOf qC ≤ 400 * (Cbase * BS) := by linarith only [hOm_s0, hW_BS, hBS_C, h1_BS]
    have hS1P_t : mS1P.timeOf qC ≤ 1500 * (Cbase * BT) := by linarith only [hS1P_t0, hW_BT, hBT_C, h1_BT]
    have hS1P_s : mS1P.spaceOf qC ≤ 500 * (Cbase * BS) := by linarith only [hS1P_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hS1Wf_t, _⟩ := tm_fst_ts _ _ (s1W, pairs) hS1W_L_T hPairsL
    have ⟨_, hS1Wf_s⟩ := tm_fst_ts _ _ (s1W, pairs) hS1W_L hPairsL
    have ⟨hPrsf_t, _⟩ := tm_snd_ts _ _ (s1W, pairs) hS1W_L_T hPairsL
    have ⟨_, hPrsf_s⟩ := tm_snd_ts _ _ (s1W, pairs) hS1W_L hPairsL
    have ⟨hS1W_t0, _⟩ := tm_comp_ts mS1P (TM2Spec.fst _ _) qC hS1P_t hS1P_s hS1Wf_t hS1Wf_s hInC_L_T hS1P_L_T hS1W_L_T
    have ⟨_, hS1W_s0⟩ := tm_comp_ts mS1P (TM2Spec.fst _ _) qC hS1P_t hS1P_s hS1Wf_t hS1Wf_s hInC_L_S hS1P_L_S hS1W_L
    have ⟨hPrs_t0, _⟩ := tm_comp_ts mS1P (TM2Spec.snd _ _) qC hS1P_t hS1P_s hPrsf_t hPrsf_s hInC_L_T hS1P_L_T hPairsL
    have ⟨_, hPrs_s0⟩ := tm_comp_ts mS1P (TM2Spec.snd _ _) qC hS1P_t hS1P_s hPrsf_t hPrsf_s hInC_L_S hS1P_L_S hPairsL
    have hS1W_t : mS1W.timeOf qC ≤ 4000 * (Cbase * BT) := by linarith only [hS1W_t0, hNKW_BT, hW_BT, hBT_C, h1_BT]
    have hS1W_s : mS1W.spaceOf qC ≤ 1000 * (Cbase * BS) := by linarith only [hS1W_s0, hNKW_BS, hW_BS, hBS_C, h1_BS]
    have hPrs_t : mPairs.timeOf qC ≤ 4000 * (Cbase * BT) := by linarith only [hPrs_t0, hNKW_BT, hW_BT, hBT_C, h1_BT]
    have hPrs_s : mPairs.spaceOf qC ≤ 1000 * (Cbase * BS) := by linarith only [hPrs_s0, hNKW_BS, hW_BS, hBS_C, h1_BS]
    -- `mZ_W`, `mI`:
    have ⟨hCB_t, hCB_s, hCB_o⟩ := tm_pair_ts mCp mB1 qC hCp_t hCp_s hB1_t hB1_s hInC_L_T hcpL hB1L
    have ⟨_, hCB_s', _⟩ := tm_pair_ts mCp mB1 qC hCp_t hCp_s hB1_t hB1_s hInC_L_S hcpL hB1L
    have ⟨hZWp_t, _, hZWp_oT⟩ := tm_pair_ts _ mS1W qC hCB_t hCB_s' hS1W_t hS1W_s hInC_L_T hCB_o hS1W_L_T
    have ⟨_, hZWp_s, hZWp_oS⟩ := tm_pair_ts _ mS1W qC hCB_t hCB_s' hS1W_t hS1W_s hInC_L_S hCB_o hS1W_L
    have hZW_L_T : (listBitEnc (listBitEnc fxComplexEnc) Z_compW).length ≤ 1400 * BT := by linarith only [h23W.2.2.2.2.2.2.1, hBT_QJW]
    have hZW_L_S : (listBitEnc (listBitEnc fxComplexEnc) Z_compW).length ≤ 1400 * BS := by linarith only [h23W.2.2.2.2.2.2.1, hBS_W_QJW]
    have ⟨hZW_t0, _⟩ := tm_comp_ts _ (tmConvStage2Accum M) qC hZWp_t hZWp_s h2W_t h23W.2.1 hInC_L_T hZWp_oT hZW_L_T
    have ⟨_, hZW_s0⟩ := tm_comp_ts _ (tmConvStage2Accum M) qC hZWp_t hZWp_s h2W_t h23W.2.1 hInC_L_S hZWp_oS hZW_L_S
    have hZW_t : mZ_W.timeOf qC ≤ 3 * 10 ^ 5 * (Cbase * BT) := by linarith only [hZW_t0, hW_BT, hBT_C, h1_BT]
    have hZW_s : mZ_W.spaceOf qC ≤ 8000 * (Cbase * BS) := by linarith only [hZW_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hCO_t, _, hCO_o⟩ := tm_pair_ts mCp mOm qC hCp_t hCp_s hOm_t hOm_s hInC_L_T hcpL hOmL
    have ⟨_, hCO_s, _⟩ := tm_pair_ts mCp mOm qC hCp_t hCp_s hOm_t hOm_s hInC_L_S hcpL hOmL
    have ⟨hIp_t, _, hIp_oT⟩ := tm_pair_ts _ mZ_W qC hCO_t hCO_s hZW_t hZW_s hInC_L_T hCO_o hZW_L_T
    have ⟨_, hIp_s, hIp_oS⟩ := tm_pair_ts _ mZ_W qC hCO_t hCO_s hZW_t hZW_s hInC_L_S hCO_o hZW_L_S
    have hI_L_T : (listBitEnc natEnc I_comp).length ≤ 6000 * BT := by linarith only [h23W.2.2.2.2.2.2.2, hBT_QJW]
    have hI_L_S : (listBitEnc natEnc I_comp).length ≤ 6000 * BS := by linarith only [h23W.2.2.2.2.2.2.2, hBS_W_QJW]
    have ⟨hI_t0, _⟩ := tm_comp_ts _ (tmConvStage3 M) qC hIp_t hIp_s h3W_t h23W.2.2.2.1 hInC_L_T hIp_oT hI_L_T
    have ⟨_, hI_s0⟩ := tm_comp_ts _ (tmConvStage3 M) qC hIp_t hIp_s h3W_t h23W.2.2.2.1 hInC_L_S hIp_oS hI_L_S
    have hI_t : mI.timeOf qC ≤ 2 * 10 ^ 6 * (Cbase * BT) := by linarith only [hI_t0, hW_BT, hBT_C, h1_BT]
    have hI_s : mI.spaceOf qC ≤ 30000 * (Cbase * BS) := by linarith only [hI_s0, hW_BS, hBS_C, h1_BS]
    -- `mS1U`, `mZ_U`, `mE`:
    have hbF : (boolBitEnc false).length ≤ 1 := le_rfl
    have ⟨hF_t, _⟩ := tm_const_ts multiCompInEnc boolBitEnc false qC hInC_L_T hbF
    have ⟨_, hF_s⟩ := tm_const_ts multiCompInEnc boolBitEnc false qC hInC_L_S hbF
    have ⟨hCF_t, _, hCF_o⟩ := tm_pair_ts mCp mF qC hCp_t hCp_s hF_t hF_s hInC_L_T hcpL hbF
    have ⟨_, hCF_s, _⟩ := tm_pair_ts mCp mF qC hCp_t hCp_s hF_t hF_s hInC_L_S hcpL hbF
    have ⟨hCFO_t, _, hCFO_o⟩ := tm_pair_ts _ mOm qC hCF_t hCF_s hOm_t hOm_s hInC_L_T hCF_o hOmL
    have ⟨_, hCFO_s, _⟩ := tm_pair_ts _ mOm qC hCF_t hCF_s hOm_t hOm_s hInC_L_S hCF_o hOmL
    have ⟨hS1Up_t, _, hS1Up_oT⟩ := tm_pair_ts _ mPairs qC hCFO_t hCFO_s hPrs_t hPrs_s hInC_L_T hCFO_o hPairsL
    have ⟨_, hS1Up_s, hS1Up_oS⟩ := tm_pair_ts _ mPairs qC hCFO_t hCFO_s hPrs_t hPrs_s hInC_L_S hCFO_o hPairsL
    have ⟨hS1U_t0, _⟩ := tm_comp_ts _ (tmMultiStage1 M) qC hS1Up_t hS1Up_s hS1U.1 hS1U.2.1 hInC_L_T hS1Up_oT hS1U_L_T
    have ⟨_, hS1U_s0⟩ := tm_comp_ts _ (tmMultiStage1 M) qC hS1Up_t hS1Up_s hS1U.1 hS1U.2.1 hInC_L_S hS1Up_oS hS1U_L
    have hS1U_t : mS1U.timeOf qC ≤ 60000 * (Cbase * BT) := by linarith only [hS1U_t0, hNKW_BT, hW_BT, hBT_C, h1_BT]
    have hS1U_s : mS1U.spaceOf qC ≤ 5000 * (Cbase * BS) := by linarith only [hS1U_s0, hNKW_BS, hW_BS, hBS_C, h1_BS]
    have ⟨hZUp_t, _, hZUp_oT⟩ := tm_pair_ts _ mS1U qC hCB_t hCB_s' hS1U_t hS1U_s hInC_L_T hCB_o hS1U_L_T
    have ⟨_, hZUp_s, hZUp_oS⟩ := tm_pair_ts _ mS1U qC hCB_t hCB_s' hS1U_t hS1U_s hInC_L_S hCB_o hS1U_L
    have hZU_L_T : (listBitEnc (listBitEnc fxComplexEnc) Z_compU).length ≤ 1400 * BT := by linarith only [h23U.2.2.2.2.2.2.1, hBT_QJW]
    have hZU_L_S : (listBitEnc (listBitEnc fxComplexEnc) Z_compU).length ≤ 1400 * BS := by linarith only [h23U.2.2.2.2.2.2.1, hBS_W_QJW]
    have ⟨hZU_t0, _⟩ := tm_comp_ts _ (tmConvStage2Accum M) qC hZUp_t hZUp_s h2U_t h23U.2.1 hInC_L_T hZUp_oT hZU_L_T
    have ⟨_, hZU_s0⟩ := tm_comp_ts _ (tmConvStage2Accum M) qC hZUp_t hZUp_s h2U_t h23U.2.1 hInC_L_S hZUp_oS hZU_L_S
    have hZU_t : mZ_U.timeOf qC ≤ 5 * 10 ^ 5 * (Cbase * BT) := by linarith only [hZU_t0, hW_BT, hBT_C, h1_BT]
    have hZU_s : mZ_U.spaceOf qC ≤ 15000 * (Cbase * BS) := by linarith only [hZU_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hEp_t, _, hEp_oT⟩ := tm_pair_ts _ mZ_U qC hCO_t hCO_s hZU_t hZU_s hInC_L_T hCO_o hZU_L_T
    have ⟨_, hEp_s, hEp_oS⟩ := tm_pair_ts _ mZ_U qC hCO_t hCO_s hZU_t hZU_s hInC_L_S hCO_o hZU_L_S
    have hE_L_T : (listBitEnc natEnc E_comp).length ≤ 6000 * BT := by linarith only [h23U.2.2.2.2.2.2.2, hBT_QJW]
    have hE_L_S : (listBitEnc natEnc E_comp).length ≤ 6000 * BS := by linarith only [h23U.2.2.2.2.2.2.2, hBS_W_QJW]
    have ⟨hE_t0, _⟩ := tm_comp_ts _ (tmConvStage3 M) qC hEp_t hEp_s h3U_t h23U.2.2.2.1 hInC_L_T hEp_oT hE_L_T
    have ⟨_, hE_s0⟩ := tm_comp_ts _ (tmConvStage3 M) qC hEp_t hEp_s h3U_t h23U.2.2.2.1 hInC_L_S hEp_oS hE_L_S
    have hE_t : mE.timeOf qC ≤ 3 * 10 ^ 6 * (Cbase * BT) := by linarith only [hE_t0, hW_BT, hBT_C, h1_BT]
    have hE_s : mE.spaceOf qC ≤ 40000 * (Cbase * BS) := by linarith only [hE_s0, hW_BS, hBS_C, h1_BS]
    -- `mCPar`, `mRawF`, `tmSortDedupNat`:
    have hPar_t : tmStage4CompParamsOf.timeOf p ≤ Cbase * BT :=
      le_trans hParB.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) hW_BT)
    have hPar_s : tmStage4CompParamsOf.spaceOf p ≤ Cbase * BS :=
      le_trans hParB.2.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) hW_BS)
    have ⟨hCPar_t0, _⟩ := tm_comp_ts mP tmStage4CompParamsOf qC hP_t hP_s hPar_t hPar_s hInC_L_T hpL hCompP_L
    have ⟨_, hCPar_s0⟩ := tm_comp_ts mP tmStage4CompParamsOf qC hP_t hP_s hPar_t hPar_s hInC_L_S hpL hCompP_L
    have hCPar_t : mCPar.timeOf qC ≤ 1000 * (Cbase * BT) := by linarith only [hCPar_t0, hW_BT, hBT_C, h1_BT]
    have hCPar_s : mCPar.spaceOf qC ≤ 500 * (Cbase * BS) := by linarith only [hCPar_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hIE_t, _, hIE_oT⟩ := tm_pair_ts mI mE qC hI_t hI_s hE_t hE_s hInC_L_T hI_L_T hE_L_T
    have ⟨_, hIE_s, hIE_oS⟩ := tm_pair_ts mI mE qC hI_t hI_s hE_t hE_s hInC_L_S hI_L_S hE_L_S
    have ⟨hRFp_t, _, hRFp_oT⟩ := tm_pair_ts mCPar _ qC hCPar_t hCPar_s hIE_t hIE_s hInC_L_T hCompP_L hIE_oT
    have ⟨_, hRFp_s, hRFp_oS⟩ := tm_pair_ts mCPar _ qC hCPar_t hCPar_s hIE_t hIE_s hInC_L_S hCompP_L hIE_oS
    have hrawF_T : (listBitEnc natEnc rawF).length ≤ 16 * BT := by linarith only [hrawF_L, hBadW_BT]
    have hrawF_S : (listBitEnc natEnc rawF).length ≤ 16 * BS := by linarith only [hrawF_L, hBadW_BS]
    have ⟨hRF_t0, _⟩ := tm_comp_ts _ (tmStage4Companion M) qC hRFp_t hRFp_s h4c_t h4c_s hInC_L_T hRFp_oT hrawF_T
    have ⟨_, hRF_s0⟩ := tm_comp_ts _ (tmStage4Companion M) qC hRFp_t hRFp_s h4c_t h4c_s hInC_L_S hRFp_oS hrawF_S
    have hRF_t : mRawF.timeOf qC ≤ 10 ^ 8 * (Cbase * BT) := by linarith only [hRF_t0, hW_BT, hBT_C, h1_BT]
    have hRF_s : mRawF.spaceOf qC ≤ 2 * 10 ^ 5 * (Cbase * BS) := by linarith only [hRF_s0, hW_BS, hBS_C, h1_BS]
    have hOutF_T : (listBitEnc natEnc (sortDedupNat rawF)).length ≤ 16 * BT := by linarith only [hOutF_L, hBadW_BT]
    have hOutF_S : (listBitEnc natEnc (sortDedupNat rawF)).length ≤ 16 * BS := by linarith only [hOutF_L, hBadW_BS]
    have ⟨hAll_t, _⟩ := tm_comp_ts mRawF tmSortDedupNat qC hRF_t hRF_s hSD_t hSD_s hInC_L_T hrawF_T hOutF_T
    have ⟨_, hAll_s⟩ := tm_comp_ts mRawF tmSortDedupNat qC hRF_t hRF_s hSD_t hSD_s hInC_L_S hrawF_S hOutF_S
    refine ⟨?_, ?_, hOutF_L⟩
    · dsimp only [tmMultiCompanion]; rw [tmSpecCongr_timeOf]; linarith only [hAll_t, hBT_C, h1_BT]
    · dsimp only [tmMultiCompanion]; rw [tmSpecCongr_spaceOf]; linarith only [hAll_s, hBS_C, h1_BS]
  have hmulT : 10 ^ 10 * Cbase * BT = 10 ^ 10 * (Cbase * BT) := by ring
  have hmulS : 10 ^ 10 * Cbase * BS = 10 ^ 10 * (Cbase * BS) := by ring
  change (tmMultiCompanion M).timeOf (p, (ω, (s1W, pairs))) ≤ 10 ^ 10 * Cbase * BT ∧
    (tmMultiCompanion M).spaceOf (p, (ω, (s1W, pairs))) ≤ 10 ^ 10 * Cbase * BS ∧ _
  exact ⟨by omega, by omega, hComp_b.2.2⟩

attribute [local irreducible] tmMultiCompanion

end PrimeFinTM2.TM2.CompressedConvolution
