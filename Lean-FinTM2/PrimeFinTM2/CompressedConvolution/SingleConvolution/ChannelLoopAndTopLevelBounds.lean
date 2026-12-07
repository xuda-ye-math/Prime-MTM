import PrimeFinTM2.CompressedConvolution.SingleConvolution.SubMachineBounds

/-!
# Single-Pair & Multi-Pair Compressed Shifted Convolution — Channel Loop and Top-Level Bounds

Completes **Lemma 9** (`tmSingleConv_bounds`) and **Remark 4** (`tmMultiPairConv_bounds`,
`tmMultiPairConvXor_bounds`) on top of `Machine.lean` and `SubMachineBounds.lean`.
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.CompressedConvolution

attribute [local irreducible] tmComputeOmega tmStage4CompParamsOf tmStage4ChanParamsOf
  tmMultiStage1Step tmMultiStage1 tmMultiCompanion
  tmFloydTransposeTyped tmListScanMap tmListFlatten tmRange tmNatDiv tmNatEq matTransposeD


set_option maxHeartbeats 600000 in
private lemma tmMultiChannelStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)),
      MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3 →
      let cctx : MultiChanCtx := (((cp, (X, (L, x0))), omegaOfCp cp), multiStage1Fn (((cp, true), omegaOfCp cp), pairs))
      ∀ t < cpB1 cp,
        (tmMultiChannelStep M).timeOf (cctx, t) ≤ C * mcChBT M cp L W ρ1 ρ3 pairs ∧
        (tmMultiChannelStep M).spaceOf (cctx, t) ≤ C * mcBS M cp X L x0 W ρ1 ρ3 pairs ∧
        (multiChanStepFn cctx t).length ≤ cpQ cp * (L / cpW3 cp) ∧
        (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length ≤ 4 * (cpQ cp * (L / cpW3 cp)) := by
  obtain ⟨Cs123, _, hCs123⟩ := multiConv_s123_bounds M
  obtain ⟨Cpar, hCpar⟩ := tmStage4ParamsOf_bounds
  obtain ⟨Cs4h, hCs4h⟩ := tmStage4Channel_bounds M
  set Cbase := Cs123 + Cpar + Cs4h + 1
  refine ⟨10 ^ 8 * Cbase, fun cp X L x0 W ρ1 ρ3 pairs hH => ?_⟩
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
  have hS1W : (tmMultiStage1 M).timeOf (((cp, true), ω), pairs) ≤ Cbase * BT ∧
      (tmMultiStage1 M).spaceOf (((cp, true), ω), pairs) ≤ Cbase * BS ∧
      (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * ((K + 1) * (ρ3 + 1) * J * W) :=
    ⟨le_trans hS1W_raw.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.2 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))⟩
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
  set cctx : MultiChanCtx := ((p, ω), s1W)
  have hcctx_L_S : (multiChanCtxEnc cctx).length ≤ 60 * (Cbase * BS) := by
    dsimp only [multiChanCtxEnc, cctx]
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    have hS1W_S : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BS :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
    linarith only [hpL, hOmL, hS1W_S, hW_BS, hBS_C, h1_BS]
  have hcctx_L_T : (multiChanCtxEnc cctx).length ≤ 60 * (Cbase * BT) := by
    dsimp only [multiChanCtxEnc, cctx]
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    have hS1W_T : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BT :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BT)
    linarith only [hpL, hOmL, hS1W_T, hW_BT, hBT_C, h1_BT]
  -- Per-channel budget `chBT`: notice `(B1 + 1) * chBT ≤ BT`!
  set chBT := (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2)
  have hB1_chBT : (B1 + 1) * chBT ≤ BT := by
    have hrew : (B1 + 1) * chBT =
        (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
        (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
        (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) := by dsimp only [chBT]; ring
    dsimp only [BT]; omega
  have hchBT_C : chBT ≤ Cbase * chBT := Nat.le_mul_of_pos_left _ hC1
  have hW_chBT : W ≤ chBT := by dsimp only [chBT]; omega
  have h1_chBT : 1 ≤ chBT := le_trans hW_pos hW_chBT
  have hQJW_chBT : Q * J * W ≤ chBT := by
    have : Q * J * W ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [chBT]; omega
  have hQnum_chBT : Q * numW3 ≤ chBT := by
    have : Q * numW3 ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [chBT]; omega
  have hKrJW_chBT : (K + 1) * (ρ3 + 1) * J * W ≤ chBT := by
    have h1 : (K + 1) * (ρ3 + 1) * J * W ≤ (K + 1) * J * (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + chMax)) := by
      have ha : W ≤ W ^ 2 + chMax := by omega
      have hb : (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + chMax) := Nat.mul_le_mul_left _ ha
      have hc : (K + 1) * J * 1 * ((ρ3 + 1) * W) ≤ (K + 1) * J * (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + chMax)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_pos ρ1)) hb
      have hd : (K + 1) * J * 1 * ((ρ3 + 1) * W) = (K + 1) * (ρ3 + 1) * J * W := by ring
      omega
    have h2 : (K + 1) * J * (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + chMax)) ≤
        (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [chBT]; omega
  have hS1W_chBT : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * chBT :=
    le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_chBT)
  have hcctx_L_chT : (multiChanCtxEnc cctx).length ≤ 60 * (Cbase * chBT) := by
    dsimp only [multiChanCtxEnc, cctx]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    linarith only [hpL, hOmL, hS1W_chBT, hW_chBT, hchBT_C, h1_chBT]
  intro t ht
  have hStepCh : (tmMultiChannelStep M).timeOf (cctx, t) ≤ 10 ^ 8 * (Cbase * chBT) ∧
      (tmMultiChannelStep M).spaceOf (cctx, t) ≤ 10 ^ 6 * (Cbase * BS) ∧
      (multiChanStepFn cctx t).length ≤ Q * numW3 ∧
      (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length ≤ 4 * (Q * numW3) := by
    have h23 := hS23_any true t (le_of_lt ht)
    set Z_t := stage2AccumFn (cp, t) s1W
    set I_t := stage3Fn ((cp, ω), Z_t)
    have h4h := hCs4h W1 Q B2 R4 J X L x0 (1400 * W) I_t hQ hB2 hJ1 (by omega) h23.2.2.2.2.1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (le_trans hH.hW3_W (by omega)) (le_trans hH.hCap_W (by omega)) h23.2.2.2.2.2.1
    dsimp only at h4h
    have hT5600 : mulTimeBound M (4 * (1400 * W)) ≤ TmW := mulTimeBound_mono M (by omega)
    have h4h_t : (tmStage4Channel M).timeOf (stage4ChanParamsOf p, I_t) ≤ 3 * 10 ^ 6 * (Cbase * chBT) := by
      have ha : Q * (J * (B2 * (R4 + 1) + R4 + 1400 * W) + B2 * ((natEnc B2).length + 1) +
          numW3 + 1) ≤
          1400 * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out)) := by
        have h1 : J * (B2 * (R4 + 1) + R4 + 1400 * W) ≤ 1400 * (J * (B2 * (R4 + 1) + R4 + W)) := by
          calc _ ≤ J * (1400 * (B2 * (R4 + 1) + R4 + W)) := Nat.mul_le_mul_left J (by omega)
            _ = 1400 * (J * (B2 * (R4 + 1) + R4 + W)) := by ring
        have h2 : numW3 + 1 ≤ (numW3 + 1) * L_out :=
          Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega)
        have h3 : J * (B2 * (R4 + 1) + R4 + 1400 * W) + B2 * ((natEnc B2).length + 1) +
            numW3 + 1 ≤
            1400 * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) := by omega
        calc _ ≤ Q * (1400 * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out)) :=
              Nat.mul_le_mul_left Q h3
          _ = 1400 * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out)) := by ring
      have hb : (Q * J * (1400 * W) + Q * numW3 + Q * mulTimeBound M (4 * (1400 * W))) *
          ((natEnc Q).length + 2) ≤
          1400 * ((Q * J * W + Q * numW3 + Q * TmW) * L_out) := by
        have h1 : Q * J * (1400 * W) + Q * numW3 + Q * mulTimeBound M (4 * (1400 * W)) ≤
            1400 * (Q * J * W + Q * numW3 + Q * TmW) := by
          have : Q * J * (1400 * W) = 1400 * (Q * J * W) := by ring
          have : Q * mulTimeBound M (4 * (1400 * W)) ≤ Q * TmW := Nat.mul_le_mul_left Q hT5600
          omega
        have h2 : (natEnc Q).length + 2 ≤ L_out := by dsimp only [L_out]; omega
        calc _ ≤ 1400 * (Q * J * W + Q * numW3 + Q * TmW) * L_out := Nat.mul_le_mul h1 h2
          _ = 1400 * ((Q * J * W + Q * numW3 + Q * TmW) * L_out) := by ring
      have hc : (1400 * W) ^ 2 = 1960000 * W ^ 2 := by ring
      have htot : Q * (J * (B2 * (R4 + 1) + R4 + 1400 * W) + B2 * ((natEnc B2).length + 1) +
            numW3 + 1) +
          (Q * J * (1400 * W) + Q * numW3 + Q * mulTimeBound M (4 * (1400 * W))) *
            ((natEnc Q).length + 2) + (1400 * W) ^ 2 ≤ 3 * 10 ^ 6 * chBT := by
        dsimp only [chBT]; omega
      have hmul := Nat.mul_le_mul (show Cs4h ≤ Cbase by dsimp only [Cbase]; omega) htot
      have hrew : Cbase * (3 * 10 ^ 6 * chBT) = 3 * 10 ^ 6 * (Cbase * chBT) := by ring
      exact le_trans h4h.1 (hrew ▸ hmul)
    have h4h_s : (tmStage4Channel M).spaceOf (stage4ChanParamsOf p, I_t) ≤ 2000 * (Cbase * BS) := by
      have hsp : mulTimeBound M (4 * (1400 * W)) * maxPushCount M.tm ≤ SmAll :=
        Nat.mul_le_mul_right _ (le_trans hT5600 (by omega))
      have h1 : Q * J * (1400 * W) = 1400 * (Q * J * W) := by ring
      have hJB2_BS : J * B2 ≤ BS := by dsimp only [BS]; omega
      have hQnum_BS : Q * numW3 ≤ BS := by dsimp only [BS]; omega
      have hR4_BS : R4 ≤ BS := by dsimp only [BS]; omega
      have hSm_BS : SmAll ≤ BS := by dsimp only [BS]; omega
      have htot : Q * J * (1400 * W) + J * B2 + Q * numW3 + R4 +
          mulTimeBound M (4 * (1400 * W)) * maxPushCount M.tm ≤ 2000 * BS := by
        linarith only [h1, hBS_W_QJW, hJB2_BS, hQnum_BS, hR4_BS, hsp, hSm_BS]
      have hmul := Nat.mul_le_mul (show Cs4h ≤ Cbase by dsimp only [Cbase]; omega) htot
      have hrew : Cbase * (2000 * BS) = 2000 * (Cbase * BS) := by ring
      exact le_trans h4h.2 (hrew ▸ hmul)
    -- Length of `multiChanStepFn cctx t`:
    have hout_len : (multiChanStepFn cctx t).length ≤ Q * numW3 := by
      unfold multiChanStepFn stage4ChannelFn; dsimp only [cctx, p]
      split_ifs
      · simp
      · rw [matTransposeD_length]
        dsimp only [stage4ChanBuildCtxFn, stage4ChanParamsOf, Q, numW3, cpW3]
        exact le_of_eq (mul_comm _ _)
    have hout_L : (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length ≤ 4 * (Q * numW3) := by
      rw [listBitEnc_boolBitEnc_length]; omega
    -- Flat combinator chain for `tmMultiChannelStep M`:
    have htL : (natEnc t).length ≤ W := le_trans (natEnc_length_mono (le_of_lt ht)) (by omega)
    have hInS_T : (pairBitEnc multiChanCtxEnc natEnc (cctx, t)).length ≤ 130 * (Cbase * chBT) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hcctx_L_chT, htL, hW_chBT, hchBT_C, h1_chBT]
    have hInS_S : (pairBitEnc multiChanCtxEnc natEnc (cctx, t)).length ≤ 130 * (Cbase * BS) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hcctx_L_S, htL, hW_BS, hBS_C, h1_BS]
    let mCtx := TM2Spec.fst multiChanCtxEnc natEnc
    let mT := TM2Spec.snd multiChanCtxEnc natEnc
    let mPOm := TM2Spec.comp mCtx (TM2Spec.fst (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc))
    let mS1W := TM2Spec.comp mCtx (TM2Spec.snd (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc))
    let mP := TM2Spec.comp mPOm (TM2Spec.fst multiConvParamsEnc fxComplexEnc)
    let mOm := TM2Spec.comp mPOm (TM2Spec.snd multiConvParamsEnc fxComplexEnc)
    let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
    let mZ := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mT) mS1W) (tmConvStage2Accum M)
    let mI := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mCp mOm) mZ) (tmConvStage3 M)
    let mChPar := TM2Spec.comp mP tmStage4ChanParamsOf
    let mOut := TM2Spec.comp (TM2Spec.pair mChPar mI) (tmStage4Channel M)
    have hPOmL : (pairBitEnc multiConvParamsEnc fxComplexEnc (p, ω)).length ≤ 25 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hp2L : (pairBitEnc natEnc nat2Enc p.2).length ≤ 6 * W := by change (pairBitEnc natEnc nat2Enc (X, (L, x0))).length ≤ 6 * W; simp only [nat2Enc, pairBitEnc_length]; omega
    have hS1W_S : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BS :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
    have ⟨hCx_t, _⟩ := tm_fst_ts _ _ (cctx, t) hcctx_L_chT htL
    have ⟨_, hCx_s⟩ := tm_fst_ts _ _ (cctx, t) hcctx_L_S htL
    have ⟨hT_t, _⟩ := tm_snd_ts _ _ (cctx, t) hcctx_L_chT htL
    have ⟨_, hT_s⟩ := tm_snd_ts _ _ (cctx, t) hcctx_L_S htL
    have ⟨hPOmf_t, _⟩ := tm_fst_ts _ _ cctx hPOmL hS1W_chBT
    have ⟨_, hPOmf_s⟩ := tm_fst_ts _ _ cctx hPOmL hS1W_S
    have ⟨hS1Wf_t, _⟩ := tm_snd_ts _ _ cctx hPOmL hS1W_chBT
    have ⟨_, hS1Wf_s⟩ := tm_snd_ts _ _ cctx hPOmL hS1W_S
    have ⟨hPOm_t0, _⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) (cctx, t) hCx_t hCx_s hPOmf_t hPOmf_s hInS_T hcctx_L_chT hPOmL
    have ⟨_, hPOm_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) (cctx, t) hCx_t hCx_s hPOmf_t hPOmf_s hInS_S hcctx_L_S hPOmL
    have ⟨hS1W_t0, _⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) (cctx, t) hCx_t hCx_s hS1Wf_t hS1Wf_s hInS_T hcctx_L_chT hS1W_chBT
    have ⟨_, hS1W_s0⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) (cctx, t) hCx_t hCx_s hS1Wf_t hS1Wf_s hInS_S hcctx_L_S hS1W_S
    have hPOm_t : mPOm.timeOf (cctx, t) ≤ 4000 * (Cbase * chBT) := by linarith only [hPOm_t0, hW_chBT, hchBT_C, h1_chBT]
    have hPOm_s : mPOm.spaceOf (cctx, t) ≤ 1000 * (Cbase * BS) := by linarith only [hPOm_s0, hW_BS, hBS_C, h1_BS]
    have hS1W_t : mS1W.timeOf (cctx, t) ≤ 4000 * (Cbase * chBT) := by linarith only [hS1W_t0, hW_chBT, hchBT_C, h1_chBT]
    have hS1W_s : mS1W.spaceOf (cctx, t) ≤ 1000 * (Cbase * BS) := by linarith only [hS1W_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hPf_t, hPf_s⟩ := tm_fst_ts multiConvParamsEnc fxComplexEnc (p, ω) hpL hOmL
    have ⟨hOmf_t, hOmf_s⟩ := tm_snd_ts multiConvParamsEnc fxComplexEnc (p, ω) hpL hOmL
    have ⟨hP_t0, _⟩ := tm_comp_ts mPOm (TM2Spec.fst _ _) (cctx, t) hPOm_t hPOm_s hPf_t hPf_s hInS_T hPOmL hpL
    have ⟨_, hP_s0⟩ := tm_comp_ts mPOm (TM2Spec.fst _ _) (cctx, t) hPOm_t hPOm_s hPf_t hPf_s hInS_S hPOmL hpL
    have ⟨hOm_t0, _⟩ := tm_comp_ts mPOm (TM2Spec.snd _ _) (cctx, t) hPOm_t hPOm_s hOmf_t hOmf_s hInS_T hPOmL hOmL
    have ⟨_, hOm_s0⟩ := tm_comp_ts mPOm (TM2Spec.snd _ _) (cctx, t) hPOm_t hPOm_s hOmf_t hOmf_s hInS_S hPOmL hOmL
    have hP_t : mP.timeOf (cctx, t) ≤ 10000 * (Cbase * chBT) := by linarith only [hP_t0, hW_chBT, hchBT_C, h1_chBT]
    have hP_s : mP.spaceOf (cctx, t) ≤ 2000 * (Cbase * BS) := by linarith only [hP_s0, hW_BS, hBS_C, h1_BS]
    have hOm_t : mOm.timeOf (cctx, t) ≤ 10000 * (Cbase * chBT) := by linarith only [hOm_t0, hW_chBT, hchBT_C, h1_chBT]
    have hOm_s : mOm.spaceOf (cctx, t) ≤ 2000 * (Cbase * BS) := by linarith only [hOm_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc (pairBitEnc natEnc nat2Enc) p hcpL hp2L
    have ⟨hCp_t0, _⟩ := tm_comp_ts mP (TM2Spec.fst _ _) (cctx, t) hP_t hP_s hCpf_t hCpf_s hInS_T hpL hcpL
    have ⟨_, hCp_s0⟩ := tm_comp_ts mP (TM2Spec.fst _ _) (cctx, t) hP_t hP_s hCpf_t hCpf_s hInS_S hpL hcpL
    have hCp_t : mCp.timeOf (cctx, t) ≤ 25000 * (Cbase * chBT) := by linarith only [hCp_t0, hW_chBT, hchBT_C, h1_chBT]
    have hCp_s : mCp.spaceOf (cctx, t) ≤ 4000 * (Cbase * BS) := by linarith only [hCp_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hCT_t, _, hCT_o⟩ := tm_pair_ts mCp mT (cctx, t) hCp_t hCp_s hT_t hT_s hInS_T hcpL htL
    have ⟨_, hCT_s, _⟩ := tm_pair_ts mCp mT (cctx, t) hCp_t hCp_s hT_t hT_s hInS_S hcpL htL
    have ⟨hZp_t, _, hZp_oT⟩ := tm_pair_ts _ mS1W (cctx, t) hCT_t hCT_s hS1W_t hS1W_s hInS_T hCT_o hS1W_chBT
    have ⟨_, hZp_s, hZp_oS⟩ := tm_pair_ts _ mS1W (cctx, t) hCT_t hCT_s hS1W_t hS1W_s hInS_S hCT_o hS1W_S
    have h2_t' : (tmConvStage2Accum M).timeOf ((cp, t), s1W) ≤ 10 ^ 5 * (Cbase * chBT) := by
      have h1 : (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) ≤ chBT := by dsimp only [chBT]; omega
      have h2 := Nat.mul_le_mul_left (10 ^ 5 * Cbase) h1; linarith only [h23.1, h2]
    have hZ_L_T : (listBitEnc (listBitEnc fxComplexEnc) Z_t).length ≤ 1400 * chBT := by linarith only [h23.2.2.2.2.2.2.1, hQJW_chBT]
    have hZ_L_S : (listBitEnc (listBitEnc fxComplexEnc) Z_t).length ≤ 1400 * BS := by linarith only [h23.2.2.2.2.2.2.1, hBS_W_QJW]
    have ⟨hZ_t0, _⟩ := tm_comp_ts _ (tmConvStage2Accum M) (cctx, t) hZp_t hZp_s h2_t' h23.2.1 hInS_T hZp_oT hZ_L_T
    have ⟨_, hZ_s0⟩ := tm_comp_ts _ (tmConvStage2Accum M) (cctx, t) hZp_t hZp_s h2_t' h23.2.1 hInS_S hZp_oS hZ_L_S
    have hZ_t : mZ.timeOf (cctx, t) ≤ 6 * 10 ^ 5 * (Cbase * chBT) := by linarith only [hZ_t0, hW_chBT, hchBT_C, h1_chBT]
    have hZ_s : mZ.spaceOf (cctx, t) ≤ 2 * 10 ^ 4 * (Cbase * BS) := by linarith only [hZ_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hCO_t, _, hCO_o⟩ := tm_pair_ts mCp mOm (cctx, t) hCp_t hCp_s hOm_t hOm_s hInS_T hcpL hOmL
    have ⟨_, hCO_s, _⟩ := tm_pair_ts mCp mOm (cctx, t) hCp_t hCp_s hOm_t hOm_s hInS_S hcpL hOmL
    have ⟨hIp_t, _, hIp_oT⟩ := tm_pair_ts _ mZ (cctx, t) hCO_t hCO_s hZ_t hZ_s hInS_T hCO_o hZ_L_T
    have ⟨_, hIp_s, hIp_oS⟩ := tm_pair_ts _ mZ (cctx, t) hCO_t hCO_s hZ_t hZ_s hInS_S hCO_o hZ_L_S
    have h3_t' : (tmConvStage3 M).timeOf ((cp, ω), Z_t) ≤ 100 * (Cbase * chBT) := by
      have h1 : Q * (TmS1 + J * (TmW + W) * L_QJ) ≤ chBT := by dsimp only [chBT]; omega
      have h2 := Nat.mul_le_mul_left (100 * Cbase) h1; linarith only [h23.2.2.1, h2]
    have hI_L_T : (listBitEnc natEnc I_t).length ≤ 6000 * chBT := by linarith only [h23.2.2.2.2.2.2.2, hQJW_chBT]
    have hI_L_S : (listBitEnc natEnc I_t).length ≤ 6000 * BS := by linarith only [h23.2.2.2.2.2.2.2, hBS_W_QJW]
    have ⟨hI_t0, _⟩ := tm_comp_ts _ (tmConvStage3 M) (cctx, t) hIp_t hIp_s h3_t' h23.2.2.2.1 hInS_T hIp_oT hI_L_T
    have ⟨_, hI_s0⟩ := tm_comp_ts _ (tmConvStage3 M) (cctx, t) hIp_t hIp_s h3_t' h23.2.2.2.1 hInS_S hIp_oS hI_L_S
    have hI_t : mI.timeOf (cctx, t) ≤ 4 * 10 ^ 6 * (Cbase * chBT) := by linarith only [hI_t0, hW_chBT, hchBT_C, h1_chBT]
    have hI_s : mI.spaceOf (cctx, t) ≤ 8 * 10 ^ 4 * (Cbase * BS) := by linarith only [hI_s0, hW_BS, hBS_C, h1_BS]
    have hChP_t0 : tmStage4ChanParamsOf.timeOf p ≤ Cbase * chBT :=
      le_trans hParB.2.2.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) hW_chBT)
    have hChP_s0 : tmStage4ChanParamsOf.spaceOf p ≤ Cbase * BS :=
      le_trans hParB.2.2.2 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) hW_BS)
    have ⟨hChP_t1, _⟩ := tm_comp_ts mP tmStage4ChanParamsOf (cctx, t) hP_t hP_s hChP_t0 hChP_s0 hInS_T hpL hChanP_L
    have ⟨_, hChP_s1⟩ := tm_comp_ts mP tmStage4ChanParamsOf (cctx, t) hP_t hP_s hChP_t0 hChP_s0 hInS_S hpL hChanP_L
    have hChP_t : mChPar.timeOf (cctx, t) ≤ 3 * 10 ^ 4 * (Cbase * chBT) := by linarith only [hChP_t1, hW_chBT, hchBT_C, h1_chBT]
    have hChP_s : mChPar.spaceOf (cctx, t) ≤ 5000 * (Cbase * BS) := by linarith only [hChP_s1, hW_BS, hBS_C, h1_BS]
    have ⟨hOp_t, _, hOp_oT⟩ := tm_pair_ts mChPar mI (cctx, t) hChP_t hChP_s hI_t hI_s hInS_T hChanP_L hI_L_T
    have ⟨_, hOp_s, hOp_oS⟩ := tm_pair_ts mChPar mI (cctx, t) hChP_t hChP_s hI_t hI_s hInS_S hChanP_L hI_L_S
    have hout_L_T : (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length ≤ 4 * chBT := by linarith only [hout_L, hQnum_chBT]
    have hout_L_S : (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length ≤ 4 * BS := by
      have : Q * numW3 ≤ BS := by dsimp only [BS]; omega
      linarith only [hout_L, this]
    have ⟨hOut_t0, _⟩ := tm_comp_ts _ (tmStage4Channel M) (cctx, t) hOp_t hOp_s h4h_t h4h_s hInS_T hOp_oT hout_L_T
    have ⟨_, hOut_s0⟩ := tm_comp_ts _ (tmStage4Channel M) (cctx, t) hOp_t hOp_s h4h_t h4h_s hInS_S hOp_oS hout_L_S
    have hOut_t : mOut.timeOf (cctx, t) ≤ 4 * 10 ^ 7 * (Cbase * chBT) := by linarith only [hOut_t0, hW_chBT, hchBT_C, h1_chBT]
    have hOut_s : mOut.spaceOf (cctx, t) ≤ 4 * 10 ^ 5 * (Cbase * BS) := by linarith only [hOut_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hAll_t, _⟩ := tm_pair_ts mCtx mOut (cctx, t) hCx_t hCx_s hOut_t hOut_s hInS_T hcctx_L_chT hout_L_T
    have ⟨_, hAll_s, _⟩ := tm_pair_ts mCtx mOut (cctx, t) hCx_t hCx_s hOut_t hOut_s hInS_S hcctx_L_S hout_L_S
    refine ⟨?_, ?_, hout_len, hout_L⟩
    · dsimp only [tmMultiChannelStep]; rw [tmSpecCongr_timeOf]; linarith only [hAll_t, hW_chBT, hchBT_C, h1_chBT]
    · dsimp only [tmMultiChannelStep]; rw [tmSpecCongr_spaceOf]; linarith only [hAll_s, hW_BS, hBS_C, h1_BS]
  have hmulT : 10 ^ 8 * Cbase * chBT = 10 ^ 8 * (Cbase * chBT) := by ring
  have hmulS : 10 ^ 8 * Cbase * BS = 10 ^ 8 * (Cbase * BS) := by ring
  change (tmMultiChannelStep M).timeOf (cctx, t) ≤ 10 ^ 8 * Cbase * chBT ∧
    (tmMultiChannelStep M).spaceOf (cctx, t) ≤ 10 ^ 8 * Cbase * BS ∧ _
  exact ⟨by omega, by omega, hStepCh.2.2⟩

attribute [local irreducible] tmMultiChannelStep

set_option maxHeartbeats 1200000 in
private lemma tmMultiSyndromeTape_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)),
      MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3 →
      let cctx : MultiChanCtx := (((cp, (X, (L, x0))), omegaOfCp cp), multiStage1Fn (((cp, true), omegaOfCp cp), pairs))
      (tmMultiSyndromeTape M).timeOf cctx ≤ C * mcBT M cp X L x0 W ρ1 ρ3 pairs ∧
      (tmMultiSyndromeTape M).spaceOf cctx ≤ C * mcBS M cp X L x0 W ρ1 ρ3 pairs ∧
      (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 4 * (cpB1 cp * (L / cpW1 cp)) + 4 := by
  obtain ⟨Cs123, _, hCs123⟩ := multiConv_s123_bounds M
  obtain ⟨Cch, hCch⟩ := tmMultiChannelStep_bounds M
  obtain ⟨Cw1, hCw1⟩ := isLinM_tmCpW1
  obtain ⟨Cb1, hCb1⟩ := isLinM_tmCpB1
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten boolBitEnc
  obtain ⟨Ctr, hCtr⟩ := hasTSOOn_tmFloydTransposeTyped boolBitEnc false M
  set Cbase := Cs123 + Cch + Cw1 + Cb1 + Crng + Cdiv + Cfl + Ctr + 1
  refine ⟨2 * 10 ^ 11 * Cbase, fun cp X L x0 W ρ1 ρ3 pairs hH => ?_⟩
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
  have hS1W : (tmMultiStage1 M).timeOf (((cp, true), ω), pairs) ≤ Cbase * BT ∧
      (tmMultiStage1 M).spaceOf (((cp, true), ω), pairs) ≤ Cbase * BS ∧
      (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * ((K + 1) * (ρ3 + 1) * J * W) :=
    ⟨le_trans hS1W_raw.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.2 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))⟩
  set cctx : MultiChanCtx := ((p, ω), s1W)
  have hcctx_L_S : (multiChanCtxEnc cctx).length ≤ 60 * (Cbase * BS) := by
    dsimp only [multiChanCtxEnc, cctx]
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    have hS1W_S : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BS :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
    linarith only [hpL, hOmL, hS1W_S, hW_BS, hBS_C, h1_BS]
  have hcctx_L_T : (multiChanCtxEnc cctx).length ≤ 60 * (Cbase * BT) := by
    dsimp only [multiChanCtxEnc, cctx]
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    have hS1W_T : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BT :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BT)
    linarith only [hpL, hOmL, hS1W_T, hW_BT, hBT_C, h1_BT]
  -- Per-channel budget `chBT`: notice `(B1 + 1) * chBT ≤ BT`!
  set chBT := (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2)
  have hB1_chBT : (B1 + 1) * chBT ≤ BT := by
    have hrew : (B1 + 1) * chBT =
        (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
        (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
        (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) := by dsimp only [chBT]; ring
    dsimp only [BT]; omega
  have hchBT_C : chBT ≤ Cbase * chBT := Nat.le_mul_of_pos_left _ hC1
  have hW_chBT : W ≤ chBT := by dsimp only [chBT]; omega
  have h1_chBT : 1 ≤ chBT := le_trans hW_pos hW_chBT
  have hQJW_chBT : Q * J * W ≤ chBT := by
    have : Q * J * W ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [chBT]; omega
  have hQnum_chBT : Q * numW3 ≤ chBT := by
    have : Q * numW3 ≤ (Q * J * W + Q * numW3 + Q * TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [chBT]; omega
  have hKrJW_chBT : (K + 1) * (ρ3 + 1) * J * W ≤ chBT := by
    have h1 : (K + 1) * (ρ3 + 1) * J * W ≤ (K + 1) * J * (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + chMax)) := by
      have ha : W ≤ W ^ 2 + chMax := by omega
      have hb : (ρ3 + 1) * W ≤ (ρ3 + 1) * (W ^ 2 + chMax) := Nat.mul_le_mul_left _ ha
      have hc : (K + 1) * J * 1 * ((ρ3 + 1) * W) ≤ (K + 1) * J * (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + chMax)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_pos ρ1)) hb
      have hd : (K + 1) * J * 1 * ((ρ3 + 1) * W) = (K + 1) * (ρ3 + 1) * J * W := by ring
      omega
    have h2 : (K + 1) * J * (ρ1 + 1) * ((ρ3 + 1) * (W ^ 2 + chMax)) ≤
        (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [chBT]; omega
  have hS1W_chBT : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * chBT :=
    le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_chBT)
  have hcctx_L_chT : (multiChanCtxEnc cctx).length ≤ 60 * (Cbase * chBT) := by
    dsimp only [multiChanCtxEnc, cctx]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    linarith only [hpL, hOmL, hS1W_chBT, hW_chBT, hchBT_C, h1_chBT]
  have hStepCh : ∀ t < B1,
      (tmMultiChannelStep M).timeOf (cctx, t) ≤ 10 ^ 8 * (Cbase * chBT) ∧
      (tmMultiChannelStep M).spaceOf (cctx, t) ≤ 10 ^ 6 * (Cbase * BS) ∧
      (multiChanStepFn cctx t).length ≤ Q * numW3 ∧
      (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length ≤ 4 * (Q * numW3) := fun t ht => by
    have h := hCch cp X L x0 W ρ1 ρ3 pairs hH t ht
    change (tmMultiChannelStep M).timeOf (cctx, t) ≤ Cch * chBT ∧
      (tmMultiChannelStep M).spaceOf (cctx, t) ≤ Cch * BS ∧ _ at h
    have h1 : Cch * chBT ≤ Cbase * chBT := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h2 : Cch * BS ≤ Cbase * BS := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    exact ⟨by linarith only [h.1, h1], by linarith only [h.2.1, h2], h.2.2⟩
  have hQnum_eq_numW1 : Q * numW3 = numW1 := by
    rcases hH.hW3L with ⟨k, hk⟩
    have hW3pos : 0 < cpW3 cp := by dsimp only [cpW3]; exact Nat.mul_pos hQ hW1
    have hnum3 : numW3 = k := by
      dsimp only [numW3]; rw [hk, Nat.mul_div_cancel_left k hW3pos]
    have hnum1 : numW1 = Q * k := by
      dsimp only [numW1]; rw [hk]
      have h1 : cpW3 cp * k = W1 * (Q * k) := by dsimp only [cpW3]; ring
      rw [h1, Nat.mul_div_cancel_left (Q * k) hW1]
    rw [hnum3, hnum1]
  have hQnum_le_numW1 : Q * numW3 ≤ numW1 := le_of_eq hQnum_eq_numW1
  have hSyn_b : (tmMultiSyndromeTape M).timeOf cctx ≤ 2 * 10 ^ 11 * (Cbase * BT) ∧
      (tmMultiSyndromeTape M).spaceOf cctx ≤ 10 ^ 8 * (Cbase * BS) ∧
      (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 4 * (B1 * numW1) + 4 := by
    set rows := listScanMap (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) cctx (List.range B1)
    have hScanCh : ∀ (ts : List ℕ), (∀ t ∈ ts, t < B1) →
        listScanTime (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2))
          (fun p => 2 * (tmMultiChannelStep M).timeOf p +
            6 * (multiChanCtxEnc p.1).length + 8 * (natEnc p.2).length +
            18 * (multiChanCtxEnc p.1).length + 6 * (listBitEnc boolBitEnc (multiChanStepFn p.1 p.2)).length + 52)
          cctx ts ≤ ts.length * (3 * 10 ^ 8 * (Cbase * chBT)) ∧
        listScanSpace (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2))
          (fun p => (tmMultiChannelStep M).spaceOf p +
            4 * (multiChanCtxEnc p.1).length + 2 * (natEnc p.2).length +
            4 * (multiChanCtxEnc p.1).length + 2 * (listBitEnc boolBitEnc (multiChanStepFn p.1 p.2)).length + 12)
          cctx ts ≤ 2 * 10 ^ 6 * (Cbase * BS) ∧
        (listBitEnc (listBitEnc boolBitEnc) (listScanMap (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) cctx ts)).length ≤
          ts.length * (8 * numW1 + 2) ∧
        (listScanMap (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) cctx ts).flatten.length ≤
          ts.length * numW1 := by
      intro ts; induction ts with
      | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
      | cons t rest ih =>
        intro hts
        have ht := hts t List.mem_cons_self
        have hst := hStepCh t ht
        have hrec := ih (fun x hx => hts x (List.mem_cons_of_mem t hx))
        have htL : (natEnc t).length ≤ W := le_trans (natEnc_length_mono (le_of_lt ht)) (by omega)
        have hcons : (listBitEnc (listBitEnc boolBitEnc) (multiChanStepFn cctx t ::
            listScanMap (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) cctx rest)).length =
            2 * (listBitEnc boolBitEnc (multiChanStepFn cctx t)).length + 2 +
              (listBitEnc (listBitEnc boolBitEnc) (listScanMap (fun q : MultiChanCtx × ℕ => (q.1, multiChanStepFn q.1 q.2)) cctx rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        simp only [listScanTime, listScanSpace, listScanMap, List.flatten_cons, List.length_append, List.length_cons]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 : (rest.length + 1) * (3 * 10 ^ 8 * (Cbase * chBT)) =
              3 * 10 ^ 8 * (Cbase * chBT) + rest.length * (3 * 10 ^ 8 * (Cbase * chBT)) := by ring
          linarith only [hst.1, hrec.1, h1, hcctx_L_chT, htL, hst.2.2.2, hQnum_chBT, hW_chBT, hchBT_C, h1_chBT]
        · refine max_le ?_ hrec.2.1
          have hQnum_BS : Q * numW3 ≤ BS := by dsimp only [BS]; omega
          linarith only [hst.2.1, hcctx_L_S, htL, hst.2.2.2, hQnum_BS, hW_BS, hBS_C, h1_BS]
        · rw [hcons]
          have h1 : (rest.length + 1) * (8 * numW1 + 2) = (8 * numW1 + 2) + rest.length * (8 * numW1 + 2) := by ring
          linarith only [hst.2.2.2, hQnum_le_numW1, hrec.2.2.1, h1]
        · have h1 : (rest.length + 1) * numW1 = numW1 + rest.length * numW1 := by ring
          linarith only [hst.2.2.1, hQnum_le_numW1, hrec.2.2.2, h1]
    have hSC := hScanCh (List.range B1) (fun t ht => List.mem_range.mp ht)
    rw [List.length_range] at hSC
    have hB1W_BT : B1 * W ≤ BT := by
      have h1 : B1 * W ≤ (B1 + 1) * W ^ 2 := by nlinarith only [hW_sq]
      have h2 : (B1 + 1) * W ^ 2 ≤ (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) := Nat.mul_le_mul_left _ (by omega)
      dsimp only [BT]; omega
    have hB1_BT : B1 ≤ BT := le_trans (Nat.le_mul_of_pos_right B1 hW_pos) hB1W_BT
    have hB1_BS : B1 * ((natEnc B1).length + 1) ≤ BS := by dsimp only [BS]; omega
    have hB1_le_BS : B1 ≤ BS := le_trans (Nat.le_mul_of_pos_right B1 (Nat.succ_pos _)) hB1_BS
    have hB1L : (natEnc B1).length ≤ W := by omega
    have hW1L : (natEnc W1).length ≤ W := by omega
    have hCw1_C : Cw1 ≤ Cbase := by dsimp only [Cbase]; omega
    have hCb1_C : Cb1 ≤ Cbase := by dsimp only [Cbase]; omega
    have hCdiv_C : Cdiv ≤ Cbase := by dsimp only [Cbase]; omega
    have hCrng_C : Crng ≤ Cbase := by dsimp only [Cbase]; omega
    have hCfl_C : Cfl ≤ Cbase := by dsimp only [Cbase]; omega
    have hCtr_C : Ctr ≤ Cbase := by dsimp only [Cbase]; omega
    have hW2_BT : W ^ 2 ≤ BT := by
      have h1 : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left (W ^ 2) (Nat.succ_pos (cpS cp))
      dsimp only [BT]; omega
    have hLout_W : W * L_out ≤ BT := by
      have h1 : L_out ≤ 5 * W := by dsimp only [L_out]; omega
      have h2 : W * L_out ≤ 5 * W ^ 2 := by nlinarith only [h1]
      have h5 : (B1 + 1) * W ^ 2 ≤ (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) := Nat.mul_le_mul_left _ (by omega)
      have h6 : 2 * W ^ 2 ≤ (B1 + 1) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h7 : 3 * W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.mul_le_mul_right _ (by omega)
      dsimp only [BT]; omega
    have hBNL_BT : (B1 * numW1) * L_out ≤ BT := by
      have : (B1 * numW1) * L_out ≤ (B1 * numW1 + TmW) * L_out := Nat.mul_le_mul_right _ (by omega)
      dsimp only [BT]; omega
    have hTmW_BT : TmW ≤ BT := by
      have h1 : TmW ≤ (B1 * numW1 + TmW) * L_out :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
      dsimp only [BT]; omega
    have hB1_ne : decide (B1 = 0) = false := decide_eq_false (by omega)
    have hPOmL : (pairBitEnc multiConvParamsEnc fxComplexEnc (p, ω)).length ≤ 25 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hp2L : (pairBitEnc natEnc nat2Enc p.2).length ≤ 6 * W := by
      change (pairBitEnc natEnc nat2Enc (X, (L, x0))).length ≤ 6 * W
      simp only [nat2Enc, pairBitEnc_length]; omega
    have hp22L : (nat2Enc p.2.2).length ≤ 4 * W := by
      change (nat2Enc (L, x0)).length ≤ 4 * W
      simp only [nat2Enc, pairBitEnc_length]; omega
    have hW1b := hCw1 cp trivial; dsimp only at hW1b
    have hB1b := hCb1 cp trivial; dsimp only at hB1b
    have hW1f_t : tmCpW1.timeOf cp ≤ 2 * (Cbase * BT) := by
      have h1 : Cw1 * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * BT) := Nat.mul_le_mul hCw1_C (by linarith only [hcpL, hW_BT, h1_BT])
      have h2 : Cbase * (2 * BT) = 2 * (Cbase * BT) := by ring
      exact le_trans hW1b.1 (h2 ▸ h1)
    have hW1f_s : tmCpW1.spaceOf cp ≤ 2 * (Cbase * BS) := by
      have h1 : Cw1 * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * BS) := Nat.mul_le_mul hCw1_C (by linarith only [hcpL, hW_BS, h1_BS])
      have h2 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
      exact le_trans hW1b.2.1 (h2 ▸ h1)
    have hB1f_t : tmCpB1.timeOf cp ≤ 2 * (Cbase * BT) := by
      have h1 : Cb1 * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * BT) := Nat.mul_le_mul hCb1_C (by linarith only [hcpL, hW_BT, h1_BT])
      have h2 : Cbase * (2 * BT) = 2 * (Cbase * BT) := by ring
      exact le_trans hB1b.1 (h2 ▸ h1)
    have hB1f_s : tmCpB1.spaceOf cp ≤ 2 * (Cbase * BS) := by
      have h1 : Cb1 * ((convParamsEnc cp).length + 1) ≤ Cbase * (2 * BS) := Nat.mul_le_mul hCb1_C (by linarith only [hcpL, hW_BS, h1_BS])
      have h2 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
      exact le_trans hB1b.2.1 (h2 ▸ h1)
    have hdiv := hCdiv (L, W1) trivial; dsimp only at hdiv
    have hdiv_t : tmNatDiv.timeOf (L, W1) ≤ 9 * (Cbase * BT) := by
      have h1 : ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
      have h3 : Cdiv * (9 * W ^ 2) ≤ Cbase * (9 * BT) := Nat.mul_le_mul hCdiv_C (by linarith only [hW2_BT])
      have h4 : Cbase * (9 * BT) = 9 * (Cbase * BT) := by ring
      exact le_trans hdiv.1 (le_trans (Nat.mul_le_mul_left Cdiv (h2 ▸ h1)) (h4 ▸ h3))
    have hdiv_s : tmNatDiv.spaceOf (L, W1) ≤ 3 * (Cbase * BS) := by
      have h1 : (natEnc L).length + (natEnc W1).length + 1 ≤ 3 * BS := by linarith only [hLL, hW1L, hW_BS, hW_pos]
      have h2 : Cdiv * (3 * BS) ≤ Cbase * (3 * BS) := Nat.mul_le_mul_right _ hCdiv_C
      have h3 : Cbase * (3 * BS) = 3 * (Cbase * BS) := by ring
      exact le_trans hdiv.2.1 (le_trans (Nat.mul_le_mul_left Cdiv h1) (h3 ▸ h2))
    have hlogB1 : min (Nat.log 2 B1) (Nat.log 2 numW1) + 2 ≤ L_out := by
      have h1 : Nat.log 2 B1 ≤ (natEnc B1).length := by rw [natEnc_length]; exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self B1))
      have h2 : min (Nat.log 2 B1) (Nat.log 2 numW1) ≤ Nat.log 2 B1 := Nat.min_le_left _ _
      dsimp only [L_out]; omega
    have hTmBN : mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) ≤ TmW :=
      mulTimeBound_mono M (by omega)
    have hSmBN : mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) * maxPushCount M.tm ≤ BS := by
      have h1 : mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) * maxPushCount M.tm ≤ TmW * maxPushCount M.tm :=
        Nat.mul_le_mul_right _ hTmBN
      have h2 : TmW * maxPushCount M.tm ≤ SmAll := Nat.mul_le_mul_right _ (by omega)
      dsimp only [BS]; omega
    have hB1_rng_T : (B1 + 1) * ((natEnc B1).length + 1) ≤ 4 * BT := by
      have h1 : (B1 + 1) * ((natEnc B1).length + 1) ≤ (2 * B1) * (2 * W) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (2 * B1) * (2 * W) = 4 * (B1 * W) := by ring
      linarith only [h1, h2, hB1W_BT]
    have hB1_rng_S : (B1 + 1) * ((natEnc B1).length + 1) ≤ 2 * BS := by
      have h1 : (B1 + 1) * ((natEnc B1).length + 1) ≤ (2 * B1) * ((natEnc B1).length + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * B1) * ((natEnc B1).length + 1) = 2 * (B1 * ((natEnc B1).length + 1)) := by ring
      linarith only [h1, h2, hB1_BS]
    have hQ0_ne : decide (Q = 0) = false := decide_eq_false (by omega)
    -- Submachines of `tmMultiSyndromeTape M`:
    let mPOm := TM2Spec.fst (pairBitEnc multiConvParamsEnc fxComplexEnc) (listBitEnc stage1PairOutEnc)
    let mP := TM2Spec.comp mPOm (TM2Spec.fst multiConvParamsEnc fxComplexEnc)
    let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
    let mXLx := TM2Spec.comp mP (TM2Spec.snd convParamsEnc (pairBitEnc natEnc nat2Enc))
    let mL := TM2Spec.comp (TM2Spec.comp mXLx (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
    let mW1 := TM2Spec.comp mCp tmCpW1
    let mB1 := TM2Spec.comp mCp tmCpB1
    let mNumW1 := TM2Spec.comp (TM2Spec.pair mL mW1) tmNatDiv
    let mZero := TM2Spec.const multiChanCtxEnc natEnc 0
    let mB1Zero := TM2Spec.comp (TM2Spec.pair mB1 mZero) tmNatEq
    let mNumZero := TM2Spec.comp (TM2Spec.pair mNumW1 mZero) tmNatEq
    let mNil := TM2Spec.const multiChanCtxEnc flatSyndromeTapeEnc []
    let mRng := TM2Spec.comp mB1 tmRange
    let mRows := TM2Spec.comp (TM2Spec.pair (TM2Spec.id multiChanCtxEnc) mRng)
      (tmListScanMap multiChanCtxEnc natEnc (listBitEnc boolBitEnc) _ (tmMultiChannelStep M))
    let mFlat := TM2Spec.comp mRows (tmListFlatten boolBitEnc)
    let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat)
      (tmFloydTransposeTyped boolBitEnc false M)
    have hPOmL : (pairBitEnc multiConvParamsEnc fxComplexEnc (p, ω)).length ≤ 25 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hS1W_S : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BS :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
    have hS1W_T : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BT :=
      le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BT)
    have ⟨hPOm_t, _⟩ := tm_fst_ts _ _ cctx hPOmL hS1W_T
    have ⟨_, hPOm_s⟩ := tm_fst_ts _ _ cctx hPOmL hS1W_S
    have ⟨hPf_t, hPf_s⟩ := tm_fst_ts multiConvParamsEnc fxComplexEnc (p, ω) hpL hOmL
    have ⟨hP_t0, _⟩ := tm_comp_ts mPOm (TM2Spec.fst _ _) cctx hPOm_t hPOm_s hPf_t hPf_s hcctx_L_T hPOmL hpL
    have ⟨_, hP_s0⟩ := tm_comp_ts mPOm (TM2Spec.fst _ _) cctx hPOm_t hPOm_s hPf_t hPf_s hcctx_L_S hPOmL hpL
    have hP_t : mP.timeOf cctx ≤ 4000 * (Cbase * BT) := by linarith only [hP_t0, hW_BT, hBT_C, h1_BT]
    have hP_s : mP.spaceOf cctx ≤ 1000 * (Cbase * BS) := by linarith only [hP_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc (pairBitEnc natEnc nat2Enc) p hcpL hp2L
    have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts convParamsEnc (pairBitEnc natEnc nat2Enc) p hcpL hp2L
    have ⟨hCp_t0, _⟩ := tm_comp_ts mP (TM2Spec.fst _ _) cctx hP_t hP_s hCpf_t hCpf_s hcctx_L_T hpL hcpL
    have ⟨_, hCp_s0⟩ := tm_comp_ts mP (TM2Spec.fst _ _) cctx hP_t hP_s hCpf_t hCpf_s hcctx_L_S hpL hcpL
    have ⟨hXLx_t0, _⟩ := tm_comp_ts mP (TM2Spec.snd _ _) cctx hP_t hP_s hXLf_t hXLf_s hcctx_L_T hpL hp2L
    have ⟨_, hXLx_s0⟩ := tm_comp_ts mP (TM2Spec.snd _ _) cctx hP_t hP_s hXLf_t hXLf_s hcctx_L_S hpL hp2L
    have hCp_t : mCp.timeOf cctx ≤ 10000 * (Cbase * BT) := by linarith only [hCp_t0, hW_BT, hBT_C, h1_BT]
    have hCp_s : mCp.spaceOf cctx ≤ 2000 * (Cbase * BS) := by linarith only [hCp_s0, hW_BS, hBS_C, h1_BS]
    have hXLx_t : mXLx.timeOf cctx ≤ 10000 * (Cbase * BT) := by linarith only [hXLx_t0, hW_BT, hBT_C, h1_BT]
    have hXLx_s : mXLx.spaceOf cctx ≤ 2000 * (Cbase * BS) := by linarith only [hXLx_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hLxf_t, hLxf_s⟩ := tm_snd_ts natEnc nat2Enc p.2 hXL hp22L
    have ⟨hLf_t, hLf_s⟩ := tm_fst_ts natEnc natEnc p.2.2 hLL hx0L
    have ⟨hLx_t0, _⟩ := tm_comp_ts mXLx (TM2Spec.snd _ _) cctx hXLx_t hXLx_s hLxf_t hLxf_s hcctx_L_T hp2L hp22L
    have ⟨_, hLx_s0⟩ := tm_comp_ts mXLx (TM2Spec.snd _ _) cctx hXLx_t hXLx_s hLxf_t hLxf_s hcctx_L_S hp2L hp22L
    have ⟨hL_t0, _⟩ := tm_comp_ts _ (TM2Spec.fst _ _) cctx hLx_t0 hLx_s0 hLf_t hLf_s hcctx_L_T hp22L hLL
    have ⟨_, hL_s0⟩ := tm_comp_ts _ (TM2Spec.fst _ _) cctx hLx_t0 hLx_s0 hLf_t hLf_s hcctx_L_S hp22L hLL
    have hL_t : mL.timeOf cctx ≤ 80000 * (Cbase * BT) := by linarith only [hL_t0, hW_BT, hBT_C, h1_BT]
    have hL_s : mL.spaceOf cctx ≤ 5000 * (Cbase * BS) := by linarith only [hL_s0, hW_BS, hBS_C, h1_BS]
    have ⟨hW1_t0, _⟩ := tm_comp_ts mCp tmCpW1 cctx hCp_t hCp_s hW1f_t hW1f_s hcctx_L_T hcpL hW1L
    have ⟨_, hW1_s0⟩ := tm_comp_ts mCp tmCpW1 cctx hCp_t hCp_s hW1f_t hW1f_s hcctx_L_S hcpL hW1L
    have ⟨hB1_t0, _⟩ := tm_comp_ts mCp tmCpB1 cctx hCp_t hCp_s hB1f_t hB1f_s hcctx_L_T hcpL hB1L
    have ⟨_, hB1_s0⟩ := tm_comp_ts mCp tmCpB1 cctx hCp_t hCp_s hB1f_t hB1f_s hcctx_L_S hcpL hB1L
    have hW1_t : mW1.timeOf cctx ≤ 30000 * (Cbase * BT) := by linarith only [hW1_t0, hW_BT, hBT_C, h1_BT]
    have hW1_s : mW1.spaceOf cctx ≤ 4000 * (Cbase * BS) := by linarith only [hW1_s0, hW_BS, hBS_C, h1_BS]
    have hB1_t : mB1.timeOf cctx ≤ 30000 * (Cbase * BT) := by linarith only [hB1_t0, hW_BT, hBT_C, h1_BT]
    have hB1_s : mB1.spaceOf cctx ≤ 4000 * (Cbase * BS) := by linarith only [hB1_s0, hW_BS, hBS_C, h1_BS]
    -- `mNumW1`:
    have ⟨hLWp_t, _, hLWp_o⟩ := tm_pair_ts mL mW1 cctx hL_t hL_s hW1_t hW1_s hcctx_L_T hLL hW1L
    have ⟨_, hLWp_s, _⟩ := tm_pair_ts mL mW1 cctx hL_t hL_s hW1_t hW1_s hcctx_L_S hLL hW1L
    have ⟨hN1_t0, _⟩ := tm_comp_ts _ tmNatDiv cctx hLWp_t hLWp_s hdiv_t hdiv_s hcctx_L_T hLWp_o hNumW1L
    have ⟨_, hN1_s0⟩ := tm_comp_ts _ tmNatDiv cctx hLWp_t hLWp_s hdiv_t hdiv_s hcctx_L_S hLWp_o hNumW1L
    have hN1_t : mNumW1.timeOf cctx ≤ 6 * 10 ^ 5 * (Cbase * BT) := by linarith only [hN1_t0, hW_BT, hBT_C, h1_BT]
    have hN1_s : mNumW1.spaceOf cctx ≤ 20000 * (Cbase * BS) := by linarith only [hN1_s0, hW_BS, hBS_C, h1_BS]
    -- `mZero`, `mB1Zero`, `mNumZero`, `mNil`:
    have h0L : (natEnc 0).length ≤ 1 := by simp [natEnc_zero]
    have ⟨h0_t, _⟩ := tm_const_ts multiChanCtxEnc natEnc 0 cctx hcctx_L_T h0L
    have ⟨_, h0_s⟩ := tm_const_ts multiChanCtxEnc natEnc 0 cctx hcctx_L_S h0L
    have ⟨hB0p_t, _, hB0p_o⟩ := tm_pair_ts mB1 mZero cctx hB1_t hB1_s h0_t h0_s hcctx_L_T hB1L h0L
    have ⟨_, hB0p_s, _⟩ := tm_pair_ts mB1 mZero cctx hB1_t hB1_s h0_t h0_s hcctx_L_S hB1L h0L
    have ⟨hN0p_t, _, hN0p_o⟩ := tm_pair_ts mNumW1 mZero cctx hN1_t hN1_s h0_t h0_s hcctx_L_T hNumW1L h0L
    have ⟨_, hN0p_s, _⟩ := tm_pair_ts mNumW1 mZero cctx hN1_t hN1_s h0_t h0_s hcctx_L_S hNumW1L h0L
    have heq1_t : tmNatEq.timeOf (B1, 0) ≤ 60 * W := by have h := tmNatEq_timeOf_le (B1, 0); dsimp only at h; omega
    have heq1_s : tmNatEq.spaceOf (B1, 0) ≤ 60 * W := by have h := tmNatEq_spaceOf_le (B1, 0); dsimp only at h; omega
    have heq2_t : tmNatEq.timeOf (numW1, 0) ≤ 60 * W := by have h := tmNatEq_timeOf_le (numW1, 0); dsimp only at h; omega
    have heq2_s : tmNatEq.spaceOf (numW1, 0) ≤ 60 * W := by have h := tmNatEq_spaceOf_le (numW1, 0); dsimp only at h; omega
    have hb1 : (boolBitEnc (decide (B1 = 0))).length ≤ 1 := by simp [boolBitEnc]
    have hb2 : (boolBitEnc (decide (numW1 = 0))).length ≤ 1 := by simp [boolBitEnc]
    have ⟨hBZ_t0, _⟩ := tm_comp_ts _ tmNatEq cctx hB0p_t hB0p_s heq1_t heq1_s hcctx_L_T hB0p_o hb1
    have ⟨_, hBZ_s0⟩ := tm_comp_ts _ tmNatEq cctx hB0p_t hB0p_s heq1_t heq1_s hcctx_L_S hB0p_o hb1
    have ⟨hNZ_t0, _⟩ := tm_comp_ts _ tmNatEq cctx hN0p_t hN0p_s heq2_t heq2_s hcctx_L_T hN0p_o hb2
    have ⟨_, hNZ_s0⟩ := tm_comp_ts _ tmNatEq cctx hN0p_t hN0p_s heq2_t heq2_s hcctx_L_S hN0p_o hb2
    have hBZ_t : mB1Zero.timeOf cctx ≤ 3 * 10 ^ 5 * (Cbase * BT) := by linarith only [hBZ_t0, hW_BT, hBT_C, h1_BT]
    have hBZ_s : mB1Zero.spaceOf cctx ≤ 2 * 10 ^ 4 * (Cbase * BS) := by linarith only [hBZ_s0, hW_BS, hBS_C, h1_BS]
    have hNZ_t : mNumZero.timeOf cctx ≤ 4 * 10 ^ 6 * (Cbase * BT) := by linarith only [hNZ_t0, hW_BT, hBT_C, h1_BT]
    have hNZ_s : mNumZero.spaceOf cctx ≤ 4 * 10 ^ 4 * (Cbase * BS) := by linarith only [hNZ_s0, hW_BS, hBS_C, h1_BS]
    have hNilL : (flatSyndromeTapeEnc ([] : FlatSyndromeTape)).length ≤ 1 := by simp [flatSyndromeTapeEnc, listBitEnc]
    have ⟨hNil_t, _⟩ := tm_const_ts multiChanCtxEnc flatSyndromeTapeEnc [] cctx hcctx_L_T hNilL
    have ⟨_, hNil_s⟩ := tm_const_ts multiChanCtxEnc flatSyndromeTapeEnc [] cctx hcctx_L_S hNilL
    have hOutTapeL : (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 4 * (B1 * numW1) + 4 := by
      dsimp only [multiSyndromeTapeFn, cctx, p]
      have hB1_ne' : decide (cpB1 cp = 0) = false := hB1_ne
      simp only [hB1_ne', Bool.false_eq_true, ↓reduceIte]
      split_ifs with hnz
      · simp [flatSyndromeTapeEnc, listBitEnc]
      · dsimp only [flatSyndromeTapeEnc]
        rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
        change 4 * (numW1 * B1) ≤ 4 * (B1 * numW1) + 4
        have h1 : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1
        linarith only [h1]
    have hBr2 : (if decide (numW1 = 0) then mNil.timeOf cctx else mTrans.timeOf cctx) ≤ 2 * 10 ^ 10 * (Cbase * BT) ∧
        (if decide (numW1 = 0) then mNil.spaceOf cctx else mTrans.spaceOf cctx) ≤ 2 * 10 ^ 7 * (Cbase * BS) := by
      split_ifs with hnz
      · exact ⟨by linarith only [hNil_t, hBT_C, h1_BT], by linarith only [hNil_s, hBS_C, h1_BS]⟩
      · have hnum1_pos : 1 ≤ numW1 := Nat.pos_of_ne_zero (fun h => hnz (decide_eq_true h))
        have hnum3_pos : 1 ≤ numW3 := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hQnum_eq_numW1; exact Nat.ne_of_gt hnum1_pos hQnum_eq_numW1.symm
        have hnum1_B1 : numW1 ≤ B1 * numW1 := Nat.le_mul_of_pos_left numW1 hB1
        -- `mRng`:
        have hRng := hCrng B1 trivial; dsimp only at hRng
        have hRng_t : tmRange.timeOf B1 ≤ 4 * (Cbase * BT) := by
          have h1 : Crng * (4 * BT) ≤ Cbase * (4 * BT) := Nat.mul_le_mul_right _ hCrng_C
          have h2 : Cbase * (4 * BT) = 4 * (Cbase * BT) := by ring
          exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hB1_rng_T) (h2 ▸ h1))
        have hRng_s : tmRange.spaceOf B1 ≤ 2 * (Cbase * BS) := by
          have h1 : Crng * (2 * BS) ≤ Cbase * (2 * BS) := Nat.mul_le_mul_right _ hCrng_C
          have h2 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
          exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hB1_rng_S) (h2 ▸ h1))
        have hRngL_T : (listBitEnc natEnc (List.range B1)).length ≤ 4 * (Cbase * BT) := by
          have h1 : Crng * (4 * BT) ≤ Cbase * (4 * BT) := Nat.mul_le_mul_right _ hCrng_C
          have h2 : Cbase * (4 * BT) = 4 * (Cbase * BT) := by ring
          exact le_trans hRng.2.2 (le_trans (Nat.mul_le_mul_left Crng hB1_rng_T) (h2 ▸ h1))
        have hRngL_S : (listBitEnc natEnc (List.range B1)).length ≤ 2 * (Cbase * BS) := by
          have h1 : Crng * (2 * BS) ≤ Cbase * (2 * BS) := Nat.mul_le_mul_right _ hCrng_C
          have h2 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
          exact le_trans hRng.2.2 (le_trans (Nat.mul_le_mul_left Crng hB1_rng_S) (h2 ▸ h1))
        have ⟨hRg_t0, _⟩ := tm_comp_ts mB1 tmRange cctx hB1_t hB1_s hRng_t hRng_s hcctx_L_T hB1L hRngL_T
        have ⟨_, hRg_s0⟩ := tm_comp_ts mB1 tmRange cctx hB1_t hB1_s hRng_t hRng_s hcctx_L_S hB1L hRngL_S
        have hRg_t : mRng.timeOf cctx ≤ 10 ^ 5 * (Cbase * BT) := by linarith only [hRg_t0, hW_BT, hBT_C, h1_BT]
        have hRg_s : mRng.spaceOf cctx ≤ 10 ^ 4 * (Cbase * BS) := by linarith only [hRg_s0, hW_BS, hBS_C, h1_BS]
        -- `mRows`:
        have hId_t : (TM2Spec.id multiChanCtxEnc).timeOf cctx ≤ 240 * (Cbase * BT) + 10 := by
          have := tm2Spec_id_timeOf multiChanCtxEnc cctx; linarith only [this, hcctx_L_T]
        have hId_s : (TM2Spec.id multiChanCtxEnc).spaceOf cctx ≤ 240 * (Cbase * BS) + 10 := by
          have := tm2Spec_id_spaceOf multiChanCtxEnc cctx; linarith only [this, hcctx_L_S]
        have ⟨hRp_t, _, hRp_oT⟩ := tm_pair_ts (TM2Spec.id _) mRng cctx hId_t hId_s hRg_t hRg_s hcctx_L_T hcctx_L_T hRngL_T
        have ⟨_, hRp_s, hRp_oS⟩ := tm_pair_ts (TM2Spec.id _) mRng cctx hId_t hId_s hRg_t hRg_s hcctx_L_S hcctx_L_S hRngL_S
        have hRowsL : (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 10 * (B1 * numW1) := by
          have h1 : B1 * (8 * numW1 + 2) = 8 * (B1 * numW1) + 2 * B1 := by ring
          have h2 : B1 ≤ B1 * numW1 := Nat.le_mul_of_pos_right B1 hnum1_pos
          linarith only [hSC.2.2.1, h1, h2]
        have hRowsL_T : (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 10 * BT := by linarith only [hRowsL, hB1N1_BT]
        have hRowsL_S : (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 10 * BS := by linarith only [hRowsL, hB1N1_BS]
        have hSM_t : (tmListScanMap multiChanCtxEnc natEnc (listBitEnc boolBitEnc) _ (tmMultiChannelStep M)).timeOf (cctx, List.range B1) ≤
            4 * 10 ^ 8 * (Cbase * BT) := by
          have h0 := tmListScanMap_timeOf_le multiChanCtxEnc natEnc (listBitEnc boolBitEnc) _ (tmMultiChannelStep M) (cctx, List.range B1)
          dsimp only at h0
          have h1 : B1 * (3 * 10 ^ 8 * (Cbase * chBT)) ≤ 3 * 10 ^ 8 * (Cbase * BT) := by
            have ha : B1 * chBT ≤ BT := le_trans (Nat.mul_le_mul_right chBT (Nat.le_succ B1)) hB1_chBT
            have hb : B1 * (3 * 10 ^ 8 * (Cbase * chBT)) = 3 * 10 ^ 8 * (Cbase * (B1 * chBT)) := by ring
            rw [hb]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Cbase ha)
          have hpin : (pairBitEnc multiChanCtxEnc (listBitEnc natEnc) (cctx, List.range B1)).length ≤ 140 * (Cbase * BT) := by
            rw [pairBitEnc_length]; dsimp only; linarith only [hcctx_L_T, hRngL_T, hBT_C, h1_BT]
          linarith only [h0, hSC.1, h1, hpin, hcctx_L_T, hRngL_T, hRowsL_T, hBT_C, h1_BT]
        have hSM_s : (tmListScanMap multiChanCtxEnc natEnc (listBitEnc boolBitEnc) _ (tmMultiChannelStep M)).spaceOf (cctx, List.range B1) ≤
            3 * 10 ^ 6 * (Cbase * BS) := by
          have h0 := tmListScanMap_spaceOf_le multiChanCtxEnc natEnc (listBitEnc boolBitEnc) _ (tmMultiChannelStep M) (cctx, List.range B1)
          dsimp only at h0
          have hpin : (pairBitEnc multiChanCtxEnc (listBitEnc natEnc) (cctx, List.range B1)).length ≤ 140 * (Cbase * BS) := by
            rw [pairBitEnc_length]; dsimp only; linarith only [hcctx_L_S, hRngL_S, hBS_C, h1_BS]
          linarith only [h0, hSC.2.1, hpin, hcctx_L_S, hRngL_S, hRowsL_S, hBS_C, h1_BS]
        have ⟨hRws_t0, _⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmMultiChannelStep M)) cctx hRp_t hRp_s hSM_t hSM_s hcctx_L_T hRp_oT hRowsL_T
        have ⟨_, hRws_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmMultiChannelStep M)) cctx hRp_t hRp_s hSM_t hSM_s hcctx_L_S hRp_oS hRowsL_S
        have hRws_t : mRows.timeOf cctx ≤ 10 ^ 9 * (Cbase * BT) := by linarith only [hRws_t0, hBT_C, h1_BT]
        have hRws_s : mRows.spaceOf cctx ≤ 5 * 10 ^ 6 * (Cbase * BS) := by linarith only [hRws_s0, hBS_C, h1_BS]
        -- `mFlat`:
        have hFl := hCfl rows trivial; dsimp only at hFl
        have hFl_t : (tmListFlatten boolBitEnc).timeOf rows ≤ 11 * (Cbase * BT) := by
          have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) rows).length + 1) ≤ Cbase * (11 * BT) :=
            Nat.mul_le_mul hCfl_C (by linarith only [hRowsL_T, h1_BT])
          have h2 : Cbase * (11 * BT) = 11 * (Cbase * BT) := by ring
          exact le_trans hFl.1 (h2 ▸ h1)
        have hFl_s : (tmListFlatten boolBitEnc).spaceOf rows ≤ 11 * (Cbase * BS) := by
          have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) rows).length + 1) ≤ Cbase * (11 * BS) :=
            Nat.mul_le_mul hCfl_C (by linarith only [hRowsL_S, h1_BS])
          have h2 : Cbase * (11 * BS) = 11 * (Cbase * BS) := by ring
          exact le_trans hFl.2.1 (h2 ▸ h1)
        have hFlatL : (listBitEnc boolBitEnc rows.flatten).length ≤ 4 * (B1 * numW1) := by
          rw [listBitEnc_boolBitEnc_length]; linarith only [hSC.2.2.2]
        have hFlatL_T : (listBitEnc boolBitEnc rows.flatten).length ≤ 4 * BT := by linarith only [hFlatL, hB1N1_BT]
        have hFlatL_S : (listBitEnc boolBitEnc rows.flatten).length ≤ 4 * BS := by linarith only [hFlatL, hB1N1_BS]
        have ⟨hFlt_t0, _⟩ := tm_comp_ts mRows (tmListFlatten boolBitEnc) cctx hRws_t hRws_s hFl_t hFl_s hcctx_L_T hRowsL_T hFlatL_T
        have ⟨_, hFlt_s0⟩ := tm_comp_ts mRows (tmListFlatten boolBitEnc) cctx hRws_t hRws_s hFl_t hFl_s hcctx_L_S hRowsL_S hFlatL_S
        have hFlt_t : mFlat.timeOf cctx ≤ 3 * 10 ^ 9 * (Cbase * BT) := by linarith only [hFlt_t0, hBT_C, h1_BT]
        have hFlt_s : mFlat.spaceOf cctx ≤ 6 * 10 ^ 6 * (Cbase * BS) := by linarith only [hFlt_s0, hBS_C, h1_BS]
        -- `mTrans`: prove exact `rows.flatten.length = B1 * numW1` via `hQnum_eq_numW1`!
        have hRowsFlatLen : rows.flatten.length = B1 * numW1 := by
          have hr_eq : rows = (List.range B1).map (multiChanStepFn cctx) := by
            dsimp only [rows]; exact listScanMap_constState_eq (g := multiChanStepFn) cctx (List.range B1)
          rw [hr_eq, List.length_flatten, List.map_map]
          have hlen_each : ∀ t ∈ List.range B1, (multiChanStepFn cctx t).length = numW1 := by
            intro t _
            unfold multiChanStepFn stage4ChannelFn
            dsimp only [cctx, p]
            split_ifs with h0
            · dsimp only [stage4ChanBuildCtxFn, stage4ChanParamsOf] at h0
              exact absurd (of_decide_eq_true h0) (Nat.ne_of_gt hnum3_pos)
            · rw [matTransposeD_length]
              dsimp only [stage4ChanBuildCtxFn, stage4ChanParamsOf]
              change (L / cpW3 cp) * cpQ cp = numW1
              rw [mul_comm]; exact hQnum_eq_numW1
          have hmap : ((List.range B1).map (List.length ∘ multiChanStepFn cctx)) = List.replicate B1 numW1 := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_replicate]
              exact hlen_each i (List.mem_range.mpr (by simpa using hi1))
          rw [hmap, List.sum_replicate, smul_eq_mul]
        have hTr := hCtr ((B1, numW1), rows.flatten) ⟨hB1, hnum1_pos, hRowsFlatLen⟩
        dsimp only at hTr
        have hTr_t : (tmFloydTransposeTyped boolBitEnc false M).timeOf ((B1, numW1), rows.flatten) ≤ 10 * (Cbase * BT) := by
          have hterm1 : ((listBitEnc boolBitEnc rows.flatten).length + B1 * numW1 + (natEnc B1).length + (natEnc numW1).length + 1) *
              (min (Nat.log 2 B1) (Nat.log 2 numW1) + 2) ≤ (5 * (B1 * numW1) + 3 * W) * L_out :=
            Nat.mul_le_mul (by linarith only [hFlatL, hB1L, hNumW1L, hW_pos]) hlogB1
          have hsum : ((listBitEnc boolBitEnc rows.flatten).length + B1 * numW1 + (natEnc B1).length + (natEnc numW1).length + 1) *
              (min (Nat.log 2 B1) (Nat.log 2 numW1) + 2) +
              mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) ≤ 10 * BT := by
            have hexp : (5 * (B1 * numW1) + 3 * W) * L_out = 5 * ((B1 * numW1) * L_out) + 3 * (W * L_out) := by ring
            linarith only [hterm1, hexp, hBNL_BT, hLout_W, hTmBN, hTmW_BT]
          have h1 : Ctr * (10 * BT) ≤ Cbase * (10 * BT) := Nat.mul_le_mul_right _ hCtr_C
          have h2 : Cbase * (10 * BT) = 10 * (Cbase * BT) := by ring
          exact le_trans hTr.1 (le_trans (Nat.mul_le_mul_left Ctr hsum) (h2 ▸ h1))
        have hTr_s : (tmFloydTransposeTyped boolBitEnc false M).spaceOf ((B1, numW1), rows.flatten) ≤ 10 * (Cbase * BS) := by
          have hsum : (listBitEnc boolBitEnc rows.flatten).length + B1 * numW1 + (natEnc B1).length + (natEnc numW1).length + 1 +
              mulTimeBound M ((natEnc B1).length + (natEnc numW1).length) * maxPushCount M.tm ≤ 10 * BS := by
            linarith only [hFlatL, hB1N1_BS, hB1L, hNumW1L, hW_BS, h1_BS, hSmBN]
          have h1 : Ctr * (10 * BS) ≤ Cbase * (10 * BS) := Nat.mul_le_mul_right _ hCtr_C
          have h2 : Cbase * (10 * BS) = 10 * (Cbase * BS) := by ring
          exact le_trans hTr.2.1 (le_trans (Nat.mul_le_mul_left Ctr hsum) (h2 ▸ h1))
        have ⟨hBN_t, _, hBN_o⟩ := tm_pair_ts mB1 mNumW1 cctx hB1_t hB1_s hN1_t hN1_s hcctx_L_T hB1L hNumW1L
        have ⟨_, hBN_s, _⟩ := tm_pair_ts mB1 mNumW1 cctx hB1_t hB1_s hN1_t hN1_s hcctx_L_S hB1L hNumW1L
        have ⟨hTp_t, _, hTp_oT⟩ := tm_pair_ts _ mFlat cctx hBN_t hBN_s hFlt_t hFlt_s hcctx_L_T hBN_o hFlatL_T
        have ⟨_, hTp_s, hTp_oS⟩ := tm_pair_ts _ mFlat cctx hBN_t hBN_s hFlt_t hFlt_s hcctx_L_S hBN_o hFlatL_S
        have hTrOutL_T : (flatSyndromeTapeEnc (matTransposeD false B1 numW1 rows.flatten)).length ≤ 5 * BT := by
          dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
          have : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1; linarith only [this, hB1N1_BT, h1_BT]
        have hTrOutL_S : (flatSyndromeTapeEnc (matTransposeD false B1 numW1 rows.flatten)).length ≤ 5 * BS := by
          dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
          have : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1; linarith only [this, hB1N1_BS, h1_BS]
        have ⟨hTrAll_t, _⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat)
          (tmFloydTransposeTyped boolBitEnc false M) cctx hTp_t hTp_s hTr_t hTr_s hcctx_L_T hTp_oT hTrOutL_T
        have ⟨_, hTrAll_s⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mB1 mNumW1) mFlat)
          (tmFloydTransposeTyped boolBitEnc false M) cctx hTp_t hTp_s hTr_t hTr_s hcctx_L_S hTp_oS hTrOutL_S
        exact ⟨by linarith only [hTrAll_t, hW_BT, hBT_C, h1_BT], by linarith only [hTrAll_s, hW_BS, hBS_C, h1_BS]⟩
    -- Assemble the two nested `TM2Spec.cond`s for `tmMultiSyndromeTape M`:
    have hCond2_t : (TM2Spec.cond mNumZero mNil mTrans).timeOf cctx ≤ 5 * 10 ^ 10 * (Cbase * BT) := by
      have h := tm2Spec_cond_timeOf mNumZero mNil mTrans cctx
      have hbr : (if decide (numW1 = 0) then mNil.timeOf cctx else mTrans.timeOf cctx) ≤ 2 * 10 ^ 10 * (Cbase * BT) := hBr2.1
      have hout : (flatSyndromeTapeEnc (if decide (numW1 = 0) then [] else matTransposeD false B1 numW1 rows.flatten)).length ≤ 8 * BT := by
        split_ifs
        · simp [flatSyndromeTapeEnc, listBitEnc]
        · dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
          have : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1; linarith only [this, hB1N1_BT, h1_BT]
      change (TM2Spec.cond mNumZero mNil mTrans).timeOf cctx =
        2 * mNumZero.timeOf cctx + 2 * (if decide (numW1 = 0) then mNil.timeOf cctx else mTrans.timeOf cctx) +
        6 * (multiChanCtxEnc cctx).length +
        4 * (flatSyndromeTapeEnc (if decide (numW1 = 0) then [] else matTransposeD false B1 numW1 rows.flatten)).length + 20 at h
      linarith only [h, hNZ_t, hbr, hcctx_L_T, hout, hBT_C, h1_BT]
    have hCond2_s : (TM2Spec.cond mNumZero mNil mTrans).spaceOf cctx ≤ 3 * 10 ^ 7 * (Cbase * BS) := by
      have h := tm2Spec_cond_spaceOf_le mNumZero mNil mTrans cctx
      have hbr : (if decide (numW1 = 0) then mNil.spaceOf cctx else mTrans.spaceOf cctx) ≤ 2 * 10 ^ 7 * (Cbase * BS) := hBr2.2
      have hout : (flatSyndromeTapeEnc (if decide (numW1 = 0) then [] else matTransposeD false B1 numW1 rows.flatten)).length ≤ 8 * BS := by
        split_ifs
        · simp [flatSyndromeTapeEnc, listBitEnc]
        · dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
          have : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1; linarith only [this, hB1N1_BS, h1_BS]
      change (TM2Spec.cond mNumZero mNil mTrans).spaceOf cctx ≤
        mNumZero.spaceOf cctx + (if decide (numW1 = 0) then mNil.spaceOf cctx else mTrans.spaceOf cctx) +
        3 * (multiChanCtxEnc cctx).length +
        2 * (flatSyndromeTapeEnc (if decide (numW1 = 0) then [] else matTransposeD false B1 numW1 rows.flatten)).length + 1 at h
      linarith only [h, hNZ_s, hbr, hcctx_L_S, hout, hBS_C, h1_BS]
    have hOut_T : (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 8 * BT := by
      linarith only [hOutTapeL, hB1N1_BT, h1_BT]
    have hOut_S : (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 8 * BS := by
      linarith only [hOutTapeL, hB1N1_BS, h1_BS]
    have hval_eq : (if decide (numW1 = 0) then ([] : FlatSyndromeTape) else matTransposeD false B1 numW1 rows.flatten) =
        multiSyndromeTapeFn cctx := by
      dsimp only [multiSyndromeTapeFn, cctx, p]
      have hB1_ne' : decide (cpB1 cp = 0) = false := hB1_ne
      rw [hB1_ne']; simp only [Bool.false_eq_true, ↓reduceIte]
      have hr_eq : rows = (List.range B1).map (multiChanStepFn cctx) :=
        listScanMap_constState_eq (g := multiChanStepFn) cctx (List.range B1)
      rw [hr_eq]
    refine ⟨?_, ?_, hOutTapeL⟩
    · dsimp only [tmMultiSyndromeTape]; rw [tmSpecCongr_timeOf]
      have h := tm2Spec_cond_timeOf mB1Zero mNil (TM2Spec.cond mNumZero mNil mTrans) cctx
      change (TM2Spec.cond mB1Zero mNil (TM2Spec.cond mNumZero mNil mTrans)).timeOf cctx =
        2 * mB1Zero.timeOf cctx +
        2 * (if decide (B1 = 0) then mNil.timeOf cctx else (TM2Spec.cond mNumZero mNil mTrans).timeOf cctx) +
        6 * (multiChanCtxEnc cctx).length +
        4 * (flatSyndromeTapeEnc (if decide (B1 = 0) then [] else
          if decide (numW1 = 0) then [] else matTransposeD false B1 numW1 rows.flatten)).length + 20 at h
      rw [hB1_ne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hval_eq] at h
      linarith only [h, hBZ_t, hCond2_t, hcctx_L_T, hOut_T, hBT_C, h1_BT]
    · dsimp only [tmMultiSyndromeTape]; rw [tmSpecCongr_spaceOf]
      have h := tm2Spec_cond_spaceOf_le mB1Zero mNil (TM2Spec.cond mNumZero mNil mTrans) cctx
      change (TM2Spec.cond mB1Zero mNil (TM2Spec.cond mNumZero mNil mTrans)).spaceOf cctx ≤
        mB1Zero.spaceOf cctx +
        (if decide (B1 = 0) then mNil.spaceOf cctx else (TM2Spec.cond mNumZero mNil mTrans).spaceOf cctx) +
        3 * (multiChanCtxEnc cctx).length +
        2 * (flatSyndromeTapeEnc (if decide (B1 = 0) then [] else
          if decide (numW1 = 0) then [] else matTransposeD false B1 numW1 rows.flatten)).length + 1 at h
      rw [hB1_ne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hval_eq] at h
      linarith only [h, hBZ_s, hCond2_s, hcctx_L_S, hOut_S, hBS_C, h1_BS]
  have hmulT : 2 * 10 ^ 11 * Cbase * BT = 2 * 10 ^ 11 * (Cbase * BT) := by ring
  have hmulS : 2 * 10 ^ 11 * Cbase * BS = 2 * 10 ^ 11 * (Cbase * BS) := by ring
  change (tmMultiSyndromeTape M).timeOf cctx ≤ 2 * 10 ^ 11 * Cbase * BT ∧
    (tmMultiSyndromeTape M).spaceOf cctx ≤ 2 * 10 ^ 11 * Cbase * BS ∧ _
  exact ⟨by omega, by omega, hSyn_b.2.2⟩

attribute [local irreducible] tmMultiSyndromeTape

/-- **Master Complexity Bounds for Remark 4 (`tmMultiPairConv M`):**
Explicit time & working-space bounds matching Lemma 9 (Eq. (4.8)) and Remark 4 (Eq. (4.18)). -/
theorem tmMultiPairConv_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ)),
      MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3 →
      let q : MultiConvIn := ((cp, (X, (L, x0))), pairs)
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
      (tmMultiPairConv M).timeOf q ≤
        C * ((K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
          (Ntot + K + 1) * (L_N * W ^ 2 + TmW) +
          (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
          (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
          (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
          (B1 * numW1 + TmW) * L_out +
          (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
          (cpS cp + 1) * W ^ 2) ∧
      (tmMultiPairConv M).spaceOf q ≤
        C * ((K + 1) * (ρ3 + 1) * J * W +
          ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W +
          Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
          (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W +
          (TmS1 + TmS2 + TmW) * maxPushCount M.tm) := by
  obtain ⟨Cs123, _, hCs123⟩ := multiConv_s123_bounds M
  obtain ⟨Ccomp, hCcomp⟩ := tmMultiCompanion_bounds M
  obtain ⟨Csyn, hCsyn⟩ := tmMultiSyndromeTape_bounds M
  set Cbase := Cs123 + Ccomp + Csyn + 1
  refine ⟨10 ^ 14 * Cbase, fun cp X L x0 W ρ1 ρ3 pairs hH => ?_⟩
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
  have hOmB : tmComputeOmega.timeOf cp ≤ Cbase * ((cpS cp + 1) * W ^ 2) ∧
      tmComputeOmega.spaceOf cp ≤ Cbase * W ∧ (fxComplexEnc ω).length ≤ W :=
    ⟨le_trans h123.1.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans h123.1.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)), h123.1.2.2⟩
  have hOmL : (fxComplexEnc ω).length ≤ W := hOmB.2.2
  have hS1W_raw := h123.2.1 true
  have hS1W : (tmMultiStage1 M).timeOf (((cp, true), ω), pairs) ≤ Cbase * BT ∧
      (tmMultiStage1 M).spaceOf (((cp, true), ω), pairs) ≤ Cbase * BS ∧
      (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * ((K + 1) * (ρ3 + 1) * J * W) :=
    ⟨le_trans hS1W_raw.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.1 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)),
     le_trans hS1W_raw.2.2 (Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega))⟩
  set cctx : MultiChanCtx := ((p, ω), s1W)
  have hComp_raw := hCcomp cp X L x0 W ρ1 ρ3 pairs hH
  change (tmMultiCompanion M).timeOf (p, (ω, (s1W, pairs))) ≤ Ccomp * BT ∧
    (tmMultiCompanion M).spaceOf (p, (ω, (s1W, pairs))) ≤ Ccomp * BS ∧ _ at hComp_raw
  have hComp_b : (tmMultiCompanion M).timeOf (p, (ω, (s1W, pairs))) ≤ 10 ^ 10 * (Cbase * BT) ∧
      (tmMultiCompanion M).spaceOf (p, (ω, (s1W, pairs))) ≤ 10 ^ 8 * (Cbase * BS) ∧
      (listBitEnc natEnc (multiCompanionFn (p, (ω, (s1W, pairs))))).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) := by
    have h1 : Ccomp * BT ≤ Cbase * BT := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h2 : Ccomp * BS ≤ Cbase * BS := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    exact ⟨by omega, by omega, hComp_raw.2.2⟩
  have hSyn_raw := hCsyn cp X L x0 W ρ1 ρ3 pairs hH
  change (tmMultiSyndromeTape M).timeOf cctx ≤ Csyn * BT ∧
    (tmMultiSyndromeTape M).spaceOf cctx ≤ Csyn * BS ∧ _ at hSyn_raw
  have hSyn_b : (tmMultiSyndromeTape M).timeOf cctx ≤ 10 ^ 10 * (Cbase * BT) ∧
      (tmMultiSyndromeTape M).spaceOf cctx ≤ 10 ^ 8 * (Cbase * BS) ∧
      (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 4 * (B1 * numW1) + 4 := by
    have h1 : Csyn * BT ≤ Cbase * BT := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h2 : Csyn * BS ≤ Cbase * BS := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    exact ⟨by omega, by omega, hSyn_raw.2.2⟩
  -- 6. Assemble top-level `tmMultiPairConv M` on `q = (p, pairs)`!
  let mP := TM2Spec.fst multiConvParamsEnc pairListEnc
  let mPairs := TM2Spec.snd multiConvParamsEnc pairListEnc
  let mCp := TM2Spec.comp mP (TM2Spec.fst convParamsEnc (pairBitEnc natEnc nat2Enc))
  let mOm := TM2Spec.comp mCp tmComputeOmega
  let mTrue := TM2Spec.const multiConvInEnc boolBitEnc true
  let mS1W := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair (TM2Spec.pair mCp mTrue) mOm) mPairs) (tmMultiStage1 M)
  let mTape := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mP mOm) mS1W) (tmMultiSyndromeTape M)
  let mFlags := TM2Spec.comp (TM2Spec.pair mP (TM2Spec.pair mOm (TM2Spec.pair mS1W mPairs))) (tmMultiCompanion M)
  have hInL_T : (multiConvInEnc q).length ≤ 50 * BT := by linarith only [hInL, hNKW_BT]
  have hInL_S : (multiConvInEnc q).length ≤ 50 * BS := by linarith only [hInL, hNKW_BS]
  have hPairsL_T : (pairListEnc pairs).length ≤ 25 * BT := by linarith only [hPairsL, hNKW_BT]
  have hPairsL_S : (pairListEnc pairs).length ≤ 25 * BS := by linarith only [hPairsL, hNKW_BS]
  have hp2L : (pairBitEnc natEnc nat2Enc p.2).length ≤ 6 * W := by change (pairBitEnc natEnc nat2Enc (X, (L, x0))).length ≤ 6 * W; simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hP_t, _⟩ := tm_fst_ts multiConvParamsEnc pairListEnc q hpL hPairsL_T
  have ⟨_, hP_s⟩ := tm_fst_ts multiConvParamsEnc pairListEnc q hpL hPairsL_S
  have ⟨hPrs_t, _⟩ := tm_snd_ts multiConvParamsEnc pairListEnc q hpL hPairsL_T
  have ⟨_, hPrs_s⟩ := tm_snd_ts multiConvParamsEnc pairListEnc q hpL hPairsL_S
  have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc (pairBitEnc natEnc nat2Enc) p hcpL hp2L
  have ⟨hCp_t0, _⟩ := tm_comp_ts mP (TM2Spec.fst _ _) q hP_t hP_s hCpf_t hCpf_s hInL_T hpL hcpL
  have ⟨_, hCp_s0⟩ := tm_comp_ts mP (TM2Spec.fst _ _) q hP_t hP_s hCpf_t hCpf_s hInL_S hpL hcpL
  have hCp_t : mCp.timeOf q ≤ 1000 * BT := by linarith only [hCp_t0, hW_BT, h1_BT]
  have hCp_s : mCp.spaceOf q ≤ 500 * BS := by linarith only [hCp_s0, hW_BS, h1_BS]
  have hOmf_t : tmComputeOmega.timeOf cp ≤ Cbase * BT :=
    le_trans hOmB.1 (Nat.mul_le_mul_left Cbase (by dsimp only [BT]; omega))
  have hOmf_s : tmComputeOmega.spaceOf cp ≤ Cbase * BS :=
    le_trans hOmB.2.1 (Nat.mul_le_mul_left Cbase hW_BS)
  have ⟨hOm_t0, _⟩ := tm_comp_ts mCp tmComputeOmega q hCp_t hCp_s hOmf_t hOmf_s hInL_T hcpL hOmL
  have ⟨_, hOm_s0⟩ := tm_comp_ts mCp tmComputeOmega q hCp_t hCp_s hOmf_t hOmf_s hInL_S hcpL hOmL
  have hOm_t : mOm.timeOf q ≤ 3000 * (Cbase * BT) := by linarith only [hOm_t0, hW_BT, hBT_C, h1_BT]
  have hOm_s : mOm.spaceOf q ≤ 1000 * (Cbase * BS) := by linarith only [hOm_s0, hW_BS, hBS_C, h1_BS]
  have hbT : (boolBitEnc true).length ≤ 1 := le_rfl
  have ⟨hTr_t, _⟩ := tm_const_ts multiConvInEnc boolBitEnc true q hInL_T hbT
  have ⟨_, hTr_s⟩ := tm_const_ts multiConvInEnc boolBitEnc true q hInL_S hbT
  have ⟨hCT_t, _, hCT_o⟩ := tm_pair_ts mCp mTrue q hCp_t hCp_s hTr_t hTr_s hInL_T hcpL hbT
  have ⟨_, hCT_s, _⟩ := tm_pair_ts mCp mTrue q hCp_t hCp_s hTr_t hTr_s hInL_S hcpL hbT
  have ⟨hCTO_t, _, hCTO_o⟩ := tm_pair_ts _ mOm q hCT_t hCT_s hOm_t hOm_s hInL_T hCT_o hOmL
  have ⟨_, hCTO_s, _⟩ := tm_pair_ts _ mOm q hCT_t hCT_s hOm_t hOm_s hInL_S hCT_o hOmL
  have ⟨hS1p_t, _, hS1p_oT⟩ := tm_pair_ts _ mPairs q hCTO_t hCTO_s hPrs_t hPrs_s hInL_T hCTO_o hPairsL_T
  have ⟨_, hS1p_s, hS1p_oS⟩ := tm_pair_ts _ mPairs q hCTO_t hCTO_s hPrs_t hPrs_s hInL_S hCTO_o hPairsL_S
  have hS1W_T : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BT :=
    le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BT)
  have hS1W_S : (listBitEnc stage1PairOutEnc s1W).length ≤ Cbase * BS :=
    le_trans hS1W.2.2 (Nat.mul_le_mul_left Cbase hKrJW_BS)
  have ⟨hS1_t0, _⟩ := tm_comp_ts _ (tmMultiStage1 M) q hS1p_t hS1p_s hS1W.1 hS1W.2.1 hInL_T hS1p_oT hS1W_T
  have ⟨_, hS1_s0⟩ := tm_comp_ts _ (tmMultiStage1 M) q hS1p_t hS1p_s hS1W.1 hS1W.2.1 hInL_S hS1p_oS hS1W_S
  have hS1_t : mS1W.timeOf q ≤ 10 ^ 5 * (Cbase * BT) := by linarith only [hS1_t0, hW_BT, hBT_C, h1_BT]
  have hS1_s : mS1W.spaceOf q ≤ 10 ^ 4 * (Cbase * BS) := by linarith only [hS1_s0, hW_BS, hBS_C, h1_BS]
  -- `mTape`:
  have ⟨hPO_t, _, hPO_o⟩ := tm_pair_ts mP mOm q hP_t hP_s hOm_t hOm_s hInL_T hpL hOmL
  have ⟨_, hPO_s, _⟩ := tm_pair_ts mP mOm q hP_t hP_s hOm_t hOm_s hInL_S hpL hOmL
  have ⟨hTp_t, _, hTp_oT⟩ := tm_pair_ts _ mS1W q hPO_t hPO_s hS1_t hS1_s hInL_T hPO_o hS1W_T
  have ⟨_, hTp_s, hTp_oS⟩ := tm_pair_ts _ mS1W q hPO_t hPO_s hS1_t hS1_s hInL_S hPO_o hS1W_S
  have hTapeOut_T : (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 8 * BT := by
    linarith only [hSyn_b.2.2, hB1N1_BT, h1_BT]
  have hTapeOut_S : (flatSyndromeTapeEnc (multiSyndromeTapeFn cctx)).length ≤ 8 * BS := by
    linarith only [hSyn_b.2.2, hB1N1_BS, h1_BS]
  have ⟨hTape_t0, _⟩ := tm_comp_ts _ (tmMultiSyndromeTape M) q hTp_t hTp_s hSyn_b.1 hSyn_b.2.1 hInL_T hTp_oT hTapeOut_T
  have ⟨_, hTape_s0⟩ := tm_comp_ts _ (tmMultiSyndromeTape M) q hTp_t hTp_s hSyn_b.1 hSyn_b.2.1 hInL_S hTp_oS hTapeOut_S
  have hTape_t : mTape.timeOf q ≤ 3 * 10 ^ 10 * (Cbase * BT) := by linarith only [hTape_t0, hW_BT, hBT_C, h1_BT]
  have hTape_s : mTape.spaceOf q ≤ 3 * 10 ^ 8 * (Cbase * BS) := by linarith only [hTape_s0, hW_BS, hBS_C, h1_BS]
  -- `mFlags`:
  have ⟨hSP_t, _, hSP_oT⟩ := tm_pair_ts mS1W mPairs q hS1_t hS1_s hPrs_t hPrs_s hInL_T hS1W_T hPairsL_T
  have ⟨_, hSP_s, hSP_oS⟩ := tm_pair_ts mS1W mPairs q hS1_t hS1_s hPrs_t hPrs_s hInL_S hS1W_S hPairsL_S
  have ⟨hOSP_t, _, hOSP_oT⟩ := tm_pair_ts mOm _ q hOm_t hOm_s hSP_t hSP_s hInL_T hOmL hSP_oT
  have ⟨_, hOSP_s, hOSP_oS⟩ := tm_pair_ts mOm _ q hOm_t hOm_s hSP_t hSP_s hInL_S hOmL hSP_oS
  have ⟨hFp_t, _, hFp_oT⟩ := tm_pair_ts mP _ q hP_t hP_s hOSP_t hOSP_s hInL_T hpL hOSP_oT
  have ⟨_, hFp_s, hFp_oS⟩ := tm_pair_ts mP _ q hP_t hP_s hOSP_t hOSP_s hInL_S hpL hOSP_oS
  have hFlOut_T : (listBitEnc natEnc (multiCompanionFn (p, (ω, (s1W, pairs))))).length ≤ 16 * BT := by
    linarith only [hComp_b.2.2, hBadW_BT]
  have hFlOut_S : (listBitEnc natEnc (multiCompanionFn (p, (ω, (s1W, pairs))))).length ≤ 16 * BS := by
    linarith only [hComp_b.2.2, hBadW_BS]
  have ⟨hFlags_t0, _⟩ := tm_comp_ts _ (tmMultiCompanion M) q hFp_t hFp_s hComp_b.1 hComp_b.2.1 hInL_T hFp_oT hFlOut_T
  have ⟨_, hFlags_s0⟩ := tm_comp_ts _ (tmMultiCompanion M) q hFp_t hFp_s hComp_b.1 hComp_b.2.1 hInL_S hFp_oS hFlOut_S
  have hFlags_t : mFlags.timeOf q ≤ 3 * 10 ^ 10 * (Cbase * BT) := by linarith only [hFlags_t0, hW_BT, hBT_C, h1_BT]
  have hFlags_s : mFlags.spaceOf q ≤ 3 * 10 ^ 8 * (Cbase * BS) := by linarith only [hFlags_s0, hW_BS, hBS_C, h1_BS]
  -- Pair `(mTape, mFlags)`:
  have ⟨hAll_t, _⟩ := tm_pair_ts mTape mFlags q hTape_t hTape_s hFlags_t hFlags_s hInL_T hTapeOut_T hFlOut_T
  have ⟨_, hAll_s, _⟩ := tm_pair_ts mTape mFlags q hTape_t hTape_s hFlags_t hFlags_s hInL_S hTapeOut_S hFlOut_S
  constructor
  · dsimp only [tmMultiPairConv]; rw [tmSpecCongr_timeOf]
    have hmul : 10 ^ 14 * Cbase * BT = 10 ^ 14 * (Cbase * BT) := by ring
    linarith only [hAll_t, hmul, hBT_C, h1_BT]
  · dsimp only [tmMultiPairConv]; rw [tmSpecCongr_spaceOf]
    have hmul : 10 ^ 14 * Cbase * BS = 10 ^ 14 * (Cbase * BS) := by ring
    linarith only [hAll_s, hmul, hBS_C, h1_BS]


attribute [local irreducible] tmMultiPairConv

/-- **Time & Space Bounds for `tmMultiPairConvXor M`:**
Same asymptotic bounds as `tmMultiPairConv M` (adding only `O(|T_in| + B1 * (L / W1))` for the flat XOR). -/
theorem tmMultiPairConvXor_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (pairs : List (List ℕ × List ℕ))
      (T_in : FlatSyndromeTape),
      MultiConvSizeHyp cp X L x0 pairs W ρ1 ρ3 →
      T_in.length ≤ (L / cpW1 cp) * cpB1 cp →
      let q : MultiConvIn := ((cp, (X, (L, x0))), pairs)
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
      (tmMultiPairConvXor M).timeOf (T_in, q) ≤
        C * ((K + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
          (Ntot + K + 1) * (L_N * W ^ 2 + TmW) +
          (B1 + 1) * (K + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
          (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
          (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
          (B1 * numW1 + TmW) * L_out +
          (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
          (cpS cp + 1) * W ^ 2) ∧
      (tmMultiPairConvXor M).spaceOf (T_in, q) ≤
        C * ((K + 1) * (ρ3 + 1) * J * W +
          ((ρ1 + 1) * Q + J * (Q + (K + 1) * (ρ3 + 1))) * W +
          Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
          (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W +
          (TmS1 + TmS2 + TmW) * maxPushCount M.tm) := by
  obtain ⟨Cm, hCm⟩ := tmMultiPairConv_bounds M
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  set Cbase := Cm + Cx + 1
  refine ⟨10 ^ 6 * Cbase, fun cp X L x0 W ρ1 ρ3 pairs T_in hH hTin => ?_⟩
  dsimp only
  have hm := hCm cp X L x0 W ρ1 ρ3 pairs hH
  dsimp only at hm
  set p : MultiConvParams := (cp, (X, (L, x0)))
  set q : MultiConvIn := (p, pairs)
  set ω := omegaOfCp cp
  set s1W := multiStage1Fn (((cp, true), ω), pairs)
  set s1U := multiStage1Fn (((cp, false), ω), pairs)
  set I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
  set E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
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
    (numBad + 1) * (B2 + 1) * W + (Ntot + K + 1) * W +
    (TmS1 + TmS2 + TmW) * maxPushCount M.tm
  have hW_pos : 1 ≤ W := by have := hH.hW_base; omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hW_BT : W ≤ BT := by
    have : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [BT]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega)) (by dsimp only [BS]; omega : (Ntot + K + 1) * W ≤ BS)
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS hC1
  have hB1N1_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
  have hB1N1_BT : B1 * numW1 ≤ BT := by
    have : B1 * numW1 ≤ (B1 * numW1 + TmW) * L_out :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
    dsimp only [BT]; omega
  -- Input/output length bounds from `tmMultiPairConv`'s space bound (wait: `output.length ≤ spaceOf` or direct!):
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (B1 * numW1) := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length]
    have : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1; omega
  have hTinL_T : (flatSyndromeTapeEnc T_in).length ≤ 4 * BT := by linarith only [hTinL, hB1N1_BT]
  have hTinL_S : (flatSyndromeTapeEnc T_in).length ≤ 4 * BS := by linarith only [hTinL, hB1N1_BS]
  -- Bound `(multiConvInEnc q).length` and `(multiConvOutEnc (multiPairConvFn q)).length` directly via `tmMultiPairConv` space/time!
  have hqL : (multiConvInEnc q).length ≤ 70 * ((Ntot + K + 1) * W) := by
    have hcpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
    have hpL : (multiConvParamsEnc p).length ≤ 20 * W := by
      have hcpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
      have hX := hH.hX_W; have hL := hH.hL_W; have hx0 := hH.hx0_W
      dsimp only [p]; rw [multiConvParamsEnc_length]; omega
    have hPairsL : (pairListEnc pairs).length ≤ 25 * ((Ntot + K + 1) * W) := by
      have hgen : ∀ (l : List (List ℕ × List ℕ)), (∀ pr ∈ l,
          (∀ x ∈ pr.1, (natEnc x).length ≤ W) ∧ (∀ y ∈ pr.2, (natEnc y).length ≤ W)) →
          (pairListEnc l).length ≤ 25 * (((l.map fun pr => pr.1.length + pr.2.length).sum + l.length) * W) := by
        intro l; induction l with
        | nil => intro _; simp [pairListEnc, listBitEnc]
        | cons pr rest ih =>
          intro hl
          have hpr := hl pr List.mem_cons_self
          have hrec := ih (fun x hx => hl x (List.mem_cons_of_mem pr hx))
          have h1L := listBitEnc_length_le_uniform natEnc W pr.1 hpr.1
          have h2L := listBitEnc_length_le_uniform natEnc W pr.2 hpr.2
          set npr := pr.1.length + pr.2.length
          have hprL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 10 * ((npr + 1) * W) := by
            rw [pairBitEnc_length]
            have ha : pr.1.length * (2 * W + 2) ≤ pr.1.length * (3 * W) := Nat.mul_le_mul_left _ (by have := hH.hW_base; omega)
            have hb : pr.2.length * (2 * W + 2) ≤ pr.2.length * (3 * W) := Nat.mul_le_mul_left _ (by have := hH.hW_base; omega)
            have hc : 2 * (pr.1.length * (3 * W)) + pr.2.length * (3 * W) + 2 ≤ 10 * ((npr + 1) * W) := by
              have hW100 : 100 ≤ W := by have := hH.hW_base; omega
              dsimp only [npr]; nlinarith only [hW100]
            linarith only [h1L, h2L, ha, hb, hc]
          have hcons : (pairListEnc (pr :: rest)).length =
              2 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length + 2 + (pairListEnc rest).length := by
            simp only [pairListEnc, listBitEnc_length, List.map_cons, List.sum_cons]
          rw [hcons]; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 : 25 * ((npr + (rest.map fun pr => pr.1.length + pr.2.length).sum + (rest.length + 1)) * W) =
              25 * ((npr + 1) * W) + 25 * (((rest.map fun pr => pr.1.length + pr.2.length).sum + rest.length) * W) := by ring
          have h2 : 2 ≤ (npr + 1) * W := by
            have hW100 : 100 ≤ W := by have := hH.hW_base; omega
            nlinarith only [hW100]
          dsimp only [npr] at h1 h2 hprL ⊢
          linarith only [hprL, hrec, h1, h2]
      have h1 := hgen pairs (fun pr hpr => ⟨fun x hx => ((hH.hpairs_W pr hpr).1 x hx).1, fun y hy => ((hH.hpairs_W pr hpr).2.1 y hy).1⟩)
      have h2 : (Ntot + K) * W ≤ (Ntot + K + 1) * W := Nat.mul_le_mul_right W (by omega)
      dsimp only [Ntot, K] at h2 ⊢
      linarith only [h1, h2]
    dsimp only [multiConvInEnc, q]; rw [pairBitEnc_length]; dsimp only
    have hW_le : W ≤ (Ntot + K + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    have h1_le : 1 ≤ (Ntot + K + 1) * W := le_trans hW_pos hW_le
    linarith only [hpL, hPairsL, hW_le, h1_le]
  have hNKW_BS : (Ntot + K + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hNKW_BT : (Ntot + K + 1) * W ≤ BT := by
    have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
    have : (Ntot + K + 1) * W ≤ (Ntot + K + 1) * (L_N * W ^ 2 + TmW) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [BT]; omega
  have hqL_T : (multiConvInEnc q).length ≤ 70 * BT := by linarith only [hqL, hNKW_BT]
  have hqL_S : (multiConvInEnc q).length ≤ 70 * BS := by linarith only [hqL, hNKW_BS]
  have hInL_T : (pairBitEnc flatSyndromeTapeEnc multiConvInEnc (T_in, q)).length ≤ 160 * BT := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hTinL_T, hqL_T, h1_BT]
  have hInL_S : (pairBitEnc flatSyndromeTapeEnc multiConvInEnc (T_in, q)).length ≤ 160 * BS := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hTinL_S, hqL_S, h1_BS]
  -- Output encoding lengths of `multiPairConvFn q`:
  have hDeltaL : (flatSyndromeTapeEnc (multiPairConvFn q).1).length ≤ 4 * (B1 * numW1) := by
    dsimp only [flatSyndromeTapeEnc, multiPairConvFn, multiSyndromeTapeFn]
    split_ifs
    · simp [listBitEnc]
    · simp [listBitEnc]
    · rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
      have h1 : (L / cpW1 cp) * cpB1 cp = cpB1 cp * (L / cpW1 cp) := mul_comm _ _
      rw [h1]
  have hDeltaL_T : (flatSyndromeTapeEnc (multiPairConvFn q).1).length ≤ 4 * BT := by linarith only [hDeltaL, hB1N1_BT]
  have hDeltaL_S : (flatSyndromeTapeEnc (multiPairConvFn q).1).length ≤ 4 * BS := by linarith only [hDeltaL, hB1N1_BS]
  have hFlagsL : (listBitEnc natEnc (multiPairConvFn q).2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) :=
    (stage4Flags_raw_bounds cp X L x0 W I_comp E_comp hW_pos hH.hXhi_W
      (stage3Fn_length_eq _) (stage3Fn_length_eq _)).2.2.2
  have hBadW_BS : (numBad + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hBadW_BT : (numBad + 1) * (B2 + 1) * W ≤ BT := by
    have : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W * (W + L_fl) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [BT]; omega
  have hFlagsL_T : (listBitEnc natEnc (multiPairConvFn q).2).length ≤ 16 * BT := by linarith only [hFlagsL, hBadW_BT]
  have hFlagsL_S : (listBitEnc natEnc (multiPairConvFn q).2).length ≤ 16 * BS := by linarith only [hFlagsL, hBadW_BS]
  have hResL_T : (multiConvOutEnc (multiPairConvFn q)).length ≤ 50 * BT := by
    dsimp only [multiConvOutEnc]; rw [pairBitEnc_length]; linarith only [hDeltaL_T, hFlagsL_T, h1_BT]
  have hResL_S : (multiConvOutEnc (multiPairConvFn q)).length ≤ 50 * BS := by
    dsimp only [multiConvOutEnc]; rw [pairBitEnc_length]; linarith only [hDeltaL_S, hFlagsL_S, h1_BS]
  -- Submachines of `tmMultiPairConvXor M`:
  let mTin := TM2Spec.fst flatSyndromeTapeEnc multiConvInEnc
  let mIn := TM2Spec.snd flatSyndromeTapeEnc multiConvInEnc
  let mRes := TM2Spec.comp mIn (tmMultiPairConv M)
  let mDelta := TM2Spec.comp mRes (TM2Spec.fst flatSyndromeTapeEnc (listBitEnc natEnc))
  let mFlags := TM2Spec.comp mRes (TM2Spec.snd flatSyndromeTapeEnc (listBitEnc natEnc))
  let mXor := TM2Spec.comp (TM2Spec.pair mTin mDelta) tmXorBoolLists
  have ⟨hTin_t, _⟩ := tm_fst_ts _ _ (T_in, q) hTinL_T hqL_T
  have ⟨_, hTin_s⟩ := tm_fst_ts _ _ (T_in, q) hTinL_S hqL_S
  have ⟨hIn_t, _⟩ := tm_snd_ts _ _ (T_in, q) hTinL_T hqL_T
  have ⟨_, hIn_s⟩ := tm_snd_ts _ _ (T_in, q) hTinL_S hqL_S
  have hm_t : (tmMultiPairConv M).timeOf q ≤ Cbase * BT :=
    le_trans hm.1 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
  have hm_s : (tmMultiPairConv M).spaceOf q ≤ Cbase * BS :=
    le_trans hm.2 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
  have ⟨hRes_t0, _⟩ := tm_comp_ts mIn (tmMultiPairConv M) (T_in, q) hIn_t hIn_s hm_t hm_s hInL_T hqL_T hResL_T
  have ⟨_, hRes_s0⟩ := tm_comp_ts mIn (tmMultiPairConv M) (T_in, q) hIn_t hIn_s hm_t hm_s hInL_S hqL_S hResL_S
  have hRes_t : mRes.timeOf (T_in, q) ≤ 2000 * (Cbase * BT) := by linarith only [hRes_t0, hBT_C, h1_BT]
  have hRes_s : mRes.spaceOf (T_in, q) ≤ 1000 * (Cbase * BS) := by linarith only [hRes_s0, hBS_C, h1_BS]
  have ⟨hDf_t, _⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) (multiPairConvFn q) hDeltaL_T hFlagsL_T
  have ⟨_, hDf_s⟩ := tm_fst_ts flatSyndromeTapeEnc (listBitEnc natEnc) (multiPairConvFn q) hDeltaL_S hFlagsL_S
  have ⟨hFf_t, _⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) (multiPairConvFn q) hDeltaL_T hFlagsL_T
  have ⟨_, hFf_s⟩ := tm_snd_ts flatSyndromeTapeEnc (listBitEnc natEnc) (multiPairConvFn q) hDeltaL_S hFlagsL_S
  have ⟨hD_t0, _⟩ := tm_comp_ts mRes (TM2Spec.fst _ _) (T_in, q) hRes_t hRes_s hDf_t hDf_s hInL_T hResL_T hDeltaL_T
  have ⟨_, hD_s0⟩ := tm_comp_ts mRes (TM2Spec.fst _ _) (T_in, q) hRes_t hRes_s hDf_t hDf_s hInL_S hResL_S hDeltaL_S
  have ⟨hF_t0, _⟩ := tm_comp_ts mRes (TM2Spec.snd _ _) (T_in, q) hRes_t hRes_s hFf_t hFf_s hInL_T hResL_T hFlagsL_T
  have ⟨_, hF_s0⟩ := tm_comp_ts mRes (TM2Spec.snd _ _) (T_in, q) hRes_t hRes_s hFf_t hFf_s hInL_S hResL_S hFlagsL_S
  have hD_t : mDelta.timeOf (T_in, q) ≤ 6000 * (Cbase * BT) := by linarith only [hD_t0, hBT_C, h1_BT]
  have hD_s : mDelta.spaceOf (T_in, q) ≤ 2000 * (Cbase * BS) := by linarith only [hD_s0, hBS_C, h1_BS]
  have hF_t : mFlags.timeOf (T_in, q) ≤ 6000 * (Cbase * BT) := by linarith only [hF_t0, hBT_C, h1_BT]
  have hF_s : mFlags.spaceOf (T_in, q) ≤ 2000 * (Cbase * BS) := by linarith only [hF_s0, hBS_C, h1_BS]
  have ⟨hXp_t, _, hXp_oT⟩ := tm_pair_ts mTin mDelta (T_in, q) hTin_t hTin_s hD_t hD_s hInL_T hTinL_T hDeltaL_T
  have ⟨_, hXp_s, hXp_oS⟩ := tm_pair_ts mTin mDelta (T_in, q) hTin_t hTin_s hD_t hD_s hInL_S hTinL_S hDeltaL_S
  have hxb := hCx (T_in, (multiPairConvFn q).1) trivial; dsimp only at hxb
  have hX_t : tmXorBoolLists.timeOf (T_in, (multiPairConvFn q).1) ≤ 20 * (Cbase * BT) := by
    have h1 : Cx * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (T_in, (multiPairConvFn q).1)).length + 1) ≤ Cbase * (20 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by rw [pairBitEnc_length]; dsimp only; linarith only [hTinL_T, hDeltaL_T, h1_BT])
    have h2 : Cbase * (20 * BT) = 20 * (Cbase * BT) := by ring
    exact le_trans hxb.1 (h2 ▸ h1)
  have hX_s : tmXorBoolLists.spaceOf (T_in, (multiPairConvFn q).1) ≤ 20 * (Cbase * BS) := by
    have h1 : Cx * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (T_in, (multiPairConvFn q).1)).length + 1) ≤ Cbase * (20 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by rw [pairBitEnc_length]; dsimp only; linarith only [hTinL_S, hDeltaL_S, h1_BS])
    have h2 : Cbase * (20 * BS) = 20 * (Cbase * BS) := by ring
    exact le_trans hxb.2.1 (h2 ▸ h1)
  have hXorOutL_T : (flatSyndromeTapeEnc (xorBoolLists (T_in, (multiPairConvFn q).1))).length ≤ 4 * BT := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, xorBoolLists_length]
    have : min T_in.length (multiPairConvFn q).1.length ≤ T_in.length := Nat.min_le_left _ _
    have h1 : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1
    linarith only [this, hTin, h1, hB1N1_BT]
  have hXorOutL_S : (flatSyndromeTapeEnc (xorBoolLists (T_in, (multiPairConvFn q).1))).length ≤ 4 * BS := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, xorBoolLists_length]
    have : min T_in.length (multiPairConvFn q).1.length ≤ T_in.length := Nat.min_le_left _ _
    have h1 : numW1 * B1 = B1 * numW1 := mul_comm numW1 B1
    linarith only [this, hTin, h1, hB1N1_BS]
  have ⟨hXor_t0, _⟩ := tm_comp_ts _ tmXorBoolLists (T_in, q) hXp_t hXp_s hX_t hX_s hInL_T hXp_oT hXorOutL_T
  have ⟨_, hXor_s0⟩ := tm_comp_ts _ tmXorBoolLists (T_in, q) hXp_t hXp_s hX_t hX_s hInL_S hXp_oS hXorOutL_S
  have hXor_t : mXor.timeOf (T_in, q) ≤ 10 ^ 5 * (Cbase * BT) := by linarith only [hXor_t0, hBT_C, h1_BT]
  have hXor_s : mXor.spaceOf (T_in, q) ≤ 5000 * (Cbase * BS) := by linarith only [hXor_s0, hBS_C, h1_BS]
  have ⟨hAll_t, _⟩ := tm_pair_ts mXor mFlags (T_in, q) hXor_t hXor_s hF_t hF_s hInL_T hXorOutL_T hFlagsL_T
  have ⟨_, hAll_s, _⟩ := tm_pair_ts mXor mFlags (T_in, q) hXor_t hXor_s hF_t hF_s hInL_S hXorOutL_S hFlagsL_S
  constructor
  · dsimp only [tmMultiPairConvXor]; rw [tmSpecCongr_timeOf]
    have hmul : 10 ^ 6 * Cbase * BT = 10 ^ 6 * (Cbase * BT) := by ring
    linarith only [hAll_t, hmul, hBT_C, h1_BT]
  · dsimp only [tmMultiPairConvXor]; rw [tmSpecCongr_spaceOf]
    have hmul : 10 ^ 6 * Cbase * BS = 10 ^ 6 * (Cbase * BS) := by ring
    linarith only [hAll_s, hmul, hBS_C, h1_BS]

/-- **Top-Level Lemma 9 Single-Pair Time & Space Bounds (`tmSingleConv_bounds`):**
Specializes `tmMultiPairConv_bounds` to `K = 1` (`pairs = [(xs, ys)]`). -/
theorem tmSingleConv_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (X L x0 W ρ1 ρ3 : ℕ) (xs ys : List ℕ),
      MultiConvSizeHyp cp X L x0 [(xs, ys)] W ρ1 ρ3 →
      let q : MultiConvParams × (List ℕ × List ℕ) := ((cp, (X, (L, x0))), (xs, ys))
      let ω := omegaOfCp cp
      let s1W := multiStage1Fn (((cp, true), ω), [(xs, ys)])
      let s1U := multiStage1Fn (((cp, false), ω), [(xs, ys)])
      let I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
      let E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
      let Ntot := xs.length + ys.length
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
      (tmSingleConv M).timeOf q ≤
        C * ((ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
          (Ntot + 2) * (L_N * W ^ 2 + TmW) +
          (B1 + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
          (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
          (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
            (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
          (B1 * numW1 + TmW) * L_out +
          (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
          (cpS cp + 1) * W ^ 2) ∧
      (tmSingleConv M).spaceOf q ≤
        C * ((ρ3 + 1) * J * W +
          ((ρ1 + 1) * Q + J * (Q + ρ3 + 1)) * W +
          Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
          (numBad + 1) * (B2 + 1) * W + (Ntot + 2) * W +
          (TmS1 + TmS2 + TmW) * maxPushCount M.tm) := by
  obtain ⟨Cm, hCm⟩ := tmMultiPairConv_bounds M
  let ePr := pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons ePr
  set Cbase := Cm + Cc + 1
  refine ⟨10 ^ 6 * Cbase, fun cp X L x0 W ρ1 ρ3 xs ys hH => ?_⟩
  dsimp only
  have hm := hCm cp X L x0 W ρ1 ρ3 [(xs, ys)] hH
  dsimp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hm
  set p : MultiConvParams := (cp, (X, (L, x0)))
  set q : MultiConvParams × (List ℕ × List ℕ) := (p, (xs, ys))
  set ω := omegaOfCp cp
  set s1W := multiStage1Fn (((cp, true), ω), [(xs, ys)])
  set s1U := multiStage1Fn (((cp, false), ω), [(xs, ys)])
  set I_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1W)
  set E_comp := stage3Fn ((cp, ω), stage2AccumFn (cp, cpB1 cp) s1U)
  set Ntot := xs.length + ys.length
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
  set BT := (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
    (Ntot + 2) * (L_N * W ^ 2 + TmW) +
    (B1 + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
    (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
    (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
      (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
    (B1 * numW1 + TmW) * L_out +
    (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
    (cpS cp + 1) * W ^ 2
  set BS := (ρ3 + 1) * J * W +
    ((ρ1 + 1) * Q + J * (Q + ρ3 + 1)) * W +
    Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
    (numBad + 1) * (B2 + 1) * W + (Ntot + 2) * W +
    (TmS1 + TmS2 + TmW) * maxPushCount M.tm
  have hW_pos : 1 ≤ W := by have := hH.hW_base; omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW_pos]
  have hW_BT : W ≤ BT := by
    have : W ^ 2 ≤ (cpS cp + 1) * W ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [BT]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega)) (by dsimp only [BS]; omega : (Ntot + 2) * W ≤ BS)
  have h1_BT : 1 ≤ BT := le_trans hW_pos hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW_pos hW_BS
  have hC1 : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS hC1
  have hm_t : (tmMultiPairConv M).timeOf (p, [(xs, ys)]) ≤ 2 * (Cbase * BT) := by
    have h1 : (1 + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) = 2 * ((ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ)) := by ring
    have h2 : (B1 + 1) * (1 + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) =
        2 * ((B1 + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1)) := by ring
    have hle : (1 + 1) * (ρ3 + 1) * (TmS1 + J * (TmW + W) * L_rJ) +
        (Ntot + 1 + 1) * (L_N * W ^ 2 + TmW) +
        (B1 + 1) * (1 + 1) * J * (ρ1 + 1) * (TmS2 + Q * W * L_r1 + (ρ3 + 1) * (W ^ 2 + chMax) + TmW * L_r1) +
        (B1 + 1) * Q * (TmS1 + J * (TmW + W) * L_QJ) +
        (B1 + 1) * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + (numW3 + 1) * L_out) +
          (Q * J * W + Q * numW3 + Q * TmW) * L_out + W ^ 2) +
        (B1 * numW1 + TmW) * L_out +
        (numBad + 1) * (B2 + 1) * W * (W + L_fl) +
        (cpS cp + 1) * W ^ 2 ≤ 2 * BT := by
      have hN2 : Ntot + 1 + 1 = Ntot + 2 := by omega
      rw [hN2]; dsimp only [BT]; omega
    have h3 : Cm * (2 * BT) ≤ Cbase * (2 * BT) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h4 : Cbase * (2 * BT) = 2 * (Cbase * BT) := by ring
    exact le_trans hm.1 (le_trans (Nat.mul_le_mul_left Cm hle) (h4 ▸ h3))
  have hm_s : (tmMultiPairConv M).spaceOf (p, [(xs, ys)]) ≤ 2 * (Cbase * BS) := by
    have h1 : (1 + 1) * (ρ3 + 1) * J * W = 2 * ((ρ3 + 1) * J * W) := by ring
    have h2 : ((ρ1 + 1) * Q + J * (Q + (1 + 1) * (ρ3 + 1))) * W ≤ 2 * (((ρ1 + 1) * Q + J * (Q + ρ3 + 1)) * W) := by
      have ha : Q + (1 + 1) * (ρ3 + 1) ≤ 2 * (Q + ρ3 + 1) := by omega
      have hb : J * (Q + (1 + 1) * (ρ3 + 1)) ≤ 2 * (J * (Q + ρ3 + 1)) := by
        calc J * (Q + (1 + 1) * (ρ3 + 1)) ≤ J * (2 * (Q + ρ3 + 1)) := Nat.mul_le_mul_left J ha
          _ = 2 * (J * (Q + ρ3 + 1)) := by ring
      have hc : (ρ1 + 1) * Q + J * (Q + (1 + 1) * (ρ3 + 1)) ≤ 2 * ((ρ1 + 1) * Q + J * (Q + ρ3 + 1)) := by omega
      calc ((ρ1 + 1) * Q + J * (Q + (1 + 1) * (ρ3 + 1))) * W
          ≤ (2 * ((ρ1 + 1) * Q + J * (Q + ρ3 + 1))) * W := Nat.mul_le_mul_right W hc
        _ = 2 * (((ρ1 + 1) * Q + J * (Q + ρ3 + 1)) * W) := by ring
    have hle : (1 + 1) * (ρ3 + 1) * J * W +
        ((ρ1 + 1) * Q + J * (Q + (1 + 1) * (ρ3 + 1))) * W +
        Q * J * W + J * B2 + Q * numW3 + B1 * numW1 + B1 * ((natEnc B1).length + 1) + R4 +
        (numBad + 1) * (B2 + 1) * W + (Ntot + 1 + 1) * W +
        (TmS1 + TmS2 + TmW) * maxPushCount M.tm ≤ 2 * BS := by
      have hN2 : Ntot + 1 + 1 = Ntot + 2 := by omega
      rw [hN2]; dsimp only [BS]; omega
    have h3 : Cm * (2 * BS) ≤ Cbase * (2 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h4 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
    exact le_trans hm.2 (le_trans (Nat.mul_le_mul_left Cm hle) (h4 ▸ h3))
  -- Lengths of `p`, `(xs, ys)`, `[(xs, ys)]`, and output:
  have hpL : (multiConvParamsEnc p).length ≤ 20 * W := by
    have hcpL : (convParamsEnc cp).length ≤ W := by have := hH.hW_base; omega
    have hX := hH.hX_W; have hL := hH.hL_W; have hx0 := hH.hx0_W
    dsimp only [p]; rw [multiConvParamsEnc_length]; omega
  have hprL : (ePr (xs, ys)).length ≤ 10 * ((Ntot + 1) * W) := by
    have hp := hH.hpairs_W (xs, ys) List.mem_cons_self
    have h1L := listBitEnc_length_le_uniform natEnc W xs (fun x hx => (hp.1 x hx).1)
    have h2L := listBitEnc_length_le_uniform natEnc W ys (fun y hy => (hp.2.1 y hy).1)
    dsimp only [ePr]; rw [pairBitEnc_length]
    have hW100 : 100 ≤ W := by have := hH.hW_base; omega
    have ha : xs.length * (2 * W + 2) ≤ xs.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    have hb : ys.length * (2 * W + 2) ≤ ys.length * (3 * W) := Nat.mul_le_mul_left _ (by omega)
    have hc : 2 * (xs.length * (3 * W)) + ys.length * (3 * W) + 2 ≤ 10 * ((Ntot + 1) * W) := by
      dsimp only [Ntot]; nlinarith only [hW100]
    linarith only [h1L, h2L, ha, hb, hc]
  have hNW_BS : (Ntot + 2) * W ≤ BS := by dsimp only [BS]; omega
  have hNW_BT : (Ntot + 2) * W ≤ BT := by
    have : W ≤ L_N * W ^ 2 := le_trans hW_sq (Nat.le_mul_of_pos_left _ (by dsimp only [L_N]; omega))
    have : (Ntot + 2) * W ≤ (Ntot + 2) * (L_N * W ^ 2 + TmW) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [BT]; omega
  have hprL_T : (ePr (xs, ys)).length ≤ 10 * BT := by
    have : (Ntot + 1) * W ≤ (Ntot + 2) * W := Nat.mul_le_mul_right W (by omega)
    linarith only [hprL, this, hNW_BT]
  have hprL_S : (ePr (xs, ys)).length ≤ 10 * BS := by
    have : (Ntot + 1) * W ≤ (Ntot + 2) * W := Nat.mul_le_mul_right W (by omega)
    linarith only [hprL, this, hNW_BS]
  have hInL_T : (pairBitEnc multiConvParamsEnc ePr q).length ≤ 60 * BT := by
    rw [pairBitEnc_length]; dsimp only [q]; linarith only [hpL, hW_BT, hprL_T, h1_BT]
  have hInL_S : (pairBitEnc multiConvParamsEnc ePr q).length ≤ 60 * BS := by
    rw [pairBitEnc_length]; dsimp only [q]; linarith only [hpL, hW_BS, hprL_S, h1_BS]
  have hSingL_T : (pairListEnc [(xs, ys)]).length ≤ 24 * BT := by
    simp only [pairListEnc, listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith only [hprL_T, h1_BT]
  have hSingL_S : (pairListEnc [(xs, ys)]).length ≤ 24 * BS := by
    simp only [pairListEnc, listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith only [hprL_S, h1_BS]
  have hDL : (flatSyndromeTapeEnc (multiPairConvFn (p, [(xs, ys)])).1).length ≤ 4 * (B1 * numW1) := by
    dsimp only [flatSyndromeTapeEnc, multiPairConvFn, multiSyndromeTapeFn]
    split_ifs
    · simp [listBitEnc]
    · simp [listBitEnc]
    · rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
      have h1 : (L / cpW1 cp) * cpB1 cp = cpB1 cp * (L / cpW1 cp) := mul_comm _ _
      rw [h1]
  have hFL : (listBitEnc natEnc (multiPairConvFn (p, [(xs, ys)])).2).length ≤ 16 * ((numBad + 1) * (B2 + 1) * W) :=
    (stage4Flags_raw_bounds cp X L x0 W I_comp E_comp hW_pos hH.hXhi_W
      (stage3Fn_length_eq _) (stage3Fn_length_eq _)).2.2.2
  have hOutL_T : (multiConvOutEnc (multiPairConvFn (p, [(xs, ys)]))).length ≤ 50 * (Cbase * BT) := by
    have hB1N1_BT : B1 * numW1 ≤ BT := by
      have : B1 * numW1 ≤ (B1 * numW1 + TmW) * L_out :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [L_out]; omega))
      dsimp only [BT]; omega
    have hBadW_BT : (numBad + 1) * (B2 + 1) * W ≤ BT := by
      have : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W * (W + L_fl) :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [BT]; omega
    dsimp only [multiConvOutEnc]; rw [pairBitEnc_length]
    linarith only [hDL, hFL, hB1N1_BT, hBadW_BT, hBT_C, h1_BT]
  have hOutL_S : (multiConvOutEnc (multiPairConvFn (p, [(xs, ys)]))).length ≤ 50 * (Cbase * BS) := by
    have hB1N1_BS : B1 * numW1 ≤ BS := by dsimp only [BS]; omega
    have hBadW_BS : (numBad + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS]; omega
    dsimp only [multiConvOutEnc]; rw [pairBitEnc_length]
    linarith only [hDL, hFL, hB1N1_BS, hBadW_BS, hBS_C, h1_BS]
  -- Submachines of `tmSingleConv M`:
  let mP := TM2Spec.fst multiConvParamsEnc ePr
  let mPr := TM2Spec.snd multiConvParamsEnc ePr
  let mNil := TM2Spec.const (pairBitEnc multiConvParamsEnc ePr) pairListEnc []
  let mSing := TM2Spec.comp (TM2Spec.pair mPr mNil) (tmListCons ePr)
  have ⟨hP_t, _⟩ := tm_fst_ts multiConvParamsEnc ePr q hpL hprL_T
  have ⟨_, hP_s⟩ := tm_fst_ts multiConvParamsEnc ePr q hpL hprL_S
  have ⟨hPr_t, _⟩ := tm_snd_ts multiConvParamsEnc ePr q hpL hprL_T
  have ⟨_, hPr_s⟩ := tm_snd_ts multiConvParamsEnc ePr q hpL hprL_S
  have hNilL : (pairListEnc []).length ≤ 1 := by simp [pairListEnc, listBitEnc]
  have ⟨hNil_t, _⟩ := tm_const_ts _ pairListEnc [] q hInL_T hNilL
  have ⟨_, hNil_s⟩ := tm_const_ts _ pairListEnc [] q hInL_S hNilL
  have ⟨hCNp_t, _, hCNp_oT⟩ := tm_pair_ts mPr mNil q hPr_t hPr_s hNil_t hNil_s hInL_T hprL_T hNilL
  have ⟨_, hCNp_s, hCNp_oS⟩ := tm_pair_ts mPr mNil q hPr_t hPr_s hNil_t hNil_s hInL_S hprL_S hNilL
  have hcb := hCc ((xs, ys), []) trivial; dsimp only at hcb
  have hC_t : (tmListCons ePr).timeOf ((xs, ys), []) ≤ 25 * (Cbase * BT) := by
    have h1 : Cc * ((pairBitEnc ePr (listBitEnc ePr) ((xs, ys), [])).length + 1) ≤ Cbase * (25 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; linarith only [hprL_T, h1_BT])
    have h2 : Cbase * (25 * BT) = 25 * (Cbase * BT) := by ring
    exact le_trans hcb.1 (h2 ▸ h1)
  have hC_s : (tmListCons ePr).spaceOf ((xs, ys), []) ≤ 25 * (Cbase * BS) := by
    have h1 : Cc * ((pairBitEnc ePr (listBitEnc ePr) ((xs, ys), [])).length + 1) ≤ Cbase * (25 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; linarith only [hprL_S, h1_BS])
    have h2 : Cbase * (25 * BS) = 25 * (Cbase * BS) := by ring
    exact le_trans hcb.2.1 (h2 ▸ h1)
  have ⟨hSg_t0, _⟩ := tm_comp_ts _ (tmListCons ePr) q hCNp_t hCNp_s hC_t hC_s hInL_T hCNp_oT hSingL_T
  have ⟨_, hSg_s0⟩ := tm_comp_ts _ (tmListCons ePr) q hCNp_t hCNp_s hC_t hC_s hInL_S hCNp_oS hSingL_S
  have hSg_t : mSing.timeOf q ≤ 10000 * (Cbase * BT) := by linarith only [hSg_t0, hW_BT, hBT_C, h1_BT]
  have hSg_s : mSing.spaceOf q ≤ 4000 * (Cbase * BS) := by linarith only [hSg_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hMp_t, _, hMp_oT⟩ := tm_pair_ts mP mSing q hP_t hP_s hSg_t hSg_s hInL_T hpL hSingL_T
  have ⟨_, hMp_s, hMp_oS⟩ := tm_pair_ts mP mSing q hP_t hP_s hSg_t hSg_s hInL_S hpL hSingL_S
  have ⟨hAll_t, _⟩ := tm_comp_ts _ (tmMultiPairConv M) q hMp_t hMp_s hm_t hm_s hInL_T hMp_oT hOutL_T
  have ⟨_, hAll_s⟩ := tm_comp_ts _ (tmMultiPairConv M) q hMp_t hMp_s hm_t hm_s hInL_S hMp_oS hOutL_S
  constructor
  · dsimp only [tmSingleConv]; rw [tmSpecCongr_timeOf]
    have hmul : 10 ^ 6 * Cbase * BT = 10 ^ 6 * (Cbase * BT) := by ring
    linarith only [hAll_t, hmul, hW_BT, hBT_C, h1_BT]
  · dsimp only [tmSingleConv]; rw [tmSpecCongr_spaceOf]
    have hmul : 10 ^ 6 * Cbase * BS = 10 ^ 6 * (Cbase * BS) := by ring
    linarith only [hAll_s, hmul, hW_BS, hBS_C, h1_BS]

attribute [local irreducible] tmMultiPairConvXor tmSingleConv

end PrimeFinTM2.TM2.CompressedConvolution


