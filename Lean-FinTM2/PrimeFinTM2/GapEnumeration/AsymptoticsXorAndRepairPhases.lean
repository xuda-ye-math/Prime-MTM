import PrimeFinTM2.GapEnumeration.AsymptoticsEliminationOverAllIntervals
import PrimeFinTM2.GapEnumeration.GapStreamSyndromeXor
import PrimeFinTM2.GapEnumeration.BlockDecodeCertifyRepair

/-!
# Theorem 2: Totals for the Gap-Stream XOR and for Block Decoding, Certification and Repair

Proves:
1. `thm2_gapTapeXor_time_space_isBigO`: Phase 7 (`tmXorGapStreamIntoTape`) summed over
   `thm2AllIntervals p` is `=O[atTop] thm2TimeTarget ε` (all `ε > 0`) and peak space is
   `=O[atTop] thm2SpaceTarget`.
2. `thm2_overflow_rhs_le`: Under `eventually_thm2Params_basic`, the Markov overflow bound
   of `tmEvalCompressedInterval_overflow_le` / `tmEvalCompressedSegment_overflow_le` is
   `≤ N / (log1 N)^170`.
3. `thm2_crowdedW2Blocks_card_le`: Under `eventually_thm2Params_basic`, Selberg crowding
   (`crowdedW2Blocks_card_le`) with `R3 = 135 * R1 ≥ 135 * l2` gives
   `(crowdedW2Blocks X L p.W1 p.W2 p.R3).card ≤ N / (log1 N)^145`.
4. `thm2_blockRepair_time_space_isBigO`: Phase 8 (`tmDecodeCertifyInterval M`) summed over
   `thm2AllIntervals p` is `=O[atTop] thm2TimeTarget ε` (all `ε > 0`) and peak space is
   `=O[atTop] thm2SpaceTarget`.
-/

open Turing Computability Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section AsympBIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-! ## Section 1: Small Helpers (`gapStreamBits ≤ gapStreamSqBits`, `foldl max`, `flaggedW2Blocks`) -/

private lemma gapStreamBits_le_sqBits_add_head (gs : List ℕ) :
    gapStreamBits gs ≤ (natEnc (gs.headD 0)).length + 1 + gapStreamSqBits gs := by
  cases gs with
  | nil => simp [gapStreamBits, gapStreamSqBits]
  | cons x0 deltas =>
    rw [gapStreamBits_cons, gapStreamSqBits_cons]
    simp only [List.headD_cons]
    have hsc0 : (scNatEnc x0).length = (natEnc x0).length := rfl
    have hrest : gapStreamBits deltas ≤ (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum := by
      unfold gapStreamBits
      induction deltas with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsc : (scNatEnc d).length = (natEnc d).length := rfl
        have hsq : (natEnc d).length + 1 ≤ ((natEnc d).length + 1) ^ 2 := by nlinarith
        omega
    omega

private lemma gapDecode_length_eq (gs : List ℕ) :
    (gapDecode gs).length = gs.length := by
  cases gs with
  | nil => rfl
  | cons x0 ds =>
    simp only [gapDecode, List.length_cons]
    have haux : ∀ (acc : ℕ) (ls : List ℕ), (gapDecodeAux acc ls).length = ls.length := by
      intro acc ls; induction ls generalizing acc with
      | nil => rfl
      | cons d rest ih => simp only [gapDecodeAux, List.length_cons, ih]
    rw [haux]

private lemma foldl_max_cast_le {α : Type} (f : α → ℕ) (xs : List α) (B : ℝ)
    (hB : 0 ≤ B) (hall : ∀ x ∈ xs, (f x : ℝ) ≤ B) :
    (((xs.map f).foldl max 0 : ℕ) : ℝ) ≤ B := by
  have hgen : ∀ (a : ℕ) (ys : List ℕ), (a : ℝ) ≤ B → (∀ y ∈ ys, (y : ℝ) ≤ B) →
      ((ys.foldl max a : ℕ) : ℝ) ≤ B := by
    intro a ys; induction ys generalizing a with
    | nil => intro ha _; exact ha
    | cons z zs ih =>
      intro ha hall'
      exact ih (max a z) (by rw [Nat.cast_max]; exact max_le ha (hall' z List.mem_cons_self))
        (fun w hw => hall' w (List.mem_cons_of_mem z hw))
  refine hgen 0 _ (by rw [Nat.cast_zero]; exact hB) fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact hall x hx

private lemma flaggedW2Blocks_card_le_length (X L W₂ : ℕ) (F : List ℕ) :
    (flaggedW2Blocks X L W₂ F).card ≤ F.length := by
  unfold flaggedW2Blocks
  set S := (Finset.range (L / W₂)).filter (fun k => X / W₂ + k ∈ F)
  have hinj : Set.InjOn (fun k => X / W₂ + k) (S : Set ℕ) := by
    intro a _ b _ hab; dsimp only at hab; omega
  have hsub : S.image (fun k => X / W₂ + k) ⊆ F.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
  calc S.card = (S.image (fun k => X / W₂ + k)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ F.toFinset.card := Finset.card_le_card hsub
    _ ≤ F.length := List.toFinset_card_le F

private lemma list_sum_cast_le_of_bound {α : Type} (f : α → ℕ) (g : α → ℝ) (xs : List α)
    (h : ∀ x ∈ xs, (f x : ℝ) ≤ g x) :
    (((xs.map f).sum : ℕ) : ℝ) ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    exact add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem a hy))

/-! ## Section 2: Phase 7 (`tmXorGapStreamIntoTape`) Aggregated Time & Space Bounds -/

/-- Under `Thm2ConvCtx`, `thm2WorkWs p ≤ 20 * l2`. -/
private lemma ctx_workWs_hi
    {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    {N : ℕ} {Cm Mp κ' : ℝ} (c : Thm2ConvCtx M N Cm Mp κ') :
    (thm2WorkWs (computeSieveParams N) : ℝ) ≤ 20 * log2 (N : ℝ) := by
  set p := computeSieveParams N
  set l2 := log2 (N : ℝ)
  have hl2_pos : 0 < l2 := by linarith only [c.hl2]
  have hW1_R2 : (natEnc p.W1).length ≤ p.R2 := by
    have hlt : p.W1 ≤ 2 ^ p.R2 - 1 := computeSieveParams_W1_le_two_pow_R2_sub_one N
    have h1 : p.W1 < 2 ^ p.R2 := by
      have : 1 ≤ 2 ^ p.R2 := Nat.one_le_two_pow; omega
    rw [natEnc_length, Nat.size_le]; exact h1
  have hP_R2 : (natEnc p.irredF2).length ≤ p.R2 + 1 := by
    have hlt := (computeSieveParams_irredF2_spec N).2.1
    rw [natEnc_length, Nat.size_le]; exact hlt
  have hR2_len : (natEnc p.R2).length ≤ p.R2 := natEnc_length_le_self p.R2
  have hB1_len : ((natEnc p.B1).length : ℝ) ≤ 2 * l2 := by
    have h1 := scNatEnc_length_real_le_log2 p.B1
    have hcast : ((natEnc p.B1).length : ℝ) = ((scNatEnc p.B1).length : ℝ) := rfl
    have hB1_4 : (p.B1 : ℝ) + 1 ≤ l2 ^ 4 := by
      have h1000 : (1000 : ℝ) ≤ l2 := c.hl2
      have h2 : (10 ^ 6 : ℝ) ≤ l2 ^ 2 := by nlinarith only [h1000]
      nlinarith only [c.hB1_hi, h2, sq_nonneg l2]
    have hlog := Real.log_le_log (by positivity) hB1_4
    rw [Real.log_pow] at hlog; push_cast at hlog
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hl3_le : Real.log l2 ≤ l2 / 8 := by
      have h100 : Real.log 100 ≤ 5 := by
        have h100e : (100 : ℝ) ≤ Real.exp 5 := by
          have h5 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
          rw [← Real.exp_nat_mul] at h5; norm_num at h5; linarith only [h5]
        calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h100e
          _ = 5 := Real.log_exp 5
      have hdiv : Real.log l2 = Real.log (l2 / 100) + Real.log 100 := by
        have heq : l2 = (l2 / 100) * 100 := by ring
        conv_lhs => rw [heq]
        rw [Real.log_mul (by linarith only [c.hl2]) (by norm_num)]
      have hle := Real.log_le_sub_one_of_pos (show 0 < l2 / 100 by linarith only [c.hl2])
      linarith only [hdiv, hle, h100, c.hl2]
    have hdiv2 : Real.log ((p.B1 : ℝ) + 1) / Real.log 2 ≤ 8 * Real.log l2 := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog, hlog2_ge, Real.log_pos (by linarith only [c.hl2] : (1 : ℝ) < l2)]
    rw [hcast]; linarith only [h1, hdiv2, hl3_le, c.hl2]
  have hnat : thm2WorkWs p ≤ 3 * p.R2 + (natEnc p.B1).length + 5 := by
    unfold thm2WorkWs; omega
  have hcast : (thm2WorkWs p : ℝ) ≤ 3 * (p.R2 : ℝ) + ((natEnc p.B1).length : ℝ) + 5 := by exact_mod_cast hnat
  linarith only [hcast, c.hR2_hi, hB1_len, c.hl2]

set_option maxHeartbeats 600000 in
/-- **Master Phase 7 Time & Space Bounds (`tmXorGapStreamIntoTape` over all intervals in `thm2AllIntervals`):**
For any syndrome-tape family `T_for` of exact length `(L / W1) * B1` and prime-tape family `P_for`
supplying strictly increasing primes `< X`, summing `tmXorGapStreamIntoTape.timeOf` over all
intervals in `thm2AllIntervals` is `=O[atTop] thm2TimeTarget ε`, and peak space is
`=O[atTop] thm2SpaceTarget`. -/
theorem thm2_gapTapeXor_time_space_isBigO
    {κ : ℝ} (hκ : 0 < κ) {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    (T_for : ℕ → ℕ → ℕ → FlatSyndromeTape)
    (hT_len : ∀ᶠ N : ℕ in atTop, ∀ iv ∈ thm2AllIntervals (computeSieveParams N),
      (T_for N iv.1 iv.2).length = (iv.2 / (computeSieveParams N).W1) * (computeSieveParams N).B1)
    (P_for : ℕ → ℕ → List ℕ)
    (hP_spec : ∀ N X, (gapDecode (P_for N X)).Pairwise (· < ·) ∧ ∀ q ∈ gapDecode (P_for N X), q.Prime ∧ q < X) :
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ =>
        let p := computeSieveParams N
        ((((thm2AllIntervals p).map fun iv =>
          tmXorGapStreamIntoTape.timeOf
            (T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
              elimOddSquares iv.1 (iv.1 + iv.2) (P_for N iv.1)))).sum : ℕ) : ℝ))
        =O[atTop] thm2TimeTarget ε) ∧
    ((fun N : ℕ =>
        let p := computeSieveParams N
        ((((thm2AllIntervals p).map fun iv =>
          tmXorGapStreamIntoTape.spaceOf
            (T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
              elimOddSquares iv.1 (iv.1 + iv.2) (P_for N iv.1)))).foldl max 0 : ℕ) : ℝ))
        =O[atTop] thm2SpaceTarget) := by
  obtain ⟨Cx, hCx⟩ := tmXorGapStreamIntoTape_bounds
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  have hEv : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ((((thm2AllIntervals p).map fun iv =>
        tmXorGapStreamIntoTape.timeOf
          (T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
            elimOddSquares iv.1 (iv.1 + iv.2) (P_for N iv.1)))).sum : ℕ) : ℝ) ≤
        ((Cx : ℝ) + 1) * 10 ^ 12 * ((N : ℝ) * l2 ^ 5 / l1) ∧
      ((((thm2AllIntervals p).map fun iv =>
        tmXorGapStreamIntoTape.spaceOf
          (T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
            elimOddSquares iv.1 (iv.1 + iv.2) (P_for N iv.1)))).foldl max 0 : ℕ) : ℝ) ≤
        ((Cx : ℝ) + 1) * 10 ^ 11 * ((N : ℝ) * l2 / l1) := by
    filter_upwards [hCtx_ev, hT_len] with N c hTlen
    set p := computeSieveParams N
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    set W := thm2WorkW p; set Ws := thm2WorkWs p
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
    have hl1_pos : 0 < l1 := by linarith only [c.hl1]
    have hl2_pos : 0 < l2 := by linarith only [c.hl2]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
    have hW1_pos : 1 ≤ p.W1 := hg.2.2.2.1
    have hWs_le_W : Ws ≤ W := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWs_pos : 1 ≤ Ws := by unfold Ws thm2WorkWs; omega
    have hW_pos : 1 ≤ W := le_trans hWs_pos hWs_le_W
    have hWs_hi : (Ws : ℝ) ≤ 20 * l2 := ctx_workWs_hi c
    have hW_enc_n : (natEnc p.n).length ≤ W := by
      have h1 : (natEnc p.n).length ≤ thm2ConvBitN p := by unfold thm2ConvBitN; omega
      have h2 : thm2ConvBitN p ≤ W := by unfold W thm2WorkW; omega
      omega
    have hall := thm2AllIntervals_spec c
    have hW1_pos_R : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast (show 0 < p.W1 by omega)
    -- Per-interval time & space bounds
    have hpt : ∀ iv ∈ thm2AllIntervals p,
        let gs := elimOddSquares iv.1 (iv.1 + iv.2) (P_for N iv.1)
        let inp : PointXorIn := (T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))), gs))
        (tmXorGapStreamIntoTape.timeOf inp : ℝ) ≤
          ((Cx : ℝ) + 1) * 10 ^ 11 * ((iv.2 : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2) ∧
        (tmXorGapStreamIntoTape.spaceOf inp : ℝ) ≤
          ((Cx : ℝ) + 1) * 10 ^ 11 * ((N : ℝ) * l2 / l1) := by
      intro iv hiv gs inp
      have hsp := hall.2.2.2 iv hiv
      dsimp only at hsp
      rcases hsp with ⟨_, hL_pos, hX'_le, _, _, _, _, _, _, hW1_L, hL_L1, hL_big, hlogL0⟩
      set X := iv.1; set L := iv.2; set X' := X + L
      change X + L ≤ p.n at hX'_le
      have hgs_dec : gapDecode gs = oddSquarePrimesIn 3 X X' (gapDecode (P_for N X)) :=
        gapDecode_elimOddSquaresFrom 3 X X' (P_for N X)
      have hgs_mem : ∀ x ∈ gapDecode gs, X ≤ x ∧ x < X' := by
        intro x hx; rw [hgs_dec] at hx
        rcases mem_oddSquarePrimesIn.mp hx with ⟨_, _, _, _, _, _, hlo, hhi, _⟩
        exact ⟨hlo, hhi⟩
      have hX_W : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (by omega : X ≤ p.n)) hW_enc_n
      have hL_W : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (by omega : L ≤ p.n)) hW_enc_n
      have hX'_W : (natEnc X').length ≤ W := le_trans (natEnc_length_mono hX'_le) hW_enc_n
      have hW1_Ws : (natEnc p.W1).length ≤ Ws := by unfold Ws thm2WorkWs; omega
      have hB1_Ws : (natEnc p.B1).length ≤ Ws := by unfold Ws thm2WorkWs; omega
      have hR2_Ws : (natEnc p.R2).length ≤ Ws := by unfold Ws thm2WorkWs; omega
      have hPf2_Ws : (natEnc p.irredF2).length ≤ Ws := by unfold Ws thm2WorkWs; omega
      have hbd := hCx X L p.W1 p.B1 p.R2 p.irredF2 W Ws (T_for N X L) gs
        hW_pos hWs_pos hWs_le_W hW1_pos hW1_L (hTlen iv hiv)
        hX_W hL_W hX'_W hW1_Ws hB1_Ws hR2_Ws hPf2_Ws hgs_mem
      -- Bound `gs.length` via `oddSquarePrimesIn_length_le`
      have hgs_len : (gs.length : ℝ) ≤ 320 * (L : ℝ) / l1 + 20 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
        have hlen_eq : gs.length = (oddSquarePrimesIn 3 X X' (gapDecode (P_for N X))).length := by
          rw [← gapDecode_length_eq gs, hgs_dec]
        have hP_nd : (gapDecode (P_for N X)).Nodup := (hP_spec N X).1.imp ne_of_lt
        have hP_pr : ∀ q ∈ gapDecode (P_for N X), q.Prime := fun q hq => ((hP_spec N X).2 q hq).1
        have hole := oddSquarePrimesIn_length_le (A := 3) (X := X) (Δ := L) (by omega) hP_nd hP_pr hL_big
        rw [hlen_eq]
        have hlog_div : 40 * (L : ℝ) / Real.log ((L : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) ≤ 320 * (L : ℝ) / l1 := by
          have h1 := div_le_div_of_nonneg_left (show 0 ≤ 40 * (L : ℝ) by positivity) (by linarith only [hl1_pos] : 0 < l1 / 8) hlogL0
          have hrew : 40 * (L : ℝ) / (l1 / 8) = 320 * (L : ℝ) / l1 := by field_simp [hl1_pos.ne']; ring
          linarith only [h1, hrew]
        have hX'_R : (X' : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX'_le) c.hn_hi
        have hX34 : (X' : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg X') hX'_R (by norm_num : (0 : ℝ) ≤ 3 / 4)
          rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
          have h234 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
            calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have hm := mul_le_mul_of_nonneg_right h234 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
          linarith only [h1, hm]
        have hX12 : Real.sqrt (X' : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow]
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg X') hX'_R (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
          have h212 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h12_34 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          have hm := mul_le_mul h212 h12_34 (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)) (by norm_num)
          linarith only [h1, hm]
        have hN34_1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
        dsimp only [X'] at hole hlog_div hX34 hX12 ⊢
        push_cast at hole hlog_div hX34 hX12
        linarith only [hole, hlog_div, hX34, hX12, hN34_1]
      -- Bound `gapStreamSqBits gs` via 2-case split on `m = max 1 gs.length` at `L / l1^4`
      have hsq_bits : (gapStreamSqBits gs : ℝ) ≤
          2 * 10 ^ 6 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) := by
        have hjen := gapStreamSqBits_le_jensen hgs_mem
        set m := max 1 gs.length
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left 1 gs.length)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm1]
        have hN34_1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
        by_cases hsmall : (m : ℝ) ≤ (L : ℝ) / l1 ^ 4
        · have hLm : (L : ℝ) / (m : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
            have hL2N : (L : ℝ) ≤ 2 * (N : ℝ) :=
              le_trans (Nat.cast_le.mpr (by omega : L ≤ p.n)) c.hn_hi
            have hdiv : (L : ℝ) / (m : ℝ) ≤ (L : ℝ) := div_le_self (Nat.cast_nonneg L) hm1
            have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
            nlinarith only [hdiv, hL2N, h1000]
          have hlog : Real.log ((L : ℝ) / (m : ℝ) + 2) + 2 ≤ 3 * l1 := by
            have h1 := Real.log_le_log (by positivity) hLm
            rw [Real.log_pow] at h1; push_cast at h1
            have hl1_eq : Real.log (N : ℝ) = l1 := rfl
            rw [hl1_eq] at h1; linarith only [h1, c.hl1]
          have hlog_nn : 0 ≤ Real.log ((L : ℝ) / (m : ℝ) + 2) + 2 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / (m : ℝ) + 2 by linarith only [div_nonneg (Nat.cast_nonneg L) hm_pos.le])
            linarith
          have hsq : (Real.log ((L : ℝ) / (m : ℝ) + 2) + 2) ^ 2 ≤ 9 * l1 ^ 2 := by
            nlinarith only [hlog, hlog_nn, hl1_pos]
          have hm1' := mul_le_mul hsmall hsq (sq_nonneg _) (by positivity)
          have hrew : (L : ℝ) / l1 ^ 4 * (9 * l1 ^ 2) = 9 * ((L : ℝ) / l1 ^ 2) := by
            field_simp [hl1_pos.ne']
          have hL_le : (L : ℝ) / l1 ^ 2 ≤ (L : ℝ) * l2 ^ 2 / l1 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hl1_pos) hl1_pos]
            have h2 : (L : ℝ) * l1 ≤ (L : ℝ) * l2 ^ 2 * l1 ^ 2 := by
              have h1 : (1 : ℝ) ≤ l2 ^ 2 := by nlinarith only [c.hl2]
              have h2' : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
              have ha : l1 ≤ l2 ^ 2 * l1 ^ 2 := by nlinarith only [h1, h2', hl1_pos]
              have hm2 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg L)
              linarith only [hm2, show (L : ℝ) * (l2 ^ 2 * l1 ^ 2) = (L : ℝ) * l2 ^ 2 * l1 ^ 2 by ring]
            exact h2
          have hnn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by positivity
          have hnnL : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
          have h128 := mul_le_mul_of_nonneg_left hm1' (by norm_num : (0 : ℝ) ≤ 128)
          dsimp only at hjen
          linarith only [hjen, h128, hrew, hL_le, hnn, hnnL]
        · push Not at hsmall
          have hLm : (L : ℝ) / (m : ℝ) + 2 ≤ l1 ^ 5 := by
            have h1 : (L : ℝ) / (m : ℝ) ≤ l1 ^ 4 := by
              rw [div_le_iff₀ hm_pos]
              have h2 := (div_lt_iff₀ (pow_pos hl1_pos 4)).mp hsmall
              linarith only [h2, show (m : ℝ) * l1 ^ 4 = l1 ^ 4 * (m : ℝ) by ring]
            have h45 : l1 ^ 4 + 2 ≤ l1 ^ 5 := by
              have h1' : (1 : ℝ) ≤ l1 ^ 4 := one_le_pow₀ (by linarith only [c.hl1])
              have h5 : l1 ^ 4 * l1 = l1 ^ 5 := by ring
              have hm := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ l1 by linarith only [c.hl1]) (pow_nonneg hl1_pos.le 4)
              linarith only [h1', h5, hm]
            linarith only [h1, h45]
          have hlog : Real.log ((L : ℝ) / (m : ℝ) + 2) + 2 ≤ 6 * l2 := by
            have h1 := Real.log_le_log (by positivity) hLm
            rw [Real.log_pow] at h1; push_cast at h1
            change Real.log ((L : ℝ) / (m : ℝ) + 2) ≤ 5 * l2 at h1
            linarith only [h1, c.hl2]
          have hlog_nn : 0 ≤ Real.log ((L : ℝ) / (m : ℝ) + 2) + 2 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) / (m : ℝ) + 2 by linarith only [div_nonneg (Nat.cast_nonneg L) hm_pos.le])
            linarith
          have hsq : (Real.log ((L : ℝ) / (m : ℝ) + 2) + 2) ^ 2 ≤ 36 * l2 ^ 2 := by
            nlinarith only [hlog, hlog_nn, hl2_pos]
          have hm_le : (m : ℝ) ≤ 320 * (L : ℝ) / l1 + 21 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
            have h1 : (m : ℝ) ≤ (gs.length : ℝ) + 1 := by exact_mod_cast (show max 1 gs.length ≤ gs.length + 1 by omega)
            linarith only [h1, hgs_len, hN34_1]
          have hprod := mul_le_mul hm_le hsq (sq_nonneg _) (by positivity)
          have h128 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 128)
          have hnnA : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
          have hnnB : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by positivity
          dsimp only at hjen
          linarith only [hjen, h128, hnnA, hnnB,
            show 128 * ((320 * (L : ℝ) / l1 + 21 * (N : ℝ) ^ ((3 : ℝ) / 4)) * (36 * l2 ^ 2)) =
              1474560 * ((L : ℝ) * l2 ^ 2 / l1) + 96768 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) by ring]
      have hbits_le : (gapStreamBits gs : ℝ) ≤
          2 * 10 ^ 6 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) + 4000 * l1 := by
        have hhd_le : (natEnc (gs.headD 0)).length + 1 ≤ W := by
          cases hgs_eq : gs with
          | nil => simp [natEnc_zero]; omega
          | cons x0 ds =>
            simp only [List.headD_cons]
            have hx0_mem : x0 ∈ gapDecode gs := by rw [hgs_eq]; simp [gapDecode]
            have hx0_le : x0 ≤ p.n := by have := (hgs_mem x0 hx0_mem).2; omega
            exact le_trans (Nat.succ_le_succ (natEnc_length_mono hx0_le)) (by unfold W thm2WorkW thm2ConvBitN; omega)
        have h1 : (gapStreamBits gs : ℝ) ≤ (W : ℝ) + (gapStreamSqBits gs : ℝ) := by
          have := le_trans (gapStreamBits_le_sqBits_add_head gs) (Nat.add_le_add_right hhd_le _)
          exact_mod_cast this
        linarith only [h1, c.hW_hi, hsq_bits]
      have hbits_le' : (gapStreamBits gs : ℝ) ≤
          3 * 10 ^ 6 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) := by
        have hl1_N34 : l1 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by
          have h1 : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := le_trans (le_self_pow₀ (by linarith only [c.hl1]) (by decide)) c.h150
          have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          have h3 : (1 : ℝ) ≤ l2 ^ 2 := by nlinarith only [c.hl2]
          have hm := le_mul_of_one_le_right (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4)) h3
          linarith only [h1, h2, hm]
        have hnnL : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
        have hnnN : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by positivity
        linarith only [hbits_le, hl1_N34, hnnL, hnnN]
      -- Common building blocks
      have hLW1 : ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 2000 * ((L : ℝ) / l1) + 1 := by
        have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by
          rw [le_div_iff₀ hW1_pos_R]; exact_mod_cast Nat.div_mul_le_self L p.W1
        have h2 : (L : ℝ) / (p.W1 : ℝ) ≤ (L : ℝ) / (l1 / 2000) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by linarith only [hl1_pos]) c.hW1_lo
        have hrew : (L : ℝ) / (l1 / 2000) = 2000 * ((L : ℝ) / l1) := by field_simp [hl1_pos.ne']
        linarith only [h1, h2, hrew]
      have hB1p1 : (p.B1 : ℝ) + 1 ≤ 10001 * l2 ^ 2 := by
        have : (1 : ℝ) ≤ l2 ^ 2 := by nlinarith only [c.hl2]
        linarith only [c.hB1_hi, this]
      have hN34_1 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
      have hLW1_B1 : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) ≤
          3 * 10 ^ 7 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) := by
        have hm := mul_le_mul hLW1 hB1p1 (by positivity) (by positivity)
        have h1 : 10001 * l2 ^ 2 ≤ 10001 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) := by
          have := le_mul_of_one_le_left (sq_nonneg l2) hN34_1
          linarith only [this, show 10001 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) = 10001 * (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 by ring]
        have hnnA : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
        have hnnB : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by positivity
        linarith only [hm, h1, hnnA, hnnB,
          show (2000 * ((L : ℝ) / l1) + 1) * (10001 * l2 ^ 2) =
            20002000 * ((L : ℝ) * l2 ^ 2 / l1) + 10001 * l2 ^ 2 by ring]
      have hgs1_B1 : ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) ≤
          4 * 10 ^ 6 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) := by
        have h1 : (gs.length : ℝ) + 1 ≤ 320 * (L : ℝ) / l1 + 21 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          linarith only [hgs_len, hN34_1]
        have hm := mul_le_mul h1 hB1p1 (by positivity) (by positivity)
        have hnnA : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
        have hnnB : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by positivity
        linarith only [hm, hnnA, hnnB,
          show (320 * (L : ℝ) / l1 + 21 * (N : ℝ) ^ ((3 : ℝ) / 4)) * (10001 * l2 ^ 2) =
            3200320 * ((L : ℝ) * l2 ^ 2 / l1) + 210021 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) by ring]
      have hCx_le : (Cx : ℝ) ≤ (Cx : ℝ) + 1 := by linarith
      refine ⟨?_, ?_⟩
      · -- Time bound
        set BT_r : ℝ := (L : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2
        have h25 : l2 ^ 2 ≤ l2 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide)
        have h35 : l2 ^ 3 ≤ l2 ^ 5 := pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide)
        have hL25 : (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 ≤ BT_r := by
          have ha := mul_le_mul_of_nonneg_left h25 (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
          have hb := mul_le_mul_of_nonneg_left h25 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
          dsimp only [BT_r]; linarith only [ha, hb, sq_nonneg l1,
            show (L : ℝ) / l1 * l2 ^ 2 = (L : ℝ) * l2 ^ 2 / l1 by ring,
            show (L : ℝ) / l1 * l2 ^ 5 = (L : ℝ) * l2 ^ 5 / l1 by ring]
        have hL35 : (L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 3 ≤ BT_r := by
          have ha := mul_le_mul_of_nonneg_left h35 (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
          have hb := mul_le_mul_of_nonneg_left h35 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
          dsimp only [BT_r]; linarith only [ha, hb, sq_nonneg l1,
            show (L : ℝ) / l1 * l2 ^ 3 = (L : ℝ) * l2 ^ 3 / l1 by ring,
            show (L : ℝ) / l1 * l2 ^ 5 = (L : ℝ) * l2 ^ 5 / l1 by ring]
        have hW2 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * BT_r := by
          have h1 : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W, hl1_pos]
          have h2 : l1 ^ 2 ≤ BT_r := by dsimp only [BT_r]; linarith only [show 0 ≤ (L : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 by positivity]
          linarith only [h1, h2]
        have hbits_Ws : (gapStreamBits gs : ℝ) * (Ws : ℝ) ≤ 6 * 10 ^ 7 * BT_r := by
          have hm := mul_le_mul hbits_le' hWs_hi (Nat.cast_nonneg Ws) (by positivity)
          have hrew : 3 * 10 ^ 6 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) * (20 * l2) =
              6 * 10 ^ 7 * ((L : ℝ) * l2 ^ 3 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 3) := by ring
          linarith only [hm, hrew, hL35]
        have hgs_Ws3 : ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 ≤ 4 * 10 ^ 10 * BT_r := by
          have hWs3 : (Ws : ℝ) ^ 3 ≤ 8000 * l2 ^ 3 := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Ws) hWs_hi 3
            linarith only [h1, show (20 * l2) ^ 3 = 8000 * l2 ^ 3 by ring]
          have hm := mul_le_mul hgs1_B1 hWs3 (by positivity) (by positivity)
          have hrew : 4 * 10 ^ 6 * ((L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2) * (8000 * l2 ^ 3) =
              3.2 * 10 ^ 10 * ((L : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5) := by ring
          have h5 : (L : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 ≤ BT_r := by
            dsimp only [BT_r]; linarith only [sq_nonneg l1]
          have hBT_nn : 0 ≤ BT_r := by dsimp only [BT_r]; positivity
          linarith only [hm, hrew, h5, hBT_nn]
        have hBT_sum : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + (W : ℝ) ^ 2 + (gapStreamSqBits gs : ℝ) +
            (gapStreamBits gs : ℝ) * (Ws : ℝ) + ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 ≤
            10 ^ 11 * BT_r := by
          have hBT_nn : 0 ≤ BT_r := by dsimp only [BT_r]; positivity
          linarith only [hLW1_B1, hW2, hsq_bits, hbits_Ws, hgs_Ws3, hL25, hBT_nn]
        have htR : (tmXorGapStreamIntoTape.timeOf inp : ℝ) ≤
            (Cx : ℝ) * ((((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + (W : ℝ) ^ 2 + (gapStreamSqBits gs : ℝ) +
              (gapStreamBits gs : ℝ) * (Ws : ℝ) + ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) * (Ws : ℝ) ^ 3) := by
          have h := Nat.cast_le (α := ℝ).mpr hbd.1; push_cast at h; exact h
        have hLHS_nn : 0 ≤ (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + (W : ℝ) ^ 2 + (gapStreamSqBits gs : ℝ) +
            (gapStreamBits gs : ℝ) * (Ws : ℝ) + ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) * (Ws : ℝ) ^ 3 := by
          have : 0 ≤ ((((L / p.W1 + 1) * (p.B1 + 1) + W ^ 2 + gapStreamSqBits gs +
              gapStreamBits gs * Ws + (gs.length + 1) * (p.B1 + 1) * Ws ^ 3 : ℕ) : ℝ)) := Nat.cast_nonneg _
          push_cast at this; exact this
        have hmul := mul_le_mul hCx_le hBT_sum hLHS_nn (by linarith only [Nat.cast_nonneg (α := ℝ) Cx])
        linarith only [htR, hmul, show ((Cx : ℝ) + 1) * (10 ^ 11 * BT_r) = ((Cx : ℝ) + 1) * 10 ^ 11 * BT_r by ring]
      · -- Space bound
        set S : ℝ := (N : ℝ) * l2 / l1
        have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
        have hL_S : (L : ℝ) * l2 ^ 2 / l1 ≤ 4 * S := by
          have hLR : (L : ℝ) ≤ 4 * (N : ℝ) / l2 := le_trans (by exact_mod_cast hL_L1) c.hL1_hi
          have hm := mul_le_mul_of_nonneg_right hLR (div_nonneg (sq_nonneg l2) hl1_pos.le)
          have hrew1 : (L : ℝ) * (l2 ^ 2 / l1) = (L : ℝ) * l2 ^ 2 / l1 := by ring
          have hrew2 : 4 * (N : ℝ) / l2 * (l2 ^ 2 / l1) = 4 * S := by
            dsimp only [S]; field_simp [hl2_pos.ne', hl1_pos.ne']
          linarith only [hm, hrew1, hrew2]
        have hN34_S : (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 ≤ S := by
          have h1 : l1 * l2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
            have h12 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
            have h2150 : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            linarith only [h12, h2150, c.h150]
          have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
          have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
          have h2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 ≤ (N : ℝ) * l2 / l1 := by
            rw [le_div_iff₀ hl1_pos]
            have h3 := mul_le_mul_of_nonneg_right (by linarith only [hm, hadd] : (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 * l2) ≤ (N : ℝ)) hl2_pos.le
            linarith only [h3, show (N : ℝ) ^ ((3 : ℝ) / 4) * (l1 * l2) * l2 = (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 * l1 by ring]
          exact h2
        have hW_S : (W : ℝ) ≤ 4000 * S := by
          have hl1_S : l1 ≤ S := by
            have h1 : l1 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 2 := by
              have hl1_150 : l1 ≤ l1 ^ 150 := le_self_pow₀ (by linarith only [c.hl1]) (by decide)
              have h14_34 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              have h2 : l1 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by linarith only [hl1_150, c.h150, h14_34]
              exact le_trans h2 (le_mul_of_one_le_right (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4)) (by nlinarith only [c.hl2]))
            linarith only [h1, hN34_S]
          linarith only [c.hW_hi, hl1_S]
        have hB1Ws_S : ((p.B1 : ℝ) + 1) * (Ws : ℝ) ≤ 3 * 10 ^ 5 * S := by
          have hm := mul_le_mul hB1p1 hWs_hi (Nat.cast_nonneg Ws) (by positivity)
          have hl23_S : l2 ^ 3 ≤ S := by
            have h1 : l2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
              have h2 : l2 ≤ l1 ^ 150 := le_trans c.hl2_le_l1 (le_self_pow₀ (by linarith only [c.hl1]) (by decide))
              have h14_34 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              linarith only [h2, c.h150, h14_34]
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg l2)
            linarith only [h2, hN34_S, show l2 * l2 ^ 2 = l2 ^ 3 by ring]
          linarith only [hm, hl23_S, show 10001 * l2 ^ 2 * (20 * l2) = 200020 * l2 ^ 3 by ring, hS_nn]
        have hBS_sum : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + (W : ℝ) + (gapStreamBits gs : ℝ) +
            ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (Ws : ℝ) ≤ 10 ^ 11 * S := by
          linarith only [hLW1_B1, hW_S, hbits_le', hgs1_B1, hB1Ws_S, hL_S, hN34_S, hS_nn]
        have hsR : (tmXorGapStreamIntoTape.spaceOf inp : ℝ) ≤
            (Cx : ℝ) * ((((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + (W : ℝ) + (gapStreamBits gs : ℝ) +
              ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (Ws : ℝ)) := by
          have h := Nat.cast_le (α := ℝ).mpr hbd.2; push_cast at h; exact h
        have hRHS_nn : 0 ≤ (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.B1 : ℝ) + 1) + (W : ℝ) + (gapStreamBits gs : ℝ) +
            ((gs.length : ℝ) + 1) * ((p.B1 : ℝ) + 1) + ((p.B1 : ℝ) + 1) * (Ws : ℝ) := by
          have : 0 ≤ ((((L / p.W1 + 1) * (p.B1 + 1) + W + gapStreamBits gs +
              (gs.length + 1) * (p.B1 + 1) + (p.B1 + 1) * Ws : ℕ) : ℝ)) := Nat.cast_nonneg _
          push_cast at this; exact this
        have hmul := mul_le_mul hCx_le hBS_sum hRHS_nn (by linarith only [Nat.cast_nonneg (α := ℝ) Cx])
        linarith only [hsR, hmul, show ((Cx : ℝ) + 1) * (10 ^ 11 * S) = ((Cx : ℝ) + 1) * 10 ^ 11 * S by ring]
    refine ⟨?_, ?_⟩
    · -- Sum per-interval time bounds
      have hsum1 := list_sum_cast_le_of_bound
        (fun iv : ℕ × ℕ => tmXorGapStreamIntoTape.timeOf
          (T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
            elimOddSquares iv.1 (iv.1 + iv.2) (P_for N iv.1))))
        (fun iv : ℕ × ℕ => ((Cx : ℝ) + 1) * 10 ^ 11 * ((iv.2 : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2))
        (thm2AllIntervals p) (fun iv hiv => (hpt iv hiv).1)
      have hmap_sum : ((thm2AllIntervals p).map fun iv =>
          ((Cx : ℝ) + 1) * 10 ^ 11 * ((iv.2 : ℝ) * l2 ^ 5 / l1 + (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2)).sum =
          ((Cx : ℝ) + 1) * 10 ^ 11 *
            ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 5 / l1 +
            ((Cx : ℝ) + 1) * 10 ^ 11 * ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2) := by
        set ivs := thm2AllIntervals p; clear_value ivs; clear * -
        induction ivs with
        | nil => simp
        | cons iv rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]; ring
      have hA : ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 5 / l1 ≤ 2 * ((N : ℝ) * l2 ^ 5 / l1) := by
        have hm := mul_le_mul_of_nonneg_right hall.2.1 (div_nonneg (pow_nonneg hl2_pos.le 5) hl1_pos.le)
        linarith only [hm,
          show ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * (l2 ^ 5 / l1) =
            ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 5 / l1 by ring,
          show 2 * (N : ℝ) * (l2 ^ 5 / l1) = 2 * ((N : ℝ) * l2 ^ 5 / l1) by ring]
      have hB : ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2) ≤
          7 * ((N : ℝ) * l2 ^ 5 / l1) := by
        have h1 := mul_le_mul_of_nonneg_right hall.1 (show 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2 by positivity)
        have hl1_2 : l1 ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
          le_trans (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) c.h150
        have hadd : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        have h2 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ≤ (N : ℝ) / l1 := by
          rw [le_div_iff₀ hl1_pos]
          have := mul_le_mul_of_nonneg_left hl1_2 (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
          linarith only [this, hadd, show (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l1 = (N : ℝ) ^ ((3 : ℝ) / 4) * l1 ^ 2 by ring]
        have h3 : l1 ^ 3 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * l1 := by
          have h3_150 : l1 ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
            le_trans (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) c.h150
          have h14_34 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          have h4 := le_mul_of_one_le_right (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4)) (by linarith only [c.hl1] : (1 : ℝ) ≤ l1)
          linarith only [h3_150, h14_34, h4]
        have h5 : (N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 5 ≤ (N : ℝ) * l2 ^ 5 / l1 := by
          have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hl2_pos.le 5)
          linarith only [this, show (N : ℝ) / l1 * l2 ^ 5 = (N : ℝ) * l2 ^ 5 / l1 by ring]
        have h6 : 6 * l1 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2) =
            6 * ((N : ℝ) ^ ((3 : ℝ) / 4) * l1 * l2 ^ 5) + 6 * l1 ^ 3 := by ring
        have h4' : 6 * l1 ^ 3 ≤ (N : ℝ) * l2 ^ 5 / l1 := by
          have h5' : 6 * ((N : ℝ) / l1) ≤ (N : ℝ) * l2 ^ 5 / l1 := by
            have hl25 : (6 : ℝ) ≤ l2 ^ 5 := by
              have h10 : (10 : ℝ) ≤ l2 := by linarith only [c.hl2]
              calc (6 : ℝ) ≤ (10 : ℝ) ^ 5 := by norm_num
                _ ≤ l2 ^ 5 := pow_le_pow_left₀ (by norm_num) h10 5
            have := mul_le_mul_of_nonneg_left hl25 (div_nonneg hN_pos.le hl1_pos.le)
            linarith only [this, show (N : ℝ) / l1 * l2 ^ 5 = (N : ℝ) * l2 ^ 5 / l1 by ring,
              show (N : ℝ) / l1 * 6 = 6 * ((N : ℝ) / l1) by ring]
          linarith only [h3, h2, h5']
        have hnn : 0 ≤ (N : ℝ) * l2 ^ 5 / l1 := by positivity
        linarith only [h1, h6, h5, h4', hnn]
      rw [hmap_sum] at hsum1
      have hCx1_nn : 0 ≤ ((Cx : ℝ) + 1) * 10 ^ 11 := by positivity
      have hAB := mul_le_mul_of_nonneg_left (show ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 5 / l1 +
          ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2) ≤ 9 * ((N : ℝ) * l2 ^ 5 / l1) by
        linarith only [hA, hB]) hCx1_nn
      have hnn : 0 ≤ ((Cx : ℝ) + 1) * ((N : ℝ) * l2 ^ 5 / l1) := by positivity
      linarith only [hsum1, hAB, hnn,
        show ((Cx : ℝ) + 1) * 10 ^ 11 * ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 5 / l1 +
            ((Cx : ℝ) + 1) * 10 ^ 11 * ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2) =
          ((Cx : ℝ) + 1) * 10 ^ 11 * (((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 5 / l1 +
            ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) ^ ((3 : ℝ) / 4) * l2 ^ 5 + l1 ^ 2)) by ring,
        show ((Cx : ℝ) + 1) * 10 ^ 11 * (9 * ((N : ℝ) * l2 ^ 5 / l1)) = 9 * 10 ^ 11 * (((Cx : ℝ) + 1) * ((N : ℝ) * l2 ^ 5 / l1)) by ring,
        show ((Cx : ℝ) + 1) * 10 ^ 12 * ((N : ℝ) * l2 ^ 5 / l1) = 10 ^ 12 * (((Cx : ℝ) + 1) * ((N : ℝ) * l2 ^ 5 / l1)) by ring]
    · -- Peak space via `foldl_max_cast_le`
      exact foldl_max_cast_le _ _ _ (by positivity) fun iv hiv => (hpt iv hiv).2
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hsub := isBigO_N_div_polyLog_gapTime (a := 5) (b := 1) (by norm_num) hε
    refine IsBigO.trans (IsBigO.of_bound (((Cx : ℝ) + 1) * 10 ^ 12) ?_) hsub
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    have hp5 : (log2 (N : ℝ)) ^ (5 : ℝ) = (log2 (N : ℝ)) ^ 5 := by norm_cast
    have hp1 : (log1 (N : ℝ)) ^ (1 : ℝ) = log1 (N : ℝ) := Real.rpow_one _
    rw [hp5, hp1, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.1
  · refine IsBigO.of_bound (((Cx : ℝ) + 1) * 10 ^ 11) ?_
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2

/-! ## Section 3: Overflow Flag Bound & Selberg Crowded-Block Bound -/

/-- Under `eventually_thm2Params_basic`, the Markov overflow bound of `tmEvalCompressedInterval_overflow_le`
is `≤ N / (log1 N)^170`. -/
lemma thm2_overflow_rhs_le :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      72 * (p.B2 : ℝ) * ((2 * p.n : ℝ) * (Real.log (2 * p.n : ℝ) + 1) ^ 3) /
        ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 170 := by
  filter_upwards [eventually_thm2Params_basic] with N hb
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  rcases hb with ⟨hN, hl1, hl2, _, hguard, _, hn_hi, _, _, _, _, _, _, _, _, _, hB2_hi, _, hW1_hi, _⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hW1_pos : (0 : ℝ) < (p.W1 : ℝ) := by
    have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
    exact_mod_cast (show 0 < p.W1 by have := hg.2.2.2.1; omega)
  -- `p.R4 = 142 * p.R1 ≥ 142 * l2`
  have hR4_ge : 142 * l2 ≤ (p.R4 : ℝ) := by
    have hR4_eq : p.R4 = 142 * p.R1 := by
      dsimp only [p]; unfold computeSieveParams cParam; rfl
    have hN1_ge1 : 1 ≤ p.N1hat := by
      have hg := (thm2FastGuard_eq_true_iff N p).mp hguard; exact hg.2.2.1
    have hN1_ge_l1 : l1 ≤ (p.N1hat : ℝ) := computeSieveParams_N1hat_ge_log1 (by omega)
    have hN2_ge_l2 : l2 ≤ (p.N2hat : ℝ) := by
      have h1 := computeSieveParams_N2hat_ge_log hN1_ge1
      have h2 : l2 ≤ Real.log (p.N1hat : ℝ) := Real.log_le_log hl1_pos hN1_ge_l1
      linarith only [h1, h2]
    have hR1_ge : l2 ≤ (p.R1 : ℝ) := le_trans hN2_ge_l2 (by exact_mod_cast computeSieveParams_N2hat_le_R1 N)
    rw [hR4_eq]; push_cast; linarith only [hR1_ge]
  -- `2 ^ p.R4 ≥ l1 ^ 98` (since `log 2 ≥ 0.693`, `0.693 * 142 = 98.406 ≥ 98`)
  have h2R4_ge : l1 ^ 98 ≤ (2 : ℝ) ^ p.R4 := by
    have hlog2 : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : 98 * l2 ≤ (p.R4 : ℝ) * Real.log 2 := by nlinarith only [hR4_ge, hlog2, hl2_pos]
    calc l1 ^ 98 = Real.exp (98 * l2) := by
          rw [show (98 : ℝ) * l2 = ((98 : ℕ) : ℝ) * Real.log l1 by rfl, Real.exp_nat_mul, Real.exp_log hl1_pos]
      _ ≤ Real.exp ((p.R4 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
      _ = (2 : ℝ) ^ p.R4 := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hden_ge : l1 ^ 194 ≤ ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 := by
    have h1 : l1 ^ 97 ≤ (2 : ℝ) ^ p.R4 / (p.W1 : ℝ) := by
      rw [le_div_iff₀ hW1_pos]
      have hW1_le : (p.W1 : ℝ) ≤ l1 := by linarith only [hW1_hi, hl1_pos]
      have hm := mul_le_mul_of_nonneg_left hW1_le (pow_nonneg hl1_pos.le 97)
      linarith only [hm, h2R4_ge, show l1 ^ 97 * l1 = l1 ^ 98 by ring]
    have hsq := pow_le_pow_left₀ (pow_nonneg hl1_pos.le 97) h1 2
    linarith only [hsq, show (l1 ^ 97) ^ 2 = l1 ^ 194 by ring]
  have hnum_le : 72 * (p.B2 : ℝ) * ((2 * p.n : ℝ) * (Real.log (2 * p.n : ℝ) + 1) ^ 3) ≤
      (N : ℝ) * l1 ^ 24 := by
    have h2n : (2 * p.n : ℝ) ≤ 4 * (N : ℝ) := by linarith only [hn_hi]
    have hlog2n : Real.log (2 * p.n : ℝ) + 1 ≤ 3 * l1 := by
      have h4N : 4 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith only [h1000]
      have h2n_pos : (0 : ℝ) < (2 * p.n : ℝ) := by
        have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
        have : 0 < p.n := by have := hg.1; have := hg.2.1; omega
        positivity
      have h1 := Real.log_le_log h2n_pos (le_trans h2n h4N)
      rw [Real.log_pow] at h1; push_cast at h1
      have hl1_eq : Real.log (N : ℝ) = l1 := rfl
      rw [hl1_eq] at h1; linarith only [h1, hl1]
    have hlog_nn : 0 ≤ Real.log (2 * p.n : ℝ) + 1 := by
      have h2n1 : (1 : ℝ) ≤ (2 * p.n : ℝ) := by
        have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
        have : 1 ≤ p.n := by have := hg.1; have := hg.2.1; omega
        have : (1 : ℝ) ≤ (p.n : ℝ) := by exact_mod_cast this
        linarith
      linarith [Real.log_nonneg h2n1]
    have hcube : (Real.log (2 * p.n : ℝ) + 1) ^ 3 ≤ 27 * l1 ^ 3 := by
      have h := pow_le_pow_left₀ hlog_nn hlog2n 3
      linarith only [h, show (3 * l1) ^ 3 = 27 * l1 ^ 3 by ring]
    have hm1 := mul_le_mul h2n hcube (pow_nonneg hlog_nn 3) (by positivity)
    have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hB2_hi (by norm_num : (0 : ℝ) ≤ 72)) hm1 (by positivity) (by positivity)
    have hpow : 7776 * l1 ^ 4 ≤ l1 ^ 24 := by
      have h45 : 7776 * l1 ^ 4 ≤ l1 ^ 5 := by nlinarith only [hl1, pow_nonneg hl1_pos.le 4]
      have h524 : l1 ^ 5 ≤ l1 ^ 24 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
      linarith only [h45, h524]
    have hm3 := mul_le_mul_of_nonneg_left hpow hN_pos.le
    linarith only [hm2, hm3,
      show 72 * l1 * (4 * (N : ℝ) * (27 * l1 ^ 3)) = (N : ℝ) * (7776 * l1 ^ 4) by ring]
  have hden_pos : (0 : ℝ) < ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 := by positivity
  calc 72 * (p.B2 : ℝ) * ((2 * p.n : ℝ) * (Real.log (2 * p.n : ℝ) + 1) ^ 3) / ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2
      ≤ ((N : ℝ) * l1 ^ 24) / l1 ^ 194 := div_le_div₀ (by positivity) hnum_le (pow_pos hl1_pos 194) hden_ge
    _ = (N : ℝ) / l1 ^ 170 := by field_simp [hl1_pos.ne']

/-- Under `eventually_thm2Params_basic`, Selberg prime crowding (`crowdedW2Blocks_card_le`)
with `p.R3 = 135 * p.R1 ≥ 135 * l2` gives `(crowdedW2Blocks X L p.W1 p.W2 p.R3).card ≤ N / (log1 N)^145`
for EVERY interval `(X, L) ∈ thm2AllIntervals p`. -/
lemma thm2_crowdedW2Blocks_card_le :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      ∀ iv ∈ thm2AllIntervals p,
        ((crowdedW2Blocks iv.1 iv.2 p.W1 p.W2 p.R3).card : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 145 := by
  obtain ⟨W₀, C₀, _, hC₀_pos, N₀, hCrowd⟩ := crowdedW2Blocks_card_le
  -- Eventual dominance `((2 * C₀)^2 * l1^3) ≤ l1^4`, `2000 * l2^2 ≤ l1 / 12`, and `l1^150 ≤ N^(1/4)`
  have hl2_sq_o : ∀ᶠ N : ℕ in atTop, 5000 * (log2 (N : ℝ)) ^ 2 ≤ log1 (N : ℝ) / 12 := by
    have hdiv : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      (hdiv.comp tendsto_natCast_log1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 60000))] with N hl1 hsm
    dsimp only [Function.comp_apply] at hsm
    have h1 := (div_lt_iff₀ (by linarith : 0 < log1 (N : ℝ))).mp hsm
    dsimp only [log1, log2] at *; linarith
  have hl1_C0 : ∀ᶠ N : ℕ in atTop, (2 * C₀ + 1) ^ 2 ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop ((2 * C₀ + 1) ^ 2))
  have hl1_W0 : ∀ᶠ N : ℕ in atTop, 2000 * (W₀ : ℝ) ≤ log1 (N : ℝ) :=
    tendsto_natCast_log1.eventually (eventually_ge_atTop (2000 * (W₀ : ℝ)))
  have h150_ev : ∀ᶠ N : ℕ in atTop, (log1 (N : ℝ)) ^ 150 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 600)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_atTop_atTop.eventually hlo] with N hN hl1 hsm
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by dsimp only [log1] at hl1; linarith),
        Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 600)), one_mul] at hsm
    have h1 := pow_le_pow_left₀ (by dsimp only [log1] at hl1; linarith) hsm 150
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 600)) 150, ← Real.rpow_mul hN_pos.le] at h1
    norm_num at h1; exact h1
  have hR3_sqrtW1 : ∀ᶠ N : ℕ in atTop, 2000 * log2 (N : ℝ) + 2 ≤ Real.sqrt (log1 (N : ℝ) / 2000) / 2 := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def (by norm_num : (0 : ℝ) < 1 / 10 ^ 6)
    filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 20000),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 10),
      tendsto_natCast_log1.eventually hlo] with N hl1 hl2 hsm
    have hl1_pos : 0 < log1 (N : ℝ) := by linarith
    have hl2_nn : 0 ≤ Real.log (log1 (N : ℝ)) := by change 0 ≤ log2 (N : ℝ); linarith
    rw [Real.norm_of_nonneg hl2_nn, Real.norm_of_nonneg (Real.rpow_nonneg hl1_pos.le ((1 : ℝ) / 2)),
      ← Real.sqrt_eq_rpow] at hsm
    have hsq2000 : Real.sqrt 2000 ≤ 50 := by rw [Real.sqrt_le_iff]; norm_num
    have hsq_div : Real.sqrt (log1 (N : ℝ)) / 50 ≤ Real.sqrt (log1 (N : ℝ) / 2000) := by
      rw [Real.sqrt_div hl1_pos.le]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsq2000
    dsimp only [log1, log2] at hl2 hsm hsq_div ⊢
    linarith
  filter_upwards [eventually_thm2Params_basic, eventually_ge_atTop (max N₀ 1000),
    hl2_sq_o, hl1_C0, hl1_W0, h150_ev, hR3_sqrtW1] with N hb hN0 hl2sq hC0_l1 hW0_l1 h150 hR3sq
  set p := computeSieveParams N
  set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
  rcases hb with ⟨hN, hl1, hl2, _, hguard, hn_lo, hn_hi, _, _, _, _, _, hR3_hi, _, _, _, _, hW1_lo, hW1_hi, hW2_lo, hW2_hi, _, _, hL1_hi, _⟩
  have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hl1_pos : 0 < l1 := by linarith only [hl1]
  have hl2_pos : 0 < l2 := by linarith only [hl2]
  have hn_ge_N0 : N₀ ≤ p.n := by
    have : N < p.n := hg.2.1; omega
  have hW1_ge_W0 : W₀ ≤ p.W1 := by
    have hR : (W₀ : ℝ) ≤ (p.W1 : ℝ) := by linarith only [hW0_l1, hW1_lo]
    exact_mod_cast hR
  have hW1_log : (p.W1 : ℝ) ≤ Real.log (p.n : ℝ) / 12 := by
    have hlog_ge : l1 ≤ Real.log (p.n : ℝ) := Real.log_le_log hN_pos hn_lo.le
    linarith only [hW1_hi, hlog_ge, hl1_pos]
  have hW1_dvd_n : p.W1 ∣ p.n := by
    have h1 : p.W1 ∣ p.W3 := computeSieveParams_W1_dvd_W3 N
    have h2 : 2 * p.B2 * p.W3 ∣ p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) h2
    have h4 : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h4]; exact dvd_mul_of_dvd_right (dvd_trans h1 h3) p.R1
  have hR3_le_sq : ((p.R3 + 1 : ℕ) : ℝ) ≤ Real.sqrt (p.W1 : ℝ) / 2 := by
    have hsq_mono : Real.sqrt (l1 / 2000) ≤ Real.sqrt (p.W1 : ℝ) := Real.sqrt_le_sqrt hW1_lo
    push_cast; linarith only [hR3_hi, hR3sq, hsq_mono, hl2_pos]
  -- `p.R3 = 135 * p.R1 ≥ 135 * l2`
  have hR3_ge : 135 * l2 ≤ (p.R3 : ℝ) := by
    have hR3_eq : p.R3 = 135 * p.R1 := by dsimp only [p]; unfold computeSieveParams cParam; rfl
    have hN1_ge1 : 1 ≤ p.N1hat := hg.2.2.1
    have hN1_ge_l1 : l1 ≤ (p.N1hat : ℝ) := computeSieveParams_N1hat_ge_log1 (by omega)
    have hN2_ge_l2 : l2 ≤ (p.N2hat : ℝ) := le_trans (Real.log_le_log hl1_pos hN1_ge_l1) (computeSieveParams_N2hat_ge_log hN1_ge1)
    have hR1_ge : l2 ≤ (p.R1 : ℝ) := le_trans hN2_ge_l2 (by exact_mod_cast computeSieveParams_N2hat_le_R1 N)
    rw [hR3_eq]; push_cast; linarith only [hR1_ge]
  -- Now apply `hCrowd` on each `iv ∈ thm2AllIntervals p`!
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW2_pos : 1 ≤ p.W2 := by have := hg.2.2.2.2.1; omega
  have hW3_pos : 1 ≤ p.W3 := hg.2.2.2.2.2.1
  have hR1_pos : 1 ≤ p.R1 := hg.2.2.2.2.2.2.2.1
  have hn_eq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn0_ge3 : 3 ≤ thm2SmallCutoffN0 p := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn0_sqrt : Nat.sqrt p.n + 1 ≤ thm2SmallCutoffN0 p := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn0_lt_L1 : thm2SmallCutoffN0 p < p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW3_n0 : p.W3 ∣ thm2SmallCutoffN0 p := by
    unfold thm2SmallCutoffN0; simp only [Nat.ne_of_gt hW3_pos, ↓reduceIte]; exact dvd_mul_left _ _
  have hs0_spec := thm2S0EpochsRev_spec (by omega : 1 ≤ thm2SmallCutoffN0 p) hn0_lt_L1 hW3_n0 hW3_L1
  dsimp only
  intro iv hiv
  -- Extract `W2 ∣ X`, `W2 ∣ L`, `Real.sqrt p.n ≤ X`, `X + L ≤ p.n` directly from `thm2AllIntervals p`
  have hiv_props : p.W2 ∣ iv.1 ∧ p.W2 ∣ iv.2 ∧ thm2SmallCutoffN0 p ≤ iv.1 ∧ iv.1 + iv.2 ≤ p.n := by
    change iv ∈ thm2AllIntervals p at hiv
    unfold thm2AllIntervals at hiv
    rcases List.mem_append.mp hiv with hs0 | hsr
    · rcases List.mem_map.mp hs0 with ⟨ab, hab, rfl⟩
      have hab' : ab ∈ thm2S0EpochsRev (thm2SmallCutoffN0 p) p.L1 := List.mem_reverse.mp hab
      have hp := hs0_spec.2.2.1 ab hab'
      have hL1_le_n : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
      refine ⟨dvd_trans hW2_W3 hp.2.2.2.2.1, dvd_trans hW2_W3 (Nat.dvd_sub hp.2.2.2.2.2 hp.2.2.2.2.1), hp.1, by omega⟩
    · rcases List.mem_map.mp hsr with ⟨i, hi, rfl⟩
      have hilt : i < p.R1 - 1 := List.mem_range.mp hi
      have hW2_L1 : p.W2 ∣ p.L1 := dvd_trans hW2_W3 hW3_L1
      refine ⟨dvd_mul_of_dvd_right hW2_L1 _, hW2_L1, ?_, ?_⟩
      · have : p.L1 ≤ (i + 1) * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos i); omega
      · have : (i + 1) * p.L1 + p.L1 = (i + 2) * p.L1 := by ring
        rw [this, hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
  have hX_sqrt : Real.sqrt (p.n : ℝ) ≤ (iv.1 : ℝ) := by
    have h1 : Real.sqrt (p.n : ℝ) ≤ ((Nat.sqrt p.n + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have := Nat.lt_succ_sqrt p.n; exact_mod_cast (by nlinarith : p.n ≤ (Nat.sqrt p.n + 1) ^ 2)
    have h2 : ((Nat.sqrt p.n + 1 : ℕ) : ℝ) ≤ (iv.1 : ℝ) := by exact_mod_cast (show Nat.sqrt p.n + 1 ≤ iv.1 by omega)
    linarith only [h1, h2]
  have hcr := hCrowd p.n iv.1 iv.2 p.W1 p.W2 p.R3 hn_ge_N0 (computeSieveParams_W1_squarefree N)
    hW1_ge_W0 hW1_log hW1_dvd_n hW1_W2 hW2_pos hiv_props.1 hiv_props.2.1 hX_sqrt hiv_props.2.2.2 hR3_le_sq
  -- Term 1: `2 * p.n / p.W1 * (60 * e * p.W1 / log p.n)^(R3 + 1) ≤ (N / 2) / l1^145`
  have hT1 : 2 * (p.n : ℝ) / (p.W1 : ℝ) * (60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (p.n : ℝ)) ^ (p.R3 + 1) ≤
      (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
    have hlog_ge : l1 ≤ Real.log (p.n : ℝ) := Real.log_le_log hN_pos hn_lo.le
    have hbase : 60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (p.n : ℝ) ≤ Real.exp (-1.1) := by
      have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have hnum : 60 * Real.exp 1 * (p.W1 : ℝ) ≤ 0.3264 * l1 := by
        have hm := mul_le_mul_of_nonneg_left hW1_hi (show 0 ≤ 60 * Real.exp 1 by positivity)
        have h1 : 60 * Real.exp 1 * (l1 / 500) ≤ 0.3264 * l1 := by nlinarith only [he1, hl1_pos]
        linarith only [hm, h1]
      have hdiv : 60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (p.n : ℝ) ≤ 0.3264 := by
        rw [div_le_iff₀ (by linarith only [hlog_ge, hl1_pos])]
        nlinarith only [hnum, hlog_ge]
      have hexp11 : (0.3264 : ℝ) ≤ Real.exp (-1.1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1.1)]
        have h11 : Real.exp (1.1 : ℝ) ≤ (3.05 : ℝ) := by
          have he : Real.exp (1 : ℝ) ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
          have h01 : Real.exp (0.1 : ℝ) ≤ 1.12 := by
            have := Real.exp_bound (x := (0.1 : ℝ)) (n := 2) (by norm_num) (by norm_num)
            have h1 := (abs_le.mp this).2
            simp [Finset.sum_range_succ, Nat.factorial] at h1
            norm_num at h1; linarith
          have hadd : Real.exp (1.1 : ℝ) = Real.exp 1 * Real.exp 0.1 := by rw [← Real.exp_add]; norm_num
          rw [hadd]; nlinarith only [he, h01, Real.exp_pos 0.1]
        linarith only [h11]
      linarith only [hdiv, hexp11]
    have hpow : (60 * Real.exp 1 * (p.W1 : ℝ) / Real.log (p.n : ℝ)) ^ (p.R3 + 1) ≤ l1 ^ (-148 : ℤ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase (p.R3 + 1)
      rw [← Real.exp_nat_mul] at h1
      have hexp : ((p.R3 + 1 : ℕ) : ℝ) * (-1.1) ≤ -(148 * l2) := by
        push_cast; nlinarith only [hR3_ge, hl2_pos]
      have h2 := Real.exp_le_exp.mpr hexp
      have h3 : Real.exp (-(148 * l2)) = l1 ^ (-148 : ℤ) := by
        rw [Real.exp_neg, zpow_neg, show (148 : ℤ) = ((148 : ℕ) : ℤ) from rfl, zpow_natCast,
          show (148 : ℝ) * l2 = ((148 : ℕ) : ℝ) * Real.log l1 by rfl, Real.exp_nat_mul, Real.exp_log hl1_pos]
      linarith only [h1, h2, h3]
    have hpref : 2 * (p.n : ℝ) / (p.W1 : ℝ) ≤ 8000 * ((N : ℝ) / l1) := by
      have h1 : 2 * (p.n : ℝ) ≤ 4 * (N : ℝ) := by linarith only [hn_hi]
      have h2 := div_le_div₀ (by positivity) h1 (by linarith only [hl1_pos] : 0 < l1 / 2000) hW1_lo
      have hrew : 4 * (N : ℝ) / (l1 / 2000) = 8000 * ((N : ℝ) / l1) := by field_simp [hl1_pos.ne']; ring
      linarith only [h2, hrew]
    have hm := mul_le_mul hpref hpow (by positivity) (by positivity)
    have hrew : 8000 * ((N : ℝ) / l1) * l1 ^ (-148 : ℤ) = 8000 / l1 ^ 4 * ((N : ℝ) / l1 ^ 145) := by
      rw [zpow_neg, show (148 : ℤ) = ((148 : ℕ) : ℤ) from rfl, zpow_natCast]; field_simp [hl1_pos.ne']
    have h8000 : 8000 / l1 ^ 4 ≤ 1 / 2 := by
      rw [div_le_iff₀ (pow_pos hl1_pos 4)]
      have hl4 : (16000 : ℝ) ≤ l1 ^ 4 := by
        calc (16000 : ℝ) ≤ (20000 : ℝ) ^ 4 := by norm_num
          _ ≤ l1 ^ 4 := pow_le_pow_left₀ (by norm_num) hl1 4
      linarith only [hl4]
    have hm2 := mul_le_mul_of_nonneg_right h8000 (div_nonneg hN_pos.le (pow_nonneg hl1_pos.le 145))
    linarith only [hm, hrew, hm2]
  -- Term 2: `W1^(R3+1) * n^(2/3) * (C0 * log n)^(2*(R3+1)) ≤ (1/2) * (N / l1^145)`
  have hT2 : (p.W1 : ℝ) ^ (p.R3 + 1) * (p.n : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log (p.n : ℝ)) ^ (2 * (p.R3 + 1)) ≤
      (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
    have hlogn : Real.log (p.n : ℝ) ≤ 2 * l1 := by
      have h2N : (p.n : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith only [hn_hi, h1000]
      have h1 := Real.log_le_log (by linarith only [hn_lo, hN_pos]) h2N
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hbase : (p.W1 : ℝ) * (C₀ * Real.log (p.n : ℝ)) ^ 2 ≤ l1 ^ 4 := by
      have hW1_l1 : (p.W1 : ℝ) ≤ l1 := by linarith only [hW1_hi, hl1_pos]
      have hlogn_nn : 0 ≤ Real.log (p.n : ℝ) := Real.log_nonneg (by linarith only [hn_lo, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega)])
      have hsq : (C₀ * Real.log (p.n : ℝ)) ^ 2 ≤ (2 * C₀ + 1) ^ 2 * l1 ^ 2 := by
        have h1 : C₀ * Real.log (p.n : ℝ) ≤ (2 * C₀ + 1) * l1 := by nlinarith only [hlogn, hC₀_pos, hl1_pos]
        have h2 := pow_le_pow_left₀ (mul_nonneg hC₀_pos.le hlogn_nn) h1 2
        linarith only [h2, show ((2 * C₀ + 1) * l1) ^ 2 = (2 * C₀ + 1) ^ 2 * l1 ^ 2 by ring]
      have h3 : (2 * C₀ + 1) ^ 2 * l1 ^ 2 ≤ l1 ^ 3 := by
        have hm := mul_le_mul_of_nonneg_right hC0_l1 (sq_nonneg l1)
        linarith only [hm, show l1 * l1 ^ 2 = l1 ^ 3 by ring]
      have hm := mul_le_mul hW1_l1 (le_trans hsq h3) (sq_nonneg _) hl1_pos.le
      linarith only [hm, show l1 * l1 ^ 3 = l1 ^ 4 by ring]
    have hpow : (p.W1 : ℝ) ^ (p.R3 + 1) * (C₀ * Real.log (p.n : ℝ)) ^ (2 * (p.R3 + 1)) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
      have hrew : (p.W1 : ℝ) ^ (p.R3 + 1) * (C₀ * Real.log (p.n : ℝ)) ^ (2 * (p.R3 + 1)) =
          ((p.W1 : ℝ) * (C₀ * Real.log (p.n : ℝ)) ^ 2) ^ (p.R3 + 1) := by
        symm; rw [mul_pow, ← pow_mul]
      rw [hrew]
      have h1 := pow_le_pow_left₀ (by positivity) hbase (p.R3 + 1)
      have h2 : (l1 ^ 4) ^ (p.R3 + 1) = Real.exp (((p.R3 + 1 : ℕ) : ℝ) * (4 * l2)) := by
        rw [← pow_mul, mul_comm 4 (p.R3 + 1)]
        have : l1 ^ ((p.R3 + 1) * 4) = Real.exp (((((p.R3 + 1) * 4 : ℕ) : ℝ)) * Real.log l1) := by
          rw [Real.exp_nat_mul, Real.exp_log hl1_pos]
        rw [this]; congr 1; push_cast; dsimp only [l2, log2, l1, log1]; ring
      have h3 : ((p.R3 + 1 : ℕ) : ℝ) * (4 * l2) ≤ l1 / 12 := by
        have hR3p1 : ((p.R3 + 1 : ℕ) : ℝ) ≤ 1001 * l2 := by push_cast; linarith only [hR3_hi, hl2]
        nlinarith only [hR3p1, hl2sq, hl2]
      have h4 : Real.exp (l1 / 12) = (N : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [Real.rpow_def_of_pos hN_pos]; congr 1; dsimp only [l1, log1]; ring
      exact le_trans h1 (by rw [h2]; exact le_trans (Real.exp_le_exp.mpr h3) h4.le)
    have hn23 : (p.n : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg p.n) hn_hi (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
      have h223 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
        calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hm := mul_le_mul_of_nonneg_right h223 (Real.rpow_nonneg hN_pos.le ((2 : ℝ) / 3))
      linarith only [h1, hm]
    have hprod := mul_le_mul hpow hn23 (Real.rpow_nonneg (Nat.cast_nonneg p.n) _) (Real.rpow_nonneg hN_pos.le _)
    have hrew : (p.W1 : ℝ) ^ (p.R3 + 1) * (p.n : ℝ) ^ ((2 : ℝ) / 3) * (C₀ * Real.log (p.n : ℝ)) ^ (2 * (p.R3 + 1)) =
        ((p.W1 : ℝ) ^ (p.R3 + 1) * (C₀ * Real.log (p.n : ℝ)) ^ (2 * (p.R3 + 1))) * (p.n : ℝ) ^ ((2 : ℝ) / 3) := by ring
    have hadd : (N : ℝ) ^ ((1 : ℝ) / 12) * (2 * (N : ℝ) ^ ((2 : ℝ) / 3)) = 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← mul_assoc, mul_comm ((N : ℝ) ^ ((1 : ℝ) / 12)) 2, mul_assoc, ← Real.rpow_add hN_pos]; norm_num
    have hN34_div : 2 * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) := by
      rw [show (1 / 2 : ℝ) * ((N : ℝ) / l1 ^ 145) = (N : ℝ) / (2 * l1 ^ 145) by ring, le_div_iff₀ (by positivity)]
      have h4150 : 4 * l1 ^ 145 ≤ l1 ^ 150 := by
        have h1 : 4 * l1 ^ 145 ≤ l1 ^ 146 := by nlinarith only [hl1, pow_nonneg hl1_pos.le 145]
        have h2 : l1 ^ 146 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [hl1]) (by decide)
        linarith only [h1, h2]
      have hm := mul_le_mul_of_nonneg_left (le_trans h4150 h150) (Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 4))
      have hadd2 : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith only [hm, hadd2, show 2 * (N : ℝ) ^ ((3 : ℝ) / 4) * (2 * l1 ^ 145) = (N : ℝ) ^ ((3 : ℝ) / 4) * (4 * l1 ^ 145) by ring]
    rw [hrew]; linarith only [hprod, hadd, hN34_div]
  change ((crowdedW2Blocks iv.1 iv.2 p.W1 p.W2 p.R3).card : ℝ) ≤ (N : ℝ) / l1 ^ 145
  linarith only [hcr, hT1, hT2]

/-! ## Section 4: Phase 8 (`tmDecodeCertifyInterval`) Aggregated Time & Space Bounds -/

set_option maxHeartbeats 800000 in
/-- **Master Phase 8 Time & Space Bounds (`tmDecodeCertifyInterval` over all intervals in `thm2AllIntervals`):**
For any interval-data families `(T_for, F_for, piBnd_for, prev_for)` satisfying the exact soundness
and overflow-length invariants from Phases 2, 5, 6, 7, summing `(tmDecodeCertifyInterval M).timeOf`
over `thm2AllIntervals` is `=O[atTop] thm2TimeTarget ε`, and peak space is `=O[atTop] thm2SpaceTarget`. -/
theorem thm2_blockRepair_time_space_isBigO
    {κ : ℝ} (hκ : 0 < κ) {M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    (T_for : ℕ → ℕ → ℕ → FlatSyndromeTape)
    (F_for : ℕ → ℕ → ℕ → List ℕ)
    (piBnd_for : ℕ → List ℕ)
    (prev_for : ℕ → ℕ → ℕ)
    (clipN_for : ℕ → ℕ)
    (hSpec : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      clipN_for N ≤ p.n ∧
      (piBnd_for N).length = p.n / p.W2 ∧
      (∀ j < (piBnd_for N).length, (piBnd_for N).getD j 0 = PrimeMTM.primePi ((j + 1) * p.W2 - 1)) ∧
      ∀ iv ∈ thm2AllIntervals p,
        let X := iv.1; let L := iv.2
        (T_for N X L).length = (L / p.W1) * (2 * p.R2 * p.R3) ∧
        (F_for N X L).Pairwise (· < ·) ∧
        (∀ x ∈ F_for N X L, (natEnc x).length ≤ thm2WorkW p) ∧
        (((F_for N X L).length : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150) ∧
        prev_for N X ≤ p.n ∧
        (∀ k < L / p.W2, X / p.W2 + k ∉ F_for N X L →
          ∀ i < p.W2 / p.W1, ∀ t < 2 * p.R2 * p.R3,
            (T_for N X L).getD ((k * (p.W2 / p.W1) + i) * (2 * p.R2 * p.R3) + t) false =
              syndromeBit p.W1 p.R2 p.irredF2 t (fun u => decide (X + (k * (p.W2 / p.W1) + i) * p.W1 + u).Prime))) :
    (∀ ε : ℝ, 0 < ε →
      (fun N : ℕ =>
        let p := computeSieveParams N
        ((((thm2AllIntervals p).map fun iv =>
          (tmDecodeCertifyInterval M).timeOf
            ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, clipN_for N))),
              ((T_for N iv.1 iv.2, F_for N iv.1 iv.2), (piBnd_for N, prev_for N iv.1)))).sum : ℕ) : ℝ))
        =O[atTop] thm2TimeTarget ε) ∧
    ((fun N : ℕ =>
        let p := computeSieveParams N
        ((((thm2AllIntervals p).map fun iv =>
          (tmDecodeCertifyInterval M).spaceOf
            ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, clipN_for N))),
              ((T_for N iv.1 iv.2, F_for N iv.1 iv.2), (piBnd_for N, prev_for N iv.1)))).foldl max 0 : ℕ) : ℝ))
        =O[atTop] thm2SpaceTarget) := by
  obtain ⟨Cbr, hCbr⟩ := tmDecodeCertifyInterval_bounds M
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  obtain ⟨Cgl, hCgl1, _, _, hGl_K⟩ := mulTimeBound_global_bounds M hκ hM
  set Cm0 := max Cm Cgl
  have hCm0_1 : 1 ≤ Cm0 := le_trans hCm1 (le_max_left _ _)
  have hR3_W1_ev : ∀ᶠ N : ℕ in atTop, 2 * 10 ^ 6 * log2 (N : ℝ) ≤ log1 (N : ℝ) := by
    have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    filter_upwards [tendsto_natCast_log1.eventually (eventually_ge_atTop 10),
      (hdiv.comp tendsto_natCast_log1).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / (2 * 10 ^ 6)))] with N hl1 hsm
    dsimp only [Function.comp_apply] at hsm
    have h1 := (div_lt_iff₀ (by linarith : 0 < log1 (N : ℝ))).mp hsm
    dsimp only [log1, log2] at *; linarith
  have hEv : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ((((thm2AllIntervals p).map fun iv =>
        (tmDecodeCertifyInterval M).timeOf
          ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, clipN_for N))),
            ((T_for N iv.1 iv.2, F_for N iv.1 iv.2), (piBnd_for N, prev_for N iv.1)))).sum : ℕ) : ℝ) ≤
        ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 130 * ((N : ℝ) * l2 ^ 7 / l1) ∧
      ((((thm2AllIntervals p).map fun iv =>
        (tmDecodeCertifyInterval M).spaceOf
          ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, clipN_for N))),
            ((T_for N iv.1 iv.2, F_for N iv.1 iv.2), (piBnd_for N, prev_for N iv.1)))).foldl max 0 : ℕ) : ℝ) ≤
        ((Cbr : ℝ) + 1) * Cm0 * Mp * 10 ^ 120 * ((N : ℝ) * l2 / l1) := by
    filter_upwards [hCtx_ev, eventually_thm2Params_basic, thm2_crowdedW2Blocks_card_le, hR3_W1_ev, hSpec] with N c hb hcr hR3W1 hsp
    set p := computeSieveParams N
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    set W := thm2WorkW p
    set Wloc := (natEnc p.W2).length + 4
    have hg := (thm2FastGuard_eq_true_iff N p).mp c.hguard
    rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hW2_lo, hW2_hi, _⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
    have hl1_pos : 0 < l1 := by linarith only [c.hl1]
    have hl2_pos : 0 < l2 := by linarith only [c.hl2]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
    have hW1_pos : 1 ≤ p.W1 := hg.2.2.2.1
    have hW2_pos : 1 ≤ p.W2 := by have := hg.2.2.2.2.1; omega
    have hR2_pos : 1 ≤ p.R2 := by have := hg.2.2.2.2.2.2.2.2.1; omega
    have hR3_pos : 1 ≤ p.R3 := hg.2.2.2.2.2.2.2.2.2.1
    have hW1_dvd_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
    have hW1_le_2R2 : p.W1 ≤ 2 ^ p.R2 - 1 := computeSieveParams_W1_le_two_pow_R2_sub_one N
    have hirr := computeSieveParams_irredF2_spec N
    have hW1_pos_R : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast (show 0 < p.W1 by omega)
    have hW2_pos_R : (0 : ℝ) < (p.W2 : ℝ) := by exact_mod_cast (show 0 < p.W2 by omega)
    have hW2_92 : (p.W2 : ℝ) ≤ l1 ^ 92 := by dsimp only [cParam] at hW2_hi; exact hW2_hi
    have hW2_91 : l1 ^ 91 ≤ (p.W2 : ℝ) := by dsimp only [cParam] at hW2_lo; exact hW2_lo
    have hWloc_hi : (Wloc : ℝ) ≤ 200 * l2 := by
      have h1 := scNatEnc_length_real_le_log2 p.W2
      have hcast : ((natEnc p.W2).length : ℝ) = ((scNatEnc p.W2).length : ℝ) := rfl
      have h2 : (p.W2 : ℝ) + 1 ≤ l1 ^ 93 := by
        have h1 : (1 : ℝ) ≤ l1 ^ 92 := one_le_pow₀ (by linarith only [c.hl1])
        have h93 : l1 ^ 92 * l1 = l1 ^ 93 := by ring
        have hm := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ l1 by linarith only [c.hl1]) (pow_nonneg hl1_pos.le 92)
        linarith only [hW2_92, h1, h93, hm]
      have hlog := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at hlog; push_cast at hlog
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_pos : 0 < Real.log 2 := by linarith
      have hdiv : Real.log ((p.W2 : ℝ) + 1) / Real.log 2 ≤ 186 * l2 := by
        rw [div_le_iff₀ hlog2_pos]; change Real.log ((p.W2 : ℝ) + 1) ≤ 186 * Real.log l1 * Real.log 2
        have hlogl1_pos : 0 < Real.log l1 := hl2_pos
        nlinarith only [hlog, hlog2_ge, hlogl1_pos]
      dsimp only [Wloc]; push_cast; rw [hcast]; linarith only [h1, hdiv, c.hl2]
    have hW_lo : 4000 ≤ W := by unfold W thm2WorkW; omega
    have hWloc_le_W : Wloc ≤ W := by
      have h1 : (natEnc p.W2).length ≤ (natEnc p.n).length := natEnc_length_mono hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : (natEnc p.n).length + 4 ≤ W := by unfold W thm2WorkW thm2ConvBitN; omega
      dsimp only [Wloc]; omega
    have hP_len : (natEnc p.irredF2).length ≤ p.R2 + 1 := by rw [natEnc_length, Nat.size_le]; exact hirr.2.1
    have hW1_len_R2 : (natEnc p.W1).length ≤ p.R2 + 1 := by
      have : p.W1 < 2 ^ (p.R2 + 1) := by have : 1 ≤ 2 ^ p.R2 := Nat.one_le_two_pow; rw [pow_succ]; omega
      rw [natEnc_length, Nat.size_le]; exact this
    have hW1_len_Wloc : (natEnc p.W1).length ≤ Wloc := by
      have := natEnc_length_mono (Nat.le_of_dvd hW2_pos hW1_dvd_W2); dsimp only [Wloc]; omega
    have hW2_len_Wloc : (natEnc p.W2).length ≤ Wloc := by dsimp only [Wloc]; omega
    have hR23_W : p.R2 + p.R3 + 1 ≤ W := by
      have hR : (p.R2 : ℝ) + (p.R3 : ℝ) + 1 ≤ (W : ℝ) := by
        have hW_ge : 600 * l1 ≤ (W : ℝ) := by
          have h1 : l1 ≤ (thm2ConvBitN p : ℝ) := by
            have hlt := TapeSubroutines.lt_two_pow_natEnc_length p.n
            have hltR : (p.n : ℝ) ≤ (2 : ℝ) ^ (natEnc p.n).length := by exact_mod_cast hlt.le
            have h2 := Real.log_le_log hN_pos (le_trans c.hn_lo.le hltR)
            rw [Real.log_pow] at h2
            have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            have h3 : l1 ≤ ((natEnc p.n).length : ℝ) := by
              change Real.log (N : ℝ) ≤ _; nlinarith only [h2, hlog2_le, Nat.cast_nonneg (α := ℝ) (natEnc p.n).length]
            unfold thm2ConvBitN; push_cast; linarith only [h3]
          have hnat : 600 * thm2ConvBitN p ≤ W := by unfold W thm2WorkW; omega
          have hcast : 600 * (thm2ConvBitN p : ℝ) ≤ (W : ℝ) := by exact_mod_cast hnat
          linarith only [h1, hcast]
        linarith only [c.hR2_hi, c.hR3_hi, hR3W1, hW_ge, c.hl1]
      exact_mod_cast hR
    have hqR3_W2 : (p.W2 / p.W1) * p.R3 ≤ p.W2 := by
      have hR3_W1 : p.R3 ≤ p.W1 := by
        have hR : (p.R3 : ℝ) ≤ (p.W1 : ℝ) := by linarith only [c.hR3_hi, c.hW1_lo, hR3W1]
        exact_mod_cast hR
      calc (p.W2 / p.W1) * p.R3 ≤ (p.W2 / p.W1) * p.W1 := Nat.mul_le_mul_left _ hR3_W1
        _ = p.W2 := Nat.div_mul_cancel hW1_dvd_W2
    have hW_enc_n : (natEnc p.n).length + 1 ≤ W := by unfold W thm2WorkW thm2ConvBitN; omega
    have hClipW : (natEnc (clipN_for N)).length ≤ W := le_trans (natEnc_length_mono hsp.1) (by omega)
    have hPiLenW : (natEnc (piBnd_for N).length).length + 1 ≤ W := by
      rw [hsp.2.1]
      have : p.n / p.W2 ≤ p.n := Nat.div_le_self _ _
      have := natEnc_length_mono this; omega
    have hPiElemW : ∀ x ∈ piBnd_for N, (natEnc x).length ≤ W := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hgd : (piBnd_for N).getD j 0 = (piBnd_for N)[j] := List.getD_eq_getElem _ _ hj
      have heq := hsp.2.2.1 j hj
      rw [hgd] at heq
      have hle : (piBnd_for N)[j] ≤ p.n := by
        rw [heq]
        have hpi : PrimeMTM.primePi ((j + 1) * p.W2 - 1) ≤ (j + 1) * p.W2 - 1 := by
          unfold PrimeMTM.primePi
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        have hj_le : j + 1 ≤ p.n / p.W2 := by rw [← hsp.2.1]; omega
        have hmul : (j + 1) * p.W2 ≤ p.n := le_trans (Nat.mul_le_mul_right p.W2 hj_le) (Nat.div_mul_le_self p.n p.W2)
        omega
      exact le_trans (natEnc_length_mono hle) (by omega)
    -- Bound `mulTimeBound M (2 * W)` and `mulSpace M (2 * W)`
    obtain ⟨Kw, hKw_bd, hKw_mul⟩ := hGl_K (2 * W)
    have hmul2W_T : (mulTimeBound M (2 * W) : ℝ) ≤ 2 * 10 ^ 5 * Cm0 * l1 * l2 := by
      have h1 : (mulTimeBound M (2 * W) : ℝ) ≤ (Kw : ℝ) * (2 * (W : ℝ) + 1) := by
        exact_mod_cast hKw_mul (2 * W) le_rfl
      have h2W_lin : ((2 * W : ℕ) : ℝ) + 2 ≤ 10 ^ 4 * l1 := by push_cast; linarith only [c.hW_hi, c.hl1]
      have hlog104 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
        have h104 : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
          have h10 : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
          rw [← Real.exp_nat_mul] at h10; norm_num at h10; linarith only [h10]
        calc Real.log (10 ^ 4 : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h104
          _ = 10 := Real.log_exp 10
      have hKw_le : (Kw : ℝ) ≤ 2 * Cm0 * l2 := by
        have hlog1 := Real.log_le_log (by positivity) h2W_lin
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hlog1
        change Real.log ((2 * W : ℕ) + 2 : ℝ) ≤ Real.log (10 ^ 4 : ℝ) + l2 at hlog1
        have hlog2 : Real.log (((2 * W : ℕ) : ℝ) + 2) + 2 ≤ 2 * l2 := by linarith only [hlog1, hlog104, c.hl2]
        have hnn : 0 ≤ Real.log (((2 * W : ℕ) : ℝ) + 2) + 2 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ ((2 * W : ℕ) : ℝ) + 2 by linarith only [Nat.cast_nonneg (α := ℝ) (2 * W)])
          linarith
        have hm := mul_le_mul (le_max_right Cm Cgl) hlog2 hnn (by linarith only [hCm0_1])
        linarith only [hKw_bd, hm, show Cm0 * (2 * l2) = 2 * Cm0 * l2 by ring]
      have h2W1 : 2 * (W : ℝ) + 1 ≤ 9000 * l1 := by linarith only [c.hW_hi, c.hl1]
      have hm := mul_le_mul hKw_le h2W1 (by positivity) (by have := hCm0_1; positivity)
      have hnn : 0 ≤ Cm0 * l1 * l2 := by have := hCm0_1; positivity
      linarith only [h1, hm, hnn, show 2 * Cm0 * l2 * (9000 * l1) = 18000 * (Cm0 * l1 * l2) by ring,
        show 2 * 10 ^ 5 * Cm0 * l1 * l2 = 2 * 10 ^ 5 * (Cm0 * l1 * l2) by ring]
    have hmul2W_S : (mulSpace M (2 * W) : ℝ) ≤ 2 * 10 ^ 5 * Cm0 * Mp * l1 * l2 := by
      have hsp_eq : (mulSpace M (2 * W) : ℝ) = (mulTimeBound M (2 * W) : ℝ) * (maxPushCount M.tm : ℝ) := by
        unfold mulSpace; push_cast; rfl
      rw [hsp_eq]
      have hm := mul_le_mul hmul2W_T c.hMp_ge (Nat.cast_nonneg _) (by have := hCm0_1; positivity)
      linarith only [hm, show 2 * 10 ^ 5 * Cm0 * l1 * l2 * Mp = 2 * 10 ^ 5 * Cm0 * Mp * l1 * l2 by ring]
    -- Per-interval bounds
    have hall := thm2AllIntervals_spec c
    have hpiLen_R : ((piBnd_for N).length : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 := by
      rw [hsp.2.1]
      have h1 : ((p.n / p.W2 : ℕ) : ℝ) ≤ (p.n : ℝ) / (p.W2 : ℝ) := by
        rw [le_div_iff₀ hW2_pos_R]; exact_mod_cast Nat.div_mul_le_self p.n p.W2
      exact le_trans h1 (div_le_div₀ (by positivity) c.hn_hi (pow_pos hl1_pos 91) hW2_91)
    have hpt : ∀ iv ∈ thm2AllIntervals p,
        let inp : DecodeIntervalInput :=
          ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, clipN_for N))),
            ((T_for N iv.1 iv.2, F_for N iv.1 iv.2), (piBnd_for N, prev_for N iv.1)))
        ((tmDecodeCertifyInterval M).timeOf inp : ℝ) ≤
          ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * ((iv.2 : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 20 + l1 ^ 10) ∧
        ((tmDecodeCertifyInterval M).spaceOf inp : ℝ) ≤
          ((Cbr : ℝ) + 1) * Cm0 * Mp * 10 ^ 120 * ((N : ℝ) * l2 / l1) := by
      intro iv hiv inp
      have hsp_iv := hsp.2.2.2 iv hiv
      have hall_iv := hall.2.2.2 iv hiv
      dsimp only at hsp_iv hall_iv
      rcases hall_iv with ⟨_, hL_pos, hX'_le, _, _, _, hW2_X, hW2_L, _, _, hL_L1, _, _⟩
      set X := iv.1; set L := iv.2; set X' := X + L
      change X + L ≤ p.n at hX'_le
      have hXLW : (natEnc X').length + 1 ≤ W := le_trans (Nat.succ_le_succ (natEnc_length_mono hX'_le)) hW_enc_n
      have hPrevW : (natEnc (prev_for N X)).length ≤ W := le_trans (natEnc_length_mono hsp_iv.2.2.2.2.1) (by omega)
      have hPiLen_iv : X / p.W2 + L / p.W2 ≤ (piBnd_for N).length := by
        rw [hsp.2.1]
        have h1 : X / p.W2 + L / p.W2 = (X + L) / p.W2 := by
          rcases hW2_X with ⟨a, ha⟩; rcases hW2_L with ⟨b, hb⟩
          rw [ha, hb, ← Nat.mul_add, Nat.mul_div_cancel_left _ hW2_pos,
            Nat.mul_div_cancel_left _ hW2_pos, Nat.mul_div_cancel_left _ hW2_pos]
        rw [h1]; exact Nat.div_le_div_right hX'_le
      have hcor := tmDecodeCertifyInterval_correct (X := X) (L := L) (W₁ := p.W1) (W₂ := p.W2)
        (R₂ := p.R2) (R₃ := p.R3) (P := p.irredF2) (clipN := clipN_for N) (prev := prev_for N X)
        (T := T_for N X L) (F := F_for N X L) (piBnd := piBnd_for N)
        hirr.2.2.1 hirr.2.2.2 hR2_pos hR3_pos hW1_pos hW1_le_2R2 hW1_dvd_W2 hW2_pos hW2_X hW2_L
        hsp_iv.1 hsp_iv.2.2.2.2.2 hsp_iv.2.1 hPiLen_iv hsp.2.2.1
      have hbd := hCbr X L p.W1 p.W2 p.R2 p.R3 p.irredF2 (clipN_for N) (prev_for N X) W Wloc
        (T_for N X L) (F_for N X L) (piBnd_for N)
        hR2_pos hR3_pos hW1_pos hW1_dvd_W2 hW2_pos hW2_X hW2_L
        (by dsimp only [Wloc]; omega) hWloc_le_W hP_len hW1_len_R2 hW1_len_Wloc hW2_len_Wloc
        hR23_W hXLW hClipW hPrevW hPiLenW hPiElemW hsp_iv.2.1 hsp_iv.2.2.1 hsp_iv.1 hPiLen_iv hqR3_W2
      dsimp only at hbd
      have hFlen_iv : ((F_for N X L).length : ℝ) ≤ (N : ℝ) / l1 ^ 150 := by
        dsimp only [X, L, l1]; exact hsp_iv.2.2.2.1
      -- Bound `numAks ≤ 2 * N / l1^145`
      have hnumAks : (aksRepairCount inp : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 145 := by
        have h1 : (aksRepairCount inp : ℝ) ≤ ((flaggedW2Blocks X L p.W2 (F_for N X L)).card : ℝ) +
            ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ) := by exact_mod_cast hcor.2
        have h2 : ((flaggedW2Blocks X L p.W2 (F_for N X L)).card : ℝ) ≤ ((F_for N X L).length : ℝ) := by
          exact_mod_cast flaggedW2Blocks_card_le_length X L p.W2 (F_for N X L)
        have h3 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 145 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 145) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
        have h4 : ((crowdedW2Blocks X L p.W1 p.W2 p.R3).card : ℝ) ≤ (N : ℝ) / l1 ^ 145 := by
          dsimp only [X, L, l1]; exact hcr iv hiv
        linarith only [h1, h2, h3, hFlen_iv, h4, show 2 * (N : ℝ) / l1 ^ 145 = 2 * ((N : ℝ) / l1 ^ 145) by ring]
      -- Bound `L / W1 + 1`, `L / W2 + 1`, `Kbase`
      have hLW1 : ((L / p.W1 : ℕ) : ℝ) + 1 ≤ 2000 * ((L : ℝ) / l1) + 1 := by
        have h1 : ((L / p.W1 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W1 : ℝ) := by
          rw [le_div_iff₀ hW1_pos_R]; exact_mod_cast Nat.div_mul_le_self L p.W1
        have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by linarith only [hl1_pos] : 0 < l1 / 2000) c.hW1_lo
        have hrew : (L : ℝ) / (l1 / 2000) = 2000 * ((L : ℝ) / l1) := by field_simp [hl1_pos.ne']
        linarith only [h1, h2, hrew]
      have hLW2 : ((L / p.W2 : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) / l1 ^ 91 + 1 := by
        have h1 : ((L / p.W2 : ℕ) : ℝ) ≤ (L : ℝ) / (p.W2 : ℝ) := by
          rw [le_div_iff₀ hW2_pos_R]; exact_mod_cast Nat.div_mul_le_self L p.W2
        have hLR : (L : ℝ) ≤ 2 * (N : ℝ) :=
          le_trans (Nat.cast_le.mpr (by omega : L ≤ p.n)) c.hn_hi
        have h2 := div_le_div₀ (by positivity) hLR (pow_pos hl1_pos 91) hW2_91
        linarith only [h1, h2]
      have hR23Wloc : ((p.R2 : ℝ) + 1) * ((p.R3 : ℝ) + 1) + ((p.R3 : ℝ) + 1) * (Wloc : ℝ) ≤ 10 ^ 6 * l2 ^ 2 := by
        have h1 : (p.R2 : ℝ) + 1 ≤ 5 * l2 := by linarith only [c.hR2_hi, c.hl2]
        have h2 : (p.R3 : ℝ) + 1 ≤ 1001 * l2 := by linarith only [c.hR3_hi, c.hl2]
        have hm1 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hm2 := mul_le_mul h2 hWloc_hi (Nat.cast_nonneg Wloc) (by positivity)
        nlinarith only [hm1, hm2, sq_nonneg l2]
      set Kbase_nat := (L / p.W1 + 1) * ((p.R2 + 1) * (p.R3 + 1) + (p.R3 + 1) * Wloc) +
        (L / p.W2 + 1) * W + ((piBnd_for N).length + (F_for N X L).length + 1) * W + W ^ 2
      have hKbase_R : (Kbase_nat : ℝ) ≤
          3 * 10 ^ 9 * ((L : ℝ) * l2 ^ 2 / l1) + 4 * 10 ^ 4 * ((N : ℝ) / l1 ^ 90) + 3 * 10 ^ 7 * l1 ^ 2 := by
        have hm1 := mul_le_mul hLW1 hR23Wloc (by positivity) (by positivity)
        have hm2 := mul_le_mul hLW2 c.hW_hi (Nat.cast_nonneg W) (by positivity)
        have hpiF : ((piBnd_for N).length : ℝ) + ((F_for N X L).length : ℝ) + 1 ≤ 3 * (N : ℝ) / l1 ^ 91 + 1 := by
          have h1 : (N : ℝ) / l1 ^ 150 ≤ (N : ℝ) / l1 ^ 91 :=
            div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 91) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
          linarith only [hpiLen_R, hFlen_iv, h1,
            show 2 * (N : ℝ) / l1 ^ 91 = 2 * ((N : ℝ) / l1 ^ 91) by ring,
            show 3 * (N : ℝ) / l1 ^ 91 = 3 * ((N : ℝ) / l1 ^ 91) by ring]
        have hm3 := mul_le_mul hpiF c.hW_hi (Nat.cast_nonneg W) (by positivity)
        have hW2_sq : (W : ℝ) ^ 2 ≤ 16 * 10 ^ 6 * l1 ^ 2 := by nlinarith only [c.hW_hi, Nat.cast_nonneg (α := ℝ) W, hl1_pos]
        have hl2_1 : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 2
        have hl1_sq : l1 ≤ l1 ^ 2 := by nlinarith only [c.hl1]
        have hdiv90 : (N : ℝ) / l1 ^ 91 * l1 = (N : ℝ) / l1 ^ 90 := by field_simp [hl1_pos.ne']
        have hnnL : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
        have hnnN : 0 ≤ (N : ℝ) / l1 ^ 90 := by positivity
        have hnnl : 0 ≤ l1 ^ 2 := sq_nonneg l1
        dsimp only [Kbase_nat]; push_cast
        linarith only [hm1, hm2, hm3, hW2_sq, hl2_1, hl1_sq, hdiv90, hnnL, hnnN, hnnl,
          show (2000 * ((L : ℝ) / l1) + 1) * (10 ^ 6 * l2 ^ 2) = 2 * 10 ^ 9 * ((L : ℝ) * l2 ^ 2 / l1) + 10 ^ 6 * l2 ^ 2 by ring,
          show (2 * (N : ℝ) / l1 ^ 91 + 1) * (4000 * l1) = 8000 * ((N : ℝ) / l1 ^ 91 * l1) + 4000 * l1 by ring,
          show (3 * (N : ℝ) / l1 ^ 91 + 1) * (4000 * l1) = 12000 * ((N : ℝ) / l1 ^ 91 * l1) + 4000 * l1 by ring]
      have hCbr_le : (Cbr : ℝ) ≤ (Cbr : ℝ) + 1 := by linarith
      have hCm0_nn : 0 ≤ Cm0 := by linarith only [hCm0_1]
      have hMp_nn : 0 ≤ Mp := by linarith only [c.hMp1]
      refine ⟨?_, ?_⟩
      · -- Time bound
        set BT_iv : ℝ := (L : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 20 + l1 ^ 10
        have hBT_nn : 0 ≤ BT_iv := by dsimp only [BT_iv]; positivity
        -- Term 1: `(L / W1 + 1) * (R2 + R3 + 1)^7`
        have hT_dec : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 ≤ 10 ^ 28 * BT_iv := by
          have h1 : (p.R2 : ℝ) + (p.R3 : ℝ) + 1 ≤ 2000 * l2 := by linarith only [c.hR2_hi, c.hR3_hi, c.hl2]
          have h7 : ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 ≤ 2 * 10 ^ 23 * l2 ^ 7 := by
            have h := pow_le_pow_left₀ (by positivity) h1 7
            linarith only [h, show (2000 * l2) ^ 7 = 128 * 10 ^ 21 * l2 ^ 7 by ring, pow_nonneg hl2_pos.le 7]
          have hm := mul_le_mul hLW1 h7 (by positivity) (by positivity)
          have hl27_10 : l2 ^ 7 ≤ l1 ^ 10 := le_trans (pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 7) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
          have hL7 : (L : ℝ) * l2 ^ 7 / l1 ≤ BT_iv := by dsimp only [BT_iv]; linarith only [show 0 ≤ (N : ℝ) / l1 ^ 20 + l1 ^ 10 by positivity]
          have h10 : l1 ^ 10 ≤ BT_iv := by dsimp only [BT_iv]; linarith only [show 0 ≤ (L : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 20 by positivity]
          linarith only [hm, hl27_10, hL7, h10, hBT_nn,
            show (2000 * ((L : ℝ) / l1) + 1) * (2 * 10 ^ 23 * l2 ^ 7) =
              4 * 10 ^ 26 * ((L : ℝ) * l2 ^ 7 / l1) + 2 * 10 ^ 23 * l2 ^ 7 by ring]
        -- Term 2: `Kbase`
        have hT_Kbase : (Kbase_nat : ℝ) ≤ 10 ^ 10 * BT_iv := by
          have h27 : (L : ℝ) * l2 ^ 2 / l1 ≤ (L : ℝ) * l2 ^ 7 / l1 := by
            have h : l2 ^ 2 ≤ l2 ^ 7 := pow_le_pow_right₀ (by linarith only [c.hl2]) (by decide)
            have hm := mul_le_mul_of_nonneg_left h (div_nonneg (Nat.cast_nonneg L) hl1_pos.le)
            linarith only [hm, show (L : ℝ) / l1 * l2 ^ 2 = (L : ℝ) * l2 ^ 2 / l1 by ring, show (L : ℝ) / l1 * l2 ^ 7 = (L : ℝ) * l2 ^ 7 / l1 by ring]
          have h90 : (N : ℝ) / l1 ^ 90 ≤ (N : ℝ) / l1 ^ 20 :=
            div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 20) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
          have h210 : l1 ^ 2 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          have hsum : (L : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1 ^ 2 ≤ BT_iv := by dsimp only [BT_iv]; linarith only [h27, h90, h210]
          have hnn1 : 0 ≤ (L : ℝ) * l2 ^ 2 / l1 := by positivity
          have hnn2 : 0 ≤ (N : ℝ) / l1 ^ 90 := by positivity
          have hnn3 : 0 ≤ l1 ^ 2 := sq_nonneg l1
          linarith only [hKbase_R, hsum, hnn1, hnn2, hnn3, hBT_nn]
        -- Term 3: `mulTimeBound M (2 * W)`
        have hT_mul : (mulTimeBound M (2 * W) : ℝ) ≤ 2 * 10 ^ 5 * (Cm0 * BT_iv) := by
          have h1 : l1 * l2 ≤ l1 ^ 10 :=
            le_trans (show l1 * l2 ≤ l1 ^ 2 by nlinarith only [c.hl2_le_l1, hl1_pos])
              (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
          have h2 : l1 ^ 10 ≤ BT_iv := by dsimp only [BT_iv]; linarith only [show 0 ≤ (L : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 20 by positivity]
          have hm := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ 2 * 10 ^ 5 * Cm0 by positivity)
          linarith only [hmul2W_T, hm, show 2 * 10 ^ 5 * Cm0 * (l1 * l2) = 2 * 10 ^ 5 * Cm0 * l1 * l2 by ring,
            show 2 * 10 ^ 5 * Cm0 * BT_iv = 2 * 10 ^ 5 * (Cm0 * BT_iv) by ring]
        -- Term 4: `numAks * ((W2 + 1) * W^27 * (mulTimeBound M (2 * W) + 1))`
        have hT_aks : (aksRepairCount inp : ℝ) * (((p.W2 : ℝ) + 1) * (W : ℝ) ^ 27 * ((mulTimeBound M (2 * W) : ℝ) + 1)) ≤
            10 ^ 128 * (Cm0 * BT_iv) := by
          have hW2p1 : (p.W2 : ℝ) + 1 ≤ 2 * l1 ^ 92 := by
            have : (1 : ℝ) ≤ l1 ^ 92 := one_le_pow₀ (by linarith only [c.hl1])
            linarith only [hW2_92, this]
          have hW27 : (W : ℝ) ^ 27 ≤ 10 ^ 108 * l1 ^ 27 := by
            have hW10 : (W : ℝ) ≤ 10 ^ 4 * l1 := by linarith only [c.hW_hi, hl1_pos]
            have h := pow_le_pow_left₀ (Nat.cast_nonneg W) hW10 27
            have heq : ((10 ^ 4 : ℝ) * l1) ^ 27 = 10 ^ 108 * l1 ^ 27 := by rw [mul_pow, ← pow_mul]
            linarith only [h, heq]
          have hM1 : (mulTimeBound M (2 * W) : ℝ) + 1 ≤ 3 * 10 ^ 5 * Cm0 * l1 ^ 2 := by
            have h12 : l1 * l2 ≤ l1 ^ 2 := by nlinarith only [c.hl2_le_l1, hl1_pos]
            have h1c : (1 : ℝ) ≤ Cm0 * l1 ^ 2 := by nlinarith only [hCm0_1, c.hl1]
            have hm := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 2 * 10 ^ 5 * Cm0 by positivity)
            linarith only [hmul2W_T, hm, h1c, show 2 * 10 ^ 5 * Cm0 * (l1 * l2) = 2 * 10 ^ 5 * Cm0 * l1 * l2 by ring]
          have hm1 := mul_le_mul hW2p1 hW27 (by positivity) (by positivity)
          have hm2 := mul_le_mul hm1 hM1 (by positivity) (by positivity)
          have hm3 := mul_le_mul hnumAks hm2 (by positivity) (by positivity)
          have hrew : 2 * (N : ℝ) / l1 ^ 145 * (2 * l1 ^ 92 * (10 ^ 108 * l1 ^ 27) * (3 * 10 ^ 5 * Cm0 * l1 ^ 2)) =
              12 * 10 ^ 113 * (Cm0 * ((N : ℝ) / l1 ^ 24)) := by field_simp [hl1_pos.ne']; ring
          have h24 : (N : ℝ) / l1 ^ 24 ≤ BT_iv := by
            have h1 : (N : ℝ) / l1 ^ 24 ≤ (N : ℝ) / l1 ^ 20 :=
              div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 20) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
            dsimp only [BT_iv]; linarith only [h1, show 0 ≤ (L : ℝ) * l2 ^ 7 / l1 + l1 ^ 10 by positivity]
          have hm4 := mul_le_mul_of_nonneg_left h24 hCm0_nn
          have hnnC : 0 ≤ Cm0 * BT_iv := mul_nonneg hCm0_nn hBT_nn
          linarith only [hm3, hrew, hm4, hnnC]
        have hBT_cm : BT_iv ≤ Cm0 * BT_iv := le_mul_of_one_le_left hBT_nn hCm0_1
        have htot_in : (((L / p.W1 : ℕ) : ℝ) + 1) * ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 + (Kbase_nat : ℝ) +
            (mulTimeBound M (2 * W) : ℝ) +
            (aksRepairCount inp : ℝ) * (((p.W2 : ℝ) + 1) * (W : ℝ) ^ 27 * ((mulTimeBound M (2 * W) : ℝ) + 1)) ≤
            10 ^ 129 * (Cm0 * BT_iv) := by
          have hnnC : 0 ≤ Cm0 * BT_iv := mul_nonneg hCm0_nn hBT_nn
          linarith only [hT_dec, hT_Kbase, hT_mul, hT_aks, hBT_cm, hnnC]
        have htR : ((tmDecodeCertifyInterval M).timeOf inp : ℝ) ≤
            (Cbr : ℝ) * ((((L / p.W1 : ℕ) : ℝ) + 1) * ((p.R2 : ℝ) + (p.R3 : ℝ) + 1) ^ 7 + (Kbase_nat : ℝ) +
              (mulTimeBound M (2 * W) : ℝ) +
              (aksRepairCount inp : ℝ) * (((p.W2 : ℝ) + 1) * (W : ℝ) ^ 27 * ((mulTimeBound M (2 * W) : ℝ) + 1))) := by
          have h := Nat.cast_le (α := ℝ).mpr hbd.1
          dsimp only [Kbase_nat, inp, X, L] at h ⊢
          push_cast at h ⊢; exact h
        have hmul := mul_le_mul hCbr_le htot_in (by positivity) (by positivity)
        linarith only [htR, hmul, show ((Cbr : ℝ) + 1) * (10 ^ 129 * (Cm0 * BT_iv)) = ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * BT_iv by ring]
      · -- Space bound
        set S : ℝ := (N : ℝ) * l2 / l1
        have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
        have hCM_1 : 1 ≤ Cm0 * Mp := one_le_mul_of_one_le_of_one_le hCm0_1 c.hMp1
        have hS_cm : S ≤ Cm0 * Mp * S := le_mul_of_one_le_left hS_nn hCM_1
        have hL_S : (L : ℝ) * l2 ^ 2 / l1 ≤ 4 * S := by
          have hLR : (L : ℝ) ≤ 4 * (N : ℝ) / l2 := le_trans (by exact_mod_cast hL_L1) c.hL1_hi
          have hm := mul_le_mul_of_nonneg_right hLR (div_nonneg (sq_nonneg l2) hl1_pos.le)
          have hrew1 : (L : ℝ) * (l2 ^ 2 / l1) = (L : ℝ) * l2 ^ 2 / l1 := by ring
          have hrew2 : 4 * (N : ℝ) / l2 * (l2 ^ 2 / l1) = 4 * S := by
            dsimp only [S]; field_simp [hl2_pos.ne', hl1_pos.ne']
          linarith only [hm, hrew1, hrew2]
        have hN90_S : (N : ℝ) / l1 ^ 90 ≤ S := by
          have h1 : (N : ℝ) / l1 ^ 90 ≤ (N : ℝ) / l1 :=
            div_le_div_of_nonneg_left hN_pos.le hl1_pos (le_self_pow₀ (by linarith only [c.hl1]) (by decide))
          have h2 : (N : ℝ) / l1 ≤ S := by
            have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2] : (1 : ℝ) ≤ l2)
            dsimp only [S]; linarith only [this, show (N : ℝ) / l1 * l2 = (N : ℝ) * l2 / l1 by ring]
          linarith only [h1, h2]
        have hl100_S : l1 ^ 100 ≤ S := by
          have h1 : l1 ^ 101 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
            le_trans (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)) c.h150
          have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have h3 : l1 ^ 100 ≤ (N : ℝ) / l1 := by
            rw [le_div_iff₀ hl1_pos]
            linarith only [h1, h2, show l1 ^ 100 * l1 = l1 ^ 101 by ring]
          have h4 : (N : ℝ) / l1 ≤ S := by
            have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (by linarith only [c.hl2] : (1 : ℝ) ≤ l2)
            dsimp only [S]; linarith only [this, show (N : ℝ) / l1 * l2 = (N : ℝ) * l2 / l1 by ring]
          linarith only [h3, h4]
        have hS_Kbase : (Kbase_nat : ℝ) ≤ 10 ^ 11 * S := by
          have h2_100 : l1 ^ 2 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [hKbase_R, hL_S, hN90_S, h2_100, hl100_S, hS_nn]
        have hS_W2W : ((p.W2 : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 4 * S := by
          have h1 : (p.W2 : ℝ) + 1 ≤ 2 * l1 ^ 92 := by
            have : (1 : ℝ) ≤ l1 ^ 92 := one_le_pow₀ (by linarith only [c.hl1])
            linarith only [hW2_92, this]
          have hm := mul_le_mul h1 c.hW_hi (Nat.cast_nonneg W) (by positivity)
          have h93 : l1 ^ 93 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [hm, h93, hl100_S, hS_nn, show 2 * l1 ^ 92 * (4000 * l1) = 8000 * l1 ^ 93 by ring]
        have hS_W27 : (W : ℝ) ^ 27 ≤ 10 ^ 108 * S := by
          have hW10 : (W : ℝ) ≤ 10 ^ 4 * l1 := by linarith only [c.hW_hi, hl1_pos]
          have h := pow_le_pow_left₀ (Nat.cast_nonneg W) hW10 27
          have heq : ((10 ^ 4 : ℝ) * l1) ^ 27 = 10 ^ 108 * l1 ^ 27 := by rw [mul_pow, ← pow_mul]
          have h27 : l1 ^ 27 ≤ l1 ^ 100 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
          linarith only [h, heq, h27, hl100_S, hS_nn]
        have hS_mul : (mulSpace M (2 * W) : ℝ) ≤ 2 * 10 ^ 5 * (Cm0 * Mp * S) := by
          have h1 : l1 * l2 ≤ l1 ^ 100 :=
            le_trans (show l1 * l2 ≤ l1 ^ 2 by nlinarith only [c.hl2_le_l1, hl1_pos])
              (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
          have hm := mul_le_mul_of_nonneg_left (le_trans h1 hl100_S) (show 0 ≤ 2 * 10 ^ 5 * Cm0 * Mp by positivity)
          linarith only [hmul2W_S, hm, show 2 * 10 ^ 5 * Cm0 * Mp * (l1 * l2) = 2 * 10 ^ 5 * Cm0 * Mp * l1 * l2 by ring,
            show 2 * 10 ^ 5 * Cm0 * Mp * S = 2 * 10 ^ 5 * (Cm0 * Mp * S) by ring]
        have hS_aks : (aksRepairCount inp : ℝ) * (((p.W2 : ℝ) + 1) * (Wloc : ℝ)) ≤ 10 ^ 4 * S := by
          have h1 : (p.W2 : ℝ) + 1 ≤ 2 * l1 ^ 92 := by
            have : (1 : ℝ) ≤ l1 ^ 92 := one_le_pow₀ (by linarith only [c.hl1])
            linarith only [hW2_92, this]
          have hm1 := mul_le_mul h1 hWloc_hi (Nat.cast_nonneg Wloc) (by positivity)
          have hm2 := mul_le_mul hnumAks hm1 (by positivity) (by positivity)
          have hrew : 2 * (N : ℝ) / l1 ^ 145 * (2 * l1 ^ 92 * (200 * l2)) = 800 * ((N : ℝ) * l2 / l1 ^ 53) := by
            field_simp [hl1_pos.ne']; ring
          have h53 : (N : ℝ) * l2 / l1 ^ 53 ≤ S :=
            div_le_div_of_nonneg_left (mul_nonneg hN_pos.le hl2_pos.le) hl1_pos (le_self_pow₀ (by linarith only [c.hl1]) (by decide))
          linarith only [hm2, hrew, h53, hS_nn]
        have htot_s : (Kbase_nat : ℝ) + ((p.W2 : ℝ) + 1) * (W : ℝ) + (W : ℝ) ^ 27 + (mulSpace M (2 * W) : ℝ) +
            (aksRepairCount inp : ℝ) * (((p.W2 : ℝ) + 1) * (Wloc : ℝ)) ≤ 10 ^ 120 * (Cm0 * Mp * S) := by
          have hnnC : 0 ≤ Cm0 * Mp * S := mul_nonneg (mul_nonneg hCm0_nn hMp_nn) hS_nn
          linarith only [hS_Kbase, hS_W2W, hS_W27, hS_mul, hS_aks, hS_cm, hnnC]
        have hsR : ((tmDecodeCertifyInterval M).spaceOf inp : ℝ) ≤
            (Cbr : ℝ) * ((Kbase_nat : ℝ) + ((p.W2 : ℝ) + 1) * (W : ℝ) + (W : ℝ) ^ 27 + (mulSpace M (2 * W) : ℝ) +
              (aksRepairCount inp : ℝ) * (((p.W2 : ℝ) + 1) * (Wloc : ℝ))) := by
          have h := Nat.cast_le (α := ℝ).mpr hbd.2
          dsimp only [Kbase_nat, inp, X, L] at h ⊢
          push_cast at h ⊢; exact h
        have hmul := mul_le_mul hCbr_le htot_s (by positivity) (by positivity)
        linarith only [hsR, hmul, show ((Cbr : ℝ) + 1) * (10 ^ 120 * (Cm0 * Mp * S)) = ((Cbr : ℝ) + 1) * Cm0 * Mp * 10 ^ 120 * S by ring]
    refine ⟨?_, ?_⟩
    · -- Sum time bounds over `thm2AllIntervals p`
      have hsum1 := list_sum_cast_le_of_bound
        (fun iv : ℕ × ℕ => (tmDecodeCertifyInterval M).timeOf
          ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, clipN_for N))),
            ((T_for N iv.1 iv.2, F_for N iv.1 iv.2), (piBnd_for N, prev_for N iv.1))))
        (fun iv : ℕ × ℕ => ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * ((iv.2 : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 20 + l1 ^ 10))
        (thm2AllIntervals p) (fun iv hiv => (hpt iv hiv).1)
      have hmap_sum : ((thm2AllIntervals p).map fun iv =>
          ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * ((iv.2 : ℝ) * l2 ^ 7 / l1 + (N : ℝ) / l1 ^ 20 + l1 ^ 10)).sum =
          ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 *
            ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 7 / l1 +
            ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 20 + l1 ^ 10) := by
        set ivs := thm2AllIntervals p; clear_value ivs; clear * -
        induction ivs with
        | nil => simp
        | cons iv rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]; ring
      have hA : ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 7 / l1 ≤ 2 * ((N : ℝ) * l2 ^ 7 / l1) := by
        have hm := mul_le_mul_of_nonneg_right hall.2.1 (div_nonneg (pow_nonneg hl2_pos.le 7) hl1_pos.le)
        linarith only [hm,
          show ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * (l2 ^ 7 / l1) =
            ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 7 / l1 by ring,
          show 2 * (N : ℝ) * (l2 ^ 7 / l1) = 2 * ((N : ℝ) * l2 ^ 7 / l1) by ring]
      have hB : ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 20 + l1 ^ 10) ≤ 8 * ((N : ℝ) * l2 ^ 7 / l1) := by
        have h1 := mul_le_mul_of_nonneg_right hall.1 (show 0 ≤ (N : ℝ) / l1 ^ 20 + l1 ^ 10 by positivity)
        have h2 : l1 * ((N : ℝ) / l1 ^ 20) ≤ (N : ℝ) * l2 ^ 7 / l1 := by
          have ha : l1 * ((N : ℝ) / l1 ^ 20) = (N : ℝ) / l1 ^ 19 := by field_simp [hl1_pos.ne']
          have hb : (N : ℝ) / l1 ^ 19 ≤ (N : ℝ) / l1 :=
            div_le_div_of_nonneg_left hN_pos.le hl1_pos (le_self_pow₀ (by linarith only [c.hl1]) (by decide))
          have hc : (N : ℝ) / l1 ≤ (N : ℝ) * l2 ^ 7 / l1 := by
            have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (one_le_pow₀ (by linarith only [c.hl2]) : (1 : ℝ) ≤ l2 ^ 7)
            linarith only [this, show (N : ℝ) / l1 * l2 ^ 7 = (N : ℝ) * l2 ^ 7 / l1 by ring]
          linarith only [ha, hb, hc]
        have h3 : 6 * l1 ^ 11 ≤ (N : ℝ) * l2 ^ 7 / l1 := by
          have ha : 6 * l1 ^ 12 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
            have h12 : 6 * l1 ^ 12 ≤ l1 ^ 13 := by nlinarith only [c.hl1, pow_nonneg hl1_pos.le 12]
            have h13 : l1 ^ 13 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            linarith only [h12, h13, c.h150]
          have hb : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
            calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              _ = (N : ℝ) := Real.rpow_one _
          have hc : 6 * l1 ^ 11 ≤ (N : ℝ) / l1 := by
            rw [le_div_iff₀ hl1_pos]; linarith only [ha, hb, show 6 * l1 ^ 11 * l1 = 6 * l1 ^ 12 by ring]
          have hd : (N : ℝ) / l1 ≤ (N : ℝ) * l2 ^ 7 / l1 := by
            have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (one_le_pow₀ (by linarith only [c.hl2]) : (1 : ℝ) ≤ l2 ^ 7)
            linarith only [this, show (N : ℝ) / l1 * l2 ^ 7 = (N : ℝ) * l2 ^ 7 / l1 by ring]
          linarith only [hc, hd]
        have hnn : 0 ≤ (N : ℝ) * l2 ^ 7 / l1 := by positivity
        linarith only [h1, h2, h3, hnn,
          show 6 * l1 * ((N : ℝ) / l1 ^ 20 + l1 ^ 10) = 6 * (l1 * ((N : ℝ) / l1 ^ 20)) + 6 * l1 ^ 11 by ring]
      rw [hmap_sum] at hsum1
      have hcoef_nn : 0 ≤ ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 := by have := hCm0_1; positivity
      have hAB := mul_le_mul_of_nonneg_left (show ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 7 / l1 +
          ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 20 + l1 ^ 10) ≤ 10 * ((N : ℝ) * l2 ^ 7 / l1) by
        linarith only [hA, hB]) hcoef_nn
      linarith only [hsum1, hAB,
        show ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 7 / l1 +
            ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 20 + l1 ^ 10) =
          ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * (((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 7 / l1 +
            ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 20 + l1 ^ 10)) by ring,
        show ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 129 * (10 * ((N : ℝ) * l2 ^ 7 / l1)) =
          ((Cbr : ℝ) + 1) * Cm0 * 10 ^ 130 * ((N : ℝ) * l2 ^ 7 / l1) by ring]
    · -- Peak space via `foldl_max_cast_le`
      exact foldl_max_cast_le _ _ _ (by have := hCm0_1; have := c.hMp1; positivity) fun iv hiv => (hpt iv hiv).2
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hsub := isBigO_N_div_polyLog_gapTime (a := 7) (b := 1) (by norm_num) hε
    refine IsBigO.trans (IsBigO.of_bound (((Cbr : ℝ) + 1) * Cm0 * 10 ^ 130) ?_) hsub
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    have hp7 : (log2 (N : ℝ)) ^ (7 : ℝ) = (log2 (N : ℝ)) ^ 7 := by norm_cast
    have hp1 : (log1 (N : ℝ)) ^ (1 : ℝ) = log1 (N : ℝ) := Real.rpow_one _
    rw [hp7, hp1, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.1
  · refine IsBigO.of_bound (((Cbr : ℝ) + 1) * Cm0 * Mp * 10 ^ 120) ?_
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2

end AsympBIrreducible

end PrimeFinTM2.TM2.Main
