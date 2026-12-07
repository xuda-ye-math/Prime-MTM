import PrimeFinTM2.GapEnumeration.MachineAndCorrectness

/-!
# Theorem 2 End-to-End Asymptotic Time & Working-Space Proofs

Connects the concrete deterministic `FinTM2` machine `tmTheorem2Gaps M` (from
`MachineAndCorrectness.lean`) to the aggregated phase-level asymptotic theorems
(`AsymptoticsTargetsAndPrecomputationPhases.lean`, `AsymptoticsConvolutionOverAllSegments.lean`,
`AsymptoticsEliminationOverAllIntervals.lean`, `AsymptoticsXorAndRepairPhases.lean`):

1. `tmTheorem2Gaps_time_isBigO`: for every `ε > 0`,
   `(fun N => ((tmTheorem2Gaps M).timeOf N : ℝ)) =O[atTop] thm2TimeTarget ε`.
2. `tmTheorem2Gaps_space_isBigO`:
   `(fun N => ((tmTheorem2Gaps M).spaceOf N : ℝ)) =O[atTop] thm2SpaceTarget`.
-/

open Turing Computability StateTransition Asymptotics Filter Real Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

section Theorem2MachineIrreducible
attribute [local irreducible] computeSieveParams mulTimeBound

/-! ## Section 1: Generic Output-Length & List-Aggregation Helpers -/

/-- For ANY `TM2Spec`, the encoded output length is bounded by `spaceOf`. -/
lemma tm2Spec_output_length_le_spaceOf {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M0 : TM2Spec ea eb f) (x : α) :
    (eb (f x)).length ≤ M0.spaceOf x := by
  let _ := M0.tm.kDecidableEq
  let _ := M0.tm.kFin
  rcases M0.runs x with ⟨h, hsp⟩
  have hhalt := hsp h.steps le_rfl
    (haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)) h.evals_in_steps
  have hmem : M0.tm.k₁ ∈ (Finset.univ : Finset M0.tm.K) := Finset.mem_univ _
  have hsingle : ((haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk M0.tm.k₁).length ≤
      totalSubSpace M0.tm (haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk :=
    Finset.single_le_sum (f := fun k => ((haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk k).length)
      (fun _ _ => Nat.zero_le _) hmem
  have hlen : ((haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk M0.tm.k₁).length =
      (eb (f x)).length := by
    simp [haltList]
  omega

/-- For ANY `TM2Spec`, the encoded output length is bounded by
`(ea x).length + M0.timeOf x * maxPushCount M0.tm`. -/
lemma tm2Spec_output_length_le_timeOf {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M0 : TM2Spec ea eb f) (x : α) :
    (eb (f x)).length ≤ (ea x).length + M0.timeOf x * maxPushCount M0.tm := by
  let _ := M0.tm.kDecidableEq
  let _ := M0.tm.kFin
  rcases M0.runs x with ⟨h, _⟩
  have htot : ∀ j, ∀ c' : M0.tm.Cfg,
      (flip Option.bind M0.tm.step)^[j] (some (initList M0.tm ((ea x).map M0.inputAlphabet.invFun))) = some c' →
      totalSubSpace M0.tm c'.stk ≤ (ea x).length + j * maxPushCount M0.tm := by
    intro j
    induction j with
    | zero =>
      intro c' hc'
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hc'
      subst hc'
      simp [totalSubSpace_initList]
    | succ j ih =>
      intro c' hc'
      rw [Function.iterate_succ_apply'] at hc'
      cases hprev : (flip Option.bind M0.tm.step)^[j]
          (some (initList M0.tm ((ea x).map M0.inputAlphabet.invFun))) with
      | none => rw [hprev] at hc'; cases hc'
      | some c₀ =>
        rw [hprev] at hc'
        have h1 := ih c₀ hprev
        have h2 := totalSubSpace_step M0.tm hc'
        have hr : (j + 1) * maxPushCount M0.tm = j * maxPushCount M0.tm + maxPushCount M0.tm := by ring
        omega
  have hhalt := htot h.steps (haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)) h.evals_in_steps
  have hsingle : ((haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk M0.tm.k₁).length ≤
      totalSubSpace M0.tm (haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk :=
    Finset.single_le_sum (f := fun k => ((haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hlen : ((haltList M0.tm ((eb (f x)).map M0.outputAlphabet.invFun)).stk M0.tm.k₁).length =
      (eb (f x)).length := by simp [haltList]
  have hmul : h.steps * maxPushCount M0.tm ≤ M0.timeOf x * maxPushCount M0.tm :=
    Nat.mul_le_mul_right _ h.steps_le_m
  omega

private lemma foldl_max_le_iff {xs : List ℕ} {a B : ℕ} :
    xs.foldl max a ≤ B ↔ a ≤ B ∧ ∀ x ∈ xs, x ≤ B := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma list_map_sum_eq_range {α : Type} [Inhabited α] (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ((List.range xs.length).map fun k => f (xs.getD k default)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, list_range_succ', List.map_cons,
      List.sum_cons, List.getD_cons_zero, List.map_map, ih]
    rfl

private lemma list_map_sum_le_of_le {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma list_map_sum_add {α : Type} (xs : List α) (f g : α → ℕ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma list_map_sum_const_mul {α : Type} (xs : List α) (c : ℕ) (f : α → ℕ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private lemma list_sum_range_eq_finset (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma isBigO_div_logSq_thm2Time {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm2TimeTarget ε := by
  have h1 := isBigO_N_div_polyLog_gapTime (a := 0) (b := 2) (by norm_num) hε
  refine IsBigO.trans ?_ h1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N _ hl1 hl2
  rw [Real.rpow_zero, mul_one, show (log1 (N : ℝ)) ^ (2 : ℝ) = (log1 (N : ℝ)) ^ 2 by norm_cast, one_mul]

private lemma isBigO_div_logSq_thm2Space :
    (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) =O[atTop] thm2SpaceTarget := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N hN hl1 hl2
  dsimp only [thm2SpaceTarget]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hl1_pos : 0 < log1 (N : ℝ) := by linarith
  have hl2_pos : 0 < log2 (N : ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  have h1 : (N : ℝ) / (log1 (N : ℝ)) ^ 2 ≤ (N : ℝ) / log1 (N : ℝ) :=
    div_le_div_of_nonneg_left hN_nn hl1_pos (by nlinarith)
  have h2 : (N : ℝ) / log1 (N : ℝ) ≤ (N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ log2 (N : ℝ) by linarith) (div_nonneg hN_nn hl1_pos.le)
    linarith [show (N : ℝ) / log1 (N : ℝ) * log2 (N : ℝ) = (N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ) by ring]
  linarith

private lemma isBigO_thm2Space_thm2Time {ε : ℝ} (hε : 0 < ε) :
    thm2SpaceTarget =O[atTop] thm2TimeTarget ε := by
  have h1 := isBigO_N_div_polyLog_gapTime (a := 1) (b := 1) (by norm_num) hε
  refine IsBigO.trans ?_ h1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
    tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N _ hl1 hl2
  dsimp only [thm2SpaceTarget]
  rw [Real.rpow_one, Real.rpow_one, one_mul]

private lemma isBigO_nat_le_of_eventually {f g : ℕ → ℕ} {h : ℕ → ℝ}
    (C : ℝ)
    (hle : ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ C * (g N : ℝ))
    (hg : (fun N => (g N : ℝ)) =O[atTop] h) :
    (fun N => (f N : ℝ)) =O[atTop] h := by
  refine IsBigO.trans ?_ hg
  refine IsBigO.of_bound C ?_
  filter_upwards [hle] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hN

private lemma list_map_sum_range_succ_shift (f : ℕ → ℕ) (n : ℕ) :
    f 0 + ((List.range n).map fun k => f (k + 1)).sum = ((List.range (n + 1)).map f).sum := by
  rw [list_range_succ', List.map_cons, List.sum_cons, List.map_map]; rfl

/-! ## Section 2: Canonical Data Families & Verification of Phase 6/7/8 Invariants -/

/-- Segment `s` output `(T_s, F_s)` of `evalCompressedSegmentFn`. -/
noncomputable def thm2SegOut (N s : ℕ) : EvalIntervalOut :=
  let p := computeSieveParams N
  evalCompressedSegmentFn
    (((thm2OuterConvParams p, thm2NearConvParams p), ((s, p.L1), (thm2NearE p, thm2NearL2 p))),
      genHigherPowerTriples p.n)

/-- Pre-XOR syndrome tape family `T_for N X L` on every interval `(X, L) ∈ thm2AllIntervals p`. -/
noncomputable def thm2T_for (N X L : ℕ) : FlatSyndromeTape :=
  let p := computeSieveParams N
  if X < p.L1 then
    let seg0 := thm2SegOut N 0
    let cW2 := (p.W2 / p.W1) * p.B1
    (((chunkLinear cW2 seg0.1).drop (X / p.W2)).take (L / p.W2)).flatten
  else
    (thm2SegOut N (X / p.L1)).1

/-- Overflow flag list family `F_for N X L`. -/
noncomputable def thm2F_for (N X _L : ℕ) : List ℕ :=
  let p := computeSieveParams N
  if X < p.L1 then (thm2SegOut N 0).2 else (thm2SegOut N (X / p.L1)).2

/-- Prime-tape family `P_for N X := (thm2OddPrimeState X).2`. -/
def thm2P_for (_N X : ℕ) : List ℕ := (thm2OddPrimeState X).2

/-- Previous-prime family `prev_for N X := (thm2OddPrimeState X).1`. -/
def thm2Prev_for (_N X : ℕ) : ℕ := (thm2OddPrimeState X).1

/-- Boundary prime counts family `piBnd_for N`. -/
noncomputable def thm2PiBnd_for (N : ℕ) : List ℕ :=
  let p := computeSieveParams N
  batchPrimeCountsRun p.n p.W2 (thm2BatchT p)

/-- Post-XOR syndrome tape family `T'_for N X L`. -/
noncomputable def thm2T'_for (N X L : ℕ) : FlatSyndromeTape :=
  let p := computeSieveParams N
  let E := elimOddSquares X (X + L) (thm2P_for N X)
  xorGapStreamIntoTapeFn (thm2T_for N X L, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))

private lemma thm2P_for_spec (N X : ℕ) :
    (gapDecode (thm2P_for N X)).Pairwise (· < ·) ∧
    ∀ q ∈ gapDecode (thm2P_for N X), q.Prime ∧ q < X := by
  dsimp only [thm2P_for]
  rw [gapDecode_thm2OddPrimeState]
  exact ⟨thm2OddPrimesBelow_pairwise_lt X, fun q hq =>
    let h := thm2OddPrimesBelow_mem_iff.mp hq; ⟨h.1, h.2.2⟩⟩

private lemma multiPairConvXor_flags_len_le
    (cp : ConvParams) (X L x0 W : ℕ) (pairs : List (List ℕ × List ℕ)) (T_in : FlatSyndromeTape)
    (hW : 1 ≤ W) (hXhi : (natEnc (X + L)).length ≤ W) :
    ∀ f ∈ (multiPairConvXorFn (T_in, ((cp, (X, (L, x0))), pairs))).2, (natEnc f).length ≤ W := by
  intro f hf
  have hraw := stage4Flags_raw_bounds cp X L x0 W
    (stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, true), omegaOfCp cp), pairs))))
    (stage3Fn ((cp, omegaOfCp cp), stage2AccumFn (cp, cpB1 cp) (multiStage1Fn (((cp, false), omegaOfCp cp), pairs))))
    hW hXhi (stage3Fn_length_eq _) (stage3Fn_length_eq _)
  unfold multiPairConvXorFn multiPairConvFn multiCompanionFn at hf
  rw [sortDedupNat_mem] at hf
  exact hraw.2.1 f hf

private lemma h3NearOffDiag_flags_len_le
    (cp : ConvParams) (X L yI e L2 W : ℕ) (T_in : FlatSyndromeTape)
    (hW : 1 ≤ W) (hXhi : (natEnc (X + L)).length ≤ W) :
    ∀ f ∈ (h3NearOffDiagFn (T_in, ((cp, (X, (L, yI))), (e, L2)))).2, (natEnc f).length ≤ W := by
  intro f hf
  unfold h3NearOffDiagFn h3NearCompanionFn at hf
  rw [sortDedupNat_mem, List.mem_flatten] at hf
  rcases hf with ⟨blk, hblk, hf⟩
  rcases List.mem_map.mp hblk with ⟨it, _, rfl⟩
  have hraw := stage4Flags_raw_bounds cp X L (x0OfW yI L2 it.1) W
    (stage3Fn ((cp, omegaOfCp cp), it.2.1)) (stage3Fn ((cp, omegaOfCp cp), it.2.2))
    hW hXhi (stage3Fn_length_eq _) (stage3Fn_length_eq _)
  exact hraw.2.1 f hf

/-- Every overflow flag produced by `evalCompressedSegmentFn` on segment `s < p.R1` has
bit-length `≤ thm2WorkW p`. -/
private lemma thm2SegOut_flags_len_le {N s : ℕ} (hguard : thm2FastGuard N (computeSieveParams N) = true)
    (hs : s < (computeSieveParams N).R1) :
    ∀ f ∈ (thm2SegOut N s).2, (natEnc f).length ≤ thm2WorkW (computeSieveParams N) := by
  set p := computeSieveParams N
  set cp := thm2OuterConvParams p
  set cpNear := thm2NearConvParams p
  set X := s * p.L1; set L := p.L1; set e := thm2NearE p; set L2 := thm2NearL2 p
  set W := thm2WorkW p
  have hH := thm2FastGuard_implies_evalSizeHyp N hguard s hs
  have hW : 1 ≤ W := by unfold W thm2WorkW; omega
  have hXhi : (natEnc (X + L)).length ≤ W :=
    le_trans (natEnc_length_mono (by omega : X + L ≤ 2 * X + 2 * L)) hH.h2XLL_W
  set T0 := List.replicate ((L / cpW1 cp) * cpB1 cp) false
  set r1 := stageH12IntFn 4 (T0, (cp, (X, L)))
  set r2 := stageH12BndFn 4 (r1.1, (cp, (X, L)))
  set r3 := stageH12IntFn 2 (r2.1, (cp, (X, L)))
  set r4 := stageH12BndFn 2 (r3.1, (cp, (X, L)))
  set r5 := stageH3OffFn (r4.1, (cp, (X, L)))
  set r6 := stageH3NearFn (r5.1, ((cpNear, (X, L)), (e, L2)))
  have hr1 : ∀ f ∈ r1.2, (natEnc f).length ≤ W := by
    dsimp only [r1, stageH12IntFn]; split_ifs
    · exact multiPairConvXor_flags_len_le cp X L (X - L) W _ T0 hW hXhi
    · intro _ h; exact absurd h List.not_mem_nil
  have hr2 : ∀ f ∈ r2.2, (natEnc f).length ≤ W :=
    multiPairConvXor_flags_len_le cp X L ((X / L) * L) W _ r1.1 hW hXhi
  have hr3 : ∀ f ∈ r3.2, (natEnc f).length ≤ W := by
    dsimp only [r3, stageH12IntFn]; split_ifs
    · exact multiPairConvXor_flags_len_le cp X L (X - L) W _ r2.1 hW hXhi
    · intro _ h; exact absurd h List.not_mem_nil
  have hr4 : ∀ f ∈ r4.2, (natEnc f).length ≤ W :=
    multiPairConvXor_flags_len_le cp X L ((X / L) * L) W _ r3.1 hW hXhi
  have hr5 : ∀ f ∈ r5.2, (natEnc f).length ≤ W := by
    dsimp only [r5, stageH3OffFn]; split_ifs
    · exact multiPairConvXor_flags_len_le cp X L (X - L / 2) W _ r4.1 hW hXhi
    · intro _ h; exact absurd h List.not_mem_nil
  have hr6 : ∀ f ∈ r6.2, (natEnc f).length ≤ W :=
    h3NearOffDiag_flags_len_le cpNear X L _ e L2 W r5.1 hW hXhi
  intro f hf
  have hf_raw : f ∈ (((((([] ++ r1.2) ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) ++ r6.2) := by
    change f ∈ sortDedupNat (((((([] ++ r1.2) ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) ++ r6.2) at hf
    exact (sortDedupNat_mem _ _).mp hf
  rcases List.mem_append.mp hf_raw with hf5 | h6
  · rcases List.mem_append.mp hf5 with hf4 | h5
    · rcases List.mem_append.mp hf4 with hf3 | h4
      · rcases List.mem_append.mp hf3 with hf2 | h3
        · rcases List.mem_append.mp hf2 with hf1 | h2
          · rcases List.mem_append.mp hf1 with h0 | h1
            · exact absurd h0 List.not_mem_nil
            · exact hr1 f h1
          · exact hr2 f h2
        · exact hr3 f h3
      · exact hr4 f h4
    · exact hr5 f h5
  · exact hr6 f h6

/-- Combined verification of ALL hypotheses of `thm2_gapTapeXor_time_space_isBigO` and
`thm2_blockRepair_time_space_isBigO` for our concrete runtime data families! -/
private lemma thm2_runtime_data_spec :
    ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N
      (∀ iv ∈ thm2AllIntervals p, (thm2T_for N iv.1 iv.2).length = (iv.2 / p.W1) * p.B1) ∧
      p.n ≤ p.n ∧
      (thm2PiBnd_for N).length = p.n / p.W2 ∧
      (∀ j < (thm2PiBnd_for N).length, (thm2PiBnd_for N).getD j 0 = PrimeMTM.primePi ((j + 1) * p.W2 - 1)) ∧
      (∀ iv ∈ thm2AllIntervals p,
        let X := iv.1; let L := iv.2
        (thm2T'_for N X L).length = (L / p.W1) * (2 * p.R2 * p.R3) ∧
        (thm2F_for N X L).Pairwise (· < ·) ∧
        (∀ x ∈ thm2F_for N X L, (natEnc x).length ≤ thm2WorkW p) ∧
        (((thm2F_for N X L).length : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150) ∧
        thm2Prev_for N X ≤ p.n ∧
        (∀ k < L / p.W2, X / p.W2 + k ∉ thm2F_for N X L →
          ∀ i < p.W2 / p.W1, ∀ t < 2 * p.R2 * p.R3,
            (thm2T'_for N X L).getD ((k * (p.W2 / p.W1) + i) * (2 * p.R2 * p.R3) + t) false =
              syndromeBit p.W1 p.R2 p.irredF2 t (fun u => decide (X + (k * (p.W2 / p.W1) + i) * p.W1 + u).Prime))) := by
  filter_upwards [eventually_ge_atTop thm2ThresholdN0, thm2_overflow_rhs_le,
    tendsto_natCast_log1.eventually (eventually_ge_atTop 20000)] with N hN hov hl1
  have hB := thm2ThresholdN0_spec hN
  rcases thm2ThresholdN0_guard_facts hN with
    ⟨hN1000, _, hW1_pos, hW2_2, hW3_pos, hR1_pos, hR2_2, hR3_pos, hB1_pos, hL1_2, hB1_eq, hn_eq, hn0_ge3, hn0_lt_L1, hdvdL1⟩
  set p := computeSieveParams N
  have hguard : thm2FastGuard N p = true := hB.2.2.2.2.1
  have hW2_pos : 1 ≤ p.W2 := by omega
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
  have hW2_L1 : p.W2 ∣ p.L1 := dvd_trans hW2_W3 hW3_L1
  have hW1_L1 : p.W1 ∣ p.L1 := dvd_trans hW1_W2 hW2_L1
  have hL1_le_n : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
  set n0 := thm2SmallCutoffN0 p
  have hW3_n0 : p.W3 ∣ n0 := by
    dsimp only [n0, thm2SmallCutoffN0]; simp [show p.W3 ≠ 0 by omega]
  have hW2_n0 : p.W2 ∣ n0 := dvd_trans hW2_W3 hW3_n0
  have hEs := thm2S0EpochsRev_spec (by omega : 1 ≤ n0) hn0_lt_L1 hW3_n0 hW3_L1
  -- Exact `piBnd` correctness
  have hPiEq : thm2PiBnd_for N = (List.range (p.n / p.W2)).map (fun j => PrimeMTM.primePi ((j + 1) * p.W2 - 1)) := by
    have hBpre := thm2FastGuard_implies_batch_preconds N p hguard
    exact batchPrimeCountsRun_eq hBpre.1 hBpre.2.1 hBpre.2.2.2.1 hBpre.2.2.2.2.1 hBpre.2.2.2.2.2
  have hPiLen : (thm2PiBnd_for N).length = p.n / p.W2 := by rw [hPiEq, List.length_map, List.length_range]
  have hPiGet : ∀ j < (thm2PiBnd_for N).length,
      (thm2PiBnd_for N).getD j 0 = PrimeMTM.primePi ((j + 1) * p.W2 - 1) := by
    intro j hj; rw [hPiEq] at hj ⊢
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  -- Overflow bound: `N / l1^170 ≤ N / l1^150`
  have hov150 : 72 * (p.B2 : ℝ) * ((2 * p.n : ℝ) * (Real.log (2 * p.n : ℝ) + 1) ^ 3) /
      ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150 := by
    have h1 : (N : ℝ) / (log1 (N : ℝ)) ^ 170 ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos (by linarith) 150)
        (pow_le_pow_right₀ (by linarith) (by decide))
    exact le_trans hov h1
  -- Per-segment properties for any `s < p.R1`
  have hSegProp : ∀ s < p.R1,
      let out := thm2SegOut N s
      out.2.Pairwise (· < ·) ∧
      out.1.length = (p.L1 / p.W1) * p.B1 ∧
      (∀ f ∈ out.2, (natEnc f).length ≤ thm2WorkW p) ∧
      ((out.2.length : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150) ∧
      (∀ i < p.L1 / p.W1, (s * p.L1 + i * p.W1) / p.W2 ∉ out.2 → ∀ t < p.B1,
        out.1.getD (i * p.B1 + t) false =
          syndromeBit p.W1 p.R2 p.irredF2 t (fun u => oddSquarePrimeIndicator (s * p.L1 + i * p.W1 + u))) := by
    intro s hs
    have hPrec := thm2FastGuard_implies_evalPrec N hguard s hs
    have hhp : ∀ m < s * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m := fun m hm => by
      have hm_n : m < p.n := by
        have h1 : s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
        have h2 : (s + 1) * p.L1 ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 (by omega)
        omega
      exact genHigherPowerTriples_count hm_n
    have hcor := tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
      s p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp
    have hov_s := tmEvalCompressedSegment_overflow_le (thm2OuterConvParams p) (thm2NearConvParams p)
      s p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp
    exact ⟨hcor.1, hcor.2.1, thm2SegOut_flags_len_le hguard hs, le_trans hov_s hov150, hcor.2.2⟩
  -- Shared per-interval proof once we have `T_for` length + soundness + `F_for` properties
  have hAllIv : ∀ iv ∈ thm2AllIntervals p,
      let X := iv.1; let L := iv.2
      (thm2T_for N X L).length = (L / p.W1) * p.B1 ∧
      (thm2T'_for N X L).length = (L / p.W1) * (2 * p.R2 * p.R3) ∧
      (thm2F_for N X L).Pairwise (· < ·) ∧
      (∀ x ∈ thm2F_for N X L, (natEnc x).length ≤ thm2WorkW p) ∧
      (((thm2F_for N X L).length : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150) ∧
      thm2Prev_for N X ≤ p.n ∧
      (∀ k < L / p.W2, X / p.W2 + k ∉ thm2F_for N X L →
        ∀ i < p.W2 / p.W1, ∀ t < 2 * p.R2 * p.R3,
          (thm2T'_for N X L).getD ((k * (p.W2 / p.W1) + i) * (2 * p.R2 * p.R3) + t) false =
            syndromeBit p.W1 p.R2 p.irredF2 t (fun u => decide (X + (k * (p.W2 / p.W1) + i) * p.W1 + u).Prime)) := by
    intro iv hiv
    -- Extract `(X, L)` structural properties + pre-XOR tape correctness
    have hPre :
        3 ≤ iv.1 ∧ 9 * iv.1 ≥ iv.1 + iv.2 ∧ iv.1 + iv.2 ≤ p.n ∧ p.W2 ∣ iv.1 ∧ p.W2 ∣ iv.2 ∧
        (thm2T_for N iv.1 iv.2).length = (iv.2 / p.W1) * p.B1 ∧
        (thm2F_for N iv.1 iv.2).Pairwise (· < ·) ∧
        (∀ x ∈ thm2F_for N iv.1 iv.2, (natEnc x).length ≤ thm2WorkW p) ∧
        (((thm2F_for N iv.1 iv.2).length : ℝ) ≤ (N : ℝ) / (log1 (N : ℝ)) ^ 150) ∧
        (∀ i < iv.2 / p.W1, (iv.1 + i * p.W1) / p.W2 ∉ thm2F_for N iv.1 iv.2 → ∀ t < p.B1,
          (thm2T_for N iv.1 iv.2).getD (i * p.B1 + t) false =
            syndromeBit p.W1 p.R2 p.irredF2 t (fun u => oddSquarePrimeIndicator (iv.1 + i * p.W1 + u))) := by
      unfold thm2AllIntervals at hiv
      rcases List.mem_append.mp hiv with hs0 | hsr
      · rcases List.mem_map.mp hs0 with ⟨ab, hab, rfl⟩
        have hab' : ab ∈ thm2S0EpochsRev n0 p.L1 := List.mem_reverse.mp hab
        have hp := hEs.2.2.1 ab hab'
        have hltL1 : ab.1 < p.L1 := by omega
        have hW2a : p.W2 ∣ ab.1 := dvd_trans hW2_W3 hp.2.2.2.2.1
        have hW2b : p.W2 ∣ ab.2 := dvd_trans hW2_W3 hp.2.2.2.2.2
        have hW2L : p.W2 ∣ (ab.2 - ab.1) := Nat.dvd_sub hW2b hW2a
        have hS0 := hSegProp 0 hR1_pos
        dsimp only at hS0
        have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1_W2
        have hc_pos : 1 ≤ (p.W2 / p.W1) * p.B1 := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hW2_pos hW1_W2) hW1_pos) hB1_pos
        have hT0_m : (thm2SegOut N 0).1.length = (p.L1 / p.W2) * ((p.W2 / p.W1) * p.B1) := by
          have hdiv : p.L1 / p.W1 = (p.L1 / p.W2) * (p.W2 / p.W1) := by
            have h1 : p.L1 = (p.L1 / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2_L1]
            conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
          rw [hS0.2.1, hdiv]; ring
        have hcl := chunkLinear_drop_take_flatten hc_pos hT0_m
        have hab_sub : ab.1 / p.W2 + (ab.2 - ab.1) / p.W2 ≤ p.L1 / p.W2 := by
          have h1 : (ab.1 / p.W2 + (ab.2 - ab.1) / p.W2) * p.W2 = ab.2 := by
            rw [Nat.add_mul, Nat.div_mul_cancel hW2a, Nat.div_mul_cancel hW2L]; omega
          have h2 : ab.1 / p.W2 + (ab.2 - ab.1) / p.W2 = ab.2 / p.W2 := by
            conv_rhs => rw [← h1]
            rw [Nat.mul_div_cancel _ (by omega : 0 < p.W2)]
          rw [h2]; exact Nat.div_le_div_right hp.2.2.1
        have hT_eq : thm2T_for N ab.1 (ab.2 - ab.1) =
            (((chunkLinear ((p.W2 / p.W1) * p.B1) (thm2SegOut N 0).1).drop (ab.1 / p.W2)).take ((ab.2 - ab.1) / p.W2)).flatten := by
          dsimp only [thm2T_for]; simp [show ab.1 < (computeSieveParams N).L1 from hltL1]; rfl
        have hF_eq : thm2F_for N ab.1 (ab.2 - ab.1) = (thm2SegOut N 0).2 := by
          dsimp only [thm2F_for]; simp [show ab.1 < (computeSieveParams N).L1 from hltL1]
        have hT_len : (thm2T_for N ab.1 (ab.2 - ab.1)).length = ((ab.2 - ab.1) / p.W1) * p.B1 := by
          rw [hT_eq, hcl.2.2 (ab.1 / p.W2) ((ab.2 - ab.1) / p.W2) hab_sub, List.length_take, List.length_drop, hT0_m]
          have hdiv : (ab.2 - ab.1) / p.W1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) := by
            have h1 : ab.2 - ab.1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) * p.W1 := by
              rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
            conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
          have hsub_mul : ab.1 / p.W2 * ((p.W2 / p.W1) * p.B1) + (ab.2 - ab.1) / p.W2 * ((p.W2 / p.W1) * p.B1) ≤
              p.L1 / p.W2 * ((p.W2 / p.W1) * p.B1) := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hab_sub
          rw [Nat.min_eq_left (by omega), hdiv]; ring
        refine ⟨by omega, by omega, by omega, hW2a, hW2L, hT_len, hF_eq ▸ hS0.1,
          hF_eq ▸ hS0.2.2.1, hF_eq ▸ hS0.2.2.2.1, fun i hi hnotF t ht => ?_⟩
        rw [hT_eq]
        have hlt_sub : i * p.B1 + t < ((ab.2 - ab.1) / p.W2) * ((p.W2 / p.W1) * p.B1) := by
          have h1 : i * p.B1 + t < ((ab.2 - ab.1) / p.W1) * p.B1 := by
            have h2 : (i + 1) * p.B1 ≤ ((ab.2 - ab.1) / p.W1) * p.B1 := Nat.mul_le_mul_right p.B1 hi
            have h3 : (i + 1) * p.B1 = i * p.B1 + p.B1 := by ring
            omega
          have hdiv : (ab.2 - ab.1) / p.W1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) := by
            have h1' : ab.2 - ab.1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) * p.W1 := by
              rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
            conv_lhs => rw [h1']; exact Nat.mul_div_cancel _ hW1_pos
          rw [hdiv, mul_assoc] at h1; exact h1
        rw [hcl.2.2 (ab.1 / p.W2) ((ab.2 - ab.1) / p.W2) hab_sub, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hlt_sub, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        set i0 := (ab.1 / p.W2) * (p.W2 / p.W1) + i
        have hidx_eq : (ab.1 / p.W2) * ((p.W2 / p.W1) * p.B1) + (i * p.B1 + t) = i0 * p.B1 + t := by
          dsimp only [i0]; ring
        have hpos_eq : 0 * p.L1 + i0 * p.W1 = ab.1 + i * p.W1 := by
          dsimp only [i0]; rw [zero_mul, zero_add, Nat.add_mul, mul_assoc, hqW1, Nat.div_mul_cancel hW2a]
        have hi0_lt : i0 < p.L1 / p.W1 := by
          have hdiv : p.L1 / p.W1 = (p.L1 / p.W2) * (p.W2 / p.W1) := by
            have h1 : p.L1 = (p.L1 / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2_L1]
            conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
          have hdiv2 : (ab.2 - ab.1) / p.W1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) := by
            have h1 : ab.2 - ab.1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) * p.W1 := by
              rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
            conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
          rw [hdiv]; dsimp only [i0]; rw [hdiv2] at hi
          have h1 := Nat.mul_le_mul_right (p.W2 / p.W1) hab_sub
          rw [Nat.add_mul] at h1; omega
        rw [hidx_eq, hS0.2.2.2.2 i0 hi0_lt (by rw [hpos_eq, ← hF_eq]; exact hnotF) t ht]
        simp only [hpos_eq]
      · rcases List.mem_map.mp hsr with ⟨k, hk, rfl⟩
        have hk_lt : k < p.R1 - 1 := List.mem_range.mp hk
        set s := k + 1
        have hs_lt : s < p.R1 := by omega
        have hnotlt : ¬ (s * p.L1 < p.L1) := by
          have : p.L1 ≤ s * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos k); omega
        have hdiv_s : (s * p.L1) / p.L1 = s := Nat.mul_div_cancel s (by omega)
        have hT_eq : thm2T_for N (s * p.L1) p.L1 = (thm2SegOut N s).1 := by
          dsimp only [thm2T_for]
          simp [show ¬ (s * p.L1 < (computeSieveParams N).L1) from hnotlt, show (s * p.L1) / (computeSieveParams N).L1 = s from hdiv_s]
        have hF_eq : thm2F_for N (s * p.L1) p.L1 = (thm2SegOut N s).2 := by
          dsimp only [thm2F_for]
          simp [show ¬ (s * p.L1 < (computeSieveParams N).L1) from hnotlt, show (s * p.L1) / (computeSieveParams N).L1 = s from hdiv_s]
        have hS := hSegProp s hs_lt
        have hX3 : 3 ≤ s * p.L1 := by
          have : p.L1 ≤ s * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos k); omega
        have h9X : s * p.L1 + p.L1 ≤ 9 * (s * p.L1) := by
          have : p.L1 ≤ s * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos k); omega
        have hXLn : s * p.L1 + p.L1 ≤ p.n := by
          have h1 : s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
          rw [h1, hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
        exact ⟨hX3, h9X, hXLn, dvd_mul_of_dvd_right hW2_L1 s, hW2_L1,
          hT_eq ▸ hS.2.1, hF_eq ▸ hS.1, hF_eq ▸ hS.2.2.1, hF_eq ▸ hS.2.2.2.1,
          fun i hi hnotF t ht => by rw [hT_eq]; exact hS.2.2.2.2 i hi (by rwa [← hF_eq]) t ht⟩
    rcases hPre with ⟨hX3, h9X, hXLn, hW2X, hW2L, hTlen, hFpw, hFmem, hFlen, hTcor⟩
    set X := iv.1; set L := iv.2
    have hW1L : p.W1 ∣ L := dvd_trans hW1_W2 hW2L
    have hE_range : ∀ x ∈ gapDecode (elimOddSquares X (X + L) (thm2P_for N X)), X ≤ x ∧ x < X + L := by
      intro x hx
      rw [tmEliminateOddSquares_output_spec] at hx
      rcases mem_oddSquarePrimesIn.mp hx with ⟨_, _, _, _, _, _, hlo, hhi, _⟩
      exact ⟨hlo, hhi⟩
    have hXor := tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2
      hW1_pos hW1L (thm2T_for N X L) hTlen (elimOddSquares X (X + L) (thm2P_for N X)) hE_range
    have hT'_len : (thm2T'_for N X L).length = (L / p.W1) * (2 * p.R2 * p.R3) := by
      dsimp only [thm2T'_for]; rw [← hB1_eq]; exact hXor.1
    have hPrev_le : thm2Prev_for N X ≤ p.n := le_trans (thm2OddPrimeState_fst_le X) (by omega)
    refine ⟨hTlen, hT'_len, hFpw, hFmem, hFlen, hPrev_le, fun k hk hnotF i hi t ht => ?_⟩
    set idx := k * (p.W2 / p.W1) + i
    have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1_W2
    have hidx_lt : idx < L / p.W1 := by
      have hdiv : L / p.W1 = (L / p.W2) * (p.W2 / p.W1) := by
        have h1 : L = (L / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
        conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
      rw [hdiv]; dsimp only [idx]
      have h1 : k * (p.W2 / p.W1) + i < (k + 1) * (p.W2 / p.W1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk)
    have hblk_eq : (X + idx * p.W1) / p.W2 = X / p.W2 + k := by
      have hXeq : X = (X / p.W2) * p.W2 := (Nat.div_mul_cancel hW2X).symm
      have hidxW1 : idx * p.W1 = k * p.W2 + i * p.W1 := by dsimp only [idx]; rw [Nat.add_mul, mul_assoc, hqW1]
      have hsum : X + idx * p.W1 = (X / p.W2 + k) * p.W2 + i * p.W1 := by
        rw [hidxW1]; conv_lhs => rw [hXeq]
        ring
      have hiW1_lt : i * p.W1 < p.W2 := by
        have h2 := Nat.mul_le_mul_right p.W1 (show i + 1 ≤ p.W2 / p.W1 by omega); rw [hqW1] at h2
        have h3 : (i + 1) * p.W1 = i * p.W1 + p.W1 := by ring
        omega
      rw [hsum, mul_comm (X / p.W2 + k) p.W2, Nat.mul_add_div hW2_pos, Nat.div_eq_of_lt hiW1_lt, add_zero]
    rw [← hB1_eq] at ht ⊢
    dsimp only [thm2T'_for]
    rw [hXor.2 idx hidx_lt t ht, hTcor idx hidx_lt (by rw [hblk_eq]; exact hnotF) t ht, syndromeBit_xor]
    unfold syndromeBit
    refine congrArg (fun m => decide (m % 2 = 1)) (Finset.sum_congr rfl fun u hu => ?_)
    have hu_lt : u < p.W1 := Finset.mem_range.mp hu
    have hm_lt : X + idx * p.W1 + u < X + L := by
      have h1 : (idx + 1) * p.W1 ≤ L := by
        have := Nat.mul_le_mul_right p.W1 (show idx + 1 ≤ L / p.W1 by omega)
        rwa [Nat.div_mul_cancel hW1L] at this
      have h2 : (idx + 1) * p.W1 = idx * p.W1 + p.W1 := by ring
      omega
    have hbit := oddSquarePrimeIndicator_xor_elimOddSquares_eq_prime hX3 (by omega)
      (gapDecode_thm2OddPrimeState X) (X + idx * p.W1 + u) (by omega) hm_lt
    exact congrArg (fun b => if b && FiniteFields.evalChannelPhi ((u, t), (p.R2, p.irredF2)) then 1 else 0) hbit
  exact ⟨fun iv hiv => (hAllIv iv hiv).1, le_rfl, hPiLen, hPiGet, fun iv hiv => (hAllIv iv hiv).2⟩

/-! ## Section 3: Phase 1–4 Setup & Helper `=O[atTop]` Bounds -/

set_option maxHeartbeats 600000 in
private lemma thm2_computeParams_and_derived_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmComputeSieveParams M).timeOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmComputeSieveParams M).spaceOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmThm2DerivedParams M).timeOf (computeSieveParams N) : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmThm2DerivedParams M).spaceOf (computeSieveParams N) : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => (((natEnc N).length + (paramsEnc (computeSieveParams N)).length +
      (thm2DerivedEnc (thm2DerivedFn (computeSieveParams N))).length + 1 : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Ct, hCt⟩ := tmComputeSieveParams_timeOf_le M
  obtain ⟨Cs, hCs⟩ := tmComputeSieveParams_spaceOf_le M
  obtain ⟨CpE, hCpE⟩ := paramsEnc_computeSieveParams_length_le
  obtain ⟨Cd, hCd⟩ := tmThm2DerivedParams_bounds M
  obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Mp : ℝ := (maxPushCount M.tm : ℝ) + 1
  have hMp1 : 1 ≤ Mp := by dsimp only [Mp]; linarith [Nat.cast_nonneg (α := ℝ) (maxPushCount M.tm)]
  have hSub := isBigO_N_rpow_polyLog_div_logSq (α := 1 / 4) (β := 10) (by norm_num)
  have hEv : ∀ᶠ N : ℕ in atTop,
      let l1 := log1 (N : ℝ)
      let B := (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 10
      let p := computeSieveParams N
      ((tmComputeSieveParams M).timeOf N : ℝ) ≤ ((Ct : ℝ) + 1) * Cm * 10 ^ 16 * B ∧
      ((tmComputeSieveParams M).spaceOf N : ℝ) ≤ ((Cs : ℝ) + 1) * Cm * Mp * 10 ^ 12 * B ∧
      ((tmThm2DerivedParams M).timeOf p : ℝ) ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) ^ 2 * Cm * 10 ^ 10 * B ∧
      ((tmThm2DerivedParams M).spaceOf p : ℝ) ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * 10 ^ 10 * B ∧
      (((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1 : ℕ) : ℝ) ≤
        ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) * 100 * B := by
    filter_upwards [eventually_thm2Params_basic] with N hb
    set p := computeSieveParams N; set l1 := log1 (N : ℝ)
    set B := (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 10
    have hN : 1000 ≤ N := hb.1
    have hl1 : 20000 ≤ l1 := hb.2.1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hl1_pos : 0 < l1 := by linarith
    have hB_ge : l1 ^ 10 ≤ B := by
      dsimp only [B]; exact le_mul_of_one_le_left (pow_nonneg hl1_pos.le 10) hN14_ge1
    have hB_nn : 0 ≤ B := le_trans (pow_nonneg hl1_pos.le 10) hB_ge
    have hL_le : (((natEnc N).length + 1 : ℕ) : ℝ) ≤ 4 * l1 := by
      have h1 := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ N)
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      dsimp only [l1, log1] at hdiv hl1 ⊢
      push_cast; linarith
    have hmul_bd : ∀ (K : ℕ), (mulTimeBound M (K * ((natEnc N).length + 1)) : ℝ) ≤
        200 * ((K : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 := by
      intro K
      have h1 := hM_lin (K * ((natEnc N).length + 1))
      have hK_le : ((K * ((natEnc N).length + 1) : ℕ) : ℝ) + 1 ≤ 5 * ((K : ℝ) + 1) * l1 := by
        have hm := mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg K)
        push_cast at hm ⊢
        have h1' : (1 : ℝ) ≤ l1 := by linarith
        nlinarith only [hm, h1', hl1_pos, Nat.cast_nonneg (α := ℝ) K]
      have hlog : Real.log (((K * ((natEnc N).length + 1) : ℕ) : ℝ) + 2) + 1 ≤ 10 * ((K : ℝ) + 1) * l1 := by
        have h2 := Real.log_le_sub_one_of_pos (show 0 < ((K * ((natEnc N).length + 1) : ℕ) : ℝ) + 2 by positivity)
        linarith only [h2, hK_le, hl1]
      have hlog_nn : 0 ≤ Real.log (((K * ((natEnc N).length + 1) : ℕ) : ℝ) + 2) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ ((K * ((natEnc N).length + 1) : ℕ) : ℝ) + 2 by
          linarith [Nat.cast_nonneg (α := ℝ) (K * ((natEnc N).length + 1))])
        linarith
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by linarith only [hCm1])) hlog hlog_nn (by positivity)
      have hrew : Cm * (5 * ((K : ℝ) + 1) * l1) * (10 * ((K : ℝ) + 1) * l1) = 50 * ((K : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 := by ring
      have hnn : 0 ≤ ((K : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 := by positivity
      linarith only [h1, hprod, hrew, hnn]
    have hl1_pow : ∀ k ≤ 10, l1 ^ k ≤ B := fun k hk =>
      le_trans (pow_le_pow_right₀ (by linarith) hk) hB_ge
    -- 1. `tmComputeSieveParams` time & space
    have hP_t : ((tmComputeSieveParams M).timeOf N : ℝ) ≤ ((Ct : ℝ) + 1) * Cm * 10 ^ 16 * B := by
      have h0 : ((tmComputeSieveParams M).timeOf N : ℝ) ≤
          (Ct : ℝ) * ((((natEnc N).length + 1 : ℕ) : ℝ) ^ 8 +
            (((natEnc N).length + 1 : ℕ) : ℝ) * (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr (hCt N); push_cast at h ⊢; exact h
      have h8 : (((natEnc N).length + 1 : ℕ) : ℝ) ^ 8 ≤ 4 ^ 8 * B := by
        have := pow_le_pow_left₀ (by positivity) hL_le 8
        have hr : (4 * l1) ^ 8 = 4 ^ 8 * l1 ^ 8 := by ring
        linarith only [this, hr, hl1_pow 8 (by decide)]
      have hm := hmul_bd 5000
      push_cast at hm
      have hprod := mul_le_mul hL_le hm (Nat.cast_nonneg _) (by positivity)
      have h3 : l1 ^ 3 ≤ B := hl1_pow 3 (by decide)
      have hmul3 : 4 * l1 * (200 * ((5000 : ℝ) + 1) ^ 2 * Cm * l1 ^ 2) ≤ 10 ^ 12 * (Cm * B) := by
        have hr : 4 * l1 * (200 * ((5000 : ℝ) + 1) ^ 2 * Cm * l1 ^ 2) = 800 * (5001 : ℝ) ^ 2 * (Cm * l1 ^ 3) := by ring
        have hcm3 := mul_le_mul_of_nonneg_left h3 (by linarith only [hCm1])
        have hnn : 0 ≤ Cm * B := mul_nonneg (by linarith only [hCm1]) hB_nn
        linarith only [hr, hcm3, hnn]
      have hB_cm : B ≤ Cm * B := le_mul_of_one_le_left hB_nn hCm1
      have hbr : (((natEnc N).length + 1 : ℕ) : ℝ) ^ 8 +
            (((natEnc N).length + 1 : ℕ) : ℝ) * (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) ≤
          10 ^ 16 * Cm * B := by
        have hnn : 0 ≤ Cm * B := mul_nonneg (by linarith only [hCm1]) hB_nn
        linarith only [h8, hprod, hmul3, hB_cm, hnn, show 10 ^ 16 * Cm * B = 10 ^ 16 * (Cm * B) by ring]
      have hcomb := mul_le_mul (show (Ct : ℝ) ≤ (Ct : ℝ) + 1 by linarith) hbr (by positivity) (by positivity)
      linarith only [h0, hcomb, show ((Ct : ℝ) + 1) * (10 ^ 16 * Cm * B) = ((Ct : ℝ) + 1) * Cm * 10 ^ 16 * B by ring]
    have hP_s : ((tmComputeSieveParams M).spaceOf N : ℝ) ≤ ((Cs : ℝ) + 1) * Cm * Mp * 10 ^ 12 * B := by
      have h0 : ((tmComputeSieveParams M).spaceOf N : ℝ) ≤
          (Cs : ℝ) * ((((natEnc N).length + 1 : ℕ) : ℝ) ^ 2 +
            (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr (hCs N); push_cast at h ⊢; exact h
      have h2 : (((natEnc N).length + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * B := by
        have := pow_le_pow_left₀ (by positivity) hL_le 2
        linarith only [this, show (4 * l1) ^ 2 = 16 * l1 ^ 2 by ring, hl1_pow 2 (by decide)]
      have hm0 := hmul_bd 5000
      push_cast at hm0
      have hm := mul_le_mul hm0 (show (maxPushCount M.tm : ℝ) ≤ Mp by dsimp only [Mp]; linarith)
        (Nat.cast_nonneg _) (by positivity)
      have hcm_mp : 1 ≤ Cm * Mp := one_le_mul_of_one_le_of_one_le hCm1 hMp1
      have hB_cm : B ≤ Cm * Mp * B := le_mul_of_one_le_left hB_nn hcm_mp
      have hmul2 : 200 * ((5000 : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 * Mp ≤ 10 ^ 11 * (Cm * Mp * B) := by
        have hcm2 := mul_le_mul_of_nonneg_left (hl1_pow 2 (by decide)) (show 0 ≤ Cm * Mp by positivity)
        have hnn : 0 ≤ Cm * Mp * B := mul_nonneg (by positivity) hB_nn
        linarith only [hcm2, hnn, show 200 * ((5000 : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 * Mp = 200 * (5001 : ℝ) ^ 2 * (Cm * Mp * l1 ^ 2) by ring]
      have hbr : (((natEnc N).length + 1 : ℕ) : ℝ) ^ 2 +
            (mulTimeBound M (5000 * ((natEnc N).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ) ≤
          10 ^ 12 * (Cm * Mp * B) := by
        have hnn : 0 ≤ Cm * Mp * B := mul_nonneg (by positivity) hB_nn
        linarith only [h2, hm, hmul2, hB_cm, hnn]
      have hcomb := mul_le_mul (show (Cs : ℝ) ≤ (Cs : ℝ) + 1 by linarith) hbr (by positivity) (by positivity)
      linarith only [h0, hcomb, show ((Cs : ℝ) + 1) * (10 ^ 12 * (Cm * Mp * B)) = ((Cs : ℝ) + 1) * Cm * Mp * 10 ^ 12 * B by ring]
    -- 2. `tmThm2DerivedParams` time, space & output length
    have hLp_nat : (paramsEnc p).length + 1 ≤ (CpE + 1) * ((natEnc N).length + 1) := by
      have h1 : (paramsEnc p).length ≤ CpE * ((natEnc N).length + 1) := hCpE N
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hLp_le : (((paramsEnc p).length + 1 : ℕ) : ℝ) ≤ 4 * ((CpE : ℝ) + 1) * l1 := by
      have h1 : (((paramsEnc p).length + 1 : ℕ) : ℝ) ≤ ((CpE : ℝ) + 1) * (((natEnc N).length + 1 : ℕ) : ℝ) := by
        exact_mod_cast hLp_nat
      have hm := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ (CpE : ℝ) + 1)
      linarith only [h1, hm, show ((CpE : ℝ) + 1) * (4 * l1) = 4 * ((CpE : ℝ) + 1) * l1 by ring]
    have hmul_d : (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) ≤
        200 * ((200 * (CpE + 1) : ℕ) + 1 : ℝ) ^ 2 * Cm * l1 ^ 2 := by
      have hmo : mulTimeBound M (200 * ((paramsEnc p).length + 1)) ≤
          mulTimeBound M ((200 * (CpE + 1)) * ((natEnc N).length + 1)) :=
        mulTimeBound_mono M (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hLp_nat)
      exact le_trans (by exact_mod_cast hmo) (hmul_bd (200 * (CpE + 1)))
    have h200sq : ((200 * (CpE + 1) : ℕ) + 1 : ℝ) ^ 2 ≤ 10 ^ 5 * ((CpE : ℝ) + 1) ^ 2 := by
      push_cast
      have hc_nn : 0 ≤ (CpE : ℝ) := Nat.cast_nonneg CpE
      nlinarith only [hc_nn]
    have hmul_d' : (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) ≤
        2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h200sq (by norm_num : (0 : ℝ) ≤ 200))
        (mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1))
      linarith only [hmul_d, hm,
        show 200 * (10 ^ 5 * ((CpE : ℝ) + 1) ^ 2) * (Cm * l1 ^ 2) = 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 by ring,
        show 200 * ((200 * (CpE + 1) : ℕ) + 1 : ℝ) ^ 2 * (Cm * l1 ^ 2) = 200 * ((200 * (CpE + 1) : ℕ) + 1 : ℝ) ^ 2 * Cm * l1 ^ 2 by ring]
    have hD_t : ((tmThm2DerivedParams M).timeOf p : ℝ) ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) ^ 2 * Cm * 10 ^ 10 * B := by
      have h0 : ((tmThm2DerivedParams M).timeOf p : ℝ) ≤
          (Cd : ℝ) * ((((paramsEnc p).length + 1 : ℕ) : ℝ) ^ 2 +
            (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr (hCd p).1; push_cast at h ⊢; exact h
      have hsq : (((paramsEnc p).length + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * ((CpE : ℝ) + 1) ^ 2 * B := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hLp_le 2
        have h2 := mul_le_mul_of_nonneg_left (hl1_pow 2 (by decide)) (show 0 ≤ 16 * ((CpE : ℝ) + 1) ^ 2 by positivity)
        linarith only [this, h2, show (4 * ((CpE : ℝ) + 1) * l1) ^ 2 = 16 * ((CpE : ℝ) + 1) ^ 2 * l1 ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_left (hl1_pow 2 (by decide)) (show 0 ≤ 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm by positivity)
      have hcm1' : ((CpE : ℝ) + 1) ^ 2 * B ≤ ((CpE : ℝ) + 1) ^ 2 * Cm * B := by
        have := mul_le_mul_of_nonneg_left hCm1 (mul_nonneg (sq_nonneg ((CpE : ℝ) + 1)) hB_nn)
        linarith only [this, show ((CpE : ℝ) + 1) ^ 2 * B * Cm = ((CpE : ℝ) + 1) ^ 2 * Cm * B by ring]
      have hbr : (((paramsEnc p).length + 1 : ℕ) : ℝ) ^ 2 +
            (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) ≤
          10 ^ 10 * (((CpE : ℝ) + 1) ^ 2 * Cm * B) := by
        have hnn : 0 ≤ ((CpE : ℝ) + 1) ^ 2 * Cm * B := mul_nonneg (mul_nonneg (sq_nonneg ((CpE : ℝ) + 1)) (by linarith only [hCm1])) hB_nn
        linarith only [hsq, hmul_d', h2, hcm1', hnn,
          show 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * B = 2 * 10 ^ 7 * (((CpE : ℝ) + 1) ^ 2 * Cm * B) by ring]
      have hcomb := mul_le_mul (show (Cd : ℝ) ≤ (Cd : ℝ) + 1 by linarith) hbr
        (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      linarith only [h0, hcomb, show ((Cd : ℝ) + 1) * (10 ^ 10 * (((CpE : ℝ) + 1) ^ 2 * Cm * B)) = ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) ^ 2 * Cm * 10 ^ 10 * B by ring]
    have hD_s : ((tmThm2DerivedParams M).spaceOf p : ℝ) ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * 10 ^ 10 * B := by
      have h0 : ((tmThm2DerivedParams M).spaceOf p : ℝ) ≤
          (Cd : ℝ) * ((((paramsEnc p).length + 1 : ℕ) : ℝ) +
            (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr (hCd p).2.1; push_cast at h ⊢; exact h
      have hm := mul_le_mul hmul_d' (show (maxPushCount M.tm : ℝ) ≤ Mp by dsimp only [Mp]; linarith)
        (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7) (sq_nonneg ((CpE : ℝ) + 1))) (by linarith only [hCm1])) (sq_nonneg l1))
      have h1_c : (CpE : ℝ) + 1 ≤ ((CpE : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) CpE]
      have hl1_B := hl1_pow 1 (by decide); rw [pow_one] at hl1_B
      have hlin : (((paramsEnc p).length + 1 : ℕ) : ℝ) ≤ 4 * (((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B) := by
        have h1 := mul_le_mul h1_c hl1_B hl1_pos.le (sq_nonneg ((CpE : ℝ) + 1))
        have h2 := le_mul_of_one_le_right (mul_nonneg (sq_nonneg ((CpE : ℝ) + 1)) hB_nn) (one_le_mul_of_one_le_of_one_le hCm1 hMp1)
        linarith only [hLp_le, h1, h2, show ((CpE : ℝ) + 1) ^ 2 * B * (Cm * Mp) = ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B by ring]
      have h2 : 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * l1 ^ 2 ≤
            2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B :=
        mul_le_mul_of_nonneg_left (hl1_pow 2 (by decide))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7) (sq_nonneg ((CpE : ℝ) + 1))) (by linarith only [hCm1])) (by linarith only [hMp1]))
      have hbr : (((paramsEnc p).length + 1 : ℕ) : ℝ) +
            (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ) ≤
          10 ^ 10 * (((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B) := by
        have hnn : 0 ≤ ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ((CpE : ℝ) + 1)) (by linarith only [hCm1])) (by linarith only [hMp1])) hB_nn
        have hmul_b : (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ) ≤
            2 * 10 ^ 7 * (((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B) :=
          calc (mulTimeBound M (200 * ((paramsEnc p).length + 1)) : ℝ) * (maxPushCount M.tm : ℝ)
              ≤ 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * l1 ^ 2 * Mp := hm
            _ = 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * l1 ^ 2 := by ring
            _ ≤ 2 * 10 ^ 7 * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B := h2
            _ = 2 * 10 ^ 7 * (((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B) := by ring
        linarith only [hlin, hmul_b, hnn]
      have hcomb := mul_le_mul (show (Cd : ℝ) ≤ (Cd : ℝ) + 1 by linarith) hbr
        (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      linarith only [h0, hcomb, show ((Cd : ℝ) + 1) * (10 ^ 10 * (((CpE : ℝ) + 1) ^ 2 * Cm * Mp * B)) = ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) ^ 2 * Cm * Mp * 10 ^ 10 * B by ring]
    have hLen : (((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1 : ℕ) : ℝ) ≤
        ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) * 100 * B := by
      have hdL : ((thm2DerivedEnc (thm2DerivedFn p)).length : ℝ) ≤
          (Cd : ℝ) * (((paramsEnc p).length + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hCd p).2.2
      have h1 : (((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1 : ℕ) : ℝ) ≤
          (((natEnc N).length + 1 : ℕ) : ℝ) + ((Cd : ℝ) + 1) * (((paramsEnc p).length + 1 : ℕ) : ℝ) := by
        push_cast at hdL ⊢; nlinarith only [hdL, Nat.cast_nonneg (α := ℝ) (paramsEnc p).length]
      have h2 := mul_le_mul_of_nonneg_left hLp_le (show 0 ≤ (Cd : ℝ) + 1 by positivity)
      have hl1_B := hl1_pow 1 (by decide); rw [pow_one] at hl1_B
      have h3 : (1 : ℝ) ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) :=
        one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) Cd])
          (by linarith [Nat.cast_nonneg (α := ℝ) CpE])
      have h4 := mul_le_mul_of_nonneg_left hl1_B (show 0 ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) by positivity)
      have h5 : l1 ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) * B := le_trans hl1_B (le_mul_of_one_le_left hB_nn h3)
      have hnn : 0 ≤ ((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) * B := by positivity
      linarith only [h1, h2, hL_le, h4, h5, hnn,
        show ((Cd : ℝ) + 1) * (4 * ((CpE : ℝ) + 1) * l1) = 4 * (((Cd : ℝ) + 1) * ((CpE : ℝ) + 1) * l1) by ring]
    exact ⟨hP_t, hP_s, hD_t, hD_s, hLen⟩
  have hLift : ∀ (f : ℕ → ℕ) (K : ℝ), 0 ≤ K →
      (∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ K * ((N : ℝ) ^ ((1 : ℝ) / 4) * (log1 (N : ℝ)) ^ 10)) →
      (fun N : ℕ => (f N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    intro f K hK hf
    refine IsBigO.trans (IsBigO.of_bound K ?_) hSub
    filter_upwards [hf, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h
  exact ⟨hLift _ _ (by positivity) (hEv.mono fun _ h => h.1),
    hLift _ _ (by positivity) (hEv.mono fun _ h => h.2.1),
    hLift _ _ (by positivity) (hEv.mono fun _ h => h.2.2.1),
    hLift _ _ (by positivity) (hEv.mono fun _ h => h.2.2.2.1),
    hLift _ _ (by positivity) (hEv.mono fun _ h => h.2.2.2.2)⟩

private lemma thm2_initOddPrimes_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => (tmThm2InitOddPrimes.timeOf (thm2SmallCutoffN0 (computeSieveParams N)) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => (tmThm2InitOddPrimes.spaceOf (thm2SmallCutoffN0 (computeSieveParams N)) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Ci, hCi⟩ := tmThm2InitOddPrimes_bounds
  have hHP := thm2_higherPower_and_smallSieve_isBigO M hκ hM
  have hSub := isBigO_N_rpow_polyLog_div_logSq (α := 9 / 16) (β := 2) (by norm_num)
  have hNW : (fun N : ℕ =>
      (((thm2SmallCutoffN0 (computeSieveParams N) + 1) *
        ((natEnc (thm2SmallCutoffN0 (computeSieveParams N))).length + 1) : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    refine IsBigO.trans (IsBigO.of_bound 40 ?_) hSub
    filter_upwards [eventually_thm2Params_basic, eventually_ge_atTop thm2ThresholdN0] with N hb hNthr
    set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p; set l1 := log1 (N : ℝ)
    rcases hb with ⟨hN, hl1, _, _, hguard, _, hn_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbitN_hi, _, _, _, _, _, hW3_N⟩
    have hg := (thm2FastGuard_eq_true_iff N p).mp hguard
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hW3_pos : 1 ≤ p.W3 := hg.2.2.2.2.2.1
    have hn0_lt_L1 : n0 < p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hL1_le_n : p.L1 ≤ p.n := by
      have heq : p.n = p.R1 * p.L1 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [heq]; exact Nat.le_mul_of_pos_left p.L1 hg.2.2.2.2.2.2.2.1
    have hn0_le : (n0 : ℝ) + 1 ≤ 8 * (N : ℝ) ^ ((9 : ℝ) / 16) := by
      have hn0_nat : n0 ≤ Nat.sqrt p.n + 4 + p.W3 := by
        dsimp only [n0, thm2SmallCutoffN0]; simp only [show p.W3 ≠ 0 by omega, ↓reduceIte]
        have h1 := Nat.div_mul_le_self (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) p.W3
        omega
      have hsq : (Nat.sqrt p.n : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 := natSqrt_cast_le_realSqrt p.n
        have h2 := Real.sqrt_le_sqrt hn_hi
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)] at h2
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        nlinarith only [h1, h2, hsq2, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 2)]
      have h12 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h16 : (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ ((9 : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h5 : (5 : ℝ) ≤ 5 * (N : ℝ) ^ ((9 : ℝ) / 16) := by
        have := Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 9 / 16); linarith
      have hcast : (n0 : ℝ) ≤ (Nat.sqrt p.n : ℝ) + 4 + (p.W3 : ℝ) := by exact_mod_cast hn0_nat
      linarith only [hcast, hsq, hW3_N, h12, h16, h5]
    have hlen : ((natEnc n0).length : ℝ) + 1 ≤ 4 * l1 := by
      have h1 : (natEnc n0).length + 1 ≤ thm2ConvBitN p := by
        unfold thm2ConvBitN; have := natEnc_length_mono (by omega : n0 ≤ p.n); omega
      exact le_trans (by exact_mod_cast h1) hbitN_hi
    have hprod := mul_le_mul hn0_le hlen (by positivity) (by positivity)
    have hl1_sq : l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
    have hmul2 := mul_le_mul_of_nonneg_left hl1_sq (show 0 ≤ 32 * (N : ℝ) ^ ((9 : ℝ) / 16) by positivity)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hnn : 0 ≤ (N : ℝ) ^ ((9 : ℝ) / 16) * l1 ^ 2 := by positivity
    linarith only [hprod, hmul2, hnn,
      show 8 * (N : ℝ) ^ ((9 : ℝ) / 16) * (4 * l1) = 32 * (N : ℝ) ^ ((9 : ℝ) / 16) * l1 by ring,
      show 32 * (N : ℝ) ^ ((9 : ℝ) / 16) * l1 ^ 2 = 32 * ((N : ℝ) ^ ((9 : ℝ) / 16) * l1 ^ 2) by ring]
  have hSumT := hHP.2.2.1.add hNW
  have hSumS := hHP.2.2.2.add hNW
  refine ⟨IsBigO.trans (IsBigO.of_bound (Ci : ℝ) ?_) hSumT, IsBigO.trans (IsBigO.of_bound (Ci : ℝ) ?_) hSumS⟩
  · filter_upwards [eventually_ge_atTop thm2ThresholdN0] with N hN
    set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p
    have h0 := (hCi n0 ((natEnc n0).length + 1) (by omega) (by omega)).1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hc : (tmThm2InitOddPrimes.timeOf n0 : ℝ) ≤ (Ci : ℝ) * ((tmPrimesUpToSmall.timeOf (n0 - 1) : ℝ) +
        (((n0 + 1) * ((natEnc n0).length + 1) : ℕ) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr h0; push_cast at h ⊢; exact h
    exact hc
  · filter_upwards [eventually_ge_atTop thm2ThresholdN0] with N hN
    set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p
    have h0 := (hCi n0 ((natEnc n0).length + 1) (by omega) (by omega)).2.1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hc : (tmThm2InitOddPrimes.spaceOf n0 : ℝ) ≤ (Ci : ℝ) * ((tmPrimesUpToSmall.spaceOf (n0 - 1) : ℝ) +
        (((n0 + 1) * ((natEnc n0).length + 1) : ℕ) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr h0; push_cast at h ⊢; exact h
    exact hc

/-- **Phases 1–4 Combined Bound:**
`(tmThm2InitSegState M).timeOf N`, `.spaceOf N`, and `(thm2SegStateEnc (thm2InitSegStateFn N)).length`
are ALL `=O[atTop] (N / (log1 N)^2)`! -/
private lemma thm2_initSegState_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmThm2InitSegState M).timeOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((tmThm2InitSegState M).spaceOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ => ((thm2SegStateEnc (thm2InitSegStateFn N)).length : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
  obtain ⟨Cinit, hCinit⟩ := tmThm2InitSegState_bounds M
  have hPD := thm2_computeParams_and_derived_isBigO M hκ hM
  have hBPC := thm2_batchPrimeCount_isBigO M hκ hM
  have hHP := thm2_higherPower_and_smallSieve_isBigO M hκ hM
  have hInitO := thm2_initOddPrimes_isBigO M hκ hM
  have hSumT : (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      ((tmComputeSieveParams M).timeOf N : ℝ) + ((tmThm2DerivedParams M).timeOf p : ℝ) +
      ((tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) : ℝ) +
      ((tmGenHigherPowerTriples M).timeOf p.n : ℝ) + (tmThm2InitOddPrimes.timeOf n0 : ℝ) +
      ((tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) : ℝ) +
      ((tmGenHigherPowerTriples M).spaceOf p.n : ℝ) + (tmThm2InitOddPrimes.spaceOf n0 : ℝ) +
      (((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1 : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) :=
    (((((((hPD.1.add hPD.2.2.1).add hBPC.1).add hHP.1).add hInitO.1).add hBPC.2).add hHP.2.1).add hInitO.2).add hPD.2.2.2.2
  have hSumS : (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      ((tmComputeSieveParams M).spaceOf N : ℝ) + ((tmThm2DerivedParams M).spaceOf p : ℝ) +
      ((tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) : ℝ) +
      ((tmGenHigherPowerTriples M).spaceOf p.n : ℝ) + (tmThm2InitOddPrimes.spaceOf n0 : ℝ) +
      (((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1 : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) :=
    ((((hPD.2.1.add hPD.2.2.2.1).add hBPC.2).add hHP.2.1).add hInitO.2).add hPD.2.2.2.2
  have hT : (fun N : ℕ => ((tmThm2InitSegState M).timeOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    refine IsBigO.trans (IsBigO.of_bound (Cinit : ℝ) ?_) hSumT
    filter_upwards [eventually_ge_atTop thm2ThresholdN0] with N hN
    have h0 := (hCinit N hN).1
    set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p
    have hPiL : (listBitEnc natEnc (batchPrimeCountsRun p.n p.W2 (thm2BatchT p))).length ≤
        (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) :=
      tm2Spec_output_length_le_spaceOf (tmBatchPrimeCount M) (p.n, (p.W2, thm2BatchT p))
    have hHpL : (listBitEnc natEnc (genHigherPowerTriples p.n)).length ≤ (tmGenHigherPowerTriples M).spaceOf p.n :=
      tm2Spec_output_length_le_spaceOf (tmGenHigherPowerTriples M) p.n
    have hPr0L : (pairBitEnc natEnc (listBitEnc natEnc) (thm2InitOddPrimesFn n0)).length ≤
        tmThm2InitOddPrimes.spaceOf n0 :=
      tm2Spec_output_length_le_spaceOf tmThm2InitOddPrimes n0
    have hnat : (tmThm2InitSegState M).timeOf N ≤ Cinit *
        ((tmComputeSieveParams M).timeOf N + (tmThm2DerivedParams M).timeOf p +
         (tmBatchPrimeCount M).timeOf (p.n, (p.W2, thm2BatchT p)) +
         (tmGenHigherPowerTriples M).timeOf p.n + tmThm2InitOddPrimes.timeOf n0 +
         (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
         (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 +
         ((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1)) :=
      le_trans h0 (Nat.mul_le_mul_left Cinit (by omega))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by dsimp only; apply_rules [add_nonneg, Nat.cast_nonneg])]
    have hc := Nat.cast_le (α := ℝ).mpr hnat; push_cast at hc ⊢; exact hc
  have hS : (fun N : ℕ => ((tmThm2InitSegState M).spaceOf N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    refine IsBigO.trans (IsBigO.of_bound (2 * (Cinit : ℝ)) ?_) hSumS
    filter_upwards [eventually_ge_atTop thm2ThresholdN0] with N hN
    have h0 := (hCinit N hN).2
    set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p
    have hPiL : (listBitEnc natEnc (batchPrimeCountsRun p.n p.W2 (thm2BatchT p))).length ≤
        (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) :=
      tm2Spec_output_length_le_spaceOf (tmBatchPrimeCount M) (p.n, (p.W2, thm2BatchT p))
    have hHpL : (listBitEnc natEnc (genHigherPowerTriples p.n)).length ≤ (tmGenHigherPowerTriples M).spaceOf p.n :=
      tm2Spec_output_length_le_spaceOf (tmGenHigherPowerTriples M) p.n
    have hPr0L : (pairBitEnc natEnc (listBitEnc natEnc) (thm2InitOddPrimesFn n0)).length ≤
        tmThm2InitOddPrimes.spaceOf n0 :=
      tm2Spec_output_length_le_spaceOf tmThm2InitOddPrimes n0
    have hnat : (tmThm2InitSegState M).spaceOf N ≤ 2 * Cinit *
        ((tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
         (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
         (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 +
         ((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1)) := by
      have h1 : (tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
          (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
          (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 +
          ((listBitEnc natEnc (batchPrimeCountsRun p.n p.W2 (thm2BatchT p))).length +
           (listBitEnc natEnc (genHigherPowerTriples p.n)).length +
           (pairBitEnc natEnc (listBitEnc natEnc) (thm2InitOddPrimesFn n0)).length +
           ((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1)) ≤
          2 * ((tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
            (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
            (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 +
            ((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1)) := by
        omega
      have h2 := Nat.mul_le_mul_left Cinit h1
      have h3 : Cinit * (2 * ((tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
            (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
            (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 +
            ((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1))) =
          2 * Cinit * ((tmComputeSieveParams M).spaceOf N + (tmThm2DerivedParams M).spaceOf p +
            (tmBatchPrimeCount M).spaceOf (p.n, (p.W2, thm2BatchT p)) +
            (tmGenHigherPowerTriples M).spaceOf p.n + tmThm2InitOddPrimes.spaceOf n0 +
            ((natEnc N).length + (paramsEnc p).length + (thm2DerivedEnc (thm2DerivedFn p)).length + 1)) := by ring
      exact le_trans h0 (le_trans h2 (le_of_eq h3))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by dsimp only; apply_rules [add_nonneg, Nat.cast_nonneg])]
    have hc := Nat.cast_le (α := ℝ).mpr hnat; push_cast at hc ⊢; exact hc
  have hLen : (fun N : ℕ => ((thm2SegStateEnc (thm2InitSegStateFn N)).length : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) :=
    isBigO_nat_le_of_eventually 1
      (Eventually.of_forall fun N => by rw [one_mul]; exact_mod_cast tm2Spec_output_length_le_spaceOf (tmThm2InitSegState M) N) hS
  exact ⟨hT, hS, hLen⟩

set_option maxHeartbeats 1200000 in
/-- Helper `=O[atTop]` bounds for `tmThm2S0EpochsRev`, `tmSliceS0Tape`, `tmThm2FinishGaps`,
and output/range sizes. -/
private lemma thm2_aux_machines_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      (tmThm2S0EpochsRev.timeOf (n0, p.L1) : ℝ)) =O[atTop] (fun N => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      (tmThm2S0EpochsRev.spaceOf (n0, p.L1) : ℝ)) =O[atTop] (fun N => (N : ℝ) / (log1 (N : ℝ)) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      ((tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ))
      =O[atTop] thm2TimeTarget ε) ∧
    ((fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      ((tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ))
      =O[atTop] thm2SpaceTarget) ∧
    ((fun N : ℕ =>
      (tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState (computeSieveParams N).n).2) : ℝ)) =O[atTop] thm2SpaceTarget) ∧
    ((fun N : ℕ =>
      (tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState (computeSieveParams N).n).2) : ℝ)) =O[atTop] thm2SpaceTarget) ∧
    ((fun N : ℕ => ((listBitEnc natEnc (primeGapsUpTo N)).length : ℝ)) =O[atTop] thm2SpaceTarget) ∧
    ((fun N : ℕ =>
      let p := computeSieveParams N
      ((((p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length : ℕ) : ℝ)))
      =O[atTop] (fun N => (N : ℝ) / (log1 (N : ℝ)) ^ 2)) := by
  obtain ⟨Cep, hCep⟩ := tmThm2S0EpochsRev_bounds
  obtain ⟨Csl, hCsl⟩ := tmSliceS0Tape_bounds M
  obtain ⟨Cfin, hCfin⟩ := tmThm2FinishGaps_bounds
  obtain ⟨Cp, hCp1, hCp⟩ := gapStreamBits_primes_le
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  obtain ⟨Cgl, hCgl1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
  set Cm0 := max Cm Cgl
  have hCm0_1 : 1 ≤ Cm0 := le_trans hCm1 (le_max_left _ _)
  have hSub3 := isBigO_N_rpow_polyLog_div_logSq (α := 1 / 4) (β := 4) (by norm_num)
  have hEv : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      let B3 := (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4
      (tmThm2S0EpochsRev.timeOf (n0, p.L1) : ℝ) ≤ (Cep : ℝ) * 10 ^ 12 * B3 ∧
      (tmThm2S0EpochsRev.spaceOf (n0, p.L1) : ℝ) ≤ (Cep : ℝ) * 10 ^ 12 * B3 ∧
      ((tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) ≤
        ((Csl : ℝ) + 1) * Cm0 * 10 ^ 15 * ((N : ℝ) * l2 ^ 2 / l1) ∧
      ((tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) ≤
        ((Csl : ℝ) + 1) * Cm0 * Mp * 10 ^ 12 * ((N : ℝ) * l2 / l1) ∧
      (tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) : ℝ) ≤ ((Cfin : ℝ) + 1) * Cp * 100 * ((N : ℝ) * l2 / l1) ∧
      (tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) : ℝ) ≤ ((Cfin : ℝ) + 1) * Cp * 100 * ((N : ℝ) * l2 / l1) ∧
      (((p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length : ℕ) : ℝ) ≤ 1000 * B3 := by
    filter_upwards [eventually_ge_atTop thm2ThresholdN0, eventually_thm2Params_basic, hCtx_ev] with N hN hb c
    rcases thm2ThresholdN0_guard_facts hN with
      ⟨_, _, hW1_pos, hW2_2, hW3_pos, hR1_pos, _, _, hB1_pos, _, _, hn_eq, hn0_ge3, hn0_lt_L1, hdvdL1⟩
    set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    set W := thm2WorkW p; set B3 := (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4
    rcases hb with ⟨hN1000, hl1, hl2, _, hguard, _, hn_hi, _, _, _, hR1_hi, _, _, _, hB1_hi, _, _, hW1_lo, _, _, hW2_hi, _, _, hL1_hi, hbitN_hi, hW_hi, _, _, _, _, _⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hl1_pos : 0 < l1 := by linarith
    have hl2_pos : 0 < l2 := by linarith
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hL1_le_n : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
    have hW_pos : 1 ≤ W := by unfold W thm2WorkW; omega
    have hL1W : (natEnc p.L1).length ≤ W := le_trans (natEnc_length_mono hL1_le_n) (by unfold W thm2WorkW thm2ConvBitN; omega)
    have hn0W : (natEnc n0).length ≤ W := le_trans (natEnc_length_mono (by omega : n0 ≤ p.L1)) hL1W
    have hep := hCep n0 p.L1 W hW_pos hn0W hL1W
    have hW3_B3 : (W : ℝ) ^ 3 ≤ 10 ^ 12 * B3 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_hi 3
      have h2 : l1 ^ 3 ≤ B3 := by
        have ha : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [hl1, pow_nonneg hl1_pos.le 3]
        dsimp only [B3]; exact le_trans ha (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) hN14_ge1)
      have hnn : 0 ≤ B3 := by dsimp only [B3]; positivity
      linarith only [h1, h2, hnn, show (4000 * l1) ^ 3 = 64 * 10 ^ 9 * l1 ^ 3 by ring]
    have hW2_B3 : (W : ℝ) ^ 2 ≤ 10 ^ 12 * B3 :=
      le_trans (by nlinarith only [show (1 : ℝ) ≤ (W : ℝ) by exact_mod_cast hW_pos, Nat.cast_nonneg (α := ℝ) W]) hW3_B3
    have hEpT : (tmThm2S0EpochsRev.timeOf (n0, p.L1) : ℝ) ≤ (Cep : ℝ) * 10 ^ 12 * B3 := by
      have h1 : (tmThm2S0EpochsRev.timeOf (n0, p.L1) : ℝ) ≤ (Cep : ℝ) * (W : ℝ) ^ 3 := by exact_mod_cast hep.1
      have h2 := mul_le_mul_of_nonneg_left hW3_B3 (Nat.cast_nonneg Cep)
      linarith only [h1, h2, show (Cep : ℝ) * (10 ^ 12 * B3) = (Cep : ℝ) * 10 ^ 12 * B3 by ring]
    have hEpS : (tmThm2S0EpochsRev.spaceOf (n0, p.L1) : ℝ) ≤ (Cep : ℝ) * 10 ^ 12 * B3 := by
      have h1 : (tmThm2S0EpochsRev.spaceOf (n0, p.L1) : ℝ) ≤ (Cep : ℝ) * (W : ℝ) ^ 2 := by exact_mod_cast hep.2.1
      have h2 := mul_le_mul_of_nonneg_left hW2_B3 (Nat.cast_nonneg Cep)
      linarith only [h1, h2, show (Cep : ℝ) * (10 ^ 12 * B3) = (Cep : ℝ) * 10 ^ 12 * B3 by ring]
    -- `tmSliceS0Tape M`
    have hW2_pos : 1 ≤ p.W2 := by omega
    have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
    have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
    have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
    have hW2_L1 : p.W2 ∣ p.L1 := dvd_trans hW2_W3 hW3_L1
    have hW3_n0 : p.W3 ∣ n0 := by dsimp only [n0, thm2SmallCutoffN0]; simp [show p.W3 ≠ 0 by omega]
    have hW2_n0 : p.W2 ∣ n0 := dvd_trans hW2_W3 hW3_n0
    have hW2_le_n0 : p.W2 ≤ n0 := le_trans (Nat.le_of_dvd hW3_pos hW2_W3) (by
      dsimp only [n0, thm2SmallCutoffN0]; simp only [show p.W3 ≠ 0 by omega, ↓reduceIte]
      exact Nat.le_mul_of_pos_left p.W3 (Nat.div_pos (by omega) hW3_pos))
    have hT0_len : (thm2SegOut N 0).1.length = (p.L1 / p.W1) * p.B1 := by
      have hPrec := thm2FastGuard_implies_evalPrec N hguard 0 hR1_pos
      have hhp : ∀ m < 0 * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m :=
        fun m hm => genHigherPowerTriples_count (by omega)
      exact (tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
        0 p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp).2.1
    set Wloc := (natEnc ((p.W2 / p.W1) * p.B1)).length + 1
    have hW2_le_n : p.W2 ≤ p.n := le_trans (Nat.le_of_dvd (by omega) hW2_L1) hL1_le_n
    have hW1_le_W2 : p.W1 ≤ p.W2 := Nat.le_of_dvd hW2_pos hW1_W2
    have hW1W : (natEnc p.W1).length ≤ W := le_trans (natEnc_length_mono (le_trans hW1_le_W2 hW2_le_n)) (by unfold W thm2WorkW thm2ConvBitN; omega)
    have hW2W : (natEnc p.W2).length ≤ W := le_trans (natEnc_length_mono hW2_le_n) (by unfold W thm2WorkW thm2ConvBitN; omega)
    have hB1_le_n : p.B1 ≤ p.n := by
      have hR : (p.B1 : ℝ) ≤ (p.n : ℝ) := by
        have h1 : 10000 * l2 ^ 2 ≤ l1 ^ 150 := by
          have ha : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 2
          have hb : 10000 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1, sq_nonneg l1]
          have hc : l1 ^ 3 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith) (by decide)
          linarith only [ha, hb, hc]
        have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [hB1_hi, h1, c.h150, h2, c.hn_lo]
      exact_mod_cast hR
    have hB1W : (natEnc p.B1).length ≤ W := le_trans (natEnc_length_mono hB1_le_n) (by unfold W thm2WorkW thm2ConvBitN; omega)
    have hWloc_le_W : Wloc ≤ W := by
      have h1 := natEnc_length_mul_le (p.W2 / p.W1) p.B1
      have h2 : (natEnc (p.W2 / p.W1)).length ≤ (natEnc p.n).length := natEnc_length_mono (le_trans (Nat.div_le_self _ _) hW2_le_n)
      have h3 : (natEnc p.B1).length ≤ (natEnc p.n).length := natEnc_length_mono hB1_le_n
      dsimp only [Wloc]; unfold W thm2WorkW thm2ConvBitN; omega
    have hWloc_hi : (Wloc : ℝ) ≤ 200 * l2 := by
      have hprod_le : (((p.W2 / p.W1) * p.B1 : ℕ) : ℝ) + 1 ≤ l1 ^ 96 := by
        have hq : ((p.W2 / p.W1 : ℕ) : ℝ) ≤ (p.W2 : ℝ) := by exact_mod_cast Nat.div_le_self p.W2 p.W1
        have hW2_92 : (p.W2 : ℝ) ≤ l1 ^ 92 := by dsimp only [cParam] at hW2_hi; exact hW2_hi
        have hB1_3 : (p.B1 : ℝ) ≤ l1 ^ 3 := by
          have ha : l2 ^ 2 ≤ l1 ^ 2 := pow_le_pow_left₀ hl2_pos.le c.hl2_le_l1 2
          nlinarith only [hB1_hi, ha, hl1, sq_nonneg l1]
        have hm := mul_le_mul (le_trans hq hW2_92) hB1_3 (Nat.cast_nonneg p.B1) (pow_nonneg hl1_pos.le 92)
        have h95 : l1 ^ 95 + 1 ≤ l1 ^ 96 := by
          have h1 : (1 : ℝ) ≤ l1 ^ 95 := one_le_pow₀ (by linarith)
          nlinarith only [hl1, h1, show l1 ^ 95 * l1 = l1 ^ 96 by ring]
        push_cast; linarith only [hm, h95, show l1 ^ 92 * l1 ^ 3 = l1 ^ 95 by ring]
      have h1 := scNatEnc_length_real_le_log2 ((p.W2 / p.W1) * p.B1)
      have hcast : ((natEnc ((p.W2 / p.W1) * p.B1)).length : ℝ) = ((scNatEnc ((p.W2 / p.W1) * p.B1)).length : ℝ) := rfl
      have hlog := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_pow] at hlog
      have h96 : ((96 : ℕ) : ℝ) = 96 := by norm_num
      rw [h96] at hlog
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log ((((p.W2 / p.W1) * p.B1 : ℕ) : ℝ) + 1) / Real.log 2 ≤ 192 * l2 := by
        rw [div_le_iff₀ (by linarith)]
        have hll : 0 < Real.log l1 := hl2_pos
        change Real.log _ ≤ 192 * Real.log l1 * Real.log 2
        nlinarith only [hlog, hlog2_ge, hll]
      dsimp only [Wloc]; push_cast; rw [hcast]; linarith only [h1, hdiv, hl2]
    have hsl := hCsl p.W1 p.W2 p.B1 n0 p.L1 W Wloc (thm2SegOut N 0).1
      hW1_pos hB1_pos hW1_W2 hW2_pos hW2_le_n0 hn0_lt_L1 hW2_n0 hW2_L1 hT0_len
      (by dsimp only [Wloc]; omega) hWloc_le_W hW1W hW2W hB1W hL1W (by dsimp only [Wloc]; omega)
    have hT0_R : ((thm2SegOut N 0).1.length : ℝ) ≤ 10 ^ 8 * ((N : ℝ) * l2 / l1) := by
      rw [hT0_len]; push_cast
      have hW1_pos_R : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast (show 0 < p.W1 by omega)
      have hdiv : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 8000 * ((N : ℝ) / (l1 * l2)) := by
        have h1 : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
          rw [le_div_iff₀ hW1_pos_R]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
        have h2 := div_le_div₀ (by positivity) hL1_hi (by positivity : 0 < l1 / 2000) hW1_lo
        have hrew : 4 * (N : ℝ) / l2 / (l1 / 2000) = 8000 * ((N : ℝ) / (l1 * l2)) := by field_simp [hl1_pos.ne', hl2_pos.ne']; ring
        linarith only [h1, h2, hrew]
      have hm := mul_le_mul hdiv hB1_hi (Nat.cast_nonneg p.B1) (by positivity)
      have hrew : 8000 * ((N : ℝ) / (l1 * l2)) * (10000 * l2 ^ 2) = 8 * 10 ^ 7 * ((N : ℝ) * l2 / l1) := by
        field_simp [hl1_pos.ne', hl2_pos.ne']; ring
      have hnn : 0 ≤ (N : ℝ) * l2 / l1 := by positivity
      linarith only [hm, hrew, hnn]
    have hS_ge_l10 : l1 ^ 10 ≤ (N : ℝ) * l2 / l1 := by
      have h1 : l1 ^ 11 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := le_trans (pow_le_pow_right₀ (by linarith) (by decide)) c.h150
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      have h3 : l1 ^ 10 ≤ (N : ℝ) / l1 := by rw [le_div_iff₀ hl1_pos]; linarith only [h1, h2, show l1 ^ 10 * l1 = l1 ^ 11 by ring]
      have h4 : (N : ℝ) / l1 ≤ (N : ℝ) * l2 / l1 := by
        have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (show (1 : ℝ) ≤ l2 by linarith)
        linarith only [this, show (N : ℝ) / l1 * l2 = (N : ℝ) * l2 / l1 by ring]
      linarith only [h3, h4]
    have hMul2W_le : (mulTimeBound M (2 * W) : ℝ) ≤ 10 ^ 5 * Cm0 * l1 ^ 2 := by
      have h1 := hM_lin (2 * W)
      have h2W : ((2 * W : ℕ) : ℝ) + 1 ≤ 9000 * l1 := by push_cast; linarith only [hW_hi, hl1]
      have hlog : Real.log (((2 * W : ℕ) : ℝ) + 2) + 1 ≤ 2 * l1 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < ((2 * W : ℕ) : ℝ) + 2 by positivity)
        have h10 : ((2 * W : ℕ) : ℝ) + 2 ≤ 10 ^ 4 * l1 := by push_cast; linarith only [hW_hi, hl1]
        have hl := Real.log_le_log (by positivity) h10
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at hl
        have hlog104 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
          have ha : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
            have h10' : (2.7 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
            rw [← Real.exp_nat_mul] at h10'; norm_num at h10'; linarith only [h10']
          calc Real.log (10 ^ 4 : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) ha
            _ = 10 := Real.log_exp 10
        have hl2l1 : Real.log l1 ≤ l1 := c.hl2_le_l1
        linarith only [hl, hlog104, hl2l1, hl1]
      have hlog_nn : 0 ≤ Real.log (((2 * W : ℕ) : ℝ) + 2) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ ((2 * W : ℕ) : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (2 * W)])
        linarith
      have hCgl_le : Cgl ≤ Cm0 := le_max_right Cm Cgl
      have hprod := mul_le_mul (mul_le_mul hCgl_le h2W (by positivity) (by linarith only [hCm0_1])) hlog hlog_nn (by positivity)
      have hnn : 0 ≤ Cm0 * l1 ^ 2 := mul_nonneg (by linarith only [hCm0_1]) (sq_nonneg l1)
      linarith only [h1, hprod, hnn, show Cm0 * (9000 * l1) * (2 * l1) = 18000 * (Cm0 * l1 ^ 2) by ring,
        show 10 ^ 5 * Cm0 * l1 ^ 2 = 10 ^ 5 * (Cm0 * l1 ^ 2) by ring]
    have hSlT : ((tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) ≤
        ((Csl : ℝ) + 1) * Cm0 * 10 ^ 15 * ((N : ℝ) * l2 ^ 2 / l1) := by
      set T2 := (N : ℝ) * l2 ^ 2 / l1
      have hT2_nn : 0 ≤ T2 := by dsimp only [T2]; positivity
      have hS_T2 : (N : ℝ) * l2 / l1 ≤ T2 := by
        have := le_mul_of_one_le_right (show 0 ≤ (N : ℝ) * l2 / l1 by positivity) (show (1 : ℝ) ≤ l2 by linarith)
        dsimp only [T2]; linarith only [this, show (N : ℝ) * l2 / l1 * l2 = (N : ℝ) * l2 ^ 2 / l1 by ring]
      have h1_S : (1 : ℝ) ≤ (N : ℝ) * l2 / l1 := le_trans (one_le_pow₀ (by linarith)) hS_ge_l10
      have hterm1 : (((thm2SegOut N 0).1.length : ℝ) + 1) * (Wloc : ℝ) ≤ 10 ^ 11 * T2 := by
        have hm := mul_le_mul (show ((thm2SegOut N 0).1.length : ℝ) + 1 ≤ 2 * 10 ^ 8 * ((N : ℝ) * l2 / l1) by linarith only [hT0_R, h1_S])
          hWloc_hi (Nat.cast_nonneg Wloc) (by positivity)
        have hrew : 2 * 10 ^ 8 * ((N : ℝ) * l2 / l1) * (200 * l2) = 4 * 10 ^ 10 * T2 := by dsimp only [T2]; ring
        linarith only [hm, hrew, hT2_nn]
      have hterm2 : (((p.L1 / p.W2 : ℕ) : ℝ) + 1) * (W : ℝ) ≤ 10 ^ 5 * T2 := by
        have hLW2 : ((p.L1 / p.W2 : ℕ) : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by
          have h1 : ((p.L1 / p.W2 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W2 : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (show 0 < p.W2 by omega))]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W2
          have h2 : (p.L1 : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hL1_le_n) hn_hi
          have hW2_3 : 2 * l1 ^ 2 ≤ (p.W2 : ℝ) := by
            have hW2_91 : l1 ^ 91 ≤ (p.W2 : ℝ) := by
              have hb' := thm2ThresholdN0_spec hN
              have hlo := hb'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              dsimp only [cParam] at hlo
              exact le_trans (pow_le_pow_right₀ (by linarith) (by decide)) hlo
            have ha : 2 * l1 ^ 2 ≤ l1 ^ 3 := by nlinarith only [hl1, sq_nonneg l1]
            have hb'' : l1 ^ 3 ≤ l1 ^ 91 := pow_le_pow_right₀ (by linarith) (by decide)
            linarith only [ha, hb'', hW2_91]
          have h3 := div_le_div₀ (by positivity) h2 (by positivity : 0 < 2 * l1 ^ 2) hW2_3
          have hrew : 2 * (N : ℝ) / (2 * l1 ^ 2) = (N : ℝ) / l1 ^ 2 := by field_simp [hl1_pos.ne']
          linarith only [h1, h3, hrew]
        have h1_l2 : (1 : ℝ) ≤ (N : ℝ) / l1 ^ 2 := by
          rw [le_div_iff₀ (sq_nonneg l1 |>.lt_of_ne' (pow_ne_zero 2 hl1_pos.ne'))]
          have h2 : l1 ^ 2 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
          have h3 : (N : ℝ) * l2 / l1 ≤ (N : ℝ) := by
            rw [div_le_iff₀ hl1_pos]
            have := mul_le_mul_of_nonneg_left c.hl2_le_l1 hN_pos.le; linarith
          linarith only [h2, hS_ge_l10, h3]
        have hm := mul_le_mul (show ((p.L1 / p.W2 : ℕ) : ℝ) + 1 ≤ 2 * ((N : ℝ) / l1 ^ 2) by linarith only [hLW2, h1_l2])
          hW_hi (Nat.cast_nonneg W) (by positivity)
        have hrew : 2 * ((N : ℝ) / l1 ^ 2) * (4000 * l1) = 8000 * ((N : ℝ) / l1) := by field_simp [hl1_pos.ne']; ring
        have hdiv_T2 : (N : ℝ) / l1 ≤ T2 := by
          have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith) : (1 : ℝ) ≤ l2 ^ 2)
          dsimp only [T2]; linarith only [this, show (N : ℝ) / l1 * l2 ^ 2 = (N : ℝ) * l2 ^ 2 / l1 by ring]
        linarith only [hm, hrew, hdiv_T2, hT2_nn]
      have hterm3 : (W : ℝ) ^ 3 ≤ 10 ^ 12 * T2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_hi 3
        have h3_10 : l1 ^ 3 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
        linarith only [h1, h3_10, hS_ge_l10, hS_T2, hT2_nn, show (4000 * l1) ^ 3 = 64 * 10 ^ 9 * l1 ^ 3 by ring]
      have hterm4 : (mulTimeBound M (2 * W) : ℝ) ≤ 10 ^ 5 * (Cm0 * T2) := by
        have h2_10 : l1 ^ 2 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
        have hm := mul_le_mul_of_nonneg_left (le_trans (le_trans h2_10 hS_ge_l10) hS_T2) (show 0 ≤ 10 ^ 5 * Cm0 by linarith only [hCm0_1])
        linarith only [hMul2W_le, hm, show 10 ^ 5 * Cm0 * T2 = 10 ^ 5 * (Cm0 * T2) by ring]
      have hT2_cm : T2 ≤ Cm0 * T2 := le_mul_of_one_le_left hT2_nn hCm0_1
      have hcast : ((tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) ≤
          (Csl : ℝ) * ((((thm2SegOut N 0).1.length : ℝ) + 1) * (Wloc : ℝ) +
            (((p.L1 / p.W2 : ℕ) : ℝ) + 1) * (W : ℝ) + (W : ℝ) ^ 3 + (mulTimeBound M (2 * W) : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr hsl.1; push_cast at h ⊢; exact h
      have hbr : (((thm2SegOut N 0).1.length : ℝ) + 1) * (Wloc : ℝ) +
            (((p.L1 / p.W2 : ℕ) : ℝ) + 1) * (W : ℝ) + (W : ℝ) ^ 3 + (mulTimeBound M (2 * W) : ℝ) ≤
          10 ^ 15 * (Cm0 * T2) := by
        have hnn : 0 ≤ Cm0 * T2 := mul_nonneg (by linarith only [hCm0_1]) hT2_nn
        linarith only [hterm1, hterm2, hterm3, hterm4, hT2_cm, hnn]
      have hcomb := mul_le_mul (show (Csl : ℝ) ≤ (Csl : ℝ) + 1 by linarith) hbr (by positivity) (by positivity)
      linarith only [hcast, hcomb, show ((Csl : ℝ) + 1) * (10 ^ 15 * (Cm0 * T2)) = ((Csl : ℝ) + 1) * Cm0 * 10 ^ 15 * T2 by ring]
    have hSlS : ((tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) ≤
        ((Csl : ℝ) + 1) * Cm0 * Mp * 10 ^ 12 * ((N : ℝ) * l2 / l1) := by
      set S := (N : ℝ) * l2 / l1
      have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
      have hW2_S : (W : ℝ) ^ 2 ≤ 10 ^ 8 * S := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_hi 2
        have h2_10 : l1 ^ 2 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
        linarith only [h1, h2_10, hS_ge_l10, hS_nn, show (4000 * l1) ^ 2 = 16 * 10 ^ 6 * l1 ^ 2 by ring]
      have hMulS : (mulTimeBound M (2 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 5 * (Cm0 * Mp * S) := by
        have h2_10 : l1 ^ 2 ≤ l1 ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
        have hm := mul_le_mul hMul2W_le c.hMp_ge (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left (le_trans h2_10 hS_ge_l10) (show 0 ≤ 10 ^ 5 * Cm0 * Mp by have := hCm0_1; have := hMp1; positivity)
        linarith only [hm, h2, show 10 ^ 5 * Cm0 * l1 ^ 2 * Mp = 10 ^ 5 * Cm0 * Mp * l1 ^ 2 by ring,
          show 10 ^ 5 * Cm0 * Mp * S = 10 ^ 5 * (Cm0 * Mp * S) by ring]
      have hS_cm : S ≤ Cm0 * Mp * S := le_mul_of_one_le_left hS_nn (one_le_mul_of_one_le_of_one_le hCm0_1 hMp1)
      have hcast : ((tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) ≤
          (Csl : ℝ) * (((thm2SegOut N 0).1.length : ℝ) + (W : ℝ) ^ 2 +
            (mulTimeBound M (2 * W) : ℝ) * (maxPushCount M.tm : ℝ)) := by
        have h := Nat.cast_le (α := ℝ).mpr hsl.2; push_cast at h ⊢; exact h
      have hbr : ((thm2SegOut N 0).1.length : ℝ) + (W : ℝ) ^ 2 +
            (mulTimeBound M (2 * W) : ℝ) * (maxPushCount M.tm : ℝ) ≤ 10 ^ 12 * (Cm0 * Mp * S) := by
        have hnn : 0 ≤ Cm0 * Mp * S := by have := hCm0_1; have := hMp1; positivity
        linarith only [hT0_R, hW2_S, hMulS, hS_cm, hnn]
      have hcomb := mul_le_mul (show (Csl : ℝ) ≤ (Csl : ℝ) + 1 by linarith) hbr (by positivity) (by positivity)
      linarith only [hcast, hcomb, show ((Csl : ℝ) + 1) * (10 ^ 12 * (Cm0 * Mp * S)) = ((Csl : ℝ) + 1) * Cm0 * Mp * 10 ^ 12 * S by ring]
    -- `tmThm2FinishGaps`
    have hFinB : ((natEnc N).length : ℝ) + (gapStreamBits (thm2OddPrimeState p.n).2 : ℝ) + 1 ≤
        100 * Cp * ((N : ℝ) * l2 / l1) := by
      have hN_lt_n : N < p.n := (thm2ThresholdN0_guard_facts hN).2.1
      have hgp := hCp p.n (thm2OddPrimeState p.n).2 (by omega)
        (by rw [gapDecode_thm2OddPrimeState]; exact thm2OddPrimesBelow_pairwise_lt p.n)
        (fun q hq => by rw [gapDecode_thm2OddPrimeState] at hq; have h := thm2OddPrimesBelow_mem_iff.mp hq; exact ⟨h.1, h.2.2⟩)
      have hlogn : Real.log (p.n : ℝ) ≥ l1 := Real.log_le_log hN_pos c.hn_lo.le
      have hlogn_le : Real.log (p.n : ℝ) ≤ 2 * l1 := by
        have h2N : (p.n : ℝ) ≤ (N : ℝ) ^ 2 := by
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
          nlinarith only [hn_hi, h1000]
        have h := Real.log_le_log (by linarith only [c.hn_lo, hN_pos]) h2N
        rw [Real.log_pow] at h; norm_num at h; exact h
      have hlog2n : Real.log (Real.log (p.n : ℝ) + 2) ≤ 2 * l2 := by
        have h1 : Real.log (p.n : ℝ) + 2 ≤ 3 * l1 := by linarith only [hlogn_le, hl1]
        have h2 := Real.log_le_log (by linarith only [hlogn, hl1_pos]) h1
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at h2
        have hlog3 : Real.log 3 ≤ l2 := by
          have h3 : (3 : ℝ) ≤ Real.exp 2 := by
            have he1 := Real.exp_one_gt_d9
            have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [he1, he2]
          have := Real.log_le_log (by norm_num) h3; rw [Real.log_exp] at this; linarith only [this, hl2]
        change Real.log (Real.log (p.n : ℝ) + 2) ≤ Real.log 3 + l2 at h2; linarith only [h2, hlog3]
      have hgb : (gapStreamBits (thm2OddPrimeState p.n).2 : ℝ) ≤ 10 * Cp * ((N : ℝ) * l2 / l1) + 10 * Cp * l1 := by
        have hnum : (p.n : ℝ) * Real.log (Real.log (p.n : ℝ) + 2) ≤ 4 * (N : ℝ) * l2 := by
          have hnn : 0 ≤ Real.log (Real.log (p.n : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogn, hl1])
          have := mul_le_mul hn_hi hlog2n hnn (by positivity)
          linarith only [this, show 2 * (N : ℝ) * (2 * l2) = 4 * (N : ℝ) * l2 by ring]
        have hdiv := div_le_div₀ (by positivity) hnum hl1_pos hlogn
        have hm := mul_le_mul_of_nonneg_left (show (p.n : ℝ) * Real.log (Real.log (p.n : ℝ) + 2) / Real.log (p.n : ℝ) + Real.log (p.n : ℝ) + 1 ≤
            4 * ((N : ℝ) * l2 / l1) + 3 * l1 by
          linarith only [hdiv, hlogn_le, hl1, show 4 * (N : ℝ) * l2 / l1 = 4 * ((N : ℝ) * l2 / l1) by ring]) (show 0 ≤ Cp by linarith only [hCp1])
        linarith only [hgp, hm,
          show Cp * (4 * ((N : ℝ) * l2 / l1) + 3 * l1) = 4 * (Cp * ((N : ℝ) * l2 / l1)) + 3 * (Cp * l1) by ring,
          show 10 * Cp * ((N : ℝ) * l2 / l1) = 10 * (Cp * ((N : ℝ) * l2 / l1)) by ring,
          show 10 * Cp * l1 = 10 * (Cp * l1) by ring,
          show 0 ≤ Cp * ((N : ℝ) * l2 / l1) by have := hCp1; positivity,
          show 0 ≤ Cp * l1 by have := hCp1; positivity]
      have hNL_le : ((natEnc N).length : ℝ) + 1 ≤ 4 * l1 := by
        have h1 : (natEnc N).length + 1 ≤ thm2ConvBitN p := by
          unfold thm2ConvBitN; have := natEnc_length_mono (by omega : N ≤ p.n); omega
        exact le_trans (by exact_mod_cast h1) hbitN_hi
      have hl1_S : l1 ≤ (N : ℝ) * l2 / l1 := le_trans (le_self_pow₀ (by linarith) (by decide)) hS_ge_l10
      have hl1_CpS : l1 ≤ Cp * ((N : ℝ) * l2 / l1) := le_trans hl1_S (le_mul_of_one_le_left (by positivity) hCp1)
      have hCp_l1 : Cp * l1 ≤ Cp * ((N : ℝ) * l2 / l1) := mul_le_mul_of_nonneg_left hl1_S (by linarith only [hCp1])
      linarith only [hgb, hNL_le, hl1_CpS, hCp_l1,
        show 10 * Cp * ((N : ℝ) * l2 / l1) = 10 * (Cp * ((N : ℝ) * l2 / l1)) by ring,
        show 10 * Cp * l1 = 10 * (Cp * l1) by ring,
        show 100 * Cp * ((N : ℝ) * l2 / l1) = 100 * (Cp * ((N : ℝ) * l2 / l1)) by ring]
    have hFinT : (tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) : ℝ) ≤
        ((Cfin : ℝ) + 1) * Cp * 100 * ((N : ℝ) * l2 / l1) := by
      have h0 : (tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) : ℝ) ≤
          (Cfin : ℝ) * (((natEnc N).length : ℝ) + (gapStreamBits (thm2OddPrimeState p.n).2 : ℝ) + 1) := by
        have h := Nat.cast_le (α := ℝ).mpr (hCfin N (thm2OddPrimeState p.n).2).1; push_cast at h ⊢; exact h
      have hcomb := mul_le_mul (le_of_lt (lt_add_one (Cfin : ℝ))) hFinB
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      linarith only [h0, hcomb, show ((Cfin : ℝ) + 1) * (100 * Cp * ((N : ℝ) * l2 / l1)) = ((Cfin : ℝ) + 1) * Cp * 100 * ((N : ℝ) * l2 / l1) by ring]
    have hFinS : (tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) : ℝ) ≤
        ((Cfin : ℝ) + 1) * Cp * 100 * ((N : ℝ) * l2 / l1) := by
      have h0 : (tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) : ℝ) ≤
          (Cfin : ℝ) * (((natEnc N).length : ℝ) + (gapStreamBits (thm2OddPrimeState p.n).2 : ℝ) + 1) := by
        have h := Nat.cast_le (α := ℝ).mpr (hCfin N (thm2OddPrimeState p.n).2).2; push_cast at h ⊢; exact h
      have hcomb := mul_le_mul (le_of_lt (lt_add_one (Cfin : ℝ))) hFinB
        (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      linarith only [h0, hcomb, show ((Cfin : ℝ) + 1) * (100 * Cp * ((N : ℝ) * l2 / l1)) = ((Cfin : ℝ) + 1) * Cp * 100 * ((N : ℝ) * l2 / l1) by ring]
    -- `R1` range size
    have hRngB : (((p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length : ℕ) : ℝ) ≤
        1000 * B3 := by
      have h1 : (listBitEnc natEnc (List.range (p.R1 - 1))).length ≤ (p.R1 - 1) * (2 * (natEnc p.R1).length + 2) := by
        have h := listBitEnc_length_le_uniform natEnc (natEnc p.R1).length (List.range (p.R1 - 1)) fun k hk => by
          have hlt := List.mem_range.mp hk; exact natEnc_length_mono (by omega)
        rwa [List.length_range] at h
      have h2 : (natEnc p.R1).length ≤ p.R1 := natEnc_length_le_self p.R1
      have hsub : p.R1 - 1 ≤ p.R1 + 1 := by omega
      have h3 : (p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length ≤
          4 * (p.R1 + 1) ^ 2 := by nlinarith only [h1, h2, hsub]
      have h4 : ((4 * (p.R1 + 1) ^ 2 : ℕ) : ℝ) ≤ 1000 * B3 := by
        push_cast
        have hr1 : (p.R1 : ℝ) + 1 ≤ 3 * l1 := by linarith only [hR1_hi, c.hl2_le_l1, hl1]
        have hsq := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hr1 2
        have hl2_B : l1 ^ 2 ≤ B3 := by
          have ha : l1 ^ 2 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith only [hl1]) (by norm_num)
          dsimp only [B3]; exact le_trans ha (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) hN14_ge1)
        have hnn : 0 ≤ B3 := mul_nonneg (Real.rpow_nonneg hN_pos.le _) (pow_nonneg hl1_pos.le 4)
        linarith only [hsq, hl2_B, hnn, show (3 * l1) ^ 2 = 9 * l1 ^ 2 by ring]
      exact le_trans (by exact_mod_cast h3) h4
    exact ⟨hEpT, hEpS, hSlT, hSlS, hFinT, hFinS, hRngB⟩
  have hLiftB3 : ∀ (f : ℕ → ℕ) (K : ℝ), 0 ≤ K →
      (∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ K * ((N : ℝ) ^ ((1 : ℝ) / 4) * (log1 (N : ℝ)) ^ 4)) →
      (fun N : ℕ => (f N : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) / (log1 (N : ℝ)) ^ 2) := by
    intro f K hK hf
    refine IsBigO.trans (IsBigO.of_bound K ?_) hSub3
    filter_upwards [hf, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2)] with N h _ hl1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h
  have hOutGaps : (fun N : ℕ => ((listBitEnc natEnc (primeGapsUpTo N)).length : ℝ)) =O[atTop] thm2SpaceTarget := by
    obtain ⟨c0, hc0, h0⟩ := PrimeFinTM2.NumberTheory.encodeNatList_primeGapsUpTo_upper_bound
    refine IsBigO.of_bound (2 * c0) ?_
    filter_upwards [eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N hN hl1 hl2
    have h1 := h0 N (by omega)
    dsimp only [thm2SpaceTarget, log1, log2] at hl1 hl2 ⊢
    rw [listBitEnc_natEnc_length_eq_two_mul_encodeNatList, Nat.cast_mul, Nat.cast_ofNat,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hrew : 2 * c0 * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) =
        2 * (c0 * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by ring
    linarith only [h1, hrew]
  refine ⟨hLiftB3 _ _ (by positivity) (hEv.mono fun _ h => h.1),
    hLiftB3 _ _ (by positivity) (hEv.mono fun _ h => h.2.1),
    fun ε hε => ?_, ?_, ?_, ?_, hOutGaps,
    hLiftB3 _ _ (by positivity) (hEv.mono fun _ h => h.2.2.2.2.2.2)⟩
  · have hsub := isBigO_N_div_polyLog_gapTime (a := 2) (b := 1) (by norm_num) hε
    refine IsBigO.trans (IsBigO.of_bound (((Csl : ℝ) + 1) * Cm0 * 10 ^ 15) ?_) hsub
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    rw [show (log2 (N : ℝ)) ^ (2 : ℝ) = (log2 (N : ℝ)) ^ 2 by norm_cast, Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2.2.1
  · refine IsBigO.of_bound (((Csl : ℝ) + 1) * Cm0 * Mp * 10 ^ 12) ?_
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2.2.2.1
  · refine IsBigO.of_bound (((Cfin : ℝ) + 1) * Cp * 100) ?_
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2.2.2.2.1
  · refine IsBigO.of_bound (((Cfin : ℝ) + 1) * Cp * 100) ?_
    filter_upwards [hEv, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h.2.2.2.2.2.1

/-! ## Section 4: Interval & Segment State-Length Bounds + Exact Runtime Fold Invariants -/

/-- Canonical `Thm2IvIn` record fed to `tmThm2StepInterval M` on interval `iv = (X, L)`. -/
noncomputable def thm2IvInOf (N : ℕ) (iv : ℕ × ℕ) : Thm2IvIn :=
  let p := computeSieveParams N
  (((p, (thm2F_for N iv.1 iv.2, thm2PiBnd_for N)), thm2OddPrimeState iv.1),
    ((iv.1, iv.2), thm2T_for N iv.1 iv.2))

set_option maxHeartbeats 600000 in
/-- Uniform encoding-length bounds for every `thm2OddPrimeState X` (`X ≤ p.n`), every
`thm2IvInOf N iv` (`iv ∈ thm2AllIntervals p`), and every segment state `st_k` (`k ≤ p.R1 - 1`),
both summed (for time) and maxed (for space)! -/
private lemma thm2_state_lengths_isBigO (M : MulSpec) {κ : ℝ} (hκ : 0 < κ)
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    -- 1. Sum of `(thm2IvInEnc (thm2IvInOf N iv)).length + 1` over `thm2AllIntervals p` is `O(N * l2^2 / l1)`
    (∀ ε : ℝ, 0 < ε → (fun N : ℕ =>
      ((((thm2AllIntervals (computeSieveParams N)).map fun iv =>
        (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum : ℕ) : ℝ)) =O[atTop] thm2TimeTarget ε) ∧
    -- 2. Max of `(thm2IvInEnc (thm2IvInOf N iv)).length + 1` over `thm2AllIntervals p` is `O(thm2SpaceTarget)`
    ((fun N : ℕ =>
      ((((thm2AllIntervals (computeSieveParams N)).map fun iv =>
        (thm2IvInEnc (thm2IvInOf N iv)).length + 1).foldl max 0 : ℕ) : ℝ)) =O[atTop] thm2SpaceTarget) ∧
    -- 3. Sum of `(thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length` over `k < p.R1` is `O(N * l2^2 / l1)`
    (∀ ε : ℝ, 0 < ε → (fun N : ℕ =>
      let p := computeSieveParams N; let st0 := thm2InitSegStateFn N
      ((((List.range p.R1).map fun k =>
        (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).sum : ℕ) : ℝ)) =O[atTop] thm2TimeTarget ε) ∧
    -- 4. Max of `(thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length` over `k < p.R1` is `O(thm2SpaceTarget)`
    ((fun N : ℕ =>
      let p := computeSieveParams N; let st0 := thm2InitSegStateFn N
      ((((List.range p.R1).map fun k =>
        (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).foldl max 0 : ℕ) : ℝ)) =O[atTop] thm2SpaceTarget) ∧
    -- 5. Sum of `(evalIntervalOutEnc (thm2SegOut N s)).length` over `s < p.R1` is `O(N * l2^2 / l1)`
    (∀ ε : ℝ, 0 < ε → (fun N : ℕ =>
      let p := computeSieveParams N
      ((((List.range p.R1).map fun s =>
        (evalIntervalOutEnc (thm2SegOut N s)).length).sum : ℕ) : ℝ)) =O[atTop] thm2TimeTarget ε) ∧
    -- 6. Max of `(evalIntervalOutEnc (thm2SegOut N s)).length` over `s < p.R1` is `O(thm2SpaceTarget)`
    ((fun N : ℕ =>
      let p := computeSieveParams N
      ((((List.range p.R1).map fun s =>
        (evalIntervalOutEnc (thm2SegOut N s)).length).foldl max 0 : ℕ) : ℝ)) =O[atTop] thm2SpaceTarget) := by
  obtain ⟨Cp, hCp1, hCp⟩ := gapStreamBits_primes_le
  obtain ⟨CpE, hCpE⟩ := paramsEnc_computeSieveParams_length_le
  obtain ⟨Cm, Mp, κ', hCm1, hMp1, _, _, hCtx_ev⟩ := eventually_thm2ConvCtx hκ hM
  obtain ⟨Cst0, hCst0⟩ := (thm2_initSegState_isBigO M hκ hM).2.2.bound
  set Cst := max Cst0 1
  have hCst1 : 1 ≤ Cst := le_max_right _ _
  have hEv : ∀ᶠ N : ℕ in atTop,
      let p := computeSieveParams N; let st0 := thm2InitSegStateFn N
      let l1 := log1 (N : ℝ); let l2 := log2 (N : ℝ)
      ((((thm2AllIntervals p).map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum : ℕ) : ℝ) ≤
        ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 12 * ((N : ℝ) * l2 ^ 2 / l1) ∧
      ((((thm2AllIntervals p).map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).foldl max 0 : ℕ) : ℝ) ≤
        ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 11 * ((N : ℝ) * l2 / l1) ∧
      ((((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).sum : ℕ) : ℝ) ≤
        Cp * Cst * 10 ^ 5 * ((N : ℝ) * l2 ^ 2 / l1) ∧
      ((((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).foldl max 0 : ℕ) : ℝ) ≤
        Cp * Cst * 10 ^ 5 * ((N : ℝ) * l2 / l1) ∧
      ((((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum : ℕ) : ℝ) ≤
        10 ^ 10 * ((N : ℝ) * l2 ^ 2 / l1) ∧
      ((((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).foldl max 0 : ℕ) : ℝ) ≤
        10 ^ 10 * ((N : ℝ) * l2 / l1) := by
    filter_upwards [eventually_ge_atTop thm2ThresholdN0, eventually_thm2Params_basic, hCtx_ev,
      thm2_runtime_data_spec, hCst0] with N hN hb c hData hSt0_bd
    rcases thm2ThresholdN0_guard_facts hN with
      ⟨_, hN_lt_n, hW1_pos, hW2_2, hW3_pos, hR1_pos, _, _, hB1_pos, hL1_2, _, hn_eq, hn0_ge3, hn0_lt_L1, hdvdL1⟩
    set p := computeSieveParams N; set st0 := thm2InitSegStateFn N
    set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ); set W := thm2WorkW p
    have hN_pos : (0 : ℝ) < (N : ℝ) := by have := c.hN; positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by have := c.hN; exact_mod_cast (show 1 ≤ N by omega)
    have hl1_pos : 0 < l1 := by linarith only [c.hl1]
    have hl2_pos : 0 < l2 := by linarith only [c.hl2]
    have hall := thm2AllIntervals_spec c
    -- Bound `|st0|`, `|paramsEnc p|`, `|piBnd|`
    have hSt0L : ((thm2SegStateEnc st0).length : ℝ) ≤ Cst * ((N : ℝ) / l1 ^ 2) := by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hSt0_bd
      exact le_trans hSt0_bd (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hCfgL : ((pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc))
        (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc) st0.1).length : ℝ) ≤ Cst * ((N : ℝ) / l1 ^ 2) :=
      le_trans (by exact_mod_cast pairBitEnc_fst_le _ _ st0) hSt0L
    have hPL : ((paramsEnc p).length : ℝ) ≤ 4 * ((CpE : ℝ) + 1) * l1 := by
      have h1 : (paramsEnc p).length ≤ CpE * ((natEnc N).length + 1) := hCpE N
      have h2 : ((natEnc N).length + 1 : ℕ) ≤ thm2ConvBitN p := by
        unfold thm2ConvBitN; have := natEnc_length_mono (by omega : N ≤ p.n); omega
      have h3 : (((natEnc N).length + 1 : ℕ) : ℝ) ≤ 4 * l1 := le_trans (by exact_mod_cast h2) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h4 : ((paramsEnc p).length : ℝ) ≤ (CpE : ℝ) * (((natEnc N).length + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h5 := mul_le_mul (show (CpE : ℝ) ≤ (CpE : ℝ) + 1 by linarith) h3 (by positivity) (by positivity)
      linarith only [h4, h5, show ((CpE : ℝ) + 1) * (4 * l1) = 4 * ((CpE : ℝ) + 1) * l1 by ring]
    have hPiL : ((listBitEnc natEnc (thm2PiBnd_for N)).length : ℝ) ≤ 20000 * ((N : ℝ) / l1 ^ 90) := by
      have hW_enc : (natEnc p.n).length ≤ W := by unfold W thm2WorkW thm2ConvBitN; omega
      have h1 : (listBitEnc natEnc (thm2PiBnd_for N)).length ≤ (thm2PiBnd_for N).length * (2 * W + 2) := by
        refine listBitEnc_length_le_uniform natEnc W (thm2PiBnd_for N) fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hgd : (thm2PiBnd_for N).getD j 0 = (thm2PiBnd_for N)[j] := List.getD_eq_getElem _ _ hj
        have heq := hData.2.2.2.1 j hj; rw [hgd] at heq
        have hle : (thm2PiBnd_for N)[j] ≤ p.n := by
          rw [heq]; unfold PrimeMTM.primePi
          have hcard : (Finset.filter Nat.Prime (Finset.Icc 1 ((j + 1) * p.W2 - 1))).card ≤ (j + 1) * p.W2 := by
            have h1 := Finset.card_filter_le (Finset.Icc 1 ((j + 1) * p.W2 - 1)) Nat.Prime
            rw [Nat.card_Icc] at h1
            have hpos : 1 ≤ (j + 1) * p.W2 := Nat.mul_pos (Nat.succ_pos j) (by omega)
            omega
          have hj_le : j + 1 ≤ p.n / p.W2 := by rw [← hData.2.2.1]; omega
          have hmul := le_trans (Nat.mul_le_mul_right p.W2 hj_le) (Nat.div_mul_le_self p.n p.W2)
          exact le_trans hcard hmul
        exact le_trans (natEnc_length_mono hle) hW_enc
      have hW2_91 : l1 ^ 91 ≤ (p.W2 : ℝ) := by
        have hlo := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [cParam] at hlo; exact hlo
      have hlen_R : ((thm2PiBnd_for N).length : ℝ) ≤ 2 * (N : ℝ) / l1 ^ 91 := by
        rw [hData.2.2.1]
        have ha : ((p.n / p.W2 : ℕ) : ℝ) ≤ (p.n : ℝ) / (p.W2 : ℝ) := by
          rw [le_div_iff₀ (lt_of_lt_of_le (pow_pos hl1_pos 91) hW2_91)]; exact_mod_cast Nat.div_mul_le_self p.n p.W2
        exact le_trans ha (div_le_div₀ (by positivity) c.hn_hi (pow_pos hl1_pos 91) hW2_91)
      have h2W : 2 * (W : ℝ) + 2 ≤ 10000 * l1 := by linarith only [c.hW_hi, c.hl1]
      have hcast : ((listBitEnc natEnc (thm2PiBnd_for N)).length : ℝ) ≤ ((thm2PiBnd_for N).length : ℝ) * (2 * (W : ℝ) + 2) := by
        have h := Nat.cast_le (α := ℝ).mpr h1; push_cast at h; exact h
      have hm := mul_le_mul hlen_R h2W (by positivity) (by positivity)
      have hrew : 2 * (N : ℝ) / l1 ^ 91 * (10000 * l1) = 20000 * ((N : ℝ) / l1 ^ 90) := by field_simp [hl1_pos.ne']; ring
      linarith only [hcast, hm, hrew]
    -- Bound `|thm2OddPrimeState X|` for ANY `X` with `Real.sqrt (N : ℝ) ≤ X` and `X ≤ p.n`
    have hOddL : ∀ (X : ℕ), Real.sqrt (N : ℝ) ≤ (X : ℝ) → X ≤ p.n →
        ((pairBitEnc natEnc (listBitEnc natEnc) (thm2OddPrimeState X)).length : ℝ) ≤
          200 * Cp * ((X : ℝ) * l2 / l1 + l1) + 10000 * l1 := by
      intro X hX_lo hXn
      have hprevW : (natEnc (thm2OddPrimeState X).1).length ≤ W :=
        le_trans (natEnc_length_mono (le_trans (thm2OddPrimeState_fst_le X) hXn)) (by unfold W thm2WorkW thm2ConvBitN; omega)
      have hX_ge10 : 10 ≤ X := by
        have h10 : (10 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hN_pos.le]
          have : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
          linarith
        exact_mod_cast (le_trans h10 hX_lo)
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hXR : (X : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hXn) c.hn_hi
      have hlogX_lo : l1 / 2 ≤ Real.log (X : ℝ) := by
        have h1 := Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hX_lo
        rw [Real.log_sqrt hN_pos.le] at h1; exact h1
      have hlogX_hi : Real.log (X : ℝ) ≤ 2 * l1 := by
        have h2N : (X : ℝ) ≤ (N : ℝ) ^ 2 := by
          have h1000 : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast c.hN
          nlinarith only [hXR, h1000]
        have h := Real.log_le_log hX_pos h2N; rw [Real.log_pow] at h; push_cast at h; exact h
      have hlog2X_hi : Real.log (Real.log (X : ℝ) + 2) ≤ 2 * l2 := by
        have h1 : Real.log (X : ℝ) + 2 ≤ 3 * l1 := by linarith only [hlogX_hi, c.hl1]
        have h2 := Real.log_le_log (by linarith only [hlogX_lo, c.hl1]) h1
        rw [Real.log_mul (by norm_num) hl1_pos.ne'] at h2
        have hlog3 : Real.log 3 ≤ l2 := by
          have h3 : (3 : ℝ) ≤ Real.exp 2 := by
            have he1 := Real.exp_one_gt_d9
            have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith only [he1, he2]
          have := Real.log_le_log (by norm_num) h3; rw [Real.log_exp] at this; linarith only [this, c.hl2]
        change Real.log (Real.log (X : ℝ) + 2) ≤ Real.log 3 + l2 at h2; linarith only [h2, hlog3]
      have hgp := hCp X (thm2OddPrimeState X).2 (by omega)
        (by rw [gapDecode_thm2OddPrimeState]; exact thm2OddPrimesBelow_pairwise_lt X)
        (fun q hq => by rw [gapDecode_thm2OddPrimeState] at hq; have h := thm2OddPrimesBelow_mem_iff.mp hq; exact ⟨h.1, h.2.2⟩)
      have hfrac : (X : ℝ) * Real.log (Real.log (X : ℝ) + 2) / Real.log (X : ℝ) ≤ 4 * ((X : ℝ) * l2 / l1) := by
        have hnum := mul_le_mul_of_nonneg_left hlog2X_hi hX_pos.le
        have hdiv := div_le_div₀ (by positivity) hnum (by linarith only [hl1_pos]) hlogX_lo
        have hrew : (X : ℝ) * (2 * l2) / (l1 / 2) = 4 * ((X : ℝ) * l2 / l1) := by field_simp [hl1_pos.ne']; ring
        linarith only [hdiv, hrew]
      have hgb : (gapStreamBits (thm2OddPrimeState X).2 : ℝ) ≤ 80 * Cp * ((X : ℝ) * l2 / l1 + l1) := by
        have hsum : (X : ℝ) * Real.log (Real.log (X : ℝ) + 2) / Real.log (X : ℝ) + Real.log (X : ℝ) + 1 ≤
            4 * ((X : ℝ) * l2 / l1 + l1) := by
          linarith only [hfrac, hlogX_hi, c.hl1]
        have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ Cp by linarith only [hCp1])
        have hnn : 0 ≤ Cp * ((X : ℝ) * l2 / l1 + l1) := by have := hCp1; positivity
        linarith only [hgp, hm, hnn,
          show Cp * (4 * ((X : ℝ) * l2 / l1 + l1)) = 4 * (Cp * ((X : ℝ) * l2 / l1 + l1)) by ring,
          show 80 * Cp * ((X : ℝ) * l2 / l1 + l1) = 80 * (Cp * ((X : ℝ) * l2 / l1 + l1)) by ring]
      have hpair : (pairBitEnc natEnc (listBitEnc natEnc) (thm2OddPrimeState X)).length =
          2 * (natEnc (thm2OddPrimeState X).1).length + 2 + 2 * gapStreamBits (thm2OddPrimeState X).2 := by
        rw [pairBitEnc_length]
        have hgl : (listBitEnc natEnc (thm2OddPrimeState X).2).length = 2 * gapStreamBits (thm2OddPrimeState X).2 :=
          natListEnc_length_eq _
        rw [hgl]
      rw [hpair]; push_cast
      have hprevR : ((natEnc (thm2OddPrimeState X).1).length : ℝ) ≤ 4000 * l1 := le_trans (by exact_mod_cast hprevW) c.hW_hi
      linarith only [hprevR, hgb, c.hl1]
    -- Helper: `l1 ≤ (N : ℝ) * l2 / l1` and `(N : ℝ) / l1^2 ≤ (N : ℝ) * l2 / l1`
    have hl1_S : l1 ≤ (N : ℝ) * l2 / l1 := by
      have h1 : l1 ^ 2 ≤ (N : ℝ) := by
        have ha : l1 ^ 2 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
        have hb : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
            _ = (N : ℝ) := Real.rpow_one _
        linarith only [ha, c.h150, hb]
      rw [le_div_iff₀ hl1_pos]
      have h2 := le_mul_of_one_le_right hN_pos.le (show (1 : ℝ) ≤ l2 by linarith only [c.hl2])
      nlinarith only [h1, h2]
    have hNl2_S : (N : ℝ) / l1 ^ 2 ≤ (N : ℝ) * l2 / l1 := by
      have h1 : (N : ℝ) / l1 ^ 2 ≤ (N : ℝ) / l1 :=
        div_le_div_of_nonneg_left hN_pos.le hl1_pos (by nlinarith only [c.hl1])
      have h2 : (N : ℝ) / l1 ≤ (N : ℝ) * l2 / l1 := by
        have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (show (1 : ℝ) ≤ l2 by linarith only [c.hl2])
        linarith only [this, show (N : ℝ) / l1 * l2 = (N : ℝ) * l2 / l1 by ring]
      linarith only [h1, h2]
    have hsqrt_le_n0 : Real.sqrt (N : ℝ) ≤ (thm2SmallCutoffN0 p : ℝ) := by
      have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt (p.n : ℝ) := Real.sqrt_le_sqrt c.hn_lo.le
      have h2 : Real.sqrt (p.n : ℝ) ≤ ((Nat.sqrt p.n + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        have := Nat.lt_succ_sqrt p.n; exact_mod_cast (by nlinarith : p.n ≤ (Nat.sqrt p.n + 1) ^ 2)
      have h3 : Nat.sqrt p.n + 1 ≤ thm2SmallCutoffN0 p := by
        unfold thm2SmallCutoffN0; simp only [show p.W3 ≠ 0 by omega, ↓reduceIte]
        have hmod := Nat.div_add_mod (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) p.W3
        have hlt := Nat.mod_lt (max 3 (Nat.sqrt p.n + 1) + p.W3 - 1) hW3_pos
        rw [mul_comm] at hmod; omega
      exact le_trans (le_trans h1 h2) (by exact_mod_cast h3)
    -- Bound `(evalIntervalOutEnc (thm2SegOut N s)).length` for all `s < p.R1`
    have hSegOutL : ∀ s < p.R1, ((evalIntervalOutEnc (thm2SegOut N s)).length : ℝ) ≤ 10 ^ 9 * ((N : ℝ) * l2 / l1) := by
      intro s hs
      have hPrec := thm2FastGuard_implies_evalPrec N c.hguard s hs
      have hhp : ∀ m < s * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m := fun m hm => by
        have h1 : s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
        have h2 : (s + 1) * p.L1 ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 (by omega)
        exact genHigherPowerTriples_count (by omega)
      have hcor := tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
        s p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp
      have hFmem := thm2SegOut_flags_len_le c.hguard hs
      have hT_enc : ((flatSyndromeTapeEnc (thm2SegOut N s).1).length : ℝ) ≤ 4 * 10 ^ 8 * ((N : ℝ) * l2 / l1) := by
        have h1 : (flatSyndromeTapeEnc (thm2SegOut N s).1).length = 4 * (thm2SegOut N s).1.length := by
          dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_length]
          have hmap : ∀ (bs : List Bool), (bs.map fun b => 2 * (boolBitEnc b).length + 2).sum = 4 * bs.length := fun bs => by
            induction bs with
            | nil => simp
            | cons b _ ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
              have hb1 : (boolBitEnc b).length = 1 := by cases b <;> rfl
              omega
          exact hmap _
        have hTlen_s : (thm2SegOut N s).1.length = (p.L1 / p.W1) * p.B1 := hcor.2.1
        rw [h1, hTlen_s]; push_cast
        have hW1_pos_R : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast (show 0 < p.W1 by omega)
        have hdiv : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ 8000 * ((N : ℝ) / (l1 * l2)) := by
          have ha : ((p.L1 / p.W1 : ℕ) : ℝ) ≤ (p.L1 : ℝ) / (p.W1 : ℝ) := by
            rw [le_div_iff₀ hW1_pos_R]; exact_mod_cast Nat.div_mul_le_self p.L1 p.W1
          have hb := div_le_div₀ (by positivity) c.hL1_hi (by positivity : 0 < l1 / 2000) c.hW1_lo
          have hrew : 4 * (N : ℝ) / l2 / (l1 / 2000) = 8000 * ((N : ℝ) / (l1 * l2)) := by field_simp [hl1_pos.ne', hl2_pos.ne']; ring
          linarith only [ha, hb, hrew]
        have hm := mul_le_mul hdiv c.hB1_hi (Nat.cast_nonneg p.B1) (by positivity)
        have hrew : 4 * (8000 * ((N : ℝ) / (l1 * l2)) * (10000 * l2 ^ 2)) = 32 * 10 ^ 7 * ((N : ℝ) * l2 / l1) := by
          field_simp [hl1_pos.ne', hl2_pos.ne']; ring
        have hnn : 0 ≤ (N : ℝ) * l2 / l1 := by positivity
        linarith only [hm, hrew, hnn]
      have hF_enc : ((listBitEnc natEnc (thm2SegOut N s).2).length : ℝ) ≤ 10 ^ 5 * ((N : ℝ) * l2 / l1) := by
        have h1 := listBitEnc_length_le_uniform natEnc W (thm2SegOut N s).2 hFmem
        have hcast : ((listBitEnc natEnc (thm2SegOut N s).2).length : ℝ) ≤
            ((thm2SegOut N s).2.length : ℝ) * (2 * (W : ℝ) + 2) := by
          have h := Nat.cast_le (α := ℝ).mpr h1; push_cast at h; exact h
        have hFl : ((thm2SegOut N s).2.length : ℝ) ≤ (N : ℝ) / l1 ^ 100 := by
          by_cases hs0 : s = 0
          · subst hs0
            have hW3L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
            have hW3n0 : p.W3 ∣ thm2SmallCutoffN0 p := by unfold thm2SmallCutoffN0; simp [show p.W3 ≠ 0 by omega]
            have hEs_spec := thm2S0EpochsRev_spec (by omega : 1 ≤ thm2SmallCutoffN0 p) hn0_lt_L1 hW3n0 hW3L1
            have hne : (thm2S0Epochs (thm2SmallCutoffN0 p) p.L1) ≠ [] := by
              unfold thm2S0Epochs; exact mt List.reverse_eq_nil_iff.mp hEs_spec.2.1
            obtain ⟨ab, hab⟩ := List.exists_mem_of_ne_nil _ hne
            have hiv : (ab.1, ab.2 - ab.1) ∈ thm2AllIntervals p := by
              unfold thm2AllIntervals; exact List.mem_append_left _ (List.mem_map.mpr ⟨ab, hab, rfl⟩)
            have hlt : ab.1 < p.L1 := by
              have hp := hEs_spec.2.2.1 ab (List.mem_reverse.mp hab)
              omega
            have hF := (hData.2.2.2.2 (ab.1, ab.2 - ab.1) hiv).2.2.2.1
            dsimp only [thm2F_for] at hF; simp only [show ab.1 < (computeSieveParams N).L1 from hlt, ↓reduceIte] at hF
            exact le_trans hF (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 100) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)))
          · have hiv : (s * p.L1, p.L1) ∈ thm2AllIntervals p := by
              unfold thm2AllIntervals
              refine List.mem_append_right _ (List.mem_map.mpr ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩)
              simp [Nat.sub_add_cancel (by omega : 1 ≤ s)]
            have hnotlt : ¬ (s * p.L1 < p.L1) := by
              have := Nat.le_mul_of_pos_left p.L1 (by omega : 0 < s); omega
            have hL1_pos : 0 < p.L1 := by omega
            have hF := (hData.2.2.2.2 (s * p.L1, p.L1) hiv).2.2.2.1
            dsimp only [thm2F_for] at hF
            simp only [show ¬ (s * p.L1 < (computeSieveParams N).L1) from hnotlt, ↓reduceIte,
              show (s * p.L1) / (computeSieveParams N).L1 = s from Nat.mul_div_cancel s hL1_pos] at hF
            exact le_trans hF (div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 100) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)))
        have h2W : 2 * (W : ℝ) + 2 ≤ 10000 * l1 := by linarith only [c.hW_hi, c.hl1]
        have hm := mul_le_mul hFl h2W (by positivity) (by positivity)
        have hrew : (N : ℝ) / l1 ^ 100 * (10000 * l1) = 10000 * ((N : ℝ) / l1 ^ 99) := by field_simp [hl1_pos.ne']
        have h99 : (N : ℝ) / l1 ^ 99 ≤ (N : ℝ) * l2 / l1 :=
          le_trans (div_le_div_of_nonneg_left hN_pos.le (sq_nonneg l1 |>.lt_of_ne' (pow_ne_zero 2 hl1_pos.ne'))
            (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))) hNl2_S
        have hnn : 0 ≤ (N : ℝ) * l2 / l1 := by positivity
        linarith only [hcast, hm, hrew, h99, hnn]
      dsimp only [evalIntervalOutEnc, multiConvOutEnc]
      rw [pairBitEnc_length]; push_cast
      have h1_S : (1 : ℝ) ≤ (N : ℝ) * l2 / l1 := le_trans (by linarith only [c.hl1]) hl1_S
      linarith only [hT_enc, hF_enc, h1_S]
    -- Per-interval `|thm2IvInOf N iv| + 1` bound!
    have hIvPt : ∀ iv ∈ thm2AllIntervals p,
        ((thm2IvInEnc (thm2IvInOf N iv)).length : ℝ) + 1 ≤
          ((CpE : ℝ) + 1) * Cp * Cst * (10 ^ 9 * ((iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1)) := by
      intro iv hiv
      have hall_iv := hall.2.2.2 iv hiv
      rcases hall_iv with ⟨hX_n0, _, hXL_le, _, _, _, _, _, _, _, _, _, _⟩
      change thm2SmallCutoffN0 p ≤ iv.1 at hX_n0
      change iv.1 + iv.2 ≤ p.n at hXL_le
      have hOdd := hOddL iv.1 (le_trans hsqrt_le_n0 (by exact_mod_cast hX_n0)) (by omega)
      have hF_enc : ((listBitEnc natEnc (thm2F_for N iv.1 iv.2)).length : ℝ) ≤ 10000 * ((N : ℝ) / l1 ^ 90) := by
        have hF := hData.2.2.2.2 iv hiv
        have h1 := listBitEnc_length_le_uniform natEnc W (thm2F_for N iv.1 iv.2) hF.2.2.1
        have hcast : ((listBitEnc natEnc (thm2F_for N iv.1 iv.2)).length : ℝ) ≤
            ((thm2F_for N iv.1 iv.2).length : ℝ) * (2 * (W : ℝ) + 2) := by
          have h := Nat.cast_le (α := ℝ).mpr h1; push_cast at h; exact h
        have h2W : 2 * (W : ℝ) + 2 ≤ 10000 * l1 := by linarith only [c.hW_hi, c.hl1]
        have hm := mul_le_mul hF.2.2.2.1 h2W (by positivity) (by positivity)
        have hrew : (N : ℝ) / l1 ^ 150 * (10000 * l1) = 10000 * ((N : ℝ) / l1 ^ 149) := by field_simp [hl1_pos.ne']
        have h149 : (N : ℝ) / l1 ^ 149 ≤ (N : ℝ) / l1 ^ 90 :=
          div_le_div_of_nonneg_left hN_pos.le (pow_pos hl1_pos 90) (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))
        linarith only [hcast, hm, hrew, h149]
      have hT_enc : ((flatSyndromeTapeEnc (thm2T_for N iv.1 iv.2)).length : ℝ) ≤ 10 ^ 8 * ((iv.2 : ℝ) * l2 ^ 2 / l1) := by
        have h1 : (flatSyndromeTapeEnc (thm2T_for N iv.1 iv.2)).length = 4 * (thm2T_for N iv.1 iv.2).length := by
          dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_length]
          have hmap : ∀ (bs : List Bool), (bs.map fun b => 2 * (boolBitEnc b).length + 2).sum = 4 * bs.length := fun bs => by
            induction bs with
            | nil => simp
            | cons b _ ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
              have hb1 : (boolBitEnc b).length = 1 := by cases b <;> rfl
              omega
          exact hmap _
        rw [h1, hData.1 iv hiv]; push_cast
        have hW1_pos_R : (0 : ℝ) < (p.W1 : ℝ) := by exact_mod_cast (show 0 < p.W1 by omega)
        have hdiv : ((iv.2 / p.W1 : ℕ) : ℝ) ≤ 2000 * ((iv.2 : ℝ) / l1) := by
          have ha : ((iv.2 / p.W1 : ℕ) : ℝ) ≤ (iv.2 : ℝ) / (p.W1 : ℝ) := by
            rw [le_div_iff₀ hW1_pos_R]; exact_mod_cast Nat.div_mul_le_self iv.2 p.W1
          have hb := div_le_div_of_nonneg_left (Nat.cast_nonneg iv.2) (by positivity : 0 < l1 / 2000) c.hW1_lo
          have hrew : (iv.2 : ℝ) / (l1 / 2000) = 2000 * ((iv.2 : ℝ) / l1) := by field_simp [hl1_pos.ne']
          linarith only [ha, hb, hrew]
        have hm := mul_le_mul hdiv c.hB1_hi (Nat.cast_nonneg p.B1) (by positivity)
        have hrew : 4 * (2000 * ((iv.2 : ℝ) / l1) * (10000 * l2 ^ 2)) = 8 * 10 ^ 7 * ((iv.2 : ℝ) * l2 ^ 2 / l1) := by ring
        have hnn : 0 ≤ (iv.2 : ℝ) * l2 ^ 2 / l1 := by positivity
        linarith only [hm, hrew, hnn]
      have hXLW : ((natEnc iv.1).length : ℝ) + ((natEnc iv.2).length : ℝ) ≤ 8000 * l1 := by
        have h1 : (natEnc iv.1).length ≤ W := le_trans (natEnc_length_mono (by omega : iv.1 ≤ p.n)) (by unfold W thm2WorkW thm2ConvBitN; omega)
        have h2 : (natEnc iv.2).length ≤ W := le_trans (natEnc_length_mono (by omega : iv.2 ≤ p.n)) (by unfold W thm2WorkW thm2ConvBitN; omega)
        have h1R : ((natEnc iv.1).length : ℝ) ≤ (W : ℝ) := by exact_mod_cast h1
        have h2R : ((natEnc iv.2).length : ℝ) ≤ (W : ℝ) := by exact_mod_cast h2
        linarith only [h1R, h2R, c.hW_hi]
      -- Expand `(thm2IvInEnc (thm2IvInOf N iv)).length`
      have hexp : (thm2IvInEnc (thm2IvInOf N iv)).length ≤
          16 * (paramsEnc p).length + 16 * (listBitEnc natEnc (thm2F_for N iv.1 iv.2)).length +
          8 * (listBitEnc natEnc (thm2PiBnd_for N)).length +
          4 * (pairBitEnc natEnc (listBitEnc natEnc) (thm2OddPrimeState iv.1)).length +
          8 * ((natEnc iv.1).length + (natEnc iv.2).length) +
          (flatSyndromeTapeEnc (thm2T_for N iv.1 iv.2)).length + 30 := by
        dsimp only [thm2IvInEnc, thm2IvStateEnc, thm2IvItemEnc, nat2Enc, thm2IvInOf]
        repeat rw [pairBitEnc_length]
        dsimp only [p]; omega
      have hexpR : ((thm2IvInEnc (thm2IvInOf N iv)).length : ℝ) + 1 ≤
          16 * ((paramsEnc p).length : ℝ) + 16 * ((listBitEnc natEnc (thm2F_for N iv.1 iv.2)).length : ℝ) +
          8 * ((listBitEnc natEnc (thm2PiBnd_for N)).length : ℝ) +
          4 * ((pairBitEnc natEnc (listBitEnc natEnc) (thm2OddPrimeState iv.1)).length : ℝ) +
          8 * (((natEnc iv.1).length : ℝ) + ((natEnc iv.2).length : ℝ)) +
          ((flatSyndromeTapeEnc (thm2T_for N iv.1 iv.2)).length : ℝ) + 31 := by
        have h := Nat.cast_le (α := ℝ).mpr hexp; push_cast at h; linarith only [h]
      set U := (iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1
      have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
      have hC_ge1 : 1 ≤ ((CpE : ℝ) + 1) * Cp * Cst :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) CpE]) hCp1) hCst1
      have hCpE_le : (CpE : ℝ) + 1 ≤ ((CpE : ℝ) + 1) * Cp * Cst := by
        have h1 := le_mul_of_one_le_right (show 0 ≤ (CpE : ℝ) + 1 by positivity) (one_le_mul_of_one_le_of_one_le hCp1 hCst1)
        linarith only [h1, show ((CpE : ℝ) + 1) * (Cp * Cst) = ((CpE : ℝ) + 1) * Cp * Cst by ring]
      have hCp_le : Cp ≤ ((CpE : ℝ) + 1) * Cp * Cst := by
        have h1 := le_mul_of_one_le_left (by linarith only [hCp1]) (show (1 : ℝ) ≤ (CpE : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) CpE])
        exact le_trans h1 (le_mul_of_one_le_right (by positivity) hCst1)
      have hU_1 : U ≤ ((CpE : ℝ) + 1) * Cp * Cst * U := le_mul_of_one_le_left hU_nn hC_ge1
      have hCpE_U : ((CpE : ℝ) + 1) * l1 ≤ ((CpE : ℝ) + 1) * Cp * Cst * U := by
        have h1 := mul_le_mul_of_nonneg_right hCpE_le hl1_pos.le
        have h2 := mul_le_mul_of_nonneg_left (show l1 ≤ U by dsimp only [U]; linarith only [show 0 ≤ (iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 by positivity]) (show 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst by positivity)
        linarith only [h1, h2]
      have hCp_U : Cp * ((iv.1 : ℝ) * l2 / l1 + l1) ≤ ((CpE : ℝ) + 1) * Cp * Cst * U := by
        have h1 := mul_le_mul_of_nonneg_right hCp_le (show 0 ≤ (iv.1 : ℝ) * l2 / l1 + l1 by positivity)
        have h2 := mul_le_mul_of_nonneg_left (show (iv.1 : ℝ) * l2 / l1 + l1 ≤ U by dsimp only [U]; linarith only [show 0 ≤ (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 by positivity]) (show 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst by positivity)
        linarith only [h1, h2]
      have hCU_nn : 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst * U := by positivity
      have h1U : (1 : ℝ) ≤ U := by dsimp only [U]; linarith only [c.hl1, show 0 ≤ (iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 by positivity]
      have h_iv2 : (iv.2 : ℝ) * l2 ^ 2 / l1 ≤ U := by dsimp only [U]; linarith only [show 0 ≤ (iv.1 : ℝ) * l2 / l1 + (N : ℝ) / l1 ^ 90 + l1 by positivity]
      have h_N90 : (N : ℝ) / l1 ^ 90 ≤ U := by dsimp only [U]; linarith only [show 0 ≤ (iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + l1 by positivity]
      have h_l1 : l1 ≤ U := by dsimp only [U]; linarith only [show 0 ≤ (iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 by positivity]
      linarith only [hexpR, hPL, hF_enc, hPiL, hOdd, hXLW, hT_enc, hU_1, hCpE_U, hCp_U, hCU_nn, h1U, h_iv2, h_N90, h_l1,
        show 4 * ((CpE : ℝ) + 1) * l1 = 4 * (((CpE : ℝ) + 1) * l1) by ring,
        show 200 * Cp * ((iv.1 : ℝ) * l2 / l1 + l1) = 200 * (Cp * ((iv.1 : ℝ) * l2 / l1 + l1)) by ring,
        show ((CpE : ℝ) + 1) * Cp * Cst * (10 ^ 9 * U) = 10 ^ 9 * (((CpE : ℝ) + 1) * Cp * Cst * U) by ring]
    -- 1. Sum `hIvPt` over `thm2AllIntervals p`
    have hIvSum : ((((thm2AllIntervals p).map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum : ℕ) : ℝ) ≤
        ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 12 * ((N : ℝ) * l2 ^ 2 / l1) := by
      have hgen : ∀ (ivs : List (ℕ × ℕ)),
          (∀ iv ∈ ivs, ((thm2IvInEnc (thm2IvInOf N iv)).length : ℝ) + 1 ≤
            ((CpE : ℝ) + 1) * Cp * Cst * (10 ^ 9 * ((iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1))) →
          (((ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum : ℕ) : ℝ) ≤
            ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 9 *
              ((((ivs.map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 +
               (((ivs.map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 +
               (ivs.length : ℝ) * ((N : ℝ) / l1 ^ 90 + l1)) := by
        intro ivs; induction ivs with
        | nil => intro _; simp
        | cons iv rest ih =>
          intro h
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := h iv List.mem_cons_self
          have h2 := ih fun x hx => h x (List.mem_cons_of_mem iv hx)
          have hle1 : (iv.1 : ℝ) * l2 / l1 ≤ ((iv.1 : ℝ) + (iv.2 : ℝ)) * l2 / l1 := by
            have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show (iv.1 : ℝ) ≤ (iv.1 : ℝ) + (iv.2 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) iv.2]) hl2_pos.le) hl1_pos.le
            linarith only [this, show ((iv.1 : ℝ) + (iv.2 : ℝ)) * l2 / l1 = ((iv.1 : ℝ) + (iv.2 : ℝ)) * l2 / l1 by rfl]
          have h1' : ((thm2IvInEnc (thm2IvInOf N iv)).length : ℝ) + 1 ≤
              ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 9 *
                (((iv.1 : ℝ) + (iv.2 : ℝ)) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1) := by
            have hcoef : 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 9 := by have := hCp1; positivity
            have hm := mul_le_mul_of_nonneg_left hle1 hcoef
            linarith only [h1, hm,
              show ((CpE : ℝ) + 1) * Cp * Cst * (10 ^ 9 * ((iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1)) =
                ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 9 * ((iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1) by ring]
          exact le_trans (add_le_add h1' h2) (le_of_eq (by ring))
      have hs1 := hgen (thm2AllIntervals p) hIvPt
      have hA : ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 ≤ 6 * ((N : ℝ) * l2 ^ 2 / l1) := by
        have hm := mul_le_mul_of_nonneg_right hall.2.2.1 (div_nonneg hl2_pos.le hl1_pos.le)
        linarith only [hm,
          show ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * (l2 / l1) = ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 by ring,
          show 6 * (N : ℝ) * l2 * (l2 / l1) = 6 * ((N : ℝ) * l2 ^ 2 / l1) by ring]
      have hB : ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 ≤ 2 * ((N : ℝ) * l2 ^ 2 / l1) := by
        have hm := mul_le_mul_of_nonneg_right hall.2.1 (div_nonneg (sq_nonneg l2) hl1_pos.le)
        linarith only [hm,
          show ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * (l2 ^ 2 / l1) = ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 by ring,
          show 2 * (N : ℝ) * (l2 ^ 2 / l1) = 2 * ((N : ℝ) * l2 ^ 2 / l1) by ring]
      have hC : ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 90 + l1) ≤ 12 * ((N : ℝ) * l2 ^ 2 / l1) := by
        have h1 := mul_le_mul_of_nonneg_right hall.1 (show 0 ≤ (N : ℝ) / l1 ^ 90 + l1 by positivity)
        have h90 : 6 * l1 * ((N : ℝ) / l1 ^ 90) ≤ 6 * ((N : ℝ) * l2 ^ 2 / l1) := by
          have ha : 6 * l1 * ((N : ℝ) / l1 ^ 90) = 6 * ((N : ℝ) / l1 ^ 89) := by field_simp [hl1_pos.ne']
          have hb : (N : ℝ) / l1 ^ 89 ≤ (N : ℝ) / l1 := div_le_div_of_nonneg_left hN_pos.le hl1_pos (le_self_pow₀ (by linarith only [c.hl1]) (by decide))
          have hc : (N : ℝ) / l1 ≤ (N : ℝ) * l2 ^ 2 / l1 := by
            have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) : (1 : ℝ) ≤ l2 ^ 2)
            linarith only [this, show (N : ℝ) / l1 * l2 ^ 2 = (N : ℝ) * l2 ^ 2 / l1 by ring]
          linarith only [ha, hb, hc]
        have hl2_S : 6 * l1 ^ 2 ≤ 6 * ((N : ℝ) * l2 ^ 2 / l1) := by
          have ha : l1 ^ 3 ≤ (N : ℝ) := by
            have h3 : l1 ^ 3 ≤ l1 ^ 150 := pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide)
            have h4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            linarith only [h3, c.h150, h4]
          have hb : l1 ^ 2 ≤ (N : ℝ) / l1 := by rw [le_div_iff₀ hl1_pos]; linarith only [ha, show l1 ^ 2 * l1 = l1 ^ 3 by ring]
          have hc : (N : ℝ) / l1 ≤ (N : ℝ) * l2 ^ 2 / l1 := by
            have := le_mul_of_one_le_right (div_nonneg hN_pos.le hl1_pos.le) (one_le_pow₀ (show (1 : ℝ) ≤ l2 by linarith only [c.hl2]) : (1 : ℝ) ≤ l2 ^ 2)
            linarith only [this, show (N : ℝ) / l1 * l2 ^ 2 = (N : ℝ) * l2 ^ 2 / l1 by ring]
          linarith only [hb, hc]
        linarith only [h1, h90, hl2_S, show 6 * l1 * ((N : ℝ) / l1 ^ 90 + l1) = 6 * l1 * ((N : ℝ) / l1 ^ 90) + 6 * l1 ^ 2 by ring]
      have hcoef_nn : 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 9 := by have := hCp1; positivity
      have htot := mul_le_mul_of_nonneg_left (show ((((thm2AllIntervals p).map fun iv => iv.1 + iv.2).sum : ℕ) : ℝ) * l2 / l1 +
          ((((thm2AllIntervals p).map Prod.snd).sum : ℕ) : ℝ) * l2 ^ 2 / l1 +
          ((thm2AllIntervals p).length : ℝ) * ((N : ℝ) / l1 ^ 90 + l1) ≤ 20 * ((N : ℝ) * l2 ^ 2 / l1) by
        linarith only [hA, hB, hC]) hcoef_nn
      have hnn : 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst * ((N : ℝ) * l2 ^ 2 / l1) := by have := hCp1; positivity
      linarith only [hs1, htot, hnn,
        show ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 9 * (20 * ((N : ℝ) * l2 ^ 2 / l1)) = 20 * 10 ^ 9 * (((CpE : ℝ) + 1) * Cp * Cst * ((N : ℝ) * l2 ^ 2 / l1)) by ring,
        show ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 12 * ((N : ℝ) * l2 ^ 2 / l1) = 10 ^ 12 * (((CpE : ℝ) + 1) * Cp * Cst * ((N : ℝ) * l2 ^ 2 / l1)) by ring]
    -- 2. Max `hIvPt` over `thm2AllIntervals p`
    have hIvMax : ((((thm2AllIntervals p).map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).foldl max 0 : ℕ) : ℝ) ≤
        ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 11 * ((N : ℝ) * l2 / l1) := by
      have hfold : ∀ (a : ℕ) (xs : List ℕ) (B : ℝ), (a : ℝ) ≤ B → (∀ x ∈ xs, (x : ℝ) ≤ B) → ((xs.foldl max a : ℕ) : ℝ) ≤ B := by
        intro a xs B; induction xs generalizing a with
        | nil => intro ha _; exact ha
        | cons y ys ih => intro ha hall'; exact ih (max a y) (by rw [Nat.cast_max]; exact max_le ha (hall' y List.mem_cons_self)) (fun z hz => hall' z (List.mem_cons_of_mem y hz))
      refine hfold 0 _ _ (by rw [Nat.cast_zero]; have := hCp1; positivity) fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨iv, hiv, rfl⟩
      have h1 := hIvPt iv hiv
      have hall_iv := hall.2.2.2 iv hiv
      have hX_S : (iv.1 : ℝ) * l2 / l1 ≤ 2 * ((N : ℝ) * l2 / l1) := by
        have hXR : (iv.1 : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast (show iv.1 ≤ p.n by dsimp only [p] at *; omega)) c.hn_hi
        have hm := mul_le_mul_of_nonneg_right hXR (div_nonneg hl2_pos.le hl1_pos.le)
        linarith only [hm, show (iv.1 : ℝ) * (l2 / l1) = (iv.1 : ℝ) * l2 / l1 by ring, show 2 * (N : ℝ) * (l2 / l1) = 2 * ((N : ℝ) * l2 / l1) by ring]
      have hL_S : (iv.2 : ℝ) * l2 ^ 2 / l1 ≤ 4 * ((N : ℝ) * l2 / l1) := by
        have hLR : (iv.2 : ℝ) ≤ 4 * (N : ℝ) / l2 := le_trans (by exact_mod_cast hall_iv.2.2.2.2.2.2.2.2.2.2.1) c.hL1_hi
        have hm := mul_le_mul_of_nonneg_right hLR (div_nonneg (sq_nonneg l2) hl1_pos.le)
        have hrew : 4 * (N : ℝ) / l2 * (l2 ^ 2 / l1) = 4 * ((N : ℝ) * l2 / l1) := by field_simp [hl2_pos.ne', hl1_pos.ne']
        linarith only [hm, hrew, show (iv.2 : ℝ) * (l2 ^ 2 / l1) = (iv.2 : ℝ) * l2 ^ 2 / l1 by ring]
      have h90_S : (N : ℝ) / l1 ^ 90 ≤ (N : ℝ) * l2 / l1 :=
        le_trans (div_le_div_of_nonneg_left hN_pos.le (sq_nonneg l1 |>.lt_of_ne' (pow_ne_zero 2 hl1_pos.ne'))
          (pow_le_pow_right₀ (by linarith only [c.hl1]) (by decide))) hNl2_S
      have hU_S : (iv.1 : ℝ) * l2 / l1 + (iv.2 : ℝ) * l2 ^ 2 / l1 + (N : ℝ) / l1 ^ 90 + l1 ≤ 8 * ((N : ℝ) * l2 / l1) := by
        linarith only [hX_S, hL_S, h90_S, hl1_S]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU_S (by norm_num : (0 : ℝ) ≤ 10 ^ 9))
        (show 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst by have := hCp1; positivity)
      have hnn : 0 ≤ ((CpE : ℝ) + 1) * Cp * Cst * ((N : ℝ) * l2 / l1) := by have := hCp1; positivity
      push_cast at h1 ⊢
      linarith only [h1, hm, hnn,
        show ((CpE : ℝ) + 1) * Cp * Cst * (10 ^ 9 * (8 * ((N : ℝ) * l2 / l1))) = 8 * 10 ^ 9 * (((CpE : ℝ) + 1) * Cp * Cst * ((N : ℝ) * l2 / l1)) by ring,
        show ((CpE : ℝ) + 1) * Cp * Cst * 10 ^ 11 * ((N : ℝ) * l2 / l1) = 10 ^ 11 * (((CpE : ℝ) + 1) * Cp * Cst * ((N : ℝ) * l2 / l1)) by ring]
    -- 3 & 4. Segment state lengths `(st0.1, thm2OddPrimeState ((k + 1) * p.L1))` for `k < p.R1`
    have hSegPt : ∀ k < p.R1,
        ((thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length : ℝ) ≤
          Cp * Cst * 20000 * ((N : ℝ) * l2 / l1) := by
      intro k hk
      have hX_ge : thm2SmallCutoffN0 p ≤ (k + 1) * p.L1 := by
        have h1 : p.L1 ≤ (k + 1) * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos k)
        omega
      have hX_le : (k + 1) * p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
      have hOdd := hOddL ((k + 1) * p.L1) (le_trans hsqrt_le_n0 (by exact_mod_cast hX_ge)) hX_le
      have hOdd_S : ((pairBitEnc natEnc (listBitEnc natEnc) (thm2OddPrimeState ((k + 1) * p.L1))).length : ℝ) ≤
          15000 * (Cp * ((N : ℝ) * l2 / l1)) := by
        have hXR : (((k + 1) * p.L1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := le_trans (by exact_mod_cast hX_le) c.hn_hi
        have hX_S : (((k + 1) * p.L1 : ℕ) : ℝ) * l2 / l1 ≤ 2 * ((N : ℝ) * l2 / l1) := by
          have hm := mul_le_mul_of_nonneg_right hXR (div_nonneg hl2_pos.le hl1_pos.le)
          linarith only [hm, show (((k + 1) * p.L1 : ℕ) : ℝ) * (l2 / l1) = (((k + 1) * p.L1 : ℕ) : ℝ) * l2 / l1 by ring,
            show 2 * (N : ℝ) * (l2 / l1) = 2 * ((N : ℝ) * l2 / l1) by ring]
        have h1 : 200 * Cp * ((((k + 1) * p.L1 : ℕ) : ℝ) * l2 / l1 + l1) ≤ 600 * (Cp * ((N : ℝ) * l2 / l1)) := by
          have hm := mul_le_mul_of_nonneg_left (show (((k + 1) * p.L1 : ℕ) : ℝ) * l2 / l1 + l1 ≤ 3 * ((N : ℝ) * l2 / l1) by linarith only [hX_S, hl1_S])
            (show 0 ≤ 200 * Cp by linarith only [hCp1])
          linarith only [hm, show 200 * Cp * (3 * ((N : ℝ) * l2 / l1)) = 600 * (Cp * ((N : ℝ) * l2 / l1)) by ring]
        have h2 : l1 ≤ Cp * ((N : ℝ) * l2 / l1) := le_trans hl1_S (le_mul_of_one_le_left (by positivity) hCp1)
        have hnn : 0 ≤ Cp * ((N : ℝ) * l2 / l1) := by have := hCp1; positivity
        linarith only [hOdd, h1, h2, hnn]
      dsimp only [thm2SegStateEnc]; rw [pairBitEnc_length]; push_cast
      have h1_S : (1 : ℝ) ≤ Cp * Cst * ((N : ℝ) * l2 / l1) :=
        le_trans (le_trans (by linarith only [c.hl1]) hl1_S) (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hCp1 hCst1))
      have hCfg_S : Cst * ((N : ℝ) / l1 ^ 2) ≤ Cp * Cst * ((N : ℝ) * l2 / l1) := by
        have h1 := mul_le_mul_of_nonneg_left hNl2_S (by linarith only [hCst1])
        have h2 := le_mul_of_one_le_left (show 0 ≤ Cst * ((N : ℝ) * l2 / l1) by positivity) hCp1
        linarith only [h1, h2, show Cp * (Cst * ((N : ℝ) * l2 / l1)) = Cp * Cst * ((N : ℝ) * l2 / l1) by ring]
      have hCp_Cst : Cp * ((N : ℝ) * l2 / l1) ≤ Cp * Cst * ((N : ℝ) * l2 / l1) := by
        have := le_mul_of_one_le_right (show 0 ≤ Cp * ((N : ℝ) * l2 / l1) by have := hCp1; positivity) hCst1
        linarith only [this, show Cp * ((N : ℝ) * l2 / l1) * Cst = Cp * Cst * ((N : ℝ) * l2 / l1) by ring]
      have hnn : 0 ≤ Cp * Cst * ((N : ℝ) * l2 / l1) := by have := hCp1; positivity
      linarith only [hCfgL, hOdd_S, h1_S, hCfg_S, hCp_Cst, hnn,
        show Cp * Cst * 20000 * ((N : ℝ) * l2 / l1) = 20000 * (Cp * Cst * ((N : ℝ) * l2 / l1)) by ring]
    have hRangeSum : ∀ (f : ℕ → ℕ) (B : ℝ), 0 ≤ B → (∀ k < p.R1, (f k : ℝ) ≤ B) →
        ((((List.range p.R1).map f).sum : ℕ) : ℝ) ≤ 2 * l2 * B := by
      intro f B hB hf
      have hgen : ∀ (n : ℕ), (∀ k < n, (f k : ℝ) ≤ B) → ((((List.range n).map f).sum : ℕ) : ℝ) ≤ (n : ℝ) * B := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro h; rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.cast_add, Nat.cast_succ]
          have h1 := ih fun k hk => h k (by omega)
          have h2 := h n (Nat.lt_succ_self n)
          linarith only [h1, h2, show ((n : ℝ) + 1) * B = (n : ℝ) * B + B by ring]
      exact le_trans (hgen p.R1 hf) (mul_le_mul_of_nonneg_right c.hR1_hi hB)
    have hRangeMax : ∀ (f : ℕ → ℕ) (B : ℝ), 0 ≤ B → (∀ k < p.R1, (f k : ℝ) ≤ B) →
        ((((List.range p.R1).map f).foldl max 0 : ℕ) : ℝ) ≤ B := by
      intro f B hB hf
      have hfold : ∀ (a : ℕ) (xs : List ℕ), (a : ℝ) ≤ B → (∀ x ∈ xs, (x : ℝ) ≤ B) → ((xs.foldl max a : ℕ) : ℝ) ≤ B := by
        intro a xs; induction xs generalizing a with
        | nil => intro ha _; exact ha
        | cons y ys ih => intro ha hall'; exact ih (max a y) (by rw [Nat.cast_max]; exact max_le ha (hall' y List.mem_cons_self)) (fun z hz => hall' z (List.mem_cons_of_mem y hz))
      refine hfold 0 _ (by rw [Nat.cast_zero]; exact hB) fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact hf k (List.mem_range.mp hk)
    have hSegSum := hRangeSum (fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length)
      (Cp * Cst * 20000 * ((N : ℝ) * l2 / l1)) (by have := hCp1; positivity) hSegPt
    have hSegMax := hRangeMax (fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length)
      (Cp * Cst * 20000 * ((N : ℝ) * l2 / l1)) (by have := hCp1; positivity) hSegPt
    have hOutSum := hRangeSum (fun s => (evalIntervalOutEnc (thm2SegOut N s)).length)
      (10 ^ 9 * ((N : ℝ) * l2 / l1)) (by positivity) hSegOutL
    have hOutMax := hRangeMax (fun s => (evalIntervalOutEnc (thm2SegOut N s)).length)
      (10 ^ 9 * ((N : ℝ) * l2 / l1)) (by positivity) hSegOutL
    have hnnS : 0 ≤ Cp * Cst * ((N : ℝ) * l2 / l1) := by have := hCp1; positivity
    have hnnT : 0 ≤ Cp * Cst * ((N : ℝ) * l2 ^ 2 / l1) := by have := hCp1; positivity
    have hnnN : 0 ≤ (N : ℝ) * l2 / l1 := by positivity
    have hnnNT : 0 ≤ (N : ℝ) * l2 ^ 2 / l1 := by positivity
    refine ⟨hIvSum, hIvMax, ?_, ?_, ?_, ?_⟩
    · linarith only [hSegSum, hnnT,
        show 2 * l2 * (Cp * Cst * 20000 * ((N : ℝ) * l2 / l1)) = 40000 * (Cp * Cst * ((N : ℝ) * l2 ^ 2 / l1)) by ring,
        show Cp * Cst * 10 ^ 5 * ((N : ℝ) * l2 ^ 2 / l1) = 10 ^ 5 * (Cp * Cst * ((N : ℝ) * l2 ^ 2 / l1)) by ring]
    · linarith only [hSegMax, hnnS,
        show Cp * Cst * 20000 * ((N : ℝ) * l2 / l1) = 20000 * (Cp * Cst * ((N : ℝ) * l2 / l1)) by ring,
        show Cp * Cst * 10 ^ 5 * ((N : ℝ) * l2 / l1) = 10 ^ 5 * (Cp * Cst * ((N : ℝ) * l2 / l1)) by ring]
    · linarith only [hOutSum, hnnNT,
        show 2 * l2 * (10 ^ 9 * ((N : ℝ) * l2 / l1)) = 2 * 10 ^ 9 * ((N : ℝ) * l2 ^ 2 / l1) by ring]
    · linarith only [hOutMax, hnnN]
  have hLiftT : ∀ (f : ℕ → ℕ) (K : ℝ), 0 ≤ K →
      (∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ K * ((N : ℝ) * (log2 (N : ℝ)) ^ 2 / log1 (N : ℝ))) →
      ∀ ε : ℝ, 0 < ε → (fun N : ℕ => (f N : ℝ)) =O[atTop] thm2TimeTarget ε := by
    intro f K hK hf ε hε
    have hsub := isBigO_N_div_polyLog_gapTime (a := 2) (b := 1) (by norm_num) hε
    refine IsBigO.trans (IsBigO.of_bound K ?_) hsub
    filter_upwards [hf, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    rw [show (log2 (N : ℝ)) ^ (2 : ℝ) = (log2 (N : ℝ)) ^ 2 by norm_cast, Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h
  have hLiftS : ∀ (f : ℕ → ℕ) (K : ℝ), 0 ≤ K →
      (∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ K * ((N : ℝ) * log2 (N : ℝ) / log1 (N : ℝ))) →
      (fun N : ℕ => (f N : ℝ)) =O[atTop] thm2SpaceTarget := by
    intro f K hK hf
    refine IsBigO.of_bound K ?_
    filter_upwards [hf, eventually_ge_atTop 10, tendsto_natCast_log1.eventually (eventually_ge_atTop 2),
      tendsto_natCast_log2.eventually (eventually_ge_atTop 2)] with N h _ hl1 hl2
    dsimp only [thm2SpaceTarget]; rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact h
  exact ⟨hLiftT _ _ (by have := hCp1; positivity) (hEv.mono fun _ h => h.1),
    hLiftS _ _ (by have := hCp1; positivity) (hEv.mono fun _ h => h.2.1),
    hLiftT _ _ (by have := hCp1; positivity) (hEv.mono fun _ h => h.2.2.1),
    hLiftS _ _ (by have := hCp1; positivity) (hEv.mono fun _ h => h.2.2.2.1),
    hLiftT _ _ (by positivity) (hEv.mono fun _ h => h.2.2.2.2.1),
    hLiftS _ _ (by positivity) (hEv.mono fun _ h => h.2.2.2.2.2)⟩

/-! ## Section 5: End-to-End `tmTheorem2Gaps_time_isBigO` & `tmTheorem2Gaps_space_isBigO` -/

/-- Pure runtime trace identities on `N ≥ thm2ThresholdN0`: connects the exact intermediate
states of `tmThm2RunS0` and the segment fold in `tmTheorem2Gaps` to `thm2OddPrimeState` and
`thm2IvInOf`! -/
private lemma thm2_runtime_fold_states {N : ℕ} (hN : thm2ThresholdN0 ≤ N) :
    let p := computeSieveParams N
    let n0 := thm2SmallCutoffN0 p
    let st0 := thm2InitSegStateFn N
    let st1 := thm2RunS0Fn st0
    let es := thm2S0Epochs n0 p.L1
    let slices := sliceS0TapeFn (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1))
    let iv0 : Thm2IvState := ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), st0.2)
    slices = es.map (fun ab => ((ab.1, ab.2 - ab.1), thm2T_for N ab.1 (ab.2 - ab.1))) ∧
    (∀ k ≤ es.length,
      (slices.take k).foldl (fun a b => thm2StepIntervalFn (a, b)) iv0 =
        ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)),
          thm2OddPrimeState (if h : k < es.length then es[k].1 else p.L1))) ∧
    (∀ k ≤ p.R1 - 1,
      ((List.range (p.R1 - 1)).take k).foldl (fun a b => thm2StepSegmentFn (a, b)) st1 =
        (st0.1, thm2OddPrimeState ((k + 1) * p.L1))) := by
  intro p n0 st0 st1 es slices iv0
  have hB := thm2ThresholdN0_spec hN
  rcases thm2ThresholdN0_guard_facts hN with
    ⟨_, _, hW1_pos, hW2_2, hW3_pos, hR1_pos, _, _, hB1_pos, hL1_2, _, hn_eq, hn0_ge3, hn0_lt_L1, hdvdL1⟩
  change 1 ≤ p.W1 at hW1_pos; change 2 ≤ p.W2 at hW2_2; change 1 ≤ p.W3 at hW3_pos
  change 1 ≤ p.R1 at hR1_pos; change 1 ≤ p.B1 at hB1_pos; change 2 ≤ p.L1 at hL1_2
  change p.n = p.R1 * p.L1 at hn_eq; change 3 ≤ n0 at hn0_ge3
  change n0 < p.L1 at hn0_lt_L1; change 2 * p.B2 * p.W3 ∣ p.L1 at hdvdL1
  have hguard := hB.2.2.2.2.1
  have hW2_pos : 1 ≤ p.W2 := by omega
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
  have hW2_L1 : p.W2 ∣ p.L1 := dvd_trans hW2_W3 hW3_L1
  have hW3_n0 : p.W3 ∣ n0 := by dsimp only [n0, thm2SmallCutoffN0]; simp [show p.W3 ≠ 0 by omega]
  have hW2_n0 : p.W2 ∣ n0 := dvd_trans hW2_W3 hW3_n0
  have hW2_le_n0 : p.W2 ≤ n0 := le_trans (Nat.le_of_dvd hW3_pos hW2_W3) (by
    dsimp only [n0, thm2SmallCutoffN0]; simp only [show p.W3 ≠ 0 by omega, ↓reduceIte]
    exact Nat.le_mul_of_pos_left p.W3 (Nat.div_pos (by omega) hW3_pos))
  have hL1_le_n : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
  have hEs := thm2S0EpochsRev_spec (by omega : 1 ≤ n0) hn0_lt_L1 hW3_n0 hW3_L1
  have hPrec0 := thm2FastGuard_implies_evalPrec N hguard 0 hR1_pos
  have hhp0 : ∀ m < 0 * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m :=
    fun m hm => genHigherPowerTriples_count (by omega)
  have hSeg0 := tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
    0 p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec0 hhp0
  have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1_W2
  have hc_pos : 1 ≤ (p.W2 / p.W1) * p.B1 := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hW2_pos hW1_W2) hW1_pos) hB1_pos
  have hT0_m : (thm2SegOut N 0).1.length = (p.L1 / p.W2) * ((p.W2 / p.W1) * p.B1) := by
    have hdiv : p.L1 / p.W1 = (p.L1 / p.W2) * (p.W2 / p.W1) := by
      have h1 : p.L1 = (p.L1 / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2_L1]
      conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
    have hSeg0_len : (thm2SegOut N 0).1.length = (p.L1 / p.W1) * p.B1 := hSeg0.2.1
    rw [hSeg0_len, hdiv]; ring
  have hcl := chunkLinear_drop_take_flatten hc_pos hT0_m
  have hPeel := (s0PeelScan_spec hW2_pos hW2_le_n0 hn0_lt_L1 hW2_n0 hW2_L1 hcl.1).1
  have hSlEq : slices = es.map (fun ab => ((ab.1, ab.2 - ab.1), thm2T_for N ab.1 (ab.2 - ab.1))) := by
    dsimp only [slices, sliceS0TapeFn]; rw [hPeel]
    refine List.map_congr_left fun ab hab => ?_
    have hp := hEs.2.2.1 ab (List.mem_reverse.mp hab)
    have hlt : ab.1 < p.L1 := by omega
    dsimp only [thm2T_for]; simp [show ab.1 < (computeSieveParams N).L1 from hlt]; rfl
  -- Contiguity of `es` from `hEs.2.2.2.1`
  have hContig : ∀ (ls : List (ℕ × ℕ)) (lo hi : ℕ),
      (∀ ab ∈ ls, lo ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ hi) →
      (ls.map fun ab => List.range' ab.1 (ab.2 - ab.1)).flatten = List.range' lo (hi - lo) →
      lo < hi →
      (∀ k < ls.length, (ls.getD k (0, 0)).1 = if k = 0 then lo else (ls.getD (k - 1) (0, 0)).2) ∧
      (ls ≠ [] → (ls.getLastD (0, 0)).2 = hi) := by
    intro ls; induction ls with
    | nil => intro lo hi _ hfl hlt; simp at hfl; omega
    | cons ab rest ih =>
      intro lo hi hall hfl hlt
      have hab := hall ab List.mem_cons_self
      have hne_ab : List.range' ab.1 (ab.2 - ab.1) ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      have hne_lo : List.range' lo (hi - lo) ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      simp only [List.map_cons, List.flatten_cons] at hfl
      have hab1 : ab.1 = lo := by
        have hhd := congrArg List.head? hfl; rw [List.head?_append_of_ne_nil _ hne_ab] at hhd
        have h1 : (List.range' ab.1 (ab.2 - ab.1)).head? = some ab.1 := by cases h : ab.2 - ab.1 with | zero => omega | succ _ => simp [List.range'_succ]
        have h2 : (List.range' lo (hi - lo)).head? = some lo := by cases h : hi - lo with | zero => omega | succ _ => simp [List.range'_succ]
        rw [h1, h2] at hhd; exact Option.some.inj hhd
      have hsplit : List.range' lo (hi - lo) = List.range' ab.1 (ab.2 - ab.1) ++ List.range' ab.2 (hi - ab.2) := by
        rw [show hi - lo = (ab.2 - ab.1) + (hi - ab.2) by omega, ← hab1, ← List.range'_append]
        simp only [Nat.one_mul, show ab.1 + (ab.2 - ab.1) = ab.2 by omega]
      rw [hsplit] at hfl; have hrest_fl := List.append_cancel_left hfl
      cases rest with
      | nil =>
        simp only [List.map_nil, List.flatten_nil] at hrest_fl
        have hlen := congrArg List.length hrest_fl; simp at hlen
        refine ⟨fun k hk => by simp at hk; subst hk; simp [hab1], fun _ => by simp; omega⟩
      | cons cd rest' =>
        have hlt2 : ab.2 < hi := by
          by_contra hge; have heq : hi - ab.2 = 0 := by omega
          rw [heq, List.range'_zero] at hrest_fl
          have hcd := hall cd (List.mem_cons_of_mem ab List.mem_cons_self)
          have hne_cd : List.range' cd.1 (cd.2 - cd.1) ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
          simp only [List.map_cons, List.flatten_cons] at hrest_fl
          exact hne_cd (List.append_eq_nil_iff.mp hrest_fl).1
        have hhall2 : ∀ xy ∈ cd :: rest', ab.2 ≤ xy.1 ∧ xy.1 < xy.2 ∧ xy.2 ≤ hi := by
          intro xy hxy
          have hbase := hall xy (List.mem_cons_of_mem ab hxy)
          have hmem : xy.1 ∈ (List.map (fun ab => List.range' ab.1 (ab.2 - ab.1)) (cd :: rest')).flatten := by
            refine List.mem_flatten.mpr ⟨List.range' xy.1 (xy.2 - xy.1), List.mem_map.mpr ⟨xy, hxy, rfl⟩, ?_⟩
            rw [List.mem_range'_1]; omega
          rw [hrest_fl, List.mem_range'_1] at hmem; exact ⟨hmem.1, hbase.2.1, hbase.2.2⟩
        have hrec := ih ab.2 hi hhall2 hrest_fl hlt2
        refine ⟨fun k hk => ?_, fun _ => by
          have hgl : (ab :: cd :: rest').getLastD (0, 0) = (cd :: rest').getLastD (0, 0) := by cases rest' <;> rfl
          rw [hgl]; exact hrec.2 (List.cons_ne_nil cd rest')⟩
        cases k with
        | zero => simp [hab1]
        | succ m =>
          have hm : m < (cd :: rest').length := by simp at hk ⊢; omega
          have hr := hrec.1 m hm; simp only [List.getD_cons_succ, Nat.succ_sub_one]
          cases m with | zero => simpa using hr | succ j => simpa using hr
  have hes_c := hContig es n0 p.L1 (fun ab hab => let h := hEs.2.2.1 ab (List.mem_reverse.mp hab); ⟨h.1, h.2.1, h.2.2.1⟩) hEs.2.2.2.1 hn0_lt_L1
  have hes_ne : es ≠ [] := by dsimp only [es, thm2S0Epochs]; exact mt List.reverse_eq_nil_iff.mp hEs.2.1
  have hS0_ind : ∀ k ≤ es.length,
      (slices.take k).foldl (fun a b => thm2StepIntervalFn (a, b)) iv0 =
        ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)),
          thm2OddPrimeState (if h : k < es.length then es[k].1 else p.L1)) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [List.take_zero, List.foldl_nil]
      have h0lt : 0 < es.length := List.length_pos_iff.mpr hes_ne
      simp only [h0lt, ↓reduceDIte]
      have h0eq : es[0].1 = n0 := by
        have h1 := hes_c.1 0 h0lt; simp only [↓reduceIte] at h1
        rwa [List.getD_eq_getElem _ _ h0lt] at h1
      rw [h0eq]; dsimp only [iv0, st0, thm2InitSegStateFn]
      change ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2InitOddPrimesFn n0) = _
      rw [thm2InitOddPrimesFn_eq hn0_ge3]
    | succ k ih =>
      intro hk
      have hk_lt : k < es.length := by omega
      have htake : slices.take (k + 1) = slices.take k ++ [slices[k]'(by rw [hSlEq, List.length_map]; exact hk_lt)] :=
        List.take_succ_eq_append_getElem (by rw [hSlEq, List.length_map]; exact hk_lt)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [hk_lt, ↓reduceDIte]
      set ab := es[k]
      have hab_mem : ab ∈ es := List.getElem_mem hk_lt
      have hp := hEs.2.2.1 ab (List.mem_reverse.mp hab_mem)
      have hW2a : p.W2 ∣ ab.1 := dvd_trans hW2_W3 hp.2.2.2.2.1
      have hW2b : p.W2 ∣ ab.2 := dvd_trans hW2_W3 hp.2.2.2.2.2
      have hW2L : p.W2 ∣ (ab.2 - ab.1) := Nat.dvd_sub hW2b hW2a
      have hltL1 : ab.1 < p.L1 := by omega
      have hSlk : slices[k]'(by rw [hSlEq, List.length_map]; exact hk_lt) = ((ab.1, ab.2 - ab.1), thm2T_for N ab.1 (ab.2 - ab.1)) := by
        simp only [hSlEq, List.getElem_map]; rfl
      rw [hSlk]
      have hT_eq : thm2T_for N ab.1 (ab.2 - ab.1) =
          (((chunkLinear ((p.W2 / p.W1) * p.B1) (thm2SegOut N 0).1).drop (ab.1 / p.W2)).take ((ab.2 - ab.1) / p.W2)).flatten := by
        dsimp only [thm2T_for]; simp [show ab.1 < (computeSieveParams N).L1 from hltL1]; rfl
      have hab_sub : ab.1 / p.W2 + (ab.2 - ab.1) / p.W2 ≤ p.L1 / p.W2 := by
        have h1 : (ab.1 / p.W2 + (ab.2 - ab.1) / p.W2) * p.W2 = ab.2 := by rw [Nat.add_mul, Nat.div_mul_cancel hW2a, Nat.div_mul_cancel hW2L]; omega
        have h2 : ab.1 / p.W2 + (ab.2 - ab.1) / p.W2 = ab.2 / p.W2 := by
          conv_rhs => rw [← h1]
          rw [Nat.mul_div_cancel _ (by omega : 0 < p.W2)]
        rw [h2]; exact Nat.div_le_div_right hp.2.2.1
      have hT_len : (thm2T_for N ab.1 (ab.2 - ab.1)).length = ((ab.2 - ab.1) / p.W1) * p.B1 := by
        rw [hT_eq, hcl.2.2 (ab.1 / p.W2) ((ab.2 - ab.1) / p.W2) hab_sub, List.length_take, List.length_drop, hT0_m]
        have hdiv : (ab.2 - ab.1) / p.W1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) := by
          have h1 : ab.2 - ab.1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
          conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
        have hsub_mul : ab.1 / p.W2 * ((p.W2 / p.W1) * p.B1) + (ab.2 - ab.1) / p.W2 * ((p.W2 / p.W1) * p.B1) ≤
            p.L1 / p.W2 * ((p.W2 / p.W1) * p.B1) := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hab_sub
        rw [Nat.min_eq_left (by omega), hdiv]; ring
      have hT_cor : ∀ i < (ab.2 - ab.1) / p.W1, (ab.1 + i * p.W1) / p.W2 ∉ (thm2SegOut N 0).2 → ∀ t < p.B1,
          (thm2T_for N ab.1 (ab.2 - ab.1)).getD (i * p.B1 + t) false =
            syndromeBit p.W1 p.R2 p.irredF2 t (fun u => oddSquarePrimeIndicator (ab.1 + i * p.W1 + u)) := by
        intro i hi hnotF t ht; rw [hT_eq]
        have hlt_sub : i * p.B1 + t < ((ab.2 - ab.1) / p.W2) * ((p.W2 / p.W1) * p.B1) := by
          have h1 : i * p.B1 + t < ((ab.2 - ab.1) / p.W1) * p.B1 := by
            have h2 := Nat.mul_le_mul_right p.B1 (show i + 1 ≤ (ab.2 - ab.1) / p.W1 by omega)
            have h3 : (i + 1) * p.B1 = i * p.B1 + p.B1 := by ring
            omega
          have hdiv : (ab.2 - ab.1) / p.W1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) := by
            have h1' : ab.2 - ab.1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
            conv_lhs => rw [h1']; exact Nat.mul_div_cancel _ hW1_pos
          rw [hdiv, mul_assoc] at h1; exact h1
        rw [hcl.2.2 (ab.1 / p.W2) ((ab.2 - ab.1) / p.W2) hab_sub, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hlt_sub, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        set i0 := (ab.1 / p.W2) * (p.W2 / p.W1) + i
        have hidx_eq : (ab.1 / p.W2) * ((p.W2 / p.W1) * p.B1) + (i * p.B1 + t) = i0 * p.B1 + t := by dsimp only [i0]; ring
        have hpos_eq : 0 * p.L1 + i0 * p.W1 = ab.1 + i * p.W1 := by
          dsimp only [i0]; rw [zero_mul, zero_add, Nat.add_mul, mul_assoc, hqW1, Nat.div_mul_cancel hW2a]
        have hi0_lt : i0 < p.L1 / p.W1 := by
          have hdiv : p.L1 / p.W1 = (p.L1 / p.W2) * (p.W2 / p.W1) := by
            have h1 : p.L1 = (p.L1 / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2_L1]
            conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
          have hdiv2 : (ab.2 - ab.1) / p.W1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) := by
            have h1 : ab.2 - ab.1 = ((ab.2 - ab.1) / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
            conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1_pos
          rw [hdiv]; dsimp only [i0]; rw [hdiv2] at hi
          have h1 := Nat.mul_le_mul_right (p.W2 / p.W1) hab_sub; rw [Nat.add_mul] at h1; omega
        have hSeg0_get : ∀ j < p.L1 / p.W1, (0 * p.L1 + j * p.W1) / p.W2 ∉ (thm2SegOut N 0).2 → ∀ t' < p.B1,
            (thm2SegOut N 0).1.getD (j * p.B1 + t') false =
              syndromeBit p.W1 p.R2 p.irredF2 t' (fun u => oddSquarePrimeIndicator (0 * p.L1 + j * p.W1 + u)) := hSeg0.2.2
        rw [hidx_eq, hSeg0_get i0 hi0_lt (by rw [hpos_eq]; exact hnotF) t ht]; simp only [hpos_eq]
      have hStep := thm2StepIntervalFn_preserves_state hN (X := ab.1) (L := ab.2 - ab.1)
        (F := (thm2SegOut N 0).2) (T_iv := thm2T_for N ab.1 (ab.2 - ab.1))
        (by omega) (by omega) (show ab.1 + (ab.2 - ab.1) ≤ p.n by omega) hW2a hW2L hSeg0.1 hT_len hT_cor
      rw [show ab.1 + (ab.2 - ab.1) = ab.2 by omega] at hStep
      have hNext : (if h : k + 1 < es.length then es[k + 1].1 else p.L1) = ab.2 := by
        split_ifs with hlt
        · have h1 := hes_c.1 (k + 1) hlt; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
          rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hk_lt] at h1; exact h1
        · have hklast : k = es.length - 1 := by omega
          have hgl : es.getLastD (0, 0) = es[k] := by
            have haux : ∀ (xs : List (ℕ × ℕ)) (h : xs ≠ []),
                xs.getLastD (0, 0) = xs[xs.length - 1]'(by have := List.length_pos_iff.mpr h; omega) := by
              intro xs; induction xs with
              | nil => intro h; exact absurd rfl h
              | cons a as ih =>
                intro _
                cases as with
                | nil => rfl
                | cons b bs =>
                  have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
                  have heq : (a :: b :: bs).getLastD (0, 0) = (b :: bs).getLastD (0, 0) := by cases bs <;> rfl
                  rw [heq, ih hne']; simp
            rw [haux es hes_ne]; congr 1; exact hklast.symm
          have h2 := hes_c.2 hes_ne
          rw [← h2, hgl]
      rw [hNext]; exact hStep
  have hSeg_ind : ∀ k ≤ p.R1 - 1,
      ((List.range (p.R1 - 1)).take k).foldl (fun a b => thm2StepSegmentFn (a, b)) st1 =
        (st0.1, thm2OddPrimeState ((k + 1) * p.L1)) := by
    intro k; induction k with
    | zero => intro _; simp only [List.take_zero, List.foldl_nil, zero_add, one_mul]; exact thm2RunS0Fn_correct hN
    | succ k ih =>
      intro hk
      have hk_lt : k < (List.range (p.R1 - 1)).length := by rw [List.length_range]; omega
      have htake : (List.range (p.R1 - 1)).take (k + 1) = (List.range (p.R1 - 1)).take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem hk_lt, List.getElem_range]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      set s := k + 1
      have hs_lt : s < p.R1 := by omega
      have hPrec := thm2FastGuard_implies_evalPrec N hguard s hs_lt
      have hhp : ∀ m < s * p.L1 + p.L1, (genHigherPowerTriples p.n).count m = higherPowerCount m := fun m hm => by
        have h1 : s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
        have h2 : (s + 1) * p.L1 ≤ p.R1 * p.L1 := Nat.mul_le_mul_right p.L1 (by omega)
        exact genHigherPowerTriples_count (by omega)
      have hSeg := tmEvalCompressedSegment_correct (thm2OuterConvParams p) (thm2NearConvParams p)
        s p.L1 (thm2NearE p) (thm2NearL2 p) p.n _ _ _ (genHigherPowerTriples p.n) hPrec hhp
      have hL1_le_s : p.L1 ≤ s * p.L1 := Nat.le_mul_of_pos_left p.L1 (by dsimp only [s]; omega)
      have hX3 : 3 ≤ s * p.L1 := by omega
      have hXL9 : s * p.L1 + p.L1 ≤ 9 * (s * p.L1) := by omega
      have hXLn : s * p.L1 + p.L1 ≤ p.n := by
        have h1 : s * p.L1 + p.L1 = (s + 1) * p.L1 := by ring
        rw [h1, hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
      have hStep := thm2StepIntervalFn_preserves_state hN (X := s * p.L1) (L := p.L1)
        (F := (thm2SegOut N s).2) (T_iv := (thm2SegOut N s).1) hX3 hXL9 hXLn
        (dvd_mul_of_dvd_right hW2_L1 s) hW2_L1 hSeg.1 hSeg.2.1 hSeg.2.2
      rw [show s * p.L1 + p.L1 = (k + 1 + 1) * p.L1 by dsimp only [s]; ring] at hStep
      dsimp only [thm2StepSegmentFn]
      change (st0.1, (thm2StepIntervalFn (((p, ((thm2SegOut N s).2, thm2PiBnd_for N)), thm2OddPrimeState (s * p.L1)),
        ((s * p.L1, p.L1), (thm2SegOut N s).1))).2) = _
      change thm2StepIntervalFn (((p, ((thm2SegOut N s).2, thm2PiBnd_for N)), thm2OddPrimeState (s * p.L1)),
        ((s * p.L1, p.L1), (thm2SegOut N s).1)) = _ at hStep
      rw [hStep]
  exact ⟨hSlEq, hS0_ind, hSeg_ind⟩

/-- Flat per-interval bound on `tmThm2StepInterval M` on `thm2IvInOf N iv` in terms of the three
phase-6/7/8 oracles plus `(thm2IvInEnc (thm2IvInOf N iv)).length + 1`. -/
private lemma thm2_stepInterval_flat_le (M : MulSpec) :
    ∃ C : ℕ, ∀ (N : ℕ) (iv : ℕ × ℕ),
      let p := computeSieveParams N; let X := iv.1; let L := iv.2
      (thm2T_for N X L).length = (L / p.W1) * p.B1 →
      1 ≤ p.W1 → p.W1 ∣ L →
      let q := thm2IvInOf N iv
      let dIn : DecodeIntervalInput :=
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
          ((thm2T'_for N X L, thm2F_for N X L), (thm2PiBnd_for N, thm2Prev_for N X)))
      (tmThm2StepInterval M).timeOf q ≤
        C * ((tmEliminateOddSquares M).timeOf (X, (X + L, thm2P_for N X)) +
             tmXorGapStreamIntoTape.timeOf (thm2T_for N X L, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))),
               elimOddSquares X (X + L) (thm2P_for N X))) +
             (tmDecodeCertifyInterval M).timeOf dIn +
             ((thm2IvInEnc q).length + 1)) ∧
      (tmThm2StepInterval M).spaceOf q ≤
        C * ((tmEliminateOddSquares M).spaceOf (X, (X + L, thm2P_for N X)) +
             tmXorGapStreamIntoTape.spaceOf (thm2T_for N X L, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))),
               elimOddSquares X (X + L) (thm2P_for N X))) +
             (tmDecodeCertifyInterval M).spaceOf dIn +
             ((thm2IvInEnc q).length + 1)) := by
  obtain ⟨Civ, hCiv⟩ := tmThm2StepInterval_bounds M
  set C_el := maxPushCount (tmEliminateOddSquares M).tm + 1
  set C_dec := maxPushCount (tmDecodeCertifyInterval M).tm + 1
  refine ⟨1000 * Civ * (C_el + C_dec + 1), fun N iv hTlen hW1 hW1L => ?_⟩
  intro q dIn
  set p := computeSieveParams N; set X := iv.1; set L := iv.2
  set E := elimOddSquares X (X + L) (thm2P_for N X)
  set xIn : PointXorIn := (thm2T_for N X L, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), E))
  set T' := xorGapStreamIntoTapeFn xIn
  set dec := decodeCertifyInterval dIn
  have h0 := hCiv q
  have hL : (thm2IvInEnc q).length ≤ (thm2IvInEnc q).length + 1 := Nat.le_succ _
  set Lq := (thm2IvInEnc q).length + 1
  -- Extract component bit-length bounds from `Lq`
  have hStL : (thm2IvStateEnc q.1).length ≤ Lq := le_trans (pairBitEnc_fst_le _ _ q) hL
  have hItL : (thm2IvItemEnc q.2).length ≤ Lq := le_trans (pairBitEnc_snd_le _ _ q) hL
  have hCfgL : (pairBitEnc paramsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) q.1.1).length ≤ Lq :=
    le_trans (pairBitEnc_fst_le _ _ q.1) hStL
  have hPrPL : (pairBitEnc natEnc (listBitEnc natEnc) q.1.2).length ≤ Lq :=
    le_trans (pairBitEnc_snd_le _ _ q.1) hStL
  have hPL : (paramsEnc p).length ≤ Lq := le_trans (pairBitEnc_fst_le _ _ q.1.1) hCfgL
  have hFPiL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) q.1.1.2).length ≤ Lq :=
    le_trans (pairBitEnc_snd_le _ _ q.1.1) hCfgL
  have hFL : (listBitEnc natEnc (thm2F_for N X L)).length ≤ Lq := le_trans (pairBitEnc_fst_le _ _ q.1.1.2) hFPiL
  have hPiL : (listBitEnc natEnc (thm2PiBnd_for N)).length ≤ Lq := le_trans (pairBitEnc_snd_le _ _ q.1.1.2) hFPiL
  have hPrevL : (natEnc (thm2Prev_for N X)).length ≤ Lq := le_trans (pairBitEnc_fst_le _ _ q.1.2) hPrPL
  have hPoddL : (listBitEnc natEnc (thm2P_for N X)).length ≤ Lq := le_trans (pairBitEnc_snd_le _ _ q.1.2) hPrPL
  have hXLL : (nat2Enc (X, L)).length ≤ Lq := le_trans (pairBitEnc_fst_le _ _ q.2) hItL
  have hXL : (natEnc X).length ≤ Lq := le_trans (pairBitEnc_fst_le _ _ q.2.1) hXLL
  have hLL : (natEnc L).length ≤ Lq := le_trans (pairBitEnc_snd_le _ _ q.2.1) hXLL
  have hTL : (flatSyndromeTapeEnc (thm2T_for N X L)).length ≤ Lq := le_trans (pairBitEnc_snd_le _ _ q.2) hItL
  have hT'_len : T'.length = (thm2T_for N X L).length := by
    have hE_range : ∀ x ∈ gapDecode E, X ≤ x ∧ x < X + L := by
      intro x hx
      dsimp only [E] at hx
      rw [tmEliminateOddSquares_output_spec] at hx
      rcases mem_oddSquarePrimesIn.mp hx with ⟨_, _, _, _, _, _, hlo, hhi, _⟩
      exact ⟨hlo, hhi⟩
    rw [(tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2 hW1 hW1L (thm2T_for N X L) hTlen E hE_range).1, hTlen]
  have hT'L : (flatSyndromeTapeEnc T').length ≤ Lq := by
    have hflat : ∀ (bs : FlatSyndromeTape), (flatSyndromeTapeEnc bs).length = 4 * bs.length := fun bs => by
      dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_length]
      induction bs with
      | nil => simp
      | cons b _ ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
        have hb1 : (boolBitEnc b).length = 1 := by cases b <;> rfl
        omega
    rw [hflat T', hT'_len, ← hflat (thm2T_for N X L)]; exact hTL
  -- Field lengths of `p` are all `≤ (paramsEnc p).length ≤ Lq`
  have hFieldL : (natEnc p.W1).length ≤ Lq ∧ (natEnc p.W2).length ≤ Lq ∧
      (natEnc p.R2).length ≤ Lq ∧ (natEnc p.R3).length ≤ Lq ∧
      (natEnc p.irredF2).length ≤ Lq ∧ (natEnc p.n).length ≤ Lq := by
    have hpa : (paramsEnc p).length = (paramsTupleEnc (paramsToTuple p)).length := rfl
    simp only [paramsTupleEnc, paramsToTuple, TapeSubroutines.nat4Enc, nat2Enc, pairBitEnc_length] at hpa
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- Bound `|elimIn|` and `|dIn|` by `O(Lq)`
  have hElimInL : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc natEnc)) (X, (X + L, thm2P_for N X))).length ≤ 12 * Lq := by
    have hadd := natEnc_length_add_le X L
    have hLq1 : 1 ≤ Lq := by dsimp only [Lq]; omega
    rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  have hdInL : (decodeIntervalInputEnc dIn).length ≤ 200 * Lq := by
    have hT'L' : (listBitEnc boolBitEnc (thm2T'_for N X L)).length ≤ Lq := hT'L
    dsimp only [decodeIntervalInputEnc, decodeCfgEnc, dIn, nat2Enc]
    repeat rw [pairBitEnc_length]
    dsimp only [p, X, L] at hFieldL hXL hLL hFL hPiL hPrevL hT'L' ⊢
    rcases hFieldL with ⟨h1, h2, h3, h4, h5, h6⟩
    have hLq1 : 1 ≤ Lq := by dsimp only [Lq]; omega
    omega
  -- Time & space output-length bounds on `E` and `dec`
  have hEL_t : (listBitEnc natEnc E).length ≤ 12 * Lq + (tmEliminateOddSquares M).timeOf (X, (X + L, thm2P_for N X)) * C_el := by
    have h1 : (listBitEnc natEnc E).length ≤
        (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc natEnc)) (X, (X + L, thm2P_for N X))).length +
          (tmEliminateOddSquares M).timeOf (X, (X + L, thm2P_for N X)) * maxPushCount (tmEliminateOddSquares M).tm :=
      tm2Spec_output_length_le_timeOf (tmEliminateOddSquares M) (X, (X + L, thm2P_for N X))
    have h2 : (tmEliminateOddSquares M).timeOf (X, (X + L, thm2P_for N X)) * maxPushCount (tmEliminateOddSquares M).tm ≤
        (tmEliminateOddSquares M).timeOf (X, (X + L, thm2P_for N X)) * C_el :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hEL_s : (listBitEnc natEnc E).length ≤ (tmEliminateOddSquares M).spaceOf (X, (X + L, thm2P_for N X)) :=
    tm2Spec_output_length_le_spaceOf (tmEliminateOddSquares M) (X, (X + L, thm2P_for N X))
  have hDecL_t : (pairBitEnc natEnc (listBitEnc natEnc) dec).length ≤ 200 * Lq + (tmDecodeCertifyInterval M).timeOf dIn * C_dec := by
    have h1 := tm2Spec_output_length_le_timeOf (tmDecodeCertifyInterval M) dIn
    have h2 : (tmDecodeCertifyInterval M).timeOf dIn * maxPushCount (tmDecodeCertifyInterval M).tm ≤
        (tmDecodeCertifyInterval M).timeOf dIn * C_dec :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    dsimp only [dec] at h1 ⊢; omega
  have hDecL_s : (pairBitEnc natEnc (listBitEnc natEnc) dec).length ≤ (tmDecodeCertifyInterval M).spaceOf dIn :=
    tm2Spec_output_length_le_spaceOf (tmDecodeCertifyInterval M) dIn
  set TE := (tmEliminateOddSquares M).timeOf (X, (X + L, thm2P_for N X))
  set TX := tmXorGapStreamIntoTape.timeOf xIn
  set TD := (tmDecodeCertifyInterval M).timeOf dIn
  set SE := (tmEliminateOddSquares M).spaceOf (X, (X + L, thm2P_for N X))
  set SX := tmXorGapStreamIntoTape.spaceOf xIn
  set SD := (tmDecodeCertifyInterval M).spaceOf dIn
  refine ⟨?_, ?_⟩
  · have hsum : TE + TX + TD + ((thm2IvInEnc q).length + (listBitEnc natEnc E).length +
        (flatSyndromeTapeEnc T').length + (pairBitEnc natEnc (listBitEnc natEnc) dec).length + 1) ≤
        1000 * (C_el + C_dec + 1) * (TE + TX + TD + Lq) := by
      have h1 : TE * C_el ≤ (C_el + C_dec + 1) * (TE + TX + TD + Lq) := by
        rw [mul_comm]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : TD * C_dec ≤ (C_el + C_dec + 1) * (TE + TX + TD + Lq) := by
        rw [mul_comm]; exact Nat.mul_le_mul (by omega) (by omega)
      have h3 : TE + TX + TD + Lq ≤ (C_el + C_dec + 1) * (TE + TX + TD + Lq) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hr : 1000 * (C_el + C_dec + 1) * (TE + TX + TD + Lq) =
          1000 * ((C_el + C_dec + 1) * (TE + TX + TD + Lq)) := by ring
      dsimp only [Lq] at hEL_t hDecL_t hT'L h1 h2 h3 hr ⊢; linarith only [hEL_t, hDecL_t, hT'L, h1, h2, h3, hr]
    have hmul := Nat.mul_le_mul_left Civ hsum
    have hr : Civ * (1000 * (C_el + C_dec + 1) * (TE + TX + TD + Lq)) =
        1000 * Civ * (C_el + C_dec + 1) * (TE + TX + TD + Lq) := by ring
    exact le_trans h0.1 (le_trans hmul (le_of_eq hr))
  · have hsum : SE + SX + SD + ((thm2IvInEnc q).length + (listBitEnc natEnc E).length +
        (flatSyndromeTapeEnc T').length + (pairBitEnc natEnc (listBitEnc natEnc) dec).length + 1) ≤
        1000 * (C_el + C_dec + 1) * (SE + SX + SD + Lq) := by
      have h1 : SE + SX + SD + Lq ≤ (C_el + C_dec + 1) * (SE + SX + SD + Lq) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hr : 1000 * (C_el + C_dec + 1) * (SE + SX + SD + Lq) =
          1000 * ((C_el + C_dec + 1) * (SE + SX + SD + Lq)) := by ring
      dsimp only [Lq] at hEL_s hDecL_s hT'L h1 hr ⊢; linarith only [hEL_s, hDecL_s, hT'L, h1, hr]
    have hmul := Nat.mul_le_mul_left Civ hsum
    have hr : Civ * (1000 * (C_el + C_dec + 1) * (SE + SX + SD + Lq)) =
        1000 * Civ * (C_el + C_dec + 1) * (SE + SX + SD + Lq) := by ring
    exact le_trans h0.2 (le_trans hmul (le_of_eq hr))

set_option maxHeartbeats 1600000 in
/-- Pointwise deterministic upper bounds for `(tmTheorem2Gaps M).timeOf N` and `.spaceOf N` on
`N ≥ thm2ThresholdN0`, decomposed purely into the sums and maxima already proved `=O`! -/
private lemma tmTheorem2Gaps_time_space_decomposed (M : MulSpec) :
    ∃ C : ℕ, ∀ N : ℕ, thm2ThresholdN0 ≤ N →
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      let st0 := thm2InitSegStateFn N; let W := thm2WorkW p
      let cp := thm2OuterConvParams p; let cpNear := thm2NearConvParams p
      let hp := genHigherPowerTriples p.n
      let ivs := thm2AllIntervals p
      (∀ iv ∈ ivs, (thm2T_for N iv.1 iv.2).length = (iv.2 / p.W1) * p.B1) →
      (tmTheorem2Gaps M).timeOf N ≤
        C * ((tmThm2InitSegState M).timeOf N +
             (tmComputeSieveParams M).timeOf N +
             tmThm2S0EpochsRev.timeOf (n0, p.L1) +
             (tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
             (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
             tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
             (∑ s ∈ Finset.range p.R1,
               (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) +
             (ivs.map fun iv => (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).sum +
             (ivs.map fun iv => tmXorGapStreamIntoTape.timeOf
               (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
                 elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).sum +
             (ivs.map fun iv => (tmDecodeCertifyInterval M).timeOf
               ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
                 ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).sum +
             (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum +
             ((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).sum +
             ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum +
             (thm2SegStateEnc st0).length +
             p.R1 * (mulTimeBound M (2 * W) + W + 1) +
             (p.R1 + 1) * ((natEnc p.R1).length + 1) +
             (listBitEnc natEnc (List.range (p.R1 - 1))).length +
             tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) +
             (listBitEnc natEnc (primeGapsUpTo N)).length +
             (natEnc N).length + (natEnc thm2ThresholdN0).length + 1) ∧
      (tmTheorem2Gaps M).spaceOf N ≤
        C * ((tmThm2InitSegState M).spaceOf N +
             (tmComputeSieveParams M).spaceOf N +
             tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
             (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
             ((Finset.range p.R1).sup fun s =>
               (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) +
             (ivs.map fun iv => (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).foldl max 0 +
             (ivs.map fun iv => tmXorGapStreamIntoTape.spaceOf
               (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
                 elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).foldl max 0 +
             (ivs.map fun iv => (tmDecodeCertifyInterval M).spaceOf
               ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
                 ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).foldl max 0 +
             (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).foldl max 0 +
             ((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).foldl max 0 +
             ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).foldl max 0 +
             (thm2SegStateEnc st0).length +
             mulTimeBound M (2 * W) * maxPushCount M.tm + W +
             (p.R1 + 1) * ((natEnc p.R1).length + 1) +
             (listBitEnc natEnc (List.range (p.R1 - 1))).length +
             tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) +
             (listBitEnc natEnc (primeGapsUpTo N)).length +
             (natEnc N).length + (natEnc thm2ThresholdN0).length + 1) := by
  obtain ⟨Cfast, hCfast⟩ := tmTheorem2Gaps_fast_bounds M
  obtain ⟨Cs0, hCs0⟩ := tmThm2RunS0_bounds M
  obtain ⟨Cseg, hCseg⟩ := tmThm2StepSegment_bounds M
  obtain ⟨Civ, hCiv⟩ := thm2_stepInterval_flat_le M
  set C0 := (Cfast + 1) * (Cs0 + Cseg + 1) * (Civ + 1)
  refine ⟨200 * C0, fun N hN hTlen => ?_⟩
  rcases thm2ThresholdN0_guard_facts hN with
    ⟨_, _, hW1_pos, hW2_2, hW3_pos, hR1_pos, _, _, hB1_pos, hL1_2, _, hn_eq, hn0_ge3, hn0_lt_L1, hdvdL1⟩
  rcases thm2_runtime_fold_states hN with ⟨hSlEq, hS0_ind, hSeg_ind⟩
  set p := computeSieveParams N; set n0 := thm2SmallCutoffN0 p
  set st0 := thm2InitSegStateFn N; set st1 := thm2RunS0Fn st0
  set W := thm2WorkW p; set cp := thm2OuterConvParams p; set cpNear := thm2NearConvParams p
  set hp := genHigherPowerTriples p.n; set ivs := thm2AllIntervals p
  set es := thm2S0Epochs n0 p.L1
  set xs := List.range (p.R1 - 1)
  set slices := sliceS0TapeFn (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1))
  set iv0 : Thm2IvState := ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), st0.2)
  have hW1_W2 : p.W1 ∣ p.W2 := computeSieveParams_W1_dvd_W2 N
  have hW2_W3 : p.W2 ∣ p.W3 := computeSieveParams_W2_dvd_W3 N
  have hW3_L1 : p.W3 ∣ p.L1 := dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hdvdL1
  have hW1_L1 : p.W1 ∣ p.L1 := dvd_trans hW1_W2 (dvd_trans hW2_W3 hW3_L1)
  have hW3_n0 : p.W3 ∣ n0 := by dsimp only [n0, thm2SmallCutoffN0]; simp [show p.W3 ≠ 0 by omega]
  have hEs := thm2S0EpochsRev_spec (by omega : 1 ≤ n0) hn0_lt_L1 hW3_n0 hW3_L1
  have hW1_iv : ∀ iv ∈ ivs, p.W1 ∣ iv.2 := by
    intro iv hiv; unfold ivs thm2AllIntervals at hiv
    rcases List.mem_append.mp hiv with hs0 | hsr
    · rcases List.mem_map.mp hs0 with ⟨ab, hab, rfl⟩
      have hp := hEs.2.2.1 ab (List.mem_reverse.mp hab)
      exact dvd_trans hW1_W2 (dvd_trans hW2_W3 (Nat.dvd_sub hp.2.2.2.2.2 hp.2.2.2.2.1))
    · rcases List.mem_map.mp hsr with ⟨_, _, rfl⟩; exact hW1_L1
  have hSlLen : slices.length = es.length := by rw [hSlEq, List.length_map]
  have hW_pos : 1 ≤ W := by unfold W thm2WorkW; omega
  -- Helper: interval input / state / item encodings
  let fIvT (iv : ℕ × ℕ) : ℕ :=
    (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1)) +
    tmXorGapStreamIntoTape.timeOf (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
      elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1))) +
    (tmDecodeCertifyInterval M).timeOf
      ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
        ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1))) +
    ((thm2IvInEnc (thm2IvInOf N iv)).length + 1)
  let fIvS (iv : ℕ × ℕ) : ℕ :=
    (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1)) +
    tmXorGapStreamIntoTape.spaceOf (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
      elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1))) +
    (tmDecodeCertifyInterval M).spaceOf
      ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
        ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1))) +
    ((thm2IvInEnc (thm2IvInOf N iv)).length + 1)
  set S_el_max := (ivs.map fun iv => (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).foldl max 0
  set S_xor_max := (ivs.map fun iv => tmXorGapStreamIntoTape.spaceOf
    (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
      elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).foldl max 0
  set S_dec_max := (ivs.map fun iv => (tmDecodeCertifyInterval M).spaceOf
    ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
      ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).foldl max 0
  set S_ivL_max := (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).foldl max 0
  set S_segL_max := ((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).foldl max 0
  set S_outL_max := ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).foldl max 0
  set S_conv_max := (Finset.range p.R1).sup fun s =>
    (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)
  have hIvS_le : ∀ iv ∈ ivs, fIvS iv ≤ S_el_max + S_xor_max + S_dec_max + S_ivL_max := by
    intro iv hiv
    have h1 : (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1)) ≤ S_el_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨iv, hiv, rfl⟩)
    have h2 : tmXorGapStreamIntoTape.spaceOf (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
        elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1))) ≤ S_xor_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨iv, hiv, rfl⟩)
    have h3 : (tmDecodeCertifyInterval M).spaceOf
        ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
          ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1))) ≤ S_dec_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨iv, hiv, rfl⟩)
    have h4 : (thm2IvInEnc (thm2IvInOf N iv)).length + 1 ≤ S_ivL_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨iv, hiv, rfl⟩)
    dsimp only [fIvS]; omega
  -- Helper: `(thm2IvStateEnc ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2OddPrimeState p.L1)).length`
  -- is bounded by `S_segL_max + S_outL_max + 20` (and for `S₀` fold end-state!)
  have hEndIv0L : (thm2IvStateEnc ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2OddPrimeState p.L1)).length ≤
      8 * S_segL_max + 4 * S_outL_max + 10 := by
    have hseg0 : (thm2SegStateEnc (st0.1, thm2OddPrimeState (1 * p.L1))).length ≤ S_segL_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hR1_pos, rfl⟩)
    rw [one_mul] at hseg0
    have hout0 : (evalIntervalOutEnc (thm2SegOut N 0)).length ≤ S_outL_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hR1_pos, rfl⟩)
    have hCfgL := le_trans (pairBitEnc_fst_le _ _ (st0.1, thm2OddPrimeState p.L1)) hseg0
    have hPrPL := le_trans (pairBitEnc_snd_le _ _ (st0.1, thm2OddPrimeState p.L1)) hseg0
    have hPL : (paramsEnc p).length ≤ S_segL_max :=
      le_trans (pairBitEnc_fst_le _ _ st0.1.1) (le_trans (pairBitEnc_fst_le _ _ st0.1) hCfgL)
    have hPiL : (listBitEnc natEnc (thm2PiBnd_for N)).length ≤ S_segL_max :=
      le_trans (pairBitEnc_fst_le _ _ st0.1.2) (le_trans (pairBitEnc_snd_le _ _ st0.1) hCfgL)
    have hFL : (listBitEnc natEnc (thm2SegOut N 0).2).length ≤ S_outL_max :=
      le_trans (pairBitEnc_snd_le _ _ (thm2SegOut N 0)) hout0
    dsimp only [thm2IvStateEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
    dsimp only at hPrPL ⊢; omega
  -- 1. Bound `tmThm2RunS0 M` on `st0`!
  let s0X (k : ℕ) : ℕ := if h : k < es.length then es[k].1 else p.L1
  let L_k (k : ℕ) : ℕ := (thm2IvStateEnc ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2OddPrimeState (s0X k))).length
  let T_k (k : ℕ) : ℕ := if h : k < es.length then Civ * fIvT (es[k].1, es[k].2 - es[k].1) else 0
  set S_iv_all := Civ * (S_el_max + S_xor_max + S_dec_max + S_ivL_max)
  set L_st_max := S_ivL_max + 8 * S_segL_max + 4 * S_outL_max + 10
  have hS0_iv_eq : ∀ (k : ℕ) (hk : k < es.length),
      (((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2OddPrimeState es[k].1),
        slices[k]'(by rw [hSlLen]; exact hk)) = thm2IvInOf N (es[k].1, es[k].2 - es[k].1) := by
    intro k hk
    have hp := hEs.2.2.1 es[k] (List.mem_reverse.mp (List.getElem_mem hk))
    have hlt : es[k].1 < p.L1 := by omega
    have hslk : slices[k]'(by rw [hSlLen]; exact hk) = ((es[k].1, es[k].2 - es[k].1), thm2T_for N es[k].1 (es[k].2 - es[k].1)) := by
      simp only [hSlEq, List.getElem_map]
    rw [hslk]; dsimp only [thm2IvInOf, thm2F_for]; simp [show es[k].1 < (computeSieveParams N).L1 from hlt]; rfl
  have hLk_le : ∀ k ≤ es.length, L_k k ≤ L_st_max ∧ (∀ hk : k < es.length, L_k k ≤ (thm2IvInEnc (thm2IvInOf N ((es[k]'hk).1, (es[k]'hk).2 - (es[k]'hk).1))).length) := by
    intro k hk
    by_cases hlt : k < es.length
    · set ab := es[k]'hlt
      have h1 : L_k k ≤ (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length := by
        have hp := hEs.2.2.1 ab (List.mem_reverse.mp (List.getElem_mem hlt))
        have hltL : ab.1 < p.L1 := by omega
        calc L_k k = (thm2IvStateEnc (thm2IvInOf N (ab.1, ab.2 - ab.1)).1).length := by
              dsimp only [L_k, s0X, thm2IvInOf, thm2F_for]
              simp only [hlt, ↓reduceDIte, show ab.1 < (computeSieveParams N).L1 from hltL, ↓reduceIte]; rfl
          _ ≤ (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length :=
              pairBitEnc_fst_le thm2IvStateEnc thm2IvItemEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))
      have hmem : (ab.1, ab.2 - ab.1) ∈ ivs := by
        unfold ivs thm2AllIntervals; exact List.mem_append_left _ (List.mem_map.mpr ⟨ab, List.getElem_mem hlt, rfl⟩)
      have h2 : (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1 ≤ S_ivL_max :=
        (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
      exact ⟨by dsimp only [L_st_max]; omega, fun _ => h1⟩
    · have hkeq : k = es.length := by omega
      subst hkeq
      dsimp only [L_k, s0X]; simp only [lt_irrefl, ↓reduceDIte]
      exact ⟨by dsimp only [L_st_max]; omega, fun h => False.elim h⟩
  have hLk0 : (thm2IvStateEnc iv0).length ≤ L_k 0 := by
    have h0 := hS0_ind 0 (Nat.zero_le _); simp only [List.take_zero, List.foldl_nil] at h0
    rw [h0]
  have hS0_b := hCs0 st0 T_k L_k S_iv_all L_st_max S_ivL_max hLk0 (le_trans hLk0 (hLk_le 0 (Nat.zero_le _)).1)
    (fun k s it hk hs hit => by
      change k < slices.length at hk
      change s = (slices.take k).foldl (fun a b => thm2StepIntervalFn (a, b)) iv0 at hs
      change it = slices[k]'hk at hit
      have hk_es : k < es.length := by rwa [← hSlLen]
      set ab := es[k]'hk_es
      have hs_eq : s = ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2OddPrimeState ab.1) := by
        rw [hs, hS0_ind k (by omega)]; simp only [hk_es, ↓reduceDIte]; rfl
      have hq_eq : (s, it) = thm2IvInOf N (ab.1, ab.2 - ab.1) := by
        rw [hs_eq, hit]; exact hS0_iv_eq k hk_es
      have hmem : (ab.1, ab.2 - ab.1) ∈ ivs := by
        unfold ivs thm2AllIntervals; exact List.mem_append_left _ (List.mem_map.mpr ⟨ab, List.getElem_mem hk_es, rfl⟩)
      have hst := hCiv N (ab.1, ab.2 - ab.1) (hTlen _ hmem) hW1_pos (hW1_iv _ hmem)
      have hstep_eq : thm2StepIntervalFn (s, it) =
          ((p, ((thm2SegOut N 0).2, thm2PiBnd_for N)), thm2OddPrimeState (s0X (k + 1))) := by
        have htake : slices.take (k + 1) = slices.take k ++ [slices[k]'hk] := List.take_succ_eq_append_getElem hk
        have h1 := hS0_ind (k + 1) (by omega)
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs, ← hit] at h1
        exact h1
      have hit_le : (thm2IvItemEnc it).length ≤ S_ivL_max := by
        have h1 : (thm2IvItemEnc it).length ≤ (thm2IvInEnc (s, it)).length :=
          pairBitEnc_snd_le thm2IvStateEnc thm2IvItemEnc (s, it)
        rw [hq_eq] at h1
        have h2 : (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1 ≤ S_ivL_max :=
          (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, hit_le, ?_⟩
      · rw [hq_eq]; dsimp only [T_k]; simp only [hk_es, ↓reduceDIte]; exact hst.1
      · rw [hq_eq]; exact le_trans hst.2 (Nat.mul_le_mul_left Civ (hIvS_le _ hmem))
      · rw [hs_eq]; dsimp only [L_k, s0X]; simp only [hk_es, ↓reduceDIte]; exact le_rfl
      · rw [hstep_eq]
      · rw [hs_eq]; have h := (hLk_le k (by omega)).1; dsimp only [L_k, s0X] at h; simp only [hk_es, ↓reduceDIte] at h; exact h
      · rw [hstep_eq]; exact (hLk_le (k + 1) (by omega)).1)
  -- Bound the `S₀` fold sum `((List.range slices.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1).sum`
  have hS0_sum_le : ((List.range slices.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1).sum ≤
      Civ * ((es.map fun ab => fIvT (ab.1, ab.2 - ab.1)).sum) +
      2 * ((es.map fun ab => (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1).sum) +
      8 * S_segL_max + 4 * S_outL_max + 10 := by
    rw [hSlLen]
    have h1 : ((List.range es.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1).sum =
        ((List.range es.length).map T_k).sum + ((List.range es.length).map fun k => L_k k + 1).sum +
        ((List.range es.length).map fun k => L_k (k + 1)).sum := by
      have ha := list_map_sum_add (List.range es.length) (fun k => T_k k + L_k k + 1) (fun k => L_k (k + 1))
      have hb := list_map_sum_add (List.range es.length) T_k (fun k => L_k k + 1)
      have hrew : ((List.range es.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1) =
          ((List.range es.length).map fun k => (T_k k + L_k k + 1) + L_k (k + 1)) := by
        refine List.map_congr_left fun _ _ => by omega
      rw [hrew, ha, show ((List.range es.length).map fun k => T_k k + L_k k + 1) =
          ((List.range es.length).map fun k => T_k k + (L_k k + 1)) from List.map_congr_left fun _ _ => by omega, hb]
    rw [h1]
    have hT_eq : ((List.range es.length).map T_k).sum = Civ * (es.map fun ab => fIvT (ab.1, ab.2 - ab.1)).sum := by
      rw [← list_map_sum_const_mul]
      conv_rhs => rw [list_map_sum_eq_range]
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk_lt : k < es.length := List.mem_range.mp hk
      dsimp only [T_k]; simp only [hk_lt, ↓reduceDIte, List.getD_eq_getElem _ _ hk_lt]
    have hL1_le : ((List.range es.length).map fun k => L_k k + 1).sum ≤
        (es.map fun ab => (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1).sum := by
      conv_rhs => rw [list_map_sum_eq_range]
      refine list_map_sum_le_of_le _ _ _ fun k hk => ?_
      have hk_lt : k < es.length := List.mem_range.mp hk
      rw [List.getD_eq_getElem _ _ hk_lt]
      have := (hLk_le k (by omega)).2 hk_lt; omega
    have hL2_le : ((List.range es.length).map fun k => L_k (k + 1)).sum ≤
        (es.map fun ab => (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1).sum +
        (8 * S_segL_max + 4 * S_outL_max + 10) := by
      cases hlen : es.length with
      | zero => simp
      | succ m =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hlast : L_k (m + 1) ≤ 8 * S_segL_max + 4 * S_outL_max + 10 := by
          have hnot : ¬ (m + 1 < es.length) := by omega
          dsimp only [L_k, s0X]; simp only [hnot, ↓reduceDIte]; exact hEndIv0L
        have hpref : ((List.range m).map fun k => L_k (k + 1)).sum ≤
            ((List.range es.length).map fun k => L_k k).sum := by
          rw [hlen, ← list_map_sum_range_succ_shift L_k m]; exact Nat.le_add_left _ _
        have hpref2 : ((List.range es.length).map fun k => L_k k).sum ≤
            (es.map fun ab => (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1).sum := by
          have := list_map_sum_le_of_le (List.range es.length) L_k (fun k => L_k k + 1) (fun _ _ => Nat.le_succ _)
          exact le_trans this hL1_le
        exact Nat.add_le_add (le_trans hpref hpref2) hlast
    omega
  -- 2. Bound `tmThm2StepSegment M` on each `k < p.R1 - 1` (`s = k + 1`)!
  let L_seg (k : ℕ) : ℕ := (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length
  let T_seg (k : ℕ) : ℕ :=
    Cseg * ((tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
            Civ * fIvT ((k + 1) * p.L1, p.L1) +
            mulTimeBound M (2 * W) +
            (L_seg k + (evalIntervalOutEnc (thm2SegOut N (k + 1))).length +
              (thm2IvStateEnc ((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)),
                thm2OddPrimeState ((k + 2) * p.L1))).length + W + 1))
  -- Note `(thm2IvStateEnc ((p, (F, piBnd)), P(X))).length ≤ 8 * L_seg (k + 1) + 4 * |seg_{k+1}| + 10`!
  have hIvOutL_seg : ∀ k < p.R1 - 1,
      (thm2IvStateEnc ((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)),
        thm2OddPrimeState ((k + 2) * p.L1))).length ≤
        8 * L_seg (k + 1) + 4 * (evalIntervalOutEnc (thm2SegOut N (k + 1))).length + 10 := by
    intro k _
    have hCfgL : (pairBitEnc (pairBitEnc paramsEnc (listBitEnc natEnc))
        (pairBitEnc (listBitEnc natEnc) thm2DerivedEnc) st0.1).length ≤ L_seg (k + 1) :=
      pairBitEnc_fst_le _ _ (st0.1, thm2OddPrimeState ((k + 2) * p.L1))
    have hPrPL : (pairBitEnc natEnc (listBitEnc natEnc) (thm2OddPrimeState ((k + 2) * p.L1))).length ≤ L_seg (k + 1) :=
      pairBitEnc_snd_le _ _ (st0.1, thm2OddPrimeState ((k + 2) * p.L1))
    have hPL : (paramsEnc p).length ≤ L_seg (k + 1) :=
      le_trans (pairBitEnc_fst_le _ _ st0.1.1) (le_trans (pairBitEnc_fst_le _ _ st0.1) hCfgL)
    have hPiL : (listBitEnc natEnc (thm2PiBnd_for N)).length ≤ L_seg (k + 1) :=
      le_trans (pairBitEnc_fst_le _ _ st0.1.2) (le_trans (pairBitEnc_snd_le _ _ st0.1) hCfgL)
    have hFL : (listBitEnc natEnc (thm2SegOut N (k + 1)).2).length ≤ (evalIntervalOutEnc (thm2SegOut N (k + 1))).length :=
      pairBitEnc_snd_le _ _ (thm2SegOut N (k + 1))
    dsimp only [thm2IvStateEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
    dsimp only; omega
  set S_seg_max := Cseg * (S_conv_max + S_iv_all + mulTimeBound M (2 * W) * maxPushCount M.tm +
    (9 * S_segL_max + 5 * S_outL_max + W + 12))
  have hStepSeg_inv : ∀ (k : ℕ) (s : Thm2SegState), k < xs.length →
      s = (xs.take k).foldl (fun a b => thm2StepSegmentFn (a, b)) st1 →
      (tmThm2StepSegment M).timeOf (s, k) ≤ T_seg k ∧
      (tmThm2StepSegment M).spaceOf (s, k) ≤ S_seg_max ∧
      (thm2SegStateEnc s).length ≤ L_seg k ∧
      (thm2SegStateEnc (thm2StepSegmentFn (s, k))).length ≤ L_seg (k + 1) ∧
      (thm2SegStateEnc s).length ≤ S_segL_max ∧
      (thm2SegStateEnc (thm2StepSegmentFn (s, k))).length ≤ S_segL_max := by
    intro k s hk hs
    have hk_lt : k < p.R1 - 1 := by dsimp only [xs] at hk; rwa [List.length_range] at hk
    have hs_eq : s = (st0.1, thm2OddPrimeState ((k + 1) * p.L1)) := by rw [hs]; exact hSeg_ind k (by omega)
    have hstep_eq : thm2StepSegmentFn (s, k) = (st0.1, thm2OddPrimeState ((k + 1 + 1) * p.L1)) := by
      have htake : xs.take (k + 1) = xs.take k ++ [k] := by
        rw [List.take_succ_eq_append_getElem hk]; dsimp only [xs]; rw [List.getElem_range]
      have h1 := hSeg_ind (k + 1) (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs] at h1; exact h1
    have hmem : ((k + 1) * p.L1, p.L1) ∈ ivs := by
      unfold ivs thm2AllIntervals; exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩)
    have hXle : (k + 1) * p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.mul_le_mul_right p.L1 (by omega)
    have hL1le : p.L1 ≤ p.n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left p.L1 hR1_pos
    have hsle : k + 1 ≤ p.n := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < p.L1)) hXle
    have hW_n : (natEnc p.n).length ≤ W := by unfold W thm2WorkW thm2ConvBitN; omega
    have hsb := hCseg (st0.1, thm2OddPrimeState ((k + 1) * p.L1)) k W hW_pos (le_trans (natEnc_length_mono hsle) hW_n)
      (le_trans (natEnc_length_mono hL1le) hW_n) (le_trans (natEnc_length_mono hXle) hW_n)
    have hnotlt : ¬ ((k + 1) * p.L1 < p.L1) := by
      have h1 : p.L1 ≤ (k + 1) * p.L1 := Nat.le_mul_of_pos_left p.L1 (Nat.succ_pos k)
      omega
    have hdiv : ((k + 1) * p.L1) / p.L1 = k + 1 := Nat.mul_div_cancel (k + 1) (by omega)
    have hivIn_eq : (((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 1) * p.L1)),
        (((k + 1) * p.L1, p.L1), (thm2SegOut N (k + 1)).1)) = thm2IvInOf N ((k + 1) * p.L1, p.L1) := by
      dsimp only [thm2IvInOf, thm2F_for, thm2T_for]
      simp [show ¬ ((k + 1) * p.L1 < (computeSieveParams N).L1) from hnotlt,
        show ((k + 1) * p.L1) / (computeSieveParams N).L1 = k + 1 from hdiv]; rfl
    have hivOut_eq : thm2StepIntervalFn (thm2IvInOf N ((k + 1) * p.L1, p.L1)) =
        ((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 2) * p.L1)) := by
      -- Since `thm2StepSegmentFn (s, k) = (st0.1, (thm2StepIntervalFn ivIn).2)` and `.1` is unchanged!
      have h1 : (thm2StepIntervalFn (thm2IvInOf N ((k + 1) * p.L1, p.L1))).2 = thm2OddPrimeState ((k + 2) * p.L1) := by
        have h2 := congrArg Prod.snd hstep_eq
        rw [hs_eq] at h2; dsimp only [thm2StepSegmentFn] at h2
        change (thm2StepIntervalFn (((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 1) * p.L1)),
          (((k + 1) * p.L1, p.L1), (thm2SegOut N (k + 1)).1))).2 = _ at h2
        rw [hivIn_eq] at h2; exact h2
      have hfst : (thm2StepIntervalFn (thm2IvInOf N ((k + 1) * p.L1, p.L1))).1 =
          (p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)) := by
        rw [← hivIn_eq]; rfl
      exact Prod.ext hfst h1
    have hst := hCiv N ((k + 1) * p.L1, p.L1) (hTlen _ hmem) hW1_pos (hW1_iv _ hmem)
    have hLseg_k : L_seg k ≤ S_segL_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
    have hLseg_k1 : L_seg (k + 1) ≤ S_segL_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
    have hOut_k : (evalIntervalOutEnc (thm2SegOut N (k + 1))).length ≤ S_outL_max :=
      (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
    have hConv_k : (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp) ≤ S_conv_max :=
      Finset.le_sup (f := fun s => (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp))
        (Finset.mem_range.mpr (by omega))
    have hIvOut_k := hIvOutL_seg k hk_lt
    refine ⟨?_, ?_, by rw [hs_eq], by rw [hstep_eq], by rw [hs_eq]; exact hLseg_k, by rw [hstep_eq]; exact hLseg_k1⟩
    · rw [hs_eq]; refine le_trans hsb.1 (Nat.mul_le_mul_left Cseg ?_)
      change (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
        (tmThm2StepInterval M).timeOf (((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 1) * p.L1)),
          (((k + 1) * p.L1, p.L1), (thm2SegOut N (k + 1)).1)) + mulTimeBound M (2 * W) +
        (L_seg k + (evalIntervalOutEnc (thm2SegOut N (k + 1))).length +
          (thm2IvStateEnc (thm2StepIntervalFn (((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 1) * p.L1)),
            (((k + 1) * p.L1, p.L1), (thm2SegOut N (k + 1)).1)))).length + W + 1) ≤ _
      rw [hivIn_eq, hivOut_eq]
      have hst1 : (tmThm2StepInterval M).timeOf (thm2IvInOf N ((k + 1) * p.L1, p.L1)) ≤ Civ * fIvT ((k + 1) * p.L1, p.L1) := hst.1
      omega
    · rw [hs_eq]; refine le_trans hsb.2 (Nat.mul_le_mul_left Cseg ?_)
      change (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
        (tmThm2StepInterval M).spaceOf (((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 1) * p.L1)),
          (((k + 1) * p.L1, p.L1), (thm2SegOut N (k + 1)).1)) + mulTimeBound M (2 * W) * maxPushCount M.tm +
        (L_seg k + (evalIntervalOutEnc (thm2SegOut N (k + 1))).length +
          (thm2IvStateEnc (thm2StepIntervalFn (((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)), thm2OddPrimeState ((k + 1) * p.L1)),
            (((k + 1) * p.L1, p.L1), (thm2SegOut N (k + 1)).1)))).length + W + 1) ≤ _
      rw [hivIn_eq, hivOut_eq]
      have hsp_iv : (tmThm2StepInterval M).spaceOf (thm2IvInOf N ((k + 1) * p.L1, p.L1)) ≤ S_iv_all :=
        le_trans hst.2 (Nat.mul_le_mul_left Civ (hIvS_le _ hmem))
      omega
  -- 3. Combine with `tmTheorem2Gaps_fast_bounds M`!
  have hSt1Eq : st1 = (st0.1, thm2OddPrimeState (1 * p.L1)) := by rw [one_mul]; exact thm2RunS0Fn_correct hN
  have hLs0 : (thm2SegStateEnc st1).length ≤ L_seg 0 := by rw [hSt1Eq]
  have hLsm0 : (thm2SegStateEnc st1).length ≤ S_segL_max := by
    rw [hSt1Eq]; exact (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hR1_pos, rfl⟩)
  have hFast := hCfast N T_seg L_seg S_seg_max S_segL_max hN hLs0 hLsm0 hStepSeg_inv
  -- Identify `stEnd.2.2 = (thm2OddPrimeState p.n).2`
  have hStEndEq : (xs.foldl (fun s i => thm2StepSegmentFn (s, i)) st1).2.2 = (thm2OddPrimeState p.n).2 := by
    have h1 := hSeg_ind (p.R1 - 1) le_rfl
    rw [List.take_of_length_le (by simp [xs])] at h1
    have hR1 : (p.R1 - 1 + 1) * p.L1 = p.n := by rw [hn_eq, Nat.sub_add_cancel hR1_pos]
    rw [hR1] at h1; exact congrArg (fun x => x.2.2) h1
  rw [hStEndEq] at hFast
  -- Helper sums on `List.range (p.R1 - 1)` vs `List.range p.R1` and `ivs`!
  have hXsLen : xs.length = p.R1 - 1 := List.length_range
  have hConvSplit : (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((0, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
      ((List.range (p.R1 - 1)).map fun k =>
        (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp)).sum =
      ∑ s ∈ Finset.range p.R1,
        (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp) := by
    rw [← list_sum_range_eq_finset]
    have hR1s : p.R1 = (p.R1 - 1) + 1 := (Nat.sub_add_cancel hR1_pos).symm
    conv_rhs => rw [hR1s]
    exact list_map_sum_range_succ_shift (fun s => (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) (p.R1 - 1)
  have hIvSplit : (es.map fun ab => fIvT (ab.1, ab.2 - ab.1)).sum +
      ((List.range (p.R1 - 1)).map fun k => fIvT ((k + 1) * p.L1, p.L1)).sum =
      (ivs.map fIvT).sum := by
    unfold ivs thm2AllIntervals
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]; rfl
  have hIvSumSplit : (ivs.map fIvT).sum =
      (ivs.map fun iv => (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).sum +
      (ivs.map fun iv => tmXorGapStreamIntoTape.timeOf
        (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
          elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).sum +
      (ivs.map fun iv => (tmDecodeCertifyInterval M).timeOf
        ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
          ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).sum +
      (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum := by
    dsimp only [fIvT]
    rw [list_map_sum_add, list_map_sum_add, list_map_sum_add]
  have hS0IvL_le : (es.map fun ab => (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1).sum ≤
      (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum := by
    unfold ivs thm2AllIntervals; rw [List.map_append, List.sum_append, List.map_map]; exact Nat.le_add_right _ _
  have hSegL_pref : ((List.range (p.R1 - 1)).map L_seg).sum ≤ ((List.range p.R1).map L_seg).sum ∧
      ((List.range (p.R1 - 1)).map fun k => L_seg (k + 1)).sum ≤ ((List.range p.R1).map L_seg).sum ∧
      L_seg 0 ≤ ((List.range p.R1).map L_seg).sum ∧ L_seg (p.R1 - 1) ≤ ((List.range p.R1).map L_seg).sum ∧
      S_segL_max ≤ ((List.range p.R1).map L_seg).sum := by
    have hR1s : p.R1 = (p.R1 - 1) + 1 := (Nat.sub_add_cancel hR1_pos).symm
    have h1 : ((List.range (p.R1 - 1)).map L_seg).sum + L_seg (p.R1 - 1) = ((List.range p.R1).map L_seg).sum := by
      conv_rhs => rw [hR1s, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h2 : L_seg 0 + ((List.range (p.R1 - 1)).map fun k => L_seg (k + 1)).sum = ((List.range p.R1).map L_seg).sum := by
      conv_rhs => rw [hR1s]
      exact list_map_sum_range_succ_shift L_seg (p.R1 - 1)
    have hmax_le_sum : ∀ (ls : List ℕ), ls.foldl max 0 ≤ ls.sum := fun ls => by
      have hgen : ∀ (a : ℕ) (ys : List ℕ), ys.foldl max a ≤ a + ys.sum := fun a ys => by
        induction ys generalizing a with
        | nil => simp
        | cons z zs ih => simp only [List.foldl_cons, List.sum_cons]; have := ih (max a z); omega
      simpa using hgen 0 ls
    exact ⟨by omega, by omega, by omega, by omega, hmax_le_sum _⟩
  have hOutL_pref : ((List.range (p.R1 - 1)).map fun k => (evalIntervalOutEnc (thm2SegOut N (k + 1))).length).sum ≤
      ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum ∧
      (evalIntervalOutEnc (thm2SegOut N 0)).length ≤ ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum ∧
      S_outL_max ≤ ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum := by
    have hR1s : p.R1 = (p.R1 - 1) + 1 := (Nat.sub_add_cancel hR1_pos).symm
    have h2 : (evalIntervalOutEnc (thm2SegOut N 0)).length +
        ((List.range (p.R1 - 1)).map fun k => (evalIntervalOutEnc (thm2SegOut N (k + 1))).length).sum =
        ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum := by
      conv_rhs => rw [hR1s]
      exact list_map_sum_range_succ_shift (fun s => (evalIntervalOutEnc (thm2SegOut N s)).length) (p.R1 - 1)
    have hmax_le_sum : ∀ (ls : List ℕ), ls.foldl max 0 ≤ ls.sum := fun ls => by
      have hgen : ∀ (a : ℕ) (ys : List ℕ), ys.foldl max a ≤ a + ys.sum := fun a ys => by
        induction ys generalizing a with | nil => simp | cons z zs ih => simp only [List.foldl_cons, List.sum_cons]; have := ih (max a z); omega
      simpa using hgen 0 ls
    exact ⟨by omega, by omega, hmax_le_sum _⟩
  have hTseg_sum : ((List.range xs.length).map fun k => T_seg k + L_seg k + L_seg (k + 1) + 1).sum ≤
      Cseg * ((∑ s ∈ Finset.range p.R1,
        (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) +
        Civ * ((List.range (p.R1 - 1)).map fun k => fIvT ((k + 1) * p.L1, p.L1)).sum +
        p.R1 * (mulTimeBound M (2 * W) + W + 1) +
        10 * ((List.range p.R1).map L_seg).sum +
        5 * ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum +
        12 * p.R1) +
      2 * ((List.range p.R1).map L_seg).sum + p.R1 := by
    rw [hXsLen]
    have hsplit : ((List.range (p.R1 - 1)).map fun k => T_seg k + L_seg k + L_seg (k + 1) + 1).sum =
        ((List.range (p.R1 - 1)).map T_seg).sum + ((List.range (p.R1 - 1)).map L_seg).sum +
        ((List.range (p.R1 - 1)).map fun k => L_seg (k + 1)).sum + (p.R1 - 1) := by
      have h1 := list_map_sum_add (List.range (p.R1 - 1)) (fun k => T_seg k + L_seg k + L_seg (k + 1)) (fun _ => 1)
      have h2 := list_map_sum_add (List.range (p.R1 - 1)) (fun k => T_seg k + L_seg k) (fun k => L_seg (k + 1))
      have h3 := list_map_sum_add (List.range (p.R1 - 1)) T_seg L_seg
      have hones : ((List.range (p.R1 - 1)).map fun _ => 1).sum = p.R1 - 1 := by simp
      rw [h1, h2, h3, hones]
    have hTs_le : ((List.range (p.R1 - 1)).map T_seg).sum ≤
        Cseg * ((∑ s ∈ Finset.range p.R1,
          (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) +
          Civ * ((List.range (p.R1 - 1)).map fun k => fIvT ((k + 1) * p.L1, p.L1)).sum +
          p.R1 * (mulTimeBound M (2 * W) + W + 1) +
          10 * ((List.range p.R1).map L_seg).sum +
          5 * ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum +
          12 * p.R1) := by
      dsimp only [T_seg]
      rw [list_map_sum_const_mul]
      refine Nat.mul_le_mul_left Cseg ?_
      have hpt : ∀ k ∈ List.range (p.R1 - 1),
          (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
            Civ * fIvT ((k + 1) * p.L1, p.L1) + mulTimeBound M (2 * W) +
            (L_seg k + (evalIntervalOutEnc (thm2SegOut N (k + 1))).length +
              (thm2IvStateEnc ((p, ((thm2SegOut N (k + 1)).2, thm2PiBnd_for N)),
                thm2OddPrimeState ((k + 2) * p.L1))).length + W + 1) ≤
          (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((k + 1, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
            Civ * fIvT ((k + 1) * p.L1, p.L1) + (mulTimeBound M (2 * W) + W + 1) +
            (L_seg k + 8 * L_seg (k + 1)) + 5 * (evalIntervalOutEnc (thm2SegOut N (k + 1))).length + 12 := by
        intro k hk; have := hIvOutL_seg k (List.mem_range.mp hk); omega
      have hsum1 := list_map_sum_le_of_le _ _ _ hpt
      refine le_trans hsum1 ?_
      rw [list_map_sum_add, list_map_sum_add, list_map_sum_add, list_map_sum_add, list_map_sum_add]
      rw [list_map_sum_add (List.range (p.R1 - 1)) L_seg (fun k => 8 * L_seg (k + 1))]
      rw [list_map_sum_const_mul, list_map_sum_const_mul, list_map_sum_const_mul]
      have hc1 : ((List.range (p.R1 - 1)).map fun _ => mulTimeBound M (2 * W) + W + 1).sum =
          (p.R1 - 1) * (mulTimeBound M (2 * W) + W + 1) := by simp
      have hc4 : ((List.range (p.R1 - 1)).map fun _ => 12).sum = (p.R1 - 1) * 12 := by simp
      rw [hc1, hc4]
      have hmul1 : (p.R1 - 1) * (mulTimeBound M (2 * W) + W + 1) ≤ p.R1 * (mulTimeBound M (2 * W) + W + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hSL1 := hSegL_pref.1
      have hSL2 := hSegL_pref.2.1
      have hOL1 := hOutL_pref.1
      omega
    omega
  -- Bounding `BaseLen` (for `tmThm2RunS0`) via `tm2Spec_output_length_le_spaceOf`
  have hEsEnc : (listBitEnc nat2Enc (thm2S0EpochsRev n0 p.L1)).length ≤ tmThm2S0EpochsRev.spaceOf (n0, p.L1) :=
    tm2Spec_output_length_le_spaceOf tmThm2S0EpochsRev (n0, p.L1)
  have hSlEnc : (listBitEnc thm2IvItemEnc slices).length ≤
      (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) :=
    tm2Spec_output_length_le_spaceOf (tmSliceS0Tape M) (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1))
  have hConv0_S : (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((0, p.L1), (thm2NearE p, thm2NearL2 p))), hp) ≤ S_conv_max :=
    Finset.le_sup (f := fun s => (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp))
      (Finset.mem_range.mpr hR1_pos)
  have hOut0_S : (evalIntervalOutEnc (thm2SegOut N 0)).length ≤ S_outL_max :=
    (foldl_max_le_iff.mp le_rfl).2 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hR1_pos, rfl⟩)
  have hLk0_T : L_k 0 ≤ (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum := by
    have hne : es ≠ [] := by dsimp only [es, thm2S0Epochs]; exact mt List.reverse_eq_nil_iff.mp hEs.2.1
    have h0lt : 0 < es.length := List.length_pos_iff.mpr hne
    have h1 := (hLk_le 0 (Nat.zero_le _)).2 h0lt
    have h2 : (thm2IvInEnc (thm2IvInOf N ((es[0]'h0lt).1, (es[0]'h0lt).2 - (es[0]'h0lt).1))).length + 1 ≤
        (es.map fun ab => (thm2IvInEnc (thm2IvInOf N (ab.1, ab.2 - ab.1))).length + 1).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨es[0]'h0lt, List.getElem_mem h0lt, rfl⟩)
    omega
  have hLkEnd_T : L_k slices.length ≤ 8 * S_segL_max + 4 * S_outL_max + 10 := by
    rw [hSlLen]; dsimp only [L_k, s0X]; simp only [lt_irrefl, ↓reduceDIte]; exact hEndIv0L
  have hR1_mul : p.R1 ≤ p.R1 * (mulTimeBound M (2 * W) + W + 1) :=
    Nat.le_mul_of_pos_right p.R1 (by omega)
  have hR1_len : (natEnc p.R1).length ≤ (p.R1 + 1) * ((natEnc p.R1).length + 1) :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  -- Assemble final time & space inequalities cleanly via `set BT` / `set BS`!
  set BT := (tmThm2InitSegState M).timeOf N + (tmComputeSieveParams M).timeOf N +
    tmThm2S0EpochsRev.timeOf (n0, p.L1) +
    (tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
    (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
    tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
    (∑ s ∈ Finset.range p.R1, (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) +
    (ivs.map fun iv => (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).sum +
    (ivs.map fun iv => tmXorGapStreamIntoTape.timeOf
      (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
        elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).sum +
    (ivs.map fun iv => (tmDecodeCertifyInterval M).timeOf
      ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
        ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).sum +
    (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum +
    ((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).sum +
    ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum +
    (thm2SegStateEnc st0).length + p.R1 * (mulTimeBound M (2 * W) + W + 1) +
    (p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length +
    tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) +
    (listBitEnc natEnc (primeGapsUpTo N)).length + (natEnc N).length + (natEnc thm2ThresholdN0).length + 1
  set BS := (tmThm2InitSegState M).spaceOf N + (tmComputeSieveParams M).spaceOf N +
    tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
    (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
    S_conv_max + S_el_max + S_xor_max + S_dec_max + S_ivL_max + S_segL_max + S_outL_max +
    (thm2SegStateEnc st0).length + mulTimeBound M (2 * W) * maxPushCount M.tm + W +
    (p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length +
    tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) +
    (listBitEnc natEnc (primeGapsUpTo N)).length + (natEnc N).length + (natEnc thm2ThresholdN0).length + 1
  have hS0T_le : (tmThm2RunS0 M).timeOf st0 ≤ Cs0 * (60 * ((Civ + 1) * BT)) := by
    refine le_trans hS0_b.1 (Nat.mul_le_mul_left Cs0 ?_)
    change (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((0, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
      tmThm2S0EpochsRev.timeOf (n0, p.L1) +
      (tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
      ((List.range slices.length).map fun k => T_k k + L_k k + L_k (k + 1) + 1).sum +
      L_k 0 + L_k slices.length +
      ((thm2SegStateEnc st0).length + (evalIntervalOutEnc (thm2SegOut N 0)).length +
        (listBitEnc nat2Enc (thm2S0EpochsRev n0 p.L1)).length + (listBitEnc thm2IvItemEnc slices).length + 1) ≤ _
    have hBT_Civ : BT ≤ (Civ + 1) * BT := Nat.le_mul_of_pos_left BT (Nat.succ_pos _)
    have hCiv_iv : Civ * (es.map fun ab => fIvT (ab.1, ab.2 - ab.1)).sum ≤ (Civ + 1) * BT := by
      have h1 : (es.map fun ab => fIvT (ab.1, ab.2 - ab.1)).sum ≤ (ivs.map fIvT).sum := by omega
      have h2 : (ivs.map fIvT).sum ≤ BT := by dsimp only [BT]; omega
      exact Nat.mul_le_mul (Nat.le_succ Civ) (le_trans h1 h2)
    have h1_BT : 1 ≤ BT := by dsimp only [BT]; omega
    have hConv0_T : (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((0, p.L1), (thm2NearE p, thm2NearL2 p))), hp) ≤ BT := by
      dsimp only [BT]; omega
    have hOut0_T : (evalIntervalOutEnc (thm2SegOut N 0)).length ≤ BT := le_trans hOutL_pref.2.1 (by dsimp only [BT]; omega)
    have hSt0_T : (thm2SegStateEnc st0).length ≤ BT := by dsimp only [BT]; omega
    have hEs_T : (listBitEnc nat2Enc (thm2S0EpochsRev n0 p.L1)).length ≤ BT := le_trans hEsEnc (by dsimp only [BT]; omega)
    have hSl_T : (listBitEnc thm2IvItemEnc slices).length ≤ BT := le_trans hSlEnc (by dsimp only [BT]; omega)
    have hBaseT : (thm2SegStateEnc st0).length + (evalIntervalOutEnc (thm2SegOut N 0)).length +
        (listBitEnc nat2Enc (thm2S0EpochsRev n0 p.L1)).length + (listBitEnc thm2IvItemEnc slices).length + 1 ≤ 5 * BT := by
      omega
    have hEpT : tmThm2S0EpochsRev.timeOf (n0, p.L1) ≤ BT := by dsimp only [BT]; omega
    have hSlT : (tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) ≤ BT := by dsimp only [BT]; omega
    have hIvl_BT : (ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum ≤ BT := by dsimp only [BT]; omega
    have hSegl_BT : S_segL_max ≤ BT := le_trans hSegL_pref.2.2.2.2 (by dsimp only [BT, L_seg]; omega)
    have hOutl_BT : S_outL_max ≤ BT := le_trans hOutL_pref.2.2 (by dsimp only [BT]; omega)
    linarith only [hS0_sum_le, hBT_Civ, hCiv_iv, h1_BT, hConv0_T, hBaseT, hEpT, hSlT, hS0IvL_le, hLk0_T, hLkEnd_T, hIvl_BT, hSegl_BT, hOutl_BT]
  have hS0S_le : (tmThm2RunS0 M).spaceOf st0 ≤ Cs0 * (60 * ((Civ + 1) * BS)) := by
    refine le_trans hS0_b.2 (Nat.mul_le_mul_left Cs0 ?_)
    change (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((0, p.L1), (thm2NearE p, thm2NearL2 p))), hp) +
      tmThm2S0EpochsRev.spaceOf (n0, p.L1) +
      (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) +
      S_iv_all + L_st_max + S_ivL_max +
      ((thm2SegStateEnc st0).length + (evalIntervalOutEnc (thm2SegOut N 0)).length +
        (listBitEnc nat2Enc (thm2S0EpochsRev n0 p.L1)).length + (listBitEnc thm2IvItemEnc slices).length + 1) ≤ _
    have hBS_Civ : BS ≤ (Civ + 1) * BS := Nat.le_mul_of_pos_left BS (Nat.succ_pos _)
    have hSiv_le : S_iv_all ≤ (Civ + 1) * BS := by
      have h1 : S_el_max + S_xor_max + S_dec_max + S_ivL_max ≤ BS := by dsimp only [BS]; omega
      exact Nat.mul_le_mul (Nat.le_succ Civ) h1
    have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
    have hEpS : tmThm2S0EpochsRev.spaceOf (n0, p.L1) ≤ BS := by dsimp only [BS]; omega
    have hSlS : (tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) ≤ BS := by dsimp only [BS]; omega
    have hConvS : S_conv_max ≤ BS := by dsimp only [BS]; omega
    have hSt0S : (thm2SegStateEnc st0).length ≤ BS := by dsimp only [BS]; omega
    have hIvlS : S_ivL_max ≤ BS := by dsimp only [BS]; omega
    have hSeglS : S_segL_max ≤ BS := by dsimp only [BS]; omega
    have hOutlS : S_outL_max ≤ BS := by dsimp only [BS]; omega
    dsimp only [L_st_max]
    linarith only [hBS_Civ, hSiv_le, h1_BS, hEpS, hSlS, hConv0_S, hConvS, hSt0S, hOut0_S, hEsEnc, hSlEnc, hIvlS, hSeglS, hOutlS]
  have hTseg_le : ((List.range xs.length).map fun k => T_seg k + L_seg k + L_seg (k + 1) + 1).sum ≤
      40 * ((Cseg + 1) * ((Civ + 1) * BT)) := by
    have hBT_Civ : BT ≤ (Civ + 1) * BT := Nat.le_mul_of_pos_left BT (Nat.succ_pos _)
    have hCiv_BT : (Civ + 1) * BT ≤ (Cseg + 1) * ((Civ + 1) * BT) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hCiv_iv : Civ * ((List.range (p.R1 - 1)).map fun k => fIvT ((k + 1) * p.L1, p.L1)).sum ≤ (Civ + 1) * BT := by
      have h1 : ((List.range (p.R1 - 1)).map fun k => fIvT ((k + 1) * p.L1, p.L1)).sum ≤ (ivs.map fIvT).sum := by omega
      have h2 : (ivs.map fIvT).sum ≤ BT := by dsimp only [BT]; omega
      exact Nat.mul_le_mul (Nat.le_succ Civ) (le_trans h1 h2)
    have hIn : (∑ s ∈ Finset.range p.R1, (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) +
        Civ * ((List.range (p.R1 - 1)).map fun k => fIvT ((k + 1) * p.L1, p.L1)).sum +
        p.R1 * (mulTimeBound M (2 * W) + W + 1) +
        10 * ((List.range p.R1).map L_seg).sum +
        5 * ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum +
        12 * p.R1 ≤ 35 * ((Civ + 1) * BT) := by
      have hA : (∑ s ∈ Finset.range p.R1, (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) ≤ BT := by dsimp only [BT]; omega
      have hB : p.R1 * (mulTimeBound M (2 * W) + W + 1) ≤ BT := by dsimp only [BT]; omega
      have hC : ((List.range p.R1).map L_seg).sum ≤ BT := by dsimp only [BT, L_seg]; omega
      have hD : ((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum ≤ BT := by dsimp only [BT]; omega
      linarith only [hA, hCiv_iv, hB, hC, hD, hR1_mul, hBT_Civ]
    have hmul := Nat.mul_le_mul (Nat.le_succ Cseg) hIn
    have hrew : (Cseg + 1) * (35 * ((Civ + 1) * BT)) = 35 * ((Cseg + 1) * ((Civ + 1) * BT)) := by ring
    have hC : ((List.range p.R1).map L_seg).sum ≤ BT := by dsimp only [BT, L_seg]; omega
    have hB : p.R1 * (mulTimeBound M (2 * W) + W + 1) ≤ BT := by dsimp only [BT]; omega
    linarith only [hTseg_sum, hmul, hrew, hC, hB, hR1_mul, hBT_Civ, hCiv_BT]
  have hSseg_le : S_seg_max ≤ 40 * ((Cseg + 1) * ((Civ + 1) * BS)) := by
    have hBS_Civ : BS ≤ (Civ + 1) * BS := Nat.le_mul_of_pos_left BS (Nat.succ_pos _)
    have hSiv_le : S_iv_all ≤ (Civ + 1) * BS :=
      Nat.mul_le_mul (Nat.le_succ Civ) (by dsimp only [BS]; omega)
    have hIn : S_conv_max + S_iv_all + mulTimeBound M (2 * W) * maxPushCount M.tm +
        (9 * S_segL_max + 5 * S_outL_max + W + 12) ≤ 35 * ((Civ + 1) * BS) := by
      have h1 : S_conv_max ≤ BS := by dsimp only [BS]; omega
      have h2 : mulTimeBound M (2 * W) * maxPushCount M.tm ≤ BS := by dsimp only [BS]; omega
      have h3 : S_segL_max ≤ BS := by dsimp only [BS]; omega
      have h4 : S_outL_max ≤ BS := by dsimp only [BS]; omega
      have h5 : W ≤ BS := by dsimp only [BS]; omega
      have h6 : 1 ≤ BS := by dsimp only [BS]; omega
      linarith only [h1, hSiv_le, h2, h3, h4, h5, h6, hBS_Civ]
    have hmul := Nat.mul_le_mul (Nat.le_succ Cseg) hIn
    have hrew : (Cseg + 1) * (35 * ((Civ + 1) * BS)) = 35 * ((Cseg + 1) * ((Civ + 1) * BS)) := by ring
    exact le_trans hmul (le_trans (le_of_eq hrew) (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨?_, ?_⟩
  · refine le_trans hFast.1 ?_
    have hIn : (tmThm2InitSegState M).timeOf N + (tmThm2RunS0 M).timeOf st0 +
        (tmComputeSieveParams M).timeOf N + (p.R1 + 1) * ((natEnc p.R1).length + 1) +
        ((List.range xs.length).map fun k => T_seg k + L_seg k + L_seg (k + 1) + 1).sum +
        L_seg 0 + L_seg xs.length + tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) +
        ((natEnc N).length + (natEnc thm2ThresholdN0).length + (thm2SegStateEnc st0).length +
          (thm2SegStateEnc st1).length + (listBitEnc natEnc xs).length +
          (listBitEnc natEnc (primeGapsUpTo N)).length + 1) ≤
        200 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BT)) := by
      have hBT_Civ : BT ≤ (Civ + 1) * BT := Nat.le_mul_of_pos_left BT (Nat.succ_pos _)
      have hCiv_All : (Civ + 1) * BT ≤ (Cs0 + Cseg + 1) * ((Civ + 1) * BT) := Nat.le_mul_of_pos_left _ (by omega)
      have hS0' : Cs0 * (60 * ((Civ + 1) * BT)) ≤ 60 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BT)) := by
        have h1 := Nat.mul_le_mul_right (60 * ((Civ + 1) * BT)) (show Cs0 ≤ Cs0 + Cseg + 1 by omega)
        have h2 : (Cs0 + Cseg + 1) * (60 * ((Civ + 1) * BT)) = 60 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BT)) := by ring
        omega
      have hSg' : 40 * ((Cseg + 1) * ((Civ + 1) * BT)) ≤ 40 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BT)) :=
        Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by omega))
      have hA : (tmThm2InitSegState M).timeOf N + (tmComputeSieveParams M).timeOf N +
          (p.R1 + 1) * ((natEnc p.R1).length + 1) + tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) ≤ BT := by
        dsimp only [BT]; omega
      have hB : (natEnc N).length + (natEnc thm2ThresholdN0).length + (thm2SegStateEnc st0).length +
          (listBitEnc natEnc xs).length + (listBitEnc natEnc (primeGapsUpTo N)).length + 1 ≤ BT := by
        dsimp only [BT, xs]; omega
      have hC : L_seg 0 ≤ BT := le_trans hSegL_pref.2.2.1 (by dsimp only [BT, L_seg]; omega)
      have hD : L_seg xs.length ≤ BT := by rw [hXsLen]; exact le_trans hSegL_pref.2.2.2.1 (by dsimp only [BT, L_seg]; omega)
      have hE : (thm2SegStateEnc st1).length ≤ BT := le_trans hLs0 hC
      linarith only [hS0T_le, hS0', hTseg_le, hSg', hA, hB, hC, hD, hE, hBT_Civ, hCiv_All]
    have hmul := Nat.mul_le_mul (Nat.le_succ Cfast) hIn
    have hrew : (Cfast + 1) * (200 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BT))) = 200 * C0 * BT := by dsimp only [C0]; ring
    exact le_trans hmul (le_of_eq hrew)
  · refine le_trans hFast.2 ?_
    have hIn : (tmThm2InitSegState M).spaceOf N + (tmThm2RunS0 M).spaceOf st0 +
        (tmComputeSieveParams M).spaceOf N + (p.R1 + 1) * ((natEnc p.R1).length + 1) +
        S_seg_max + S_segL_max + (natEnc p.R1).length +
        tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) +
        ((natEnc N).length + (natEnc thm2ThresholdN0).length + (thm2SegStateEnc st0).length +
          (thm2SegStateEnc st1).length + (listBitEnc natEnc xs).length +
          (listBitEnc natEnc (primeGapsUpTo N)).length + 1) ≤
        200 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BS)) := by
      have hBS_Civ : BS ≤ (Civ + 1) * BS := Nat.le_mul_of_pos_left BS (Nat.succ_pos _)
      have hCiv_All : (Civ + 1) * BS ≤ (Cs0 + Cseg + 1) * ((Civ + 1) * BS) := Nat.le_mul_of_pos_left _ (by omega)
      have hS0' : Cs0 * (60 * ((Civ + 1) * BS)) ≤ 60 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BS)) := by
        have h1 := Nat.mul_le_mul_right (60 * ((Civ + 1) * BS)) (show Cs0 ≤ Cs0 + Cseg + 1 by omega)
        have h2 : (Cs0 + Cseg + 1) * (60 * ((Civ + 1) * BS)) = 60 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BS)) := by ring
        omega
      have hSg' : 40 * ((Cseg + 1) * ((Civ + 1) * BS)) ≤ 40 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BS)) :=
        Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by omega))
      have hA : (tmThm2InitSegState M).spaceOf N + (tmComputeSieveParams M).spaceOf N +
          (p.R1 + 1) * ((natEnc p.R1).length + 1) + S_segL_max +
          tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) ≤ BS := by
        dsimp only [BS]; omega
      have hB : (natEnc N).length + (natEnc thm2ThresholdN0).length + (thm2SegStateEnc st0).length +
          (listBitEnc natEnc xs).length + (listBitEnc natEnc (primeGapsUpTo N)).length + 1 ≤ BS := by
        dsimp only [BS, xs]; omega
      have hC : (thm2SegStateEnc st1).length ≤ BS := le_trans hLsm0 (by dsimp only [BS]; omega)
      have hD : (natEnc p.R1).length ≤ BS := le_trans hR1_len (by dsimp only [BS]; omega)
      linarith only [hS0S_le, hS0', hSseg_le, hSg', hA, hB, hC, hD, hBS_Civ, hCiv_All]
    have hmul := Nat.mul_le_mul (Nat.le_succ Cfast) hIn
    have hrew : (Cfast + 1) * (200 * ((Cs0 + Cseg + 1) * ((Civ + 1) * BS))) = 200 * C0 * BS := by dsimp only [C0]; ring
    exact le_trans hmul (le_of_eq hrew)

/-- **Headline Time Complexity of `tmTheorem2Gaps M`:**
For any sub-`n log n` multiplier `M` (`κ > 0`) and every `ε > 0`,
`((tmTheorem2Gaps M).timeOf N : ℝ) =O[atTop] thm2TimeTarget ε`. -/
theorem tmTheorem2Gaps_time_isBigO {κ : ℝ} (hκ : 0 < κ) {M : MulSpec}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ((tmTheorem2Gaps M).timeOf N : ℝ)) =O[atTop] thm2TimeTarget ε := by
  obtain ⟨C, hC⟩ := tmTheorem2Gaps_time_space_decomposed M
  have hInit := thm2_initSegState_isBigO M hκ hM
  have hPD := thm2_computeParams_and_derived_isBigO M hκ hM
  have hAux := thm2_aux_machines_isBigO M hκ hM
  have hSt := thm2_state_lengths_isBigO M hκ hM
  have hConvT := thm2_compressedA_time_sum_isBigO hκ hM hε
  have hElim := thm2_elim_time_space_isBigO hκ hM thm2P_for thm2P_for_spec
  have hXor := thm2_gapTapeXor_time_space_isBigO hκ hM thm2T_for
    (thm2_runtime_data_spec.mono fun _ h => h.1) thm2P_for thm2P_for_spec
  have hBR := thm2_blockRepair_time_space_isBigO hκ hM thm2T'_for thm2F_for thm2PiBnd_for
    thm2Prev_for (fun N => (computeSieveParams N).n) (thm2_runtime_data_spec.mono fun _ h => h.2)
  have hDiv_T := isBigO_div_logSq_thm2Time hε
  have hSp_T := isBigO_thm2Space_thm2Time hε
  have hSub4 := isBigO_N_rpow_polyLog_div_logSq (α := 1 / 4) (β := 4) (by norm_num)
  have hSegMul : (fun N : ℕ =>
      let p := computeSieveParams N; let W := thm2WorkW p
      ((p.R1 * (mulTimeBound M (2 * W) + W + 1) : ℕ) : ℝ)) =O[atTop] thm2TimeTarget ε := by
    obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
    refine IsBigO.trans (IsBigO.trans (IsBigO.of_bound (10 ^ 10 * Cm) ?_) hSub4) hDiv_T
    filter_upwards [eventually_thm2Params_basic] with N hb
    set p := computeSieveParams N; set W := thm2WorkW p; set l1 := log1 (N : ℝ); set l2 := log2 (N : ℝ)
    rcases hb with ⟨hN, hl1, hl2, _, _, _, _, _, _, _, hR1_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hW_hi, _, _, _, _, _⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hl1_pos : 0 < l1 := by linarith
    have hl2_le_l1 : l2 ≤ l1 := by
      dsimp only [l2, log2]
      have h := Real.log_le_sub_one_of_pos hl1_pos
      dsimp only [l1, log1] at h ⊢; linarith
    have h2W : ((2 * W : ℕ) : ℝ) + 1 ≤ 9000 * l1 := by push_cast; linarith only [hW_hi, hl1]
    have hlog : Real.log (((2 * W : ℕ) : ℝ) + 2) + 1 ≤ 10000 * l1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < ((2 * W : ℕ) : ℝ) + 2 by positivity)
      linarith only [this, h2W, hl1]
    have hlog_nn : 0 ≤ Real.log (((2 * W : ℕ) : ℝ) + 2) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((2 * W : ℕ) : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (2 * W)])
      linarith
    have hmul1 := mul_le_mul (mul_le_mul_of_nonneg_left h2W (by linarith only [hCm1])) hlog hlog_nn (by positivity)
    have hM2W : (mulTimeBound M (2 * W) : ℝ) + (W : ℝ) + 1 ≤ 10 ^ 8 * Cm * l1 ^ 2 := by
      have h0 := hM_lin (2 * W)
      have hW_l2 : (W : ℝ) + 1 ≤ 5000 * Cm * l1 ^ 2 := by nlinarith only [hW_hi, hCm1, hl1]
      have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
      linarith only [h0, hmul1, hW_l2, hnn, show Cm * (9000 * l1) * (10000 * l1) = 9 * 10 ^ 7 * (Cm * l1 ^ 2) by ring,
        show 10 ^ 8 * Cm * l1 ^ 2 = 10 ^ 8 * (Cm * l1 ^ 2) by ring]
    have hR1 : (p.R1 : ℝ) ≤ 2 * l1 := by linarith only [hR1_hi, hl2_le_l1]
    have hprod := mul_le_mul hR1 hM2W (by positivity) (by positivity)
    have hl34 : l1 ^ 3 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := by
      have ha : l1 ^ 3 ≤ l1 ^ 4 := by nlinarith only [hl1, pow_nonneg hl1_pos.le 3]
      exact le_trans ha (le_mul_of_one_le_left (pow_nonneg hl1_pos.le 4) hN14_ge1)
    have hmul34 := mul_le_mul_of_nonneg_left hl34 (show 0 ≤ 2 * 10 ^ 8 * Cm by linarith only [hCm1])
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hnn : 0 ≤ Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) := by have := hCm1; positivity
    linarith only [hprod, hmul34, hnn,
      show 2 * l1 * (10 ^ 8 * Cm * l1 ^ 2) = 2 * 10 ^ 8 * Cm * l1 ^ 3 by ring,
      show 2 * 10 ^ 8 * Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) = 2 * 10 ^ 8 * (Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) by ring,
      show 10 ^ 10 * Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) = 10 ^ 10 * (Cm * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) by ring]
  have hTail : (fun N : ℕ => (((natEnc N).length + (natEnc thm2ThresholdN0).length + 1 : ℕ) : ℝ)) =O[atTop]
      thm2TimeTarget ε := by
    refine IsBigO.trans (IsBigO.trans (IsBigO.of_bound ((natEnc thm2ThresholdN0).length + 10 : ℝ) ?_) hSub4) hDiv_T
    filter_upwards [eventually_thm2Params_basic] with N hb
    set l1 := log1 (N : ℝ)
    have hN : 1000 ≤ N := hb.1; have hl1 : 20000 ≤ l1 := hb.2.1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hL : ((natEnc N).length : ℝ) ≤ 4 * l1 := by
      have h1 := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ N)
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      dsimp only [l1, log1] at hdiv hl1 ⊢
      linarith
    have h1_B : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := by
      have ha : l1 ≤ l1 ^ 4 := le_self_pow₀ (by linarith) (by decide)
      exact le_trans ha (le_mul_of_one_le_left (pow_nonneg (by linarith) 4) hN14_ge1)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hB1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := le_trans (by linarith) h1_B
    nlinarith only [hL, h1_B, hB1, Nat.cast_nonneg (α := ℝ) (natEnc thm2ThresholdN0).length]
  -- Add all 19 `=O[atTop] thm2TimeTarget ε` terms!
  have hSum : (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      let st0 := thm2InitSegStateFn N; let W := thm2WorkW p
      let cp := thm2OuterConvParams p; let cpNear := thm2NearConvParams p
      let hp := genHigherPowerTriples p.n; let ivs := thm2AllIntervals p
      (((tmThm2InitSegState M).timeOf N : ℝ) + ((tmComputeSieveParams M).timeOf N : ℝ) +
       (tmThm2S0EpochsRev.timeOf (n0, p.L1) : ℝ) +
       ((tmSliceS0Tape M).timeOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) +
       ((tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) +
       (tmThm2S0EpochsRev.spaceOf (n0, p.L1) : ℝ) +
       ((∑ s ∈ Finset.range p.R1, (tmEvalCompressedSegment M).timeOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp) : ℕ) : ℝ) +
       (((ivs.map fun iv => (tmEliminateOddSquares M).timeOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).sum : ℕ) : ℝ) +
       (((ivs.map fun iv => tmXorGapStreamIntoTape.timeOf
         (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
           elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).sum : ℕ) : ℝ) +
       (((ivs.map fun iv => (tmDecodeCertifyInterval M).timeOf
         ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
           ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).sum : ℕ) : ℝ) +
       (((ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).sum : ℕ) : ℝ) +
       ((((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).sum : ℕ) : ℝ) +
       ((((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).sum : ℕ) : ℝ) +
       ((thm2SegStateEnc st0).length : ℝ) +
       ((p.R1 * (mulTimeBound M (2 * W) + W + 1) : ℕ) : ℝ) +
       (((p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length : ℕ) : ℝ) +
       (tmThm2FinishGaps.timeOf (N, (thm2OddPrimeState p.n).2) : ℝ) +
       ((listBitEnc natEnc (primeGapsUpTo N)).length : ℝ) +
       (((natEnc N).length + (natEnc thm2ThresholdN0).length + 1 : ℕ) : ℝ))) =O[atTop] thm2TimeTarget ε :=
    ((((((((((((((((((hInit.1.trans hDiv_T).add (hPD.1.trans hDiv_T)).add (hAux.1.trans hDiv_T)).add
      (hAux.2.2.1 ε hε)).add (hAux.2.2.2.1.trans hSp_T)).add (hAux.2.1.trans hDiv_T)).add hConvT).add
      (hElim.1 ε hε)).add (hXor.1 ε hε)).add (hBR.1 ε hε)).add (hSt.1 ε hε)).add (hSt.2.2.1 ε hε)).add
      (hSt.2.2.2.2.1 ε hε)).add (hInit.2.2.trans hDiv_T)).add hSegMul).add (hAux.2.2.2.2.2.2.2.trans hDiv_T)).add
      (hAux.2.2.2.2.1.trans hSp_T)).add (hAux.2.2.2.2.2.2.1.trans hSp_T)).add hTail
  refine IsBigO.trans (IsBigO.of_bound (C : ℝ) ?_) hSum
  filter_upwards [eventually_ge_atTop thm2ThresholdN0, thm2_runtime_data_spec] with N hN hData
  have h1 := (hC N hN hData.1).1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by dsimp only; apply_rules [add_nonneg, Nat.cast_nonneg])]
  have hcast := Nat.cast_le (α := ℝ).mpr h1
  push_cast at hcast ⊢
  linarith only [hcast]

/-- **Headline Working-Space Complexity of `tmTheorem2Gaps M`:**
For any sub-`n log n` multiplier `M` (`κ > 0`),
`((tmTheorem2Gaps M).spaceOf N : ℝ) =O[atTop] thm2SpaceTarget`. -/
theorem tmTheorem2Gaps_space_isBigO {κ : ℝ} (hκ : 0 < κ) {M : MulSpec}
    (hM : (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ))) :
    (fun N : ℕ => ((tmTheorem2Gaps M).spaceOf N : ℝ)) =O[atTop] thm2SpaceTarget := by
  obtain ⟨C, hC⟩ := tmTheorem2Gaps_time_space_decomposed M
  have hInit := thm2_initSegState_isBigO M hκ hM
  have hPD := thm2_computeParams_and_derived_isBigO M hκ hM
  have hAux := thm2_aux_machines_isBigO M hκ hM
  have hSt := thm2_state_lengths_isBigO M hκ hM
  have hConvS := thm2_compressedA_space_sup_isBigO hκ hM
  have hElim := thm2_elim_time_space_isBigO hκ hM thm2P_for thm2P_for_spec
  have hXor := thm2_gapTapeXor_time_space_isBigO hκ hM thm2T_for
    (thm2_runtime_data_spec.mono fun _ h => h.1) thm2P_for thm2P_for_spec
  have hBR := thm2_blockRepair_time_space_isBigO hκ hM thm2T'_for thm2F_for thm2PiBnd_for
    thm2Prev_for (fun N => (computeSieveParams N).n) (thm2_runtime_data_spec.mono fun _ h => h.2)
  have hDiv_S := isBigO_div_logSq_thm2Space
  have hSub4 := isBigO_N_rpow_polyLog_div_logSq (α := 1 / 4) (β := 4) (by norm_num)
  have hMulS : (fun N : ℕ =>
      let p := computeSieveParams N; let W := thm2WorkW p
      ((mulTimeBound M (2 * W) * maxPushCount M.tm + W : ℕ) : ℝ)) =O[atTop] thm2SpaceTarget := by
    obtain ⟨Cm, hCm1, _, hM_lin, _⟩ := mulTimeBound_global_bounds M hκ hM
    set Mp : ℝ := (maxPushCount M.tm : ℝ) + 1
    refine IsBigO.trans (IsBigO.trans (IsBigO.of_bound (10 ^ 9 * Cm * Mp) ?_) hSub4) hDiv_S
    filter_upwards [eventually_thm2Params_basic] with N hb
    set p := computeSieveParams N; set W := thm2WorkW p; set l1 := log1 (N : ℝ)
    rcases hb with ⟨hN, hl1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hW_hi, _, _, _, _, _⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have h2W : ((2 * W : ℕ) : ℝ) + 1 ≤ 9000 * l1 := by push_cast; linarith only [hW_hi, hl1]
    have hlog : Real.log (((2 * W : ℕ) : ℝ) + 2) + 1 ≤ 10000 * l1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < ((2 * W : ℕ) : ℝ) + 2 by positivity)
      linarith only [this, h2W, hl1]
    have hlog_nn : 0 ≤ Real.log (((2 * W : ℕ) : ℝ) + 2) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ((2 * W : ℕ) : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (2 * W)])
      linarith
    have hmul1 := mul_le_mul (mul_le_mul_of_nonneg_left h2W (by linarith only [hCm1])) hlog hlog_nn (by positivity)
    have h0 := hM_lin (2 * W)
    have hM2W : (mulTimeBound M (2 * W) : ℝ) ≤ 10 ^ 8 * Cm * l1 ^ 2 := by
      have hnn : 0 ≤ Cm * l1 ^ 2 := mul_nonneg (by linarith only [hCm1]) (sq_nonneg l1)
      linarith only [h0, hmul1, hnn, show Cm * (9000 * l1) * (10000 * l1) = 9 * 10 ^ 7 * (Cm * l1 ^ 2) by ring,
        show 10 ^ 8 * Cm * l1 ^ 2 = 10 ^ 8 * (Cm * l1 ^ 2) by ring]
    have hMp1 : 1 ≤ Mp := by dsimp only [Mp]; linarith [Nat.cast_nonneg (α := ℝ) (maxPushCount M.tm)]
    have hprod := mul_le_mul hM2W (show (maxPushCount M.tm : ℝ) ≤ Mp by dsimp only [Mp]; linarith) (Nat.cast_nonneg _) (by positivity)
    have hl24 : l1 ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := by
      have ha : l1 ^ 2 ≤ l1 ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
      exact le_trans ha (le_mul_of_one_le_left (pow_nonneg (by linarith) 4) hN14_ge1)
    have hW4 : (W : ℝ) ≤ 4000 * (Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) := by
      have ha : l1 ≤ l1 ^ 2 := by nlinarith only [hl1]
      have hb : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := le_trans ha hl24
      have hc := le_mul_of_one_le_left (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) (one_le_mul_of_one_le_of_one_le hCm1 hMp1)
      linarith only [hW_hi, hb, hc, show Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) = Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) by rfl]
    have hmul24 := mul_le_mul_of_nonneg_left hl24 (show 0 ≤ 10 ^ 8 * Cm * Mp by have := hCm1; positivity)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hnn : 0 ≤ Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) := by have := hCm1; positivity
    linarith only [hprod, hW4, hmul24, hnn,
      show 10 ^ 8 * Cm * l1 ^ 2 * Mp = 10 ^ 8 * Cm * Mp * l1 ^ 2 by ring,
      show 10 ^ 8 * Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) = 10 ^ 8 * (Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) by ring,
      show 10 ^ 9 * Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4) = 10 ^ 9 * (Cm * Mp * ((N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4)) by ring]
  have hTail : (fun N : ℕ => (((natEnc N).length + (natEnc thm2ThresholdN0).length + 1 : ℕ) : ℝ)) =O[atTop]
      thm2SpaceTarget := by
    refine IsBigO.trans (IsBigO.trans (IsBigO.of_bound ((natEnc thm2ThresholdN0).length + 10 : ℝ) ?_) hSub4) hDiv_S
    filter_upwards [eventually_thm2Params_basic] with N hb
    set l1 := log1 (N : ℝ)
    have hN : 1000 ≤ N := hb.1; have hl1 : 20000 ≤ l1 := hb.2.1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN14_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
    have hL : ((natEnc N).length : ℝ) ≤ 4 * l1 := by
      have h1 := PrimeFinTM2.NumberTheory.encodeNatBool_length_le_log_div_log2_add_one (by omega : 1 ≤ N)
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : l1 / Real.log 2 ≤ 2 * l1 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      dsimp only [l1, log1] at hdiv hl1 ⊢
      linarith
    have h1_B : l1 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := by
      have ha : l1 ≤ l1 ^ 4 := le_self_pow₀ (by linarith) (by decide)
      exact le_trans ha (le_mul_of_one_le_left (pow_nonneg (by linarith) 4) hN14_ge1)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have hB1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * l1 ^ 4 := le_trans (by linarith) h1_B
    nlinarith only [hL, h1_B, hB1, Nat.cast_nonneg (α := ℝ) (natEnc thm2ThresholdN0).length]
  have hSum : (fun N : ℕ =>
      let p := computeSieveParams N; let n0 := thm2SmallCutoffN0 p
      let st0 := thm2InitSegStateFn N; let W := thm2WorkW p
      let cp := thm2OuterConvParams p; let cpNear := thm2NearConvParams p
      let hp := genHigherPowerTriples p.n; let ivs := thm2AllIntervals p
      (((tmThm2InitSegState M).spaceOf N : ℝ) + ((tmComputeSieveParams M).spaceOf N : ℝ) +
       (tmThm2S0EpochsRev.spaceOf (n0, p.L1) : ℝ) +
       ((tmSliceS0Tape M).spaceOf (((p.W1, p.W2), p.B1), ((thm2SegOut N 0).1, thm2S0EpochsRev n0 p.L1)) : ℝ) +
       ((((Finset.range p.R1).sup fun s =>
         (tmEvalCompressedSegment M).spaceOf (((cp, cpNear), ((s, p.L1), (thm2NearE p, thm2NearL2 p))), hp)) : ℕ) : ℝ) +
       (((ivs.map fun iv => (tmEliminateOddSquares M).spaceOf (iv.1, (iv.1 + iv.2, thm2P_for N iv.1))).foldl max 0 : ℕ) : ℝ) +
       (((ivs.map fun iv => tmXorGapStreamIntoTape.spaceOf
         (thm2T_for N iv.1 iv.2, (((iv.1, (iv.2, p.W1)), (p.B1, (p.R2, p.irredF2))),
           elimOddSquares iv.1 (iv.1 + iv.2) (thm2P_for N iv.1)))).foldl max 0 : ℕ) : ℝ) +
       (((ivs.map fun iv => (tmDecodeCertifyInterval M).spaceOf
         ((((iv.1, iv.2), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, p.n))),
           ((thm2T'_for N iv.1 iv.2, thm2F_for N iv.1 iv.2), (thm2PiBnd_for N, thm2Prev_for N iv.1)))).foldl max 0 : ℕ) : ℝ) +
       (((ivs.map fun iv => (thm2IvInEnc (thm2IvInOf N iv)).length + 1).foldl max 0 : ℕ) : ℝ) +
       ((((List.range p.R1).map fun k => (thm2SegStateEnc (st0.1, thm2OddPrimeState ((k + 1) * p.L1))).length).foldl max 0 : ℕ) : ℝ) +
       ((((List.range p.R1).map fun s => (evalIntervalOutEnc (thm2SegOut N s)).length).foldl max 0 : ℕ) : ℝ) +
       ((thm2SegStateEnc st0).length : ℝ) +
       ((mulTimeBound M (2 * W) * maxPushCount M.tm + W : ℕ) : ℝ) +
       (((p.R1 + 1) * ((natEnc p.R1).length + 1) + (listBitEnc natEnc (List.range (p.R1 - 1))).length : ℕ) : ℝ) +
       (tmThm2FinishGaps.spaceOf (N, (thm2OddPrimeState p.n).2) : ℝ) +
       ((listBitEnc natEnc (primeGapsUpTo N)).length : ℝ) +
       (((natEnc N).length + (natEnc thm2ThresholdN0).length + 1 : ℕ) : ℝ))) =O[atTop] thm2SpaceTarget :=
    ((((((((((((((((hInit.2.1.trans hDiv_S).add (hPD.2.1.trans hDiv_S)).add (hAux.2.1.trans hDiv_S)).add
      hAux.2.2.2.1).add hConvS).add hElim.2).add hXor.2).add hBR.2).add hSt.2.1).add hSt.2.2.2.1).add
      hSt.2.2.2.2.2).add (hInit.2.2.trans hDiv_S)).add hMulS).add (hAux.2.2.2.2.2.2.2.trans hDiv_S)).add
      hAux.2.2.2.2.2.1).add hAux.2.2.2.2.2.2.1).add hTail
  refine IsBigO.trans (IsBigO.of_bound (C : ℝ) ?_) hSum
  filter_upwards [eventually_ge_atTop thm2ThresholdN0, thm2_runtime_data_spec] with N hN hData
  have h1 := (hC N hN hData.1).2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by dsimp only; apply_rules [add_nonneg, Nat.cast_nonneg])]
  have hcast := Nat.cast_le (α := ℝ).mpr h1
  push_cast at hcast ⊢
  linarith only [hcast]

end Theorem2MachineIrreducible

end PrimeFinTM2.TM2.Main




