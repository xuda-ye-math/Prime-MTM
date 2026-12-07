import PrimeFinTM2.LinearEnumeration.RecursiveEliminationMachine

/-!
# Recursive Elimination Correctness & Tree-Cost Accounting

Proves exact functional correctness and explicit recursion-tree time/space upper bounds for the
explicit-stack `FinTM2` recursive elimination machine `tmRecElim M` from `RecursiveEliminationMachine.lean`:

1. **`RecCtxValid N ctx`**: packages valid Theorem 1 context `(p, hp, piBnd, P_base)` for
   `thm1ThresholdN0 ≤ N`.
2. **`recNodeInterval p s t`**: deterministic interval `(X_t, L_t)` indexed by odd-multiplier
   tuple `t ∈ recTuples p.K` (with `RecInv p s t.length X_t L_t t.prod`).
3. **Single-frame oracle correctness**:
   - `thm1_evalLarge_sound`: `recEvalLargeFn` produces a valid tape encoding `thm1RemIndicator 3 A`
     on all non-flagged `W₂`-blocks, with sorted overflow flags `F` bounded by `evalCompressedIntervalFn_core`.
   - `thm1_extractXor_sound`: `recExtractXorFn` advances `thm1RemIndicator curA A` to
     `thm1RemIndicator (curA + 2) A`.
   - `thm1_decodeFrame_sound`: `recDecodeFrameFn` produces the exact certified gap-encoded prime stream
     `segPrimeGaps X L` with `aksRepairCount ≤ |flaggedW2Blocks| + |crowdedW2Blocks|`.
4. **Big-step explicit-stack induction (`recLoop_call_spec`)**:
   By strong induction on `p.K - t.prod * t.prod` (and inner induction on odd `curA < A`):
   - Exact fuel budget `4 * |recSubtreeNodes p.K t| - 2` (so root `fuel = 16 * p.K + 16` never exhausts).
   - Uniform intermediate state encoding length bound `recStateLenBound ctx s`.
   - Exact functional output: `tmRecElim_correct`.
   - Clean tape-independent tree-sum time & peak-space bounds: `tmRecElim_cost_bounds`.
-/

open Turing Computability
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.PrimeCounting PrimeFinTM2.TM2.PrimalityTesting
open PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Valid Context, Node Geometry, and Basic Bit-Length Helpers -/

/-- Valid Theorem 1 shared recursion context for `thm1ThresholdN0 ≤ N`. -/
structure RecCtxValid (N : ℕ) (ctx : RecCtx) : Prop where
  hN : thm1ThresholdN0 ≤ N
  hp_eq : ctx.1.1 = computeSieveParams N
  hhp_eq : ctx.1.2 = genHigherPowerTriples (thm1NPrime (computeSieveParams N))
  hpi_eq : ctx.2.1 = batchPrimeCountsRun (thm1NPrime (computeSieveParams N))
    (computeSieveParams N).W2 (thm1BatchT (computeSieveParams N))
  hPb_eq : ctx.2.2 = (thm2OddPrimeState (2 * (computeSieveParams N).L0)).2

/-- Canonical gap-encoded prime stream for `[X, X + L)` starting from `prev = 0`. -/
def segPrimeGaps (X L : ℕ) : List ℕ :=
  (gapEncodeFromPrev 0 ((List.range' X L).filter Nat.Prime)).2

lemma segPrimeGaps_gapDecode (X L : ℕ) (hX : 1 ≤ X) :
    gapDecode (segPrimeGaps X L) = (List.range' X L).filter Nat.Prime := by
  unfold segPrimeGaps
  have hpw : (List.range' X L).Pairwise (· < ·) := by
    rw [List.range'_eq_map_range]
    exact List.pairwise_lt_range.map (X + ·) (fun a b hab => by omega)
  refine gapDecode_gapEncodeFromPrev_zero (hpw.filter _) ?_
  intro p hp
  have hmem := (List.mem_filter.mp hp).1
  rw [List.mem_range'] at hmem
  omega

lemma segPrimeGaps_pairwise_lt (X L : ℕ) (hX : 1 ≤ X) :
    (gapDecode (segPrimeGaps X L)).Pairwise (· < ·) := by
  rw [segPrimeGaps_gapDecode X L hX]
  have hpw : (List.range' X L).Pairwise (· < ·) := by
    rw [List.range'_eq_map_range]
    exact List.pairwise_lt_range.map (X + ·) (fun a b hab => by omega)
  exact hpw.filter _

lemma segPrimeGaps_mem_iff {X L p : ℕ} (hX : 1 ≤ X) :
    p ∈ gapDecode (segPrimeGaps X L) ↔ X ≤ p ∧ p < X + L ∧ p.Prime := by
  rw [segPrimeGaps_gapDecode X L hX, List.mem_filter, List.mem_range']
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hp⟩; exact ⟨by omega, by omega, hp⟩
  · rintro ⟨h1, h2, hp⟩; exact ⟨⟨p - X, by omega, by omega⟩, hp⟩

/-- Deterministic interval `(X_t, L_t)` at recursion-tree tuple `t` (reversed path `[a_d, ..., a_1]`). -/
def recNodeInterval (p : SieveParams) (s : ℕ) : List ℕ → ℕ × ℕ
  | [] => (s * p.L0, p.L0)
  | a :: t =>
    let iv := recNodeInterval p s t
    thm1ChildInterval (thm1AlignUnit p) iv.1 iv.2 a

/-- Overflow flag list produced at interval `(X, L)`. -/
def recNodeFlags (ctx : RecCtx) (X L : ℕ) : List ℕ :=
  let p := ctx.1.1
  let ivp := thm1IntervalParamsFn (p, L)
  (evalCompressedIntervalFn ((ivp.1, ((X, L), ivp.2)), ctx.1.2)).2

/-- Subtree of `recTuples K0` rooted at tuple `t` (all tuples ending with suffix `t`). -/
noncomputable def recSubtreeNodes (K0 : ℕ) (t : List ℕ) : Finset (List ℕ) :=
  letI := Classical.decPred (fun u : List ℕ => ∃ pre, u = pre ++ t)
  (recTuples K0).filter (fun u => ∃ pre, u = pre ++ t)

/-- Odd multipliers `a ∈ [3, A)` scanned by a frame. -/
def oddStepsRange (A : ℕ) : Finset ℕ :=
  (Finset.range A).filter (fun a => Odd a ∧ 3 ≤ a)

lemma mem_oddStepsRange {A a : ℕ} :
    a ∈ oddStepsRange A ↔ Odd a ∧ 3 ≤ a ∧ a < A := by
  simp only [oddStepsRange, Finset.mem_filter, Finset.mem_range]; tauto

lemma mem_recSubtreeNodes {K0 : ℕ} {t u : List ℕ} :
    u ∈ recSubtreeNodes K0 t ↔ u ∈ recTuples K0 ∧ ∃ pre, u = pre ++ t := by
  unfold recSubtreeNodes; simp

lemma self_mem_recSubtreeNodes {K0 : ℕ} {t : List ℕ} (ht : t ∈ recTuples K0) :
    t ∈ recSubtreeNodes K0 t :=
  mem_recSubtreeNodes.mpr ⟨ht, [], rfl⟩

lemma child_mem_recTuples {K0 : ℕ} {t : List ℕ} {a : ℕ}
    (ht : t ∈ recTuples K0) (hK : 1 ≤ K0) (ha_odd : Odd a) (ha3 : 3 ≤ a) (ha_lt : a < thm1AM K0 t.prod) :
    a :: t ∈ recTuples K0 := by
  rw [mem_recTuples] at ht ⊢
  have hM : 1 ≤ t.prod := by
    have hpos : ∀ x ∈ t, 1 ≤ x := fun x hx => by have := (ht.1 x hx).2; omega
    clear ht hK ha_odd ha3 ha_lt
    induction t with
    | nil => simp
    | cons x xs ih =>
      simp only [List.prod_cons]
      exact Nat.mul_pos (hpos x (by simp)) (ih (fun y hy => hpos y (by simp [hy])))
  have hlt := thm1AM_branch_lt hK hM ha3 ha_lt
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨ha_odd, ha3⟩
    · exact ht.1 x hx'
  · simp only [List.prod_cons]
    have hmul : (a * t.prod) * (a * t.prod) = (t.prod * a) ^ 2 := by ring
    rw [hmul]; exact hlt

lemma recSubtreeNodes_child_subset {K0 : ℕ} {t : List ℕ} {a : ℕ} :
    recSubtreeNodes K0 (a :: t) ⊆ (recSubtreeNodes K0 t).erase t := by
  intro u hu
  rw [mem_recSubtreeNodes] at hu
  rcases hu with ⟨huT, pre, rfl⟩
  rw [Finset.mem_erase, mem_recSubtreeNodes]
  refine ⟨?_, huT, pre ++ [a], by simp [List.append_assoc]⟩
  intro heq
  have hlen := congrArg List.length heq
  simp at hlen; omega

lemma recSubtreeNodes_children_disjoint {K0 : ℕ} {t : List ℕ} {a1 a2 : ℕ} (hne : a1 ≠ a2) :
    Disjoint (recSubtreeNodes K0 (a1 :: t)) (recSubtreeNodes K0 (a2 :: t)) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_recSubtreeNodes] at hu1 hu2
  rcases hu1.2 with ⟨pre1, h1⟩
  rcases hu2.2 with ⟨pre2, h2⟩
  have heq : (pre1 ++ [a1]) ++ t = (pre2 ++ [a2]) ++ t := by
    simpa [List.append_assoc] using h1.symm.trans h2
  have hpre := List.append_inj_left' heq rfl
  have hlast : (pre1 ++ [a1]).getLast (by simp) = (pre2 ++ [a2]).getLast (by simp) := by
    simp [hpre]
  simp at hlast
  exact hne hlast

lemma recSubtreeNodes_card_sum_le {K0 : ℕ} {t : List ℕ} (ht : t ∈ recTuples K0) :
    ∑ a ∈ oddStepsRange (thm1AM K0 t.prod), (recSubtreeNodes K0 (a :: t)).card + 1 ≤
      (recSubtreeNodes K0 t).card := by
  have hdisj : (oddStepsRange (thm1AM K0 t.prod) : Set ℕ).PairwiseDisjoint
      (fun a => recSubtreeNodes K0 (a :: t)) :=
    fun _ _ _ _ hne => recSubtreeNodes_children_disjoint hne
  have hsub : (oddStepsRange (thm1AM K0 t.prod)).biUnion (fun a => recSubtreeNodes K0 (a :: t)) ⊆
      (recSubtreeNodes K0 t).erase t := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨a, _, hua⟩
    exact recSubtreeNodes_child_subset hua
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (self_mem_recSubtreeNodes ht)] at hcard1
  have hpos : 1 ≤ (recSubtreeNodes K0 t).card := Finset.card_pos.mpr ⟨t, self_mem_recSubtreeNodes ht⟩
  omega

lemma recSubtreeNodes_nil (K0 : ℕ) : recSubtreeNodes K0 [] = recTuples K0 := by
  ext u; simp [mem_recSubtreeNodes]

lemma listBitEnc_length_eq_sum {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs).length = 2 * (xs.map (fun x => (ea x).length)).sum + 2 * xs.length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    rw [listBitEnc]
    simp only [List.length_append, doubleBits_length, List.length_cons, List.length_nil,
      List.map_cons, List.sum_cons, ih]
    omega

lemma flatSyndromeTapeEnc_length (T : FlatSyndromeTape) :
    (flatSyndromeTapeEnc T).length = 4 * T.length := by
  rw [flatSyndromeTapeEnc, listBitEnc_length_eq_sum]
  have hsum : (T.map (fun b => (boolBitEnc b).length)).sum = T.length := by
    induction T with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      have hb : (boolBitEnc b).length = 1 := by cases b <;> rfl
      omega
  omega

lemma natListEnc_length_eq (xs : List ℕ) :
    (natListEnc xs).length = 2 * gapStreamBits xs := by
  rw [natListEnc, listBitEnc_length_eq_sum]
  have h : (xs.map (fun x => (natEnc x).length)).sum + xs.length = gapStreamBits xs := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, gapStreamBits_cons]
      have hsc : (scNatEnc x).length = (natEnc x).length := rfl
      omega
  dsimp only [natEnc] at h ⊢
  omega

lemma geometric_div9_sum_le (A : ℕ) :
    ∀ d : ℕ, 8 * (∑ j ∈ Finset.range d, A / 9 ^ j) ≤ 9 * A := by
  intro d
  induction d generalizing A with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hshift : ∑ j ∈ Finset.range d, A / 9 ^ (j + 1) = ∑ j ∈ Finset.range d, (A / 9) / 9 ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hshift, mul_add]
    have hih := ih (A / 9)
    have hdiv : 9 * (A / 9) ≤ A := Nat.mul_div_le A 9
    omega

/-! ## Section 2: `RecInv` Consequences & Single-Frame Oracle Correctness -/

lemma RecCtxValid.guard {N : ℕ} {ctx : RecCtx} (h : RecCtxValid N ctx) :
    thm1FastGuard N (computeSieveParams N) = true :=
  (thm1ThresholdN0_spec h.hN).2.2.2.2.1

lemma RecCtxValid.guard_facts {N : ℕ} {ctx : RecCtx} (h : RecCtxValid N ctx) :
    let p := computeSieveParams N
    4 ≤ p.K ∧ 1 ≤ p.L0 ∧ 1 ≤ p.W1 ∧ 2 ≤ p.W2 ∧ 1 ≤ p.W3 ∧
    1 ≤ p.R2 ∧ 1 ≤ p.R3 ∧ 1 ≤ p.B1 ∧ 1 ≤ p.B2 ∧
    p.B1 = 2 * p.R2 * p.R3 ∧
    p.W1 ≤ 2 ^ p.R2 - 1 ∧
    p.W1 ∣ p.W2 ∧ p.W2 ∣ p.W3 ∧
    1 ≤ thm1AlignUnit p ∧ thm1AlignUnit p ∣ p.L0 ∧
    (2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) ≤ p.L0 ∧
    Irreducible (natToPolyF2 p.irredF2) ∧ (natToPolyF2 p.irredF2).natDegree = p.R2 ∧
    (p.W2 / p.W1) * p.R3 ≤ p.W2 := by
  set p := computeSieveParams N
  have hg := (thm1FastGuard_eq_true_iff N p).mp h.guard
  rcases hg with ⟨_, _, _, hK4, _, _, _, hW1, hW2, hW3, _, _, hR2, hR3, _, hB1, hB2, hL0,
    _, hB1eq, _, _, _, _, hUL0, hUpos, hRound, _, _, _, _, _, _, _, _, _, hqR3⟩
  have hW1R2 : p.W1 ≤ 2 ^ p.R2 - 1 := by
    have hR2eq : p.R2 = max 2 ((natEnc p.W1).length + 1) := computeSieveParams_R2_eq N
    have hlt1 : p.W1 < 2 ^ (natEnc p.W1).length := TapeSubroutines.lt_two_pow_natEnc_length p.W1
    have hle2 : 2 ^ (natEnc p.W1).length ≤ 2 ^ p.R2 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hIrr := computeSieveParams_irredF2_spec N
  exact ⟨hK4, by omega, hW1, hW2, hW3, by omega, hR3, hB1, hB2, hB1eq, hW1R2,
    computeSieveParams_W1_dvd_W2 N, computeSieveParams_W2_dvd_W3 N,
    hUpos, hUL0, hRound, hIrr.2.2.1, hIrr.2.2.2, hqR3⟩

lemma recNodeInterval_inv {N : ℕ} {ctx : RecCtx} {s : ℕ}
    (hctx : RecCtxValid N ctx) (hs_lo : 2 ≤ s) (hs_hi : s < (computeSieveParams N).K) :
    ∀ {t : List ℕ}, t ∈ recTuples (computeSieveParams N).K →
      RecInv (computeSieveParams N) s t.length
        (recNodeInterval (computeSieveParams N) s t).1
        (recNodeInterval (computeSieveParams N) s t).2 t.prod := by
  set p := computeSieveParams N
  rcases hctx.guard_facts with ⟨hK4, hL0, _, _, _, _, _, _, _, _, _, _, _, hUpos, hUL0, hRound, _, _, _⟩
  intro t
  induction t with
  | nil =>
    intro _
    simpa [recNodeInterval] using thm1RecInv_root hK4 hUL0 hL0 hs_lo hs_hi
  | cons a rest ih =>
    intro hmem
    rw [mem_recTuples] at hmem
    have hrest : rest ∈ recTuples p.K := by
      rw [mem_recTuples]
      refine ⟨fun x hx => hmem.1 x (by simp [hx]), ?_⟩
      have ha3 : 3 ≤ a := (hmem.1 a (by simp)).2
      have hprod_le : rest.prod ≤ (a :: rest).prod := by
        simp only [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul hprod_le hprod_le) hmem.2
    have hinv := ih hrest
    have ha_odd : Odd a := (hmem.1 a (by simp)).1
    have ha3 : 3 ≤ a := (hmem.1 a (by simp)).2
    have ha_lt : a < thm1AM p.K rest.prod := by
      by_contra hge
      push Not at hge
      have h1 := thm1AM_mul_sq_ge (K0 := p.K) hinv.hM_pos
      have h2 : (rest.prod * thm1AM p.K rest.prod) ^ 2 ≤ (rest.prod * a) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left rest.prod hge) 2
      have h3 : (a :: rest).prod * (a :: rest).prod = (rest.prod * a) ^ 2 := by
        simp only [List.prod_cons]; ring
      have h4 := hmem.2
      omega
    have hch := (thm1RecInv_child hinv hK4 hUpos hUL0 hRound ha_odd ha3 ha_lt).1
    simpa [recNodeInterval, List.length_cons, List.prod_cons, Nat.mul_comm] using hch

lemma RecCtxValid.evalPrec {N : ℕ} {ctx : RecCtx} {s d X L M : ℕ}
    (hctx : RecCtxValid N ctx) (hinv : RecInv (computeSieveParams N) s d X L M) :
    let p := computeSieveParams N
    let n' := thm1NPrime p
    let A := (4 * n' + 2) * 2 ^ (p.B2 * p.R4)
    EvalIntervalPrec (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) n' A A A := by
  set p := computeSieveParams N
  have hK4 : 4 ≤ p.K := hctx.guard_facts.1
  have hL_hi : L ≤ 2 * p.L0 :=
    le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos)) (hinv.hL_le_two_L0 (by omega))
  exact thm1FastGuard_implies_evalPrec N hctx.guard hinv.hU_X hinv.hU_L hinv.hL_ge_U
    hinv.hL_ge_L0_div_K hL_hi hinv.hXL_le_n' hinv.hX_lt_KL

lemma RecCtxValid.evalSizeHyp {N : ℕ} {ctx : RecCtx} {s d X L M : ℕ}
    (hctx : RecCtxValid N ctx) (hinv : RecInv (computeSieveParams N) s d X L M) :
    let p := computeSieveParams N
    EvalIntervalSizeHyp (thm1OuterConvParams p L) (thm1NearConvParams p L)
      X L (thm1NearE p) (thm1NearL2 p L) (thm1WorkW p)
      (PrimeMTM.rho p.W1) (PrimeMTM.rho p.W3) (genHigherPowerTriples (thm1NPrime p)) := by
  set p := computeSieveParams N
  have hK4 : 4 ≤ p.K := hctx.guard_facts.1
  have hL_hi : L ≤ 2 * p.L0 :=
    le_trans (Nat.le_mul_of_pos_right L (Nat.mul_pos hinv.hM_pos hinv.hM_pos)) (hinv.hL_le_two_L0 (by omega))
  exact thm1FastGuard_implies_evalSizeHyp N hctx.guard hinv.hU_X hinv.hU_L hinv.hL_ge_U
    hinv.hL_ge_L0_div_K hL_hi hinv.hXL_le_n' hinv.hX_lt_KL

lemma RecCtxValid.piBnd_spec {N : ℕ} {ctx : RecCtx} (hctx : RecCtxValid N ctx) :
    let p := computeSieveParams N
    ctx.2.1.length = thm1NPrime p / p.W2 ∧
    (∀ j < ctx.2.1.length, ctx.2.1.getD j 0 = PrimeMTM.primePi ((j + 1) * p.W2 - 1)) ∧
    (∀ x ∈ ctx.2.1, (natEnc x).length ≤ thm1WorkW p) ∧
    (natEnc ctx.2.1.length).length + 1 ≤ thm1WorkW p := by
  set p := computeSieveParams N
  have hbp := thm1FastGuard_implies_batch_preconds N p hctx.guard
  have hEq : ctx.2.1 = (List.range (thm1NPrime p / p.W2)).map (fun j => PrimeMTM.primePi ((j + 1) * p.W2 - 1)) := by
    rw [hctx.hpi_eq]
    exact batchPrimeCountsRun_eq hbp.1 hbp.2.1 hbp.2.2.2.1 hbp.2.2.2.2.1 hbp.2.2.2.2.2
  have hlen : ctx.2.1.length = thm1NPrime p / p.W2 := by rw [hEq, List.length_map, List.length_range]
  have hget : ∀ j < ctx.2.1.length, ctx.2.1.getD j 0 = PrimeMTM.primePi ((j + 1) * p.W2 - 1) := by
    intro j hj; rw [hEq] at hj ⊢
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hn'W : (natEnc (thm1NPrime p)).length + 1 ≤ thm1WorkW p := by
    unfold thm1WorkW thm1ConvBitN; omega
  have helem : ∀ x ∈ ctx.2.1, (natEnc x).length ≤ thm1WorkW p := by
    intro x hx; rw [hEq] at hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hjlt : j < thm1NPrime p / p.W2 := List.mem_range.mp hj
    have hval : PrimeMTM.primePi ((j + 1) * p.W2 - 1) ≤ thm1NPrime p := by
      have hle : (j + 1) * p.W2 - 1 ≤ thm1NPrime p := by
        have h1 : (j + 1) * p.W2 ≤ (thm1NPrime p / p.W2) * p.W2 := Nat.mul_le_mul_right p.W2 hjlt
        have h2 : (thm1NPrime p / p.W2) * p.W2 ≤ thm1NPrime p := Nat.div_mul_le_self _ _
        omega
      have hpi_le : PrimeMTM.primePi ((j + 1) * p.W2 - 1) ≤ (j + 1) * p.W2 - 1 := by
        unfold PrimeMTM.primePi
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      exact le_trans hpi_le hle
    exact le_trans (natEnc_length_mono hval) (by omega)
  have hlenW : (natEnc ctx.2.1.length).length + 1 ≤ thm1WorkW p := by
    rw [hlen]
    exact le_trans (Nat.add_le_add_right (natEnc_length_mono (Nat.div_le_self _ _)) 1) hn'W
  exact ⟨hlen, hget, helem, hlenW⟩

/-- Tape soundness predicate: `T` has length `(L / W₁) * B₁` and encodes `thm1RemIndicator curA A`
on every `W₁`-subblock inside every non-flagged `W₂`-block. -/
def RecTapeSound (p : SieveParams) (X L curA A : ℕ) (T : FlatSyndromeTape) (F : List ℕ) : Prop :=
  T.length = (L / p.W1) * p.B1 ∧
  ∀ k < L / p.W2, X / p.W2 + k ∉ F →
    ∀ i < p.W2 / p.W1, ∀ t < p.B1,
      T.getD ((k * (p.W2 / p.W1) + i) * p.B1 + t) false =
        syndromeBit p.W1 p.R2 p.irredF2 t
          (fun u => thm1RemIndicator curA A (X + (k * (p.W2 / p.W1) + i) * p.W1 + u))

/-- **Mode-0 (`CALL`) Soundness**: `recEvalLargeFn` yields a valid frame with
`RecTapeSound p X L 3 A T1 F`, sorted flags `F` of bit-length `≤ thm1WorkW p`, and overflow bound. -/
theorem thm1_evalLarge_sound {N : ℕ} {ctx : RecCtx} {s d X L M : ℕ}
    (hctx : RecCtxValid N ctx) (hinv : RecInv (computeSieveParams N) s d X L M)
    (hX_base : 2 * (computeSieveParams N).L0 ≤ X) :
    let p := computeSieveParams N
    let fr := recEvalLargeFn (ctx, ((X, L), M))
    fr.1 = [X, L, M, thm1AM p.K M, 3] ∧
    fr.2.2 = recNodeFlags ctx X L ∧
    fr.2.2.Pairwise (· < ·) ∧
    (∀ f ∈ fr.2.2, (natEnc f).length ≤ thm1WorkW p) ∧
    (fr.2.2.length : ℝ) ≤
      72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) * (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) /
        ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2 ∧
    RecTapeSound p X L 3 (thm1AM p.K M) fr.2.1 fr.2.2 := by
  set p := computeSieveParams N
  rcases hctx.guard_facts with ⟨hK4, hL0, hW1, hW2, hW3, hR2, hR3, hB1, hB2, hB1eq, _, hW1W2, hW2W3, hUpos, hUL0, _, _, _, _⟩
  change 4 ≤ p.K at hK4; change 1 ≤ p.L0 at hL0; change 1 ≤ p.W1 at hW1; change 2 ≤ p.W2 at hW2
  change 1 ≤ p.W3 at hW3; change 1 ≤ p.B1 at hB1; change 1 ≤ p.B2 at hB2
  change p.W1 ∣ p.W2 at hW1W2; change p.W2 ∣ p.W3 at hW2W3; change thm1AlignUnit p ∣ p.L0 at hUL0
  have hPrec := hctx.evalPrec hinv
  have hhp : ∀ m < X + L, ctx.1.2.count m = higherPowerCount m := by
    intro m hm
    rw [hctx.hhp_eq]
    exact genHigherPowerTriples_count (lt_of_lt_of_le hm hinv.hXL_le_n')
  have hCor := tmEvalCompressedInterval_correct
    (thm1OuterConvParams p L) (thm1NearConvParams p L)
    X L (thm1NearE p) (thm1NearL2 p L) (thm1NPrime p) _ _ _ ctx.1.2 hPrec hhp
  have hOv := tmEvalCompressedInterval_overflow_le
    (thm1OuterConvParams p L) (thm1NearConvParams p L)
    X L (thm1NearE p) (thm1NearL2 p L) (thm1NPrime p) _ _ _ ctx.1.2 hPrec hhp
  have hXLW : (natEnc (X + L)).length ≤ thm1WorkW p := by
    have h1 : (natEnc (X + L)).length ≤ (natEnc (thm1NPrime p)).length :=
      natEnc_length_mono hinv.hXL_le_n'
    unfold thm1WorkW thm1ConvBitN; omega
  have hW_pos : 1 ≤ thm1WorkW p := by unfold thm1WorkW; omega
  have hFlagBits := evalCompressedIntervalFn_flags_bitlen_le
    (thm1OuterConvParams p L) (thm1NearConvParams p L)
    X L (thm1NearE p) (thm1NearL2 p L) (thm1WorkW p) ctx.1.2 hW_pos hXLW
  have hW2X : p.W2 ∣ X := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_X)
  have hW2L : p.W2 ∣ L := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L)
  have hW1L : p.W1 ∣ L := dvd_trans hW1W2 hW2L
  have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1W2
  have hcpW1 : cpW1 (thm1OuterConvParams p L) = p.W1 := rfl
  have hcpW2 : cpW2 (thm1OuterConvParams p L) = p.W2 := rfl
  have hcpB1 : cpB1 (thm1OuterConvParams p L) = p.B1 := rfl
  have hcpB2 : cpB2 (thm1OuterConvParams p L) = p.B2 := rfl
  have hcpR2 : cpR2 (thm1OuterConvParams p L) = p.R2 := rfl
  have hcpR4 : cpR4 (thm1OuterConvParams p L) = p.R4 := rfl
  have hcpPf2 : cpPf2 (thm1OuterConvParams p L) = p.irredF2 := rfl
  rw [hcpW1, hcpW2, hcpB1, hcpR2, hcpPf2] at hCor
  rw [hcpB2, hcpR4, hcpW1] at hOv
  have hA3 : 3 ≤ thm1AM p.K M := thm1AM_ge_three p.K M
  have hK_le : p.K ≤ (M * thm1AM p.K M) ^ 2 := thm1AM_mul_sq_ge hinv.hM_pos
  have hX3 : 3 ≤ X := by
    have hL0_ge2 : 2 ≤ p.L0 := by
      have hU2 : 2 ≤ thm1AlignUnit p := by
        unfold thm1AlignUnit
        have hbw : 1 ≤ p.B2 * p.W3 := Nat.mul_pos hB2 hW3
        have hr : 2 * p.B2 * p.W3 = 2 * (p.B2 * p.W3) := by ring
        clear * - hbw hr; omega
      exact le_trans hU2 (Nat.le_of_dvd hL0 hUL0)
    clear * - hX_base hL0_ge2; omega
  have hP_dec : gapDecode ctx.2.2 = thm2OddPrimesBelow (2 * p.L0) := by
    rw [hctx.hPb_eq]; exact gapDecode_thm2OddPrimeState (2 * p.L0)
  have hE_mem : ∀ x ∈ gapDecode (elimOddSquaresFrom (thm1AM p.K M) X (X + L) ctx.2.2), X ≤ x ∧ x < X + L :=
    gapDecode_elimOddSquaresFrom_mem_Ico (thm1AM p.K M) X (X + L) ctx.2.2
  have hXor := tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2 hW1 hW1L
    _ hCor.2.1 (elimOddSquaresFrom (thm1AM p.K M) X (X + L) ctx.2.2) hE_mem
  have hFrEq : recEvalLargeFn (ctx, ((X, L), M)) =
      ([X, L, M, thm1AM p.K M, 3],
       (xorGapStreamIntoTapeFn
         ((evalCompressedIntervalFn (((thm1OuterConvParams p L, thm1NearConvParams p L),
           ((X, L), (thm1NearE p, thm1NearL2 p L))), ctx.1.2)).1,
          (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))),
           elimOddSquaresFrom (thm1AM p.K M) X (X + L) ctx.2.2)),
        (evalCompressedIntervalFn (((thm1OuterConvParams p L, thm1NearConvParams p L),
          ((X, L), (thm1NearE p, thm1NearL2 p L))), ctx.1.2)).2)) := by
    unfold recEvalLargeFn thm1IntervalParamsFn; dsimp only; rw [hctx.hp_eq]
  rw [hFrEq]
  refine ⟨rfl, by unfold recNodeFlags thm1IntervalParamsFn; dsimp only; rw [hctx.hp_eq],
    hCor.1, hFlagBits, hOv, hXor.1, fun k hk hnotF i hi t ht => ?_⟩
  set idx := k * (p.W2 / p.W1) + i
  have hidx_lt : idx < L / p.W1 := by
    have hdiv : L / p.W1 = (L / p.W2) * (p.W2 / p.W1) := by
      have h1 : L = (L / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
      conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1
    rw [hdiv]; dsimp only [idx]
    have h1 : k * (p.W2 / p.W1) + i < (k + 1) * (p.W2 / p.W1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk)
  have hblk_eq : (X + idx * p.W1) / p.W2 = X / p.W2 + k := by
    have hXeq : X = (X / p.W2) * p.W2 := (Nat.div_mul_cancel hW2X).symm
    have hidxW1 : idx * p.W1 = k * p.W2 + i * p.W1 := by dsimp only [idx]; rw [Nat.add_mul, mul_assoc, hqW1]
    have hsum : X + idx * p.W1 = (X / p.W2 + k) * p.W2 + i * p.W1 := by
      rw [hidxW1]
      conv_lhs => rw [hXeq]
      ring
    have hiW1_lt : i * p.W1 < p.W2 := by
      have h2 := Nat.mul_le_mul_right p.W1 (show i + 1 ≤ p.W2 / p.W1 by clear * - hi; omega)
      rw [hqW1] at h2
      have h3 : (i + 1) * p.W1 = i * p.W1 + p.W1 := by ring
      clear * - h2 h3 hW1; omega
    rw [hsum, mul_comm (X / p.W2 + k) p.W2, Nat.mul_add_div (by clear * - hW2; omega), Nat.div_eq_of_lt hiW1_lt, add_zero]
  rw [hXor.2 idx hidx_lt t ht, hCor.2.2 idx hidx_lt (by rw [hblk_eq]; exact hnotF) t ht, syndromeBit_xor]
  unfold syndromeBit
  refine congrArg (fun m => decide (m % 2 = 1)) (Finset.sum_congr rfl fun u hu => ?_)
  have hu_lt : u < p.W1 := Finset.mem_range.mp hu
  have hm_lt : X + idx * p.W1 + u < X + L := by
    have h1 : (idx + 1) * p.W1 ≤ L := by
      have := Nat.mul_le_mul_right p.W1 (show idx + 1 ≤ L / p.W1 by clear * - hidx_lt; omega)
      rwa [Nat.div_mul_cancel hW1L] at this
    have h2 : (idx + 1) * p.W1 = idx * p.W1 + p.W1 := by ring
    clear * - h1 h2 hu_lt; omega
  have hbit := oddSquarePrimeIndicator_xor_largeElim_eq hX3 hinv.hM_pos hA3 hK_le
    (hinv.hXL_le_two_n' (by clear * - hK4; omega)) hP_dec (X + idx * p.W1 + u) (by omega) hm_lt
  exact congrArg (fun b => if b && FiniteFields.evalChannelPhi ((u, t), (p.R2, p.irredF2)) then 1 else 0) hbit

/-- **Single-Multiplier XOR Soundness (`STEP` base-tape or `RET` recursive):**
XORing `recExtractXorFn ((p, ((X, L), curA)), (T, G_a))` advances `RecTapeSound` from `curA` to `curA + 2`! -/
theorem thm1_extractXor_sound {N : ℕ} {ctx : RecCtx} {s d X L M curA : ℕ}
    {T : FlatSyndromeTape} {F G_a : List ℕ}
    (hctx : RecCtxValid N ctx) (hinv : RecInv (computeSieveParams N) s d X L M)
    (hOdd : Odd curA) (h3 : 3 ≤ curA) (hLt : curA < thm1AM (computeSieveParams N).K M)
    (hSound : RecTapeSound (computeSieveParams N) X L curA (thm1AM (computeSieveParams N).K M) T F)
    (hG_pw : (gapDecode G_a).Pairwise (· < ·))
    (hG_oddPr : ∀ q ∈ gapDecode G_a, q.Prime ∧ q ≠ 2)
    (hG_cov : ∀ q : ℕ, q.Prime → q ≠ 2 → X ≤ curA ^ 2 * q → curA ^ 2 * q < X + L → q ∈ gapDecode G_a) :
    RecTapeSound (computeSieveParams N) X L (curA + 2) (thm1AM (computeSieveParams N).K M)
      (recExtractXorFn ((computeSieveParams N, ((X, L), curA)), (T, G_a))) F := by
  set p := computeSieveParams N
  rcases hctx.guard_facts with ⟨_, _, hW1, hW2, _, _, _, _, _, _, _, hW1W2, hW2W3, _, _, _, _, _, _⟩
  have hW2L : p.W2 ∣ L := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L)
  have hW1L : p.W1 ∣ L := dvd_trans hW1W2 hW2L
  have hqW1 : (p.W2 / p.W1) * p.W1 = p.W2 := Nat.div_mul_cancel hW1W2
  have hE_mem : ∀ x ∈ gapDecode (extractRunGaps curA X (X + L) G_a), X ≤ x ∧ x < X + L :=
    gapDecode_extractRunGaps_mem_Ico (by omega) G_a
  have hXor := tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2 hW1 hW1L
    T hSound.1 (extractRunGaps curA X (X + L) G_a) hE_mem
  unfold recExtractXorFn
  refine ⟨hXor.1, fun k hk hnotF i hi t ht => ?_⟩
  set idx := k * (p.W2 / p.W1) + i
  have hidx_lt : idx < L / p.W1 := by
    have hdiv : L / p.W1 = (L / p.W2) * (p.W2 / p.W1) := by
      have h1 : L = (L / p.W2) * (p.W2 / p.W1) * p.W1 := by rw [mul_assoc, hqW1, Nat.div_mul_cancel hW2L]
      conv_lhs => rw [h1]; exact Nat.mul_div_cancel _ hW1
    rw [hdiv]; dsimp only [idx]
    have h1 : k * (p.W2 / p.W1) + i < (k + 1) * (p.W2 / p.W1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hk)
  rw [hXor.2 idx hidx_lt t ht, hSound.2 k hk hnotF i hi t ht, syndromeBit_xor]
  unfold syndromeBit
  refine congrArg (fun m => decide (m % 2 = 1)) (Finset.sum_congr rfl fun u hu => ?_)
  have hu_lt : u < p.W1 := Finset.mem_range.mp hu
  have hm_lt : X + idx * p.W1 + u < X + L := by
    have h1 : (idx + 1) * p.W1 ≤ L := by
      have := Nat.mul_le_mul_right p.W1 (show idx + 1 ≤ L / p.W1 by omega)
      rwa [Nat.div_mul_cancel hW1L] at this
    have h2 : (idx + 1) * p.W1 = idx * p.W1 + p.W1 := by ring
    omega
  have hbit := remOddSq_xor_singleA_eq hOdd h3 hLt hG_pw hG_oddPr hG_cov
    (X + idx * p.W1 + u) (by omega) hm_lt
  exact congrArg (fun b => if b && FiniteFields.evalChannelPhi ((u, t), (p.R2, p.irredF2)) then 1 else 0) hbit

/-- **Frame Decode-Certify Soundness**: when `A ≤ curA`, `recDecodeFrameFn` returns `segPrimeGaps X L`
and `aksRepairCount` is bounded by `|flaggedW2Blocks| + |crowdedW2Blocks|`. -/
theorem thm1_decodeFrame_sound {N : ℕ} {ctx : RecCtx} {s d X L M curA : ℕ}
    {T : FlatSyndromeTape} {F : List ℕ}
    (hctx : RecCtxValid N ctx) (hinv : RecInv (computeSieveParams N) s d X L M)
    (hle : thm1AM (computeSieveParams N).K M ≤ curA)
    (hF_pw : F.Pairwise (· < ·))
    (hSound : RecTapeSound (computeSieveParams N) X L curA (thm1AM (computeSieveParams N).K M) T F) :
    let p := computeSieveParams N
    let dIn : DecodeIntervalInput := ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0)))
    recDecodeFrameFn (ctx, ((X, L), (T, F))) = segPrimeGaps X L ∧
    aksRepairCount dIn ≤ (flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card := by
  set p := computeSieveParams N
  rcases hctx.guard_facts with ⟨hK4, _, hW1, hW2, _, hR2, hR3, _, _, hB1eq, hW1R2, hW1W2, hW2W3, _, _, _, hIrr, hDeg, _⟩
  have hW2X : p.W2 ∣ X := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_X)
  have hW2L : p.W2 ∣ L := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L)
  have hpi := hctx.piBnd_spec
  have hPiLen : X / p.W2 + L / p.W2 ≤ ctx.2.1.length := by
    rw [hpi.1]
    have hsum : (X / p.W2 + L / p.W2) * p.W2 = X + L := by
      rw [Nat.add_mul, Nat.div_mul_cancel hW2X, Nat.div_mul_cancel hW2L]
    have hle' := hinv.hXL_le_n'
    rw [← hsum] at hle'
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hle'
  have hTlen : T.length = (L / p.W1) * (2 * p.R2 * p.R3) := by rw [← hB1eq]; exact hSound.1
  have hTsound : ∀ k < L / p.W2, X / p.W2 + k ∉ F →
      ∀ i < p.W2 / p.W1, ∀ t < 2 * p.R2 * p.R3,
        T.getD ((k * (p.W2 / p.W1) + i) * (2 * p.R2 * p.R3) + t) false =
          syndromeBit p.W1 p.R2 p.irredF2 t (fun u => decide (X + (k * (p.W2 / p.W1) + i) * p.W1 + u).Prime) := by
    intro k hk hnotF i hi t ht
    rw [← hB1eq] at ht ⊢
    rw [hSound.2 k hk hnotF i hi t ht]
    unfold syndromeBit
    refine congrArg (fun m => decide (m % 2 = 1)) (Finset.sum_congr rfl fun u _ => ?_)
    simp only [thm1RemIndicator_done hle]
  have hCor := tmDecodeCertifyInterval_correct (clipN := X + L) (prev := 0)
    hIrr hDeg hR2 hR3 hW1 hW1R2 hW1W2 (by omega) hW2X hW2L hTlen hTsound hF_pw hPiLen hpi.2.1
  have hmin : min (X + L) (X + L + 1) - X = L := by omega
  refine ⟨?_, hCor.2⟩
  unfold recDecodeFrameFn segPrimeGaps
  dsimp only
  rw [hctx.hp_eq, hCor.1, hmin]

/-! ## Section 3: Pure Tape-Independent Per-Node Cost Bounds & State Size Bounds -/

/-- Pure upper bound on `F.length` from `tmEvalCompressedInterval_overflow_le` (uniform in `(X, L)`). -/
noncomputable def recMaxFlagsBound (p : SieveParams) : ℕ :=
  Nat.floor (72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) * (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) /
    ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2) + 1

/-- Uniform upper bound on the encoded size of ANY reachable `RecLoopSt` during `Rec(s * L₀, L₀, 1)`. -/
noncomputable def recStateLenBound (ctx : RecCtx) (s : ℕ) : ℕ :=
  let p := ctx.1.1
  let n' := thm1NPrime p
  let maxGaps := (recTuples p.K).sup (fun t =>
    (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length)
  let stackMeta := 100 * (thm1WorkW p + 1) * (thm1WorkW p + 1)
  let stackTapes := 40 * (p.L0 / p.W1 + 1) * (p.B1 + 1) + 20 * (thm1WorkW p + 1)
  let stackFlags := 10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1) + 1)
  30 * ((recCtxEnc ctx).length + stackMeta + stackTapes + stackFlags + maxGaps +
        (natEnc (16 * p.K + 16)).length + (natEnc n').length + 100)

/-- Pure tape-independent time bound for `tmRecExtractXor M` at `(p, X, L, a, gs)`. -/
noncomputable def recExXorUpperT (M : MulSpec) (p : SieveParams) (X L a : ℕ) (gs : List ℕ) : ℕ :=
  let E := extractRunGaps a X (X + L) gs
  let W := thm1WorkW p; let Ws := thm1WorkWs p
  extractRunTimeBound M a X (X + L) gs +
  ((L / p.W1 + 1) * (p.B1 + 1) + W ^ 2 + gapStreamSqBits E +
    gapStreamBits E * Ws + (E.length + 1) * (p.B1 + 1) * Ws ^ 3) +
  (paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
  4 * (L / p.W1) * p.B1 + (natListEnc gs).length + (natListEnc E).length + 1

/-- Pure tape-independent space bound for `tmRecExtractXor M` at `(p, X, L, a, gs)`. -/
noncomputable def recExXorUpperS (M : MulSpec) (p : SieveParams) (X L a : ℕ) (gs : List ℕ) : ℕ :=
  let E := extractRunGaps a X (X + L) gs
  let W := thm1WorkW p; let Ws := thm1WorkWs p
  extractRunSpaceBound M a X (X + L) gs +
  ((L / p.W1 + 1) * (p.B1 + 1) + W + gapStreamBits E +
    (E.length + 1) * (p.B1 + 1) + (p.B1 + 1) * Ws) +
  (paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
  4 * (L / p.W1) * p.B1 + (natListEnc gs).length + (natListEnc E).length + 1

/-- Pure tape-independent time bound for `tmRecDecodeFrame M` at `(ctx, X, L)`. -/
noncomputable def recDecUpperT (M : MulSpec) (ctx : RecCtx) (X L : ℕ) : ℕ :=
  let p := ctx.1.1
  let F := recNodeFlags ctx X L
  let W := thm1WorkW p; let Wloc := thm1WorkWs p + (natEnc p.W2).length
  let numAksBnd := (flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card
  let Kbase := (L / p.W1 + 1) * ((p.R2 + 1) * (p.R3 + 1) + (p.R3 + 1) * Wloc) +
    (L / p.W2 + 1) * W + (ctx.2.1.length + F.length + 1) * W + W ^ 2
  ((L / p.W1 + 1) * (p.R2 + p.R3 + 1) ^ 7 + Kbase + mulTimeBound M (2 * W) +
    numAksBnd * ((p.W2 + 1) * W ^ 27 * (mulTimeBound M (2 * W) + 1))) +
  (recCtxEnc ctx).length + 4 * (L / p.W1) * p.B1 + (natListEnc F).length +
  (natListEnc (segPrimeGaps X L)).length + W + 1

/-- Pure tape-independent space bound for `tmRecDecodeFrame M` at `(ctx, X, L)`. -/
noncomputable def recDecUpperS (M : MulSpec) (ctx : RecCtx) (X L : ℕ) : ℕ :=
  let p := ctx.1.1
  let F := recNodeFlags ctx X L
  let W := thm1WorkW p; let Wloc := thm1WorkWs p + (natEnc p.W2).length
  let numAksBnd := (flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card
  let Kbase := (L / p.W1 + 1) * ((p.R2 + 1) * (p.R3 + 1) + (p.R3 + 1) * Wloc) +
    (L / p.W2 + 1) * W + (ctx.2.1.length + F.length + 1) * W + W ^ 2
  (Kbase + (p.W2 + 1) * W + W ^ 27 + mulSpace M (2 * W) + numAksBnd * ((p.W2 + 1) * Wloc)) +
  (recCtxEnc ctx).length + 4 * (L / p.W1) * p.B1 + (natListEnc F).length +
  (natListEnc (segPrimeGaps X L)).length + W + 1

/-- Pure per-node oracle time charge for node `t ∈ recTuples p.K` of segment `s`. -/
noncomputable def recNodeOracleTime (M : MulSpec) (ctx : RecCtx) (s : ℕ) (t : List ℕ) : ℕ :=
  let p := ctx.1.1
  let iv := recNodeInterval p s t
  let X := iv.1; let L := iv.2; let M_val := t.prod
  let A := thm1AM p.K M_val
  let U := thm1AlignUnit p
  (tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) +
  recDecUpperT M ctx X L +
  ∑ a ∈ oddStepsRange A,
    let ch := thm1ChildInterval U X L a
    (tmNatMul M).timeOf (p.B2, p.W3) +
    (tmThm1ChildInterval M).timeOf ((U, a), (X, L)) +
    (if ch.1 + ch.2 ≤ 2 * p.L0 then
       recExXorUpperT M p X L a ctx.2.2
     else
       (tmNatMul M).timeOf (M_val, a) + recExXorUpperT M p X L a (segPrimeGaps ch.1 ch.2))

/-- Pure per-node oracle peak-space charge for node `t ∈ recTuples p.K` of segment `s`. -/
noncomputable def recNodeOracleSpace (M : MulSpec) (ctx : RecCtx) (s : ℕ) (t : List ℕ) : ℕ :=
  let p := ctx.1.1
  let iv := recNodeInterval p s t
  let X := iv.1; let L := iv.2; let M_val := t.prod
  let A := thm1AM p.K M_val
  let U := thm1AlignUnit p
  max ((tmRecEvalLarge M).spaceOf (ctx, ((X, L), M_val)))
    (max (recDecUpperS M ctx X L)
      ((oddStepsRange A).sup (fun a =>
        let ch := thm1ChildInterval U X L a
        (tmNatMul M).spaceOf (p.B2, p.W3) +
        (tmThm1ChildInterval M).spaceOf ((U, a), (X, L)) +
        (if ch.1 + ch.2 ≤ 2 * p.L0 then
           recExXorUpperS M p X L a ctx.2.2
         else
           (tmNatMul M).spaceOf (M_val, a) + recExXorUpperS M p X L a (segPrimeGaps ch.1 ch.2)))))

/-- Helper: relate `tmRecExtractXor M` costs to `recExXorUpperT/S`. -/
private lemma tmRecExtractXor_le_upper (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N : ℕ} {ctx : RecCtx} {s d X L M_val a : ℕ}
      {T : FlatSyndromeTape} {gs : List ℕ},
      RecCtxValid N ctx → RecInv (computeSieveParams N) s d X L M_val →
      1 ≤ a → T.length = (L / (computeSieveParams N).W1) * (computeSieveParams N).B1 →
      (tmRecExtractXor M).timeOf ((computeSieveParams N, ((X, L), a)), (T, gs)) ≤
        C * recExXorUpperT M (computeSieveParams N) X L a gs ∧
      (tmRecExtractXor M).spaceOf ((computeSieveParams N, ((X, L), a)), (T, gs)) ≤
        C * recExXorUpperS M (computeSieveParams N) X L a gs := by
  obtain ⟨Ce, hCe⟩ := tmRecExtractXor_bounds M
  obtain ⟨Cx, hCx⟩ := tmXorGapStreamIntoTape_bounds
  refine ⟨100 * (Ce + 1) * (Cx + 1), by nlinarith, fun {N ctx s d X L M_val a T gs} hctx hinv ha hTlen => ?_⟩
  set p := computeSieveParams N
  rcases hctx.guard_facts with ⟨hK4, _, hW1, _, _, _, _, _, _, _, _, hW1W2, hW2W3, _, _, _, _, _, _⟩
  change 1 ≤ p.W1 at hW1; change p.W1 ∣ p.W2 at hW1W2; change p.W2 ∣ p.W3 at hW2W3
  have hW2L : p.W2 ∣ L := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L)
  have hW1L : p.W1 ∣ L := dvd_trans hW1W2 hW2L
  have hE_mem := gapDecode_extractRunGaps_mem_Ico (X := X) (X' := X + L) (by omega : 0 < a) gs
  have hW_pos : 1 ≤ thm1WorkW p := by unfold thm1WorkW; omega
  have hWs_pos : 1 ≤ thm1WorkWs p := by unfold thm1WorkWs thm2WorkWs; omega
  have hWsW : thm1WorkWs p ≤ thm1WorkW p := by
    have hg := (thm1FastGuard_eq_true_iff N p).mp hctx.guard
    exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW1_len : (natEnc p.W1).length ≤ thm1WorkWs p := by unfold thm1WorkWs thm2WorkWs; omega
  have hB1_len : (natEnc p.B1).length ≤ thm1WorkWs p := by unfold thm1WorkWs thm2WorkWs; omega
  have hR2_len : (natEnc p.R2).length ≤ thm1WorkWs p := by unfold thm1WorkWs thm2WorkWs; omega
  have hPf2_len : (natEnc p.irredF2).length ≤ thm1WorkWs p := by unfold thm1WorkWs thm2WorkWs; omega
  have hXLW : (natEnc (X + L)).length ≤ thm1WorkW p := by
    have h1 := natEnc_length_mono hinv.hXL_le_n'
    unfold thm1WorkW thm1ConvBitN; clear * - h1; omega
  have hXW : (natEnc X).length ≤ thm1WorkW p := le_trans (natEnc_length_mono (by omega)) hXLW
  have hLW : (natEnc L).length ≤ thm1WorkW p := le_trans (natEnc_length_mono (by omega)) hXLW
  have hXor := hCx X L p.W1 p.B1 p.R2 p.irredF2 (thm1WorkW p) (thm1WorkWs p) T
    (extractRunGaps a X (X + L) gs) hW_pos hWs_pos hWsW hW1 hW1L hTlen hXW hLW hXLW
    hW1_len hB1_len hR2_len hPf2_len hE_mem
  have hEx := hCe ((p, ((X, L), a)), (T, gs))
  dsimp only at hEx
  have hInL : (recExXorInEnc ((p, ((X, L), a)), (T, gs))).length ≤
      50 * ((paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
        4 * (L / p.W1) * p.B1 + (natListEnc gs).length + 1) := by
    have hmul4 : 4 * ((L / p.W1) * p.B1) = 4 * (L / p.W1) * p.B1 := by ring
    dsimp only [recExXorInEnc, nat2Enc]
    simp only [pairBitEnc_length, flatSyndromeTapeEnc_length, hTlen]
    change _ ≤ 50 * ((paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
      4 * (L / p.W1) * p.B1 + (listBitEnc natEnc gs).length + 1)
    clear * - hmul4; omega
  have hT'len : (xorGapStreamIntoTapeFn (T, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), extractRunGaps a X (X + L) gs))).length =
      (L / p.W1) * p.B1 :=
    (tmXorGapStreamIntoTape_correct X L p.W1 p.B1 p.R2 p.irredF2 hW1 hW1L T hTlen _ hE_mem).1
  have hOutL : (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn (T, (((X, (L, p.W1)), (p.B1, (p.R2, p.irredF2))), extractRunGaps a X (X + L) gs)))).length =
      4 * (L / p.W1) * p.B1 := by
    rw [flatSyndromeTapeEnc_length, hT'len]; ring
  have hErT := tmExtractRunGaps_timeOf_le M a X (X + L) gs
  have hErS := tmExtractRunGaps_spaceOf_le M a X (X + L) gs
  constructor
  · have h1 : (tmRecExtractXor M).timeOf ((p, ((X, L), a)), (T, gs)) ≤
        Ce * (extractRunTimeBound M a X (X + L) gs +
          Cx * ((L / p.W1 + 1) * (p.B1 + 1) + thm1WorkW p ^ 2 +
            gapStreamSqBits (extractRunGaps a X (X + L) gs) +
            gapStreamBits (extractRunGaps a X (X + L) gs) * thm1WorkWs p +
            ((extractRunGaps a X (X + L) gs).length + 1) * (p.B1 + 1) * thm1WorkWs p ^ 3) +
          (natListEnc (extractRunGaps a X (X + L) gs)).length +
          (50 * ((paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
            4 * (L / p.W1) * p.B1 + (natListEnc gs).length + 1) + 4 * (L / p.W1) * p.B1 + 1)) := by
      refine le_trans hEx.1 (Nat.mul_le_mul_left Ce ?_)
      have hT1 := hXor.1
      rw [hOutL]; change _ + _ + (_ + (natListEnc _).length + _ + 1) ≤ _; linarith only [hErT, hT1, hInL]
    refine le_trans h1 ?_
    unfold recExXorUpperT; dsimp only
    have hmul : Ce ≤ 100 * (Ce + 1) * (Cx + 1) := by clear * -; nlinarith
    have hcx : Ce * Cx ≤ 100 * (Ce + 1) * (Cx + 1) := by clear * -; nlinarith
    have h51 : 51 * Ce ≤ 100 * (Ce + 1) * (Cx + 1) := by clear * -; nlinarith
    set A1 := extractRunTimeBound M a X (X + L) gs
    set A2 := (L / p.W1 + 1) * (p.B1 + 1) + thm1WorkW p ^ 2 +
      gapStreamSqBits (extractRunGaps a X (X + L) gs) +
      gapStreamBits (extractRunGaps a X (X + L) gs) * thm1WorkWs p +
      ((extractRunGaps a X (X + L) gs).length + 1) * (p.B1 + 1) * thm1WorkWs p ^ 3
    set A3 := (natListEnc (extractRunGaps a X (X + L) gs)).length
    set A4 := (paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
      4 * (L / p.W1) * p.B1 + (natListEnc gs).length + 1
    have hbound : Ce * (A1 + Cx * A2 + A3 + (50 * A4 + 4 * (L / p.W1) * p.B1 + 1)) ≤
        100 * (Ce + 1) * (Cx + 1) * (A1 + A2 + A4 + A3) := by
      have hA4 : 4 * (L / p.W1) * p.B1 + 1 ≤ A4 := by dsimp only [A4]; omega
      have hstep : Ce * (A1 + Cx * A2 + A3 + (50 * A4 + 4 * (L / p.W1) * p.B1 + 1)) ≤
          Ce * A1 + (Ce * Cx) * A2 + Ce * A3 + (51 * Ce) * A4 := by
        have : A1 + Cx * A2 + A3 + (50 * A4 + 4 * (L / p.W1) * p.B1 + 1) ≤ A1 + Cx * A2 + A3 + 51 * A4 := by
          clear * - hA4; omega
        have h2 := Nat.mul_le_mul_left Ce this
        have hr : Ce * (A1 + Cx * A2 + A3 + 51 * A4) = Ce * A1 + (Ce * Cx) * A2 + Ce * A3 + (51 * Ce) * A4 := by ring
        linarith only [h2, hr]
      have hm1 := Nat.mul_le_mul_right A1 hmul
      have hm2 := Nat.mul_le_mul_right A2 hcx
      have hm3 := Nat.mul_le_mul_right A3 hmul
      have hm4 := Nat.mul_le_mul_right A4 h51
      have hr2 : 100 * (Ce + 1) * (Cx + 1) * (A1 + A2 + A4 + A3) =
          100 * (Ce + 1) * (Cx + 1) * A1 + 100 * (Ce + 1) * (Cx + 1) * A2 +
          100 * (Ce + 1) * (Cx + 1) * A4 + 100 * (Ce + 1) * (Cx + 1) * A3 := by ring
      linarith only [hstep, hm1, hm2, hm3, hm4, hr2]
    have hrew : A1 + A2 + (paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
        4 * (L / p.W1) * p.B1 + (natListEnc gs).length + A3 + 1 = A1 + A2 + A4 + A3 := by dsimp only [A4]; ring
    rw [hrew]; exact hbound
  · have h1 : (tmRecExtractXor M).spaceOf ((p, ((X, L), a)), (T, gs)) ≤
        Ce * (extractRunSpaceBound M a X (X + L) gs +
          Cx * ((L / p.W1 + 1) * (p.B1 + 1) + thm1WorkW p +
            gapStreamBits (extractRunGaps a X (X + L) gs) +
            ((extractRunGaps a X (X + L) gs).length + 1) * (p.B1 + 1) + (p.B1 + 1) * thm1WorkWs p) +
          (natListEnc (extractRunGaps a X (X + L) gs)).length +
          (50 * ((paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
            4 * (L / p.W1) * p.B1 + (natListEnc gs).length + 1) + 4 * (L / p.W1) * p.B1 + 1)) := by
      refine le_trans hEx.2 (Nat.mul_le_mul_left Ce ?_)
      have hS1 := hXor.2
      rw [hOutL]; change _ + _ + (_ + (natListEnc _).length + _ + 1) ≤ _; linarith only [hErS, hS1, hInL]
    refine le_trans h1 ?_
    unfold recExXorUpperS; dsimp only
    have hmul : Ce ≤ 100 * (Ce + 1) * (Cx + 1) := by clear * -; nlinarith
    have hcx : Ce * Cx ≤ 100 * (Ce + 1) * (Cx + 1) := by clear * -; nlinarith
    have h51 : 51 * Ce ≤ 100 * (Ce + 1) * (Cx + 1) := by clear * -; nlinarith
    set A1 := extractRunSpaceBound M a X (X + L) gs
    set A2 := (L / p.W1 + 1) * (p.B1 + 1) + thm1WorkW p +
      gapStreamBits (extractRunGaps a X (X + L) gs) +
      ((extractRunGaps a X (X + L) gs).length + 1) * (p.B1 + 1) + (p.B1 + 1) * thm1WorkWs p
    set A3 := (natListEnc (extractRunGaps a X (X + L) gs)).length
    set A4 := (paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
      4 * (L / p.W1) * p.B1 + (natListEnc gs).length + 1
    have hbound : Ce * (A1 + Cx * A2 + A3 + (50 * A4 + 4 * (L / p.W1) * p.B1 + 1)) ≤
        100 * (Ce + 1) * (Cx + 1) * (A1 + A2 + A4 + A3) := by
      have hA4 : 4 * (L / p.W1) * p.B1 + 1 ≤ A4 := by dsimp only [A4]; omega
      have hstep : Ce * (A1 + Cx * A2 + A3 + (50 * A4 + 4 * (L / p.W1) * p.B1 + 1)) ≤
          Ce * A1 + (Ce * Cx) * A2 + Ce * A3 + (51 * Ce) * A4 := by
        have : A1 + Cx * A2 + A3 + (50 * A4 + 4 * (L / p.W1) * p.B1 + 1) ≤ A1 + Cx * A2 + A3 + 51 * A4 := by
          clear * - hA4; omega
        have h2 := Nat.mul_le_mul_left Ce this
        have hr : Ce * (A1 + Cx * A2 + A3 + 51 * A4) = Ce * A1 + (Ce * Cx) * A2 + Ce * A3 + (51 * Ce) * A4 := by ring
        linarith only [h2, hr]
      have hm1 := Nat.mul_le_mul_right A1 hmul
      have hm2 := Nat.mul_le_mul_right A2 hcx
      have hm3 := Nat.mul_le_mul_right A3 hmul
      have hm4 := Nat.mul_le_mul_right A4 h51
      have hr2 : 100 * (Ce + 1) * (Cx + 1) * (A1 + A2 + A4 + A3) =
          100 * (Ce + 1) * (Cx + 1) * A1 + 100 * (Ce + 1) * (Cx + 1) * A2 +
          100 * (Ce + 1) * (Cx + 1) * A4 + 100 * (Ce + 1) * (Cx + 1) * A3 := by ring
      linarith only [hstep, hm1, hm2, hm3, hm4, hr2]
    have hrew : A1 + A2 + (paramsEnc p).length + (natEnc X).length + (natEnc L).length + (natEnc a).length +
        4 * (L / p.W1) * p.B1 + (natListEnc gs).length + A3 + 1 = A1 + A2 + A4 + A3 := by dsimp only [A4]; ring
    rw [hrew]; exact hbound

/-- Helper: relate `tmRecDecodeFrame M` costs to `recDecUpperT/S`. -/
private lemma tmRecDecodeFrame_le_upper (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N : ℕ} {ctx : RecCtx} {s d X L M_val curA : ℕ}
      {T : FlatSyndromeTape},
      RecCtxValid N ctx → RecInv (computeSieveParams N) s d X L M_val →
      thm1AM (computeSieveParams N).K M_val ≤ curA →
      RecTapeSound (computeSieveParams N) X L curA (thm1AM (computeSieveParams N).K M_val)
        T (recNodeFlags ctx X L) →
      (recNodeFlags ctx X L).Pairwise (· < ·) →
      (∀ f ∈ recNodeFlags ctx X L, (natEnc f).length ≤ thm1WorkW (computeSieveParams N)) →
      (tmRecDecodeFrame M).timeOf (ctx, ((X, L), (T, recNodeFlags ctx X L))) ≤
        C * recDecUpperT M ctx X L ∧
      (tmRecDecodeFrame M).spaceOf (ctx, ((X, L), (T, recNodeFlags ctx X L))) ≤
        C * recDecUpperS M ctx X L := by
  obtain ⟨Cd, hCd⟩ := tmRecDecodeFrame_bounds M
  obtain ⟨Cdc, hCdc⟩ := tmDecodeCertifyInterval_bounds M
  refine ⟨100 * (Cd + 1) * (Cdc + 1), by nlinarith, fun {N ctx s d X L M_val curA T} hctx hinv hle hSound hFpw hFbits => ?_⟩
  set p := computeSieveParams N
  set F := recNodeFlags ctx X L
  rcases hctx.guard_facts with ⟨hK4, _, hW1, hW2, _, hR2, hR3, _, _, hB1eq, hW1R2, hW1W2, hW2W3, _, _, _, _, _, hqR3⟩
  change 4 ≤ p.K at hK4; change 1 ≤ p.W1 at hW1; change 2 ≤ p.W2 at hW2
  change 1 ≤ p.R2 at hR2; change 1 ≤ p.R3 at hR3
  change p.B1 = 2 * p.R2 * p.R3 at hB1eq; change p.W1 ≤ 2 ^ p.R2 - 1 at hW1R2
  change p.W1 ∣ p.W2 at hW1W2; change p.W2 ∣ p.W3 at hW2W3; change (p.W2 / p.W1) * p.R3 ≤ p.W2 at hqR3
  have hW2X : p.W2 ∣ X := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_X)
  have hW2L : p.W2 ∣ L := dvd_trans hW2W3 (dvd_trans (dvd_mul_left p.W3 (2 * p.B2)) hinv.hU_L)
  have hpi := hctx.piBnd_spec
  have hPiLen : X / p.W2 + L / p.W2 ≤ ctx.2.1.length := by
    rw [hpi.1]
    have hsum : (X / p.W2 + L / p.W2) * p.W2 = X + L := by
      rw [Nat.add_mul, Nat.div_mul_cancel hW2X, Nat.div_mul_cancel hW2L]
    have hle' := hinv.hXL_le_n'
    rw [← hsum] at hle'
    have hW2_pos : 0 < (computeSieveParams N).W2 := by change 0 < p.W2; clear * - hW2; omega
    exact (Nat.le_div_iff_mul_le hW2_pos).mpr hle'
  have hTlen : T.length = (L / p.W1) * (2 * p.R2 * p.R3) := by rw [← hB1eq]; exact hSound.1
  have hXLW1 : (natEnc (X + L)).length + 1 ≤ thm1WorkW p := by
    have h1 := natEnc_length_mono hinv.hXL_le_n'
    unfold thm1WorkW thm1ConvBitN; clear * - h1; omega
  have hPrevW : (natEnc 0).length ≤ thm1WorkW p := by rw [natEnc_length_zero]; omega
  have hPl : (natEnc p.irredF2).length ≤ p.R2 + 1 := by
    rw [natEnc_length, Nat.size_le]; exact (computeSieveParams_irredF2_spec N).2.1
  have hW1R2_len : (natEnc p.W1).length ≤ p.R2 + 1 := by
    rw [natEnc_length, Nat.size_le]
    have h1 : 1 ≤ 2 ^ p.R2 := Nat.one_le_two_pow
    have h2 : 2 ^ p.R2 ≤ 2 ^ (p.R2 + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    clear * - hW1R2 h1 h2; omega
  have hR23W : p.R2 + p.R3 + 1 ≤ thm1WorkW p := by
    have hB := thm1ThresholdN0_spec hctx.hN
    have hN1000 : 1000 ≤ N := hB.1
    have hl1_ge : (20000 : ℝ) ≤ log1 (N : ℝ) := hB.2.1
    have hl2_ge : (1000 : ℝ) ≤ log2 (N : ℝ) := hB.2.2.1
    have hR2_le : (p.R2 : ℝ) ≤ 4 * log2 (N : ℝ) := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hR3_le : (p.R3 : ℝ) ≤ 1000 * log2 (N : ℝ) := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : (p.R2 + p.R3 + 1 : ℝ) ≤ 1005 * log2 (N : ℝ) := by linarith only [hR2_le, hR3_le, hl2_ge]
    have h2 : 10 * log2 (N : ℝ) ≤ log1 (N : ℝ) := by
      have hl1_pos : (0 : ℝ) < log1 (N : ℝ) := by linarith only [hl1_ge]
      have hdiv_pos : (0 : ℝ) < log1 (N : ℝ) / 1000 := by positivity
      have hsub := Real.log_le_sub_one_of_pos hdiv_pos
      have h1000 : Real.log 1000 ≤ 1000 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 by norm_num)
        linarith only [this]
      have hmul : log2 (N : ℝ) = Real.log 1000 + Real.log (log1 (N : ℝ) / 1000) := by
        have hpos' : (0 : ℝ) < Real.log (N : ℝ) / 1000 := hdiv_pos
        unfold log2 log1
        rw [← Real.log_mul (by norm_num) hpos'.ne']
        congr 1; field_simp
      linarith only [hmul, hsub, h1000, hl1_ge]
    have h3 : (p.R2 + p.R3 + 1 : ℝ) ≤ 105 * log1 (N : ℝ) := by linarith only [h1, h2]
    have h4 : (N : ℝ) < (thm1NPrime p : ℝ) := hB.2.2.2.2.2.2.2.2.1
    have hlog_le : log1 (N : ℝ) ≤ 2 * ((natEnc (thm1NPrime p)).length + 1 : ℝ) := by
      have hlt2 : thm1NPrime p < 2 ^ (natEnc (thm1NPrime p)).length := TapeSubroutines.lt_two_pow_natEnc_length _
      have hR : (N : ℝ) < (2 : ℝ) ^ (natEnc (thm1NPrime p)).length :=
        lt_trans h4 (by exact_mod_cast hlt2)
      have hlogR : Real.log (N : ℝ) < ((natEnc (thm1NPrime p)).length : ℝ) * Real.log 2 := by
        calc Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ (natEnc (thm1NPrime p)).length) :=
              Real.log_lt_log (by exact_mod_cast (by clear * - hN1000; omega : 0 < N)) hR
          _ = ((natEnc (thm1NPrime p)).length : ℝ) * Real.log 2 := Real.log_pow _ _
      have hlog2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hlen_nn : (0 : ℝ) ≤ ((natEnc (thm1NPrime p)).length : ℝ) := Nat.cast_nonneg _
      unfold log1; nlinarith only [hlogR, hlog2, hlen_nn]
    have hW_ge : (600 * ((natEnc (thm1NPrime p)).length + 1) : ℝ) ≤ (thm1WorkW p : ℝ) := by
      have h1 : 600 * ((natEnc (thm1NPrime p)).length + 1) ≤ thm1WorkW p := by
        unfold thm1WorkW thm1ConvBitN; clear * -; omega
      exact_mod_cast h1
    have hR_le : (p.R2 + p.R3 + 1 : ℝ) ≤ (thm1WorkW p : ℝ) := by linarith only [h3, hlog_le, hW_ge]
    exact_mod_cast hR_le
  set Wloc := thm1WorkWs p + (natEnc p.W2).length
  have hWloc_pos : 1 ≤ Wloc := by unfold Wloc thm1WorkWs thm2WorkWs; omega
  have hW1_Wloc : (natEnc p.W1).length ≤ Wloc := by unfold Wloc thm1WorkWs thm2WorkWs; omega
  have hW2_Wloc : (natEnc p.W2).length ≤ Wloc := by unfold Wloc; omega
  have hWloc_le_W : Wloc ≤ thm1WorkW p := by
    have hg := (thm1FastGuard_eq_true_iff N p).mp hctx.guard
    have hW2n' : p.W2 ≤ thm1NPrime p := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hW2l : (natEnc p.W2).length ≤ thm1ConvBitN p :=
      le_trans (natEnc_length_mono hW2n') (Nat.le_succ _)
    have hWs_le : thm1WorkWs p ≤ 5 * thm1ConvBitN p + 30 := by
      have hW1_le : (natEnc p.W1).length ≤ thm1ConvBitN p :=
        le_trans (natEnc_length_mono (le_trans (Nat.le_of_dvd (by clear * - hW2; omega) hW1W2) hW2n')) (Nat.le_succ _)
      have hR2eq : p.R2 = max 2 ((natEnc p.W1).length + 1) := computeSieveParams_R2_eq N
      have hR2_n' : p.R2 ≤ thm1NPrime p := by
        have hB := thm1ThresholdN0_spec hctx.hN
        have hN1000 : 1000 ≤ N := hB.1
        have hl1_ge : (20000 : ℝ) ≤ log1 (N : ℝ) := hB.2.1
        have hR2_le : (p.R2 : ℝ) ≤ 4 * log2 (N : ℝ) := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h4 : (N : ℝ) < (thm1NPrime p : ℝ) := hB.2.2.2.2.2.2.2.2.1
        have hlog2_le : log2 (N : ℝ) ≤ log1 (N : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (N : ℝ) by unfold log1 at hl1_ge; linarith only [hl1_ge])
          unfold log2 log1; linarith only [this]
        have hlog1_le : log1 (N : ℝ) ≤ (N : ℝ) / 4 := by
          have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by clear * - hN1000; omega)
          have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) / 100 by positivity)
          have h100 : Real.log 100 ≤ 100 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num); linarith only [this]
          have hmul : log1 (N : ℝ) = Real.log 100 + Real.log ((N : ℝ) / 100) := by
            unfold log1; rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
          have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
          linarith only [hmul, hsub, h100, hN1000R]
        have hR : (p.R2 : ℝ) ≤ (thm1NPrime p : ℝ) := by linarith only [hR2_le, hlog2_le, hlog1_le, h4]
        exact_mod_cast hR
      have hR2_le : (natEnc p.R2).length ≤ thm1ConvBitN p :=
        le_trans (natEnc_length_mono hR2_n') (Nat.le_succ _)
      have hPf2_le : (natEnc p.irredF2).length ≤ p.R2 + 1 := hPl
      have hR2_bit : p.R2 ≤ thm1ConvBitN p + 2 := by
        clear * - hR2eq hW1_le; omega
      have hB1_le : (natEnc p.B1).length ≤ 2 * thm1ConvBitN p + 10 := by
        have hR3_le : p.R3 ≤ p.W2 := by
          have h1 : 1 ≤ p.W2 / p.W1 := Nat.div_pos (Nat.le_of_dvd (by clear * - hW2; omega) hW1W2) hW1
          have h2 : p.R3 ≤ (p.W2 / p.W1) * p.R3 := Nat.le_mul_of_pos_left p.R3 h1
          exact le_trans h2 hqR3
        have hB1_n' : p.B1 ≤ 2 * (thm1NPrime p * thm1NPrime p) := by
          have hR3_n' : p.R3 ≤ thm1NPrime p := le_trans hR3_le hW2n'
          rw [hB1eq, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hR2_n' hR3_n')
        have hlt : p.B1 < 2 ^ (2 * thm1ConvBitN p + 2) := by
          have h1 : thm1NPrime p < 2 ^ thm1ConvBitN p :=
            lt_of_lt_of_le (TapeSubroutines.lt_two_pow_natEnc_length _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
          have h2 : thm1NPrime p * thm1NPrime p < 2 ^ thm1ConvBitN p * 2 ^ thm1ConvBitN p :=
            Nat.mul_lt_mul'' h1 h1
          have h3 : 2 ^ (2 * thm1ConvBitN p + 2) = 4 * (2 ^ thm1ConvBitN p * 2 ^ thm1ConvBitN p) := by
            rw [pow_add, two_mul, pow_add]; ring
          clear * - hB1_n' h2 h3; omega
        have hsz : (natEnc p.B1).length ≤ 2 * thm1ConvBitN p + 2 := by rw [natEnc_length, Nat.size_le]; exact hlt
        clear * - hsz; omega
      unfold thm1WorkWs thm2WorkWs; clear * - hW1_le hR2_le hPf2_le hR2_bit hB1_le; omega
    unfold Wloc thm1WorkW; clear * - hWs_le hW2l; omega
  have hD := hCdc X L p.W1 p.W2 p.R2 p.R3 p.irredF2 (X + L) 0 (thm1WorkW p) Wloc T F ctx.2.1
    hR2 hR3 hW1 hW1W2 (by clear * - hW2; omega) hW2X hW2L hWloc_pos hWloc_le_W
    hPl hW1R2_len hW1_Wloc hW2_Wloc hR23W hXLW1 (by clear * - hXLW1; omega) hPrevW
    hpi.2.2.2 hpi.2.2.1 hFpw hFbits hTlen hPiLen hqR3
  have hDecSound := thm1_decodeFrame_sound hctx hinv hle hFpw hSound
  have hFrame := hCd (ctx, ((X, L), (T, F)))
  have hInL : (recDecInEnc (ctx, ((X, L), (T, F)))).length ≤
      50 * ((recCtxEnc ctx).length + 4 * (L / p.W1) * p.B1 + (natListEnc F).length + thm1WorkW p + 1) := by
    have hXW : (natEnc X).length ≤ thm1WorkW p := le_trans (natEnc_length_mono (Nat.le_add_right X L)) (by clear * - hXLW1; omega)
    have hLW : (natEnc L).length ≤ thm1WorkW p := le_trans (natEnc_length_mono (Nat.le_add_left L X)) (by clear * - hXLW1; omega)
    have hmul4 : 4 * ((L / p.W1) * p.B1) = 4 * (L / p.W1) * p.B1 := by ring
    have heq : (recDecInEnc (ctx, ((X, L), (T, F)))).length =
        2 * (recCtxEnc ctx).length + 2 +
        (2 * (2 * (natEnc X).length + 2 + (natEnc L).length) + 2 +
          (2 * (4 * ((L / p.W1) * p.B1)) + 2 + (natListEnc F).length)) := by
      change (pairBitEnc recCtxEnc (pairBitEnc nat2Enc (pairBitEnc flatSyndromeTapeEnc natListEnc))
        (ctx, ((X, L), (T, F)))).length = _
      rw [pairBitEnc_length]
      congr 1
      rw [pairBitEnc_length]
      congr 1
      · congr 1; rw [nat2Enc, pairBitEnc_length]
      · rw [pairBitEnc_length, flatSyndromeTapeEnc_length, hSound.1]
    rw [heq]; clear * - hXW hLW hmul4; omega
  have hOutEq : recDecodeFrameFn (ctx, ((X, L), (T, F))) = segPrimeGaps X L := hDecSound.1
  have hAks := hDecSound.2
  have hPairOutLen :
      (pairBitEnc natEnc (listBitEnc natEnc) (decodeCertifyInterval
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0))))).length ≤
      2 * thm1WorkW p + (natListEnc (segPrimeGaps X L)).length + 2 := by
    rw [pairBitEnc_length]
    have hOut2 : (decodeCertifyInterval
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0)))).2 =
        segPrimeGaps X L := by
      have := hOutEq; unfold recDecodeFrameFn at this; dsimp only at this; rwa [hctx.hp_eq] at this
    have hOut1_le : (decodeCertifyInterval
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0)))).1 ≤ X + L := by
      rcases hctx.guard_facts with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIrr, hDeg, _⟩
      have hTsound : ∀ k < L / p.W2, X / p.W2 + k ∉ F →
          ∀ i < p.W2 / p.W1, ∀ t < 2 * p.R2 * p.R3,
            T.getD ((k * (p.W2 / p.W1) + i) * (2 * p.R2 * p.R3) + t) false =
              syndromeBit p.W1 p.R2 p.irredF2 t (fun u => decide (X + (k * (p.W2 / p.W1) + i) * p.W1 + u).Prime) := by
        intro k hk hnotF i hi t ht
        rw [← hB1eq] at ht ⊢; rw [hSound.2 k hk hnotF i hi t ht]; unfold syndromeBit
        refine congrArg (fun m => decide (m % 2 = 1)) (Finset.sum_congr rfl fun u _ => ?_)
        simp only [thm1RemIndicator_done hle]
      have hCor := (tmDecodeCertifyInterval_correct (clipN := X + L) (prev := 0)
        hIrr hDeg hR2 hR3 hW1 hW1R2 hW1W2 (by clear * - hW2; omega) hW2X hW2L hTlen hTsound hFpw hPiLen hpi.2.1).1
      rw [hCor]
      have hlast : ∀ (d : ℕ) (ps : List ℕ), d ≤ X + L → (∀ q ∈ ps, q ≤ X + L) → ps.getLastD d ≤ X + L := by
        intro d ps; induction ps generalizing d with
        | nil => intro hd _; exact hd
        | cons q qs ih =>
          intro _ hq; simp only [List.getLastD_cons]
          exact ih q (hq q (by simp)) (fun z hz => hq z (by simp [hz]))
      have hge_last : ∀ (pr : ℕ) (ps : List ℕ), (gapEncodeFromPrev pr ps).1 = ps.getLastD pr := by
        intro pr ps; cases ps with
        | nil => rfl
        | cons h t => exact List.getLastD_cons.symm
      rw [hge_last]
      refine hlast 0 _ (Nat.zero_le _) fun q hq => ?_
      rw [List.mem_filter, List.mem_range'] at hq
      omega
    have h1l : (natEnc (decodeCertifyInterval
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0)))).1).length ≤ thm1WorkW p :=
      le_trans (natEnc_length_mono hOut1_le) (by clear * - hXLW1; omega)
    rw [hOut2]; change 2 * _ + 2 + (natListEnc (segPrimeGaps X L)).length ≤ _
    clear * - h1l; omega
  have hFrame' : (tmRecDecodeFrame M).timeOf (ctx, ((X, L), (T, F))) ≤
      Cd * ((tmDecodeCertifyInterval M).timeOf
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0))) +
        ((recDecInEnc (ctx, ((X, L), (T, F)))).length + 2 * thm1WorkW p + (natListEnc (segPrimeGaps X L)).length + 3)) ∧
      (tmRecDecodeFrame M).spaceOf (ctx, ((X, L), (T, F))) ≤
      Cd * ((tmDecodeCertifyInterval M).spaceOf
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0))) +
        ((recDecInEnc (ctx, ((X, L), (T, F)))).length + 2 * thm1WorkW p + (natListEnc (segPrimeGaps X L)).length + 3)) := by
    dsimp only at hFrame
    have hp_eq' : ctx.1.1 = p := hctx.hp_eq
    rw [hp_eq'] at hFrame
    exact ⟨le_trans hFrame.1 (Nat.mul_le_mul_left Cd (by clear * - hPairOutLen; omega)),
      le_trans hFrame.2 (Nat.mul_le_mul_left Cd (by clear * - hPairOutLen; omega))⟩
  have hmulCd : Cd ≤ 100 * (Cd + 1) * (Cdc + 1) := by clear * -; nlinarith
  have hmulCdc : Cd * Cdc ≤ 100 * (Cd + 1) * (Cdc + 1) := by clear * -; nlinarith
  have hmul53 : 53 * Cd ≤ 100 * (Cd + 1) * (Cdc + 1) := by clear * -; nlinarith
  constructor
  · set B1 := (L / p.W1 + 1) * (p.R2 + p.R3 + 1) ^ 7 +
      ((L / p.W1 + 1) * ((p.R2 + 1) * (p.R3 + 1) + (p.R3 + 1) * Wloc) +
        (L / p.W2 + 1) * thm1WorkW p + (ctx.2.1.length + F.length + 1) * thm1WorkW p + thm1WorkW p ^ 2) +
      mulTimeBound M (2 * thm1WorkW p) +
      ((flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card) *
        ((p.W2 + 1) * thm1WorkW p ^ 27 * (mulTimeBound M (2 * thm1WorkW p) + 1))
    set B2 := (recCtxEnc ctx).length + 4 * (L / p.W1) * p.B1 + (natListEnc F).length + thm1WorkW p + 1
    set B3 := (natListEnc (segPrimeGaps X L)).length
    have hDT : (tmDecodeCertifyInterval M).timeOf
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0))) ≤ Cdc * B1 := by
      refine le_trans hD.1 (Nat.mul_le_mul_left Cdc ?_)
      have hmul := Nat.mul_le_mul_right ((p.W2 + 1) * thm1WorkW p ^ 27 * (mulTimeBound M (2 * thm1WorkW p) + 1)) hAks
      dsimp only [B1]; exact Nat.add_le_add_left hmul _
    have h1 : (tmRecDecodeFrame M).timeOf (ctx, ((X, L), (T, F))) ≤ Cd * (Cdc * B1 + 53 * B2 + B3) := by
      refine le_trans hFrame'.1 (Nat.mul_le_mul_left Cd ?_)
      have hB2_W : thm1WorkW p + 1 ≤ B2 := by dsimp only [B2]; omega
      clear * - hDT hInL hB2_W; omega
    have h2 : Cd * (Cdc * B1 + 53 * B2 + B3) ≤ 100 * (Cd + 1) * (Cdc + 1) * (B1 + B2 + B3) := by
      have hm1 := Nat.mul_le_mul_right B1 hmulCdc
      have hm2 := Nat.mul_le_mul_right B2 hmul53
      have hm3 := Nat.mul_le_mul_right B3 hmulCd
      have hr1 : Cd * (Cdc * B1 + 53 * B2 + B3) = (Cd * Cdc) * B1 + (53 * Cd) * B2 + Cd * B3 := by ring
      have hr2 : 100 * (Cd + 1) * (Cdc + 1) * (B1 + B2 + B3) =
          100 * (Cd + 1) * (Cdc + 1) * B1 + 100 * (Cd + 1) * (Cdc + 1) * B2 + 100 * (Cd + 1) * (Cdc + 1) * B3 := by ring
      linarith only [hm1, hm2, hm3, hr1, hr2]
    refine le_trans (le_trans h1 h2) (le_of_eq ?_)
    unfold recDecUpperT; dsimp only [p, F, Wloc, B1, B2, B3]; rw [hctx.hp_eq]; ring
  · set B1 := ((L / p.W1 + 1) * ((p.R2 + 1) * (p.R3 + 1) + (p.R3 + 1) * Wloc) +
        (L / p.W2 + 1) * thm1WorkW p + (ctx.2.1.length + F.length + 1) * thm1WorkW p + thm1WorkW p ^ 2) +
      (p.W2 + 1) * thm1WorkW p + thm1WorkW p ^ 27 + mulSpace M (2 * thm1WorkW p) +
      ((flaggedW2Blocks X L p.W2 F).card + (crowdedW2Blocks X L p.W1 p.W2 p.R3).card) *
        ((p.W2 + 1) * Wloc)
    set B2 := (recCtxEnc ctx).length + 4 * (L / p.W1) * p.B1 + (natListEnc F).length + thm1WorkW p + 1
    set B3 := (natListEnc (segPrimeGaps X L)).length
    have hDS : (tmDecodeCertifyInterval M).spaceOf
        ((((X, L), (p.W1, p.W2)), ((p.R2, p.R3), (p.irredF2, X + L))), ((T, F), (ctx.2.1, 0))) ≤ Cdc * B1 := by
      refine le_trans hD.2 (Nat.mul_le_mul_left Cdc ?_)
      have hmul := Nat.mul_le_mul_right ((p.W2 + 1) * Wloc) hAks
      dsimp only [B1]; exact Nat.add_le_add_left hmul _
    have h1 : (tmRecDecodeFrame M).spaceOf (ctx, ((X, L), (T, F))) ≤ Cd * (Cdc * B1 + 53 * B2 + B3) := by
      refine le_trans hFrame'.2 (Nat.mul_le_mul_left Cd ?_)
      have hB2_W : thm1WorkW p + 1 ≤ B2 := by dsimp only [B2]; omega
      clear * - hDS hInL hB2_W; omega
    have h2 : Cd * (Cdc * B1 + 53 * B2 + B3) ≤ 100 * (Cd + 1) * (Cdc + 1) * (B1 + B2 + B3) := by
      have hm1 := Nat.mul_le_mul_right B1 hmulCdc
      have hm2 := Nat.mul_le_mul_right B2 hmul53
      have hm3 := Nat.mul_le_mul_right B3 hmulCd
      have hr1 : Cd * (Cdc * B1 + 53 * B2 + B3) = (Cd * Cdc) * B1 + (53 * Cd) * B2 + Cd * B3 := by ring
      have hr2 : 100 * (Cd + 1) * (Cdc + 1) * (B1 + B2 + B3) =
          100 * (Cd + 1) * (Cdc + 1) * B1 + 100 * (Cd + 1) * (Cdc + 1) * B2 + 100 * (Cd + 1) * (Cdc + 1) * B3 := by ring
      linarith only [hm1, hm2, hm3, hr1, hr2]
    refine le_trans (le_trans h1 h2) (le_of_eq ?_)
    unfold recDecUpperS; dsimp only [p, F, Wloc, B1, B2, B3]; rw [hctx.hp_eq]; ring

/-! ## Section 4: Stack Invariant & Uniform Encoded-State Length Bound -/

/-- Valid ancestor stack of depth `d` for segment `s`:
the `j`-th entry from the BOTTOM (depth `j < d`) has `L_j * 9^j ≤ 2 * L₀`,
meta elements `≤ 2 * n'`, tape length `(L_j / W₁) * B₁`, and flags bounded by `recMaxFlagsBound p`. -/
def RecStkValid (p : SieveParams) (d : ℕ) (stk : RecStk) : Prop :=
  stk.1.length = d ∧ stk.2.1.length = d ∧ stk.2.2.length = d ∧
  (∀ m ∈ stk.1, m.length = 5 ∧ ∀ x ∈ m, (natEnc x).length ≤ thm1WorkW p) ∧
  (∀ F ∈ stk.2.2, F.length ≤ recMaxFlagsBound p ∧ ∀ f ∈ F, (natEnc f).length ≤ thm1WorkW p) ∧
  (∀ j, j < d →
    ((stk.2.1.reverse)[j]?.getD []).length ≤ ((2 * p.L0) / p.W1 / 9 ^ j) * p.B1)

lemma recStkValid_empty (p : SieveParams) : RecStkValid p 0 recStkEmpty := by
  refine ⟨rfl, rfl, rfl, by simp [recStkEmpty], by simp [recStkEmpty], fun j hj => by omega⟩

lemma recStkValid_cons {p : SieveParams} {d : ℕ} {stk : RecStk}
    {m : List ℕ} {T : FlatSyndromeTape} {F : List ℕ}
    (hstk : RecStkValid p d stk)
    (hm_len : m.length = 5) (hm_bits : ∀ x ∈ m, (natEnc x).length ≤ thm1WorkW p)
    (hF_len : F.length ≤ recMaxFlagsBound p) (hF_bits : ∀ f ∈ F, (natEnc f).length ≤ thm1WorkW p)
    (hT_le : T.length ≤ ((2 * p.L0) / p.W1 / 9 ^ d) * p.B1) :
    RecStkValid p (d + 1) (m :: stk.1, (T :: stk.2.1, F :: stk.2.2)) := by
  rcases hstk with ⟨h1, h2, h3, hM, hF, hT⟩
  refine ⟨by simp [h1], by simp [h2], by simp [h3], ?_, ?_, ?_⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hm_len, hm_bits⟩
    · exact hM x hx'
  · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hF_len, hF_bits⟩
    · exact hF x hx'
  · intro j hj
    rw [List.reverse_cons]
    by_cases hjd : j < d
    · have hlen : stk.2.1.reverse.length = d := by rw [List.length_reverse]; exact h2
      rw [List.getElem?_append_left (by omega)]
      exact hT j hjd
    · have hjeq : j = d := by omega
      subst hjeq
      have hlen : stk.2.1.reverse.length = j := by rw [List.length_reverse]; exact h2
      rw [List.getElem?_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact hT_le

lemma recStkEnc_length_le {N : ℕ} {ctx : RecCtx} {d : ℕ} {stk : RecStk}
    (hctx : RecCtxValid N ctx) (hd : d ≤ thm1WorkW (computeSieveParams N))
    (hstk : RecStkValid (computeSieveParams N) d stk) :
    let p := computeSieveParams N
    let stackMeta := 100 * (thm1WorkW p + 1) * (thm1WorkW p + 1)
    let stackTapes := 40 * (p.L0 / p.W1 + 1) * (p.B1 + 1) + 20 * (thm1WorkW p + 1)
    let stackFlags := 10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1) + 1)
    (recStkEnc stk).length ≤ 4 * (stackMeta + stackTapes + stackFlags) + 10 := by
  set p := computeSieveParams N
  rcases hstk with ⟨h1, h2, h3, hM, hF, hT⟩
  -- 1. Meta stack length
  have hM_le : (listBitEnc (listBitEnc natEnc) stk.1).length ≤ 100 * (thm1WorkW p + 1) * (thm1WorkW p + 1) := by
    rw [listBitEnc_length_eq_sum]
    have hsum : (stk.1.map (fun m => (listBitEnc natEnc m).length)).sum ≤ d * (12 * thm1WorkW p + 10) := by
      have hbound : ∀ m ∈ stk.1, (listBitEnc natEnc m).length ≤ 12 * thm1WorkW p + 10 := by
        intro m hm
        rcases hM m hm with ⟨hml, hmb⟩
        rw [listBitEnc_length_eq_sum, hml]
        have hs : (m.map (fun x => (natEnc x).length)).sum ≤ m.length * thm1WorkW p := by
          have : ∀ xs : List ℕ, (∀ x ∈ xs, (natEnc x).length ≤ thm1WorkW p) →
              (xs.map (fun x => (natEnc x).length)).sum ≤ xs.length * thm1WorkW p := by
            intro xs hxs; induction xs with
            | nil => simp
            | cons y ys ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
              have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz])); omega
          exact this m hmb
        rw [hml] at hs; omega
      have hgen : ∀ xs : List (List ℕ), (∀ m ∈ xs, (listBitEnc natEnc m).length ≤ 12 * thm1WorkW p + 10) →
          (xs.map (fun m => (listBitEnc natEnc m).length)).sum ≤ xs.length * (12 * thm1WorkW p + 10) := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz])); omega
      rw [← h1]; exact hgen stk.1 hbound
    rw [h1]
    nlinarith
  -- 2. Tape stack length via geometric sum `8 * ∑ A / 9^j ≤ 9 * A`
  have hT_le : (listBitEnc flatSyndromeTapeEnc stk.2.1).length ≤
      40 * (p.L0 / p.W1 + 1) * (p.B1 + 1) + 20 * (thm1WorkW p + 1) := by
    rw [listBitEnc_length_eq_sum, h2]
    have hsum_rev : (stk.2.1.map (fun T => (flatSyndromeTapeEnc T).length)).sum =
        (stk.2.1.reverse.map (fun T => (flatSyndromeTapeEnc T).length)).sum := by
      rw [← List.sum_reverse, List.map_reverse]
    rw [hsum_rev]
    have hrev_len : stk.2.1.reverse.length = d := by rw [List.length_reverse]; exact h2
    have hsum_fin : (stk.2.1.reverse.map (fun T => (flatSyndromeTapeEnc T).length)).sum =
        ∑ j ∈ Finset.range d, (flatSyndromeTapeEnc ((stk.2.1.reverse)[j]?.getD [])).length := by
      have hgen : ∀ (xs : List FlatSyndromeTape),
          (xs.map (fun T => (flatSyndromeTapeEnc T).length)).sum =
            ∑ j ∈ Finset.range xs.length, (flatSyndromeTapeEnc (xs[j]?.getD [])).length := by
        intro xs; induction xs with
        | nil => simp
        | cons y ys ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
          simp [add_comm]
      rw [← hrev_len]; exact hgen stk.2.1.reverse
    rw [hsum_fin]
    have hgeo : ∑ j ∈ Finset.range d, (flatSyndromeTapeEnc ((stk.2.1.reverse)[j]?.getD [])).length ≤
        4 * (∑ j ∈ Finset.range d, ((2 * p.L0) / p.W1 / 9 ^ j)) * p.B1 := by
      calc ∑ j ∈ Finset.range d, (flatSyndromeTapeEnc ((stk.2.1.reverse)[j]?.getD [])).length
          = ∑ j ∈ Finset.range d, 4 * ((stk.2.1.reverse)[j]?.getD []).length := by
            refine Finset.sum_congr rfl fun j _ => flatSyndromeTapeEnc_length _
        _ ≤ ∑ j ∈ Finset.range d, 4 * (((2 * p.L0) / p.W1 / 9 ^ j) * p.B1) := by
            refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left 4 (hT j (Finset.mem_range.mp hj))
        _ = 4 * (∑ j ∈ Finset.range d, ((2 * p.L0) / p.W1 / 9 ^ j)) * p.B1 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    have h8 := geometric_div9_sum_le ((2 * p.L0) / p.W1) d
    have hdiv2 : (2 * p.L0) / p.W1 ≤ 2 * (p.L0 / p.W1) + 2 := by
      have hW1 := hctx.guard_facts.2.2.1
      have h1 : 2 * p.L0 < (2 * (p.L0 / p.W1) + 2) * p.W1 := by
        have hlt : p.L0 < (p.L0 / p.W1 + 1) * p.W1 := by
          have := Nat.div_add_mod p.L0 p.W1
          have := Nat.mod_lt p.L0 hW1
          nlinarith
        nlinarith
      exact le_of_lt (Nat.div_lt_of_lt_mul (by linarith))
    have hsum_le : ∑ j ∈ Finset.range d, ((2 * p.L0) / p.W1 / 9 ^ j) ≤ 4 * (p.L0 / p.W1 + 1) := by omega
    have hsum_le2 : 4 * (∑ j ∈ Finset.range d, ((2 * p.L0) / p.W1 / 9 ^ j)) * p.B1 ≤
        16 * (p.L0 / p.W1 + 1) * (p.B1 + 1) := by
      have h1 := Nat.mul_le_mul_right p.B1 (Nat.mul_le_mul_left 4 hsum_le)
      have h2 : 4 * (4 * (p.L0 / p.W1 + 1)) * p.B1 ≤ 16 * (p.L0 / p.W1 + 1) * (p.B1 + 1) := by
        have := Nat.mul_le_mul_left (16 * (p.L0 / p.W1 + 1)) (Nat.le_succ p.B1)
        linarith only [this, show 4 * (4 * (p.L0 / p.W1 + 1)) * p.B1 = 16 * (p.L0 / p.W1 + 1) * p.B1 by ring]
      exact le_trans h1 h2
    have hgeo2 := Nat.mul_le_mul_left 2 (le_trans hgeo hsum_le2)
    have h32 : 2 * (16 * (p.L0 / p.W1 + 1) * (p.B1 + 1)) ≤ 40 * (p.L0 / p.W1 + 1) * (p.B1 + 1) := by
      have hr : 2 * (16 * (p.L0 / p.W1 + 1) * (p.B1 + 1)) = 32 * (p.L0 / p.W1 + 1) * (p.B1 + 1) := by ring
      have hle : 32 * ((p.L0 / p.W1 + 1) * (p.B1 + 1)) ≤ 40 * ((p.L0 / p.W1 + 1) * (p.B1 + 1)) :=
        Nat.mul_le_mul_right _ (by decide)
      linarith only [hr, hle, show 32 * ((p.L0 / p.W1 + 1) * (p.B1 + 1)) = 32 * (p.L0 / p.W1 + 1) * (p.B1 + 1) by ring,
        show 40 * ((p.L0 / p.W1 + 1) * (p.B1 + 1)) = 40 * (p.L0 / p.W1 + 1) * (p.B1 + 1) by ring]
    linarith only [hgeo2, h32, hd]
  -- 3. Flags stack length
  have hF_le : (listBitEnc (listBitEnc natEnc) stk.2.2).length ≤
      10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1) + 1) := by
    rw [listBitEnc_length_eq_sum, h3]
    have hbound : ∀ F ∈ stk.2.2, (listBitEnc natEnc F).length ≤ 2 * recMaxFlagsBound p * (thm1WorkW p + 1) := by
      intro F hFm
      rcases hF F hFm with ⟨hFl, hFb⟩
      rw [listBitEnc_length_eq_sum]
      have hs : (F.map (fun x => (natEnc x).length)).sum ≤ F.length * thm1WorkW p := by
        have : ∀ xs : List ℕ, (∀ x ∈ xs, (natEnc x).length ≤ thm1WorkW p) →
            (xs.map (fun x => (natEnc x).length)).sum ≤ xs.length * thm1WorkW p := by
          intro xs hxs; induction xs with
          | nil => simp
          | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz])); omega
        exact this F hFb
      have hFl2 : F.length * (thm1WorkW p + 1) ≤ recMaxFlagsBound p * (thm1WorkW p + 1) :=
        Nat.mul_le_mul_right _ hFl
      have h2 := Nat.mul_le_mul_left 2 hFl2
      linarith only [hs, h2, show 2 * (F.length * (thm1WorkW p + 1)) = 2 * (F.length * thm1WorkW p) + 2 * F.length by ring,
        show 2 * (recMaxFlagsBound p * (thm1WorkW p + 1)) = 2 * recMaxFlagsBound p * (thm1WorkW p + 1) by ring]
    have hsum : (stk.2.2.map (fun F => (listBitEnc natEnc F).length)).sum ≤
        d * (2 * recMaxFlagsBound p * (thm1WorkW p + 1)) := by
      have : ∀ xs : List (List ℕ), (∀ F ∈ xs, (listBitEnc natEnc F).length ≤ 2 * recMaxFlagsBound p * (thm1WorkW p + 1)) →
          (xs.map (fun F => (listBitEnc natEnc F).length)).sum ≤ xs.length * (2 * recMaxFlagsBound p * (thm1WorkW p + 1)) := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have := hxs y (by simp); have := ih (fun z hz => hxs z (by simp [hz])); omega
      rw [← h3]; exact this stk.2.2 hbound
    have hmul : d * (2 * recMaxFlagsBound p * (thm1WorkW p + 1)) ≤
        (thm1WorkW p + 1) * (2 * recMaxFlagsBound p * (thm1WorkW p + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul2 := Nat.mul_le_mul_left 2 hmul
    have hsum2 := Nat.mul_le_mul_left 2 hsum
    have hr1 : 2 * ((thm1WorkW p + 1) * (2 * recMaxFlagsBound p * (thm1WorkW p + 1))) =
        4 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1)) := by ring
    have hr2 : 10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1) + 1) =
        10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1)) + 10 * (thm1WorkW p + 1) := by ring
    have h4_10 : 4 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1)) ≤
        10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1)) := by
      have hle := Nat.mul_le_mul_right ((thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1))) (by decide : 4 ≤ 10)
      linarith only [hle, show 4 * ((thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1))) =
        4 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1)) by ring,
        show 10 * ((thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1))) =
        10 * (thm1WorkW p + 1) * (recMaxFlagsBound p * (thm1WorkW p + 1)) by ring]
    linarith only [hsum2, hmul2, hr1, hr2, h4_10, hd]
  dsimp only
  simp only [recStkEnc, pairBitEnc_length]
  omega

lemma recLoopStEnc_length_le_bound {N : ℕ} {ctx : RecCtx} {s d fuel : ℕ} {mode : RecMode} {stk : RecStk}
    (hctx : RecCtxValid N ctx) (hd : d ≤ thm1WorkW (computeSieveParams N))
    (hfuel : fuel ≤ 16 * (computeSieveParams N).K + 16)
    (hstk : RecStkValid (computeSieveParams N) d stk)
    (hmode : (recModeEnc mode).length ≤
      14 * (natEnc (thm1NPrime (computeSieveParams N))).length +
      (recTuples (computeSieveParams N).K).sup (fun t =>
        (natListEnc (segPrimeGaps (recNodeInterval (computeSieveParams N) s t).1
          (recNodeInterval (computeSieveParams N) s t).2)).length) + 40) :
    (recLoopStEnc ((fuel, ctx), (mode, stk))).length ≤ recStateLenBound ctx s := by
  have hstkL := recStkEnc_length_le hctx hd hstk
  dsimp only at hstkL
  have hfuelL : (natEnc fuel).length ≤ (natEnc (16 * (computeSieveParams N).K + 16)).length :=
    natEnc_length_mono hfuel
  have h0 : (recLoopStEnc ((fuel, ctx), (mode, stk))).length =
      2 * (pairBitEnc natEnc recCtxEnc (fuel, ctx)).length + 2 +
      (pairBitEnc recModeEnc recStkEnc (mode, stk)).length :=
    pairBitEnc_length (pairBitEnc natEnc recCtxEnc) (pairBitEnc recModeEnc recStkEnc) ((fuel, ctx), (mode, stk))
  have h1 : (pairBitEnc natEnc recCtxEnc (fuel, ctx)).length =
      2 * (natEnc fuel).length + 2 + (recCtxEnc ctx).length :=
    pairBitEnc_length natEnc recCtxEnc (fuel, ctx)
  have h2 : (pairBitEnc recModeEnc recStkEnc (mode, stk)).length =
      2 * (recModeEnc mode).length + 2 + (recStkEnc stk).length :=
    pairBitEnc_length recModeEnc recStkEnc (mode, stk)
  rw [h0, h1, h2]
  unfold recStateLenBound; dsimp only; rw [hctx.hp_eq]
  clear * - hstkL hfuelL hmode; omega

/-! ## Section 5: Big-Step Explicit-Stack Induction (`recLoop_call_spec`) -/

/-- Pure `C`-bounded step-cost helper: connects `recStepCostT/S` directly to `activeT/S` + `Len`. -/
private lemma recStepCost_le_of_step {M : MulSpec} {C : ℕ}
    (hStep : ∀ st : RecLoopSt,
      let fuel := st.1.1; let ctx := st.1.2; let mode := st.2.1; let stk := st.2.2
      let outLen := match recStepFn st with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length
      let Len := (recLoopStEnc st).length + outLen + 1
      let activeT : ℕ :=
        if fuel = 0 then 0
        else if mode.1.1 = 0 then (tmRecEvalLarge M).timeOf (ctx, mode.1.2)
        else if mode.1.1 = 1 then
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            let X := metaX m; let L := metaL m; let M_val := metaM m; let A := metaA m; let curA := metaCurA m
            let T := stk.2.1.headD []; let F := stk.2.2.headD []
            if A ≤ curA then (tmRecDecodeFrame M).timeOf (ctx, ((X, L), (T, F)))
            else
              let p := ctx.1.1; let U := 2 * (p.B2 * p.W3)
              let ch := thm1ChildInterval U X L curA
              let baseT := (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((U, curA), (X, L))
              if ch.1 + ch.2 ≤ 2 * p.L0 then
                baseT + (tmRecExtractXor M).timeOf ((p, ((X, L), curA)), (T, ctx.2.2))
              else
                baseT + (tmNatMul M).timeOf (M_val, curA)
        else
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            (tmRecExtractXor M).timeOf ((ctx.1.1, ((metaX m, metaL m), metaCurA m)), (stk.2.1.headD [], mode.2))
      let activeS : ℕ :=
        if fuel = 0 then 0
        else if mode.1.1 = 0 then (tmRecEvalLarge M).spaceOf (ctx, mode.1.2)
        else if mode.1.1 = 1 then
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            let X := metaX m; let L := metaL m; let M_val := metaM m; let A := metaA m; let curA := metaCurA m
            let T := stk.2.1.headD []; let F := stk.2.2.headD []
            if A ≤ curA then (tmRecDecodeFrame M).spaceOf (ctx, ((X, L), (T, F)))
            else
              let p := ctx.1.1; let U := 2 * (p.B2 * p.W3)
              let ch := thm1ChildInterval U X L curA
              let baseS := (tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((U, curA), (X, L))
              if ch.1 + ch.2 ≤ 2 * p.L0 then
                baseS + (tmRecExtractXor M).spaceOf ((p, ((X, L), curA)), (T, ctx.2.2))
              else
                baseS + (tmNatMul M).spaceOf (M_val, curA)
        else
          if stk.1.isEmpty then 0
          else
            let m := stk.1.headD []
            (tmRecExtractXor M).spaceOf ((ctx.1.1, ((metaX m, metaL m), metaCurA m)), (stk.2.1.headD [], mode.2))
      (tmRecStep M).timeOf st ≤ C * (activeT + Len) ∧
      (tmRecStep M).spaceOf st ≤ C * (activeS + Len))
    {st : RecLoopSt} {LenB aT aS : ℕ}
    (hIn : (recLoopStEnc st).length ≤ LenB)
    (hOut : (match recStepFn st with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length) ≤ LenB)
    (h1L : 1 ≤ LenB)
    (haT : (if st.1.1 = 0 then 0
        else if st.2.1.1.1 = 0 then (tmRecEvalLarge M).timeOf (st.1.2, st.2.1.1.2)
        else if st.2.1.1.1 = 1 then
          if st.2.2.1.isEmpty then 0
          else
            let m := st.2.2.1.headD []
            if metaA m ≤ metaCurA m then (tmRecDecodeFrame M).timeOf (st.1.2, ((metaX m, metaL m), (st.2.2.2.1.headD [], st.2.2.2.2.headD [])))
            else
              let p := st.1.2.1.1; let U := 2 * (p.B2 * p.W3)
              let ch := thm1ChildInterval U (metaX m) (metaL m) (metaCurA m)
              let baseT := (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((U, metaCurA m), (metaX m, metaL m))
              if ch.1 + ch.2 ≤ 2 * p.L0 then
                baseT + (tmRecExtractXor M).timeOf ((p, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.1.2.2.2))
              else
                baseT + (tmNatMul M).timeOf (metaM m, metaCurA m)
        else
          if st.2.2.1.isEmpty then 0
          else
            let m := st.2.2.1.headD []
            (tmRecExtractXor M).timeOf ((st.1.2.1.1, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.2.1.2))) ≤ aT)
    (haS : (if st.1.1 = 0 then 0
        else if st.2.1.1.1 = 0 then (tmRecEvalLarge M).spaceOf (st.1.2, st.2.1.1.2)
        else if st.2.1.1.1 = 1 then
          if st.2.2.1.isEmpty then 0
          else
            let m := st.2.2.1.headD []
            if metaA m ≤ metaCurA m then (tmRecDecodeFrame M).spaceOf (st.1.2, ((metaX m, metaL m), (st.2.2.2.1.headD [], st.2.2.2.2.headD [])))
            else
              let p := st.1.2.1.1; let U := 2 * (p.B2 * p.W3)
              let ch := thm1ChildInterval U (metaX m) (metaL m) (metaCurA m)
              let baseS := (tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((U, metaCurA m), (metaX m, metaL m))
              if ch.1 + ch.2 ≤ 2 * p.L0 then
                baseS + (tmRecExtractXor M).spaceOf ((p, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.1.2.2.2))
              else
                baseS + (tmNatMul M).spaceOf (metaM m, metaCurA m)
        else
          if st.2.2.1.isEmpty then 0
          else
            let m := st.2.2.1.headD []
            (tmRecExtractXor M).spaceOf ((st.1.2.1.1, ((metaX m, metaL m), metaCurA m)), (st.2.2.2.1.headD [], st.2.1.2))) ≤ aS) :
    recStepCostT M st ≤ (2 * C + 20) * (aT + 3 * LenB) ∧
    recStepCostS M st ≤ (C + 2) * (aS + 3 * LenB) := by
  have hs := hStep st
  have hLen : (recLoopStEnc st).length +
      (match recStepFn st with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length) + 1 ≤ 3 * LenB := by
    omega
  have hT1 : (tmRecStep M).timeOf st ≤ C * (aT + 3 * LenB) :=
    le_trans hs.1 (Nat.mul_le_mul_left C (by linarith only [haT, hLen]))
  have hS1 : (tmRecStep M).spaceOf st ≤ C * (aS + 3 * LenB) :=
    le_trans hs.2 (Nat.mul_le_mul_left C (by linarith only [haS, hLen]))
  refine ⟨?_, ?_⟩
  · unfold recStepCostT
    have hmul : 2 * (tmRecStep M).timeOf st ≤ 2 * C * (aT + 3 * LenB) := by
      have := Nat.mul_le_mul_left 2 hT1; linarith only [this, show 2 * (C * (aT + 3 * LenB)) = 2 * C * (aT + 3 * LenB) by ring]
    have hr : (2 * C + 20) * (aT + 3 * LenB) = 2 * C * (aT + 3 * LenB) + 20 * aT + 60 * LenB := by ring
    cases hfn : recStepFn st <;> simp only [hfn] at hOut ⊢ <;> linarith only [hmul, hr, hIn, hOut, h1L]
  · unfold recStepCostS
    have hr : (C + 2) * (aS + 3 * LenB) = C * (aS + 3 * LenB) + 2 * aS + 6 * LenB := by ring
    exact max_le (by clear * - hS1 hr; omega)
      (max_le (by clear * - hIn hr; omega) (le_trans hOut (by clear * - hr; omega)))

set_option maxHeartbeats 600000 in
/-- **Big-Step Explicit-Stack Theorem (`recLoop_call_spec`):**
Starting from `((fuel, ctx), (recModeCall X L M, rest))` at any valid recursion-tree node
`t ∈ recTuples p.K` with `(X, L) = recNodeInterval p s t`, `M = t.prod`, `2 * p.L0 ≤ X`,
and sufficient fuel `4 * |recSubtreeNodes p.K t| - 2 ≤ fuel ≤ 16 * p.K + 16`:
- If `rest.1.isEmpty` (root): `recLoopRun` halts with `segPrimeGaps X L`, total time bounded by
  the subtree oracle sum + `(4 * |S_t|) * LenB`, and peak space bounded by the subtree oracle sup + `LenB`.
- If `¬ rest.1.isEmpty` (non-root): after `≤ 4 * |S_t| - 2` steps, reaches
  `((fuel', ctx), (recModeRet (segPrimeGaps X L), rest))` with `fuel - (4 * |S_t| - 2) ≤ fuel' < fuel`,
  and exact additive time & max space relative to continuing from that `RET` state! -/
theorem recLoop_call_spec (M : MulSpec) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {N : ℕ} {ctx : RecCtx} {s : ℕ},
      RecCtxValid N ctx → 2 ≤ s → s < (computeSieveParams N).K →
      ∀ (t : List ℕ), t ∈ recTuples (computeSieveParams N).K →
      2 * (computeSieveParams N).L0 ≤ (recNodeInterval (computeSieveParams N) s t).1 →
      ∀ (rest : RecStk), RecStkValid (computeSieveParams N) t.length rest →
      ∀ (fuel : ℕ),
      4 * (recSubtreeNodes (computeSieveParams N).K t).card - 2 ≤ fuel →
      fuel ≤ 16 * (computeSieveParams N).K + 16 →
      let p := computeSieveParams N
      let iv := recNodeInterval p s t
      let st0 : RecLoopSt := ((fuel, ctx), (recModeCall iv.1 iv.2 t.prod, rest))
      let gs := segPrimeGaps iv.1 iv.2
      let subT := ∑ u ∈ recSubtreeNodes p.K t, recNodeOracleTime M ctx s u
      let subS := (recSubtreeNodes p.K t).sup (recNodeOracleSpace M ctx s)
      let subSteps := 8 * (recSubtreeNodes p.K t).card - 4
      if rest.1.isEmpty then
        recLoopRun st0 = gs ∧
        recLoopTime M st0 ≤ K * (subT + subSteps * recStateLenBound ctx s) ∧
        recLoopSpace M st0 ≤ K * (subS + recStateLenBound ctx s)
      else
        ∃ fuel' : ℕ,
          fuel' < fuel ∧ fuel - (4 * (recSubtreeNodes p.K t).card - 2) ≤ fuel' ∧
          let stRet : RecLoopSt := ((fuel', ctx), (recModeRet gs, rest))
          recLoopRun st0 = recLoopRun stRet ∧
          recLoopTime M st0 ≤ K * (subT + subSteps * recStateLenBound ctx s) + recLoopTime M stRet ∧
          recLoopSpace M st0 ≤ max (K * (subS + recStateLenBound ctx s)) (recLoopSpace M stRet) := by
  obtain ⟨Cs, hCs⟩ := tmRecStep_bounds M
  obtain ⟨Cex, hCex1, hCex⟩ := tmRecExtractXor_le_upper M
  obtain ⟨Cdc, hCdc1, hCdc⟩ := tmRecDecodeFrame_le_upper M
  set K := 10 * (2 * Cs + 20) * (Cex + Cdc + 2)
  have hK_step : 3 * (2 * Cs + 20) ≤ K := by dsimp only [K]; nlinarith
  have hK_ex : (2 * Cs + 20) * Cex ≤ K := by dsimp only [K]; nlinarith
  have hK_dc : (2 * Cs + 20) * Cdc ≤ K := by dsimp only [K]; nlinarith
  have hK_sp : 3 * (Cs + 2) ≤ K := by dsimp only [K]; nlinarith
  have hK_sp_ex : (Cs + 2) * Cex ≤ K := by dsimp only [K]; nlinarith
  have hK_sp_dc : (Cs + 2) * Cdc ≤ K := by dsimp only [K]; nlinarith
  refine ⟨K, by dsimp only [K]; nlinarith, ?_⟩
  intro N ctx s hctx hs_lo hs_hi
  set p := computeSieveParams N
  have hp_eq : ctx.1.1 = p := hctx.hp_eq
  set LenB := recStateLenBound ctx s
  have h1L : 1 ≤ LenB := by unfold LenB recStateLenBound; dsimp only; omega
  have hUeq : 2 * (p.B2 * p.W3) = thm1AlignUnit p := by unfold thm1AlignUnit; ring
  rcases hctx.guard_facts with ⟨hK4, hL0, hW1, hW2, hW3, _, _, hB1, hB2, _, _, hW1W2, hW2W3, hUpos, hUL0, hRound, _, _, _⟩
  change 4 ≤ p.K at hK4; change 1 ≤ p.L0 at hL0; change 1 ≤ p.W1 at hW1; change 2 ≤ p.W2 at hW2
  change 1 ≤ p.W3 at hW3; change 1 ≤ p.B1 at hB1; change 1 ≤ p.B2 at hB2
  change p.W1 ∣ p.W2 at hW1W2; change p.W2 ∣ p.W3 at hW2W3
  change 1 ≤ thm1AlignUnit p at hUpos; change thm1AlignUnit p ∣ p.L0 at hUL0
  change (2 * thm1AlignUnit p + 2) * (2 * p.K * p.K) ≤ p.L0 at hRound
  have hK1 : 1 ≤ p.K := by clear * - hK4; omega
  have hP_dec : gapDecode ctx.2.2 = thm2OddPrimesBelow (2 * p.L0) := by
    rw [hctx.hPb_eq]; exact gapDecode_thm2OddPrimeState (2 * p.L0)
  have hP_pw : (gapDecode ctx.2.2).Pairwise (· < ·) := by
    rw [hP_dec]; exact thm2OddPrimesBelow_pairwise_lt (2 * p.L0)
  have hP_oddPr : ∀ q ∈ gapDecode ctx.2.2, q.Prime ∧ q ≠ 2 := by
    intro q hq; rw [hP_dec, thm2OddPrimesBelow_mem_iff] at hq; exact ⟨hq.1, by omega⟩
  -- Helper: `RecMode` encoding length bounds
  have hModeStep : (recModeEnc recModeStep).length ≤
      14 * (natEnc (thm1NPrime p)).length +
      (recTuples p.K).sup (fun u => (natListEnc (segPrimeGaps (recNodeInterval p s u).1 (recNodeInterval p s u).2)).length) + 40 := by
    have : (recModeEnc recModeStep).length ≤ 30 := by decide
    omega
  have hModeCall : ∀ u ∈ recTuples p.K,
      (recModeEnc (recModeCall (recNodeInterval p s u).1 (recNodeInterval p s u).2 u.prod)).length ≤
      14 * (natEnc (thm1NPrime p)).length +
      (recTuples p.K).sup (fun w => (natListEnc (segPrimeGaps (recNodeInterval p s w).1 (recNodeInterval p s w).2)).length) + 40 := by
    intro u hu
    have hinv := recNodeInterval_inv hctx hs_lo hs_hi hu
    have hXL : (recNodeInterval p s u).1 + (recNodeInterval p s u).2 ≤ thm1NPrime p := hinv.hXL_le_n'
    have hXle : (natEnc (recNodeInterval p s u).1).length ≤ (natEnc (thm1NPrime p)).length :=
      natEnc_length_mono (by clear * - hXL; omega)
    have hLle : (natEnc (recNodeInterval p s u).2).length ≤ (natEnc (thm1NPrime p)).length :=
      natEnc_length_mono (by clear * - hXL; omega)
    have hMle : (natEnc u.prod).length ≤ (natEnc (thm1NPrime p)).length := by
      have hu2 := (mem_recTuples.mp hu).2
      have h1 : u.prod ≤ u.prod * u.prod := Nat.le_mul_self u.prod
      have h2 : p.K ≤ thm1NPrime p := Nat.le_mul_of_pos_right p.K hL0
      exact natEnc_length_mono (by clear * - hu2 h1 h2; omega)
    change (pairBitEnc (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc)) (listBitEnc natEnc)
      ((0, (((recNodeInterval p s u).1, (recNodeInterval p s u).2), u.prod)), [])).length ≤ _
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, nat2Enc, pairBitEnc_length,
      natEnc_length_zero, listBitEnc, List.length_nil]
    dsimp only
    clear * - hXle hLle hMle; omega
  have hModeRet : ∀ u ∈ recTuples p.K,
      (recModeEnc (recModeRet (segPrimeGaps (recNodeInterval p s u).1 (recNodeInterval p s u).2))).length ≤
      14 * (natEnc (thm1NPrime p)).length +
      (recTuples p.K).sup (fun w => (natListEnc (segPrimeGaps (recNodeInterval p s w).1 (recNodeInterval p s w).2)).length) + 40 := by
    intro u hu
    have hsup : (natListEnc (segPrimeGaps (recNodeInterval p s u).1 (recNodeInterval p s u).2)).length ≤
        (recTuples p.K).sup (fun w => (natListEnc (segPrimeGaps (recNodeInterval p s w).1 (recNodeInterval p s w).2)).length) :=
      Finset.le_sup (f := fun w => (natListEnc (segPrimeGaps (recNodeInterval p s w).1 (recNodeInterval p s w).2)).length) hu
    have htag : (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc) (2, ((0, 0), 0))).length ≤ 18 := by decide
    change (pairBitEnc (pairBitEnc natEnc (pairBitEnc nat2Enc natEnc)) natListEnc
      ((2, ((0, 0), 0)), segPrimeGaps (recNodeInterval p s u).1 (recNodeInterval p s u).2)).length ≤ _
    rw [pairBitEnc_length]; dsimp only
    clear * - hsup htag; omega
  have hGapsLenLe : ∀ u ∈ recTuples p.K,
      (natListEnc (segPrimeGaps (recNodeInterval p s u).1 (recNodeInterval p s u).2)).length ≤ LenB := by
    intro u hu
    have hsup : (natListEnc (segPrimeGaps (recNodeInterval p s u).1 (recNodeInterval p s u).2)).length ≤
        (recTuples p.K).sup (fun w => (natListEnc (segPrimeGaps (recNodeInterval p s w).1 (recNodeInterval p s w).2)).length) :=
      Finset.le_sup (f := fun w => (natListEnc (segPrimeGaps (recNodeInterval p s w).1 (recNodeInterval p s w).2)).length) hu
    unfold LenB recStateLenBound; dsimp only; rw [hp_eq]; clear * - hsup; omega
  -- Helper: depth bound `u.length + 1 ≤ thm1WorkW p`
  have hDepthLe : ∀ u ∈ recTuples p.K, u.length + 1 ≤ thm1WorkW p := by
    intro u hu
    have hinv := recNodeInterval_inv hctx hs_lo hs_hi hu
    have h2 : 3 ^ u.length ≤ u.prod := hinv.hM_ge
    have h3 : u.prod < p.K := by
      have ha := (mem_recTuples.mp hu).2
      have hb := Nat.le_mul_self u.prod
      clear * - ha hb; omega
    have h4 : (natEnc p.K).length ≤ thm1ConvBitN p := by
      have hKL : p.K ≤ thm1NPrime p := Nat.le_mul_of_pos_right p.K hL0
      have hm := natEnc_length_mono hKL
      unfold thm1ConvBitN; clear * - hm; omega
    have hlt2 : 2 ^ u.length < 2 ^ (natEnc p.K).length := by
      have h23 : 2 ^ u.length ≤ 3 ^ u.length := Nat.pow_le_pow_left (by decide) u.length
      have hpk : p.K < 2 ^ (natEnc p.K).length := TapeSubroutines.lt_two_pow_natEnc_length p.K
      clear * - h23 h2 h3 hpk; omega
    have hlt_len : u.length < (natEnc p.K).length := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
    unfold thm1WorkW; clear * - hlt_len h4; omega
  -- Strong induction on `meas := p.K - t.prod * t.prod`
  have hMain : ∀ meas : ℕ, ∀ (t : List ℕ),
      t ∈ recTuples p.K → p.K - t.prod * t.prod ≤ meas →
      2 * p.L0 ≤ (recNodeInterval p s t).1 →
      ∀ (rest : RecStk), RecStkValid p t.length rest →
      ∀ (fuel : ℕ),
        4 * (recSubtreeNodes p.K t).card - 2 ≤ fuel →
        fuel ≤ 16 * p.K + 16 →
        let iv := recNodeInterval p s t
        let st0 : RecLoopSt := ((fuel, ctx), (recModeCall iv.1 iv.2 t.prod, rest))
        let gs := segPrimeGaps iv.1 iv.2
        let subT := ∑ u ∈ recSubtreeNodes p.K t, recNodeOracleTime M ctx s u
        let subS := (recSubtreeNodes p.K t).sup (recNodeOracleSpace M ctx s)
        let subSteps := 8 * (recSubtreeNodes p.K t).card - 4
        if rest.1.isEmpty then
          recLoopRun st0 = gs ∧
          recLoopTime M st0 ≤ K * (subT + subSteps * LenB) ∧
          recLoopSpace M st0 ≤ K * (subS + LenB)
        else
          ∃ fuel' : ℕ,
            fuel' < fuel ∧ fuel - (4 * (recSubtreeNodes p.K t).card - 2) ≤ fuel' ∧
            let stRet : RecLoopSt := ((fuel', ctx), (recModeRet gs, rest))
            recLoopRun st0 = recLoopRun stRet ∧
            recLoopTime M st0 ≤ K * (subT + subSteps * LenB) + recLoopTime M stRet ∧
            recLoopSpace M st0 ≤ max (K * (subS + LenB)) (recLoopSpace M stRet) := by
    intro meas
    induction meas with
    | zero =>
      intro t ht hmeas
      have := (mem_recTuples.mp ht).2; omega
    | succ meas ih =>
      intro t ht hmeas hX_base rest hrest fuel hfuel_lo hfuel_hi
      set iv := recNodeInterval p s t
      set X := iv.1; set L := iv.2; set M_val := t.prod
      set A := thm1AM p.K M_val
      have hinv := recNodeInterval_inv hctx hs_lo hs_hi ht
      have hS_pos : 1 ≤ (recSubtreeNodes p.K t).card := Finset.card_pos.mpr ⟨t, self_mem_recSubtreeNodes ht⟩
      have hfuel_pos : 2 ≤ fuel := by omega
      have hf0 : fuel ≠ 0 := by omega
      -- Step 1: Execute Mode 0 (`CALL`) -> pushes `(fr.1, fr.2.1, fr.2.2)` onto `rest`
      have hEvSound := thm1_evalLarge_sound hctx hinv hX_base
      set fr := recEvalLargeFn (ctx, ((X, L), M_val))
      set stk1 : RecStk := (fr.1 :: rest.1, (fr.2.1 :: rest.2.1, fr.2.2 :: rest.2.2))
      set st0 : RecLoopSt := ((fuel, ctx), (recModeCall X L M_val, rest))
      set st1 : RecLoopSt := ((fuel - 1, ctx), (recModeStep, stk1))
      have hstep0 : recStepFn st0 = .inl st1 := by
        unfold recStepFn; dsimp only [st0, st1, stk1, fr, recModeCall]
        simp only [hf0, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      have hloop0 := recLoop_eq_inl M hstep0
      have hA_le : A ≤ max 3 (p.K + 1) := by
        unfold A thm1AM; split_ifs
        · exact le_max_left _ _
        · refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
          have h1 : (thm1CeilSqrt p.K + M_val - 1) / M_val ≤ thm1CeilSqrt p.K := by
            have hMpos := hinv.hM_pos
            have hlt : thm1CeilSqrt p.K + M_val - 1 < (thm1CeilSqrt p.K + 1) * M_val := by
              have hmul : thm1CeilSqrt p.K * 1 ≤ thm1CeilSqrt p.K * M_val := Nat.mul_le_mul_left _ hMpos
              have hr : (thm1CeilSqrt p.K + 1) * M_val = thm1CeilSqrt p.K * M_val + M_val := by ring
              clear * - hMpos hmul hr; omega
            exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt))
          have h2 := thm1CeilSqrt_le p.K
          have h3 : Nat.sqrt p.K ≤ p.K := Nat.sqrt_le_self p.K
          clear * - h1 h2 h3; omega
      have hCurA_bits : ∀ c : ℕ, c ≤ A + 1 → (natEnc c).length ≤ thm1WorkW p := by
        intro c hc
        have hK_le_n' : p.K ≤ thm1NPrime p := Nat.le_mul_of_pos_right p.K hL0
        have h1 : c ≤ thm1NPrime p + 4 := by clear * - hc hA_le hK_le_n' hK4; omega
        have h2 := natEnc_length_mono h1
        have h3 := natEnc_length_add_le (thm1NPrime p) 4
        have h4 : (natEnc 4).length = 3 := rfl
        unfold thm1WorkW thm1ConvBitN; clear * - h2 h3 h4; omega
      have hF_len : fr.2.2.length ≤ recMaxFlagsBound p := by
        have hOv := hEvSound.2.2.2.2.1
        unfold recMaxFlagsBound
        have hfl : fr.2.2.length ≤ Nat.floor (72 * (p.B2 : ℝ) * ((2 * thm1NPrime p : ℝ) *
            (Real.log (2 * thm1NPrime p : ℝ) + 1) ^ 3) / ((2 ^ p.R4 : ℝ) / (p.W1 : ℝ)) ^ 2) :=
          Nat.le_floor hOv
        clear * - hfl; omega
      have hT_le_of_len : ∀ T : FlatSyndromeTape, T.length = (L / p.W1) * p.B1 →
          T.length ≤ ((2 * p.L0) / p.W1 / 9 ^ t.length) * p.B1 := by
        intro T hTlen; rw [hTlen]
        refine Nat.mul_le_mul_right p.B1 ?_
        have h9 := hinv.hL_le_two_L0_div_9pow hK1
        have h1 : (L / p.W1) * 9 ^ t.length ≤ (2 * p.L0) / p.W1 := by
          rw [Nat.le_div_iff_mul_le hW1]
          calc (L / p.W1) * 9 ^ t.length * p.W1 = ((L / p.W1) * p.W1) * 9 ^ t.length := by ring
            _ ≤ L * 9 ^ t.length := Nat.mul_le_mul_right _ (Nat.div_mul_le_self L p.W1)
            _ ≤ 2 * p.L0 := h9
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1
      have hMkStkValid : ∀ (curA : ℕ) (T : FlatSyndromeTape), curA ≤ A + 1 → T.length = (L / p.W1) * p.B1 →
          RecStkValid p (t.length + 1) ([X, L, M_val, A, curA] :: rest.1, (T :: rest.2.1, fr.2.2 :: rest.2.2)) := by
        intro curA T hcurA hTlen
        have hmeta_bits : ∀ x ∈ [X, L, M_val, A, curA], (natEnc x).length ≤ thm1WorkW p := by
          have hXL : X + L ≤ thm1NPrime p := hinv.hXL_le_n'
          have hn'W : (natEnc (thm1NPrime p)).length ≤ thm1WorkW p := by unfold thm1WorkW thm1ConvBitN; omega
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hEq | hEq | hEq | hEq | hEq
          · rw [hEq]; exact le_trans (natEnc_length_mono (by clear * - hXL; omega)) hn'W
          · rw [hEq]; exact le_trans (natEnc_length_mono (by clear * - hXL; omega)) hn'W
          · rw [hEq]
            have hMn : M_val ≤ thm1NPrime p := by
              have h1 : M_val * M_val < p.K := (mem_recTuples.mp ht).2
              have h2 : M_val ≤ M_val * M_val := Nat.le_mul_self M_val
              have h3 : p.K ≤ thm1NPrime p := Nat.le_mul_of_pos_right p.K hL0
              clear * - h1 h2 h3; omega
            exact le_trans (natEnc_length_mono hMn) hn'W
          · rw [hEq]; exact hCurA_bits A (by omega)
          · rw [hEq]; exact hCurA_bits curA hcurA
        exact recStkValid_cons hrest rfl hmeta_bits hF_len hEvSound.2.2.2.1 (hT_le_of_len T hTlen)
      have hStk1Valid : RecStkValid p (t.length + 1) stk1 := by
        have hA3 : 3 ≤ A := thm1AM_ge_three p.K M_val
        have h := hMkStkValid 3 fr.2.1 (by omega) hEvSound.2.2.2.2.2.1
        dsimp only [stk1]; rw [hEvSound.1]; exact h
      have hSt0Len : (recLoopStEnc st0).length ≤ LenB :=
        recLoopStEnc_length_le_bound hctx (by have hd := hDepthLe t ht; dsimp only [p] at hd; clear * - hd; omega) hfuel_hi hrest (hModeCall t ht)
      have hSt1Len : (recLoopStEnc st1).length ≤ LenB :=
        recLoopStEnc_length_le_bound hctx (hDepthLe t ht) (by dsimp only [p] at hfuel_hi; clear * - hfuel_hi; omega) hStk1Valid hModeStep
      have hCost0 := recStepCost_le_of_step hCs hSt0Len (by rw [hstep0]; exact hSt1Len) h1L
        (aT := (tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)))
        (aS := (tmRecEvalLarge M).spaceOf (ctx, ((X, L), M_val)))
        (by dsimp only [st0, recModeCall]; simp [hf0])
        (by dsimp only [st0, recModeCall]; simp [hf0])
      -- Step 2: Inner induction over odd `curA` from `3` up to `A`!
      let oddRem (curA : ℕ) : Finset ℕ := (oddStepsRange A).filter (fun a => curA ≤ a)
      let remSubT (curA : ℕ) : ℕ :=
        ∑ a ∈ oddRem curA,
          (let ch := thm1ChildInterval (thm1AlignUnit p) X L a
           (tmNatMul M).timeOf (p.B2, p.W3) +
           (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, a), (X, L)) +
           (if ch.1 + ch.2 ≤ 2 * p.L0 then
              recExXorUpperT M p X L a ctx.2.2
            else
              (tmNatMul M).timeOf (M_val, a) + recExXorUpperT M p X L a (segPrimeGaps ch.1 ch.2) +
              ∑ u ∈ recSubtreeNodes p.K (a :: t), recNodeOracleTime M ctx s u))
      let remNodes (curA : ℕ) : ℕ := ∑ a ∈ oddRem curA, (recSubtreeNodes p.K (a :: t)).card
      set subS := (recSubtreeNodes p.K t).sup (recNodeOracleSpace M ctx s)
      have hNodeS_le : recNodeOracleSpace M ctx s t ≤ subS :=
        Finset.le_sup (f := recNodeOracleSpace M ctx s) (self_mem_recSubtreeNodes ht)
      have hInner : ∀ rem : ℕ, ∀ (curA : ℕ) (T : FlatSyndromeTape) (fcur : ℕ),
          Odd curA → 3 ≤ curA → curA ≤ A + 1 → A - curA ≤ rem →
          RecTapeSound p X L curA A T fr.2.2 →
          4 * remNodes curA + 1 ≤ fcur →
          fcur ≤ 16 * p.K + 16 →
          let stCur : RecLoopSt := ((fcur, ctx), (recModeStep, ([X, L, M_val, A, curA] :: rest.1, (T :: rest.2.1, fr.2.2 :: rest.2.2))))
          if rest.1.isEmpty then
            recLoopRun stCur = segPrimeGaps X L ∧
            recLoopTime M stCur ≤ K * (recDecUpperT M ctx X L + remSubT curA + (8 * remNodes curA + 2) * LenB) ∧
            recLoopSpace M stCur ≤ K * (subS + LenB)
          else
            ∃ fdone : ℕ,
              fdone < fcur ∧ fcur - (4 * remNodes curA + 1) ≤ fdone ∧
              let stRet : RecLoopSt := ((fdone, ctx), (recModeRet (segPrimeGaps X L), rest))
              recLoopRun stCur = recLoopRun stRet ∧
              recLoopTime M stCur ≤ K * (recDecUpperT M ctx X L + remSubT curA + (8 * remNodes curA + 2) * LenB) + recLoopTime M stRet ∧
              recLoopSpace M stCur ≤ max (K * (subS + LenB)) (recLoopSpace M stRet) := by
        intro rem
        induction rem with
        | zero =>
          intro curA T fcur hOdd h3 hcurA_hi hle0 hSound fcur_lo fcur_hi
          have hAle : A ≤ curA := by omega
          have hfcur0 : fcur ≠ 0 := by omega
          set stkCur : RecStk := ([X, L, M_val, A, curA] :: rest.1, (T :: rest.2.1, fr.2.2 :: rest.2.2))
          set stCur : RecLoopSt := ((fcur, ctx), (recModeStep, stkCur))
          have hCurValid : RecStkValid p (t.length + 1) stkCur := hMkStkValid curA T hcurA_hi hSound.1
          have hStCurLen : (recLoopStEnc stCur).length ≤ LenB :=
            recLoopStEnc_length_le_bound hctx (hDepthLe t ht) fcur_hi hCurValid hModeStep
          have hDecSound := thm1_decodeFrame_sound hctx hinv hAle hEvSound.2.2.1 hSound
          have hDecCost := hCdc hctx hinv hAle (hEvSound.2.1 ▸ hSound) (hEvSound.2.1 ▸ hEvSound.2.2.1) (hEvSound.2.1 ▸ hEvSound.2.2.2.1)
          have hDecT : (tmRecDecodeFrame M).timeOf (ctx, ((X, L), (T, fr.2.2))) ≤ Cdc * recDecUpperT M ctx X L := by
            rw [hEvSound.2.1]; exact hDecCost.1
          have hDecS : (tmRecDecodeFrame M).spaceOf (ctx, ((X, L), (T, fr.2.2))) ≤ Cdc * recDecUpperS M ctx X L := by
            rw [hEvSound.2.1]; exact hDecCost.2
          have hDecS_le : recDecUpperS M ctx X L ≤ subS := by
            refine le_trans ?_ hNodeS_le
            unfold recNodeOracleSpace; dsimp only [iv, X, L, M_val]
            rw [hctx.hp_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          have hstepDec : recStepFn stCur =
              if rest.1.isEmpty then .inr (segPrimeGaps X L)
              else .inl ((fcur - 1, ctx), (recModeRet (segPrimeGaps X L), rest)) := by
            unfold recStepFn; dsimp only [stCur, stkCur, recModeStep]
            simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
              metaX, metaL, metaA, metaCurA, hAle,
              decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
            rw [hDecSound.1]
            rfl
          have hOutLen : (match recStepFn stCur with | .inl st' => (recLoopStEnc st').length | .inr gs => (natListEnc gs).length) ≤ LenB := by
            rw [hstepDec]; split_ifs
            · exact hGapsLenLe t ht
            · exact recLoopStEnc_length_le_bound hctx
                (by have hd := hDepthLe t ht; dsimp only [p] at hd; clear * - hd; omega)
                (by dsimp only [p] at fcur_hi; clear * - fcur_hi; omega) hrest (hModeRet t ht)
          have hCostDec := recStepCost_le_of_step hCs hStCurLen hOutLen h1L
            (aT := Cdc * recDecUpperT M ctx X L) (aS := Cdc * subS)
            (by dsimp only [stCur, stkCur, recModeStep]
                simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                  metaX, metaL, metaA, metaCurA, hAle, Bool.false_eq_true, ↓reduceIte]
                exact hDecT)
            (by dsimp only [stCur, stkCur, recModeStep]
                simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                  metaX, metaL, metaA, metaCurA, hAle, Bool.false_eq_true, ↓reduceIte]
                exact le_trans hDecS (Nat.mul_le_mul_left Cdc hDecS_le))
          have hStepT_le : recStepCostT M stCur ≤ K * (recDecUpperT M ctx X L + 2 * LenB) := by
            have h1 := hCostDec.1
            have hm1 := Nat.mul_le_mul_right (recDecUpperT M ctx X L) hK_dc
            have hm2 := Nat.mul_le_mul_right LenB hK_step
            have hr1 : (2 * Cs + 20) * (Cdc * recDecUpperT M ctx X L + 3 * LenB) =
                ((2 * Cs + 20) * Cdc) * recDecUpperT M ctx X L + (3 * (2 * Cs + 20)) * LenB := by ring
            have hr2 : K * (recDecUpperT M ctx X L + 2 * LenB) = K * recDecUpperT M ctx X L + 2 * (K * LenB) := by ring
            clear * - h1 hm1 hm2 hr1 hr2; omega
          have hStepS_le : recStepCostS M stCur ≤ K * (subS + LenB) := by
            have h1 := hCostDec.2
            have hm1 := Nat.mul_le_mul_right subS hK_sp_dc
            have hm2 := Nat.mul_le_mul_right LenB hK_sp
            have hr1 : (Cs + 2) * (Cdc * subS + 3 * LenB) = ((Cs + 2) * Cdc) * subS + (3 * (Cs + 2)) * LenB := by ring
            have hr2 : K * (subS + LenB) = K * subS + K * LenB := by ring
            clear * - h1 hm1 hm2 hr1 hr2; omega
          split_ifs with he
          · have hstep_inr : recStepFn stCur = .inr (segPrimeGaps X L) := by rw [hstepDec, ite_eq_left_iff.mpr (fun h => absurd he h)]
            obtain ⟨hr, ht', hs'⟩ := recLoop_eq_inr M hstep_inr
            refine ⟨hr, le_trans (le_of_eq ht') (le_trans hStepT_le (Nat.mul_le_mul_left K (by
                have h2 : 2 * LenB ≤ (8 * remNodes curA + 2) * LenB := Nat.mul_le_mul_right LenB (by omega)
                clear * - h2; omega))),
              le_trans (le_of_eq hs') hStepS_le⟩
          · have hstep_inl : recStepFn stCur = .inl ((fcur - 1, ctx), (recModeRet (segPrimeGaps X L), rest)) := by
              rw [hstepDec, ite_eq_right_iff.mpr (fun h => absurd h he)]
            obtain ⟨hr, ht', hs'⟩ := recLoop_eq_inl M hstep_inl
            refine ⟨fcur - 1, by clear * - fcur_lo; omega, by clear * - fcur_lo; omega, hr, ?_, ?_⟩
            · rw [ht']
              have hmul := Nat.mul_le_mul_left K
                (show recDecUpperT M ctx X L + 2 * LenB ≤ recDecUpperT M ctx X L + remSubT curA + (8 * remNodes curA + 2) * LenB by
                  have h2 : 2 * LenB ≤ (8 * remNodes curA + 2) * LenB := Nat.mul_le_mul_right LenB (by omega)
                  clear * - h2; omega)
              clear * - hStepT_le hmul; omega
            · rw [hs']; exact max_le_max hStepS_le le_rfl
        | succ rem ihR =>
          intro curA T fcur hOdd h3 hcurA_hi hle_rem hSound fcur_lo fcur_hi
          by_cases hAle : A ≤ curA
          · exact ihR curA T fcur hOdd h3 hcurA_hi (by omega) hSound fcur_lo fcur_hi
          · have hcurA_lt : curA < A := by omega
            have hfcur0 : fcur ≠ 0 := by omega
            -- Partition `oddRem curA = {curA} ∪ oddRem (curA + 2)`
            have hmem_cur : curA ∈ oddRem curA := by
              simp only [oddRem, Finset.mem_filter, mem_oddStepsRange]; exact ⟨⟨hOdd, h3, hcurA_lt⟩, le_rfl⟩
            have hrem_erase : (oddRem curA).erase curA = oddRem (curA + 2) := by
              ext a; simp only [oddRem, Finset.mem_erase, Finset.mem_filter, mem_oddStepsRange]
              constructor
              · rintro ⟨hne, ⟨haOdd, ha3, haLt⟩, hge⟩
                refine ⟨⟨haOdd, ha3, haLt⟩, ?_⟩
                rcases hOdd with ⟨k1, rfl⟩; rcases haOdd with ⟨k2, rfl⟩; omega
              · rintro ⟨⟨haOdd, ha3, haLt⟩, hge⟩; exact ⟨by omega, ⟨haOdd, ha3, haLt⟩, by omega⟩
            have hremNodes_eq : remNodes curA = (recSubtreeNodes p.K (curA :: t)).card + remNodes (curA + 2) := by
              dsimp only [remNodes]
              rw [← Finset.add_sum_erase _ _ hmem_cur, hrem_erase]
            have hremSubT_eq : remSubT curA =
                (let ch := thm1ChildInterval (thm1AlignUnit p) X L curA
                 (tmNatMul M).timeOf (p.B2, p.W3) +
                 (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                 (if ch.1 + ch.2 ≤ 2 * p.L0 then
                    recExXorUpperT M p X L curA ctx.2.2
                  else
                    (tmNatMul M).timeOf (M_val, curA) + recExXorUpperT M p X L curA (segPrimeGaps ch.1 ch.2) +
                    ∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u)) +
                remSubT (curA + 2) := by
              dsimp only [remSubT]
              rw [← Finset.add_sum_erase _ _ hmem_cur, hrem_erase]
            have hchild_mem : curA :: t ∈ recTuples p.K := child_mem_recTuples ht hK1 hOdd h3 hcurA_lt
            have hchild_card : 1 ≤ (recSubtreeNodes p.K (curA :: t)).card :=
              Finset.card_pos.mpr ⟨curA :: t, self_mem_recSubtreeNodes hchild_mem⟩
            have hChInvAll := thm1RecInv_child hinv hK4 hUpos hUL0 hRound hOdd h3 hcurA_lt
            set ch := thm1ChildInterval (thm1AlignUnit p) X L curA
            have hCh_eq : recNodeInterval p s (curA :: t) = ch := rfl
            have hChSpec := thm1ChildInterval_spec (X := X) hUpos (le_trans hUpos hinv.hL_ge_U) (by omega : 1 ≤ curA)
            dsimp only at hChSpec
            have hOdd2 : Odd (curA + 2) := by rcases hOdd with ⟨k, rfl⟩; exact ⟨k + 1, by ring⟩
            set stkCur : RecStk := ([X, L, M_val, A, curA] :: rest.1, (T :: rest.2.1, fr.2.2 :: rest.2.2))
            set stCur : RecLoopSt := ((fcur, ctx), (recModeStep, stkCur))
            have hCurValid : RecStkValid p (t.length + 1) stkCur := hMkStkValid curA T hcurA_hi hSound.1
            have hStCurLen : (recLoopStEnc stCur).length ≤ LenB :=
              recLoopStEnc_length_le_bound hctx (hDepthLe t ht) fcur_hi hCurValid hModeStep
            -- Child space bound in `subS`
            have hChildStepS_le :
                ((tmNatMul M).spaceOf (p.B2, p.W3) +
                 (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, curA), (X, L)) +
                 (if ch.1 + ch.2 ≤ 2 * p.L0 then
                    recExXorUpperS M p X L curA ctx.2.2
                  else
                    (tmNatMul M).spaceOf (M_val, curA) + recExXorUpperS M p X L curA (segPrimeGaps ch.1 ch.2))) ≤ subS := by
              refine le_trans ?_ hNodeS_le
              unfold recNodeOracleSpace; dsimp only [iv, X, L, M_val, A]
              rw [hctx.hp_eq]
              refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
              exact Finset.le_sup (f := fun a =>
                let ch' := thm1ChildInterval (thm1AlignUnit p) X L a
                (tmNatMul M).spaceOf (p.B2, p.W3) +
                (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, a), (X, L)) +
                (if ch'.1 + ch'.2 ≤ 2 * p.L0 then
                   recExXorUpperS M p X L a ctx.2.2
                 else
                   (tmNatMul M).spaceOf (M_val, a) + recExXorUpperS M p X L a (segPrimeGaps ch'.1 ch'.2)))
                (mem_oddStepsRange.mpr ⟨hOdd, h3, hcurA_lt⟩)
            by_cases hbase : ch.1 + ch.2 ≤ 2 * p.L0
            · -- Subcase 2a: Base-tape XOR (`ch.1 + ch.2 ≤ 2 * p.L0`)
              have hbase' : (thm1ChildInterval (thm1AlignUnit p) X L curA).1 +
                  (thm1ChildInterval (thm1AlignUnit p) X L curA).2 ≤ 2 * p.L0 := hbase
              set T' := recExtractXorFn ((p, ((X, L), curA)), (T, ctx.2.2))
              set stkNext : RecStk := ([X, L, M_val, A, curA + 2] :: rest.1, (T' :: rest.2.1, fr.2.2 :: rest.2.2))
              set stNext : RecLoopSt := ((fcur - 1, ctx), (recModeStep, stkNext))
              have hCovBase : ∀ q : ℕ, q.Prime → q ≠ 2 → X ≤ curA ^ 2 * q → curA ^ 2 * q < X + L → q ∈ gapDecode ctx.2.2 := by
                intro q hqPr hqNe2 hlo hhi
                rw [hP_dec, thm2OddPrimesBelow_mem_iff]
                refine ⟨hqPr, by have := hqPr.two_le; omega, ?_⟩
                have hq_lt_ch : q < ch.1 + ch.2 := by
                  have h1 : curA ^ 2 * q < (ch.1 + ch.2) * (curA * curA) := lt_of_lt_of_le hhi hChSpec.2.2.2.2.2.1
                  have h2 : curA ^ 2 * q = q * (curA * curA) := by ring
                  rw [h2] at h1
                  exact Nat.lt_of_mul_lt_mul_right h1
                clear * - hq_lt_ch hbase; omega
              have hSound' := thm1_extractXor_sound hctx hinv hOdd h3 hcurA_lt hSound hP_pw hP_oddPr hCovBase
              have hNextValid : RecStkValid p (t.length + 1) stkNext := hMkStkValid (curA + 2) T' (by clear * - hcurA_lt; omega) hSound'.1
              have hStNextLen : (recLoopStEnc stNext).length ≤ LenB :=
                recLoopStEnc_length_le_bound hctx (hDepthLe t ht) (by dsimp only [p] at fcur_hi; clear * - fcur_hi; omega) hNextValid hModeStep
              have hstepB : recStepFn stCur = .inl stNext := by
                unfold recStepFn; dsimp only [stCur, stNext, stkCur, stkNext, recModeStep, T']
                rw [hp_eq, hUeq]
                simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                  metaX, metaL, metaM, metaA, metaCurA, hAle, hbase',
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
              have hExCost := hCex (a := curA) (gs := ctx.2.2) hctx hinv (by clear * - h3; omega) hSound.1
              have hExT0 : (tmRecExtractXor M).timeOf ((p, ((X, L), curA)), (T, ctx.2.2)) ≤
                  Cex * recExXorUpperT M p X L curA ctx.2.2 := hExCost.1
              have hExS0 : (tmRecExtractXor M).spaceOf ((p, ((X, L), curA)), (T, ctx.2.2)) ≤
                  Cex * recExXorUpperS M p X L curA ctx.2.2 := hExCost.2
              have hCostB := recStepCost_le_of_step hCs hStCurLen (by rw [hstepB]; exact hStNextLen) h1L
                (aT := Cex * ((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                  recExXorUpperT M p X L curA ctx.2.2))
                (aS := Cex * subS)
                (by dsimp only [stCur, stkCur, recModeStep]
                    rw [hp_eq, hUeq]
                    simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                      metaX, metaL, metaA, metaCurA, hAle, hbase', Bool.false_eq_true, ↓reduceIte]
                    have hm : (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) ≤
                        Cex * ((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L))) :=
                      Nat.le_mul_of_pos_left _ hCex1
                    have hr : Cex * ((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                        recExXorUpperT M p X L curA ctx.2.2) =
                        Cex * ((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L))) +
                        Cex * recExXorUpperT M p X L curA ctx.2.2 := by ring
                    clear * - hExT0 hm hr; omega)
                (by dsimp only [stCur, stkCur, recModeStep]
                    rw [hp_eq, hUeq]
                    simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                      metaX, metaL, metaA, metaCurA, hAle, hbase', Bool.false_eq_true, ↓reduceIte]
                    rw [ite_eq_left_iff.mpr (fun h => absurd hbase h)] at hChildStepS_le
                    have hm : (tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, curA), (X, L)) ≤
                        Cex * ((tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, curA), (X, L))) :=
                      Nat.le_mul_of_pos_left _ hCex1
                    have hm2 := Nat.mul_le_mul_left Cex hChildStepS_le
                    have hr : Cex * ((tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, curA), (X, L)) +
                        recExXorUpperS M p X L curA ctx.2.2) =
                        Cex * ((tmNatMul M).spaceOf (p.B2, p.W3) + (tmThm1ChildInterval M).spaceOf ((thm1AlignUnit p, curA), (X, L))) +
                        Cex * recExXorUpperS M p X L curA ctx.2.2 := by ring
                    clear * - hExS0 hm hm2 hr; omega)
              have hloopB := recLoop_eq_inl M hstepB
              have hRec := ihR (curA + 2) T' (fcur - 1) hOdd2 (by clear * - h3; omega) (by clear * - hcurA_lt; omega)
                (by clear * - hle_rem hcurA_lt; omega) hSound' (by clear * - fcur_lo hremNodes_eq hchild_card; omega) (by clear * - fcur_hi; omega)
              have hStepBT : recStepCostT M stCur ≤
                  K * (((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                    recExXorUpperT M p X L curA ctx.2.2) + 8 * (recSubtreeNodes p.K (curA :: t)).card * LenB) := by
                have h1 := hCostB.1
                set U0 := (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                  recExXorUpperT M p X L curA ctx.2.2
                have hm1 := Nat.mul_le_mul_right U0 hK_ex
                have h8c : LenB ≤ 8 * (recSubtreeNodes p.K (curA :: t)).card * LenB :=
                  Nat.le_mul_of_pos_left LenB (by clear * - hchild_card; omega)
                have hm2 := le_trans (Nat.mul_le_mul_right LenB hK_step) (Nat.mul_le_mul_left K h8c)
                have hr1 : (2 * Cs + 20) * (Cex * U0 + 3 * LenB) = ((2 * Cs + 20) * Cex) * U0 + (3 * (2 * Cs + 20)) * LenB := by ring
                have hr2 : K * (U0 + 8 * (recSubtreeNodes p.K (curA :: t)).card * LenB) =
                    K * U0 + K * (8 * (recSubtreeNodes p.K (curA :: t)).card * LenB) := by ring
                clear * - h1 hm1 hm2 hr1 hr2; omega
              have hStepBS : recStepCostS M stCur ≤ K * (subS + LenB) := by
                have h1 := hCostB.2
                have hm1 := Nat.mul_le_mul_right subS hK_sp_ex
                have hm2 := Nat.mul_le_mul_right LenB hK_sp
                have hr1 : (Cs + 2) * (Cex * subS + 3 * LenB) = ((Cs + 2) * Cex) * subS + (3 * (Cs + 2)) * LenB := by ring
                have hr2 : K * (subS + LenB) = K * subS + K * LenB := by ring
                clear * - h1 hm1 hm2 hr1 hr2; omega
              split_ifs at hRec ⊢ with he
              · refine ⟨by rw [hloopB.1]; exact hRec.1, ?_, ?_⟩
                · rw [hloopB.2.1, hremSubT_eq, hremNodes_eq]; dsimp only
                  rw [ite_eq_left_iff.mpr (fun h => absurd hbase' h)]
                  have hadd := Nat.add_le_add hStepBT hRec.2.1
                  refine le_trans hadd (le_of_eq ?_); ring
                · rw [hloopB.2.2]; exact max_le hStepBS hRec.2.2
              · rcases hRec with ⟨fdone, hfd_lt, hfd_lo, hr, ht', hs'⟩
                refine ⟨fdone, by clear * - hfd_lt fcur_lo; omega, by clear * - hfd_lo hremNodes_eq hchild_card; omega,
                  by rw [hloopB.1]; exact hr, ?_, ?_⟩
                · rw [hloopB.2.1, hremSubT_eq, hremNodes_eq]; dsimp only
                  rw [ite_eq_left_iff.mpr (fun h => absurd hbase' h)]
                  have hadd := Nat.add_le_add hStepBT ht'
                  refine le_trans hadd (le_of_eq ?_); ring
                · rw [hloopB.2.2]
                  exact max_le (le_trans hStepBS (le_max_left _ _)) hs'
            · -- Subcase 2b: Recursive child call (`2 * p.L0 ≤ ch.1`)
              have hbase' : ¬ ((thm1ChildInterval (thm1AlignUnit p) X L curA).1 +
                  (thm1ChildInterval (thm1AlignUnit p) X L curA).2 ≤ 2 * p.L0) := hbase
              have hChBase : 2 * p.L0 ≤ ch.1 := Or.resolve_left hChInvAll.2 hbase
              -- Step 2b-i: Push `CALL (ch.1, ch.2, M_val * curA)` onto `stkCur`
              set stPush : RecLoopSt := ((fcur - 1, ctx), (recModeCall ch.1 ch.2 (M_val * curA), stkCur))
              have hstepP : recStepFn stCur = .inl stPush := by
                unfold recStepFn; dsimp only [stCur, stPush, stkCur, recModeStep]
                rw [hp_eq, hUeq]
                simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                  metaX, metaL, metaM, metaA, metaCurA, hAle, hbase',
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                rfl
              have hProdEq : (curA :: t).prod = M_val * curA := by simp only [List.prod_cons, M_val, mul_comm]
              have hStPushLen : (recLoopStEnc stPush).length ≤ LenB := by
                have hMC := hModeCall (curA :: t) hchild_mem
                rw [hCh_eq, hProdEq] at hMC
                exact recLoopStEnc_length_le_bound hctx (hDepthLe t ht) (by dsimp only [p] at fcur_hi; clear * - fcur_hi; omega) hCurValid hMC
              have hCostP := recStepCost_le_of_step hCs hStCurLen (by rw [hstepP]; exact hStPushLen) h1L
                (aT := (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                  (tmNatMul M).timeOf (M_val, curA))
                (aS := subS)
                (by dsimp only [stCur, stkCur, recModeStep]
                    rw [hp_eq, hUeq]
                    simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                      metaX, metaL, metaM, metaA, metaCurA, hAle, hbase', Bool.false_eq_true, ↓reduceIte]
                    exact le_rfl)
                (by dsimp only [stCur, stkCur, recModeStep]
                    rw [hp_eq, hUeq]
                    simp only [hfcur0, Nat.one_ne_zero, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                      metaX, metaL, metaM, metaA, metaCurA, hAle, hbase', Bool.false_eq_true, ↓reduceIte]
                    rw [ite_eq_right_iff.mpr (fun h => absurd h hbase)] at hChildStepS_le
                    clear * - hChildStepS_le; omega)
              have hloopP := recLoop_eq_inl M hstepP
              -- Step 2b-ii: Apply strong IH `ih` to child `(curA :: t)`!
              have hMeasDrop : p.K - (curA :: t).prod * (curA :: t).prod ≤ meas := by
                rw [hProdEq]
                have hMpos : 1 ≤ M_val := hinv.hM_pos
                have hlt_sq : M_val * M_val < (M_val * curA) * (M_val * curA) := by
                  have h1 : M_val < M_val * curA := by
                    have := Nat.mul_le_mul_left M_val h3; clear * - hMpos this; omega
                  exact Nat.mul_lt_mul'' h1 h1
                have hlt_K : (M_val * curA) * (M_val * curA) < p.K := by
                  have := (mem_recTuples.mp hchild_mem).2; rwa [hProdEq] at this
                clear * - hlt_sq hlt_K hmeas; omega
              have hChildIH := ih (curA :: t) hchild_mem hMeasDrop (by rwa [hCh_eq])
                stkCur (by simpa [List.length_cons] using hCurValid)
                (fcur - 1) (by clear * - fcur_lo hremNodes_eq hchild_card; omega) (by clear * - fcur_hi; omega)
              simp only [hCh_eq, hProdEq, stkCur, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hChildIH
              rcases hChildIH with ⟨fchild, hfch_lt, hfch_lo, hch_run, hch_T, hch_S⟩
              have hfch_ge2 : 4 * remNodes (curA + 2) + 2 ≤ fchild := by
                clear * - fcur_lo hfch_lo hremNodes_eq hchild_card; omega
              have hfch0 : fchild ≠ 0 := by clear * - hfch_ge2; omega
              -- Step 2b-iii: Execute `RET (segPrimeGaps ch.1 ch.2)` XOR step!
              set gsCh := segPrimeGaps ch.1 ch.2
              set stRetCh : RecLoopSt := ((fchild, ctx), (recModeRet gsCh, stkCur))
              set T' := recExtractXorFn ((p, ((X, L), curA)), (T, gsCh))
              set stkNext : RecStk := ([X, L, M_val, A, curA + 2] :: rest.1, (T' :: rest.2.1, fr.2.2 :: rest.2.2))
              set stNext : RecLoopSt := ((fchild - 1, ctx), (recModeStep, stkNext))
              have hCh1_ge4 : 4 ≤ ch.1 := by
                have hL0_ge2 : 2 ≤ p.L0 := by
                  have hU2 : 2 ≤ thm1AlignUnit p := by
                    unfold thm1AlignUnit
                    have hbw : 1 ≤ p.B2 * p.W3 := Nat.mul_pos hB2 hW3
                    have hr : 2 * p.B2 * p.W3 = 2 * (p.B2 * p.W3) := by ring
                    clear * - hbw hr; omega
                  exact le_trans hU2 (Nat.le_of_dvd hL0 hUL0)
                clear * - hChBase hL0_ge2; omega
              have hG_pw : (gapDecode gsCh).Pairwise (· < ·) := segPrimeGaps_pairwise_lt ch.1 ch.2 (by clear * - hCh1_ge4; omega)
              have hG_oddPr : ∀ q ∈ gapDecode gsCh, q.Prime ∧ q ≠ 2 := by
                intro q hq; rw [segPrimeGaps_mem_iff (by clear * - hCh1_ge4; omega)] at hq; exact ⟨hq.2.2, by clear * - hq hCh1_ge4; omega⟩
              have hG_cov : ∀ q : ℕ, q.Prime → q ≠ 2 → X ≤ curA ^ 2 * q → curA ^ 2 * q < X + L → q ∈ gapDecode gsCh := by
                intro q hqPr _ hlo hhi
                rw [segPrimeGaps_mem_iff (by clear * - hCh1_ge4; omega)]
                refine ⟨?_, ?_, hqPr⟩
                · have h1 : ch.1 * (curA * curA) ≤ curA ^ 2 * q := le_trans hChSpec.2.2.2.1 hlo
                  have h2 : curA ^ 2 * q = q * (curA * curA) := by ring
                  rw [h2] at h1
                  exact Nat.le_of_mul_le_mul_right h1 (by positivity)
                · have h1 : curA ^ 2 * q < (ch.1 + ch.2) * (curA * curA) := lt_of_lt_of_le hhi hChSpec.2.2.2.2.2.1
                  have h2 : curA ^ 2 * q = q * (curA * curA) := by ring
                  rw [h2] at h1
                  exact Nat.lt_of_mul_lt_mul_right h1
              have hSound' := thm1_extractXor_sound hctx hinv hOdd h3 hcurA_lt hSound hG_pw hG_oddPr hG_cov
              have hNextValid : RecStkValid p (t.length + 1) stkNext := hMkStkValid (curA + 2) T' (by clear * - hcurA_lt; omega) hSound'.1
              have hStRetChLen : (recLoopStEnc stRetCh).length ≤ LenB := by
                have hMR := hModeRet (curA :: t) hchild_mem
                rw [hCh_eq] at hMR
                exact recLoopStEnc_length_le_bound hctx (hDepthLe t ht) (by dsimp only [p] at fcur_hi; clear * - hfch_lt fcur_hi; omega) hCurValid hMR
              have hStNextLen : (recLoopStEnc stNext).length ≤ LenB :=
                recLoopStEnc_length_le_bound hctx (hDepthLe t ht) (by dsimp only [p] at fcur_hi; clear * - hfch_lt fcur_hi; omega) hNextValid hModeStep
              have h2ne0 : ¬ ((2 : ℕ) = 0) := by decide
              have h2ne1 : ¬ ((2 : ℕ) = 1) := by decide
              have hstepR : recStepFn stRetCh = .inl stNext := by
                unfold recStepFn; dsimp only [stRetCh, stNext, stkCur, stkNext, recModeRet, T']
                rw [hp_eq]
                simp only [hfch0, h2ne0, h2ne1, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                  metaX, metaL, metaM, metaA, metaCurA,
                  decide_false, Bool.false_eq_true, ↓reduceIte]
              have hExCost := hCex (a := curA) (gs := gsCh) hctx hinv (by clear * - h3; omega) hSound.1
              have hExT : (tmRecExtractXor M).timeOf ((p, ((X, L), curA)), (T, gsCh)) ≤
                  Cex * recExXorUpperT M p X L curA gsCh := hExCost.1
              have hExS : (tmRecExtractXor M).spaceOf ((p, ((X, L), curA)), (T, gsCh)) ≤
                  Cex * recExXorUpperS M p X L curA gsCh := hExCost.2
              have hCostR := recStepCost_le_of_step hCs hStRetChLen (by rw [hstepR]; exact hStNextLen) h1L
                (aT := Cex * recExXorUpperT M p X L curA gsCh) (aS := Cex * subS)
                (by dsimp only [stRetCh, stkCur, recModeRet]
                    rw [hp_eq]
                    simp only [hfch0, h2ne0, h2ne1, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                      metaX, metaL, metaCurA, Bool.false_eq_true, ↓reduceIte]
                    exact hExT)
                (by dsimp only [stRetCh, stkCur, recModeRet]
                    rw [hp_eq]
                    simp only [hfch0, h2ne0, h2ne1, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                      metaX, metaL, metaCurA, Bool.false_eq_true, ↓reduceIte]
                    rw [ite_eq_right_iff.mpr (fun h => absurd h hbase)] at hChildStepS_le
                    exact le_trans hExS (Nat.mul_le_mul_left Cex (by clear * - hChildStepS_le; omega)))
              have hloopR := recLoop_eq_inl M hstepR
              -- Step 2b-iv: Continue inner loop from `stNext`
              have hRec := ihR (curA + 2) T' (fchild - 1) hOdd2 (by clear * - h3; omega) (by clear * - hcurA_lt; omega)
                (by clear * - hle_rem hcurA_lt; omega) hSound' (by clear * - hfch_ge2; omega) (by clear * - hfch_lt fcur_hi; omega)
              have hSubS_ch_le : (recSubtreeNodes p.K (curA :: t)).sup (recNodeOracleSpace M ctx s) ≤ subS :=
                Finset.sup_mono (Finset.Subset.trans recSubtreeNodes_child_subset (Finset.erase_subset t _))
              have hPR_T : recStepCostT M stCur + recStepCostT M stRetCh +
                  K * ((∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u) +
                    (8 * (recSubtreeNodes p.K (curA :: t)).card - 4) * LenB) ≤
                  K * (((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                    ((tmNatMul M).timeOf (M_val, curA) + recExXorUpperT M p X L curA gsCh +
                      ∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u)) +
                    8 * (recSubtreeNodes p.K (curA :: t)).card * LenB) := by
                have hP1 := hCostP.1; have hR1 := hCostR.1
                set U1 := (tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                  (tmNatMul M).timeOf (M_val, curA)
                set U2 := recExXorUpperT M p X L curA gsCh
                set U3 := ∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u
                have hm1 := Nat.mul_le_mul_right U1 (le_trans (show 2 * Cs + 20 ≤ 3 * (2 * Cs + 20) by clear * -; omega) hK_step)
                have hm2 := Nat.mul_le_mul_right U2 hK_ex
                have h6 : 6 * (2 * Cs + 20) * LenB ≤ K * (4 * LenB) := by
                  have hle : 6 * (2 * Cs + 20) ≤ 4 * K := by clear * - hK_step; omega
                  have hm := Nat.mul_le_mul_right LenB hle
                  have hr : 4 * K * LenB = K * (4 * LenB) := by ring
                  linarith only [hm, hr]
                have h4eq : (8 * (recSubtreeNodes p.K (curA :: t)).card - 4) * LenB + 4 * LenB =
                    8 * (recSubtreeNodes p.K (curA :: t)).card * LenB := by
                  have hc4 : 4 ≤ 8 * (recSubtreeNodes p.K (curA :: t)).card := by clear * - hchild_card; omega
                  rw [← Nat.add_mul, Nat.sub_add_cancel hc4]
                have hrP : (2 * Cs + 20) * (U1 + 3 * LenB) = (2 * Cs + 20) * U1 + 3 * (2 * Cs + 20) * LenB := by ring
                have hrR : (2 * Cs + 20) * (Cex * U2 + 3 * LenB) = ((2 * Cs + 20) * Cex) * U2 + 3 * (2 * Cs + 20) * LenB := by ring
                have hrTot : K * (((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                    ((tmNatMul M).timeOf (M_val, curA) + U2 + U3)) +
                    ((8 * (recSubtreeNodes p.K (curA :: t)).card - 4) * LenB + 4 * LenB)) =
                    K * U1 + K * U2 + K * (U3 + (8 * (recSubtreeNodes p.K (curA :: t)).card - 4) * LenB) + K * (4 * LenB) := by
                  dsimp only [U1]; ring
                rw [← h4eq, hrTot]
                have h6eq : 3 * (2 * Cs + 20) * LenB + 3 * (2 * Cs + 20) * LenB = 6 * (2 * Cs + 20) * LenB := by ring
                linarith only [hP1, hR1, hm1, hm2, h6, hrP, hrR, h6eq]
              have hPS : recStepCostS M stCur ≤ K * (subS + LenB) := by
                have h1 := hCostP.2
                have hm1 := Nat.mul_le_mul_right subS (le_trans (show Cs + 2 ≤ 3 * (Cs + 2) by clear * -; omega) hK_sp)
                have hm2 := Nat.mul_le_mul_right LenB hK_sp
                have hr1 : (Cs + 2) * (subS + 3 * LenB) = (Cs + 2) * subS + (3 * (Cs + 2)) * LenB := by ring
                have hr2 : K * (subS + LenB) = K * subS + K * LenB := by ring
                clear * - h1 hm1 hm2 hr1 hr2; omega
              have hRS : recStepCostS M stRetCh ≤ K * (subS + LenB) := by
                have h1 := hCostR.2
                have hm1 := Nat.mul_le_mul_right subS hK_sp_ex
                have hm2 := Nat.mul_le_mul_right LenB hK_sp
                have hr1 : (Cs + 2) * (Cex * subS + 3 * LenB) = ((Cs + 2) * Cex) * subS + (3 * (Cs + 2)) * LenB := by ring
                have hr2 : K * (subS + LenB) = K * subS + K * LenB := by ring
                clear * - h1 hm1 hm2 hr1 hr2; omega
              have hChS' : K * ((recSubtreeNodes p.K (curA :: t)).sup (recNodeOracleSpace M ctx s) + LenB) ≤ K * (subS + LenB) :=
                Nat.mul_le_mul_left K (Nat.add_le_add_right hSubS_ch_le LenB)
              split_ifs at hRec ⊢ with he
              · refine ⟨by rw [hloopP.1, hch_run, hloopR.1]; exact hRec.1, ?_, ?_⟩
                · rw [hloopP.2.1, hremSubT_eq, hremNodes_eq]; dsimp only
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hbase')]
                  have h1 : recLoopTime M stPush ≤
                      K * ((∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u) +
                        (8 * (recSubtreeNodes p.K (curA :: t)).card - 4) * LenB) +
                      (recStepCostT M stRetCh + recLoopTime M stNext) := by
                    rw [← hloopR.2.1]; exact hch_T
                  have hRecT : recLoopTime M stNext ≤
                      K * (recDecUpperT M ctx X L + remSubT (curA + 2) + (8 * remNodes (curA + 2) + 2) * LenB) := hRec.2.1
                  have h2 := Nat.add_le_add hPR_T hRecT
                  have h3 : recStepCostT M stCur + recLoopTime M stPush ≤
                      K * (((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                        ((tmNatMul M).timeOf (M_val, curA) + recExXorUpperT M p X L curA gsCh +
                          ∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u)) +
                        8 * (recSubtreeNodes p.K (curA :: t)).card * LenB) +
                      K * (recDecUpperT M ctx X L + remSubT (curA + 2) + (8 * remNodes (curA + 2) + 2) * LenB) := by
                    clear * - h1 h2; omega
                  refine le_trans h3 (le_of_eq ?_); ring
                · rw [hloopP.2.2]
                  refine max_le hPS (le_trans hch_S (max_le hChS' ?_))
                  rw [hloopR.2.2]; exact max_le hRS hRec.2.2
              · rcases hRec with ⟨fdone, hfd_lt, hfd_lo, hr, ht', hs'⟩
                refine ⟨fdone, by clear * - hfd_lt hfch_lt fcur_lo; omega,
                  by clear * - hfd_lo hfch_lo hremNodes_eq hchild_card; omega,
                  by rw [hloopP.1, hch_run, hloopR.1]; exact hr, ?_, ?_⟩
                · rw [hloopP.2.1, hremSubT_eq, hremNodes_eq]; dsimp only
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hbase')]
                  have h1 : recLoopTime M stPush ≤
                      K * ((∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u) +
                        (8 * (recSubtreeNodes p.K (curA :: t)).card - 4) * LenB) +
                      (recStepCostT M stRetCh + recLoopTime M stNext) := by
                    rw [← hloopR.2.1]; exact hch_T
                  have ht'' : recLoopTime M stNext ≤
                      K * (recDecUpperT M ctx X L + remSubT (curA + 2) + (8 * remNodes (curA + 2) + 2) * LenB) +
                      recLoopTime M ((fdone, ctx), (recModeRet (segPrimeGaps X L), rest)) := ht'
                  have h2 := Nat.add_le_add hPR_T ht''
                  have h3 : recStepCostT M stCur + recLoopTime M stPush ≤
                      K * (((tmNatMul M).timeOf (p.B2, p.W3) + (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, curA), (X, L)) +
                        ((tmNatMul M).timeOf (M_val, curA) + recExXorUpperT M p X L curA gsCh +
                          ∑ u ∈ recSubtreeNodes p.K (curA :: t), recNodeOracleTime M ctx s u)) +
                        8 * (recSubtreeNodes p.K (curA :: t)).card * LenB) +
                      K * (recDecUpperT M ctx X L + remSubT (curA + 2) + (8 * remNodes (curA + 2) + 2) * LenB) +
                      recLoopTime M ((fdone, ctx), (recModeRet (segPrimeGaps X L), rest)) := by
                    clear * - h1 h2; omega
                  refine le_trans h3 (le_of_eq ?_); ring
                · rw [hloopP.2.2]
                  refine max_le (le_trans hPS (le_max_left _ _)) (le_trans hch_S (max_le (le_trans hChS' (le_max_left _ _)) ?_))
                  rw [hloopR.2.2]
                  exact max_le (le_trans hRS (le_max_left _ _)) hs'
      -- Step 3: Instantiate `hInner` at `curA = 3`, `T = fr.2.1`, `fcur = fuel - 1` and combine with `CALL` step!
      have hOddRem3 : oddRem 3 = oddStepsRange A := by
        ext a; simp only [oddRem, Finset.mem_filter, mem_oddStepsRange]
        exact ⟨fun h => h.1, fun h => ⟨h, h.2.1⟩⟩
      have hRemNodes3_le : remNodes 3 + 1 ≤ (recSubtreeNodes p.K t).card := by
        dsimp only [remNodes]; rw [hOddRem3]; exact recSubtreeNodes_card_sum_le ht
      have hA3 : 3 ≤ A := thm1AM_ge_three p.K M_val
      have hIn3 := hInner (A - 3) 3 fr.2.1 (fuel - 1) ⟨1, rfl⟩ le_rfl (by clear * - hA3; omega) le_rfl
        hEvSound.2.2.2.2.2 (by clear * - hfuel_lo hRemNodes3_le hS_pos; omega) (by clear * - hfuel_hi; omega)
      have hSt1_eq : st1 = ((fuel - 1, ctx), (recModeStep, ([X, L, M_val, A, 3] :: rest.1, (fr.2.1 :: rest.2.1, fr.2.2 :: rest.2.2)))) := by
        dsimp only [st1, stk1]; rw [hEvSound.1]
      rw [← hSt1_eq] at hIn3
      -- Relate `(tmRecEvalLarge M).timeOf + recDecUpperT + remSubT 3` to `subT`!
      have hSubT_ge : (tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + recDecUpperT M ctx X L + remSubT 3 ≤
          ∑ u ∈ recSubtreeNodes p.K t, recNodeOracleTime M ctx s u := by
        have hdisj : (oddStepsRange A : Set ℕ).PairwiseDisjoint (fun a => recSubtreeNodes p.K (a :: t)) :=
          fun _ _ _ _ hne => recSubtreeNodes_children_disjoint hne
        have hsub : (oddStepsRange A).biUnion (fun a => recSubtreeNodes p.K (a :: t)) ⊆
            (recSubtreeNodes p.K t).erase t := by
          intro u hu; rcases Finset.mem_biUnion.mp hu with ⟨a, _, hua⟩; exact recSubtreeNodes_child_subset hua
        have hsum_er : ∑ a ∈ oddStepsRange A, ∑ u ∈ recSubtreeNodes p.K (a :: t), recNodeOracleTime M ctx s u ≤
            ∑ u ∈ (recSubtreeNodes p.K t).erase t, recNodeOracleTime M ctx s u := by
          rw [← Finset.sum_biUnion hdisj]
          exact Finset.sum_le_sum_of_subset hsub
        have hsplit : ∑ u ∈ recSubtreeNodes p.K t, recNodeOracleTime M ctx s u =
            recNodeOracleTime M ctx s t + ∑ u ∈ (recSubtreeNodes p.K t).erase t, recNodeOracleTime M ctx s u :=
          (Finset.add_sum_erase _ _ (self_mem_recSubtreeNodes ht)).symm
        have hrem3_le : remSubT 3 ≤
            (∑ a ∈ oddStepsRange A,
              let ch := thm1ChildInterval (thm1AlignUnit p) X L a
              (tmNatMul M).timeOf (p.B2, p.W3) +
              (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, a), (X, L)) +
              (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperT M p X L a ctx.2.2
               else (tmNatMul M).timeOf (M_val, a) + recExXorUpperT M p X L a (segPrimeGaps ch.1 ch.2))) +
            ∑ a ∈ oddStepsRange A, ∑ u ∈ recSubtreeNodes p.K (a :: t), recNodeOracleTime M ctx s u := by
          dsimp only [remSubT]; rw [hOddRem3, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs <;> omega
        have hNodeT_eq : recNodeOracleTime M ctx s t =
            (tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + recDecUpperT M ctx X L +
            ∑ a ∈ oddStepsRange A,
              let ch := thm1ChildInterval (thm1AlignUnit p) X L a
              (tmNatMul M).timeOf (p.B2, p.W3) +
              (tmThm1ChildInterval M).timeOf ((thm1AlignUnit p, a), (X, L)) +
              (if ch.1 + ch.2 ≤ 2 * p.L0 then recExXorUpperT M p X L a ctx.2.2
               else (tmNatMul M).timeOf (M_val, a) + recExXorUpperT M p X L a (segPrimeGaps ch.1 ch.2)) := by
          unfold recNodeOracleTime; dsimp only [iv, X, L, M_val, A]; rw [hctx.hp_eq]
        omega
      have hEvS_le : (tmRecEvalLarge M).spaceOf (ctx, ((X, L), M_val)) ≤ subS := by
        refine le_trans ?_ hNodeS_le
        unfold recNodeOracleSpace; dsimp only [iv, X, L, M_val]; rw [hctx.hp_eq]; exact le_max_left _ _
      have hStep0T : recStepCostT M st0 ≤ K * ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + 2 * LenB) := by
        have h1 := hCost0.1
        have hm1 := Nat.mul_le_mul_right ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)))
          (le_trans (show 2 * Cs + 20 ≤ 3 * (2 * Cs + 20) by clear * -; omega) hK_step)
        have hm2 := Nat.mul_le_mul_right LenB hK_step
        have hr1 : (2 * Cs + 20) * ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + 3 * LenB) =
            (2 * Cs + 20) * (tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + (3 * (2 * Cs + 20)) * LenB := by ring
        have hr2 : K * ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + 2 * LenB) =
            K * (tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + 2 * (K * LenB) := by ring
        clear * - h1 hm1 hm2 hr1 hr2; omega
      have hStep0S : recStepCostS M st0 ≤ K * (subS + LenB) := by
        have h1 := hCost0.2
        have hm1 := le_trans (Nat.mul_le_mul_left (Cs + 2) hEvS_le)
          (Nat.mul_le_mul_right subS (le_trans (show Cs + 2 ≤ 3 * (Cs + 2) by clear * -; omega) hK_sp))
        have hm2 := Nat.mul_le_mul_right LenB hK_sp
        have hr1 : (Cs + 2) * ((tmRecEvalLarge M).spaceOf (ctx, ((X, L), M_val)) + 3 * LenB) =
            (Cs + 2) * (tmRecEvalLarge M).spaceOf (ctx, ((X, L), M_val)) + (3 * (Cs + 2)) * LenB := by ring
        have hr2 : K * (subS + LenB) = K * subS + K * LenB := by ring
        clear * - h1 hm1 hm2 hr1 hr2; omega
      have hSteps_comb : 2 * LenB + (8 * remNodes 3 + 2) * LenB ≤ (8 * (recSubtreeNodes p.K t).card - 4) * LenB := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right LenB (by omega)
      split_ifs at hIn3 ⊢ with he
      · refine ⟨by rw [hloop0.1]; exact hIn3.1, ?_, ?_⟩
        · rw [hloop0.2.1]
          have h1 := Nat.add_le_add hStep0T hIn3.2.1
          have h2 : K * ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + 2 * LenB) +
              K * (recDecUpperT M ctx X L + remSubT 3 + (8 * remNodes 3 + 2) * LenB) =
              K * (((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + recDecUpperT M ctx X L + remSubT 3) +
                (2 * LenB + (8 * remNodes 3 + 2) * LenB)) := by ring
          rw [h2] at h1
          exact le_trans h1 (Nat.mul_le_mul_left K (Nat.add_le_add hSubT_ge hSteps_comb))
        · rw [hloop0.2.2]; exact max_le hStep0S hIn3.2.2
      · rcases hIn3 with ⟨fdone, hfd_lt, hfd_lo, hr, ht', hs'⟩
        refine ⟨fdone, by omega, by omega, by rw [hloop0.1]; exact hr, ?_, ?_⟩
        · rw [hloop0.2.1]
          have h1 := Nat.add_le_add hStep0T ht'
          have h2 : K * ((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + 2 * LenB) +
              (K * (recDecUpperT M ctx X L + remSubT 3 + (8 * remNodes 3 + 2) * LenB) +
                recLoopTime M ((fdone, ctx), (recModeRet (segPrimeGaps X L), rest))) =
              K * (((tmRecEvalLarge M).timeOf (ctx, ((X, L), M_val)) + recDecUpperT M ctx X L + remSubT 3) +
                (2 * LenB + (8 * remNodes 3 + 2) * LenB)) +
              recLoopTime M ((fdone, ctx), (recModeRet (segPrimeGaps X L), rest)) := by ring
          rw [h2] at h1
          exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.add_le_add hSubT_ge hSteps_comb)) _)
        · rw [hloop0.2.2]
          exact max_le (le_trans hStep0S (le_max_left _ _)) hs'
  -- Final call
  intro t ht hX_base rest hrest fuel hfuel_lo hfuel_hi
  exact hMain (p.K - t.prod * t.prod) t ht le_rfl hX_base rest hrest fuel hfuel_lo hfuel_hi

/-! ## Section 6: Headline Exports (`tmRecElim_correct` & `tmRecElim_cost_bounds`) -/

/-- **Headline Correctness of `tmRecElim M`:**
For any valid Theorem 1 context `ctx` and segment `2 ≤ s < p.K`, `recRootFn (ctx, s)` returns
the exact gap-encoded prime stream `segPrimeGaps (s * p.L0) p.L0` for `[s * p.L0, (s + 1) * p.L0)`. -/
theorem tmRecElim_correct (M : MulSpec) {N : ℕ} {ctx : RecCtx} {s : ℕ}
    (hctx : RecCtxValid N ctx) (hs_lo : 2 ≤ s) (hs_hi : s < (computeSieveParams N).K) :
    recRootFn (ctx, s) =
      segPrimeGaps (s * (computeSieveParams N).L0) (computeSieveParams N).L0 := by
  set p := computeSieveParams N
  have hK4 : 4 ≤ p.K := hctx.guard_facts.1
  have hnil : ([] : List ℕ) ∈ recTuples p.K := by
    rw [mem_recTuples]; simp; omega
  have hcard : (recSubtreeNodes p.K []).card < 2 * p.K := by
    rw [recSubtreeNodes_nil]; exact (recTuples_sum_and_card (by omega)).2
  obtain ⟨_, _, hKr⟩ := recLoop_call_spec M
  have hrun := hKr hctx hs_lo hs_hi [] hnil
    (by dsimp only [recNodeInterval]; exact Nat.mul_le_mul_right p.L0 hs_lo)
    recStkEmpty (recStkValid_empty p) (16 * p.K + 16) (by dsimp only [p] at hcard ⊢; clear * - hcard; omega) le_rfl
  simp only [recStkEmpty, List.isEmpty_nil, ↓reduceIte, recNodeInterval, List.prod_nil] at hrun
  unfold recRootFn recRootInit; dsimp only; rw [hctx.hp_eq]
  exact hrun.1

/-- **Headline Tree-Cost Bounds for `tmRecElim M`:**
For any valid Theorem 1 context `ctx` and segment `2 ≤ s < p.K`:
- `(tmRecElim M).timeOf (ctx, s)` is bounded by a uniform constant times
  `(tmNatMul M).timeOf (s, p.L0) + p.K * recStateLenBound ctx s + ∑_{t ∈ recTuples p.K} recNodeOracleTime M ctx s t`.
- `(tmRecElim M).spaceOf (ctx, s)` is bounded by a uniform constant times
  `(tmNatMul M).spaceOf (s, p.L0) + recStateLenBound ctx s + sup_{t ∈ recTuples p.K} recNodeOracleSpace M ctx s t`. -/
theorem tmRecElim_cost_bounds (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N : ℕ} {ctx : RecCtx} {s : ℕ},
      RecCtxValid N ctx → 2 ≤ s → s < (computeSieveParams N).K →
      let p := computeSieveParams N
      (tmRecElim M).timeOf (ctx, s) ≤
        C * ((tmNatMul M).timeOf (s, p.L0) +
             p.K * recStateLenBound ctx s +
             ∑ t ∈ recTuples p.K, recNodeOracleTime M ctx s t) ∧
      (tmRecElim M).spaceOf (ctx, s) ≤
        C * ((tmNatMul M).spaceOf (s, p.L0) +
             recStateLenBound ctx s +
             (recTuples p.K).sup (recNodeOracleSpace M ctx s)) := by
  obtain ⟨Ce, hCe⟩ := tmRecElim_bounds M
  obtain ⟨Kr, hKr1, hKr⟩ := recLoop_call_spec M
  refine ⟨100 * (Ce + 1) * (Kr + 1), by nlinarith, fun {N ctx s} hctx hs_lo hs_hi => ?_⟩
  set p := computeSieveParams N
  have hK4 : 4 ≤ p.K := hctx.guard_facts.1
  have hnil : ([] : List ℕ) ∈ recTuples p.K := by rw [mem_recTuples]; simp; omega
  have hcard : (recSubtreeNodes p.K []).card < 2 * p.K := by
    rw [recSubtreeNodes_nil]; exact (recTuples_sum_and_card (by omega)).2
  have hrun := hKr hctx hs_lo hs_hi [] hnil
    (by dsimp only [recNodeInterval]; exact Nat.mul_le_mul_right p.L0 hs_lo)
    recStkEmpty (recStkValid_empty p) (16 * p.K + 16) (by dsimp only [p] at hcard ⊢; clear * - hcard; omega) le_rfl
  simp only [recStkEmpty, List.isEmpty_nil, ↓reduceIte, recNodeInterval, List.prod_nil, recSubtreeNodes_nil] at hrun
  have hst0_eq : recRootInit (ctx, s) = ((16 * p.K + 16, ctx), (recModeCall (s * p.L0) p.L0 1, recStkEmpty)) := by
    unfold recRootInit; dsimp only; rw [hctx.hp_eq]
  have hElim := hCe (ctx, s)
  dsimp only at hElim
  rw [hctx.hp_eq, hst0_eq] at hElim
  have hInLen : (recRootInEnc (ctx, s)).length + (natListEnc (recRootFn (ctx, s))).length + 1 ≤
      4 * recStateLenBound ctx s := by
    have hS_le : (natEnc s).length ≤ (natEnc (thm1NPrime p)).length := by
      have hL0 : 1 ≤ p.L0 := hctx.guard_facts.2.1
      have : s ≤ thm1NPrime p := le_trans (le_of_lt hs_hi) (Nat.le_mul_of_pos_right p.K hL0)
      exact natEnc_length_mono this
    have hOut_le : (natListEnc (recRootFn (ctx, s))).length ≤ recStateLenBound ctx s := by
      rw [tmRecElim_correct M hctx hs_lo hs_hi]
      have hsup : (natListEnc (segPrimeGaps (s * p.L0) p.L0)).length ≤
          (recTuples p.K).sup (fun t => (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length) :=
        Finset.le_sup (f := fun t => (natListEnc (segPrimeGaps (recNodeInterval p s t).1 (recNodeInterval p s t).2)).length) hnil
      unfold recStateLenBound; dsimp only; rw [hctx.hp_eq]; dsimp only [p] at hsup; clear * - hsup; omega
    have hIn_le : (recRootInEnc (ctx, s)).length ≤ 2 * recStateLenBound ctx s := by
      change (pairBitEnc recCtxEnc natEnc (ctx, s)).length ≤ _
      rw [pairBitEnc_length]
      unfold recStateLenBound; dsimp only; rw [hctx.hp_eq]; dsimp only [p] at hS_le; clear * - hS_le; omega
    have h1B : 1 ≤ recStateLenBound ctx s := by unfold recStateLenBound; dsimp only; omega
    clear * - hOut_le hIn_le h1B; omega
  have h16K : (8 * (recTuples p.K).card - 4) * recStateLenBound ctx s ≤ 16 * (p.K * recStateLenBound ctx s) := by
    have hc : (recTuples p.K).card < 2 * p.K := (recTuples_sum_and_card (by omega)).2
    have hmul := Nat.mul_le_mul_right (recStateLenBound ctx s) (show 8 * (recTuples p.K).card - 4 ≤ 16 * p.K by clear * - hc; omega)
    linarith only [hmul, show 16 * p.K * recStateLenBound ctx s = 16 * (p.K * recStateLenBound ctx s) by ring]
  have hLenK : recStateLenBound ctx s ≤ p.K * recStateLenBound ctx s := Nat.le_mul_of_pos_left _ (by clear * - hK4; omega)
  have hCe_le : Ce ≤ 100 * (Ce + 1) * (Kr + 1) := by clear * -; nlinarith
  have hCeKr_le : Ce * Kr ≤ 100 * (Ce + 1) * (Kr + 1) := by clear * -; nlinarith
  have hCe16Kr_le : Ce * (16 * Kr + 4) ≤ 100 * (Ce + 1) * (Kr + 1) := by clear * -; nlinarith
  have hCeKr4_le : Ce * (Kr + 4) ≤ 100 * (Ce + 1) * (Kr + 1) := by clear * -; nlinarith
  constructor
  · set A1 := (tmNatMul M).timeOf (s, p.L0)
    set A2 := p.K * recStateLenBound ctx s
    set A3 := ∑ t ∈ recTuples p.K, recNodeOracleTime M ctx s t
    have hT : recLoopTime M ((16 * p.K + 16, ctx), (recModeCall (s * p.L0) p.L0 1, recStkEmpty)) ≤
        Kr * (A3 + 16 * A2) :=
      le_trans hrun.2.1 (Nat.mul_le_mul_left Kr (Nat.add_le_add_left h16K _))
    have h1 : (tmRecElim M).timeOf (ctx, s) ≤ Ce * (A1 + Kr * (A3 + 16 * A2) + 4 * A2) := by
      refine le_trans hElim.1 (Nat.mul_le_mul_left Ce ?_)
      clear * - hT hInLen hLenK; omega
    have hm1 := Nat.mul_le_mul_right A1 hCe_le
    have hm2 := Nat.mul_le_mul_right A2 hCe16Kr_le
    have hm3 := Nat.mul_le_mul_right A3 hCeKr_le
    have hr1 : Ce * (A1 + Kr * (A3 + 16 * A2) + 4 * A2) = Ce * A1 + Ce * (16 * Kr + 4) * A2 + (Ce * Kr) * A3 := by ring
    have hr2 : 100 * (Ce + 1) * (Kr + 1) * (A1 + A2 + A3) =
        100 * (Ce + 1) * (Kr + 1) * A1 + 100 * (Ce + 1) * (Kr + 1) * A2 + 100 * (Ce + 1) * (Kr + 1) * A3 := by ring
    linarith only [h1, hm1, hm2, hm3, hr1, hr2]
  · set A1 := (tmNatMul M).spaceOf (s, p.L0)
    set A2 := recStateLenBound ctx s
    set A3 := (recTuples p.K).sup (recNodeOracleSpace M ctx s)
    have hS : recLoopSpace M ((16 * p.K + 16, ctx), (recModeCall (s * p.L0) p.L0 1, recStkEmpty)) ≤
        Kr * (A3 + A2) := hrun.2.2
    have h1 : (tmRecElim M).spaceOf (ctx, s) ≤ Ce * (A1 + Kr * (A3 + A2) + 4 * A2) := by
      refine le_trans hElim.2 (Nat.mul_le_mul_left Ce ?_)
      clear * - hS hInLen; omega
    have hm1 := Nat.mul_le_mul_right A1 hCe_le
    have hm2 := Nat.mul_le_mul_right A2 hCeKr4_le
    have hm3 := Nat.mul_le_mul_right A3 hCeKr_le
    have hr1 : Ce * (A1 + Kr * (A3 + A2) + 4 * A2) = Ce * A1 + Ce * (Kr + 4) * A2 + (Ce * Kr) * A3 := by ring
    have hr2 : 100 * (Ce + 1) * (Kr + 1) * (A1 + A2 + A3) =
        100 * (Ce + 1) * (Kr + 1) * A1 + 100 * (Ce + 1) * (Kr + 1) * A2 + 100 * (Ce + 1) * (Kr + 1) * A3 := by ring
    linarith only [h1, hm1, hm2, hm3, hr1, hr2]

end PrimeFinTM2.TM2.Main
