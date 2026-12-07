import PrimeFinTM2.CompressedConvolution.Generators.PointListSyndromeXor
import PrimeFinTM2.SquareMultipleElimination.AmortizedGapEncodedElimination

/-!
# Single-Pass Linear-Time Chunker (`tmChunkLinear`)

Provides a verified single-pass `StackProg` chunker `tmChunkLinear` splitting `(c, xs)` into
consecutive blocks of length `c` (`chunkLinear c xs`) in:
- `O(|listBitEnc ea xs| + |xs| * |c| + |c|)` bit operations, and
- `O(|listBitEnc ea xs| + |c|)` working space.

This replaces `tmListChunk` (`O(c * |xs|)`) and `tmListChunkFast` (`O(|r| * |xs|)`) whenever
`c = W₂ / W₁` is large and `r = L / W₂` is large, which is critical for both `BlockDecodeCertifyRepair.lean`
and `SublinearTimeGapEnumeration.lean`.
-/

open Turing Computability StateTransition Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.PrimeCounting PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Pure `chunkLinear` Specification & Properties -/

/-- Pure chunking of `xs` into consecutive blocks of size `c` (empty if `c = 0`). -/
def chunkLinearAux {α : Type} (c : ℕ) (hc : 0 < c) : List α → List (List α)
  | [] => []
  | x :: xs =>
    (x :: xs).take c :: chunkLinearAux c hc ((x :: xs).drop c)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Top-level pure chunker: splits `xs` into chunks of size `c` (`[]` if `c = 0`). -/
def chunkLinear {α : Type} (c : ℕ) (xs : List α) : List (List α) :=
  if h : 0 < c then chunkLinearAux c h xs else []

lemma chunkLinear_zero {α : Type} (xs : List α) : chunkLinear 0 xs = [] := by
  simp [chunkLinear]

lemma chunkLinear_nil {α : Type} (c : ℕ) : chunkLinear c ([] : List α) = [] := by
  unfold chunkLinear
  split_ifs with h
  · simp [chunkLinearAux]
  · rfl

lemma chunkLinear_of_pos_ne_nil {α : Type} {c : ℕ} (hc : 0 < c) {xs : List α} (hne : xs ≠ []) :
    chunkLinear c xs = xs.take c :: chunkLinear c (xs.drop c) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
    simp only [chunkLinear, hc, ↓reduceDIte]
    rw [chunkLinearAux]

lemma chunkLinear_flatten {α : Type} {c : ℕ} (hc : 0 < c) (xs : List α) :
    (chunkLinear c xs).flatten = xs := by
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp [chunkLinear_nil]
    | cons x rest =>
      rw [chunkLinear_of_pos_ne_nil hc (List.cons_ne_nil x rest), List.flatten_cons]
      have hlen : ((x :: rest).drop c).length < n := by
        simp only [List.length_drop, List.length_cons] at hn ⊢; omega
      rw [ih _ hlen _ rfl, List.take_append_drop]

lemma chunkLinear_length_of_mul {α : Type} {c r : ℕ} (hc : 0 < c) :
    ∀ (xs : List α), xs.length = r * c →
      (chunkLinear c xs).length = r ∧
      (∀ ch ∈ chunkLinear c xs, ch.length = c) ∧
      (∀ i < r, (chunkLinear c xs).getD i [] = (xs.drop (i * c)).take c) := by
  induction r with
  | zero =>
    intro xs hlen
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [chunkLinear_nil]
  | succ r ih =>
    intro xs hlen
    have hne : xs ≠ [] := by
      intro h0; subst h0; simp only [List.length_nil] at hlen
      have : 0 < (r + 1) * c := Nat.mul_pos (Nat.succ_pos r) hc
      omega
    rw [chunkLinear_of_pos_ne_nil hc hne]
    have htake : (xs.take c).length = c := by
      rw [List.length_take]
      have : c ≤ (r + 1) * c := Nat.le_mul_of_pos_left c (Nat.succ_pos r)
      omega
    have hdrop : (xs.drop c).length = r * c := by
      rw [List.length_drop, hlen]
      have hmul : (r + 1) * c = r * c + c := by ring
      omega
    obtain ⟨hl, hch, hget⟩ := ih (xs.drop c) hdrop
    refine ⟨by simp [hl], ?_, ?_⟩
    · intro ch hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact htake
      · exact hch ch hmem'
    · intro i hi
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getD_cons_succ]
        rw [hget i (by omega), List.drop_drop]
        congr 2; ring

lemma listBitEnc_chunkLinear_length_le {α : Type} (ea : α → List Bool) (c : ℕ) (xs : List α) :
    (listBitEnc (listBitEnc ea) (chunkLinear c xs)).length ≤
      2 * (listBitEnc ea xs).length + 2 * xs.length := by
  by_cases hc : 0 < c
  · generalize hn : xs.length = n
    induction n using Nat.strong_induction_on generalizing xs with
    | h n ih =>
      cases xs with
      | nil => simp [chunkLinear_nil, listBitEnc]
      | cons x rest =>
        rw [chunkLinear_of_pos_ne_nil hc (List.cons_ne_nil x rest)]
        set ys := x :: rest
        have hdrop_lt : (ys.drop c).length < n := by
          simp only [List.length_drop, ys, List.length_cons] at hn ⊢; omega
        have hrec := ih (ys.drop c).length hdrop_lt (ys.drop c) rfl
        have hsplit : listBitEnc ea ys = listBitEnc ea (ys.take c) ++ listBitEnc ea (ys.drop c) := by
          conv_lhs => rw [← List.take_append_drop c ys]
          exact listBitEnc_append ea (ys.take c) (ys.drop c)
        have hlen_split : (listBitEnc ea ys).length =
            (listBitEnc ea (ys.take c)).length + (listBitEnc ea (ys.drop c)).length := by
          rw [hsplit, List.length_append]
        have hlen_ys : (ys.take c).length + (ys.drop c).length = ys.length := by
          rw [← List.length_append, List.take_append_drop]
        have htake_pos : 1 ≤ (ys.take c).length := by
          rw [List.length_take]; simp only [ys, List.length_cons]; omega
        have hcons_len : (listBitEnc (listBitEnc ea) (ys.take c :: chunkLinear c (ys.drop c))).length =
            2 * (listBitEnc ea (ys.take c)).length + 2 +
            (listBitEnc (listBitEnc ea) (chunkLinear c (ys.drop c))).length := by
          simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
        omega
  · have hc0 : c = 0 := by omega
    subst hc0; simp [chunkLinear_zero, listBitEnc]

/-! ## Section 2: `StackProg` Implementation of `tmChunkLinear` -/

private inductive ChunkLinK | kIn | kC | kCnt | kAux | kRev | kOut deriving DecidableEq
private instance : Fintype ChunkLinK where
  elems := {.kIn, .kC, .kCnt, .kAux, .kRev, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def chunkLinΓ : ChunkLinK → Type := fun _ => Bool
-- State: `(optBit, flagLoop, auxBit, outerFlag)`
private abbrev ChunkLinσ := Option Bool × Bool × Bool × Bool

private def chunkLinLens : ScanLens ChunkLinσ where
  getOpt v := v.1
  getFlag v := v.2.1
  getTag v := v.2.2.1
  setAll v o f t := (o, f, t, v.2.2.2)
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private lemma chunkLin_workSpace (v : ChunkLinσ) (sIn sC sCnt sAux sRev sOut : List Bool) :
    storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut
      (⟨v, fun k => match k with
        | .kIn => sIn | .kC => sC | .kCnt => sCnt
        | .kAux => sAux | .kRev => sRev | .kOut => sOut⟩ : Store chunkLinΓ ChunkLinσ) =
      sC.length + sCnt.length + sAux.length + sRev.length := by
  have hfilt : (Finset.univ.filter (fun k : ChunkLinK => k ≠ ChunkLinK.kIn ∧ k ≠ ChunkLinK.kOut)) =
      {.kC, .kCnt, .kAux, .kRev} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Subprogram 1: Copy `kC = cRev` to `kCnt = cRev.reverse` while preserving `kC = cRev`. -/
private def copyCToCntLoopAct : Action chunkLinΓ ChunkLinσ :=
  .pop .kC (fun _ o => (o, o.isSome, false, false))
    (.branch (fun v => v.2.1)
      (.push .kAux (fun v => v.1.getD false)
        (.push .kCnt (fun v => v.1.getD false) .done))
      .done)

private def copyCToCntProg : Prog Unit chunkLinΓ ChunkLinσ :=
  .seq (.act (.load (fun _ => (none, true, false, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act copyCToCntLoopAct))
      (transferMapStackProg .kAux .kC _root_.id chunkLinLens.toSlot))

private lemma copyCToCntProg_noPush : copyCToCntProg.noPush ChunkLinK.kIn :=
  ⟨trivial, ⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩,
    transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩

private lemma copyCToCntProg_noPop : copyCToCntProg.noPop ChunkLinK.kOut :=
  ⟨trivial, ⟨⟨by decide, ⟨trivial, trivial⟩⟩,
    transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩

private lemma copyCToCnt_loop_spec (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (sIn rem acc sRev sOut : List Bool) (o : Option Bool) (B : ℕ)
    (hB : sRev.length + 3 * (rem.length + acc.length) ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (.loop (fun v => v.2.1) (.act copyCToCntLoopAct))
      ⟨(o, true, false, false), fun k => match k with
        | .kIn => sIn | .kC => rem | .kCnt => acc | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
      (2 * rem.length + 3) 0 B
      ⟨(none, false, false, false), fun k => match k with
        | .kIn => sIn | .kC => [] | .kCnt => rem.reverse ++ acc | .kAux => rem.reverse ++ acc
        | .kRev => sRev | .kOut => sOut⟩ := by
  induction rem generalizing acc o with
  | nil =>
    let st0 : Store chunkLinΓ ChunkLinσ := ⟨(o, true, false, false), fun k => match k with
      | .kIn => sIn | .kC => [] | .kCnt => acc | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
    let st1 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun k => match k with
      | .kIn => sIn | .kC => [] | .kCnt => acc | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
    have hrun : copyCToCntLoopAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> rfl
    have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act copyCToCntLoopAct) st0 1 0 B st1 := by
      rw [← hrun]; exact RunsWithin.act_le _ st0
        (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
        (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    have r2 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
        (.loop (fun v => v.2.1) (.act copyCToCntLoopAct)) st1 1 0 B st1 :=
      (RunsWithin.loop_false (f := fun v : ChunkLinσ => v.2.1) rfl).mono le_rfl le_rfl
        (by dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    simpa [st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono (by omega) le_rfl le_rfl
  | cons b rest ih =>
    let st0 : Store chunkLinΓ ChunkLinσ := ⟨(o, true, false, false), fun k => match k with
      | .kIn => sIn | .kC => b :: rest | .kCnt => acc | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
    let st1 : Store chunkLinΓ ChunkLinσ := ⟨(some b, true, false, false), fun k => match k with
      | .kIn => sIn | .kC => rest | .kCnt => b :: acc | .kAux => b :: acc | .kRev => sRev | .kOut => sOut⟩
    have hrun : copyCToCntLoopAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [st0, Function.update]
    have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act copyCToCntLoopAct) st0 1 0 B st1 := by
      rw [← hrun]; exact RunsWithin.act_le _ st0
        (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
        (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    have rRest := ih (b :: acc) (some b) (by simp at hB ⊢; omega)
    have happ : rest.reverse ++ (b :: acc) = (b :: rest).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ] at rRest
    simpa [st0] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by simp; omega) le_rfl le_rfl

private lemma copyCToCntProg_spec (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (v : ChunkLinσ) (sIn cRev sRev sOut : List Bool) (B : ℕ)
    (hB : sRev.length + 3 * cRev.length ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body copyCToCntProg
      ⟨v, fun k => match k with
        | .kIn => sIn | .kC => cRev | .kCnt => [] | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
      (4 * cRev.length + 6) 0 B
      ⟨(none, false, false, false), fun k => match k with
        | .kIn => sIn | .kC => cRev | .kCnt => cRev.reverse | .kAux => []
        | .kRev => sRev | .kOut => sOut⟩ := by
  let st0 : Store chunkLinΓ ChunkLinσ := ⟨v, fun k => match k with
    | .kIn => sIn | .kC => cRev | .kCnt => [] | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st1 : Store chunkLinΓ ChunkLinσ := ⟨(none, true, false, false), fun k => match k with
    | .kIn => sIn | .kC => cRev | .kCnt => [] | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st2 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun k => match k with
    | .kIn => sIn | .kC => [] | .kCnt => cRev.reverse | .kAux => cRev.reverse
    | .kRev => sRev | .kOut => sOut⟩
  let st3 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun k => match k with
    | .kIn => sIn | .kC => cRev | .kCnt => cRev.reverse | .kAux => []
    | .kRev => sRev | .kOut => sOut⟩
  have hrun0 : (Action.load (Γ := chunkLinΓ) (σ := ChunkLinσ)
      (fun _ => (none, true, false, false)) .done).run st0 = st1 := rfl
  have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (.act (.load (fun _ => (none, true, false, false)) .done)) st0 1 0 B st1 := by
    rw [← hrun0]; exact RunsWithin.act_le _ st0
      (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
      (by rw [hrun0]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
  have r2 := copyCToCnt_loop_spec body sIn cRev [] sRev sOut none B (by simpa using hB)
  simp only [List.append_nil] at r2
  have r3 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (transferMapStackProg .kAux .kC _root_.id chunkLinLens.toSlot)
      st2 (2 * cRev.length + 2) 0 B st3 := by
    have hr := transferMapStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
      (body := body) .kAux .kC (by decide) _root_.id chunkLinLens.toSlot st2
    have hws : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut st2 +
        (if (ChunkLinK.kAux ≠ ChunkLinK.kIn ∧ ChunkLinK.kAux ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kC = ChunkLinK.kIn ∨ ChunkLinK.kC = ChunkLinK.kOut then 0
        else (st2.stk ChunkLinK.kAux).length) ≤ B := by
      have hcond : (ChunkLinK.kAux ≠ ChunkLinK.kIn ∧ ChunkLinK.kAux ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kC = ChunkLinK.kIn ∨ ChunkLinK.kC = ChunkLinK.kOut := by decide
      simp only [hcond, ↓reduceIte, add_zero]
      dsimp only [st2]; rw [chunkLin_workSpace]; simp; omega
    have hlen : (st2.stk ChunkLinK.kAux).length = cRev.length := by simp [st2]
    rw [hlen] at hr
    have hend : (⟨chunkLinLens.toSlot.set st2.var none,
        Function.update (Function.update st2.stk ChunkLinK.kAux []) ChunkLinK.kC
          (((st2.stk ChunkLinK.kAux).map _root_.id).reverse ++ st2.stk ChunkLinK.kC)⟩ :
        Store chunkLinΓ ChunkLinσ) = st3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [st2, Function.update]
    exact (runsWithin_congr_end hr hend).mono le_rfl le_rfl hws
  exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)

/-- Subprogram 2: Decrement non-empty stripped `kCnt = natEnc (m + 1)` to `natEnc m` via `kAux`. -/
private def decBorrowAct : Action chunkLinΓ ChunkLinσ :=
  .pop .kCnt (fun _ o => (o, o.isSome && !(o.getD true), false, false))
    (.branch (fun v => v.1.isSome)
      (.push .kAux (fun v => !(v.1.getD true)) .done)
      .done)

private def stripOneMsbAct : Action chunkLinΓ ChunkLinσ :=
  .peek .kAux (fun _ o => (o, o == some false, false, false))
    (.branch (fun v => v.2.1)
      (.pop .kAux (fun _ _ => (none, false, false, false)) .done)
      (.load (fun _ => (none, false, false, false)) .done))

private def decCntProg : Prog Unit chunkLinΓ ChunkLinσ :=
  .seq (.act (.load (fun _ => (none, true, false, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act decBorrowAct))
      (.seq (transferMapStackProg .kCnt .kAux _root_.id chunkLinLens.toSlot)
        (.seq (.act stripOneMsbAct)
          (transferMapStackProg .kAux .kCnt _root_.id chunkLinLens.toSlot))))

private lemma decCntProg_noPush : decCntProg.noPush ChunkLinK.kIn :=
  ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨trivial, trivial⟩,
        transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩

private lemma decCntProg_noPop : decCntProg.noPop ChunkLinK.kOut :=
  ⟨trivial, ⟨⟨by decide, ⟨trivial, trivial⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨⟨⟨by decide, trivial⟩, trivial⟩,
        transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩

private lemma decBorrow_loop_spec (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (sIn sC rest acc sRev sOut : List Bool) (o : Option Bool) (k B : ℕ)
    (hB : sC.length + sRev.length + k + 1 + rest.length + acc.length ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (.loop (fun v => v.2.1) (.act decBorrowAct))
      ⟨(o, true, false, false), fun sk => match sk with
        | .kIn => sIn | .kC => sC | .kCnt => List.replicate k false ++ true :: rest
        | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
      (2 * k + 3) 0 B
      ⟨(some true, false, false, false), fun sk => match sk with
        | .kIn => sIn | .kC => sC | .kCnt => rest
        | .kAux => false :: (List.replicate k true ++ acc) | .kRev => sRev | .kOut => sOut⟩ := by
  induction k generalizing acc o with
  | zero =>
    let st0 : Store chunkLinΓ ChunkLinσ := ⟨(o, true, false, false), fun sk => match sk with
      | .kIn => sIn | .kC => sC | .kCnt => true :: rest | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
    let st1 : Store chunkLinΓ ChunkLinσ := ⟨(some true, false, false, false), fun sk => match sk with
      | .kIn => sIn | .kC => sC | .kCnt => rest | .kAux => false :: acc | .kRev => sRev | .kOut => sOut⟩
    have hrun : decBorrowAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st0, Function.update]
    have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act decBorrowAct) st0 1 0 B st1 := by
      rw [← hrun]; exact RunsWithin.act_le _ st0
        (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
        (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    have r2 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
        (.loop (fun v => v.2.1) (.act decBorrowAct)) st1 1 0 B st1 :=
      (RunsWithin.loop_false (f := fun v : ChunkLinσ => v.2.1) rfl).mono le_rfl le_rfl
        (by rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    simpa [st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono (by omega) le_rfl le_rfl
  | succ k ih =>
    let st0 : Store chunkLinΓ ChunkLinσ := ⟨(o, true, false, false), fun sk => match sk with
      | .kIn => sIn | .kC => sC | .kCnt => false :: (List.replicate k false ++ true :: rest)
      | .kAux => acc | .kRev => sRev | .kOut => sOut⟩
    let st1 : Store chunkLinΓ ChunkLinσ := ⟨(some false, true, false, false), fun sk => match sk with
      | .kIn => sIn | .kC => sC | .kCnt => List.replicate k false ++ true :: rest
      | .kAux => true :: acc | .kRev => sRev | .kOut => sOut⟩
    have hrun : decBorrowAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st0, Function.update]
    have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act decBorrowAct) st0 1 0 B st1 := by
      rw [← hrun]; exact RunsWithin.act_le _ st0
        (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
        (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    have rRest := ih (true :: acc) (some false) (by simp at hB ⊢; omega)
    have hrep : List.replicate k true ++ true :: acc = List.replicate (k + 1) true ++ acc := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at rRest
    simpa [List.replicate_succ, List.cons_append, st0] using
      (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by omega) le_rfl le_rfl

private lemma natEnc_pred_of_decomp_nil {m k : ℕ}
    (hdec : natEnc (m + 1) = List.replicate k false ++ [true]) :
    List.replicate k true = natEnc m := by
  have hval : bitsVal (natEnc (m + 1)) = m + 1 := bitsVal_natEnc (m + 1)
  rw [hdec, bitsVal_append, bitsVal_replicate_false, zero_add, List.length_replicate] at hval
  simp [bitsVal] at hval
  have hbv : bitsVal (List.replicate k true) = m := by
    have h1 := bitsVal_replicate_true k; omega
  have his : isStripped (List.replicate k true) := by
    unfold isStripped
    cases k with
    | zero => simp
    | succ k' => simp [List.getLast?_replicate]
  exact eq_natEnc_of_isStripped his hbv

private lemma natEnc_pred_of_decomp_cons {m k : ℕ} {b : Bool} {bs : List Bool}
    (hdec : natEnc (m + 1) = List.replicate k false ++ true :: b :: bs) :
    List.replicate k true ++ false :: b :: bs = natEnc m := by
  have hval : bitsVal (natEnc (m + 1)) = m + 1 := bitsVal_natEnc (m + 1)
  rw [hdec, bitsVal_append, bitsVal_replicate_false, zero_add, List.length_replicate] at hval
  have hst : isStripped (natEnc (m + 1)) := isStripped_natEnc (m + 1)
  rw [hdec] at hst
  have hbv : bitsVal (List.replicate k true ++ false :: b :: bs) = m := by
    rw [bitsVal_append, List.length_replicate]
    have h1 := bitsVal_replicate_true k
    simp only [bitsVal, ↓reduceIte, Bool.false_eq_true, zero_add] at hval ⊢
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    set v := (if b = true then 1 else 0) + 2 * bitsVal bs
    have hmul : 2 ^ k * (1 + 2 * v) = 2 ^ k + 2 ^ k * (2 * v) := by ring
    omega
  have his_rest : isStripped (b :: bs) := by
    unfold isStripped at hst ⊢
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hst
    rw [List.getLast?_cons_cons] at hst
    exact hst
  have his : isStripped (List.replicate k true ++ false :: b :: bs) :=
    isStripped_append_of_ne_nil _ _ (List.cons_ne_nil _ _) (by
      unfold isStripped at his_rest ⊢
      simpa [List.getLast?_cons_cons] using his_rest)
  exact eq_natEnc_of_isStripped his hbv

private lemma decCntProg_spec (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (v : ChunkLinσ) (sIn sC sRev sOut : List Bool) (m B : ℕ)
    (hB : sC.length + sRev.length + (natEnc (m + 1)).length ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body decCntProg
      ⟨v, fun sk => match sk with
        | .kIn => sIn | .kC => sC | .kCnt => natEnc (m + 1)
        | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
      (4 * (natEnc (m + 1)).length + 9) 0 B
      ⟨(none, false, false, false), fun sk => match sk with
        | .kIn => sIn | .kC => sC | .kCnt => natEnc m
        | .kAux => [] | .kRev => sRev | .kOut => sOut⟩ := by
  have hne : natEnc (m + 1) ≠ [] := by
    intro h0
    have hv : bitsVal (natEnc (m + 1)) = m + 1 := bitsVal_natEnc (m + 1)
    rw [h0] at hv; simp [bitsVal] at hv
  obtain ⟨k, rest, hdec0⟩ := exists_first_true_of_isStripped (isStripped_natEnc (m + 1)) hne
  have hdec : natEnc (m + 1) = List.replicate k false ++ true :: rest := hdec0
  have hlen_dec : (natEnc (m + 1)).length = k + 1 + rest.length := by
    rw [hdec, List.length_append, List.length_replicate, List.length_cons]; omega
  let st0 : Store chunkLinΓ ChunkLinσ := ⟨v, fun sk => match sk with
    | .kIn => sIn | .kC => sC | .kCnt => natEnc (m + 1)
    | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st1 : Store chunkLinΓ ChunkLinσ := ⟨(none, true, false, false), fun sk => match sk with
    | .kIn => sIn | .kC => sC | .kCnt => List.replicate k false ++ true :: rest
    | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st2 : Store chunkLinΓ ChunkLinσ := ⟨(some true, false, false, false), fun sk => match sk with
    | .kIn => sIn | .kC => sC | .kCnt => rest
    | .kAux => false :: List.replicate k true | .kRev => sRev | .kOut => sOut⟩
  let st3 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => sIn | .kC => sC | .kCnt => []
    | .kAux => rest.reverse ++ false :: List.replicate k true | .kRev => sRev | .kOut => sOut⟩
  let st4 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => sIn | .kC => sC | .kCnt => []
    | .kAux => (natEnc m).reverse | .kRev => sRev | .kOut => sOut⟩
  let st5 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => sIn | .kC => sC | .kCnt => natEnc m
    | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (.act (.load (fun _ => (none, true, false, false)) .done)) st0 1 0 B st1 := by
    have hrun : (Action.load (Γ := chunkLinΓ) (σ := ChunkLinσ)
        (fun _ => (none, true, false, false)) .done).run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st0, hdec]
    rw [← hrun]; exact RunsWithin.act_le _ st0
      (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
      (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
  have r2 := decBorrow_loop_spec body sIn sC rest [] sRev sOut none k B (by simp; omega)
  simp only [List.append_nil] at r2
  have r3 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (transferMapStackProg .kCnt .kAux _root_.id chunkLinLens.toSlot)
      st2 (2 * rest.length + 2) 0 B st3 := by
    have hr := transferMapStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
      (body := body) .kCnt .kAux (by decide) _root_.id chunkLinLens.toSlot st2
    have hws : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut st2 +
        (if (ChunkLinK.kCnt ≠ ChunkLinK.kIn ∧ ChunkLinK.kCnt ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kAux = ChunkLinK.kIn ∨ ChunkLinK.kAux = ChunkLinK.kOut then 0
        else (st2.stk ChunkLinK.kCnt).length) ≤ B := by
      have hcond : (ChunkLinK.kCnt ≠ ChunkLinK.kIn ∧ ChunkLinK.kCnt ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kAux = ChunkLinK.kIn ∨ ChunkLinK.kAux = ChunkLinK.kOut := by decide
      simp only [hcond, ↓reduceIte, add_zero]
      dsimp only [st2]; rw [chunkLin_workSpace]; simp; omega
    have hlen : (st2.stk ChunkLinK.kCnt).length = rest.length := rfl
    rw [hlen] at hr
    have hend : (⟨chunkLinLens.toSlot.set st2.var none,
        Function.update (Function.update st2.stk ChunkLinK.kCnt []) ChunkLinK.kAux
          (((st2.stk ChunkLinK.kCnt).map _root_.id).reverse ++ st2.stk ChunkLinK.kAux)⟩ :
        Store chunkLinΓ ChunkLinσ) = st3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st2, Function.update]
    exact (runsWithin_congr_end hr hend).mono le_rfl le_rfl hws
  have hstrip : stripOneMsbAct.run st3 = st4 := by
    cases hrest : rest with
    | nil =>
      have hdec' : natEnc (m + 1) = List.replicate k false ++ [true] := by rwa [hrest] at hdec
      have hpred := natEnc_pred_of_decomp_nil hdec'
      have hrev_eq : (natEnc m).reverse = List.replicate k true := by
        rw [← hpred, List.reverse_replicate]
      dsimp only [stripOneMsbAct, Action.run, st3]
      simp only [hrest, List.reverse_nil, List.nil_append, List.head?_cons, beq_self_eq_true,
        ↓reduceIte, List.tail_cons]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [hrev_eq, Function.update]
    | cons b bs =>
      have hdec' : natEnc (m + 1) = List.replicate k false ++ true :: b :: bs := by rwa [hrest] at hdec
      have hpred := natEnc_pred_of_decomp_cons hdec'
      have hst : isStripped (natEnc (m + 1)) := isStripped_natEnc (m + 1)
      rw [hdec'] at hst
      unfold isStripped at hst
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] at hst
      have hhead : (b :: bs).reverse.head? = some true := by
        have hne' : (b :: bs).reverse ≠ [] := by simp
        cases hh : (b :: bs).reverse with
        | nil => exact absurd hh hne'
        | cons h t =>
          have hlast : (b :: bs).getLast? = some h := by
            rw [← List.head?_reverse, hh]; rfl
          cases h
          · exact absurd hlast hst
          · rfl
      have hhead_app : ((b :: bs).reverse ++ false :: List.replicate k true).head? = some true := by
        rw [List.head?_append_of_ne_nil _ (by simp), hhead]
      have hrev_eq : (natEnc m).reverse = (b :: bs).reverse ++ false :: List.replicate k true := by
        rw [← hpred, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
        rfl
      dsimp only [stripOneMsbAct, Action.run, st3]
      simp only [hrest, hhead_app]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [hrev_eq]
  have hlen_m : (natEnc m).length ≤ (natEnc (m + 1)).length := natEnc_length_mono (Nat.le_succ m)
  have r4 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act stripOneMsbAct) st3 1 0 B st4 := by
    rw [← hstrip]; exact RunsWithin.act_le _ st3
      (by dsimp only [st3]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
      (by rw [hstrip]; dsimp only [st4]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
  have r5 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (transferMapStackProg .kAux .kCnt _root_.id chunkLinLens.toSlot)
      st4 (2 * (natEnc m).length + 2) 0 B st5 := by
    have hr := transferMapStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
      (body := body) .kAux .kCnt (by decide) _root_.id chunkLinLens.toSlot st4
    have hws : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut st4 +
        (if (ChunkLinK.kAux ≠ ChunkLinK.kIn ∧ ChunkLinK.kAux ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kCnt = ChunkLinK.kIn ∨ ChunkLinK.kCnt = ChunkLinK.kOut then 0
        else (st4.stk ChunkLinK.kAux).length) ≤ B := by
      have hcond : (ChunkLinK.kAux ≠ ChunkLinK.kIn ∧ ChunkLinK.kAux ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kCnt = ChunkLinK.kIn ∨ ChunkLinK.kCnt = ChunkLinK.kOut := by decide
      simp only [hcond, ↓reduceIte, add_zero]
      dsimp only [st4]; rw [chunkLin_workSpace]; simp; omega
    have hlen : (st4.stk ChunkLinK.kAux).length = (natEnc m).length := by simp [st4]
    rw [hlen] at hr
    have hend : (⟨chunkLinLens.toSlot.set st4.var none,
        Function.update (Function.update st4.stk ChunkLinK.kAux []) ChunkLinK.kCnt
          (((st4.stk ChunkLinK.kAux).map _root_.id).reverse ++ st4.stk ChunkLinK.kCnt)⟩ :
        Store chunkLinΓ ChunkLinσ) = st5 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st4, Function.update]
    exact (runsWithin_congr_end hr hend).mono le_rfl le_rfl hws
  exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)

/-- Subprogram 3: Stream one encoded list item `doubleBits u ++ [true, false]` from `kIn`
to `kRev`, doubling every bit on the fly! -/
private def streamPairAct : Action chunkLinΓ ChunkLinσ :=
  .pop .kIn (fun _ o1 => (o1, !(o1.getD true), false, false))
    (.pop .kIn (fun v o2 => (v.1, v.2.1, o2.getD false, false))
      (.push .kRev (fun _ => false)
        (.push .kRev (fun v => v.1.getD true)
          (.push .kRev (fun _ => false)
            (.push .kRev (fun v => v.2.2.1) .done)))))

private def streamOneItemProg : Prog Unit chunkLinΓ ChunkLinσ :=
  .seq (.act (.load (fun _ => (none, true, false, false)) .done))
    (.loop (fun v => v.2.1) (.act streamPairAct))

private lemma streamOneItemProg_noPush : streamOneItemProg.noPush ChunkLinK.kIn :=
  ⟨trivial, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩⟩

private lemma streamOneItemProg_noPop : streamOneItemProg.noPop ChunkLinK.kOut :=
  ⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩

private lemma streamOneItem_loop_spec (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (u tail sC sCnt sRev sOut : List Bool) (v1 : Option Bool) (v3 v4 : Bool) (B : ℕ)
    (hB : sC.length + sCnt.length + sRev.length + 4 * u.length + 4 ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (.loop (fun v => v.2.1) (.act streamPairAct))
      ⟨(v1, true, v3, v4), fun sk => match sk with
        | .kIn => doubleBits u ++ [true, false] ++ tail
        | .kC => sC | .kCnt => sCnt | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
      (2 * u.length + 3) 0 B
      ⟨(some true, false, false, false), fun sk => match sk with
        | .kIn => tail
        | .kC => sC | .kCnt => sCnt | .kAux => []
        | .kRev => (doubleBits (doubleBits u ++ [true, false])).reverse ++ sRev
        | .kOut => sOut⟩ := by
  induction u generalizing sRev v1 v3 v4 with
  | nil =>
    let st0 : Store chunkLinΓ ChunkLinσ := ⟨(v1, true, v3, v4), fun sk => match sk with
      | .kIn => true :: false :: tail | .kC => sC | .kCnt => sCnt | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
    let st1 : Store chunkLinΓ ChunkLinσ := ⟨(some true, false, false, false), fun sk => match sk with
      | .kIn => tail | .kC => sC | .kCnt => sCnt | .kAux => []
      | .kRev => [false, false, true, false] ++ sRev | .kOut => sOut⟩
    have hrun : streamPairAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st0, Function.update]
    have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act streamPairAct) st0 1 0 B st1 := by
      rw [← hrun]; exact RunsWithin.act_le _ st0
        (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
        (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    have r2 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
        (.loop (fun v => v.2.1) (.act streamPairAct)) st1 1 0 B st1 :=
      (RunsWithin.loop_false (f := fun v : ChunkLinσ => v.2.1) rfl).mono le_rfl le_rfl
        (by rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    simpa [doubleBits, st0, st1] using
      (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono (by omega) le_rfl le_rfl
  | cons b rest ih =>
    let st0 : Store chunkLinΓ ChunkLinσ := ⟨(v1, true, v3, v4), fun sk => match sk with
      | .kIn => false :: b :: (doubleBits rest ++ [true, false] ++ tail)
      | .kC => sC | .kCnt => sCnt | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
    let st1 : Store chunkLinΓ ChunkLinσ := ⟨(some false, true, b, false), fun sk => match sk with
      | .kIn => doubleBits rest ++ [true, false] ++ tail
      | .kC => sC | .kCnt => sCnt | .kAux => []
      | .kRev => b :: false :: false :: false :: sRev | .kOut => sOut⟩
    have hrun : streamPairAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [st0, Function.update]
    have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act streamPairAct) st0 1 0 B st1 := by
      rw [← hrun]; exact RunsWithin.act_le _ st0
        (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
        (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
    have rRest := ih (b :: false :: false :: false :: sRev) (some false) b false (by simp at hB ⊢; omega)
    have hrev_eq :
        (doubleBits (doubleBits rest ++ [true, false])).reverse ++ b :: false :: false :: false :: sRev =
        (doubleBits (doubleBits (b :: rest) ++ [true, false])).reverse ++ sRev := by
      simp [doubleBits, List.reverse_cons, List.append_assoc]
    rw [hrev_eq] at rRest
    simpa [doubleBits, st0] using
      (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by omega) le_rfl le_rfl

private lemma streamOneItemProg_spec (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (v : ChunkLinσ) (u tail sC sCnt sRev sOut : List Bool) (B : ℕ)
    (hB : sC.length + sCnt.length + sRev.length + 4 * u.length + 4 ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body streamOneItemProg
      ⟨v, fun sk => match sk with
        | .kIn => doubleBits u ++ [true, false] ++ tail
        | .kC => sC | .kCnt => sCnt | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
      (2 * u.length + 4) 0 B
      ⟨(some true, false, false, false), fun sk => match sk with
        | .kIn => tail
        | .kC => sC | .kCnt => sCnt | .kAux => []
        | .kRev => (doubleBits (doubleBits u ++ [true, false])).reverse ++ sRev
        | .kOut => sOut⟩ := by
  let st0 : Store chunkLinΓ ChunkLinσ := ⟨v, fun sk => match sk with
    | .kIn => doubleBits u ++ [true, false] ++ tail
    | .kC => sC | .kCnt => sCnt | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st1 : Store chunkLinΓ ChunkLinσ := ⟨(none, true, false, false), fun sk => match sk with
    | .kIn => doubleBits u ++ [true, false] ++ tail
    | .kC => sC | .kCnt => sCnt | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  have hrun0 : (Action.load (Γ := chunkLinΓ) (σ := ChunkLinσ)
      (fun _ => (none, true, false, false)) .done).run st0 = st1 := rfl
  have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
      (.act (.load (fun _ => (none, true, false, false)) .done)) st0 1 0 B st1 := by
    rw [← hrun0]; exact RunsWithin.act_le _ st0
      (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
      (by rw [hrun0]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
  have r2 := streamOneItem_loop_spec body u tail sC sCnt sRev sOut none false false B hB
  exact (r1.seq r2).mono (by omega) (by simp) (by simp)

private def checkInnerCondAct : Action chunkLinΓ ChunkLinσ :=
  .peek .kCnt (fun _ o1 => (none, o1.isSome, false, false))
    (.peek .kIn (fun v o2 => (none, v.2.1 && o2.isSome, false, false)) .done)

private def checkOuterCondAct : Action chunkLinΓ ChunkLinσ :=
  .peek .kIn (fun _ o => (none, false, false, o.isSome)) .done

private def chunkLinInnerProg : Prog Unit chunkLinΓ ChunkLinσ :=
  .seq (.act checkInnerCondAct)
    (.loop (fun v => v.2.1)
      (.seq decCntProg (.seq streamOneItemProg (.act checkInnerCondAct))))

private lemma chunkLinInnerProg_noPush : chunkLinInnerProg.noPush ChunkLinK.kIn :=
  ⟨trivial, ⟨decCntProg_noPush, ⟨streamOneItemProg_noPush, trivial⟩⟩⟩

private lemma chunkLinInnerProg_noPop : chunkLinInnerProg.noPop ChunkLinK.kOut :=
  ⟨trivial, ⟨decCntProg_noPop, ⟨streamOneItemProg_noPop, trivial⟩⟩⟩

private def pushChunkDelimAct : Action chunkLinΓ ChunkLinσ :=
  .push .kRev (fun _ => true) (.push .kRev (fun _ => false) .done)

private def chunkLinOuterProg : Prog Unit chunkLinΓ ChunkLinσ :=
  .seq (.act checkOuterCondAct)
    (.loop (fun v => v.2.2.2)
      (.seq copyCToCntProg
        (.seq chunkLinInnerProg
          (.seq (.act pushChunkDelimAct)
            (.seq (clearStackProg .kCnt chunkLinLens.toSlot)
              (.act checkOuterCondAct))))))

private lemma chunkLinOuterProg_noPush : chunkLinOuterProg.noPush ChunkLinK.kIn :=
  ⟨trivial, ⟨copyCToCntProg_noPush, ⟨chunkLinInnerProg_noPush,
    ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
      ⟨clearStackProg_noPush _ _ _, trivial⟩⟩⟩⟩⟩

private lemma chunkLinOuterProg_noPop : chunkLinOuterProg.noPop ChunkLinK.kOut :=
  ⟨trivial, ⟨copyCToCntProg_noPop, ⟨chunkLinInnerProg_noPop,
    ⟨trivial, ⟨clearStackProg_noPop _ _ (by decide) _, trivial⟩⟩⟩⟩⟩

private def chunkLinProg : Prog Unit chunkLinΓ ChunkLinσ :=
  .seq (decodeDoubleBlockProg .kIn .kC true chunkLinLens)
    (.seq (.act (.peek .kC (fun _ o => (none, o.isSome, false, false)) .done))
      (.seq (.cond (fun v => v.2.1) chunkLinOuterProg (clearStackProg .kIn chunkLinLens.toSlot))
        (.seq (clearStackProg .kC chunkLinLens.toSlot)
          (transferMapStackProg .kRev .kOut _root_.id chunkLinLens.toSlot))))

private lemma chunkLinProg_noPush : chunkLinProg.noPush ChunkLinK.kIn :=
  ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
    ⟨trivial,
      ⟨⟨chunkLinOuterProg_noPush, clearStackProg_noPush _ _ _⟩,
        ⟨clearStackProg_noPush _ _ _,
          transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩

private lemma chunkLinProg_noPop : chunkLinProg.noPop ChunkLinK.kOut :=
  ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
    ⟨trivial,
      ⟨⟨chunkLinOuterProg_noPop, clearStackProg_noPop _ _ (by decide) _⟩,
        ⟨clearStackProg_noPop _ _ (by decide) _,
          transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩

private lemma doubleBits_append_local (u v : List Bool) :
    doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]

private lemma chunkLinInner_spec {α : Type} (ea : α → List Bool)
    (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    (sC sRev sOut : List Bool) (rem : ℕ) (xs : List α) (B : ℕ)
    (hB : sC.length + (natEnc rem).length + sRev.length +
      2 * (listBitEnc ea (xs.take rem)).length + 4 ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body chunkLinInnerProg
      ⟨(none, false, false, false), fun sk => match sk with
        | .kIn => listBitEnc ea xs | .kC => sC | .kCnt => natEnc rem
        | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
      (2 * (listBitEnc ea (xs.take rem)).length +
        (xs.take rem).length * (4 * (natEnc rem).length + 18) + 4) 0 B
      ⟨(none, false, false, false), fun sk => match sk with
        | .kIn => listBitEnc ea (xs.drop rem) | .kC => sC
        | .kCnt => natEnc (rem - (xs.take rem).length)
        | .kAux => []
        | .kRev => (doubleBits (listBitEnc ea (xs.take rem))).reverse ++ sRev
        | .kOut => sOut⟩ := by
  have hloop : ∀ (rem : ℕ) (xs : List α) (sRev : List Bool),
      sC.length + (natEnc rem).length + sRev.length + 2 * (listBitEnc ea (xs.take rem)).length + 4 ≤ B →
      RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
        (.loop (fun v => v.2.1) (.seq decCntProg (.seq streamOneItemProg (.act checkInnerCondAct))))
        ⟨(none, (natEnc rem).head?.isSome && (listBitEnc ea xs).head?.isSome, false, false),
          fun sk => match sk with
            | .kIn => listBitEnc ea xs | .kC => sC | .kCnt => natEnc rem
            | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
        (2 * (listBitEnc ea (xs.take rem)).length +
          (xs.take rem).length * (4 * (natEnc rem).length + 18) + 2) 0 B
        ⟨(none, false, false, false), fun sk => match sk with
          | .kIn => listBitEnc ea (xs.drop rem) | .kC => sC
          | .kCnt => natEnc (rem - (xs.take rem).length)
          | .kAux => []
          | .kRev => (doubleBits (listBitEnc ea (xs.take rem))).reverse ++ sRev
          | .kOut => sOut⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro xs sRev hB'
      have h0 : (natEnc 0).head?.isSome = false := rfl
      simp only [h0, Bool.false_and, List.take_zero, List.drop_zero, List.length_nil,
        Nat.sub_zero, listBitEnc, doubleBits, List.reverse_nil, List.nil_append]
      exact (RunsWithin.loop_false (f := fun v : ChunkLinσ => v.2.1) rfl).mono (by omega) le_rfl
        (by rw [chunkLin_workSpace]; simp at hB' ⊢; omega)
    | succ r ih =>
      intro xs sRev hB'
      cases xs with
      | nil =>
        simp only [listBitEnc, List.head?_nil, Option.isSome_none, Bool.and_false,
          List.take_nil, List.drop_nil, List.length_nil, Nat.sub_zero, doubleBits,
          List.reverse_nil, List.nil_append]
        exact (RunsWithin.loop_false (f := fun v : ChunkLinσ => v.2.1) rfl).mono (by omega) le_rfl
          (by rw [chunkLin_workSpace]; simp at hB' ⊢; omega)
      | cons x rest =>
        have hcnt_ne : (natEnc (r + 1)).head?.isSome = true := by
          cases hh : natEnc (r + 1) with
          | nil =>
            have hv : bitsVal (natEnc (r + 1)) = r + 1 := bitsVal_natEnc (r + 1)
            rw [hh] at hv; simp [bitsVal] at hv
          | cons _ _ => rfl
        have hin_ne : (listBitEnc ea (x :: rest)).head?.isSome = true := by
          unfold listBitEnc
          cases ea x <;> simp [doubleBits]
        have htake_eq : (x :: rest).take (r + 1) = x :: rest.take r := rfl
        have htake_len_enc : (listBitEnc ea ((x :: rest).take (r + 1))).length =
            2 * (ea x).length + 2 + (listBitEnc ea (rest.take r)).length := by
          rw [htake_eq]; simp [listBitEnc, doubleBits_length]; omega
        have hr_le : (natEnc r).length ≤ (natEnc (r + 1)).length := natEnc_length_mono (Nat.le_succ r)
        have hdec := decCntProg_spec body (none, true, false, false)
          (listBitEnc ea (x :: rest)) sC sRev sOut r B (by omega)
        have hstr := streamOneItemProg_spec body (none, false, false, false)
          (ea x) (listBitEnc ea rest) sC (natEnc r) sRev sOut B (by
            rw [htake_len_enc] at hB'; omega)
        have hchk : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act checkInnerCondAct)
            ⟨(some true, false, false, false), fun sk => match sk with
              | .kIn => listBitEnc ea rest | .kC => sC | .kCnt => natEnc r | .kAux => []
              | .kRev => (doubleBits (doubleBits (ea x) ++ [true, false])).reverse ++ sRev
              | .kOut => sOut⟩ 1 0 B
            ⟨(none, (natEnc r).head?.isSome && (listBitEnc ea rest).head?.isSome, false, false),
              fun sk => match sk with
              | .kIn => listBitEnc ea rest | .kC => sC | .kCnt => natEnc r | .kAux => []
              | .kRev => (doubleBits (doubleBits (ea x) ++ [true, false])).reverse ++ sRev
              | .kOut => sOut⟩ := by
          let sc0 : Store chunkLinΓ ChunkLinσ := ⟨(some true, false, false, false), fun sk => match sk with
            | .kIn => listBitEnc ea rest | .kC => sC | .kCnt => natEnc r | .kAux => []
            | .kRev => (doubleBits (doubleBits (ea x) ++ [true, false])).reverse ++ sRev
            | .kOut => sOut⟩
          let sc1 : Store chunkLinΓ ChunkLinσ :=
            ⟨(none, (natEnc r).head?.isSome && (listBitEnc ea rest).head?.isSome, false, false),
              fun sk => match sk with
              | .kIn => listBitEnc ea rest | .kC => sC | .kCnt => natEnc r | .kAux => []
              | .kRev => (doubleBits (doubleBits (ea x) ++ [true, false])).reverse ++ sRev
              | .kOut => sOut⟩
          have hrun : checkInnerCondAct.run sc0 = sc1 := by
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext sk; cases sk <;> rfl
          change RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act checkInnerCondAct) sc0 1 0 B sc1
          rw [← hrun]
          exact RunsWithin.act_le _ sc0
            (by dsimp only [sc0]; rw [chunkLin_workSpace]; simp [doubleBits_length]; rw [htake_len_enc] at hB'; omega)
            (by rw [hrun]; dsimp only [sc1]; rw [chunkLin_workSpace]; simp [doubleBits_length]; rw [htake_len_enc] at hB'; omega)
        have hrec := ih rest ((doubleBits (doubleBits (ea x) ++ [true, false])).reverse ++ sRev) (by
          simp only [List.length_append, List.length_reverse, doubleBits_length, List.length_cons,
            List.length_nil]
          rw [htake_len_enc] at hB'; omega)
        have hrev_app :
            (doubleBits (listBitEnc ea (rest.take r))).reverse ++
              ((doubleBits (doubleBits (ea x) ++ [true, false])).reverse ++ sRev) =
            (doubleBits (listBitEnc ea ((x :: rest).take (r + 1)))).reverse ++ sRev := by
          rw [htake_eq, ← List.append_assoc, ← List.reverse_append, ← doubleBits_append_local]
          simp [listBitEnc, List.append_assoc]
        rw [hrev_app] at hrec
        have hsub_eq : r - (rest.take r).length = (r + 1) - ((x :: rest).take (r + 1)).length := by
          rw [htake_eq, List.length_cons]; omega
        rw [hsub_eq] at hrec
        have hmul_le : (rest.take r).length * (4 * (natEnc r).length + 18) ≤
            (rest.take r).length * (4 * (natEnc (r + 1)).length + 18) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstep := hdec.seq (hstr.seq hchk)
        have hcomb := RunsWithin.loop_true (f := fun v => v.2.1) rfl hstep hrec
        have htime_le : 4 * (natEnc (r + 1)).length + 9 + (2 * (ea x).length + 4 + 1) +
            (2 * (listBitEnc ea (rest.take r)).length +
              (rest.take r).length * (4 * (natEnc r).length + 18) + 2) + 1 ≤
            2 * (listBitEnc ea ((x :: rest).take (r + 1))).length +
              ((x :: rest).take (r + 1)).length * (4 * (natEnc (r + 1)).length + 18) + 2 := by
          rw [htake_len_enc, htake_eq, List.length_cons, add_mul, one_mul]
          omega
        have hmono : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
            (.loop (fun v => v.2.1) (.seq decCntProg (.seq streamOneItemProg (.act checkInnerCondAct))))
            ⟨(none, true, false, false), fun sk => match sk with
              | .kIn => listBitEnc ea (x :: rest) | .kC => sC | .kCnt => natEnc (r + 1)
              | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
            (2 * (listBitEnc ea ((x :: rest).take (r + 1))).length +
              ((x :: rest).take (r + 1)).length * (4 * (natEnc (r + 1)).length + 18) + 2) 0 B
            ⟨(none, false, false, false), fun sk => match sk with
              | .kIn => listBitEnc ea (rest.drop r) | .kC => sC
              | .kCnt => natEnc ((r + 1) - ((x :: rest).take (r + 1)).length)
              | .kAux => []
              | .kRev => (doubleBits (listBitEnc ea ((x :: rest).take (r + 1)))).reverse ++ sRev
              | .kOut => sOut⟩ :=
          hcomb.mono htime_le (by simp) (by simp)
        simpa [hcnt_ne, hin_ne, List.drop_succ_cons] using hmono
  let st0 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => listBitEnc ea xs | .kC => sC | .kCnt => natEnc rem
    | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st1 : Store chunkLinΓ ChunkLinσ :=
    ⟨(none, (natEnc rem).head?.isSome && (listBitEnc ea xs).head?.isSome, false, false),
      fun sk => match sk with
      | .kIn => listBitEnc ea xs | .kC => sC | .kCnt => natEnc rem
      | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  have r0 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act checkInnerCondAct) st0 1 0 B st1 := by
    have hrun : checkInnerCondAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> rfl
    rw [← hrun]; exact RunsWithin.act_le _ st0
      (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
      (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
  exact (r0.seq (hloop rem xs sRev hB)).mono (by omega) (by simp) (by simp)

private lemma chunkLinOuter_spec {α : Type} (ea : α → List Bool)
    (body : Unit → Prog Unit chunkLinΓ ChunkLinσ)
    {c : ℕ} (hc : 0 < c) (xs : List α) (sRev sOut : List Bool) (B : ℕ)
    (hB : sRev.length + 2 * (listBitEnc ea xs).length + 2 * xs.length +
      3 * (natEnc c).length + 10 ≤ B) :
    RunsWithin ChunkLinK.kIn ChunkLinK.kOut body chunkLinOuterProg
      ⟨(none, true, false, false), fun sk => match sk with
        | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse | .kCnt => []
        | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
      (2 * (listBitEnc ea xs).length + xs.length * (10 * (natEnc c).length + 34) + 4) 0 B
      ⟨(none, false, false, false), fun sk => match sk with
        | .kIn => [] | .kC => (natEnc c).reverse | .kCnt => [] | .kAux => []
        | .kRev => (listBitEnc (listBitEnc ea) (chunkLinear c xs)).reverse ++ sRev
        | .kOut => sOut⟩ := by
  have hloop : ∀ (n : ℕ) (xs : List α) (sRev : List Bool), xs.length = n →
      sRev.length + 2 * (listBitEnc ea xs).length + 2 * xs.length + 3 * (natEnc c).length + 10 ≤ B →
      RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
        (.loop (fun v => v.2.2.2)
          (.seq copyCToCntProg (.seq chunkLinInnerProg (.seq (.act pushChunkDelimAct)
            (.seq (clearStackProg .kCnt chunkLinLens.toSlot) (.act checkOuterCondAct))))))
        ⟨(none, false, false, (listBitEnc ea xs).head?.isSome), fun sk => match sk with
          | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse | .kCnt => []
          | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
        (2 * (listBitEnc ea xs).length + xs.length * (10 * (natEnc c).length + 34) + 2) 0 B
        ⟨(none, false, false, false), fun sk => match sk with
          | .kIn => [] | .kC => (natEnc c).reverse | .kCnt => [] | .kAux => []
          | .kRev => (listBitEnc (listBitEnc ea) (chunkLinear c xs)).reverse ++ sRev
          | .kOut => sOut⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro xs sRev hlen hB'
      cases xs with
      | nil =>
        simp only [listBitEnc, List.head?_nil, Option.isSome_none, chunkLinear_nil,
          List.reverse_nil, List.nil_append, List.length_nil]
        exact (RunsWithin.loop_false (f := fun v : ChunkLinσ => v.2.2.2) rfl).mono (by omega) le_rfl
          (by rw [chunkLin_workSpace]; simp at hB' ⊢; omega)
      | cons x rest =>
        set ys := x :: rest
        have hin_ne : (listBitEnc ea ys).head?.isSome = true := by
          dsimp only [ys, listBitEnc]; cases ea x <;> simp [doubleBits]
        have hsplit_enc : (listBitEnc ea ys).length =
            (listBitEnc ea (ys.take c)).length + (listBitEnc ea (ys.drop c)).length := by
          conv_lhs => rw [← List.take_append_drop c ys]
          rw [listBitEnc_append, List.length_append]
        have hsplit_len : (ys.take c).length + (ys.drop c).length = ys.length := by
          rw [← List.length_append, List.take_append_drop]
        have htake_pos : 1 ≤ (ys.take c).length := by
          rw [List.length_take]; simp only [ys, List.length_cons]; omega
        have r1 := copyCToCntProg_spec body (none, false, false, true)
          (listBitEnc ea ys) (natEnc c).reverse sRev sOut B (by simp; omega)
        simp only [List.reverse_reverse, List.length_reverse] at r1
        have r2 := chunkLinInner_spec ea body (natEnc c).reverse sRev sOut c ys B (by simp; omega)
        set sRev1 := (doubleBits (listBitEnc ea (ys.take c))).reverse ++ sRev
        set sRev2 := false :: true :: sRev1
        have hrem_le : (natEnc (c - (ys.take c).length)).length ≤ (natEnc c).length :=
          natEnc_length_mono (Nat.sub_le c _)
        let st2 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
          | .kIn => listBitEnc ea (ys.drop c) | .kC => (natEnc c).reverse
          | .kCnt => natEnc (c - (ys.take c).length) | .kAux => []
          | .kRev => sRev1 | .kOut => sOut⟩
        let st3 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
          | .kIn => listBitEnc ea (ys.drop c) | .kC => (natEnc c).reverse
          | .kCnt => natEnc (c - (ys.take c).length) | .kAux => []
          | .kRev => sRev2 | .kOut => sOut⟩
        have r3 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act pushChunkDelimAct)
            st2 1 0 B st3 := by
          have hrun : pushChunkDelimAct.run st2 = st3 := by
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext sk; cases sk <;> simp [st2, sRev2, Function.update]
          rw [← hrun]; exact RunsWithin.act_le _ st2
            (by dsimp only [st2]; rw [chunkLin_workSpace]; simp only [List.length_reverse,
              List.length_nil, sRev1, List.length_append, doubleBits_length]; omega)
            (by rw [hrun]; dsimp only [st3]; rw [chunkLin_workSpace]; simp only [List.length_reverse,
              List.length_nil, sRev2, sRev1, List.length_cons, List.length_append, doubleBits_length]; omega)
        let st4 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
          | .kIn => listBitEnc ea (ys.drop c) | .kC => (natEnc c).reverse
          | .kCnt => [] | .kAux => []
          | .kRev => sRev2 | .kOut => sOut⟩
        have r4 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body
            (clearStackProg .kCnt chunkLinLens.toSlot)
            st3 (2 * (natEnc (c - (ys.take c).length)).length + 2) 0 B st4 := by
          have hr := clearStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
            (body := body) .kCnt chunkLinLens.toSlot st3
          have hws : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut st3 ≤ B := by
            dsimp only [st3]; rw [chunkLin_workSpace]
            simp only [List.length_reverse, List.length_nil, sRev2, sRev1, List.length_cons,
              List.length_append, doubleBits_length]
            omega
          have hlen_c : (st3.stk ChunkLinK.kCnt).length = (natEnc (c - (ys.take c).length)).length := rfl
          rw [hlen_c] at hr
          have hend : (⟨chunkLinLens.toSlot.set st3.var none,
              Function.update st3.stk ChunkLinK.kCnt []⟩ : Store chunkLinΓ ChunkLinσ) = st4 := by
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext sk; cases sk <;> simp [st3, Function.update]
          exact (runsWithin_congr_end hr hend).mono le_rfl le_rfl hws
        let st5 : Store chunkLinΓ ChunkLinσ :=
          ⟨(none, false, false, (listBitEnc ea (ys.drop c)).head?.isSome), fun sk => match sk with
            | .kIn => listBitEnc ea (ys.drop c) | .kC => (natEnc c).reverse
            | .kCnt => [] | .kAux => [] | .kRev => sRev2 | .kOut => sOut⟩
        have r5 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act checkOuterCondAct) st4 1 0 B st5 := by
          have hrun : checkOuterCondAct.run st4 = st5 := by
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext sk; cases sk <;> rfl
          rw [← hrun]; exact RunsWithin.act_le _ st4
            (by dsimp only [st4]; rw [chunkLin_workSpace]; simp only [List.length_reverse,
              List.length_nil, sRev2, sRev1, List.length_cons, List.length_append, doubleBits_length]; omega)
            (by rw [hrun]; dsimp only [st5]; rw [chunkLin_workSpace]; simp only [List.length_reverse,
              List.length_nil, sRev2, sRev1, List.length_cons, List.length_append, doubleBits_length]; omega)
        have hdrop_lt : (ys.drop c).length < n := by
          simp only [List.length_drop, ys, List.length_cons] at hlen ⊢; omega
        have rRec := ih (ys.drop c).length hdrop_lt (ys.drop c) sRev2 rfl (by
          simp only [sRev2, sRev1, List.length_cons, List.length_append, List.length_reverse, doubleBits_length]
          omega)
        have hrev_eq :
            (listBitEnc (listBitEnc ea) (chunkLinear c (ys.drop c))).reverse ++ sRev2 =
            (listBitEnc (listBitEnc ea) (chunkLinear c ys)).reverse ++ sRev := by
          have hne_ys : ys ≠ [] := List.cons_ne_nil x rest
          rw [chunkLinear_of_pos_ne_nil hc hne_ys]
          simp only [sRev2, sRev1, listBitEnc, List.reverse_append, List.reverse_cons,
            List.nil_append, List.append_assoc, List.cons_append]
        rw [hrev_eq] at rRec
        have hbody := r1.seq (r2.seq (r3.seq (r4.seq r5)))
        have hcomb := RunsWithin.loop_true (f := fun v => v.2.2.2) rfl hbody rRec
        have hcost : (4 * (natEnc c).length + 6) +
            (2 * (listBitEnc ea (ys.take c)).length + (ys.take c).length * (4 * (natEnc c).length + 18) + 4 +
            (1 + (2 * (natEnc (c - (ys.take c).length)).length + 2 + 1))) +
            (2 * (listBitEnc ea (ys.drop c)).length + (ys.drop c).length * (10 * (natEnc c).length + 34) + 2) + 1 ≤
            2 * (listBitEnc ea ys).length + ys.length * (10 * (natEnc c).length + 34) + 2 := by
          have h1 : 6 * (natEnc c).length + 15 ≤ (ys.take c).length * (6 * (natEnc c).length + 16) := by
            have := Nat.le_mul_of_pos_left (6 * (natEnc c).length + 16) htake_pos; omega
          have h2 : (ys.take c).length * (4 * (natEnc c).length + 18) +
              (ys.take c).length * (6 * (natEnc c).length + 16) =
              (ys.take c).length * (10 * (natEnc c).length + 34) := by ring
          have h3 : (ys.take c).length * (10 * (natEnc c).length + 34) +
              (ys.drop c).length * (10 * (natEnc c).length + 34) =
              ys.length * (10 * (natEnc c).length + 34) := by
            rw [← add_mul, hsplit_len]
          omega
        simpa [hin_ne] using hcomb.mono hcost (by simp : _ ≤ 0) (by simp : _ ≤ B)
  let st0 : Store chunkLinΓ ChunkLinσ := ⟨(none, true, false, false), fun sk => match sk with
    | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse | .kCnt => []
    | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  let st1 : Store chunkLinΓ ChunkLinσ :=
    ⟨(none, false, false, (listBitEnc ea xs).head?.isSome), fun sk => match sk with
      | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse | .kCnt => []
      | .kAux => [] | .kRev => sRev | .kOut => sOut⟩
  have r0 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut body (.act checkOuterCondAct) st0 1 0 B st1 := by
    have hrun : checkOuterCondAct.run st0 = st1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> rfl
    rw [← hrun]; exact RunsWithin.act_le _ st0
      (by dsimp only [st0]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
      (by rw [hrun]; dsimp only [st1]; rw [chunkLin_workSpace]; simp at hB ⊢; omega)
  exact (r0.seq (hloop xs.length xs sRev rfl hB)).mono (by omega) (by simp) (by simp)

/-- **Fast Linear-Time Single-Pass Chunker (`tmChunkLinear`)**:
Splits `(c, xs)` into `chunkLinear c xs` in `O(|listBitEnc ea xs| + xs.length * |c| + |c|)`
bit operations and `O(|listBitEnc ea xs| + |c|)` working space! -/
noncomputable def tmChunkLinear {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc natEnc (listBitEnc ea)) (listBitEnc (listBitEnc ea))
      (fun p : ℕ × List α => chunkLinear p.1 p.2) := by
  refine TM2Spec.of_stackProg
    (K := ChunkLinK) (Γ := chunkLinΓ) (σ := ChunkLinσ) (P := Unit)
    (pairBitEnc natEnc (listBitEnc ea)) (listBitEnc (listBitEnc ea))
    (fun p => chunkLinear p.1 p.2) .kIn .kOut (none, false, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => chunkLinProg) ()
    (fun _ => chunkLinProg_noPush) (fun _ => chunkLinProg_noPop)
    (fun p => 8 * (listBitEnc ea p.2).length + p.2.length * (10 * (natEnc p.1).length + 38) +
      8 * (natEnc p.1).length + 25)
    0
    (fun p => 2 * (listBitEnc ea p.2).length + 2 * p.2.length + 3 * (natEnc p.1).length + 10)
    (fun p => ?_)
  rcases p with ⟨c, xs⟩
  dsimp only
  set B := 2 * (listBitEnc ea xs).length + 2 * xs.length + 3 * (natEnc c).length + 10
  let s0 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => doubleBits (natEnc c) ++ [true, false] ++ listBitEnc ea xs
    | .kC => [] | .kCnt => [] | .kAux => [] | .kRev => [] | .kOut => []⟩
  let s1 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse
    | .kCnt => [] | .kAux => [] | .kRev => [] | .kOut => []⟩
  let s2 : Store chunkLinΓ ChunkLinσ := ⟨(none, (natEnc c).reverse.head?.isSome, false, false),
    fun sk => match sk with
    | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse
    | .kCnt => [] | .kAux => [] | .kRev => [] | .kOut => []⟩
  let s3 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => [] | .kC => (natEnc c).reverse
    | .kCnt => [] | .kAux => []
    | .kRev => (listBitEnc (listBitEnc ea) (chunkLinear c xs)).reverse | .kOut => []⟩
  let s4 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => [] | .kC => [] | .kCnt => [] | .kAux => []
    | .kRev => (listBitEnc (listBitEnc ea) (chunkLinear c xs)).reverse | .kOut => []⟩
  let s5 : Store chunkLinΓ ChunkLinσ := ⟨(none, false, false, false), fun sk => match sk with
    | .kIn => [] | .kC => [] | .kCnt => [] | .kAux => [] | .kRev => []
    | .kOut => listBitEnc (listBitEnc ea) (chunkLinear c xs)⟩
  have hs0 : initStore ChunkLinK.kIn (none, false, false, false)
      ((pairBitEnc natEnc (listBitEnc ea) (c, xs)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext sk; cases sk <;> simp [pairBitEnc]
  have hs5 : s5 = haltStore ChunkLinK.kOut (none, false, false, false)
      ((listBitEnc (listBitEnc ea) (chunkLinear c xs)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext sk; cases sk <;> simp
  have hOutLen := listBitEnc_chunkLinear_length_le ea c xs
  have r1 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut (fun _ => chunkLinProg)
      (decodeDoubleBlockProg .kIn .kC true chunkLinLens)
      s0 (2 * (natEnc c).length + 5) 0 B s1 := by
    have hr := decodeDoubleBlockProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
      (body := fun _ => chunkLinProg) .kIn .kC true (by decide) chunkLinLens
      s0 (natEnc c) (listBitEnc ea xs) (by simp [s0])
    have hws0 : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut s0 = 0 := by
      dsimp only [s0]; rw [chunkLin_workSpace]; rfl
    rw [hws0] at hr
    have hend : (⟨chunkLinLens.setAll s0.var none false false,
        Function.update (Function.update s0.stk ChunkLinK.kIn (listBitEnc ea xs)) ChunkLinK.kC
          ((if true then (natEnc c).reverse else []) ++ s0.stk ChunkLinK.kC)⟩ :
        Store chunkLinΓ ChunkLinσ) = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [s0, Function.update]
    refine (runsWithin_congr_end hr hend).mono (by omega) le_rfl ?_
    split_ifs <;> omega
  have r2 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut (fun _ => chunkLinProg)
      (.act (.peek .kC (fun _ o => (none, o.isSome, false, false)) .done))
      s1 1 0 B s2 := by
    have hrun : (Action.peek (Γ := chunkLinΓ) (σ := ChunkLinσ) .kC
        (fun _ o => (none, o.isSome, false, false)) .done).run s1 = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> rfl
    rw [← hrun]; exact RunsWithin.act_le _ s1
      (by dsimp only [s1]; rw [chunkLin_workSpace]; simp; omega)
      (by rw [hrun]; dsimp only [s2]; rw [chunkLin_workSpace]; simp; omega)
  have r3 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut (fun _ => chunkLinProg)
      (.cond (fun v => v.2.1) chunkLinOuterProg (clearStackProg .kIn chunkLinLens.toSlot))
      s2 (2 * (listBitEnc ea xs).length + xs.length * (10 * (natEnc c).length + 34) + 5) 0 B s3 := by
    by_cases hc : 0 < c
    · have hne : (natEnc c).reverse.head?.isSome = true := by
        cases hrev : (natEnc c).reverse with
        | nil =>
          have h0 : natEnc c = [] := List.reverse_eq_nil_iff.mp hrev
          have hv : bitsVal (natEnc c) = c := bitsVal_natEnc c
          rw [h0] at hv; simp [bitsVal] at hv; omega
        | cons _ _ => rfl
      have hr := chunkLinOuter_spec ea (fun _ => chunkLinProg) hc xs [] [] B (by simp [B])
      simp only [List.append_nil] at hr
      have hs2_eq : s2 = ⟨(none, true, false, false), fun sk => match sk with
          | .kIn => listBitEnc ea xs | .kC => (natEnc c).reverse
          | .kCnt => [] | .kAux => [] | .kRev => [] | .kOut => []⟩ := by
        dsimp only [s2]; rw [hne]
      rw [← hs2_eq] at hr
      have hcond : RunsWithin ChunkLinK.kIn ChunkLinK.kOut (fun _ => chunkLinProg)
          (.cond (fun v => v.2.1) chunkLinOuterProg (clearStackProg .kIn chunkLinLens.toSlot))
          s2 _ 0 B s3 := RunsWithin.cond_true (by change (natEnc c).reverse.head?.isSome = true; exact hne) hr
      exact hcond.mono (by omega) le_rfl le_rfl
    · have hc0 : c = 0 := by omega
      subst hc0
      have h0 : (natEnc 0).reverse.head?.isSome = false := rfl
      have hr := clearStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
        (body := fun _ => chunkLinProg) .kIn chunkLinLens.toSlot s2
      have hws2 : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut s2 = 0 := by
        dsimp only [s2]; rw [chunkLin_workSpace]; simp [natEnc_zero]
      have hlen_in : (s2.stk ChunkLinK.kIn).length = (listBitEnc ea xs).length := rfl
      rw [hws2, hlen_in] at hr
      have hend : (⟨chunkLinLens.toSlot.set s2.var none,
          Function.update s2.stk ChunkLinK.kIn []⟩ : Store chunkLinΓ ChunkLinσ) = s3 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext sk; cases sk <;> simp [s2, chunkLinear_zero, natEnc_zero, listBitEnc, Function.update]
      have hr' := runsWithin_congr_end hr hend
      exact (RunsWithin.cond_false (by change (natEnc 0).reverse.head?.isSome = false; exact h0) hr').mono (by omega) le_rfl (by omega)
  have r4 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut (fun _ => chunkLinProg)
      (clearStackProg .kC chunkLinLens.toSlot) s3 (2 * (natEnc c).length + 2) 0 B s4 := by
    have hr := clearStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
      (body := fun _ => chunkLinProg) .kC chunkLinLens.toSlot s3
    have hws3 : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut s3 ≤ B := by
      dsimp only [s3]; rw [chunkLin_workSpace]; simp; omega
    have hlen_c : (s3.stk ChunkLinK.kC).length = (natEnc c).length := by simp [s3]
    rw [hlen_c] at hr
    have hend : (⟨chunkLinLens.toSlot.set s3.var none,
        Function.update s3.stk ChunkLinK.kC []⟩ : Store chunkLinΓ ChunkLinσ) = s4 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [s3, Function.update]
    exact (runsWithin_congr_end hr hend).mono le_rfl le_rfl hws3
  have r5 : RunsWithin ChunkLinK.kIn ChunkLinK.kOut (fun _ => chunkLinProg)
      (transferMapStackProg .kRev .kOut _root_.id chunkLinLens.toSlot)
      s4 (2 * (listBitEnc (listBitEnc ea) (chunkLinear c xs)).length + 2) 0 B s5 := by
    have hr := transferMapStackProg_spec (k₀ := ChunkLinK.kIn) (k₁ := ChunkLinK.kOut)
      (body := fun _ => chunkLinProg) .kRev .kOut (by decide) _root_.id chunkLinLens.toSlot s4
    have hws4 : storeWorkSpace ChunkLinK.kIn ChunkLinK.kOut s4 +
        (if (ChunkLinK.kRev ≠ ChunkLinK.kIn ∧ ChunkLinK.kRev ≠ ChunkLinK.kOut) ∨
          ChunkLinK.kOut = ChunkLinK.kIn ∨ ChunkLinK.kOut = ChunkLinK.kOut then 0
        else (s4.stk ChunkLinK.kRev).length) ≤ B := by
      dsimp only [s4]; rw [chunkLin_workSpace]; simp; omega
    have hlen_r : (s4.stk ChunkLinK.kRev).length = (listBitEnc (listBitEnc ea) (chunkLinear c xs)).length := by
      simp [s4]
    rw [hlen_r] at hr
    have hend : (⟨chunkLinLens.toSlot.set s4.var none,
        Function.update (Function.update s4.stk ChunkLinK.kRev []) ChunkLinK.kOut
          (((s4.stk ChunkLinK.kRev).map _root_.id).reverse ++ s4.stk ChunkLinK.kOut)⟩ :
        Store chunkLinΓ ChunkLinσ) = s5 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext sk; cases sk <;> simp [s4, Function.update]
    exact (runsWithin_congr_end hr hend).mono le_rfl le_rfl hws4
  rw [hs0, ← hs5]
  have hmul_le : xs.length * (10 * (natEnc c).length + 34) + 4 * xs.length =
      xs.length * (10 * (natEnc c).length + 38) := by ring
  exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)

theorem tmChunkLinear_timeOf_le {α : Type} (ea : α → List Bool) (c : ℕ) (xs : List α) :
    (tmChunkLinear ea).timeOf (c, xs) ≤
      8 * (listBitEnc ea xs).length + xs.length * (10 * (natEnc c).length + 38) +
        8 * (natEnc c).length + 27 := le_rfl

theorem tmChunkLinear_spaceOf_le {α : Type} (ea : α → List Bool) (c : ℕ) (xs : List α) :
    (tmChunkLinear ea).spaceOf (c, xs) ≤
      6 * (listBitEnc ea xs).length + 4 * xs.length + 6 * (natEnc c).length + 14 := by
  change (2 * (listBitEnc ea xs).length + 2 * xs.length + 3 * (natEnc c).length + 10) + 0 + 1 +
    (pairBitEnc natEnc (listBitEnc ea) (c, xs)).length +
    (listBitEnc (listBitEnc ea) (chunkLinear c xs)).length ≤ _
  rw [pairBitEnc_length]; dsimp only
  have hOut := listBitEnc_chunkLinear_length_le ea c xs
  omega

attribute [irreducible] tmChunkLinear

end PrimeFinTM2.TM2.Main
