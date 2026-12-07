import PrimeFinTM2.LinearEnumeration.AsymptoticsRecursionTreeBaseTapeAndInitialization

/-!
# Theorem 1 Zero-Buffer Streaming `FinTM2` Machine & Correctness

Constructs the concrete deterministic streaming `FinTM2` machinery for Theorem 1
(`Paper/main.tex`, Section 6.3) and proves exact functional correctness (`StreamTrace` emitting
`encodeNatList (Model.primesUpTo N)` for ALL `N : ℕ`) together with flat deterministic `ℕ`
time and working-space upper bounds:

1. **Section 1 — `tmEmitGapStep`**:
   Generic 4-stack `StackProg` adapter taking `(done, (st', (prev, gaps)))`, running
   `tmGapDecodeChunk (prev, gaps)` to produce `ch = encodeNatList (gapDecodeAux prev gaps)`,
   and packing the exact `streamStepEnc es` output for `TM2Spec.streamOut`.
2. **Section 2 — `tmPrepGapChunks`**:
   Linear-time, linear-space chunker `(kC, gs) ↦ prepGapChunksFn (kC, gs)` splitting a gap
   stream `gs` into `chunkLinear kC gs` and computing reversed `(prev_j :: c_j)` entries via
   `tmChunkLinear`, `tmListFoldl` (`tmNatAdd`), and `tmListScanStream`.
3. **Section 3 — `tmThm1Init M`, `tmThm1StepPlan M`, `tmThm1StreamStep M`**:
   - Small `N < thm1ThresholdN0`: uses `tmThm2Fallback` and emits `(0, primeGapsUpTo N)` in 1 step.
   - Fast path `thm1ThresholdN0 ≤ N`: runs `tmComputeSieveParams M`, `tmThm1InitDerived M`,
     `tmTheorem2Gaps M (2 * p.L0 - 1)`, `tmGenHigherPowerTriples M (thm1NPrime p)`, and
     `tmBatchPrimeCount M (thm1NPrime p, (p.W2, thm1BatchT p))`, then streams segments
     `s = p.K - 1, ..., 2` via `tmRecElim M` (clipped at `≤ N` via `tmScanRangeGaps` and
     sub-chunked to size `kChunk = thm1ChunkSize p` via `tmPrepGapChunks`) followed by the base
     tape `[0, 2 * p.L0)`, discarding every segment before moving to the next.
4. **Section 4 — `StreamTrace` Correctness & Flat Per-Input Cost Certificates**:
   - `thm1_streamTrace_exists`: proves exact `StreamTrace` yielding `encodeNatList (Model.primesUpTo N)`
     for every `N : ℕ`, with explicit `ℕ` time and peak-space bounds for `LinearTimePrimeEnumeration.lean`.
-/

open Turing Computability StateTransition Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.PrimeCounting PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: `tmEmitGapStep` (Zero-Overhead `streamStepEnc` Adapter for `tmGapDecodeChunk`) -/

private inductive EmitGapK | kIn | kSt | kTmp | kOut deriving DecidableEq
private instance : Fintype EmitGapK where
  elems := {.kIn, .kSt, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def emitGapΓ : EmitGapK → Type
  | .kIn => Bool
  | .kSt => Bool
  | .kTmp => Bool
  | .kOut => Bool ⊕ Option Bool

/-- Register `(optSym, doneFlag, loopFlag)` for `tmEmitGapStep`. -/
private abbrev EmitGapσ := Option (Bool ⊕ Option Bool) × Bool × Bool

private def emitSlBool : Slot EmitGapσ Bool where
  get v := match v.1 with | some (.inl b) => some b | _ => none
  set v o := (o.map .inl, v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def emitSlOpt : Slot EmitGapσ (Option Bool) where
  get v := match v.1 with | some (.inr x) => some x | _ => none
  set v o := (o.map .inr, v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private noncomputable abbrev emitGapSub : Unit → FinTM2 := fun _ => tmGapDecodeChunk.tm

/-- Pure step-packing function paired with `tmGapDecodeChunk`. -/
def emitGapStepFn {S : Type} (q : Bool × (S × (ℕ × List ℕ))) :
    (S × List (Option Bool)) ⊕ List (Option Bool) :=
  let ch := encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)
  if q.1 then .inr ch else .inl (q.2.1, ch)

/-- Generic linear-time, linear-space adapter converting `(done, (st', (prev, gaps)))` into
`streamStepEnc es (emitGapStepFn (done, (st', (prev, gaps))))` by executing `tmGapDecodeChunk`
once and directly streaming its output onto `kOut`. -/
noncomputable def tmEmitGapStep {S : Type} (es : S → List Bool) :
    TM2Spec (pairBitEnc boolBitEnc (pairBitEnc es (pairBitEnc natEnc natListEnc)))
      (streamStepEnc es) (@emitGapStepFn S) := by
  letI : Inhabited (FamΓ emitGapΓ emitGapSub (.inl .kSt)) := ⟨false⟩
  letI : Inhabited (FamΓ emitGapΓ emitGapSub (.inl .kTmp)) := ⟨false⟩
  letI : Inhabited (FamΓ emitGapΓ emitGapSub (.inl .kOut)) := ⟨Sum.inl false⟩
  letI : Inhabited (FamΓ emitGapΓ emitGapSub (.inr ⟨(), tmGapDecodeChunk.tm.k₀⟩)) :=
    ⟨tmGapDecodeChunk.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ EmitGapσ emitGapSub) (FamΓ emitGapΓ emitGapSub (.inl .kIn)) :=
    emitSlBool.liftFamEquiv (Equiv.refl Bool)
  let slSt : Slot (Famσ EmitGapσ emitGapSub) (FamΓ emitGapΓ emitGapSub (.inl .kSt)) :=
    emitSlBool.liftFamEquiv (Equiv.refl Bool)
  let slTmp : Slot (Famσ EmitGapσ emitGapSub) (FamΓ emitGapΓ emitGapSub (.inl .kTmp)) :=
    emitSlBool.liftFamEquiv (Equiv.refl Bool)
  let slSubOut : Slot (Famσ EmitGapσ emitGapSub) (FamΓ emitGapΓ emitGapSub (.inr ⟨(), tmGapDecodeChunk.tm.k₁⟩)) :=
    emitSlOpt.liftFamEquiv tmGapDecodeChunk.outputAlphabet
  -- Step 1: pop `[false, doneFlag, true, false]` from `kIn`, saving `doneFlag` and setting `loopFlag = true`.
  let readFlagAct : Action (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    .pop (.inl .kIn) (fun v _ => v)
      (.pop (.inl .kIn) (fun v o => ((none, o.getD false, true), v.2))
        (.pop (.inl .kIn) (fun v _ => v)
          (.pop (.inl .kIn) (fun v _ => v) .done)))
  -- Step 2: read `doubleBits (es st') ++ [true, false]` from `kIn` into `kSt` (reversing `es st'`).
  let readStStep : Action (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    .pop (.inl .kIn) (fun v o => ((none, v.1.2.1, o.getD true), v.2))
      (.pop (.inl .kIn) (fun v o => ((o.map Sum.inl, v.1.2.1, !v.1.2.2), v.2))
        (.branch (fun v => v.1.2.2)
          (.push (.inl .kSt) (fun v => match v.1.1 with | some (.inl x) => x | _ => false)
            (.load (fun v => ((none, v.1.2.1, true), v.2)) .done))
          (.load (fun v => ((none, v.1.2.1, false), v.2)) .done)))
  let readStProg : Prog Unit (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    .loop (fun v => v.1.2.2) (.act readStStep)
  -- Step 3..6: transfer remaining `pc` to `tmGapDecodeChunk`, run it, emit `st'`/`doneFlag`, then `ch.reverse`.
  let emitTailProg : Prog Unit (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    .cond (fun v => v.1.2.1)
      (.seq (clearStackProg (.inl .kSt) slSt)
        (.act (.push (.inl .kOut) (fun _ => Sum.inl true) (.load (fun v => ((none, false, false), v.2)) .done))))
      (.seq (transferMapStackProg (.inl .kSt) (.inl .kOut) Sum.inl slSt)
        (.act (.push (.inl .kOut) (fun _ => Sum.inl false) (.load (fun v => ((none, false, false), v.2)) .done))))
  let prog : Prog Unit (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    .seq (.act readFlagAct)
    (.seq readStProg
    (.seq (transferMapStackProg (.inl .kIn) (.inl .kTmp) _root_.id slIn)
    (.seq (transferMapStackProg (.inl .kTmp) (.inr ⟨(), tmGapDecodeChunk.tm.k₀⟩) tmGapDecodeChunk.inputAlphabet.invFun slTmp)
    (.seq (runFamilyProg emitGapSub ())
    (.seq emitTailProg
      (transferMapStackProg (.inr ⟨(), tmGapDecodeChunk.tm.k₁⟩) (.inl .kOut)
        (fun y => Sum.inr (tmGapDecodeChunk.outputAlphabet y)) slSubOut))))))
  have hNoPush : prog.noPush (.inl .kIn) := by
    refine ⟨trivial, ⟨⟨⟨by simp, trivial⟩, trivial⟩, ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPush emitGapSub () EmitGapK.kIn,
      ⟨⟨⟨clearStackProg_noPush _ _ _, ⟨by simp, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _, ⟨by simp, trivial⟩⟩⟩,
       transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩
  have hNoPop : prog.noPop (.inl .kOut) := by
    refine ⟨⟨by simp, ⟨by simp, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩,
      ⟨⟨by simp, ⟨by simp, ⟨trivial, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨runFamilyProg_noPop emitGapSub () EmitGapK.kOut,
      ⟨⟨⟨clearStackProg_noPop _ _ (by simp) _, trivial⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _, trivial⟩⟩,
       transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩
  refine TM2Spec.of_stackProg
    (K := FamK EmitGapK emitGapSub) (Γ := FamΓ emitGapΓ emitGapSub) (σ := Famσ EmitGapσ emitGapSub) (P := Unit)
    (pairBitEnc boolBitEnc (pairBitEnc es (pairBitEnc natEnc natListEnc))) (streamStepEnc es)
    (@emitGapStepFn S) (.inl .kIn) (.inl .kOut) ((none, false, false), none)
    (Equiv.refl Bool) (Equiv.refl (Bool ⊕ Option Bool))
    (fun _ => prog) () (fun _ => hNoPush) (fun _ => hNoPop)
    (fun q =>
      2 * tmGapDecodeChunk.timeOf q.2.2 + 6 * (es q.2.1).length +
      4 * (pairBitEnc natEnc natListEnc q.2.2).length +
      2 * (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length + 24)
    0
    (fun q =>
      max ((es q.2.1).length + tmGapDecodeChunk.spaceOf q.2.2)
        ((es q.2.1).length + (pairBitEnc natEnc natListEnc q.2.2).length +
         (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length) + 1)
    (fun q => ?_)
  rcases q with ⟨doneB, st', pc⟩
  dsimp only
  let _ := tmGapDecodeChunk.tm.kDecidableEq
  let _ := tmGapDecodeChunk.tm.kFin
  set ls := es st'
  set lpc := pairBitEnc natEnc natListEnc pc
  set ch := encodeNatList (gapDecodeAux pc.1 pc.2)
  set B := max (ls.length + tmGapDecodeChunk.spaceOf pc) (ls.length + lpc.length + ch.length) + 1
  have hfilt : (Finset.univ.filter (fun k : EmitGapK => k ≠ EmitGapK.kIn ∧ k ≠ EmitGapK.kOut)) = {.kSt, .kTmp} := by
    ext k; cases k <;> simp
  let mkH : List Bool → List Bool → List Bool → List (Bool ⊕ Option Bool) → ∀ k : EmitGapK, List (emitGapΓ k) :=
    fun sIn sSt sTmp sOut k => match k with | .kIn => sIn | .kSt => sSt | .kTmp => sTmp | .kOut => sOut
  have hwsH : ∀ sIn sSt sTmp sOut v,
      storeWorkSpace EmitGapK.kIn EmitGapK.kOut (⟨v, mkH sIn sSt sTmp sOut⟩ : Store emitGapΓ EmitGapσ) =
        sSt.length + sTmp.length := by
    intro sIn sSt sTmp sOut v; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]
  let s0 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, false, false), none), combineFamStk emitGapSub
      (mkH ([false, doneB, true, false] ++ (doubleBits ls ++ [true, false] ++ lpc)) [] [] [])
      (emptyFamStk emitGapSub)⟩
  let s1 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, doneB, true), none), combineFamStk emitGapSub
      (mkH (doubleBits ls ++ [true, false] ++ lpc) [] [] []) (emptyFamStk emitGapSub)⟩
  let s2 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, doneB, false), none), combineFamStk emitGapSub
      (mkH lpc ls.reverse [] []) (emptyFamStk emitGapSub)⟩
  let s3 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, doneB, false), none), combineFamStk emitGapSub
      (mkH [] ls.reverse lpc.reverse []) (emptyFamStk emitGapSub)⟩
  let s4 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, doneB, false), none), combineFamStk emitGapSub
      (mkH [] ls.reverse [] [])
      (Function.update (emptyFamStk emitGapSub) () (initList tmGapDecodeChunk.tm (lpc.map tmGapDecodeChunk.inputAlphabet.invFun)).stk)⟩
  let s5 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, doneB, false), none), combineFamStk emitGapSub
      (mkH [] ls.reverse [] [])
      (Function.update (emptyFamStk emitGapSub) () (haltList tmGapDecodeChunk.tm (ch.map tmGapDecodeChunk.outputAlphabet.invFun)).stk)⟩
  let outTail : List (Bool ⊕ Option Bool) := if doneB then [Sum.inl true] else Sum.inl false :: ls.map Sum.inl
  let s6 : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, false, false), none), combineFamStk emitGapSub
      (mkH [] [] [] outTail)
      (Function.update (emptyFamStk emitGapSub) () (haltList tmGapDecodeChunk.tm (ch.map tmGapDecodeChunk.outputAlphabet.invFun)).stk)⟩
  let sEnd : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
    ⟨((none, false, false), none), combineFamStk emitGapSub
      (mkH [] [] [] (ch.reverse.map Sum.inr ++ outTail)) (emptyFamStk emitGapSub)⟩
  have hs0 : initStore (.inl EmitGapK.kIn) (((none, false, false), none) : Famσ EmitGapσ emitGapSub)
      ((pairBitEnc boolBitEnc (pairBitEnc es (pairBitEnc natEnc natListEnc)) (doneB, st', pc)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [mkH, combineFamStk, pairBitEnc, boolBitEnc, doubleBits, ls, lpc]
    · simp [combineFamStk, emptyFamStk]
  have hsEnd : sEnd = haltStore (.inl EmitGapK.kOut) (((none, false, false), none) : Famσ EmitGapσ emitGapSub)
      ((streamStepEnc es (emitGapStepFn (doneB, st', pc))).map (Equiv.refl (Bool ⊕ Option Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [mkH, combineFamStk, outTail, emitGapStepFn, streamStepEnc, ch, ls]
      cases doneB <;> simp
    · simp [combineFamStk, emptyFamStk]
  have r1 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) (.act readFlagAct) s0 1 0 B s1 := by
    have hws0 : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) s0 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp
    have hws1 : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) s1 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp
    have hev : readFlagAct.run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨⟨⟩, k⟩
      · dsimp only [s0, s1]; cases k <;> simp [mkH, combineFamStk]
      · dsimp only [s0, s1]; simp [combineFamStk, emptyFamStk]
    exact runsWithin_congr_end (RunsWithin.act_le readFlagAct s0 (by omega) (by rw [hev, hws1]; omega)) hev
  have hreadLoop : ∀ (xs acc : List Bool), xs.length + acc.length ≤ ls.length →
      RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) readStProg
        ⟨((none, doneB, true), none), combineFamStk emitGapSub (mkH (doubleBits xs ++ [true, false] ++ lpc) acc [] []) (emptyFamStk emitGapSub)⟩
        (2 * xs.length + 3) 0 B
        ⟨((none, doneB, false), none), combineFamStk emitGapSub (mkH lpc (xs.reverse ++ acc) [] []) (emptyFamStk emitGapSub)⟩ := by
    intro xs; induction xs with
    | nil =>
      intro acc hlen
      let stA : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
        ⟨((none, doneB, true), none), combineFamStk emitGapSub (mkH ([true, false] ++ lpc) acc [] []) (emptyFamStk emitGapSub)⟩
      let stB : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
        ⟨((none, doneB, false), none), combineFamStk emitGapSub (mkH lpc acc [] []) (emptyFamStk emitGapSub)⟩
      have hwsA : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) stA ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp at hlen ⊢; omega
      have hwsB : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) stB ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp at hlen ⊢; omega
      have hev : readStStep.run stA = stB := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · dsimp only [stA, stB]; cases k <;> simp [mkH, combineFamStk]
        · dsimp only [stA, stB]; simp [combineFamStk, emptyFamStk]
      have hstep : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) (.act readStStep) stA 1 0 B stB :=
        runsWithin_congr_end (RunsWithin.act_le readStStep stA hwsA (by rw [hev]; exact hwsB)) hev
      have hloop0 := RunsWithin.loop_true (f := fun v => v.1.2.2) (p := .act readStStep) rfl hstep
        ((RunsWithin.loop_false (f := fun v => v.1.2.2) (p := .act readStStep) rfl).mono le_rfl le_rfl hwsB)
      exact hloop0.mono (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hlen
      let stA : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
        ⟨((none, doneB, true), none), combineFamStk emitGapSub (mkH (false :: b :: (doubleBits bs ++ [true, false] ++ lpc)) acc [] []) (emptyFamStk emitGapSub)⟩
      let stB : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
        ⟨((none, doneB, true), none), combineFamStk emitGapSub (mkH (doubleBits bs ++ [true, false] ++ lpc) (b :: acc) [] []) (emptyFamStk emitGapSub)⟩
      have hwsA : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) stA ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp at hlen ⊢; omega
      have hstep : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) (.act readStStep) stA 1 0 B stB := by
        have hev : readStStep.run stA = stB := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · dsimp only [stA, stB]; cases k <;> simp [mkH, combineFamStk]
          · dsimp only [stA, stB]; simp [combineFamStk, emptyFamStk]
        exact runsWithin_congr_end (RunsWithin.act_le readStStep stA hwsA (by
          rw [hev, storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp at hlen ⊢; omega)) hev
      have hrec := ih (b :: acc) (by simp at hlen ⊢; omega)
      have hloop1 := (RunsWithin.loop_true (f := fun v => v.1.2.2) (p := .act readStStep) rfl hstep hrec).mono
        (show 1 + (2 * bs.length + 3) + 1 ≤ 2 * (b :: bs).length + 3 by simp; omega)
        (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      have hrev_eq : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by simp
      have hin_eq : false :: b :: (doubleBits bs ++ [true, false] ++ lpc) = doubleBits (b :: bs) ++ [true, false] ++ lpc := by
        simp [doubleBits]
      rw [hrev_eq] at hloop1
      dsimp only [stA] at hloop1
      rw [hin_eq] at hloop1
      exact hloop1
  have r2 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) readStProg s1 (2 * ls.length + 3) 0 B s2 := by
    simpa only [s1, s2, List.append_nil] using hreadLoop ls [] (by simp)
  have r3 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl EmitGapK.kIn) (.inl EmitGapK.kTmp) _root_.id slIn) s2 (2 * lpc.length + 2) 0 B s3 := by
    have hr := transferMapStackProg_spec (k₀ := .inl EmitGapK.kIn) (k₁ := .inl EmitGapK.kOut) (body := fun _ => prog)
      (.inl EmitGapK.kIn) (.inl EmitGapK.kTmp) (by simp) _root_.id slIn s2
    have hws2 : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) s2 = ls.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, hwsH]; simp
    have hlen : (s2.stk (.inl EmitGapK.kIn)).length = lpc.length := rfl
    have hcond : ¬ (((Sum.inl EmitGapK.kIn : FamK EmitGapK emitGapSub) ≠ .inl EmitGapK.kIn ∧
        (Sum.inl EmitGapK.kIn : FamK EmitGapK emitGapSub) ≠ .inl EmitGapK.kOut) ∨
        (Sum.inl EmitGapK.kTmp : FamK EmitGapK emitGapSub) = .inl EmitGapK.kIn ∨
        (Sum.inl EmitGapK.kTmp : FamK EmitGapK emitGapSub) = .inl EmitGapK.kOut) := by simp
    simp only [hcond, ↓reduceIte, hws2, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · dsimp only [s2, s3]; cases k <;> simp [mkH, combineFamStk, Function.update]
    · dsimp only [s2, s3]; simp [combineFamStk, emptyFamStk, Function.update]
  have r4 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl EmitGapK.kTmp) (.inr ⟨(), tmGapDecodeChunk.tm.k₀⟩) tmGapDecodeChunk.inputAlphabet.invFun slTmp)
      s3 (2 * lpc.length + 2) 0 B s4 := by
    have hr := transferMapStackProg_spec (k₀ := .inl EmitGapK.kIn) (k₁ := .inl EmitGapK.kOut) (body := fun _ => prog)
      (.inl EmitGapK.kTmp) (.inr ⟨(), tmGapDecodeChunk.tm.k₀⟩) Sum.inl_ne_inr tmGapDecodeChunk.inputAlphabet.invFun slTmp s3
    have hlen : (s3.stk (.inl EmitGapK.kTmp)).length = lpc.length := by simp [s3, mkH, combineFamStk]
    have hcond : ((Sum.inl EmitGapK.kTmp : FamK EmitGapK emitGapSub) ≠ .inl EmitGapK.kIn ∧
        (Sum.inl EmitGapK.kTmp : FamK EmitGapK emitGapSub) ≠ .inl EmitGapK.kOut) ∨
        (Sum.inr ⟨(), tmGapDecodeChunk.tm.k₀⟩ : FamK EmitGapK emitGapSub) = .inl EmitGapK.kIn ∨
        (Sum.inr ⟨(), tmGapDecodeChunk.tm.k₀⟩ : FamK EmitGapK emitGapSub) = .inl EmitGapK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · dsimp only [s3, s4]; cases k <;> simp [mkH, combineFamStk, Function.update]
    · dsimp only [s3, s4]
      by_cases hk : k = tmGapDecodeChunk.tm.k₀
      · subst k; simp [mkH, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
      · have hne : (Sum.inr ⟨(), k⟩ : FamK EmitGapK emitGapSub) ≠ .inr ⟨(), tmGapDecodeChunk.tm.k₀⟩ := by
          intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
        simp [combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  have r5 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
      (runFamilyProg emitGapSub ()) s4 (2 * tmGapDecodeChunk.timeOf pc + 2) 0 B s5 := by
    rcases tmGapDecodeChunk.runs pc with ⟨hRun, hSp⟩
    have hr := runFamilyProg_spec (K := EmitGapK) (Γ := emitGapΓ) (σ := EmitGapσ)
      emitGapSub () EmitGapK.kIn EmitGapK.kOut (fun _ => prog) (none, doneB, false) (mkH [] ls.reverse [] []) hRun hSp
    rw [hwsH] at hr; simp only [List.length_reverse, List.length_nil, add_zero] at hr
    exact hr.mono le_rfl le_rfl (by omega)
  have hsubCh : totalSubSpace tmGapDecodeChunk.tm (haltList tmGapDecodeChunk.tm (ch.map tmGapDecodeChunk.outputAlphabet.invFun)).stk = ch.length := by
    unfold totalSubSpace haltList
    rw [Finset.sum_eq_single tmGapDecodeChunk.tm.k₁]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hws6 : storeWorkSpace (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) s6 = ch.length := by
    rw [storeWorkSpace_combineFam, hwsH]
    simp only [totalFamSpace, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Function.update_self, hsubCh, List.length_nil, add_zero, zero_add]
  have r6 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
      emitTailProg s5 (2 * ls.length + 5) 0 B s6 := by
    cases doneB with
    | true =>
      let s5a : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
        ⟨((none, true, false), none), combineFamStk emitGapSub (mkH [] [] [] [])
          (Function.update (emptyFamStk emitGapSub) () (haltList tmGapDecodeChunk.tm (ch.map tmGapDecodeChunk.outputAlphabet.invFun)).stk)⟩
      have hclr := clearStackProg_spec (k₀ := .inl EmitGapK.kIn) (k₁ := .inl EmitGapK.kOut) (body := fun _ => prog) (.inl EmitGapK.kSt) slSt s5
      have hlen : (s5.stk (.inl EmitGapK.kSt)).length = ls.length := by simp [s5, mkH, combineFamStk]
      rw [hlen] at hclr
      have r6a : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
          (clearStackProg (.inl EmitGapK.kSt) slSt) s5 (2 * ls.length + 2) 0 B s5a := by
        refine runsWithin_congr_end (hclr.mono le_rfl le_rfl r5.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · dsimp only [s5, s5a]; cases k <;> simp [mkH, combineFamStk, Function.update]
        · dsimp only [s5, s5a]; simp [combineFamStk, Function.update]
      have r6b : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
          (.act (.push (.inl .kOut) (fun _ => Sum.inl true) (.load (fun v => ((none, false, false), v.2)) .done)))
          s5a 1 0 B s6 := by
        have heq : (Action.push (.inl EmitGapK.kOut) (fun _ => Sum.inl true) (.load (fun v => ((none, false, false), v.2)) .done)).run s5a = s6 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · dsimp only [s5a, s6]; cases k <;> simp [outTail, mkH, combineFamStk]
          · dsimp only [s5a, s6]; simp [combineFamStk]
        exact runsWithin_congr_end (RunsWithin.act_le _ s5a r6a.end_le_space (by rw [heq, hws6]; omega)) heq
      have hcondT : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) emitTailProg s5 ((2 * ls.length + 2 + 1) + 1) (max 0 0) (max B B) s6 :=
        RunsWithin.cond_true (f := fun v => v.1.2.1) rfl (r6a.seq r6b)
      exact hcondT.mono (by omega) (by simp) (by simp)
    | false =>
      let s5a : Store (FamΓ emitGapΓ emitGapSub) (Famσ EmitGapσ emitGapSub) :=
        ⟨((none, false, false), none), combineFamStk emitGapSub (mkH [] [] [] (ls.map Sum.inl))
          (Function.update (emptyFamStk emitGapSub) () (haltList tmGapDecodeChunk.tm (ch.map tmGapDecodeChunk.outputAlphabet.invFun)).stk)⟩
      have htr := transferMapStackProg_spec (k₀ := .inl EmitGapK.kIn) (k₁ := .inl EmitGapK.kOut) (body := fun _ => prog)
        (.inl EmitGapK.kSt) (.inl EmitGapK.kOut) (by simp) Sum.inl slSt s5
      have hlen : (s5.stk (.inl EmitGapK.kSt)).length = ls.length := by simp [s5, mkH, combineFamStk]
      simp only [hlen] at htr
      have r6a : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl EmitGapK.kSt) (.inl EmitGapK.kOut) Sum.inl slSt) s5 (2 * ls.length + 2) 0 B s5a := by
        refine runsWithin_congr_end (htr.mono le_rfl le_rfl r5.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · dsimp only [s5, s5a]; cases k <;> simp [mkH, combineFamStk, Function.update, List.map_reverse]
        · dsimp only [s5, s5a]; simp [combineFamStk, Function.update]
      have r6b : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
          (.act (.push (.inl .kOut) (fun _ => Sum.inl false) (.load (fun v => ((none, false, false), v.2)) .done)))
          s5a 1 0 B s6 := by
        have heq : (Action.push (.inl EmitGapK.kOut) (fun _ => Sum.inl false) (.load (fun v => ((none, false, false), v.2)) .done)).run s5a = s6 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · dsimp only [s5a, s6]; cases k <;> simp [outTail, mkH, combineFamStk]
          · dsimp only [s5a, s6]; simp [combineFamStk]
        exact runsWithin_congr_end (RunsWithin.act_le _ s5a r6a.end_le_space (by rw [heq, hws6]; omega)) heq
      have hcondF : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog) emitTailProg s5 ((2 * ls.length + 2 + 1) + 1) (max 0 0) (max B B) s6 :=
        RunsWithin.cond_false (f := fun v => v.1.2.1) rfl (r6a.seq r6b)
      exact hcondF.mono (by omega) (by simp) (by simp)
  have r7 : RunsWithin (.inl EmitGapK.kIn) (.inl EmitGapK.kOut) (fun _ => prog)
      (transferMapStackProg (.inr ⟨(), tmGapDecodeChunk.tm.k₁⟩) (.inl EmitGapK.kOut)
        (fun y => Sum.inr (tmGapDecodeChunk.outputAlphabet y)) slSubOut) s6 (2 * ch.length + 2) 0 B sEnd := by
    have hr := transferMapStackProg_spec (k₀ := .inl EmitGapK.kIn) (k₁ := .inl EmitGapK.kOut) (body := fun _ => prog)
      (.inr ⟨(), tmGapDecodeChunk.tm.k₁⟩) (.inl EmitGapK.kOut) Sum.inr_ne_inl
      (fun y => Sum.inr (tmGapDecodeChunk.outputAlphabet y)) slSubOut s6
    have hlen : (s6.stk (.inr ⟨(), tmGapDecodeChunk.tm.k₁⟩)).length = ch.length := by
      simp [s6, combineFamStk, haltList, Function.update]
    simp only [hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl r6.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · dsimp only [s6, sEnd]; cases k <;> simp [mkH, combineFamStk, haltList, Function.update, List.map_reverse, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
    · dsimp only [s6, sEnd]
      by_cases hk : k = tmGapDecodeChunk.tm.k₁
      · subst k; simp [combineFamStk, emptyFamStk, Function.update]
      · have hne : (Sum.inr ⟨(), k⟩ : FamK EmitGapK emitGapSub) ≠ .inr ⟨(), tmGapDecodeChunk.tm.k₁⟩ := by
          intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
        simp [combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
  rw [hs0, ← hsEnd]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))).mono (by omega) (by simp) (by simp)

lemma tmEmitGapStep_timeOf_le {S : Type} (es : S → List Bool) (q : Bool × (S × (ℕ × List ℕ))) :
    (tmEmitGapStep es).timeOf q ≤
      2 * tmGapDecodeChunk.timeOf q.2.2 + 6 * (es q.2.1).length +
      4 * (pairBitEnc natEnc natListEnc q.2.2).length +
      2 * (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length + 26 := by
  change (2 * tmGapDecodeChunk.timeOf q.2.2 + 6 * (es q.2.1).length +
    4 * (pairBitEnc natEnc natListEnc q.2.2).length +
    2 * (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length + 24) + 2 ≤ _
  omega

lemma tmEmitGapStep_spaceOf_le {S : Type} (es : S → List Bool) (q : Bool × (S × (ℕ × List ℕ))) :
    (tmEmitGapStep es).spaceOf q ≤
      tmGapDecodeChunk.spaceOf q.2.2 + 5 * (es q.2.1).length +
      3 * (pairBitEnc natEnc natListEnc q.2.2).length +
      2 * (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length + 20 := by
  change max ((es q.2.1).length + tmGapDecodeChunk.spaceOf q.2.2)
      ((es q.2.1).length + (pairBitEnc natEnc natListEnc q.2.2).length +
       (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length) + 1 + 0 + 1 +
      (pairBitEnc boolBitEnc (pairBitEnc es (pairBitEnc natEnc natListEnc)) q).length +
      (streamStepEnc es (emitGapStepFn q)).length ≤ _
  have hIn : (pairBitEnc boolBitEnc (pairBitEnc es (pairBitEnc natEnc natListEnc)) q).length =
      2 * (es q.2.1).length + (pairBitEnc natEnc natListEnc q.2.2).length + 6 := by
    simp [pairBitEnc_length, boolBitEnc]; omega
  have hOut : (streamStepEnc es (emitGapStepFn q)).length ≤
      (encodeNatList (gapDecodeAux q.2.2.1 q.2.2.2)).length + (es q.2.1).length + 1 := by
    unfold emitGapStepFn streamStepEnc; split_ifs
    · simp
    · simp; omega
  rw [hIn]; omega

attribute [irreducible] tmEmitGapStep

/-! ## Section 2: `tmPrepGapChunks` (Linear-Time Gap-Chunk Preparation) -/

/-- Pure chunk-preparation function: splits `gs` into `chunkLinear kC gs` and computes the
reversed list of `prev_j :: c_j` entries (ready for last-to-first streaming via `tmGapDecodeChunk`). -/
def prepGapChunksFn (q : ℕ × List ℕ) : List (List ℕ) :=
  (PrimeCounting.listScanRev (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1))
    0 (chunkLinear q.1 q.2)).2

lemma gapDecodeAux_append (prev : ℕ) (xs ys : List ℕ) :
    gapDecodeAux prev (xs ++ ys) = gapDecodeAux prev xs ++ gapDecodeAux (xs.foldl (· + ·) prev) ys := by
  induction xs generalizing prev with
  | nil => simp [gapDecodeAux]
  | cons g gs ih => simp only [List.cons_append, gapDecodeAux, List.foldl_cons, ih]

lemma encodeNatList_append (xs ys : List ℕ) :
    encodeNatList (xs ++ ys) = encodeNatList xs ++ encodeNatList ys := by
  unfold encodeNatList; rw [List.flatMap_append]

private lemma listScanRev_prepChunks_spec :
    ∀ (prev : ℕ) (cs : List (List ℕ)),
      let res := PrimeCounting.listScanRev (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1)) prev cs
      res.1 = cs.flatten.foldl (· + ·) prev ∧
      res.2.length = cs.length ∧
      res.2.reverse.flatMap (fun pc => gapDecodeAux (pc.headD 0) pc.tail) = gapDecodeAux prev cs.flatten ∧
      (∀ pc ∈ res.2, pc.headD 0 ≤ cs.flatten.foldl (· + ·) prev ∧ pc.tail ∈ cs) := by
  intro prev cs
  induction cs generalizing prev with
  | nil => simp [PrimeCounting.listScanRev, gapDecodeAux]
  | cons c rest ih =>
    have hrec := ih (c.foldl (· + ·) prev)
    simp only [PrimeCounting.listScanRev, List.flatten_cons, List.foldl_append, List.length_append,
      List.length_cons, List.length_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.headD_cons, List.tail_cons, gapDecodeAux_append] at hrec ⊢
    refine ⟨hrec.1, by omega, by rw [hrec.2.2.1], fun pc hpc => ?_⟩
    rcases List.mem_append.mp hpc with h1 | h2
    · rcases hrec.2.2.2 pc h1 with ⟨ha, hb⟩
      exact ⟨ha, List.mem_cons_of_mem c hb⟩
    · simp only [List.mem_singleton] at h2; subst h2
      have hle_fold : ∀ (p : ℕ) (xs : List ℕ), p ≤ xs.foldl (· + ·) p := by
        intro p xs; induction xs generalizing p with
        | nil => exact le_rfl
        | cons y ys ih' => exact le_trans (Nat.le_add_right p y) (ih' (p + y))
      exact ⟨le_trans (hle_fold prev c) (hle_fold _ rest.flatten), List.mem_cons_self⟩

lemma prepGapChunksFn_spec {kC : ℕ} (hkC : 0 < kC) (gs : List ℕ) :
    (prepGapChunksFn (kC, gs)).length = (chunkLinear kC gs).length ∧
    (prepGapChunksFn (kC, gs)).reverse.flatMap (fun pc => gapDecodeAux (pc.headD 0) pc.tail) = gapDecode gs ∧
    (prepGapChunksFn (kC, gs)).reverse.flatMap (fun pc => encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)) =
      encodeNatList (gapDecode gs) ∧
    (∀ pc ∈ prepGapChunksFn (kC, gs),
      pc.headD 0 ≤ gs.foldl (· + ·) 0 ∧ pc.tail.length ≤ kC ∧
      ∀ q ∈ gapDecodeAux (pc.headD 0) pc.tail, q ∈ gapDecode gs) := by
  unfold prepGapChunksFn
  have h := listScanRev_prepChunks_spec 0 (chunkLinear kC gs)
  rw [chunkLinear_flatten hkC gs] at h
  have hGD : gapDecodeAux 0 gs = gapDecode gs := by cases gs <;> simp [gapDecode, gapDecodeAux]
  rw [hGD] at h
  have hEnc : (PrimeCounting.listScanRev (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1))
        0 (chunkLinear kC gs)).2.reverse.flatMap (fun pc => encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)) =
      encodeNatList ((PrimeCounting.listScanRev (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1))
        0 (chunkLinear kC gs)).2.reverse.flatMap (fun pc => gapDecodeAux (pc.headD 0) pc.tail)) := by
    unfold encodeNatList; rw [List.flatMap_assoc]
  refine ⟨h.2.1, h.2.2.1, by rw [hEnc, h.2.2.1], fun pc hpc => ?_⟩
  rcases h.2.2.2 pc hpc with ⟨hp, hmem⟩
  refine ⟨hp, chunkLinear_mem_length_le hkC gs pc.tail hmem, fun q hq => ?_⟩
  have hrev_eq := h.2.2.1
  rw [← hrev_eq, List.mem_flatMap]
  exact ⟨pc, List.mem_reverse.mpr hpc, hq⟩

/-- Bit-length bound on `listBitEnc natListEnc (prepGapChunksFn (kC, gs))`. -/
lemma prepGapChunksFn_enc_length_le {kC : ℕ} (hkC : 0 < kC) (gs : List ℕ) :
    (listBitEnc natListEnc (prepGapChunksFn (kC, gs))).length ≤
      6 * (natListEnc gs).length + 4 * (chunkLinear kC gs).length * ((natEnc (gs.foldl (· + ·) 0)).length + 4) + 2 := by
  have hStep : ∀ (prev : ℕ) (cs : List (List ℕ)),
      let res := PrimeCounting.listScanRev (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1)) prev cs
      (listBitEnc natListEnc res.2).length ≤
        2 * (listBitEnc natListEnc cs).length +
        4 * cs.length * ((natEnc (cs.flatten.foldl (· + ·) prev)).length + 4) := by
    intro prev cs
    induction cs generalizing prev with
    | nil => simp [PrimeCounting.listScanRev, listBitEnc]
    | cons c rest ih =>
      have hrec := ih (c.foldl (· + ·) prev)
      have hle_fold : ∀ (p : ℕ) (xs : List ℕ), p ≤ xs.foldl (· + ·) p := by
        intro p xs; induction xs generalizing p with
        | nil => exact le_rfl
        | cons y ys ih' => exact le_trans (Nat.le_add_right p y) (ih' (p + y))
      have hprev_le : (natEnc prev).length ≤ (natEnc (rest.flatten.foldl (· + ·) (c.foldl (· + ·) prev))).length :=
        natEnc_length_mono (le_trans (hle_fold prev c) (hle_fold _ rest.flatten))
      have hApp : ∀ (a b : List (List ℕ)), (listBitEnc natListEnc (a ++ b)).length =
          (listBitEnc natListEnc a).length + (listBitEnc natListEnc b).length := by
        intro a b; induction a with
        | nil => simp [listBitEnc]
        | cons x xs ih' => simp only [List.cons_append, listBitEnc, List.length_append, ih']; omega
      simp only [PrimeCounting.listScanRev, List.flatten_cons, List.foldl_append, List.length_cons] at hrec ⊢
      rw [hApp]
      have h1 : (listBitEnc natListEnc [prev :: c]).length =
          4 * (natEnc prev).length + 2 * (natListEnc c).length + 6 := by
        have hc_len : (natListEnc (prev :: c)).length = 2 * (natEnc prev).length + 2 + (natListEnc c).length := by
          simp only [natListEnc, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
        simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil, hc_len]
        omega
      have h2 : (listBitEnc natListEnc (c :: rest)).length =
          2 * (natListEnc c).length + 2 + (listBitEnc natListEnc rest).length := by
        simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      rw [h1, h2]
      have hmul : 4 * (rest.length + 1) * ((natEnc (rest.flatten.foldl (· + ·) (c.foldl (· + ·) prev))).length + 4) =
          4 * rest.length * ((natEnc (rest.flatten.foldl (· + ·) (c.foldl (· + ·) prev))).length + 4) +
          4 * ((natEnc (rest.flatten.foldl (· + ·) (c.foldl (· + ·) prev))).length + 4) := by ring
      omega
  have h1 := hStep 0 (chunkLinear kC gs)
  rw [chunkLinear_flatten hkC gs] at h1
  have h2 : (listBitEnc natListEnc (chunkLinear kC gs)).length ≤
      2 * (natListEnc gs).length + 2 * gs.length :=
    listBitEnc_chunkLinear_length_le natEnc kC gs
  have hgl : 2 * gs.length ≤ (natListEnc gs).length := by
    clear * -; induction gs with
    | nil => simp [natListEnc, listBitEnc]
    | cons a as ih => simp only [natListEnc, listBitEnc, List.length_append, List.length_cons] at ih ⊢; omega
  unfold prepGapChunksFn; dsimp only at h1 ⊢; omega

private noncomputable def prepGapFoldSumM :
    TM2Spec (pairBitEnc natEnc natListEnc) natEnc (fun s : ℕ × List ℕ => s.2.foldl (· + ·) s.1) :=
  tmListFoldl natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd

private noncomputable def prepGapSinglePairM :
    TM2Spec (pairBitEnc natEnc natListEnc) (pairBitEnc natListEnc (listBitEnc natListEnc))
      (fun s : ℕ × List ℕ => (s.1 :: s.2, ([] : List (List ℕ)))) :=
  TM2Spec.pair (tmListCons natEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) [])

private noncomputable def prepGapSingleM :
    TM2Spec (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) (fun s : ℕ × List ℕ => [s.1 :: s.2]) :=
  TM2Spec.comp prepGapSinglePairM (tmListCons natListEnc)

private noncomputable abbrev prepGapStepM :
    TM2Spec (pairBitEnc natEnc natListEnc) (pairBitEnc (listBitEnc natListEnc) natEnc)
      (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1)) :=
  TM2Spec.pair prepGapSingleM prepGapFoldSumM

/-- Linear-time gap-chunk preparation machine `tmPrepGapChunks` built purely from
`tmChunkLinear`, `tmListFoldl` (`tmNatAdd`), and `tmListScanStream`. -/
noncomputable def tmPrepGapChunks :
    TM2Spec (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) prepGapChunksFn :=
  let mScanIn : TM2Spec (pairBitEnc natEnc natListEnc) (pairBitEnc natEnc (listBitEnc natListEnc))
      (fun q => (0, chunkLinear q.1 q.2)) :=
    TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (tmChunkLinear natEnc)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)) (TM2Spec.snd natEnc (listBitEnc natListEnc))
  tmSpecCongr mRaw (fun _ => rfl)

theorem tmPrepGapChunks_bounds :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (kC : ℕ) (gs : List ℕ), 0 < kC →
      let W := (natEnc (gs.foldl (· + ·) 0)).length + (natEnc kC).length + 1
      let m := (chunkLinear kC gs).length
      tmPrepGapChunks.timeOf (kC, gs) ≤ C * ((gs.length + m + 1) * W + (natListEnc gs).length + 1) ∧
      tmPrepGapChunks.spaceOf (kC, gs) ≤ C * ((m + 1) * W + (natListEnc gs).length + 1) := by
  refine ⟨10 ^ 6, by decide, fun kC gs hkC => ?_⟩
  set tot := gs.foldl (· + ·) 0
  set W := (natEnc tot).length + (natEnc kC).length + 1
  set cs := chunkLinear kC gs
  set m := cs.length
  set Lgs := (natListEnc gs).length
  have hle_fold : ∀ (p : ℕ) (xs : List ℕ), p ≤ xs.foldl (· + ·) p := by
    intro p xs; induction xs generalizing p with
    | nil => exact le_rfl
    | cons y ys ih => exact le_trans (Nat.le_add_right p y) (ih (p + y))
  have hflat : cs.flatten = gs := chunkLinear_flatten hkC gs
  have hcs_enc : (listBitEnc natListEnc cs).length ≤ 4 * Lgs + 4 := by
    have h1 : (listBitEnc natListEnc cs).length ≤ 2 * (natListEnc gs).length + 2 * gs.length :=
      listBitEnc_chunkLinear_length_le natEnc kC gs
    have hgs_le : gs.length ≤ Lgs := by
      clear * -; induction gs with
      | nil => simp [Lgs, natListEnc, listBitEnc]
      | cons a as ih => simp only [Lgs, natListEnc, listBitEnc, List.length_append, List.length_cons] at ih ⊢; omega
    have hEq : (natListEnc gs).length = Lgs := rfl
    omega
  have hOut_enc : (listBitEnc natListEnc (prepGapChunksFn (kC, gs))).length ≤ 6 * Lgs + 4 * m * (W + 4) + 2 := by
    have h1 := prepGapChunksFn_enc_length_le hkC gs
    have hW1 : (natEnc tot).length + 4 ≤ W + 4 := by dsimp only [W, tot]; omega
    have hm := Nat.mul_le_mul_left (4 * m) hW1
    dsimp only [Lgs, m, cs, tot] at h1 hm ⊢; omega
  have hFold_bd : ∀ (prev : ℕ) (c : List ℕ), c.foldl (· + ·) prev ≤ tot →
      (tmListFoldl natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd).timeOf (prev, c) ≤
        5000 * c.length * W + 200 * (natListEnc c).length + 100 * W + 400 ∧
      (tmListFoldl natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd).spaceOf (prev, c) ≤
        500 * W + 20 * (natListEnc c).length + 200 := by
    intro prev c hctot
    have hprev_le : prev ≤ tot := le_trans (hle_fold prev c) hctot
    have hInv : ∀ (k : ℕ) (s a : ℕ) (hk : k < c.length),
        s = (c.take k).foldl (· + ·) prev → a = c[k] →
        tmNatAdd.timeOf (s, a) ≤ 40 * W + 20 ∧
        tmNatAdd.spaceOf (s, a) ≤ 10 * W + 10 ∧
        (natEnc s).length ≤ W ∧ (natEnc a).length ≤ W ∧ (natEnc (s + a)).length ≤ W := by
      intro k s a hk hs ha
      have htake : (c.take (k + 1)).foldl (· + ·) prev = s + a := by
        rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs, ← ha]
      have hsa_le : s + a ≤ tot := by
        have h1 : c = c.take (k + 1) ++ c.drop (k + 1) := (List.take_append_drop (k + 1) c).symm
        have h2 : c.foldl (· + ·) prev = (c.drop (k + 1)).foldl (· + ·) (s + a) := by
          conv_lhs => rw [h1, List.foldl_append, htake]
        exact le_trans (hle_fold (s + a) (c.drop (k + 1))) (h2 ▸ hctot)
      have hsW : (natEnc s).length ≤ W := le_trans (natEnc_length_mono (le_trans (Nat.le_add_right s a) hsa_le)) (by dsimp only [W]; omega)
      have haW : (natEnc a).length ≤ W := le_trans (natEnc_length_mono (le_trans (Nat.le_add_left a s) hsa_le)) (by dsimp only [W]; omega)
      have hsaW : (natEnc (s + a)).length ≤ W := le_trans (natEnc_length_mono hsa_le) (by dsimp only [W]; omega)
      have ht := tmNatAdd_timeOf_le (s, a); have hsp := tmNatAdd_spaceOf_le (s, a)
      dsimp only at ht hsp
      exact ⟨by omega, by omega, hsW, haW, hsaW⟩
    have ht : (tmListFoldl natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd).timeOf (prev, c) ≤
        8 * c.length * (40 * W + 20 + 40 * W + 80) + 200 * (natListEnc c).length + 100 * W + 400 :=
      tmListFoldl_timeOf_le natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd
        prev c (40 * W + 20) W (le_trans (natEnc_length_mono hprev_le) (by dsimp only [W]; omega))
        (fun k s a hk hs ha => let r := hInv k s a hk hs ha; ⟨r.1, r.2.2.1, r.2.2.2.2⟩)
    have hsp : (tmListFoldl natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd).spaceOf (prev, c) ≤
        (10 * W + 10) + 80 * W + 20 * W + 20 * (natListEnc c).length + 100 :=
      tmListFoldl_spaceOf_le natEnc natEnc (fun p : ℕ × ℕ => p.1 + p.2) tmNatAdd
        prev c (10 * W + 10) W W (le_trans (natEnc_length_mono hprev_le) (by dsimp only [W]; omega))
        (fun k s a hk hs ha => let r := hInv k s a hk hs ha; ⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩)
    have hW1 : 1 ≤ W := by dsimp only [W]; omega
    have hmul : 8 * c.length * (40 * W + 20 + 40 * W + 80) ≤ 5000 * c.length * W := by nlinarith
    exact ⟨by omega, by omega⟩
  have hStep_bd : ∀ (prev : ℕ) (c : List ℕ), c.foldl (· + ·) prev ≤ tot →
      prepGapStepM.timeOf (prev, c) ≤ 20000 * c.length * W + 2000 * (natListEnc c).length + 2000 * W + 4000 ∧
      prepGapStepM.spaceOf (prev, c) ≤ 2000 * W + 200 * (natListEnc c).length + 1000 := by
    intro prev c hctot
    have hprevW : (natEnc prev).length ≤ W := le_trans (natEnc_length_mono (le_trans (hle_fold prev c) hctot)) (by dsimp only [W]; omega)
    have hnextW : (natEnc (c.foldl (· + ·) prev)).length ≤ W := le_trans (natEnc_length_mono hctot) (by dsimp only [W]; omega)
    have hf := hFold_bd prev c hctot
    have hcons1_len : (natListEnc (prev :: c)).length = 2 * (natEnc prev).length + 2 + (natListEnc c).length := by
      simp only [natListEnc, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    have hlen_s : (listBitEnc natListEnc [prev :: c]).length = 4 * (natEnc prev).length + 2 * (natListEnc c).length + 6 := by
      simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil, hcons1_len]; omega
    have hnil_len : (listBitEnc natListEnc []).length = 0 := rfl
    have hPair_t : prepGapSinglePairM.timeOf (prev, c) ≤ 100 * W + 100 * (natListEnc c).length + 100 := by
      have h0 := tm2Spec_pair_timeOf (tmListCons natEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) []) (prev, c)
      have h1 : (tmListCons natEnc).timeOf (prev, c) ≤ 8 * (natEnc prev).length + 4 * (natListEnc c).length + 14 :=
        tmListCons_timeOf_le natEnc (prev, c)
      have hc := tm2Spec_const_timeOf (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) [] (prev, c)
      change (TM2Spec.pair (tmListCons natEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) [])).timeOf (prev, c) ≤ _
      have hnat : (listBitEnc natEnc (prev :: c)).length = (natListEnc (prev :: c)).length := rfl
      have hnatc : (listBitEnc natEnc c).length = (natListEnc c).length := rfl
      simp only [pairBitEnc_length, hnat, hnatc, hcons1_len, hnil_len] at h0 h1 hc
      clear * - h0 h1 hc hprevW; omega
    have hPair_s : prepGapSinglePairM.spaceOf (prev, c) ≤ 60 * W + 40 * (natListEnc c).length + 60 := by
      have h0 := tm2Spec_pair_spaceOf_le (tmListCons natEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) []) (prev, c)
      have h1 : (tmListCons natEnc).spaceOf (prev, c) ≤ 6 * (natEnc prev).length + 3 * (natListEnc c).length + 7 :=
        tmListCons_spaceOf_le natEnc (prev, c)
      have hc := tm2Spec_const_spaceOf (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) [] (prev, c)
      change (TM2Spec.pair (tmListCons natEnc) (TM2Spec.const (pairBitEnc natEnc natListEnc) (listBitEnc natListEnc) [])).spaceOf (prev, c) ≤ _
      have hnat : (listBitEnc natEnc (prev :: c)).length = (natListEnc (prev :: c)).length := rfl
      have hnatc : (listBitEnc natEnc c).length = (natListEnc c).length := rfl
      simp only [pairBitEnc_length, hnat, hnatc, hcons1_len, hnil_len] at h0 h1 hc
      clear * - h0 h1 hc hprevW; omega
    have hSingle_t : prepGapSingleM.timeOf (prev, c) ≤ 400 * W + 400 * (natListEnc c).length + 400 := by
      have h0 := tm2Spec_comp_timeOf prepGapSinglePairM (tmListCons natListEnc) (prev, c)
      have h2 : (tmListCons natListEnc).timeOf (prev :: c, []) ≤ 8 * (natListEnc (prev :: c)).length + 4 * (listBitEnc natListEnc []).length + 14 :=
        tmListCons_timeOf_le natListEnc (prev :: c, [])
      change (TM2Spec.comp prepGapSinglePairM (tmListCons natListEnc)).timeOf (prev, c) ≤ _
      simp only [pairBitEnc_length, hcons1_len, hlen_s, hnil_len] at h0 h2
      clear * - h0 h2 hPair_t hprevW; omega
    have hSingle_s : prepGapSingleM.spaceOf (prev, c) ≤ 200 * W + 100 * (natListEnc c).length + 200 := by
      have h0 := tm2Spec_comp_spaceOf_le prepGapSinglePairM (tmListCons natListEnc) (prev, c)
      have h2 : (tmListCons natListEnc).spaceOf (prev :: c, []) ≤ 6 * (natListEnc (prev :: c)).length + 3 * (listBitEnc natListEnc []).length + 7 :=
        tmListCons_spaceOf_le natListEnc (prev :: c, [])
      change (TM2Spec.comp prepGapSinglePairM (tmListCons natListEnc)).spaceOf (prev, c) ≤ _
      simp only [pairBitEnc_length, hcons1_len, hlen_s, hnil_len] at h0 h2
      clear * - h0 h2 hPair_s hprevW; omega
    have hpt := tm2Spec_pair_timeOf prepGapSingleM prepGapFoldSumM (prev, c)
    have hps := tm2Spec_pair_spaceOf_le prepGapSingleM prepGapFoldSumM (prev, c)
    simp only [pairBitEnc_length, hlen_s] at hpt hps
    have hft : prepGapFoldSumM.timeOf (prev, c) ≤ 5000 * (c.length * W) + 200 * (natListEnc c).length + 100 * W + 400 := by
      unfold prepGapFoldSumM; simpa only [mul_assoc] using hf.1
    have hfs : prepGapFoldSumM.spaceOf (prev, c) ≤ 500 * W + 20 * (natListEnc c).length + 200 := hf.2
    have hW1' : 1 ≤ W := by dsimp only [W]; omega
    have hStepT_eq : 20000 * c.length * W = 20000 * (c.length * W) := by ring
    exact ⟨by dsimp only [prepGapStepM]; rw [hStepT_eq]; clear * - hpt hSingle_t hft hprevW hnextW hW1'; omega,
           by dsimp only [prepGapStepM]; clear * - hps hSingle_s hfs hprevW hnextW hW1'; omega⟩
  have hScanLoop : ∀ (prev : ℕ) (rs : List (List ℕ)), rs.flatten.foldl (· + ·) prev ≤ tot →
      PrimeCounting.listScanTime natEnc natListEnc natListEnc (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1))
          prepGapStepM.timeOf prev rs ≤
        40000 * (rs.flatten.length * W) + 5000 * (listBitEnc natListEnc rs).length + 10000 * (rs.length * W) + 20000 * rs.length ∧
      PrimeCounting.listScanSpace natEnc natListEnc natListEnc (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1))
          prepGapStepM.spaceOf prev rs ≤
        4000 * W + 200 * (listBitEnc natListEnc rs).length + 1000 := by
    intro prev rs
    induction rs generalizing prev with
    | nil =>
      intro htot
      have hprevW : (natEnc prev).length ≤ W := le_trans (natEnc_length_mono htot) (by dsimp only [W]; omega)
      simp [PrimeCounting.listScanTime, PrimeCounting.listScanSpace]; omega
    | cons c rest ih =>
      intro htot
      simp only [List.flatten_cons, List.foldl_append] at htot
      have hc_tot : c.foldl (· + ·) prev ≤ tot := le_trans (hle_fold _ rest.flatten) htot
      have hprevW : (natEnc prev).length ≤ W := le_trans (natEnc_length_mono (le_trans (hle_fold prev c) hc_tot)) (by dsimp only [W]; omega)
      have hnextW : (natEnc (c.foldl (· + ·) prev)).length ≤ W := le_trans (natEnc_length_mono hc_tot) (by dsimp only [W]; omega)
      have hst := hStep_bd prev c hc_tot
      have hrec := ih (c.foldl (· + ·) prev) htot
      have hcons1_len : (natListEnc (prev :: c)).length = 2 * (natEnc prev).length + 2 + (natListEnc c).length := by
        simp only [natListEnc, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      have hlen_c : (listBitEnc natListEnc [prev :: c]).length = 4 * (natEnc prev).length + 2 * (natListEnc c).length + 6 := by
        simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil, hcons1_len]; omega
      have hlen_rs : (listBitEnc natListEnc (c :: rest)).length = 2 * (natListEnc c).length + 2 + (listBitEnc natListEnc rest).length := by
        simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
      simp only [PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.flatten_cons, List.length_append, List.length_cons, hlen_c, hlen_rs]
      have hmul1 : 40000 * ((c.length + rest.flatten.length) * W) = 40000 * (c.length * W) + 40000 * (rest.flatten.length * W) := by ring
      have hmul2 : 10000 * ((rest.length + 1) * W) = 10000 * (rest.length * W) + 10000 * W := by ring
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      have hst1 : prepGapStepM.timeOf (prev, c) ≤ 20000 * (c.length * W) + 2000 * (natListEnc c).length + 2000 * W + 4000 := by
        simpa only [mul_assoc] using hst.1
      have hst2 := hst.2; have hrec1 := hrec.1; have hrec2 := hrec.2
      refine ⟨by clear * - hst1 hrec1 hprevW hnextW hmul1 hmul2 hW1; omega,
              max_le (max_le (by clear * - hst2; omega) (by clear * - hprevW hnextW hW1; omega)) (by clear * - hrec2; omega)⟩
  have hSL := hScanLoop 0 cs (by rw [hflat])
  rw [hflat] at hSL
  have hRes_eq : PrimeCounting.listScanRev (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1)) 0 cs =
      (tot, prepGapChunksFn (kC, gs)) := by
    have h := listScanRev_prepChunks_spec 0 cs
    rw [hflat] at h
    exact Prod.ext h.1 rfl
  have hChunk_t : (tmChunkLinear natEnc).timeOf (kC, gs) ≤ 8 * Lgs + gs.length * (10 * W + 38) + 8 * W + 27 := by
    have h0 : (tmChunkLinear natEnc).timeOf (kC, gs) ≤
        8 * Lgs + gs.length * (10 * (natEnc kC).length + 38) + 8 * (natEnc kC).length + 27 :=
      tmChunkLinear_timeOf_le natEnc kC gs
    have h1 : (natEnc kC).length ≤ W := by dsimp only [W]; omega
    have hm := Nat.mul_le_mul_left gs.length (show 10 * (natEnc kC).length + 38 ≤ 10 * W + 38 by omega)
    omega
  have hChunk_s : (tmChunkLinear natEnc).spaceOf (kC, gs) ≤ 6 * Lgs + 4 * gs.length + 6 * W + 14 := by
    have h0 : (tmChunkLinear natEnc).spaceOf (kC, gs) ≤
        6 * Lgs + 4 * gs.length + 6 * (natEnc kC).length + 14 :=
      tmChunkLinear_spaceOf_le natEnc kC gs
    have h1 : (natEnc kC).length ≤ W := by dsimp only [W]; omega
    omega
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hgs_le_Lgs : gs.length ≤ Lgs := by
    clear * -; induction gs with
    | nil => simp [Lgs, natListEnc, listBitEnc]
    | cons a as ih => simp only [Lgs, natListEnc, listBitEnc, List.length_append, List.length_cons] at ih ⊢; omega
  have hm_le_Lgs : m ≤ Lgs + 1 := by
    have := chunkLinear_length_le_div_succ hkC gs; have := Nat.div_le_self gs.length kC; dsimp only [m, cs]; omega
  have h0len : (natEnc 0).length = 0 := rfl
  have htotW : (natEnc tot).length ≤ W := by dsimp only [W]; omega
  have hkCW : (natEnc kC).length ≤ W := by dsimp only [W]; omega
  have hmulT : 10 ^ 6 * ((gs.length + m + 1) * W + Lgs + 1) =
      10 ^ 6 * (gs.length * W) + 10 ^ 6 * (m * W) + 10 ^ 6 * W + 10 ^ 6 * Lgs + 10 ^ 6 := by ring
  have hmulS : 10 ^ 6 * ((m + 1) * W + Lgs + 1) =
      10 ^ 6 * (m * W) + 10 ^ 6 * W + 10 ^ 6 * Lgs + 10 ^ 6 := by ring
  have h4mW : 4 * m * (W + 4) ≤ 20 * (m * W) := by clear * - hW1; nlinarith
  have hm_le_mW : m ≤ m * W := Nat.le_mul_of_pos_right m hW1
  have hgs38 : gs.length * (10 * W + 38) ≤ 48 * (gs.length * W) := by clear * - hW1; nlinarith
  have hLgs_eq : (natListEnc gs).length = Lgs := rfl
  have hm_eq : cs.length = m := rfl
  let mScanIn : TM2Spec (pairBitEnc natEnc natListEnc) (pairBitEnc natEnc (listBitEnc natListEnc))
      (fun q => (0, chunkLinear q.1 q.2)) :=
    TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (tmChunkLinear natEnc)
  have hcs_eq : chunkLinear kC gs = cs := rfl
  have hcs_e' : (listBitEnc (listBitEnc natEnc) cs).length ≤ 4 * Lgs + 4 := hcs_enc
  have hOut_e' : (listBitEnc (listBitEnc natEnc) (prepGapChunksFn (kC, gs))).length ≤ 6 * Lgs + 4 * m * (W + 4) + 2 := hOut_enc
  have hScanIn_t : mScanIn.timeOf (kC, gs) ≤ 100 * (gs.length * W) + 100 * Lgs + 100 * W + 200 := by
    have h3 := tm2Spec_pair_timeOf (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (tmChunkLinear natEnc) (kC, gs)
    have h4 := tm2Spec_const_timeOf (pairBitEnc natEnc natListEnc) natEnc 0 (kC, gs)
    change (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (tmChunkLinear natEnc)).timeOf (kC, gs) ≤ _
    rw [h3, h4, hcs_eq, pairBitEnc_length]; dsimp only
    rw [h0len, hLgs_eq]
    clear * - hChunk_t hcs_e' hgs38 hkCW hW1; omega
  have hScanIn_s : mScanIn.spaceOf (kC, gs) ≤ 40 * Lgs + 40 * W + 100 := by
    have h3 := tm2Spec_pair_spaceOf_le (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (tmChunkLinear natEnc) (kC, gs)
    have h4 := tm2Spec_const_spaceOf (pairBitEnc natEnc natListEnc) natEnc 0 (kC, gs)
    change (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc natListEnc) natEnc 0) (tmChunkLinear natEnc)).spaceOf (kC, gs) ≤ _
    refine le_trans h3 ?_
    rw [h4, hcs_eq, pairBitEnc_length]; dsimp only
    rw [h0len, hLgs_eq]
    clear * - hChunk_s hcs_e' hgs_le_Lgs hkCW hW1; omega
  have hScanSt_t : (tmListScanStream prepGapStepM).timeOf (0, cs) ≤
      40000 * (gs.length * W) + 30000 * (m * W) + 25000 * Lgs + 100 * W + 25000 := by
    have hScanT := tmListScanStream_timeOf_le prepGapStepM (0, cs)
    dsimp only at hScanT; rw [hRes_eq] at hScanT; dsimp only at hScanT
    have hSL1 : PrimeCounting.listScanTime natEnc natListEnc natListEnc
        (fun s : ℕ × List ℕ => ([s.1 :: s.2], s.2.foldl (· + ·) s.1)) prepGapStepM.timeOf 0 cs ≤
        40000 * (gs.length * W) + 5000 * (listBitEnc natListEnc cs).length + 10000 * (m * W) + 20000 * m := by
      simpa only [hm_eq] using hSL.1
    refine le_trans hScanT ?_
    rw [h0len]
    have hcs_e : (listBitEnc natListEnc cs).length ≤ 4 * Lgs + 4 := hcs_enc
    clear * - hSL1 hcs_e htotW hm_le_mW hW1; omega
  have hScanSt_s : (tmListScanStream prepGapStepM).spaceOf (0, cs) ≤
      20 * (m * W) + 1000 * Lgs + 5000 * W + 2000 := by
    have h6 := tmListScanStream_spaceOf_le prepGapStepM (0, cs)
    dsimp only at h6; rw [hRes_eq] at h6; dsimp only at h6
    have hSL2 := hSL.2
    refine le_trans h6 ?_
    rw [h0len]
    have hcs_e : (listBitEnc natListEnc cs).length ≤ 4 * Lgs + 4 := hcs_enc
    have hOut_e : (listBitEnc natListEnc (prepGapChunksFn (kC, gs))).length ≤ 6 * Lgs + 4 * m * (W + 4) + 2 := hOut_enc
    clear * - hSL2 hcs_e hOut_e htotW h4mW hW1; omega
  have hMid_t : (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)).timeOf (kC, gs) ≤
      100000 * (gs.length * W) + 80000 * (m * W) + 60000 * Lgs + 500 * W + 60000 := by
    have h2 := tm2Spec_comp_timeOf mScanIn (tmListScanStream prepGapStepM) (kC, gs)
    dsimp only [mScanIn] at h2; rw [hcs_eq, hRes_eq] at h2
    refine le_trans (le_of_eq h2) ?_
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only
    rw [h0len, hLgs_eq]
    dsimp only [mScanIn, natListEnc, natEnc] at hScanIn_t hScanSt_t hcs_e' hOut_e' htotW hkCW ⊢
    clear * - hScanIn_t hScanSt_t hcs_e' hOut_e' htotW hkCW h4mW hW1; omega
  have hMid_s : (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)).spaceOf (kC, gs) ≤
      100 * (m * W) + 1200 * Lgs + 6000 * W + 3000 := by
    have h2 := tm2Spec_comp_spaceOf_le mScanIn (tmListScanStream prepGapStepM) (kC, gs)
    dsimp only [mScanIn] at h2; rw [hcs_eq, hRes_eq] at h2
    refine le_trans h2 ?_
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only
    rw [h0len, hLgs_eq]
    dsimp only [mScanIn, natListEnc, natEnc] at hScanIn_s hScanSt_s hcs_e' hOut_e' htotW hkCW ⊢
    clear * - hScanIn_s hScanSt_s hcs_e' hOut_e' htotW hkCW h4mW hW1; omega
  refine ⟨?_, ?_⟩
  · have h1 := tm2Spec_comp_timeOf (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)) (TM2Spec.snd natEnc (listBitEnc natListEnc)) (kC, gs)
    have h5 := tm2Spec_snd_timeOf natEnc (listBitEnc natListEnc) (tot, prepGapChunksFn (kC, gs))
    change (TM2Spec.comp (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)) (TM2Spec.snd natEnc (listBitEnc natListEnc))).timeOf (kC, gs) ≤ _
    dsimp only [mScanIn] at h1; rw [hcs_eq, hRes_eq] at h1
    refine le_trans (le_of_eq h1) ?_
    rw [h5, pairBitEnc_length, pairBitEnc_length]; dsimp only
    rw [hLgs_eq, hmulT]
    dsimp only [mScanIn, natListEnc, natEnc] at hMid_t hOut_e' htotW hkCW ⊢
    clear * - hMid_t hOut_e' htotW hkCW h4mW hW1; omega
  · have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)) (TM2Spec.snd natEnc (listBitEnc natListEnc)) (kC, gs)
    have h5 := tm2Spec_snd_spaceOf natEnc (listBitEnc natListEnc) (tot, prepGapChunksFn (kC, gs))
    change (TM2Spec.comp (TM2Spec.comp mScanIn (tmListScanStream prepGapStepM)) (TM2Spec.snd natEnc (listBitEnc natListEnc))).spaceOf (kC, gs) ≤ _
    dsimp only [mScanIn] at h1; rw [hcs_eq, hRes_eq] at h1
    refine le_trans h1 ?_
    rw [h5, pairBitEnc_length, pairBitEnc_length]; dsimp only
    rw [hLgs_eq, hmulS]
    dsimp only [mScanIn, natListEnc, natEnc] at hMid_s hOut_e' htotW hkCW ⊢
    clear * - hMid_s hOut_e' htotW hkCW h4mW hW1; omega

attribute [irreducible] tmPrepGapChunks

/-! ## Section 3: Theorem 1 Streaming State, `tmThm1Init M`, `tmThm1StepPlan M`, `tmThm1StreamStep M` -/

/-- Streaming state `((N, (kChunk, nextSeg)), (ctx, pendingChunksRev))` for Theorem 1.
Each entry in `pendingChunksRev` is `prev :: ch`, so `natListEnc [] = []` enables `tmListHeadD`/`tmListTail`! -/
abbrev Thm1StreamState := (ℕ × (ℕ × ℕ)) × (RecCtx × List (List ℕ))

abbrev thm1StreamStEnc : Thm1StreamState → List Bool :=
  pairBitEnc (pairBitEnc natEnc nat2Enc) (pairBitEnc recCtxEnc (listBitEnc natListEnc))

/-- Dummy constant `RecCtx` for the small-input branch `N < thm1ThresholdN0`. -/
noncomputable def thm1DummyCtx : RecCtx :=
  ((computeSieveParams 0, []), ([], []))

/-- Pure streaming initialization function. -/
noncomputable def thm1StreamInit (N : ℕ) : Thm1StreamState :=
  if thm1ThresholdN0 ≤ N then
    let p := computeSieveParams N
    ((N, (thm1ChunkSize p, p.K)), (thm1CtxFor N, []))
  else
    ((N, (1, 0)), (thm1DummyCtx, [0 :: primeGapsUpTo N]))

/-- Pure conversion between `primeGapsUpTo (2 * L0 - 1)` and `(thm2OddPrimeState (2 * L0)).2` for `4 ≤ 2 * L0`. -/
lemma primeGapsUpTo_eq_base_and_oddState {L0 : ℕ} (h4 : 4 ≤ 2 * L0) :
    3 :: (primeGapsUpTo (2 * L0 - 1)).tail.tail = (thm2OddPrimeState (2 * L0)).2 ∧
    2 :: 1 :: (thm2OddPrimeState (2 * L0)).2.tail = primeGapsUpTo (2 * L0 - 1) := by
  have hps_eq : Model.primesUpTo (2 * L0 - 1) = 2 :: thm2OddPrimesBelow (2 * L0) := by
    have hpw1 : (Model.primesUpTo (2 * L0 - 1)).Pairwise (· < ·) := by
      unfold Model.primesUpTo; exact List.pairwise_lt_range.filter _
    have hpw2 : (2 :: thm2OddPrimesBelow (2 * L0)).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      exact ⟨fun q hq => by have := thm2OddPrimesBelow_mem_iff.mp hq; omega, thm2OddPrimesBelow_pairwise_lt _⟩
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) hpw1 hpw2 fun q => ?_
    rw [Model.mem_primesUpTo, List.mem_cons, thm2OddPrimesBelow_mem_iff]
    constructor
    · rintro ⟨hqle, hqp⟩
      by_cases hq2 : q = 2
      · exact Or.inl hq2
      · exact Or.inr ⟨hqp, by have := hqp.two_le; omega, by omega⟩
    · rintro (rfl | ⟨hqp, _, hqlt⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, hqp⟩
  have h3 : 3 ∈ thm2OddPrimesBelow (2 * L0) := thm2OddPrimesBelow_mem_iff.mpr ⟨Nat.prime_three, le_rfl, by omega⟩
  cases hodd : thm2OddPrimesBelow (2 * L0) with
  | nil => rw [hodd] at h3; simp at h3
  | cons p0 rest =>
    have hp0_eq : p0 = 3 := by
      have hpw := thm2OddPrimesBelow_pairwise_lt (2 * L0)
      rw [hodd, List.pairwise_cons] at hpw
      have hp0_mem : p0 ∈ thm2OddPrimesBelow (2 * L0) := by rw [hodd]; exact List.mem_cons_self
      have hp0_ge3 : 3 ≤ p0 := (thm2OddPrimesBelow_mem_iff.mp hp0_mem).2.1
      rw [hodd, List.mem_cons] at h3
      rcases h3 with h3eq | h3rest
      · omega
      · have := hpw.1 3 h3rest; omega
    subst hp0_eq
    have hpg : primeGapsUpTo (2 * L0 - 1) = 2 :: 1 :: gapEncodeAux 3 rest := by
      unfold primeGapsUpTo
      rw [hps_eq, hodd]; simp [gapEncodeAux]
    have hst : (thm2OddPrimeState (2 * L0)).2 = 3 :: gapEncodeAux 3 rest := by
      unfold thm2OddPrimeState; rw [hodd]; rfl
    rw [hpg, hst]; exact ⟨rfl, rfl⟩

private noncomputable def tmThm1BaseOdd (M : MulSpec) :
    TM2Spec natEnc natListEnc (fun N => 3 :: (primeGapsUpTo (2 * (computeSieveParams N).L0 - 1)).tail.tail) :=
  let mL0 : TM2Spec natEnc natEnc (fun N => (computeSieveParams N).L0) := TM2Spec.comp (tmComputeSieveParams M) tmSpL0
  let m2L0m1 : TM2Spec natEnc natEnc (fun N => 2 * (computeSieveParams N).L0 - 1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd)
      (TM2Spec.const natEnc natEnc 1)) tmNatSub) (fun N => by dsimp only; omega)
  let mBaseFull : TM2Spec natEnc natListEnc (fun N => primeGapsUpTo (2 * (computeSieveParams N).L0 - 1)) :=
    TM2Spec.comp m2L0m1 (tmTheorem2Gaps M)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 3)
    (TM2Spec.comp (TM2Spec.comp mBaseFull (tmListTail natEnc 0 rfl)) (tmListTail natEnc 0 rfl))) (tmListCons natEnc)) (fun _ => rfl)

private noncomputable def tmThm1Test :
    TM2Spec natEnc boolBitEnc (fun N => decide (thm1ThresholdN0 ≤ N)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc thm1ThresholdN0) (TM2Spec.id natEnc)) tmNatLe

private noncomputable def tmThm1Fast (M : MulSpec) :
    TM2Spec natEnc thm1StreamStEnc
      (fun N =>
        let p := computeSieveParams N
        let n' := thm1NPrime p; let T := thm1BatchT p
        ((N, (thm1ChunkSize p, p.K)),
          (((p, genHigherPowerTriples n'),
            (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)),
           ([] : List (List ℕ))))) :=
  let mP : TM2Spec natEnc paramsEnc computeSieveParams := tmComputeSieveParams M
  let mDer : TM2Spec natEnc (pairBitEnc nat2Enc nat2Enc) (fun N => thm1InitDerivedFn (computeSieveParams N)) :=
    TM2Spec.comp mP (tmThm1InitDerived M)
  let mNPrime : TM2Spec natEnc natEnc (fun N => thm1NPrime (computeSieveParams N)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
  let mBatchT : TM2Spec natEnc natEnc (fun N => thm1BatchT (computeSieveParams N)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
  let mChunk : TM2Spec natEnc natEnc (fun N => thm1ChunkSize (computeSieveParams N)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.comp mDer (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
  let mK : TM2Spec natEnc natEnc (fun N => (computeSieveParams N).K) := TM2Spec.comp mP tmSpK
  let mW2 : TM2Spec natEnc natEnc (fun N => (computeSieveParams N).W2) := TM2Spec.comp mP tmSpW2
  let mBaseOdd := tmThm1BaseOdd M
  let mHp : TM2Spec natEnc natListEnc (fun N => genHigherPowerTriples (thm1NPrime (computeSieveParams N))) :=
    TM2Spec.comp mNPrime (tmGenHigherPowerTriples M)
  let mPi : TM2Spec natEnc natListEnc (fun N =>
      batchPrimeCountsRun (thm1NPrime (computeSieveParams N)) (computeSieveParams N).W2 (thm1BatchT (computeSieveParams N))) :=
    TM2Spec.comp (TM2Spec.pair mNPrime (TM2Spec.pair mW2 mBatchT)) (tmBatchPrimeCount M)
  let mCtxFast : TM2Spec natEnc recCtxEnc (fun N =>
      ((computeSieveParams N, genHigherPowerTriples (thm1NPrime (computeSieveParams N))),
       (batchPrimeCountsRun (thm1NPrime (computeSieveParams N)) (computeSieveParams N).W2 (thm1BatchT (computeSieveParams N)),
        3 :: (primeGapsUpTo (2 * (computeSieveParams N).L0 - 1)).tail.tail))) :=
    TM2Spec.pair (TM2Spec.pair mP mHp) (TM2Spec.pair mPi mBaseOdd)
  TM2Spec.pair (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.pair mChunk mK))
    (TM2Spec.pair mCtxFast (TM2Spec.const natEnc (listBitEnc natListEnc) []))

private noncomputable def tmThm1Small :
    TM2Spec natEnc thm1StreamStEnc
      (fun N => ((N, (1, 0)), (thm1DummyCtx, [0 :: primeGapsUpTo N]))) :=
  let mSmallElem : TM2Spec natEnc natListEnc (fun N => 0 :: primeGapsUpTo N) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc 0) tmThm2Fallback) (tmListCons natEnc)) (fun _ => rfl)
  let mSmallPend : TM2Spec natEnc (listBitEnc natListEnc) (fun N => [0 :: primeGapsUpTo N]) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair mSmallElem (TM2Spec.const natEnc (listBitEnc natListEnc) [])) (tmListCons natListEnc)) (fun _ => rfl)
  TM2Spec.pair (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc nat2Enc (1, 0)))
    (TM2Spec.pair (TM2Spec.const natEnc recCtxEnc thm1DummyCtx) mSmallPend)

/-- Streaming initialization machine `tmThm1Init M : N ↦ thm1StreamInit N`. -/
noncomputable def tmThm1Init (M : MulSpec) :
    TM2Spec encodingNatBool.encode thm1StreamStEnc thm1StreamInit :=
  tmSpecCongr (TM2Spec.cond tmThm1Test (tmThm1Fast M) tmThm1Small) (fun N => by
    dsimp only [thm1StreamInit]
    by_cases hN : thm1ThresholdN0 ≤ N
    · simp only [hN, decide_true, ↓reduceIte]
      have h4 : 4 ≤ 2 * (computeSieveParams N).L0 :=
        ((thm1FastGuard_eq_true_iff N (computeSieveParams N)).mp (thm1ThresholdN0_spec hN).2.2.2.2.1).2.2.2.2.1
      have hPb := (primeGapsUpTo_eq_base_and_oddState h4).1
      dsimp only [thm1CtxFor]
      rw [hPb]
    · simp only [hN, decide_false, Bool.false_eq_true, ↓reduceIte])

/-- Helper: uniform time/space bound for `TM2Spec.comp` from component bounds. -/
private lemma m_comp_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (m1 : TM2Spec ea eb f) (m2 : TM2Spec eb ec g) (x : α)
    {t1 s1 t2 s2 la lb lc : ℕ}
    (ht1 : m1.timeOf x ≤ t1) (hs1 : m1.spaceOf x ≤ s1)
    (ht2 : m2.timeOf (f x) ≤ t2) (hs2 : m2.spaceOf (f x) ≤ s2)
    (hla : (ea x).length ≤ la) (hlb : (eb (f x)).length ≤ lb) (hlc : (ec (g (f x))).length ≤ lc) :
    (TM2Spec.comp m1 m2).timeOf x ≤ 2 * t1 + 2 * t2 + 4 * la + 4 * lb + 4 * lc + 18 ∧
    (TM2Spec.comp m1 m2).spaceOf x ≤ s1 + s2 + 2 * la + lb + 2 * lc + 5 := by
  have hct := tm2Spec_comp_timeOf m1 m2 x
  have hcs := tm2Spec_comp_spaceOf_le m1 m2 x
  exact ⟨by clear * - hct ht1 ht2 hla hlb hlc; omega,
         by clear * - hcs hs1 hs2 hla hlb hlc; omega⟩

/-- Helper: uniform time/space bound for `TM2Spec.pair` from component bounds. -/
private lemma m_pair_ts {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (m1 : TM2Spec ea eb f) (m2 : TM2Spec ea ec g) (x : α)
    {t1 s1 t2 s2 la lb lc : ℕ}
    (ht1 : m1.timeOf x ≤ t1) (hs1 : m1.spaceOf x ≤ s1)
    (ht2 : m2.timeOf x ≤ t2) (hs2 : m2.spaceOf x ≤ s2)
    (hla : (ea x).length ≤ la) (hlb : (eb (f x)).length ≤ lb) (hlc : (ec (g x)).length ≤ lc) :
    (TM2Spec.pair m1 m2).timeOf x ≤ 2 * t1 + 2 * t2 + 6 * la + 8 * lb + 6 * lc + 28 ∧
    (TM2Spec.pair m1 m2).spaceOf x ≤ s1 + s2 + 3 * la + 3 * lb + 2 * lc + 12 := by
  have hpt := tm2Spec_pair_timeOf m1 m2 x
  have hps := tm2Spec_pair_spaceOf_le m1 m2 x
  exact ⟨by clear * - hpt ht1 ht2 hla hlb hlc; omega,
         by clear * - hps hs1 hs2 hla hlb hlc; omega⟩

/-- Helper: uniform time/space bound for `TM2Spec.cond` from component bounds. -/
private lemma m_cond_ts {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {t e : α → β}
    (mc : TM2Spec ea boolBitEnc c) (mt : TM2Spec ea eb t) (me : TM2Spec ea eb e) (x : α)
    {tc sc tb sb la lb : ℕ}
    (htc : mc.timeOf x ≤ tc) (hsc : mc.spaceOf x ≤ sc)
    (htb : (if c x then mt.timeOf x else me.timeOf x) ≤ tb)
    (hsb : (if c x then mt.spaceOf x else me.spaceOf x) ≤ sb)
    (hla : (ea x).length ≤ la) (hlb : (eb (if c x then t x else e x)).length ≤ lb) :
    (TM2Spec.cond mc mt me).timeOf x ≤ 2 * tc + 2 * tb + 8 * la + 6 * lb + 30 ∧
    (TM2Spec.cond mc mt me).spaceOf x ≤ sc + sb + 4 * la + 3 * lb + 14 := by
  have hct := tm2Spec_cond_timeOf mc mt me x
  have hcs := tm2Spec_cond_spaceOf_le mc mt me x
  exact ⟨by clear * - hct htc htb hla hlb; omega,
         by clear * - hcs hsc hsb hla hlb; omega⟩

/-- Isolated deterministic cost bound for `tmThm1BaseOdd M`. -/
private lemma tmThm1BaseOdd_bounds (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ),
      let p := computeSieveParams N
      let base := (tmComputeSieveParams M).timeOf N + (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) +
        (paramsEnc p).length + (natEnc N).length + (natEnc p.L0).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length +
        (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length + 1
      let spBase := (tmComputeSieveParams M).spaceOf N + (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) +
        (paramsEnc p).length + (natEnc N).length + (natEnc p.L0).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length +
        (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length + 1
      (tmThm1BaseOdd M).timeOf N ≤ C * base ∧ (tmThm1BaseOdd M).spaceOf N ≤ C * spBase := by
  obtain ⟨Cl, hCl⟩ := isLinM_tmSpL0
  obtain ⟨Ct, hCt⟩ := isLin_tmListTail natEnc 0 rfl
  refine ⟨4096 * Cl + 128 * Ct + 200000, by omega, fun N => ?_⟩
  set p := computeSieveParams N
  set base := (tmComputeSieveParams M).timeOf N + (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) +
    (paramsEnc p).length + (natEnc N).length + (natEnc p.L0).length +
    (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length +
    (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length + 1
  set spBase := (tmComputeSieveParams M).spaceOf N + (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) +
    (paramsEnc p).length + (natEnc N).length + (natEnc p.L0).length +
    (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length +
    (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length + 1
  have h1_b : 1 ≤ base := by dsimp only [base]; omega
  have h1_s : 1 ≤ spBase := by dsimp only [spBase]; omega
  have hN_b : (natEnc N).length ≤ base := by dsimp only [base]; omega
  have hN_s : (natEnc N).length ≤ spBase := by dsimp only [spBase]; omega
  have h2L0_add : (natEnc (p.L0 + p.L0)).length ≤ (natEnc p.L0).length + 1 := by
    simpa only [max_self] using natEnc_length_add_le p.L0 p.L0
  have h2L0_len : (natEnc (2 * p.L0 - 1)).length ≤ (natEnc p.L0).length + 2 := by
    have h2 := natEnc_length_sub_le (p.L0 + p.L0) 1
    have : 2 * p.L0 - 1 = p.L0 + p.L0 - 1 := by omega
    rw [this]; omega
  have hTail_le : ∀ xs : List ℕ, (natListEnc xs.tail).length ≤ (natListEnc xs).length := fun xs => by
    cases xs with
    | nil => rfl
    | cons x r =>
      change (listBitEnc natEnc r).length ≤ (listBitEnc natEnc (x :: r)).length
      simp only [listBitEnc, List.length_append]; omega
  have hTail1 : (natListEnc (primeGapsUpTo (2 * p.L0 - 1)).tail).length ≤ (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length :=
    hTail_le _
  have hTail2 : (natListEnc (primeGapsUpTo (2 * p.L0 - 1)).tail.tail).length ≤ (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length :=
    le_trans (hTail_le _) hTail1
  let mL0 : TM2Spec natEnc natEnc (fun N => (computeSieveParams N).L0) := TM2Spec.comp (tmComputeSieveParams M) tmSpL0
  let m2L0m1 : TM2Spec natEnc natEnc (fun N => 2 * (computeSieveParams N).L0 - 1) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd)
      (TM2Spec.const natEnc natEnc 1)) tmNatSub) (fun N => by dsimp only; omega)
  let mBaseFull : TM2Spec natEnc natListEnc (fun N => primeGapsUpTo (2 * (computeSieveParams N).L0 - 1)) :=
    TM2Spec.comp m2L0m1 (tmTheorem2Gaps M)
  have hL0_ts : mL0.timeOf N ≤ (2 * Cl + 40) * base ∧ mL0.spaceOf N ≤ (Cl + 15) * spBase := by
    have hl := hCl p trivial; dsimp only at hl
    have hpb : (paramsEnc p).length + 1 ≤ base := by dsimp only [base]; omega
    have hps : (paramsEnc p).length + 1 ≤ spBase := by dsimp only [spBase]; omega
    have h1 := m_comp_ts (tmComputeSieveParams M) tmSpL0 N (show (tmComputeSieveParams M).timeOf N ≤ base by dsimp only [base]; omega)
      (show (tmComputeSieveParams M).spaceOf N ≤ spBase by dsimp only [spBase]; omega)
      (le_trans hl.1 (Nat.mul_le_mul_left Cl hpb)) (le_trans hl.2.1 (Nat.mul_le_mul_left Cl hps))
      hN_b (Nat.le_of_succ_le hpb) (show (natEnc p.L0).length ≤ base by dsimp only [base]; omega)
    have h1s := m_comp_ts (tmComputeSieveParams M) tmSpL0 N (show (tmComputeSieveParams M).timeOf N ≤ base by dsimp only [base]; omega)
      (show (tmComputeSieveParams M).spaceOf N ≤ spBase by dsimp only [spBase]; omega)
      (le_trans hl.1 (Nat.mul_le_mul_left Cl hpb)) (le_trans hl.2.1 (Nat.mul_le_mul_left Cl hps))
      hN_s (Nat.le_of_succ_le hps) (show (natEnc p.L0).length ≤ spBase by dsimp only [spBase]; omega)
    have hm1 : (2 * Cl + 40) * base = 2 * (Cl * base) + 40 * base := by ring
    have hm2 : (Cl + 15) * spBase = Cl * spBase + 15 * spBase := by ring
    exact ⟨by dsimp only [mL0]; clear * - h1 h1_b hm1; omega, by dsimp only [mL0]; clear * - h1s h1_s hm2; omega⟩
  have h2L0_ts : m2L0m1.timeOf N ≤ (64 * Cl + 3000) * base ∧ m2L0m1.spaceOf N ≤ (4 * Cl + 300) * spBase := by
    have hp1 := m_pair_ts mL0 mL0 N hL0_ts.1 hL0_ts.2 hL0_ts.1 hL0_ts.2 hN_b
      (show (natEnc p.L0).length ≤ base by dsimp only [base]; omega) (show (natEnc p.L0).length ≤ base by dsimp only [base]; omega)
    have hp1s := m_pair_ts mL0 mL0 N hL0_ts.1 hL0_ts.2 hL0_ts.1 hL0_ts.2 hN_s
      (show (natEnc p.L0).length ≤ spBase by dsimp only [spBase]; omega) (show (natEnc p.L0).length ≤ spBase by dsimp only [spBase]; omega)
    have hadd_t : tmNatAdd.timeOf (p.L0, p.L0) ≤ 80 * base := by
      have h := tmNatAdd_timeOf_le (p.L0, p.L0); dsimp only [base] at *; omega
    have hadd_s : tmNatAdd.spaceOf (p.L0, p.L0) ≤ 20 * spBase := by
      have h := tmNatAdd_spaceOf_le (p.L0, p.L0); dsimp only [spBase] at *; omega
    have h1 := m_comp_ts (TM2Spec.pair mL0 mL0) tmNatAdd N hp1.1 hp1s.2 hadd_t hadd_s
      hN_b (show (pairBitEnc natEnc natEnc (p.L0, p.L0)).length ≤ 6 * base by simp only [pairBitEnc_length]; dsimp only [base]; omega)
      (le_trans h2L0_add (show (natEnc p.L0).length + 1 ≤ 2 * base by dsimp only [base]; omega))
    have h1s := m_comp_ts (TM2Spec.pair mL0 mL0) tmNatAdd N hp1.1 hp1s.2 hadd_t hadd_s
      hN_s (show (pairBitEnc natEnc natEnc (p.L0, p.L0)).length ≤ 6 * spBase by simp only [pairBitEnc_length]; dsimp only [spBase]; omega)
      (le_trans h2L0_add (show (natEnc p.L0).length + 1 ≤ 2 * spBase by dsimp only [spBase]; omega))
    have hc1_t : (TM2Spec.const natEnc natEnc 1).timeOf N ≤ 6 * base := by
      rw [tm2Spec_const_timeOf]; have : (natEnc 1).length = 1 := rfl; omega
    have hc1_s : (TM2Spec.const natEnc natEnc 1).spaceOf N ≤ 4 * spBase := by
      rw [tm2Spec_const_spaceOf]; have : (natEnc 1).length = 1 := rfl; omega
    have hp2 := m_pair_ts (TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd) (TM2Spec.const natEnc natEnc 1) N
      h1.1 h1s.2 hc1_t hc1_s hN_b (le_trans h2L0_add (show (natEnc p.L0).length + 1 ≤ 2 * base by dsimp only [base]; omega))
      (show (natEnc 1).length ≤ 2 * base by have : (natEnc 1).length = 1 := rfl; omega)
    have hp2s := m_pair_ts (TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd) (TM2Spec.const natEnc natEnc 1) N
      h1.1 h1s.2 hc1_t hc1_s hN_s (le_trans h2L0_add (show (natEnc p.L0).length + 1 ≤ 2 * spBase by dsimp only [spBase]; omega))
      (show (natEnc 1).length ≤ 2 * spBase by have : (natEnc 1).length = 1 := rfl; omega)
    have hsub_t : tmNatSub.timeOf (p.L0 + p.L0, 1) ≤ 60 * base := by
      have h := tmNatSub_timeOf_le (p.L0 + p.L0, 1); have : (natEnc 1).length = 1 := rfl
      clear * - h h2L0_add this; dsimp only [base] at *; omega
    have hsub_s : tmNatSub.spaceOf (p.L0 + p.L0, 1) ≤ 30 * spBase := by
      have h := tmNatSub_spaceOf_le (p.L0 + p.L0, 1); have : (natEnc 1).length = 1 := rfl
      clear * - h h2L0_add this; dsimp only [spBase] at *; omega
    let m2L0Pair := TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mL0 mL0) tmNatAdd) (TM2Spec.const natEnc natEnc 1)
    have h2 := m_comp_ts m2L0Pair tmNatSub N hp2.1 hp2s.2 hsub_t hsub_s
      hN_b (show (pairBitEnc natEnc natEnc (p.L0 + p.L0, 1)).length ≤ 6 * base by
        simp only [pairBitEnc_length]; have : (natEnc 1).length = 1 := rfl; clear * - h2L0_add this; dsimp only [base]; omega)
      (show (natEnc (p.L0 + p.L0 - 1)).length ≤ 3 * base by
        have heq : p.L0 + p.L0 - 1 = 2 * p.L0 - 1 := by omega
        rw [heq]; exact le_trans h2L0_len (by dsimp only [base]; omega))
    have h2s := m_comp_ts m2L0Pair tmNatSub N hp2.1 hp2s.2 hsub_t hsub_s
      hN_s (show (pairBitEnc natEnc natEnc (p.L0 + p.L0, 1)).length ≤ 6 * spBase by
        simp only [pairBitEnc_length]; have : (natEnc 1).length = 1 := rfl; clear * - h2L0_add this; dsimp only [spBase]; omega)
      (show (natEnc (p.L0 + p.L0 - 1)).length ≤ 3 * spBase by
        have heq : p.L0 + p.L0 - 1 = 2 * p.L0 - 1 := by omega
        rw [heq]; exact le_trans h2L0_len (by dsimp only [spBase]; omega))
    have h2_t := h2.1; have h2s_s := h2s.2
    have hm1 : (64 * Cl + 3000) * base = 64 * (Cl * base) + 3000 * base := by ring
    have hm2 : (4 * Cl + 300) * spBase = 4 * (Cl * spBase) + 300 * spBase := by ring
    have hcl_t : 2 * (2 * (2 * (2 * ((2 * Cl + 40) * base) + 2 * ((2 * Cl + 40) * base)))) = 64 * (Cl * base) + 1280 * base := by ring
    have hcl_s : (Cl + 15) * spBase + (Cl + 15) * spBase = 2 * (Cl * spBase) + 30 * spBase := by ring
    exact ⟨by change (TM2Spec.comp m2L0Pair tmNatSub).timeOf N ≤ _; clear * - h2_t h1_b hm1 hcl_t; omega,
           by change (TM2Spec.comp m2L0Pair tmNatSub).spaceOf N ≤ _; clear * - h2s_s h1_s hm2 hcl_s; omega⟩
  have hBaseFull_ts : mBaseFull.timeOf N ≤ (128 * Cl + 6400) * base ∧ mBaseFull.spaceOf N ≤ (4 * Cl + 340) * spBase := by
    have h := m_comp_ts m2L0m1 (tmTheorem2Gaps M) N h2L0_ts.1 h2L0_ts.2
      (show (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) ≤ base by dsimp only [base]; omega)
      (show (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) ≤ spBase by dsimp only [spBase]; omega) hN_b
      (le_trans h2L0_len (show (natEnc p.L0).length + 2 ≤ 3 * base by dsimp only [base]; omega))
      (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega)
    have hs := m_comp_ts m2L0m1 (tmTheorem2Gaps M) N h2L0_ts.1 h2L0_ts.2
      (show (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) ≤ base by dsimp only [base]; omega)
      (show (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) ≤ spBase by dsimp only [spBase]; omega) hN_s
      (le_trans h2L0_len (show (natEnc p.L0).length + 2 ≤ 3 * spBase by dsimp only [spBase]; omega))
      (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega)
    exact ⟨le_trans h.1 (by clear * - h1_b; ring_nf; nlinarith),
           le_trans hs.2 (by clear * - h1_s; ring_nf; nlinarith)⟩
  let mT1 := TM2Spec.comp mBaseFull (tmListTail natEnc 0 rfl)
  let mT2 := TM2Spec.comp mT1 (tmListTail natEnc 0 rfl)
  let mP3 := TM2Spec.pair (TM2Spec.const natEnc natEnc 3) mT2
  have hlt1 := hCt (primeGapsUpTo (2 * p.L0 - 1))
  have hpg_b : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1 ≤ 2 * base := by
    have : (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1 ≤ 2 * base := by dsimp only [base]; omega
    exact this
  have hpg_s : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1 ≤ 2 * spBase := by
    have : (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1 ≤ 2 * spBase := by dsimp only [spBase]; omega
    exact this
  have hTail1' : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1)).tail).length + 1 ≤ 2 * base := by
    have hA : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1)).tail).length ≤ (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1))).length := hTail1
    clear * - hA hpg_b; omega
  have hTail1s' : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1)).tail).length + 1 ≤ 2 * spBase := by
    have hA : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1)).tail).length ≤ (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1))).length := hTail1
    clear * - hA hpg_s; omega
  have h1 := m_comp_ts mBaseFull (tmListTail natEnc 0 rfl) N hBaseFull_ts.1 hBaseFull_ts.2
    (le_trans hlt1.1 (Nat.mul_le_mul_left Ct hpg_b)) (le_trans hlt1.2.1 (Nat.mul_le_mul_left Ct hpg_s))
    hN_b (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega)
    (le_trans hTail1 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega))
  have h1s := m_comp_ts mBaseFull (tmListTail natEnc 0 rfl) N hBaseFull_ts.1 hBaseFull_ts.2
    (le_trans hlt1.1 (Nat.mul_le_mul_left Ct hpg_b)) (le_trans hlt1.2.1 (Nat.mul_le_mul_left Ct hpg_s))
    hN_s (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega)
    (le_trans hTail1 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega))
  have hlt2 := hCt (primeGapsUpTo (2 * p.L0 - 1)).tail
  have h2 := m_comp_ts mT1 (tmListTail natEnc 0 rfl) N h1.1 h1s.2
    (le_trans hlt2.1 (Nat.mul_le_mul_left Ct hTail1')) (le_trans hlt2.2.1 (Nat.mul_le_mul_left Ct hTail1s'))
    hN_b (le_trans hTail1 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega))
    (le_trans hTail2 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega))
  have h2s := m_comp_ts mT1 (tmListTail natEnc 0 rfl) N h1.1 h1s.2
    (le_trans hlt2.1 (Nat.mul_le_mul_left Ct hTail1')) (le_trans hlt2.2.1 (Nat.mul_le_mul_left Ct hTail1s'))
    hN_s (le_trans hTail1 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega))
    (le_trans hTail2 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega))
  have hc3_t : (TM2Spec.const natEnc natEnc 3).timeOf N ≤ 10 * base := by
    rw [tm2Spec_const_timeOf]; have : (natEnc 3).length = 2 := rfl; clear * - hN_b h1_b this; omega
  have hc3_s : (TM2Spec.const natEnc natEnc 3).spaceOf N ≤ 6 * spBase := by
    rw [tm2Spec_const_spaceOf]; have : (natEnc 3).length = 2 := rfl; clear * - hN_s h1_s this; omega
  have hp := m_pair_ts (TM2Spec.const natEnc natEnc 3) mT2 N hc3_t hc3_s h2.1 h2s.2 hN_b
    (show (natEnc 3).length ≤ 2 * base by have : (natEnc 3).length = 2 := rfl; clear * - h1_b this; omega)
    (le_trans hTail2 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega))
  have hps := m_pair_ts (TM2Spec.const natEnc natEnc 3) mT2 N hc3_t hc3_s h2.1 h2s.2 hN_s
    (show (natEnc 3).length ≤ 2 * spBase by have : (natEnc 3).length = 2 := rfl; clear * - h1_s this; omega)
    (le_trans hTail2 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega))
  have h3len : (natEnc 3).length = 2 := rfl
  have hT2_b : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1)).tail.tail).length ≤ base :=
    le_trans hTail2 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ base by dsimp only [base]; omega)
  have hT2_s : (listBitEnc natEnc (primeGapsUpTo (2 * p.L0 - 1)).tail.tail).length ≤ spBase :=
    le_trans hTail2 (show (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length ≤ spBase by dsimp only [spBase]; omega)
  have hcons_t : (tmListCons natEnc).timeOf (3, (primeGapsUpTo (2 * p.L0 - 1)).tail.tail) ≤ 40 * base := by
    have h := tmListCons_timeOf_le natEnc (3, (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)
    dsimp only at h; clear * - h hT2_b h3len h1_b; omega
  have hcons_s : (tmListCons natEnc).spaceOf (3, (primeGapsUpTo (2 * p.L0 - 1)).tail.tail) ≤ 25 * spBase := by
    have h := tmListCons_spaceOf_le natEnc (3, (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)
    dsimp only at h; clear * - h hT2_s h3len h1_s; omega
  have h3 := m_comp_ts mP3 (tmListCons natEnc) N hp.1 hps.2 hcons_t hcons_s
    hN_b (show (pairBitEnc natEnc natListEnc (3, (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ 10 * base by
      simp only [pairBitEnc_length, h3len]; clear * - hTail2 h1_b; dsimp only [base]; omega)
    (show (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ base by dsimp only [base]; omega)
  have h3s := m_comp_ts mP3 (tmListCons natEnc) N hp.1 hps.2 hcons_t hcons_s
    hN_s (show (pairBitEnc natEnc natListEnc (3, (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ 10 * spBase by
      simp only [pairBitEnc_length, h3len]; clear * - hTail2 h1_s; dsimp only [spBase]; omega)
    (show (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ spBase by dsimp only [spBase]; omega)
  exact ⟨le_trans h3.1 (by change _ ≤ (4096 * Cl + 128 * Ct + 200000) * base; clear * - h1_b; ring_nf; nlinarith),
         le_trans h3s.2 (by change _ ≤ (4096 * Cl + 128 * Ct + 200000) * spBase; clear * - h1_s; ring_nf; nlinarith)⟩

/-- Isolated deterministic cost bound for the threshold test `N ≥ thm1ThresholdN0`. -/
private lemma tmThm1Test_bounds (N : ℕ) :
    let Lth := (natEnc thm1ThresholdN0).length
    tmThm1Test.timeOf N ≤ 400 * (Lth + 1) * ((natEnc N).length + 1) ∧
    tmThm1Test.spaceOf N ≤ 200 * (Lth + 1) * ((natEnc N).length + 1) := by
  set Lth := (natEnc thm1ThresholdN0).length
  set b := (natEnc N).length + 1
  have h1_b : 1 ≤ b := Nat.succ_pos _
  have hN_b : (natEnc N).length ≤ b := Nat.le_succ _
  have hLth_eq : (natEnc thm1ThresholdN0).length = Lth := rfl
  have hc_t : (TM2Spec.const natEnc natEnc thm1ThresholdN0).timeOf N ≤ 8 * (Lth + 1) * b := by
    rw [tm2Spec_const_timeOf]; clear * - hN_b h1_b; ring_nf; nlinarith
  have hc_s : (TM2Spec.const natEnc natEnc thm1ThresholdN0).spaceOf N ≤ 6 * (Lth + 1) * b := by
    rw [tm2Spec_const_spaceOf]; clear * - hN_b h1_b; ring_nf; nlinarith
  have hid_t : (TM2Spec.id natEnc).timeOf N ≤ 6 * b := by rw [tm2Spec_id_timeOf]; clear * - hN_b h1_b; omega
  have hid_s : (TM2Spec.id natEnc).spaceOf N ≤ 4 * b := by rw [tm2Spec_id_spaceOf]; clear * - hN_b h1_b; omega
  have hp := m_pair_ts (TM2Spec.const natEnc natEnc thm1ThresholdN0) (TM2Spec.id natEnc) N hc_t hc_s hid_t hid_s hN_b
    (show (natEnc thm1ThresholdN0).length ≤ (Lth + 1) * b by rw [hLth_eq]; clear * - h1_b; nlinarith) hN_b
  have hle_t : tmNatLe.timeOf (thm1ThresholdN0, N) ≤ 30 * (Lth + 1) * b := by
    have h := tmNatLe_timeOf_le (thm1ThresholdN0, N); dsimp only at h; rw [hLth_eq] at h; clear * - h hN_b h1_b; ring_nf at h ⊢; nlinarith
  have hle_s : tmNatLe.spaceOf (thm1ThresholdN0, N) ≤ 20 * (Lth + 1) * b := by
    have h := tmNatLe_spaceOf_le (thm1ThresholdN0, N); dsimp only at h; rw [hLth_eq] at h; clear * - h hN_b h1_b; ring_nf at h ⊢; nlinarith
  have hpair_b : (pairBitEnc natEnc natEnc (thm1ThresholdN0, N)).length ≤ 6 * (Lth + 1) * b := by
    rw [pairBitEnc_length]; dsimp only; rw [hLth_eq]; clear * - hN_b h1_b; nlinarith
  have h1 := m_comp_ts (TM2Spec.pair (TM2Spec.const natEnc natEnc thm1ThresholdN0) (TM2Spec.id natEnc)) tmNatLe N hp.1 hp.2
    hle_t hle_s hN_b hpair_b (show (boolBitEnc _).length ≤ 1 by simp [boolBitEnc])
  exact ⟨le_trans h1.1 (by clear * - h1_b; ring_nf; omega),
         le_trans h1.2 (by clear * - h1_b; ring_nf; omega)⟩

/-- Isolated deterministic cost bound for `tmThm1Fast M` on fast-path inputs `thm1ThresholdN0 ≤ N`. -/
private lemma tmThm1Fast_bounds (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N : ℕ}, thm1ThresholdN0 ≤ N →
      let p := computeSieveParams N
      let n' := thm1NPrime p
      let T := thm1BatchT p
      let base := (tmComputeSieveParams M).timeOf N + (tmThm1InitDerived M).timeOf p +
        (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).timeOf n' +
        (tmBatchPrimeCount M).timeOf (n', (p.W2, T)) +
        (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc (thm1ChunkSize p)).length +
        (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
      let spBase := (tmComputeSieveParams M).spaceOf N + (tmThm1InitDerived M).spaceOf p +
        (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).spaceOf n' +
        (tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) +
        (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc (thm1ChunkSize p)).length +
        (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
      (tmThm1Fast M).timeOf N ≤ C * base ∧
      (tmThm1Fast M).spaceOf N ≤ C * spBase := by
  obtain ⟨Ck, hCk⟩ := isLinM_tmSpK
  obtain ⟨Cw, hCw⟩ := isLinM_tmSpW2
  obtain ⟨Cb, hCb1, hCb⟩ := tmThm1BaseOdd_bounds M
  set Cf : ℕ := 160 * Cb + 256 * Cw + 16 * Ck + 1000000
  refine ⟨Cf, by dsimp only [Cf]; omega, fun {N} hN => ?_⟩
  set p := computeSieveParams N
  set n' := thm1NPrime p
  set T := thm1BatchT p
  set kC := thm1ChunkSize p
  set base := (tmComputeSieveParams M).timeOf N + (tmThm1InitDerived M).timeOf p +
    (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).timeOf n' +
    (tmBatchPrimeCount M).timeOf (n', (p.W2, T)) +
    (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc kC).length +
    (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
    (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
  set spBase := (tmComputeSieveParams M).spaceOf N + (tmThm1InitDerived M).spaceOf p +
    (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).spaceOf n' +
    (tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) +
    (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc kC).length +
    (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
    (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
  have h4 : 4 ≤ 2 * p.L0 := ((thm1FastGuard_eq_true_iff N p).mp (thm1ThresholdN0_spec hN).2.2.2.2.1).2.2.2.2.1
  have hPb := (primeGapsUpTo_eq_base_and_oddState h4).1
  have hPar_le_ctx : (paramsEnc p).length ≤ (recCtxEnc (thm1CtxFor N)).length := by
    dsimp only [recCtxEnc, thm1CtxFor, p]; simp only [pairBitEnc_length]; omega
  have hW2_le : (natEnc p.W2).length ≤ (paramsEnc p).length := by
    dsimp only [paramsEnc, paramsTupleEnc, paramsToTuple, TapeSubroutines.nat4Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hCtxLenEq : (recCtxEnc (thm1CtxFor N)).length =
      2 * (2 * (paramsEnc p).length + (natListEnc (genHigherPowerTriples n')).length + 2) +
      (2 * (natListEnc (batchPrimeCountsRun n' p.W2 T)).length + (natListEnc (thm2OddPrimeState (2 * p.L0)).2).length + 2) + 2 := by
    simp only [recCtxEnc, thm1CtxFor, pairBitEnc_length]; dsimp only [p, n', T, natListEnc]; ring
  have hHp_le_ctx : (natListEnc (genHigherPowerTriples n')).length ≤ (recCtxEnc (thm1CtxFor N)).length := by omega
  have hPi_le_ctx : (natListEnc (batchPrimeCountsRun n' p.W2 T)).length ≤ (recCtxEnc (thm1CtxFor N)).length := by omega
  have hPb_le_ctx : (natListEnc (thm2OddPrimeState (2 * p.L0)).2).length ≤ (recCtxEnc (thm1CtxFor N)).length := by omega
  have hU_le : (natEnc (thm1AlignUnit p)).length ≤ (natEnc p.L0).length := by
    have hUdvd : thm1AlignUnit p ∣ p.L0 := ((thm1FastGuard_eq_true_iff N p).mp (thm1ThresholdN0_spec hN).2.2.2.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact natEnc_length_mono (Nat.le_of_dvd (by omega) hUdvd)
  have hDer_len : (pairBitEnc nat2Enc nat2Enc (thm1InitDerivedFn p)).length ≤ 16 * base ∧
      (pairBitEnc nat2Enc nat2Enc (thm1InitDerivedFn p)).length ≤ 16 * spBase := by
    dsimp only [thm1InitDerivedFn, nat2Enc]; simp only [pairBitEnc_length]
    exact ⟨by clear * - hU_le; dsimp only [base, n', T, kC]; omega,
           by clear * - hU_le; dsimp only [spBase, n', T, kC]; omega⟩
  have h2L0_add : (natEnc (p.L0 + p.L0)).length ≤ (natEnc p.L0).length + 1 := by
    simpa only [max_self] using natEnc_length_add_le p.L0 p.L0
  have h2L0_len : (natEnc (2 * p.L0 - 1)).length ≤ (natEnc p.L0).length + 2 := by
    have h2 := natEnc_length_sub_le (p.L0 + p.L0) 1
    have : 2 * p.L0 - 1 = p.L0 + p.L0 - 1 := by omega
    rw [this]; omega
  have hTail1 : (natListEnc (primeGapsUpTo (2 * p.L0 - 1)).tail).length ≤ (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length := by
    cases h : primeGapsUpTo (2 * p.L0 - 1) with
    | nil => simp
    | cons a as => simp only [List.tail_cons, natListEnc, listBitEnc, List.length_append]; omega
  have hTail2 : (natListEnc (primeGapsUpTo (2 * p.L0 - 1)).tail.tail).length ≤ (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length := by
    cases h : (primeGapsUpTo (2 * p.L0 - 1)).tail with
    | nil => simp [natListEnc, listBitEnc]
    | cons a as =>
      have : (natListEnc as).length ≤ (natListEnc (a :: as)).length := by simp only [natListEnc, listBitEnc, List.length_append]; omega
      rw [← h] at this; exact le_trans this hTail1
  have hN_b : (natEnc N).length ≤ base := by dsimp only [base]; omega
  have hN_s : (natEnc N).length ≤ spBase := by dsimp only [spBase]; omega
  have h1_b : 1 ≤ base := by dsimp only [base]; omega
  have h1_s : 1 ≤ spBase := by dsimp only [spBase]; omega
  -- Set submachines matching `tmThm1Init M` definitionally:
  let mTest : TM2Spec natEnc boolBitEnc (fun N => decide (thm1ThresholdN0 ≤ N)) :=
    TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc natEnc thm1ThresholdN0) (TM2Spec.id natEnc)) tmNatLe
  let mP := tmComputeSieveParams M
  let mDer := TM2Spec.comp mP (tmThm1InitDerived M)
  let mNPrime : TM2Spec natEnc natEnc (fun N => thm1NPrime (computeSieveParams N)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)
  let mBatchT : TM2Spec natEnc natEnc (fun N => thm1BatchT (computeSieveParams N)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
  let mChunk : TM2Spec natEnc natEnc (fun N => thm1ChunkSize (computeSieveParams N)) :=
    tmSpecCongr (TM2Spec.comp (TM2Spec.comp mDer (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)
  let mK := TM2Spec.comp mP tmSpK
  let mW2 := TM2Spec.comp mP tmSpW2
  let mBaseOdd := tmThm1BaseOdd M
  let mHp := TM2Spec.comp mNPrime (tmGenHigherPowerTriples M)
  let mPi := TM2Spec.comp (TM2Spec.pair mNPrime (TM2Spec.pair mW2 mBatchT)) (tmBatchPrimeCount M)
  let mCtxFast := TM2Spec.pair (TM2Spec.pair mP mHp) (TM2Spec.pair mPi mBaseOdd)
  let mFast := TM2Spec.pair (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.pair mChunk mK))
    (TM2Spec.pair mCtxFast (TM2Spec.const natEnc (listBitEnc natListEnc) []))
  -- Bound each submachine cleanly:
  have hP_ts : mP.timeOf N ≤ base ∧ mP.spaceOf N ≤ spBase := ⟨by dsimp only [mP, base]; omega, by dsimp only [mP, spBase]; omega⟩
  have hDer_ts : mDer.timeOf N ≤ 100 * base ∧ mDer.spaceOf N ≤ 50 * spBase := by
    have h := m_comp_ts mP (tmThm1InitDerived M) N hP_ts.1 hP_ts.2 (show (tmThm1InitDerived M).timeOf p ≤ base by dsimp only [base, p]; omega)
      (show (tmThm1InitDerived M).spaceOf p ≤ spBase by dsimp only [spBase, p]; omega) hN_b
      (le_trans hPar_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega)) hDer_len.1
    have hs := m_comp_ts mP (tmThm1InitDerived M) N hP_ts.1 hP_ts.2 (show (tmThm1InitDerived M).timeOf p ≤ base by dsimp only [base, p]; omega)
      (show (tmThm1InitDerived M).spaceOf p ≤ spBase by dsimp only [spBase, p]; omega) hN_s
      (le_trans hPar_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega)) hDer_len.2
    exact ⟨by dsimp only [mDer]; clear * - h h1_b; omega, by dsimp only [mDer]; clear * - hs h1_s; omega⟩
  have hFst_len : (nat2Enc (n', T)).length ≤ 6 * base ∧ (nat2Enc (n', T)).length ≤ 6 * spBase := by
    dsimp only [nat2Enc]; simp only [pairBitEnc_length]
    exact ⟨by dsimp only [base, n', T]; omega, by dsimp only [spBase, n', T]; omega⟩
  have hSnd_len : (nat2Enc (thm1AlignUnit p, kC)).length ≤ 6 * base ∧ (nat2Enc (thm1AlignUnit p, kC)).length ≤ 6 * spBase := by
    dsimp only [nat2Enc]; simp only [pairBitEnc_length]
    exact ⟨by clear * - hU_le; dsimp only [base, kC]; omega, by clear * - hU_le; dsimp only [spBase, kC]; omega⟩
  have hFstDer_t : (TM2Spec.fst nat2Enc nat2Enc).timeOf (thm1InitDerivedFn p) ≤ 50 * base := by
    rw [tm2Spec_fst_timeOf]; have h := hDer_len.1; rw [pairBitEnc_length] at h; clear * - h h1_b; omega
  have hFstDer_s : (TM2Spec.fst nat2Enc nat2Enc).spaceOf (thm1InitDerivedFn p) ≤ 50 * spBase := by
    rw [tm2Spec_fst_spaceOf]; have h := hDer_len.2; rw [pairBitEnc_length] at h; clear * - h h1_s; omega
  have hSndDer_t : (TM2Spec.snd nat2Enc nat2Enc).timeOf (thm1InitDerivedFn p) ≤ 80 * base := by
    rw [tm2Spec_snd_timeOf]; have h := hDer_len.1; rw [pairBitEnc_length] at h; clear * - h h1_b; omega
  have hSndDer_s : (TM2Spec.snd nat2Enc nat2Enc).spaceOf (thm1InitDerivedFn p) ≤ 80 * spBase := by
    rw [tm2Spec_snd_spaceOf]; have h := hDer_len.2; rw [pairBitEnc_length] at h; clear * - h h1_s; omega
  have hNPrime_ts : mNPrime.timeOf N ≤ 2000 * base ∧ mNPrime.spaceOf N ≤ 300 * spBase := by
    have h1 := m_comp_ts mDer (TM2Spec.fst nat2Enc nat2Enc) N hDer_ts.1 hDer_ts.2 hFstDer_t hFstDer_s hN_b hDer_len.1 hFst_len.1
    have h1s := m_comp_ts mDer (TM2Spec.fst nat2Enc nat2Enc) N hDer_ts.1 hDer_ts.2 hFstDer_t hFstDer_s hN_s hDer_len.2 hFst_len.2
    have hf2_t : (TM2Spec.fst natEnc natEnc).timeOf (n', T) ≤ 40 * base := by
      rw [tm2Spec_fst_timeOf]; have h := hFst_len.1; rw [nat2Enc, pairBitEnc_length] at h; clear * - h h1_b; omega
    have hf2_s : (TM2Spec.fst natEnc natEnc).spaceOf (n', T) ≤ 40 * spBase := by
      rw [tm2Spec_fst_spaceOf]; have h := hFst_len.2; rw [nat2Enc, pairBitEnc_length] at h; clear * - h h1_s; omega
    have h2 := m_comp_ts (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc) N h1.1 h1s.2
      hf2_t hf2_s hN_b hFst_len.1 (show (natEnc n').length ≤ base by dsimp only [base, n']; omega)
    have h2s := m_comp_ts (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc) N h1.1 h1s.2
      hf2_t hf2_s hN_s hFst_len.2 (show (natEnc n').length ≤ spBase by dsimp only [spBase, n']; omega)
    exact ⟨by change (TM2Spec.comp _ (TM2Spec.fst natEnc natEnc)).timeOf N ≤ _; clear * - h2 h1_b; omega,
           by change (TM2Spec.comp _ (TM2Spec.fst natEnc natEnc)).spaceOf N ≤ _; clear * - h2s h1_s; omega⟩
  have hBatchT_ts : mBatchT.timeOf N ≤ 2000 * base ∧ mBatchT.spaceOf N ≤ 300 * spBase := by
    have h1 := m_comp_ts mDer (TM2Spec.fst nat2Enc nat2Enc) N hDer_ts.1 hDer_ts.2 hFstDer_t hFstDer_s hN_b hDer_len.1 hFst_len.1
    have h1s := m_comp_ts mDer (TM2Spec.fst nat2Enc nat2Enc) N hDer_ts.1 hDer_ts.2 hFstDer_t hFstDer_s hN_s hDer_len.2 hFst_len.2
    have hs2_t : (TM2Spec.snd natEnc natEnc).timeOf (n', T) ≤ 40 * base := by
      rw [tm2Spec_snd_timeOf]; have h := hFst_len.1; rw [nat2Enc, pairBitEnc_length] at h; clear * - h h1_b; omega
    have hs2_s : (TM2Spec.snd natEnc natEnc).spaceOf (n', T) ≤ 40 * spBase := by
      rw [tm2Spec_snd_spaceOf]; have h := hFst_len.2; rw [nat2Enc, pairBitEnc_length] at h; clear * - h h1_s; omega
    have h2 := m_comp_ts (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc) N h1.1 h1s.2
      hs2_t hs2_s hN_b hFst_len.1 (show (natEnc T).length ≤ base by dsimp only [base, T]; omega)
    have h2s := m_comp_ts (TM2Spec.comp mDer (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc) N h1.1 h1s.2
      hs2_t hs2_s hN_s hFst_len.2 (show (natEnc T).length ≤ spBase by dsimp only [spBase, T]; omega)
    exact ⟨by change (TM2Spec.comp _ (TM2Spec.snd natEnc natEnc)).timeOf N ≤ _; clear * - h2 h1_b; omega,
           by change (TM2Spec.comp _ (TM2Spec.snd natEnc natEnc)).spaceOf N ≤ _; clear * - h2s h1_s; omega⟩
  have hChunk_ts : mChunk.timeOf N ≤ 2000 * base ∧ mChunk.spaceOf N ≤ 300 * spBase := by
    have h1 := m_comp_ts mDer (TM2Spec.snd nat2Enc nat2Enc) N hDer_ts.1 hDer_ts.2 hSndDer_t hSndDer_s hN_b hDer_len.1 hSnd_len.1
    have h1s := m_comp_ts mDer (TM2Spec.snd nat2Enc nat2Enc) N hDer_ts.1 hDer_ts.2 hSndDer_t hSndDer_s hN_s hDer_len.2 hSnd_len.2
    have hs2_t : (TM2Spec.snd natEnc natEnc).timeOf (thm1AlignUnit p, kC) ≤ 40 * base := by
      rw [tm2Spec_snd_timeOf]; have h := hSnd_len.1; rw [nat2Enc, pairBitEnc_length] at h; clear * - h h1_b; omega
    have hs2_s : (TM2Spec.snd natEnc natEnc).spaceOf (thm1AlignUnit p, kC) ≤ 40 * spBase := by
      rw [tm2Spec_snd_spaceOf]; have h := hSnd_len.2; rw [nat2Enc, pairBitEnc_length] at h; clear * - h h1_s; omega
    have h2 := m_comp_ts (TM2Spec.comp mDer (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc) N h1.1 h1s.2
      hs2_t hs2_s hN_b hSnd_len.1 (show (natEnc kC).length ≤ base by dsimp only [base, kC]; omega)
    have h2s := m_comp_ts (TM2Spec.comp mDer (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc) N h1.1 h1s.2
      hs2_t hs2_s hN_s hSnd_len.2 (show (natEnc kC).length ≤ spBase by dsimp only [spBase, kC]; omega)
    exact ⟨by change (TM2Spec.comp _ (TM2Spec.snd natEnc natEnc)).timeOf N ≤ _; clear * - h2 h1_b; omega,
           by change (TM2Spec.comp _ (TM2Spec.snd natEnc natEnc)).spaceOf N ≤ _; clear * - h2s h1_s; omega⟩
  have hK_ts : mK.timeOf N ≤ (2 * Ck + 40) * base ∧ mK.spaceOf N ≤ (Ck + 15) * spBase := by
    have hk := hCk p trivial
    have hpb : (paramsEnc p).length + 1 ≤ base := by clear * - hPar_le_ctx; dsimp only [base]; omega
    have hps : (paramsEnc p).length + 1 ≤ spBase := by clear * - hPar_le_ctx; dsimp only [spBase]; omega
    have h1 := m_comp_ts mP tmSpK N hP_ts.1 hP_ts.2 (le_trans hk.1 (Nat.mul_le_mul_left Ck hpb))
      (le_trans hk.2.1 (Nat.mul_le_mul_left Ck hps)) hN_b (by omega) (show (natEnc p.K).length ≤ base by dsimp only [base]; omega)
    have h1s := m_comp_ts mP tmSpK N hP_ts.1 hP_ts.2 (le_trans hk.1 (Nat.mul_le_mul_left Ck hpb))
      (le_trans hk.2.1 (Nat.mul_le_mul_left Ck hps)) hN_s (by omega) (show (natEnc p.K).length ≤ spBase by dsimp only [spBase]; omega)
    have hm1 : (2 * Ck + 40) * base = 2 * (Ck * base) + 40 * base := by ring
    have hm2 : (Ck + 15) * spBase = Ck * spBase + 15 * spBase := by ring
    exact ⟨by dsimp only [mK]; clear * - h1 h1_b hm1; omega, by dsimp only [mK]; clear * - h1s h1_s hm2; omega⟩
  have hBaseOdd_ts : mBaseOdd.timeOf N ≤ 10 * Cb * base ∧ mBaseOdd.spaceOf N ≤ 10 * Cb * spBase := by
    have hb := hCb N
    have hle1 : (tmComputeSieveParams M).timeOf N + (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) +
        (paramsEnc p).length + (natEnc N).length + (natEnc p.L0).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length +
        (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length + 1 ≤ 3 * base := by
      rw [hPb]; clear * - hPar_le_ctx hPb_le_ctx; dsimp only [base]; omega
    have hle2 : (tmComputeSieveParams M).spaceOf N + (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) +
        (paramsEnc p).length + (natEnc N).length + (natEnc p.L0).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length +
        (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length + 1 ≤ 3 * spBase := by
      rw [hPb]; clear * - hPar_le_ctx hPb_le_ctx; dsimp only [spBase]; omega
    exact ⟨le_trans hb.1 (le_trans (Nat.mul_le_mul_left Cb hle1) (by clear * -; nlinarith)),
           le_trans hb.2 (le_trans (Nat.mul_le_mul_left Cb hle2) (by clear * -; nlinarith))⟩
  have hHp_ts : mHp.timeOf N ≤ 4100 * base ∧ mHp.spaceOf N ≤ 350 * spBase := by
    have h := m_comp_ts mNPrime (tmGenHigherPowerTriples M) N hNPrime_ts.1 hNPrime_ts.2
      (show (tmGenHigherPowerTriples M).timeOf n' ≤ base by dsimp only [base, n']; omega)
      (show (tmGenHigherPowerTriples M).spaceOf n' ≤ spBase by dsimp only [spBase, n']; omega) hN_b
      (show (natEnc n').length ≤ base by dsimp only [base, n']; omega)
      (le_trans hHp_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega))
    have hs := m_comp_ts mNPrime (tmGenHigherPowerTriples M) N hNPrime_ts.1 hNPrime_ts.2
      (show (tmGenHigherPowerTriples M).timeOf n' ≤ base by dsimp only [base, n']; omega)
      (show (tmGenHigherPowerTriples M).spaceOf n' ≤ spBase by dsimp only [spBase, n']; omega) hN_s
      (show (natEnc n').length ≤ spBase by dsimp only [spBase, n']; omega)
      (le_trans hHp_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega))
    exact ⟨by dsimp only [mHp]; clear * - h h1_b; omega, by dsimp only [mHp]; clear * - hs h1_s; omega⟩
  have hW2_ts : mW2.timeOf N ≤ (2 * Cw + 40) * base ∧ mW2.spaceOf N ≤ (Cw + 15) * spBase := by
    have hw := hCw p trivial
    have hpb : (paramsEnc p).length + 1 ≤ base := by clear * - hPar_le_ctx; dsimp only [base]; omega
    have hps : (paramsEnc p).length + 1 ≤ spBase := by clear * - hPar_le_ctx; dsimp only [spBase]; omega
    have h1 := m_comp_ts mP tmSpW2 N hP_ts.1 hP_ts.2 (le_trans hw.1 (Nat.mul_le_mul_left Cw hpb))
      (le_trans hw.2.1 (Nat.mul_le_mul_left Cw hps)) hN_b (by omega) (le_trans hW2_le (by omega))
    have h1s := m_comp_ts mP tmSpW2 N hP_ts.1 hP_ts.2 (le_trans hw.1 (Nat.mul_le_mul_left Cw hpb))
      (le_trans hw.2.1 (Nat.mul_le_mul_left Cw hps)) hN_s (by omega) (le_trans hW2_le (by omega))
    have hm1 : (2 * Cw + 40) * base = 2 * (Cw * base) + 40 * base := by ring
    have hm2 : (Cw + 15) * spBase = Cw * spBase + 15 * spBase := by ring
    exact ⟨by dsimp only [mW2]; clear * - h1 h1_b hm1; omega, by dsimp only [mW2]; clear * - h1s h1_s hm2; omega⟩
  have hPi_ts : mPi.timeOf N ≤ (16 * Cw + 26000) * base ∧ mPi.spaceOf N ≤ (Cw + 800) * spBase := by
    let mW2T := TM2Spec.pair mW2 mBatchT
    let mPiIn := TM2Spec.pair mNPrime mW2T
    have hp1 := m_pair_ts mW2 mBatchT N hW2_ts.1 hW2_ts.2 hBatchT_ts.1 hBatchT_ts.2 hN_b
      (le_trans hW2_le (le_trans hPar_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega)))
      (show (natEnc T).length ≤ base by dsimp only [base, T]; omega)
    have hp1s := m_pair_ts mW2 mBatchT N hW2_ts.1 hW2_ts.2 hBatchT_ts.1 hBatchT_ts.2 hN_s
      (le_trans hW2_le (le_trans hPar_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega)))
      (show (natEnc T).length ≤ spBase by dsimp only [spBase, T]; omega)
    have hpair1_b : (pairBitEnc natEnc natEnc (p.W2, T)).length ≤ 6 * base := by
      rw [pairBitEnc_length]; clear * - hW2_le hPar_le_ctx; dsimp only [base, T]; omega
    have hpair1_s : (pairBitEnc natEnc natEnc (p.W2, T)).length ≤ 6 * spBase := by
      rw [pairBitEnc_length]; clear * - hW2_le hPar_le_ctx; dsimp only [spBase, T]; omega
    have hp2 := m_pair_ts mNPrime mW2T N hNPrime_ts.1 hNPrime_ts.2 hp1.1 hp1s.2
      hN_b (show (natEnc n').length ≤ base by dsimp only [base, n']; omega) hpair1_b
    have hp2s := m_pair_ts mNPrime mW2T N hNPrime_ts.1 hNPrime_ts.2 hp1.1 hp1s.2
      hN_s (show (natEnc n').length ≤ spBase by dsimp only [spBase, n']; omega) hpair1_s
    have hpair2_b : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (n', (p.W2, T))).length ≤ 10 * base := by
      have hn'_b : (natEnc n').length ≤ base := by dsimp only [base, n']; omega
      rw [pairBitEnc_length]; dsimp only; clear * - hpair1_b hn'_b h1_b; omega
    have hpair2_s : (pairBitEnc natEnc (pairBitEnc natEnc natEnc) (n', (p.W2, T))).length ≤ 10 * spBase := by
      have hn'_s : (natEnc n').length ≤ spBase := by dsimp only [spBase, n']; omega
      rw [pairBitEnc_length]; dsimp only; clear * - hpair1_s hn'_s h1_s; omega
    have h := m_comp_ts mPiIn (tmBatchPrimeCount M) N hp2.1 hp2s.2
      (show (tmBatchPrimeCount M).timeOf (n', (p.W2, T)) ≤ base by dsimp only [base, n', T]; omega)
      (show (tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) ≤ spBase by dsimp only [spBase, n', T]; omega) hN_b hpair2_b
      (le_trans hPi_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega))
    have hs := m_comp_ts mPiIn (tmBatchPrimeCount M) N hp2.1 hp2s.2
      (show (tmBatchPrimeCount M).timeOf (n', (p.W2, T)) ≤ base by dsimp only [base, n', T]; omega)
      (show (tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) ≤ spBase by dsimp only [spBase, n', T]; omega) hN_s hpair2_s
      (le_trans hPi_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega))
    exact ⟨le_trans h.1 (by clear * - h1_b; ring_nf; nlinarith),
           le_trans hs.2 (by clear * - h1_s; ring_nf; nlinarith)⟩
  -- Combine into `mCtxFast` and `mFast`:
  have hCtx1_len_b : (pairBitEnc paramsEnc natListEnc (p, genHigherPowerTriples n')).length ≤ 6 * base := by
    rw [pairBitEnc_length]; clear * - hPar_le_ctx hHp_le_ctx; dsimp only [base]; omega
  have hCtx1_len_s : (pairBitEnc paramsEnc natListEnc (p, genHigherPowerTriples n')).length ≤ 6 * spBase := by
    rw [pairBitEnc_length]; clear * - hPar_le_ctx hHp_le_ctx; dsimp only [spBase]; omega
  have hCtx2_len_b : (pairBitEnc natListEnc natListEnc (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ 6 * base := by
    rw [hPb, pairBitEnc_length]; clear * - hPi_le_ctx hPb_le_ctx; dsimp only [base]; omega
  have hCtx2_len_s : (pairBitEnc natListEnc natListEnc (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ 6 * spBase := by
    rw [hPb, pairBitEnc_length]; clear * - hPi_le_ctx hPb_le_ctx; dsimp only [spBase]; omega
  have hCtx_eq : ((p, genHigherPowerTriples n'), (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)) = thm1CtxFor N := by
    dsimp only [thm1CtxFor, p, n', T]; rw [hPb]
  have hCtx_ts : mCtxFast.timeOf N ≤ (40 * Cb + 64 * Cw + 200000) * base ∧
      mCtxFast.spaceOf N ≤ (10 * Cb + Cw + 1600) * spBase := by
    have hp1 := m_pair_ts mP mHp N hP_ts.1 hP_ts.2 hHp_ts.1 hHp_ts.2 hN_b
      (le_trans hPar_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega))
      (le_trans hHp_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega))
    have hp1s := m_pair_ts mP mHp N hP_ts.1 hP_ts.2 hHp_ts.1 hHp_ts.2 hN_s
      (le_trans hPar_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega))
      (le_trans hHp_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega))
    have hp2 := m_pair_ts mPi mBaseOdd N hPi_ts.1 hPi_ts.2 hBaseOdd_ts.1 hBaseOdd_ts.2 hN_b
      (le_trans hPi_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ base by dsimp only [base]; omega))
      (show (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ base by
        rw [hPb]; exact le_trans hPb_le_ctx (by dsimp only [base]; omega))
    have hp2s := m_pair_ts mPi mBaseOdd N hPi_ts.1 hPi_ts.2 hBaseOdd_ts.1 hBaseOdd_ts.2 hN_s
      (le_trans hPi_le_ctx (show (recCtxEnc (thm1CtxFor N)).length ≤ spBase by dsimp only [spBase]; omega))
      (show (natListEnc (3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)).length ≤ spBase by
        rw [hPb]; exact le_trans hPb_le_ctx (by dsimp only [spBase]; omega))
    have hp3 := m_pair_ts (TM2Spec.pair mP mHp) (TM2Spec.pair mPi mBaseOdd) N hp1.1 hp1s.2 hp2.1 hp2s.2
      hN_b hCtx1_len_b hCtx2_len_b
    have hp3s := m_pair_ts (TM2Spec.pair mP mHp) (TM2Spec.pair mPi mBaseOdd) N hp1.1 hp1s.2 hp2.1 hp2s.2
      hN_s hCtx1_len_s hCtx2_len_s
    have hm1 : (40 * Cb + 64 * Cw + 200000) * base =
        40 * (Cb * base) + 64 * (Cw * base) + 200000 * base := by ring
    have hm2 : (10 * Cb + Cw + 1600) * spBase =
        10 * (Cb * spBase) + Cw * spBase + 1600 * spBase := by ring
    have he1 : 2 * (2 * ((16 * Cw + 26000) * base) + 2 * (10 * Cb * base)) =
        40 * (Cb * base) + 64 * (Cw * base) + 104000 * base := by ring
    have he2 : (Cw + 800) * spBase + 10 * Cb * spBase =
        10 * (Cb * spBase) + Cw * spBase + 800 * spBase := by ring
    exact ⟨by dsimp only [mCtxFast]; clear * - hp3 h1_b hm1 he1; omega, by dsimp only [mCtxFast]; clear * - hp3s h1_s hm2 he2; omega⟩
  have hFast_ts : (tmThm1Fast M).timeOf N ≤ (160 * Cb + 256 * Cw + 16 * Ck + 1000000) * base ∧
      (tmThm1Fast M).spaceOf N ≤ (10 * Cb + Cw + Ck + 2600) * spBase := by
    let mCK := TM2Spec.pair mChunk mK
    let mL := TM2Spec.pair (TM2Spec.id natEnc) mCK
    let mR := TM2Spec.pair mCtxFast (TM2Spec.const natEnc (listBitEnc natListEnc) [])
    have hck := m_pair_ts mChunk mK N hChunk_ts.1 hChunk_ts.2 hK_ts.1 hK_ts.2 hN_b
      (show (natEnc kC).length ≤ base by dsimp only [base, kC]; omega)
      (show (natEnc p.K).length ≤ base by dsimp only [base]; omega)
    have hcks := m_pair_ts mChunk mK N hChunk_ts.1 hChunk_ts.2 hK_ts.1 hK_ts.2 hN_s
      (show (natEnc kC).length ≤ spBase by dsimp only [spBase, kC]; omega)
      (show (natEnc p.K).length ≤ spBase by dsimp only [spBase]; omega)
    have hck_len_b : (nat2Enc (kC, p.K)).length ≤ 6 * base := by
      dsimp only [nat2Enc]; simp only [pairBitEnc_length]; dsimp only [base, kC]; omega
    have hck_len_s : (nat2Enc (kC, p.K)).length ≤ 6 * spBase := by
      dsimp only [nat2Enc]; simp only [pairBitEnc_length]; dsimp only [spBase, kC]; omega
    have hid_t : (TM2Spec.id natEnc).timeOf N ≤ 6 * base := by rw [tm2Spec_id_timeOf]; clear * - hN_b h1_b; omega
    have hid_s : (TM2Spec.id natEnc).spaceOf N ≤ 4 * spBase := by rw [tm2Spec_id_spaceOf]; clear * - hN_s h1_s; omega
    have hL := m_pair_ts (TM2Spec.id natEnc) mCK N hid_t hid_s hck.1 hcks.2 hN_b hN_b hck_len_b
    have hLs := m_pair_ts (TM2Spec.id natEnc) mCK N hid_t hid_s hck.1 hcks.2 hN_s hN_s hck_len_s
    have hL_len_b : (pairBitEnc natEnc nat2Enc (N, (kC, p.K))).length ≤ 14 * base := by
      simp only [pairBitEnc_length]; clear * - hck_len_b hN_b h1_b; omega
    have hL_len_s : (pairBitEnc natEnc nat2Enc (N, (kC, p.K))).length ≤ 14 * spBase := by
      simp only [pairBitEnc_length]; clear * - hck_len_s hN_s h1_s; omega
    have hnil_t : (TM2Spec.const natEnc (listBitEnc natListEnc) []).timeOf N ≤ 6 * base := by
      rw [tm2Spec_const_timeOf]; have : (listBitEnc natListEnc []).length = 0 := rfl; clear * - hN_b h1_b this; omega
    have hnil_s : (TM2Spec.const natEnc (listBitEnc natListEnc) []).spaceOf N ≤ 4 * spBase := by
      rw [tm2Spec_const_spaceOf]; have : (listBitEnc natListEnc []).length = 0 := rfl; clear * - hN_s h1_s this; omega
    have hR := m_pair_ts mCtxFast (TM2Spec.const natEnc (listBitEnc natListEnc) []) N hCtx_ts.1 hCtx_ts.2
      hnil_t hnil_s hN_b (show (recCtxEnc _).length ≤ base by rw [hCtx_eq]; dsimp only [base]; omega)
      (show (listBitEnc natListEnc []).length ≤ 1 by decide)
    have hRs := m_pair_ts mCtxFast (TM2Spec.const natEnc (listBitEnc natListEnc) []) N hCtx_ts.1 hCtx_ts.2
      hnil_t hnil_s hN_s (show (recCtxEnc _).length ≤ spBase by rw [hCtx_eq]; dsimp only [spBase]; omega)
      (show (listBitEnc natListEnc []).length ≤ 1 by decide)
    have hR_len_b : (pairBitEnc recCtxEnc (listBitEnc natListEnc) (thm1CtxFor N, [])).length ≤ 6 * base := by
      rw [pairBitEnc_length]; dsimp only; have : (listBitEnc natListEnc []).length = 0 := rfl; clear * - this; dsimp only [base]; omega
    have hR_len_s : (pairBitEnc recCtxEnc (listBitEnc natListEnc) (thm1CtxFor N, [])).length ≤ 6 * spBase := by
      rw [pairBitEnc_length]; dsimp only; have : (listBitEnc natListEnc []).length = 0 := rfl; clear * - this; dsimp only [spBase]; omega
    have hF := m_pair_ts mL mR N hL.1 hLs.2 hR.1 hRs.2 hN_b hL_len_b
      (show (pairBitEnc recCtxEnc (listBitEnc natListEnc) (_, [])).length ≤ 6 * base by rw [hCtx_eq]; exact hR_len_b)
    have hFs := m_pair_ts mL mR N hL.1 hLs.2 hR.1 hRs.2 hN_s hL_len_s
      (show (pairBitEnc recCtxEnc (listBitEnc natListEnc) (_, [])).length ≤ 6 * spBase by rw [hCtx_eq]; exact hR_len_s)
    exact ⟨le_trans hF.1 (by clear * - h1_b; ring_nf; nlinarith),
           le_trans hFs.2 (by clear * - h1_s; ring_nf; nlinarith)⟩
  exact ⟨hFast_ts.1, le_trans hFast_ts.2 (Nat.mul_le_mul_right _ (by dsimp only [Cf]; omega))⟩

/-- Flat deterministic cost bound for `tmThm1Init M` on fast-path inputs `thm1ThresholdN0 ≤ N`. -/
theorem tmThm1Init_fast_bounds (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N : ℕ}, thm1ThresholdN0 ≤ N →
      let p := computeSieveParams N
      let n' := thm1NPrime p
      let T := thm1BatchT p
      let base := (tmComputeSieveParams M).timeOf N + (tmThm1InitDerived M).timeOf p +
        (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).timeOf n' +
        (tmBatchPrimeCount M).timeOf (n', (p.W2, T)) +
        (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc (thm1ChunkSize p)).length +
        (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
      let spBase := (tmComputeSieveParams M).spaceOf N + (tmThm1InitDerived M).spaceOf p +
        (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).spaceOf n' +
        (tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) +
        (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc (thm1ChunkSize p)).length +
        (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
        (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
      (tmThm1Init M).timeOf N ≤ C * base ∧
      (tmThm1Init M).spaceOf N ≤ C * spBase := by
  obtain ⟨Cf, hCf1, hCf⟩ := tmThm1Fast_bounds M
  set C0 : ℕ := 10 * (Cf + 100 * ((natEnc thm1ThresholdN0).length + 1) + 100)
  refine ⟨C0, by dsimp only [C0]; omega, fun {N} hN => ?_⟩
  set p := computeSieveParams N
  set n' := thm1NPrime p
  set T := thm1BatchT p
  set kC := thm1ChunkSize p
  set base := (tmComputeSieveParams M).timeOf N + (tmThm1InitDerived M).timeOf p +
    (tmTheorem2Gaps M).timeOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).timeOf n' +
    (tmBatchPrimeCount M).timeOf (n', (p.W2, T)) +
    (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc kC).length +
    (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
    (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
  set spBase := (tmComputeSieveParams M).spaceOf N + (tmThm1InitDerived M).spaceOf p +
    (tmTheorem2Gaps M).spaceOf (2 * p.L0 - 1) + (tmGenHigherPowerTriples M).spaceOf n' +
    (tmBatchPrimeCount M).spaceOf (n', (p.W2, T)) +
    (recCtxEnc (thm1CtxFor N)).length + (natEnc N).length + (natEnc kC).length +
    (natEnc p.K).length + (natEnc p.L0).length + (natEnc n').length + (natEnc T).length +
    (natListEnc (primeGapsUpTo (2 * p.L0 - 1))).length + 1
  have h1_b : 1 ≤ base := by dsimp only [base]; omega
  have h1_s : 1 ≤ spBase := by dsimp only [spBase]; omega
  have hN_b : (natEnc N).length ≤ base := by dsimp only [base]; omega
  have hN_s : (natEnc N).length ≤ spBase := by dsimp only [spBase]; omega
  have h4 : 4 ≤ 2 * p.L0 := ((thm1FastGuard_eq_true_iff N p).mp (thm1ThresholdN0_spec hN).2.2.2.2.1).2.2.2.2.1
  have hPb := (primeGapsUpTo_eq_base_and_oddState h4).1
  have hCtx_eq : ((p, genHigherPowerTriples n'), (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)) = thm1CtxFor N := by
    dsimp only [thm1CtxFor, p, n', T]; rw [hPb]
  have hFast_ts := hCf hN
  have hTest_ts : tmThm1Test.timeOf N ≤ 400 * ((natEnc thm1ThresholdN0).length + 1) * base ∧
      tmThm1Test.spaceOf N ≤ 200 * ((natEnc thm1ThresholdN0).length + 1) * spBase := by
    have ht := tmThm1Test_bounds N
    have hNb : (natEnc N).length + 1 ≤ base := by dsimp only [base]; omega
    have hNs : (natEnc N).length + 1 ≤ spBase := by dsimp only [spBase]; omega
    exact ⟨le_trans ht.1 (Nat.mul_le_mul_left _ hNb), le_trans ht.2 (Nat.mul_le_mul_left _ hNs)⟩
  have hOut_len_b : (thm1StreamStEnc (thm1StreamInit N)).length ≤ 50 * base := by
    unfold thm1StreamInit; simp only [hN, ↓reduceIte]
    dsimp only [thm1StreamStEnc, nat2Enc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only
    have hnil : (listBitEnc natListEnc []).length = 0 := rfl
    rw [hnil]; dsimp only [base, p, kC]; omega
  have hOut_len_s : (thm1StreamStEnc (thm1StreamInit N)).length ≤ 50 * spBase := by
    unfold thm1StreamInit; simp only [hN, ↓reduceIte]
    dsimp only [thm1StreamStEnc, nat2Enc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]; dsimp only
    have hnil : (listBitEnc natListEnc []).length = 0 := rfl
    rw [hnil]; dsimp only [spBase, p, kC]; omega
  have hCond := m_cond_ts tmThm1Test (tmThm1Fast M) tmThm1Small N hTest_ts.1 hTest_ts.2
    (by simp only [hN, decide_true, ↓reduceIte]; exact hFast_ts.1)
    (by simp only [hN, decide_true, ↓reduceIte]; exact hFast_ts.2)
    hN_b (by simp only [hN, decide_true, ↓reduceIte]
             have : ((N, (kC, p.K)), (((p, genHigherPowerTriples n'), (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)), ([] : List (List ℕ)))) = thm1StreamInit N := by
               unfold thm1StreamInit; simp only [hN, ↓reduceIte]; rw [hCtx_eq]
             exact this ▸ hOut_len_b)
  have hCondS := m_cond_ts tmThm1Test (tmThm1Fast M) tmThm1Small N hTest_ts.1 hTest_ts.2
    (by simp only [hN, decide_true, ↓reduceIte]; exact hFast_ts.1)
    (by simp only [hN, decide_true, ↓reduceIte]; exact hFast_ts.2)
    hN_s (by simp only [hN, decide_true, ↓reduceIte]
             have : ((N, (kC, p.K)), (((p, genHigherPowerTriples n'), (batchPrimeCountsRun n' p.W2 T, 3 :: (primeGapsUpTo (2 * p.L0 - 1)).tail.tail)), ([] : List (List ℕ)))) = thm1StreamInit N := by
               unfold thm1StreamInit; simp only [hN, ↓reduceIte]; rw [hCtx_eq]
             exact this ▸ hOut_len_s)
  have hC0_t : 2 * (400 * ((natEnc thm1ThresholdN0).length + 1) * base) +
      2 * (Cf * base) + 8 * base + 6 * (50 * base) + 30 ≤ C0 * base := by
    clear * - h1_b; dsimp only [C0]; ring_nf; nlinarith
  have hC0_s : 200 * ((natEnc thm1ThresholdN0).length + 1) * spBase +
      Cf * spBase + 4 * spBase + 3 * (50 * spBase) + 14 ≤ C0 * spBase := by
    clear * - h1_s; dsimp only [C0]; ring_nf; nlinarith
  exact ⟨le_trans hCond.1 hC0_t, le_trans hCondS.2 hC0_s⟩

attribute [irreducible] tmThm1Init

/-- Pure streaming step-plan function: computes `(done, (nextState, (prev, gaps)))` from `st`. -/
noncomputable def thm1StepPlanFn (st : Thm1StreamState) :
    Bool × (Thm1StreamState × (ℕ × List ℕ)) :=
  let N := st.1.1; let kC := st.1.2.1; let nextSeg := st.1.2.2
  let ctx := st.2.1; let pending := st.2.2
  if !pending.isEmpty then
    let pc := pending.headD []
    let rest := pending.tail
    if rest.isEmpty && decide (nextSeg = 0) then
      (true, (st, (pc.headD 0, pc.tail)))
    else
      (false, (((N, (kC, nextSeg)), (ctx, rest)), (pc.headD 0, pc.tail)))
  else if nextSeg = 0 then
    (true, (st, (0, [])))
  else if nextSeg ≤ 2 then
    let baseGaps := 2 :: 1 :: ctx.2.2.tail
    let chunksRev := prepGapChunksFn (kC, baseGaps)
    (false, (((N, (kC, 0)), (ctx, chunksRev)), (0, [])))
  else
    let s := nextSeg - 1
    let gsRaw := recRootFn (ctx, s)
    let gs := scanRangeGaps 0 (N + 1) gsRaw
    let chunksRev := prepGapChunksFn (kC, gs)
    (false, (((N, (kC, s)), (ctx, chunksRev)), (0, [])))

/-- Pure streaming step function for `TM2Spec.streamOut`. -/
noncomputable def thm1StreamStepFn (st : Thm1StreamState) :
    (Thm1StreamState × List (Option Bool)) ⊕ List (Option Bool) :=
  emitGapStepFn (thm1StepPlanFn st)

private abbrev Thm1PlanOut := Bool × (Thm1StreamState × (ℕ × List ℕ))
private abbrev thm1PlanOutEnc : Thm1PlanOut → List Bool :=
  pairBitEnc boolBitEnc (pairBitEnc thm1StreamStEnc (pairBitEnc natEnc natListEnc))

-- Shared linear projections on `Thm1StreamState`:
private noncomputable def stProjMeta : TM2Spec thm1StreamStEnc (pairBitEnc natEnc nat2Enc) (fun st => st.1) :=
  TM2Spec.fst _ _
private noncomputable def stProjR : TM2Spec thm1StreamStEnc (pairBitEnc recCtxEnc (listBitEnc natListEnc)) (fun st => st.2) :=
  TM2Spec.snd _ _
private noncomputable def stProjN : TM2Spec thm1StreamStEnc natEnc (fun st => st.1.1) :=
  TM2Spec.comp stProjMeta (TM2Spec.fst _ _)
private noncomputable def stProjKN : TM2Spec thm1StreamStEnc nat2Enc (fun st => st.1.2) :=
  TM2Spec.comp stProjMeta (TM2Spec.snd _ _)
private noncomputable def stProjKC : TM2Spec thm1StreamStEnc natEnc (fun st => st.1.2.1) :=
  TM2Spec.comp stProjKN (TM2Spec.fst _ _)
private noncomputable def stProjNextSeg : TM2Spec thm1StreamStEnc natEnc (fun st => st.1.2.2) :=
  TM2Spec.comp stProjKN (TM2Spec.snd _ _)
private noncomputable def stProjCtx : TM2Spec thm1StreamStEnc recCtxEnc (fun st => st.2.1) :=
  TM2Spec.comp stProjR (TM2Spec.fst _ _)
private noncomputable def stProjPend : TM2Spec thm1StreamStEnc (listBitEnc natListEnc) (fun st => st.2.2) :=
  TM2Spec.comp stProjR (TM2Spec.snd _ _)
private noncomputable def stProjPb : TM2Spec thm1StreamStEnc natListEnc (fun st => st.2.1.2.2) :=
  TM2Spec.comp (TM2Spec.comp stProjCtx (TM2Spec.snd _ _)) (TM2Spec.snd _ _)

private lemma isLinM_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {m1 : TM2Spec ea eb f} {m2 : TM2Spec eb ec g}
    (h1 : IsLinM m1) (h2 : IsLinM m2) : IsLinM (TM2Spec.comp m1 m2) := by
  rcases h1 with ⟨C1, h1⟩
  rcases h2 with ⟨C2, h2⟩
  refine ⟨8 * (C1 + 1) * (C2 + 1) + 40, fun x _ => ?_⟩
  rcases h1 x trivial with ⟨ht1, hs1, ho1⟩
  rcases h2 (f x) trivial with ⟨ht2, hs2, ho2⟩
  have hct := tm2Spec_comp_timeOf m1 m2 x
  have hcs := tm2Spec_comp_spaceOf_le m1 m2 x
  have hL : 1 ≤ (ea x).length + 1 := Nat.succ_pos _
  have h1' : (eb (f x)).length + 1 ≤ (C1 + 1) * ((ea x).length + 1) := by nlinarith
  have ht2' : m2.timeOf (f x) ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := le_trans ht2 (Nat.mul_le_mul_left C2 h1')
  have hs2' : m2.spaceOf (f x) ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := le_trans hs2 (Nat.mul_le_mul_left C2 h1')
  have ho2' : (ec (g (f x))).length ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := le_trans ho2 (Nat.mul_le_mul_left C2 h1')
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma stProj_isLinM :
    IsLinM stProjMeta ∧ IsLinM stProjR ∧ IsLinM stProjN ∧ IsLinM stProjKC ∧
    IsLinM stProjNextSeg ∧ IsLinM stProjCtx ∧ IsLinM stProjPend ∧ IsLinM stProjPb := by
  have h1 : IsLinM stProjMeta := hasTSO_fst _ _
  have h2 : IsLinM stProjR := hasTSO_snd _ _
  have h3 : IsLinM stProjN := isLinM_comp h1 (hasTSO_fst _ _)
  have hkn : IsLinM stProjKN := isLinM_comp h1 (hasTSO_snd _ _)
  have h4 : IsLinM stProjKC := isLinM_comp hkn (hasTSO_fst _ _)
  have h5 : IsLinM stProjNextSeg := isLinM_comp hkn (hasTSO_snd _ _)
  have h6 : IsLinM stProjCtx := isLinM_comp h2 (hasTSO_fst _ _)
  have h7 : IsLinM stProjPend := isLinM_comp h2 (hasTSO_snd _ _)
  have h8 : IsLinM stProjPb := isLinM_comp (isLinM_comp h6 (hasTSO_snd _ _)) (hasTSO_snd _ _)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma isLinM_tmListIsNil {α : Type} (ea : α → List Bool) : IsLinM (tmListIsNil ea) := by
  refine ⟨20, fun xs _ => ?_⟩
  have ht := tmListIsNil_timeOf_le ea xs
  have hs := tmListIsNil_spaceOf_le ea xs
  have ho : (boolBitEnc xs.isEmpty).length = 1 := by simp [boolBitEnc]
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

private lemma isLinM_tmListHeadD {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLinM (tmListHeadD ea d hd) := by
  obtain ⟨C, hC⟩ := isLin_tmListHeadD ea d hd
  exact ⟨C, fun xs _ => hC xs⟩

private lemma isLinM_tmListTail {α : Type} (ea : α → List Bool) (d : α) (hd : ea d = []) :
    IsLinM (tmListTail ea d hd) := by
  obtain ⟨C, hC⟩ := isLin_tmListTail ea d hd
  exact ⟨C, fun xs _ => hC xs⟩

private lemma isLinM_tmListCons {α : Type} (ea : α → List Bool) : IsLinM (tmListCons ea) := by
  refine ⟨30, fun q _ => ?_⟩
  have ht := tmListCons_timeOf_le ea q
  have hs := tmListCons_spaceOf_le ea q
  have ho : (listBitEnc ea (q.1 :: q.2)).length ≤ 2 * (pairBitEnc ea (listBitEnc ea) q).length + 4 := by
    simp only [listBitEnc, pairBitEnc_length, List.length_append, doubleBits_length, List.length_cons, List.length_nil]; omega
  dsimp only
  rw [pairBitEnc_length] at ho ⊢
  exact ⟨by omega, by omega, by omega⟩

private lemma isLinM_tmNatEq : IsLinM tmNatEq := by
  refine ⟨50, fun p _ => ?_⟩
  have ht := tmNatEq_timeOf_le p
  have hs := tmNatEq_spaceOf_le p
  have ho : (boolBitEnc (decide (p.1 = p.2))).length = 1 := by simp [boolBitEnc]
  dsimp only
  rw [pairBitEnc_length]
  exact ⟨by omega, by omega, by omega⟩

private lemma isLinM_tmNatLe : IsLinM tmNatLe := hasTSO_tmNatLe

private lemma isLinM_pair {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {m1 : TM2Spec ea eb f} {m2 : TM2Spec ea ec g}
    (h1 : IsLinM m1) (h2 : IsLinM m2) : IsLinM (TM2Spec.pair m1 m2) := by
  have h := hasTSOOn_pair h1 h2
  refine hasTSOOn_mono 8 (fun _ _ => trivial) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) h

private lemma isLinM_cond {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {t e : α → β}
    {mc : TM2Spec ea boolBitEnc c} {mt : TM2Spec ea eb t} {me : TM2Spec ea eb e}
    (hc : IsLinM mc) (ht : IsLinM mt) (he : IsLinM me) : IsLinM (TM2Spec.cond mc mt me) := by
  have ht' : HasTSOOn (fun x => True ∧ c x = true) (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) mt :=
    hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) ht
  have he' : HasTSOOn (fun x => True ∧ c x = false) (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) me :=
    hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) he
  exact hasTSOOn_mono 8 (fun _ _ => trivial) (fun _ _ => by split_ifs <;> omega)
    (fun _ _ => by split_ifs <;> omega) (fun _ _ => by split_ifs <;> omega) (hasTSOOn_cond hc ht' he')

private lemma isLinM_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    IsLinM (TM2Spec.const ea eb c) := by
  refine hasTSOOn_mono ((eb c).length + 1) (fun _ _ => trivial) ?_ ?_ ?_ (hasTSO_const ea eb c)
  · intro x _; have : 1 ≤ (ea x).length + 1 := Nat.succ_pos _; nlinarith
  · intro x _; have : 1 ≤ (ea x).length + 1 := Nat.succ_pos _; nlinarith
  · intro x _; have : 1 ≤ (ea x).length + 1 := Nat.succ_pos _; nlinarith

-- Sub-branches of `tmThm1StepPlan M`:

/-- Branch 1 (non-empty `pending`): emits top chunk `pc = pending.headD []` in purely linear time & space! -/
private noncomputable def tmPlanNonEmpty :
    TM2Spec thm1StreamStEnc thm1PlanOutEnc
      (fun st =>
        let pc := st.2.2.headD []
        let rest := st.2.2.tail
        if rest.isEmpty && decide (st.1.2.2 = 0) then
          (true, (st, (pc.headD 0, pc.tail)))
        else
          (false, ((st.1, (st.2.1, rest)), (pc.headD 0, pc.tail)))) := by
  let mPc := TM2Spec.comp stProjPend (tmListHeadD natListEnc [] rfl)
  let mRest := TM2Spec.comp stProjPend (tmListTail natListEnc [] rfl)
  let mPrev := TM2Spec.comp mPc (tmListHeadD natEnc 0 rfl)
  let mGaps := TM2Spec.comp mPc (tmListTail natEnc 0 rfl)
  let mChunkPair := TM2Spec.pair mPrev mGaps
  let mRestEmpty := TM2Spec.comp mRest (tmListIsNil natListEnc)
  let mSegZero := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 0)) tmNatEq
  let mEmitDone := TM2Spec.pair (TM2Spec.const thm1StreamStEnc boolBitEnc true) (TM2Spec.pair (TM2Spec.id thm1StreamStEnc) mChunkPair)
  let mNextSt := TM2Spec.pair stProjMeta (TM2Spec.pair stProjCtx mRest)
  let mEmitCont := TM2Spec.pair (TM2Spec.const thm1StreamStEnc boolBitEnc false) (TM2Spec.pair mNextSt mChunkPair)
  let raw := TM2Spec.cond mRestEmpty (TM2Spec.cond mSegZero mEmitDone mEmitCont) mEmitCont
  exact tmSpecCongr raw (fun st => by
    dsimp only [raw, mRestEmpty, mSegZero, mEmitDone, mEmitCont, mNextSt, mChunkPair, mPrev, mGaps, mPc, mRest,
      stProjMeta, stProjR, stProjN, stProjKN, stProjKC, stProjNextSeg, stProjCtx, stProjPend]
    cases st.2.2.tail.isEmpty <;> cases decide (st.1.2.2 = 0) <;> rfl)

private lemma isLinM_tmPlanNonEmpty : IsLinM tmPlanNonEmpty := by
  have hP := stProj_isLinM
  have hPc : IsLinM (TM2Spec.comp stProjPend (tmListHeadD natListEnc [] rfl)) :=
    isLinM_comp hP.2.2.2.2.2.2.1 (isLinM_tmListHeadD natListEnc [] rfl)
  have hRest : IsLinM (TM2Spec.comp stProjPend (tmListTail natListEnc [] rfl)) :=
    isLinM_comp hP.2.2.2.2.2.2.1 (isLinM_tmListTail natListEnc [] rfl)
  have hPrev : IsLinM (TM2Spec.comp (TM2Spec.comp stProjPend (tmListHeadD natListEnc [] rfl)) (tmListHeadD natEnc 0 rfl)) :=
    isLinM_comp hPc (isLinM_tmListHeadD natEnc 0 rfl)
  have hGaps : IsLinM (TM2Spec.comp (TM2Spec.comp stProjPend (tmListHeadD natListEnc [] rfl)) (tmListTail natEnc 0 rfl)) :=
    isLinM_comp hPc (isLinM_tmListTail natEnc 0 rfl)
  have hCP := isLinM_pair hPrev hGaps
  have hRE := isLinM_comp hRest (isLinM_tmListIsNil natListEnc)
  have hSZ := isLinM_comp (isLinM_pair hP.2.2.2.2.1 (isLinM_const thm1StreamStEnc natEnc 0)) isLinM_tmNatEq
  have hDone := isLinM_pair (isLinM_const thm1StreamStEnc boolBitEnc true) (isLinM_pair (hasTSO_id thm1StreamStEnc) hCP)
  have hNextSt := isLinM_pair hP.1 (isLinM_pair hP.2.2.2.2.2.1 hRest)
  have hCont := isLinM_pair (isLinM_const thm1StreamStEnc boolBitEnc false) (isLinM_pair hNextSt hCP)
  rcases isLinM_cond hRE (isLinM_cond hSZ hDone hCont) hCont with ⟨C, hC⟩
  refine ⟨C, fun st _ => ?_⟩
  have hst := hC st trivial
  have hfn : (if st.2.2.tail.isEmpty = true then
      if decide (st.1.2.2 = 0) = true then (true, (st, ((st.2.2.headD []).headD 0, (st.2.2.headD []).tail)))
      else (false, ((st.1, (st.2.1, st.2.2.tail)), ((st.2.2.headD []).headD 0, (st.2.2.headD []).tail)))
    else (false, ((st.1, (st.2.1, st.2.2.tail)), ((st.2.2.headD []).headD 0, (st.2.2.headD []).tail)))) =
      (let pc := st.2.2.headD []; let rest := st.2.2.tail;
       if rest.isEmpty && decide (st.1.2.2 = 0) then (true, (st, (pc.headD 0, pc.tail)))
       else (false, ((st.1, (st.2.1, rest)), (pc.headD 0, pc.tail)))) := by
    dsimp only; cases st.2.2.tail.isEmpty <;> cases decide (st.1.2.2 = 0) <;> rfl
  dsimp only [tmPlanNonEmpty, tmSpecCongr] at ⊢
  rw [← hfn]
  exact hst

/-- Branch 2 (`pending = []`, `nextSeg = 0`): halts immediately with empty chunk. -/
private noncomputable def tmPlanDoneEmpty :
    TM2Spec thm1StreamStEnc thm1PlanOutEnc (fun st => (true, (st, (0, [])))) :=
  TM2Spec.pair (TM2Spec.const thm1StreamStEnc boolBitEnc true)
    (TM2Spec.pair (TM2Spec.id thm1StreamStEnc) (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])))

private lemma isLinM_tmPlanDoneEmpty : IsLinM tmPlanDoneEmpty :=
  isLinM_pair (isLinM_const _ _ true) (isLinM_pair (hasTSO_id _) (isLinM_const _ _ (0, [])))

/-- Branch 3 (`pending = []`, `1 ≤ nextSeg ≤ 2`): prepares base-tape gap-encoded prime chunks `[0, 2 * L0)`. -/
private noncomputable def tmPlanBaseSeg :
    TM2Spec thm1StreamStEnc thm1PlanOutEnc
      (fun st =>
        let baseGaps := 2 :: 1 :: st.2.1.2.2.tail
        let chunksRev := prepGapChunksFn (st.1.2.1, baseGaps)
        (false, (((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev)), (0, [])))) := by
  let mPbTail := TM2Spec.comp stProjPb (tmListTail natEnc 0 rfl)
  let mBase1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 1) mPbTail) (tmListCons natEnc)
  let mBaseGaps := TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 2) mBase1) (tmListCons natEnc)
  let mChunks := TM2Spec.comp (TM2Spec.pair stProjKC mBaseGaps) tmPrepGapChunks
  let mMeta0 := TM2Spec.pair stProjN (TM2Spec.pair stProjKC (TM2Spec.const thm1StreamStEnc natEnc 0))
  let mNextSt := TM2Spec.pair mMeta0 (TM2Spec.pair stProjCtx mChunks)
  exact TM2Spec.pair (TM2Spec.const thm1StreamStEnc boolBitEnc false)
    (TM2Spec.pair mNextSt (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])))

/-- Branch 4 (`pending = []`, `3 ≤ nextSeg`): runs `tmRecElim M (ctx, nextSeg - 1)`, clips at `≤ N`
via `tmScanRangeGaps`, and sub-chunks via `tmPrepGapChunks`. -/
private noncomputable def tmPlanRecSeg (M : MulSpec) :
    TM2Spec thm1StreamStEnc thm1PlanOutEnc
      (fun st =>
        let s := st.1.2.2 - 1
        let gsRaw := recRootFn (st.2.1, s)
        let gs := scanRangeGaps 0 (st.1.1 + 1) gsRaw
        let chunksRev := prepGapChunksFn (st.1.2.1, gs)
        (false, (((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev)), (0, [])))) := by
  let mS := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatSub
  let mNp1 := TM2Spec.comp (TM2Spec.pair stProjN (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatAdd
  let mGsRaw := TM2Spec.comp (TM2Spec.pair stProjCtx mS) (tmRecElim M)
  let mGs := TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 0) (TM2Spec.pair mNp1 mGsRaw)) tmScanRangeGaps
  let mChunks := TM2Spec.comp (TM2Spec.pair stProjKC mGs) tmPrepGapChunks
  let mMetaS := TM2Spec.pair stProjN (TM2Spec.pair stProjKC mS)
  let mNextSt := TM2Spec.pair mMetaS (TM2Spec.pair stProjCtx mChunks)
  exact TM2Spec.pair (TM2Spec.const thm1StreamStEnc boolBitEnc false)
    (TM2Spec.pair mNextSt (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])))

/-- Full streaming step-plan machine `tmThm1StepPlan M`. -/
noncomputable def tmThm1StepPlan (M : MulSpec) :
    TM2Spec thm1StreamStEnc thm1PlanOutEnc thm1StepPlanFn := by
  let mIsEmpty := TM2Spec.comp stProjPend (tmListIsNil natListEnc)
  let mSegZero := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 0)) tmNatEq
  let mSegLe2 := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 2)) tmNatLe
  let raw := TM2Spec.cond mIsEmpty
    (TM2Spec.cond mSegZero tmPlanDoneEmpty (TM2Spec.cond mSegLe2 tmPlanBaseSeg (tmPlanRecSeg M)))
    tmPlanNonEmpty
  exact tmSpecCongr raw (fun st => by
    dsimp only [raw, thm1StepPlanFn, mIsEmpty, mSegZero, mSegLe2, stProjPend, stProjNextSeg, stProjMeta, stProjR, stProjKN]
    by_cases he : st.2.2.isEmpty
    · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : st.1.2.2 = 0
      · simp only [h0, decide_true, ↓reduceIte]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : st.1.2.2 ≤ 2
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hne : st.2.2.isEmpty = false := Bool.eq_false_iff.mpr he
      simp only [hne, Bool.not_false, ↓reduceIte]; rfl)

/-- Full streaming step machine `tmThm1StreamStep M` for `TM2Spec.streamOut`. -/
noncomputable def tmThm1StreamStep (M : MulSpec) :
    TM2Spec thm1StreamStEnc (streamStepEnc thm1StreamStEnc) thm1StreamStepFn :=
  tmSpecCongr (TM2Spec.comp (tmThm1StepPlan M) (tmEmitGapStep thm1StreamStEnc)) (fun _ => rfl)

/-- Isolated deterministic cost bound for `tmPlanBaseSeg`. -/
private lemma tmPlanBaseSeg_bounds :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ st : Thm1StreamState,
      let Lst := (thm1StreamStEnc st).length + 1
      let baseGaps := 2 :: 1 :: st.2.1.2.2.tail
      let chunksRev := prepGapChunksFn (st.1.2.1, baseGaps)
      let outLen := (listBitEnc natListEnc chunksRev).length
      tmPlanBaseSeg.timeOf st ≤ C * Lst + 40 * tmPrepGapChunks.timeOf (st.1.2.1, baseGaps) + 200 * outLen ∧
      tmPlanBaseSeg.spaceOf st ≤ C * Lst + 4 * tmPrepGapChunks.spaceOf (st.1.2.1, baseGaps) + 40 * outLen ∧
      (thm1PlanOutEnc (false, (((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev)), (0, [])))).length ≤ C * Lst + 6 * outLen := by
  have hP := stProj_isLinM
  have hBaseGapsLin : IsLinM (TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 2)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 1) (TM2Spec.comp stProjPb (tmListTail natEnc 0 rfl))) (tmListCons natEnc))) (tmListCons natEnc)) :=
    isLinM_comp (isLinM_pair (isLinM_const _ _ 2)
      (isLinM_comp (isLinM_pair (isLinM_const _ _ 1) (isLinM_comp hP.2.2.2.2.2.2.2 (isLinM_tmListTail natEnc 0 rfl))) (isLinM_tmListCons natEnc))) (isLinM_tmListCons natEnc)
  have hMeta0Lin : IsLinM (TM2Spec.pair stProjN (TM2Spec.pair stProjKC (TM2Spec.const thm1StreamStEnc natEnc 0))) :=
    isLinM_pair hP.2.2.1 (isLinM_pair hP.2.2.2.1 (isLinM_const _ _ 0))
  rcases hBaseGapsLin with ⟨C6, hC6⟩
  rcases hMeta0Lin with ⟨C7, hC7⟩
  rcases hP.2.2.2.1 with ⟨C8, hC8⟩
  rcases hP.2.2.2.2.2.1 with ⟨C9, hC9⟩
  set K : ℕ := C6 + C7 + C8 + C9 + 100
  refine ⟨1000 * K, by dsimp only [K]; omega, fun st => ?_⟩
  set Lst := (thm1StreamStEnc st).length + 1
  have hLst1 : 1 ≤ Lst := Nat.succ_pos _
  have hStLst : (thm1StreamStEnc st).length ≤ Lst := Nat.le_succ _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have h100K : 100 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
  have hLst_eq : (thm1StreamStEnc st).length + 1 = Lst := rfl
  have h6 := hC6 st trivial; have h7 := hC7 st trivial; have h8 := hC8 st trivial; have h9 := hC9 st trivial
  dsimp only [stProjMeta, stProjR, stProjN, stProjKN, stProjKC, stProjNextSeg, stProjCtx, stProjPend, stProjPb] at h6 h7 h8 h9
  rw [hLst_eq] at h6 h7 h8 h9
  set baseGaps := 2 :: 1 :: st.2.1.2.2.tail
  set chunksRev := prepGapChunksFn (st.1.2.1, baseGaps)
  set outLen := (listBitEnc natListEnc chunksRev).length
  let mBaseGaps := TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 2)
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 1) (TM2Spec.comp stProjPb (tmListTail natEnc 0 rfl))) (tmListCons natEnc))) (tmListCons natEnc)
  let mPairBG := TM2Spec.pair stProjKC mBaseGaps
  let mChunks := TM2Spec.comp mPairBG tmPrepGapChunks
  let mMeta0 := TM2Spec.pair stProjN (TM2Spec.pair stProjKC (TM2Spec.const thm1StreamStEnc natEnc 0))
  let mNextSt := TM2Spec.pair mMeta0 (TM2Spec.pair stProjCtx mChunks)
  have h6l : (natListEnc baseGaps).length ≤ C6 * Lst := h6.2.2
  have h7l : (pairBitEnc natEnc nat2Enc (st.1.1, (st.1.2.1, 0))).length ≤ C7 * Lst := h7.2.2
  have h8l : (natEnc st.1.2.1).length ≤ C8 * Lst := h8.2.2
  have h9l : (recCtxEnc st.2.1).length ≤ C9 * Lst := h9.2.2
  have hpBG := m_pair_ts stProjKC mBaseGaps st h8.1 h8.2.1 h6.1 h6.2.1 hStLst h8l h6l
  have hPBG_len : (pairBitEnc natEnc natListEnc (st.1.2.1, baseGaps)).length ≤ 2 * (C8 * Lst) + C6 * Lst + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - h8l h6l; omega
  have hCh := m_comp_ts mPairBG tmPrepGapChunks st hpBG.1 hpBG.2 le_rfl le_rfl hStLst hPBG_len le_rfl
  have hCtxCh := m_pair_ts stProjCtx mChunks st h9.1 h9.2.1 hCh.1 hCh.2 hStLst h9l le_rfl
  have hCtxCh_len : (pairBitEnc recCtxEnc (listBitEnc natListEnc) (st.2.1, chunksRev)).length ≤ 2 * (C9 * Lst) + outLen + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - h9l; dsimp only [outLen]; omega
  have hNS := m_pair_ts mMeta0 (TM2Spec.pair stProjCtx mChunks) st h7.1 h7.2.1 hCtxCh.1 hCtxCh.2 hStLst h7l hCtxCh_len
  have hNS_len : (thm1StreamStEnc ((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev))).length ≤ 2 * (C7 * Lst) + 2 * (C9 * Lst) + outLen + 4 := by
    dsimp only [thm1StreamStEnc]; rw [pairBitEnc_length]; dsimp only; clear * - h7l hCtxCh_len; omega
  have hc0_t : (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])).timeOf st ≤ 4 * Lst + 10 := by
    rw [tm2Spec_const_timeOf]; have : (pairBitEnc natEnc natListEnc (0, [])).length = 2 := rfl; omega
  have hc0_s : (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])).spaceOf st ≤ 2 * Lst + 10 := by
    rw [tm2Spec_const_spaceOf]; have : (pairBitEnc natEnc natListEnc (0, [])).length = 2 := rfl; omega
  have hR := m_pair_ts mNextSt (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])) st
    hNS.1 hNS.2 hc0_t hc0_s hStLst hNS_len (show (pairBitEnc natEnc natListEnc (0, [])).length ≤ 2 by decide)
  have hR_len : (pairBitEnc thm1StreamStEnc (pairBitEnc natEnc natListEnc) (((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev)), (0, []))).length ≤
      4 * (C7 * Lst) + 4 * (C9 * Lst) + 2 * outLen + 14 := by
    rw [pairBitEnc_length]; dsimp only; have : (pairBitEnc natEnc natListEnc (0, [])).length = 2 := rfl; clear * - hNS_len this; omega
  have hcf_t : (TM2Spec.const thm1StreamStEnc boolBitEnc false).timeOf st ≤ 4 * Lst + 10 := by
    rw [tm2Spec_const_timeOf]; have : (boolBitEnc false).length = 1 := rfl; omega
  have hcf_s : (TM2Spec.const thm1StreamStEnc boolBitEnc false).spaceOf st ≤ 2 * Lst + 10 := by
    rw [tm2Spec_const_spaceOf]; have : (boolBitEnc false).length = 1 := rfl; omega
  have hAll := m_pair_ts (TM2Spec.const thm1StreamStEnc boolBitEnc false) _ st hcf_t hcf_s hR.1 hR.2 hStLst
    (show (boolBitEnc false).length ≤ 1 by decide) hR_len
  have hk : C6 * Lst + C7 * Lst + C8 * Lst + C9 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
  have hPo : (thm1PlanOutEnc (false, (((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev)), (0, [])))).length ≤ 1000 * K * Lst + 6 * outLen := by
    dsimp only [thm1PlanOutEnc]; rw [pairBitEnc_length]; dsimp only
    have hbf : (boolBitEnc false).length = 1 := rfl
    clear * - hR_len hbf hk h100K hLst1 hK1; nlinarith
  exact ⟨le_trans hAll.1 (by dsimp only [baseGaps, chunksRev, outLen]; clear * - hk h100K hLst1 hK1; ring_nf at hk h100K ⊢; nlinarith),
         le_trans hAll.2 (by dsimp only [baseGaps, chunksRev, outLen]; clear * - hk h100K hLst1 hK1; ring_nf at hk h100K ⊢; nlinarith),
         hPo⟩

/-- Isolated deterministic cost bound for `tmPlanRecSeg M`. -/
private lemma tmPlanRecSeg_bounds (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ st : Thm1StreamState,
      let Lst := (thm1StreamStEnc st).length + 1
      let s := st.1.2.2 - 1
      let gsRaw := recRootFn (st.2.1, s)
      let gs := scanRangeGaps 0 (st.1.1 + 1) gsRaw
      let chunksRev := prepGapChunksFn (st.1.2.1, gs)
      let outLen := (listBitEnc natListEnc chunksRev).length
      let Lraw := (natListEnc gsRaw).length
      let Lgs := (natListEnc gs).length
      (tmPlanRecSeg M).timeOf st ≤
        C * Lst + 1024 * (tmRecElim M).timeOf (st.2.1, s) + 128 * tmScanRangeGaps.timeOf (0, (st.1.1 + 1, gsRaw)) +
        64 * tmPrepGapChunks.timeOf (st.1.2.1, gs) + 5000 * Lraw + 1000 * Lgs + 1000 * outLen ∧
      (tmPlanRecSeg M).spaceOf st ≤
        C * Lst + 4 * (tmRecElim M).spaceOf (st.2.1, s) + 4 * tmScanRangeGaps.spaceOf (0, (st.1.1 + 1, gsRaw)) +
        4 * tmPrepGapChunks.spaceOf (st.1.2.1, gs) + 40 * Lraw + 40 * Lgs + 40 * outLen ∧
      (thm1PlanOutEnc (false, (((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev)), (0, [])))).length ≤ C * Lst + 6 * outLen := by
  have hP := stProj_isLinM
  have hSLin : IsLinM (TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatSub) :=
    isLinM_comp (isLinM_pair hP.2.2.2.2.1 (isLinM_const _ _ 1)) hasTSO_tmNatSub
  have hNp1Lin : IsLinM (TM2Spec.comp (TM2Spec.pair stProjN (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatAdd) :=
    isLinM_comp (isLinM_pair hP.2.2.1 (isLinM_const _ _ 1)) hasTSO_tmNatAdd
  have hMetaSLin : IsLinM (TM2Spec.pair stProjN (TM2Spec.pair stProjKC (TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatSub))) :=
    isLinM_pair hP.2.2.1 (isLinM_pair hP.2.2.2.1 hSLin)
  have hCtxSLin : IsLinM (TM2Spec.pair stProjCtx (TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatSub)) :=
    isLinM_pair hP.2.2.2.2.2.1 hSLin
  rcases hP.2.2.2.1 with ⟨C8, hC8⟩
  rcases hP.2.2.2.2.2.1 with ⟨C9, hC9⟩
  rcases hNp1Lin with ⟨C10, hC10⟩
  rcases hMetaSLin with ⟨C11, hC11⟩
  rcases hCtxSLin with ⟨C12, hC12⟩
  set K : ℕ := C8 + C9 + C10 + C11 + C12 + 100
  refine ⟨6000 * K, by dsimp only [K]; omega, fun st => ?_⟩
  set Lst := (thm1StreamStEnc st).length + 1
  have hLst1 : 1 ≤ Lst := Nat.succ_pos _
  have hStLst : (thm1StreamStEnc st).length ≤ Lst := Nat.le_succ _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have h100K : 100 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
  have hLst_eq : (thm1StreamStEnc st).length + 1 = Lst := rfl
  have h8 := hC8 st trivial; have h9 := hC9 st trivial; have h10 := hC10 st trivial
  have h11 := hC11 st trivial; have h12 := hC12 st trivial
  dsimp only [stProjMeta, stProjR, stProjN, stProjKN, stProjKC, stProjNextSeg, stProjCtx, stProjPend, stProjPb] at h8 h9 h10 h11 h12
  rw [hLst_eq] at h8 h9 h10 h11 h12
  set s := st.1.2.2 - 1
  set gsRaw := recRootFn (st.2.1, s)
  set gs := scanRangeGaps 0 (st.1.1 + 1) gsRaw
  set chunksRev := prepGapChunksFn (st.1.2.1, gs)
  set outLen := (listBitEnc natListEnc chunksRev).length
  set Lraw := (natListEnc gsRaw).length
  set Lgs := (natListEnc gs).length
  let mS := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatSub
  let mNp1 := TM2Spec.comp (TM2Spec.pair stProjN (TM2Spec.const thm1StreamStEnc natEnc 1)) tmNatAdd
  let mGsRaw := TM2Spec.comp (TM2Spec.pair stProjCtx mS) (tmRecElim M)
  let mGs := TM2Spec.comp (TM2Spec.pair (TM2Spec.const thm1StreamStEnc natEnc 0) (TM2Spec.pair mNp1 mGsRaw)) tmScanRangeGaps
  let mChunks := TM2Spec.comp (TM2Spec.pair stProjKC mGs) tmPrepGapChunks
  let mMetaS := TM2Spec.pair stProjN (TM2Spec.pair stProjKC mS)
  let mNextSt := TM2Spec.pair mMetaS (TM2Spec.pair stProjCtx mChunks)
  have h8l : (natEnc st.1.2.1).length ≤ C8 * Lst := h8.2.2
  have h9l : (recCtxEnc st.2.1).length ≤ C9 * Lst := h9.2.2
  have h10l : (natEnc (st.1.1 + 1)).length ≤ C10 * Lst := h10.2.2
  have h11l : (pairBitEnc natEnc nat2Enc (st.1.1, (st.1.2.1, s))).length ≤ C11 * Lst := h11.2.2
  have h12l : (pairBitEnc recCtxEnc natEnc (st.2.1, s)).length ≤ C12 * Lst := h12.2.2
  have hRaw := m_comp_ts (TM2Spec.pair stProjCtx mS) (tmRecElim M) st h12.1 h12.2.1 le_rfl le_rfl hStLst h12l le_rfl
  have hP1 := m_pair_ts mNp1 mGsRaw st h10.1 h10.2.1 hRaw.1 hRaw.2 hStLst h10l le_rfl
  have hP1_len : (pairBitEnc natEnc natListEnc (st.1.1 + 1, gsRaw)).length ≤ 2 * (C10 * Lst) + Lraw + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - h10l; dsimp only [Lraw]; omega
  have hc0_t : (TM2Spec.const thm1StreamStEnc natEnc 0).timeOf st ≤ 4 * Lst + 6 := by
    rw [tm2Spec_const_timeOf]; have : (natEnc 0).length = 0 := rfl; omega
  have hc0_s : (TM2Spec.const thm1StreamStEnc natEnc 0).spaceOf st ≤ 2 * Lst + 6 := by
    rw [tm2Spec_const_spaceOf]; have : (natEnc 0).length = 0 := rfl; omega
  have hP2 := m_pair_ts (TM2Spec.const thm1StreamStEnc natEnc 0) (TM2Spec.pair mNp1 mGsRaw) st hc0_t hc0_s
    hP1.1 hP1.2 hStLst (show (natEnc 0).length ≤ 0 by decide) hP1_len
  have hP2_len : (pairBitEnc natEnc (pairBitEnc natEnc natListEnc) (0, (st.1.1 + 1, gsRaw))).length ≤ 2 * (C10 * Lst) + Lraw + 4 := by
    rw [pairBitEnc_length]; dsimp only; have : (natEnc 0).length = 0 := rfl; clear * - hP1_len this; omega
  have hGs := m_comp_ts _ tmScanRangeGaps st hP2.1 hP2.2 le_rfl le_rfl hStLst hP2_len le_rfl
  have hP3 := m_pair_ts stProjKC mGs st h8.1 h8.2.1 hGs.1 hGs.2 hStLst h8l le_rfl
  have hP3_len : (pairBitEnc natEnc natListEnc (st.1.2.1, gs)).length ≤ 2 * (C8 * Lst) + Lgs + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - h8l; dsimp only [Lgs]; omega
  have hCh := m_comp_ts (TM2Spec.pair stProjKC mGs) tmPrepGapChunks st hP3.1 hP3.2 le_rfl le_rfl hStLst hP3_len le_rfl
  have hCtxCh := m_pair_ts stProjCtx mChunks st h9.1 h9.2.1 hCh.1 hCh.2 hStLst h9l le_rfl
  have hCtxCh_len : (pairBitEnc recCtxEnc (listBitEnc natListEnc) (st.2.1, chunksRev)).length ≤ 2 * (C9 * Lst) + outLen + 2 := by
    rw [pairBitEnc_length]; dsimp only; clear * - h9l; dsimp only [outLen]; omega
  have hNS := m_pair_ts mMetaS (TM2Spec.pair stProjCtx mChunks) st h11.1 h11.2.1 hCtxCh.1 hCtxCh.2 hStLst h11l hCtxCh_len
  have hNS_len : (thm1StreamStEnc ((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev))).length ≤ 2 * (C11 * Lst) + 2 * (C9 * Lst) + outLen + 4 := by
    dsimp only [thm1StreamStEnc]; rw [pairBitEnc_length]; dsimp only; clear * - h11l hCtxCh_len; omega
  have hcp_t : (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])).timeOf st ≤ 4 * Lst + 10 := by
    rw [tm2Spec_const_timeOf]; have : (pairBitEnc natEnc natListEnc (0, [])).length = 2 := rfl; omega
  have hcp_s : (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])).spaceOf st ≤ 2 * Lst + 10 := by
    rw [tm2Spec_const_spaceOf]; have : (pairBitEnc natEnc natListEnc (0, [])).length = 2 := rfl; omega
  have hR := m_pair_ts mNextSt (TM2Spec.const thm1StreamStEnc (pairBitEnc natEnc natListEnc) (0, [])) st
    hNS.1 hNS.2 hcp_t hcp_s hStLst hNS_len (show (pairBitEnc natEnc natListEnc (0, [])).length ≤ 2 by decide)
  have hR_len : (pairBitEnc thm1StreamStEnc (pairBitEnc natEnc natListEnc) (((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev)), (0, []))).length ≤
      4 * (C11 * Lst) + 4 * (C9 * Lst) + 2 * outLen + 14 := by
    rw [pairBitEnc_length]; dsimp only; have : (pairBitEnc natEnc natListEnc (0, [])).length = 2 := rfl; clear * - hNS_len this; omega
  have hcf_t : (TM2Spec.const thm1StreamStEnc boolBitEnc false).timeOf st ≤ 4 * Lst + 10 := by
    rw [tm2Spec_const_timeOf]; have : (boolBitEnc false).length = 1 := rfl; omega
  have hcf_s : (TM2Spec.const thm1StreamStEnc boolBitEnc false).spaceOf st ≤ 2 * Lst + 10 := by
    rw [tm2Spec_const_spaceOf]; have : (boolBitEnc false).length = 1 := rfl; omega
  have hAll := m_pair_ts (TM2Spec.const thm1StreamStEnc boolBitEnc false) _ st hcf_t hcf_s hR.1 hR.2 hStLst
    (show (boolBitEnc false).length ≤ 1 by decide) hR_len
  have hk : C8 * Lst + C9 * Lst + C10 * Lst + C11 * Lst + C12 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
  have hPo : (thm1PlanOutEnc (false, (((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev)), (0, [])))).length ≤ 6000 * K * Lst + 6 * outLen := by
    dsimp only [thm1PlanOutEnc]; rw [pairBitEnc_length]; dsimp only
    have hbf : (boolBitEnc false).length = 1 := rfl
    clear * - hR_len hbf hk h100K hLst1 hK1; nlinarith
  exact ⟨le_trans hAll.1 (by dsimp only [s, gsRaw, gs, chunksRev, outLen, Lraw, Lgs]; clear * - hk h100K hLst1 hK1; ring_nf at hk h100K ⊢; nlinarith),
         le_trans hAll.2 (by dsimp only [s, gsRaw, gs, chunksRev, outLen, Lraw, Lgs]; clear * - hk h100K hLst1 hK1; ring_nf at hk h100K ⊢; nlinarith),
         hPo⟩

/-- Flat deterministic per-step cost bounds for `tmThm1StreamStep M` across all 4 streaming cases. -/
theorem tmThm1StreamStep_bounds (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ st : Thm1StreamState,
      let Lst := (thm1StreamStEnc st).length + 1
      let N := st.1.1; let kC := st.1.2.1; let nextSeg := st.1.2.2
      let ctx := st.2.1; let pending := st.2.2
      -- Case 1: `pending ≠ []` (emit top pending chunk)
      (pending.isEmpty = false →
        let pc := pending.headD []
        let chLen := (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length
        (tmThm1StreamStep M).timeOf st ≤ C * (tmGapDecodeChunk.timeOf (pc.headD 0, pc.tail) + Lst + chLen) ∧
        (tmThm1StreamStep M).spaceOf st ≤ C * (tmGapDecodeChunk.spaceOf (pc.headD 0, pc.tail) + Lst + chLen)) ∧
      -- Case 2: `pending = []`, `nextSeg = 0` (immediate halt)
      (pending.isEmpty = true → nextSeg = 0 →
        (tmThm1StreamStep M).timeOf st ≤ C * Lst ∧
        (tmThm1StreamStep M).spaceOf st ≤ C * Lst) ∧
      -- Case 3: `pending = []`, `1 ≤ nextSeg ≤ 2` (prepare base-tape chunks)
      (pending.isEmpty = true → 1 ≤ nextSeg → nextSeg ≤ 2 →
        let baseGaps := 2 :: 1 :: ctx.2.2.tail
        let outLen := (listBitEnc natListEnc (prepGapChunksFn (kC, baseGaps))).length
        (tmThm1StreamStep M).timeOf st ≤ C * (tmPrepGapChunks.timeOf (kC, baseGaps) + Lst + outLen) ∧
        (tmThm1StreamStep M).spaceOf st ≤ C * (tmPrepGapChunks.spaceOf (kC, baseGaps) + Lst + outLen)) ∧
      -- Case 4: `pending = []`, `3 ≤ nextSeg` (run `tmRecElim M`, clip, prepare chunks)
      (pending.isEmpty = true → 3 ≤ nextSeg →
        let s := nextSeg - 1
        let gsRaw := recRootFn (ctx, s)
        let gs := scanRangeGaps 0 (N + 1) gsRaw
        let outLen := (listBitEnc natListEnc (prepGapChunksFn (kC, gs))).length
        (tmThm1StreamStep M).timeOf st ≤
          C * ((tmRecElim M).timeOf (ctx, s) + tmScanRangeGaps.timeOf (0, (N + 1, gsRaw)) +
            tmPrepGapChunks.timeOf (kC, gs) + (natListEnc gsRaw).length + (natListEnc gs).length + Lst + outLen) ∧
        (tmThm1StreamStep M).spaceOf st ≤
          C * ((tmRecElim M).spaceOf (ctx, s) + tmScanRangeGaps.spaceOf (0, (N + 1, gsRaw)) +
            tmPrepGapChunks.spaceOf (kC, gs) + (natListEnc gsRaw).length + (natListEnc gs).length + Lst + outLen)) := by
  have hP := stProj_isLinM
  have hIsEmptyLin : IsLinM (TM2Spec.comp stProjPend (tmListIsNil natListEnc)) :=
    isLinM_comp hP.2.2.2.2.2.2.1 (isLinM_tmListIsNil natListEnc)
  have hSegZeroLin : IsLinM (TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 0)) tmNatEq) :=
    isLinM_comp (isLinM_pair hP.2.2.2.2.1 (isLinM_const _ _ 0)) isLinM_tmNatEq
  have hSegLe2Lin : IsLinM (TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 2)) tmNatLe) :=
    isLinM_comp (isLinM_pair hP.2.2.2.2.1 (isLinM_const _ _ 2)) isLinM_tmNatLe
  rcases hIsEmptyLin with ⟨C1, hC1⟩
  rcases hSegZeroLin with ⟨C2, hC2⟩
  rcases hSegLe2Lin with ⟨C3, hC3⟩
  rcases isLinM_tmPlanNonEmpty with ⟨C4, hC4⟩
  rcases isLinM_tmPlanDoneEmpty with ⟨C5, hC5⟩
  rcases tmPlanBaseSeg_bounds with ⟨Cbase, _, hCbase⟩
  rcases tmPlanRecSeg_bounds M with ⟨Crec, _, hCrec⟩
  set K : ℕ := C1 + C2 + C3 + C4 + C5 + Cbase + Crec + 100
  refine ⟨10 ^ 6 * K, by dsimp only [K]; nlinarith, fun st => ?_⟩
  set Lst := (thm1StreamStEnc st).length + 1
  have hLst1 : 1 ≤ Lst := Nat.succ_pos _
  -- Helper wrapping `tmThm1StepPlan M` into `tmThm1StreamStep M` via `tmEmitGapStep`:
  have hWrap : ∀ {Tplan Splan chLen stOutLen : ℕ},
      (tmThm1StepPlan M).timeOf st ≤ Tplan →
      (tmThm1StepPlan M).spaceOf st ≤ Splan →
      (thm1PlanOutEnc (thm1StepPlanFn st)).length ≤ stOutLen →
      (encodeNatList (gapDecodeAux (thm1StepPlanFn st).2.2.1 (thm1StepPlanFn st).2.2.2)).length ≤ chLen →
      (tmThm1StreamStep M).timeOf st ≤
        2 * Tplan + 4 * tmGapDecodeChunk.timeOf (thm1StepPlanFn st).2.2 + 100 * stOutLen + 40 * chLen + 10 * Lst + 200 ∧
      (tmThm1StreamStep M).spaceOf st ≤
        Splan + tmGapDecodeChunk.spaceOf (thm1StepPlanFn st).2.2 + 20 * stOutLen + 10 * chLen + 5 * Lst + 100 := by
    intro Tplan Splan chLen stOutLen hTp hSp hPo hCh
    have heT := tmEmitGapStep_timeOf_le thm1StreamStEnc (thm1StepPlanFn st)
    have heS := tmEmitGapStep_spaceOf_le thm1StreamStEnc (thm1StepPlanFn st)
    have hq_st : (thm1StreamStEnc (thm1StepPlanFn st).2.1).length ≤ (thm1PlanOutEnc (thm1StepPlanFn st)).length := by
      dsimp only [thm1PlanOutEnc]; simp only [pairBitEnc_length]; omega
    have hq_g : (pairBitEnc natEnc natListEnc (thm1StepPlanFn st).2.2).length ≤ (thm1PlanOutEnc (thm1StepPlanFn st)).length := by
      dsimp only [thm1PlanOutEnc]; simp only [pairBitEnc_length]; omega
    have hStepOut_len : (streamStepEnc thm1StreamStEnc (emitGapStepFn (thm1StepPlanFn st))).length ≤ 4 * stOutLen + 4 * chLen + 16 := by
      unfold emitGapStepFn; dsimp only
      split_ifs <;> simp [streamStepEnc] <;> omega
    have hct_t := tm2Spec_comp_timeOf (tmThm1StepPlan M) (tmEmitGapStep thm1StreamStEnc) st
    have hct_s := tm2Spec_comp_spaceOf_le (tmThm1StepPlan M) (tmEmitGapStep thm1StreamStEnc) st
    have hq_t : (tmEmitGapStep thm1StreamStEnc).timeOf (thm1StepPlanFn st) ≤
        2 * tmGapDecodeChunk.timeOf (thm1StepPlanFn st).2.2 + 10 * stOutLen + 2 * chLen + 26 := by
      clear * - heT hq_st hq_g hPo hCh; omega
    have hq_s : (tmEmitGapStep thm1StreamStEnc).spaceOf (thm1StepPlanFn st) ≤
        tmGapDecodeChunk.spaceOf (thm1StepPlanFn st).2.2 + 8 * stOutLen + 2 * chLen + 20 := by
      clear * - heS hq_st hq_g hPo hCh; omega
    exact ⟨by change (TM2Spec.comp (tmThm1StepPlan M) (tmEmitGapStep thm1StreamStEnc)).timeOf st ≤ _
              dsimp only [Lst]; clear * - hct_t hTp hq_t hPo hStepOut_len; omega,
           by change (TM2Spec.comp (tmThm1StepPlan M) (tmEmitGapStep thm1StreamStEnc)).spaceOf st ≤ _
              dsimp only [Lst]; clear * - hct_s hSp hq_s hPo hStepOut_len; omega⟩
  have hEmpty_0 : tmGapDecodeChunk.timeOf (0, []) ≤ 100 ∧ tmGapDecodeChunk.spaceOf (0, []) ≤ 100 := by
    have ht := tmGapDecodeChunk_timeOf_le 0 []
    have hs := tmGapDecodeChunk_spaceOf_le 0 []
    have h0 : (natEnc 0).length = 0 := rfl
    have h1 : (listBitEnc natEnc []).length = 0 := rfl
    simp only [gapDecodeAux, List.map_nil, List.sum_nil, List.foldl_nil, mul_zero, zero_add, h0, h1] at ht hs
    exact ⟨by omega, by omega⟩
  have h1 := hC1 st trivial; have h2 := hC2 st trivial; have h3 := hC3 st trivial
  have h4 := hC4 st trivial; have h5 := hC5 st trivial
  have hLst_eq : (thm1StreamStEnc st).length + 1 = Lst := rfl
  dsimp only [stProjMeta, stProjR, stProjN, stProjKN, stProjKC, stProjNextSeg, stProjCtx, stProjPend, stProjPb] at h1 h2 h3 h4 h5
  rw [hLst_eq] at h1 h2 h3 h4 h5
  have hK1 : 1 ≤ K := by clear * -; dsimp only [K]; omega
  have hStLst : (thm1StreamStEnc st).length ≤ Lst := Nat.le_succ _
  have h100K : 100 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
  let mSegLe2 := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 2)) tmNatLe
  let mSegZero := TM2Spec.comp (TM2Spec.pair stProjNextSeg (TM2Spec.const thm1StreamStEnc natEnc 0)) tmNatEq
  let mIsEmpty := TM2Spec.comp stProjPend (tmListIsNil natListEnc)
  let mBranch2 := TM2Spec.cond mSegLe2 tmPlanBaseSeg (tmPlanRecSeg M)
  let mBranch1 := TM2Spec.cond mSegZero tmPlanDoneEmpty mBranch2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: `pending.isEmpty = false`
    intro hne
    have hPlan_ts : (tmThm1StepPlan M).timeOf st ≤ 20 * K * Lst ∧ (tmThm1StepPlan M).spaceOf st ≤ 10 * K * Lst := by
      have hc := m_cond_ts mIsEmpty mBranch1 tmPlanNonEmpty st
        h1.1 h1.2.1 (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h4.1)
        (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h4.2.1)
        hStLst (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h4.2.2)
      have hk1 : C1 * Lst + C4 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
      exact ⟨le_trans hc.1 (by clear * - hk1 h100K hLst1; ring_nf at hk1 h100K ⊢; nlinarith),
             le_trans hc.2 (by clear * - hk1 h100K hLst1; ring_nf at hk1 h100K ⊢; nlinarith)⟩
    have hPo : (thm1PlanOutEnc (thm1StepPlanFn st)).length ≤ C4 * Lst := by
      have heq : thm1StepPlanFn st =
          (if (st.2.2.tail.isEmpty && decide (st.1.2.2 = 0)) = true then
            (true, (st, ((st.2.2.headD []).headD 0, (st.2.2.headD []).tail)))
          else (false, ((st.1, (st.2.1, st.2.2.tail)), ((st.2.2.headD []).headD 0, (st.2.2.headD []).tail)))) := by
        unfold thm1StepPlanFn; simp only [hne, Bool.not_false, ↓reduceIte]
      rw [heq]; exact h4.2.2
    have hPair_eq : (thm1StepPlanFn st).2.2 = (st.2.2.headD [] |>.headD 0, (st.2.2.headD []).tail) := by
      unfold thm1StepPlanFn; simp only [hne, Bool.not_false, ↓reduceIte]; split_ifs <;> rfl
    have hw := hWrap hPlan_ts.1 hPlan_ts.2 hPo (by rw [hPair_eq])
    rw [hPair_eq] at hw
    have hC4K : C4 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
    dsimp only at hw ⊢
    exact ⟨by clear * - hw hC4K hLst1 hK1; nlinarith, by clear * - hw hC4K hLst1 hK1; nlinarith⟩
  · -- Case 2: `pending.isEmpty = true`, `nextSeg = 0`
    intro he h0
    have hPlan_ts : (tmThm1StepPlan M).timeOf st ≤ 40 * K * Lst ∧ (tmThm1StepPlan M).spaceOf st ≤ 20 * K * Lst := by
      have hc2 := m_cond_ts mSegZero tmPlanDoneEmpty mBranch2 st h2.1 h2.2.1
        (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [h0, decide_true, ↓reduceIte]; exact h5.1)
        (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [h0, decide_true, ↓reduceIte]; exact h5.2.1)
        hStLst (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [h0, decide_true, ↓reduceIte]; exact h5.2.2)
      have hc1 := m_cond_ts mIsEmpty mBranch1 tmPlanNonEmpty st
        h1.1 h1.2.1 (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [he, ↓reduceIte]; exact hc2.1)
        (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [he, ↓reduceIte]; exact hc2.2)
        hStLst (by dsimp only [mIsEmpty, mBranch1, mSegZero, stProjPend, stProjR, stProjNextSeg, stProjKN, stProjMeta]
                   simp only [he, h0, decide_true, ↓reduceIte]; exact h5.2.2)
      have hk : C1 * Lst + C2 * Lst + C5 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
      exact ⟨le_trans hc1.1 (by clear * - hk h100K hLst1; ring_nf at hk h100K ⊢; nlinarith),
             le_trans hc1.2 (by clear * - hk h100K hLst1; ring_nf at hk h100K ⊢; nlinarith)⟩
    have hEq : thm1StepPlanFn st = (true, (st, (0, []))) := by
      unfold thm1StepPlanFn; simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0]
    have hPo5 : (thm1PlanOutEnc (thm1StepPlanFn st)).length ≤ C5 * Lst := by rw [hEq]; exact h5.2.2
    have hw := hWrap (chLen := 0) (stOutLen := C5 * Lst) hPlan_ts.1 hPlan_ts.2 hPo5 (by rw [hEq]; simp [gapDecodeAux, encodeNatList])
    rw [hEq] at hw
    have hC5K : C5 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
    dsimp only at hw ⊢
    exact ⟨by clear * - hw hEmpty_0 hC5K hLst1 hK1; nlinarith, by clear * - hw hEmpty_0 hC5K hLst1 hK1; nlinarith⟩
  · -- Case 3: `pending.isEmpty = true`, `1 ≤ nextSeg ≤ 2`
    intro he h1n h2n
    set baseGaps := 2 :: 1 :: st.2.1.2.2.tail
    set chunksRev := prepGapChunksFn (st.1.2.1, baseGaps)
    set outLen := (listBitEnc natListEnc chunksRev).length
    have hB := hCbase st; dsimp only at hB; rw [hLst_eq] at hB
    have hCbaseK : Cbase * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
    have hBase_ts : tmPlanBaseSeg.timeOf st ≤ K * Lst + 40 * tmPrepGapChunks.timeOf (st.1.2.1, baseGaps) + 200 * outLen ∧
        tmPlanBaseSeg.spaceOf st ≤ K * Lst + 4 * tmPrepGapChunks.spaceOf (st.1.2.1, baseGaps) + 40 * outLen := by
      dsimp only [baseGaps, chunksRev, outLen] at hB ⊢
      exact ⟨by clear * - hB hCbaseK; omega, by clear * - hB hCbaseK; omega⟩
    have hEq3 : thm1StepPlanFn st = (false, (((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev)), (0, []))) := by
      unfold thm1StepPlanFn
      simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show st.1.2.2 ≠ 0 by omega, h2n]; rfl
    have hPo : (thm1PlanOutEnc (thm1StepPlanFn st)).length ≤ K * Lst + 6 * outLen := by
      rw [hEq3]; dsimp only [baseGaps, chunksRev, outLen] at hB ⊢; clear * - hB hCbaseK; omega
    have hPoVal : (thm1PlanOutEnc (false, (((st.1.1, (st.1.2.1, 0)), (st.2.1, chunksRev)), (0, [])))).length ≤ K * Lst + 6 * outLen :=
      hEq3 ▸ hPo
    have hPlan_ts : (tmThm1StepPlan M).timeOf st ≤ 200 * K * Lst + 400 * tmPrepGapChunks.timeOf (st.1.2.1, baseGaps) + 2000 * outLen ∧
        (tmThm1StepPlan M).spaceOf st ≤ 50 * K * Lst + 10 * tmPrepGapChunks.spaceOf (st.1.2.1, baseGaps) + 100 * outLen := by
      have hc3 := m_cond_ts mSegLe2 tmPlanBaseSeg (tmPlanRecSeg M) st h3.1 h3.2.1
        (by dsimp only [mSegLe2, stProjNextSeg, stProjKN, stProjMeta]; simp only [h2n, decide_true, ↓reduceIte]; exact hBase_ts.1)
        (by dsimp only [mSegLe2, stProjNextSeg, stProjKN, stProjMeta]; simp only [h2n, decide_true, ↓reduceIte]; exact hBase_ts.2)
        hStLst (by dsimp only [mSegLe2, stProjNextSeg, stProjKN, stProjMeta]; simp only [h2n, decide_true, ↓reduceIte]; exact hPoVal)
      have hc2 := m_cond_ts mSegZero tmPlanDoneEmpty mBranch2 st h2.1 h2.2.1
        (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hc3.1)
        (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hc3.2)
        hStLst (by dsimp only [mSegZero, mBranch2, mSegLe2, stProjNextSeg, stProjKN, stProjMeta]
                   simp only [show ¬ st.1.2.2 = 0 by omega, h2n, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; exact hPoVal)
      have hc1 := m_cond_ts mIsEmpty mBranch1 tmPlanNonEmpty st
        h1.1 h1.2.1 (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [he, ↓reduceIte]; exact hc2.1)
        (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [he, ↓reduceIte]; exact hc2.2)
        hStLst (by dsimp only [mIsEmpty, mBranch1, mBranch2, mSegZero, mSegLe2, stProjPend, stProjR, stProjNextSeg, stProjKN, stProjMeta]
                   simp only [he, show ¬ st.1.2.2 = 0 by omega, h2n, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; exact hPoVal)
      have hk : C1 * Lst + C2 * Lst + C3 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
      exact ⟨le_trans hc1.1 (by clear * - hk h100K hLst1; ring_nf at hk h100K ⊢; nlinarith),
             le_trans hc1.2 (by clear * - hk h100K hLst1; ring_nf at hk h100K ⊢; nlinarith)⟩
    have hPair_eq : (thm1StepPlanFn st).2.2 = (0, []) := by
      unfold thm1StepPlanFn; simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show st.1.2.2 ≠ 0 by omega, h2n]
    have hw := hWrap (chLen := 0) hPlan_ts.1 hPlan_ts.2 hPo (by rw [hPair_eq]; simp [gapDecodeAux, encodeNatList])
    rw [hPair_eq] at hw
    dsimp only at hw ⊢
    exact ⟨by clear * - hw hEmpty_0 hLst1 hK1; nlinarith, by clear * - hw hEmpty_0 hLst1 hK1; nlinarith⟩
  · -- Case 4: `pending.isEmpty = true`, `3 ≤ nextSeg`
    intro he h3n
    set s := st.1.2.2 - 1
    set gsRaw := recRootFn (st.2.1, s)
    set gs := scanRangeGaps 0 (st.1.1 + 1) gsRaw
    set chunksRev := prepGapChunksFn (st.1.2.1, gs)
    set outLen := (listBitEnc natListEnc chunksRev).length
    set Lraw := (natListEnc gsRaw).length
    set Lgs := (natListEnc gs).length
    have hR := hCrec st; dsimp only at hR; rw [hLst_eq] at hR
    have hCrecK : Crec * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
    have hRec_ts : (tmPlanRecSeg M).timeOf st ≤
          K * Lst + 1024 * (tmRecElim M).timeOf (st.2.1, s) + 128 * tmScanRangeGaps.timeOf (0, (st.1.1 + 1, gsRaw)) +
          64 * tmPrepGapChunks.timeOf (st.1.2.1, gs) + 5000 * Lraw + 1000 * Lgs + 1000 * outLen ∧
        (tmPlanRecSeg M).spaceOf st ≤
          K * Lst + 4 * (tmRecElim M).spaceOf (st.2.1, s) + 4 * tmScanRangeGaps.spaceOf (0, (st.1.1 + 1, gsRaw)) +
          4 * tmPrepGapChunks.spaceOf (st.1.2.1, gs) + 40 * Lraw + 40 * Lgs + 40 * outLen := by
      dsimp only [s, gsRaw, gs, chunksRev, outLen, Lraw, Lgs] at hR ⊢
      exact ⟨by clear * - hR hCrecK; omega, by clear * - hR hCrecK; omega⟩
    have hEq4 : thm1StepPlanFn st = (false, (((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev)), (0, []))) := by
      unfold thm1StepPlanFn
      simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show st.1.2.2 ≠ 0 by omega, show ¬ st.1.2.2 ≤ 2 by omega]; rfl
    have hPo : (thm1PlanOutEnc (thm1StepPlanFn st)).length ≤ K * Lst + 6 * outLen := by
      rw [hEq4]; dsimp only [s, gsRaw, gs, chunksRev, outLen] at hR ⊢; clear * - hR hCrecK; omega
    have hPoVal : (thm1PlanOutEnc (false, (((st.1.1, (st.1.2.1, s)), (st.2.1, chunksRev)), (0, [])))).length ≤ K * Lst + 6 * outLen :=
      hEq4 ▸ hPo
    have hPlan_ts : (tmThm1StepPlan M).timeOf st ≤
          200 * K * Lst + 16000 * (tmRecElim M).timeOf (st.2.1, s) + 2000 * tmScanRangeGaps.timeOf (0, (st.1.1 + 1, gsRaw)) +
          1000 * tmPrepGapChunks.timeOf (st.1.2.1, gs) + 80000 * Lraw + 10000 * Lgs + 10000 * outLen ∧
        (tmThm1StepPlan M).spaceOf st ≤
          50 * K * Lst + 10 * (tmRecElim M).spaceOf (st.2.1, s) + 10 * tmScanRangeGaps.spaceOf (0, (st.1.1 + 1, gsRaw)) +
          10 * tmPrepGapChunks.spaceOf (st.1.2.1, gs) + 100 * Lraw + 100 * Lgs + 100 * outLen := by
      have hc3 := m_cond_ts mSegLe2 tmPlanBaseSeg (tmPlanRecSeg M) st h3.1 h3.2.1
        (by dsimp only [mSegLe2, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hRec_ts.1)
        (by dsimp only [mSegLe2, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hRec_ts.2)
        hStLst (by dsimp only [mSegLe2, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hPoVal)
      have hc2 := m_cond_ts mSegZero tmPlanDoneEmpty mBranch2 st h2.1 h2.2.1
        (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hc3.1)
        (by dsimp only [mSegZero, stProjNextSeg, stProjKN, stProjMeta]; simp only [show ¬ st.1.2.2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hc3.2)
        hStLst (by dsimp only [mSegZero, mBranch2, mSegLe2, stProjNextSeg, stProjKN, stProjMeta]
                   simp only [show ¬ st.1.2.2 = 0 by omega, show ¬ st.1.2.2 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hPoVal)
      have hc1 := m_cond_ts mIsEmpty mBranch1 tmPlanNonEmpty st
        h1.1 h1.2.1 (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [he, ↓reduceIte]; exact hc2.1)
        (by dsimp only [mIsEmpty, stProjPend, stProjR]; simp only [he, ↓reduceIte]; exact hc2.2)
        hStLst (by dsimp only [mIsEmpty, mBranch1, mBranch2, mSegZero, mSegLe2, stProjPend, stProjR, stProjNextSeg, stProjKN, stProjMeta]
                   simp only [he, show ¬ st.1.2.2 = 0 by omega, show ¬ st.1.2.2 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hPoVal)
      have hk : C1 * Lst + C2 * Lst + C3 * Lst ≤ K * Lst := by clear * -; dsimp only [K]; nlinarith
      exact ⟨le_trans hc1.1 (by clear * - hk h100K hLst1; ring_nf at hk h100K ⊢; nlinarith),
             le_trans hc1.2 (by clear * - hk h100K hLst1; ring_nf at hk h100K ⊢; nlinarith)⟩
    have hPair_eq : (thm1StepPlanFn st).2.2 = (0, []) := by
      unfold thm1StepPlanFn; simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show st.1.2.2 ≠ 0 by omega, show ¬ st.1.2.2 ≤ 2 by omega]
    have hw := hWrap (chLen := 0) hPlan_ts.1 hPlan_ts.2 hPo (by rw [hPair_eq]; simp [gapDecodeAux, encodeNatList])
    rw [hPair_eq] at hw
    dsimp only at hw ⊢
    exact ⟨by clear * - hw hEmpty_0 hLst1 hK1; nlinarith, by clear * - hw hEmpty_0 hLst1 hK1; nlinarith⟩

attribute [irreducible] tmThm1StepPlan tmThm1StreamStep

/-! ## Section 4: `StreamTrace` Correctness & Flat Per-Input Cost Certificates -/

/-- Primes `≤ N` strictly below `nextSeg * p.L0`. -/
def thm1PrefixPrimes (N : ℕ) (p : SieveParams) (nextSeg : ℕ) : List ℕ :=
  (Model.primesUpTo N).filter (fun q => decide (q < nextSeg * p.L0))

private lemma thm1PrefixPrimes_zero (N : ℕ) (p : SieveParams) :
    thm1PrefixPrimes N p 0 = [] := by
  unfold thm1PrefixPrimes
  rw [List.filter_eq_nil_iff]
  intro q _; simp

private lemma thm1PrefixPrimes_eq_primesUpTo {N : ℕ} {p : SieveParams} (hNlt : N < p.K * p.L0) :
    thm1PrefixPrimes N p p.K = Model.primesUpTo N := by
  unfold thm1PrefixPrimes
  rw [List.filter_eq_self]
  intro q hq
  have hqle : q ≤ N := (Model.mem_primesUpTo.mp hq).1
  exact decide_eq_true (by omega)

private lemma thm1PrefixPrimes_two {N : ℕ} {p : SieveParams} (h2L0 : 2 * p.L0 ≤ N) :
    thm1PrefixPrimes N p 2 = Model.primesUpTo (2 * p.L0 - 1) := by
  have hpw1 : (thm1PrefixPrimes N p 2).Pairwise (· < ·) := by
    unfold thm1PrefixPrimes Model.primesUpTo
    exact (List.pairwise_lt_range.filter _).filter _
  have hpw2 : (Model.primesUpTo (2 * p.L0 - 1)).Pairwise (· < ·) := by
    unfold Model.primesUpTo; exact List.pairwise_lt_range.filter _
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) hpw1 hpw2 fun q => ?_
  unfold thm1PrefixPrimes
  rw [List.mem_filter, Model.mem_primesUpTo, Model.mem_primesUpTo]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hqp⟩, hqlt⟩; exact ⟨by omega, hqp⟩
  · rintro ⟨hqle, hqp⟩; have := hqp.two_le; exact ⟨⟨by omega, hqp⟩, by omega⟩

private lemma thm1PrefixPrimes_succ_eq_append {N : ℕ} {p : SieveParams} {s : ℕ} (hs : 1 ≤ s) (hL0 : 1 ≤ p.L0) :
    thm1PrefixPrimes N p s ++
      gapDecode (scanRangeGaps 0 (N + 1) (segPrimeGaps (s * p.L0) p.L0)) =
      thm1PrefixPrimes N p (s + 1) := by
  have hX1 : 1 ≤ s * p.L0 := Nat.mul_pos hs hL0
  have hpw1 : (thm1PrefixPrimes N p s).Pairwise (· < ·) := by
    unfold thm1PrefixPrimes Model.primesUpTo
    exact (List.pairwise_lt_range.filter _).filter _
  have hpw2 : (gapDecode (scanRangeGaps 0 (N + 1) (segPrimeGaps (s * p.L0) p.L0))).Pairwise (· < ·) := by
    rw [gapDecode_scanRangeGaps]
    exact (segPrimeGaps_pairwise_lt (s * p.L0) p.L0 hX1).filter _
  have hpwL : (thm1PrefixPrimes N p s ++
      gapDecode (scanRangeGaps 0 (N + 1) (segPrimeGaps (s * p.L0) p.L0))).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hpw1, hpw2, fun a ha b hb => ?_⟩
    unfold thm1PrefixPrimes at ha
    have ha_lt : a < s * p.L0 := by simpa using (List.mem_filter.mp ha).2
    rw [gapDecode_scanRangeGaps, List.mem_filter, segPrimeGaps_mem_iff hX1] at hb
    omega
  have hpwR : (thm1PrefixPrimes N p (s + 1)).Pairwise (· < ·) := by
    unfold thm1PrefixPrimes Model.primesUpTo
    exact (List.pairwise_lt_range.filter _).filter _
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) hpwL hpwR fun q => ?_
  rw [List.mem_append, gapDecode_scanRangeGaps, List.mem_filter, segPrimeGaps_mem_iff hX1]
  unfold thm1PrefixPrimes
  simp only [List.mem_filter, Model.mem_primesUpTo, decide_eq_true_eq]
  have hmul : (s + 1) * p.L0 = s * p.L0 + p.L0 := by ring
  rw [hmul]
  constructor
  · rintro (⟨⟨hqN, hqp⟩, hqlt⟩ | ⟨⟨hqlo, hqhi, hqp⟩, _, hqN⟩)
    · exact ⟨⟨hqN, hqp⟩, by omega⟩
    · exact ⟨⟨by omega, hqp⟩, hqhi⟩
  · rintro ⟨⟨hqN, hqp⟩, hqlt⟩
    by_cases h : q < s * p.L0
    · exact Or.inl ⟨⟨hqN, hqp⟩, h⟩
    · exact Or.inr ⟨⟨by omega, hqlt, hqp⟩, by omega, by omega⟩

private lemma foldl_add_le_of_gapDecodeAux_le :
    ∀ (prev B : ℕ) (gs : List ℕ), prev ≤ B → (∀ q ∈ gapDecodeAux prev gs, q ≤ B) →
      gs.foldl (· + ·) prev ≤ B
  | prev, _, [], hp, _ => hp
  | prev, B, g :: gs, _, hq => by
    simp only [List.foldl_cons]
    refine foldl_add_le_of_gapDecodeAux_le (prev + g) B gs ?_ ?_
    · exact hq (prev + g) (by simp [gapDecodeAux])
    · intro x hx; exact hq x (by simp [gapDecodeAux, hx])

private lemma encodeNatList_gapDecodeAux_length_le {prev B : ℕ} {gs : List ℕ}
    (hq : ∀ q ∈ gapDecodeAux prev gs, q ≤ B) :
    (encodeNatList (gapDecodeAux prev gs)).length ≤ gs.length * ((natEnc B).length + 1) := by
  rw [encodeNatList_length]
  have hlen : (gapDecodeAux prev gs).length = gs.length := by
    clear hq; induction gs generalizing prev with
    | nil => rfl
    | cons g rest ih => simp [gapDecodeAux, ih]
  calc ((gapDecodeAux prev gs).map (fun q => (natEnc q).length + 1)).sum
      ≤ ((gapDecodeAux prev gs).map (fun _ => (natEnc B).length + 1)).sum := by
        have : ∀ l : List ℕ, (∀ q ∈ l, q ≤ B) →
            (l.map (fun q => (natEnc q).length + 1)).sum ≤ (l.map (fun _ => (natEnc B).length + 1)).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := natEnc_length_mono (hl a List.mem_cons_self)
            have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            omega
        exact this _ hq
    _ = (gapDecodeAux prev gs).length * ((natEnc B).length + 1) := by
        simp [List.sum_replicate]
    _ = gs.length * ((natEnc B).length + 1) := by rw [hlen]

private lemma listBitEnc_suffix_le {α : Type} (ea : α → List Bool) {l1 l2 : List α} (h : l1 <:+ l2) :
    (listBitEnc ea l1).length ≤ (listBitEnc ea l2).length := by
  rcases h with ⟨pre, rfl⟩
  induction pre with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, listBitEnc, List.length_append]; omega

private lemma gapDecode_length_eq (gs : List ℕ) : (gapDecode gs).length = gs.length := by
  have haux : ∀ prev l, (gapDecodeAux prev l).length = l.length := by
    intro prev l; induction l generalizing prev with
    | nil => rfl
    | cons g rest ih => simp [gapDecodeAux, ih]
  cases gs with
  | nil => rfl
  | cons g rest => simp [gapDecode, haux]

private lemma gapDecodeAux_zero_eq_gapDecode (gs : List ℕ) : gapDecodeAux 0 gs = gapDecode gs := by
  cases gs with
  | nil => rfl
  | cons g rest => simp [gapDecodeAux, gapDecode]

private lemma gapDecode_primeGapsUpTo_eq (N : ℕ) : gapDecode (primeGapsUpTo N) = Model.primesUpTo N :=
  Model.gapDecode_primeGapsUpTo N

/-- Flat per-input cost certificate for `tmThm1StreamStep M` on every `N : ℕ`.
Provides an exact `StreamTrace` emitting `encodeNatList (Model.primesUpTo N)` together with explicit
`ℕ` upper bounds on total streaming time and peak streaming working space for `N ≥ thm1ThresholdN0`. -/
theorem thm1_streamTrace_exists (M : MulSpec) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ t sp : ℕ,
      StreamTrace thm1StreamStepFn
        (fun st => 2 * (tmThm1StreamStep M).timeOf st +
          2 * (match thm1StreamStepFn st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
          4 * (match thm1StreamStepFn st with | .inl (st', _) => (thm1StreamStEnc st').length | .inr _ => 0) + 16)
        (fun st => max ((tmThm1StreamStep M).spaceOf st)
          (match thm1StreamStepFn st with | .inl (st', _) => (thm1StreamStEnc st').length | .inr _ => 0))
        (thm1StreamInit N) (encodeNatList (Model.primesUpTo N)) t sp ∧
      (thm1ThresholdN0 ≤ N →
        let p := computeSieveParams N
        let ctx := thm1CtxFor N
        let kC := thm1ChunkSize p
        let baseGaps := primeGapsUpTo (2 * p.L0 - 1)
        let segGsRaw := fun s => segPrimeGaps (s * p.L0) p.L0
        let segGs := fun s => scanRangeGaps 0 (N + 1) (segGsRaw s)
        let W := (natEnc N).length + (natEnc kC).length + 2
        let maxSegBits := max (natListEnc baseGaps).length
          ((Finset.Ico 2 p.K).sup (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length))
        let maxChunks := max (chunkLinear kC baseGaps).length
          ((Finset.Ico 2 p.K).sup (fun s => (chunkLinear kC (segGs s)).length))
        let totalChunks := (chunkLinear kC baseGaps).length +
          ∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length
        let stateLen := (thm1StreamStEnc (thm1StreamInit N)).length + 6 * maxSegBits + 4 * maxChunks * (W + 4) + 100
        t ≤ C * (
          (encodeNatList (Model.primesUpTo N)).length +
          (totalChunks + p.K + 2) * (stateLen + W + 1) +
          ∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) +
          ∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
          tmPrepGapChunks.timeOf (kC, baseGaps) +
          ∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) +
          p.K * maxSegBits) ∧
        sp ≤ C * (
          stateLen + (kC + 1) * W +
          (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
          (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
          tmPrepGapChunks.spaceOf (kC, baseGaps) +
          (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
          maxSegBits)) := by
  obtain ⟨Cs, hCs1, hCs⟩ := tmThm1StreamStep_bounds M
  refine ⟨1000 * Cs, by nlinarith, fun N => ?_⟩
  set Tfun : Thm1StreamState → ℕ := fun st =>
    2 * (tmThm1StreamStep M).timeOf st +
    2 * (match thm1StreamStepFn st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
    4 * (match thm1StreamStepFn st with | .inl (st', _) => (thm1StreamStEnc st').length | .inr _ => 0) + 16
  set Sfun : Thm1StreamState → ℕ := fun st =>
    max ((tmThm1StreamStep M).spaceOf st)
      (match thm1StreamStepFn st with | .inl (st', _) => (thm1StreamStEnc st').length | .inr _ => 0)
  by_cases hN : thm1ThresholdN0 ≤ N
  · -- Fast path (`thm1ThresholdN0 ≤ N`): apply `streamTrace_of_measure`!
    set p := computeSieveParams N
    set ctx := thm1CtxFor N
    set kC := thm1ChunkSize p
    have hspec := thm1ThresholdN0_spec hN
    have hg := (thm1FastGuard_eq_true_iff N p).mp hspec.2.2.2.2.1
    have hK4 : 4 ≤ p.K := hg.2.2.2.1
    have h4_2L0 : 4 ≤ 2 * p.L0 := hg.2.2.2.2.1
    have h2L0_N : 2 * p.L0 ≤ N := hg.2.2.2.2.2.1
    have hN_lt_n' : N < p.K * p.L0 := hg.2.1
    have hL0_ge2 : 2 ≤ p.L0 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hkC_pos : 0 < kC := by dsimp only [kC, thm1ChunkSize]; split_ifs <;> omega
    have hctx_val : RecCtxValid N ctx := thm1CtxFor_valid hN
    have hBase_eq : 2 :: 1 :: ctx.2.2.tail = primeGapsUpTo (2 * p.L0 - 1) :=
      (primeGapsUpTo_eq_base_and_oddState h4_2L0).2
    set baseGaps := primeGapsUpTo (2 * p.L0 - 1)
    set segGsRaw : ℕ → List ℕ := fun s => segPrimeGaps (s * p.L0) p.L0
    set segGs : ℕ → List ℕ := fun s => scanRangeGaps 0 (N + 1) (segGsRaw s)
    have hRec_eq : ∀ s, 2 ≤ s → s < p.K → recRootFn (ctx, s) = segGsRaw s :=
      fun s hs1 hs2 => tmRecElim_correct M hctx_val hs1 hs2
    set W := (natEnc N).length + (natEnc kC).length + 2
    set maxSegBits := max (natListEnc baseGaps).length
      ((Finset.Ico 2 p.K).sup (fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length))
    set maxChunks := max (chunkLinear kC baseGaps).length
      ((Finset.Ico 2 p.K).sup (fun s => (chunkLinear kC (segGs s)).length))
    set totalChunks := (chunkLinear kC baseGaps).length +
      ∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length
    set stateLen := (thm1StreamStEnc (thm1StreamInit N)).length + 6 * maxSegBits + 4 * maxChunks * (W + 4) + 100
    -- Bounds on `baseGaps` and `segGs s`:
    have hBase_fold : baseGaps.foldl (· + ·) 0 ≤ N := by
      refine foldl_add_le_of_gapDecodeAux_le 0 N baseGaps (Nat.zero_le N) fun q hq => ?_
      rw [gapDecodeAux_zero_eq_gapDecode, gapDecode_primeGapsUpTo_eq] at hq
      have := (Model.mem_primesUpTo.mp hq).1; omega
    have hSeg_fold : ∀ s, (segGs s).foldl (· + ·) 0 ≤ N := by
      intro s
      refine foldl_add_le_of_gapDecodeAux_le 0 N (segGs s) (Nat.zero_le N) fun q hq => ?_
      rw [gapDecodeAux_zero_eq_gapDecode, gapDecode_scanRangeGaps, List.mem_filter] at hq
      have := of_decide_eq_true hq.2; omega
    have hBase_chunks_spec := prepGapChunksFn_spec hkC_pos baseGaps
    have hSeg_chunks_spec : ∀ s, _ := fun s => prepGapChunksFn_spec hkC_pos (segGs s)
    have hBase_enc_le : (listBitEnc natListEnc (prepGapChunksFn (kC, baseGaps))).length ≤
        6 * maxSegBits + 4 * maxChunks * (W + 4) + 2 := by
      have h1 := prepGapChunksFn_enc_length_le hkC_pos baseGaps
      have hW1 : (natEnc (baseGaps.foldl (· + ·) 0)).length + 4 ≤ W + 4 := by
        have := natEnc_length_mono hBase_fold; dsimp only [W]; omega
      have h2 : (natListEnc baseGaps).length ≤ maxSegBits := le_max_left _ _
      have h3 : (chunkLinear kC baseGaps).length ≤ maxChunks := le_max_left _ _
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h3) hW1
      omega
    have hSeg_enc_le : ∀ {s}, 2 ≤ s → s < p.K →
        (listBitEnc natListEnc (prepGapChunksFn (kC, segGs s))).length ≤
          6 * maxSegBits + 4 * maxChunks * (W + 4) + 2 := by
      intro s hs1 hs2
      have hmem : s ∈ Finset.Ico 2 p.K := Finset.mem_Ico.mpr ⟨hs1, hs2⟩
      have h1 := prepGapChunksFn_enc_length_le hkC_pos (segGs s)
      have hW1 : (natEnc ((segGs s).foldl (· + ·) 0)).length + 4 ≤ W + 4 := by
        have := natEnc_length_mono (hSeg_fold s); dsimp only [W]; omega
      have h2 : (natListEnc (segGs s)).length ≤ maxSegBits :=
        le_trans (Nat.le_add_left _ _) (le_trans (Finset.le_sup (f := fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length) hmem) (le_max_right _ _))
      have h3 : (chunkLinear kC (segGs s)).length ≤ maxChunks :=
        le_trans (Finset.le_sup (f := fun s => (chunkLinear kC (segGs s)).length) hmem) (le_max_right _ _)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h3) hW1
      omega
    -- Define the reachable-state invariant `Inv st`:
    let Inv : Thm1StreamState → Prop := fun st =>
      st.1.1 = N ∧ st.1.2.1 = kC ∧ st.1.2.2 ≤ p.K ∧ st.1.2.2 ≠ 1 ∧ st.2.1 = ctx ∧
      (listBitEnc natListEnc st.2.2).length ≤ 6 * maxSegBits + 4 * maxChunks * (W + 4) + 2 ∧
      ∀ pc ∈ st.2.2, pc.headD 0 ≤ N ∧ pc.tail.length ≤ kC ∧
        ∀ q ∈ gapDecodeAux (pc.headD 0) pc.tail, q ≤ N
    have hStLen_le : ∀ st, Inv st → (thm1StreamStEnc st).length ≤ stateLen := by
      intro st ⟨hNst, hkCst, hnsle, _, hctxst, hpendLen, _⟩
      have hinit_eq : thm1StreamInit N = ((N, (kC, p.K)), (ctx, [])) := by
        unfold thm1StreamInit; simp only [hN, ↓reduceIte]; rfl
      have hns_enc : (natEnc st.1.2.2).length ≤ (natEnc p.K).length := natEnc_length_mono hnsle
      have hL1 : (thm1StreamStEnc st).length =
          2 * (2 * (natEnc N).length + 2 + (2 * (natEnc kC).length + 2 + (natEnc st.1.2.2).length)) + 2 +
          (2 * (recCtxEnc ctx).length + 2 + (listBitEnc natListEnc st.2.2).length) := by
        rw [← hNst, ← hkCst, ← hctxst]; dsimp only [thm1StreamStEnc, nat2Enc]; simp only [pairBitEnc_length]
      have hL0 : (thm1StreamStEnc (thm1StreamInit N)).length =
          2 * (2 * (natEnc N).length + 2 + (2 * (natEnc kC).length + 2 + (natEnc p.K).length)) + 2 +
          (2 * (recCtxEnc ctx).length + 2 + 0) := by
        rw [hinit_eq]; dsimp only [thm1StreamStEnc, nat2Enc]; simp only [pairBitEnc_length, listBitEnc, List.length_nil]
      dsimp only [stateLen]; clear * - hL1 hL0 hns_enc hpendLen; omega
    -- Remaining output `remOut st`:
    let remOut : Thm1StreamState → List (Option Bool) := fun st =>
      encodeNatList (thm1PrefixPrimes N p st.1.2.2) ++
      st.2.2.reverse.flatMap (fun pc => encodeNatList (gapDecodeAux (pc.headD 0) pc.tail))
    -- Well-founded measure `Φ st`:
    let Φ : Thm1StreamState → ℕ := fun st => st.1.2.2 * (maxChunks + 2) + st.2.2.length + 1
    -- Exact additive time potential `accT st`:
    let pendCost : List (List ℕ) → ℕ := fun pend =>
      100 * Cs * (pend.map (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length)).sum +
      50 * Cs * pend.length * (stateLen + W + 1)
    let baseCost : ℕ :=
      50 * Cs * (tmPrepGapChunks.timeOf (kC, baseGaps) + stateLen + 1) +
      pendCost (prepGapChunksFn (kC, baseGaps))
    let recCost : ℕ → ℕ := fun s =>
      50 * Cs * ((tmRecElim M).timeOf (ctx, s) + tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
        tmPrepGapChunks.timeOf (kC, segGs s) + maxSegBits + stateLen + 1) +
      pendCost (prepGapChunksFn (kC, segGs s))
    let accT : Thm1StreamState → ℕ := fun st =>
      pendCost st.2.2 +
      (if 1 ≤ st.1.2.2 then baseCost else 0) +
      (∑ s ∈ Finset.Ico 2 st.1.2.2, recCost s) +
      50 * Cs * (stateLen + 1)
    let peakS : ℕ :=
      50 * Cs * (stateLen + (kC + 1) * W +
        (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
        (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
        tmPrepGapChunks.spaceOf (kC, baseGaps) +
        (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
        maxSegBits)
    have hTrace := streamTrace_of_measure (step := thm1StreamStepFn) (T := Tfun) (Sp := Sfun)
      Inv Φ remOut accT peakS (fun st hst => ?_) (thm1StreamInit N) (by
        unfold thm1StreamInit; simp only [hN, ↓reduceIte]
        exact ⟨rfl, rfl, le_rfl, show p.K ≠ 1 by omega, rfl, by simp [listBitEnc], fun _ h => by simp at h⟩)
    · rcases hTrace with ⟨t, sp, ht_le, hsp_le, htr⟩
      have hrem0 : remOut (thm1StreamInit N) = encodeNatList (Model.primesUpTo N) := by
        dsimp only [remOut]; unfold thm1StreamInit; simp only [hN, ↓reduceIte, List.reverse_nil, List.flatMap_nil, List.append_nil]
        rw [thm1PrefixPrimes_eq_primesUpTo hN_lt_n']
      rw [hrem0] at htr
      refine ⟨t, sp, htr, fun _ => ?_⟩
      -- Bound `accT (thm1StreamInit N)` by `1000 * Cs * (...)`!
      have hinit_eq : thm1StreamInit N = ((N, (kC, p.K)), (ctx, [])) := by
        unfold thm1StreamInit; simp only [hN, ↓reduceIte]; rfl
      have hSumEnc_base : ((prepGapChunksFn (kC, baseGaps)).map
          (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length)).sum =
          (encodeNatList (Model.primesUpTo (2 * p.L0 - 1))).length := by
        have hflat := hBase_chunks_spec.2.2.1
        rw [gapDecode_primeGapsUpTo_eq] at hflat
        have hlen := congrArg List.length hflat
        rw [List.length_flatMap, List.map_reverse, List.sum_reverse] at hlen
        exact hlen
      have hSumEnc_seg : ∀ s ∈ Finset.Ico 2 p.K, ((prepGapChunksFn (kC, segGs s)).map
          (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length)).sum =
          (encodeNatList (gapDecode (segGs s))).length := by
        intro s _
        have hflat := (hSeg_chunks_spec s).2.2.1
        have hlen := congrArg List.length hflat
        rw [List.length_flatMap, List.map_reverse, List.sum_reverse] at hlen
        exact hlen
      have hSumAllEnc : (encodeNatList (Model.primesUpTo (2 * p.L0 - 1))).length +
          ∑ s ∈ Finset.Ico 2 p.K, (encodeNatList (gapDecode (segGs s))).length =
          (encodeNatList (Model.primesUpTo N)).length := by
        have hind : ∀ k, 2 ≤ k → k ≤ p.K →
            (encodeNatList (Model.primesUpTo (2 * p.L0 - 1))).length +
            ∑ s ∈ Finset.Ico 2 k, (encodeNatList (gapDecode (segGs s))).length =
            (encodeNatList (thm1PrefixPrimes N p k)).length := by
          intro k hk2 hkle
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = 1
            · subst hk; simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
              rw [thm1PrefixPrimes_two h2L0_N]
            · have hk2' : 2 ≤ k := by omega
              rw [Finset.sum_Ico_succ_top hk2', ← add_assoc, ih hk2' (by omega)]
              rw [← thm1PrefixPrimes_succ_eq_append (by omega) (by omega), encodeNatList_append, List.length_append]
        rw [hind p.K (by omega) le_rfl, thm1PrefixPrimes_eq_primesUpTo hN_lt_n']
      have hIco_card : (Finset.Ico 2 p.K).card ≤ p.K := by simp only [Nat.card_Ico]; omega
      have hAcc0 : accT (thm1StreamInit N) =
          baseCost + (∑ s ∈ Finset.Ico 2 p.K, recCost s) + 50 * Cs * (stateLen + 1) := by
        dsimp only [accT]; rw [hinit_eq]
        simp only [show 1 ≤ p.K by omega, ↓reduceIte, pendCost, List.map_nil, List.sum_nil, List.length_nil, mul_zero, zero_mul, add_zero, zero_add]
      have hRecSum_eq : ∑ s ∈ Finset.Ico 2 p.K, recCost s =
          50 * Cs * (∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s)) +
          50 * Cs * (∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s))) +
          50 * Cs * (∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s)) +
          50 * Cs * ((Finset.Ico 2 p.K).card * (maxSegBits + stateLen + 1)) +
          100 * Cs * (∑ s ∈ Finset.Ico 2 p.K, (encodeNatList (gapDecode (segGs s))).length) +
          50 * Cs * ((∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length) * (stateLen + W + 1)) := by
        dsimp only [recCost, pendCost]
        have hstep : ∀ s ∈ Finset.Ico 2 p.K,
            50 * Cs * ((tmRecElim M).timeOf (ctx, s) + tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
              tmPrepGapChunks.timeOf (kC, segGs s) + maxSegBits + stateLen + 1) +
            (100 * Cs * ((prepGapChunksFn (kC, segGs s)).map (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length)).sum +
              50 * Cs * (prepGapChunksFn (kC, segGs s)).length * (stateLen + W + 1)) =
            50 * Cs * (tmRecElim M).timeOf (ctx, s) +
            50 * Cs * tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
            50 * Cs * tmPrepGapChunks.timeOf (kC, segGs s) +
            50 * Cs * (maxSegBits + stateLen + 1) +
            100 * Cs * (encodeNatList (gapDecode (segGs s))).length +
            50 * Cs * ((chunkLinear kC (segGs s)).length * (stateLen + W + 1)) := by
          intro s hs; rw [hSumEnc_seg s hs, (hSeg_chunks_spec s).1]; ring
        rw [Finset.sum_congr rfl hstep]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul]
        ring
      have hBase_eq2 : baseCost =
          50 * Cs * tmPrepGapChunks.timeOf (kC, baseGaps) + 50 * Cs * (stateLen + 1) +
          100 * Cs * (encodeNatList (Model.primesUpTo (2 * p.L0 - 1))).length +
          50 * Cs * ((chunkLinear kC baseGaps).length * (stateLen + W + 1)) := by
        dsimp only [baseCost, pendCost]
        rw [hSumEnc_base, hBase_chunks_spec.1]; ring
      have hCard_mul : (Finset.Ico 2 p.K).card * (maxSegBits + stateLen + 1) ≤ p.K * maxSegBits + p.K * (stateLen + W + 1) := by
        have h1 := Nat.mul_le_mul_right (maxSegBits + stateLen + 1) hIco_card
        have h2 : p.K * (maxSegBits + stateLen + 1) ≤ p.K * maxSegBits + p.K * (stateLen + W + 1) := by clear * -; nlinarith
        exact le_trans h1 h2
      have hTot_mul : (chunkLinear kC baseGaps).length * (stateLen + W + 1) +
          (∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length) * (stateLen + W + 1) =
          totalChunks * (stateLen + W + 1) := by dsimp only [totalChunks]; ring
      have hSp_fac : peakS ≤ 1000 * Cs * (stateLen + (kC + 1) * W +
          (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
          (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
          tmPrepGapChunks.spaceOf (kC, baseGaps) +
          (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
          maxSegBits) := Nat.mul_le_mul_right _ (by omega)
      refine ⟨?_, le_trans hsp_le hSp_fac⟩
      refine le_trans ht_le ?_
      rw [hAcc0, hBase_eq2, hRecSum_eq]
      have hMul_exp : (totalChunks + p.K + 2) * (stateLen + W + 1) =
          totalChunks * (stateLen + W + 1) + p.K * (stateLen + W + 1) + 2 * (stateLen + W + 1) := by ring
      have hRHS_exp : 1000 * Cs * (
            (encodeNatList (Model.primesUpTo N)).length +
            (totalChunks + p.K + 2) * (stateLen + W + 1) +
            ∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s) +
            ∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)) +
            tmPrepGapChunks.timeOf (kC, baseGaps) +
            ∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s) +
            p.K * maxSegBits) =
          1000 * Cs * (encodeNatList (Model.primesUpTo N)).length +
          1000 * Cs * ((totalChunks + p.K + 2) * (stateLen + W + 1)) +
          1000 * Cs * (∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s)) +
          1000 * Cs * (∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s))) +
          1000 * Cs * tmPrepGapChunks.timeOf (kC, baseGaps) +
          1000 * Cs * (∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s)) +
          1000 * Cs * (p.K * maxSegBits) := by ring
      rw [hRHS_exp, hMul_exp]
      have h100 : 100 * Cs * (encodeNatList (Model.primesUpTo (2 * p.L0 - 1))).length +
          100 * Cs * (∑ s ∈ Finset.Ico 2 p.K, (encodeNatList (gapDecode (segGs s))).length) =
          100 * Cs * (encodeNatList (Model.primesUpTo N)).length := by rw [← mul_add, hSumAllEnc]
      have h50_tot : 50 * Cs * ((chunkLinear kC baseGaps).length * (stateLen + W + 1)) +
          50 * Cs * ((∑ s ∈ Finset.Ico 2 p.K, (chunkLinear kC (segGs s)).length) * (stateLen + W + 1)) =
          50 * Cs * (totalChunks * (stateLen + W + 1)) := by rw [← mul_add, hTot_mul]
      have h50_card : 50 * Cs * ((Finset.Ico 2 p.K).card * (maxSegBits + stateLen + 1)) ≤
          50 * Cs * (p.K * maxSegBits) + 50 * Cs * (p.K * (stateLen + W + 1)) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hCard_mul
      have h50_st : 50 * Cs * (stateLen + 1) ≤ 50 * Cs * (stateLen + W + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h50_le_1000 : ∀ x : ℕ, 50 * Cs * x ≤ 1000 * Cs * x := fun x => Nat.mul_le_mul_right x (by omega)
      have h100_le_1000 : ∀ x : ℕ, 100 * Cs * x ≤ 1000 * Cs * x := fun x => Nat.mul_le_mul_right x (by omega)
      have hDist : 1000 * Cs * (totalChunks * (stateLen + W + 1) + p.K * (stateLen + W + 1) + 2 * (stateLen + W + 1)) =
          1000 * Cs * (totalChunks * (stateLen + W + 1)) + 1000 * Cs * (p.K * (stateLen + W + 1)) +
          2000 * Cs * (stateLen + W + 1) := by ring
      rw [hDist]
      have ha1 := h100_le_1000 (encodeNatList (Model.primesUpTo N)).length
      have ha2 := h50_le_1000 (totalChunks * (stateLen + W + 1))
      have ha3 := h50_le_1000 (p.K * (stateLen + W + 1))
      have ha4 := h50_le_1000 (p.K * maxSegBits)
      have ha5 := h50_le_1000 (∑ s ∈ Finset.Ico 2 p.K, (tmRecElim M).timeOf (ctx, s))
      have ha6 := h50_le_1000 (∑ s ∈ Finset.Ico 2 p.K, tmScanRangeGaps.timeOf (0, (N + 1, segGsRaw s)))
      have ha7 := h50_le_1000 (tmPrepGapChunks.timeOf (kC, baseGaps))
      have ha8 := h50_le_1000 (∑ s ∈ Finset.Ico 2 p.K, tmPrepGapChunks.timeOf (kC, segGs s))
      have ha9 : 50 * Cs * (stateLen + W + 1) + 50 * Cs * (stateLen + W + 1) ≤ 2000 * Cs * (stateLen + W + 1) := by
        have h : 50 * Cs * (stateLen + W + 1) + 50 * Cs * (stateLen + W + 1) = 100 * Cs * (stateLen + W + 1) := by ring
        rw [h]; exact Nat.mul_le_mul_right _ (by omega)
      clear * - h100 h50_tot h50_card h50_st ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9
      omega
    · -- Proof of step invariant `hstep` for `streamTrace_of_measure`:
      rcases hst with ⟨hNst, hkCst, hnsle, hns1, hctxst, hpendLen, hpendMem⟩
      have hStL : (thm1StreamStEnc st).length ≤ stateLen := hStLen_le st ⟨hNst, hkCst, hnsle, hns1, hctxst, hpendLen, hpendMem⟩
      have hState1 : 1 ≤ stateLen := by dsimp only [stateLen]; omega
      have hW1 : 1 ≤ W := by dsimp only [W]; omega
      have hstepBounds := hCs st
      cases hpend : st.2.2 with
      | cons pc rest =>
        have hne : st.2.2.isEmpty = false := by rw [hpend]; rfl
        have hpc_mem : pc ∈ st.2.2 := by rw [hpend]; exact List.mem_cons_self
        rcases hpendMem pc hpc_mem with ⟨hpc0, hpclen, hpcq⟩
        have hChLen_le : (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length ≤ kC * W := by
          have h1 := encodeNatList_gapDecodeAux_length_le hpcq
          have h2 : (natEnc N).length + 1 ≤ W := by dsimp only [W]; omega
          exact le_trans h1 (Nat.mul_le_mul hpclen h2)
        have hFold_pc : pc.tail.foldl (· + ·) (pc.headD 0) ≤ N :=
          foldl_add_le_of_gapDecodeAux_le (pc.headD 0) N pc.tail hpc0 hpcq
        have hGapT : tmGapDecodeChunk.timeOf (pc.headD 0, pc.tail) ≤
            40 * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length + 10 * W + 32 := by
          have h1 := tmGapDecodeChunk_timeOf_le (pc.headD 0) pc.tail
          rw [← encodeNatList_length] at h1
          have h2 : (natEnc (pc.headD 0)).length ≤ W := le_trans (natEnc_length_mono hpc0) (by dsimp only [W]; omega)
          omega
        have hGapS : tmGapDecodeChunk.spaceOf (pc.headD 0, pc.tail) ≤ 6 * W + 2 * stateLen + kC * W + 7 := by
          have h1 := tmGapDecodeChunk_spaceOf_le (pc.headD 0) pc.tail
          rw [← encodeNatList_length] at h1
          have h2 : (natEnc (pc.tail.foldl (· + ·) (pc.headD 0))).length ≤ W := le_trans (natEnc_length_mono hFold_pc) (by dsimp only [W]; omega)
          have h3 : (natEnc (pc.headD 0)).length ≤ W := le_trans (natEnc_length_mono hpc0) (by dsimp only [W]; omega)
          have h4 : (listBitEnc natEnc pc.tail).length ≤ stateLen := by
            have ha : (listBitEnc natEnc pc.tail).length ≤ (natListEnc pc).length := by
              cases pc with
              | nil => simp [natListEnc, listBitEnc]
              | cons x xs =>
                change (listBitEnc natEnc xs).length ≤ (listBitEnc natEnc (x :: xs)).length
                simp only [listBitEnc, List.length_append]; omega
            have hb : (natListEnc pc).length ≤ (listBitEnc natListEnc st.2.2).length := by
              rw [hpend]; simp only [listBitEnc, List.length_append, doubleBits_length]; omega
            have hc : (listBitEnc natListEnc st.2.2).length ≤ (thm1StreamStEnc st).length := by
              dsimp only [thm1StreamStEnc]; simp only [pairBitEnc_length]; omega
            omega
          omega
        have hTS := hstepBounds.1 hne
        simp only [hpend, List.headD_cons] at hTS
        have hRest_suf : rest <:+ st.2.2 := by rw [hpend]; exact List.suffix_cons pc rest
        have hRest_enc : (listBitEnc natListEnc rest).length ≤ 6 * maxSegBits + 4 * maxChunks * (W + 4) + 2 :=
          le_trans (listBitEnc_suffix_le natListEnc hRest_suf) hpendLen
        by_cases hdone : rest.isEmpty && decide (st.1.2.2 = 0)
        · -- Final chunk: halts!
          have hrest_nil : rest = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hdone).1
          have hns0 : st.1.2.2 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hdone).2
          have hstep_eq : thm1StreamStepFn st = .inr (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)) := by
            unfold thm1StreamStepFn thm1StepPlanFn emitGapStepFn
            simp only [hpend, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.headD_cons, List.tail_cons, hdone]
          rw [hstep_eq]
          have hSp_le : Sfun st ≤ peakS := by
            dsimp only [Sfun]; rw [hstep_eq, max_eq_left (Nat.zero_le _)]
            refine le_trans hTS.2 ?_
            have h1 : tmGapDecodeChunk.spaceOf (pc.headD 0, pc.tail) + ((thm1StreamStEnc st).length + 1) +
                (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length ≤ 10 * stateLen + 10 * ((kC + 1) * W) := by
              clear * - hGapS hStL hChLen_le hState1 hW1; nlinarith
            have h2 : Cs * (10 * stateLen + 10 * ((kC + 1) * W)) ≤ peakS := by
              have hle : 10 * (stateLen + (kC + 1) * W) ≤ 50 * (stateLen + (kC + 1) * W +
                (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                tmPrepGapChunks.spaceOf (kC, baseGaps) +
                (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                maxSegBits) := by omega
              dsimp only [peakS]; have := Nat.mul_le_mul_left Cs hle
              clear * - this; nlinarith
            exact le_trans (Nat.mul_le_mul_left Cs h1) h2
          refine ⟨hSp_le, ?_, ?_⟩
          · dsimp only [remOut]; rw [hns0, thm1PrefixPrimes_zero, hpend, hrest_nil]; simp [encodeNatList]
          · dsimp only [Tfun, accT, pendCost]; rw [hstep_eq, hpend]
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hT1 : (tmThm1StreamStep M).timeOf st ≤
                Cs * (41 * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length + 10 * W + stateLen + 33) :=
              le_trans hTS.1 (Nat.mul_le_mul_left Cs (by clear * - hGapT hStL; omega))
            have h1 : 50 * Cs * (stateLen + W + 1) ≤ 50 * Cs * (rest.length + 1) * (stateLen + W + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
            have h2 : 100 * (Cs * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length) ≤
                100 * Cs * ((encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length +
                  (List.map (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length) rest).sum) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left Cs (Nat.le_add_right _ _))
            have hExp : 2 * (Cs * (41 * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length + 10 * W + stateLen + 33)) =
                82 * (Cs * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length) + 20 * (Cs * W) + 2 * (Cs * stateLen) + 66 * Cs := by ring
            have hExp2 : 50 * Cs * (stateLen + W + 1) = 50 * (Cs * stateLen) + 50 * (Cs * W) + 50 * Cs := by ring
            have hCs_ch : (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length ≤ Cs * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hSt_Cs : Cs ≤ Cs * stateLen := Nat.le_mul_of_pos_right Cs (by omega)
            have hW_Cs : Cs ≤ Cs * W := Nat.le_mul_of_pos_right Cs (by omega)
            clear * - hT1 h1 h2 hExp hExp2 hCs_ch hSt_Cs hW_Cs hState1 hW1 hCs1; omega
        · -- Non-final chunk: pops `pc`, emits `ch`, continues with `rest`!
          have hdone_f : (rest.isEmpty && decide (st.1.2.2 = 0)) = false := Bool.eq_false_iff.mpr hdone
          set st' : Thm1StreamState := ((st.1.1, (st.1.2.1, st.1.2.2)), (st.2.1, rest))
          have hstep_eq : thm1StreamStepFn st = .inl (st', encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)) := by
            unfold thm1StreamStepFn thm1StepPlanFn emitGapStepFn
            simp only [hpend, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.headD_cons, List.tail_cons, hdone_f, Bool.false_eq_true]; rfl
          have hInv' : Inv st' := ⟨hNst, hkCst, hnsle, hns1, hctxst, hRest_enc,
            fun q hq => hpendMem q (by rw [hpend]; exact List.mem_cons_of_mem _ hq)⟩
          have hStL' : (thm1StreamStEnc st').length ≤ stateLen := hStLen_le st' hInv'
          rw [hstep_eq]
          have hSp_le : Sfun st ≤ peakS := by
            dsimp only [Sfun]; rw [hstep_eq]
            have hst_pk : stateLen ≤ peakS := by
              have h1 : stateLen ≤ stateLen + (kC + 1) * W +
                (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                tmPrepGapChunks.spaceOf (kC, baseGaps) +
                (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                maxSegBits := by omega
              dsimp only [peakS]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
            refine max_le (le_trans hTS.2 ?_) (le_trans hStL' hst_pk)
            have h1 : tmGapDecodeChunk.spaceOf (pc.headD 0, pc.tail) + ((thm1StreamStEnc st).length + 1) +
                (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length ≤ 10 * stateLen + 10 * ((kC + 1) * W) := by
              clear * - hGapS hStL hChLen_le hState1 hW1; nlinarith
            have h2 : Cs * (10 * stateLen + 10 * ((kC + 1) * W)) ≤ peakS := by
              have hle : 10 * (stateLen + (kC + 1) * W) ≤ 50 * (stateLen + (kC + 1) * W +
                (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                tmPrepGapChunks.spaceOf (kC, baseGaps) +
                (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                maxSegBits) := by omega
              dsimp only [peakS]; have := Nat.mul_le_mul_left Cs hle
              clear * - this; nlinarith
            exact le_trans (Nat.mul_le_mul_left Cs h1) h2
          refine ⟨hSp_le, hInv', ?_, ?_, ?_⟩
          · dsimp only [remOut, st']; rw [hpend, List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          · dsimp only [Φ, st']; rw [hpend, List.length_cons]; omega
          · dsimp only [Tfun, accT, pendCost, st']; rw [hstep_eq, hpend]
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hT1 : (tmThm1StreamStep M).timeOf st ≤
                Cs * (41 * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length + 10 * W + stateLen + 33) :=
              le_trans hTS.1 (Nat.mul_le_mul_left Cs (by clear * - hGapT hStL; omega))
            have hMulR : 50 * Cs * (rest.length + 1) * (stateLen + W + 1) =
                50 * Cs * rest.length * (stateLen + W + 1) + 50 * Cs * (stateLen + W + 1) := by ring
            have hMulC : 100 * Cs * ((encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length +
                (List.map (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length) rest).sum) =
                100 * Cs * (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length +
                100 * Cs * (List.map (fun pc => (encodeNatList (gapDecodeAux (pc.headD 0) pc.tail)).length) rest).sum := by ring
            rw [hMulR, hMulC]
            clear * - hT1 hStL' hState1 hW1 hCs1; nlinarith
      | nil =>
        have he : st.2.2.isEmpty = true := by rw [hpend]; rfl
        have hst_pk : stateLen ≤ peakS := by
          have h1 : stateLen ≤ stateLen + (kC + 1) * W +
            (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
            (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
            tmPrepGapChunks.spaceOf (kC, baseGaps) +
            (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
            maxSegBits := by omega
          dsimp only [peakS]; exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
        by_cases hns0 : st.1.2.2 = 0
        · -- Case 2: `pending = []`, `nextSeg = 0` → immediate halt!
          have hTS := hstepBounds.2.1 he hns0
          have hstep_eq : thm1StreamStepFn st = .inr [] := by
            unfold thm1StreamStepFn thm1StepPlanFn emitGapStepFn
            simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hns0, gapDecodeAux, encodeNatList, List.flatMap_nil]
          rw [hstep_eq]
          refine ⟨by dsimp only [Sfun]; rw [hstep_eq, max_eq_left (Nat.zero_le _)]
                     have h1 : Cs * ((thm1StreamStEnc st).length + 1) ≤ Cs * (2 * stateLen) := Nat.mul_le_mul_left Cs (by clear * - hStL hState1; omega)
                     have h2 : 2 * stateLen ≤ 50 * (stateLen + (kC + 1) * W +
                       (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                       (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                       tmPrepGapChunks.spaceOf (kC, baseGaps) +
                       (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                       maxSegBits) := by omega
                     dsimp only [peakS]
                     have h3 := Nat.mul_le_mul_left Cs h2
                     have h4 : Cs * (50 * (stateLen + (kC + 1) * W +
                       (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                       (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                       tmPrepGapChunks.spaceOf (kC, baseGaps) +
                       (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                       maxSegBits)) = 50 * Cs * (stateLen + (kC + 1) * W +
                       (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                       (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                       tmPrepGapChunks.spaceOf (kC, baseGaps) +
                       (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                       maxSegBits) := by ring
                     exact le_trans hTS.2 (le_trans h1 (h4 ▸ h3)), ?_, ?_⟩
          · dsimp only [remOut]; rw [hns0, thm1PrefixPrimes_zero, hpend]; simp [encodeNatList]
          · dsimp only [Tfun, accT]; rw [hstep_eq]; simp only [List.length_nil]
            have hT1 : (tmThm1StreamStep M).timeOf st ≤ Cs * (stateLen + 1) :=
              le_trans hTS.1 (Nat.mul_le_mul_left Cs (by clear * - hStL; omega))
            have hExp : 50 * Cs * (stateLen + 1) = 2 * (Cs * (stateLen + 1)) + 48 * Cs * (stateLen + 1) := by ring
            have h16 : 16 ≤ 48 * Cs * (stateLen + 1) := by
              have ha : 1 ≤ Cs * (stateLen + 1) := Nat.mul_pos (by omega) (by omega)
              clear * - ha; nlinarith
            clear * - hT1 hExp h16; omega
        · by_cases hns2 : st.1.2.2 ≤ 2
          · -- Case 3: `pending = []`, `nextSeg = 2` → load base segment `[0, 2 * p.L0)`!
            have hns_eq2 : st.1.2.2 = 2 := by omega
            have hTS := hstepBounds.2.2.1 he (by omega) hns2
            rw [hctxst, hBase_eq, hkCst] at hTS
            set st' : Thm1StreamState := ((N, (kC, 0)), (ctx, prepGapChunksFn (kC, baseGaps)))
            have hstep_eq : thm1StreamStepFn st = .inl (st', []) := by
              unfold thm1StreamStepFn thm1StepPlanFn emitGapStepFn
              simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hns0, hns2, gapDecodeAux, encodeNatList, List.flatMap_nil]
              rw [hNst, hkCst, hctxst, hBase_eq]
            have hInv' : Inv st' := ⟨rfl, rfl, Nat.zero_le _, by dsimp only [st']; omega, rfl, hBase_enc_le, fun pc hpc => by
              rcases hBase_chunks_spec.2.2.2 pc hpc with ⟨hp, hlen, hq⟩
              refine ⟨le_trans hp hBase_fold, hlen, fun q hqm => ?_⟩
              have hmem := hq q hqm; rw [gapDecode_primeGapsUpTo_eq] at hmem
              have := (Model.mem_primesUpTo.mp hmem).1; omega⟩
            have hStL' : (thm1StreamStEnc st').length ≤ stateLen := hStLen_le st' hInv'
            rw [hstep_eq]
            have hOut_le_st : (listBitEnc natListEnc (prepGapChunksFn (kC, baseGaps))).length ≤ stateLen :=
              le_trans hBase_enc_le (by dsimp only [stateLen]; omega)
            have hSp_le : Sfun st ≤ peakS := by
              dsimp only [Sfun]; rw [hstep_eq]
              refine max_le (le_trans hTS.2 ?_) (le_trans hStL' hst_pk)
              have h1 : tmPrepGapChunks.spaceOf (kC, baseGaps) + ((thm1StreamStEnc st).length + 1) +
                  (listBitEnc natListEnc (prepGapChunksFn (kC, baseGaps))).length ≤
                  3 * stateLen + tmPrepGapChunks.spaceOf (kC, baseGaps) := by clear * - hStL hOut_le_st hState1; omega
              have h2 : 3 * stateLen + tmPrepGapChunks.spaceOf (kC, baseGaps) ≤
                  50 * (stateLen + (kC + 1) * W +
                    (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                    (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                    tmPrepGapChunks.spaceOf (kC, baseGaps) +
                    (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                    maxSegBits) := by omega
              dsimp only [peakS]; exact le_trans (Nat.mul_le_mul_left Cs h1) (by have := Nat.mul_le_mul_left Cs h2; clear * - this; nlinarith)
            refine ⟨hSp_le, hInv', ?_, ?_, ?_⟩
            · dsimp only [remOut, st']
              rw [List.append_nil, hns_eq2, hpend, thm1PrefixPrimes_zero, thm1PrefixPrimes_two h2L0_N,
                hBase_chunks_spec.2.2.1, gapDecode_primeGapsUpTo_eq]
              simp [encodeNatList]
            · dsimp only [Φ, st']
              rw [hns_eq2, hpend, hBase_chunks_spec.1]
              have hmc : (chunkLinear kC baseGaps).length ≤ maxChunks := le_max_left _ _
              simp only [List.length_nil, zero_mul, zero_add]; omega
            · dsimp only [Tfun, accT, st']; rw [hstep_eq, hpend, hns_eq2]
              simp only [show 1 ≤ 2 by decide, ↓reduceIte, show ¬ 1 ≤ 0 by decide, Finset.Ico_self,
                Finset.Ico_eq_empty_of_le (show 0 ≤ 2 by decide), Finset.sum_empty, List.length_nil,
                pendCost, List.map_nil, List.sum_nil, mul_zero, zero_mul, add_zero, zero_add]
              dsimp only [baseCost, pendCost]
              have hT1 := hTS.1
              clear * - hT1 hStL hStL' hOut_le_st hState1 hCs1; nlinarith
          · -- Case 4: `pending = []`, `3 ≤ nextSeg ≤ p.K` → run `tmRecElim M` on `s = nextSeg - 1`!
            have h3n : 3 ≤ st.1.2.2 := by omega
            set s := st.1.2.2 - 1
            have hs2 : 2 ≤ s := by omega
            have hsK : s < p.K := by omega
            have hs_mem : s ∈ Finset.Ico 2 p.K := Finset.mem_Ico.mpr ⟨hs2, hsK⟩
            have hns_eq : st.1.2.2 = s + 1 := by omega
            have hTS := hstepBounds.2.2.2 he h3n
            dsimp only at hTS
            rw [hctxst, hRec_eq s hs2 hsK, hNst, hkCst] at hTS
            set st' : Thm1StreamState := ((N, (kC, s)), (ctx, prepGapChunksFn (kC, segGs s)))
            have hstep_eq : thm1StreamStepFn st = .inl (st', []) := by
              unfold thm1StreamStepFn thm1StepPlanFn emitGapStepFn
              simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hns0, hns2, gapDecodeAux, encodeNatList, List.flatMap_nil]
              rw [hNst, hkCst, hctxst, hRec_eq s hs2 hsK]
            have hInv' : Inv st' := ⟨rfl, rfl, by dsimp only [st']; omega, by dsimp only [st']; omega, rfl, hSeg_enc_le hs2 hsK, fun pc hpc => by
              rcases (hSeg_chunks_spec s).2.2.2 pc hpc with ⟨hp, hlen, hq⟩
              refine ⟨le_trans hp (hSeg_fold s), hlen, fun q hqm => ?_⟩
              have hmem := hq q hqm; rw [gapDecode_scanRangeGaps, List.mem_filter] at hmem
              have := of_decide_eq_true hmem.2; omega⟩
            have hStL' : (thm1StreamStEnc st').length ≤ stateLen := hStLen_le st' hInv'
            have hSegBits_le : (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length ≤ maxSegBits :=
              le_trans (Finset.le_sup (f := fun s => (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length) hs_mem) (le_max_right _ _)
            have hOut_le_st : (listBitEnc natListEnc (prepGapChunksFn (kC, segGs s))).length ≤ stateLen :=
              le_trans (hSeg_enc_le hs2 hsK) (by dsimp only [stateLen]; omega)
            have hSp_rec : (tmRecElim M).spaceOf (ctx, s) ≤ (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) :=
              Finset.le_sup (f := fun s => (tmRecElim M).spaceOf (ctx, s)) hs_mem
            have hSp_scan : tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)) ≤
                (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) :=
              Finset.le_sup (f := fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) hs_mem
            have hSp_prep : tmPrepGapChunks.spaceOf (kC, segGs s) ≤
                (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) :=
              Finset.le_sup (f := fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) hs_mem
            rw [hstep_eq]
            have hSp_le : Sfun st ≤ peakS := by
              dsimp only [Sfun]; rw [hstep_eq]
              refine max_le (le_trans hTS.2 ?_) (le_trans hStL' hst_pk)
              have h1 : (tmRecElim M).spaceOf (ctx, s) + tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s)) +
                  tmPrepGapChunks.spaceOf (kC, segGs s) + (natListEnc (segGsRaw s)).length + (natListEnc (segGs s)).length +
                  ((thm1StreamStEnc st).length + 1) + (listBitEnc natListEnc (prepGapChunksFn (kC, segGs s))).length ≤
                  3 * stateLen + (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                  (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                  (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) + maxSegBits := by
                clear * - hSp_rec hSp_scan hSp_prep hSegBits_le hStL hOut_le_st hState1; omega
              have h2 : 3 * stateLen + (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                  (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                  (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) + maxSegBits ≤
                  50 * (stateLen + (kC + 1) * W +
                    (Finset.Ico 2 p.K).sup (fun s => (tmRecElim M).spaceOf (ctx, s)) +
                    (Finset.Ico 2 p.K).sup (fun s => tmScanRangeGaps.spaceOf (0, (N + 1, segGsRaw s))) +
                    tmPrepGapChunks.spaceOf (kC, baseGaps) +
                    (Finset.Ico 2 p.K).sup (fun s => tmPrepGapChunks.spaceOf (kC, segGs s)) +
                    maxSegBits) := by omega
              dsimp only [peakS]; exact le_trans (Nat.mul_le_mul_left Cs h1) (by have := Nat.mul_le_mul_left Cs h2; clear * - this; nlinarith)
            refine ⟨hSp_le, hInv', ?_, ?_, ?_⟩
            · dsimp only [remOut, st']
              rw [List.append_nil, hns_eq, hpend, (hSeg_chunks_spec s).2.2.1, ← encodeNatList_append,
                thm1PrefixPrimes_succ_eq_append (by omega) (by omega)]
              simp
            · dsimp only [Φ, st']
              rw [hns_eq, hpend, (hSeg_chunks_spec s).1]
              have hmc : (chunkLinear kC (segGs s)).length ≤ maxChunks :=
                le_trans (Finset.le_sup (f := fun s => (chunkLinear kC (segGs s)).length) hs_mem) (le_max_right _ _)
              simp only [List.length_nil]
              clear * - hmc; nlinarith
            · dsimp only [Tfun, accT, st']; rw [hstep_eq, hpend, hns_eq]
              rw [Finset.sum_Ico_succ_top hs2]
              simp only [show 1 ≤ s + 1 by omega, show 1 ≤ s by omega, ↓reduceIte, List.length_nil,
                pendCost, List.map_nil, List.sum_nil, mul_zero, zero_mul, add_zero, zero_add]
              dsimp only [recCost, pendCost]
              have hT1 := hTS.1
              clear * - hT1 hSegBits_le hStL hStL' hOut_le_st hState1 hCs1; nlinarith
  · -- Small path (`N < thm1ThresholdN0`): halts in 1 step emitting `encodeNatList (Model.primesUpTo N)`!
    have hstep_eq : thm1StreamStepFn (thm1StreamInit N) = .inr (encodeNatList (Model.primesUpTo N)) := by
      unfold thm1StreamStepFn thm1StepPlanFn emitGapStepFn thm1StreamInit
      simp only [hN, ↓reduceIte, List.isEmpty_cons, Bool.not_false, List.headD_cons, List.tail_cons,
        List.isEmpty_nil, decide_true, Bool.and_self]
      rw [gapDecodeAux_zero_eq_gapDecode, gapDecode_primeGapsUpTo_eq]
    exact ⟨Tfun (thm1StreamInit N), Sfun (thm1StreamInit N), StreamTrace.done hstep_eq, fun h => absurd h hN⟩

end PrimeFinTM2.TM2.Main
