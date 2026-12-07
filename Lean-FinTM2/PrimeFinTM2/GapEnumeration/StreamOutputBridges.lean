import PrimeFinTM2.Model.PrimeListEncoding
import PrimeFinTM2.Model.TimeAndWorkSpace
import PrimeFinTM2.Model.MultiplicationInterface
import PrimeFinTM2.Model.MainStatements
import PrimeFinTM2.StackMachine.LoopAndStreamOutput
import PrimeFinTM2.TapeSubroutines.BinaryArithmetic
import PrimeFinTM2.TapeSubroutines.StrippedCounter
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength
import PrimeMTM.MainTheorem

/-!
# Streaming Output Bridges & Bit-Length Asymptotic Transfer

Connects the internal `TM2Spec` / `TM2Spec.streamOut` combinator layer to the top-level
`Turing.FinTM2` statements `Model.LinearTimePrimeEnumeration` and `Model.SublinearTimeGapEnumeration`:

1. **Streaming Output Bridges**:
   - `streamOut_to_tm2ComputableInTimeSpace`: wraps `TM2Spec.streamOut` directly into a
     `TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList f` (exact type required by
     `LinearTimePrimeEnumeration` and `SublinearTimeGapEnumeration`).
   - `streamTrace_of_measure`: well-founded measure helper for building `StreamTrace` proofs.
   - `tmEncodeNatDelim`, `tmEncodeNatListChunk`, `tmEncodeNatListChunkRev`: linear-time,
     linear-space encoders from internal `natEnc` / `listBitEnc natEnc` into
     `encodeNatDelim` / `encodeNatList`.
   - `optNatEnc`, `gapEncodeChunk`, `tmGapEncodeChunk`: linear-time, linear-space incremental gap
     encoder on contiguous ascending prime segments, with exact concatenation & `primeGapsUpTo`
     theorems.
   - `tmGapDecodeChunk`, `tmGapDecodeChunk_outputsInTimeSpace`, and
     `streamOut_gapBlocks_to_tm2ComputableInTimeSpace`: zero-buffer binary prime streaming helper
     converting any ascending gap chunk `(prevPrime, gaps)` into
     `encodeNatList (gapDecodeAux prevPrime gaps)` in `O(|prevPrime| + ∑ (|pᵢ| + 1) + 1)` time and
     `O(max |pᵢ| + |gaps|_bits + 1)` working space (independent of total `O(N)` output length).

2. **Input-Bit-Length `2^k ≤ 2 N` Asymptotic Transfer Lemmas**:
   - `two_pow_encodeNatBool_length_le`: `N < 2^k ≤ 2 * N` for `k = (encodingNatBool.encode N).length`.
   - `log2_div_log3_two_mul_sub_tendsto_zero` & `isBigO_exp_log2_div_log3_two_mul`.
   - `isBigO_bitlen_linear`, `isBigO_bitlen_gapTime`, `isBigO_bitlen_thm2Space`,
     `isBigO_bitlen_thm1Space`.
   - `mulInTime_gives_mulTimeBound`: extracts a `TM2ComputableInTime` multiplier `M` with
     `(fun k => (mulTimeBound M k : ℝ)) =O[atTop] (fun k => (k : ℝ) * (Real.log k) ^ (1 - κ))`.
-/

open Turing Computability StateTransition Asymptotics Filter Real
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg
open PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Exact `TM2Spec.streamOut` → `TM2ComputableInTimeSpace` Bridges -/

/-- General bridge lifting `TM2Spec.streamOut` (whose target is `eb ∘ f`) into a genuine
`TM2ComputableInTimeSpace ea eb f`. -/
noncomputable def streamOut_to_tm2ComputableInTimeSpace_gen
    {α β S αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {es : S → List Bool}
    {init : α → S} {step : S → (S × List βΓ) ⊕ List βΓ}
    (f : α → β)
    (M_init : TM2Spec ea es init)
    (M_step : TM2Spec es (streamStepEnc es) step)
    (stepTotalT stepPeakS : S → ℕ)
    (htrace : ∀ a,
      StreamTrace step
        (fun st => 2 * M_step.timeOf st +
          2 * (match step st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
          4 * (match step st with | .inl (st', _) => (es st').length | .inr _ => 0) + 16)
        (fun st => max (M_step.spaceOf st)
          (match step st with | .inl (st', _) => (es st').length | .inr _ => 0))
        (init a) (eb (f a)) (stepTotalT (init a)) (stepPeakS (init a)))
    (time space : ℕ → ℕ)
    (hTime : ∀ a,
      2 * M_init.timeOf a + 4 * (ea a).length + 4 * (es (init a)).length +
        stepTotalT (init a) + 16 ≤ time (ea a).length)
    (hSpace : ∀ a,
      max (M_init.spaceOf a) (max (stepPeakS (init a)) (max (ea a).length (es (init a)).length)) + 1 ≤
        space (ea a).length) :
    TM2ComputableInTimeSpace ea eb f :=
  let raw := TM2Spec.streamOut (fun a => eb (f a)) M_init M_step stepTotalT stepPeakS htrace
    time space hTime hSpace
  { tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    space := raw.space
    outputsFun := raw.outputsFun }

/-- Exact `TM2Spec.streamOut` → `TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList f`
bridge matching the exact machine type required by `Model.LinearTimePrimeEnumeration` and
`Model.SublinearTimeGapEnumeration`. -/
noncomputable def streamOut_to_tm2ComputableInTimeSpace
    {S : Type} {es : S → List Bool}
    {init : ℕ → S} {step : S → (S × List (Option Bool)) ⊕ List (Option Bool)}
    (f : ℕ → List ℕ)
    (M_init : TM2Spec encodingNatBool.encode es init)
    (M_step : TM2Spec es (streamStepEnc es) step)
    (stepTotalT stepPeakS : S → ℕ)
    (htrace : ∀ N,
      StreamTrace step
        (fun st => 2 * M_step.timeOf st +
          2 * (match step st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
          4 * (match step st with | .inl (st', _) => (es st').length | .inr _ => 0) + 16)
        (fun st => max (M_step.spaceOf st)
          (match step st with | .inl (st', _) => (es st').length | .inr _ => 0))
        (init N) (encodeNatList (f N)) (stepTotalT (init N)) (stepPeakS (init N)))
    (time space : ℕ → ℕ)
    (hTime : ∀ N,
      2 * M_init.timeOf N + 4 * (encodingNatBool.encode N).length + 4 * (es (init N)).length +
        stepTotalT (init N) + 16 ≤ time (encodingNatBool.encode N).length)
    (hSpace : ∀ N,
      max (M_init.spaceOf N) (max (stepPeakS (init N))
        (max (encodingNatBool.encode N).length (es (init N)).length)) + 1 ≤
        space (encodingNatBool.encode N).length) :
    TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList f :=
  let raw := TM2Spec.streamOut (fun N => encodeNatList (f N)) M_init M_step stepTotalT stepPeakS
    (fun N => by convert htrace N using 1 <;> (funext st; cases step st <;> rfl))
    time space hTime hSpace
  { tm := raw.tm
    inputAlphabet := raw.inputAlphabet
    outputAlphabet := raw.outputAlphabet
    time := raw.time
    space := raw.space
    outputsFun := raw.outputsFun }

/-- Well-founded measure induction for building `StreamTrace` certificates with accumulated
time and peak-space bounds (allowing non-uniform per-step costs via `accT`). -/
theorem streamTrace_of_measure
    {S outΓ : Type} {step : S → (S × List outΓ) ⊕ List outΓ}
    {T Sp : S → ℕ} (I : S → Prop) (Φ : S → ℕ) (remOut : S → List outΓ)
    (accT : S → ℕ) (peakS : ℕ)
    (hstep : ∀ st, I st →
      Sp st ≤ peakS ∧
      match step st with
      | .inr ch => ch = remOut st ∧ T st ≤ accT st
      | .inl (st', ch) =>
          I st' ∧ remOut st' ++ ch = remOut st ∧ Φ st' < Φ st ∧ T st + accT st' ≤ accT st) :
    ∀ st, I st → ∃ t sp, t ≤ accT st ∧ sp ≤ peakS ∧ StreamTrace step T Sp st (remOut st) t sp := by
  intro st hst
  generalize hn : Φ st = n
  induction n using Nat.strong_induction_on generalizing st with
  | h n ih =>
    rcases hstep st hst with ⟨hSp, hcase⟩
    cases hs : step st with
    | inr ch =>
      rw [hs] at hcase
      rcases hcase with ⟨rfl, hT⟩
      exact ⟨T st, Sp st, hT, hSp, StreamTrace.done hs⟩
    | inl pair =>
      rcases pair with ⟨st', ch⟩
      rw [hs] at hcase
      rcases hcase with ⟨hst', hrem, hlt, hT⟩
      rcases ih (Φ st') (hn ▸ hlt) st' hst' rfl with ⟨t', sp', ht', hsp', htr'⟩
      refine ⟨T st + t', max (Sp st) sp', by omega, max_le hSp hsp', ?_⟩
      rw [← hrem]
      exact StreamTrace.more hs htr'

/-! ## Section 2: Linear-Time `tmEncodeNatDelim` & `tmEncodeNatListChunk` -/

private inductive EncNatK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype EncNatK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def encNatΓ : EncNatK → Type
  | .kIn => Bool
  | .kTmp => Bool
  | .kOut => Option Bool

private def encNatSl : Slot (Option Bool) Bool where
  get x := x
  set _ y := y
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma encNat_workSpace (v : Option Bool) (sIn sTmp : List Bool) (sOut : List (Option Bool)) :
    storeWorkSpace EncNatK.kIn EncNatK.kOut
      (⟨v, fun k => match k with | .kIn => sIn | .kTmp => sTmp | .kOut => sOut⟩ :
        Store encNatΓ (Option Bool)) = sTmp.length := by
  have hfilt : (Finset.univ.filter (fun k : EncNatK => k ≠ EncNatK.kIn ∧ k ≠ EncNatK.kOut)) =
      {.kTmp} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_singleton]

private def encNatDelimProg : Prog Unit encNatΓ (Option Bool) :=
  .seq (transferMapStackProg EncNatK.kIn EncNatK.kTmp _root_.id encNatSl)
    (.seq (.act (.push EncNatK.kOut (fun _ => none) .done))
      (transferMapStackProg EncNatK.kTmp EncNatK.kOut Option.some encNatSl))

private lemma encNatDelimProg_runsWithin (n : ℕ) :
    RunsWithin EncNatK.kIn EncNatK.kOut (fun _ => encNatDelimProg) encNatDelimProg
      (initStore EncNatK.kIn (none : Option Bool) ((natEnc n).map (Equiv.refl Bool)))
      (4 * (natEnc n).length + 5) 0 (natEnc n).length
      (haltStore EncNatK.kOut (none : Option Bool)
        ((encodeNatDelim n).map (Equiv.refl (Option Bool)))) := by
  set l := natEnc n
  let s0 : Store encNatΓ (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => l | .kTmp => [] | .kOut => []⟩
  let s1 : Store encNatΓ (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => [] | .kTmp => l.reverse | .kOut => []⟩
  let s2 : Store encNatΓ (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => [] | .kTmp => l.reverse | .kOut => [none]⟩
  let s3 : Store encNatΓ (Option Bool) :=
    ⟨none, fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => encodeNatDelim n⟩
  have hs0 : initStore EncNatK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hs3 : s3 = haltStore EncNatK.kOut (none : Option Bool)
      ((encodeNatDelim n).map (Equiv.refl (Option Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r1 : RunsWithin EncNatK.kIn EncNatK.kOut (fun _ => encNatDelimProg)
      (transferMapStackProg EncNatK.kIn EncNatK.kTmp _root_.id encNatSl)
      s0 (2 * l.length + 2) 0 l.length s1 := by
    have hr := transferMapStackProg_spec (k₀ := EncNatK.kIn) (k₁ := EncNatK.kOut)
      (body := fun _ => encNatDelimProg) EncNatK.kIn EncNatK.kTmp (by decide) _root_.id encNatSl s0
    have hws0 : storeWorkSpace EncNatK.kIn EncNatK.kOut s0 = 0 := by rw [encNat_workSpace]; rfl
    have hlen0 : (s0.stk EncNatK.kIn).length = l.length := rfl
    have hcond : ¬ ((EncNatK.kIn ≠ EncNatK.kIn ∧ EncNatK.kIn ≠ EncNatK.kOut) ∨
        EncNatK.kTmp = EncNatK.kIn ∨ EncNatK.kTmp = EncNatK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen0] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  have r2 : RunsWithin EncNatK.kIn EncNatK.kOut (fun _ => encNatDelimProg)
      (.act (.push EncNatK.kOut (fun _ => none) .done)) s1 1 0 l.length s2 := by
    have hrun : (Action.push (Γ := encNatΓ) (σ := Option Bool) EncNatK.kOut (fun _ => none) .done).run s1 = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s1, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s1
      (by rw [encNat_workSpace]; simp) (by rw [hrun, encNat_workSpace]; simp)
  have r3 : RunsWithin EncNatK.kIn EncNatK.kOut (fun _ => encNatDelimProg)
      (transferMapStackProg EncNatK.kTmp EncNatK.kOut Option.some encNatSl)
      s2 (2 * l.length + 2) 0 l.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := EncNatK.kIn) (k₁ := EncNatK.kOut)
      (body := fun _ => encNatDelimProg) EncNatK.kTmp EncNatK.kOut (by decide) Option.some encNatSl s2
    have hws2 : storeWorkSpace EncNatK.kIn EncNatK.kOut s2 = l.length := by rw [encNat_workSpace]; simp
    have hlen2 : (s2.stk EncNatK.kTmp).length = l.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, encodeNatDelim, l, Function.update, List.map_reverse]
  rw [hs0, ← hs3]
  exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)

/-- Linear-time, linear-space delimiter encoder `n ↦ encodeNatDelim n`
(`natEnc n` over `Bool` → `encodeNatDelim n` over `Option Bool`). -/
noncomputable def tmEncodeNatDelim : TM2Spec natEnc _root_.id encodeNatDelim :=
  TM2Spec.of_stackProg
    (K := EncNatK) (Γ := encNatΓ) (σ := Option Bool) (P := Unit)
    natEnc _root_.id encodeNatDelim .kIn .kOut none
    (Equiv.refl Bool) (Equiv.refl (Option Bool)) (fun _ => encNatDelimProg) ()
    (fun _ => ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨by decide, trivial⟩, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun n => 4 * (natEnc n).length + 5) 0 (fun n => (natEnc n).length)
    encNatDelimProg_runsWithin

lemma tmEncodeNatDelim_timeOf_le (n : ℕ) :
    tmEncodeNatDelim.timeOf n ≤ 4 * (natEnc n).length + 7 := le_rfl

lemma tmEncodeNatDelim_spaceOf_le (n : ℕ) :
    tmEncodeNatDelim.spaceOf n ≤ 3 * (natEnc n).length + 2 := by
  change (natEnc n).length + 0 + 1 + (natEnc n).length + (encodeNatDelim n).length ≤ _
  simp only [encodeNatDelim, List.length_append, List.length_map, List.length_singleton]
  dsimp only [natEnc]
  omega

/-- Bit-pair encoding of `List (Option Bool)`: `some b ↦ [false, b]`, `none ↦ [true, false]`.
Matches `listBitEnc natEnc L` identically on `encodeNatList L`! -/
private def encodeOptPairs : List (Option Bool) → List Bool
  | [] => []
  | some b :: ys => false :: b :: encodeOptPairs ys
  | none :: ys => true :: false :: encodeOptPairs ys

private lemma encodeOptPairs_append (u v : List (Option Bool)) :
    encodeOptPairs (u ++ v) = encodeOptPairs u ++ encodeOptPairs v := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [encodeOptPairs, ih]
    | some b => simp [encodeOptPairs, ih]

private lemma encodeOptPairs_map_some (bs : List Bool) :
    encodeOptPairs (bs.map Option.some) = doubleBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encodeOptPairs, doubleBits, ih]

private lemma encodeOptPairs_encodeNatDelim (n : ℕ) :
    encodeOptPairs (encodeNatDelim n) = doubleBits (natEnc n) ++ [true, false] := by
  unfold encodeNatDelim
  rw [encodeOptPairs_append, encodeOptPairs_map_some]
  rfl

private lemma encodeOptPairs_encodeNatList (L : List ℕ) :
    encodeOptPairs (encodeNatList L) = listBitEnc natEnc L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change encodeOptPairs (encodeNatDelim x ++ encodeNatList xs) = _
    rw [encodeOptPairs_append, encodeOptPairs_encodeNatDelim, ih, listBitEnc, List.append_assoc]

lemma listBitEnc_natEnc_length_eq_two_mul_encodeNatList (L : List ℕ) :
    (listBitEnc natEnc L).length = 2 * (encodeNatList L).length := by
  rw [listBitEnc_length, encodeNatList_length]
  dsimp only [natEnc]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

private inductive EncListK | kIn | kRev | kOut deriving DecidableEq
private instance : Fintype EncListK where
  elems := {.kIn, .kRev, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def encListΓ : EncListK → Type
  | .kIn => Bool
  | .kRev => Option Bool
  | .kOut => Option Bool

private abbrev EncListσ := Option (Option Bool) × Bool × Bool

private def encListSl : Slot EncListσ (Option Bool) where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma encList_workSpace (v : EncListσ) (sIn : List Bool) (sRev sOut : List (Option Bool)) :
    storeWorkSpace EncListK.kIn EncListK.kOut
      (⟨v, fun k => match k with | .kIn => sIn | .kRev => sRev | .kOut => sOut⟩ :
        Store encListΓ EncListσ) = sRev.length := by
  have hfilt : (Finset.univ.filter (fun k : EncListK => k ≠ EncListK.kIn ∧ k ≠ EncListK.kOut)) =
      {.kRev} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_singleton]

private def encListPopPairAct (dst : EncListK) (hdst : encListΓ dst = Option Bool) :
    Action encListΓ EncListσ :=
  .pop .kIn (fun _ o => (none, false, o.getD true))
    (.pop .kIn (fun v o => (some o, false, v.2.2))
      (.push dst (fun v => cast hdst.symm (if v.2.2 then none else v.1.getD none))
        (.peek .kIn (fun _ o => (none, o.isSome, false)) .done)))

private lemma encListLoop_kRev_spec (body : Unit → Prog Unit encListΓ EncListσ)
    (ys acc : List (Option Bool)) (B : ℕ) (hB : ys.length + acc.length ≤ B) :
    RunsWithin EncListK.kIn EncListK.kOut body
      (.loop (fun v => v.2.1) (.act (encListPopPairAct .kRev rfl)))
      ⟨(none, (encodeOptPairs ys).head?.isSome, false),
        fun k => match k with | .kIn => encodeOptPairs ys | .kRev => acc | .kOut => []⟩
      (2 * ys.length + 1) 0 B
      ⟨(none, false, false),
        fun k => match k with | .kIn => [] | .kRev => ys.reverse ++ acc | .kOut => []⟩ := by
  induction ys generalizing acc with
  | nil =>
    exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [encList_workSpace]; simp at hB ⊢; omega)
  | cons y ys ih =>
    have hhead : (encodeOptPairs (y :: ys)).head?.isSome = true := by
      cases y <;> rfl
    let st0 : Store encListΓ EncListσ :=
      ⟨(none, true, false), fun k => match k with | .kIn => encodeOptPairs (y :: ys) | .kRev => acc | .kOut => []⟩
    let st1 : Store encListΓ EncListσ :=
      ⟨(none, (encodeOptPairs ys).head?.isSome, false),
        fun k => match k with | .kIn => encodeOptPairs ys | .kRev => y :: acc | .kOut => []⟩
    have hstep : (encListPopPairAct .kRev rfl).run st0 = st1 := by
      cases y with
      | none =>
        dsimp only [encListPopPairAct, Action.run, st0, encodeOptPairs]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      | some b =>
        dsimp only [encListPopPairAct, Action.run, st0, encodeOptPairs]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin EncListK.kIn EncListK.kOut body
        (.act (encListPopPairAct .kRev rfl)) st0 1 0 B st1 := by
      rw [← hstep]
      exact RunsWithin.act_le _ st0
        (by rw [encList_workSpace]; simp at hB ⊢; omega)
        (by rw [hstep, encList_workSpace]; simp at hB ⊢; omega)
    have rRest := ih (y :: acc) (by simp at hB ⊢; omega)
    have happ : ys.reverse ++ (y :: acc) = (y :: ys).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ] at rRest
    simpa [hhead, st0] using
      (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
        (by simp; omega) (by simp) (by simp)

private lemma encListLoop_kOut_spec (body : Unit → Prog Unit encListΓ EncListσ)
    (ys acc : List (Option Bool)) :
    RunsWithin EncListK.kIn EncListK.kOut body
      (.loop (fun v => v.2.1) (.act (encListPopPairAct .kOut rfl)))
      ⟨(none, (encodeOptPairs ys).head?.isSome, false),
        fun k => match k with | .kIn => encodeOptPairs ys | .kRev => [] | .kOut => acc⟩
      (2 * ys.length + 1) 0 0
      ⟨(none, false, false),
        fun k => match k with | .kIn => [] | .kRev => [] | .kOut => ys.reverse ++ acc⟩ := by
  induction ys generalizing acc with
  | nil =>
    exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [encList_workSpace]; rfl)
  | cons y ys ih =>
    have hhead : (encodeOptPairs (y :: ys)).head?.isSome = true := by
      cases y <;> rfl
    let st0 : Store encListΓ EncListσ :=
      ⟨(none, true, false), fun k => match k with | .kIn => encodeOptPairs (y :: ys) | .kRev => [] | .kOut => acc⟩
    let st1 : Store encListΓ EncListσ :=
      ⟨(none, (encodeOptPairs ys).head?.isSome, false),
        fun k => match k with | .kIn => encodeOptPairs ys | .kRev => [] | .kOut => y :: acc⟩
    have hstep : (encListPopPairAct .kOut rfl).run st0 = st1 := by
      cases y with
      | none =>
        dsimp only [encListPopPairAct, Action.run, st0, encodeOptPairs]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      | some b =>
        dsimp only [encListPopPairAct, Action.run, st0, encodeOptPairs]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
    have r1 : RunsWithin EncListK.kIn EncListK.kOut body
        (.act (encListPopPairAct .kOut rfl)) st0 1 0 0 st1 := by
      rw [← hstep]
      exact RunsWithin.act_le _ st0 (by rw [encList_workSpace]; rfl) (by rw [hstep, encList_workSpace]; rfl)
    have rRest := ih (y :: acc)
    have happ : ys.reverse ++ (y :: acc) = (y :: ys).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [happ] at rRest
    simpa [hhead, st0] using
      (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
        (by simp; omega) (by simp) (by simp)

private def encListChunkProg : Prog Unit encListΓ EncListσ :=
  .seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act (encListPopPairAct .kRev rfl)))
      (transferMapStackProg EncListK.kRev EncListK.kOut _root_.id encListSl))

private lemma encListChunkProg_runsWithin (L : List ℕ) :
    RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkProg) encListChunkProg
      (initStore EncListK.kIn (none, false, false) ((listBitEnc natEnc L).map (Equiv.refl Bool)))
      (4 * (encodeNatList L).length + 4) 0 (encodeNatList L).length
      (haltStore EncListK.kOut (none, false, false)
        ((encodeNatList L).map (Equiv.refl (Option Bool)))) := by
  set ys := encodeNatList L
  have hin : listBitEnc natEnc L = encodeOptPairs ys := (encodeOptPairs_encodeNatList L).symm
  let s0 : Store encListΓ EncListσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => encodeOptPairs ys | .kRev => [] | .kOut => []⟩
  let s1 : Store encListΓ EncListσ :=
    ⟨(none, (encodeOptPairs ys).head?.isSome, false),
      fun k => match k with | .kIn => encodeOptPairs ys | .kRev => [] | .kOut => []⟩
  let s2 : Store encListΓ EncListσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kRev => ys.reverse | .kOut => []⟩
  let s3 : Store encListΓ EncListσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kRev => [] | .kOut => ys⟩
  have hs0 : initStore EncListK.kIn (none, false, false)
      ((listBitEnc natEnc L).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [hin]
  have hs3 : s3 = haltStore EncListK.kOut (none, false, false)
      (ys.map (Equiv.refl (Option Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r0 : RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkProg)
      (.act (.peek .kIn (fun _ o => (none, o.isSome, false)) .done)) s0 1 0 ys.length s1 := by
    have hrun : (Action.peek (Γ := encListΓ) (σ := EncListσ) .kIn
        (fun _ o => (none, o.isSome, false)) .done).run s0 = s1 := rfl
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [encList_workSpace]; simp) (by rw [hrun, encList_workSpace]; simp)
  have r1 : RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkProg)
      (.loop (fun v => v.2.1) (.act (encListPopPairAct .kRev rfl)))
      s1 (2 * ys.length + 1) 0 ys.length s2 := by
    simpa [s1, s2] using encListLoop_kRev_spec (fun _ => encListChunkProg) ys [] ys.length (by simp)
  have r2 : RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkProg)
      (transferMapStackProg EncListK.kRev EncListK.kOut _root_.id encListSl)
      s2 (2 * ys.length + 2) 0 ys.length s3 := by
    have hr := transferMapStackProg_spec (k₀ := EncListK.kIn) (k₁ := EncListK.kOut)
      (body := fun _ => encListChunkProg) EncListK.kRev EncListK.kOut (by decide) _root_.id encListSl s2
    have hws2 : storeWorkSpace EncListK.kIn EncListK.kOut s2 = ys.length := by rw [encList_workSpace]; simp
    have hlen2 : (s2.stk EncListK.kRev).length = ys.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  rw [hs0, ← hs3]
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

/-- Linear-time, linear-space list chunk encoder `L ↦ encodeNatList L`
(`listBitEnc natEnc L` over `Bool` → `encodeNatList L` over `Option Bool`). -/
noncomputable def tmEncodeNatListChunk : TM2Spec (listBitEnc natEnc) _root_.id encodeNatList :=
  TM2Spec.of_stackProg
    (K := EncListK) (Γ := encListΓ) (σ := EncListσ) (P := Unit)
    (listBitEnc natEnc) _root_.id encodeNatList .kIn .kOut (none, false, false)
    (Equiv.refl Bool) (Equiv.refl (Option Bool)) (fun _ => encListChunkProg) ()
    (fun _ => ⟨trivial, ⟨⟨by decide, trivial⟩, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun L => 4 * (encodeNatList L).length + 4) 0 (fun L => (encodeNatList L).length)
    encListChunkProg_runsWithin

lemma tmEncodeNatListChunk_timeOf_le (L : List ℕ) :
    tmEncodeNatListChunk.timeOf L ≤ 2 * (listBitEnc natEnc L).length + 6 := by
  change 4 * (encodeNatList L).length + 4 + 2 ≤ _
  rw [listBitEnc_natEnc_length_eq_two_mul_encodeNatList]
  omega

lemma tmEncodeNatListChunk_spaceOf_le (L : List ℕ) :
    tmEncodeNatListChunk.spaceOf L ≤ 2 * (listBitEnc natEnc L).length + 1 := by
  change (encodeNatList L).length + 0 + 1 + (listBitEnc natEnc L).length + (encodeNatList L).length ≤ _
  rw [listBitEnc_natEnc_length_eq_two_mul_encodeNatList]
  omega

private def encListChunkRevProg : Prog Unit encListΓ EncListσ :=
  .seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false)) .done))
    (.loop (fun v => v.2.1) (.act (encListPopPairAct .kOut rfl)))

private lemma encListChunkRevProg_runsWithin (L : List ℕ) :
    RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkRevProg) encListChunkRevProg
      (initStore EncListK.kIn (none, false, false) ((listBitEnc natEnc L).map (Equiv.refl Bool)))
      (2 * (encodeNatList L).length + 2) 0 0
      (haltStore EncListK.kOut (none, false, false)
        ((encodeNatList L).reverse.map (Equiv.refl (Option Bool)))) := by
  set ys := encodeNatList L
  have hin : listBitEnc natEnc L = encodeOptPairs ys := (encodeOptPairs_encodeNatList L).symm
  let s0 : Store encListΓ EncListσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => encodeOptPairs ys | .kRev => [] | .kOut => []⟩
  let s1 : Store encListΓ EncListσ :=
    ⟨(none, (encodeOptPairs ys).head?.isSome, false),
      fun k => match k with | .kIn => encodeOptPairs ys | .kRev => [] | .kOut => []⟩
  let s2 : Store encListΓ EncListσ :=
    ⟨(none, false, false), fun k => match k with | .kIn => [] | .kRev => [] | .kOut => ys.reverse⟩
  have hs0 : initStore EncListK.kIn (none, false, false)
      ((listBitEnc natEnc L).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [hin]
  have hs2 : s2 = haltStore EncListK.kOut (none, false, false)
      (ys.reverse.map (Equiv.refl (Option Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r0 : RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkRevProg)
      (.act (.peek .kIn (fun _ o => (none, o.isSome, false)) .done)) s0 1 0 0 s1 := by
    have hrun : (Action.peek (Γ := encListΓ) (σ := EncListσ) .kIn
        (fun _ o => (none, o.isSome, false)) .done).run s0 = s1 := rfl
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [encList_workSpace]; rfl) (by rw [hrun, encList_workSpace]; rfl)
  have r1 : RunsWithin EncListK.kIn EncListK.kOut (fun _ => encListChunkRevProg)
      (.loop (fun v => v.2.1) (.act (encListPopPairAct .kOut rfl)))
      s1 (2 * ys.length + 1) 0 0 s2 := by
    simpa [s1, s2] using encListLoop_kOut_spec (fun _ => encListChunkRevProg) ys []
  rw [hs0, ← hs2]
  exact (r0.seq r1).mono (by omega) (by simp) (by simp)

/-- Zero-workspace reversed chunk encoder `L ↦ (encodeNatList L).reverse` (ready for direct
inclusion inside `streamStepEnc`!). -/
noncomputable def tmEncodeNatListChunkRev :
    TM2Spec (listBitEnc natEnc) _root_.id (fun L => (encodeNatList L).reverse) :=
  TM2Spec.of_stackProg
    (K := EncListK) (Γ := encListΓ) (σ := EncListσ) (P := Unit)
    (listBitEnc natEnc) _root_.id (fun L => (encodeNatList L).reverse) .kIn .kOut (none, false, false)
    (Equiv.refl Bool) (Equiv.refl (Option Bool)) (fun _ => encListChunkRevProg) ()
    (fun _ => ⟨trivial, ⟨by decide, trivial⟩⟩)
    (fun _ => ⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩)
    (fun L => 2 * (encodeNatList L).length + 2) 0 (fun _ => 0)
    encListChunkRevProg_runsWithin

lemma tmEncodeNatListChunkRev_timeOf_le (L : List ℕ) :
    tmEncodeNatListChunkRev.timeOf L ≤ (listBitEnc natEnc L).length + 4 := by
  change 2 * (encodeNatList L).length + 2 + 2 ≤ _
  rw [listBitEnc_natEnc_length_eq_two_mul_encodeNatList]

lemma tmEncodeNatListChunkRev_spaceOf_le (L : List ℕ) :
    tmEncodeNatListChunkRev.spaceOf L ≤ 2 * (listBitEnc natEnc L).length + 1 := by
  change 0 + 0 + 1 + (listBitEnc natEnc L).length + (encodeNatList L).reverse.length ≤ _
  rw [List.length_reverse, listBitEnc_natEnc_length_eq_two_mul_encodeNatList]
  omega

/-! ## Section 3: Incremental Gap Encoding Across Segments (`gapEncodeChunk`, `tmGapEncodeChunk`) -/

/-- Canonical self-delimiting bit encoding for `Option ℕ`: `none ↦ [false]`, `some p ↦ true :: natEnc p`. -/
def optNatEnc : Option ℕ → List Bool
  | none => [false]
  | some p => true :: natEnc p

lemma optNatEnc_length (o : Option ℕ) :
    (optNatEnc o).length = match o with | none => 1 | some p => (natEnc p).length + 1 := by
  cases o <;> rfl

/-- Incremental gap encoder on a contiguous ascending segment `ps` given previous prime `prevOpt`. -/
def gapEncodeChunk : Option ℕ → List ℕ → Option ℕ × List ℕ
  | prevOpt, [] => (prevOpt, [])
  | none, p :: ps => (some (ps.getLastD p), p :: gapEncodeAux p ps)
  | some prev, p :: ps => (some (ps.getLastD p), (p - prev) :: gapEncodeAux p ps)

private lemma gapEncodeAux_append (prev : ℕ) (xs ys : List ℕ) :
    gapEncodeAux prev (xs ++ ys) =
      gapEncodeAux prev xs ++ gapEncodeAux (xs.getLastD prev) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, gapEncodeAux, List.getLastD_cons]
    rw [ih x]

private lemma getLastD_append (d : ℕ) (xs ys : List ℕ) :
    (xs ++ ys).getLastD d = ys.getLastD (xs.getLastD d) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

/-- Concatenation homomorphism for `gapEncodeChunk`: running across `ps₁` then `ps₂` equals
running across `ps₁ ++ ps₂`. -/
theorem gapEncodeChunk_append (prevOpt : Option ℕ) (ps₁ ps₂ : List ℕ) :
    gapEncodeChunk prevOpt (ps₁ ++ ps₂) =
      let r₁ := gapEncodeChunk prevOpt ps₁
      let r₂ := gapEncodeChunk r₁.1 ps₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  cases ps₁ with
  | nil => simp [gapEncodeChunk]
  | cons p ps =>
    cases prevOpt with
    | none =>
      cases ps₂ with
      | nil => simp [gapEncodeChunk]
      | cons q qs =>
        simp only [List.cons_append, gapEncodeChunk, gapEncodeAux_append, getLastD_append,
          List.getLastD_cons, gapEncodeAux]
    | some prev =>
      cases ps₂ with
      | nil => simp [gapEncodeChunk]
      | cons q qs =>
        simp only [List.cons_append, gapEncodeChunk, gapEncodeAux_append, getLastD_append,
          List.getLastD_cons, gapEncodeAux]

/-- Starting from `none` on `primesUpTo N` yields `primeGapsUpTo N`. -/
theorem gapEncodeChunk_primesUpTo (N : ℕ) :
    (gapEncodeChunk none (primesUpTo N)).2 = primeGapsUpTo N := by
  unfold primeGapsUpTo
  cases primesUpTo N <;> rfl

/-- Folding `gapEncodeChunk` across contiguous ascending segments yields `gapEncodeChunk` on
their concatenation. -/
theorem gapEncodeChunk_fold (prevOpt : Option ℕ) (segs : List (List ℕ)) :
    segs.foldl (fun (st : Option ℕ × List ℕ) seg =>
      let r := gapEncodeChunk st.1 seg
      (r.1, st.2 ++ r.2)) (prevOpt, []) =
    gapEncodeChunk prevOpt segs.flatten := by
  have hgen : ∀ (acc : List ℕ) (pOpt : Option ℕ) (ss : List (List ℕ)),
      ss.foldl (fun (st : Option ℕ × List ℕ) seg =>
        let r := gapEncodeChunk st.1 seg
        (r.1, st.2 ++ r.2)) (pOpt, acc) =
      let r := gapEncodeChunk pOpt ss.flatten
      (r.1, acc ++ r.2) := by
    intro acc pOpt ss
    induction ss generalizing acc pOpt with
    | nil => simp [gapEncodeChunk]
    | cons s ss ih =>
      simp only [List.foldl_cons, List.flatten_cons]
      rw [ih, gapEncodeChunk_append]
      simp [List.append_assoc]
  simpa using hgen [] prevOpt segs

lemma gapEncodeAux_bitlen_le (prev : ℕ) (ps : List ℕ) :
    (listBitEnc natEnc (gapEncodeAux prev ps)).length ≤ (listBitEnc natEnc ps).length := by
  induction ps generalizing prev with
  | nil => simp [gapEncodeAux]
  | cons p ps ih =>
    simp only [gapEncodeAux, listBitEnc_length, List.map_cons, List.sum_cons]
    have hsub := natEnc_length_sub_le p prev
    have hrest := ih p
    rw [listBitEnc_length, listBitEnc_length] at hrest
    omega

lemma gapEncodeChunk_bitlen_le (prevOpt : Option ℕ) (ps : List ℕ) :
    (listBitEnc natEnc (gapEncodeChunk prevOpt ps).2).length ≤ (listBitEnc natEnc ps).length := by
  cases ps with
  | nil => simp [gapEncodeChunk]
  | cons p ps =>
    cases prevOpt with
    | none =>
      simp only [gapEncodeChunk, listBitEnc_length, List.map_cons, List.sum_cons]
      have hrest := gapEncodeAux_bitlen_le p ps
      rw [listBitEnc_length, listBitEnc_length] at hrest
      omega
    | some prev =>
      simp only [gapEncodeChunk, listBitEnc_length, List.map_cons, List.sum_cons]
      have hsub := natEnc_length_sub_le p prev
      have hrest := gapEncodeAux_bitlen_le p ps
      rw [listBitEnc_length, listBitEnc_length] at hrest
      omega

private lemma gapEncodeChunk_prev_len_le (prevOpt : Option ℕ) (ps : List ℕ) :
    (optNatEnc (gapEncodeChunk prevOpt ps).1).length ≤
      (optNatEnc prevOpt).length + (listBitEnc natEnc ps).length := by
  have hlast : ∀ (d : ℕ) (xs : List ℕ),
      (natEnc (xs.getLastD d)).length ≤ (natEnc d).length + (listBitEnc natEnc xs).length := by
    intro d xs
    induction xs generalizing d with
    | nil => simp
    | cons x xs ih =>
      simp only [List.getLastD_cons, listBitEnc_length, List.map_cons, List.sum_cons]
      have h := ih x
      rw [listBitEnc_length] at h
      omega
  cases ps with
  | nil => simp [gapEncodeChunk]
  | cons p ps =>
    cases prevOpt with
    | none =>
      simp only [gapEncodeChunk, optNatEnc_length, listBitEnc_length, List.map_cons, List.sum_cons]
      have h := hlast p ps; rw [listBitEnc_length] at h; omega
    | some prev =>
      simp only [gapEncodeChunk, optNatEnc_length, listBitEnc_length, List.map_cons, List.sum_cons]
      have h := hlast p ps; rw [listBitEnc_length] at h; omega

/-! ### Bit-List Full Adder & Full Subtractor Helpers -/

/-- Full-subtractor bit-list recursion (LSB-first) returning `(diffBits, finalBorrow)`. -/
private def subBitsList : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], bor => ([], bor)
  | a :: as, [], bor =>
    let r := subBitsList as [] (subBorrow a false bor)
    (subDiff a false bor :: r.1, r.2)
  | [], b :: bs, bor =>
    let r := subBitsList [] bs (subBorrow false b bor)
    (subDiff false b bor :: r.1, r.2)
  | a :: as, b :: bs, bor =>
    let r := subBitsList as bs (subBorrow a b bor)
    (subDiff a b bor :: r.1, r.2)

private lemma subBitsList_length (u v : List Bool) (bor : Bool) :
    (subBitsList u v bor).1.length = max u.length v.length := by
  induction u generalizing v bor with
  | nil =>
    induction v generalizing bor with
    | nil => simp [subBitsList]
    | cons b bs ih => simp [subBitsList, ih]
  | cons a as ih =>
    cases v with
    | nil =>
      have h := ih [] (subBorrow a false bor)
      simp [subBitsList, h]
    | cons b bs =>
      have h := ih bs (subBorrow a b bor)
      simp [subBitsList, h]

private lemma subBitsList_exact (u v : List Bool) (bor : Bool) :
    bitsVal u + 2 ^ (max u.length v.length) * (if (subBitsList u v bor).2 then 1 else 0) =
      bitsVal v + (if bor then 1 else 0) + bitsVal (subBitsList u v bor).1 := by
  induction u generalizing v bor with
  | nil =>
    induction v generalizing bor with
    | nil => cases bor <;> simp [subBitsList, bitsVal]
    | cons b bs ih =>
      simp only [subBitsList, List.length_nil, List.length_cons, Nat.zero_max, bitsVal, pow_succ]
      have h1 := ih (subBorrow false b bor)
      simp only [List.length_nil, Nat.zero_max, bitsVal] at h1
      have h2 : 2 ^ bs.length * 2 * (if (subBitsList [] bs (subBorrow false b bor)).2 then 1 else 0) =
          2 * (2 ^ bs.length * (if (subBitsList [] bs (subBorrow false b bor)).2 then 1 else 0)) := by ring
      rw [h2]
      cases b <;> cases bor <;> (simp [subBorrow, subDiff] at h1 ⊢; split_ifs at h1 ⊢ <;> omega)
  | cons a as ih =>
    cases v with
    | nil =>
      simp only [subBitsList, List.length_nil, List.length_cons, Nat.max_zero, bitsVal, pow_succ]
      have h1 := ih [] (subBorrow a false bor)
      simp only [List.length_nil, Nat.max_zero, bitsVal] at h1
      have h2 : 2 ^ as.length * 2 * (if (subBitsList as [] (subBorrow a false bor)).2 then 1 else 0) =
          2 * (2 ^ as.length * (if (subBitsList as [] (subBorrow a false bor)).2 then 1 else 0)) := by ring
      rw [h2]
      cases a <;> cases bor <;> (simp [subBorrow, subDiff] at h1 ⊢; split_ifs at h1 ⊢ <;> omega)
    | cons b bs =>
      simp only [subBitsList, List.length_cons, bitsVal]
      have hmax : max (as.length + 1) (bs.length + 1) = max as.length bs.length + 1 := by omega
      rw [hmax, pow_succ]
      have h1 := ih bs (subBorrow a b bor)
      have h2 : 2 ^ max as.length bs.length * 2 *
            (if (subBitsList as bs (subBorrow a b bor)).2 then 1 else 0) =
          2 * (2 ^ max as.length bs.length *
            (if (subBitsList as bs (subBorrow a b bor)).2 then 1 else 0)) := by ring
      rw [h2]
      cases a <;> cases b <;> cases bor <;> (simp [subBorrow, subDiff] at h1 ⊢; split_ifs at h1 ⊢ <;> omega)

private lemma subBitsList_nat_spec (a b : ℕ) :
    (if (subBitsList (natEnc a) (natEnc b) false).2 then []
     else stripRev (subBitsList (natEnc a) (natEnc b) false).1.reverse) =
    (natEnc (a - b)).reverse := by
  have hex := subBitsList_exact (natEnc a) (natEnc b) false
  have hlen := subBitsList_length (natEnc a) (natEnc b) false
  have ha_val : bitsVal (natEnc a) = a := bitsVal_natEnc a
  have hb_val : bitsVal (natEnc b) = b := bitsVal_natEnc b
  have ha_lt : a < 2 ^ max (natEnc a).length (natEnc b).length :=
    lt_of_lt_of_le (lt_two_pow_natEnc_length a) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb_lt : b < 2 ^ max (natEnc a).length (natEnc b).length :=
    lt_of_lt_of_le (lt_two_pow_natEnc_length b) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hd_lt : bitsVal (subBitsList (natEnc a) (natEnc b) false).1 <
      2 ^ max (natEnc a).length (natEnc b).length := by
    rw [← hlen]; exact bitsVal_lt_two_pow _
  rw [ha_val, hb_val] at hex
  cases hbor : (subBitsList (natEnc a) (natEnc b) false).2 with
  | true =>
    rw [hbor] at hex
    have hlt : a < b := by simp at hex; omega
    have hsub0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
    simp [hsub0, natEnc_zero]
  | false =>
    rw [hbor] at hex
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hex
    have hd_eq : bitsVal (subBitsList (natEnc a) (natEnc b) false).1 = a - b := by omega
    have hrev := stripRev_reverse_eq_natEnc (subBitsList (natEnc a) (natEnc b) false).1.reverse
    rw [List.reverse_reverse, hd_eq] at hrev
    have := congrArg List.reverse hrev
    simpa [List.reverse_reverse] using this

/-- Full-adder bit-list recursion (LSB-first) returning sum bits (with final carry bit if set). -/
private def addBitsList : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | a :: as, [], c => addSum a false c :: addBitsList as [] (addCarry a false c)
  | [], b :: bs, c => addSum false b c :: addBitsList [] bs (addCarry false b c)
  | a :: as, b :: bs, c => addSum a b c :: addBitsList as bs (addCarry a b c)

private lemma addBitsList_length_le (u v : List Bool) (c : Bool) :
    (addBitsList u v c).length ≤ max u.length v.length + 1 := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => cases c <;> simp [addBitsList]
    | cons b bs ih =>
      have := ih (addCarry false b c)
      simp [addBitsList] at this ⊢; omega
  | cons a as ih =>
    cases v with
    | nil =>
      have := ih [] (addCarry a false c)
      simp [addBitsList] at this ⊢; omega
    | cons b bs =>
      have := ih bs (addCarry a b c)
      simp [addBitsList] at this ⊢; omega

private lemma addBitsList_exact (u v : List Bool) (c : Bool) :
    bitsVal (addBitsList u v c) = bitsVal u + bitsVal v + (if c then 1 else 0) := by
  induction u generalizing v c with
  | nil =>
    induction v generalizing c with
    | nil => cases c <;> simp [addBitsList, bitsVal]
    | cons b bs ih =>
      simp only [addBitsList, bitsVal, ih]
      cases b <;> cases c <;> simp [addCarry, addSum] <;> omega
  | cons a as ih =>
    cases v with
    | nil =>
      simp only [addBitsList, bitsVal, ih]
      cases a <;> cases c <;> simp [addCarry, addSum] <;> omega
    | cons b bs =>
      simp only [addBitsList, bitsVal, ih]
      cases a <;> cases b <;> cases c <;> simp [addCarry, addSum] <;> omega

private lemma addBitsList_nat_spec (a b : ℕ) :
    stripRev (addBitsList (natEnc a) (natEnc b) false).reverse = (natEnc (a + b)).reverse := by
  have hex := addBitsList_exact (natEnc a) (natEnc b) false
  rw [bitsVal_natEnc, bitsVal_natEnc] at hex
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hex
  have hrev := stripRev_reverse_eq_natEnc (addBitsList (natEnc a) (natEnc b) false).reverse
  rw [List.reverse_reverse, hex] at hrev
  have := congrArg List.reverse hrev
  simpa [List.reverse_reverse] using this

/-! ### Linear-Time `StackProg` Implementation of `tmGapEncodeChunk` -/

private inductive GapEncK
  | kIn | kPrev | kCur | kRev | kSave | kGaps | kOut
  deriving DecidableEq

private instance : Fintype GapEncK where
  elems := {.kIn, .kPrev, .kCur, .kRev, .kSave, .kGaps, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def gapEncΓ : GapEncK → Type := fun _ => Bool

/-- Register for `tmGapEncodeChunk`: `(slot, hasPrev, loopFlag, borrow, aux)`. -/
private abbrev GapEncσ := Option Bool × Bool × Bool × Bool × Bool

private def geSl : Slot GapEncσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def mkGEStk (sIn sPrev sCur sRev sSave sGaps sOut : List Bool) :
    GapEncK → List Bool
  | .kIn => sIn
  | .kPrev => sPrev
  | .kCur => sCur
  | .kRev => sRev
  | .kSave => sSave
  | .kGaps => sGaps
  | .kOut => sOut

private lemma geWorkSpace (v : GapEncσ) (sIn sPrev sCur sRev sSave sGaps sOut : List Bool) :
    storeWorkSpace GapEncK.kIn GapEncK.kOut
      (⟨v, mkGEStk sIn sPrev sCur sRev sSave sGaps sOut⟩ : Store gapEncΓ GapEncσ) =
      sPrev.length + sCur.length + sRev.length + sSave.length + sGaps.length := by
  have hfilt : (Finset.univ.filter (fun k : GapEncK => k ≠ GapEncK.kIn ∧ k ≠ GapEncK.kOut)) =
      {.kPrev, .kCur, .kRev, .kSave, .kGaps} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mkGEStk]; omega

private def gePopPairAct : Action gapEncΓ GapEncσ :=
  .pop .kIn (fun v o => (v.1, v.2.1, v.2.2.1, false, o.getD true))
    (.pop .kIn (fun v o => (o, v.2.1, !v.2.2.2.2, false, v.2.2.2.2))
      (.branch (fun v => v.2.2.1)
        (.push .kRev (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, true, false, false)) .done))
        (.load (fun v => (none, v.2.1, false, false, false)) .done)))

private def geReadDoubledProg : Prog Unit gapEncΓ GapEncσ :=
  .seq (.act (.load (fun v => (none, v.2.1, true, false, false)) .done))
    (.loop (fun v => v.2.2.1) (.act gePopPairAct))

private def geEmitCurProg : Prog Unit gapEncΓ GapEncσ :=
  .seq (.act (.pop .kCur geSl.set .done))
    (.seq (.loop (fun v => v.1.isSome)
      (.act (.push .kGaps (fun _ => false)
        (.push .kGaps (fun v => v.1.getD false)
          (.pop .kCur geSl.set .done)))))
      (.act (.push .kGaps (fun _ => true) (.push .kGaps (fun _ => false) .done))))

private def geSubStepAct : Action gapEncΓ GapEncσ :=
  .pop .kCur (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, false))
    (.branch (fun v => v.1.isSome)
      (.push .kSave (fun v => v.1.getD false)
        (.pop .kPrev (fun v o => (v.1, v.2.1, o.isSome, v.2.2.2.1, o.getD false))
          (.push .kRev (fun v => subDiff (v.1.getD false) v.2.2.2.2 v.2.2.2.1)
            (.load (fun v => (none, v.2.1, false, subBorrow (v.1.getD false) v.2.2.2.2 v.2.2.2.1, false))
              (.peek .kCur (fun v o => (none, v.2.1, o.isSome, v.2.2.2.1, false))
                (.peek .kPrev (fun v o => (none, v.2.1, v.2.2.1 || o.isSome, v.2.2.2.1, false)) .done))))))
      (.pop .kPrev (fun v o => (none, v.2.1, false, v.2.2.2.1, o.getD false))
        (.push .kRev (fun v => subDiff false v.2.2.2.2 v.2.2.2.1)
          (.load (fun v => (none, v.2.1, false, subBorrow false v.2.2.2.2 v.2.2.2.1, false))
            (.peek .kPrev (fun v o => (none, v.2.1, o.isSome, v.2.2.2.1, false)) .done)))))

private def geSubProg : Prog Unit gapEncΓ GapEncσ :=
  .seq (.act (.peek .kCur (fun v o => (none, v.2.1, o.isSome, false, false))
      (.peek .kPrev (fun v o => (none, v.2.1, v.2.2.1 || o.isSome, false, false)) .done)))
    (.loop (fun v => v.2.2.1) (.act geSubStepAct))

private def geStripRevProg : Prog Unit gapEncΓ GapEncσ :=
  .seq (.act (.peek .kRev (fun v o => (none, v.2.1, o == some false, false, false)) .done))
    (.loop (fun v => v.2.2.1)
      (.act (.pop .kRev (fun v _ => v)
        (.peek .kRev (fun v o => (none, v.2.1, o == some false, false, false)) .done))))

private def geStepElemProg : Prog Unit gapEncΓ GapEncσ :=
  .seq geReadDoubledProg
    (.seq (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
      (.cond (fun v => v.2.1)
        (.seq geSubProg
          (.seq (.cond (fun v => v.2.2.2.1)
              (.seq (clearStackProg GapEncK.kRev geSl)
                (.act (.load (fun v => (none, v.2.1, false, false, false)) .done)))
              geStripRevProg)
            (.seq (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
              (.seq geEmitCurProg
                (.seq (transferMapStackProg GapEncK.kSave GapEncK.kPrev _root_.id geSl)
                  (.act (.load (fun _ => (none, true, false, false, false)) .done)))))))
        (.seq (dupMapStackProg GapEncK.kCur GapEncK.kSave GapEncK.kRev _root_.id _root_.id geSl)
          (.seq (transferMapStackProg GapEncK.kSave GapEncK.kPrev _root_.id geSl)
            (.seq (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
              (.seq geEmitCurProg
                (.act (.load (fun _ => (none, true, false, false, false)) .done))))))))

private def gapEncodeChunkProg : Prog Unit gapEncΓ GapEncσ :=
  .seq geReadDoubledProg
    (.seq (transferMapStackProg GapEncK.kRev GapEncK.kPrev _root_.id geSl)
      (.seq (.act (.pop .kPrev (fun _ o => (none, o.getD false, false, false, false)) .done))
        (.seq (.act (.peek .kIn (fun v o => (none, v.2.1, o.isSome, false, false)) .done))
          (.seq (.loop (fun v => v.2.2.1)
            (.seq geStepElemProg
              (.act (.peek .kIn (fun v o => (none, v.2.1, o.isSome, false, false)) .done))))
            (.seq (transferMapStackProg GapEncK.kGaps GapEncK.kOut _root_.id geSl)
              (.seq (.act (.push .kOut (fun _ => false) (.push .kOut (fun _ => true)
                  (.push .kPrev (fun v => v.2.1) (.load (fun _ => (none, false, false, false, false)) .done)))))
                (.seq (transferMapStackProg GapEncK.kPrev GapEncK.kRev _root_.id geSl)
                  (doublePrependProg GapEncK.kRev GapEncK.kOut rfl rfl geSl))))))))

private lemma gapEncodeChunkProg_noPush : gapEncodeChunkProg.noPush .kIn := by
  refine ⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial, ⟨trivial,
    ⟨⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, trivial⟩⟩⟩,
        ⟨⟨⟨clearStackProg_noPush _ _ _, trivial⟩, ⟨trivial, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩,
       ⟨dupMapStackProg_noPush _ _ _ _ (by decide) (by decide) _ _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩,
         trivial⟩⟩⟩⟩⟩⟩⟩,
      trivial⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
     doublePrependProg_noPush _ _ _ (by decide) _ _ _⟩⟩⟩⟩⟩⟩⟩⟩

private lemma gapEncodeChunkProg_noPop : gapEncodeChunkProg.noPop .kOut := by
  refine ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨⟨by decide, trivial⟩, ⟨trivial,
    ⟨⟨⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨⟨⟨trivial, ⟨by decide, ⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩⟩⟩,
        ⟨⟨⟨clearStackProg_noPop _ _ (by decide) _, trivial⟩, ⟨trivial, ⟨by decide, trivial⟩⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩,
       ⟨dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
         trivial⟩⟩⟩⟩⟩⟩⟩,
      trivial⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
     doublePrependProg_noPop _ _ _ (by decide) _ _ _⟩⟩⟩⟩⟩⟩⟩⟩

private lemma geReadDoubled_spec (body : Unit → Prog Unit gapEncΓ GapEncσ)
    (hasP : Bool) (v0 : GapEncσ) (hv0 : v0.2.1 = hasP)
    (l rest sPrev sCur sSave sGaps sOut : List Bool) (B : ℕ)
    (hB : sPrev.length + sCur.length + l.length + sSave.length + sGaps.length ≤ B) :
    RunsWithin GapEncK.kIn GapEncK.kOut body geReadDoubledProg
      ⟨v0, mkGEStk (doubleBits l ++ [true, false] ++ rest) sPrev sCur [] sSave sGaps sOut⟩
      (2 * l.length + 4) 0 B
      ⟨(none, hasP, false, false, false),
        mkGEStk rest sPrev sCur l.reverse sSave sGaps sOut⟩ := by
  have hloop : ∀ (xs acc : List Bool),
      sPrev.length + sCur.length + (xs.length + acc.length) + sSave.length + sGaps.length ≤ B →
      RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun v => v.2.2.1) (.act gePopPairAct))
        ⟨(none, hasP, true, false, false),
          mkGEStk (doubleBits xs ++ [true, false] ++ rest) sPrev sCur acc sSave sGaps sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨(none, hasP, false, false, false),
          mkGEStk rest sPrev sCur (xs.reverse ++ acc) sSave sGaps sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let stIn : Store gapEncΓ GapEncσ :=
        ⟨(none, hasP, true, false, false), mkGEStk ([true, false] ++ rest) sPrev sCur acc sSave sGaps sOut⟩
      let stOut : Store gapEncΓ GapEncσ :=
        ⟨(none, hasP, false, false, false), mkGEStk rest sPrev sCur acc sSave sGaps sOut⟩
      have hstep : gePopPairAct.run stIn = stOut := by
        dsimp only [gePopPairAct, Action.run, stIn]
        simp only [mkGEStk, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGEStk, Function.update]
      have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act gePopPairAct) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [geWorkSpace]; simp at hB'; omega)
          (by rw [hstep, geWorkSpace]; simp at hB'; omega)
      have r2 : RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun v => v.2.2.1) (.act gePopPairAct))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [geWorkSpace]; simp at hB'; omega)
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
        (by simp) (by simp) (by simp)
    | cons b bs ih =>
      intro acc hB'
      let stIn : Store gapEncΓ GapEncσ :=
        ⟨(none, hasP, true, false, false),
          mkGEStk (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sPrev sCur acc sSave sGaps sOut⟩
      let stNext : Store gapEncΓ GapEncσ :=
        ⟨(none, hasP, true, false, false),
          mkGEStk (doubleBits bs ++ [true, false] ++ rest) sPrev sCur (b :: acc) sSave sGaps sOut⟩
      have hstep : gePopPairAct.run stIn = stNext := by
        dsimp only [gePopPairAct, Action.run, stIn]
        simp only [mkGEStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGEStk, Function.update]
      have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act gePopPairAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [geWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, geWorkSpace]; simp at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
  let s0 : Store gapEncΓ GapEncσ :=
    ⟨v0, mkGEStk (doubleBits l ++ [true, false] ++ rest) sPrev sCur [] sSave sGaps sOut⟩
  let s1 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, true, false, false),
      mkGEStk (doubleBits l ++ [true, false] ++ rest) sPrev sCur [] sSave sGaps sOut⟩
  have r0 : RunsWithin GapEncK.kIn GapEncK.kOut body
      (.act (.load (fun v => (none, v.2.1, true, false, false)) .done)) s0 1 0 B s1 := by
    have hrun : (Action.load (Γ := gapEncΓ) (σ := GapEncσ)
        (fun v => (none, v.2.1, true, false, false)) .done).run s0 = s1 := by
      simp [Action.run, s0, s1, hv0]
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [geWorkSpace]; simp; omega) (by rw [hrun, geWorkSpace]; simp; omega)
  have rL : RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun v => v.2.2.1) (.act gePopPairAct))
      s1 (2 * l.length + 3) 0 B
      ⟨(none, hasP, false, false, false), mkGEStk rest sPrev sCur l.reverse sSave sGaps sOut⟩ := by
    simpa [s1] using hloop l [] (by simp; omega)
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma geEmitCur_spec (body : Unit → Prog Unit gapEncΓ GapEncσ)
    (hasP : Bool) (sIn sPrev l sRev sSave sGaps sOut : List Bool) (B : ℕ)
    (hB : sPrev.length + sRev.length + sSave.length + (2 * l.length + 2 + sGaps.length) ≤ B) :
    RunsWithin GapEncK.kIn GapEncK.kOut body geEmitCurProg
      ⟨(none, hasP, false, false, false), mkGEStk sIn sPrev l sRev sSave sGaps sOut⟩
      (2 * l.length + 3) 0 B
      ⟨(none, hasP, false, false, false),
        mkGEStk sIn sPrev [] sRev sSave ((doubleBits l ++ [true, false]).reverse ++ sGaps) sOut⟩ := by
  let stepAct : Action gapEncΓ GapEncσ :=
    .push .kGaps (fun _ => false)
      (.push .kGaps (fun v => v.1.getD false)
        (.pop .kCur geSl.set .done))
  have hloop : ∀ (rem acc : List Bool),
      sPrev.length + sRev.length + sSave.length + (2 * rem.length + acc.length) ≤ B →
      RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
        ⟨(rem.head?, hasP, false, false, false), mkGEStk sIn sPrev rem.tail sRev sSave acc sOut⟩
        (2 * rem.length + 1) 0 B
        ⟨(none, hasP, false, false, false),
          mkGEStk sIn sPrev [] sRev sSave ((doubleBits rem).reverse ++ acc) sOut⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc hB'
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [geWorkSpace]; simp at hB' ⊢; omega)
    | cons b bs ih =>
      intro acc hB'
      let st0 : Store gapEncΓ GapEncσ :=
        ⟨(some b, hasP, false, false, false), mkGEStk sIn sPrev bs sRev sSave acc sOut⟩
      let st1 : Store gapEncΓ GapEncσ :=
        ⟨(bs.head?, hasP, false, false, false), mkGEStk sIn sPrev bs.tail sRev sSave (b :: false :: acc) sOut⟩
      have hstep : stepAct.run st0 = st1 := by
        dsimp only [stepAct, Action.run, st0, geSl]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGEStk, Function.update]
      have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act stepAct) st0 1 0 B st1 := by
        rw [← hstep]
        exact RunsWithin.act_le _ st0
          (by rw [geWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, geWorkSpace]; simp [List.length_tail] at hB' ⊢; omega)
      have rRest := ih (b :: false :: acc) (by simp at hB' ⊢; omega)
      have happ : (doubleBits bs).reverse ++ (b :: false :: acc) =
          (doubleBits (b :: bs)).reverse ++ acc := by
        simp [doubleBits, List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [st0] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
        (by simp; omega) (by simp) (by simp)
  let s0 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, false, false, false), mkGEStk sIn sPrev l sRev sSave sGaps sOut⟩
  let s1 : Store gapEncΓ GapEncσ :=
    ⟨(l.head?, hasP, false, false, false), mkGEStk sIn sPrev l.tail sRev sSave sGaps sOut⟩
  let s2 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, false, false, false),
      mkGEStk sIn sPrev [] sRev sSave ((doubleBits l).reverse ++ sGaps) sOut⟩
  let s3 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, false, false, false),
      mkGEStk sIn sPrev [] sRev sSave ((doubleBits l ++ [true, false]).reverse ++ sGaps) sOut⟩
  have r0 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act (.pop .kCur geSl.set .done)) s0 1 0 B s1 := by
    have hrun : (Action.pop (Γ := gapEncΓ) (σ := GapEncσ) .kCur geSl.set .done).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, mkGEStk, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [geWorkSpace]; omega)
      (by rw [hrun, geWorkSpace]; simp; omega)
  have rL := hloop l sGaps (by omega)
  have rEnd : RunsWithin GapEncK.kIn GapEncK.kOut body
      (.act (.push .kGaps (fun _ => true) (.push .kGaps (fun _ => false) .done))) s2 1 0 B s3 := by
    have hrun : (Action.push (Γ := gapEncΓ) (σ := GapEncσ) .kGaps (fun _ => true)
        (.push .kGaps (fun _ => false) .done)).run s2 = s3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s2, mkGEStk, Function.update, List.reverse_append]
    rw [← hrun]
    exact RunsWithin.act_le _ s2
      (by rw [geWorkSpace]; simp [doubleBits_length]; omega)
      (by rw [hrun, geWorkSpace]; simp [doubleBits_length]; omega)
  exact (r0.seq (rL.seq rEnd)).mono (by omega) (by simp) (by simp)

private lemma geSub_spec (body : Unit → Prog Unit gapEncΓ GapEncσ)
    (hasP : Bool) (sIn sPrev sCur sGaps sOut : List Bool) (B : ℕ)
    (hB : sPrev.length + 2 * sCur.length + max sCur.length sPrev.length + sGaps.length ≤ B) :
    RunsWithin GapEncK.kIn GapEncK.kOut body geSubProg
      ⟨(none, hasP, false, false, false), mkGEStk sIn sPrev sCur [] [] sGaps sOut⟩
      (2 * max sCur.length sPrev.length + 2) 0 B
      ⟨(none, hasP, false, (subBitsList sCur sPrev false).2, false),
        mkGEStk sIn [] [] (subBitsList sCur sPrev false).1.reverse sCur.reverse sGaps sOut⟩ := by
  have hloop : ∀ (u v revAcc saveAcc : List Bool) (bor : Bool),
      u.length + v.length + (max u.length v.length + revAcc.length) +
        (u.length + saveAcc.length) + sGaps.length ≤ B →
      RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun w => w.2.2.1) (.act geSubStepAct))
        ⟨(none, hasP, (u.head?.isSome || v.head?.isSome), bor, false),
          mkGEStk sIn v u revAcc saveAcc sGaps sOut⟩
        (2 * max u.length v.length + 1) 0 B
        ⟨(none, hasP, false, (subBitsList u v bor).2, false),
          mkGEStk sIn [] [] ((subBitsList u v bor).1.reverse ++ revAcc) (u.reverse ++ saveAcc) sGaps sOut⟩ := by
    intro u
    induction u with
    | nil =>
      intro v
      induction v with
      | nil =>
        intro revAcc saveAcc bor hB'
        have r0 : RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun w => w.2.2.1) (.act geSubStepAct))
            ⟨(none, hasP, false, bor, false), mkGEStk sIn [] [] revAcc saveAcc sGaps sOut⟩
            (2 * max ([] : List Bool).length ([] : List Bool).length + 1) 0 B
            ⟨(none, hasP, false, bor, false), mkGEStk sIn [] [] revAcc saveAcc sGaps sOut⟩ :=
          (RunsWithin.loop_false (f := fun w : GapEncσ => w.2.2.1) rfl).mono (by simp) le_rfl
            (by rw [geWorkSpace]; simp at hB' ⊢; omega)
        simpa [subBitsList] using r0
      | cons b bs ihv =>
        intro revAcc saveAcc bor hB'
        let st0 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, true, bor, false), mkGEStk sIn (b :: bs) [] revAcc saveAcc sGaps sOut⟩
        let st1 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, bs.head?.isSome, subBorrow false b bor, false),
            mkGEStk sIn bs [] (subDiff false b bor :: revAcc) saveAcc sGaps sOut⟩
        have hstep : geSubStepAct.run st0 = st1 := by
          dsimp only [geSubStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGEStk, Function.update]
        have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act geSubStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0
            (by rw [geWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, geWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihv (subDiff false b bor :: revAcc) saveAcc (subBorrow false b bor)
          (by simp at hB' ⊢; omega)
        have happ : (subBitsList [] bs (subBorrow false b bor)).1.reverse ++ (subDiff false b bor :: revAcc) =
            (subBitsList [] (b :: bs) bor).1.reverse ++ revAcc := by
          simp [subBitsList, List.reverse_cons, List.append_assoc]
        have hbor : (subBitsList [] bs (subBorrow false b bor)).2 = (subBitsList [] (b :: bs) bor).2 := by
          simp [subBitsList]
        rw [happ, hbor] at rRest
        refine (RunsWithin.loop_true (f := fun w => w.2.2.1) rfl r1 rRest).mono ?_ ?_ ?_
        · simp; omega
        · simp
        · simp
    | cons a as ihu =>
      intro v revAcc saveAcc bor hB'
      cases v with
      | nil =>
        let st0 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, true, bor, false), mkGEStk sIn [] (a :: as) revAcc saveAcc sGaps sOut⟩
        let st1 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, (as.head?.isSome || false), subBorrow a false bor, false),
            mkGEStk sIn [] as (subDiff a false bor :: revAcc) (a :: saveAcc) sGaps sOut⟩
        have hstep : geSubStepAct.run st0 = st1 := by
          dsimp only [geSubStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGEStk, Function.update]
        have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act geSubStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0
            (by rw [geWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, geWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihu [] (subDiff a false bor :: revAcc) (a :: saveAcc) (subBorrow a false bor)
          (by simp at hB' ⊢; omega)
        have happ1 : (subBitsList as [] (subBorrow a false bor)).1.reverse ++ (subDiff a false bor :: revAcc) =
            (subBitsList (a :: as) [] bor).1.reverse ++ revAcc := by
          simp [subBitsList, List.reverse_cons, List.append_assoc]
        have happ2 : as.reverse ++ (a :: saveAcc) = (a :: as).reverse ++ saveAcc := by
          simp [List.reverse_cons, List.append_assoc]
        have hbor : (subBitsList as [] (subBorrow a false bor)).2 = (subBitsList (a :: as) [] bor).2 := by
          simp [subBitsList]
        rw [happ1, happ2, hbor] at rRest
        refine (RunsWithin.loop_true (f := fun w => w.2.2.1) rfl r1 rRest).mono ?_ ?_ ?_
        · simp; omega
        · simp
        · simp
      | cons b bs =>
        let st0 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, true, bor, false), mkGEStk sIn (b :: bs) (a :: as) revAcc saveAcc sGaps sOut⟩
        let st1 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, (as.head?.isSome || bs.head?.isSome), subBorrow a b bor, false),
            mkGEStk sIn bs as (subDiff a b bor :: revAcc) (a :: saveAcc) sGaps sOut⟩
        have hstep : geSubStepAct.run st0 = st1 := by
          dsimp only [geSubStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGEStk, Function.update]
        have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act geSubStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0
            (by rw [geWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, geWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihu bs (subDiff a b bor :: revAcc) (a :: saveAcc) (subBorrow a b bor)
          (by simp at hB' ⊢; omega)
        have happ1 : (subBitsList as bs (subBorrow a b bor)).1.reverse ++ (subDiff a b bor :: revAcc) =
            (subBitsList (a :: as) (b :: bs) bor).1.reverse ++ revAcc := by
          simp [subBitsList, List.reverse_cons, List.append_assoc]
        have happ2 : as.reverse ++ (a :: saveAcc) = (a :: as).reverse ++ saveAcc := by
          simp [List.reverse_cons, List.append_assoc]
        have hbor : (subBitsList as bs (subBorrow a b bor)).2 = (subBitsList (a :: as) (b :: bs) bor).2 := by
          simp [subBitsList]
        rw [happ1, happ2, hbor] at rRest
        refine (RunsWithin.loop_true (f := fun w => w.2.2.1) rfl r1 rRest).mono ?_ ?_ ?_
        · simp; omega
        · simp
        · simp
  let s0 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, false, false, false), mkGEStk sIn sPrev sCur [] [] sGaps sOut⟩
  let s1 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, (sCur.head?.isSome || sPrev.head?.isSome), false, false),
      mkGEStk sIn sPrev sCur [] [] sGaps sOut⟩
  have r0 : RunsWithin GapEncK.kIn GapEncK.kOut body
      (.act (.peek .kCur (fun v o => (none, v.2.1, o.isSome, false, false))
        (.peek .kPrev (fun v o => (none, v.2.1, v.2.2.1 || o.isSome, false, false)) .done)))
      s0 1 0 B s1 := by
    have hrun : (Action.peek (Γ := gapEncΓ) (σ := GapEncσ) .kCur
        (fun v o => (none, v.2.1, o.isSome, false, false))
        (.peek .kPrev (fun v o => (none, v.2.1, v.2.2.1 || o.isSome, false, false)) .done)).run s0 = s1 := rfl
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [geWorkSpace]; simp; omega) (by rw [hrun, geWorkSpace]; simp; omega)
  have rL := hloop sCur sPrev [] [] false (by simp; omega)
  simpa [geSubProg, s0, s1] using (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma geStripRev_spec (body : Unit → Prog Unit gapEncΓ GapEncσ)
    (hasP : Bool) (v0 : GapEncσ) (hv0 : v0.2.1 = hasP)
    (sIn sPrev sCur xs sSave sGaps sOut : List Bool) (B : ℕ)
    (hB : sPrev.length + sCur.length + xs.length + sSave.length + sGaps.length ≤ B) :
    RunsWithin GapEncK.kIn GapEncK.kOut body geStripRevProg
      ⟨v0, mkGEStk sIn sPrev sCur xs sSave sGaps sOut⟩
      (2 * xs.length + 2) 0 B
      ⟨(none, hasP, false, false, false),
        mkGEStk sIn sPrev sCur (stripRev xs) sSave sGaps sOut⟩ := by
  let stepAct : Action gapEncΓ GapEncσ :=
    .pop .kRev (fun v _ => v)
      (.peek .kRev (fun v o => (none, v.2.1, o == some false, false, false)) .done)
  have hloop : ∀ (ys : List Bool),
      sPrev.length + sCur.length + ys.length + sSave.length + sGaps.length ≤ B →
      RunsWithin GapEncK.kIn GapEncK.kOut body (.loop (fun v => v.2.2.1) (.act stepAct))
        ⟨(none, hasP, (ys.head? == some false), false, false),
          mkGEStk sIn sPrev sCur ys sSave sGaps sOut⟩
        (2 * ys.length + 1) 0 B
        ⟨(none, hasP, false, false, false),
          mkGEStk sIn sPrev sCur (stripRev ys) sSave sGaps sOut⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro hB'
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [geWorkSpace]; simp at hB' ⊢; omega)
    | cons b bs ih =>
      intro hB'
      cases b with
      | true =>
        exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
          (by rw [geWorkSpace]; simp at hB' ⊢; omega)
      | false =>
        let st0 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, true, false, false), mkGEStk sIn sPrev sCur (false :: bs) sSave sGaps sOut⟩
        let st1 : Store gapEncΓ GapEncσ :=
          ⟨(none, hasP, (bs.head? == some false), false, false),
            mkGEStk sIn sPrev sCur bs sSave sGaps sOut⟩
        have hstep : stepAct.run st0 = st1 := by
          dsimp only [stepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGEStk, Function.update]
        have r1 : RunsWithin GapEncK.kIn GapEncK.kOut body (.act stepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0
            (by rw [geWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, geWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ih (by simp at hB' ⊢; omega)
        simpa [stripRev, st0] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
  let s0 : Store gapEncΓ GapEncσ := ⟨v0, mkGEStk sIn sPrev sCur xs sSave sGaps sOut⟩
  let s1 : Store gapEncΓ GapEncσ :=
    ⟨(none, hasP, (xs.head? == some false), false, false), mkGEStk sIn sPrev sCur xs sSave sGaps sOut⟩
  have r0 : RunsWithin GapEncK.kIn GapEncK.kOut body
      (.act (.peek .kRev (fun v o => (none, v.2.1, o == some false, false, false)) .done))
      s0 1 0 B s1 := by
    have hrun : (Action.peek (Γ := gapEncΓ) (σ := GapEncσ) .kRev
        (fun v o => (none, v.2.1, o == some false, false, false)) .done).run s0 = s1 := by
      simp [Action.run, s0, s1, hv0, mkGEStk]
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [geWorkSpace]; omega) (by rw [hrun, geWorkSpace]; omega)
  exact (r0.seq (hloop xs hB)).mono (by omega) (by simp) (by simp)

private theorem gapEncodeChunkProg_runsWithin (prevOpt : Option ℕ) (ps : List ℕ) :
    RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg) gapEncodeChunkProg
      (initStore GapEncK.kIn (none, false, false, false, false)
        ((pairBitEnc optNatEnc (listBitEnc natEnc) (prevOpt, ps)).map (Equiv.refl Bool)))
      (40 * ((optNatEnc prevOpt).length + (listBitEnc natEnc ps).length) + 40) 0
      (6 * ((optNatEnc prevOpt).length + (listBitEnc natEnc ps).length) + 8)
      (haltStore GapEncK.kOut (none, false, false, false, false)
        ((pairBitEnc optNatEnc (listBitEnc natEnc) (gapEncodeChunk prevOpt ps)).map (Equiv.refl Bool))) := by
  set B := 6 * ((optNatEnc prevOpt).length + (listBitEnc natEnc ps).length) + 8
  -- Helper for current state representation: `(o.isSome, match o with | none => [] | some x => natEnc x)`
  let prevStk : Option ℕ → List Bool
    | none => []
    | some x => natEnc x
  -- Main loop induction on remaining list `rem`!
  have hmain : ∀ (rem : List ℕ) (curPrev : Option ℕ) (accGaps : List Bool),
      4 * (prevStk curPrev).length + 4 * (listBitEnc natEnc rem).length + accGaps.length + 4 ≤ B →
      RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
        (.loop (fun v => v.2.2.1)
          (.seq geStepElemProg
            (.act (.peek .kIn (fun v o => (none, v.2.1, o.isSome, false, false)) .done))))
        ⟨(none, curPrev.isSome, (listBitEnc natEnc rem).head?.isSome, false, false),
          mkGEStk (listBitEnc natEnc rem) (prevStk curPrev) [] [] [] accGaps []⟩
        (4 * (prevStk curPrev).length + 22 * (listBitEnc natEnc rem).length + 1) 0 B
        ⟨(none, (gapEncodeChunk curPrev rem).1.isSome, false, false, false),
          mkGEStk [] (prevStk (gapEncodeChunk curPrev rem).1) [] [] []
            ((listBitEnc natEnc (gapEncodeChunk curPrev rem).2).reverse ++ accGaps) []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro curPrev accGaps hB'
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
        (by rw [geWorkSpace]; simp at hB' ⊢; omega)
    | cons x xs ih =>
      intro curPrev accGaps hB'
      have hhead : (listBitEnc natEnc (x :: xs)).head?.isSome = true := by
        simp [listBitEnc]
      have hlen_cons : (listBitEnc natEnc (x :: xs)).length =
          2 * (natEnc x).length + 2 + (listBitEnc natEnc xs).length := by
        simp [listBitEnc, doubleBits_length]; omega
      -- Step 1: read x from kIn -> kRev -> kCur
      let st0 : Store gapEncΓ GapEncσ :=
        ⟨(none, curPrev.isSome, true, false, false),
          mkGEStk (doubleBits (natEnc x) ++ [true, false] ++ listBitEnc natEnc xs)
            (prevStk curPrev) [] [] [] accGaps []⟩
      let st1 : Store gapEncΓ GapEncσ :=
        ⟨(none, curPrev.isSome, false, false, false),
          mkGEStk (listBitEnc natEnc xs) (prevStk curPrev) [] (natEnc x).reverse [] accGaps []⟩
      let st2 : Store gapEncΓ GapEncσ :=
        ⟨(none, curPrev.isSome, false, false, false),
          mkGEStk (listBitEnc natEnc xs) (prevStk curPrev) (natEnc x) [] [] accGaps []⟩
      have rRead : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
          geReadDoubledProg st0 (2 * (natEnc x).length + 4) 0 B st1 :=
        geReadDoubled_spec (fun _ => gapEncodeChunkProg) curPrev.isSome _ rfl
          (natEnc x) (listBitEnc natEnc xs) (prevStk curPrev) [] [] accGaps [] B
          (by simp [hlen_cons] at hB' ⊢; omega)
      have rMoveCur : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
          (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
          st1 (2 * (natEnc x).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
          (body := fun _ => gapEncodeChunkProg) GapEncK.kRev GapEncK.kCur (by decide) _root_.id geSl st1
        have hcond : (GapEncK.kRev ≠ GapEncK.kIn ∧ GapEncK.kRev ≠ GapEncK.kOut) ∨
            GapEncK.kCur = GapEncK.kIn ∨ GapEncK.kCur = GapEncK.kOut := .inl (by decide)
        have hws : storeWorkSpace GapEncK.kIn GapEncK.kOut st1 ≤ B := rRead.end_le_space
        have hl : (st1.stk GapEncK.kRev).length = (natEnc x).length := by simp [st1, mkGEStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkGEStk, Function.update]
      -- Step 2: branch on curPrev
      let emitted : ℕ := match curPrev with | none => x | some prev => x - prev
      have hemit_len : (natEnc emitted).length ≤ (natEnc x).length := by
        cases curPrev with
        | none => exact le_rfl
        | some prev => exact natEnc_length_sub_le x prev
      let accGaps' := (doubleBits (natEnc emitted) ++ [true, false]).reverse ++ accGaps
      let stAfter : Store gapEncΓ GapEncσ :=
        ⟨(none, true, false, false, false),
          mkGEStk (listBitEnc natEnc xs) (natEnc x) [] [] [] accGaps' []⟩
      have rBranch : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
          (.cond (fun v => v.2.1)
            (.seq geSubProg
              (.seq (.cond (fun v => v.2.2.2.1)
                  (.seq (clearStackProg GapEncK.kRev geSl)
                    (.act (.load (fun v => (none, v.2.1, false, false, false)) .done)))
                  geStripRevProg)
                (.seq (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
                  (.seq geEmitCurProg
                    (.seq (transferMapStackProg GapEncK.kSave GapEncK.kPrev _root_.id geSl)
                      (.act (.load (fun _ => (none, true, false, false, false)) .done)))))))
            (.seq (dupMapStackProg GapEncK.kCur GapEncK.kSave GapEncK.kRev _root_.id _root_.id geSl)
              (.seq (transferMapStackProg GapEncK.kSave GapEncK.kPrev _root_.id geSl)
                (.seq (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
                  (.seq geEmitCurProg
                    (.act (.load (fun _ => (none, true, false, false, false)) .done)))))))
          st2 (4 * (prevStk curPrev).length + 14 * (natEnc x).length + 24) 0 B stAfter := by
        cases curPrev with
        | none =>
          -- hasPrev = false branch
          let stD1 : Store gapEncΓ GapEncσ :=
            ⟨(none, false, false, false, false),
              mkGEStk (listBitEnc natEnc xs) [] [] (natEnc x).reverse (natEnc x).reverse accGaps []⟩
          let stD2 : Store gapEncΓ GapEncσ :=
            ⟨(none, false, false, false, false),
              mkGEStk (listBitEnc natEnc xs) (natEnc x) [] (natEnc x).reverse [] accGaps []⟩
          let stD3 : Store gapEncΓ GapEncσ :=
            ⟨(none, false, false, false, false),
              mkGEStk (listBitEnc natEnc xs) (natEnc x) (natEnc x) [] [] accGaps []⟩
          let stD4 : Store gapEncΓ GapEncσ :=
            ⟨(none, false, false, false, false),
              mkGEStk (listBitEnc natEnc xs) (natEnc x) [] [] [] accGaps' []⟩
          have rDup : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (dupMapStackProg GapEncK.kCur GapEncK.kSave GapEncK.kRev _root_.id _root_.id geSl)
              st2 (2 * (natEnc x).length + 2) 0 B stD1 := by
            have hr := dupMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
              (body := fun _ => gapEncodeChunkProg)
              GapEncK.kCur GapEncK.kSave GapEncK.kRev (by decide) (by decide) (by decide)
              _root_.id _root_.id geSl st2
            have hws : storeWorkSpace GapEncK.kIn GapEncK.kOut st2 + 2 * (st2.stk GapEncK.kCur).length ≤ B := by
              rw [geWorkSpace]; simp [st2, mkGEStk, prevStk, hlen_cons] at hB' ⊢; omega
            have hl : (st2.stk GapEncK.kCur).length = (natEnc x).length := rfl
            rw [hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [st2, mkGEStk, prevStk, Function.update]
          have rS1 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (transferMapStackProg GapEncK.kSave GapEncK.kPrev _root_.id geSl)
              stD1 (2 * (natEnc x).length + 2) 0 B stD2 := by
            have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
              (body := fun _ => gapEncodeChunkProg) GapEncK.kSave GapEncK.kPrev (by decide) _root_.id geSl stD1
            have hcond : (GapEncK.kSave ≠ GapEncK.kIn ∧ GapEncK.kSave ≠ GapEncK.kOut) ∨
                GapEncK.kPrev = GapEncK.kIn ∨ GapEncK.kPrev = GapEncK.kOut := .inl (by decide)
            have hl : (stD1.stk GapEncK.kSave).length = (natEnc x).length := by simp [stD1, mkGEStk]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl rDup.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [stD1, mkGEStk, Function.update]
          have rS2 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
              stD2 (2 * (natEnc x).length + 2) 0 B stD3 := by
            have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
              (body := fun _ => gapEncodeChunkProg) GapEncK.kRev GapEncK.kCur (by decide) _root_.id geSl stD2
            have hcond : (GapEncK.kRev ≠ GapEncK.kIn ∧ GapEncK.kRev ≠ GapEncK.kOut) ∨
                GapEncK.kCur = GapEncK.kIn ∨ GapEncK.kCur = GapEncK.kOut := .inl (by decide)
            have hl : (stD2.stk GapEncK.kRev).length = (natEnc x).length := by simp [stD2, mkGEStk]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl rS1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [stD2, mkGEStk, Function.update]
          have rEm : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              geEmitCurProg stD3 (2 * (natEnc x).length + 3) 0 B stD4 :=
            geEmitCur_spec (fun _ => gapEncodeChunkProg) false (listBitEnc natEnc xs) (natEnc x) (natEnc x) [] [] accGaps [] B
              (by simp [hlen_cons] at hB' ⊢; omega)
          have rSet : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (.act (.load (fun _ => (none, true, false, false, false)) .done)) stD4 1 0 B stAfter :=
            RunsWithin.act_le _ stD4 rEm.end_le_space
              (by change storeWorkSpace GapEncK.kIn GapEncK.kOut stD4 ≤ B; exact rEm.end_le_space)
          exact (RunsWithin.cond_false rfl (rDup.seq (rS1.seq (rS2.seq (rEm.seq rSet))))).mono
            (by simp [prevStk]; omega) (by simp) (by simp)
        | some prev =>
          -- hasPrev = true branch
          set subRes := subBitsList (natEnc x) (natEnc prev) false
          have hsubLen : subRes.1.length = max (natEnc x).length (natEnc prev).length :=
            subBitsList_length _ _ _
          let stS1 : Store gapEncΓ GapEncσ :=
            ⟨(none, true, false, subRes.2, false),
              mkGEStk (listBitEnc natEnc xs) [] [] subRes.1.reverse (natEnc x).reverse accGaps []⟩
          let stS2 : Store gapEncΓ GapEncσ :=
            ⟨(none, true, false, false, false),
              mkGEStk (listBitEnc natEnc xs) [] [] (natEnc (x - prev)).reverse (natEnc x).reverse accGaps []⟩
          let stS3 : Store gapEncΓ GapEncσ :=
            ⟨(none, true, false, false, false),
              mkGEStk (listBitEnc natEnc xs) [] (natEnc (x - prev)) [] (natEnc x).reverse accGaps []⟩
          let stS4 : Store gapEncΓ GapEncσ :=
            ⟨(none, true, false, false, false),
              mkGEStk (listBitEnc natEnc xs) [] [] [] (natEnc x).reverse accGaps' []⟩
          have rSub : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              geSubProg st2 (2 * max (natEnc x).length (natEnc prev).length + 2) 0 B stS1 :=
            geSub_spec (fun _ => gapEncodeChunkProg) true (listBitEnc natEnc xs) (natEnc prev) (natEnc x) accGaps [] B
              (by simp [prevStk, hlen_cons] at hB' ⊢; omega)
          have hSpec := subBitsList_nat_spec x prev
          have rClean : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (.cond (fun v => v.2.2.2.1)
                (.seq (clearStackProg GapEncK.kRev geSl)
                  (.act (.load (fun v => (none, v.2.1, false, false, false)) .done)))
                geStripRevProg)
              stS1 (2 * max (natEnc x).length (natEnc prev).length + 4) 0 B stS2 := by
            cases hbor : subRes.2 with
            | true =>
              have hrev0 : (natEnc (x - prev)).reverse = [] := by
                have := hSpec; dsimp only [subRes] at hbor; rw [hbor] at this; simpa using this.symm
              let stC1 : Store gapEncΓ GapEncσ :=
                ⟨(none, true, false, true, false),
                  mkGEStk (listBitEnc natEnc xs) [] [] [] (natEnc x).reverse accGaps []⟩
              have rClr : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
                  (clearStackProg GapEncK.kRev geSl) stS1 (2 * subRes.1.length + 2) 0 B stC1 := by
                have hr := clearStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
                  (body := fun _ => gapEncodeChunkProg) GapEncK.kRev geSl stS1
                have hl : (stS1.stk GapEncK.kRev).length = subRes.1.length := by simp [stS1, mkGEStk]
                rw [hl] at hr
                refine runsWithin_congr_end (hr.mono le_rfl le_rfl rSub.end_le_space)
                  ((Store.mk.injEq ..).mpr ⟨by simp [stS1, hbor, geSl], ?_⟩)
                funext k; cases k <;> simp [stS1, mkGEStk, Function.update]
              have rLd : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
                  (.act (.load (fun v => (none, v.2.1, false, false, false)) .done)) stC1 1 0 B stS2 := by
                have hrun : (Action.load (Γ := gapEncΓ) (σ := GapEncσ)
                    (fun v => (none, v.2.1, false, false, false)) .done).run stC1 = stS2 := by
                  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
                  funext k; cases k <;> simp [stC1, mkGEStk, hrev0]
                rw [← hrun]
                exact RunsWithin.act_le _ stC1 rClr.end_le_space
                  (by rw [hrun, geWorkSpace]; simp [hrev0, prevStk, hlen_cons] at hB' ⊢; omega)
              exact (RunsWithin.cond_true (by simp [stS1, hbor]) (rClr.seq rLd)).mono
                (by omega) (by simp) (by simp)
            | false =>
              have hrevEq : stripRev subRes.1.reverse = (natEnc (x - prev)).reverse := by
                have := hSpec; dsimp only [subRes] at hbor; rw [hbor] at this; simpa using this
              have rSt := geStripRev_spec (fun _ => gapEncodeChunkProg) true
                (none, true, false, subRes.2, false) rfl (listBitEnc natEnc xs) [] [] subRes.1.reverse
                (natEnc x).reverse accGaps [] B
                (by simp [hsubLen, prevStk, hlen_cons] at hB' ⊢; omega)
              rw [hrevEq] at rSt
              exact (RunsWithin.cond_false (by simp [hbor]) rSt).mono
                (by simp [hsubLen]) (by simp) (by simp)
          have rToCur : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (transferMapStackProg GapEncK.kRev GapEncK.kCur _root_.id geSl)
              stS2 (2 * (natEnc (x - prev)).length + 2) 0 B stS3 := by
            have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
              (body := fun _ => gapEncodeChunkProg) GapEncK.kRev GapEncK.kCur (by decide) _root_.id geSl stS2
            have hcond : (GapEncK.kRev ≠ GapEncK.kIn ∧ GapEncK.kRev ≠ GapEncK.kOut) ∨
                GapEncK.kCur = GapEncK.kIn ∨ GapEncK.kCur = GapEncK.kOut := .inl (by decide)
            have hl : (stS2.stk GapEncK.kRev).length = (natEnc (x - prev)).length := by simp [stS2, mkGEStk]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl rClean.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [stS2, mkGEStk, Function.update]
          have rEm : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              geEmitCurProg stS3 (2 * (natEnc (x - prev)).length + 3) 0 B stS4 :=
            geEmitCur_spec (fun _ => gapEncodeChunkProg) true (listBitEnc natEnc xs) [] (natEnc (x - prev)) []
              (natEnc x).reverse accGaps [] B
              (by simp [prevStk, hlen_cons] at hB' ⊢; have := natEnc_length_sub_le x prev; omega)
          have rSave : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (transferMapStackProg GapEncK.kSave GapEncK.kPrev _root_.id geSl)
              stS4 (2 * (natEnc x).length + 2) 0 B stAfter := by
            have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
              (body := fun _ => gapEncodeChunkProg) GapEncK.kSave GapEncK.kPrev (by decide) _root_.id geSl stS4
            have hcond : (GapEncK.kSave ≠ GapEncK.kIn ∧ GapEncK.kSave ≠ GapEncK.kOut) ∨
                GapEncK.kPrev = GapEncK.kIn ∨ GapEncK.kPrev = GapEncK.kOut := .inl (by decide)
            have hl : (stS4.stk GapEncK.kSave).length = (natEnc x).length := by simp [stS4, mkGEStk]
            simp only [hcond, ↓reduceIte, add_zero, hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl rEm.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
            funext k; cases k <;> simp [stS4, mkGEStk, Function.update]
          have rSet : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
              (.act (.load (fun _ => (none, true, false, false, false)) .done)) stAfter 1 0 B stAfter :=
            RunsWithin.act_le _ stAfter rSave.end_le_space rSave.end_le_space
          have hsubL := natEnc_length_sub_le x prev
          exact (RunsWithin.cond_true rfl
            (rSub.seq (rClean.seq (rToCur.seq (rEm.seq (rSave.seq rSet)))))).mono
            (by simp [prevStk]; omega) (by simp) (by simp)
      -- Step 3: peek kIn and recurse
      let stPeek : Store gapEncΓ GapEncσ :=
        ⟨(none, true, (listBitEnc natEnc xs).head?.isSome, false, false),
          mkGEStk (listBitEnc natEnc xs) (natEnc x) [] [] [] accGaps' []⟩
      have rPeek : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
          (.act (.peek .kIn (fun v o => (none, v.2.1, o.isSome, false, false)) .done))
          stAfter 1 0 B stPeek :=
        RunsWithin.act_le _ stAfter rBranch.end_le_space
          (by change storeWorkSpace GapEncK.kIn GapEncK.kOut stAfter ≤ B; exact rBranch.end_le_space)
      have hacc'_len : accGaps'.length ≤ 2 * (natEnc x).length + 2 + accGaps.length := by
        simp [accGaps', doubleBits_length]; omega
      have rRest := ih (some x) accGaps' (by
        simp [prevStk, hlen_cons] at hB' ⊢; omega)
      have hChunk : gapEncodeChunk curPrev (x :: xs) =
          ((gapEncodeChunk (some x) xs).1, emitted :: (gapEncodeChunk (some x) xs).2) := by
        dsimp only [emitted]
        cases curPrev <;> cases xs <;>
          simp only [gapEncodeChunk, gapEncodeAux, List.getLastD_cons, List.getLastD_nil]
      have hout_eq :
          (listBitEnc natEnc (gapEncodeChunk (some x) xs).2).reverse ++ accGaps' =
          (listBitEnc natEnc (gapEncodeChunk curPrev (x :: xs)).2).reverse ++ accGaps := by
        rw [hChunk]
        simp only [listBitEnc, accGaps', List.reverse_append, List.append_assoc]
      have hprev_eq : (gapEncodeChunk (some x) xs).1 = (gapEncodeChunk curPrev (x :: xs)).1 := by
        rw [hChunk]
      rw [hout_eq, hprev_eq] at rRest
      have rBody := (rRead.seq (rMoveCur.seq rBranch)).seq rPeek
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.1) rfl rBody rRest
      have htime :
          (2 * (natEnc x).length + 4 + (2 * (natEnc x).length + 2 +
            (4 * (prevStk curPrev).length + 14 * (natEnc x).length + 24)) + 1) +
          (4 * (prevStk (some x)).length + 22 * (listBitEnc natEnc xs).length + 1) + 1 ≤
          4 * (prevStk curPrev).length + 22 * (listBitEnc natEnc (x :: xs)).length + 1 := by
        simp only [prevStk, hlen_cons]
        omega
      simpa [geStepElemProg, listBitEnc, hhead, st0] using rAll.mono htime (by simp) (by simp)
  -- Assemble prologue + main loop + epilogue!
  let res := gapEncodeChunk prevOpt ps
  have hprev0_len : (prevStk prevOpt).length + 1 = (optNatEnc prevOpt).length := by
    cases prevOpt <;> simp [prevStk, optNatEnc]
  have hresPrev_len : (optNatEnc res.1).length ≤ (optNatEnc prevOpt).length + (listBitEnc natEnc ps).length :=
    gapEncodeChunk_prev_len_le prevOpt ps
  have hresGaps_len : (listBitEnc natEnc res.2).length ≤ (listBitEnc natEnc ps).length :=
    gapEncodeChunk_bitlen_le prevOpt ps
  let s0 : Store gapEncΓ GapEncσ :=
    ⟨(none, false, false, false, false),
      mkGEStk (doubleBits (optNatEnc prevOpt) ++ [true, false] ++ listBitEnc natEnc ps) [] [] [] [] [] []⟩
  let s1 : Store gapEncΓ GapEncσ :=
    ⟨(none, false, false, false, false),
      mkGEStk (listBitEnc natEnc ps) [] [] (optNatEnc prevOpt).reverse [] [] []⟩
  let s2 : Store gapEncΓ GapEncσ :=
    ⟨(none, false, false, false, false),
      mkGEStk (listBitEnc natEnc ps) (optNatEnc prevOpt) [] [] [] [] []⟩
  let s3 : Store gapEncΓ GapEncσ :=
    ⟨(none, prevOpt.isSome, false, false, false),
      mkGEStk (listBitEnc natEnc ps) (prevStk prevOpt) [] [] [] [] []⟩
  let s4 : Store gapEncΓ GapEncσ :=
    ⟨(none, prevOpt.isSome, (listBitEnc natEnc ps).head?.isSome, false, false),
      mkGEStk (listBitEnc natEnc ps) (prevStk prevOpt) [] [] [] [] []⟩
  let s5 : Store gapEncΓ GapEncσ :=
    ⟨(none, res.1.isSome, false, false, false),
      mkGEStk [] (prevStk res.1) [] [] [] (listBitEnc natEnc res.2).reverse []⟩
  let s6 : Store gapEncΓ GapEncσ :=
    ⟨(none, res.1.isSome, false, false, false),
      mkGEStk [] (prevStk res.1) [] [] [] [] (listBitEnc natEnc res.2)⟩
  let s7 : Store gapEncΓ GapEncσ :=
    ⟨(none, false, false, false, false),
      mkGEStk [] (optNatEnc res.1) [] [] [] [] ([true, false] ++ listBitEnc natEnc res.2)⟩
  let s8 : Store gapEncΓ GapEncσ :=
    ⟨(none, false, false, false, false),
      mkGEStk [] [] [] (optNatEnc res.1).reverse [] [] ([true, false] ++ listBitEnc natEnc res.2)⟩
  let s9 : Store gapEncΓ GapEncσ :=
    ⟨(none, false, false, false, false),
      mkGEStk [] [] [] [] [] [] (pairBitEnc optNatEnc (listBitEnc natEnc) res)⟩
  have hs0 : initStore GapEncK.kIn (none, false, false, false, false)
      ((pairBitEnc optNatEnc (listBitEnc natEnc) (prevOpt, ps)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkGEStk, pairBitEnc]
  have hs9 : s9 = haltStore GapEncK.kOut (none, false, false, false, false)
      ((pairBitEnc optNatEnc (listBitEnc natEnc) res).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkGEStk]
  have rP1 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      geReadDoubledProg s0 (2 * (optNatEnc prevOpt).length + 4) 0 B s1 :=
    geReadDoubled_spec (fun _ => gapEncodeChunkProg) false _ rfl (optNatEnc prevOpt)
      (listBitEnc natEnc ps) [] [] [] [] [] B (by simp [B]; omega)
  have rP2 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (transferMapStackProg GapEncK.kRev GapEncK.kPrev _root_.id geSl)
      s1 (2 * (optNatEnc prevOpt).length + 2) 0 B s2 := by
    have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
      (body := fun _ => gapEncodeChunkProg) GapEncK.kRev GapEncK.kPrev (by decide) _root_.id geSl s1
    have hcond : (GapEncK.kRev ≠ GapEncK.kIn ∧ GapEncK.kRev ≠ GapEncK.kOut) ∨
        GapEncK.kPrev = GapEncK.kIn ∨ GapEncK.kPrev = GapEncK.kOut := .inl (by decide)
    have hl : (s1.stk GapEncK.kRev).length = (optNatEnc prevOpt).length := by simp [s1, mkGEStk]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rP1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkGEStk, Function.update]
  have rP3 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (.act (.pop .kPrev (fun _ o => (none, o.getD false, false, false, false)) .done))
      s2 1 0 B s3 := by
    have hrun : (Action.pop (Γ := gapEncΓ) (σ := GapEncσ) .kPrev
        (fun _ o => (none, o.getD false, false, false, false)) .done).run s2 = s3 := by
      cases prevOpt <;>
        · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [s2, mkGEStk, optNatEnc, prevStk, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s2 rP2.end_le_space
      (by rw [hrun, geWorkSpace]; simp [B]; omega)
  have rP4 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (.act (.peek .kIn (fun v o => (none, v.2.1, o.isSome, false, false)) .done))
      s3 1 0 B s4 :=
    RunsWithin.act_le _ s3 rP3.end_le_space
      (by change storeWorkSpace GapEncK.kIn GapEncK.kOut s3 ≤ B; exact rP3.end_le_space)
  have rLoop : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (.loop (fun v => v.2.2.1)
        (.seq geStepElemProg
          (.act (.peek .kIn (fun v o => (none, v.2.1, o.isSome, false, false)) .done))))
      s4 (4 * (prevStk prevOpt).length + 22 * (listBitEnc natEnc ps).length + 1) 0 B s5 := by
    simpa [s4, s5, res] using hmain ps prevOpt [] (by simp [B]; omega)
  have rE1 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (transferMapStackProg GapEncK.kGaps GapEncK.kOut _root_.id geSl)
      s5 (2 * (listBitEnc natEnc res.2).length + 2) 0 B s6 := by
    have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
      (body := fun _ => gapEncodeChunkProg) GapEncK.kGaps GapEncK.kOut (by decide) _root_.id geSl s5
    have hl : (s5.stk GapEncK.kGaps).length = (listBitEnc natEnc res.2).length := by simp [s5, mkGEStk]
    simp only [or_true, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rLoop.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s5, mkGEStk, Function.update]
  have rE2 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (.act (.push .kOut (fun _ => false) (.push .kOut (fun _ => true)
        (.push .kPrev (fun v => v.2.1) (.load (fun _ => (none, false, false, false, false)) .done)))))
      s6 1 0 B s7 := by
    have hrun : (Action.push (Γ := gapEncΓ) (σ := GapEncσ) .kOut (fun _ => false)
        (.push .kOut (fun _ => true)
          (.push .kPrev (fun v => v.2.1) (.load (fun _ => (none, false, false, false, false)) .done)))).run s6 = s7 := by
      cases hres1 : res.1 <;>
        · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [s6, hres1, mkGEStk, optNatEnc, prevStk, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s6 rE1.end_le_space
      (by rw [hrun, geWorkSpace]; simp [B]; omega)
  have rE3 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (transferMapStackProg GapEncK.kPrev GapEncK.kRev _root_.id geSl)
      s7 (2 * (optNatEnc res.1).length + 2) 0 B s8 := by
    have hr := transferMapStackProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
      (body := fun _ => gapEncodeChunkProg) GapEncK.kPrev GapEncK.kRev (by decide) _root_.id geSl s7
    have hcond : (GapEncK.kPrev ≠ GapEncK.kIn ∧ GapEncK.kPrev ≠ GapEncK.kOut) ∨
        GapEncK.kRev = GapEncK.kIn ∨ GapEncK.kRev = GapEncK.kOut := .inl (by decide)
    have hl : (s7.stk GapEncK.kPrev).length = (optNatEnc res.1).length := rfl
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rE2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s7, mkGEStk, Function.update]
  have rE4 : RunsWithin GapEncK.kIn GapEncK.kOut (fun _ => gapEncodeChunkProg)
      (doublePrependProg GapEncK.kRev GapEncK.kOut rfl rfl geSl)
      s8 (2 * (optNatEnc res.1).length + 2) 0 B s9 := by
    have hmapCast : ∀ (h : Bool = Bool) (xs : List Bool), xs.map (cast h) = xs := by
      intro h xs; induction xs with | nil => rfl | cons b bs ih => simp [ih]
    have hr := doublePrependProg_spec (k₀ := GapEncK.kIn) (k₁ := GapEncK.kOut)
      (body := fun _ => gapEncodeChunkProg) GapEncK.kRev GapEncK.kOut (by decide) rfl rfl geSl s8
      (optNatEnc res.1) (by simp [s8, mkGEStk, hmapCast])
    simp only [or_true, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rE3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s8, mkGEStk, pairBitEnc, Function.update, List.append_assoc, hmapCast]
  rw [hs0, ← hs9]
  exact (rP1.seq (rP2.seq (rP3.seq (rP4.seq (rLoop.seq (rE1.seq (rE2.seq (rE3.seq rE4)))))))).mono
    (by omega) (by simp) (by simp)

/-- Linear-time, linear-space incremental gap encoder `(prevOpt, ps) ↦ gapEncodeChunk prevOpt ps`! -/
noncomputable def tmGapEncodeChunk :
    TM2Spec (pairBitEnc optNatEnc (listBitEnc natEnc))
      (pairBitEnc optNatEnc (listBitEnc natEnc))
      (fun p => gapEncodeChunk p.1 p.2) :=
  TM2Spec.of_stackProg
    (K := GapEncK) (Γ := gapEncΓ) (σ := GapEncσ) (P := Unit)
    (pairBitEnc optNatEnc (listBitEnc natEnc))
    (pairBitEnc optNatEnc (listBitEnc natEnc))
    (fun p => gapEncodeChunk p.1 p.2)
    .kIn .kOut (none, false, false, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => gapEncodeChunkProg) ()
    (fun _ => gapEncodeChunkProg_noPush)
    (fun _ => gapEncodeChunkProg_noPop)
    (fun p => 40 * ((optNatEnc p.1).length + (listBitEnc natEnc p.2).length) + 40)
    0
    (fun p => 6 * ((optNatEnc p.1).length + (listBitEnc natEnc p.2).length) + 8)
    (fun p => gapEncodeChunkProg_runsWithin p.1 p.2)

lemma tmGapEncodeChunk_timeOf_le (p : Option ℕ × List ℕ) :
    tmGapEncodeChunk.timeOf p ≤
      40 * ((optNatEnc p.1).length + (listBitEnc natEnc p.2).length) + 42 := le_rfl

lemma tmGapEncodeChunk_spaceOf_le (p : Option ℕ × List ℕ) :
    tmGapEncodeChunk.spaceOf p ≤
      12 * ((optNatEnc p.1).length + (listBitEnc natEnc p.2).length) + 15 := by
  change 6 * ((optNatEnc p.1).length + (listBitEnc natEnc p.2).length) + 8 + 0 + 1 +
    (pairBitEnc optNatEnc (listBitEnc natEnc) p).length +
    (pairBitEnc optNatEnc (listBitEnc natEnc) (gapEncodeChunk p.1 p.2)).length ≤ _
  rw [pairBitEnc_length, pairBitEnc_length]
  have h1 := gapEncodeChunk_prev_len_le p.1 p.2
  have h2 := gapEncodeChunk_bitlen_le p.1 p.2
  omega

/-! ## Section 4: Zero-Buffer Binary Prime Streaming Helper (`tmGapDecodeChunk`, `streamOut_gapBlocks`) -/

private inductive GapDecK
  | kIn | kP | kG | kRev | kRevGaps | kOut
  deriving DecidableEq

private instance : Fintype GapDecK where
  elems := {.kIn, .kP, .kG, .kRev, .kRevGaps, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def gapDecΓ : GapDecK → Type
  | .kIn => Bool
  | .kP => Bool
  | .kG => Bool
  | .kRev => Bool
  | .kRevGaps => Bool
  | .kOut => Option Bool

/-- Register for `tmGapDecodeChunk`: `(slot, loopFlag, carryOrBorrow, aux)`. -/
private abbrev GapDecσ := Option Bool × Bool × Bool × Bool

private def gdSl : Slot GapDecσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def mkGDStk (sIn sP sG sRev sRevGaps : List Bool) (sOut : List (Option Bool)) :
    ∀ k : GapDecK, List (gapDecΓ k)
  | .kIn => sIn
  | .kP => sP
  | .kG => sG
  | .kRev => sRev
  | .kRevGaps => sRevGaps
  | .kOut => sOut

private lemma gdWorkSpace (v : GapDecσ) (sIn sP sG sRev sRevGaps : List Bool)
    (sOut : List (Option Bool)) :
    storeWorkSpace GapDecK.kIn GapDecK.kOut
      (⟨v, mkGDStk sIn sP sG sRev sRevGaps sOut⟩ : Store gapDecΓ GapDecσ) =
      sP.length + sG.length + sRev.length + sRevGaps.length := by
  have hfilt : (Finset.univ.filter (fun k : GapDecK => k ≠ GapDecK.kIn ∧ k ≠ GapDecK.kOut)) =
      {.kP, .kG, .kRev, .kRevGaps} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mkGDStk]; omega

/-- Pop one doubled-bit pair from stack `src` (`kIn` or `kRevGaps`) onto `kRev`. -/
private def gdPopPairAct (src : GapDecK) (hsrc : gapDecΓ src = Bool) : Action gapDecΓ GapDecσ :=
  .pop src (fun v o => (v.1, v.2.1, false, (o.map (cast hsrc)).getD true))
    (.pop src (fun v o => (o.map (cast hsrc), !v.2.2.2, false, v.2.2.2))
      (.branch (fun v => v.2.1)
        (.push .kRev (fun v => v.1.getD false) (.load (fun _ => (none, true, false, false)) .done))
        (.load (fun _ => (none, false, false, false)) .done)))

private def gdReadDoubledProg (src : GapDecK) (hsrc : gapDecΓ src = Bool) : Prog Unit gapDecΓ GapDecσ :=
  .seq (.act (.load (fun _ => (none, true, false, false)) .done))
    (.loop (fun v => v.2.1) (.act (gdPopPairAct src hsrc)))

/-- Unpack `kRev = l.reverse` simultaneously into `kG = l` and `kRevGaps = doubleBits l ++ [true, false] ++ kRevGaps`. -/
private def gdUnpackGapProg : Prog Unit gapDecΓ GapDecσ :=
  .seq (.act (.push .kRevGaps (fun _ => false) (.push .kRevGaps (fun _ => true)
      (.pop .kRev gdSl.set .done))))
    (.loop (fun v => v.1.isSome)
      (.act (.push .kG (fun v => v.1.getD false)
        (.push .kRevGaps (fun v => v.1.getD false)
          (.push .kRevGaps (fun _ => false)
            (.pop .kRev gdSl.set .done))))))

/-- Full-adder step: pops `kP` and `kG`, pushes sum bit onto `kRev`, updates carry. -/
private def gdAddStepAct : Action gapDecΓ GapDecσ :=
  .pop .kP (fun v o => (o, false, v.2.2.1, false))
    (.pop .kG (fun v o => (v.1, false, v.2.2.1, o.getD false))
      (.push .kRev (fun v => addSum (v.1.getD false) v.2.2.2 v.2.2.1)
        (.load (fun v => (none, false, addCarry (v.1.getD false) v.2.2.2 v.2.2.1, false))
          (.peek .kP (fun v o => (none, o.isSome || v.2.2.1, v.2.2.1, false))
            (.peek .kG (fun v o => (none, v.2.1 || o.isSome, v.2.2.1, false)) .done)))))

private def gdAddProg : Prog Unit gapDecΓ GapDecσ :=
  .seq (.act (.peek .kP (fun _ o => (none, o.isSome, false, false))
      (.peek .kG (fun v o => (none, v.2.1 || o.isSome, false, false)) .done)))
    (.loop (fun v => v.2.1) (.act gdAddStepAct))

/-- Full-subtractor step: pops `kP` and `kG`, pushes diff bit onto `kRev`, updates borrow. -/
private def gdSubStepAct : Action gapDecΓ GapDecσ :=
  .pop .kP (fun v o => (o, false, v.2.2.1, false))
    (.pop .kG (fun v o => (v.1, false, v.2.2.1, o.getD false))
      (.push .kRev (fun v => subDiff (v.1.getD false) v.2.2.2 v.2.2.1)
        (.load (fun v => (none, false, subBorrow (v.1.getD false) v.2.2.2 v.2.2.1, false))
          (.peek .kP (fun v o => (none, o.isSome, v.2.2.1, false))
            (.peek .kG (fun v o => (none, v.2.1 || o.isSome, v.2.2.1, false)) .done)))))

private def gdSubProg : Prog Unit gapDecΓ GapDecσ :=
  .seq (.act (.peek .kP (fun _ o => (none, o.isSome, false, false))
      (.peek .kG (fun v o => (none, v.2.1 || o.isSome, false, false)) .done)))
    (.loop (fun v => v.2.1) (.act gdSubStepAct))

private def gdStripRevProg : Prog Unit gapDecΓ GapDecσ :=
  .seq (.act (.peek .kRev (fun _ o => (none, o == some false, false, false)) .done))
    (.loop (fun v => v.2.1)
      (.act (.pop .kRev (fun v _ => v)
        (.peek .kRev (fun _ o => (none, o == some false, false, false)) .done))))

/-- Emit `encodeNatDelim p` onto `kOut` while preserving `kP = natEnc p`. -/
private def gdEmitPProg : Prog Unit gapDecΓ GapDecσ :=
  .seq (transferMapStackProg GapDecK.kP GapDecK.kRev _root_.id gdSl)
    (.seq (.act (.push .kOut (fun _ => none) .done))
      (dupMapStackProg GapDecK.kRev GapDecK.kP GapDecK.kOut _root_.id Option.some gdSl))

private def gapDecodeChunkProg : Prog Unit gapDecΓ GapDecσ :=
  -- 1. Read p₀ from kIn -> kRev -> kP
  .seq (gdReadDoubledProg .kIn rfl)
    (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
      -- 2. Phase 1: stream gaps from kIn, push onto kRevGaps, accumulate kP += g
      (.seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))
        (.seq (.loop (fun v => v.2.1)
          (.seq (gdReadDoubledProg .kIn rfl)
            (.seq gdUnpackGapProg
              (.seq gdAddProg
                (.seq gdStripRevProg
                  (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
                    (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))))))))
          -- 3. Phase 2: pop gaps from kRevGaps, emit kP -> kOut, update kP -= g
          (.seq (.act (.peek .kRevGaps (fun _ o => (none, o.isSome, false, false)) .done))
            (.seq (.loop (fun v => v.2.1)
              (.seq (gdReadDoubledProg .kRevGaps rfl)
                (.seq (transferMapStackProg GapDecK.kRev GapDecK.kG _root_.id gdSl)
                  (.seq gdEmitPProg
                    (.seq gdSubProg
                      (.seq (.cond (fun v => v.2.2.1)
                          (.seq (clearStackProg GapDecK.kRev gdSl)
                            (.act (.load (fun _ => (none, false, false, false)) .done)))
                          gdStripRevProg)
                        (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
                          (.act (.peek .kRevGaps (fun _ o => (none, o.isSome, false, false)) .done)))))))))
              -- 4. Clear final kP (= p₀)
              (clearStackProg GapDecK.kP gdSl))))))

private lemma gapDecodeChunkProg_noPush : gapDecodeChunkProg.noPush .kIn := by
  refine ⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩,
      ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
      ⟨⟨trivial, trivial⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨⟨by decide, trivial⟩, dupMapStackProg_noPush _ _ _ _ (by decide) (by decide) _ _ _⟩⟩,
      ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
      ⟨⟨⟨clearStackProg_noPush _ _ _, trivial⟩, ⟨trivial, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩,
     clearStackProg_noPush _ _ _⟩⟩⟩⟩⟩⟩

private lemma gapDecodeChunkProg_noPop : gapDecodeChunkProg.noPop .kOut := by
  refine ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
      ⟨⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
      ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨trivial, dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _⟩⟩,
      ⟨⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
      ⟨⟨⟨clearStackProg_noPop _ _ (by decide) _, trivial⟩, ⟨trivial, ⟨by decide, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩,
     clearStackProg_noPop _ _ (by decide) _⟩⟩⟩⟩⟩⟩

private lemma gdReadDoubled_kIn_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (v0 : GapDecσ) (l rest sP sG sRevGaps : List Bool) (sOut : List (Option Bool)) (B : ℕ)
    (hB : sP.length + sG.length + l.length + sRevGaps.length ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body (gdReadDoubledProg .kIn rfl)
      ⟨v0, mkGDStk (doubleBits l ++ [true, false] ++ rest) sP sG [] sRevGaps sOut⟩
      (2 * l.length + 4) 0 B
      ⟨(none, false, false, false), mkGDStk rest sP sG l.reverse sRevGaps sOut⟩ := by
  have hloop : ∀ (xs acc : List Bool),
      sP.length + sG.length + (xs.length + acc.length) + sRevGaps.length ≤ B →
      RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun v => v.2.1) (.act (gdPopPairAct .kIn rfl)))
        ⟨(none, true, false, false),
          mkGDStk (doubleBits xs ++ [true, false] ++ rest) sP sG acc sRevGaps sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨(none, false, false, false), mkGDStk rest sP sG (xs.reverse ++ acc) sRevGaps sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false), mkGDStk ([true, false] ++ rest) sP sG acc sRevGaps sOut⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false), mkGDStk rest sP sG acc sRevGaps sOut⟩
      have hstep : (gdPopPairAct .kIn rfl).run st0 = st1 := by
        dsimp only [gdPopPairAct, Action.run, st0]
        simp only [mkGDStk, List.cons_append, List.head?_cons, List.tail_cons, Option.map_some,
          cast_eq, Option.getD_some, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGDStk, Function.update]
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act (gdPopPairAct .kIn rfl)) st0 1 0 B st1 := by
        rw [← hstep]
        exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB'; omega)
          (by rw [hstep, gdWorkSpace]; simp at hB'; omega)
      have r2 : RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun v => v.2.1) (.act (gdPopPairAct .kIn rfl)))
          st1 1 0 B st1 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [gdWorkSpace]; simp at hB'; omega)
      simpa [doubleBits, st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (by simp) (by simp)
    | cons b bs ih =>
      intro acc hB'
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false),
          mkGDStk (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sP sG acc sRevGaps sOut⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false),
          mkGDStk (doubleBits bs ++ [true, false] ++ rest) sP sG (b :: acc) sRevGaps sOut⟩
      have hstep : (gdPopPairAct .kIn rfl).run st0 = st1 := by
        dsimp only [gdPopPairAct, Action.run, st0]
        simp only [mkGDStk, List.head?_cons, List.tail_cons, Option.map_some, cast_eq,
          Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGDStk, Function.update]
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act (gdPopPairAct .kIn rfl)) st0 1 0 B st1 := by
        rw [← hstep]
        exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, st0] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨v0, mkGDStk (doubleBits l ++ [true, false] ++ rest) sP sG [] sRevGaps sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, true, false, false), mkGDStk (doubleBits l ++ [true, false] ++ rest) sP sG [] sRevGaps sOut⟩
  have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.load (fun _ => (none, true, false, false)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [gdWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [gdWorkSpace]; simp; omega)
  have rL : RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun v => v.2.1) (.act (gdPopPairAct .kIn rfl)))
      s1 (2 * l.length + 3) 0 B
      ⟨(none, false, false, false), mkGDStk rest sP sG l.reverse sRevGaps sOut⟩ := by
    simpa [s1] using hloop l [] (by simp; omega)
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma gdReadDoubled_kRevGaps_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (v0 : GapDecσ) (l rest sIn sP sG : List Bool) (sOut : List (Option Bool)) (B : ℕ)
    (hB : sP.length + sG.length + (2 * l.length + 2 + rest.length) ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body (gdReadDoubledProg .kRevGaps rfl)
      ⟨v0, mkGDStk sIn sP sG [] (doubleBits l ++ [true, false] ++ rest) sOut⟩
      (2 * l.length + 4) 0 B
      ⟨(none, false, false, false), mkGDStk sIn sP sG l.reverse rest sOut⟩ := by
  have hloop : ∀ (xs acc : List Bool),
      sP.length + sG.length + acc.length + (2 * xs.length + 2 + rest.length) ≤ B →
      RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun v => v.2.1) (.act (gdPopPairAct .kRevGaps rfl)))
        ⟨(none, true, false, false),
          mkGDStk sIn sP sG acc (doubleBits xs ++ [true, false] ++ rest) sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨(none, false, false, false), mkGDStk sIn sP sG (xs.reverse ++ acc) rest sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false), mkGDStk sIn sP sG acc ([true, false] ++ rest) sOut⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false), mkGDStk sIn sP sG acc rest sOut⟩
      have hstep : (gdPopPairAct .kRevGaps rfl).run st0 = st1 := by
        dsimp only [gdPopPairAct, Action.run, st0]
        simp only [mkGDStk, List.cons_append, List.head?_cons, List.tail_cons, Option.map_some,
          cast_eq, Option.getD_some, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGDStk, Function.update]
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act (gdPopPairAct .kRevGaps rfl)) st0 1 0 B st1 := by
        rw [← hstep]
        exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
      have r2 : RunsWithin GapDecK.kIn GapDecK.kOut body
          (.loop (fun v => v.2.1) (.act (gdPopPairAct .kRevGaps rfl))) st1 1 0 B st1 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
      simpa [doubleBits, st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (by simp) (by simp)
    | cons b bs ih =>
      intro acc hB'
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false),
          mkGDStk sIn sP sG acc (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sOut⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false),
          mkGDStk sIn sP sG (b :: acc) (doubleBits bs ++ [true, false] ++ rest) sOut⟩
      have hstep : (gdPopPairAct .kRevGaps rfl).run st0 = st1 := by
        dsimp only [gdPopPairAct, Action.run, st0]
        simp only [mkGDStk, List.head?_cons, List.tail_cons, Option.map_some, cast_eq,
          Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGDStk, Function.update]
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act (gdPopPairAct .kRevGaps rfl)) st0 1 0 B st1 := by
        rw [← hstep]
        exact RunsWithin.act_le _ st0
          (by rw [gdWorkSpace]; simp [doubleBits_length] at hB' ⊢; omega)
          (by rw [hstep, gdWorkSpace]; simp [doubleBits_length] at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, st0] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨v0, mkGDStk sIn sP sG [] (doubleBits l ++ [true, false] ++ rest) sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, true, false, false), mkGDStk sIn sP sG [] (doubleBits l ++ [true, false] ++ rest) sOut⟩
  have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.load (fun _ => (none, true, false, false)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0
      (by rw [gdWorkSpace]; simp [doubleBits_length]; omega)
      (by dsimp only [Action.run, s0]; rw [gdWorkSpace]; simp [doubleBits_length]; omega)
  have rL : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.loop (fun v => v.2.1) (.act (gdPopPairAct .kRevGaps rfl)))
      s1 (2 * l.length + 3) 0 B ⟨(none, false, false, false), mkGDStk sIn sP sG l.reverse rest sOut⟩ := by
    simpa [s1] using hloop l [] (by simp; omega)
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma gdUnpackGap_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (sIn sP l sRevGaps : List Bool) (sOut : List (Option Bool)) (B : ℕ)
    (hB : sP.length + 3 * l.length + 2 + sRevGaps.length ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body gdUnpackGapProg
      ⟨(none, false, false, false), mkGDStk sIn sP [] l.reverse sRevGaps sOut⟩
      (2 * l.length + 2) 0 B
      ⟨(none, false, false, false),
        mkGDStk sIn sP l [] (doubleBits l ++ [true, false] ++ sRevGaps) sOut⟩ := by
  let stepAct : Action gapDecΓ GapDecσ :=
    .push .kG (fun v => v.1.getD false)
      (.push .kRevGaps (fun v => v.1.getD false)
        (.push .kRevGaps (fun _ => false)
          (.pop .kRev gdSl.set .done)))
  have hdouble_append : ∀ u v : List Bool, doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
    intro u v; induction u with | nil => rfl | cons x xs ih => simp [doubleBits, ih]
  have hloop : ∀ (rem gAcc dAcc : List Bool),
      sP.length + gAcc.length + 3 * rem.length + dAcc.length ≤ B →
      RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
        ⟨(rem.head?, false, false, false), mkGDStk sIn sP gAcc rem.tail dAcc sOut⟩
        (2 * rem.length + 1) 0 B
        ⟨(none, false, false, false),
          mkGDStk sIn sP (rem.reverse ++ gAcc) [] (doubleBits rem.reverse ++ dAcc) sOut⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro gAcc dAcc hB'
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
    | cons b bs ih =>
      intro gAcc dAcc hB'
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(some b, false, false, false), mkGDStk sIn sP gAcc bs dAcc sOut⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(bs.head?, false, false, false), mkGDStk sIn sP (b :: gAcc) bs.tail (false :: b :: dAcc) sOut⟩
      have hstep : stepAct.run st0 = st1 := by
        dsimp only [stepAct, Action.run, st0, gdSl]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkGDStk, Function.update]
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act stepAct) st0 1 0 B st1 := by
        rw [← hstep]
        exact RunsWithin.act_le _ st0
          (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, gdWorkSpace]; simp [List.length_tail] at hB' ⊢; omega)
      have rRest := ih (b :: gAcc) (false :: b :: dAcc) (by simp at hB' ⊢; omega)
      have hg : bs.reverse ++ (b :: gAcc) = (b :: bs).reverse ++ gAcc := by
        simp [List.reverse_cons, List.append_assoc]
      have hd : doubleBits bs.reverse ++ (false :: b :: dAcc) = doubleBits (b :: bs).reverse ++ dAcc := by
        simp [List.reverse_cons, hdouble_append, doubleBits, List.append_assoc]
      rw [hg, hd] at rRest
      simpa [st0] using (RunsWithin.loop_true (f := fun v => v.1.isSome) rfl r1 rRest).mono
        (by simp; omega) (by simp) (by simp)
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn sP [] l.reverse sRevGaps sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(l.reverse.head?, false, false, false),
      mkGDStk sIn sP [] l.reverse.tail ([true, false] ++ sRevGaps) sOut⟩
  have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.push .kRevGaps (fun _ => false) (.push .kRevGaps (fun _ => true)
        (.pop .kRev gdSl.set .done)))) s0 1 0 B s1 := by
    have hrun : (Action.push (Γ := gapDecΓ) (σ := GapDecσ) .kRevGaps (fun _ => false)
        (.push .kRevGaps (fun _ => true) (.pop .kRev gdSl.set .done))).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, mkGDStk, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s0
      (by rw [gdWorkSpace]; simp; omega)
      (by rw [hrun, gdWorkSpace]; simp; omega)
  have rL := hloop l.reverse [] ([true, false] ++ sRevGaps) (by simp; omega)
  simpa [gdUnpackGapProg, s0, s1, List.reverse_reverse, List.append_assoc] using (r0.seq rL).mono (by simp; omega) (by simp) (by simp)

private lemma gdAdd_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (sIn sP sG sRevGaps : List Bool) (sOut : List (Option Bool)) (B : ℕ)
    (hB : sP.length + sG.length + (max sP.length sG.length + 1) + sRevGaps.length ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body gdAddProg
      ⟨(none, false, false, false), mkGDStk sIn sP sG [] sRevGaps sOut⟩
      (2 * (max sP.length sG.length + 1) + 2) 0 B
      ⟨(none, false, false, false),
        mkGDStk sIn [] [] (addBitsList sP sG false).reverse sRevGaps sOut⟩ := by
  have hloop : ∀ (u v revAcc : List Bool) (c : Bool),
      u.length + v.length + (max u.length v.length + 1 + revAcc.length) + sRevGaps.length ≤ B →
      RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun w => w.2.1) (.act gdAddStepAct))
        ⟨(none, ((u.head?.isSome || c) || v.head?.isSome), c, false),
          mkGDStk sIn u v revAcc sRevGaps sOut⟩
        (2 * (max u.length v.length + 1) + 1) 0 B
        ⟨(none, false, false, false),
          mkGDStk sIn [] [] ((addBitsList u v c).reverse ++ revAcc) sRevGaps sOut⟩ := by
    intro u
    induction u with
    | nil =>
      intro v
      induction v with
      | nil =>
        intro revAcc c hB'
        cases c with
        | false =>
          have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun w => w.2.1) (.act gdAddStepAct))
              ⟨(none, false, false, false), mkGDStk sIn [] [] revAcc sRevGaps sOut⟩
              (2 * (max ([] : List Bool).length ([] : List Bool).length + 1) + 1) 0 B
              ⟨(none, false, false, false), mkGDStk sIn [] [] revAcc sRevGaps sOut⟩ :=
            (RunsWithin.loop_false (f := fun w : GapDecσ => w.2.1) rfl).mono (by simp) le_rfl
              (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
          simpa [addBitsList] using r0
        | true =>
          let st0 : Store gapDecΓ GapDecσ :=
            ⟨(none, true, true, false), mkGDStk sIn [] [] revAcc sRevGaps sOut⟩
          let st1 : Store gapDecΓ GapDecσ :=
            ⟨(none, false, false, false), mkGDStk sIn [] [] (true :: revAcc) sRevGaps sOut⟩
          have hstep : gdAddStepAct.run st0 = st1 := by
            dsimp only [gdAddStepAct, Action.run, st0]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [mkGDStk, addSum, Function.update]
          have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdAddStepAct) st0 1 0 B st1 := by
            rw [← hstep]
            exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
              (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
          have r2 : RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun w => w.2.1) (.act gdAddStepAct))
              st1 1 0 B st1 :=
            (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
          simpa [addBitsList, st0, st1] using
            (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b bs ihv =>
        intro revAcc c hB'
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, c, false), mkGDStk sIn [] (b :: bs) revAcc sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, ((false || addCarry false b c) || bs.head?.isSome), addCarry false b c, false),
            mkGDStk sIn [] bs (addSum false b c :: revAcc) sRevGaps sOut⟩
        have hstep : gdAddStepAct.run st0 = st1 := by
          dsimp only [gdAddStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdAddStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihv (addSum false b c :: revAcc) (addCarry false b c) (by simp at hB' ⊢; omega)
        have happ : (addBitsList [] bs (addCarry false b c)).reverse ++ (addSum false b c :: revAcc) =
            (addBitsList [] (b :: bs) c).reverse ++ revAcc := by
          simp [addBitsList, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        have hbound : 1 + (2 * (max ([] : List Bool).length bs.length + 1) + 1) + 1 ≤
            2 * (max ([] : List Bool).length (b :: bs).length + 1) + 1 := by
          simp; omega
        simpa [st0] using (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono
          hbound (by simp) (by simp)
    | cons a as ihu =>
      intro v revAcc c hB'
      cases v with
      | nil =>
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, c, false), mkGDStk sIn (a :: as) [] revAcc sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, ((as.head?.isSome || addCarry a false c) || false), addCarry a false c, false),
            mkGDStk sIn as [] (addSum a false c :: revAcc) sRevGaps sOut⟩
        have hstep : gdAddStepAct.run st0 = st1 := by
          dsimp only [gdAddStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdAddStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihu [] (addSum a false c :: revAcc) (addCarry a false c) (by simp at hB' ⊢; omega)
        have happ : (addBitsList as [] (addCarry a false c)).reverse ++ (addSum a false c :: revAcc) =
            (addBitsList (a :: as) [] c).reverse ++ revAcc := by
          simp [addBitsList, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        have hbound : 1 + (2 * (max as.length ([] : List Bool).length + 1) + 1) + 1 ≤
            2 * (max (a :: as).length ([] : List Bool).length + 1) + 1 := by
          simp; omega
        simpa [st0] using (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono
          hbound (by simp) (by simp)
      | cons b bs =>
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, c, false), mkGDStk sIn (a :: as) (b :: bs) revAcc sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, ((as.head?.isSome || addCarry a b c) || bs.head?.isSome), addCarry a b c, false),
            mkGDStk sIn as bs (addSum a b c :: revAcc) sRevGaps sOut⟩
        have hstep : gdAddStepAct.run st0 = st1 := by
          dsimp only [gdAddStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdAddStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihu bs (addSum a b c :: revAcc) (addCarry a b c) (by simp at hB' ⊢; omega)
        have happ : (addBitsList as bs (addCarry a b c)).reverse ++ (addSum a b c :: revAcc) =
            (addBitsList (a :: as) (b :: bs) c).reverse ++ revAcc := by
          simp [addBitsList, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        have hbound : 1 + (2 * (max as.length bs.length + 1) + 1) + 1 ≤
            2 * (max (a :: as).length (b :: bs).length + 1) + 1 := by
          simp; omega
        simpa [st0] using (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono
          hbound (by simp) (by simp)
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn sP sG [] sRevGaps sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, ((sP.head?.isSome || false) || sG.head?.isSome), false, false),
      mkGDStk sIn sP sG [] sRevGaps sOut⟩
  have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.peek .kP (fun _ o => (none, o.isSome, false, false))
        (.peek .kG (fun v o => (none, v.2.1 || o.isSome, false, false)) .done))) s0 1 0 B s1 := by
    have hrun : (Action.peek (Γ := gapDecΓ) (σ := GapDecσ) .kP (fun _ o => (none, o.isSome, false, false))
        (.peek .kG (fun v o => (none, v.2.1 || o.isSome, false, false)) .done)).run s0 = s1 := by
      simp [Action.run, s0, s1, mkGDStk]
    rw [← hrun]
    exact RunsWithin.act_le _ s0 (by rw [gdWorkSpace]; simp; omega) (by rw [hrun, gdWorkSpace]; simp; omega)
  have rL := hloop sP sG [] false (by simp; omega)
  simpa [gdAddProg, s0, s1] using (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma gdSub_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (sIn sP sG sRevGaps : List Bool) (sOut : List (Option Bool)) (B : ℕ)
    (hB : sP.length + sG.length + max sP.length sG.length + sRevGaps.length ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body gdSubProg
      ⟨(none, false, false, false), mkGDStk sIn sP sG [] sRevGaps sOut⟩
      (2 * max sP.length sG.length + 2) 0 B
      ⟨(none, false, (subBitsList sP sG false).2, false),
        mkGDStk sIn [] [] (subBitsList sP sG false).1.reverse sRevGaps sOut⟩ := by
  have hloop : ∀ (u v revAcc : List Bool) (bor : Bool),
      u.length + v.length + (max u.length v.length + revAcc.length) + sRevGaps.length ≤ B →
      RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun w => w.2.1) (.act gdSubStepAct))
        ⟨(none, (u.head?.isSome || v.head?.isSome), bor, false),
          mkGDStk sIn u v revAcc sRevGaps sOut⟩
        (2 * max u.length v.length + 1) 0 B
        ⟨(none, false, (subBitsList u v bor).2, false),
          mkGDStk sIn [] [] ((subBitsList u v bor).1.reverse ++ revAcc) sRevGaps sOut⟩ := by
    intro u
    induction u with
    | nil =>
      intro v
      induction v with
      | nil =>
        intro revAcc bor hB'
        have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun w => w.2.1) (.act gdSubStepAct))
            ⟨(none, false, bor, false), mkGDStk sIn [] [] revAcc sRevGaps sOut⟩
            (2 * max ([] : List Bool).length ([] : List Bool).length + 1) 0 B
            ⟨(none, false, bor, false), mkGDStk sIn [] [] revAcc sRevGaps sOut⟩ :=
          (RunsWithin.loop_false (f := fun w : GapDecσ => w.2.1) rfl).mono (by simp) le_rfl
            (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
        simpa [subBitsList] using r0
      | cons b bs ihv =>
        intro revAcc bor hB'
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, bor, false), mkGDStk sIn [] (b :: bs) revAcc sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, (false || bs.head?.isSome), subBorrow false b bor, false),
            mkGDStk sIn [] bs (subDiff false b bor :: revAcc) sRevGaps sOut⟩
        have hstep : gdSubStepAct.run st0 = st1 := by
          dsimp only [gdSubStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdSubStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihv (subDiff false b bor :: revAcc) (subBorrow false b bor) (by simp at hB' ⊢; omega)
        have happ : (subBitsList [] bs (subBorrow false b bor)).1.reverse ++ (subDiff false b bor :: revAcc) =
            (subBitsList [] (b :: bs) bor).1.reverse ++ revAcc := by
          simp [subBitsList, List.reverse_cons, List.append_assoc]
        have hbor : (subBitsList [] bs (subBorrow false b bor)).2 = (subBitsList [] (b :: bs) bor).2 := by
          simp [subBitsList]
        rw [happ, hbor] at rRest
        refine (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono ?_ ?_ ?_
        · simp; omega
        · simp
        · simp
    | cons a as ihu =>
      intro v revAcc bor hB'
      cases v with
      | nil =>
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, bor, false), mkGDStk sIn (a :: as) [] revAcc sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, (as.head?.isSome || false), subBorrow a false bor, false),
            mkGDStk sIn as [] (subDiff a false bor :: revAcc) sRevGaps sOut⟩
        have hstep : gdSubStepAct.run st0 = st1 := by
          dsimp only [gdSubStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdSubStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihu [] (subDiff a false bor :: revAcc) (subBorrow a false bor) (by simp at hB' ⊢; omega)
        have happ : (subBitsList as [] (subBorrow a false bor)).1.reverse ++ (subDiff a false bor :: revAcc) =
            (subBitsList (a :: as) [] bor).1.reverse ++ revAcc := by
          simp [subBitsList, List.reverse_cons, List.append_assoc]
        have hbor : (subBitsList as [] (subBorrow a false bor)).2 = (subBitsList (a :: as) [] bor).2 := by
          simp [subBitsList]
        rw [happ, hbor] at rRest
        refine (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono ?_ ?_ ?_
        · simp; omega
        · simp
        · simp
      | cons b bs =>
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, bor, false), mkGDStk sIn (a :: as) (b :: bs) revAcc sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, (as.head?.isSome || bs.head?.isSome), subBorrow a b bor, false),
            mkGDStk sIn as bs (subDiff a b bor :: revAcc) sRevGaps sOut⟩
        have hstep : gdSubStepAct.run st0 = st1 := by
          dsimp only [gdSubStepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act gdSubStepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ihu bs (subDiff a b bor :: revAcc) (subBorrow a b bor) (by simp at hB' ⊢; omega)
        have happ : (subBitsList as bs (subBorrow a b bor)).1.reverse ++ (subDiff a b bor :: revAcc) =
            (subBitsList (a :: as) (b :: bs) bor).1.reverse ++ revAcc := by
          simp [subBitsList, List.reverse_cons, List.append_assoc]
        have hbor : (subBitsList as bs (subBorrow a b bor)).2 = (subBitsList (a :: as) (b :: bs) bor).2 := by
          simp [subBitsList]
        rw [happ, hbor] at rRest
        refine (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono ?_ ?_ ?_
        · simp; omega
        · simp
        · simp
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn sP sG [] sRevGaps sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, (sP.head?.isSome || sG.head?.isSome), false, false), mkGDStk sIn sP sG [] sRevGaps sOut⟩
  have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.peek .kP (fun _ o => (none, o.isSome, false, false))
        (.peek .kG (fun v o => (none, v.2.1 || o.isSome, false, false)) .done))) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [gdWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [gdWorkSpace]; simp; omega)
  have rL := hloop sP sG [] false (by simp; omega)
  simpa [gdSubProg, s0, s1] using (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma gdStripRev_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (v0 : GapDecσ) (sIn sP sG xs sRevGaps : List Bool) (sOut : List (Option Bool)) (B : ℕ)
    (hB : sP.length + sG.length + xs.length + sRevGaps.length ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body gdStripRevProg
      ⟨v0, mkGDStk sIn sP sG xs sRevGaps sOut⟩
      (2 * xs.length + 2) 0 B
      ⟨(none, false, false, false), mkGDStk sIn sP sG (stripRev xs) sRevGaps sOut⟩ := by
  let stepAct : Action gapDecΓ GapDecσ :=
    .pop .kRev (fun v _ => v) (.peek .kRev (fun _ o => (none, o == some false, false, false)) .done)
  have hloop : ∀ (ys : List Bool),
      sP.length + sG.length + ys.length + sRevGaps.length ≤ B →
      RunsWithin GapDecK.kIn GapDecK.kOut body (.loop (fun v => v.2.1) (.act stepAct))
        ⟨(none, (ys.head? == some false), false, false), mkGDStk sIn sP sG ys sRevGaps sOut⟩
        (2 * ys.length + 1) 0 B
        ⟨(none, false, false, false), mkGDStk sIn sP sG (stripRev ys) sRevGaps sOut⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro hB'
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
    | cons b bs ih =>
      intro hB'
      cases b with
      | true =>
        exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
      | false =>
        let st0 : Store gapDecΓ GapDecσ :=
          ⟨(none, true, false, false), mkGDStk sIn sP sG (false :: bs) sRevGaps sOut⟩
        let st1 : Store gapDecΓ GapDecσ :=
          ⟨(none, (bs.head? == some false), false, false), mkGDStk sIn sP sG bs sRevGaps sOut⟩
        have hstep : stepAct.run st0 = st1 := by
          dsimp only [stepAct, Action.run, st0]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkGDStk, Function.update]
        have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body (.act stepAct) st0 1 0 B st1 := by
          rw [← hstep]
          exact RunsWithin.act_le _ st0 (by rw [gdWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, gdWorkSpace]; simp at hB' ⊢; omega)
        have rRest := ih (by simp at hB' ⊢; omega)
        simpa [stripRev, st0] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (by simp) (by simp)
  let s0 : Store gapDecΓ GapDecσ := ⟨v0, mkGDStk sIn sP sG xs sRevGaps sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, (xs.head? == some false), false, false), mkGDStk sIn sP sG xs sRevGaps sOut⟩
  have r0 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.peek .kRev (fun _ o => (none, o == some false, false, false)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [gdWorkSpace]; omega)
      (by dsimp only [Action.run, s0]; rw [gdWorkSpace]; omega)
  exact (r0.seq (hloop xs hB)).mono (by omega) (by simp) (by simp)

private lemma gdEmitP_spec (body : Unit → Prog Unit gapDecΓ GapDecσ)
    (sIn sG sRevGaps : List Bool) (sOut : List (Option Bool)) (p : ℕ) (B : ℕ)
    (hB : 3 * (natEnc p).length + sG.length + sRevGaps.length ≤ B) :
    RunsWithin GapDecK.kIn GapDecK.kOut body gdEmitPProg
      ⟨(none, false, false, false), mkGDStk sIn (natEnc p) sG [] sRevGaps sOut⟩
      (4 * (natEnc p).length + 5) 0 B
      ⟨(none, false, false, false), mkGDStk sIn (natEnc p) sG [] sRevGaps (encodeNatDelim p ++ sOut)⟩ := by
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn (natEnc p) sG [] sRevGaps sOut⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn [] sG (natEnc p).reverse sRevGaps sOut⟩
  let s2 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn [] sG (natEnc p).reverse sRevGaps (none :: sOut)⟩
  let s3 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false), mkGDStk sIn (natEnc p) sG [] sRevGaps (encodeNatDelim p ++ sOut)⟩
  have r1 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (transferMapStackProg GapDecK.kP GapDecK.kRev _root_.id gdSl)
      s0 (2 * (natEnc p).length + 2) 0 B s1 := by
    have hr := transferMapStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut) (body := body)
      GapDecK.kP GapDecK.kRev (by decide) _root_.id gdSl s0
    have hcond : (GapDecK.kP ≠ GapDecK.kIn ∧ GapDecK.kP ≠ GapDecK.kOut) ∨
        GapDecK.kRev = GapDecK.kIn ∨ GapDecK.kRev = GapDecK.kOut := .inl (by decide)
    have hl : (s0.stk GapDecK.kP).length = (natEnc p).length := rfl
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [gdWorkSpace]; simp; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkGDStk, Function.update]
  have r2 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (.act (.push .kOut (fun _ => none) .done)) s1 1 0 B s2 := by
    have hrun : (Action.push (Γ := gapDecΓ) (σ := GapDecσ) .kOut (fun _ => none) .done).run s1 = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s1, mkGDStk, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s1 r1.end_le_space (by rw [hrun, gdWorkSpace]; simp; omega)
  have r3 : RunsWithin GapDecK.kIn GapDecK.kOut body
      (dupMapStackProg GapDecK.kRev GapDecK.kP GapDecK.kOut _root_.id Option.some gdSl)
      s2 (2 * (natEnc p).length + 2) 0 B s3 := by
    have hr := dupMapStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut) (body := body)
      GapDecK.kRev GapDecK.kP GapDecK.kOut (by decide) (by decide) (by decide) _root_.id Option.some gdSl s2
    have hl : (s2.stk GapDecK.kRev).length = (natEnc p).length := by simp [s2, mkGDStk]
    have hws : storeWorkSpace GapDecK.kIn GapDecK.kOut s2 + 2 * (natEnc p).length ≤ B := by
      rw [gdWorkSpace]; simp; omega
    rw [hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkGDStk, encodeNatDelim, Function.update,
      List.map_reverse, List.append_assoc]
  exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)

private lemma gapDecodeAux_reverse_step (p₀ : ℕ) (gs : List ℕ) :
    ∀ g, gapDecodeAux p₀ (gs ++ [g]) = gapDecodeAux p₀ gs ++ [gs.foldl (· + ·) p₀ + g] := by
  induction gs generalizing p₀ with
  | nil => intro g; simp [gapDecodeAux]
  | cons x xs ih =>
    intro g
    simp only [List.cons_append, gapDecodeAux, List.foldl_cons]
    rw [ih (p₀ + x) g]

private lemma gapDecodeAux_le_foldl (p : ℕ) (gs : List ℕ) :
    ∀ x ∈ p :: gapDecodeAux p gs, x ≤ gs.foldl (· + ·) p := by
  induction gs generalizing p with
  | nil => intro x hx; simp [gapDecodeAux] at hx ⊢; omega
  | cons g gs ih =>
    intro x hx
    simp only [List.mem_cons, gapDecodeAux] at hx
    rcases hx with hEq | hx'
    · rw [hEq]
      have hle : p + g ≤ gs.foldl (· + ·) (p + g) := ih (p + g) (p + g) (by simp)
      simp only [List.foldl_cons]; omega
    · simpa [List.foldl_cons] using ih (p + g) x (by simpa [List.mem_cons] using hx')

private lemma gapDecodeAux_gaps_le (p : ℕ) (gs : List ℕ) :
    ∀ g ∈ gs, g ≤ gs.foldl (· + ·) p := by
  induction gs generalizing p with
  | nil => intro g hg; simp at hg
  | cons g₀ gs ih =>
    intro g hg
    simp only [List.mem_cons, List.foldl_cons] at hg ⊢
    rcases hg with rfl | hg'
    · have h := gapDecodeAux_le_foldl (p + g) gs (p + g) (by simp)
      omega
    · exact ih (p + g₀) g hg'

private lemma gapDecodeAux_sum_ge_gaps_local (p : ℕ) (gs : List ℕ) :
    (gs.map (fun g => (natEnc g).length + 1)).sum ≤
      ((gapDecodeAux p gs).map (fun q => (natEnc q).length + 1)).sum := by
  induction gs generalizing p with
  | nil => simp [gapDecodeAux]
  | cons g gs ih =>
    simp only [gapDecodeAux, List.map_cons, List.sum_cons]
    have h1 : (natEnc g).length ≤ (natEnc (p + g)).length := natEnc_length_mono (by omega)
    have h2 := ih (p + g)
    omega

/-- Exact `RunsWithin` certificate for `gapDecodeChunkProg` with working space
`4 * |pFin| + |listBitEnc natEnc gaps| + 4` (COMPLETELY INDEPENDENT of `∑ |pᵢ|`!). -/
theorem gapDecodeChunkProg_runsWithin (p₀ : ℕ) (gaps : List ℕ) :
    let pFin := gaps.foldl (· + ·) p₀
    let outLen := ((gapDecodeAux p₀ gaps).map (fun q => (natEnc q).length + 1)).sum
    RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg) gapDecodeChunkProg
      (initStore GapDecK.kIn (none, false, false, false)
        ((pairBitEnc natEnc (listBitEnc natEnc) (p₀, gaps)).map (Equiv.refl Bool)))
      (40 * outLen + 10 * (natEnc p₀).length + 30) 0
      (4 * (natEnc pFin).length + (listBitEnc natEnc gaps).length + 4)
      (haltStore GapDecK.kOut (none, false, false, false)
        ((encodeNatList (gapDecodeAux p₀ gaps)).map (Equiv.refl (Option Bool)))) := by
  set pFin := gaps.foldl (· + ·) p₀
  set B := 4 * (natEnc pFin).length + (listBitEnc natEnc gaps).length + 4
  -- Phase 1 loop: consume `rem` from `kIn`, accumulate `kP` and push reversed onto `kRevGaps`
  have hphase1 : ∀ (rem : List ℕ) (curP : ℕ) (revAcc : List ℕ),
      rem.foldl (· + ·) curP = pFin →
      (listBitEnc natEnc rem).length + (listBitEnc natEnc revAcc).length ≤ (listBitEnc natEnc gaps).length →
      RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
        (.loop (fun v => v.2.1)
          (.seq (gdReadDoubledProg .kIn rfl)
            (.seq gdUnpackGapProg
              (.seq gdAddProg
                (.seq gdStripRevProg
                  (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
                    (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))))))))
        ⟨(none, (listBitEnc natEnc rem).head?.isSome, false, false),
          mkGDStk (listBitEnc natEnc rem) (natEnc curP) [] [] (listBitEnc natEnc revAcc) []⟩
        (18 * ((gapDecodeAux curP rem).map (fun q => (natEnc q).length + 1)).sum + 1) 0 B
        ⟨(none, false, false, false),
          mkGDStk [] (natEnc pFin) [] [] (listBitEnc natEnc (rem.reverse ++ revAcc)) []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro curP revAcc hfin hlen
      simp only [List.foldl_nil] at hfin
      subst hfin
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
        (by rw [gdWorkSpace]; simp [B] at hlen ⊢; omega)
    | cons g gs ih =>
      intro curP revAcc hfin hlen
      have hhead : (listBitEnc natEnc (g :: gs)).head?.isSome = true := by
        simp [listBitEnc]
      have hlen_cons : (listBitEnc natEnc (g :: gs)).length =
          2 * (natEnc g).length + 2 + (listBitEnc natEnc gs).length := by
        simp [listBitEnc, doubleBits_length]; omega
      have hcur_le : curP ≤ pFin := by
        rw [← hfin]; exact gapDecodeAux_le_foldl curP (g :: gs) curP (by simp)
      have hpg_le : curP + g ≤ pFin := by
        rw [← hfin]; exact gapDecodeAux_le_foldl (curP + g) gs (curP + g) (by simp)
      have hg_le : g ≤ curP + g := by omega
      have hcurL : (natEnc curP).length ≤ (natEnc (curP + g)).length := natEnc_length_mono (by omega)
      have hgL : (natEnc g).length ≤ (natEnc (curP + g)).length := natEnc_length_mono hg_le
      have hpgL : (natEnc (curP + g)).length ≤ (natEnc pFin).length := natEnc_length_mono hpg_le
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false),
          mkGDStk (doubleBits (natEnc g) ++ [true, false] ++ listBitEnc natEnc gs)
            (natEnc curP) [] [] (listBitEnc natEnc revAcc) []⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk (listBitEnc natEnc gs) (natEnc curP) [] (natEnc g).reverse (listBitEnc natEnc revAcc) []⟩
      let st2 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk (listBitEnc natEnc gs) (natEnc curP) (natEnc g) [] (listBitEnc natEnc (g :: revAcc)) []⟩
      let addRes := addBitsList (natEnc curP) (natEnc g) false
      have haddL : addRes.length ≤ max (natEnc curP).length (natEnc g).length + 1 :=
        addBitsList_length_le _ _ _
      let st3 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk (listBitEnc natEnc gs) [] [] addRes.reverse (listBitEnc natEnc (g :: revAcc)) []⟩
      let st4 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk (listBitEnc natEnc gs) [] [] (natEnc (curP + g)).reverse (listBitEnc natEnc (g :: revAcc)) []⟩
      let st5 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk (listBitEnc natEnc gs) (natEnc (curP + g)) [] [] (listBitEnc natEnc (g :: revAcc)) []⟩
      let st6 : Store gapDecΓ GapDecσ :=
        ⟨(none, (listBitEnc natEnc gs).head?.isSome, false, false),
          mkGDStk (listBitEnc natEnc gs) (natEnc (curP + g)) [] [] (listBitEnc natEnc (g :: revAcc)) []⟩
      have hrevG_len : (listBitEnc natEnc (g :: revAcc)).length =
          2 * (natEnc g).length + 2 + (listBitEnc natEnc revAcc).length := by
        simp [listBitEnc, doubleBits_length]; omega
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (gdReadDoubledProg .kIn rfl) st0 (2 * (natEnc g).length + 4) 0 B st1 :=
        gdReadDoubled_kIn_spec (fun _ => gapDecodeChunkProg) _ (natEnc g) (listBitEnc natEnc gs)
          (natEnc curP) [] (listBitEnc natEnc revAcc) [] B (by simp [B] at hlen ⊢; omega)
      have r2 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          gdUnpackGapProg st1 (2 * (natEnc g).length + 2) 0 B st2 := by
        simpa [st2, listBitEnc, List.append_assoc] using
          gdUnpackGap_spec (fun _ => gapDecodeChunkProg) (listBitEnc natEnc gs) (natEnc curP)
            (natEnc g) (listBitEnc natEnc revAcc) [] B (by simp [B, hlen_cons] at hlen ⊢; omega)
      have r3 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          gdAddProg st2 (2 * (max (natEnc curP).length (natEnc g).length + 1) + 2) 0 B st3 :=
        gdAdd_spec (fun _ => gapDecodeChunkProg) (listBitEnc natEnc gs) (natEnc curP) (natEnc g)
          (listBitEnc natEnc (g :: revAcc)) [] B (by simp [B, hrevG_len, hlen_cons] at hlen ⊢; omega)
      have r4 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          gdStripRevProg st3 (2 * addRes.length + 2) 0 B st4 := by
        have hspec := addBitsList_nat_spec curP g
        have hr := gdStripRev_spec (fun _ => gapDecodeChunkProg) (none, false, false, false)
          (listBitEnc natEnc gs) [] [] addRes.reverse (listBitEnc natEnc (g :: revAcc)) [] B
          (by simp [B, hrevG_len, hlen_cons] at hlen ⊢; omega)
        simpa [st3, st4, addRes, hspec] using hr
      have r5 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
          st4 (2 * (natEnc (curP + g)).length + 2) 0 B st5 := by
        have hr := transferMapStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut)
          (body := fun _ => gapDecodeChunkProg) GapDecK.kRev GapDecK.kP (by decide) _root_.id gdSl st4
        have hcond : (GapDecK.kRev ≠ GapDecK.kIn ∧ GapDecK.kRev ≠ GapDecK.kOut) ∨
            GapDecK.kP = GapDecK.kIn ∨ GapDecK.kP = GapDecK.kOut := .inl (by decide)
        have hl : (st4.stk GapDecK.kRev).length = (natEnc (curP + g)).length := by simp [st4, mkGDStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st4, mkGDStk, Function.update]
      have r6 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) st5 1 0 B st6 :=
        RunsWithin.act_le _ st5 r5.end_le_space
          (by change storeWorkSpace GapDecK.kIn GapDecK.kOut st5 ≤ B; exact r5.end_le_space)
      have rRest := ih (curP + g) (g :: revAcc) (by simpa [List.foldl_cons] using hfin)
        (by rw [hrevG_len]; rw [hlen_cons] at hlen; omega)
      have happ : gs.reverse ++ (g :: revAcc) = (g :: gs).reverse ++ revAcc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      have rBody := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
      have htime :
          ((2 * (natEnc g).length + 4) +
            ((2 * (natEnc g).length + 2) +
              ((2 * (max (natEnc curP).length (natEnc g).length + 1) + 2) +
                ((2 * addRes.length + 2) + ((2 * (natEnc (curP + g)).length + 2) + 1))))) +
          (18 * ((gapDecodeAux (curP + g) gs).map (fun q => (natEnc q).length + 1)).sum + 1) + 1 ≤
          18 * ((gapDecodeAux curP (g :: gs)).map (fun q => (natEnc q).length + 1)).sum + 1 := by
        simp only [gapDecodeAux, List.map_cons, List.sum_cons]
        omega
      simpa [listBitEnc, hhead, st0] using rAll.mono htime (by simp) (by simp)
  -- Phase 2 loop: pop reversed gaps from `kRevGaps`, emit `kP -> kOut`, update `kP -= g`
  have hphase2 : ∀ (gs : List ℕ) (outAcc : List (Option Bool)),
      (listBitEnc natEnc gs.reverse).length ≤ (listBitEnc natEnc gaps).length →
      gs.foldl (· + ·) p₀ ≤ pFin →
      RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
        (.loop (fun v => v.2.1)
          (.seq (gdReadDoubledProg .kRevGaps rfl)
            (.seq (transferMapStackProg GapDecK.kRev GapDecK.kG _root_.id gdSl)
              (.seq gdEmitPProg
                (.seq gdSubProg
                  (.seq (.cond (fun v => v.2.2.1)
                      (.seq (clearStackProg GapDecK.kRev gdSl)
                        (.act (.load (fun _ => (none, false, false, false)) .done)))
                      gdStripRevProg)
                    (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
                      (.act (.peek .kRevGaps (fun _ o => (none, o.isSome, false, false)) .done)))))))))
        ⟨(none, (listBitEnc natEnc gs.reverse).head?.isSome, false, false),
          mkGDStk [] (natEnc (gs.foldl (· + ·) p₀)) [] [] (listBitEnc natEnc gs.reverse) outAcc⟩
        (22 * ((gapDecodeAux p₀ gs).map (fun q => (natEnc q).length + 1)).sum + 1) 0 B
        ⟨(none, false, false, false),
          mkGDStk [] (natEnc p₀) [] [] [] (encodeNatList (gapDecodeAux p₀ gs) ++ outAcc)⟩ := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro outAcc _ hle
      have hp0L : (natEnc p₀).length ≤ (natEnc pFin).length := natEnc_length_mono (by simpa using hle)
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
        (by rw [gdWorkSpace]; simp [B, listBitEnc]; omega)
    | append_singleton init g ih =>
      intro outAcc hlen hle
      set pPrev := init.foldl (· + ·) p₀
      set pCur := pPrev + g
      have hfold : (init ++ [g]).foldl (· + ·) p₀ = pCur := by simp [pCur, pPrev]
      have hrev : (init ++ [g]).reverse = g :: init.reverse := by simp
      have hhead : (listBitEnc natEnc (g :: init.reverse)).head?.isSome = true := by
        simp [listBitEnc]
      have hcur_le : pCur ≤ pFin := by rw [← hfold]; exact hle
      have hprev_le : pPrev ≤ pFin := by omega
      have hcurL : (natEnc pCur).length ≤ (natEnc pFin).length := natEnc_length_mono hcur_le
      have hgL : (natEnc g).length ≤ (natEnc pCur).length := natEnc_length_mono (by omega)
      have hprevL : (natEnc pPrev).length ≤ (natEnc pCur).length := natEnc_length_mono (by omega)
      have hlen_rev : (listBitEnc natEnc (g :: init.reverse)).length =
          2 * (natEnc g).length + 2 + (listBitEnc natEnc init.reverse).length := by
        simp [listBitEnc, doubleBits_length]; omega
      rw [hrev] at hlen
      let st0 : Store gapDecΓ GapDecσ :=
        ⟨(none, true, false, false),
          mkGDStk [] (natEnc pCur) [] []
            (doubleBits (natEnc g) ++ [true, false] ++ listBitEnc natEnc init.reverse) outAcc⟩
      let st1 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk [] (natEnc pCur) [] (natEnc g).reverse (listBitEnc natEnc init.reverse) outAcc⟩
      let st2 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk [] (natEnc pCur) (natEnc g) [] (listBitEnc natEnc init.reverse) outAcc⟩
      let st3 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk [] (natEnc pCur) (natEnc g) [] (listBitEnc natEnc init.reverse)
            (encodeNatDelim pCur ++ outAcc)⟩
      set subRes := subBitsList (natEnc pCur) (natEnc g) false
      have hsubLen : subRes.1.length = max (natEnc pCur).length (natEnc g).length :=
        subBitsList_length _ _ _
      let st4 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, subRes.2, false),
          mkGDStk [] [] [] subRes.1.reverse (listBitEnc natEnc init.reverse)
            (encodeNatDelim pCur ++ outAcc)⟩
      have hsubEq : pCur - g = pPrev := by dsimp only [pCur]; omega
      let st5 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk [] [] [] (natEnc pPrev).reverse (listBitEnc natEnc init.reverse)
            (encodeNatDelim pCur ++ outAcc)⟩
      let st6 : Store gapDecΓ GapDecσ :=
        ⟨(none, false, false, false),
          mkGDStk [] (natEnc pPrev) [] [] (listBitEnc natEnc init.reverse)
            (encodeNatDelim pCur ++ outAcc)⟩
      let st7 : Store gapDecΓ GapDecσ :=
        ⟨(none, (listBitEnc natEnc init.reverse).head?.isSome, false, false),
          mkGDStk [] (natEnc pPrev) [] [] (listBitEnc natEnc init.reverse)
            (encodeNatDelim pCur ++ outAcc)⟩
      have r1 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (gdReadDoubledProg .kRevGaps rfl) st0 (2 * (natEnc g).length + 4) 0 B st1 :=
        gdReadDoubled_kRevGaps_spec (fun _ => gapDecodeChunkProg) _ (natEnc g)
          (listBitEnc natEnc init.reverse) [] (natEnc pCur) [] outAcc B
          (by simp [B, hlen_rev] at hlen ⊢; omega)
      have r2 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (transferMapStackProg GapDecK.kRev GapDecK.kG _root_.id gdSl)
          st1 (2 * (natEnc g).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut)
          (body := fun _ => gapDecodeChunkProg) GapDecK.kRev GapDecK.kG (by decide) _root_.id gdSl st1
        have hcond : (GapDecK.kRev ≠ GapDecK.kIn ∧ GapDecK.kRev ≠ GapDecK.kOut) ∨
            GapDecK.kG = GapDecK.kIn ∨ GapDecK.kG = GapDecK.kOut := .inl (by decide)
        have hl : (st1.stk GapDecK.kRev).length = (natEnc g).length := by simp [st1, mkGDStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkGDStk, Function.update]
      have r3 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          gdEmitPProg st2 (4 * (natEnc pCur).length + 5) 0 B st3 :=
        gdEmitP_spec (fun _ => gapDecodeChunkProg) [] (natEnc g) (listBitEnc natEnc init.reverse)
          outAcc pCur B (by simp [B, hlen_rev] at hlen ⊢; omega)
      have r4 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          gdSubProg st3 (2 * max (natEnc pCur).length (natEnc g).length + 2) 0 B st4 :=
        gdSub_spec (fun _ => gapDecodeChunkProg) [] (natEnc pCur) (natEnc g)
          (listBitEnc natEnc init.reverse) (encodeNatDelim pCur ++ outAcc) B
          (by simp [B, hlen_rev] at hlen ⊢; omega)
      have hSpec := subBitsList_nat_spec pCur g
      rw [hsubEq] at hSpec
      have r5 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (.cond (fun v => v.2.2.1)
            (.seq (clearStackProg GapDecK.kRev gdSl)
              (.act (.load (fun _ => (none, false, false, false)) .done)))
            gdStripRevProg)
          st4 (2 * max (natEnc pCur).length (natEnc g).length + 4) 0 B st5 := by
        cases hbor : subRes.2 with
        | true =>
          have hrev0 : (natEnc pPrev).reverse = [] := by
            have := hSpec; dsimp only [subRes] at hbor; rw [hbor] at this; simpa using this.symm
          let stC1 : Store gapDecΓ GapDecσ :=
            ⟨(none, false, true, false),
              mkGDStk [] [] [] [] (listBitEnc natEnc init.reverse) (encodeNatDelim pCur ++ outAcc)⟩
          have rClr : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
              (clearStackProg GapDecK.kRev gdSl) st4 (2 * subRes.1.length + 2) 0 B stC1 := by
            have hr := clearStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut)
              (body := fun _ => gapDecodeChunkProg) GapDecK.kRev gdSl st4
            have hl : (st4.stk GapDecK.kRev).length = subRes.1.length := by simp [st4, mkGDStk]
            rw [hl] at hr
            refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space)
              ((Store.mk.injEq ..).mpr ⟨by simp [st4, hbor, gdSl], ?_⟩)
            funext k; cases k <;> simp [st4, mkGDStk, Function.update]
          have rLd : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
              (.act (.load (fun _ => (none, false, false, false)) .done)) stC1 1 0 B st5 := by
            have hrun : (Action.load (Γ := gapDecΓ) (σ := GapDecσ)
                (fun _ => (none, false, false, false)) .done).run stC1 = st5 := by
              refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
              funext k; cases k <;> simp [stC1, mkGDStk, hrev0]
            rw [← hrun]
            exact RunsWithin.act_le _ stC1 rClr.end_le_space
              (by rw [hrun, gdWorkSpace]; simp [hrev0, B, hlen_rev] at hlen ⊢; omega)
          exact (RunsWithin.cond_true (by simp [st4, hbor]) (rClr.seq rLd)).mono
            (by omega) (by simp) (by simp)
        | false =>
          have hrevEq : stripRev subRes.1.reverse = (natEnc pPrev).reverse := by
            have := hSpec; dsimp only [subRes] at hbor; rw [hbor] at this; simpa using this
          have rSt := gdStripRev_spec (fun _ => gapDecodeChunkProg) (none, false, subRes.2, false)
            [] [] [] subRes.1.reverse (listBitEnc natEnc init.reverse) (encodeNatDelim pCur ++ outAcc) B
            (by simp [hsubLen, B, hlen_rev] at hlen ⊢; omega)
          rw [hrevEq] at rSt
          exact (RunsWithin.cond_false (by simp [hbor]) rSt).mono
            (by simp [hsubLen]) (by simp) (by simp)
      have r6 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
          st5 (2 * (natEnc pPrev).length + 2) 0 B st6 := by
        have hr := transferMapStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut)
          (body := fun _ => gapDecodeChunkProg) GapDecK.kRev GapDecK.kP (by decide) _root_.id gdSl st5
        have hcond : (GapDecK.kRev ≠ GapDecK.kIn ∧ GapDecK.kRev ≠ GapDecK.kOut) ∨
            GapDecK.kP = GapDecK.kIn ∨ GapDecK.kP = GapDecK.kOut := .inl (by decide)
        have hl : (st5.stk GapDecK.kRev).length = (natEnc pPrev).length := by simp [st5, mkGDStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r5.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st5, mkGDStk, Function.update]
      have r7 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
          (.act (.peek .kRevGaps (fun _ o => (none, o.isSome, false, false)) .done)) st6 1 0 B st7 :=
        RunsWithin.act_le _ st6 r6.end_le_space
          (by change storeWorkSpace GapDecK.kIn GapDecK.kOut st6 ≤ B; exact r6.end_le_space)
      have rRest := ih (encodeNatDelim pCur ++ outAcc) (by omega) hprev_le
      have hout_eq : encodeNatList (gapDecodeAux p₀ init) ++ (encodeNatDelim pCur ++ outAcc) =
          encodeNatList (gapDecodeAux p₀ (init ++ [g])) ++ outAcc := by
        rw [gapDecodeAux_reverse_step p₀ init g]
        simp [encodeNatList, List.flatMap_append, pCur, pPrev, List.append_assoc]
      rw [hout_eq] at rRest
      have rBody := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
      have hsum_step :
          ((gapDecodeAux p₀ (init ++ [g])).map (fun q => (natEnc q).length + 1)).sum =
          ((gapDecodeAux p₀ init).map (fun q => (natEnc q).length + 1)).sum +
            ((natEnc pCur).length + 1) := by
        rw [gapDecodeAux_reverse_step p₀ init g, List.map_append, List.sum_append]
        simp [pCur, pPrev]
      have htime :
          ((2 * (natEnc g).length + 4) +
            ((2 * (natEnc g).length + 2) +
              ((4 * (natEnc pCur).length + 5) +
                ((2 * max (natEnc pCur).length (natEnc g).length + 2) +
                  ((2 * max (natEnc pCur).length (natEnc g).length + 4) +
                    ((2 * (natEnc pPrev).length + 2) + 1)))))) +
          (22 * ((gapDecodeAux p₀ init).map (fun q => (natEnc q).length + 1)).sum + 1) + 1 ≤
          22 * ((gapDecodeAux p₀ (init ++ [g])).map (fun q => (natEnc q).length + 1)).sum + 1 := by
        rw [hsum_step]; omega
      simpa [hfold, hrev, listBitEnc, hhead, st0] using rAll.mono htime (by simp) (by simp)
  -- Assemble prologue + Phase 1 + Phase 2 + epilogue!
  have hp0_le : (natEnc p₀).length ≤ (natEnc pFin).length :=
    natEnc_length_mono (gapDecodeAux_le_foldl p₀ gaps p₀ (by simp))
  have hrev_len : (listBitEnc natEnc gaps.reverse).length = (listBitEnc natEnc gaps).length := by
    rw [listBitEnc_length, listBitEnc_length, List.map_reverse, List.sum_reverse]
  let s0 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false),
      mkGDStk (doubleBits (natEnc p₀) ++ [true, false] ++ listBitEnc natEnc gaps) [] [] [] [] []⟩
  let s1 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false),
      mkGDStk (listBitEnc natEnc gaps) [] [] (natEnc p₀).reverse [] []⟩
  let s2 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false),
      mkGDStk (listBitEnc natEnc gaps) (natEnc p₀) [] [] [] []⟩
  let s3 : Store gapDecΓ GapDecσ :=
    ⟨(none, (listBitEnc natEnc gaps).head?.isSome, false, false),
      mkGDStk (listBitEnc natEnc gaps) (natEnc p₀) [] [] [] []⟩
  let s4 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false),
      mkGDStk [] (natEnc pFin) [] [] (listBitEnc natEnc gaps.reverse) []⟩
  let s5 : Store gapDecΓ GapDecσ :=
    ⟨(none, (listBitEnc natEnc gaps.reverse).head?.isSome, false, false),
      mkGDStk [] (natEnc pFin) [] [] (listBitEnc natEnc gaps.reverse) []⟩
  let s6 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false),
      mkGDStk [] (natEnc p₀) [] [] [] (encodeNatList (gapDecodeAux p₀ gaps))⟩
  let s7 : Store gapDecΓ GapDecσ :=
    ⟨(none, false, false, false),
      mkGDStk [] [] [] [] [] (encodeNatList (gapDecodeAux p₀ gaps))⟩
  have hs0 : initStore GapDecK.kIn (none, false, false, false)
      ((pairBitEnc natEnc (listBitEnc natEnc) (p₀, gaps)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkGDStk, pairBitEnc]
  have hs7 : s7 = haltStore GapDecK.kOut (none, false, false, false)
      ((encodeNatList (gapDecodeAux p₀ gaps)).map (Equiv.refl (Option Bool))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkGDStk]
  have rP1 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (gdReadDoubledProg .kIn rfl) s0 (2 * (natEnc p₀).length + 4) 0 B s1 :=
    gdReadDoubled_kIn_spec (fun _ => gapDecodeChunkProg) _ (natEnc p₀) (listBitEnc natEnc gaps)
      [] [] [] [] B (by simp [B]; omega)
  have rP2 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
      s1 (2 * (natEnc p₀).length + 2) 0 B s2 := by
    have hr := transferMapStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut)
      (body := fun _ => gapDecodeChunkProg) GapDecK.kRev GapDecK.kP (by decide) _root_.id gdSl s1
    have hcond : (GapDecK.kRev ≠ GapDecK.kIn ∧ GapDecK.kRev ≠ GapDecK.kOut) ∨
        GapDecK.kP = GapDecK.kIn ∨ GapDecK.kP = GapDecK.kOut := .inl (by decide)
    have hl : (s1.stk GapDecK.kRev).length = (natEnc p₀).length := by simp [s1, mkGDStk]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rP1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkGDStk, Function.update]
  have rP3 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) s2 1 0 B s3 :=
    RunsWithin.act_le _ s2 rP2.end_le_space
      (by change storeWorkSpace GapDecK.kIn GapDecK.kOut s2 ≤ B; exact rP2.end_le_space)
  have rL1 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (.loop (fun v => v.2.1)
        (.seq (gdReadDoubledProg .kIn rfl)
          (.seq gdUnpackGapProg
            (.seq gdAddProg
              (.seq gdStripRevProg
                (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
                  (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))))))))
      s3 (18 * ((gapDecodeAux p₀ gaps).map (fun q => (natEnc q).length + 1)).sum + 1) 0 B s4 := by
    simpa [s3, s4, listBitEnc] using hphase1 gaps p₀ [] rfl (by simp [listBitEnc])
  have rM : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (.act (.peek .kRevGaps (fun _ o => (none, o.isSome, false, false)) .done)) s4 1 0 B s5 :=
    RunsWithin.act_le _ s4 rL1.end_le_space
      (by change storeWorkSpace GapDecK.kIn GapDecK.kOut s4 ≤ B; exact rL1.end_le_space)
  have rL2 : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (.loop (fun v => v.2.1)
        (.seq (gdReadDoubledProg .kRevGaps rfl)
          (.seq (transferMapStackProg GapDecK.kRev GapDecK.kG _root_.id gdSl)
            (.seq gdEmitPProg
              (.seq gdSubProg
                (.seq (.cond (fun v => v.2.2.1)
                    (.seq (clearStackProg GapDecK.kRev gdSl)
                      (.act (.load (fun _ => (none, false, false, false)) .done)))
                    gdStripRevProg)
                  (.seq (transferMapStackProg GapDecK.kRev GapDecK.kP _root_.id gdSl)
                    (.act (.peek .kRevGaps (fun _ o => (none, o.isSome, false, false)) .done)))))))))
      s5 (22 * ((gapDecodeAux p₀ gaps).map (fun q => (natEnc q).length + 1)).sum + 1) 0 B s6 := by
    simpa [s5, s6, pFin] using hphase2 gaps [] (by omega) le_rfl
  have rE : RunsWithin GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg)
      (clearStackProg GapDecK.kP gdSl) s6 (2 * (natEnc p₀).length + 2) 0 B s7 := by
    have hr := clearStackProg_spec (k₀ := GapDecK.kIn) (k₁ := GapDecK.kOut)
      (body := fun _ => gapDecodeChunkProg) GapDecK.kP gdSl s6
    have hl : (s6.stk GapDecK.kP).length = (natEnc p₀).length := rfl
    rw [hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rL2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, mkGDStk, Function.update]
  rw [hs0, ← hs7]
  exact (rP1.seq (rP2.seq (rP3.seq (rL1.seq (rM.seq (rL2.seq rE)))))).mono
    (by omega) (by simp) (by simp [B])

/-- Forward-order gap-chunk decoder `(prevPrime, gaps) ↦ encodeNatList (gapDecodeAux prevPrime gaps)`
running in `O(|prevPrime| + ∑ (|pᵢ| + 1) + 1)` time! -/
noncomputable def tmGapDecodeChunk :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) _root_.id
      (fun p => encodeNatList (gapDecodeAux p.1 p.2)) :=
  TM2Spec.of_stackProg
    (K := GapDecK) (Γ := gapDecΓ) (σ := GapDecσ) (P := Unit)
    (pairBitEnc natEnc (listBitEnc natEnc)) _root_.id
    (fun p => encodeNatList (gapDecodeAux p.1 p.2))
    .kIn .kOut (none, false, false, false) (Equiv.refl Bool) (Equiv.refl (Option Bool))
    (fun _ => gapDecodeChunkProg) ()
    (fun _ => gapDecodeChunkProg_noPush)
    (fun _ => gapDecodeChunkProg_noPop)
    (fun p => 40 * ((gapDecodeAux p.1 p.2).map (fun q => (natEnc q).length + 1)).sum +
      10 * (natEnc p.1).length + 30)
    0
    (fun p => 4 * (natEnc (p.2.foldl (· + ·) p.1)).length + (listBitEnc natEnc p.2).length + 4)
    (fun p => gapDecodeChunkProg_runsWithin p.1 p.2)

lemma tmGapDecodeChunk_timeOf_le (p₀ : ℕ) (gaps : List ℕ) :
    tmGapDecodeChunk.timeOf (p₀, gaps) ≤
      40 * ((gapDecodeAux p₀ gaps).map (fun q => (natEnc q).length + 1)).sum +
        10 * (natEnc p₀).length + 32 := le_rfl

/-- Tight **working-space** (`workSpaceCfg`) certificate for `tmGapDecodeChunk`:
converts `(prevPrime, gaps)` directly to `encodeNatList (gapDecodeAux prevPrime gaps)` on `kOut`
using ONLY `4 * |pFin| + |gaps|_bits + 5` working space (COMPLETELY INDEPENDENT of `∑ |pᵢ|`!). -/
noncomputable def tmGapDecodeChunk_outputsInTimeSpace (p₀ : ℕ) (gaps : List ℕ) :
    TM2OutputsInTimeSpace tmGapDecodeChunk.tm
      (pairBitEnc natEnc (listBitEnc natEnc) (p₀, gaps))
      (some (encodeNatList (gapDecodeAux p₀ gaps)))
      (40 * ((gapDecodeAux p₀ gaps).map (fun q => (natEnc q).length + 1)).sum +
        10 * (natEnc p₀).length + 32)
      (4 * (natEnc (gaps.foldl (· + ·) p₀)).length + (listBitEnc natEnc gaps).length + 5) := by
  have h := @RunsWithin.toTM2OutputsInTimeSpace GapDecK gapDecΓ GapDecσ Unit
    _ _ GapDecK.kIn GapDecK.kOut (fun _ => gapDecodeChunkProg) _ _
    (Fintype.ofEquiv Bool (Equiv.refl Bool)) (none, false, false, false) () _ _ _ _ _
    (gapDecodeChunkProg_runsWithin p₀ gaps)
  simpa only [tmGapDecodeChunk, TM2Spec.of_stackProg, Equiv.coe_refl, List.map_id] using
    h.mono (by omega) (by omega)

/-- Total `TM2Spec.spaceOf` bound for `tmGapDecodeChunk` (useful when decoding a small block
inside `TM2Spec.streamOut`, where the block output length is bounded by `O(|block|_out)`). -/
lemma tmGapDecodeChunk_spaceOf_le (p₀ : ℕ) (gaps : List ℕ) :
    tmGapDecodeChunk.spaceOf (p₀, gaps) ≤
      4 * (natEnc (gaps.foldl (· + ·) p₀)).length + 2 * (natEnc p₀).length +
        2 * (listBitEnc natEnc gaps).length +
        ((gapDecodeAux p₀ gaps).map (fun q => (natEnc q).length + 1)).sum + 7 := by
  change 4 * (natEnc (gaps.foldl (· + ·) p₀)).length + (listBitEnc natEnc gaps).length + 4 + 0 + 1 +
    (pairBitEnc natEnc (listBitEnc natEnc) (p₀, gaps)).length +
    (encodeNatList (gapDecodeAux p₀ gaps)).length ≤ _
  rw [pairBitEnc_length, encodeNatList_length]
  dsimp only [natEnc]
  omega

/-- Zero-buffer prime-stream assembly helper via `TM2Spec.streamOut`:
when a streaming step machine `M_step` emits small prime-stream chunks from last block to first
(e.g. each chunk produced by decoding a `W₁`-block of gaps), the resulting top-level
`TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList primesUpTo` has working space
bounded purely by `O(max_step (blockWorkSpace + chunkOutBits))`, completely independent of the
total `O(N)` binary prime output length! -/
noncomputable def streamOut_gapBlocks_to_tm2ComputableInTimeSpace
    {S : Type} {es : S → List Bool}
    {init : ℕ → S} {step : S → (S × List (Option Bool)) ⊕ List (Option Bool)}
    (M_init : TM2Spec encodingNatBool.encode es init)
    (M_step : TM2Spec es (streamStepEnc es) step)
    (stepTotalT stepPeakS : S → ℕ)
    (htrace : ∀ N,
      StreamTrace step
        (fun st => 2 * M_step.timeOf st +
          2 * (match step st with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
          4 * (match step st with | .inl (st', _) => (es st').length | .inr _ => 0) + 16)
        (fun st => max (M_step.spaceOf st)
          (match step st with | .inl (st', _) => (es st').length | .inr _ => 0))
        (init N) (encodeNatList (primesUpTo N)) (stepTotalT (init N)) (stepPeakS (init N)))
    (time space : ℕ → ℕ)
    (hTime : ∀ N,
      2 * M_init.timeOf N + 4 * (encodingNatBool.encode N).length + 4 * (es (init N)).length +
        stepTotalT (init N) + 16 ≤ time (encodingNatBool.encode N).length)
    (hSpace : ∀ N,
      max (M_init.spaceOf N) (max (stepPeakS (init N))
        (max (encodingNatBool.encode N).length (es (init N)).length)) + 1 ≤
        space (encodingNatBool.encode N).length) :
    TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList primesUpTo :=
  streamOut_to_tm2ComputableInTimeSpace primesUpTo M_init M_step stepTotalT stepPeakS htrace
    time space hTime hSpace

/-! ## Section 5: Input-Bit-Length `2^k ≤ 2 N` Asymptotic Transfer Lemmas -/

/-- For every `N ≥ 1`, `N < 2 ^ (encodingNatBool.encode N).length ≤ 2 * N`. -/
theorem two_pow_encodeNatBool_length_le {N : ℕ} (hN : 1 ≤ N) :
    N < 2 ^ (encodingNatBool.encode N).length ∧
      2 ^ (encodingNatBool.encode N).length ≤ 2 * N := by
  rcases PrimeFinTM2.NumberTheory.encodeNatBool_length_bounds hN with ⟨h1, hlo, hhi⟩
  refine ⟨hhi, ?_⟩
  have hpow : 2 ^ (encodingNatBool.encode N).length =
      2 * 2 ^ ((encodingNatBool.encode N).length - 1) := by
    cases hk : (encodingNatBool.encode N).length with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  rw [hpow]
  omega

/-- The bit-length `N ↦ (encodingNatBool.encode N).length` tends to `∞` as `N → ∞`. -/
lemma tendsto_encodeNatBool_length_atTop :
    Tendsto (fun N : ℕ => (encodingNatBool.encode N).length) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B => ⟨2 ^ B, fun N hN => ?_⟩
  have hlt : 2 ^ B < 2 ^ (encodingNatBool.encode N).length :=
    lt_of_le_of_lt hN (lt_two_pow_natEnc_length N)
  have hlt' : B < (encodingNatBool.encode N).length :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

/-- Elementary monotonicity: `u ↦ u / log u` is nondecreasing for `e ≤ u ≤ v`. -/
lemma div_log_mono_of_exp_one_le {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have h1_le_logu : 1 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 1) hu
    rwa [Real.log_exp] at this
  have hlogu_pos : 0 < Real.log u := by linarith
  have hlogv_pos : 0 < Real.log v := lt_of_lt_of_le hlogu_pos (Real.log_le_log hu_pos huv)
  rw [div_le_div_iff₀ hlogu_pos hlogv_pos]
  have hrat : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hrat
  have hnonneg : 0 ≤ v / u - 1 := by
    rw [sub_nonneg, one_le_div hu_pos]; exact huv
  have hmul : Real.log v - Real.log u ≤ (v / u - 1) * Real.log u := by
    calc Real.log v - Real.log u ≤ v / u - 1 := hrat
      _ = (v / u - 1) * 1 := (mul_one _).symm
      _ ≤ (v / u - 1) * Real.log u := mul_le_mul_of_nonneg_left h1_le_logu hnonneg
  have hmul_u := mul_le_mul_of_nonneg_left hmul hu_pos.le
  have hsimp : u * ((v / u - 1) * Real.log u) = (v - u) * Real.log u := by
    field_simp [hu_pos.ne']
  rw [hsimp] at hmul_u
  nlinarith

/-- `(log2 (2 * x) / log3 (2 * x)) - (log2 x / log3 x) → 0` as `x → ∞`. -/
theorem log2_div_log3_two_mul_sub_tendsto_zero :
    Tendsto (fun x : ℝ => log2 (2 * x) / log3 (2 * x) - log2 x / log3 x) atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_zero : Tendsto (fun x : ℝ => Real.log 2 / Real.log x) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log 2)).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hneg_zero : Tendsto (fun x : ℝ => -(Real.log 2 / Real.log x)) atTop (nhds 0) := by
    simpa using hinv_zero.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_zero hinv_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
                    tendsto_log1_atTop.eventually_gt_atTop (1 : ℝ),
                    tendsto_log2_atTop.eventually_gt_atTop (Real.exp 1),
                    tendsto_log3_atTop.eventually_gt_atTop (1 : ℝ)] with x hx1 hL1 h2e h31
    simp only [log1] at hL1
    have hx_le : x ≤ 2 * x := by linarith
    have hlog2_le : log2 x ≤ log2 (2 * x) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hx_le)
    have hmono := div_log_mono_of_exp_one_le h2e.le hlog2_le
    change -(Real.log 2 / Real.log x) ≤ log2 (2 * x) / log3 (2 * x) - log2 x / log3 x
    have hpos : 0 ≤ Real.log 2 / Real.log x := div_nonneg hlog2_pos.le (by linarith)
    change log2 x / log3 x ≤ log2 (2 * x) / log3 (2 * x) at hmono
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
                    tendsto_log1_atTop.eventually_gt_atTop (1 : ℝ),
                    tendsto_log2_atTop.eventually_gt_atTop (1 : ℝ),
                    tendsto_log3_atTop.eventually_gt_atTop (1 : ℝ)] with x hx1 hL1 h21 h31
    simp only [log1] at hL1
    have hLpos : 0 < Real.log x := by linarith
    have h2pos : 0 < log2 x := by linarith
    have h3pos : 0 < log3 x := by linarith
    have hlog2x : Real.log (2 * x) = Real.log x + Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]; ring
    have hlog2_upper : log2 (2 * x) ≤ log2 x + Real.log 2 / Real.log x := by
      unfold log2
      rw [hlog2x]
      have hdiv : Real.log x + Real.log 2 = Real.log x * (1 + Real.log 2 / Real.log x) := by
        field_simp [hLpos.ne']
      rw [hdiv, Real.log_mul hLpos.ne' (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log 2 / Real.log x by positivity)
      linarith
    have hlog3_ge : log3 x ≤ log3 (2 * x) := by
      unfold log3
      exact Real.log_le_log h2pos (Real.log_le_log hLpos (Real.log_le_log (by linarith) (by linarith)))
    have h3_2x_pos : 0 < log3 (2 * x) := lt_of_lt_of_le h3pos hlog3_ge
    have h1 : log2 (2 * x) / log3 (2 * x) ≤ log2 (2 * x) / log3 x := by
      refine div_le_div_of_nonneg_left ?_ h3pos hlog3_ge
      exact le_trans h2pos.le (Real.log_le_log hLpos (Real.log_le_log (by linarith) (by linarith)))
    have h2 : log2 (2 * x) / log3 x - log2 x / log3 x ≤ (Real.log 2 / Real.log x) / log3 x := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) h3pos.le
    have h3 : (Real.log 2 / Real.log x) / log3 x ≤ Real.log 2 / Real.log x := by
      rw [div_le_iff₀ h3pos]
      have hnn : 0 ≤ Real.log 2 / Real.log x := div_nonneg hlog2_pos.le hLpos.le
      calc Real.log 2 / Real.log x = (Real.log 2 / Real.log x) * 1 := (mul_one _).symm
        _ ≤ (Real.log 2 / Real.log x) * log3 x := mul_le_mul_of_nonneg_left h31.le hnn
    linarith

/-- For every `α > 0`, `exp(-(α * log2 (2 * x) / log3 (2 * x))) =O[atTop] exp(-(α * log2 x / log3 x))`. -/
theorem isBigO_exp_log2_div_log3_two_mul {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ => Real.exp (-(α * log2 (2 * x) / log3 (2 * x)))) =O[atTop]
      (fun x : ℝ => Real.exp (-(α * log2 x / log3 x))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
                  tendsto_log1_atTop.eventually_gt_atTop (1 : ℝ),
                  tendsto_log2_atTop.eventually_gt_atTop (Real.exp 1)] with x hx1 hL1 h2e
  simp only [log1] at hL1
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlog2_le : log2 x ≤ log2 (2 * x) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith))
  have hmono := div_log_mono_of_exp_one_le h2e.le hlog2_le
  change log2 x / log3 x ≤ log2 (2 * x) / log3 (2 * x) at hmono
  apply Real.exp_le_exp.mpr
  have hrew1 : α * log2 (2 * x) / log3 (2 * x) = α * (log2 (2 * x) / log3 (2 * x)) := by ring
  have hrew2 : α * log2 x / log3 x = α * (log2 x / log3 x) := by ring
  rw [hrew1, hrew2]
  have hmul := mul_le_mul_of_nonneg_left hmono hα.le
  linarith

/-- Linear-time bit-length transfer: if `T k ≤ C * 2^k + C₀` (or `T k = O(2^k)`), then
`T (|N|_2) = O(N)`. -/
theorem isBigO_bitlen_linear_of_isBigO {T : ℕ → ℕ}
    (hT : (fun k : ℕ => (T k : ℝ)) =O[atTop] (fun k : ℕ => ((2 ^ k : ℕ) : ℝ))) :
    (fun N : ℕ => (T (encodingNatBool.encode N).length : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  have hcomp := hT.comp_tendsto tendsto_encodeNatBool_length_atTop
  refine hcomp.trans (IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h2 := (two_pow_encodeNatBool_length_le hN).2
  exact_mod_cast h2

/-- Explicit linear-time bit-length transfer: if `∀ k, T k ≤ C * 2^k + C₀`, then
`T (|N|_2) = O(N)`. -/
theorem isBigO_bitlen_linear {T : ℕ → ℕ} {C C₀ : ℕ}
    (hT : ∀ k : ℕ, T k ≤ C * 2 ^ k + C₀) :
    (fun N : ℕ => (T (encodingNatBool.encode N).length : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  refine isBigO_bitlen_linear_of_isBigO (IsBigO.of_bound ((C + C₀ : ℕ) : ℝ) ?_)
  filter_upwards [eventually_ge_atTop 0] with k _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hle : T k ≤ (C + C₀) * 2 ^ k := by
    have := hT k
    have hC0 : C₀ ≤ C₀ * 2 ^ k := Nat.le_mul_of_pos_right C₀ (by omega)
    have hdist : (C + C₀) * 2 ^ k = C * 2 ^ k + C₀ * 2 ^ k := by ring
    omega
  exact_mod_cast hle

/-- Helper: eventually `log2 N / log3 N ≤ log2 (2 ^ |N|_2) / log3 (2 ^ |N|_2)` for `N : ℕ`. -/
private lemma eventually_log2_div_log3_le_bitlen :
    ∀ᶠ N : ℕ in atTop,
      0 < Real.log (N : ℝ) ∧
      0 < Real.log (Real.log (N : ℝ)) ∧
      0 < Real.log (Real.log (Real.log (N : ℝ))) ∧
      Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))) ≤
        Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ)) /
          Real.log (Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ))) := by
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
                  (tendsto_log1_atTop.comp hnat).eventually_gt_atTop (1 : ℝ),
                  (tendsto_log2_atTop.comp hnat).eventually_gt_atTop (Real.exp 1),
                  (tendsto_log3_atTop.comp hnat).eventually_gt_atTop (1 : ℝ)] with N hN hL1 h2e h31
  simp only [Function.comp_apply, log1, log2, log3] at hL1 h2e h31
  have hN1 : 1 ≤ N := by omega
  have hlt : (N : ℝ) < ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ) := by
    exact_mod_cast (two_pow_encodeNatBool_length_le hN1).1
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have h2pos : 0 < Real.log (Real.log (N : ℝ)) := lt_trans (Real.exp_pos 1) h2e
  have h3pos : 0 < Real.log (Real.log (Real.log (N : ℝ))) := by linarith
  have hlog2_le : Real.log (Real.log (N : ℝ)) ≤
      Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ)) :=
    Real.log_le_log hLpos (Real.log_le_log (by positivity) hlt.le)
  exact ⟨hLpos, h2pos, h3pos, div_log_mono_of_exp_one_le h2e.le hlog2_le⟩

/-- Shared exponential comparison lemma for ALL `ε > 0`:
eventually `exp(-(log 2 - ε/2) * log2(2^|N|) / log3(2^|N|)) ≤ exp(-(log 2 - ε) * log2 N / log3 N)`. -/
private lemma eventually_exp_bitlen_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-((Real.log 2 - ε / 2) *
        Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ)) /
          Real.log (Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ))))) ≤
      Real.exp (-((Real.log 2 - ε) *
        Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))))) := by
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiff_small : ∀ᶠ N : ℕ in atTop,
      log2 (2 * (N : ℝ)) / log3 (2 * (N : ℝ)) - log2 (N : ℝ) / log3 (N : ℝ) ≤ 1 := by
    have h := log2_div_log3_two_mul_sub_tendsto_zero.comp hnat
    exact (tendsto_order.mp h).2 1 zero_lt_one |>.mono fun N hN => hN.le
  have hq_big : ∀ᶠ N : ℕ in atTop,
      |Real.log 2 - ε / 2| / (ε / 2) < log2 (N : ℝ) / log3 (N : ℝ) :=
    (tendsto_log2_div_log3_atTop.comp hnat).eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop 2,
                  (tendsto_log1_atTop.comp hnat).eventually_gt_atTop (1 : ℝ),
                  (tendsto_log2_atTop.comp hnat).eventually_gt_atTop (Real.exp 1),
                  (tendsto_log3_atTop.comp hnat).eventually_gt_atTop (1 : ℝ),
                  hdiff_small, hq_big] with N hN hL1 h2e h31 hdiff hbig
  simp only [Function.comp_apply, log1] at hL1
  simp only [Function.comp_apply] at h2e h31
  set M : ℕ := 2 ^ (encodingNatBool.encode N).length
  have hN1 : 1 ≤ N := by omega
  have hlt : (N : ℝ) < (M : ℝ) := by exact_mod_cast (two_pow_encodeNatBool_length_le hN1).1
  have hle : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (two_pow_encodeNatBool_length_le hN1).2
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hlog2_NM : log2 (N : ℝ) ≤ log2 (M : ℝ) :=
    Real.log_le_log hLpos (Real.log_le_log (by positivity) hlt.le)
  have hlog2_M2N : log2 (M : ℝ) ≤ log2 (2 * (N : ℝ)) :=
    Real.log_le_log (lt_of_lt_of_le hLpos (Real.log_le_log (by positivity) hlt.le))
      (Real.log_le_log (by positivity) hle)
  have hq_lo : log2 (N : ℝ) / log3 (N : ℝ) ≤ log2 (M : ℝ) / log3 (M : ℝ) :=
    div_log_mono_of_exp_one_le h2e.le hlog2_NM
  have hq_hi : log2 (M : ℝ) / log3 (M : ℝ) ≤ log2 (2 * (N : ℝ)) / log3 (2 * (N : ℝ)) :=
    div_log_mono_of_exp_one_le (le_trans h2e.le hlog2_NM) hlog2_M2N
  have hgap_nn : 0 ≤ log2 (M : ℝ) / log3 (M : ℝ) - log2 (N : ℝ) / log3 (N : ℝ) := by linarith
  have hgap_le1 : log2 (M : ℝ) / log3 (M : ℝ) - log2 (N : ℝ) / log3 (N : ℝ) ≤ 1 := by linarith
  have hprod : |Real.log 2 - ε / 2| ≤ (ε / 2) * (log2 (N : ℝ) / log3 (N : ℝ)) := by
    have h1 := (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp hbig
    linarith
  have habs : -(Real.log 2 - ε / 2) * (log2 (M : ℝ) / log3 (M : ℝ) - log2 (N : ℝ) / log3 (N : ℝ)) ≤
      |Real.log 2 - ε / 2| := by
    have h1 : -(Real.log 2 - ε / 2) ≤ |Real.log 2 - ε / 2| := neg_le_abs _
    calc -(Real.log 2 - ε / 2) * (log2 (M : ℝ) / log3 (M : ℝ) - log2 (N : ℝ) / log3 (N : ℝ))
        ≤ |Real.log 2 - ε / 2| * (log2 (M : ℝ) / log3 (M : ℝ) - log2 (N : ℝ) / log3 (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hgap_nn
      _ ≤ |Real.log 2 - ε / 2| * 1 := mul_le_mul_of_nonneg_left hgap_le1 (abs_nonneg _)
      _ = |Real.log 2 - ε / 2| := mul_one _
  apply Real.exp_le_exp.mpr
  have hrewM : (Real.log 2 - ε / 2) * Real.log (Real.log (M : ℝ)) /
      Real.log (Real.log (Real.log (M : ℝ))) =
      (Real.log 2 - ε / 2) * (log2 (M : ℝ) / log3 (M : ℝ)) := by unfold log2 log3; ring
  have hrewN : (Real.log 2 - ε) * Real.log (Real.log (N : ℝ)) /
      Real.log (Real.log (Real.log (N : ℝ))) =
      (Real.log 2 - ε) * (log2 (N : ℝ) / log3 (N : ℝ)) := by unfold log2 log3; ring
  rw [hrewM, hrewN]
  linarith

/-- Theorem 2 gap-output time bit-length transfer:
for any `ε > 0`, `O(2^k * exp(-(log 2 - ε/2) * log2(2^k) / log3(2^k)))` transfers cleanly to
`O(N * exp(-(log 2 - ε) * log2 N / log3 N))`! -/
theorem isBigO_bitlen_gapTime {T : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hT : (fun k : ℕ => (T k : ℝ)) =O[atTop]
      (fun k : ℕ =>
        ((2 ^ k : ℕ) : ℝ) *
          Real.exp (-((Real.log 2 - ε / 2) *
            Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) /
              Real.log (Real.log (Real.log ((2 ^ k : ℕ) : ℝ))))))) :
    (fun N : ℕ => (T (encodingNatBool.encode N).length : ℝ)) =O[atTop]
      (fun N : ℕ =>
        (N : ℝ) *
          Real.exp (-((Real.log 2 - ε) *
            Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))))) := by
  have hcomp := hT.comp_tendsto tendsto_encodeNatBool_length_atTop
  refine hcomp.trans (IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_ge_atTop 2, eventually_exp_bitlen_le hε] with N hN hexp
  dsimp only [Function.comp_apply]
  have hM_le : ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (two_pow_encodeNatBool_length_le (by omega : 1 ≤ N)).2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ) *
        Real.exp (-((Real.log 2 - ε / 2) *
          Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ)) /
            Real.log (Real.log (Real.log ((2 ^ (encodingNatBool.encode N).length : ℕ) : ℝ)))))
      ≤ (2 * (N : ℝ)) *
        Real.exp (-((Real.log 2 - ε) *
          Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))))) :=
        mul_le_mul hM_le hexp (Real.exp_pos _).le (by positivity)
    _ = 2 * ((N : ℝ) *
        Real.exp (-((Real.log 2 - ε) *
          Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))))) := by ring

/-- Theorem 2 space bit-length transfer:
`O(2^k * log2(2^k) / log1(2^k))` transfers cleanly to `O(N * log2 N / log1 N)`. -/
theorem isBigO_bitlen_thm2Space {S : ℕ → ℕ}
    (hS : (fun k : ℕ => (S k : ℝ)) =O[atTop]
      (fun k : ℕ =>
        ((2 ^ k : ℕ) : ℝ) * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) /
          Real.log ((2 ^ k : ℕ) : ℝ))) :
    (fun N : ℕ => (S (encodingNatBool.encode N).length : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
  have hcomp := hS.comp_tendsto tendsto_encodeNatBool_length_atTop
  refine hcomp.trans (IsBigO.of_bound 4 ?_)
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,
                  (tendsto_log1_atTop.comp hnat).eventually_gt_atTop (1 : ℝ),
                  (tendsto_log2_atTop.comp hnat).eventually_gt_atTop (Real.log 2)] with N hN hL1 h2
  simp only [Function.comp_apply, log1, log2] at hL1 h2
  dsimp only [Function.comp_apply]
  set M : ℕ := 2 ^ (encodingNatBool.encode N).length
  have hN1 : 1 ≤ N := by omega
  have hlt : (N : ℝ) < (M : ℝ) := by exact_mod_cast (two_pow_encodeNatBool_length_le hN1).1
  have hle : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (two_pow_encodeNatBool_length_le hN1).2
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLM_ge : Real.log (N : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hlt.le
  have hLM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hLpos hLM_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pos : 0 < Real.log (Real.log (N : ℝ)) := lt_trans hlog2_pos h2
  have hlog2M_le : Real.log (Real.log (M : ℝ)) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    have hM_sq : (M : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      nlinarith
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hM_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog2_le := Real.log_le_log hLM_pos hlogM_le
    rw [Real.log_mul (by norm_num) hLpos.ne'] at hlog2_le
    linarith
  have h2M_pos : 0 < Real.log (Real.log (M : ℝ)) :=
    lt_of_lt_of_le h2pos (Real.log_le_log hLpos hLM_ge)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ)
      ≤ (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hLpos hLM_ge
    _ ≤ (2 * (N : ℝ)) * (2 * Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hle hlog2M_le h2M_pos.le (by positivity)) hLpos.le
    _ = 4 * ((N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by ring

/-- Theorem 1 space bit-length transfer:
for any `ε > 0`, `O((2^k / log1(2^k)) * exp(-(log 2 - ε/2) * log2(2^k) / log3(2^k)))` transfers
cleanly to `O((N / log1 N) * exp(-(log 2 - ε) * log2 N / log3 N))`! -/
theorem isBigO_bitlen_thm1Space {S : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hS : (fun k : ℕ => (S k : ℝ)) =O[atTop]
      (fun k : ℕ =>
        (((2 ^ k : ℕ) : ℝ) / Real.log ((2 ^ k : ℕ) : ℝ)) *
          Real.exp (-((Real.log 2 - ε / 2) *
            Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) /
              Real.log (Real.log (Real.log ((2 ^ k : ℕ) : ℝ))))))) :
    (fun N : ℕ => (S (encodingNatBool.encode N).length : ℝ)) =O[atTop]
      (fun N : ℕ =>
        ((N : ℝ) / Real.log (N : ℝ)) *
          Real.exp (-((Real.log 2 - ε) *
            Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))))) := by
  have hcomp := hS.comp_tendsto tendsto_encodeNatBool_length_atTop
  refine hcomp.trans (IsBigO.of_bound 2 ?_)
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
                  (tendsto_log1_atTop.comp hnat).eventually_gt_atTop (1 : ℝ),
                  eventually_exp_bitlen_le hε] with N hN hL1 hexp
  simp only [Function.comp_apply, log1] at hL1
  dsimp only [Function.comp_apply]
  set M : ℕ := 2 ^ (encodingNatBool.encode N).length
  have hN1 : 1 ≤ N := by omega
  have hlt : (N : ℝ) < (M : ℝ) := by exact_mod_cast (two_pow_encodeNatBool_length_le hN1).1
  have hle : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (two_pow_encodeNatBool_length_le hN1).2
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLM_ge : Real.log (N : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hlt.le
  have hLM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hLpos hLM_ge
  have hdiv : (M : ℝ) / Real.log (M : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
    calc (M : ℝ) / Real.log (M : ℝ)
        ≤ (M : ℝ) / Real.log (N : ℝ) := div_le_div_of_nonneg_left (by positivity) hLpos hLM_ge
      _ ≤ (2 * (N : ℝ)) / Real.log (N : ℝ) := div_le_div_of_nonneg_right hle hLpos.le
      _ = 2 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((M : ℝ) / Real.log (M : ℝ)) *
        Real.exp (-((Real.log 2 - ε / 2) *
          Real.log (Real.log (M : ℝ)) / Real.log (Real.log (Real.log (M : ℝ)))))
      ≤ (2 * ((N : ℝ) / Real.log (N : ℝ))) *
        Real.exp (-((Real.log 2 - ε) *
          Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ))))) :=
        mul_le_mul hdiv hexp (Real.exp_pos _).le (by positivity)
    _ = 2 * (((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (-((Real.log 2 - ε) *
          Real.log (Real.log (N : ℝ)) / Real.log (Real.log (Real.log (N : ℝ)))))) := by ring

/-- Elementary monotonicity of `x ↦ x * (Real.log x) ^ α` for `x ≥ exp (max 1 (-α))`. -/
private lemma mul_log_rpow_mono {α x y : ℝ}
    (hx : Real.exp (max 1 (-α)) ≤ x) (hxy : x ≤ y) :
    x * (Real.log x) ^ α ≤ y * (Real.log y) ^ α := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hlogx_ge : max 1 (-α) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlogx_ge)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlogx_pos hlog_le
  by_cases hα : 0 ≤ α
  · exact mul_le_mul hxy (Real.rpow_le_rpow hlogx_pos.le hlog_le hα)
      (Real.rpow_nonneg hlogx_pos.le α) hy_pos.le
  · push Not at hα
    set β : ℝ := -α
    have hβ_pos : 0 < β := by linarith
    have hβ_le : β ≤ Real.log x := le_trans (le_max_right _ _) hlogx_ge
    have hratio_log : Real.log (Real.log y / Real.log x) ≤
        (Real.log y - Real.log x) / Real.log x := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogy_pos hlogx_pos)
      have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
        field_simp [hlogx_pos.ne']
      linarith
    have hβ_mul : β * Real.log (Real.log y / Real.log x) ≤ Real.log (y / x) := by
      rw [Real.log_div hy_pos.ne' hx_pos.ne']
      have hsub_nn : 0 ≤ Real.log y - Real.log x := by linarith
      calc β * Real.log (Real.log y / Real.log x)
          ≤ β * ((Real.log y - Real.log x) / Real.log x) :=
            mul_le_mul_of_nonneg_left hratio_log hβ_pos.le
        _ = (β / Real.log x) * (Real.log y - Real.log x) := by ring
        _ ≤ 1 * (Real.log y - Real.log x) := by
            refine mul_le_mul_of_nonneg_right ?_ hsub_nn
            exact (div_le_one hlogx_pos).mpr hβ_le
        _ = Real.log y - Real.log x := one_mul _
    have hrpow : (Real.log y / Real.log x) ^ β ≤ y / x := by
      rw [Real.rpow_def_of_pos (div_pos hlogy_pos hlogx_pos)]
      calc Real.exp (Real.log (Real.log y / Real.log x) * β)
          ≤ Real.exp (Real.log (y / x)) := Real.exp_le_exp.mpr (by linarith)
        _ = y / x := Real.exp_log (div_pos hy_pos hx_pos)
    rw [Real.div_rpow hlogy_pos.le hlogx_pos.le] at hrpow
    have hcross : (Real.log y) ^ β * x ≤ y * (Real.log x) ^ β := by
      have h1 := (div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos β) hx_pos).mp hrpow
      linarith
    have hα_eq : α = -β := by dsimp only [β]; ring
    rw [hα_eq, Real.rpow_neg hlogx_pos.le, Real.rpow_neg hlogy_pos.le, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos β)
        (Real.rpow_pos_of_pos hlogy_pos β)]
    linarith

/-- From `PrimeFinTM2.Model.MulInTime κ` (`κ > 0`), extract a `FinTM2` multiplier `M` together
with the monotone-envelope asymptotic bound
`(fun k => (mulTimeBound M k : ℝ)) =O[atTop] (fun k => (k : ℝ) * (Real.log k) ^ (1 - κ))`. -/
theorem mulInTime_gives_mulTimeBound {κ : ℝ} (_hκ : 0 < κ) (h : MulInTime κ) :
    ∃ M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2),
      (fun k : ℕ => (mulTimeBound M k : ℝ)) =O[atTop]
        (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := by
  rcases h with ⟨M, hO⟩
  refine ⟨M, ?_⟩
  rcases hO.bound with ⟨C₀, hC₀⟩
  rcases eventually_atTop.mp hC₀ with ⟨N₀, hN₀⟩
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K₀ : ℕ := max (max N₀ 3) (Nat.ceil (Real.exp (max 1 (-(1 - κ)))) + 1)
  set B₀ : ℕ := mulTimeBound M K₀
  -- Show `k * (log k)^(1 - κ) → ∞` so the constant `B₀` is absorbed for large `k`.
  have hg_atTop : Tendsto (fun k : ℕ => (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) atTop atTop := by
    have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hpow_pos : (0 : ℝ) < (1 : ℝ) / (2 * (|1 - κ| + 1)) := by positivity
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / (2 * (|1 - κ| + 1)))) :=
      isLittleO_log_rpow_atTop hpow_pos
    have hbound := hlo.bound zero_lt_one
    have hsqrt_atTop : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
      PrimeMTM.tendsto_sqrt_atTop.comp hnat
    refine tendsto_atTop_mono' atTop ?_ hsqrt_atTop
    filter_upwards [hnat.eventually hbound,
                    (Real.tendsto_log_atTop.comp hnat).eventually_gt_atTop (1 : ℝ),
                    eventually_ge_atTop 3] with k hk hlog1 hk3
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := lt_trans zero_lt_one hlog1
    rw [one_mul, Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at hk
    have hrpow_le : (Real.log (k : ℝ)) ^ |1 - κ| ≤ Real.sqrt (k : ℝ) := by
      have h1 : (Real.log (k : ℝ)) ^ |1 - κ| ≤ ((k : ℝ) ^ ((1 : ℝ) / (2 * (|1 - κ| + 1)))) ^ |1 - κ| :=
        Real.rpow_le_rpow hlog_pos.le hk (abs_nonneg _)
      rw [← Real.rpow_mul hk_pos.le] at h1
      have hexp : (1 : ℝ) / (2 * (|1 - κ| + 1)) * |1 - κ| ≤ (1 : ℝ) / 2 := by
        have hden : 0 < |1 - κ| + 1 := by positivity
        have hlt : |1 - κ| ≤ |1 - κ| + 1 := by linarith
        calc (1 : ℝ) / (2 * (|1 - κ| + 1)) * |1 - κ|
            ≤ (1 : ℝ) / (2 * (|1 - κ| + 1)) * (|1 - κ| + 1) :=
              mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = 1 / 2 := by field_simp [hden.ne']
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have h2 := Real.rpow_le_rpow_of_exponent_le hk1 hexp
      rw [← Real.sqrt_eq_rpow] at h2
      exact le_trans h1 h2
    have hneg_ge : (Real.log (k : ℝ)) ^ (-|1 - κ|) ≤ (Real.log (k : ℝ)) ^ (1 - κ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1.le (neg_abs_le (1 - κ))
    have hinv : (Real.sqrt (k : ℝ))⁻¹ ≤ (Real.log (k : ℝ)) ^ (-|1 - κ|) := by
      rw [Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hrpow_le
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    calc Real.sqrt (k : ℝ)
        = (k : ℝ) * (Real.sqrt (k : ℝ))⁻¹ := by
          have : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          field_simp [hsq_pos.ne']; linarith
      _ ≤ (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ) :=
          mul_le_mul_of_nonneg_left (le_trans hinv hneg_ge) hk_pos.le
  refine IsBigO.of_bound (C + 1) ?_
  filter_upwards [eventually_ge_atTop K₀, hg_atTop.eventually_gt_atTop (B₀ : ℝ)] with k hkK hbig
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 3 ≤ k := le_trans (le_trans (le_max_right N₀ 3) (le_max_left _ _)) hkK
    positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := by
    apply Real.log_pos
    have : 3 ≤ k := le_trans (le_trans (le_max_right N₀ 3) (le_max_left _ _)) hkK
    exact_mod_cast (show 1 < k by omega)
  have hg_pos : 0 < (k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ) :=
    mul_pos hk_pos (Real.rpow_pos_of_pos hlogk_pos _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg_pos.le]
  have hsup_le : ∀ n ∈ Finset.range (k + 1),
      (M.time n : ℝ) ≤ (C + 1) * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := by
    intro n hn
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    by_cases hnK : n ≤ K₀
    · have hleB : M.time n ≤ B₀ := le_mulTimeBound M hnK
      have hleB_R : (M.time n : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hleB
      nlinarith
    · push Not at hnK
      have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 3) (le_max_left _ _)) hnK.le
      have hOn := hN₀ n hnN0
      have hn3 : 3 ≤ n := le_trans (le_trans (le_max_right N₀ 3) (le_max_left _ _)) hnK.le
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlogn_pos.le _))] at hOn
      have hexp_le : Real.exp (max 1 (-(1 - κ))) ≤ (n : ℝ) := by
        have h1 : Real.exp (max 1 (-(1 - κ))) ≤ (Nat.ceil (Real.exp (max 1 (-(1 - κ)))) : ℝ) :=
          Nat.le_ceil _
        have h2 : Nat.ceil (Real.exp (max 1 (-(1 - κ)))) ≤ n := by
          have := le_max_right (max N₀ 3) (Nat.ceil (Real.exp (max 1 (-(1 - κ)))) + 1)
          omega
        exact le_trans h1 (by exact_mod_cast h2)
      have hmono := mul_log_rpow_mono hexp_le (by exact_mod_cast hnk : (n : ℝ) ≤ (k : ℝ))
      have hC0_le : C₀ ≤ C := le_max_left _ _
      have hg_n_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - κ) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlogn_pos.le _)
      calc (M.time n : ℝ)
          ≤ C₀ * ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 - κ)) := hOn
        _ ≤ C * ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 - κ)) := mul_le_mul_of_nonneg_right hC0_le hg_n_nn
        _ ≤ C * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := mul_le_mul_of_nonneg_left hmono hC_pos.le
        _ ≤ (C + 1) * ((k : ℝ) * (Real.log (k : ℝ)) ^ (1 - κ)) := by nlinarith
  have hcast : (mulTimeBound M k : ℝ) = ((Finset.range (k + 1)).sup M.time : ℕ) := rfl
  rw [hcast]
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  rcases Finset.exists_mem_eq_sup (Finset.range (k + 1)) hne M.time with ⟨n, hn, hEq⟩
  rw [hEq]
  exact hsup_le n hn

end PrimeFinTM2.TM2.Main
