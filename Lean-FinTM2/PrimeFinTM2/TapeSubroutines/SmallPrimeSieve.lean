import PrimeFinTM2.TapeSubroutines.BinaryArithmetic
import PrimeMTM.Moduli
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength

/-!
# Small-Prime Trial-Division Sieve & Smooth Odd-Primorial Moduli

Provides three verified, tight-space `TM2Spec` primitives over `natEnc`,
`boolBitEnc`, and `listBitEnc natEnc`:

1. **`tmIsPrimeTrial`**: trial-division primality test `n ↦ decide n.Prime` in
   $O((\sqrt{n} + 1)(|n| + 1)^2)$ time and $O(|n| + 1)$ space.
2. **`tmStreamBit` & `tmPrimesUpToSmall`**: zero-buffer bit-streaming `TM2Spec` combinator and
   small-prime enumerator `n ↦ primesUpTo n` emitting primes in exact ascending order with
   $O((n + 1)(\sqrt{n} + 1)(|n| + 1)^2)$ time and $O(|n| + 1)$ working space (plus output length
   on `kOut`, so total `TM2Spec` space is $O((n + 1)(|n| + 1))$).
3. **`oddPrimorialAbove`, `tmOddPrimorialAbove`, `tmBuildSmoothModuli`**: deterministic construction
   of odd squarefree smooth primorial moduli `W = ∏_{3 ≤ p ≤ y} p ≥ B` and chains `(W₁, W₂, W₃)`
   with `W₁ ∣ W₂ ∣ W₃`, running in Chebyshev-certified polynomial time in `|B|` and
   $O(\text{mulSpace}(O(|B|)) + |B|)$ space.
-/

open Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg

namespace PrimeFinTM2.TM2.TapeSubroutines

/-! ## Section 1: Shared Combinator Helpers & `tmStreamBit` -/

private lemma nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

private lemma nat3Enc_length (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

private lemma comp_time_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 4 * (ea a).length + 4 * (eb (f a)).length +
        4 * (ec (g (f a))).length + 18 := by
  rw [tm2Spec_comp_timeOf]; omega

private lemma comp_space_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  have := tm2Spec_comp_spaceOf_le M₁ M₂ a; omega

private lemma pair_time_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤
      2 * t₁ + 2 * t₂ + 6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 := by
  rw [tm2Spec_pair_timeOf]; omega

private lemma pair_space_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤
      s₁ + s₂ + 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 := by
  have := tm2Spec_pair_spaceOf_le M₁ M₂ a; omega

private lemma cond_time_bound {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {tTest tBranch : ℕ} (hTest : M_test.timeOf a ≤ tTest)
    (hBranch : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ tBranch) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤
      2 * tTest + 2 * tBranch + 6 * (ea a).length +
        4 * (eb (if p a then f a else g a)).length + 20 := by
  rw [tm2Spec_cond_timeOf]; omega

private lemma cond_space_bound {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {sTest sBranch : ℕ} (hTest : M_test.spaceOf a ≤ sTest)
    (hBranch : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ sBranch) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤
      sTest + sBranch + 3 * (ea a).length +
        2 * (eb (if p a then f a else g a)).length + 1 := by
  have := tm2Spec_cond_spaceOf_le M_test M_t M_f a; omega

private noncomputable def tmNatIsZero : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

private lemma tmNatIsZero_timeOf_le (n : ℕ) :
    tmNatIsZero.timeOf n ≤ 80 * ((natEnc n).length + 1) + 120 := by
  dsimp only [tmNatIsZero]
  have hpair := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl
  have hcomp := comp_time_bound _ tmNatEq n hpair (tmNatEq_timeOf_le (n, 0))
  simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_zero,
    boolBitEnc, List.length_singleton] at hcomp
  omega

private lemma tmNatIsZero_spaceOf_le (n : ℕ) :
    tmNatIsZero.spaceOf n ≤ 24 * ((natEnc n).length + 1) + 24 := by
  dsimp only [tmNatIsZero]
  have hpair := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl
  have hcomp := comp_space_bound _ tmNatEq n hpair (tmNatEq_spaceOf_le (n, 0))
  simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_zero,
    boolBitEnc, List.length_singleton] at hcomp
  omega

private noncomputable def tmProj3_1 : TM2Spec nat3Enc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc nat2Enc

private noncomputable def tmProj3_2 : TM2Spec nat3Enc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)

private noncomputable def tmProj3_3 : TM2Spec nat3Enc natEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)

private lemma tmProj3_1_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_1.timeOf p ≤
      8 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 16 := by
  simp only [tmProj3_1, tm2Spec_fst_timeOf, nat2Enc_length]; omega

private lemma tmProj3_1_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_1.spaceOf p ≤
      6 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 8 := by
  simp only [tmProj3_1, tm2Spec_fst_spaceOf, nat2Enc_length]; omega

private lemma tmProj3_2_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_2.timeOf p ≤
      48 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 70 := by
  dsimp only [tmProj3_2]
  have h := comp_time_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, nat3Enc_length, nat2Enc_length] at h; omega

private lemma tmProj3_2_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_2.spaceOf p ≤
      24 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 24 := by
  dsimp only [tmProj3_2]
  have h := comp_space_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, nat3Enc_length, nat2Enc_length] at h; omega

private lemma tmProj3_3_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_3.timeOf p ≤
      48 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 70 := by
  dsimp only [tmProj3_3]
  have h := comp_time_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_timeOf, nat3Enc_length, nat2Enc_length] at h; omega

private lemma tmProj3_3_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmProj3_3.spaceOf p ≤
      24 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) + 24 := by
  dsimp only [tmProj3_3]
  have h := comp_space_bound (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
  simp only [tm2Spec_snd_spaceOf, nat3Enc_length, nat2Enc_length] at h; omega

private lemma natEnc_length_two : (natEnc 2).length = 2 := rfl

private lemma natEnc_length_three : (natEnc 3).length = 2 := rfl

private lemma natEnc_length_succ_le (n : ℕ) : (natEnc (n + 1)).length ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_one]
  · have hpos : 0 < (natEnc n).length := natEnc_length_pos_iff.mpr hn
    have h := natEnc_length_add_le n 1
    rw [natEnc_length_one] at h
    omega

lemma listBitEnc_append {α : Type} (ea : α → List Bool) (xs ys : List α) :
    listBitEnc ea (xs ++ ys) = listBitEnc ea xs ++ listBitEnc ea ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, listBitEnc, ih, List.append_assoc]

/-! ### Zero-Buffer Bit-Streaming Combinator (`tmStreamBit`) -/

/-- Trace witnessing termination of a streaming step `step : α → (List β × α) ⊕ List β`.
Each emitted chunk is prepended onto `kOut`, so `more` builds `rest ++ ch`. -/
inductive BitStreamTrace {α β : Type} (step : α → (List β × α) ⊕ List β)
    (T S : α → ℕ) : α → List β → ℕ → ℕ → Prop
  | done {a : α} {ch : List β} (h : step a = .inr ch) :
      BitStreamTrace step T S a ch (T a) (S a)
  | more {a a' : α} {ch rest : List β} {t s : ℕ}
      (h : step a = .inl (ch, a'))
      (hrest : BitStreamTrace step T S a' rest t s) :
      BitStreamTrace step T S a (rest ++ ch) (T a + t) (max (S a) s)

/-- Well-founded measure induction for building `BitStreamTrace` certificates with uniform
per-step time and space bounds. -/
theorem bitStreamTrace_of_measure {α β : Type} {step : α → (List β × α) ⊕ List β}
    {T S : α → ℕ} (I : α → Prop) (Φ : α → ℕ) (final : α → List β) (stepT stepS : ℕ)
    (hstep : ∀ x, I x →
      T x ≤ stepT ∧ S x ≤ stepS ∧
      match step x with
      | .inr ch => ch = final x
      | .inl (ch, x') => I x' ∧ final x' ++ ch = final x ∧ Φ x' < Φ x) :
    ∀ x, I x →
      ∃ t s, t ≤ (Φ x + 1) * stepT ∧ s ≤ stepS ∧ BitStreamTrace step T S x (final x) t s := by
  intro x hx
  generalize hn : Φ x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases hstep x hx with ⟨hT, hS, hcase⟩
    cases hsx : step x with
    | inr ch =>
      rw [hsx] at hcase
      subst hcase
      refine ⟨T x, S x, ?_, hS, BitStreamTrace.done hsx⟩
      rw [← hn]
      have h1 : 1 * stepT ≤ (Φ x + 1) * stepT := Nat.mul_le_mul_right stepT (by omega)
      have h1' : 1 * stepT = stepT := Nat.one_mul stepT
      omega
    | inl pair =>
      rcases pair with ⟨ch, x'⟩
      rw [hsx] at hcase
      rcases hcase with ⟨hx', hfin, hlt⟩
      have hlt' : Φ x' < n := hn ▸ hlt
      rcases ih (Φ x') hlt' x' hx' rfl with ⟨t', s', ht', hs', htr'⟩
      refine ⟨T x + t', max (S x) s', ?_, max_le hS hs', hfin ▸ BitStreamTrace.more hsx htr'⟩
      rw [← hn]
      have hΦ : Φ x' + 1 ≤ Φ x := hlt
      have hmul : (Φ x' + 1) * stepT ≤ Φ x * stepT := Nat.mul_le_mul_right stepT hΦ
      have hadd : (Φ x + 1) * stepT = Φ x * stepT + stepT := by ring
      omega

private inductive SBitK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype SBitK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def sBitΓ : SBitK → Type := fun _ => Bool

/-- Host register for `tmStreamBit`: `(optBit, contFlag, pairFlag, curTag)`. -/
private abbrev SBitσ := Option Bool × Bool × Bool × Bool

private def sBitSl : Slot SBitσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma sBit_storeWorkSpace (st : Store sBitΓ SBitσ) :
    storeWorkSpace SBitK.kIn SBitK.kOut st = (st.stk SBitK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : SBitK => k ≠ SBitK.kIn ∧ k ≠ SBitK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]

/-- Zero-buffer streaming combinator returning a composable `TM2Spec ea (listBitEnc eb) final`.
At each step, `M` outputs either `.inl (chunk, nextState)` (streaming `chunk` directly onto `kOut`
and reusing `M` on `nextState`) or `.inr finalChunk` (streaming `finalChunk` onto `kOut` and
halting). Working space stays bounded by `max (Sbound a) (ea a).length`, completely independent of
the accumulated output length on `kOut`. -/
noncomputable def tmStreamBit
    {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → (List β × α) ⊕ List β} (final : α → List β)
    (M : TM2Spec ea (sumBitEnc (pairBitEnc (listBitEnc eb) ea) (listBitEnc eb)) step)
    (Tbound Sbound : α → ℕ)
    (htrace : ∀ a, ∃ t s, t ≤ Tbound a ∧ s ≤ Sbound a ∧
      BitStreamTrace step
        (fun x => 2 * M.timeOf x +
          4 * (match step x with
            | .inl (ch, _) => (listBitEnc eb ch).length
            | .inr ch => (listBitEnc eb ch).length) +
          4 * (match step x with
            | .inl (_, x') => (ea x').length
            | .inr _ => 0) + 24)
        (fun x => M.spaceOf x)
        a (final a) t s) :
    TM2Spec ea (listBitEnc eb) final := by
  let totalT : α → ℕ := fun a => Classical.choose (htrace a)
  let peakS : α → ℕ := fun a => Classical.choose (Classical.choose_spec (htrace a))
  let subs : Unit → FinTM2 := fun _ => M.tm
  let _ : Inhabited (FamΓ sBitΓ subs (.inl .kTmp)) := ⟨false⟩
  let _ : Inhabited (FamΓ sBitΓ subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ sBitΓ subs (.inr ⟨(), M.tm.k₀⟩)) := ⟨M.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ SBitσ subs) (FamΓ sBitΓ subs (.inl .kIn)) :=
    sBitSl.liftFamEquiv (Equiv.refl Bool)
  let slTmp : Slot (Famσ SBitσ subs) (FamΓ sBitΓ subs (.inl .kTmp)) :=
    sBitSl.liftFamEquiv (Equiv.refl Bool)
  let slOutSub : Slot (Famσ SBitσ subs) (FamΓ sBitΓ subs (.inr ⟨(), M.tm.k₁⟩)) :=
    sBitSl.liftFamEquiv M.outputAlphabet
  let setContAct : Action (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .load (fun v => ((none, true, false, false), v.2)) .done
  let setPairAct : Action (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .load (fun v => ((none, v.1.2.1, true, false), v.2)) .done
  let popTagAct : Action (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .pop (.inr ⟨(), M.tm.k₁⟩)
      (fun v o =>
        let isCont : Bool := match o with | some x => !(M.outputAlphabet x) | none => false
        ((none, isCont, false, false), v.2))
      .done
  let popPairAct : Action (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .pop (.inr ⟨(), M.tm.k₁⟩)
      (fun v o =>
        let b0 : Bool := match o with | some x => M.outputAlphabet x | none => true
        ((v.1.1, v.1.2.1, v.1.2.2.1, b0), v.2))
      (.pop (.inr ⟨(), M.tm.k₁⟩)
        (fun v o =>
          let b1 : Option Bool := o.map M.outputAlphabet
          ((b1, v.1.2.1, !v.1.2.2.2, v.1.2.2.2), v.2))
        (.branch (fun v => v.1.2.2.1)
          (.push (.inl SBitK.kTmp) (fun v => v.1.1.getD false)
            (.load (fun v => ((none, v.1.2.1, true, false), v.2)) .done))
          (.load (fun v => ((none, v.1.2.1, false, false), v.2)) .done)))
  let loopBody : Prog Unit (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .seq (runFamilyProg subs ())
    (.seq (.act popTagAct)
    (.cond (fun v => v.1.2.1)
      -- Continue branch: extract doubled chunk to kTmp -> kOut, then next state M.k₁ -> kTmp -> M.k₀
      (.seq (.act setPairAct)
      (.seq (.loop (fun v => v.1.2.2.1) (.act popPairAct))
      (.seq (transferMapStackProg (.inl SBitK.kTmp) (.inl SBitK.kOut) _root_.id slTmp)
      (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) M.outputAlphabet slOutSub)
            (transferMapStackProg (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)))))
      -- Done branch: move final chunk M.k₁ -> kTmp -> kOut
      (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) M.outputAlphabet slOutSub)
            (transferMapStackProg (.inl SBitK.kTmp) (.inl SBitK.kOut) _root_.id slTmp))))
  let mainLoop : Prog Unit (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .loop (fun v => v.1.2.1) loopBody
  let prog : Prog Unit (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    .seq (transferMapStackProg (.inl SBitK.kIn) (.inl SBitK.kTmp) _root_.id slIn)
    (.seq (transferMapStackProg (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)
    (.seq (.act setContAct) mainLoop))
  refine TM2Spec.of_stackProg
    (K := FamK SBitK subs) (Γ := FamΓ sBitΓ subs) (σ := Famσ SBitσ subs) (P := Unit)
    ea (listBitEnc eb) final (.inl .kIn) (.inl .kOut) ((none, false, false, false), none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨runFamilyProg_noPush subs () SBitK.kIn,
        ⟨trivial,
        ⟨⟨trivial,
          ⟨⟨⟨by simp, trivial⟩, trivial⟩,
          ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
          ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
            transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩,
         ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
          transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨runFamilyProg_noPop subs () SBitK.kOut,
        ⟨⟨Sum.inr_ne_inl, trivial⟩,
        ⟨⟨trivial,
          ⟨⟨Sum.inr_ne_inl, ⟨Sum.inr_ne_inl, ⟨trivial, trivial⟩⟩⟩,
          ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
          ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
            transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩,
         ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
          transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩⟩)
    (fun a => 4 * (ea a).length + Tbound a + 10)
    0
    (fun a => max (Sbound a) (ea a).length)
    (fun a => ?_)
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  have htot_halt : ∀ l : List (M.tm.Γ M.tm.k₁),
      totalSubSpace M.tm (haltList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace haltList
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₁)]
    have hz : ∑ j ∈ Finset.univ.erase M.tm.k₁,
        (@dite (List (M.tm.Γ j)) (j = M.tm.k₁) (M.tm.kDecidableEq j M.tm.k₁)
          (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hz, add_zero]; simp
  let hOutOnly : List Bool → ∀ k : SBitK, List (sBitΓ k) := fun acc k =>
    match k with | .kOut => acc | _ => []
  let hTmpOut : List Bool → List Bool → ∀ k : SBitK, List (sBitΓ k) := fun tmp acc k =>
    match k with | .kTmp => tmp | .kOut => acc | _ => []
  have hws_hTmpOut : ∀ (tmp acc : List Bool) (v : SBitσ),
      storeWorkSpace SBitK.kIn SBitK.kOut (⟨v, hTmpOut tmp acc⟩ : Store sBitΓ SBitσ) = tmp.length := by
    intro tmp acc v; rw [sBit_storeWorkSpace]
  -- Inner loop: unpack `doubleBits l1 ++ [true, false] ++ tail` from `M.tm.k₁` into `kTmp`.
  have hpopPair_loop : ∀ (l1 : List Bool) (tail : List (M.tm.Γ M.tm.k₁))
      (tmp acc : List Bool) (B : ℕ),
      2 * l1.length + 2 + tail.length + tmp.length ≤ B →
      RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
        (.loop (fun v => v.1.2.2.1) (.act popPairAct))
        ⟨((none, true, true, false), none), combineFamStk subs (hTmpOut tmp acc)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm ((doubleBits l1 ++ [true, false]).map M.outputAlphabet.invFun ++ tail)).stk)⟩
        (2 * l1.length + 3) 0 B
        ⟨((none, true, false, false), none), combineFamStk subs (hTmpOut (l1.reverse ++ tmp) acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm tail).stk)⟩ := by
    intro l1
    induction l1 with
    | nil =>
      intro tail tmp acc B hB
      let stIn : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, true, false), none), combineFamStk subs (hTmpOut tmp acc)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm (M.outputAlphabet.invFun true :: M.outputAlphabet.invFun false :: tail)).stk)⟩
      let stOut : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hTmpOut tmp acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm tail).stk)⟩
      have hrun : popPairAct.run stIn = stOut := by
        have hstk : stIn.stk (.inr ⟨(), M.tm.k₁⟩) =
            M.outputAlphabet.invFun true :: M.outputAlphabet.invFun false :: tail := by
          simp [stIn, combineFamStk, haltList]
        dsimp only [popPairAct, Action.run]
        rw [hstk]
        simp only [List.head?_cons, List.tail_cons, Function.update_self, Option.map_some,
          Equiv.invFun_as_coe, Equiv.apply_symm_apply, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · simp [stIn, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, haltList, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [stIn, combineFamStk, haltList, Function.update, hk, hne]
      have hwsIn : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) stIn ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hTmpOut]
        change tmp.length + totalSubSpace M.tm _ ≤ B
        rw [htot_halt]; simp only [List.length_cons] at hB ⊢; omega
      have hwsOut : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) stOut ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hTmpOut]
        change tmp.length + totalSubSpace M.tm _ ≤ B
        rw [htot_halt]; omega
      have r1 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (.act popPairAct) stIn 1 0 B stOut := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hrun]; exact hwsOut)
      have r2 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.2.2.1) (.act popPairAct)) stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
      simpa [doubleBits, stIn, stOut] using
        (RunsWithin.loop_true (f := fun v => v.1.2.2.1) rfl r1 r2).mono
          (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro tail tmp acc B hB
      let stIn : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, true, false), none), combineFamStk subs (hTmpOut tmp acc)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm (M.outputAlphabet.invFun false :: M.outputAlphabet.invFun b ::
              ((doubleBits bs ++ [true, false]).map M.outputAlphabet.invFun ++ tail))).stk)⟩
      let stNext : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, true, false), none), combineFamStk subs (hTmpOut (b :: tmp) acc)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm ((doubleBits bs ++ [true, false]).map M.outputAlphabet.invFun ++ tail)).stk)⟩
      have hrun : popPairAct.run stIn = stNext := by
        have hstk : stIn.stk (.inr ⟨(), M.tm.k₁⟩) =
            M.outputAlphabet.invFun false :: M.outputAlphabet.invFun b ::
              ((doubleBits bs ++ [true, false]).map M.outputAlphabet.invFun ++ tail) := by
          simp [stIn, combineFamStk, haltList]
        dsimp only [popPairAct, Action.run]
        rw [hstk]
        simp only [List.head?_cons, List.tail_cons, Function.update_self, Option.map_some,
          Option.getD_some, Equiv.invFun_as_coe, Equiv.apply_symm_apply, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [stIn, hTmpOut, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, haltList, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [stIn, combineFamStk, haltList, Function.update, hk, hne]
      have hwsIn : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) stIn ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hTmpOut]
        change tmp.length + totalSubSpace M.tm _ ≤ B
        rw [htot_halt]
        simp only [List.length_cons, List.length_nil, List.length_append, List.length_map,
          doubleBits_length] at hB ⊢
        omega
      have hwsNext : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) stNext ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hTmpOut]
        change (b :: tmp).length + totalSubSpace M.tm _ ≤ B
        rw [htot_halt]
        simp only [List.length_cons, List.length_nil, List.length_append, List.length_map,
          doubleBits_length] at hB ⊢
        omega
      have r1 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (.act popPairAct) stIn 1 0 B stNext := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hrun]; exact hwsNext)
      have rRest := ih tail (b :: tmp) acc B (by simp only [List.length_cons] at hB ⊢; omega)
      have hrev : bs.reverse ++ (b :: tmp) = (b :: bs).reverse ++ tmp := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.1.2.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  -- Main streaming loop induction on `BitStreamTrace`.
  have hmain_loop : ∀ {x : α} {out : List β} {t s : ℕ},
      BitStreamTrace step
        (fun z => 2 * M.timeOf z +
          4 * (match step z with
            | .inl (ch, _) => (listBitEnc eb ch).length
            | .inr ch => (listBitEnc eb ch).length) +
          4 * (match step z with
            | .inl (_, z') => (ea z').length
            | .inr _ => 0) + 24)
        (fun z => M.spaceOf z)
        x out t s →
      ∀ (acc : List Bool),
        RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog) mainLoop
          ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) () (initList M.tm ((ea x).map M.inputAlphabet.invFun)).stk)⟩
          (t + 1) 0 s
          ⟨((none, false, false, false), none),
            combineFamStk subs (hOutOnly (listBitEnc eb out ++ acc)) (emptyFamStk subs)⟩ := by
    intro x out t s htr
    induction htr with
    | @done x ch hstep =>
      intro acc
      set encIn := (ea x).map M.inputAlphabet.invFun
      set chBits := listBitEnc eb ch
      set encOutFull := (sumBitEnc (pairBitEnc (listBitEnc eb) ea) (listBitEnc eb) (step x)).map
        M.outputAlphabet.invFun
      set encOutTail := chBits.map M.outputAlphabet.invFun
      rcases M.runs x with ⟨hM, hspM⟩
      have hfull_eq : encOutFull = M.outputAlphabet.invFun true :: encOutTail := by
        simp [encOutFull, encOutTail, chBits, hstep, sumBitEnc]
      have rM : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (runFamilyProg subs ())
          ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) () (initList M.tm encIn).stk)⟩
          (2 * M.timeOf x + 2) 0 (M.spaceOf x)
          ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩ := by
        have hr := runFamilyProg_spec (K := SBitK) (Γ := sBitΓ) (σ := SBitσ)
          subs () SBitK.kIn SBitK.kOut (fun _ => prog) (none, true, false, false) (hOutOnly acc) hM hspM
        have hws0 : storeWorkSpace SBitK.kIn SBitK.kOut
            (⟨(none, true, false, false), hOutOnly acc⟩ : Store sBitΓ SBitσ) = 0 := by
          rw [sBit_storeWorkSpace]; rfl
        rw [hws0, zero_add] at hr; exact hr
      let sAfterM : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩
      let sAfterPop : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, false, false, false), none), combineFamStk subs (hOutOnly acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutTail).stk)⟩
      have hpop_eq : popTagAct.run sAfterM = sAfterPop := by
        refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
        · simp [sAfterM, combineFamStk, haltList, hfull_eq, Equiv.invFun_as_coe]
        · funext j; rcases j with k | ⟨⟨⟩, k⟩
          · simp [sAfterM, combineFamStk, Function.update]
          · by_cases hk : k = M.tm.k₁
            · subst k; simp [sAfterM, combineFamStk, haltList, hfull_eq, Function.update]
            · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [sAfterM, combineFamStk, haltList, Function.update, hk, hne]
      have hwsM : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) sAfterM ≤ M.spaceOf x :=
        rM.end_le_space
      have hwsPop : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) sAfterPop ≤ M.spaceOf x := by
        rw [← hpop_eq]
        exact le_trans (storeWorkSpace_pop_le sAfterM _ (.inr ⟨(), M.tm.k₁⟩)) hwsM
      have rPop : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (.act popTagAct) sAfterM 1 0 (M.spaceOf x) sAfterPop := by
        rw [← hpop_eq]; exact RunsWithin.act_le _ sAfterM hwsM (by rw [hpop_eq]; exact hwsPop)
      let sTmp : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, false, false, false), none),
          combineFamStk subs (hTmpOut chBits.reverse acc) (emptyFamStk subs)⟩
      let sDone : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, false, false, false), none),
          combineFamStk subs (hOutOnly (chBits ++ acc)) (emptyFamStk subs)⟩
      have rT1 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) M.outputAlphabet slOutSub)
          sAfterPop (2 * chBits.length + 2) 0 (M.spaceOf x) sTmp := by
        have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
          (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) Sum.inr_ne_inl
          M.outputAlphabet slOutSub sAfterPop
        have hlen : (sAfterPop.stk (.inr ⟨(), M.tm.k₁⟩)).length = chBits.length := by
          change ((Function.update (emptyFamStk subs) () (haltList M.tm encOutTail).stk) () M.tm.k₁).length = _
          simp [haltList, encOutTail]
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK SBitK subs) ≠ .inl SBitK.kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK SBitK subs) ≠ .inl SBitK.kOut) ∨
            (Sum.inl SBitK.kTmp : FamK SBitK subs) = .inl SBitK.kIn ∨
            (Sum.inl SBitK.kTmp : FamK SBitK subs) = .inl SBitK.kOut :=
          .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwsPop) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sAfterPop, hOutOnly, hTmpOut, combineFamStk, haltList, encOutTail,
            Function.update, Equiv.invFun_as_coe]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [sAfterPop, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      have rT2 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl SBitK.kTmp) (.inl SBitK.kOut) _root_.id slTmp)
          sTmp (2 * chBits.length + 2) 0 (M.spaceOf x) sDone := by
        have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
          (body := fun _ => prog) (.inl SBitK.kTmp) (.inl SBitK.kOut) (by simp)
          _root_.id slTmp sTmp
        have hlen : (sTmp.stk (.inl SBitK.kTmp)).length = chBits.length := by
          change (hTmpOut chBits.reverse acc SBitK.kTmp).length = _; simp [hTmpOut]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rT1.end_le_space)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sTmp, hTmpOut, hOutOnly, combineFamStk, Function.update]
        · simp [sTmp, combineFamStk, Function.update]
      have rCond := RunsWithin.cond_false (f := fun v => v.1.2.1)
        (p := .seq (.act setPairAct)
          (.seq (.loop (fun v => v.1.2.2.1) (.act popPairAct))
          (.seq (transferMapStackProg (.inl SBitK.kTmp) (.inl SBitK.kOut) _root_.id slTmp)
          (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) M.outputAlphabet slOutSub)
                (transferMapStackProg (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)))))
        rfl (rT1.seq rT2)
      have rExit : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          mainLoop sDone 1 0 (M.spaceOf x) sDone :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl rT2.end_le_space
      have rBody := rM.seq (rPop.seq rCond)
      refine (RunsWithin.loop_true rfl rBody rExit).mono ?_ (by simp) (by simp)
      rw [hstep]; dsimp only [chBits]; omega
    | @more x x' ch rest t' s' hstep hrest ih =>
      intro acc
      set encIn := (ea x).map M.inputAlphabet.invFun
      set chBits := listBitEnc eb ch
      set nextOut := (ea x').map M.outputAlphabet.invFun
      set encOutFull := (sumBitEnc (pairBitEnc (listBitEnc eb) ea) (listBitEnc eb) (step x)).map
        M.outputAlphabet.invFun
      set encOutTail := (doubleBits chBits ++ [true, false]).map M.outputAlphabet.invFun ++ nextOut
      rcases M.runs x with ⟨hM, hspM⟩
      have hfull_eq : encOutFull = M.outputAlphabet.invFun false :: encOutTail := by
        simp [encOutFull, encOutTail, chBits, nextOut, hstep, sumBitEnc, pairBitEnc,
          List.map_append, List.append_assoc]
      have hB_le : 2 * chBits.length + 2 + nextOut.length + 0 ≤ M.spaceOf x := by
        have hhalt_sp := hspM hM.steps le_rfl (haltList M.tm encOutFull) hM.evals_in_steps
        rw [htot_halt, hfull_eq] at hhalt_sp
        simp only [encOutTail, List.length_cons, List.length_append, List.length_map,
          doubleBits_length] at hhalt_sp
        omega
      have rM : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (runFamilyProg subs ())
          ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) () (initList M.tm encIn).stk)⟩
          (2 * M.timeOf x + 2) 0 (M.spaceOf x)
          ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩ := by
        have hr := runFamilyProg_spec (K := SBitK) (Γ := sBitΓ) (σ := SBitσ)
          subs () SBitK.kIn SBitK.kOut (fun _ => prog) (none, true, false, false) (hOutOnly acc) hM hspM
        have hws0 : storeWorkSpace SBitK.kIn SBitK.kOut
            (⟨(none, true, false, false), hOutOnly acc⟩ : Store sBitΓ SBitσ) = 0 := by
          rw [sBit_storeWorkSpace]; rfl
        rw [hws0, zero_add] at hr; exact hr
      let sAfterM : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutFull).stk)⟩
      let sAfterPop : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutTail).stk)⟩
      have hpop_eq : popTagAct.run sAfterM = sAfterPop := by
        refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
        · simp [sAfterM, combineFamStk, haltList, hfull_eq, Equiv.invFun_as_coe]
        · funext j; rcases j with k | ⟨⟨⟩, k⟩
          · simp [sAfterM, combineFamStk, Function.update]
          · by_cases hk : k = M.tm.k₁
            · subst k; simp [sAfterM, combineFamStk, haltList, hfull_eq, Function.update]
            · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
                intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
              simp [sAfterM, combineFamStk, haltList, Function.update, hk, hne]
      have hwsM : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) sAfterM ≤ M.spaceOf x :=
        rM.end_le_space
      have hwsPop : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) sAfterPop ≤ M.spaceOf x := by
        rw [← hpop_eq]
        exact le_trans (storeWorkSpace_pop_le sAfterM _ (.inr ⟨(), M.tm.k₁⟩)) hwsM
      have rPop : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (.act popTagAct) sAfterM 1 0 (M.spaceOf x) sAfterPop := by
        rw [← hpop_eq]; exact RunsWithin.act_le _ sAfterM hwsM (by rw [hpop_eq]; exact hwsPop)
      let sPairOn : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, true, false), none), combineFamStk subs (hTmpOut [] acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm encOutTail).stk)⟩
      have hOutOnly_eq : hOutOnly acc = hTmpOut [] acc := by funext k; cases k <;> rfl
      have rSetPair : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (.act setPairAct) sAfterPop 1 0 (M.spaceOf x) sPairOn := by
        have heq : setPairAct.run sAfterPop = sPairOn := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          simp [sAfterPop, hOutOnly_eq]
        have hwsPairOn : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) sPairOn =
            storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) sAfterPop := by
          unfold storeWorkSpace; simp [sPairOn, sAfterPop, hOutOnly_eq]
        rw [← heq]
        exact RunsWithin.act_le _ sAfterPop hwsPop (by rw [heq, hwsPairOn]; exact hwsPop)
      have rPair := hpopPair_loop chBits nextOut [] acc (M.spaceOf x) hB_le
      simp only [List.append_nil] at rPair
      let sAfterPair : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hTmpOut chBits.reverse acc)
          (Function.update (emptyFamStk subs) () (haltList M.tm nextOut).stk)⟩
      let sAfterChOut : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly (chBits ++ acc))
          (Function.update (emptyFamStk subs) () (haltList M.tm nextOut).stk)⟩
      let sMid : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none),
          combineFamStk subs (hTmpOut (ea x').reverse (chBits ++ acc)) (emptyFamStk subs)⟩
      let sNext : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
        ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly (chBits ++ acc))
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((ea x').map M.inputAlphabet.invFun)).stk)⟩
      have rChOut : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl SBitK.kTmp) (.inl SBitK.kOut) _root_.id slTmp)
          sAfterPair (2 * chBits.length + 2) 0 (M.spaceOf x) sAfterChOut := by
        have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
          (body := fun _ => prog) (.inl SBitK.kTmp) (.inl SBitK.kOut) (by simp)
          _root_.id slTmp sAfterPair
        have hlen : (sAfterPair.stk (.inl SBitK.kTmp)).length = chBits.length := by
          change (hTmpOut chBits.reverse acc SBitK.kTmp).length = _; simp [hTmpOut]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rPair.end_le_space)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sAfterPair, hTmpOut, hOutOnly, combineFamStk, Function.update]
        · simp [sAfterPair, combineFamStk, Function.update]
      have rT1 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) M.outputAlphabet slOutSub)
          sAfterChOut (2 * (ea x').length + 2) 0 (M.spaceOf x) sMid := by
        have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
          (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) Sum.inr_ne_inl
          M.outputAlphabet slOutSub sAfterChOut
        have hlen : (sAfterChOut.stk (.inr ⟨(), M.tm.k₁⟩)).length = (ea x').length := by
          change ((Function.update (emptyFamStk subs) () (haltList M.tm nextOut).stk) () M.tm.k₁).length = _
          simp [haltList, nextOut]
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK SBitK subs) ≠ .inl SBitK.kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK SBitK subs) ≠ .inl SBitK.kOut) ∨
            (Sum.inl SBitK.kTmp : FamK SBitK subs) = .inl SBitK.kIn ∨
            (Sum.inl SBitK.kTmp : FamK SBitK subs) = .inl SBitK.kOut :=
          .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rChOut.end_le_space)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sAfterChOut, hOutOnly, hTmpOut, combineFamStk, haltList, nextOut,
            Function.update, Equiv.invFun_as_coe]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [sAfterChOut, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      have rT2 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)
          sMid (2 * (ea x').length + 2) 0 (M.spaceOf x) sNext := by
        have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
          (body := fun _ => prog) (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr
          M.inputAlphabet.invFun slTmp sMid
        have hlen : (sMid.stk (.inl SBitK.kTmp)).length = (ea x').length := by
          change (hTmpOut (ea x').reverse (chBits ++ acc) SBitK.kTmp).length = _; simp [hTmpOut]
        have hcond : ((Sum.inl SBitK.kTmp : FamK SBitK subs) ≠ .inl SBitK.kIn ∧
            (Sum.inl SBitK.kTmp : FamK SBitK subs) ≠ .inl SBitK.kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK SBitK subs) = .inl SBitK.kIn ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK SBitK subs) = .inl SBitK.kOut := .inl (by simp)
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rT1.end_le_space)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sMid, hTmpOut, hOutOnly, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k
            simp [sMid, hTmpOut, combineFamStk, emptyFamStk, initList, Function.update,
              List.map_reverse]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [sMid, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      have rCond := RunsWithin.cond_true (f := fun v => v.1.2.1)
        (q := .seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl SBitK.kTmp) M.outputAlphabet slOutSub)
                   (transferMapStackProg (.inl SBitK.kTmp) (.inl SBitK.kOut) _root_.id slTmp))
        rfl (rSetPair.seq (rPair.seq (rChOut.seq (rT1.seq rT2))))
      have rBody := rM.seq (rPop.seq rCond)
      have rRest := ih (chBits ++ acc)
      have happ : listBitEnc eb rest ++ (chBits ++ acc) =
          listBitEnc eb (rest ++ ch) ++ acc := by
        rw [listBitEnc_append, List.append_assoc]
      rw [happ] at rRest
      refine (RunsWithin.loop_true rfl rBody rRest).mono ?_ (by simp) (by simp)
      rw [hstep]; dsimp only [chBits]; omega
  -- Prologue + main loop!
  set la := ea a
  set Sbd : ℕ := max (Sbound a) la.length
  let h0 : ∀ k : SBitK, List (sBitΓ k) := fun k => match k with | .kIn => la | _ => []
  let h1t : ∀ k : SBitK, List (sBitΓ k) := fun k => match k with | .kTmp => la.reverse | _ => []
  let s0 : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs h0 (emptyFamStk subs)⟩
  let s1 : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs h1t (emptyFamStk subs)⟩
  let s2 : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs (hOutOnly [])
      (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
  let s3 : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    ⟨((none, true, false, false), none), combineFamStk subs (hOutOnly [])
      (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
  let sEnd : Store (FamΓ sBitΓ subs) (Famσ SBitσ subs) :=
    ⟨((none, false, false, false), none),
      combineFamStk subs (hOutOnly (listBitEnc eb (final a))) (emptyFamStk subs)⟩
  have hs0_eq : initStore (K := FamK SBitK subs) (Γ := FamΓ sBitΓ subs)
      (.inl SBitK.kIn) (((none, false, false, false), none) : Famσ SBitσ subs)
      (la.map (Equiv.refl Bool : Bool ≃ FamΓ sBitΓ subs (.inl SBitK.kIn))) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h0, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have hsEnd_eq : sEnd = haltStore (K := FamK SBitK subs) (Γ := FamΓ sBitΓ subs)
      (.inl SBitK.kOut) (((none, false, false, false), none) : Famσ SBitσ subs)
      ((listBitEnc eb (final a)).map (Equiv.refl Bool : Bool ≃ FamΓ sBitΓ subs (.inl SBitK.kOut))) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [hOutOnly, combineFamStk]
    · simp [combineFamStk, emptyFamStk]
  have rP1 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl SBitK.kIn) (.inl SBitK.kTmp) _root_.id slIn)
      s0 (2 * la.length + 2) 0 Sbd s1 := by
    have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
      (body := fun _ => prog) (.inl SBitK.kIn) (.inl SBitK.kTmp) (by simp) _root_.id slIn s0
    have hws : storeWorkSpace (.inl SBitK.kIn) (.inl SBitK.kOut) s0 = 0 := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, sBit_storeWorkSpace]; rfl
    have hlen : (s0.stk (.inl SBitK.kIn)).length = la.length := rfl
    have hcond : ¬ (((Sum.inl SBitK.kIn : FamK SBitK subs) ≠ .inl SBitK.kIn ∧
        (Sum.inl SBitK.kIn : FamK SBitK subs) ≠ .inl SBitK.kOut) ∨
        (Sum.inl SBitK.kTmp : FamK SBitK subs) = .inl SBitK.kIn ∨
        (Sum.inl SBitK.kTmp : FamK SBitK subs) = .inl SBitK.kOut) := by simp
    simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [s0, h0, h1t, combineFamStk, Function.update]
    · simp [s0, combineFamStk, Function.update]
  have rP2 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmp)
      s1 (2 * la.length + 2) 0 Sbd s2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl SBitK.kIn) (k₁ := .inl SBitK.kOut)
      (body := fun _ => prog) (.inl SBitK.kTmp) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr
      M.inputAlphabet.invFun slTmp s1
    have hlen : (s1.stk (.inl SBitK.kTmp)).length = la.length := by
      change (h1t SBitK.kTmp).length = _; simp [h1t]
    have hcond : ((Sum.inl SBitK.kTmp : FamK SBitK subs) ≠ .inl SBitK.kIn ∧
        (Sum.inl SBitK.kTmp : FamK SBitK subs) ≠ .inl SBitK.kOut) ∨
        (Sum.inr ⟨(), M.tm.k₀⟩ : FamK SBitK subs) = .inl SBitK.kIn ∨
        (Sum.inr ⟨(), M.tm.k₀⟩ : FamK SBitK subs) = .inl SBitK.kOut := .inl (by simp)
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rP1.end_le_space)
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [s1, h1t, hOutOnly, combineFamStk, Function.update]
    · by_cases hk : k = M.tm.k₀
      · subst k
        simp [s1, h1t, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
      · have hne : (Sum.inr ⟨(), k⟩ : FamK SBitK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
          intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
        simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
  have rP3 : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
      (.act setContAct) s2 1 0 Sbd s3 :=
    RunsWithin.act_le setContAct s2 rP2.end_le_space rP2.end_le_space
  have hspec := Classical.choose_spec (Classical.choose_spec (htrace a))
  have rLoop : RunsWithin (.inl SBitK.kIn) (.inl SBitK.kOut) (fun _ => prog)
      mainLoop s3 (Tbound a + 1) 0 Sbd sEnd := by
    have hm := hmain_loop hspec.2.2 []
    simp only [List.append_nil] at hm
    exact hm.mono (by have := hspec.1; omega) le_rfl (by have := hspec.2.1; omega)
  rw [hs0_eq, ← hsEnd_eq]
  exact (rP1.seq (rP2.seq (rP3.seq rLoop))).mono (by omega) (by simp) (by simp)

lemma tmStreamBit_timeOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → (List β × α) ⊕ List β} (final : α → List β)
    (M : TM2Spec ea (sumBitEnc (pairBitEnc (listBitEnc eb) ea) (listBitEnc eb)) step)
    (Tbound Sbound : α → ℕ) (htrace) (a : α) :
    (tmStreamBit final M Tbound Sbound htrace).timeOf a =
      4 * (ea a).length + Tbound a + 12 := rfl

lemma tmStreamBit_spaceOf {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {step : α → (List β × α) ⊕ List β} (final : α → List β)
    (M : TM2Spec ea (sumBitEnc (pairBitEnc (listBitEnc eb) ea) (listBitEnc eb)) step)
    (Tbound Sbound : α → ℕ) (htrace) (a : α) :
    (tmStreamBit final M Tbound Sbound htrace).spaceOf a =
      max (Sbound a) (ea a).length + 1 + (ea a).length + (listBitEnc eb (final a)).length := rfl

/-! ## Section 2: Trial-Division Primality (`tmIsPrimeTrial`) -/

/-- Pure trial-division loop: tests whether `n` has no divisor `k` with `d ≤ k ≤ limit`. -/
def trialDivLoop (n limit d : ℕ) : Bool :=
  if _ : d ≤ limit then
    if n % d = 0 then false
    else trialDivLoop n limit (d + 1)
  else true
termination_by limit + 1 - d
decreasing_by omega

/-- Pure trial-division primality test up to `Nat.sqrt n`. -/
def trialPrimeCheck (n : ℕ) : Bool :=
  if n < 2 then false
  else trialDivLoop n (Nat.sqrt n) 2

lemma trialDivLoop_eq (n limit d : ℕ) :
    trialDivLoop n limit d =
      if d ≤ limit then
        if n % d = 0 then false else trialDivLoop n limit (d + 1)
      else true := by
  rw [trialDivLoop]; simp

lemma trialDivLoop_eq_true_iff (n limit d : ℕ) :
    trialDivLoop n limit d = true ↔ ∀ k, d ≤ k → k ≤ limit → ¬ k ∣ n := by
  generalize hm : limit + 1 - d = m
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    rw [trialDivLoop_eq]
    by_cases hle : d ≤ limit
    · simp only [hle, ↓reduceIte]
      by_cases hmod : n % d = 0
      · simp only [hmod, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl hle (Nat.dvd_of_mod_eq_zero hmod)
      · simp only [hmod, ↓reduceIte]
        rw [ih (limit + 1 - (d + 1)) (by omega) (d + 1) rfl]
        constructor
        · intro hall k hdk hkl
          by_cases heq : k = d
          · subst heq
            intro hdvd
            exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hall k (by omega) hkl
        · intro hall k hdk hkl
          exact hall k (by omega) hkl
    · simp only [hle, ↓reduceIte, true_iff]
      intro k hdk hkl
      omega

/-- Exact correctness of `trialPrimeCheck`: agrees with `decide n.Prime` on every `n : ℕ`. -/
theorem trialPrimeCheck_eq (n : ℕ) : trialPrimeCheck n = decide n.Prime := by
  unfold trialPrimeCheck
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte]
    have hnp : ¬ n.Prime := fun hp => by have := hp.two_le; omega
    simp [hnp]
  · simp only [hn, ↓reduceIte]
    rw [Bool.eq_iff_iff, trialDivLoop_eq_true_iff, decide_eq_true_eq]
    constructor
    · intro hnodvd
      by_contra hnp
      obtain ⟨m, hm_dvd, hm2, hm_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
      set q := n / m
      have hmq : m * q = n := Nat.mul_div_cancel' hm_dvd
      have hq_dvd : q ∣ n := ⟨m, by rw [mul_comm, hmq]⟩
      have hq2 : 2 ≤ q := by
        by_contra hqlt
        have hqlt' : q < 2 := Nat.lt_of_not_ge hqlt
        cases hq : q with
        | zero => rw [hq, mul_zero] at hmq; omega
        | succ k =>
          cases k with
          | zero => rw [hq] at hmq; simp at hmq; omega
          | succ j => rw [hq] at hqlt'; omega
      have hmin_sq : min m q * min m q ≤ n := by
        calc min m q * min m q ≤ m * q := Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
          _ = n := hmq
      have hmin_le : min m q ≤ Nat.sqrt n := Nat.le_sqrt.mpr hmin_sq
      rcases le_total m q with hle | hle
      · rw [min_eq_left hle] at hmin_le
        exact hnodvd m hm2 hmin_le hm_dvd
      · rw [min_eq_right hle] at hmin_le
        exact hnodvd q hq2 hmin_le hq_dvd
    · intro hp k hk2 hkle hdvd
      have hk_sq : k * k ≤ n := by
        calc k * k ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hkle hkle
          _ ≤ n := Nat.sqrt_le n
      have hk_lt : k < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hself <;> omega

private def trialDivStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ Bool :=
  if decide (x.2.2 ≤ x.2.1) then
    if decide (x.1 % x.2.2 = 0) then .inr false
    else .inl (x.1, (x.2.1, x.2.2 + 1))
  else .inr true

private noncomputable def tmTrialDivStep :
    TM2Spec nat3Enc (sumBitEnc nat3Enc boolBitEnc) trialDivStepFn :=
  let mTestLe := TM2Spec.comp (TM2Spec.pair tmProj3_3 tmProj3_2) tmNatLe
  let mTestMod := TM2Spec.comp
    (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod) tmNatIsZero
  let mIncD := TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mNext := TM2Spec.comp (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2 mIncD))
    (tmInl nat3Enc boolBitEnc)
  let mFalse := TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc false) (tmInr nat3Enc boolBitEnc)
  let mTrue := TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc true) (tmInr nat3Enc boolBitEnc)
  let mRaw := TM2Spec.cond mTestLe (TM2Spec.cond mTestMod mFalse mNext) mTrue
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmTrialDivStep_timeOf_le (x : ℕ × (ℕ × ℕ)) :
    tmTrialDivStep.timeOf x ≤
      5700000000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        5700000000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmodL := natEnc_length_mod_le x.1 x.2.2
  have haddL := natEnc_length_succ_le x.2.2
  have hTestLe : (TM2Spec.comp (TM2Spec.pair tmProj3_3 tmProj3_2) tmNatLe).timeOf x ≤
      600 * L + 800 := by
    have hp := pair_time_bound tmProj3_3 tmProj3_2 x (tmProj3_3_timeOf_le x) (tmProj3_2_timeOf_le x)
    have hc := comp_time_bound _ tmNatLe x hp (tmNatLe_timeOf_le (x.2.2, x.2.1))
    simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have hMod : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod).timeOf x ≤
      650000000 * L ^ 2 + 650000000 := by
    have hp := pair_time_bound tmProj3_1 tmProj3_3 x (tmProj3_1_timeOf_le x) (tmProj3_3_timeOf_le x)
    have hm := tmNatMod_timeOf_le (x.1, x.2.2)
    have hsub : ((natEnc x.1).length + (natEnc x.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
      have : (natEnc x.1).length + (natEnc x.2.2).length + 1 ≤ L := by dsimp only [L]; omega
      nlinarith
    have hc := comp_time_bound _ tmNatMod x hp hm
    simp only [nat3Enc_length, nat2Enc_length] at hc
    dsimp only [L] at hLsq hsub hc ⊢
    nlinarith
  have hTestMod : (TM2Spec.comp
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod) tmNatIsZero).timeOf x ≤
      1350000000 * L ^ 2 + 1350000000 := by
    have hc := comp_time_bound _ tmNatIsZero x hMod (tmNatIsZero_timeOf_le (x.1 % x.2.2))
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L] at hLsq hc ⊢; omega
  have hNext : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2
        (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
      (tmInl nat3Enc boolBitEnc)).timeOf x ≤ 6000 * L + 8000 := by
    have hpInc := pair_time_bound tmProj3_3 (TM2Spec.const nat3Enc natEnc 1) x
      (tmProj3_3_timeOf_le x) le_rfl
    have hcInc := comp_time_bound _ tmNatAdd x hpInc (tmNatAdd_timeOf_le (x.2.2, 1))
    have hp2 := pair_time_bound tmProj3_2 _ x (tmProj3_2_timeOf_le x) hcInc
    have hp1 := pair_time_bound tmProj3_1 _ x (tmProj3_1_timeOf_le x) hp2
    have hc := comp_time_bound _ (tmInl nat3Enc boolBitEnc) x hp1 (tmInl_timeOf_le nat3Enc boolBitEnc _)
    simp only [tm2Spec_const_timeOf, nat3Enc_length, nat2Enc_length, natEnc_length_one,
      sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hFalse : (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc false)
      (tmInr nat3Enc boolBitEnc)).timeOf x ≤ 60 * L + 120 := by
    have hc := comp_time_bound (TM2Spec.const nat3Enc boolBitEnc false)
      (tmInr nat3Enc boolBitEnc) x le_rfl (tmInr_timeOf_le nat3Enc boolBitEnc false)
    simp only [tm2Spec_const_timeOf, nat3Enc_length, boolBitEnc, sumBitEnc,
      List.length_cons, List.length_nil] at hc
    dsimp only [L]; omega
  have hTrue : (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc true)
      (tmInr nat3Enc boolBitEnc)).timeOf x ≤ 60 * L + 120 := by
    have hc := comp_time_bound (TM2Spec.const nat3Enc boolBitEnc true)
      (tmInr nat3Enc boolBitEnc) x le_rfl (tmInr_timeOf_le nat3Enc boolBitEnc true)
    simp only [tm2Spec_const_timeOf, nat3Enc_length, boolBitEnc, sumBitEnc,
      List.length_cons, List.length_nil] at hc
    dsimp only [L]; omega
  have hInnerOut : (sumBitEnc nat3Enc boolBitEnc
      (if decide (x.1 % x.2.2 = 0) = true then Sum.inr false
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 4 * L + 8 := by
    by_cases h : x.1 % x.2.2 = 0
    · simp only [h, decide_true, ↓reduceIte, sumBitEnc, boolBitEnc, List.length_cons,
        List.length_nil]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons,
        nat3Enc_length]; dsimp only [L]; omega
  have hInner : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod) tmNatIsZero)
      (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc false) (tmInr nat3Enc boolBitEnc))
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2
          (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
        (tmInl nat3Enc boolBitEnc))).timeOf x ≤ 2800000000 * L ^ 2 + 2800000000 := by
    refine le_trans (cond_time_bound _ _ _ x hTestMod
      (tBranch := 6000 * L + 8000) (by split_ifs <;> omega)) ?_
    have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; dsimp only [L]; omega
    dsimp only [L] at hLsq hIn hInnerOut ⊢; omega
  dsimp only [tmTrialDivStep, TM2Spec.weaken]
  have hOuterOut : (sumBitEnc nat3Enc boolBitEnc
      (if decide (x.2.2 ≤ x.2.1) = true then
        if decide (x.1 % x.2.2 = 0) = true then Sum.inr false
        else Sum.inl (x.1, (x.2.1, x.2.2 + 1))
       else Sum.inr true)).length ≤ 4 * L + 8 := by
    by_cases hle : x.2.2 ≤ x.2.1
    · simp only [hle, decide_true, ↓reduceIte]; exact hInnerOut
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, boolBitEnc,
        List.length_cons, List.length_nil]; omega
  have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; dsimp only [L]; omega
  refine le_trans (cond_time_bound _ _ _ x hTestLe
    (tBranch := 2800000000 * L ^ 2 + 2800000000) (by split_ifs <;> omega)) ?_
  have hSub : 2 * (600 * L + 800) + 2 * (2800000000 * L ^ 2 + 2800000000) +
      6 * (2 * L + 4) + 4 * (4 * L + 8) + 20 ≤ 5700000000 * L ^ 2 + 5700000000 := by
    dsimp only [L] at hLsq ⊢; omega
  dsimp only [L] at hIn hOuterOut hSub ⊢; omega

private lemma tmTrialDivStep_spaceOf_le (x : ℕ × (ℕ × ℕ)) :
    tmTrialDivStep.spaceOf x ≤
      24000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        25000 := by
  let L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  have hmodL := natEnc_length_mod_le x.1 x.2.2
  have haddL := natEnc_length_succ_le x.2.2
  have hTestLe : (TM2Spec.comp (TM2Spec.pair tmProj3_3 tmProj3_2) tmNatLe).spaceOf x ≤
      120 * L + 150 := by
    have hp := pair_space_bound tmProj3_3 tmProj3_2 x (tmProj3_3_spaceOf_le x) (tmProj3_2_spaceOf_le x)
    have hc := comp_space_bound _ tmNatLe x hp (tmNatLe_spaceOf_le (x.2.2, x.2.1))
    simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have hMod : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod).spaceOf x ≤
      22500 * L + 22500 := by
    have hp := pair_space_bound tmProj3_1 tmProj3_3 x (tmProj3_1_spaceOf_le x) (tmProj3_3_spaceOf_le x)
    have hc := comp_space_bound _ tmNatMod x hp (tmNatMod_spaceOf_le (x.1, x.2.2))
    simp only [nat3Enc_length, nat2Enc_length] at hc
    dsimp only [L]; omega
  have hTestMod : (TM2Spec.comp
      (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod) tmNatIsZero).spaceOf x ≤
      22700 * L + 22700 := by
    have hc := comp_space_bound _ tmNatIsZero x hMod (tmNatIsZero_spaceOf_le (x.1 % x.2.2))
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have hNext : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2
        (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
      (tmInl nat3Enc boolBitEnc)).spaceOf x ≤ 400 * L + 500 := by
    have hpInc := pair_space_bound tmProj3_3 (TM2Spec.const nat3Enc natEnc 1) x
      (tmProj3_3_spaceOf_le x) le_rfl
    have hcInc := comp_space_bound _ tmNatAdd x hpInc (tmNatAdd_spaceOf_le (x.2.2, 1))
    have hp2 := pair_space_bound tmProj3_2 _ x (tmProj3_2_spaceOf_le x) hcInc
    have hp1 := pair_space_bound tmProj3_1 _ x (tmProj3_1_spaceOf_le x) hp2
    have hc := comp_space_bound _ (tmInl nat3Enc boolBitEnc) x hp1 (tmInl_spaceOf_le nat3Enc boolBitEnc _)
    simp only [tm2Spec_const_spaceOf, nat3Enc_length, nat2Enc_length, natEnc_length_one,
      sumBitEnc, List.length_cons] at hc
    dsimp only [L]; omega
  have hFalse : (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc false)
      (tmInr nat3Enc boolBitEnc)).spaceOf x ≤ 20 * L + 30 := by
    have hc := comp_space_bound (TM2Spec.const nat3Enc boolBitEnc false)
      (tmInr nat3Enc boolBitEnc) x le_rfl (tmInr_spaceOf_le nat3Enc boolBitEnc false)
    simp only [tm2Spec_const_spaceOf, nat3Enc_length, boolBitEnc, sumBitEnc,
      List.length_cons, List.length_nil] at hc
    dsimp only [L]; omega
  have hTrue : (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc true)
      (tmInr nat3Enc boolBitEnc)).spaceOf x ≤ 20 * L + 30 := by
    have hc := comp_space_bound (TM2Spec.const nat3Enc boolBitEnc true)
      (tmInr nat3Enc boolBitEnc) x le_rfl (tmInr_spaceOf_le nat3Enc boolBitEnc true)
    simp only [tm2Spec_const_spaceOf, nat3Enc_length, boolBitEnc, sumBitEnc,
      List.length_cons, List.length_nil] at hc
    dsimp only [L]; omega
  have hInnerOut : (sumBitEnc nat3Enc boolBitEnc
      (if decide (x.1 % x.2.2 = 0) = true then Sum.inr false
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 4 * L + 8 := by
    by_cases h : x.1 % x.2.2 = 0
    · simp only [h, decide_true, ↓reduceIte, sumBitEnc, boolBitEnc, List.length_cons,
        List.length_nil]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons,
        nat3Enc_length]; dsimp only [L]; omega
  have hInner : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_3) tmNatMod) tmNatIsZero)
      (TM2Spec.comp (TM2Spec.const nat3Enc boolBitEnc false) (tmInr nat3Enc boolBitEnc))
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2
          (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
        (tmInl nat3Enc boolBitEnc))).spaceOf x ≤ 23500 * L + 23500 := by
    refine le_trans (cond_space_bound _ _ _ x hTestMod
      (sBranch := 400 * L + 500) (by split_ifs <;> omega)) ?_
    have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; dsimp only [L]; omega
    dsimp only [L] at hIn hInnerOut ⊢; omega
  dsimp only [tmTrialDivStep, TM2Spec.weaken]
  have hOuterOut : (sumBitEnc nat3Enc boolBitEnc
      (if decide (x.2.2 ≤ x.2.1) = true then
        if decide (x.1 % x.2.2 = 0) = true then Sum.inr false
        else Sum.inl (x.1, (x.2.1, x.2.2 + 1))
       else Sum.inr true)).length ≤ 4 * L + 8 := by
    by_cases hle : x.2.2 ≤ x.2.1
    · simp only [hle, decide_true, ↓reduceIte]; exact hInnerOut
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, boolBitEnc,
        List.length_cons, List.length_nil]; omega
  have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; dsimp only [L]; omega
  refine le_trans (cond_space_bound _ _ _ x hTestLe
    (sBranch := 23500 * L + 23500) (by split_ifs <;> omega)) ?_
  dsimp only [L] at hIn hOuterOut ⊢; omega

private noncomputable def tmTrialDivLoop :
    TM2Spec nat3Enc boolBitEnc (fun x => trialDivLoop x.1 x.2.1 x.2.2) :=
  let W : ℕ × (ℕ × ℕ) → ℕ := fun x =>
    (natEnc x.1).length + 2 * (natEnc x.2.1).length + (natEnc x.2.2).length + 2
  tmLoopBounded (fun x => trialDivLoop x.1 x.2.1 x.2.2) tmTrialDivStep
    (fun x => (x.2.1 + 1 - x.2.2 + 1) * (12000000000 * W x ^ 2 + 12000000000))
    (fun x => 25000 * W x + 26000)
    (fun x0 => by
      set W0 := W x0
      let I : ℕ × (ℕ × ℕ) → Prop := fun y =>
        y.1 = x0.1 ∧ y.2.1 = x0.2.1 ∧
        (natEnc y.2.2).length ≤ max (natEnc x0.2.2).length ((natEnc x0.2.1).length + 1)
      let Φ : ℕ × (ℕ × ℕ) → ℕ := fun y => y.2.1 + 1 - y.2.2
      refine loopTrace_of_measure I Φ (fun y => trialDivLoop y.1 y.2.1 y.2.2)
        (12000000000 * W0 ^ 2 + 12000000000) (25000 * W0 + 26000)
        (fun y hy => by
          rcases hy with ⟨hy1, hy2, hyd⟩
          have hyL : (natEnc y.1).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1 ≤ W0 := by
            rw [hy1, hy2]; dsimp only [W0, W] at *; omega
          have hW1 : 1 ≤ W0 := by dsimp only [W0, W]; omega
          have hWsq : W0 ≤ W0 ^ 2 := by nlinarith
          have hyLsq : ((natEnc y.1).length + (natEnc y.2.1).length + (natEnc y.2.2).length + 1) ^ 2 ≤ W0 ^ 2 := by
            nlinarith
          have hstT : tmTrialDivStep.timeOf y ≤ 5700000000 * W0 ^ 2 + 5700000000 := by
            have h1 := tmTrialDivStep_timeOf_le y
            have h2 := Nat.mul_le_mul_left 5700000000 hyLsq
            linarith only [h1, h2]
          have hstS : tmTrialDivStep.spaceOf y ≤ 24000 * W0 + 25000 := by
            have h1 := tmTrialDivStep_spaceOf_le y
            have h2 := Nat.mul_le_mul_left 24000 hyL
            linarith only [h1, h2]
          have haddL := natEnc_length_succ_le y.2.2
          have hInL : (nat3Enc y).length ≤ 2 * W0 + 4 := by
            simp only [nat3Enc_length]; omega
          have hOutL : (match trialDivStepFn y with
              | .inl x' => (nat3Enc x').length | .inr b => (boolBitEnc b).length) ≤ 2 * W0 + 6 := by
            dsimp only [trialDivStepFn]
            by_cases hle : y.2.2 ≤ y.2.1
            · simp only [hle, decide_true, ↓reduceIte]
              by_cases hm : y.1 % y.2.2 = 0
              · simp only [hm, decide_true, ↓reduceIte, boolBitEnc, List.length_singleton]; omega
              · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
                rw [nat3Enc_length]; dsimp only; omega
            · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, boolBitEnc,
                List.length_singleton]; omega
          refine ⟨?_, ?_, ?_⟩
          · cases hs : trialDivStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;>
              linarith only [hstT, hInL, hOutL, hWsq]
          · cases hs : trialDivStepFn y <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;>
              exact max_le (le_trans hstS (by omega)) (max_le (by omega) (by omega))
          dsimp only [trialDivStepFn]
          by_cases hle : y.2.2 ≤ y.2.1
          · simp only [hle, decide_true, ↓reduceIte]
            by_cases hm : y.1 % y.2.2 = 0
            · simp only [hm, decide_true, ↓reduceIte]
              rw [trialDivLoop_eq]; simp [hle, hm]
            · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hnextL : (natEnc (y.2.2 + 1)).length ≤ (natEnc x0.2.1).length + 1 := by
                have h1 := natEnc_length_mono hle
                rw [hy2] at h1
                omega
              refine ⟨⟨hy1, hy2, le_trans hnextL (le_max_right _ _)⟩, ?_, by dsimp only [Φ]; omega⟩
              conv_rhs => rw [trialDivLoop_eq]
              simp [hle, hm]
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [trialDivLoop_eq]; simp [hle])
        x0 ⟨rfl, rfl, le_max_left _ _⟩)

/-- Trial-division primality test `n ↦ decide n.Prime` on `natEnc`. -/
noncomputable def tmIsPrimeTrial : TM2Spec natEnc boolBitEnc (fun n => decide n.Prime) :=
  let mLt2 := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLt
  let mInit := TM2Spec.pair (TM2Spec.id natEnc)
    (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 2))
  let mFull := TM2Spec.cond mLt2 (TM2Spec.const natEnc boolBitEnc false)
    (TM2Spec.comp mInit tmTrialDivLoop)
  mFull.weaken (fun n => by
    change (if decide (n < 2) then false else trialDivLoop n (Nat.sqrt n) 2) = decide n.Prime
    rw [← trialPrimeCheck_eq n, trialPrimeCheck]
    by_cases h : n < 2 <;> simp [h])
    mFull.timeOf mFull.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmIsPrimeTrial_timeOf_le (n : ℕ) :
    tmIsPrimeTrial.timeOf n ≤
      1000000000000 * (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2 + 1000000000000 := by
  set L := (natEnc n).length + 1
  set P := (Nat.sqrt n + 1) * L ^ 2
  have hLdef : (natEnc n).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hL2_le_P : L ^ 2 ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have hL_le_P : L ≤ P := le_trans hLsq hL2_le_P
  have hsqL : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length :=
    natEnc_length_mono (Nat.sqrt_le_self n)
  have hLt2 : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLt).timeOf n ≤
      120 * L + 200 := by
    have hp := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2) n le_rfl le_rfl
    have hc := comp_time_bound _ tmNatLt n hp (tmNatLt_timeOf_le (n, 2))
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_two,
      boolBitEnc, List.length_singleton] at hc
    omega
  have hInit : (TM2Spec.pair (TM2Spec.id natEnc)
      (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 2))).timeOf n ≤
      700000000 * L ^ 2 + 700000000 := by
    have hp2 := pair_time_bound tmNatISqrt (TM2Spec.const natEnc natEnc 2) n
      (tmNatISqrt_timeOf_le n) le_rfl
    have hp1 := pair_time_bound (TM2Spec.id natEnc) _ n le_rfl hp2
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_two] at hp1
    rw [hLdef] at hp1
    linarith only [hp1, hsqL, hLdef, hLsq]
  have hLoop : tmTrialDivLoop.timeOf (n, (Nat.sqrt n, 2)) ≤ 220000000000 * P + 220000000000 := by
    dsimp only [tmTrialDivLoop]
    rw [tmLoopBounded_timeOf]
    simp only [nat3Enc_length, natEnc_length_two, boolBitEnc, List.length_singleton]
    have hWle : (natEnc n).length + 2 * (natEnc (Nat.sqrt n)).length + 2 + 2 ≤ 4 * L := by
      omega
    have hWsq : ((natEnc n).length + 2 * (natEnc (Nat.sqrt n)).length + 2 + 2) ^ 2 ≤ 16 * L ^ 2 := by
      nlinarith
    have hStep : 12000000000 * ((natEnc n).length + 2 * (natEnc (Nat.sqrt n)).length + 2 + 2) ^ 2 +
        12000000000 ≤ 210000000000 * L ^ 2 := by
      have h1 := Nat.mul_le_mul_left 12000000000 hWsq
      have h2 : 1 ≤ L ^ 2 := by nlinarith
      linarith only [h1, h2]
    have hCnt : Nat.sqrt n + 1 - 2 + 1 ≤ Nat.sqrt n + 1 := by omega
    have hProd : (Nat.sqrt n + 1 - 2 + 1) *
        (12000000000 * ((natEnc n).length + 2 * (natEnc (Nat.sqrt n)).length + 2 + 2) ^ 2 +
          12000000000) ≤ 210000000000 * P := by
      calc _ ≤ (Nat.sqrt n + 1) * (210000000000 * L ^ 2) := Nat.mul_le_mul hCnt hStep
        _ = 210000000000 * P := by dsimp only [P]; ring
    linarith only [hProd, hsqL, hLdef, hL_le_P]
  have hBranch : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc)
        (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 2)))
      tmTrialDivLoop).timeOf n ≤ 460000000000 * P + 460000000000 := by
    have hc := comp_time_bound _ tmTrialDivLoop n hInit hLoop
    simp only [nat3Enc_length, natEnc_length_two, boolBitEnc, List.length_singleton] at hc
    linarith only [hc, hsqL, hLdef, hL_le_P, hL2_le_P]
  dsimp only [tmIsPrimeTrial, TM2Spec.weaken]
  have hFalse : (TM2Spec.const natEnc boolBitEnc false).timeOf n ≤ 2 * L + 8 := by
    rw [tm2Spec_const_timeOf]; omega
  have hGoal : (TM2Spec.cond
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLt)
      (TM2Spec.const natEnc boolBitEnc false)
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.id natEnc)
          (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 2)))
        tmTrialDivLoop)).timeOf n ≤ 1000000000000 * P + 1000000000000 := by
    refine le_trans (cond_time_bound _ _ _ n hLt2
      (tBranch := 460000000000 * P + 460000000000) (by
        split_ifs
        · linarith only [hFalse, hL_le_P]
        · exact hBranch)) ?_
    simp only [boolBitEnc, List.length_singleton]
    linarith only [hLdef, hL_le_P]
  have hPeq : 1000000000000 * (Nat.sqrt n + 1) * L ^ 2 = 1000000000000 * P := by
    dsimp only [P]; ring
  rw [hPeq]; exact hGoal

lemma tmIsPrimeTrial_spaceOf_le (n : ℕ) :
    tmIsPrimeTrial.spaceOf n ≤ 120000 * ((natEnc n).length + 1) + 120000 := by
  let L := (natEnc n).length + 1
  have hsqL : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length :=
    natEnc_length_mono (Nat.sqrt_le_self n)
  have hLt2 : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2)) tmNatLt).spaceOf n ≤
      40 * L + 50 := by
    have hp := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 2) n le_rfl le_rfl
    have hc := comp_space_bound _ tmNatLt n hp (tmNatLt_spaceOf_le (n, 2))
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_two,
      boolBitEnc, List.length_singleton] at hc
    dsimp only [L]; omega
  have hInit : (TM2Spec.pair (TM2Spec.id natEnc)
      (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 2))).spaceOf n ≤
      12200 * L + 12200 := by
    have hp2 := pair_space_bound tmNatISqrt (TM2Spec.const natEnc natEnc 2) n
      (tmNatISqrt_spaceOf_le n) le_rfl
    have hp1 := pair_space_bound (TM2Spec.id natEnc) _ n le_rfl hp2
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_two] at hp1
    dsimp only [L] at hsqL hp1 ⊢; omega
  have hLoop : tmTrialDivLoop.spaceOf (n, (Nat.sqrt n, 2)) ≤ 102000 * L + 102000 := by
    dsimp only [tmTrialDivLoop]
    rw [tmLoopBounded_spaceOf]
    simp only [nat3Enc_length, natEnc_length_two, boolBitEnc, List.length_singleton]
    dsimp only [L] at hsqL ⊢; omega
  have hBranch : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc)
        (TM2Spec.pair tmNatISqrt (TM2Spec.const natEnc natEnc 2)))
      tmTrialDivLoop).spaceOf n ≤ 115000 * L + 115000 := by
    have hc := comp_space_bound _ tmTrialDivLoop n hInit hLoop
    simp only [nat3Enc_length, natEnc_length_two, boolBitEnc, List.length_singleton] at hc
    dsimp only [L] at hsqL hc ⊢; omega
  dsimp only [tmIsPrimeTrial, TM2Spec.weaken]
  have hFalse : (TM2Spec.const natEnc boolBitEnc false).spaceOf n ≤ L + 4 := by
    rw [tm2Spec_const_spaceOf]; simp only [boolBitEnc, List.length_singleton]; dsimp only [L]; omega
  refine le_trans (cond_space_bound _ _ _ n hLt2
    (sBranch := 115000 * L + 115000) (by split_ifs <;> omega)) ?_
  simp only [boolBitEnc, List.length_singleton]
  dsimp only [L]; omega

/-! ## Section 3: Zero-Buffer Streaming Small-Prime Sieve (`tmPrimesUpToSmall`) -/

lemma primesUpTo_zero : primesUpTo 0 = [] := by
  simp [primesUpTo, Nat.not_prime_zero]

lemma primesUpTo_succ (n : ℕ) :
    primesUpTo (n + 1) = primesUpTo n ++ if decide (n + 1).Prime then [n + 1] else [] := by
  unfold primesUpTo
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases hp : (n + 1).Prime
  · simp [hp]
  · simp [hp]

lemma listBitEnc_primesUpTo_length_le (n : ℕ) :
    (listBitEnc natEnc (primesUpTo n)).length ≤ (n + 1) * (2 * (natEnc n).length + 2) := by
  rw [listBitEnc_length]
  have hsum : ∀ xs : List ℕ, (∀ p ∈ xs, p ≤ n) →
      (xs.map (fun x => 2 * (natEnc x).length + 2)).sum ≤
        xs.length * (2 * (natEnc n).length + 2) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      have hx : (natEnc x).length ≤ (natEnc n).length :=
        natEnc_length_mono (hall x (by simp))
      have hrest := ih (fun p hp => hall p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hmem : ∀ p ∈ primesUpTo n, p ≤ n := fun p hp => (mem_primesUpTo.mp hp).1
  have hlen : (primesUpTo n).length ≤ n + 1 := by
    unfold primesUpTo
    exact le_trans (List.length_filter_le _ _) (by simp)
  exact le_trans (hsum _ hmem) (Nat.mul_le_mul_right _ hlen)

private def primeStreamStepFn (k : ℕ) : (List ℕ × ℕ) ⊕ List ℕ :=
  if decide (k = 0) then .inr []
  else .inl (if decide k.Prime then [k] else [], k - 1)

private abbrev primeStreamOutEnc : (List ℕ × ℕ) ⊕ List ℕ → List Bool :=
  sumBitEnc (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc)

private noncomputable def tmPrimeStreamStep :
    TM2Spec natEnc primeStreamOutEnc primeStreamStepFn :=
  let mSingle := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc)
  let mChunk := TM2Spec.cond tmIsPrimeTrial mSingle (tmListNil natEnc natEnc)
  let mDec := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub
  let mCont := TM2Spec.comp (TM2Spec.pair mChunk mDec)
    (tmInl (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))
  let mDone := TM2Spec.comp (tmListNil natEnc natEnc)
    (tmInr (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))
  let mRaw := TM2Spec.cond tmNatIsZero mDone mCont
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma primeChunk_length_le (k : ℕ) :
    (listBitEnc natEnc (if decide k.Prime then [k] else [])).length ≤ 2 * (natEnc k).length + 2 := by
  by_cases hp : k.Prime
  · simp only [hp, decide_true, ↓reduceIte, listBitEnc_length, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]; omega
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, listBitEnc, List.length_nil]; omega

private lemma tmPrimeStreamStep_timeOf_le (k : ℕ) :
    tmPrimeStreamStep.timeOf k ≤
      18000000000000 * ((Nat.sqrt k + 1) * ((natEnc k).length + 1) ^ 2) + 18000000000000 := by
  set L := (natEnc k).length + 1
  set P := (Nat.sqrt k + 1) * L ^ 2
  have hLdef : (natEnc k).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hL_le_P : L ≤ P := le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega))
  have hsubL : (natEnc (k - 1)).length ≤ (natEnc k).length := natEnc_length_sub_le k 1
  have hchL := primeChunk_length_le k
  have hSingle : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc)).timeOf k ≤
      80 * L + 160 := by
    have hp := pair_time_bound (TM2Spec.id natEnc) (tmListNil natEnc natEnc) k le_rfl
      (tmListNil_timeOf_le natEnc natEnc k)
    have hc := comp_time_bound _ (tmListCons natEnc) k hp (tmListCons_timeOf_le natEnc (k, []))
    simp only [tm2Spec_id_timeOf, pairBitEnc_length, listBitEnc_length, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at hc
    omega
  have hPrimeT : tmIsPrimeTrial.timeOf k ≤ 1000000000000 * P + 1000000000000 := by
    have h := tmIsPrimeTrial_timeOf_le k
    have hPeq : 1000000000000 * (Nat.sqrt k + 1) * ((natEnc k).length + 1) ^ 2 =
        1000000000000 * P := by dsimp only [P, L]; ring
    rw [hPeq] at h; exact h
  have hChunk : (TM2Spec.cond tmIsPrimeTrial
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc))
      (tmListNil natEnc natEnc)).timeOf k ≤ 2100000000000 * P + 2100000000000 := by
    refine le_trans (cond_time_bound _ _ _ k hPrimeT
      (tBranch := 80 * L + 160) (by
        split_ifs
        · exact hSingle
        · have := tmListNil_timeOf_le natEnc natEnc k; omega)) ?_
    linarith only [hchL, hLdef, hL_le_P]
  have hDec : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub).timeOf k ≤
      120 * L + 220 := by
    have hp := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) k le_rfl le_rfl
    have hc := comp_time_bound _ tmNatSub k hp (tmNatSub_timeOf_le (k, 1))
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, nat2Enc_length, natEnc_length_one] at hc
    omega
  have hCont : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.cond tmIsPrimeTrial
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc))
          (tmListNil natEnc natEnc))
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub))
      (tmInl (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))).timeOf k ≤
      8500000000000 * P + 8500000000000 := by
    have hp := pair_time_bound _ _ k hChunk hDec
    have hc := comp_time_bound _ (tmInl (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))
      k hp (tmInl_timeOf_le _ _ _)
    simp only [sumBitEnc, pairBitEnc_length, List.length_cons] at hc
    linarith only [hc, hchL, hsubL, hLdef, hL_le_P]
  have hDone : (TM2Spec.comp (tmListNil natEnc natEnc)
      (tmInr (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))).timeOf k ≤
      20 * L + 60 := by
    have hc := comp_time_bound (tmListNil natEnc natEnc)
      (tmInr (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc)) k
      (tmListNil_timeOf_le natEnc natEnc k) (tmInr_timeOf_le _ _ [])
    simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hc
    omega
  have hOutL : (primeStreamOutEnc (primeStreamStepFn k)).length ≤ 6 * L + 10 := by
    dsimp only [primeStreamOutEnc, primeStreamStepFn]
    by_cases hk : k = 0
    · simp only [hk, decide_true, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons,
        List.length_nil]; omega
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, pairBitEnc_length,
        List.length_cons]
      omega
  dsimp only [tmPrimeStreamStep, TM2Spec.weaken]
  refine le_trans (cond_time_bound _ _ _ k (tmNatIsZero_timeOf_le k)
    (tBranch := 8500000000000 * P + 8500000000000) (by
      split_ifs
      · linarith only [hDone, hL_le_P]
      · exact hCont)) ?_
  have hOutL' : (sumBitEnc (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc)
      (if decide (k = 0) = true then Sum.inr []
       else Sum.inl (if decide k.Prime = true then [k] else [], k - 1))).length ≤ 6 * L + 10 := hOutL
  linarith only [hOutL', hLdef, hL_le_P]

private lemma tmPrimeStreamStep_spaceOf_le (k : ℕ) :
    tmPrimeStreamStep.spaceOf k ≤ 125000 * ((natEnc k).length + 1) + 125000 := by
  set L := (natEnc k).length + 1
  have hLdef : (natEnc k).length + 1 = L := rfl
  have hsubL : (natEnc (k - 1)).length ≤ (natEnc k).length := natEnc_length_sub_le k 1
  have hchL := primeChunk_length_le k
  have hSingle : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc)).spaceOf k ≤
      30 * L + 40 := by
    have hp := pair_space_bound (TM2Spec.id natEnc) (tmListNil natEnc natEnc) k le_rfl
      (tmListNil_spaceOf_le natEnc natEnc k)
    have hc := comp_space_bound _ (tmListCons natEnc) k hp (tmListCons_spaceOf_le natEnc (k, []))
    simp only [tm2Spec_id_spaceOf, pairBitEnc_length, listBitEnc_length, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at hc
    omega
  have hChunk : (TM2Spec.cond tmIsPrimeTrial
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc))
      (tmListNil natEnc natEnc)).spaceOf k ≤ 121000 * L + 121000 := by
    refine le_trans (cond_space_bound _ _ _ k (tmIsPrimeTrial_spaceOf_le k)
      (sBranch := 30 * L + 40) (by
        split_ifs
        · exact hSingle
        · have := tmListNil_spaceOf_le natEnc natEnc k; omega)) ?_
    dsimp only; omega
  have hDec : (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub).spaceOf k ≤
      30 * L + 40 := by
    have hp := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) k le_rfl le_rfl
    have hc := comp_space_bound _ tmNatSub k hp (tmNatSub_spaceOf_le (k, 1))
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, nat2Enc_length, natEnc_length_one] at hc
    omega
  have hCont : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.cond tmIsPrimeTrial
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (tmListNil natEnc natEnc)) (tmListCons natEnc))
          (tmListNil natEnc natEnc))
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub))
      (tmInl (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))).spaceOf k ≤
      122000 * L + 122000 := by
    have hp := pair_space_bound _ _ k hChunk hDec
    have hc := comp_space_bound _ (tmInl (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))
      k hp (tmInl_spaceOf_le _ _ _)
    simp only [sumBitEnc, pairBitEnc_length, List.length_cons] at hc
    omega
  have hDone : (TM2Spec.comp (tmListNil natEnc natEnc)
      (tmInr (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc))).spaceOf k ≤
      10 * L + 20 := by
    have hc := comp_space_bound (tmListNil natEnc natEnc)
      (tmInr (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc)) k
      (tmListNil_spaceOf_le natEnc natEnc k) (tmInr_spaceOf_le _ _ [])
    simp only [sumBitEnc, listBitEnc, List.length_cons, List.length_nil] at hc
    omega
  have hOutL : (primeStreamOutEnc (primeStreamStepFn k)).length ≤ 6 * L + 10 := by
    dsimp only [primeStreamOutEnc, primeStreamStepFn]
    by_cases hk : k = 0
    · simp only [hk, decide_true, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons,
        List.length_nil]; omega
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, pairBitEnc_length,
        List.length_cons]
      omega
  dsimp only [tmPrimeStreamStep, TM2Spec.weaken]
  refine le_trans (cond_space_bound _ _ _ k (tmNatIsZero_spaceOf_le k)
    (sBranch := 122000 * L + 122000) (by split_ifs <;> omega)) ?_
  have hOutL' : (sumBitEnc (pairBitEnc (listBitEnc natEnc) natEnc) (listBitEnc natEnc)
      (if decide (k = 0) = true then Sum.inr []
       else Sum.inl (if decide k.Prime = true then [k] else [], k - 1))).length ≤ 6 * L + 10 := hOutL
  dsimp only at *; omega

/-- Zero-buffer streaming small-prime sieve `n ↦ primesUpTo n` emitting all primes `≤ n` in exact
ascending order with $O((n+1)(\sqrt{n}+1)(|n|+1)^2)$ time and $O(|n|+1)$ working space. -/
noncomputable def tmPrimesUpToSmall : TM2Spec natEnc (listBitEnc natEnc) primesUpTo :=
  tmStreamBit primesUpTo tmPrimeStreamStep
    (fun n => (n + 1) * (38000000000000 * ((Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2) +
      38000000000000))
    (fun n => 125000 * ((natEnc n).length + 1) + 125000)
    (fun n => by
      set L := (natEnc n).length + 1
      set P := (Nat.sqrt n + 1) * L ^ 2
      have hLdef : (natEnc n).length + 1 = L := rfl
      have hL1 : 1 ≤ L := by omega
      have hLsq : L ≤ L ^ 2 := by nlinarith
      have hL_le_P : L ≤ P := le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega))
      refine bitStreamTrace_of_measure (fun k => k ≤ n) (fun k => k) primesUpTo
        (38000000000000 * P + 38000000000000) (125000 * L + 125000)
        (fun k hk => by
          have hkL : (natEnc k).length ≤ (natEnc n).length := natEnc_length_mono hk
          have hkSq : Nat.sqrt k ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hk
          have hkP : (Nat.sqrt k + 1) * ((natEnc k).length + 1) ^ 2 ≤ P := by
            have h1 : Nat.sqrt k + 1 ≤ Nat.sqrt n + 1 := by omega
            have h2 : ((natEnc k).length + 1) ^ 2 ≤ L ^ 2 := by
              have : (natEnc k).length + 1 ≤ L := by omega
              nlinarith
            exact Nat.mul_le_mul h1 h2
          have hstT : tmPrimeStreamStep.timeOf k ≤ 18000000000000 * P + 18000000000000 := by
            have h1 := tmPrimeStreamStep_timeOf_le k
            have h2 := Nat.mul_le_mul_left 18000000000000 hkP
            linarith only [h1, h2]
          have hstS : tmPrimeStreamStep.spaceOf k ≤ 125000 * L + 125000 := by
            have h1 := tmPrimeStreamStep_spaceOf_le k
            omega
          have hchL := primeChunk_length_le k
          have hsubL : (natEnc (k - 1)).length ≤ (natEnc n).length :=
            le_trans (natEnc_length_sub_le k 1) hkL
          have hChBd : (match primeStreamStepFn k with
              | .inl (ch, _) => (listBitEnc natEnc ch).length
              | .inr ch => (listBitEnc natEnc ch).length) ≤ 2 * L + 2 := by
            dsimp only [primeStreamStepFn]
            by_cases hk0 : k = 0
            · simp only [hk0, decide_true, ↓reduceIte, listBitEnc, List.length_nil]; omega
            · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          have hNextBd : (match primeStreamStepFn k with
              | .inl (_, x') => (natEnc x').length | .inr _ => 0) ≤ L := by
            dsimp only [primeStreamStepFn]
            by_cases hk0 : k = 0
            · simp only [hk0, decide_true, ↓reduceIte]; omega
            · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          refine ⟨?_, hstS, ?_⟩
          · cases hs : primeStreamStepFn k <;> rw [hs] at hChBd hNextBd <;>
              dsimp only at hChBd hNextBd ⊢ <;> linarith only [hstT, hChBd, hNextBd, hL_le_P]
          · dsimp only [primeStreamStepFn]
            by_cases hk0 : k = 0
            · subst hk0; simp [primesUpTo_zero]
            · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, ?_, by omega⟩
              cases k with
              | zero => exact absurd rfl hk0
              | succ m => exact (primesUpTo_succ m).symm)
        n le_rfl)

lemma tmPrimesUpToSmall_timeOf_le (n : ℕ) :
    tmPrimesUpToSmall.timeOf n ≤
      80000000000000 * (n + 1) * (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2 +
        80000000000000 := by
  dsimp only [tmPrimesUpToSmall]
  rw [tmStreamBit_timeOf]
  set L := (natEnc n).length + 1
  set P := (Nat.sqrt n + 1) * L ^ 2
  have hLdef : (natEnc n).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hP1 : 1 ≤ P := by
    have : 1 ≤ L ^ 2 := by nlinarith
    exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
  have h1 : (n + 1) * (38000000000000 * P + 38000000000000) ≤ 76000000000000 * ((n + 1) * P) := by
    have hsub : 38000000000000 * P + 38000000000000 ≤ 76000000000000 * P := by omega
    calc (n + 1) * (38000000000000 * P + 38000000000000)
        ≤ (n + 1) * (76000000000000 * P) := Nat.mul_le_mul_left (n + 1) hsub
      _ = 76000000000000 * ((n + 1) * P) := by ring
  have hL_le : L ≤ (n + 1) * P :=
    le_trans (le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega)))
      (Nat.le_mul_of_pos_left P (by omega))
  have hGoal : 4 * (natEnc n).length + (n + 1) * (38000000000000 * P + 38000000000000) + 12 ≤
      80000000000000 * ((n + 1) * P) + 80000000000000 := by
    linarith only [h1, hLdef, hL_le]
  have hEq : 80000000000000 * (n + 1) * (Nat.sqrt n + 1) * ((natEnc n).length + 1) ^ 2 =
      80000000000000 * ((n + 1) * P) := by dsimp only [P, L]; ring
  rw [hEq]; exact hGoal

lemma tmPrimesUpToSmall_spaceOf_le_tight (n : ℕ) :
    tmPrimesUpToSmall.spaceOf n ≤
      126000 * ((natEnc n).length + 1) + (listBitEnc natEnc (primesUpTo n)).length + 126000 := by
  dsimp only [tmPrimesUpToSmall]
  rw [tmStreamBit_spaceOf]
  omega

lemma tmPrimesUpToSmall_spaceOf_le (n : ℕ) :
    tmPrimesUpToSmall.spaceOf n ≤ 126004 * (n + 1) * ((natEnc n).length + 1) + 126004 := by
  have h1 := tmPrimesUpToSmall_spaceOf_le_tight n
  have h2 := listBitEnc_primesUpTo_length_le n
  have h3 : (natEnc n).length + 1 ≤ (n + 1) * ((natEnc n).length + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h4 : (n + 1) * (2 * (natEnc n).length + 2) = 2 * ((n + 1) * ((natEnc n).length + 1)) := by ring
  have h5 : 126004 * (n + 1) * ((natEnc n).length + 1) =
      126004 * ((n + 1) * ((natEnc n).length + 1)) := by ring
  linarith only [h1, h2, h3, h4, h5]

/-! ## Section 4: Smooth Odd Primorial Moduli (`tmOddPrimorialAbove`, `tmBuildSmoothModuli`) -/

lemma oddPrimorial_two : PrimeMTM.oddPrimorial 2 = 1 := by
  unfold PrimeMTM.oddPrimorial
  decide

lemma oddPrimorial_succ (y : ℕ) :
    PrimeMTM.oddPrimorial (y + 1) =
      if (y + 1).Prime ∧ y + 1 ≠ 2 then PrimeMTM.oddPrimorial y * (y + 1)
      else PrimeMTM.oddPrimorial y := by
  unfold PrimeMTM.oddPrimorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

lemma two_mul_oddPrimorial_eq_primorial {y : ℕ} (hy : 2 ≤ y) :
    2 * PrimeMTM.oddPrimorial y = primorial y := by
  unfold PrimeMTM.oddPrimorial primorial
  have hmem : 2 ∈ (Finset.range (y + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have herase : ((Finset.range (y + 1)).filter Nat.Prime).erase 2 =
      (Finset.range (y + 1)).filter (fun p => p.Prime ∧ p ≠ 2) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, ne_eq]
    tauto
  rw [← herase]
  exact Finset.mul_prod_erase ((Finset.range (y + 1)).filter Nat.Prime) (fun p => p) hmem

lemma oddPrimorial_eq_primorial_div_two {y : ℕ} (hy : 2 ≤ y) :
    PrimeMTM.oddPrimorial y = primorial y / 2 := by
  rw [← two_mul_oddPrimorial_eq_primorial hy, Nat.mul_div_cancel_left _ (by decide)]

lemma exists_oddPrimorial_ge (B : ℕ) : ∃ y : ℕ, 2 ≤ y ∧ B ≤ PrimeMTM.oddPrimorial y := by
  by_cases hB : B ≤ 1
  · exact ⟨2, le_rfl, by rw [oddPrimorial_two]; omega⟩
  · refine ⟨2 * B, by omega, ?_⟩
    have h1 : 2 * B ≤ primorial (2 * B) := le_primorial_self
    rw [← two_mul_oddPrimorial_eq_primorial (by omega)] at h1
    omega

/-- Smallest cutoff `y ≥ 2` such that `PrimeMTM.oddPrimorial y ≥ B`. -/
noncomputable def oddPrimorialStop (B : ℕ) : ℕ :=
  Nat.find (exists_oddPrimorial_ge B)

/-- Smallest odd primorial `∏_{3 ≤ p ≤ y} p ≥ B` (odd, squarefree, and Chebyshev-smooth). -/
noncomputable def oddPrimorialAbove (B : ℕ) : ℕ :=
  PrimeMTM.oddPrimorial (oddPrimorialStop B)

lemma two_le_oddPrimorialStop (B : ℕ) : 2 ≤ oddPrimorialStop B :=
  (Nat.find_spec (exists_oddPrimorial_ge B)).1

theorem le_oddPrimorialAbove (B : ℕ) : B ≤ oddPrimorialAbove B :=
  (Nat.find_spec (exists_oddPrimorial_ge B)).2

theorem oddPrimorialAbove_odd (B : ℕ) : Odd (oddPrimorialAbove B) :=
  PrimeMTM.oddPrimorial_odd (oddPrimorialStop B)

theorem oddPrimorialAbove_squarefree (B : ℕ) : Squarefree (oddPrimorialAbove B) :=
  PrimeMTM.oddPrimorial_squarefree (oddPrimorialStop B)

lemma oddPrimorialStop_mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    oddPrimorialStop B₁ ≤ oddPrimorialStop B₂ :=
  Nat.find_min' (exists_oddPrimorial_ge B₁)
    ⟨two_le_oddPrimorialStop B₂, le_trans h (le_oddPrimorialAbove B₂)⟩

theorem oddPrimorialAbove_dvd_of_le {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    oddPrimorialAbove B₁ ∣ oddPrimorialAbove B₂ :=
  PrimeMTM.oddPrimorial_dvd_oddPrimorial (oddPrimorialStop_mono h)

lemma oddPrimorialStop_eq_two_of_le_one {B : ℕ} (hB : B ≤ 1) : oddPrimorialStop B = 2 := by
  have hge := two_le_oddPrimorialStop B
  have hle : oddPrimorialStop B ≤ 2 :=
    Nat.find_min' (exists_oddPrimorial_ge B) ⟨le_rfl, by rw [oddPrimorial_two]; omega⟩
  omega

lemma oddPrimorialStop_le_two_mul {B : ℕ} (hB : 2 ≤ B) : oddPrimorialStop B ≤ 2 * B := by
  refine Nat.find_min' (exists_oddPrimorial_ge B) ⟨by omega, ?_⟩
  have h1 : 2 * B ≤ primorial (2 * B) := le_primorial_self
  rw [← two_mul_oddPrimorial_eq_primorial (by omega)] at h1
  omega

lemma oddPrimorialStop_le_two_mul_add_two (B : ℕ) : oddPrimorialStop B ≤ 2 * B + 2 := by
  by_cases hB : 2 ≤ B
  · have := oddPrimorialStop_le_two_mul hB; omega
  · have := oddPrimorialStop_eq_two_of_le_one (B := B) (by omega); omega

lemma oddPrimorial_lt_of_lt_stop {B k : ℕ} (hk2 : 2 ≤ k) (hk : k < oddPrimorialStop B) :
    PrimeMTM.oddPrimorial k < B := by
  have hnot := Nat.find_min (exists_oddPrimorial_ge B) hk
  push Not at hnot
  exact hnot hk2

theorem oddPrimorialAbove_le_mul {B : ℕ} (hB : 2 ≤ B) :
    oddPrimorialAbove B ≤ B * oddPrimorialStop B := by
  set y := oddPrimorialStop B
  have hy2 : 2 ≤ y := two_le_oddPrimorialStop B
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hy_eq : y = 2 := by omega
    have hge : B ≤ PrimeMTM.oddPrimorial y := le_oddPrimorialAbove B
    rw [hy_eq, oddPrimorial_two] at hge
    omega
  have hpred_lt : PrimeMTM.oddPrimorial (y - 1) < B :=
    oddPrimorial_lt_of_lt_stop (by omega) (by omega)
  have hstep := oddPrimorial_succ (y - 1)
  rw [Nat.sub_add_cancel (by omega)] at hstep
  change PrimeMTM.oddPrimorial y ≤ B * y
  rw [hstep]
  split_ifs with hcond
  · exact Nat.mul_le_mul_right y hpred_lt.le
  · have hge : B ≤ PrimeMTM.oddPrimorial y := le_oddPrimorialAbove B
    rw [hstep] at hge
    simp only [hcond, ↓reduceIte] at hge
    omega

lemma natEnc_length_oddPrimorialStop_succ_le (B : ℕ) :
    (natEnc (oddPrimorialStop B + 1)).length ≤ (natEnc B).length + 3 := by
  by_cases hB : 2 ≤ B
  · have hle : oddPrimorialStop B + 1 ≤ 2 * (2 * B) := by
      have := oddPrimorialStop_le_two_mul hB; omega
    have h1 := natEnc_length_mono hle
    have h2 := natEnc_length_two_mul_le (2 * B)
    have h3 := natEnc_length_two_mul_le B
    omega
  · have h2 : oddPrimorialStop B = 2 := oddPrimorialStop_eq_two_of_le_one (by omega)
    rw [h2, natEnc_length_three]; omega

lemma natEnc_length_oddPrimorialAbove_le (B : ℕ) :
    (natEnc (oddPrimorialAbove B)).length ≤ 2 * (natEnc B).length + 1 := by
  by_cases hB : 2 ≤ B
  · have hle : oddPrimorialAbove B ≤ B * (2 * B) :=
      le_trans (oddPrimorialAbove_le_mul hB) (Nat.mul_le_mul_left B (oddPrimorialStop_le_two_mul hB))
    have h1 := natEnc_length_mono hle
    have h2 := natEnc_length_mul_le B (2 * B)
    have h3 := natEnc_length_two_mul_le B
    omega
  · have h2 : oddPrimorialStop B = 2 := oddPrimorialStop_eq_two_of_le_one (by omega)
    dsimp only [oddPrimorialAbove]
    rw [h2, oddPrimorial_two, natEnc_length_one]
    omega

/-- Chebyshev smoothness: `oddPrimorialStop B = O(|B| + 1)` uniformly for all `B : ℕ`. -/
theorem oddPrimorialStop_smooth :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, oddPrimorialStop B ≤ C * ((natEnc B).length + 1) := by
  obtain ⟨C₀, hC₀, hprim⟩ := PrimeFinTM2.NumberTheory.exists_odd_squarefree_smooth_primorial
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℕ := Nat.ceil (C₀ * Real.log 2) + 2
  refine ⟨C, by omega, fun B => ?_⟩
  by_cases hB : 2 ≤ B
  · obtain ⟨x, hx_prime, hx_ne2, _, _, hB_le, _, hx_smooth, _⟩ := hprim B hB
    have hx2 : 2 ≤ x := hx_prime.two_le
    have hB_le_odd : B ≤ PrimeMTM.oddPrimorial x := by
      rw [oddPrimorial_eq_primorial_div_two hx2]; exact hB_le
    have hstop_le : oddPrimorialStop B ≤ x :=
      Nat.find_min' (exists_oddPrimorial_ge B) ⟨hx2, hB_le_odd⟩
    have hlogB : Real.log (B : ℝ) / Real.log 2 ≤ ((natEnc B).length : ℝ) :=
      PrimeFinTM2.NumberTheory.log_div_log2_le_encodeNatBool_length (by omega)
    have hlogB' : Real.log (B : ℝ) ≤ Real.log 2 * ((natEnc B).length : ℝ) := by
      have := (div_le_iff₀ hlog2_pos).mp hlogB
      linarith
    have hx_le_R : (oddPrimorialStop B : ℝ) ≤ (C : ℝ) * (((natEnc B).length + 1 : ℕ) : ℝ) := by
      have hceil : C₀ * Real.log 2 ≤ (C : ℝ) := by
        have := Nat.le_ceil (C₀ * Real.log 2)
        have hcast : (Nat.ceil (C₀ * Real.log 2) : ℝ) ≤ (C : ℝ) := by
          exact_mod_cast (show Nat.ceil (C₀ * Real.log 2) ≤ C by omega)
        linarith
      calc (oddPrimorialStop B : ℝ)
          ≤ (x : ℝ) := by exact_mod_cast hstop_le
        _ ≤ C₀ * Real.log (B : ℝ) := hx_smooth
        _ ≤ C₀ * (Real.log 2 * ((natEnc B).length : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogB' hC₀.le
        _ = (C₀ * Real.log 2) * ((natEnc B).length : ℝ) := by ring
        _ ≤ (C : ℝ) * ((natEnc B).length : ℝ) :=
            mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
        _ ≤ (C : ℝ) * (((natEnc B).length + 1 : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            push_cast; linarith
    exact_mod_cast hx_le_R
  · have h2 : oddPrimorialStop B = 2 := oddPrimorialStop_eq_two_of_le_one (by omega)
    rw [h2]
    have hC2 : 2 ≤ C := by omega
    have h1 : 1 ≤ (natEnc B).length + 1 := by omega
    calc 2 ≤ C := hC2
      _ = C * 1 := (Nat.mul_one C).symm
      _ ≤ C * ((natEnc B).length + 1) := Nat.mul_le_mul_left C h1

/-- Every prime divisor `p ∣ oddPrimorialAbove B` is odd and bounded by `O(|B| + 1)`. -/
theorem oddPrimorialAbove_prime_factor_smooth :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ B p : ℕ, p.Prime → p ∣ oddPrimorialAbove B →
      p ≠ 2 ∧ p ≤ oddPrimorialStop B ∧ p ≤ C * ((natEnc B).length + 1) := by
  obtain ⟨C, hC1, hC⟩ := oddPrimorialStop_smooth
  refine ⟨C, hC1, fun B p hp hdvd => ?_⟩
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hdvd
    rcases oddPrimorialAbove_odd B with ⟨k, hk⟩
    rcases hdvd with ⟨m, hm⟩
    omega
  have hp_le : p ≤ oddPrimorialStop B := by
    have h2 : 2 ≤ oddPrimorialStop B := two_le_oddPrimorialStop B
    have hdvd_prim : p ∣ primorial (oddPrimorialStop B) := by
      rw [← two_mul_oddPrimorial_eq_primorial h2]
      exact dvd_mul_of_dvd_right hdvd 2
    exact hp.dvd_primorial_iff.mp hdvd_prim
  exact ⟨hp_ne2, hp_le, le_trans hp_le (hC B)⟩

private def oddPrimorialStepFn (x : ℕ × (ℕ × ℕ)) : (ℕ × (ℕ × ℕ)) ⊕ ℕ :=
  if decide (x.1 ≤ x.2.1) then .inr x.2.1
  else if decide (2 * x.1 + 2 < x.2.2) then .inr x.2.1
  else if decide x.2.2.Prime then .inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
  else .inl (x.1, (x.2.1, x.2.2 + 1))

private def oddPrimorialLoopFn (B prod p : ℕ) : ℕ :=
  if _ : B ≤ prod ∨ 2 * B + 2 < p then prod
  else if p.Prime then oddPrimorialLoopFn B (prod * p) (p + 1)
  else oddPrimorialLoopFn B prod (p + 1)
termination_by 2 * B + 3 - p
decreasing_by all_goals omega

private lemma oddPrimorialLoopFn_eq (B prod p : ℕ) :
    oddPrimorialLoopFn B prod p =
      if B ≤ prod then prod
      else if 2 * B + 2 < p then prod
      else if p.Prime then oddPrimorialLoopFn B (prod * p) (p + 1)
      else oddPrimorialLoopFn B prod (p + 1) := by
  rw [oddPrimorialLoopFn]
  by_cases h1 : B ≤ prod
  · simp [h1]
  · by_cases h2 : 2 * B + 2 < p
    · simp [h1, h2]
    · simp [h1, h2]

private lemma oddPrimorialLoopFn_eq_above_aux (B p : ℕ)
    (hp3 : 3 ≤ p) (hple : p ≤ oddPrimorialStop B + 1) :
    oddPrimorialLoopFn B (PrimeMTM.oddPrimorial (p - 1)) p = oddPrimorialAbove B := by
  generalize hm : oddPrimorialStop B + 1 - p = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [oddPrimorialLoopFn_eq]
    by_cases hdone : p = oddPrimorialStop B + 1
    · subst hdone
      have hsub : oddPrimorialStop B + 1 - 1 = oddPrimorialStop B := by omega
      rw [hsub]
      have hge : B ≤ PrimeMTM.oddPrimorial (oddPrimorialStop B) := le_oddPrimorialAbove B
      simp [hge, oddPrimorialAbove]
    · have hlt : p - 1 < oddPrimorialStop B := by omega
      have hprod_lt : PrimeMTM.oddPrimorial (p - 1) < B :=
        oddPrimorial_lt_of_lt_stop (by omega) hlt
      have hnotle : ¬ (B ≤ PrimeMTM.oddPrimorial (p - 1)) := by omega
      have hstop_le : oddPrimorialStop B ≤ 2 * B + 2 := oddPrimorialStop_le_two_mul_add_two B
      have hnotgt : ¬ (2 * B + 2 < p) := by omega
      simp only [hnotle, hnotgt, ↓reduceIte]
      have hstep := oddPrimorial_succ (p - 1)
      rw [Nat.sub_add_cancel (by omega)] at hstep
      have hpne2 : p ≠ 2 := by omega
      by_cases hp : p.Prime
      · simp only [hp, ↓reduceIte]
        have heq : PrimeMTM.oddPrimorial (p - 1) * p = PrimeMTM.oddPrimorial p := by
          rw [hstep]; simp [hp, hpne2]
        rw [heq]
        exact ih (oddPrimorialStop B + 1 - (p + 1)) (by omega) (p + 1) (by omega) (by omega) rfl
      · simp only [hp, ↓reduceIte]
        have heq : PrimeMTM.oddPrimorial (p - 1) = PrimeMTM.oddPrimorial p := by
          rw [hstep]; simp [hp]
        rw [heq]
        exact ih (oddPrimorialStop B + 1 - (p + 1)) (by omega) (p + 1) (by omega) (by omega) rfl

private lemma oddPrimorialLoopFn_eq_above (B : ℕ) :
    oddPrimorialLoopFn B 1 3 = oddPrimorialAbove B := by
  have h2 := two_le_oddPrimorialStop B
  have h := oddPrimorialLoopFn_eq_above_aux B 3 le_rfl (by omega)
  simpa [oddPrimorial_two] using h

private noncomputable def tmOddPrimorialStep
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc (sumBitEnc nat3Enc natEnc) oddPrimorialStepFn :=
  let mTestLe := TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmNatLe
  let m2B2 := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp tmProj3_1 tmNatShiftL1) (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd
  let mTestLim := TM2Spec.comp (TM2Spec.pair m2B2 tmProj3_3) tmNatLt
  let mDone := TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc)
  let mTestPrime := TM2Spec.comp tmProj3_3 tmIsPrimeTrial
  let mIncP := TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd
  let mMulP := TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M)
  let mPrimeNext := TM2Spec.comp
    (TM2Spec.pair tmProj3_1 (TM2Spec.pair mMulP mIncP)) (tmInl nat3Enc natEnc)
  let mCompNext := TM2Spec.comp
    (TM2Spec.pair tmProj3_1 (TM2Spec.pair tmProj3_2 mIncP)) (tmInl nat3Enc natEnc)
  let mRaw := TM2Spec.cond mTestLe mDone
    (TM2Spec.cond mTestLim mDone (TM2Spec.cond mTestPrime mPrimeNext mCompNext))
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmOddPrimorialStep_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : ℕ × (ℕ × ℕ)) :
    (tmOddPrimorialStep M).timeOf x ≤
      256 * (if x.1 ≤ x.2.1 then 0 else M.time ((natEnc x.2.1).length + (natEnc x.2.2).length)) +
        20000000000000 * ((Nat.sqrt x.2.2 + 1) *
          ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2) +
        20000000000000 := by
  set L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  set P := (Nat.sqrt x.2.2 + 1) * L ^ 2
  set Mt := M.time ((natEnc x.2.1).length + (natEnc x.2.2).length)
  have hLdef : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hL_le_P : L ≤ P := le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega))
  have hmulL := natEnc_length_mul_le x.2.1 x.2.2
  have hincL := natEnc_length_succ_le x.2.2
  have hshL := natEnc_length_two_mul_le x.1
  have h2B2L : (natEnc (2 * x.1 + 2)).length ≤ (natEnc x.1).length + 3 := by
    have h := natEnc_length_add_le (2 * x.1) 2
    rw [natEnc_length_two] at h; omega
  have hTestLe : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmNatLe).timeOf x ≤
      600 * L + 800 := by
    have hp := pair_time_bound tmProj3_1 tmProj3_2 x (tmProj3_1_timeOf_le x) (tmProj3_2_timeOf_le x)
    have hc := comp_time_bound _ tmNatLe x hp (tmNatLe_timeOf_le (x.1, x.2.1))
    simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hTestLim : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj3_1 tmNatShiftL1)
          (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd)
        tmProj3_3) tmNatLt).timeOf x ≤ 1600 * L + 2400 := by
    have hsh := comp_time_bound tmProj3_1 tmNatShiftL1 x (tmProj3_1_timeOf_le x) (tmNatShiftL1_timeOf_le x.1)
    have hpAdd := pair_time_bound _ (TM2Spec.const nat3Enc natEnc 2) x hsh le_rfl
    have hcAdd := comp_time_bound _ tmNatAdd x hpAdd (tmNatAdd_timeOf_le (2 * x.1, 2))
    have hpLt := pair_time_bound _ tmProj3_3 x hcAdd (tmProj3_3_timeOf_le x)
    have hcLt := comp_time_bound _ tmNatLt x hpLt (tmNatLt_timeOf_le (2 * x.1 + 2, x.2.2))
    simp only [tm2Spec_const_timeOf, nat3Enc_length, nat2Enc_length, natEnc_length_two,
      boolBitEnc, List.length_singleton] at hcLt; omega
  have hDone : (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc)).timeOf x ≤ 200 * L + 300 := by
    have hc := comp_time_bound tmProj3_2 (tmInr nat3Enc natEnc) x (tmProj3_2_timeOf_le x)
      (tmInr_timeOf_le nat3Enc natEnc x.2.1)
    simp only [nat3Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hTestPrime : (TM2Spec.comp tmProj3_3 tmIsPrimeTrial).timeOf x ≤
      2100000000000 * P + 2100000000000 := by
    have hp' : tmIsPrimeTrial.timeOf x.2.2 ≤ 1000000000000 * P + 1000000000000 := by
      have h1 := tmIsPrimeTrial_timeOf_le x.2.2
      have h2 : ((natEnc x.2.2).length + 1) ^ 2 ≤ L ^ 2 := by
        have : (natEnc x.2.2).length + 1 ≤ L := by omega
        nlinarith
      have h3 : (Nat.sqrt x.2.2 + 1) * ((natEnc x.2.2).length + 1) ^ 2 ≤ P :=
        Nat.mul_le_mul_left _ h2
      have h4 : 1000000000000 * (Nat.sqrt x.2.2 + 1) * ((natEnc x.2.2).length + 1) ^ 2 ≤
          1000000000000 * P := by
        calc _ = 1000000000000 * ((Nat.sqrt x.2.2 + 1) * ((natEnc x.2.2).length + 1) ^ 2) := by ring
          _ ≤ 1000000000000 * P := Nat.mul_le_mul_left _ h3
      linarith only [h1, h4]
    have hc := comp_time_bound tmProj3_3 tmIsPrimeTrial x (tmProj3_3_timeOf_le x) hp'
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc
    linarith only [hc, hLdef, hL_le_P]
  have hIncP : (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd).timeOf x ≤
      600 * L + 800 := by
    have hp := pair_time_bound tmProj3_3 (TM2Spec.const nat3Enc natEnc 1) x (tmProj3_3_timeOf_le x) le_rfl
    have hc := comp_time_bound _ tmNatAdd x hp (tmNatAdd_timeOf_le (x.2.2, 1))
    simp only [tm2Spec_const_timeOf, nat3Enc_length, nat2Enc_length, natEnc_length_one] at hc; omega
  have hMulP : (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M)).timeOf x ≤
      4 * Mt + 800 * L + 1200 := by
    have hp := pair_time_bound tmProj3_2 tmProj3_3 x (tmProj3_2_timeOf_le x) (tmProj3_3_timeOf_le x)
    have hc := comp_time_bound _ (tmNatMul M) x hp (tmNatMul_timeOf_le M (x.2.1, x.2.2))
    simp only [nat3Enc_length, nat2Enc_length] at hc; omega
  have hPrimeNext : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M))
          (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
      (tmInl nat3Enc natEnc)).timeOf x ≤ 32 * Mt + 16000 * L + 24000 := by
    have hp2 := pair_time_bound _ _ x hMulP hIncP
    have hp1 := pair_time_bound tmProj3_1 _ x (tmProj3_1_timeOf_le x) hp2
    have hc := comp_time_bound _ (tmInl nat3Enc natEnc) x hp1 (tmInl_timeOf_le nat3Enc natEnc _)
    simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hCompNext : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.pair tmProj3_2
          (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
      (tmInl nat3Enc natEnc)).timeOf x ≤ 6000 * L + 9000 := by
    have hp2 := pair_time_bound tmProj3_2 _ x (tmProj3_2_timeOf_le x) hIncP
    have hp1 := pair_time_bound tmProj3_1 _ x (tmProj3_1_timeOf_le x) hp2
    have hc := comp_time_bound _ (tmInl nat3Enc natEnc) x hp1 (tmInl_timeOf_le nat3Enc natEnc _)
    simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hOutInner : (sumBitEnc nat3Enc natEnc
      (if decide x.2.2.Prime = true then Sum.inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 6 * L + 10 := by
    by_cases hp : x.2.2.Prime
    · simp only [hp, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, nat3Enc_length]; omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons,
        nat3Enc_length]; omega
  have hCondPrime : (TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsPrimeTrial)
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M))
            (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
        (tmInl nat3Enc natEnc))
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair tmProj3_2
            (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
        (tmInl nat3Enc natEnc))).timeOf x ≤
      64 * Mt + 4500000000000 * P + 4500000000000 := by
    refine le_trans (cond_time_bound _ _ _ x hTestPrime
      (tBranch := 32 * Mt + 16000 * L + 24000) (by split_ifs <;> omega)) ?_
    have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; omega
    linarith only [hIn, hOutInner, hLdef, hL_le_P]
  have hOutMid : (sumBitEnc nat3Enc natEnc
      (if decide (2 * x.1 + 2 < x.2.2) = true then Sum.inr x.2.1
       else if decide x.2.2.Prime = true then Sum.inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 6 * L + 10 := by
    by_cases hgt : 2 * x.1 + 2 < x.2.2
    · simp only [hgt, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; omega
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hOutInner
  have hCondLim : (TM2Spec.cond
      (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj3_1 tmNatShiftL1)
            (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd)
          tmProj3_3) tmNatLt)
      (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc))
      (TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsPrimeTrial)
        (TM2Spec.comp
          (TM2Spec.pair tmProj3_1
            (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M))
              (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
          (tmInl nat3Enc natEnc))
        (TM2Spec.comp
          (TM2Spec.pair tmProj3_1
            (TM2Spec.pair tmProj3_2
              (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
          (tmInl nat3Enc natEnc)))).timeOf x ≤
      128 * Mt + 9200000000000 * P + 9200000000000 := by
    refine le_trans (cond_time_bound _ _ _ x hTestLim
      (tBranch := 64 * Mt + 4500000000000 * P + 4500000000000) (by
        split_ifs
        · linarith only [hDone, hL_le_P]
        · exact hCondPrime)) ?_
    have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; omega
    linarith only [hIn, hOutMid, hLdef, hL_le_P]
  have hOutAll : (sumBitEnc nat3Enc natEnc
      (if decide (x.1 ≤ x.2.1) = true then Sum.inr x.2.1
       else if decide (2 * x.1 + 2 < x.2.2) = true then Sum.inr x.2.1
       else if decide x.2.2.Prime = true then Sum.inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 6 * L + 10 := by
    by_cases hle : x.1 ≤ x.2.1
    · simp only [hle, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hOutMid
  dsimp only [tmOddPrimorialStep, TM2Spec.weaken]
  have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; omega
  by_cases hle : x.1 ≤ x.2.1
  · simp only [hle, ↓reduceIte]
    refine le_trans (cond_time_bound _ _ _ x hTestLe (tBranch := 200 * L + 300) (by
      have hdec : decide (x.1 ≤ x.2.1) = true := decide_eq_true hle
      simp only [hdec, ↓reduceIte]; exact hDone)) ?_
    linarith only [hIn, hOutAll, hLdef, hL_le_P]
  · simp only [hle, ↓reduceIte]
    refine le_trans (cond_time_bound _ _ _ x hTestLe
      (tBranch := 128 * Mt + 9200000000000 * P + 9200000000000) (by
        have hdec : decide (x.1 ≤ x.2.1) = false := decide_eq_false hle
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hCondLim)) ?_
    linarith only [hIn, hOutAll, hLdef, hL_le_P]

private lemma tmOddPrimorialStep_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x : ℕ × (ℕ × ℕ)) :
    (tmOddPrimorialStep M).spaceOf x ≤
      (if x.1 ≤ x.2.1 then 0
       else M.time ((natEnc x.2.1).length + (natEnc x.2.2).length) * maxPushCount M.tm) +
        125000 * ((natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) +
        125000 := by
  set L := (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1
  set Ms := M.time ((natEnc x.2.1).length + (natEnc x.2.2).length) * maxPushCount M.tm
  have hLdef : (natEnc x.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1 = L := rfl
  have hmulL := natEnc_length_mul_le x.2.1 x.2.2
  have hincL := natEnc_length_succ_le x.2.2
  have hshL := natEnc_length_two_mul_le x.1
  have h2B2L : (natEnc (2 * x.1 + 2)).length ≤ (natEnc x.1).length + 3 := by
    have h := natEnc_length_add_le (2 * x.1) 2
    rw [natEnc_length_two] at h; omega
  have hTestLe : (TM2Spec.comp (TM2Spec.pair tmProj3_1 tmProj3_2) tmNatLe).spaceOf x ≤
      120 * L + 160 := by
    have hp := pair_space_bound tmProj3_1 tmProj3_2 x (tmProj3_1_spaceOf_le x) (tmProj3_2_spaceOf_le x)
    have hc := comp_space_bound _ tmNatLe x hp (tmNatLe_spaceOf_le (x.1, x.2.1))
    simp only [nat3Enc_length, nat2Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hTestLim : (TM2Spec.comp
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj3_1 tmNatShiftL1)
          (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd)
        tmProj3_3) tmNatLt).spaceOf x ≤ 240 * L + 320 := by
    have hsh := comp_space_bound tmProj3_1 tmNatShiftL1 x (tmProj3_1_spaceOf_le x) (tmNatShiftL1_spaceOf_le x.1)
    have hpAdd := pair_space_bound _ (TM2Spec.const nat3Enc natEnc 2) x hsh le_rfl
    have hcAdd := comp_space_bound _ tmNatAdd x hpAdd (tmNatAdd_spaceOf_le (2 * x.1, 2))
    have hpLt := pair_space_bound _ tmProj3_3 x hcAdd (tmProj3_3_spaceOf_le x)
    have hcLt := comp_space_bound _ tmNatLt x hpLt (tmNatLt_spaceOf_le (2 * x.1 + 2, x.2.2))
    simp only [tm2Spec_const_spaceOf, nat3Enc_length, nat2Enc_length, natEnc_length_two,
      boolBitEnc, List.length_singleton] at hcLt; omega
  have hDone : (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc)).spaceOf x ≤ 80 * L + 120 := by
    have hc := comp_space_bound tmProj3_2 (tmInr nat3Enc natEnc) x (tmProj3_2_spaceOf_le x)
      (tmInr_spaceOf_le nat3Enc natEnc x.2.1)
    simp only [nat3Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hTestPrime : (TM2Spec.comp tmProj3_3 tmIsPrimeTrial).spaceOf x ≤ 120500 * L + 120500 := by
    have hc := comp_space_bound tmProj3_3 tmIsPrimeTrial x (tmProj3_3_spaceOf_le x)
      (tmIsPrimeTrial_spaceOf_le x.2.2)
    simp only [nat3Enc_length, boolBitEnc, List.length_singleton] at hc; omega
  have hIncP : (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd).spaceOf x ≤
      120 * L + 160 := by
    have hp := pair_space_bound tmProj3_3 (TM2Spec.const nat3Enc natEnc 1) x (tmProj3_3_spaceOf_le x) le_rfl
    have hc := comp_space_bound _ tmNatAdd x hp (tmNatAdd_spaceOf_le (x.2.2, 1))
    simp only [tm2Spec_const_spaceOf, nat3Enc_length, nat2Enc_length, natEnc_length_one] at hc; omega
  have hMulP : (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M)).spaceOf x ≤
      Ms + 200 * L + 250 := by
    have hp := pair_space_bound tmProj3_2 tmProj3_3 x (tmProj3_2_spaceOf_le x) (tmProj3_3_spaceOf_le x)
    have hc := comp_space_bound _ (tmNatMul M) x hp (tmNatMul_spaceOf_le M (x.2.1, x.2.2))
    simp only [nat3Enc_length, nat2Enc_length] at hc; omega
  have hPrimeNext : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M))
          (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
      (tmInl nat3Enc natEnc)).spaceOf x ≤ Ms + 600 * L + 800 := by
    have hp2 := pair_space_bound _ _ x hMulP hIncP
    have hp1 := pair_space_bound tmProj3_1 _ x (tmProj3_1_spaceOf_le x) hp2
    have hc := comp_space_bound _ (tmInl nat3Enc natEnc) x hp1 (tmInl_spaceOf_le nat3Enc natEnc _)
    simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hCompNext : (TM2Spec.comp
      (TM2Spec.pair tmProj3_1
        (TM2Spec.pair tmProj3_2
          (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
      (tmInl nat3Enc natEnc)).spaceOf x ≤ 400 * L + 500 := by
    have hp2 := pair_space_bound tmProj3_2 _ x (tmProj3_2_spaceOf_le x) hIncP
    have hp1 := pair_space_bound tmProj3_1 _ x (tmProj3_1_spaceOf_le x) hp2
    have hc := comp_space_bound _ (tmInl nat3Enc natEnc) x hp1 (tmInl_spaceOf_le nat3Enc natEnc _)
    simp only [nat3Enc_length, nat2Enc_length, sumBitEnc, List.length_cons] at hc; omega
  have hOutInner : (sumBitEnc nat3Enc natEnc
      (if decide x.2.2.Prime = true then Sum.inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 6 * L + 10 := by
    by_cases hp : x.2.2.Prime
    · simp only [hp, decide_true, ↓reduceIte, sumBitEnc, List.length_cons, nat3Enc_length]; omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons,
        nat3Enc_length]; omega
  have hCondPrime : (TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsPrimeTrial)
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M))
            (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
        (tmInl nat3Enc natEnc))
      (TM2Spec.comp
        (TM2Spec.pair tmProj3_1
          (TM2Spec.pair tmProj3_2
            (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
        (tmInl nat3Enc natEnc))).spaceOf x ≤ Ms + 122000 * L + 122000 := by
    refine le_trans (cond_space_bound _ _ _ x hTestPrime
      (sBranch := Ms + 600 * L + 800) (by split_ifs <;> omega)) ?_
    have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; omega
    linarith only [hIn, hOutInner, hLdef]
  have hOutMid : (sumBitEnc nat3Enc natEnc
      (if decide (2 * x.1 + 2 < x.2.2) = true then Sum.inr x.2.1
       else if decide x.2.2.Prime = true then Sum.inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 6 * L + 10 := by
    by_cases hgt : 2 * x.1 + 2 < x.2.2
    · simp only [hgt, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; omega
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hOutInner
  have hCondLim : (TM2Spec.cond
      (TM2Spec.comp
        (TM2Spec.pair
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp tmProj3_1 tmNatShiftL1)
            (TM2Spec.const nat3Enc natEnc 2)) tmNatAdd)
          tmProj3_3) tmNatLt)
      (TM2Spec.comp tmProj3_2 (tmInr nat3Enc natEnc))
      (TM2Spec.cond (TM2Spec.comp tmProj3_3 tmIsPrimeTrial)
        (TM2Spec.comp
          (TM2Spec.pair tmProj3_1
            (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair tmProj3_2 tmProj3_3) (tmNatMul M))
              (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
          (tmInl nat3Enc natEnc))
        (TM2Spec.comp
          (TM2Spec.pair tmProj3_1
            (TM2Spec.pair tmProj3_2
              (TM2Spec.comp (TM2Spec.pair tmProj3_3 (TM2Spec.const nat3Enc natEnc 1)) tmNatAdd)))
          (tmInl nat3Enc natEnc)))).spaceOf x ≤ Ms + 123000 * L + 123000 := by
    refine le_trans (cond_space_bound _ _ _ x hTestLim
      (sBranch := Ms + 122000 * L + 122000) (by split_ifs <;> omega)) ?_
    have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; omega
    linarith only [hIn, hOutMid, hLdef]
  have hOutAll : (sumBitEnc nat3Enc natEnc
      (if decide (x.1 ≤ x.2.1) = true then Sum.inr x.2.1
       else if decide (2 * x.1 + 2 < x.2.2) = true then Sum.inr x.2.1
       else if decide x.2.2.Prime = true then Sum.inl (x.1, (x.2.1 * x.2.2, x.2.2 + 1))
       else Sum.inl (x.1, (x.2.1, x.2.2 + 1)))).length ≤ 6 * L + 10 := by
    by_cases hle : x.1 ≤ x.2.1
    · simp only [hle, decide_true, ↓reduceIte, sumBitEnc, List.length_cons]; omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hOutMid
  dsimp only [tmOddPrimorialStep, TM2Spec.weaken]
  have hIn : (nat3Enc x).length ≤ 2 * L + 4 := by simp only [nat3Enc_length]; omega
  by_cases hle : x.1 ≤ x.2.1
  · simp only [hle, ↓reduceIte]
    refine le_trans (cond_space_bound _ _ _ x hTestLe (sBranch := 80 * L + 120) (by
      have hdec : decide (x.1 ≤ x.2.1) = true := decide_eq_true hle
      simp only [hdec, ↓reduceIte]; exact hDone)) ?_
    omega
  · simp only [hle, ↓reduceIte]
    refine le_trans (cond_space_bound _ _ _ x hTestLe (sBranch := Ms + 123000 * L + 123000) (by
      have hdec : decide (x.1 ≤ x.2.1) = false := decide_eq_false hle
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hCondLim)) ?_
    omega

private noncomputable def oddPrimorialLoopTBound
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x0 : ℕ × (ℕ × ℕ)) : ℕ :=
  if x0.2 = (1, 3) then
    let L := (natEnc x0.1).length + 1
    let y := oddPrimorialStop x0.1
    (y + 1) * (600 * mulTimeBound M (2 * (natEnc x0.1).length + 4) +
      1100000000000000 * ((Nat.sqrt (y + 1) + 1) * L ^ 2) + 1100000000000000)
  else
    let W := (natEnc x0.1).length + (natEnc x0.2.1).length +
      (2 * x0.1 + 4) * (natEnc (2 * x0.1 + 3)).length + (natEnc x0.2.2).length + 4
    let S := max x0.2.2 (2 * x0.1 + 3)
    (2 * x0.1 + 3 - x0.2.2 + 1) * (600 * mulTimeBound M (2 * W) +
      45000000000000 * ((Nat.sqrt S + 1) * W ^ 2) + 45000000000000)

private noncomputable def oddPrimorialLoopSBound
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (x0 : ℕ × (ℕ × ℕ)) : ℕ :=
  if x0.2 = (1, 3) then
    let L := (natEnc x0.1).length + 1
    mulTimeBound M (2 * (natEnc x0.1).length + 4) * maxPushCount M.tm +
      700000 * L + 700000
  else
    let W := (natEnc x0.1).length + (natEnc x0.2.1).length +
      (2 * x0.1 + 4) * (natEnc (2 * x0.1 + 3)).length + (natEnc x0.2.2).length + 4
    mulTimeBound M (2 * W) * maxPushCount M.tm + 130000 * W + 130000

private noncomputable def tmOddPrimorialLoop
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc natEnc (fun x => oddPrimorialLoopFn x.1 x.2.1 x.2.2) :=
  tmLoopBounded (fun x => oddPrimorialLoopFn x.1 x.2.1 x.2.2) (tmOddPrimorialStep M)
    (oddPrimorialLoopTBound M) (oddPrimorialLoopSBound M)
    (fun x0 => by
      by_cases hinit : x0.2 = (1, 3)
      · -- Tight Chebyshev-ready branch for `x0 = (B, (1, 3))`!
        set B := x0.1
        set L := (natEnc B).length + 1
        set y := oddPrimorialStop B
        have hLdef : (natEnc B).length + 1 = L := rfl
        have hL1 : 1 ≤ L := by omega
        have hLsq : L ≤ L ^ 2 := by nlinarith
        have hP : L ≤ (Nat.sqrt (y + 1) + 1) * L ^ 2 :=
          le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega))
        have hstopL : (natEnc (y + 1)).length ≤ (natEnc B).length + 3 :=
          natEnc_length_oddPrimorialStop_succ_le B
        have haboveL : (natEnc (oddPrimorialAbove B)).length ≤ 2 * (natEnc B).length + 1 :=
          natEnc_length_oddPrimorialAbove_le B
        have hy2 : 2 ≤ y := two_le_oddPrimorialStop B
        have hy_le : y ≤ 2 * B + 2 := oddPrimorialStop_le_two_mul_add_two B
        let I : ℕ × (ℕ × ℕ) → Prop := fun z =>
          z.1 = B ∧ 3 ≤ z.2.2 ∧ z.2.2 ≤ y + 1 ∧ z.2.1 = PrimeMTM.oddPrimorial (z.2.2 - 1)
        let Φ : ℕ × (ℕ × ℕ) → ℕ := fun z => y + 1 - z.2.2
        have hTbd : oddPrimorialLoopTBound M x0 =
            (y + 1) * (600 * mulTimeBound M (2 * (natEnc B).length + 4) +
              1100000000000000 * ((Nat.sqrt (y + 1) + 1) * L ^ 2) + 1100000000000000) := by
          simp [oddPrimorialLoopTBound, hinit, y, L, B]
        have hSbd : oddPrimorialLoopSBound M x0 =
            mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm +
              700000 * L + 700000 := by
          simp [oddPrimorialLoopSBound, hinit, L, B]
        rw [hTbd, hSbd]
        refine loopTrace_of_measure_le I Φ (fun z => oddPrimorialLoopFn z.1 z.2.1 z.2.2)
          (y + 1)
          (600 * mulTimeBound M (2 * (natEnc B).length + 4) +
            1100000000000000 * ((Nat.sqrt (y + 1) + 1) * L ^ 2) + 1100000000000000)
          (mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm +
            700000 * L + 700000)
          (fun z hz => by
            rcases hz with ⟨hzB, hz3, hzy, hzprod⟩
            have hzpL : (natEnc z.2.2).length ≤ (natEnc B).length + 3 :=
              le_trans (natEnc_length_mono hzy) hstopL
            have hzprodL : (natEnc z.2.1).length ≤ 2 * (natEnc B).length + 1 := by
              rw [hzprod]
              by_cases hdone : z.2.2 = y + 1
              · rw [hdone]; simpa [oddPrimorialAbove] using haboveL
              · have hlt := oddPrimorial_lt_of_lt_stop (B := B) (k := z.2.2 - 1) (by omega) (by omega)
                exact le_trans (natEnc_length_mono hlt.le) (by omega)
            have hzL : (natEnc z.1).length + (natEnc z.2.1).length + (natEnc z.2.2).length + 1 ≤ 5 * L := by
              rw [hzB]; omega
            have hzLsq : ((natEnc z.1).length + (natEnc z.2.1).length + (natEnc z.2.2).length + 1) ^ 2 ≤
                25 * L ^ 2 := by nlinarith
            have hzSq : Nat.sqrt z.2.2 + 1 ≤ Nat.sqrt (y + 1) + 1 := by
              have := Nat.sqrt_le_sqrt hzy; omega
            have hzP : (Nat.sqrt z.2.2 + 1) *
                ((natEnc z.1).length + (natEnc z.2.1).length + (natEnc z.2.2).length + 1) ^ 2 ≤
                25 * ((Nat.sqrt (y + 1) + 1) * L ^ 2) := by
              calc _ ≤ (Nat.sqrt (y + 1) + 1) * (25 * L ^ 2) := Nat.mul_le_mul hzSq hzLsq
                _ = 25 * ((Nat.sqrt (y + 1) + 1) * L ^ 2) := by ring
            have hMt : (if z.1 ≤ z.2.1 then 0 else M.time ((natEnc z.2.1).length + (natEnc z.2.2).length)) ≤
                mulTimeBound M (2 * (natEnc B).length + 4) := by
              split_ifs with hle
              · exact Nat.zero_le _
              · have hlt : z.2.1 < B := by omega
                have hpl : (natEnc z.2.1).length ≤ (natEnc B).length := natEnc_length_mono hlt.le
                exact le_mulTimeBound M (by omega)
            have hMs : (if z.1 ≤ z.2.1 then 0 else
                M.time ((natEnc z.2.1).length + (natEnc z.2.2).length) * maxPushCount M.tm) ≤
                mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm := by
              split_ifs with hle
              · exact Nat.zero_le _
              · have hlt : z.2.1 < B := by omega
                have hpl : (natEnc z.2.1).length ≤ (natEnc B).length := natEnc_length_mono hlt.le
                exact Nat.mul_le_mul_right _ (le_mulTimeBound M (by omega))
            have hstT : (tmOddPrimorialStep M).timeOf z ≤
                256 * mulTimeBound M (2 * (natEnc B).length + 4) +
                  500000000000000 * ((Nat.sqrt (y + 1) + 1) * L ^ 2) + 20000000000000 := by
              have h1 := tmOddPrimorialStep_timeOf_le M z
              have h2 := Nat.mul_le_mul_left 256 hMt
              have h3 := Nat.mul_le_mul_left 20000000000000 hzP
              linarith only [h1, h2, h3]
            have hstS : (tmOddPrimorialStep M).spaceOf z ≤
                mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm +
                  625000 * L + 125000 := by
              have h1 := tmOddPrimorialStep_spaceOf_le M z
              have h2 := Nat.mul_le_mul_left 125000 hzL
              linarith only [h1, hMs, h2]
            have hInL : (nat3Enc z).length ≤ 10 * L + 4 := by
              rw [nat3Enc_length]; omega
            have hOutL : (match oddPrimorialStepFn z with
                | .inl x' => (nat3Enc x').length | .inr b => (natEnc b).length) ≤ 14 * L + 10 := by
              dsimp only [oddPrimorialStepFn]
              by_cases hle : z.1 ≤ z.2.1
              · simp only [hle, decide_true, ↓reduceIte]; omega
              · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hgt : 2 * z.1 + 2 < z.2.2
                · simp only [hgt, decide_true, ↓reduceIte]; omega
                · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hmulL := natEnc_length_mul_le z.2.1 z.2.2
                  have hincL := natEnc_length_succ_le z.2.2
                  by_cases hp : z.2.2.Prime
                  · simp only [hp, decide_true, ↓reduceIte]
                    rw [nat3Enc_length]; dsimp only; omega
                  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
                    rw [nat3Enc_length]; dsimp only; omega
            refine ⟨?_, ?_, ?_⟩
            · cases hs : oddPrimorialStepFn z <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;>
                linarith only [hstT, hInL, hOutL, hP]
            · cases hs : oddPrimorialStepFn z <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;>
                exact max_le (le_trans hstS (by omega)) (max_le (by omega) (by omega))
            · dsimp only [oddPrimorialStepFn]
              by_cases hle : z.1 ≤ z.2.1
              · simp only [hle, decide_true, ↓reduceIte]
                rw [oddPrimorialLoopFn_eq]; simp [hle]
              · have hnotdone : z.2.2 ≠ y + 1 := by
                  intro hEq
                  rw [hEq] at hzprod
                  have : oddPrimorialAbove B = PrimeMTM.oddPrimorial (y + 1 - 1) := by
                    simp [oddPrimorialAbove, y]
                  have hge := le_oddPrimorialAbove B
                  omega
                have hnotgt : ¬ (2 * z.1 + 2 < z.2.2) := by omega
                simp only [hle, hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hstep := oddPrimorial_succ (z.2.2 - 1)
                rw [Nat.sub_add_cancel (by omega)] at hstep
                have hne2 : z.2.2 ≠ 2 := by omega
                by_cases hp : z.2.2.Prime
                · simp only [hp, decide_true, ↓reduceIte]
                  refine ⟨⟨hzB, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_, by dsimp only [Φ]; omega⟩
                  · dsimp only; rw [Nat.add_sub_cancel, hzprod, hstep]; simp [hp, hne2]
                  · conv_rhs => rw [oddPrimorialLoopFn_eq]
                    simp [hle, hnotgt, hp]
                · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨⟨hzB, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_, by dsimp only [Φ]; omega⟩
                  · dsimp only; rw [Nat.add_sub_cancel, hzprod, hstep]; simp [hp]
                  · conv_rhs => rw [oddPrimorialLoopFn_eq]
                    simp [hle, hnotgt, hp])
          x0 ⟨rfl, by rw [hinit], by rw [hinit]; omega, by rw [hinit]; simp [oddPrimorial_two]⟩
          (by dsimp only [Φ]; rw [hinit]; omega)
      · -- Generic terminating branch for arbitrary `x0` with `x0.2 ≠ (1, 3)`.
        set W := (natEnc x0.1).length + (natEnc x0.2.1).length +
          (2 * x0.1 + 4) * (natEnc (2 * x0.1 + 3)).length + (natEnc x0.2.2).length + 4
        set S := max x0.2.2 (2 * x0.1 + 3)
        have hW1 : 1 ≤ W := by omega
        have hWsq : W ≤ W ^ 2 := by nlinarith
        have hP : W ≤ (Nat.sqrt S + 1) * W ^ 2 :=
          le_trans hWsq (Nat.le_mul_of_pos_left _ (by omega))
        let I : ℕ × (ℕ × ℕ) → Prop := fun z =>
          z.1 = x0.1 ∧ x0.2.2 ≤ z.2.2 ∧ z.2.2 ≤ S ∧
          (natEnc z.2.1).length ≤ (natEnc x0.2.1).length +
            (z.2.2 - x0.2.2) * (natEnc (2 * x0.1 + 3)).length
        let Φ : ℕ × (ℕ × ℕ) → ℕ := fun z => 2 * x0.1 + 3 - z.2.2
        simp only [oddPrimorialLoopTBound, oddPrimorialLoopSBound, hinit, ↓reduceIte]
        refine loopTrace_of_measure I Φ (fun z => oddPrimorialLoopFn z.1 z.2.1 z.2.2)
          (600 * mulTimeBound M (2 * W) +
            45000000000000 * ((Nat.sqrt S + 1) * W ^ 2) + 45000000000000)
          (mulTimeBound M (2 * W) * maxPushCount M.tm + 130000 * W + 130000)
          (fun z hz => by
            rcases hz with ⟨hz1, hzlo, hzhi, hzprod⟩
            have hzpL : (natEnc z.2.2).length ≤ (natEnc x0.2.2).length + (natEnc (2 * x0.1 + 3)).length := by
              by_cases hle : x0.2.2 ≤ 2 * x0.1 + 3
              · have : S = 2 * x0.1 + 3 := max_eq_right hle
                rw [this] at hzhi
                exact le_trans (natEnc_length_mono hzhi) (Nat.le_add_left _ _)
              · have : S = x0.2.2 := max_eq_left (by omega)
                rw [this] at hzhi
                exact le_trans (natEnc_length_mono hzhi) (Nat.le_add_right _ _)
            have hdiff : z.2.2 - x0.2.2 ≤ 2 * x0.1 + 3 := by
              by_cases hle : x0.2.2 ≤ 2 * x0.1 + 3
              · have : S = 2 * x0.1 + 3 := max_eq_right hle; omega
              · have : S = x0.2.2 := max_eq_left (by omega); omega
            have hzprodW : (natEnc z.2.1).length ≤
                (natEnc x0.2.1).length + (2 * x0.1 + 3) * (natEnc (2 * x0.1 + 3)).length :=
              le_trans hzprod (Nat.add_le_add_left (Nat.mul_le_mul_right _ hdiff) _)
            have hmul_eq : (2 * x0.1 + 4) * (natEnc (2 * x0.1 + 3)).length =
                (2 * x0.1 + 3) * (natEnc (2 * x0.1 + 3)).length + (natEnc (2 * x0.1 + 3)).length := by
              ring
            have hzL : (natEnc z.1).length + (natEnc z.2.1).length + (natEnc z.2.2).length + 1 ≤ W := by
              rw [hz1]; omega
            have hzLsq : ((natEnc z.1).length + (natEnc z.2.1).length + (natEnc z.2.2).length + 1) ^ 2 ≤
                W ^ 2 := by nlinarith
            have hzSq : Nat.sqrt z.2.2 + 1 ≤ Nat.sqrt S + 1 := by
              have := Nat.sqrt_le_sqrt hzhi; omega
            have hzP : (Nat.sqrt z.2.2 + 1) *
                ((natEnc z.1).length + (natEnc z.2.1).length + (natEnc z.2.2).length + 1) ^ 2 ≤
                (Nat.sqrt S + 1) * W ^ 2 := Nat.mul_le_mul hzSq hzLsq
            have hMt : (if z.1 ≤ z.2.1 then 0 else M.time ((natEnc z.2.1).length + (natEnc z.2.2).length)) ≤
                mulTimeBound M (2 * W) := by
              split_ifs
              · exact Nat.zero_le _
              · exact le_mulTimeBound M (by omega)
            have hMs : (if z.1 ≤ z.2.1 then 0 else
                M.time ((natEnc z.2.1).length + (natEnc z.2.2).length) * maxPushCount M.tm) ≤
                mulTimeBound M (2 * W) * maxPushCount M.tm := by
              split_ifs
              · exact Nat.zero_le _
              · exact Nat.mul_le_mul_right _ (le_mulTimeBound M (by omega))
            have hstT : (tmOddPrimorialStep M).timeOf z ≤
                256 * mulTimeBound M (2 * W) +
                  20000000000000 * ((Nat.sqrt S + 1) * W ^ 2) + 20000000000000 := by
              have h1 := tmOddPrimorialStep_timeOf_le M z
              have h2 := Nat.mul_le_mul_left 256 hMt
              have h3 := Nat.mul_le_mul_left 20000000000000 hzP
              linarith only [h1, h2, h3]
            have hstS : (tmOddPrimorialStep M).spaceOf z ≤
                mulTimeBound M (2 * W) * maxPushCount M.tm + 125000 * W + 125000 := by
              have h1 := tmOddPrimorialStep_spaceOf_le M z
              have h2 := Nat.mul_le_mul_left 125000 hzL
              linarith only [h1, hMs, h2]
            have hInL : (nat3Enc z).length ≤ 2 * W + 4 := by
              rw [nat3Enc_length]; omega
            have hOutL : (match oddPrimorialStepFn z with
                | .inl x' => (nat3Enc x').length | .inr b => (natEnc b).length) ≤ 4 * W + 10 := by
              dsimp only [oddPrimorialStepFn]
              by_cases hle : z.1 ≤ z.2.1
              · simp only [hle, decide_true, ↓reduceIte]; omega
              · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hgt : 2 * z.1 + 2 < z.2.2
                · simp only [hgt, decide_true, ↓reduceIte]; omega
                · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hmulL := natEnc_length_mul_le z.2.1 z.2.2
                  have hincL := natEnc_length_succ_le z.2.2
                  by_cases hp : z.2.2.Prime
                  · simp only [hp, decide_true, ↓reduceIte]
                    rw [nat3Enc_length]; dsimp only; omega
                  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
                    rw [nat3Enc_length]; dsimp only; omega
            refine ⟨?_, ?_, ?_⟩
            · cases hs : oddPrimorialStepFn z <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;>
                linarith only [hstT, hInL, hOutL, hP]
            · cases hs : oddPrimorialStepFn z <;> rw [hs] at hOutL <;> dsimp only at hOutL ⊢ <;>
                exact max_le (le_trans hstS (by omega)) (max_le (by omega) (by omega))
            · dsimp only [oddPrimorialStepFn]
              by_cases hle : z.1 ≤ z.2.1
              · simp only [hle, decide_true, ↓reduceIte]
                rw [oddPrimorialLoopFn_eq]; simp [hle]
              · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hgt : 2 * z.1 + 2 < z.2.2
                · simp only [hgt, decide_true, ↓reduceIte]
                  rw [oddPrimorialLoopFn_eq]; simp [hle, hgt]
                · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hnext_le_S : z.2.2 + 1 ≤ S := by
                    have : z.2.2 + 1 ≤ 2 * x0.1 + 3 := by omega
                    exact le_trans this (le_max_right _ _)
                  have hnext_diff : (z.2.2 + 1 - x0.2.2) * (natEnc (2 * x0.1 + 3)).length =
                      (z.2.2 - x0.2.2) * (natEnc (2 * x0.1 + 3)).length + (natEnc (2 * x0.1 + 3)).length := by
                    have : z.2.2 + 1 - x0.2.2 = (z.2.2 - x0.2.2) + 1 := by omega
                    rw [this, Nat.add_mul, Nat.one_mul]
                  have hzp_le_lim : (natEnc z.2.2).length ≤ (natEnc (2 * x0.1 + 3)).length :=
                    natEnc_length_mono (by omega)
                  by_cases hp : z.2.2.Prime
                  · simp only [hp, decide_true, ↓reduceIte]
                    have hmulL := natEnc_length_mul_le z.2.1 z.2.2
                    refine ⟨⟨hz1, by dsimp only; omega, hnext_le_S, ?_⟩, ?_, by dsimp only [Φ]; omega⟩
                    · dsimp only; omega
                    · conv_rhs => rw [oddPrimorialLoopFn_eq]; simp [hle, hgt, hp]
                  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨⟨hz1, by dsimp only; omega, hnext_le_S, ?_⟩, ?_, by dsimp only [Φ]; omega⟩
                    · dsimp only; omega
                    · conv_rhs => rw [oddPrimorialLoopFn_eq]; simp [hle, hgt, hp])
          x0 ⟨rfl, le_rfl, le_max_left _ _, by simp⟩)

/-- Deterministic `TM2Spec` machine computing `B ↦ oddPrimorialAbove B` (the smallest odd
squarefree smooth primorial `≥ B`) using `tmIsPrimeTrial` and `tmNatMul M`. -/
noncomputable def tmOddPrimorialAbove
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec natEnc natEnc oddPrimorialAbove :=
  let mInit := TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc nat2Enc (1, 3))
  let mFull := TM2Spec.comp mInit (tmOddPrimorialLoop M)
  mFull.weaken oddPrimorialLoopFn_eq_above mFull.timeOf mFull.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmOddPrimorialAbove_timeOf_le_stop
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (B : ℕ) :
    (tmOddPrimorialAbove M).timeOf B ≤
      1400 * ((oddPrimorialStop B + 1) * mulTimeBound M (2 * (natEnc B).length + 4)) +
        5000000000000000 * ((oddPrimorialStop B + 1) *
          ((Nat.sqrt (oddPrimorialStop B + 1) + 1) * ((natEnc B).length + 1) ^ 2)) +
        5000000000000000 := by
  set L := (natEnc B).length + 1
  set y := oddPrimorialStop B
  set Mt := mulTimeBound M (2 * (natEnc B).length + 4)
  set Q := (Nat.sqrt (y + 1) + 1) * L ^ 2
  have hLdef : (natEnc B).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hQ1 : 1 ≤ Q := le_trans hL1 (le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega)))
  have hL_le_yQ : L ≤ (y + 1) * Q :=
    le_trans (le_trans hLsq (Nat.le_mul_of_pos_left _ (by omega)))
      (Nat.le_mul_of_pos_left Q (by omega))
  have haboveL := natEnc_length_oddPrimorialAbove_le B
  have h13L : (nat2Enc (1, 3)).length = 6 := by
    rw [nat2Enc_length]; simp [natEnc_length_one, natEnc_length_three]
  have hInit : (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc nat2Enc (1, 3))).timeOf B ≤
      30 * L + 80 := by
    have hp := pair_time_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc nat2Enc (1, 3)) B le_rfl le_rfl
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, h13L] at hp; omega
  have hLoop : (tmOddPrimorialLoop M).timeOf (B, (1, 3)) ≤
      640 * ((y + 1) * Mt) + 2300000000000000 * ((y + 1) * Q) + 1000 := by
    dsimp only [tmOddPrimorialLoop]
    rw [tmLoopBounded_timeOf]
    have hT : oddPrimorialLoopTBound M (B, (1, 3)) =
        (y + 1) * (600 * Mt + 1100000000000000 * Q + 1100000000000000) := by
      simp [oddPrimorialLoopTBound, y, Mt, Q, L]
    rw [hT, oddPrimorialLoopFn_eq_above]
    have hmul : (y + 1) * (600 * Mt + 1100000000000000 * Q + 1100000000000000) ≤
        600 * ((y + 1) * Mt) + 2200000000000000 * ((y + 1) * Q) := by
      have hsub : 600 * Mt + 1100000000000000 * Q + 1100000000000000 ≤
          600 * Mt + 2200000000000000 * Q := by omega
      calc _ ≤ (y + 1) * (600 * Mt + 2200000000000000 * Q) := Nat.mul_le_mul_left _ hsub
        _ = 600 * ((y + 1) * Mt) + 2200000000000000 * ((y + 1) * Q) := by ring
    simp only [nat3Enc_length, natEnc_length_one, natEnc_length_three]
    have hMt0 : 0 ≤ (y + 1) * Mt := Nat.zero_le _
    linarith only [hmul, haboveL, hLdef, hL_le_yQ, hMt0]
  dsimp only [tmOddPrimorialAbove, TM2Spec.weaken]
  have hc := comp_time_bound _ (tmOddPrimorialLoop M) B hInit hLoop
  rw [oddPrimorialLoopFn_eq_above] at hc
  simp only [nat3Enc_length, natEnc_length_one, natEnc_length_three] at hc
  change _ ≤ 1400 * ((y + 1) * Mt) + 5000000000000000 * ((y + 1) * Q) + 5000000000000000
  have hMt0 : 0 ≤ (y + 1) * Mt := Nat.zero_le _
  linarith only [hc, haboveL, hLdef, hL_le_yQ, hMt0]

/-- Chebyshev-certified polynomial time bound in `|B|` for `tmOddPrimorialAbove M`. -/
theorem tmOddPrimorialAbove_timeOf_le :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
      (B : ℕ),
      (tmOddPrimorialAbove M).timeOf B ≤
        C * ((natEnc B).length + 1) *
          (mulTimeBound M (2 * (natEnc B).length + 4) + ((natEnc B).length + 1) ^ 3) + C := by
  obtain ⟨K, hK1, hK⟩ := oddPrimorialStop_smooth
  refine ⟨5000000000000000 * (2 * K + 2) ^ 2 + 5000000000000000, by omega, fun M B => ?_⟩
  set L := (natEnc B).length + 1
  set y := oddPrimorialStop B
  set Mt := mulTimeBound M (2 * (natEnc B).length + 4)
  have hL1 : 1 ≤ L := by omega
  have hyK : y ≤ K * L := hK B
  have hy_le : y + 1 ≤ (2 * K + 2) * L := by
    have h2 : K * L + 1 ≤ (2 * K + 2) * L := by nlinarith
    omega
  have hsq_le : Nat.sqrt (y + 1) + 1 ≤ (2 * K + 2) * L := by
    have h1 : Nat.sqrt (y + 1) ≤ y + 1 := Nat.sqrt_le_self (y + 1)
    have h3 : K * L + 2 ≤ (2 * K + 2) * L := by nlinarith
    omega
  have hbase : (tmOddPrimorialAbove M).timeOf B ≤
      1400 * ((y + 1) * Mt) +
        5000000000000000 * ((y + 1) * ((Nat.sqrt (y + 1) + 1) * L ^ 2)) + 5000000000000000 :=
    tmOddPrimorialAbove_timeOf_le_stop M B
  have ht1 : (y + 1) * Mt ≤ (2 * K + 2) * (L * Mt) := by
    calc (y + 1) * Mt ≤ ((2 * K + 2) * L) * Mt := Nat.mul_le_mul_right Mt hy_le
      _ = (2 * K + 2) * (L * Mt) := by ring
  have ht2 : (y + 1) * ((Nat.sqrt (y + 1) + 1) * L ^ 2) ≤ (2 * K + 2) ^ 2 * (L * L ^ 3) := by
    calc (y + 1) * ((Nat.sqrt (y + 1) + 1) * L ^ 2)
        ≤ ((2 * K + 2) * L) * (((2 * K + 2) * L) * L ^ 2) :=
          Nat.mul_le_mul hy_le (Nat.mul_le_mul_right _ hsq_le)
      _ = (2 * K + 2) ^ 2 * (L * L ^ 3) := by ring
  have hKle : 1400 * (2 * K + 2) ≤ 5000000000000000 * (2 * K + 2) ^ 2 + 5000000000000000 := by
    have : 2 * K + 2 ≤ (2 * K + 2) ^ 2 := by nlinarith
    omega
  set C := 5000000000000000 * (2 * K + 2) ^ 2 + 5000000000000000
  have h1 : 1400 * ((y + 1) * Mt) ≤ C * (L * Mt) :=
    le_trans (Nat.mul_le_mul_left 1400 ht1) (by
      calc 1400 * ((2 * K + 2) * (L * Mt)) = (1400 * (2 * K + 2)) * (L * Mt) := by ring
        _ ≤ C * (L * Mt) := Nat.mul_le_mul_right _ hKle)
  have h2 : 5000000000000000 * ((y + 1) * ((Nat.sqrt (y + 1) + 1) * L ^ 2)) ≤ C * (L * L ^ 3) :=
    le_trans (Nat.mul_le_mul_left 5000000000000000 ht2) (by
      have hCge : 5000000000000000 * (2 * K + 2) ^ 2 ≤ C := by dsimp only [C]; omega
      calc 5000000000000000 * ((2 * K + 2) ^ 2 * (L * L ^ 3))
          = (5000000000000000 * (2 * K + 2) ^ 2) * (L * L ^ 3) := by ring
        _ ≤ C * (L * L ^ 3) := Nat.mul_le_mul_right _ hCge)
  have h3 : 5000000000000000 ≤ C := by dsimp only [C]; omega
  have hDist : C * L * (Mt + L ^ 3) = C * (L * Mt) + C * (L * L ^ 3) := by ring
  change (tmOddPrimorialAbove M).timeOf B ≤ C * L * (Mt + L ^ 3) + C
  rw [hDist]
  linarith only [hbase, h1, h2, h3]

lemma tmOddPrimorialAbove_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (B : ℕ) :
    (tmOddPrimorialAbove M).spaceOf B ≤
      mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm +
        710000 * ((natEnc B).length + 1) + 710000 := by
  set L := (natEnc B).length + 1
  set Ms := mulTimeBound M (2 * (natEnc B).length + 4) * maxPushCount M.tm
  have hLdef : (natEnc B).length + 1 = L := rfl
  have haboveL := natEnc_length_oddPrimorialAbove_le B
  have h13L : (nat2Enc (1, 3)).length = 6 := by
    rw [nat2Enc_length]; simp [natEnc_length_one, natEnc_length_three]
  have hInit : (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc nat2Enc (1, 3))).spaceOf B ≤
      20 * L + 40 := by
    have hp := pair_space_bound (TM2Spec.id natEnc) (TM2Spec.const natEnc nat2Enc (1, 3)) B le_rfl le_rfl
    simp only [tm2Spec_id_spaceOf, tm2Spec_const_spaceOf, h13L] at hp; omega
  have hLoop : (tmOddPrimorialLoop M).spaceOf (B, (1, 3)) ≤ Ms + 705000 * L + 705000 := by
    dsimp only [tmOddPrimorialLoop]
    rw [tmLoopBounded_spaceOf]
    have hS : oddPrimorialLoopSBound M (B, (1, 3)) = Ms + 700000 * L + 700000 := by
      simp [oddPrimorialLoopSBound, Ms, L]
    rw [hS, oddPrimorialLoopFn_eq_above]
    simp only [nat3Enc_length, natEnc_length_one, natEnc_length_three]
    omega
  dsimp only [tmOddPrimorialAbove, TM2Spec.weaken]
  have hc := comp_space_bound _ (tmOddPrimorialLoop M) B hInit hLoop
  rw [oddPrimorialLoopFn_eq_above] at hc
  simp only [nat3Enc_length, natEnc_length_one, natEnc_length_three] at hc
  omega

/-- Deterministic triple smooth odd-primorial modulus builder `(B₁, (B₂, B₃)) ↦ (W₁, (W₂, W₃))`
for the moduli of `lem:moduli`, yielding odd squarefree smooth moduli with `W₁ ∣ W₂ ∣ W₃` whenever
`B₁ ≤ B₂ ≤ B₃`. -/
noncomputable def tmBuildSmoothModuli
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc nat3Enc
      (fun B => (oddPrimorialAbove B.1, (oddPrimorialAbove B.2.1, oddPrimorialAbove B.2.2))) :=
  TM2Spec.pair
    (TM2Spec.comp tmProj3_1 (tmOddPrimorialAbove M))
    (TM2Spec.pair
      (TM2Spec.comp tmProj3_2 (tmOddPrimorialAbove M))
      (TM2Spec.comp tmProj3_3 (tmOddPrimorialAbove M)))

theorem tmBuildSmoothModuli_spec (B₁ B₂ B₃ : ℕ) (h12 : B₁ ≤ B₂) (h23 : B₂ ≤ B₃) :
    let W₁ := oddPrimorialAbove B₁
    let W₂ := oddPrimorialAbove B₂
    let W₃ := oddPrimorialAbove B₃
    Odd W₁ ∧ Odd W₂ ∧ Odd W₃ ∧
    Squarefree W₁ ∧ Squarefree W₂ ∧ Squarefree W₃ ∧
    B₁ ≤ W₁ ∧ B₂ ≤ W₂ ∧ B₃ ≤ W₃ ∧
    W₁ ∣ W₂ ∧ W₂ ∣ W₃ :=
  ⟨oddPrimorialAbove_odd B₁, oddPrimorialAbove_odd B₂, oddPrimorialAbove_odd B₃,
   oddPrimorialAbove_squarefree B₁, oddPrimorialAbove_squarefree B₂, oddPrimorialAbove_squarefree B₃,
   le_oddPrimorialAbove B₁, le_oddPrimorialAbove B₂, le_oddPrimorialAbove B₃,
   oddPrimorialAbove_dvd_of_le h12, oddPrimorialAbove_dvd_of_le h23⟩

theorem tmBuildSmoothModuli_timeOf_le :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
      (B : ℕ × (ℕ × ℕ)),
      let L := (natEnc B.1).length + (natEnc B.2.1).length + (natEnc B.2.2).length + 1
      (tmBuildSmoothModuli M).timeOf B ≤
        C * L * (mulTimeBound M (2 * L + 4) + L ^ 3) + C := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := tmOddPrimorialAbove_timeOf_le
  refine ⟨64 * C₀ + 10000, by omega, fun M B => ?_⟩
  set L := (natEnc B.1).length + (natEnc B.2.1).length + (natEnc B.2.2).length + 1
  set Mt := mulTimeBound M (2 * L + 4)
  have hLdef : (natEnc B.1).length + (natEnc B.2.1).length + (natEnc B.2.2).length + 1 = L := rfl
  have hL1 : 1 ≤ L := by omega
  have hL_le_L4 : L ≤ L * (Mt + L ^ 3) := by
    have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
    exact Nat.le_mul_of_pos_right L (by omega)
  have hW1 := natEnc_length_oddPrimorialAbove_le B.1
  have hW2 := natEnc_length_oddPrimorialAbove_le B.2.1
  have hW3 := natEnc_length_oddPrimorialAbove_le B.2.2
  have hSub : ∀ b : ℕ, (natEnc b).length + 1 ≤ L →
      (tmOddPrimorialAbove M).timeOf b ≤ C₀ * (L * (Mt + L ^ 3)) + C₀ := by
    intro b hb
    have h1 := hC₀ M b
    have hMb : mulTimeBound M (2 * (natEnc b).length + 4) ≤ Mt :=
      mulTimeBound_mono M (by omega)
    have hcub : ((natEnc b).length + 1) ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hb 3
    have hprod : ((natEnc b).length + 1) *
        (mulTimeBound M (2 * (natEnc b).length + 4) + ((natEnc b).length + 1) ^ 3) ≤
        L * (Mt + L ^ 3) := Nat.mul_le_mul hb (Nat.add_le_add hMb hcub)
    have hmul := Nat.mul_le_mul_left C₀ hprod
    have hEq : C₀ * ((natEnc b).length + 1) *
        (mulTimeBound M (2 * (natEnc b).length + 4) + ((natEnc b).length + 1) ^ 3) =
        C₀ * (((natEnc b).length + 1) *
          (mulTimeBound M (2 * (natEnc b).length + 4) + ((natEnc b).length + 1) ^ 3)) := by ring
    rw [hEq] at h1
    linarith only [h1, hmul]
  have h1 := comp_time_bound tmProj3_1 (tmOddPrimorialAbove M) B
    (tmProj3_1_timeOf_le B) (hSub B.1 (by omega))
  have h2 := comp_time_bound tmProj3_2 (tmOddPrimorialAbove M) B
    (tmProj3_2_timeOf_le B) (hSub B.2.1 (by omega))
  have h3 := comp_time_bound tmProj3_3 (tmOddPrimorialAbove M) B
    (tmProj3_3_timeOf_le B) (hSub B.2.2 (by omega))
  have hp23 := pair_time_bound _ _ B h2 h3
  have hp123 := pair_time_bound _ _ B h1 hp23
  simp only [nat3Enc_length, nat2Enc_length] at hp123
  have hL_le_C : L ≤ C₀ * (L * (Mt + L ^ 3)) :=
    le_trans hL_le_L4 (Nat.le_mul_of_pos_left _ (by omega))
  have hEq : (64 * C₀ + 10000) * L * (Mt + L ^ 3) =
      64 * (C₀ * (L * (Mt + L ^ 3))) + 10000 * (L * (Mt + L ^ 3)) := by ring
  dsimp only [tmBuildSmoothModuli]
  rw [hEq]
  linarith only [hp123, hW1, hW2, hW3, hLdef, hL_le_L4, hL_le_C]

lemma tmBuildSmoothModuli_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B : ℕ × (ℕ × ℕ)) :
    let L := (natEnc B.1).length + (natEnc B.2.1).length + (natEnc B.2.2).length + 1
    (tmBuildSmoothModuli M).spaceOf B ≤
      3 * (mulTimeBound M (2 * L + 4) * maxPushCount M.tm) + 2200000 * L + 2200000 := by
  set L := (natEnc B.1).length + (natEnc B.2.1).length + (natEnc B.2.2).length + 1
  set Ms := mulTimeBound M (2 * L + 4) * maxPushCount M.tm
  have hLdef : (natEnc B.1).length + (natEnc B.2.1).length + (natEnc B.2.2).length + 1 = L := rfl
  have hW1 := natEnc_length_oddPrimorialAbove_le B.1
  have hW2 := natEnc_length_oddPrimorialAbove_le B.2.1
  have hW3 := natEnc_length_oddPrimorialAbove_le B.2.2
  have hSub : ∀ b : ℕ, (natEnc b).length + 1 ≤ L →
      (tmOddPrimorialAbove M).spaceOf b ≤ Ms + 710000 * L + 710000 := by
    intro b hb
    have h1 := tmOddPrimorialAbove_spaceOf_le M b
    have hMb : mulTimeBound M (2 * (natEnc b).length + 4) * maxPushCount M.tm ≤ Ms :=
      Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
    have h2 := Nat.mul_le_mul_left 710000 hb
    linarith only [h1, hMb, h2]
  have h1 := comp_space_bound tmProj3_1 (tmOddPrimorialAbove M) B
    (tmProj3_1_spaceOf_le B) (hSub B.1 (by omega))
  have h2 := comp_space_bound tmProj3_2 (tmOddPrimorialAbove M) B
    (tmProj3_2_spaceOf_le B) (hSub B.2.1 (by omega))
  have h3 := comp_space_bound tmProj3_3 (tmOddPrimorialAbove M) B
    (tmProj3_3_spaceOf_le B) (hSub B.2.2 (by omega))
  have hp23 := pair_space_bound _ _ B h2 h3
  have hp123 := pair_space_bound _ _ B h1 hp23
  simp only [nat3Enc_length, nat2Enc_length] at hp123
  dsimp only [tmBuildSmoothModuli]
  change _ ≤ 3 * Ms + 2200000 * L + 2200000
  linarith only [hp123, hW1, hW2, hW3, hLdef]

end PrimeFinTM2.TM2.TapeSubroutines
