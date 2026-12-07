import PrimeFinTM2.TapeSubroutines.BinaryArithmetic
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve
import PrimeFinTM2.TapeSubroutines.MergeSort

/-!
# Linear-Time List and Kronecker Packing Primitives

Linear-time `StackProg` primitives on bit-encoded lists, shared by the prime-counting and the
convolution modules:

1. list reversal, append and zip: `tmListReverse`, `tmListAppend`, `tmListZip`;
2. a streaming scan of a list with a state: `tmListScanStream`, with its pure specification
   `listScanRev` / `listScanFwd` and the cost functions `listScanTime` / `listScanSpace`;
3. unary conversion `tmNatToUnits` and the singleton list `tmSingleton`;
4. Kronecker packing of a list of naturals into one integer and back: `kroneckerPack`,
   `kroneckerUnpack`, `tmKroneckerPack`, `tmKroneckerUnpack`.

The declarations live in the namespace `PrimeFinTM2.TM2.PrimeCounting`, where their first users are.
-/

open Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines
open Finset BigOperators

namespace PrimeFinTM2.TM2.PrimeCounting

/-! ## Section 1: Combinator Cost Helpers & Linear-Time List / Kronecker Primitives -/

section CoreListKronecker

abbrev MulSpec :=
  TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)

abbrev mulSpace (M : MulSpec) (k : ℕ) : ℕ :=
  mulTimeBound M k * maxPushCount M.tm

abbrev unitEnc : Unit → List Bool := fun _ => []

abbrev intBitEnc : ℤ → List Bool :=
  fun z => pairBitEnc boolBitEnc natEnc (decide (z < 0), z.natAbs)

lemma mulSpace_mono (M : MulSpec) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    mulSpace M k₁ ≤ mulSpace M k₂ :=
  Nat.mul_le_mul_right _ (mulTimeBound_mono M h)

lemma le_mulSpace (M : MulSpec) {n k : ℕ} (h : n ≤ k) :
    M.time n * maxPushCount M.tm ≤ mulSpace M k :=
  Nat.mul_le_mul_right _ (le_mulTimeBound M h)

lemma nat2Enc_length (p : ℕ × ℕ) :
    (nat2Enc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
  pairBitEnc_length natEnc natEnc p

lemma nat3Enc_length (p : ℕ × (ℕ × ℕ)) :
    (nat3Enc p).length =
      2 * (natEnc p.1).length + 2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 4 := by
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]; omega

lemma nat4Enc_length (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (nat4Enc p).length =
      4 * (natEnc p.1.1).length + 2 * (natEnc p.1.2).length +
        2 * (natEnc p.2.1).length + (natEnc p.2.2).length + 8 := by
  simp only [nat4Enc, nat2Enc, pairBitEnc_length]; omega

lemma intBitEnc_length (z : ℤ) :
    (intBitEnc z).length = (natEnc z.natAbs).length + 4 := by
  simp only [intBitEnc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega

lemma natEnc_length_succ_le (n : ℕ) :
    (natEnc (n + 1)).length ≤ (natEnc n).length + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [natEnc_length_zero, natEnc_length_one]
  · have hpos : 0 < (natEnc n).length := natEnc_length_pos_iff.mpr hn
    have hadd := natEnc_length_add_le n 1
    rw [natEnc_length_one] at hadd; omega

lemma listBitEnc_cons_length {α : Type} (ea : α → List Bool) (x : α) (xs : List α) :
    (listBitEnc ea (x :: xs)).length = 2 * (ea x).length + 2 + (listBitEnc ea xs).length := by
  simp only [listBitEnc_length, List.map_cons, List.sum_cons]

lemma listBitEnc_reverse_length {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs.reverse).length = (listBitEnc ea xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, listBitEnc_append, List.length_append, ih, listBitEnc_cons_length]
    simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

lemma listBitEnc_length_le_mul {α : Type} (ea : α → List Bool) {xs : List α} {W : ℕ}
    (hW : ∀ x ∈ xs, (ea x).length ≤ W) :
    (listBitEnc ea xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x xs ih =>
    rw [listBitEnc_cons_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hW x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hW y (List.mem_cons_of_mem x hy))
    omega

/-! ### Flat Combinator Cost Lemmas (No Nested `max` Trees) -/

lemma comp_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf (f a) ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 18 * l := by
  rw [tm2Spec_comp_timeOf]; omega

lemma comp_s_flat {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α)
    {s₁ s₂ l s : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf (f a) ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g (f a))).length + 1 ≤ l)
    (hs1 : s₁ + 2 * l ≤ s) (hs2 : s₂ + 2 * l ≤ s) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ s := by
  rw [tm2Spec_comp_spaceOf]
  have hmax : max (M₁.spaceOf a) (max (M₂.spaceOf (f a))
      (max (ea a).length (max (eb (f a)).length (ec (g (f a))).length))) ≤ max s₁ (max s₂ l) :=
    max_le (le_trans h₁ (le_max_left _ _))
      (max_le (le_trans h₂ (le_trans (le_max_left _ _) (le_max_right _ _)))
        (le_trans (max_le (by omega) (max_le (by omega) (by omega)))
          (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hadd : max s₁ (max s₂ l) + 1 + (ea a).length + (ec (g (f a))).length ≤ s := by
    have hle : max s₁ (max s₂ l) + l ≤ s := by
      have : max s₁ (max s₂ l) ≤ s - l :=
        max_le (by omega) (max_le (by omega) (by omega))
      omega
    omega
  omega

lemma pair_t {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {t₁ t₂ l : ℕ} (h₁ : M₁.timeOf a ≤ t₁) (h₂ : M₂.timeOf a ≤ t₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ 2 * t₁ + 2 * t₂ + 22 * l := by
  rw [tm2Spec_pair_timeOf]; omega

lemma pair_s_flat {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α)
    {s₁ s₂ l s : ℕ} (h₁ : M₁.spaceOf a ≤ s₁) (h₂ : M₂.spaceOf a ≤ s₂)
    (hl : (ea a).length + (eb (f a)).length + (ec (g a)).length + 1 ≤ l)
    (hs1 : s₁ + 4 * l ≤ s) (hs2 : s₂ + 4 * l ≤ s) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ s := by
  have hraw := tm2Spec_pair_spaceOf_le M₁ M₂ a
  have hmax : max (M₁.spaceOf a) (M₂.spaceOf a) ≤ max s₁ s₂ := max_le_max h₁ h₂
  -- Actually tm2Spec_pair_spaceOf uses max; let's use exact tm2Spec_pair_spaceOf!
  rw [tm2Spec_pair_spaceOf]
  have h1 : (ea a).length + (eb (f a)).length + 1 ≤ l := by omega
  have h2 : M₁.spaceOf a + (ea a).length + 2 * (eb (f a)).length + (ec (g a)).length + 3 ≤ s := by omega
  have h3 : M₂.spaceOf a + 2 * (ea a).length + 2 * (eb (f a)).length + (ec (g a)).length + 3 ≤ s := by omega
  have h4 : 3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 ≤ s := by omega
  omega

lemma cond_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {t0 t1 l : ℕ} (h0 : M_test.timeOf a ≤ t0)
    (h1 : (if p a then M_t.timeOf a else M_f.timeOf a) ≤ t1)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ 2 * t0 + 2 * t1 + 20 * l := by
  rw [tm2Spec_cond_timeOf]; omega

lemma cond_s_flat {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α)
    {s0 sb l s : ℕ} (h0 : M_test.spaceOf a ≤ s0)
    (hb : (if p a then M_t.spaceOf a else M_f.spaceOf a) ≤ sb)
    (hl : (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ l)
    (hs0 : s0 + 3 * l ≤ s) (hsb : sb + 3 * l ≤ s) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ s := by
  rw [tm2Spec_cond_spaceOf]
  have h1 : M_test.spaceOf a + 2 * (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ s := by omega
  have h2 : (if p a then M_t.spaceOf a else M_f.spaceOf a) +
      (ea a).length + (eb (if p a then f a else g a)).length + 1 ≤ s := by omega
  have h3 : 2 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 ≤ s := by omega
  omega

/-! ### 1.1 `tmListReverse` ($O(L)$ time and space) -/

private inductive RevK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype RevK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def revΓ : RevK → Type := fun _ => Bool
private abbrev Revσ := Option Bool × Bool × Bool × Bool

private def revLens : ScanLens Revσ where
  getOpt v := v.1
  getFlag v := v.2.1
  getTag v := v.2.2.1
  setAll v o f t := (o, f, t, v.2.2.2)
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private lemma rev_storeWorkSpace (st : Store revΓ Revσ) :
    storeWorkSpace RevK.kIn RevK.kOut st = (st.stk RevK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : RevK => k ≠ RevK.kIn ∧ k ≠ RevK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]

/-- Linear-time, linear-space list reversal on `listBitEnc ea`. -/
noncomputable def tmListReverse {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) List.reverse := by
  let peekAct : Action revΓ Revσ :=
    .peek RevK.kIn (fun v o => (v.1, v.2.1, v.2.2.1, o.isSome)) .done
  let bodyProg : Prog Unit revΓ Revσ :=
    .seq (copyDoubleBlockProg RevK.kIn RevK.kTmp revLens)
    (.seq (transferMapStackProg RevK.kTmp RevK.kOut _root_.id revLens.toSlot)
          (.act peekAct))
  let prog : Prog Unit revΓ Revσ :=
    .seq (.act peekAct) (.loop (fun v => v.2.2.2) bodyProg)
  refine TM2Spec.of_stackProg (K := RevK) (Γ := revΓ) (σ := Revσ) (P := Unit)
    (listBitEnc ea) (listBitEnc ea) List.reverse .kIn .kOut (none, false, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩)
    (fun xs => 8 * (listBitEnc ea xs).length + 4) 0 (fun xs => (listBitEnc ea xs).length)
    (fun xs => ?_)
  set S : ℕ := (listBitEnc ea xs).length
  have hloop : ∀ (rem acc : List α),
      (listBitEnc ea rem).length ≤ S →
      RunsWithin RevK.kIn RevK.kOut (fun _ => prog) (.loop (fun v => v.2.2.2) bodyProg)
        ⟨(none, false, false, !rem.isEmpty), fun k => match k with
          | .kIn => listBitEnc ea rem | .kTmp => [] | .kOut => listBitEnc ea acc⟩
        (8 * (listBitEnc ea rem).length + 1) 0 S
        ⟨(none, false, false, false), fun k => match k with
          | .kIn => [] | .kTmp => [] | .kOut => listBitEnc ea (rem.reverse ++ acc)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc _
      have hr := RunsWithin.loop_false (k₀ := RevK.kIn) (k₁ := RevK.kOut) (body := fun _ => prog)
        (f := fun v : Revσ => v.2.2.2) (p := bodyProg)
        (s := ⟨(none, false, false, false), fun k => match k with
          | .kIn => [] | .kTmp => [] | .kOut => listBitEnc ea acc⟩) rfl
      simpa [listBitEnc, rev_storeWorkSpace] using hr.mono (by omega) le_rfl (by rw [rev_storeWorkSpace]; simp)
    | cons x rem' ih =>
      intro acc hremS
      let l := ea x
      let blk := doubleBits l ++ [true, false]
      have hblk_len : blk.length = 2 * l.length + 2 := by simp [blk, doubleBits_length]
      have hrem_len : (listBitEnc ea (x :: rem')).length = blk.length + (listBitEnc ea rem').length := by
        simp [listBitEnc, blk, List.append_assoc]; dsimp only [l]; omega
      let st0 : Store revΓ Revσ :=
        ⟨(none, false, false, true), fun k => match k with
          | .kIn => blk ++ listBitEnc ea rem' | .kTmp => [] | .kOut => listBitEnc ea acc⟩
      let st1 : Store revΓ Revσ :=
        ⟨(none, false, false, true), fun k => match k with
          | .kIn => listBitEnc ea rem' | .kTmp => blk.reverse | .kOut => listBitEnc ea acc⟩
      let st2 : Store revΓ Revσ :=
        ⟨(none, false, false, true), fun k => match k with
          | .kIn => listBitEnc ea rem' | .kTmp => [] | .kOut => blk ++ listBitEnc ea acc⟩
      let st3 : Store revΓ Revσ :=
        ⟨(none, false, false, !rem'.isEmpty), fun k => match k with
          | .kIn => listBitEnc ea rem' | .kTmp => [] | .kOut => blk ++ listBitEnc ea acc⟩
      have r1 : RunsWithin RevK.kIn RevK.kOut (fun _ => prog)
          (copyDoubleBlockProg RevK.kIn RevK.kTmp revLens) st0 (2 * l.length + 4) 0 S st1 := by
        have hr := copyDoubleBlockProg_spec (k₀ := RevK.kIn) (k₁ := RevK.kOut) (body := fun _ => prog)
          RevK.kIn RevK.kTmp (by decide) revLens st0 l (listBitEnc ea rem') (by simp [st0, blk, List.append_assoc])
        have hws0 : storeWorkSpace RevK.kIn RevK.kOut st0 = 0 := by rw [rev_storeWorkSpace]; rfl
        have hcond : ¬ ((RevK.kIn ≠ RevK.kIn ∧ RevK.kIn ≠ RevK.kOut) ∨
            RevK.kTmp = RevK.kIn ∨ RevK.kTmp = RevK.kOut) := by decide
        simp only [hcond, ↓reduceIte, hws0, zero_add] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st0, blk, Function.update]
      have r2 : RunsWithin RevK.kIn RevK.kOut (fun _ => prog)
          (transferMapStackProg RevK.kTmp RevK.kOut _root_.id revLens.toSlot) st1
          (2 * blk.length + 2) 0 S st2 := by
        have hr := transferMapStackProg_spec (k₀ := RevK.kIn) (k₁ := RevK.kOut) (body := fun _ => prog)
          RevK.kTmp RevK.kOut (by decide) _root_.id revLens.toSlot st1
        have hws1 : storeWorkSpace RevK.kIn RevK.kOut st1 = blk.length := by
          rw [rev_storeWorkSpace]; simp [st1]
        have hlen1 : (st1.stk RevK.kTmp).length = blk.length := by simp [st1]
        simp only [or_true, ↓reduceIte, add_zero, hws1, hlen1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, Function.update]
      have hpeek : peekAct.run st2 = st3 := by
        have hhead : (listBitEnc ea rem').head?.isSome = !rem'.isEmpty := by
          cases rem' with
          | nil => rfl
          | cons y ys =>
            have hne : listBitEnc ea (y :: ys) ≠ [] := by simp [listBitEnc]
            cases h : listBitEnc ea (y :: ys) with
            | nil => exact absurd h hne
            | cons b bs => rfl
        simp [peekAct, Action.run, st2, st3, hhead]
      have r3 : RunsWithin RevK.kIn RevK.kOut (fun _ => prog) (.act peekAct) st2 1 0 S st3 := by
        rw [← hpeek]
        exact RunsWithin.act_le peekAct st2 (by rw [rev_storeWorkSpace]; simp [st2])
          (by rw [hpeek, rev_storeWorkSpace]; simp [st3])
      have rRest := ih (x :: acc) (by omega)
      have hst3_eq : st3 = ⟨(none, false, false, !rem'.isEmpty), fun k => match k with
          | .kIn => listBitEnc ea rem' | .kTmp => [] | .kOut => listBitEnc ea (x :: acc)⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [blk, listBitEnc, l, List.append_assoc]
      rw [← hst3_eq] at rRest
      have happ : rem'.reverse ++ x :: acc = (x :: rem').reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      have rBody := r1.seq (r2.seq r3)
      have rLoop := RunsWithin.loop_true (f := fun v : Revσ => v.2.2.2) rfl rBody rRest
      have hst0_eq : st0 = ⟨(none, false, false, !(x :: rem').isEmpty), fun k => match k with
          | .kIn => listBitEnc ea (x :: rem') | .kTmp => [] | .kOut => listBitEnc ea acc⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [blk, listBitEnc, l, List.append_assoc]
      rw [hst0_eq] at rLoop
      exact rLoop.mono (by omega) (by simp) (by simp)
  let s0 : Store revΓ Revσ :=
    ⟨(none, false, false, false), fun k => match k with
      | .kIn => listBitEnc ea xs | .kTmp => [] | .kOut => []⟩
  let s1 : Store revΓ Revσ :=
    ⟨(none, false, false, !xs.isEmpty), fun k => match k with
      | .kIn => listBitEnc ea xs | .kTmp => [] | .kOut => []⟩
  have hs0 : initStore RevK.kIn (none, false, false, false) ((listBitEnc ea xs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hpeek0 : peekAct.run s0 = s1 := by
    have hhead : (listBitEnc ea xs).head?.isSome = !xs.isEmpty := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hne : listBitEnc ea (y :: ys) ≠ [] := by simp [listBitEnc]
        cases h : listBitEnc ea (y :: ys) with
        | nil => exact absurd h hne
        | cons b bs => rfl
    simp [peekAct, Action.run, s0, s1, hhead]
  have r0 : RunsWithin RevK.kIn RevK.kOut (fun _ => prog) (.act peekAct) s0 1 0 S s1 := by
    rw [← hpeek0]
    exact RunsWithin.act_le peekAct s0 (by rw [rev_storeWorkSpace]; simp [s0])
      (by rw [hpeek0, rev_storeWorkSpace]; simp [s1])
  have rL := hloop xs [] le_rfl
  rw [List.append_nil] at rL
  have hsEnd : (⟨(none, false, false, false), fun k => match k with
      | .kIn => [] | .kTmp => [] | .kOut => listBitEnc ea xs.reverse⟩ : Store revΓ Revσ) =
      haltStore RevK.kOut (none, false, false, false) ((listBitEnc ea xs.reverse).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  rw [hs0, ← hsEnd]
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

lemma tmListReverse_timeOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListReverse ea).timeOf xs ≤ 8 * (listBitEnc ea xs).length + 6 := le_rfl

lemma tmListReverse_spaceOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListReverse ea).spaceOf xs ≤ 3 * (listBitEnc ea xs).length + 1 := by
  change (listBitEnc ea xs).length + 0 + 1 + (listBitEnc ea xs).length +
    (listBitEnc ea xs.reverse).length ≤ _
  rw [listBitEnc_reverse_length]; omega

/-! ### 1.2 `tmListAppend` ($O(L)$ time and space) -/

private inductive AppK | kIn | kTmp | kAux | kOut deriving DecidableEq
private instance : Fintype AppK where
  elems := {.kIn, .kTmp, .kAux, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def appΓ : AppK → Type := fun _ => Bool
private abbrev Appσ := Option Bool × Bool × Bool

private def appLens : ScanLens Appσ where
  getOpt v := v.1
  getFlag v := v.2.1
  getTag v := v.2.2
  setAll _ o f t := (o, f, t)
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private lemma app_storeWorkSpace (st : Store appΓ Appσ) :
    storeWorkSpace AppK.kIn AppK.kOut st = (st.stk AppK.kTmp).length + (st.stk AppK.kAux).length := by
  have hfilt : (Finset.univ.filter (fun k : AppK => k ≠ AppK.kIn ∧ k ≠ AppK.kOut)) = {.kTmp, .kAux} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hfilt, Finset.sum_pair (by decide)]

/-- Linear-time, linear-space list concatenation `(xs, ys) ↦ xs ++ ys` on `listBitEnc ea`. -/
noncomputable def tmListAppend {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea) (fun p => p.1 ++ p.2) := by
  let prog : Prog Unit appΓ Appσ :=
    .seq (decodeDoubleBlockProg AppK.kIn AppK.kTmp true appLens)
    (.seq (transferMapStackProg AppK.kIn AppK.kAux _root_.id appLens.toSlot)
    (.seq (transferMapStackProg AppK.kAux AppK.kOut _root_.id appLens.toSlot)
          (transferMapStackProg AppK.kTmp AppK.kOut _root_.id appLens.toSlot)))
  refine TM2Spec.of_stackProg (K := AppK) (Γ := appΓ) (σ := Appσ) (P := Unit)
    (pairBitEnc (listBitEnc ea) (listBitEnc ea)) (listBitEnc ea) (fun p => p.1 ++ p.2)
    .kIn .kOut (none, false, false) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun p => 4 * (listBitEnc ea p.1).length + 4 * (listBitEnc ea p.2).length + 10)
    0 (fun p => (listBitEnc ea p.1).length + (listBitEnc ea p.2).length)
    (fun p => ?_)
  set l1 := listBitEnc ea p.1
  set l2 := listBitEnc ea p.2
  set S := l1.length + l2.length
  let s0 : Store appΓ Appσ := ⟨(none, false, false), fun k => match k with
    | .kIn => doubleBits l1 ++ [true, false] ++ l2 | _ => []⟩
  let s1 : Store appΓ Appσ := ⟨(none, false, false), fun k => match k with
    | .kIn => l2 | .kTmp => l1.reverse | _ => []⟩
  let s2 : Store appΓ Appσ := ⟨(none, false, false), fun k => match k with
    | .kTmp => l1.reverse | .kAux => l2.reverse | _ => []⟩
  let s3 : Store appΓ Appσ := ⟨(none, false, false), fun k => match k with
    | .kTmp => l1.reverse | .kOut => l2 | _ => []⟩
  let s4 : Store appΓ Appσ := ⟨(none, false, false), fun k => match k with
    | .kOut => l1 ++ l2 | _ => []⟩
  have hs0 : initStore AppK.kIn (none, false, false) ((pairBitEnc (listBitEnc ea) (listBitEnc ea) p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, l1, l2]
  have hs4 : s4 = haltStore AppK.kOut (none, false, false) ((listBitEnc ea (p.1 ++ p.2)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [listBitEnc_append, l1, l2]
  have r1 : RunsWithin AppK.kIn AppK.kOut (fun _ => prog)
      (decodeDoubleBlockProg AppK.kIn AppK.kTmp true appLens) s0 (2 * l1.length + 4) 0 S s1 := by
    have hr := decodeDoubleBlockProg_spec (k₀ := AppK.kIn) (k₁ := AppK.kOut) (body := fun _ => prog)
      AppK.kIn AppK.kTmp true (by decide) appLens s0 l1 l2 rfl
    have hws0 : storeWorkSpace AppK.kIn AppK.kOut s0 = 0 := by rw [app_storeWorkSpace]; simp [s0]
    have hcond : ¬ ((AppK.kIn ≠ AppK.kIn ∧ AppK.kIn ≠ AppK.kOut) ∨
        AppK.kTmp = AppK.kIn ∨ AppK.kTmp = AppK.kOut ∨ !true) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  have r2 : RunsWithin AppK.kIn AppK.kOut (fun _ => prog)
      (transferMapStackProg AppK.kIn AppK.kAux _root_.id appLens.toSlot) s1 (2 * l2.length + 2) 0 S s2 := by
    have hr := transferMapStackProg_spec (k₀ := AppK.kIn) (k₁ := AppK.kOut) (body := fun _ => prog)
      AppK.kIn AppK.kAux (by decide) _root_.id appLens.toSlot s1
    have hws1 : storeWorkSpace AppK.kIn AppK.kOut s1 = l1.length := by rw [app_storeWorkSpace]; simp [s1]
    have hlen1 : (s1.stk AppK.kIn).length = l2.length := rfl
    have hcond : ¬ ((AppK.kIn ≠ AppK.kIn ∧ AppK.kIn ≠ AppK.kOut) ∨
        AppK.kAux = AppK.kIn ∨ AppK.kAux = AppK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws1, hlen1] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, Function.update]
  have r3 : RunsWithin AppK.kIn AppK.kOut (fun _ => prog)
      (transferMapStackProg AppK.kAux AppK.kOut _root_.id appLens.toSlot) s2 (2 * l2.length + 2) 0 S s3 := by
    have hr := transferMapStackProg_spec (k₀ := AppK.kIn) (k₁ := AppK.kOut) (body := fun _ => prog)
      AppK.kAux AppK.kOut (by decide) _root_.id appLens.toSlot s2
    have hws2 : storeWorkSpace AppK.kIn AppK.kOut s2 = l1.length + l2.length := by
      rw [app_storeWorkSpace]; simp [s2]
    have hlen2 : (s2.stk AppK.kAux).length = l2.length := by simp [s2]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  have r4 : RunsWithin AppK.kIn AppK.kOut (fun _ => prog)
      (transferMapStackProg AppK.kTmp AppK.kOut _root_.id appLens.toSlot) s3 (2 * l1.length + 2) 0 S s4 := by
    have hr := transferMapStackProg_spec (k₀ := AppK.kIn) (k₁ := AppK.kOut) (body := fun _ => prog)
      AppK.kTmp AppK.kOut (by decide) _root_.id appLens.toSlot s3
    have hws3 : storeWorkSpace AppK.kIn AppK.kOut s3 = l1.length := by
      rw [app_storeWorkSpace]; simp [s3]
    have hlen3 : (s3.stk AppK.kTmp).length = l1.length := by simp [s3]
    simp only [or_true, ↓reduceIte, add_zero, hws3, hlen3] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, Function.update]
  rw [hs0, ← hs4]
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega) (by simp) (by simp)

lemma tmListAppend_timeOf_le {α : Type} (ea : α → List Bool) (p : List α × List α) :
    (tmListAppend ea).timeOf p ≤
      4 * (listBitEnc ea p.1).length + 4 * (listBitEnc ea p.2).length + 12 := le_rfl

lemma tmListAppend_spaceOf_le {α : Type} (ea : α → List Bool) (p : List α × List α) :
    (tmListAppend ea).spaceOf p ≤
      4 * (listBitEnc ea p.1).length + 3 * (listBitEnc ea p.2).length + 3 := by
  change (listBitEnc ea p.1).length + (listBitEnc ea p.2).length + 0 + 1 +
    (pairBitEnc (listBitEnc ea) (listBitEnc ea) p).length + (listBitEnc ea (p.1 ++ p.2)).length ≤ _
  rw [pairBitEnc_length, listBitEnc_append, List.length_append]; omega

/-! ### 1.3 `tmListZip` ($O(L)$ time and space) -/

private inductive ZipK | kIn | kA | kB | kPair | kTmp | kOut deriving DecidableEq
private instance : Fintype ZipK where
  elems := {.kIn, .kA, .kB, .kPair, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def zipΓ : ZipK → Type := fun _ => Bool
private abbrev Zipσ := Option Bool × Bool × Bool × Bool

private def zipLens : ScanLens Zipσ where
  getOpt v := v.1
  getFlag v := v.2.1
  getTag v := v.2.2.1
  setAll v o f t := (o, f, t, v.2.2.2)
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private lemma zip_storeWorkSpace (st : Store zipΓ Zipσ) :
    storeWorkSpace ZipK.kIn ZipK.kOut st =
      (st.stk ZipK.kA).length + (st.stk ZipK.kB).length +
        (st.stk ZipK.kPair).length + (st.stk ZipK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : ZipK => k ≠ ZipK.kIn ∧ k ≠ ZipK.kOut)) =
      {.kA, .kB, .kPair, .kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  omega

/-- Double-push a reversed list `l.reverse` from `src` onto `dst`, producing `doubleBits l ++ dst₀`. -/
private def doublePushFromRevProg {K P σ : Type} (src dst : K) (sl : Slot σ Bool) :
    Prog P (fun _ : K => Bool) σ :=
  let stepAct : Action (fun _ : K => Bool) σ :=
    .push dst (fun v => (sl.get v).getD false)
      (.push dst (fun _ => false)
        (.pop src sl.set .done))
  .seq (.act (.pop src sl.set .done))
       (.loop (fun v => (sl.get v).isSome) (.act stepAct))

private lemma doublePushFromRevProg_noPush {K P σ : Type} (src dst k : K) (hne : dst ≠ k)
    (sl : Slot σ Bool) :
    (doublePushFromRevProg (P := P) src dst sl).noPush k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

private lemma doublePushFromRevProg_noPop {K P σ : Type} (src dst k : K) (hne : src ≠ k)
    (sl : Slot σ Bool) :
    (doublePushFromRevProg (P := P) src dst sl).noPop k :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

private lemma doublePushFromRevProg_spec {K P σ : Type} [DecidableEq K] [Fintype K]
    {k₀ k₁ : K} {body : P → Prog P (fun _ : K => Bool) σ}
    (src dst : K) (hne : src ≠ dst) (sl : Slot σ Bool)
    (s : Store (fun _ : K => Bool) σ) (l : List Bool) (hsrc : s.stk src = l.reverse) :
    RunsWithin k₀ k₁ body (doublePushFromRevProg src dst sl) s
      (2 * l.length + 2) 0
      (storeWorkSpace k₀ k₁ s +
        if dst = k₀ ∨ dst = k₁ then 0
        else if src ≠ k₀ ∧ src ≠ k₁ then l.length else 2 * l.length)
      ⟨sl.set s.var none,
        Function.update (Function.update s.stk src []) dst (doubleBits l ++ s.stk dst)⟩ := by
  set extra : ℕ :=
    if dst = k₀ ∨ dst = k₁ then 0
    else if src ≠ k₀ ∧ src ≠ k₁ then l.length else 2 * l.length
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bd : ∀ (v : σ) (rem moved : List Bool),
      rem.length ≤ l.length → moved.length + 2 * rem.length ≤ 2 * l.length →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src rem) dst (moved ++ s.stk dst)⟩ ≤ S := by
    intro v rem moved hrem hsum
    have hsrclen : (s.stk src).length = l.length := by rw [hsrc, List.length_reverse]
    let s1 : Store (fun _ : K => Bool) σ := ⟨v, Function.update s.stk src rem⟩
    have hs1_dst : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
      storeWorkSpace_update_of_le s v src rem (by omega)
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hw2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ =
          storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 v _
        · exact storeWorkSpace_update_k1 s1 v _
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ ≤ S
      rw [hw2]; omega
    · push Not at hdst_io
      have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2
        (moved ++ s.stk dst)
      rw [hs1_dst, List.length_append] at hw2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hw1' := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2 rem
        have hex : extra = l.length := by
          dsimp only [extra]
          have hc : ¬ (dst = k₀ ∨ dst = k₁) := by tauto
          simp [hc, hsrc_w]
        dsimp only [s1, S] at hw1' hw2 ⊢
        omega
      · have hex : extra = 2 * l.length := by
          dsimp only [extra]
          have hc1 : ¬ (dst = k₀ ∨ dst = k₁) := by tauto
          simp [hc1, hsrc_w]
        dsimp only [s1, S] at hw1 hw2 ⊢
        omega
  let stepAct : Action (fun _ : K => Bool) σ :=
    .push dst (fun v => (sl.get v).getD false)
      (.push dst (fun _ => false)
        (.pop src sl.set .done))
  have hdouble_append : ∀ u v : List Bool, doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
    intro u v; induction u with
    | nil => rfl
    | cons x xs ihu => simp [doubleBits, ihu]
  have hloop : ∀ (revRem acc : List Bool),
      revRem.length ≤ l.length → acc.length + 2 * revRem.length ≤ 2 * l.length →
      RunsWithin k₀ k₁ body (.loop (fun v => (sl.get v).isSome) (.act stepAct))
        ⟨sl.set s.var revRem.head?,
          Function.update (Function.update s.stk src revRem.tail) dst (acc ++ s.stk dst)⟩
        (2 * revRem.length + 1) 0 S
        ⟨sl.set s.var none,
          Function.update (Function.update s.stk src []) dst (doubleBits revRem.reverse ++ acc ++ s.stk dst)⟩ := by
    intro revRem
    induction revRem with
    | nil =>
      intro acc hrem hsum
      let st : Store (fun _ : K => Bool) σ :=
        ⟨sl.set s.var none, Function.update (Function.update s.stk src []) dst (acc ++ s.stk dst)⟩
      have hw : storeWorkSpace k₀ k₁ st ≤ S := hws_bd _ [] acc hrem hsum
      simpa [doubleBits, st] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
          (f := fun v : σ => (sl.get v).isSome) (p := .act stepAct) (s := st)
          (by simp [st, sl.get_set])).mono (by omega) le_rfl hw
    | cons b bs ih =>
      intro acc hrem hsum
      let st0 : Store (fun _ : K => Bool) σ :=
        ⟨sl.set s.var (some b), Function.update (Function.update s.stk src bs) dst (acc ++ s.stk dst)⟩
      let st1 : Store (fun _ : K => Bool) σ :=
        ⟨sl.set s.var bs.head?,
          Function.update (Function.update s.stk src bs.tail) dst ((false :: b :: acc) ++ s.stk dst)⟩
      have hrun : stepAct.run st0 = st1 := by
        dsimp only [stepAct, Action.run, st0, st1]
        rw [sl.get_set, Option.getD_some]
        simp only [Function.update_self, Function.update_of_ne hne, sl.set_set]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hw0 : storeWorkSpace k₀ k₁ st0 ≤ S :=
        hws_bd _ bs acc (by simp at hrem; omega) (by simp at hsum; omega)
      have hw1 : storeWorkSpace k₀ k₁ st1 ≤ S :=
        hws_bd _ bs.tail (false :: b :: acc)
          (by have : bs.tail.length ≤ bs.length := by cases bs <;> simp
              simp at hrem; omega)
          (by have : bs.tail.length ≤ bs.length := by cases bs <;> simp
              simp at hsum ⊢; omega)
      have rStep : RunsWithin k₀ k₁ body (.act stepAct) st0 1 0 S st1 := by
        rw [← hrun]; exact RunsWithin.act_le stepAct st0 hw0 (by rw [hrun]; exact hw1)
      have rRest := ih (false :: b :: acc) (by simp at hrem; omega) (by simp at hsum ⊢; omega)
      have happ : doubleBits bs.reverse ++ (false :: b :: acc) =
          doubleBits (b :: bs).reverse ++ acc := by
        rw [List.reverse_cons, hdouble_append]
        simp [doubleBits, List.append_assoc]
      rw [happ] at rRest
      have hflag : (sl.get st0.var).isSome = true := by simp [st0, sl.get_set]
      simpa [st0] using (RunsWithin.loop_true hflag rStep rRest).mono (by simp; omega) (by simp) (by simp)
  let sPop : Store (fun _ : K => Bool) σ :=
    ⟨sl.set s.var l.reverse.head?,
      Function.update (Function.update s.stk src l.reverse.tail) dst ([] ++ s.stk dst)⟩
  have hpop : (Action.pop (Γ := fun _ : K => Bool) (σ := σ) src sl.set .done).run s = sPop := by
    dsimp only [Action.run, sPop]
    rw [hsrc]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst j; simp [Function.update, Ne.symm hne]
    · by_cases hjs : j = src
      · subst j; simp [Function.update, hne]
      · simp [Function.update, hjd, hjs]
  have hwPop : storeWorkSpace k₀ k₁ sPop ≤ S :=
    hws_bd _ l.reverse.tail []
      (by have : l.reverse.tail.length ≤ l.reverse.length := by cases l.reverse <;> simp
          rw [List.length_reverse] at this; omega)
      (by have : l.reverse.tail.length ≤ l.reverse.length := by cases l.reverse <;> simp
          rw [List.length_reverse] at this; simp only [List.length_nil]; omega)
  have r0 : RunsWithin k₀ k₁ body (.act (.pop src sl.set .done)) s 1 0 S sPop := by
    rw [← hpop]; exact RunsWithin.act_le _ s (by omega) (by rw [hpop]; exact hwPop)
  have r1 := hloop l.reverse [] (by simp) (by simp)
  rw [List.reverse_reverse, List.length_reverse] at r1
  have rAll := r0.seq r1
  refine runsWithin_congr_end (rAll.mono (by omega) (by simp) (by simp)) ?_
  simp

/-- Linear-time reversed list zip `(xs, ys) ↦ (xs.zip ys).reverse`. -/
private noncomputable def tmListZipRev {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc eb))
      (listBitEnc (pairBitEnc ea eb)) (fun p => (p.1.zip p.2).reverse) := by
  let peekBothAct : Action zipΓ Zipσ :=
    .peek ZipK.kA (fun v o => (o, v.2.1, v.2.2.1, o.isSome))
      (.peek ZipK.kB (fun v o => (none, v.2.1, v.2.2.1, v.2.2.2 && o.isSome)) .done)
  let pushSepPairAct : Action zipΓ Zipσ :=
    .push ZipK.kPair (fun _ => false) (.push ZipK.kPair (fun _ => true) .done)
  let pushSepOutAct : Action zipΓ Zipσ :=
    .push ZipK.kOut (fun _ => false) (.push ZipK.kOut (fun _ => true) .done)
  let bodyProg : Prog Unit zipΓ Zipσ :=
    .seq (decodeDoubleBlockProg ZipK.kB ZipK.kTmp true zipLens)
    (.seq (transferMapStackProg ZipK.kTmp ZipK.kPair _root_.id zipLens.toSlot)
    (.seq (.act pushSepPairAct)
    (.seq (decodeDoubleBlockProg ZipK.kA ZipK.kTmp true zipLens)
    (.seq (doublePushFromRevProg ZipK.kTmp ZipK.kPair zipLens.toSlot)
    (.seq (doublePushRevProg ZipK.kPair ZipK.kTmp zipLens.toSlot)
    (.seq (.act pushSepOutAct)
    (.seq (transferMapStackProg ZipK.kTmp ZipK.kOut _root_.id zipLens.toSlot)
          (.act peekBothAct))))))))
  let prog : Prog Unit zipΓ Zipσ :=
    .seq (decodeDoubleBlockProg ZipK.kIn ZipK.kTmp true zipLens)
    (.seq (transferMapStackProg ZipK.kTmp ZipK.kA _root_.id zipLens.toSlot)
    (.seq (transferMapStackProg ZipK.kIn ZipK.kTmp _root_.id zipLens.toSlot)
    (.seq (transferMapStackProg ZipK.kTmp ZipK.kB _root_.id zipLens.toSlot)
    (.seq (.act peekBothAct)
    (.seq (.loop (fun v => v.2.2.2) bodyProg)
    (.seq (clearStackProg ZipK.kA zipLens.toSlot)
          (clearStackProg ZipK.kB zipLens.toSlot)))))))
  refine TM2Spec.of_stackProg (K := ZipK) (Γ := zipΓ) (σ := Zipσ) (P := Unit)
    (pairBitEnc (listBitEnc ea) (listBitEnc eb)) (listBitEnc (pairBitEnc ea eb))
    (fun p => (p.1.zip p.2).reverse) .kIn .kOut (none, false, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
        ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
        ⟨doublePushFromRevProg_noPush _ _ _ (by decide) _,
        ⟨doublePushRevProg_noPush _ _ _ (by decide) _,
        ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPush _ _ _,
       clearStackProg_noPush _ _ _⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨trivial,
        ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
        ⟨doublePushFromRevProg_noPop _ _ _ (by decide) _,
        ⟨doublePushRevProg_noPop _ _ _ (by decide) _,
        ⟨trivial,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPop _ _ (by decide) _,
       clearStackProg_noPop _ _ (by decide) _⟩⟩⟩⟩⟩⟩⟩)
    (fun p => 20 * (listBitEnc ea p.1).length + 20 * (listBitEnc eb p.2).length + 40)
    0
    (fun p => 4 * (listBitEnc ea p.1).length + 4 * (listBitEnc eb p.2).length + 12)
    (fun p => ?_)
  set la := listBitEnc ea p.1
  set lb := listBitEnc eb p.2
  set S := 4 * la.length + 4 * lb.length + 12
  have hhead_list : ∀ {γ : Type} (eg : γ → List Bool) (zs : List γ),
      (listBitEnc eg zs).head?.isSome = !zs.isEmpty := by
    intro γ eg zs; cases zs with
    | nil => rfl
    | cons z zs' =>
      have hne : listBitEnc eg (z :: zs') ≠ [] := by simp [listBitEnc]
      cases h : listBitEnc eg (z :: zs') with
      | nil => exact absurd h hne
      | cons b bs => rfl
  have hloop : ∀ (xs : List α) (ys : List β) (acc : List (α × β)),
      (listBitEnc ea xs).length ≤ la.length →
      (listBitEnc eb ys).length ≤ lb.length →
      ∃ remA remB : List Bool,
        remA.length ≤ (listBitEnc ea xs).length ∧
        remB.length ≤ (listBitEnc eb ys).length ∧
        RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog) (.loop (fun v => v.2.2.2) bodyProg)
          ⟨(none, false, false, !xs.isEmpty && !ys.isEmpty), fun k => match k with
            | .kA => listBitEnc ea xs | .kB => listBitEnc eb ys
            | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
          (12 * (listBitEnc ea xs).length + 12 * (listBitEnc eb ys).length + 4) 0 S
          ⟨(none, false, false, false), fun k => match k with
            | .kA => remA | .kB => remB
            | .kOut => listBitEnc (pairBitEnc ea eb) ((xs.zip ys).reverse ++ acc) | _ => []⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro ys acc _ hyS
      refine ⟨[], listBitEnc eb ys, le_rfl, le_rfl, ?_⟩
      let st0 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
        | .kA => [] | .kB => listBitEnc eb ys
        | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
      have hws0 : storeWorkSpace ZipK.kIn ZipK.kOut st0 ≤ S := by
        rw [zip_storeWorkSpace]; simp [st0]; omega
      have hst0 : st0 = ⟨(none, false, false, !([] : List α).isEmpty && !ys.isEmpty), fun k => match k with
        | .kA => listBitEnc ea [] | .kB => listBitEnc eb ys
        | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext k; cases k <;> simp [listBitEnc]
      rw [← hst0]
      simpa [st0] using (RunsWithin.loop_false (k₀ := ZipK.kIn) (k₁ := ZipK.kOut)
        (body := fun _ => prog) (f := fun v : Zipσ => v.2.2.2) (p := bodyProg) (s := st0) rfl).mono
        (by omega) le_rfl hws0
    | cons x xs' ih =>
      intro ys acc hxS hyS
      cases ys with
      | nil =>
        refine ⟨listBitEnc ea (x :: xs'), [], le_rfl, le_rfl, ?_⟩
        let st0 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
          | .kA => listBitEnc ea (x :: xs') | .kB => []
          | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        have hws0 : storeWorkSpace ZipK.kIn ZipK.kOut st0 ≤ S := by
          rw [zip_storeWorkSpace]; simp [st0]; omega
        have hst0 : st0 = ⟨(none, false, false, !(x :: xs').isEmpty && !([] : List β).isEmpty), fun k => match k with
          | .kA => listBitEnc ea (x :: xs') | .kB => listBitEnc eb []
          | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
          funext k; cases k <;> simp [listBitEnc]
        rw [← hst0]
        simpa [st0] using (RunsWithin.loop_false (k₀ := ZipK.kIn) (k₁ := ZipK.kOut)
          (body := fun _ => prog) (f := fun v : Zipσ => v.2.2.2) (p := bodyProg) (s := st0) rfl).mono
          (by omega) le_rfl hws0
      | cons y ys' =>
        set ax := ea x
        set by_ := eb y
        set pb := pairBitEnc ea eb (x, y)
        have hpb_len : pb.length = 2 * ax.length + 2 + by_.length := pairBitEnc_length ea eb (x, y)
        have hxlen : (listBitEnc ea (x :: xs')).length = 2 * ax.length + 2 + (listBitEnc ea xs').length :=
          listBitEnc_cons_length ea x xs'
        have hylen : (listBitEnc eb (y :: ys')).length = 2 * by_.length + 2 + (listBitEnc eb ys').length :=
          listBitEnc_cons_length eb y ys'
        let st0 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea (x :: xs') | .kB => listBitEnc eb (y :: ys')
          | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st1 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea (x :: xs') | .kB => listBitEnc eb ys'
          | .kTmp => by_.reverse | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st2 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea (x :: xs') | .kB => listBitEnc eb ys'
          | .kPair => by_ | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st3 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea (x :: xs') | .kB => listBitEnc eb ys'
          | .kPair => [true, false] ++ by_ | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st4 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea xs' | .kB => listBitEnc eb ys'
          | .kPair => [true, false] ++ by_ | .kTmp => ax.reverse
          | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st5 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea xs' | .kB => listBitEnc eb ys'
          | .kPair => pb | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st6 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea xs' | .kB => listBitEnc eb ys'
          | .kTmp => (doubleBits pb).reverse | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st7 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea xs' | .kB => listBitEnc eb ys'
          | .kTmp => (doubleBits pb).reverse
          | .kOut => [true, false] ++ listBitEnc (pairBitEnc ea eb) acc | _ => []⟩
        let st8 : Store zipΓ Zipσ := ⟨(none, false, false, true), fun k => match k with
          | .kA => listBitEnc ea xs' | .kB => listBitEnc eb ys'
          | .kOut => listBitEnc (pairBitEnc ea eb) ((x, y) :: acc) | _ => []⟩
        let st9 : Store zipΓ Zipσ := ⟨(none, false, false, !xs'.isEmpty && !ys'.isEmpty), fun k => match k with
          | .kA => listBitEnc ea xs' | .kB => listBitEnc eb ys'
          | .kOut => listBitEnc (pairBitEnc ea eb) ((x, y) :: acc) | _ => []⟩
        have r1 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
            (decodeDoubleBlockProg ZipK.kB ZipK.kTmp true zipLens) st0 (2 * by_.length + 4) 0 S st1 := by
          have hr := decodeDoubleBlockProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
            ZipK.kB ZipK.kTmp true (by decide) zipLens st0 by_ (listBitEnc eb ys') rfl
          have hws : storeWorkSpace ZipK.kIn ZipK.kOut st0 ≤ S := by rw [zip_storeWorkSpace]; simp [st0]; omega
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st0, Function.update]
        have r2 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
            (transferMapStackProg ZipK.kTmp ZipK.kPair _root_.id zipLens.toSlot) st1
            (2 * by_.length + 2) 0 S st2 := by
          have hr := transferMapStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
            ZipK.kTmp ZipK.kPair (by decide) _root_.id zipLens.toSlot st1
          have hws : storeWorkSpace ZipK.kIn ZipK.kOut st1 ≤ S := by rw [zip_storeWorkSpace]; simp [st1]; omega
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
          refine runsWithin_congr_end (hr.mono (by simp [st1]) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st1, Function.update]
        have hsepP : pushSepPairAct.run st2 = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st2, Function.update]
        have r3 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog) (.act pushSepPairAct) st2 1 0 S st3 := by
          rw [← hsepP]
          exact RunsWithin.act_le _ st2 (by rw [zip_storeWorkSpace]; simp [st2]; omega)
            (by rw [hsepP, zip_storeWorkSpace]; simp [st3]; omega)
        have r4 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
            (decodeDoubleBlockProg ZipK.kA ZipK.kTmp true zipLens) st3 (2 * ax.length + 4) 0 S st4 := by
          have hr := decodeDoubleBlockProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
            ZipK.kA ZipK.kTmp true (by decide) zipLens st3 ax (listBitEnc ea xs') rfl
          have hws : storeWorkSpace ZipK.kIn ZipK.kOut st3 ≤ S := by rw [zip_storeWorkSpace]; simp [st3]; omega
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st3, Function.update]
        have r5 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
            (doublePushFromRevProg ZipK.kTmp ZipK.kPair zipLens.toSlot) st4 (2 * ax.length + 2) 0 S st5 := by
          have hr := doublePushFromRevProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
            ZipK.kTmp ZipK.kPair (by decide) zipLens.toSlot st4 ax rfl
          have hws : storeWorkSpace ZipK.kIn ZipK.kOut st4 + ax.length ≤ S := by
            rw [zip_storeWorkSpace]; simp [st4]; omega
          have hcond : ¬ (ZipK.kPair = ZipK.kIn ∨ ZipK.kPair = ZipK.kOut) := by decide
          have hcond2 : ZipK.kTmp ≠ ZipK.kIn ∧ ZipK.kTmp ≠ ZipK.kOut := by decide
          simp only [hcond, ↓reduceIte] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st4, pb, pairBitEnc, ax, by_, Function.update, List.append_assoc]
        have r6 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
            (doublePushRevProg ZipK.kPair ZipK.kTmp zipLens.toSlot) st5 (2 * pb.length + 2) 0 S st6 := by
          have hr := doublePushRevProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
            ZipK.kPair ZipK.kTmp (by decide) zipLens.toSlot st5
          have hws : storeWorkSpace ZipK.kIn ZipK.kOut st5 + pb.length ≤ S := by
            rw [zip_storeWorkSpace]; simp [st5]; omega
          have hcond : ¬ (ZipK.kTmp = ZipK.kIn ∨ ZipK.kTmp = ZipK.kOut) := by decide
          have hcond2 : ZipK.kPair ≠ ZipK.kIn ∧ ZipK.kPair ≠ ZipK.kOut := by decide
          simp only [hcond, ↓reduceIte] at hr
          refine runsWithin_congr_end (hr.mono (by simp [st5]) le_rfl (by simpa [st5] using hws))
            ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st5, Function.update]
        have hsepO : pushSepOutAct.run st6 = st7 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st6, Function.update]
        have r7 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog) (.act pushSepOutAct) st6 1 0 S st7 := by
          rw [← hsepO]
          exact RunsWithin.act_le _ st6
            (by rw [zip_storeWorkSpace]; simp [st6, doubleBits_length]; omega)
            (by rw [hsepO, zip_storeWorkSpace]; simp [st7, doubleBits_length]; omega)
        have r8 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
            (transferMapStackProg ZipK.kTmp ZipK.kOut _root_.id zipLens.toSlot) st7
            (4 * pb.length + 2) 0 S st8 := by
          have hr := transferMapStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
            ZipK.kTmp ZipK.kOut (by decide) _root_.id zipLens.toSlot st7
          have hws : storeWorkSpace ZipK.kIn ZipK.kOut st7 ≤ S := by
            rw [zip_storeWorkSpace]; simp [st7, doubleBits_length]; omega
          simp only [or_true, ↓reduceIte, add_zero] at hr
          refine runsWithin_congr_end (hr.mono (by simp [st7, doubleBits_length]; omega) le_rfl hws)
            ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st7, pb, listBitEnc, Function.update, List.append_assoc]
        have hpeek : peekBothAct.run st8 = st9 := by
          dsimp only [peekBothAct, Action.run, st8, st9]
          simp only [hhead_list]
        have r9 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog) (.act peekBothAct) st8 1 0 S st9 := by
          rw [← hpeek]
          exact RunsWithin.act_le _ st8
            (by rw [zip_storeWorkSpace]; simp [st8]; omega)
            (by rw [hpeek, zip_storeWorkSpace]; simp [st9]; omega)
        have rBody := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq r9)))))))
        rcases ih ys' ((x, y) :: acc) (by omega) (by omega) with ⟨remA, remB, hrA, hrB, rRest⟩
        refine ⟨remA, remB, by omega, by omega, ?_⟩
        have happ : (xs'.zip ys').reverse ++ (x, y) :: acc = ((x :: xs').zip (y :: ys')).reverse ++ acc := by
          simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        have rLoop := RunsWithin.loop_true (f := fun v : Zipσ => v.2.2.2) rfl rBody rRest
        have hst0_eq : st0 = ⟨(none, false, false, !(x :: xs').isEmpty && !(y :: ys').isEmpty), fun k => match k with
            | .kA => listBitEnc ea (x :: xs') | .kB => listBitEnc eb (y :: ys')
            | .kOut => listBitEnc (pairBitEnc ea eb) acc | _ => []⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
          funext k; cases k <;> simp
        rw [hst0_eq] at rLoop
        exact rLoop.mono (by omega) (by simp) (by simp)
  -- Assemble init + loop + clearA + clearB
  let i0 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kIn => doubleBits la ++ [true, false] ++ lb | _ => []⟩
  let i1 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kIn => lb | .kTmp => la.reverse | _ => []⟩
  let i2 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kIn => lb | .kA => la | _ => []⟩
  let i3 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kA => la | .kTmp => lb.reverse | _ => []⟩
  let i4 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kA => la | .kB => lb | _ => []⟩
  let i5 : Store zipΓ Zipσ := ⟨(none, false, false, !p.1.isEmpty && !p.2.isEmpty), fun k => match k with
    | .kA => la | .kB => lb | _ => []⟩
  have hi0 : initStore ZipK.kIn (none, false, false, false)
      ((pairBitEnc (listBitEnc ea) (listBitEnc eb) p).map (Equiv.refl Bool)) = i0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, la, lb]
  have ri1 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
      (decodeDoubleBlockProg ZipK.kIn ZipK.kTmp true zipLens) i0 (2 * la.length + 4) 0 S i1 := by
    have hr := decodeDoubleBlockProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
      ZipK.kIn ZipK.kTmp true (by decide) zipLens i0 la lb rfl
    have hws : storeWorkSpace ZipK.kIn ZipK.kOut i0 = 0 := by rw [zip_storeWorkSpace]; simp [i0]
    have hcond : ¬ ((ZipK.kIn ≠ ZipK.kIn ∧ ZipK.kIn ≠ ZipK.kOut) ∨
        ZipK.kTmp = ZipK.kIn ∨ ZipK.kTmp = ZipK.kOut ∨ !true) := by decide
    simp only [hcond, ↓reduceIte, hws, zero_add] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [i0, Function.update]
  have ri2 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
      (transferMapStackProg ZipK.kTmp ZipK.kA _root_.id zipLens.toSlot) i1 (2 * la.length + 2) 0 S i2 := by
    have hr := transferMapStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
      ZipK.kTmp ZipK.kA (by decide) _root_.id zipLens.toSlot i1
    have hws : storeWorkSpace ZipK.kIn ZipK.kOut i1 = la.length := by rw [zip_storeWorkSpace]; simp [i1]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i1]) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [i1, Function.update]
  have ri3 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
      (transferMapStackProg ZipK.kIn ZipK.kTmp _root_.id zipLens.toSlot) i2 (2 * lb.length + 2) 0 S i3 := by
    have hr := transferMapStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
      ZipK.kIn ZipK.kTmp (by decide) _root_.id zipLens.toSlot i2
    have hws : storeWorkSpace ZipK.kIn ZipK.kOut i2 = la.length := by rw [zip_storeWorkSpace]; simp [i2]
    have hcond : ¬ ((ZipK.kIn ≠ ZipK.kIn ∧ ZipK.kIn ≠ ZipK.kOut) ∨
        ZipK.kTmp = ZipK.kIn ∨ ZipK.kTmp = ZipK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i2]) le_rfl (by simp [i2]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [i2, Function.update]
  have ri4 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
      (transferMapStackProg ZipK.kTmp ZipK.kB _root_.id zipLens.toSlot) i3 (2 * lb.length + 2) 0 S i4 := by
    have hr := transferMapStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
      ZipK.kTmp ZipK.kB (by decide) _root_.id zipLens.toSlot i3
    have hws : storeWorkSpace ZipK.kIn ZipK.kOut i3 = la.length + lb.length := by rw [zip_storeWorkSpace]; simp [i3]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i3]) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [i3, Function.update]
  have hpeek0 : peekBothAct.run i4 = i5 := by
    dsimp only [peekBothAct, Action.run, i4, i5]
    simp only [la, lb, hhead_list]
  have ri5 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog) (.act peekBothAct) i4 1 0 S i5 := by
    rw [← hpeek0]
    exact RunsWithin.act_le _ i4 (by rw [zip_storeWorkSpace]; simp [i4]; omega)
      (by rw [hpeek0, zip_storeWorkSpace]; simp [i5]; omega)
  rcases hloop p.1 p.2 [] le_rfl le_rfl with ⟨remA, remB, hrA, hrB, rLoop⟩
  rw [List.append_nil] at rLoop
  have hi5_eq : i5 = ⟨(none, false, false, !p.1.isEmpty && !p.2.isEmpty), fun k => match k with
      | .kA => listBitEnc ea p.1 | .kB => listBitEnc eb p.2
      | .kOut => listBitEnc (pairBitEnc ea eb) [] | _ => []⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [la, lb, listBitEnc]
  rw [← hi5_eq] at rLoop
  let e0 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kA => remA | .kB => remB | .kOut => listBitEnc (pairBitEnc ea eb) (p.1.zip p.2).reverse | _ => []⟩
  let e1 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kB => remB | .kOut => listBitEnc (pairBitEnc ea eb) (p.1.zip p.2).reverse | _ => []⟩
  let e2 : Store zipΓ Zipσ := ⟨(none, false, false, false), fun k => match k with
    | .kOut => listBitEnc (pairBitEnc ea eb) (p.1.zip p.2).reverse | _ => []⟩
  have re1 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
      (clearStackProg ZipK.kA zipLens.toSlot) e0 (2 * remA.length + 2) 0 S e1 := by
    have hr := clearStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
      ZipK.kA zipLens.toSlot e0
    refine runsWithin_congr_end (hr.mono (by simp [e0]) le_rfl (by rw [zip_storeWorkSpace]; simp [e0]; dsimp only [S, la, lb]; omega)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [e0, Function.update]
  have re2 : RunsWithin ZipK.kIn ZipK.kOut (fun _ => prog)
      (clearStackProg ZipK.kB zipLens.toSlot) e1 (2 * remB.length + 2) 0 S e2 := by
    have hr := clearStackProg_spec (k₀ := ZipK.kIn) (k₁ := ZipK.kOut) (body := fun _ => prog)
      ZipK.kB zipLens.toSlot e1
    refine runsWithin_congr_end (hr.mono (by simp [e1]) le_rfl (by rw [zip_storeWorkSpace]; simp [e1]; dsimp only [S, la, lb]; omega)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [e1, Function.update]
  have he2 : e2 = haltStore ZipK.kOut (none, false, false, false)
      ((listBitEnc (pairBitEnc ea eb) (p.1.zip p.2).reverse).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  rw [hi0, ← he2]
  exact (ri1.seq (ri2.seq (ri3.seq (ri4.seq (ri5.seq (rLoop.seq (re1.seq re2))))))).mono
    (by dsimp only [la, lb]; omega) (by simp) (by simp)

lemma listBitEnc_zip_length_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (xs : List α) (ys : List β) :
    (listBitEnc (pairBitEnc ea eb) (xs.zip ys)).length ≤
      2 * (listBitEnc ea xs).length + (listBitEnc eb ys).length := by
  induction xs generalizing ys with
  | nil => simp [listBitEnc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listBitEnc]
    | cons y ys =>
      rw [List.zip_cons_cons, listBitEnc_cons_length, listBitEnc_cons_length, listBitEnc_cons_length,
        pairBitEnc_length]
      have := ih ys
      dsimp only
      omega

/-- Linear-time, linear-space list zip `(xs, ys) ↦ xs.zip ys` on `listBitEnc`. -/
noncomputable def tmListZip {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc eb))
      (listBitEnc (pairBitEnc ea eb)) (fun p => p.1.zip p.2) :=
  let m := TM2Spec.comp (tmListZipRev ea eb) (tmListReverse (pairBitEnc ea eb))
  m.weaken (fun p => List.reverse_reverse (p.1.zip p.2)) m.timeOf m.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmListZip_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (p : List α × List β) :
    (tmListZip ea eb).timeOf p ≤
      240 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length + 1) := by
  have hz := listBitEnc_zip_length_le ea eb p.1 p.2
  have hrev := listBitEnc_reverse_length (pairBitEnc ea eb) (p.1.zip p.2)
  dsimp only [tmListZip, TM2Spec.weaken]
  have ht := comp_t (tmListZipRev ea eb) (tmListReverse (pairBitEnc ea eb)) p le_rfl
    (tmListReverse_timeOf_le (pairBitEnc ea eb) (p.1.zip p.2).reverse)
    (l := 6 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length + 1))
    (by rw [pairBitEnc_length, hrev, List.reverse_reverse]; omega)
  change (TM2Spec.comp (tmListZipRev ea eb) (tmListReverse (pairBitEnc ea eb))).timeOf p ≤ _
  have h1 : (tmListZipRev ea eb).timeOf p =
      20 * (listBitEnc ea p.1).length + 20 * (listBitEnc eb p.2).length + 42 := rfl
  rw [h1, hrev] at ht
  omega

lemma tmListZip_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (p : List α × List β) :
    (tmListZip ea eb).spaceOf p ≤
      44 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length + 1) := by
  have hz := listBitEnc_zip_length_le ea eb p.1 p.2
  have hrev := listBitEnc_reverse_length (pairBitEnc ea eb) (p.1.zip p.2)
  dsimp only [tmListZip, TM2Spec.weaken]
  have h1 : (tmListZipRev ea eb).spaceOf p ≤
      16 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length + 1) := by
    change 4 * (listBitEnc ea p.1).length + 4 * (listBitEnc eb p.2).length + 12 + 0 + 1 +
      (pairBitEnc (listBitEnc ea) (listBitEnc eb) p).length +
      (listBitEnc (pairBitEnc ea eb) (p.1.zip p.2).reverse).length ≤ _
    rw [pairBitEnc_length, hrev]; omega
  have h2 : (tmListReverse (pairBitEnc ea eb)).spaceOf (p.1.zip p.2).reverse ≤
      16 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length + 1) := by
    have := tmListReverse_spaceOf_le (pairBitEnc ea eb) (p.1.zip p.2).reverse
    rw [hrev] at this; omega
  exact comp_s_flat (tmListZipRev ea eb) (tmListReverse (pairBitEnc ea eb)) p h1 h2
    (l := 6 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length + 1))
    (by rw [pairBitEnc_length, hrev, List.reverse_reverse]; omega)
    (by omega) (by omega)

/-! ### 1.4 `tmListScanStream` (Master Linear-Time Streaming Scan/Fold/Map Combinator) -/

/-- Pure left-to-right list scan accumulating emitted chunks in reverse order (`rest ++ ch`). -/
def listScanRev {σ α β : Type} (step : σ × α → List β × σ) : σ → List α → σ × List β
  | s, [] => (s, [])
  | s, x :: xs =>
    let r := step (s, x)
    let res := listScanRev step r.2 xs
    (res.1, res.2 ++ r.1)

/-- Pure left-to-right list scan accumulating emitted chunks in forward order (`ch ++ rest`). -/
def listScanFwd {σ α β : Type} (step : σ × α → List β × σ) : σ → List α → σ × List β
  | s, [] => (s, [])
  | s, x :: xs =>
    let r := step (s, x)
    let res := listScanFwd step r.2 xs
    (res.1, r.1 ++ res.2)

/-- Exact step-time sum for `tmListScanStream`. -/
def listScanTime {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool) (eb : β → List Bool)
    (step : σ × α → List β × σ) (tM : σ × α → ℕ) : σ → List α → ℕ
  | _, [] => 0
  | s, x :: xs =>
    let r := step (s, x)
    (2 * tM (s, x) + 18 * (es s).length + 12 * (ea x).length +
      16 * (listBitEnc eb r.1).length + 12 * (es r.2).length + 50) +
    listScanTime es ea eb step tM r.2 xs

/-- Exact per-step peak extra working space for `tmListScanStream`. -/
def listScanSpace {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool) (eb : β → List Bool)
    (step : σ × α → List β × σ) (sM : σ × α → ℕ) : σ → List α → ℕ
  | s, [] => 3 * (es s).length + 4
  | s, x :: xs =>
    let r := step (s, x)
    max (max (sM (s, x)) (3 * (es s).length + 2 * (ea x).length +
          4 * (listBitEnc eb r.1).length + 2 * (es r.2).length + 8))
        (listScanSpace es ea eb step sM r.2 xs)

lemma listScanTime_le_uniform {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (tM : σ × α → ℕ)
    (I : σ → Prop) (stepT : ℕ)
    (hstep : ∀ s x, I s →
      let r := step (s, x)
      I r.2 ∧
      2 * tM (s, x) + 18 * (es s).length + 12 * (ea x).length +
        16 * (listBitEnc eb r.1).length + 12 * (es r.2).length + 50 ≤ stepT) :
    ∀ xs : List α, ∀ s : σ, I s →
      (∀ x ∈ xs, True) →
      listScanTime es ea eb step tM s xs ≤ xs.length * stepT := by
  intro xs
  induction xs with
  | nil => intro s _ _; simp [listScanTime]
  | cons x xs ih =>
    intro s hs _
    rcases hstep s x hs with ⟨hs', ht⟩
    have hrest := ih (step (s, x)).2 hs' (fun _ _ => trivial)
    simp only [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

lemma listScanSpace_le_uniform {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (sM : σ × α → ℕ)
    (I : σ → Prop) (stepS : ℕ)
    (hbase : ∀ s, I s → 3 * (es s).length + 4 ≤ stepS)
    (hstep : ∀ s x, I s →
      let r := step (s, x)
      I r.2 ∧ sM (s, x) ≤ stepS ∧
      3 * (es s).length + 2 * (ea x).length +
        4 * (listBitEnc eb r.1).length + 2 * (es r.2).length + 8 ≤ stepS) :
    ∀ xs : List α, ∀ s : σ, I s →
      listScanSpace es ea eb step sM s xs ≤ stepS := by
  intro xs
  induction xs with
  | nil => intro s hs; exact hbase s hs
  | cons x xs ih =>
    intro s hs
    rcases hstep s x hs with ⟨hs', hm, hlen⟩
    have hrest := ih (step (s, x)).2 hs'
    simp only [listScanSpace]
    exact max_le (max_le hm hlen) hrest

private inductive ScanK | kIn | kState | kList | kTmp | kOut deriving DecidableEq
private instance : Fintype ScanK where
  elems := {.kIn, .kState, .kList, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def scanΓ : ScanK → Type := fun _ => Bool
private abbrev Scanσ := Option Bool × Bool × Bool × Bool

private def scanSl : Slot Scanσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma scan_storeWorkSpace (st : Store scanΓ Scanσ) :
    storeWorkSpace ScanK.kIn ScanK.kOut st =
      (st.stk ScanK.kState).length + (st.stk ScanK.kList).length + (st.stk ScanK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : ScanK => k ≠ ScanK.kIn ∧ k ≠ ScanK.kOut)) =
      {.kState, .kList, .kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  omega

/-- Master linear-time streaming list scan combinator on `FinTM2`.
Consumes `xs : List α` left-to-right from `kList` in `O(|ea x|)` per element (never rescanning the
tail of `xs`!), running `M` on `(s, x) ↦ (ch, s')`, streaming `ch` onto `kOut`, and outputting
`(s_final, ys_rev)`. -/
noncomputable def tmListScanStream {σ α β : Type}
    {es : σ → List Bool} {ea : α → List Bool} {eb : β → List Bool}
    {step : σ × α → List β × σ}
    (M : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc eb) es) step) :
    TM2Spec (pairBitEnc es (listBitEnc ea)) (pairBitEnc es (listBitEnc eb))
      (fun p => listScanRev step p.1 p.2) := by
  let subs : Unit → FinTM2 := fun _ => M.tm
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kState)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kList)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kTmp)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inr ⟨(), M.tm.k₀⟩)) := ⟨M.inputAlphabet.symm false⟩
  let slHost : ∀ k : ScanK, Slot (Famσ Scanσ subs) (FamΓ scanΓ subs (.inl k)) :=
    fun _ => scanSl.liftFamEquiv (Equiv.refl Bool)
  let slOutSub : Slot (Famσ Scanσ subs) (FamΓ scanΓ subs (.inr ⟨(), M.tm.k₁⟩)) :=
    scanSl.liftFamEquiv M.outputAlphabet
  -- Host-only double-block decoder: `.inl src` (holding `doubleBits l ++ [true, false] ++ rest`)
  -- -> `.inl dst` (prepends `l.reverse`), using register bits `v.1.2.1` (flag) and `v.1.2.2.1` (tag).
  let decodeHost : ScanK → ScanK → Prog Unit (FamΓ scanΓ subs) (Famσ Scanσ subs) := fun src dst =>
    let stepAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
      .pop (.inl src) (fun v o => ((v.1.1, v.1.2.1, o.getD true, v.1.2.2.2), v.2))
        (.pop (.inl src) (fun v o => ((o, !v.1.2.2.1, v.1.2.2.1, v.1.2.2.2), v.2))
          (.branch (fun v => v.1.2.1)
            (.push (.inl dst) (fun v => v.1.1.getD false)
              (.load (fun v => ((none, true, false, v.1.2.2.2), v.2)) .done))
            (.load (fun v => ((none, false, false, v.1.2.2.2), v.2)) .done)))
    .seq (.act (.load (fun v => ((none, true, false, v.1.2.2.2), v.2)) .done))
         (.loop (fun v => v.1.2.1) (.act stepAct))
  -- Host-only double-push-rev: `.inl src` (holding `l`) -> `.inl dst` (prepends `(doubleBits l).reverse`).
  let dblPushHost : ScanK → ScanK → Prog Unit (FamΓ scanΓ subs) (Famσ Scanσ subs) := fun src dst =>
    let stepAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
      .push (.inl dst) (fun _ => false)
        (.push (.inl dst) (fun v => v.1.1.getD false)
          (.pop (.inl src) (fun v o => ((o, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)) .done))
    .seq (.act (.pop (.inl src) (fun v o => ((o, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)) .done))
         (.loop (fun v => v.1.1.isSome) (.act stepAct))
  let peekListAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    .peek (.inl ScanK.kList) (fun v o => ((none, false, false, o.isSome), v.2)) .done
  let pushSepSubAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    .push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.invFun false)
      (.push (.inr ⟨(), M.tm.k₀⟩) (fun _ => M.inputAlphabet.invFun true) .done)
  let pushSepOutAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    .push (.inl ScanK.kOut) (fun _ => false)
      (.push (.inl ScanK.kOut) (fun _ => true) .done)
  let bodyProg : Prog Unit (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    .seq (decodeHost .kList .kTmp)
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun (slHost .kTmp))
    (.seq (.act pushSepSubAct)
    (.seq (dblPushHost .kState .kTmp)
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun (slHost .kTmp))
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl ScanK.kTmp) M.outputAlphabet slOutSub)
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kState) _root_.id (slHost .kTmp))
    (.seq (decodeHost .kState .kTmp)
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kOut) _root_.id (slHost .kTmp))
          (.act peekListAct))))))))))
  let prog : Prog Unit (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    .seq (decodeHost .kIn .kTmp)
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kState) _root_.id (slHost .kTmp))
    (.seq (transferMapStackProg (.inl ScanK.kIn) (.inl ScanK.kTmp) _root_.id (slHost .kIn))
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kList) _root_.id (slHost .kTmp))
    (.seq (.act peekListAct)
    (.seq (.loop (fun v => v.1.2.2.2) bodyProg)
    (.seq (.act pushSepOutAct)
    (.seq (dblPushHost .kState .kTmp)
          (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kOut) _root_.id (slHost .kTmp)))))))))
  refine TM2Spec.of_stackProg
    (K := FamK ScanK subs) (Γ := FamΓ scanΓ subs) (σ := Famσ Scanσ subs) (P := Unit)
    (pairBitEnc es (listBitEnc ea)) (pairBitEnc es (listBitEnc eb))
    (fun p => listScanRev step p.1 p.2)
    (.inl .kIn) (.inl .kOut) ((none, false, false, false), none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨⟨trivial, ⟨⟨by simp, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨⟨⟨trivial, ⟨⟨by simp, trivial⟩, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
        ⟨⟨trivial, ⟨by simp, ⟨by simp, trivial⟩⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs () ScanK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨⟨trivial, ⟨⟨by simp, trivial⟩, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨⟨by simp, ⟨by simp, trivial⟩⟩,
      ⟨⟨trivial, ⟨by simp, ⟨by simp, trivial⟩⟩⟩,
       transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨⟨trivial, ⟨by simp, ⟨by simp, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
      ⟨trivial,
      ⟨⟨⟨trivial, ⟨by simp, ⟨by simp, ⟨trivial, trivial⟩⟩⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨trivial,
        ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPop subs () ScanK.kOut,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨⟨trivial, ⟨by simp, ⟨by simp, ⟨trivial, trivial⟩⟩⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨trivial,
      ⟨⟨⟨by simp, trivial⟩, ⟨by simp, trivial⟩⟩,
       transferMapStackProg_noPop _ _ _ (by simp) _ _⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p => 8 * (es p.1).length + 6 * (listBitEnc ea p.2).length +
      8 * (es (listScanRev step p.1 p.2).1).length +
      listScanTime es ea eb step M.timeOf p.1 p.2 + 30)
    0
    (fun p => (es p.1).length + (listBitEnc ea p.2).length +
      listScanSpace es ea eb step M.spaceOf p.1 p.2)
    (fun p => ?_)
  let := M.tm.kDecidableEq
  let := M.tm.kFin
  have hhead_list : ∀ (zs : List α), (listBitEnc ea zs).head?.isSome = !zs.isEmpty := by
    intro zs; cases zs with
    | nil => rfl
    | cons z zs' =>
      have hne : listBitEnc ea (z :: zs') ≠ [] := by simp [listBitEnc]
      cases h : listBitEnc ea (z :: zs') with
      | nil => exact absurd h hne
      | cons b bs => rfl
  -- Helper: `decodeHost` spec on idle submachine store
  have hdecodeHost : ∀ (src dst : ScanK) (hne : src ≠ dst) (bflg : Bool)
      (h : ∀ k : ScanK, List Bool) (l rest : List Bool) (B : ℕ),
      h src = doubleBits l ++ [true, false] ++ rest →
      storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, false, false, bflg), h⟩ : Store scanΓ Scanσ) +
        (if (src ≠ .kIn ∧ src ≠ .kOut) ∨ dst = .kIn ∨ dst = .kOut then 0 else l.length) ≤ B →
      RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (decodeHost src dst)
        ⟨((none, false, false, bflg), none), combineFamStk subs h (emptyFamStk subs)⟩
        (2 * l.length + 4) 0 B
        ⟨((none, false, false, bflg), none), combineFamStk subs
          (Function.update (Function.update h src rest) dst (l.reverse ++ h dst))
          (emptyFamStk subs)⟩ := by
    intro src dst hne bflg h l rest B hsrc hB
    set hS : Store scanΓ Scanσ := ⟨(none, false, false, bflg), h⟩
    have hws_comb : ∀ (v : Scanσ) (h' : ∀ k : ScanK, List Bool),
        storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut)
          (⟨(v, none), combineFamStk subs h' (emptyFamStk subs)⟩ : Store (FamΓ scanΓ subs) (Famσ Scanσ subs)) =
        storeWorkSpace ScanK.kIn ScanK.kOut (⟨v, h'⟩ : Store scanΓ Scanσ) := by
      intro v h'
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero]
    have hws_bd : ∀ (v : Scanσ) (rem moved : List Bool),
        rem.length + 2 * moved.length ≤ 2 * l.length + 2 →
        moved.length ≤ l.length →
        storeWorkSpace ScanK.kIn ScanK.kOut
          (⟨v, Function.update (Function.update h src (rem ++ rest)) dst (moved ++ h dst)⟩ : Store scanΓ Scanσ) ≤ B := by
      intro v rem moved hsum hml
      have hsrclen : (h src).length = 2 * l.length + 2 + rest.length := by
        rw [hsrc]; simp [doubleBits_length]; omega
      let s1 : Store scanΓ Scanσ := ⟨v, Function.update h src (rem ++ rest)⟩
      have hs1_dst : s1.stk dst = h dst := Function.update_of_ne (Ne.symm hne) _ h
      have hw1 : storeWorkSpace ScanK.kIn ScanK.kOut s1 ≤ storeWorkSpace ScanK.kIn ScanK.kOut hS :=
        storeWorkSpace_update_of_le hS v src (rem ++ rest) (by simp [hS, hsrclen]; omega)
      by_cases hdst_io : dst = .kIn ∨ dst = .kOut
      · have hw2 : storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update s1.stk dst (moved ++ h dst)⟩ =
            storeWorkSpace ScanK.kIn ScanK.kOut s1 := by
          rcases hdst_io with rfl | rfl
          · exact storeWorkSpace_update_k0 s1 v _
          · exact storeWorkSpace_update_k1 s1 v _
        change storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update s1.stk dst (moved ++ h dst)⟩ ≤ B
        rw [hw2]; omega
      · push Not at hdst_io
        have hw2 := storeWorkSpace_update_work (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) s1 v hdst_io.1 hdst_io.2
          (moved ++ h dst)
        rw [hs1_dst, List.length_append] at hw2
        by_cases hsrc_w : src ≠ .kIn ∧ src ≠ .kOut
        · have hw1' := storeWorkSpace_update_work (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) hS v hsrc_w.1 hsrc_w.2 (rem ++ rest)
          have hSstk : hS.stk src = h src := rfl
          rw [hSstk, hsrclen, List.length_append] at hw1'
          have hB' : storeWorkSpace ScanK.kIn ScanK.kOut hS ≤ B := by
            have : (src ≠ .kIn ∧ src ≠ .kOut) ∨ dst = .kIn ∨ dst = .kOut := .inl hsrc_w
            simp only [this, ↓reduceIte, add_zero] at hB; exact hB
          dsimp only [hS, s1] at hw1' hw2 hB'
          change storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update (Function.update h src (rem ++ rest)) dst (moved ++ h dst)⟩ ≤ B
          omega
        · have hc : ¬ ((src ≠ .kIn ∧ src ≠ .kOut) ∨ dst = .kIn ∨ dst = .kOut) := by tauto
          simp only [hc, ↓reduceIte] at hB
          dsimp only [hS, s1] at hw1 hw2 hB
          change storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update (Function.update h src (rem ++ rest)) dst (moved ++ h dst)⟩ ≤ B
          omega
    let stepAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
      .pop (.inl src) (fun v o => ((v.1.1, v.1.2.1, o.getD true, v.1.2.2.2), v.2))
        (.pop (.inl src) (fun v o => ((o, !v.1.2.2.1, v.1.2.2.1, v.1.2.2.2), v.2))
          (.branch (fun v => v.1.2.1)
            (.push (.inl dst) (fun v => v.1.1.getD false)
              (.load (fun v => ((none, true, false, v.1.2.2.2), v.2)) .done))
            (.load (fun v => ((none, false, false, v.1.2.2.2), v.2)) .done)))
    have hloop : ∀ (xs acc : List Bool),
        xs.length + acc.length ≤ l.length →
        RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.loop (fun v => v.1.2.1) (.act stepAct))
          ⟨((none, true, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src (doubleBits xs ++ [true, false] ++ rest)) dst (acc ++ h dst))
            (emptyFamStk subs)⟩
          (2 * xs.length + 3) 0 B
          ⟨((none, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src rest) dst (xs.reverse ++ acc ++ h dst))
            (emptyFamStk subs)⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro acc hsum
        let stIn : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((none, true, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src ([true, false] ++ rest)) dst (acc ++ h dst))
            (emptyFamStk subs)⟩
        let stOut : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((none, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src rest) dst (acc ++ h dst))
            (emptyFamStk subs)⟩
        have hrun : stepAct.run stIn = stOut := by
          have hstk : stIn.stk (.inl src) = true :: false :: rest := by
            simp [stIn, combineFamStk, Function.update_of_ne hne]
          dsimp only [stepAct, Action.run]
          rw [hstk]
          simp only [List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
            Bool.not_true]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · by_cases hkd : k = dst
            · subst k; simp [stIn, combineFamStk, Function.update, Ne.symm hne]
            · by_cases hks : k = src
              · subst k; simp [combineFamStk, Function.update, hkd]
              · simp [stIn, combineFamStk, Function.update, hkd, hks]
          · simp [stIn, combineFamStk, Function.update]
        have hwIn : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) stIn ≤ B := by
          rw [hws_comb]; exact hws_bd _ [true, false] acc (by simp at hsum ⊢; omega) (by simp at hsum; omega)
        have hwOut : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) stOut ≤ B := by
          rw [hws_comb]; exact hws_bd _ [] acc (by simp at hsum ⊢; omega) (by simp at hsum; omega)
        have r1 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act stepAct) stIn 1 0 B stOut := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn hwIn (by rw [hrun]; exact hwOut)
        have r2 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
            (.loop (fun v => v.1.2.1) (.act stepAct)) stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwOut
        simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b bs ih =>
        intro acc hsum
        let stIn : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((none, true, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src (false :: b :: (doubleBits bs ++ [true, false] ++ rest)))
              dst (acc ++ h dst))
            (emptyFamStk subs)⟩
        let stNext : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((none, true, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src (doubleBits bs ++ [true, false] ++ rest))
              dst ((b :: acc) ++ h dst))
            (emptyFamStk subs)⟩
        have hrun : stepAct.run stIn = stNext := by
          have hstk : stIn.stk (.inl src) = false :: b :: (doubleBits bs ++ [true, false] ++ rest) := by
            simp [stIn, combineFamStk, Function.update_of_ne hne]
          dsimp only [stepAct, Action.run]
          rw [hstk]
          simp only [List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
            Bool.not_false]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · by_cases hkd : k = dst
            · subst k; simp [stIn, combineFamStk, Function.update, Ne.symm hne]
            · by_cases hks : k = src
              · subst k; simp [combineFamStk, Function.update, hkd]
              · simp [stIn, combineFamStk, Function.update, hkd, hks]
          · simp [stIn, combineFamStk, Function.update]
        have hwIn : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) stIn ≤ B := by
          rw [hws_comb]
          have := hws_bd (none, true, false, bflg) (doubleBits (b :: bs) ++ [true, false]) acc
            (by simp [doubleBits_length] at hsum ⊢; omega) (by simp at hsum; omega)
          simpa [doubleBits, List.cons_append, List.append_assoc] using this
        have hwNext : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) stNext ≤ B := by
          rw [hws_comb]
          exact hws_bd _ (doubleBits bs ++ [true, false]) (b :: acc)
            (by simp [doubleBits_length] at hsum ⊢; omega) (by simp at hsum ⊢; omega)
        have r1 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act stepAct) stIn 1 0 B stNext := by
          rw [← hrun]; exact RunsWithin.act_le _ stIn hwIn (by rw [hrun]; exact hwNext)
        have rRest := ih (b :: acc) (by simp at hsum ⊢; omega)
        have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
          simp [List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using
          (RunsWithin.loop_true rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    let s1 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
      ⟨((none, true, false, bflg), none), combineFamStk subs h (emptyFamStk subs)⟩
    have r0 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
        (.act (.load (fun v => ((none, true, false, v.1.2.2.2), v.2)) .done))
        ⟨((none, false, false, bflg), none), combineFamStk subs h (emptyFamStk subs)⟩ 1 0 B s1 := by
      have hrun0 : (Action.load (Γ := FamΓ scanΓ subs) (σ := Famσ Scanσ subs)
          (fun v => ((none, true, false, v.1.2.2.2), v.2)) .done).run
          ⟨((none, false, false, bflg), none), combineFamStk subs h (emptyFamStk subs)⟩ = s1 := rfl
      rw [← hrun0]
      refine RunsWithin.act_le _ _ (by rw [hws_comb]; dsimp only [hS] at hB; omega) ?_
      rw [hrun0, hws_comb]; dsimp only [hS] at hB
      have hvar : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, true, false, bflg), h⟩ : Store scanΓ Scanσ) =
          storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, false, false, bflg), h⟩ : Store scanΓ Scanσ) := rfl
      rw [hvar]; omega
    have rL := hloop l [] (by simp)
    have hs1_eq : s1 = ⟨((none, true, false, bflg), none), combineFamStk subs
        (Function.update (Function.update h src (doubleBits l ++ [true, false] ++ rest)) dst ([] ++ h dst))
        (emptyFamStk subs)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨⟨⟩, k⟩
      · by_cases hkd : k = dst
        · subst k; simp [combineFamStk, Function.update]
        · by_cases hks : k = src
          · subst k; simp [combineFamStk, hsrc, Function.update, hne]
          · simp [combineFamStk, Function.update, hkd, hks]
      · simp [combineFamStk]
    rw [← hs1_eq] at rL
    refine runsWithin_congr_end ((r0.seq rL).mono (by omega) (by simp) (by simp)) ?_
    simp
  -- Helper: `dblPushHost` spec with arbitrary constant `subStk`
  have hdblPushHost : ∀ (src dst : ScanK) (hne : src ≠ dst) (bflg : Bool)
      (h : ∀ k : ScanK, List Bool) (subStk : ∀ i : Unit, ∀ k : (subs i).K, List ((subs i).Γ k)) (B : ℕ),
      storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, false, false, bflg), h⟩ : Store scanΓ Scanσ) +
        totalFamSpace subs subStk +
        (if dst = .kIn ∨ dst = .kOut then 0
         else if src ≠ .kIn ∧ src ≠ .kOut then (h src).length else 2 * (h src).length) ≤ B →
      RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (dblPushHost src dst)
        ⟨((none, false, false, bflg), none), combineFamStk subs h subStk⟩
        (2 * (h src).length + 2) 0 B
        ⟨((none, false, false, bflg), none), combineFamStk subs
          (Function.update (Function.update h src []) dst ((doubleBits (h src)).reverse ++ h dst))
          subStk⟩ := by
    intro src dst hne bflg h subStk B hB
    set l := h src
    set hS : Store scanΓ Scanσ := ⟨(none, false, false, bflg), h⟩
    have hws_comb : ∀ (v : Scanσ) (h' : ∀ k : ScanK, List Bool),
        storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut)
          (⟨(v, none), combineFamStk subs h' subStk⟩ : Store (FamΓ scanΓ subs) (Famσ Scanσ subs)) =
        storeWorkSpace ScanK.kIn ScanK.kOut (⟨v, h'⟩ : Store scanΓ Scanσ) + totalFamSpace subs subStk := by
      intro v h'
      rw [storeWorkSpace_combineFam]
    have hws_bd : ∀ (v : Scanσ) (rem moved : List Bool),
        rem.length ≤ l.length → moved.length + 2 * rem.length ≤ 2 * l.length →
        storeWorkSpace ScanK.kIn ScanK.kOut
          (⟨v, Function.update (Function.update h src rem) dst (moved ++ h dst)⟩ : Store scanΓ Scanσ) +
            totalFamSpace subs subStk ≤ B := by
      intro v rem moved hrem hsum
      let s1 : Store scanΓ Scanσ := ⟨v, Function.update h src rem⟩
      have hs1_dst : s1.stk dst = h dst := Function.update_of_ne (Ne.symm hne) _ h
      have hw1 : storeWorkSpace ScanK.kIn ScanK.kOut s1 ≤ storeWorkSpace ScanK.kIn ScanK.kOut hS :=
        storeWorkSpace_update_of_le hS v src rem hrem
      by_cases hdst_io : dst = .kIn ∨ dst = .kOut
      · have hw2 : storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update s1.stk dst (moved ++ h dst)⟩ =
            storeWorkSpace ScanK.kIn ScanK.kOut s1 := by
          rcases hdst_io with rfl | rfl
          · exact storeWorkSpace_update_k0 s1 v _
          · exact storeWorkSpace_update_k1 s1 v _
        change storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update s1.stk dst (moved ++ h dst)⟩ +
          totalFamSpace subs subStk ≤ B
        rw [hw2]; omega
      · push Not at hdst_io
        have hw2 := storeWorkSpace_update_work (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) s1 v hdst_io.1 hdst_io.2
          (moved ++ h dst)
        rw [hs1_dst, List.length_append] at hw2
        by_cases hsrc_w : src ≠ .kIn ∧ src ≠ .kOut
        · have hw1' := storeWorkSpace_update_work (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) hS v hsrc_w.1 hsrc_w.2 rem
          have hSstk : hS.stk src = l := rfl
          rw [hSstk] at hw1'
          have hc : ¬ (dst = .kIn ∨ dst = .kOut) := by tauto
          rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_left_iff.mpr (fun h => absurd hsrc_w h)] at hB
          dsimp only [hS, s1, l] at hw1' hw2 hB hrem hsum
          change storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update (Function.update h src rem) dst (moved ++ h dst)⟩ +
            totalFamSpace subs subStk ≤ B
          omega
        · have hc1 : ¬ (dst = .kIn ∨ dst = .kOut) := by tauto
          rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), ite_eq_right_iff.mpr (fun h => absurd h hsrc_w)] at hB
          dsimp only [hS, s1, l] at hw1 hw2 hB hrem hsum
          change storeWorkSpace ScanK.kIn ScanK.kOut ⟨v, Function.update (Function.update h src rem) dst (moved ++ h dst)⟩ +
            totalFamSpace subs subStk ≤ B
          omega
    let stepAct : Action (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
      .push (.inl dst) (fun _ => false)
        (.push (.inl dst) (fun v => v.1.1.getD false)
          (.pop (.inl src) (fun v o => ((o, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)) .done))
    have hloop : ∀ (rem acc : List Bool),
        rem.length ≤ l.length → acc.length + 2 * rem.length ≤ 2 * l.length →
        RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.loop (fun v => v.1.1.isSome) (.act stepAct))
          ⟨((rem.head?, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src rem.tail) dst (acc ++ h dst))
            subStk⟩
          (2 * rem.length + 1) 0 B
          ⟨((none, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src []) dst ((doubleBits rem).reverse ++ acc ++ h dst))
            subStk⟩ := by
      intro rem
      induction rem with
      | nil =>
        intro acc hrem hsum
        let st : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((none, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src []) dst (acc ++ h dst))
            subStk⟩
        have hw : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st ≤ B := by
          rw [hws_comb]; exact hws_bd _ [] acc hrem hsum
        simpa [doubleBits, st] using
          (RunsWithin.loop_false (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut) (body := fun _ => prog)
            (f := fun v : Famσ Scanσ subs => v.1.1.isSome) (p := .act stepAct) (s := st) rfl).mono
            (by omega) le_rfl hw
      | cons b bs ih =>
        intro acc hrem hsum
        let st0 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((some b, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src bs) dst (acc ++ h dst))
            subStk⟩
        let st1 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
          ⟨((bs.head?, false, false, bflg), none), combineFamStk subs
            (Function.update (Function.update h src bs.tail) dst ((b :: false :: acc) ++ h dst))
            subStk⟩
        have hrun : stepAct.run st0 = st1 := by
          have hstk : st0.stk (.inl src) = bs := by
            simp [st0, combineFamStk, Function.update_of_ne hne]
          dsimp only [stepAct, Action.run]
          simp only [Function.update_of_ne (Sum.inl_injective.ne hne), hstk]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨⟨⟩, k⟩
          · by_cases hkd : k = dst
            · subst k; simp [st0, combineFamStk, Function.update, Ne.symm hne]
            · by_cases hks : k = src
              · subst k; simp [combineFamStk, Function.update, hkd]
              · simp [st0, combineFamStk, Function.update, hkd, hks]
          · simp [st0, combineFamStk, Function.update]
        have hw0 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st0 ≤ B := by
          rw [hws_comb]; exact hws_bd _ bs acc (by simp at hrem; omega) (by simp at hsum; omega)
        have hw1 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st1 ≤ B := by
          rw [hws_comb]
          have htl : bs.tail.length ≤ bs.length := by cases bs <;> simp
          exact hws_bd _ bs.tail (b :: false :: acc) (by simp at hrem; omega) (by simp at hsum ⊢; omega)
        have rStep : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act stepAct) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le _ st0 hw0 (by rw [hrun]; exact hw1)
        have rRest := ih (b :: false :: acc) (by simp at hrem; omega) (by simp at hsum ⊢; omega)
        have happ : (doubleBits bs).reverse ++ (b :: false :: acc) =
            (doubleBits (b :: bs)).reverse ++ acc := by
          simp [doubleBits, List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [st0] using (RunsWithin.loop_true rfl rStep rRest).mono (by simp; omega) (by simp) (by simp)
    let sPop : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
      ⟨((l.head?, false, false, bflg), none), combineFamStk subs
        (Function.update (Function.update h src l.tail) dst ([] ++ h dst))
        subStk⟩
    have hpop : (Action.pop (Γ := FamΓ scanΓ subs) (σ := Famσ Scanσ subs) (.inl src)
        (fun v o => ((o, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)) .done).run
        ⟨((none, false, false, bflg), none), combineFamStk subs h subStk⟩ = sPop := by
      dsimp only [Action.run, sPop]
      have hstk : combineFamStk subs h subStk (.inl src) = l := rfl
      rw [hstk]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨⟨⟩, k⟩
      · by_cases hkd : k = dst
        · subst k; simp [combineFamStk, Function.update, Ne.symm hne]
        · by_cases hks : k = src
          · subst k; simp [combineFamStk, Function.update, hkd]
          · simp [combineFamStk, Function.update, hkd, hks]
      · simp [combineFamStk, Function.update]
    have hwPop : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) sPop ≤ B := by
      rw [hws_comb]
      have htl : l.tail.length ≤ l.length := by cases l <;> simp
      exact hws_bd _ l.tail [] htl (by simp only [List.length_nil, zero_add]; omega)
    have r0 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
        (.act (.pop (.inl src) (fun v o => ((o, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)) .done))
        ⟨((none, false, false, bflg), none), combineFamStk subs h subStk⟩ 1 0 B sPop := by
      rw [← hpop]
      exact RunsWithin.act_le _ _ (by rw [hws_comb]; dsimp only [hS] at hB; omega) (by rw [hpop]; exact hwPop)
    have r1 := hloop l [] le_rfl (by simp)
    refine runsWithin_congr_end ((r0.seq r1).mono (by omega) (by simp) (by simp)) ?_
    simp
  -- Helper: totalSubSpace for haltList
  have htot_halt : ∀ l : List (M.tm.Γ M.tm.k₁),
      totalSubSpace M.tm (haltList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace haltList
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₁)]
    have hz : ∑ j ∈ Finset.univ.erase M.tm.k₁,
        (@dite (List (M.tm.Γ j)) (j = M.tm.k₁) (M.tm.kDecidableEq j M.tm.k₁)
          (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hz, add_zero]; simp
  have htot_init : ∀ l : List (M.tm.Γ M.tm.k₀),
      totalSubSpace M.tm (initList M.tm l).stk = l.length := by
    intro l; unfold totalSubSpace initList
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₀)]
    have hz : ∑ j ∈ Finset.univ.erase M.tm.k₀,
        (@dite (List (M.tm.Γ j)) (j = M.tm.k₀) (M.tm.kDecidableEq j M.tm.k₀)
          (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hz, add_zero]; simp
  -- Main loop induction over `xs : List α`!
  set S : ℕ := (es p.1).length + (listBitEnc ea p.2).length +
    listScanSpace es ea eb step M.spaceOf p.1 p.2
  have hmain : ∀ (xs : List α) (s : σ) (acc : List β),
      (listBitEnc ea xs).length ≤ (listBitEnc ea p.2).length →
      listScanSpace es ea eb step M.spaceOf s xs ≤ listScanSpace es ea eb step M.spaceOf p.1 p.2 →
      RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.loop (fun v => v.1.2.2.2) bodyProg)
        ⟨((none, false, false, !xs.isEmpty), none), combineFamStk subs
          (fun k => match k with
            | .kState => es s | .kList => listBitEnc ea xs
            | .kOut => listBitEnc eb acc | _ => [])
          (emptyFamStk subs)⟩
        (listScanTime es ea eb step M.timeOf s xs + 1) 0 S
        ⟨((none, false, false, false), none), combineFamStk subs
          (fun k => match k with
            | .kState => es (listScanRev step s xs).1
            | .kOut => listBitEnc eb ((listScanRev step s xs).2 ++ acc) | _ => [])
          (emptyFamStk subs)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro s acc _ hSp
      let st0 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, false), none), combineFamStk subs
          (fun k => match k with
            | .kState => es s | .kOut => listBitEnc eb acc | _ => [])
          (emptyFamStk subs)⟩
      have hws0 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st0 ≤ S := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, scan_storeWorkSpace]
        simp only [listScanSpace] at hSp
        simp only [List.length_nil, add_zero]
        dsimp only [S]; omega
      have hst0_eq : (⟨((none, false, false, !([] : List α).isEmpty), none), combineFamStk subs
          (fun k => match k with
            | .kState => es s | .kList => listBitEnc ea []
            | .kOut => listBitEnc eb acc | _ => [])
          (emptyFamStk subs)⟩ : Store (FamΓ scanΓ subs) (Famσ Scanσ subs)) = st0 := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> rfl
        · rfl
      rw [hst0_eq]
      simpa [listScanRev, listScanTime] using
        (RunsWithin.loop_false (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut) (body := fun _ => prog)
          (f := fun v : Famσ Scanσ subs => v.1.2.2.2) (p := bodyProg) (s := st0) rfl).mono
          le_rfl le_rfl hws0
    | cons x xs' ih =>
      intro s acc hxsLen hSp
      set r := step (s, x)
      set ch := r.1
      set s' := r.2
      have hSp_M : M.spaceOf (s, x) ≤ listScanSpace es ea eb step M.spaceOf p.1 p.2 := by
        simp only [listScanSpace] at hSp; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSp
      have hSp_len : 3 * (es s).length + 2 * (ea x).length +
          4 * (listBitEnc eb ch).length + 2 * (es s').length + 8 ≤
          listScanSpace es ea eb step M.spaceOf p.1 p.2 := by
        simp only [listScanSpace] at hSp; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSp
      have hSp_rest : listScanSpace es ea eb step M.spaceOf s' xs' ≤
          listScanSpace es ea eb step M.spaceOf p.1 p.2 := by
        simp only [listScanSpace] at hSp; exact le_trans (le_max_right _ _) hSp
      have hxs'_len : (listBitEnc ea xs').length ≤ (listBitEnc ea p.2).length := by
        rw [listBitEnc_cons_length] at hxsLen; omega
      let hSt : List Bool → List Bool → List Bool → List Bool → (∀ k : ScanK, List Bool) :=
        fun st lst tmp out k => match k with
          | .kState => st | .kList => lst | .kTmp => tmp | .kOut => out | .kIn => []
      have hws_hSt : ∀ v st lst tmp out,
          storeWorkSpace ScanK.kIn ScanK.kOut (⟨v, hSt st lst tmp out⟩ : Store scanΓ Scanσ) =
            st.length + lst.length + tmp.length := by
        intro v st lst tmp out; rw [scan_storeWorkSpace]
      set out0 := listBitEnc eb acc
      set lst' := listBitEnc ea xs'
      have hlst'_len : lst'.length ≤ (listBitEnc ea p.2).length := hxs'_len
      -- Step 1: decode x from kList -> kTmp
      let st0 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt (es s) (listBitEnc ea (x :: xs')) [] out0) (emptyFamStk subs)⟩
      let st1 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt (es s) lst' (ea x).reverse out0) (emptyFamStk subs)⟩
      have r1 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (decodeHost .kList .kTmp) st0 (2 * (ea x).length + 4) 0 S st1 := by
        have hr := hdecodeHost .kList .kTmp (by decide) true (hSt (es s) (listBitEnc ea (x :: xs')) [] out0)
          (ea x) lst' S rfl
          (by rw [hws_hSt]; simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte,
                List.length_nil, add_zero]; dsimp only [S]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [hSt, combineFamStk, Function.update]
        · simp [combineFamStk]
      -- Step 2: transfer kTmp -> M.k₀
      let st2 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt (es s) lst' [] out0)
          (Function.update (emptyFamStk subs) () (initList M.tm ((ea x).map M.inputAlphabet.invFun)).stk)⟩
      have hcondTmp : (Sum.inl ScanK.kTmp : FamK ScanK subs) ≠ .inl .kIn ∧
          (Sum.inl ScanK.kTmp : FamK ScanK subs) ≠ .inl .kOut := by simp
      have r2 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl ScanK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun (slHost .kTmp))
          st1 (2 * (ea x).length + 2) 0 S st2 := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
          (body := fun _ => prog) (.inl ScanK.kTmp) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr
          M.inputAlphabet.invFun (slHost .kTmp) st1
        have hws1 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st1 = (es s).length + lst'.length + (ea x).length := by
          rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_hSt]; simp
        have hlen1 : (st1.stk (.inl ScanK.kTmp)).length = (ea x).length := by simp [st1, combineFamStk, hSt]
        rw [hws1, hlen1, ite_eq_left_iff.mpr (fun h => absurd (Or.inl hcondTmp) h), add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [st1, hSt, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k; simp [st1, hSt, combineFamStk, initList, emptyFamStk, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK ScanK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [st1, combineFamStk, initList, emptyFamStk, Function.update, hk, hne]
      -- Step 3: push [true, false] onto M.k₀
      let st3 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt (es s) lst' [] out0)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm (([true, false] ++ ea x).map M.inputAlphabet.invFun)).stk)⟩
      have hsep : pushSepSubAct.run st2 = st3 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · simp [st2, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k; simp [st2, combineFamStk, initList, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK ScanK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [st2, combineFamStk, initList, Function.update, hk, hne]
      have r3 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act pushSepSubAct) st2 1 0 S st3 := by
        rw [← hsep]
        exact RunsWithin.act_le _ st2
          (by rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hSt, htot_init]; simp; dsimp only [S]; omega)
          (by rw [hsep, storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hSt, htot_init]; simp; dsimp only [S]; omega)
      -- Step 4: dblPushHost kState -> kTmp
      let subIn3 : ∀ i : Unit, ∀ k : (subs i).K, List ((subs i).Γ k) :=
        Function.update (emptyFamStk subs) ()
          (initList M.tm (([true, false] ++ ea x).map M.inputAlphabet.invFun)).stk
      let st4 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt [] lst' (doubleBits (es s)).reverse out0) subIn3⟩
      have r4 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (dblPushHost .kState .kTmp) st3 (2 * (es s).length + 2) 0 S st4 := by
        have hr := hdblPushHost .kState .kTmp (by decide) true (hSt (es s) lst' [] out0) subIn3 S
          (by rw [hws_hSt, totalFamSpace_update_empty, htot_init]
              simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, or_self, ↓reduceIte,
                List.length_nil, add_zero, List.length_map, List.length_append, List.length_cons, hSt]
              dsimp only [S]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [hSt, combineFamStk, Function.update]
        · simp [combineFamStk]
      -- Step 5: transfer kTmp -> M.k₀ (completes pairBitEnc es ea (s, x) on M.k₀!)
      let st5 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt [] lst' [] out0)
          (Function.update (emptyFamStk subs) ()
            (initList M.tm ((pairBitEnc es ea (s, x)).map M.inputAlphabet.invFun)).stk)⟩
      have r5 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl ScanK.kTmp) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun (slHost .kTmp))
          st4 (4 * (es s).length + 2) 0 S st5 := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
          (body := fun _ => prog) (.inl ScanK.kTmp) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr
          M.inputAlphabet.invFun (slHost .kTmp) st4
        have hws4 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st4 =
            lst'.length + 2 * (es s).length + (2 + (ea x).length) := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hSt, htot_init]
          simp [doubleBits_length]; omega
        have hlen4 : (st4.stk (.inl ScanK.kTmp)).length = 2 * (es s).length := by
          simp [st4, combineFamStk, hSt, doubleBits_length]
        rw [hws4, hlen4, ite_eq_left_iff.mpr (fun h => absurd (Or.inl hcondTmp) h), add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [st4, hSt, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k
            simp [st4, hSt, subIn3, combineFamStk, initList, Function.update, List.map_reverse,
              pairBitEnc, List.append_assoc]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK ScanK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [st4, subIn3, combineFamStk, initList, Function.update, hk, hne]
      -- Step 6: run M on (s, x)
      let outM := pairBitEnc (listBitEnc eb) es (ch, s')
      let st6 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt [] lst' [] out0)
          (Function.update (emptyFamStk subs) ()
            (haltList M.tm (outM.map M.outputAlphabet.invFun)).stk)⟩
      have r6 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) st5 (2 * M.timeOf (s, x) + 2) 0 S st6 := by
        rcases M.runs (s, x) with ⟨hM, hspM⟩
        have hr := runFamilyProg_spec (K := ScanK) (Γ := scanΓ) (σ := Scanσ)
          subs () ScanK.kIn ScanK.kOut (fun _ => prog) (none, false, false, true)
          (hSt [] lst' [] out0) hM hspM
        rw [hws_hSt] at hr
        exact hr.mono le_rfl le_rfl (by simp; dsimp only [S]; omega)
      -- Step 7: transfer M.k₁ -> kTmp
      let st7 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt [] lst' outM.reverse out0) (emptyFamStk subs)⟩
      have r7 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl ScanK.kTmp) M.outputAlphabet slOutSub)
          st6 (2 * outM.length + 2) 0 S st7 := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
          (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl ScanK.kTmp) Sum.inr_ne_inl
          M.outputAlphabet slOutSub st6
        have hws6 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st6 = lst'.length + outM.length := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hSt, htot_halt]
          simp [outM]
        have hlen6 : (st6.stk (.inr ⟨(), M.tm.k₁⟩)).length = outM.length := by
          simp [st6, combineFamStk, haltList, outM]
        rw [hws6, hlen6] at hr
        have hcond : (Sum.inr ⟨(), M.tm.k₁⟩ : FamK ScanK subs) ≠ .inl .kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK ScanK subs) ≠ .inl .kOut := ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inl hcond) h), add_zero] at hr
        have houtM_len : outM.length = 2 * (listBitEnc eb ch).length + 2 + (es s').length :=
          pairBitEnc_length (listBitEnc eb) es (ch, s')
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [st6, hSt, combineFamStk, haltList, Function.update, 
            Function.comp_def, Equiv.invFun_as_coe]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK ScanK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [st6, combineFamStk, haltList, emptyFamStk, Function.update, hk, hne]
      -- Step 8: transfer kTmp -> kState
      let st8 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt outM lst' [] out0) (emptyFamStk subs)⟩
      have r8 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kState) _root_.id (slHost .kTmp))
          st7 (2 * outM.length + 2) 0 S st8 := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
          (body := fun _ => prog) (.inl ScanK.kTmp) (.inl ScanK.kState) (by simp)
          _root_.id (slHost .kTmp) st7
        have hws7 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st7 = lst'.length + outM.length := by
          rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_hSt]; simp
        have hlen7 : (st7.stk (.inl ScanK.kTmp)).length = outM.length := by simp [st7, combineFamStk, hSt]
        rw [hws7, hlen7, ite_eq_left_iff.mpr (fun h => absurd (Or.inl hcondTmp) h), add_zero] at hr
        have houtM_len : outM.length = 2 * (listBitEnc eb ch).length + 2 + (es s').length :=
          pairBitEnc_length (listBitEnc eb) es (ch, s')
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [st7, hSt, combineFamStk, Function.update]
        · simp [st7, combineFamStk]
      -- Step 9: decodeHost kState -> kTmp (extracts ch reversed, leaves es s' on kState!)
      let st9 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt (es s') lst' (listBitEnc eb ch).reverse out0) (emptyFamStk subs)⟩
      have r9 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (decodeHost .kState .kTmp) st8 (2 * (listBitEnc eb ch).length + 4) 0 S st9 := by
        have houtM_len : outM.length = 2 * (listBitEnc eb ch).length + 2 + (es s').length :=
          pairBitEnc_length (listBitEnc eb) es (ch, s')
        have hr := hdecodeHost .kState .kTmp (by decide) true (hSt outM lst' [] out0)
          (listBitEnc eb ch) (es s') S rfl
          (by rw [hws_hSt]; simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte,
                List.length_nil, add_zero]; rw [houtM_len]; dsimp only [S]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [hSt, combineFamStk, Function.update]
        · simp [combineFamStk]
      -- Step 10: transfer kTmp -> kOut (prepends listBitEnc eb ch onto kOut!)
      let st10 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, true), none), combineFamStk subs
          (hSt (es s') lst' [] (listBitEnc eb (ch ++ acc))) (emptyFamStk subs)⟩
      have r10 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kOut) _root_.id (slHost .kTmp))
          st9 (2 * (listBitEnc eb ch).length + 2) 0 S st10 := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
          (body := fun _ => prog) (.inl ScanK.kTmp) (.inl ScanK.kOut) (by simp)
          _root_.id (slHost .kTmp) st9
        have hws9 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) st9 =
            (es s').length + lst'.length + (listBitEnc eb ch).length := by
          rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_hSt]; simp
        have hlen9 : (st9.stk (.inl ScanK.kTmp)).length = (listBitEnc eb ch).length := by
          simp [st9, combineFamStk, hSt]
        simp only [or_true, ↓reduceIte, add_zero, hws9, hlen9] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [st9, hSt, out0, combineFamStk, Function.update, listBitEnc_append]
        · simp [st9, combineFamStk]
      -- Step 11: peek kList
      let st11 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
        ⟨((none, false, false, !xs'.isEmpty), none), combineFamStk subs
          (hSt (es s') lst' [] (listBitEnc eb (ch ++ acc))) (emptyFamStk subs)⟩
      have hpeek : peekListAct.run st10 = st11 := by
        dsimp only [peekListAct, Action.run, st10, st11]
        have hstk : combineFamStk subs (hSt (es s') lst' [] (listBitEnc eb (ch ++ acc)))
            (emptyFamStk subs) (.inl ScanK.kList) = listBitEnc ea xs' := rfl
        rw [hstk, hhead_list]
      have r11 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act peekListAct)
          st10 1 0 S st11 := by
        rw [← hpeek]
        exact RunsWithin.act_le _ st10
          (by rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_hSt]; simp; omega)
          (by rw [hpeek, storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_hSt]; simp; omega)
      have rBody := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq r11)))))))))
      have rRest := ih s' (ch ++ acc) hxs'_len hSp_rest
      have hst11_eq : st11 = ⟨((none, false, false, !xs'.isEmpty), none), combineFamStk subs
          (fun k => match k with
            | .kState => es s' | .kList => listBitEnc ea xs'
            | .kOut => listBitEnc eb (ch ++ acc) | _ => [])
          (emptyFamStk subs)⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> rfl
        · rfl
      rw [← hst11_eq] at rRest
      have happ : (listScanRev step s' xs').2 ++ (ch ++ acc) =
          ((listScanRev step s' xs').2 ++ ch) ++ acc := by simp [List.append_assoc]
      rw [happ] at rRest
      have rLoop := RunsWithin.loop_true (f := fun v : Famσ Scanσ subs => v.1.2.2.2) rfl rBody rRest
      have houtM_len : outM.length = 2 * (listBitEnc eb ch).length + 2 + (es s').length :=
        pairBitEnc_length (listBitEnc eb) es (ch, s')
      have hst0_eq : st0 = ⟨((none, false, false, !(x :: xs').isEmpty), none), combineFamStk subs
          (fun k => match k with
            | .kState => es s | .kList => listBitEnc ea (x :: xs')
            | .kOut => listBitEnc eb acc | _ => [])
          (emptyFamStk subs)⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> rfl
        · rfl
      rw [hst0_eq] at rLoop
      simp only [listScanRev, listScanTime]
      exact rLoop.mono (by dsimp only [r, ch, s'] at *; omega) (by simp) (by simp)
  -- Init + Loop + Finish
  set ls0 := es p.1
  set lxs := listBitEnc ea p.2
  set res := listScanRev step p.1 p.2
  set lsf := es res.1
  set lys := listBitEnc eb res.2
  have hsf_le : 3 * lsf.length + 4 ≤ listScanSpace es ea eb step M.spaceOf p.1 p.2 := by
    have hgen : ∀ (xs : List α) (s : σ),
        3 * (es (listScanRev step s xs).1).length + 4 ≤ listScanSpace es ea eb step M.spaceOf s xs := by
      intro xs; induction xs with
      | nil => intro s; simp [listScanRev, listScanSpace]
      | cons x xs' ih =>
        intro s; simp only [listScanRev, listScanSpace]
        exact le_trans (ih (step (s, x)).2) (le_max_right _ _)
    exact hgen p.2 p.1
  let h5 : List Bool → List Bool → List Bool → List Bool → List Bool → (∀ k : ScanK, List Bool) :=
    fun ki ks kl kt ko k => match k with
      | .kIn => ki | .kState => ks | .kList => kl | .kTmp => kt | .kOut => ko
  have hws_h5 : ∀ v ki ks kl kt ko,
      storeWorkSpace ScanK.kIn ScanK.kOut (⟨v, h5 ki ks kl kt ko⟩ : Store scanΓ Scanσ) =
        ks.length + kl.length + kt.length := by
    intro v ki ks kl kt ko; rw [scan_storeWorkSpace]
  let i0 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 (doubleBits ls0 ++ [true, false] ++ lxs) [] [] [] []) (emptyFamStk subs)⟩
  let i1 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 lxs [] [] ls0.reverse []) (emptyFamStk subs)⟩
  let i2 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 lxs ls0 [] [] []) (emptyFamStk subs)⟩
  let i3 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 [] ls0 [] lxs.reverse []) (emptyFamStk subs)⟩
  let i4 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 [] ls0 lxs [] []) (emptyFamStk subs)⟩
  let i5 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, !p.2.isEmpty), none), combineFamStk subs
      (h5 [] ls0 lxs [] []) (emptyFamStk subs)⟩
  have hi0 : initStore (.inl ScanK.kIn) ((none, false, false, false), none)
      ((pairBitEnc es (listBitEnc ea) p).map (Equiv.refl Bool)) = i0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h5, combineFamStk, pairBitEnc, ls0, lxs]
    · simp [combineFamStk, emptyFamStk]
  have ri1 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (decodeHost .kIn .kTmp) i0 (2 * ls0.length + 4) 0 S i1 := by
    have hr := hdecodeHost .kIn .kTmp (by decide) false
      (h5 (doubleBits ls0 ++ [true, false] ++ lxs) [] [] [] []) ls0 lxs S rfl
      (by rw [hws_h5]; simp; dsimp only [S, ls0]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h5, combineFamStk, Function.update]
    · simp [combineFamStk]
  have ri2 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kState) _root_.id (slHost .kTmp))
      i1 (2 * ls0.length + 2) 0 S i2 := by
    have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
      (body := fun _ => prog) (.inl ScanK.kTmp) (.inl ScanK.kState) (by simp)
      _root_.id (slHost .kTmp) i1
    have hws1 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) i1 = ls0.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp
    have hlen1 : (i1.stk (.inl ScanK.kTmp)).length = ls0.length := by simp [i1, combineFamStk, h5]
    simp only [Sum.inl.injEq, ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws1, hlen1] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S, ls0]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [i1, h5, combineFamStk, Function.update]
    · simp [i1, combineFamStk]
  have ri3 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl ScanK.kIn) (.inl ScanK.kTmp) _root_.id (slHost .kIn))
      i2 (2 * lxs.length + 2) 0 S i3 := by
    have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
      (body := fun _ => prog) (.inl ScanK.kIn) (.inl ScanK.kTmp) (by simp)
      _root_.id (slHost .kIn) i2
    have hws2 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) i2 = ls0.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp
    have hlen2 : (i2.stk (.inl ScanK.kIn)).length = lxs.length := by simp [i2, combineFamStk, h5]
    have hcond : ¬ (((Sum.inl ScanK.kIn : FamK ScanK subs) ≠ .inl .kIn ∧
        (Sum.inl ScanK.kIn : FamK ScanK subs) ≠ .inl .kOut) ∨
        (Sum.inl ScanK.kTmp : FamK ScanK subs) = .inl .kIn ∨
        (Sum.inl ScanK.kTmp : FamK ScanK subs) = .inl .kOut) := by simp
    simp only [hcond, ↓reduceIte, hws2, hlen2] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S, ls0, lxs]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [i2, h5, combineFamStk, Function.update]
    · simp [i2, combineFamStk]
  have ri4 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kList) _root_.id (slHost .kTmp))
      i3 (2 * lxs.length + 2) 0 S i4 := by
    have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
      (body := fun _ => prog) (.inl ScanK.kTmp) (.inl ScanK.kList) (by simp)
      _root_.id (slHost .kTmp) i3
    have hws3 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) i3 = ls0.length + lxs.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp
    have hlen3 : (i3.stk (.inl ScanK.kTmp)).length = lxs.length := by simp [i3, combineFamStk, h5]
    simp only [Sum.inl.injEq, ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws3, hlen3] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S, ls0, lxs]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [i3, h5, combineFamStk, Function.update]
    · simp [i3, combineFamStk]
  have hpeek0 : peekListAct.run i4 = i5 := by
    dsimp only [peekListAct, Action.run, i4, i5]
    have hstk : combineFamStk subs (h5 [] ls0 lxs [] []) (emptyFamStk subs) (.inl ScanK.kList) =
        listBitEnc ea p.2 := rfl
    rw [hstk, hhead_list]
  have ri5 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act peekListAct)
      i4 1 0 S i5 := by
    rw [← hpeek0]
    exact RunsWithin.act_le _ i4
      (by rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp; dsimp only [S, ls0, lxs]; omega)
      (by rw [hpeek0, storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp; dsimp only [S, ls0, lxs]; omega)
  have rLoop := hmain p.2 p.1 [] le_rfl le_rfl
  rw [List.append_nil] at rLoop
  have hi5_eq : i5 = ⟨((none, false, false, !p.2.isEmpty), none), combineFamStk subs
      (fun k => match k with
        | .kState => es p.1 | .kList => listBitEnc ea p.2
        | .kOut => listBitEnc eb [] | _ => [])
      (emptyFamStk subs)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h5, ls0, lxs, listBitEnc, combineFamStk]
    · rfl
  rw [← hi5_eq] at rLoop
  let e0 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 [] lsf [] [] lys) (emptyFamStk subs)⟩
  let e1 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 [] lsf [] [] ([true, false] ++ lys)) (emptyFamStk subs)⟩
  let e2 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 [] [] [] (doubleBits lsf).reverse ([true, false] ++ lys)) (emptyFamStk subs)⟩
  let e3 : Store (FamΓ scanΓ subs) (Famσ Scanσ subs) :=
    ⟨((none, false, false, false), none), combineFamStk subs
      (h5 [] [] [] [] (doubleBits lsf ++ [true, false] ++ lys)) (emptyFamStk subs)⟩
  have he0_eq : (⟨((none, false, false, false), none), combineFamStk subs
      (fun k => match k with | .kState => es res.1 | .kOut => listBitEnc eb res.2 | _ => [])
      (emptyFamStk subs)⟩ : Store (FamΓ scanΓ subs) (Famσ Scanσ subs)) = e0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> rfl
    · rfl
  rw [he0_eq] at rLoop
  have hsepO : pushSepOutAct.run e0 = e1 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [e0, h5, combineFamStk, Function.update]
    · simp [e0, combineFamStk, Function.update]
  have re1 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog) (.act pushSepOutAct)
      e0 1 0 S e1 := by
    rw [← hsepO]
    exact RunsWithin.act_le _ e0
      (by rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp; omega)
      (by rw [hsepO, storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp; omega)
  have re2 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (dblPushHost .kState .kTmp) e1 (2 * lsf.length + 2) 0 S e2 := by
    have hr := hdblPushHost .kState .kTmp (by decide) false
      (h5 [] lsf [] [] ([true, false] ++ lys)) (emptyFamStk subs) S
      (by rw [hws_h5, totalFamSpace_empty]; simp [h5]; dsimp only [S]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h5, combineFamStk, Function.update]
    · simp [combineFamStk]
  have re3 : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (transferMapStackProg (.inl ScanK.kTmp) (.inl ScanK.kOut) _root_.id (slHost .kTmp))
      e2 (4 * lsf.length + 2) 0 S e3 := by
    have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut)
      (body := fun _ => prog) (.inl ScanK.kTmp) (.inl ScanK.kOut) (by simp)
      _root_.id (slHost .kTmp) e2
    have hws2 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut) e2 = 2 * lsf.length := by
      rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_h5]; simp [doubleBits_length]
    have hlen2 : (e2.stk (.inl ScanK.kTmp)).length = 2 * lsf.length := by
      simp [e2, combineFamStk, h5, doubleBits_length]
    simp only [or_true, ↓reduceIte, add_zero, hws2, hlen2] at hr
    refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [e2, h5, combineFamStk, Function.update]
    · simp [e2, combineFamStk]
  have he3 : e3 = haltStore (.inl ScanK.kOut) ((none, false, false, false), none)
      ((pairBitEnc es (listBitEnc eb) res).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [h5, combineFamStk, pairBitEnc, lsf, lys]
    · simp [combineFamStk, emptyFamStk]
  rw [hi0, ← he3]
  exact (ri1.seq (ri2.seq (ri3.seq (ri4.seq (ri5.seq (rLoop.seq (re1.seq (re2.seq re3)))))))).mono
    (by dsimp only [ls0, lxs, lsf, res]; omega) (by simp) (by simp)

lemma tmListScanStream_timeOf_le {σ α β : Type}
    {es : σ → List Bool} {ea : α → List Bool} {eb : β → List Bool}
    {step : σ × α → List β × σ}
    (M : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc eb) es) step) (p : σ × List α) :
    (tmListScanStream M).timeOf p ≤
      8 * (es p.1).length + 6 * (listBitEnc ea p.2).length +
        8 * (es (listScanRev step p.1 p.2).1).length +
        listScanTime es ea eb step M.timeOf p.1 p.2 + 32 := le_rfl

lemma tmListScanStream_spaceOf_le {σ α β : Type}
    {es : σ → List Bool} {ea : α → List Bool} {eb : β → List Bool}
    {step : σ × α → List β × σ}
    (M : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc eb) es) step) (p : σ × List α) :
    (tmListScanStream M).spaceOf p ≤
      3 * (es p.1).length + 2 * (listBitEnc ea p.2).length +
        2 * (es (listScanRev step p.1 p.2).1).length +
        (listBitEnc eb (listScanRev step p.1 p.2).2).length +
        listScanSpace es ea eb step M.spaceOf p.1 p.2 + 5 := by
  change (es p.1).length + (listBitEnc ea p.2).length +
      listScanSpace es ea eb step M.spaceOf p.1 p.2 + 0 + 1 +
      (pairBitEnc es (listBitEnc ea) p).length +
      (pairBitEnc es (listBitEnc eb) (listScanRev step p.1 p.2)).length ≤ _
  rw [pairBitEnc_length, pairBitEnc_length]; omega

/-! ### 1.5 `tmNatToUnits`, `tmKroneckerPack`, and `tmKroneckerUnpack` ($O(m B)$ time & space) -/

/-- Exact unary length of `listBitEnc unitEnc (List.replicate k ())`. -/
lemma listBitEnc_unitEnc_replicate (k : ℕ) :
    (listBitEnc unitEnc (List.replicate k ())).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, listBitEnc_cons_length, ih]
    simp [unitEnc]; omega

private def natToUnitsStepFn (k : ℕ) : (List Unit × ℕ) ⊕ List Unit :=
  if decide (k = 0) then .inr [] else .inl ([()], k - 1)

noncomputable def tmNatIsZeroLocal : TM2Spec natEnc boolBitEnc (fun n => decide (n = 0)) :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0)) tmNatEq

lemma tmNatIsZeroLocal_cost (n : ℕ) :
    tmNatIsZeroLocal.timeOf n ≤ 500 * ((natEnc n).length + 1) ∧
    tmNatIsZeroLocal.spaceOf n ≤ 60 * ((natEnc n).length + 1) := by
  set L := (natEnc n).length + 1
  dsimp only [tmNatIsZeroLocal]
  constructor
  · have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl (l := 3 * L)
      (by simp only [natEnc_length_zero, L]; omega)
    refine le_trans (comp_t _ tmNatEq n hp (tmNatEq_timeOf_le (n, 0)) (l := 6 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)) ?_
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_zero, L]; omega
  · have hp := pair_s_flat (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 0) n le_rfl le_rfl
      (l := 3 * L) (s := 20 * L)
      (by simp only [natEnc_length_zero, L]; omega)
      (by simp only [tm2Spec_id_spaceOf, L]; omega)
      (by simp only [tm2Spec_const_spaceOf, natEnc_length_zero, L]; omega)
    exact comp_s_flat _ tmNatEq n hp (tmNatEq_spaceOf_le (n, 0))
      (l := 6 * L) (s := 60 * L)
      (by simp only [pairBitEnc_length, natEnc_length_zero, boolBitEnc, List.length_singleton, L]; omega)
      (by omega) (by simp only [natEnc_length_zero, L]; omega)

private noncomputable def tmNatToUnitsStep :
    TM2Spec natEnc (sumBitEnc (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))
      natToUnitsStepFn :=
  let mDec := TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub
  let mCont := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const natEnc (listBitEnc unitEnc) [()]) mDec)
    (tmInl (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))
  let mDone := TM2Spec.comp
    (TM2Spec.const natEnc (listBitEnc unitEnc) [])
    (tmInr (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))
  let mRaw := TM2Spec.cond tmNatIsZeroLocal mDone mCont
  mRaw.weaken (fun _ => rfl) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

private lemma tmNatToUnitsStep_cost (k : ℕ) :
    tmNatToUnitsStep.timeOf k ≤ 12000 * ((natEnc k).length + 1) ∧
    tmNatToUnitsStep.spaceOf k ≤ 500 * ((natEnc k).length + 1) := by
  set L := (natEnc k).length + 1
  have hsubL : (natEnc (k - 1)).length ≤ (natEnc k).length := natEnc_length_sub_le k 1
  have hu1 : (listBitEnc unitEnc [()]).length = 2 := rfl
  have hu0 : (listBitEnc unitEnc []).length = 0 := rfl
  have hOutL : (sumBitEnc (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc)
      (natToUnitsStepFn k)).length ≤ L + 8 := by
    dsimp only [natToUnitsStepFn]
    by_cases hk : k = 0
    · simp only [hk, decide_true, ↓reduceIte, sumBitEnc, listBitEnc, List.length_cons, List.length_nil]; omega
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, sumBitEnc, pairBitEnc_length,
        List.length_cons, hu1]; omega
  dsimp only [tmNatToUnitsStep, TM2Spec.weaken]
  constructor
  · have hDec : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub).timeOf k ≤
        500 * L := by
      have hp := pair_t (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) k le_rfl le_rfl (l := 3 * L)
        (by simp only [natEnc_length_one, L]; omega)
      refine le_trans (comp_t _ tmNatSub k hp (tmNatSub_timeOf_le (k, 1)) (l := 6 * L)
        (by simp only [pairBitEnc_length, natEnc_length_one, L]; omega)) ?_
      simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, natEnc_length_one, L]; omega
    have hCont : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc (listBitEnc unitEnc) [()])
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub))
        (tmInl (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))).timeOf k ≤ 3500 * L := by
      have hp := pair_t (TM2Spec.const natEnc (listBitEnc unitEnc) [()]) _ k le_rfl hDec (l := 5 * L + 6)
        (by simp only [hu1, L]; omega)
      refine le_trans (comp_t _ (tmInl _ _) k hp (tmInl_timeOf_le _ _ _) (l := 12 * L + 16)
        (by simp only [sumBitEnc, pairBitEnc_length, List.length_cons, hu1, L]; omega)) ?_
      simp only [tm2Spec_const_timeOf, pairBitEnc_length, hu1, L]; omega
    have hDone : (TM2Spec.comp (TM2Spec.const natEnc (listBitEnc unitEnc) [])
        (tmInr (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))).timeOf k ≤ 200 * L := by
      refine le_trans (comp_t (TM2Spec.const natEnc (listBitEnc unitEnc) []) (tmInr _ _) k le_rfl
        (tmInr_timeOf_le _ _ _) (l := 3 * L + 4) (by simp only [sumBitEnc, hu0, List.length_cons, L]; omega)) ?_
      simp only [tm2Spec_const_timeOf, hu0, L]; omega
    refine le_trans (cond_t _ _ _ k (tmNatIsZeroLocal_cost k).1 (t1 := 3500 * L)
      (by split_ifs <;> omega) (l := 3 * L + 8)
      (by have : (sumBitEnc (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc)
            (if decide (k = 0) = true then Sum.inr [] else Sum.inl ([()], k - 1))).length ≤ L + 8 := hOutL
          dsimp only [L]; omega)) ?_
    omega
  · have hDec : (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub).spaceOf k ≤
        80 * L := by
      have hp := pair_s_flat (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1) k le_rfl le_rfl
        (l := 3 * L) (s := 20 * L) (by simp only [natEnc_length_one, L]; omega)
        (by simp only [tm2Spec_id_spaceOf, L]; omega)
        (by simp only [tm2Spec_const_spaceOf, natEnc_length_one, L]; omega)
      exact comp_s_flat _ tmNatSub k hp (tmNatSub_spaceOf_le (k, 1)) (l := 6 * L) (s := 80 * L)
        (by simp only [pairBitEnc_length, natEnc_length_one, L]; omega)
        (by omega) (by simp only [natEnc_length_one, L]; omega)
    have hCont : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const natEnc (listBitEnc unitEnc) [()])
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc natEnc 1)) tmNatSub))
        (tmInl (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))).spaceOf k ≤ 260 * L := by
      have hp := pair_s_flat (TM2Spec.const natEnc (listBitEnc unitEnc) [()]) _ k le_rfl hDec
        (l := 5 * L + 6) (s := 150 * L) (by simp only [hu1, L]; omega)
        (by simp only [tm2Spec_const_spaceOf, hu1, L]; omega) (by omega)
      exact comp_s_flat _ (tmInl _ _) k hp (tmInl_spaceOf_le _ _ _) (l := 12 * L + 16) (s := 260 * L)
        (by simp only [sumBitEnc, pairBitEnc_length, List.length_cons, hu1, L]; omega)
        (by omega) (by simp only [pairBitEnc_length, hu1, L]; omega)
    have hDone : (TM2Spec.comp (TM2Spec.const natEnc (listBitEnc unitEnc) [])
        (tmInr (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc))).spaceOf k ≤ 50 * L := by
      exact comp_s_flat (TM2Spec.const natEnc (listBitEnc unitEnc) []) (tmInr _ _) k le_rfl
        (tmInr_spaceOf_le _ _ _) (l := 3 * L + 4) (s := 50 * L)
        (by simp only [sumBitEnc, hu0, List.length_cons, L]; omega)
        (by simp only [tm2Spec_const_spaceOf, hu0, L]; omega)
        (by simp only [hu0, L]; omega)
    exact cond_s_flat _ _ _ k (tmNatIsZeroLocal_cost k).2 (sb := 260 * L)
      (by split_ifs <;> omega) (l := 3 * L + 8) (s := 500 * L)
      (by have : (sumBitEnc (pairBitEnc (listBitEnc unitEnc) natEnc) (listBitEnc unitEnc)
            (if decide (k = 0) = true then Sum.inr [] else Sum.inl ([()], k - 1))).length ≤ L + 8 := hOutL
          dsimp only [L]; omega)
      (by omega) (by omega)

/-- Stream `k ↦ List.replicate k ()` in $O((k + 1)(|k| + 1))$ time and $O(k + |k| + 1)$ space. -/
noncomputable def tmNatToUnits : TM2Spec natEnc (listBitEnc unitEnc) (fun k => List.replicate k ()) :=
  tmStreamBit (fun k => List.replicate k ()) tmNatToUnitsStep
    (fun k => (k + 1) * (25500 * ((natEnc k).length + 1)))
    (fun k => 500 * ((natEnc k).length + 1))
    (fun k => by
      set L := (natEnc k).length + 1
      refine bitStreamTrace_of_measure (fun j => j ≤ k) (fun j => j) (fun j => List.replicate j ())
        (25500 * L) (500 * L) (fun j hj => by
          have hjL : (natEnc j).length ≤ (natEnc k).length := natEnc_length_mono hj
          have hst := tmNatToUnitsStep_cost j
          have hsubL : (natEnc (j - 1)).length ≤ (natEnc k).length := le_trans (natEnc_length_sub_le j 1) hjL
          refine ⟨?_, by dsimp only [L]; omega, ?_⟩
          · by_cases hj0 : j = 0
            · subst hj0
              simp only [natToUnitsStepFn, decide_true, ↓reduceIte, listBitEnc, List.length_nil]
              dsimp only [L]; omega
            · simp only [natToUnitsStepFn, hj0, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hu1 : (listBitEnc unitEnc [()]).length = 2 := rfl
              rw [hu1]; dsimp only [L]; omega
          · dsimp only [natToUnitsStepFn]
            by_cases hj0 : j = 0
            · subst hj0; simp
            · simp only [hj0, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, ?_, by omega⟩
              cases j with
              | zero => exact absurd rfl hj0
              | succ m => simp [List.replicate_succ'])
        k le_rfl)

lemma tmNatToUnits_timeOf_le (k : ℕ) :
    tmNatToUnits.timeOf k ≤ 26000 * (k + 1) * ((natEnc k).length + 1) := by
  dsimp only [tmNatToUnits]; rw [tmStreamBit_timeOf]
  have h1 : (natEnc k).length + 1 ≤ (k + 1) * ((natEnc k).length + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (k + 1) * (25500 * ((natEnc k).length + 1)) = 25500 * ((k + 1) * ((natEnc k).length + 1)) := by ring
  have h3 : 26000 * (k + 1) * ((natEnc k).length + 1) = 26000 * ((k + 1) * ((natEnc k).length + 1)) := by ring
  omega

lemma tmNatToUnits_spaceOf_le (k : ℕ) :
    tmNatToUnits.spaceOf k ≤ 510 * ((natEnc k).length + 1) + 2 * k := by
  dsimp only [tmNatToUnits]; rw [tmStreamBit_spaceOf, listBitEnc_unitEnc_replicate]
  omega

attribute [irreducible] tmNatToUnits

/-! #### Kronecker Bit-Packing & Unpacking (`kroneckerPack`, `kroneckerUnpack`) -/

/-- Pad or truncate an LSB-first bit-list to exact width `B`. -/
def padBits (B : ℕ) (l : List Bool) : List Bool :=
  l.take B ++ List.replicate (B - l.length) false

lemma padBits_length (B : ℕ) (l : List Bool) : (padBits B l).length = B := by
  unfold padBits; simp; omega

lemma padBits_zero (l : List Bool) : padBits 0 l = [] := by simp [padBits]

lemma padBits_succ (B : ℕ) (l : List Bool) :
    padBits (B + 1) l = l.head?.getD false :: padBits B l.tail := by
  cases l with
  | nil => simp [padBits, List.replicate_succ]
  | cons b bs => simp [padBits]

lemma bitsToNat_padBits_natEnc (B n : ℕ) :
    bitsToNat (padBits B (natEnc n)) = n % 2 ^ B := by
  induction B generalizing n with
  | zero => simp [padBits, Nat.mod_one]
  | succ B ih =>
    rw [padBits_succ, bitsToNat_cons, natEnc_head?_eq, ← natEnc_div_two, ih (n / 2)]
    have hmod2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ, mul_comm]
    have hmod_mul : n % (2 * 2 ^ B) = n % 2 + 2 * ((n / 2) % 2 ^ B) := by
      have h1 := Nat.div_add_mod n 2
      have h2 := Nat.div_add_mod (n / 2) (2 ^ B)
      have h3 : n = 2 * 2 ^ B * ((n / 2) / 2 ^ B) + (n % 2 + 2 * ((n / 2) % 2 ^ B)) := by linarith
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ B) < 2 * 2 ^ B := by
        have hlt1 : n % 2 < 2 := Nat.mod_lt n (by decide)
        have hlt2 : (n / 2) % 2 ^ B < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
        omega
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hpow, hmod_mul]
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1]

lemma natEnc_drop_eq_div_pow (B n : ℕ) :
    (natEnc n).drop B = natEnc (n / 2 ^ B) := by
  induction B generalizing n with
  | zero => simp
  | succ B ih =>
    rw [← List.drop_tail, ← natEnc_div_two, ih (n / 2), Nat.div_div_eq_div_mul, ← pow_succ']

/-- Pure Kronecker packing at stride `B`: `∑_i (c_i % 2^B) * 2^(B * i)`. -/
def kroneckerPack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c % 2 ^ B + 2 ^ B * kroneckerPack B cs

/-- Pure Kronecker unpacking of `m` chunks at stride `B`. -/
def kroneckerUnpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, N => (N % 2 ^ B) :: kroneckerUnpack B m (N / 2 ^ B)

/-- Concatenation of `B`-bit padded LSB-first representations of `cs`. -/
def kroneckerBits (B : ℕ) : List ℕ → List Bool
  | [] => []
  | c :: cs => padBits B (natEnc c) ++ kroneckerBits B cs

lemma kroneckerBits_length (B : ℕ) (cs : List ℕ) :
    (kroneckerBits B cs).length = B * cs.length := by
  induction cs with
  | nil => simp [kroneckerBits]
  | cons c cs ih =>
    simp only [kroneckerBits, List.length_append, padBits_length, ih, List.length_cons]
    ring

lemma bitsToNat_kroneckerBits (B : ℕ) (cs : List ℕ) :
    bitsToNat (kroneckerBits B cs) = kroneckerPack B cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [kroneckerBits, kroneckerPack, bitsToNat_append, padBits_length,
      bitsToNat_padBits_natEnc, ih]

lemma stripLeadingFalse_kroneckerBits_rev (B : ℕ) (cs : List ℕ) :
    (stripLeadingFalse (kroneckerBits B cs).reverse).reverse = natEnc (kroneckerPack B cs) := by
  rw [stripLeadingFalse_reverse, ← natEnc_bitsToNat, bitsToNat_kroneckerBits]

lemma kroneckerUnpack_length (B m N : ℕ) : (kroneckerUnpack B m N).length = m := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih => simp [kroneckerUnpack, ih]

lemma kroneckerUnpack_getElem (B m N i : ℕ) (hi : i < m) :
    (kroneckerUnpack B m N)[i]'(by rw [kroneckerUnpack_length]; exact hi) =
      (N / 2 ^ (i * B)) % 2 ^ B := by
  induction m generalizing N i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [kroneckerUnpack]
    | succ j =>
      simp only [kroneckerUnpack, List.getElem_cons_succ]
      rw [ih (N / 2 ^ B) j (by omega), Nat.div_div_eq_div_mul, ← pow_add]
      have hexp : B + j * B = (j + 1) * B := by ring
      rw [hexp]

lemma kroneckerPack_lt_pow (B : ℕ) (cs : List ℕ) :
    kroneckerPack B cs < 2 ^ (B * cs.length) := by
  rw [← bitsToNat_kroneckerBits, ← kroneckerBits_length B cs]
  exact bitsToNat_lt_two_pow _

lemma natEnc_length_kroneckerPack_le (B : ℕ) (cs : List ℕ) :
    (natEnc (kroneckerPack B cs)).length ≤ B * cs.length := by
  rw [natEnc_length, Nat.size_le]
  exact kroneckerPack_lt_pow B cs

lemma kroneckerUnpack_mem_lt {B m N c : ℕ} (hc : c ∈ kroneckerUnpack B m N) :
    c < 2 ^ B := by
  induction m generalizing N with
  | zero => simp [kroneckerUnpack] at hc
  | succ m ih =>
    simp only [kroneckerUnpack, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact Nat.mod_lt N (Nat.two_pow_pos B)
    · exact ih hrest

lemma listBitEnc_kroneckerUnpack_length_le (B m N : ℕ) :
    (listBitEnc natEnc (kroneckerUnpack B m N)).length ≤ m * (2 * B + 2) := by
  have h := listBitEnc_length_le_mul natEnc (xs := kroneckerUnpack B m N) (W := B)
    (fun c hc => by rw [natEnc_length, Nat.size_le]; exact kroneckerUnpack_mem_lt hc)
  rw [kroneckerUnpack_length] at h
  exact h

/-- Helper `StackProg` that strips leading `false` bits from `stk` (top of stack). -/
private def stripLeadFalseProg {K P σ : Type} (stk : K) (sl : Slot σ Bool) :
    Prog P (fun _ : K => Bool) σ :=
  let peekAct : Action (fun _ : K => Bool) σ := .peek stk sl.set .done
  let popPeekAct : Action (fun _ : K => Bool) σ :=
    .pop stk (fun v _ => v) (.peek stk sl.set .done)
  .seq (.act peekAct)
       (.seq (.loop (fun v => sl.get v == some false) (.act popPeekAct))
             (.act (.load (fun v => sl.set v none) .done)))

private lemma stripLeadFalseProg_noPush {K P σ : Type} (stk k : K) (sl : Slot σ Bool) :
    (stripLeadFalseProg (P := P) stk sl).noPush k :=
  ⟨trivial, ⟨trivial, trivial⟩⟩

private lemma stripLeadFalseProg_noPop {K P σ : Type} (stk k : K) (hne : stk ≠ k) (sl : Slot σ Bool) :
    (stripLeadFalseProg (P := P) stk sl).noPop k :=
  ⟨trivial, ⟨⟨hne, trivial⟩, trivial⟩⟩

private lemma stripLeadFalseProg_spec {K P σ : Type} [DecidableEq K] [Fintype K]
    {k₀ k₁ : K} {body : P → Prog P (fun _ : K => Bool) σ}
    (stk : K) (sl : Slot σ Bool) (s : Store (fun _ : K => Bool) σ) :
    RunsWithin k₀ k₁ body (stripLeadFalseProg stk sl) s
      (2 * (s.stk stk).length + 3) 0 (storeWorkSpace k₀ k₁ s)
      ⟨sl.set s.var none, Function.update s.stk stk (stripLeadingFalse (s.stk stk))⟩ := by
  set S := storeWorkSpace k₀ k₁ s
  let peekAct : Action (fun _ : K => Bool) σ := .peek stk sl.set .done
  let popPeekAct : Action (fun _ : K => Bool) σ :=
    .pop stk (fun v _ => v) (.peek stk sl.set .done)
  have hloop : ∀ (rem : List Bool), rem.length ≤ (s.stk stk).length →
      RunsWithin k₀ k₁ body (.loop (fun v => sl.get v == some false) (.act popPeekAct))
        ⟨sl.set s.var rem.head?, Function.update s.stk stk rem⟩
        (2 * rem.length + 1) 0 S
        ⟨sl.set s.var (stripLeadingFalse rem).head?, Function.update s.stk stk (stripLeadingFalse rem)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro hlen
      let st : Store (fun _ : K => Bool) σ := ⟨sl.set s.var none, Function.update s.stk stk []⟩
      have hw : storeWorkSpace k₀ k₁ st ≤ S := storeWorkSpace_update_of_le s _ stk [] hlen
      simpa [stripLeadingFalse, st] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
          (f := fun v : σ => sl.get v == some false) (p := .act popPeekAct) (s := st)
          (by simp [st, sl.get_set])).mono le_rfl le_rfl hw
    | cons b bs ih =>
      intro hlen
      cases b with
      | true =>
        let st : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var (some true), Function.update s.stk stk (true :: bs)⟩
        have hw : storeWorkSpace k₀ k₁ st ≤ S := storeWorkSpace_update_of_le s _ stk (true :: bs) hlen
        simpa [stripLeadingFalse, st] using
          (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
            (f := fun v : σ => sl.get v == some false) (p := .act popPeekAct) (s := st)
            (by simp [st, sl.get_set])).mono (by omega) le_rfl hw
      | false =>
        let st0 : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var (some false), Function.update s.stk stk (false :: bs)⟩
        let st1 : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var bs.head?, Function.update s.stk stk bs⟩
        have hrun : popPeekAct.run st0 = st1 := by
          dsimp only [popPeekAct, Action.run, st0, st1]
          simp only [Function.update_self, List.tail_cons, Function.update_idem, sl.set_set]
        have hw0 : storeWorkSpace k₀ k₁ st0 ≤ S := storeWorkSpace_update_of_le s _ stk (false :: bs) hlen
        have hw1 : storeWorkSpace k₀ k₁ st1 ≤ S :=
          storeWorkSpace_update_of_le s _ stk bs (by simp at hlen; omega)
        have r1 : RunsWithin k₀ k₁ body (.act popPeekAct) st0 1 0 S st1 := by
          rw [← hrun]; exact RunsWithin.act_le _ st0 hw0 (by rw [hrun]; exact hw1)
        have rRest := ih (by simp at hlen; omega)
        have hcond : (sl.get st0.var == some false) = true := by simp [st0, sl.get_set]
        simpa [stripLeadingFalse, st0] using (RunsWithin.loop_true hcond r1 rRest).mono (by simp; omega) (by simp) (by simp)
  let s1 : Store (fun _ : K => Bool) σ := ⟨sl.set s.var (s.stk stk).head?, Function.update s.stk stk (s.stk stk)⟩
  have hpeek : peekAct.run s = s1 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hj : j = stk <;> simp [Function.update, hj]
  have r0 : RunsWithin k₀ k₁ body (.act peekAct) s 1 0 S s1 := by
    rw [← hpeek]; exact RunsWithin.act_le _ s le_rfl (by rw [hpeek]; exact storeWorkSpace_update_of_le s _ stk (s.stk stk) le_rfl)
  have r1 := hloop (s.stk stk) le_rfl
  let s2 : Store (fun _ : K => Bool) σ :=
    ⟨sl.set s.var (stripLeadingFalse (s.stk stk)).head?, Function.update s.stk stk (stripLeadingFalse (s.stk stk))⟩
  let s3 : Store (fun _ : K => Bool) σ :=
    ⟨sl.set s.var none, Function.update s.stk stk (stripLeadingFalse (s.stk stk))⟩
  have hclr : (Action.load (Γ := fun _ : K => Bool) (σ := σ) (fun v => sl.set v none) .done).run s2 = s3 := by
    simp [Action.run, s2, s3, sl.set_set]
  have hlen_strip : (stripLeadingFalse (s.stk stk)).length ≤ (s.stk stk).length := by
    have hgen : ∀ l : List Bool, (stripLeadingFalse l).length ≤ l.length := by
      intro l; induction l with
      | nil => simp [stripLeadingFalse]
      | cons b bs ih => (cases b <;> simp [stripLeadingFalse]); omega
    exact hgen _
  have r2 : RunsWithin k₀ k₁ body (.act (.load (fun v => sl.set v none) .done)) s2 1 0 S s3 := by
    rw [← hclr]
    exact RunsWithin.act_le _ s2 (storeWorkSpace_update_of_le s _ stk _ hlen_strip)
      (by rw [hclr]; exact storeWorkSpace_update_of_le s _ stk _ hlen_strip)
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

/-! #### `tmKroneckerPackRaw` and `tmKroneckerPack` -/

private inductive PackK | kIn | kCnt | kCnt2 | kList | kElem | kBuf | kOut deriving DecidableEq
private instance : Fintype PackK where
  elems := {.kIn, .kCnt, .kCnt2, .kList, .kElem, .kBuf, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def packΓ : PackK → Type := fun _ => Bool
private abbrev Packσ := Option Bool × Bool × Bool × Bool

private def packLens : ScanLens Packσ where
  getOpt v := v.1
  getFlag v := v.2.1
  getTag v := v.2.2.1
  setAll v o f t := (o, f, t, v.2.2.2)
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private lemma pack_storeWorkSpace (st : Store packΓ Packσ) :
    storeWorkSpace PackK.kIn PackK.kOut st =
      (st.stk PackK.kCnt).length + (st.stk PackK.kCnt2).length +
        (st.stk PackK.kList).length + (st.stk PackK.kElem).length + (st.stk PackK.kBuf).length := by
  have hfilt : (Finset.univ.filter (fun k : PackK => k ≠ PackK.kIn ∧ k ≠ PackK.kOut)) =
      {.kCnt, .kCnt2, .kList, .kElem, .kBuf} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  omega

/-- Raw Kronecker packer taking unary width `List.replicate B ()` and coefficient list `cs`. -/
private noncomputable def tmKroneckerPackRaw :
    TM2Spec (pairBitEnc (listBitEnc unitEnc) (listBitEnc natEnc)) natEnc
      (fun p => kroneckerPack p.1.length p.2) := by
  let peekListAct : Action packΓ Packσ :=
    .peek PackK.kList (fun v o => (none, false, false, o.isSome)) .done
  let peekCntAct : Action packΓ Packσ :=
    .peek PackK.kCnt (fun v o => (none, o.isSome, false, v.2.2.2)) .done
  let padStepAct : Action packΓ Packσ :=
    .pop PackK.kCnt (fun v _ => v)
      (.pop PackK.kCnt (fun v _ => v)
        (.push PackK.kCnt2 (fun _ => true)
          (.push PackK.kCnt2 (fun _ => false)
            (.pop PackK.kElem (fun v o => (o, v.2.1, false, v.2.2.2))
              (.push PackK.kBuf (fun v => v.1.getD false)
                (.peek PackK.kCnt (fun v o => (none, o.isSome, false, v.2.2.2)) .done))))))
  let bodyProg : Prog Unit packΓ Packσ :=
    .seq (decodeDoubleBlockProg PackK.kList PackK.kCnt2 true packLens)
    (.seq (transferMapStackProg PackK.kCnt2 PackK.kElem _root_.id packLens.toSlot)
    (.seq (.act peekCntAct)
    (.seq (.loop (fun v => v.2.1) (.act padStepAct))
    (.seq (clearStackProg PackK.kElem packLens.toSlot)
    (.seq (transferMapStackProg PackK.kCnt2 PackK.kCnt _root_.id packLens.toSlot)
          (.act peekListAct))))))
  let prog : Prog Unit packΓ Packσ :=
    .seq (decodeDoubleBlockProg PackK.kIn PackK.kCnt2 true packLens)
    (.seq (transferMapStackProg PackK.kCnt2 PackK.kCnt _root_.id packLens.toSlot)
    (.seq (transferMapStackProg PackK.kIn PackK.kCnt2 _root_.id packLens.toSlot)
    (.seq (transferMapStackProg PackK.kCnt2 PackK.kList _root_.id packLens.toSlot)
    (.seq (.act peekListAct)
    (.seq (.loop (fun v => v.2.2.2) bodyProg)
    (.seq (stripLeadFalseProg PackK.kBuf packLens.toSlot)
    (.seq (transferMapStackProg PackK.kBuf PackK.kOut _root_.id packLens.toSlot)
          (clearStackProg PackK.kCnt packLens.toSlot))))))))
  refine TM2Spec.of_stackProg (K := PackK) (Γ := packΓ) (σ := Packσ) (P := Unit)
    (pairBitEnc (listBitEnc unitEnc) (listBitEnc natEnc)) natEnc
    (fun p => kroneckerPack p.1.length p.2) .kIn .kOut (none, false, false, false)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨trivial,
        ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
        ⟨clearStackProg_noPush _ _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
         trivial⟩⟩⟩⟩⟩⟩,
      ⟨stripLeadFalseProg_noPush _ _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       clearStackProg_noPush _ _ _⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨trivial,
        ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
        ⟨clearStackProg_noPop _ _ (by decide) _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
         trivial⟩⟩⟩⟩⟩⟩,
      ⟨stripLeadFalseProg_noPop _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       clearStackProg_noPop _ _ (by decide) _⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p => 18 * (p.1.length + 1) * (p.2.length + 1) + 12 * (listBitEnc natEnc p.2).length + 30)
    0
    (fun p => 2 * p.1.length + (listBitEnc natEnc p.2).length + p.1.length * p.2.length + 4)
    (fun p => ?_)
  set B := p.1.length
  set cs := p.2
  have hp1_eq : p.1 = List.replicate B () := by
    have : ∀ l : List Unit, l = List.replicate l.length () := by
      intro l; induction l with
      | nil => rfl
      | cons u us ih => cases u; rw [List.length_cons, List.replicate_succ, ← ih]
    exact this p.1
  have hunit_enc : ∀ k : ℕ, listBitEnc unitEnc (List.replicate k ()) =
      (List.replicate k [true, false]).flatten := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, listBitEnc, doubleBits, List.nil_append,
        List.flatten_cons, ih]
  set cntBits := (List.replicate B [true, false]).flatten
  have hcntBits_eq : listBitEnc unitEnc p.1 = cntBits := by rw [hp1_eq, hunit_enc]
  have hcntBits_len : cntBits.length = 2 * B := by rw [← hcntBits_eq, hp1_eq, listBitEnc_unitEnc_replicate]
  have hrev_cnt : ∀ k : ℕ, ((List.replicate k [true, false]).flatten).reverse =
      (List.replicate k [false, true]).flatten := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
        List.replicate_succ', List.flatten_append]
      simp
  set S : ℕ := 2 * B + (listBitEnc natEnc cs).length + B * cs.length + 4
  have hhead_list : ∀ zs : List ℕ, (listBitEnc natEnc zs).head?.isSome = !zs.isEmpty := by
    intro zs; cases zs with
    | nil => rfl
    | cons z zs' =>
      have hne : listBitEnc natEnc (z :: zs') ≠ [] := by simp [listBitEnc]
      cases h : listBitEnc natEnc (z :: zs') with
      | nil => exact absurd h hne
      | cons b bs => rfl
  -- Inner loop: pad `k` bits from `elem` onto `buf`, moving `k` pairs from `kCnt` to `kCnt2` (reversed)!
  have hpadLoop : ∀ (k : ℕ) (acc2 elem buf lst : List Bool),
      acc2.length = 2 * (B - k) → k ≤ B →
      2 * B + lst.length + elem.length + buf.length + k ≤ S →
      RunsWithin PackK.kIn PackK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act padStepAct))
        ⟨(none, decide (0 < k), false, true), fun j => match j with
          | .kCnt => (List.replicate k [true, false]).flatten
          | .kCnt2 => acc2 | .kList => lst | .kElem => elem | .kBuf => buf | _ => []⟩
        (2 * k + 1) 0 S
        ⟨(none, false, false, true), fun j => match j with
          | .kCnt2 => (List.replicate k [false, true]).flatten ++ acc2
          | .kList => lst | .kElem => elem.drop k
          | .kBuf => (padBits k elem).reverse ++ buf | _ => []⟩ := by
    intro k
    induction k with
    | zero =>
      intro acc2 elem buf lst _ _ hS
      let st : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => acc2 | .kList => lst | .kElem => elem | .kBuf => buf | _ => []⟩
      have hw : storeWorkSpace PackK.kIn PackK.kOut st ≤ S := by
        rw [pack_storeWorkSpace]; simp [st]; omega
      have hst_in : (⟨(none, decide (0 < 0), false, true), fun j => match j with
          | .kCnt => (List.replicate 0 [true, false]).flatten
          | .kCnt2 => acc2 | .kList => lst | .kElem => elem | .kBuf => buf | _ => []⟩ : Store packΓ Packσ) = st := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> rfl
      have hst_out : st = ⟨(none, false, false, true), fun j => match j with
          | .kCnt2 => (List.replicate 0 [false, true]).flatten ++ acc2
          | .kList => lst | .kElem => elem.drop 0
          | .kBuf => (padBits 0 elem).reverse ++ buf | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [padBits]
      rw [hst_in, ← hst_out]
      exact (RunsWithin.loop_false (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
        (f := fun v : Packσ => v.2.1) (p := .act padStepAct) (s := st) rfl).mono le_rfl le_rfl hw
    | succ m ih =>
      intro acc2 elem buf lst hacc2 hmB hS
      let st0 : Store packΓ Packσ := ⟨(none, true, false, true), fun j => match j with
        | .kCnt => true :: false :: (List.replicate m [true, false]).flatten
        | .kCnt2 => acc2 | .kList => lst | .kElem => elem | .kBuf => buf | _ => []⟩
      let st1 : Store packΓ Packσ := ⟨(none, decide (0 < m), false, true), fun j => match j with
        | .kCnt => (List.replicate m [true, false]).flatten
        | .kCnt2 => false :: true :: acc2 | .kList => lst
        | .kElem => elem.tail | .kBuf => elem.head?.getD false :: buf | _ => []⟩
      have hhead_cnt : ((List.replicate m [true, false]).flatten).head?.isSome = decide (0 < m) := by
        cases m <;> simp [List.replicate_succ]
      have hrun : padStepAct.run st0 = st1 := by
        dsimp only [padStepAct, Action.run, st0, st1]
        simp only [List.tail_cons, Function.update_self,
          Function.update_of_ne (by decide : PackK.kCnt ≠ PackK.kCnt2),
          Function.update_of_ne (by decide : PackK.kCnt ≠ PackK.kElem),
          Function.update_of_ne (by decide : PackK.kCnt ≠ PackK.kBuf),
          Function.update_of_ne (by decide : PackK.kElem ≠ PackK.kCnt2),
          Function.update_of_ne (by decide : PackK.kElem ≠ PackK.kCnt),
          hhead_cnt]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [Function.update]
      have hrep_len : ((List.replicate m [true, false]).flatten).length = 2 * m := by
        rw [← hunit_enc, listBitEnc_unitEnc_replicate]
      have hw0 : storeWorkSpace PackK.kIn PackK.kOut st0 ≤ S := by
        rw [pack_storeWorkSpace]; simp [st0, hrep_len]; omega
      have htl : elem.tail.length ≤ elem.length := by cases elem <;> simp
      have hw1 : storeWorkSpace PackK.kIn PackK.kOut st1 ≤ S := by
        rw [pack_storeWorkSpace]; simp [st1, hrep_len]; omega
      have r1 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog) (.act padStepAct) st0 1 0 S st1 := by
        rw [← hrun]; exact RunsWithin.act_le _ st0 hw0 (by rw [hrun]; exact hw1)
      have rRest := ih (false :: true :: acc2) elem.tail (elem.head?.getD false :: buf) lst
        (by simp; omega) (by omega) (by simp; omega)
      have hdrop : elem.tail.drop m = elem.drop (m + 1) := List.drop_tail
      have hpad : (padBits m elem.tail).reverse ++ elem.head?.getD false :: buf =
          (padBits (m + 1) elem).reverse ++ buf := by
        rw [padBits_succ, List.reverse_cons, List.append_assoc]; rfl
      have hacc_app : (List.replicate m [false, true]).flatten ++ (false :: true :: acc2) =
          (List.replicate (m + 1) [false, true]).flatten ++ acc2 := by
        rw [List.replicate_succ', List.flatten_append]; simp [List.append_assoc]
      rw [hdrop, hpad, hacc_app] at rRest
      have rL := RunsWithin.loop_true (f := fun v : Packσ => v.2.1) rfl r1 rRest
      have hst0_eq : st0 = ⟨(none, decide (0 < m + 1), false, true), fun j => match j with
        | .kCnt => (List.replicate (m + 1) [true, false]).flatten
        | .kCnt2 => acc2 | .kList => lst | .kElem => elem | .kBuf => buf | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext j; cases j <;> simp [List.replicate_succ]
      rw [hst0_eq] at rL
      exact rL.mono (by omega) (by simp) (by simp)
  -- Outer loop over `rem : List ℕ`
  have houter : ∀ (rem : List ℕ) (buf : List Bool),
      (listBitEnc natEnc rem).length ≤ (listBitEnc natEnc cs).length →
      buf.length + B * rem.length ≤ B * cs.length →
      RunsWithin PackK.kIn PackK.kOut (fun _ => prog) (.loop (fun v => v.2.2.2) bodyProg)
        ⟨(none, false, false, !rem.isEmpty), fun j => match j with
          | .kCnt => cntBits | .kList => listBitEnc natEnc rem | .kBuf => buf | _ => []⟩
        (10 * (B + 1) * rem.length + 6 * (listBitEnc natEnc rem).length + 4) 0 S
        ⟨(none, false, false, false), fun j => match j with
          | .kCnt => cntBits | .kBuf => (kroneckerBits B rem).reverse ++ buf | _ => []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro buf _ hbuf
      let st : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
        | .kCnt => cntBits | .kBuf => buf | _ => []⟩
      have hw : storeWorkSpace PackK.kIn PackK.kOut st ≤ S := by
        rw [pack_storeWorkSpace]; simp [st, hcntBits_len]; dsimp only [S, B, cs] at *; omega
      have hst_in : (⟨(none, false, false, !(([] : List ℕ).isEmpty)), fun j => match j with
          | .kCnt => cntBits | .kList => listBitEnc natEnc [] | .kBuf => buf | _ => []⟩ : Store packΓ Packσ) = st := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [listBitEnc]
      have hst_out : st = ⟨(none, false, false, false), fun j => match j with
          | .kCnt => cntBits | .kBuf => (kroneckerBits B []).reverse ++ buf | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [kroneckerBits]
      rw [hst_in, ← hst_out]
      have hr := RunsWithin.loop_false (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
        (f := fun v : Packσ => v.2.2.2) (p := bodyProg) (s := st) rfl
      exact hr.mono (by simp [listBitEnc]) le_rfl hw
    | cons c rem' ih =>
      intro buf hremLen hbuf
      have hconsLen : (listBitEnc natEnc (c :: rem')).length =
          2 * (natEnc c).length + 2 + (listBitEnc natEnc rem').length :=
        listBitEnc_cons_length natEnc c rem'
      have hbuf' : buf.length + B + B * rem'.length ≤ B * cs.length := by
        simp only [List.length_cons] at hbuf; nlinarith
      let st0 : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt => cntBits | .kList => listBitEnc natEnc (c :: rem') | .kBuf => buf | _ => []⟩
      let st1 : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt => cntBits | .kCnt2 => (natEnc c).reverse | .kList => listBitEnc natEnc rem'
        | .kBuf => buf | _ => []⟩
      let st2 : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt => cntBits | .kList => listBitEnc natEnc rem' | .kElem => natEnc c
        | .kBuf => buf | _ => []⟩
      let st3 : Store packΓ Packσ := ⟨(none, decide (0 < B), false, true), fun j => match j with
        | .kCnt => cntBits | .kList => listBitEnc natEnc rem' | .kElem => natEnc c
        | .kBuf => buf | _ => []⟩
      let st4 : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kList => listBitEnc natEnc rem' | .kElem => (natEnc c).drop B
        | .kBuf => (padBits B (natEnc c)).reverse ++ buf | _ => []⟩
      let st5 : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kList => listBitEnc natEnc rem'
        | .kBuf => (padBits B (natEnc c)).reverse ++ buf | _ => []⟩
      let st6 : Store packΓ Packσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt => cntBits | .kList => listBitEnc natEnc rem'
        | .kBuf => (padBits B (natEnc c)).reverse ++ buf | _ => []⟩
      let st7 : Store packΓ Packσ := ⟨(none, false, false, !rem'.isEmpty), fun j => match j with
        | .kCnt => cntBits | .kList => listBitEnc natEnc rem'
        | .kBuf => (padBits B (natEnc c)).reverse ++ buf | _ => []⟩
      have r1 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
          (decodeDoubleBlockProg PackK.kList PackK.kCnt2 true packLens) st0 (2 * (natEnc c).length + 4) 0 S st1 := by
        have hr := decodeDoubleBlockProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
          PackK.kList PackK.kCnt2 true (by decide) packLens st0 (natEnc c) (listBitEnc natEnc rem') rfl
        have hws : storeWorkSpace PackK.kIn PackK.kOut st0 ≤ S := by
          rw [pack_storeWorkSpace]; simp [st0, hcntBits_len]; dsimp only [S]; omega
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st0, Function.update]
      have r2 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
          (transferMapStackProg PackK.kCnt2 PackK.kElem _root_.id packLens.toSlot) st1
          (2 * (natEnc c).length + 2) 0 S st2 := by
        have hr := transferMapStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
          PackK.kCnt2 PackK.kElem (by decide) _root_.id packLens.toSlot st1
        have hws : storeWorkSpace PackK.kIn PackK.kOut st1 ≤ S := by
          rw [pack_storeWorkSpace]; simp [st1, hcntBits_len]; dsimp only [S]; omega
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp [st1]) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st1, Function.update]
      have hheadB : cntBits.head?.isSome = decide (0 < B) := by
        dsimp only [cntBits]; cases B <;> simp [List.replicate_succ]
      have hpeekC : peekCntAct.run st2 = st3 := by
        dsimp only [peekCntAct, Action.run, st2, st3]; rw [hheadB]
      have r3 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog) (.act peekCntAct) st2 1 0 S st3 := by
        rw [← hpeekC]
        exact RunsWithin.act_le _ st2
          (by rw [pack_storeWorkSpace]; simp [st2, hcntBits_len]; dsimp only [S]; omega)
          (by rw [hpeekC, pack_storeWorkSpace]; simp [st3, hcntBits_len]; dsimp only [S]; omega)
      have r4 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
          (.loop (fun v => v.2.1) (.act padStepAct)) st3 (2 * B + 1) 0 S st4 := by
        have hr := hpadLoop B [] (natEnc c) buf (listBitEnc natEnc rem') (by simp) le_rfl
          (by dsimp only [S]; omega)
        rw [List.append_nil, ← hrev_cnt B] at hr
        have hs3 : (⟨(none, decide (0 < B), false, true), fun j => match j with
            | .kCnt => (List.replicate B [true, false]).flatten | .kCnt2 => []
            | .kList => listBitEnc natEnc rem' | .kElem => natEnc c | .kBuf => buf | _ => []⟩ : Store packΓ Packσ) = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; cases j <;> rfl
        have hs4 : (⟨(none, false, false, true), fun j => match j with
            | .kCnt2 => cntBits.reverse | .kList => listBitEnc natEnc rem'
            | .kElem => (natEnc c).drop B | .kBuf => (padBits B (natEnc c)).reverse ++ buf | _ => []⟩ : Store packΓ Packσ) = st4 := rfl
        rw [hs3] at hr
        exact runsWithin_congr_end hr hs4
      have r5 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
          (clearStackProg PackK.kElem packLens.toSlot) st4 (2 * (natEnc c).length + 2) 0 S st5 := by
        have hr := clearStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
          PackK.kElem packLens.toSlot st4
        have hdrop_le : ((natEnc c).drop B).length ≤ (natEnc c).length := by simp
        have hws : storeWorkSpace PackK.kIn PackK.kOut st4 ≤ S := by
          rw [pack_storeWorkSpace]; simp [st4, hcntBits_len, padBits_length]; dsimp only [S]; omega
        refine runsWithin_congr_end (hr.mono (by simp [st4]) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st4, Function.update]
      have r6 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
          (transferMapStackProg PackK.kCnt2 PackK.kCnt _root_.id packLens.toSlot) st5
          (4 * B + 2) 0 S st6 := by
        have hr := transferMapStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
          PackK.kCnt2 PackK.kCnt (by decide) _root_.id packLens.toSlot st5
        have hws : storeWorkSpace PackK.kIn PackK.kOut st5 ≤ S := by
          rw [pack_storeWorkSpace]; simp [st5, hcntBits_len, padBits_length]; dsimp only [S]; omega
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp [st5, hcntBits_len]; omega) le_rfl hws)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st5, Function.update]
      have hpeekL : peekListAct.run st6 = st7 := by
        dsimp only [peekListAct, Action.run, st6, st7]; rw [hhead_list]
      have r7 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog) (.act peekListAct) st6 1 0 S st7 := by
        rw [← hpeekL]
        exact RunsWithin.act_le _ st6
          (by rw [pack_storeWorkSpace]; simp [st6, hcntBits_len, padBits_length]; dsimp only [S]; omega)
          (by rw [hpeekL, pack_storeWorkSpace]; simp [st7, hcntBits_len, padBits_length]; dsimp only [S]; omega)
      have rBody := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
      have rRest := ih ((padBits B (natEnc c)).reverse ++ buf) (by omega)
        (by simp [padBits_length]; omega)
      have happ : (kroneckerBits B rem').reverse ++ ((padBits B (natEnc c)).reverse ++ buf) =
          (kroneckerBits B (c :: rem')).reverse ++ buf := by
        simp [kroneckerBits, List.reverse_append, List.append_assoc]
      rw [happ] at rRest
      have rLoop := RunsWithin.loop_true (f := fun v : Packσ => v.2.2.2) rfl rBody rRest
      have hst0_eq : st0 = ⟨(none, false, false, !(c :: rem').isEmpty), fun j => match j with
        | .kCnt => cntBits | .kList => listBitEnc natEnc (c :: rem') | .kBuf => buf | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext j; cases j <;> simp
      rw [hst0_eq] at rLoop
      have hmul : 10 * (B + 1) * (c :: rem').length = 10 * (B + 1) * rem'.length + 10 * (B + 1) := by
        simp only [List.length_cons]; ring
      exact rLoop.mono (by omega) (by simp) (by simp)
  -- Assemble init + outer loop + strip + transfer + clear kCnt
  set lcs := listBitEnc natEnc cs
  let i0 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => doubleBits cntBits ++ [true, false] ++ lcs | _ => []⟩
  let i1 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => lcs | .kCnt2 => cntBits.reverse | _ => []⟩
  let i2 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => lcs | .kCnt => cntBits | _ => []⟩
  let i3 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kCnt2 => lcs.reverse | _ => []⟩
  let i4 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kList => lcs | _ => []⟩
  let i5 : Store packΓ Packσ := ⟨(none, false, false, !cs.isEmpty), fun j => match j with
    | .kCnt => cntBits | .kList => lcs | _ => []⟩
  have hi0 : initStore PackK.kIn (none, false, false, false)
      ((pairBitEnc (listBitEnc unitEnc) (listBitEnc natEnc) p).map (Equiv.refl Bool)) = i0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp [pairBitEnc, hcntBits_eq, lcs, cs]
  have ri1 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (decodeDoubleBlockProg PackK.kIn PackK.kCnt2 true packLens) i0 (4 * B + 4) 0 S i1 := by
    have hr := decodeDoubleBlockProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kIn PackK.kCnt2 true (by decide) packLens i0 cntBits lcs rfl
    have hws : storeWorkSpace PackK.kIn PackK.kOut i0 = 0 := by rw [pack_storeWorkSpace]; simp [i0]
    have hcond : ¬ ((PackK.kIn ≠ PackK.kIn ∧ PackK.kIn ≠ PackK.kOut) ∨
        PackK.kCnt2 = PackK.kIn ∨ PackK.kCnt2 = PackK.kOut ∨ !true) := by decide
    simp only [hcond, ↓reduceIte, hws, zero_add, hcntBits_len] at hr
    refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i0, Function.update]
  have ri2 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (transferMapStackProg PackK.kCnt2 PackK.kCnt _root_.id packLens.toSlot) i1 (4 * B + 2) 0 S i2 := by
    have hr := transferMapStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kCnt2 PackK.kCnt (by decide) _root_.id packLens.toSlot i1
    have hws : storeWorkSpace PackK.kIn PackK.kOut i1 = 2 * B := by rw [pack_storeWorkSpace]; simp [i1, hcntBits_len]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i1, hcntBits_len]; omega) le_rfl (by dsimp only [S]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i1, Function.update]
  have ri3 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (transferMapStackProg PackK.kIn PackK.kCnt2 _root_.id packLens.toSlot) i2 (2 * lcs.length + 2) 0 S i3 := by
    have hr := transferMapStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kIn PackK.kCnt2 (by decide) _root_.id packLens.toSlot i2
    have hws : storeWorkSpace PackK.kIn PackK.kOut i2 = 2 * B := by rw [pack_storeWorkSpace]; simp [i2, hcntBits_len]
    have hcond : ¬ ((PackK.kIn ≠ PackK.kIn ∧ PackK.kIn ≠ PackK.kOut) ∨
        PackK.kCnt2 = PackK.kIn ∨ PackK.kCnt2 = PackK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i2]) le_rfl (by simp [i2]; dsimp only [S, lcs]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i2, Function.update]
  have ri4 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (transferMapStackProg PackK.kCnt2 PackK.kList _root_.id packLens.toSlot) i3 (2 * lcs.length + 2) 0 S i4 := by
    have hr := transferMapStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kCnt2 PackK.kList (by decide) _root_.id packLens.toSlot i3
    have hws : storeWorkSpace PackK.kIn PackK.kOut i3 = 2 * B + lcs.length := by
      rw [pack_storeWorkSpace]; simp [i3, hcntBits_len]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i3]) le_rfl (by dsimp only [S, lcs]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i3, Function.update]
  have hpeek0 : peekListAct.run i4 = i5 := by
    dsimp only [peekListAct, Action.run, i4, i5, lcs]; rw [hhead_list]
  have ri5 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog) (.act peekListAct) i4 1 0 S i5 := by
    rw [← hpeek0]
    exact RunsWithin.act_le _ i4
      (by rw [pack_storeWorkSpace]; simp [i4, hcntBits_len]; dsimp only [S, lcs]; omega)
      (by rw [hpeek0, pack_storeWorkSpace]; simp [i5, hcntBits_len]; dsimp only [S, lcs]; omega)
  have rLoop := houter cs [] le_rfl (by simp)
  rw [List.append_nil] at rLoop
  set rawRev := (kroneckerBits B cs).reverse
  have hrawRev_len : rawRev.length = B * cs.length := by simp [rawRev, kroneckerBits_length]
  let e0 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kBuf => rawRev | _ => []⟩
  let e1 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kBuf => stripLeadingFalse rawRev | _ => []⟩
  let e2 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kOut => natEnc (kroneckerPack B cs) | _ => []⟩
  let e3 : Store packΓ Packσ := ⟨(none, false, false, false), fun j => match j with
    | .kOut => natEnc (kroneckerPack B cs) | _ => []⟩
  have re1 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (stripLeadFalseProg PackK.kBuf packLens.toSlot) e0 (2 * (B * cs.length) + 3) 0 S e1 := by
    have hr := stripLeadFalseProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kBuf packLens.toSlot e0
    have hws : storeWorkSpace PackK.kIn PackK.kOut e0 ≤ S := by
      rw [pack_storeWorkSpace]; simp [e0, hcntBits_len, hrawRev_len]; dsimp only [S]; omega
    refine runsWithin_congr_end (hr.mono (by simp [e0, hrawRev_len]) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [e0, Function.update]
  have hstrip_le : (stripLeadingFalse rawRev).length ≤ B * cs.length := by
    have hgen : ∀ l : List Bool, (stripLeadingFalse l).length ≤ l.length := by
      intro l; induction l with
      | nil => simp [stripLeadingFalse]
      | cons b bs ih => (cases b <;> simp [stripLeadingFalse]); omega
    exact le_trans (hgen rawRev) (le_of_eq hrawRev_len)
  have re2 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (transferMapStackProg PackK.kBuf PackK.kOut _root_.id packLens.toSlot) e1
      (2 * (B * cs.length) + 2) 0 S e2 := by
    have hr := transferMapStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kBuf PackK.kOut (by decide) _root_.id packLens.toSlot e1
    have hws : storeWorkSpace PackK.kIn PackK.kOut e1 ≤ S := by
      rw [pack_storeWorkSpace]; simp [e1, hcntBits_len]; dsimp only [S]; omega
    simp only [or_true, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono (by simp [e1]; omega) le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [e1, Function.update, rawRev, stripLeadingFalse_kroneckerBits_rev]
  have re3 : RunsWithin PackK.kIn PackK.kOut (fun _ => prog)
      (clearStackProg PackK.kCnt packLens.toSlot) e2 (4 * B + 2) 0 S e3 := by
    have hr := clearStackProg_spec (k₀ := PackK.kIn) (k₁ := PackK.kOut) (body := fun _ => prog)
      PackK.kCnt packLens.toSlot e2
    have hws : storeWorkSpace PackK.kIn PackK.kOut e2 ≤ S := by
      rw [pack_storeWorkSpace]; simp [e2, hcntBits_len]; dsimp only [S]; omega
    refine runsWithin_congr_end (hr.mono (by simp [e2, hcntBits_len]; omega) le_rfl hws)
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [e2, Function.update]
  have he3 : e3 = haltStore PackK.kOut (none, false, false, false)
      ((natEnc (kroneckerPack B cs)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp
  have hi5_eq : i5 = ⟨(none, false, false, !cs.isEmpty), fun j => match j with
    | .kCnt => cntBits | .kList => listBitEnc natEnc cs | .kBuf => [] | _ => []⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp [lcs]
  rw [← hi5_eq] at rLoop
  have he0_eq : (⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kBuf => (kroneckerBits B cs).reverse | _ => []⟩ : Store packΓ Packσ) = e0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp [rawRev]
  rw [he0_eq] at rLoop
  rw [hi0, ← he3]
  exact (ri1.seq (ri2.seq (ri3.seq (ri4.seq (ri5.seq (rLoop.seq (re1.seq (re2.seq re3)))))))).mono
    (by have h1 : 10 * (B + 1) * cs.length + 12 * B + 4 * (B * cs.length) ≤
            18 * (B + 1) * (cs.length + 1) := by nlinarith
        dsimp only [lcs]; omega) (by simp) (by simp)

private lemma tmKroneckerPackRaw_timeOf_le (p : List Unit × List ℕ) :
    tmKroneckerPackRaw.timeOf p ≤
      18 * (p.1.length + 1) * (p.2.length + 1) + 12 * (listBitEnc natEnc p.2).length + 32 := le_rfl

private lemma tmKroneckerPackRaw_spaceOf_le (p : List Unit × List ℕ) :
    tmKroneckerPackRaw.spaceOf p ≤
      6 * p.1.length + 2 * (listBitEnc natEnc p.2).length +
        2 * (p.1.length * p.2.length) + 12 := by
  have hu : (listBitEnc unitEnc p.1).length = 2 * p.1.length := by
    have hrep : ∀ l : List Unit, l = List.replicate l.length () := by
      intro l; induction l with
      | nil => rfl
      | cons u us ih => cases u; rw [List.length_cons, List.replicate_succ, ← ih]
    conv_lhs => rw [hrep p.1]
    exact listBitEnc_unitEnc_replicate p.1.length
  have hpk := natEnc_length_kroneckerPack_le p.1.length p.2
  change 2 * p.1.length + (listBitEnc natEnc p.2).length + p.1.length * p.2.length + 4 + 0 + 1 +
    (pairBitEnc (listBitEnc unitEnc) (listBitEnc natEnc) p).length +
    (natEnc (kroneckerPack p.1.length p.2)).length ≤ _
  rw [pairBitEnc_length, hu]; omega

attribute [irreducible] tmKroneckerPackRaw

/-- Linear-time Kronecker bit-packer `(B, cs) ↦ kroneckerPack B cs` in $O((B+1)(|cs| + \log B) + |L|)$
time and $O((B+1)(|cs| + 1) + |L|)$ space. -/
noncomputable def tmKroneckerPack :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) natEnc (fun p => kroneckerPack p.1 p.2) :=
  let mPrep := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits)
    (TM2Spec.snd natEnc (listBitEnc natEnc))
  let m := TM2Spec.comp mPrep tmKroneckerPackRaw
  m.weaken (fun p => by simp) m.timeOf m.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmKroneckerPack_timeOf_le (p : ℕ × List ℕ) :
    tmKroneckerPack.timeOf p ≤
      260000 * (p.1 + 1) * ((natEnc p.1).length + p.2.length + 1) +
        600 * (listBitEnc natEnc p.2).length + 800 := by
  set B := p.1
  set cs := p.2
  set Lcs := (listBitEnc natEnc cs).length
  set Lb := (natEnc B).length
  have huLen : (listBitEnc unitEnc (List.replicate B ())).length = 2 * B := listBitEnc_unitEnc_replicate B
  have hpkLen : (natEnc (kroneckerPack B cs)).length ≤ B * cs.length := natEnc_length_kroneckerPack_le B cs
  have hFst : (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits).timeOf p ≤
      55000 * (B + 1) * (Lb + 1) + 40 * Lcs + 80 := by
    have h1 := comp_t (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits p le_rfl (tmNatToUnits_timeOf_le B)
      (l := 3 * Lb + 2 * B + Lcs + 4) (by simp only [pairBitEnc_length]; dsimp only [B, Lb, Lcs, cs] at huLen ⊢; rw [huLen]; omega)
    simp only [tm2Spec_fst_timeOf] at h1
    have h1' : 2 * (4 * Lb + 2 * Lcs + 10) + 2 * (26000 * (B + 1) * (Lb + 1)) +
        18 * (3 * Lb + 2 * B + Lcs + 4) ≤ 55000 * (B + 1) * (Lb + 1) + 40 * Lcs + 80 := by nlinarith
    dsimp only [B, Lb, Lcs, cs] at h1 h1' ⊢; omega
  have hPrep : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits)
      (TM2Spec.snd natEnc (listBitEnc natEnc))).timeOf p ≤
      115000 * (B + 1) * (Lb + 1) + 200 * Lcs + 300 := by
    have hp := pair_t (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits)
      (TM2Spec.snd natEnc (listBitEnc natEnc)) p hFst le_rfl
      (l := 3 * Lb + 2 * B + 2 * Lcs + 6)
      (by simp only [pairBitEnc_length]; dsimp only [B, Lb, Lcs, cs] at huLen ⊢; rw [huLen]; omega)
    simp only [tm2Spec_snd_timeOf] at hp
    have h2' : 2 * (55000 * (B + 1) * (Lb + 1) + 40 * Lcs + 80) + 2 * (2 * Lb + 4 * Lcs + 10) +
        22 * (3 * Lb + 2 * B + 2 * Lcs + 6) ≤ 115000 * (B + 1) * (Lb + 1) + 200 * Lcs + 300 := by nlinarith
    exact le_trans hp h2'
  have hRaw : tmKroneckerPackRaw.timeOf (List.replicate B (), cs) ≤
      18 * (B + 1) * (cs.length + 1) + 12 * Lcs + 32 := by
    have hr := tmKroneckerPackRaw_timeOf_le (List.replicate B (), cs)
    rw [List.length_replicate] at hr; exact hr
  dsimp only [tmKroneckerPack, TM2Spec.weaken]
  have hComp := comp_t _ tmKroneckerPackRaw p hPrep hRaw
    (l := 3 * Lb + 4 * B + 2 * Lcs + B * cs.length + 8)
    (by simp only [pairBitEnc_length, List.length_replicate]
        dsimp only [B, Lb, Lcs, cs] at huLen hpkLen ⊢; rw [huLen]; omega)
  have hfinal : 2 * (115000 * (B + 1) * (Lb + 1) + 200 * Lcs + 300) +
      2 * (18 * (B + 1) * (cs.length + 1) + 12 * Lcs + 32) +
      18 * (3 * Lb + 4 * B + 2 * Lcs + B * cs.length + 8) ≤
      260000 * (B + 1) * (Lb + cs.length + 1) + 600 * Lcs + 800 := by nlinarith
  exact le_trans hComp hfinal

lemma tmKroneckerPack_spaceOf_le (p : ℕ × List ℕ) :
    tmKroneckerPack.spaceOf p ≤
      600 * ((natEnc p.1).length + 1) + 40 * (p.1 + 1) * (p.2.length + 1) +
        40 * (listBitEnc natEnc p.2).length + 100 := by
  set B := p.1
  set cs := p.2
  set Lcs := (listBitEnc natEnc cs).length
  set Lb := (natEnc B).length
  have huLen : (listBitEnc unitEnc (List.replicate B ())).length = 2 * B := listBitEnc_unitEnc_replicate B
  have hpkLen : (natEnc (kroneckerPack B cs)).length ≤ B * cs.length := natEnc_length_kroneckerPack_le B cs
  have hFst : (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits).spaceOf p ≤
      525 * (Lb + 1) + 8 * B + 4 * Lcs + 20 := by
    refine comp_s_flat (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits p le_rfl (tmNatToUnits_spaceOf_le B)
      (l := 3 * Lb + 2 * B + Lcs + 4) (s := 525 * (Lb + 1) + 8 * B + 4 * Lcs + 20)
      (by simp only [pairBitEnc_length]; dsimp only [B, Lb, Lcs, cs] at huLen ⊢; rw [huLen]; omega)
      (by simp only [tm2Spec_fst_spaceOf]; dsimp only [B, Lb, Lcs, cs]; omega)
      (by omega)
  have hPrep : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits)
      (TM2Spec.snd natEnc (listBitEnc natEnc))).spaceOf p ≤
      550 * (Lb + 1) + 20 * B + 16 * Lcs + 50 := by
    refine pair_s_flat (TM2Spec.comp (TM2Spec.fst natEnc (listBitEnc natEnc)) tmNatToUnits)
      (TM2Spec.snd natEnc (listBitEnc natEnc)) p hFst le_rfl
      (l := 3 * Lb + 2 * B + 2 * Lcs + 6) (s := 550 * (Lb + 1) + 20 * B + 16 * Lcs + 50)
      (by simp only [pairBitEnc_length]; dsimp only [B, Lb, Lcs, cs] at huLen ⊢; rw [huLen]; omega)
      (by omega)
      (by simp only [tm2Spec_snd_spaceOf]; dsimp only [B, Lb, Lcs, cs]; omega)
  have hRaw : tmKroneckerPackRaw.spaceOf (List.replicate B (), cs) ≤
      6 * B + 2 * Lcs + 2 * (B * cs.length) + 12 := by
    have hr := tmKroneckerPackRaw_spaceOf_le (List.replicate B (), cs)
    rw [List.length_replicate] at hr; exact hr
  dsimp only [tmKroneckerPack, TM2Spec.weaken]
  have hBcs : B * cs.length ≤ (B + 1) * (cs.length + 1) := by nlinarith
  have hB : B ≤ (B + 1) * (cs.length + 1) := by nlinarith
  exact comp_s_flat _ tmKroneckerPackRaw p hPrep hRaw
    (l := 3 * Lb + 4 * B + 2 * Lcs + B * cs.length + 8)
    (s := 600 * (Lb + 1) + 40 * (B + 1) * (cs.length + 1) + 40 * Lcs + 100)
    (by simp only [pairBitEnc_length, List.length_replicate]
        dsimp only [B, Lb, Lcs, cs] at huLen hpkLen ⊢; rw [huLen]; omega)
    (by nlinarith) (by nlinarith)

/-! #### `tmKroneckerUnpackRaw` and `tmKroneckerUnpack` -/

private inductive UnpackK | kIn | kCnt | kCnt2 | kM | kN | kElem | kTmp | kOut deriving DecidableEq
private instance : Fintype UnpackK where
  elems := {.kIn, .kCnt, .kCnt2, .kM, .kN, .kElem, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def unpackΓ : UnpackK → Type := fun _ => Bool
private abbrev Unpackσ := Option Bool × Bool × Bool × Bool

private def unpackLens : ScanLens Unpackσ where
  getOpt v := v.1
  getFlag v := v.2.1
  getTag v := v.2.2.1
  setAll v o f t := (o, f, t, v.2.2.2)
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private lemma unpack_storeWorkSpace (st : Store unpackΓ Unpackσ) :
    storeWorkSpace UnpackK.kIn UnpackK.kOut st =
      (st.stk UnpackK.kCnt).length + (st.stk UnpackK.kCnt2).length +
        (st.stk UnpackK.kM).length + (st.stk UnpackK.kN).length +
        (st.stk UnpackK.kElem).length + (st.stk UnpackK.kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : UnpackK => k ≠ UnpackK.kIn ∧ k ≠ UnpackK.kOut)) =
      {.kCnt, .kCnt2, .kM, .kN, .kElem, .kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  omega

/-- Raw Kronecker unpacker taking `(List.replicate B (), (List.replicate m (), N))` and outputting
`(kroneckerUnpack B m N).reverse` in $O((B + 1)(m + 1) + |N|)$ time and space. -/
private noncomputable def tmKroneckerUnpackRaw :
    TM2Spec (pairBitEnc (listBitEnc unitEnc) (pairBitEnc (listBitEnc unitEnc) natEnc))
      (listBitEnc natEnc) (fun p => (kroneckerUnpack p.1.length p.2.1.length p.2.2).reverse) := by
  let peekMAct : Action unpackΓ Unpackσ :=
    .peek UnpackK.kM (fun v o => (none, false, false, o.isSome)) .done
  let popMPeekCntAct : Action unpackΓ Unpackσ :=
    .pop UnpackK.kM (fun v _ => v)
      (.pop UnpackK.kM (fun v _ => v)
        (.peek UnpackK.kCnt (fun v o => (none, o.isSome, false, true)) .done))
  let takeStepAct : Action unpackΓ Unpackσ :=
    .pop UnpackK.kCnt (fun v _ => v)
      (.pop UnpackK.kCnt (fun v _ => v)
        (.push UnpackK.kCnt2 (fun _ => true)
          (.push UnpackK.kCnt2 (fun _ => false)
            (.pop UnpackK.kN (fun v o => (o, v.2.1, false, true))
              (.push UnpackK.kElem (fun v => v.1.getD false)
                (.peek UnpackK.kCnt (fun v o => (none, o.isSome, false, true)) .done))))))
  let pushSepOutAct : Action unpackΓ Unpackσ :=
    .push UnpackK.kOut (fun _ => false) (.push UnpackK.kOut (fun _ => true) .done)
  let bodyProg : Prog Unit unpackΓ Unpackσ :=
    .seq (.act popMPeekCntAct)
    (.seq (.loop (fun v => v.2.1) (.act takeStepAct))
    (.seq (stripLeadFalseProg UnpackK.kElem unpackLens.toSlot)
    (.seq (transferMapStackProg UnpackK.kElem UnpackK.kTmp _root_.id unpackLens.toSlot)
    (.seq (doublePushRevProg UnpackK.kTmp UnpackK.kElem unpackLens.toSlot)
    (.seq (.act pushSepOutAct)
    (.seq (transferMapStackProg UnpackK.kElem UnpackK.kOut _root_.id unpackLens.toSlot)
    (.seq (transferMapStackProg UnpackK.kCnt2 UnpackK.kCnt _root_.id unpackLens.toSlot)
          (.act peekMAct))))))))
  let prog : Prog Unit unpackΓ Unpackσ :=
    .seq (decodeDoubleBlockProg UnpackK.kIn UnpackK.kTmp true unpackLens)
    (.seq (transferMapStackProg UnpackK.kTmp UnpackK.kCnt _root_.id unpackLens.toSlot)
    (.seq (decodeDoubleBlockProg UnpackK.kIn UnpackK.kTmp true unpackLens)
    (.seq (transferMapStackProg UnpackK.kTmp UnpackK.kM _root_.id unpackLens.toSlot)
    (.seq (transferMapStackProg UnpackK.kIn UnpackK.kTmp _root_.id unpackLens.toSlot)
    (.seq (transferMapStackProg UnpackK.kTmp UnpackK.kN _root_.id unpackLens.toSlot)
    (.seq (.act peekMAct)
    (.seq (.loop (fun v => v.2.2.2) bodyProg)
    (.seq (clearStackProg UnpackK.kCnt unpackLens.toSlot)
          (clearStackProg UnpackK.kN unpackLens.toSlot)))))))))
  refine TM2Spec.of_stackProg (K := UnpackK) (Γ := unpackΓ) (σ := Unpackσ) (P := Unit)
    (pairBitEnc (listBitEnc unitEnc) (pairBitEnc (listBitEnc unitEnc) natEnc))
    (listBitEnc natEnc) (fun p => (kroneckerUnpack p.1.length p.2.1.length p.2.2).reverse)
    .kIn .kOut (none, false, false, false) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨trivial,
        ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
        ⟨stripLeadFalseProg_noPush _ _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨doublePushRevProg_noPush _ _ _ (by decide) _,
        ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPush _ _ _,
       clearStackProg_noPush _ _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩,
        ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
        ⟨stripLeadFalseProg_noPop _ _ (by decide) _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨doublePushRevProg_noPop _ _ _ (by decide) _,
        ⟨trivial,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
         trivial⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPop _ _ (by decide) _,
       clearStackProg_noPop _ _ (by decide) _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p => 30 * (p.1.length + 1) * (p.2.1.length + 1) + 8 * (natEnc p.2.2).length + 40)
    0
    (fun p => 6 * p.1.length + 2 * p.2.1.length + (natEnc p.2.2).length + 8)
    (fun p => ?_)
  set B := p.1.length
  set m := p.2.1.length
  set N := p.2.2
  have hrepUnit : ∀ l : List Unit, l = List.replicate l.length () := by
    intro l; induction l with
    | nil => rfl
    | cons u us ih => cases u; rw [List.length_cons, List.replicate_succ, ← ih]
  have hunit_enc : ∀ k : ℕ, listBitEnc unitEnc (List.replicate k ()) =
      (List.replicate k [true, false]).flatten := by
    intro k; induction k with
    | zero => rfl
    | succ r ih =>
      simp only [List.replicate_succ, listBitEnc, doubleBits, List.nil_append,
        List.flatten_cons, ih]
  have hrev_cnt : ∀ k : ℕ, ((List.replicate k [true, false]).flatten).reverse =
      (List.replicate k [false, true]).flatten := by
    intro k; induction k with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
        List.replicate_succ', List.flatten_append]
      simp
  set cntBits := (List.replicate B [true, false]).flatten
  set mBits := (List.replicate m [true, false]).flatten
  have hcntEq : listBitEnc unitEnc p.1 = cntBits := by rw [hrepUnit p.1, hunit_enc]
  have hmEq : listBitEnc unitEnc p.2.1 = mBits := by rw [hrepUnit p.2.1, hunit_enc]
  have hcntLen : cntBits.length = 2 * B := by rw [← hcntEq, hrepUnit p.1, listBitEnc_unitEnc_replicate]
  have hmLen : mBits.length = 2 * m := by rw [← hmEq, hrepUnit p.2.1, listBitEnc_unitEnc_replicate]
  set S : ℕ := 6 * B + 2 * m + (natEnc N).length + 8
  -- Inner loop: take `k` bits from `kN` onto `kElem`, moving `k` pairs `kCnt -> kCnt2`
  have htakeLoop : ∀ (k : ℕ) (acc2 mStk nStk elem out : List Bool),
      acc2.length = 2 * (B - k) → k ≤ B →
      2 * B + mStk.length + nStk.length + elem.length + k ≤ S →
      RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act takeStepAct))
        ⟨(none, decide (0 < k), false, true), fun j => match j with
          | .kCnt => (List.replicate k [true, false]).flatten
          | .kCnt2 => acc2 | .kM => mStk | .kN => nStk | .kElem => elem | .kOut => out | _ => []⟩
        (2 * k + 1) 0 S
        ⟨(none, false, false, true), fun j => match j with
          | .kCnt2 => (List.replicate k [false, true]).flatten ++ acc2
          | .kM => mStk | .kN => nStk.drop k
          | .kElem => (padBits k nStk).reverse ++ elem | .kOut => out | _ => []⟩ := by
    intro k
    induction k with
    | zero =>
      intro acc2 mStk nStk elem out _ _ hS
      let st : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => acc2 | .kM => mStk | .kN => nStk | .kElem => elem | .kOut => out | _ => []⟩
      have hw : storeWorkSpace UnpackK.kIn UnpackK.kOut st ≤ S := by
        rw [unpack_storeWorkSpace]; simp [st]; omega
      have hst_in : (⟨(none, decide (0 < 0), false, true), fun j => match j with
          | .kCnt => (List.replicate 0 [true, false]).flatten
          | .kCnt2 => acc2 | .kM => mStk | .kN => nStk | .kElem => elem | .kOut => out | _ => []⟩ : Store unpackΓ Unpackσ) = st := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> rfl
      have hst_out : st = ⟨(none, false, false, true), fun j => match j with
          | .kCnt2 => (List.replicate 0 [false, true]).flatten ++ acc2
          | .kM => mStk | .kN => nStk.drop 0
          | .kElem => (padBits 0 nStk).reverse ++ elem | .kOut => out | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [padBits]
      rw [hst_in, ← hst_out]
      exact (RunsWithin.loop_false (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
        (f := fun v : Unpackσ => v.2.1) (p := .act takeStepAct) (s := st) rfl).mono le_rfl le_rfl hw
    | succ r ih =>
      intro acc2 mStk nStk elem out hacc2 hrB hS
      let st0 : Store unpackΓ Unpackσ := ⟨(none, true, false, true), fun j => match j with
        | .kCnt => true :: false :: (List.replicate r [true, false]).flatten
        | .kCnt2 => acc2 | .kM => mStk | .kN => nStk | .kElem => elem | .kOut => out | _ => []⟩
      let st1 : Store unpackΓ Unpackσ := ⟨(none, decide (0 < r), false, true), fun j => match j with
        | .kCnt => (List.replicate r [true, false]).flatten
        | .kCnt2 => false :: true :: acc2 | .kM => mStk
        | .kN => nStk.tail | .kElem => nStk.head?.getD false :: elem | .kOut => out | _ => []⟩
      have hhead : ((List.replicate r [true, false]).flatten).head?.isSome = decide (0 < r) := by
        cases r <;> simp [List.replicate_succ]
      have hrun : takeStepAct.run st0 = st1 := by
        dsimp only [takeStepAct, Action.run, st0, st1]
        simp only [List.tail_cons, Function.update_self,
          Function.update_of_ne (by decide : UnpackK.kCnt ≠ UnpackK.kCnt2),
          Function.update_of_ne (by decide : UnpackK.kCnt ≠ UnpackK.kN),
          Function.update_of_ne (by decide : UnpackK.kCnt ≠ UnpackK.kElem),
          Function.update_of_ne (by decide : UnpackK.kN ≠ UnpackK.kCnt2),
          Function.update_of_ne (by decide : UnpackK.kN ≠ UnpackK.kCnt),
          hhead]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [Function.update]
      have hrep_len : ((List.replicate r [true, false]).flatten).length = 2 * r := by
        rw [← hunit_enc, listBitEnc_unitEnc_replicate]
      have hw0 : storeWorkSpace UnpackK.kIn UnpackK.kOut st0 ≤ S := by
        rw [unpack_storeWorkSpace]; simp [st0, hrep_len]; omega
      have htl : nStk.tail.length ≤ nStk.length := by cases nStk <;> simp
      have hw1 : storeWorkSpace UnpackK.kIn UnpackK.kOut st1 ≤ S := by
        rw [unpack_storeWorkSpace]; simp [st1, hrep_len]; omega
      have r1 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.act takeStepAct) st0 1 0 S st1 := by
        rw [← hrun]; exact RunsWithin.act_le _ st0 hw0 (by rw [hrun]; exact hw1)
      have rRest := ih (false :: true :: acc2) mStk nStk.tail (nStk.head?.getD false :: elem) out
        (by simp; omega) (by omega) (by simp; omega)
      have hdrop : nStk.tail.drop r = nStk.drop (r + 1) := List.drop_tail
      have hpad : (padBits r nStk.tail).reverse ++ nStk.head?.getD false :: elem =
          (padBits (r + 1) nStk).reverse ++ elem := by
        rw [padBits_succ, List.reverse_cons, List.append_assoc]; rfl
      have hacc_app : (List.replicate r [false, true]).flatten ++ (false :: true :: acc2) =
          (List.replicate (r + 1) [false, true]).flatten ++ acc2 := by
        rw [List.replicate_succ', List.flatten_append]; simp [List.append_assoc]
      rw [hdrop, hpad, hacc_app] at rRest
      have rL := RunsWithin.loop_true (f := fun v : Unpackσ => v.2.1) rfl r1 rRest
      have hst0_eq : st0 = ⟨(none, decide (0 < r + 1), false, true), fun j => match j with
        | .kCnt => (List.replicate (r + 1) [true, false]).flatten
        | .kCnt2 => acc2 | .kM => mStk | .kN => nStk | .kElem => elem | .kOut => out | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext j; cases j <;> simp [List.replicate_succ]
      rw [hst0_eq] at rL
      exact rL.mono (by omega) (by simp) (by simp)
  -- Outer loop over `cnt : ℕ` (`cnt ≤ m`)
  have houter : ∀ (cnt curN : ℕ) (acc : List ℕ),
      cnt ≤ m → (natEnc curN).length ≤ (natEnc N).length →
      RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.loop (fun v => v.2.2.2) bodyProg)
        ⟨(none, false, false, decide (0 < cnt)), fun j => match j with
          | .kCnt => cntBits | .kM => (List.replicate cnt [true, false]).flatten
          | .kN => natEnc curN | .kOut => listBitEnc natEnc acc | _ => []⟩
        (20 * (B + 1) * cnt + 2) 0 S
        ⟨(none, false, false, false), fun j => match j with
          | .kCnt => cntBits | .kN => natEnc (curN / 2 ^ (cnt * B))
          | .kOut => listBitEnc natEnc ((kroneckerUnpack B cnt curN).reverse ++ acc) | _ => []⟩ := by
    intro cnt
    induction cnt with
    | zero =>
      intro curN acc _ hNlen
      let st : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
        | .kCnt => cntBits | .kN => natEnc curN | .kOut => listBitEnc natEnc acc | _ => []⟩
      have hw : storeWorkSpace UnpackK.kIn UnpackK.kOut st ≤ S := by
        rw [unpack_storeWorkSpace]; simp [st, hcntLen]; dsimp only [S, B, m, N] at *; omega
      have hst_in : (⟨(none, false, false, decide (0 < 0)), fun j => match j with
          | .kCnt => cntBits | .kM => (List.replicate 0 [true, false]).flatten
          | .kN => natEnc curN | .kOut => listBitEnc natEnc acc | _ => []⟩ : Store unpackΓ Unpackσ) = st := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> rfl
      have hst_out : st = ⟨(none, false, false, false), fun j => match j with
          | .kCnt => cntBits | .kN => natEnc (curN / 2 ^ (0 * B))
          | .kOut => listBitEnc natEnc ((kroneckerUnpack B 0 curN).reverse ++ acc) | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [kroneckerUnpack]
      rw [hst_in, ← hst_out]
      have hr := RunsWithin.loop_false (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
        (f := fun v : Unpackσ => v.2.2.2) (p := bodyProg) (s := st) rfl
      exact hr.mono (by simp) le_rfl hw
    | succ r ih =>
      intro curN acc hrLe hNlen
      set c := curN % 2 ^ B
      set nextN := curN / 2 ^ B
      set mRem := (List.replicate r [true, false]).flatten
      have hmRem_len : mRem.length = 2 * r := by
        dsimp only [mRem]; rw [← hunit_enc, listBitEnc_unitEnc_replicate]
      have hcLen : (natEnc c).length ≤ B := by
        rw [natEnc_length, Nat.size_le]; exact Nat.mod_lt curN (Nat.two_pow_pos B)
      have hstrip_eq : stripLeadingFalse (padBits B (natEnc curN)).reverse = (natEnc c).reverse := by
        have h1 := stripLeadingFalse_reverse (padBits B (natEnc curN))
        rw [← natEnc_bitsToNat, bitsToNat_padBits_natEnc] at h1
        have := congrArg List.reverse h1
        simpa [c] using this
      have hnextN_enc : (natEnc curN).drop B = natEnc nextN := natEnc_drop_eq_div_pow B curN
      have hnextN_len : (natEnc nextN).length ≤ (natEnc N).length := by
        rw [← hnextN_enc]; exact le_trans (by simp) hNlen
      let st0 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt => cntBits | .kM => true :: false :: mRem
        | .kN => natEnc curN | .kOut => listBitEnc natEnc acc | _ => []⟩
      let st1 : Store unpackΓ Unpackσ := ⟨(none, decide (0 < B), false, true), fun j => match j with
        | .kCnt => cntBits | .kM => mRem
        | .kN => natEnc curN | .kOut => listBitEnc natEnc acc | _ => []⟩
      let st2 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kM => mRem
        | .kN => natEnc nextN | .kElem => (padBits B (natEnc curN)).reverse
        | .kOut => listBitEnc natEnc acc | _ => []⟩
      let st3 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kM => mRem
        | .kN => natEnc nextN | .kElem => (natEnc c).reverse
        | .kOut => listBitEnc natEnc acc | _ => []⟩
      let st4 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kM => mRem
        | .kN => natEnc nextN | .kTmp => natEnc c
        | .kOut => listBitEnc natEnc acc | _ => []⟩
      let st5 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kM => mRem
        | .kN => natEnc nextN | .kElem => (doubleBits (natEnc c)).reverse
        | .kOut => listBitEnc natEnc acc | _ => []⟩
      let st6 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kM => mRem
        | .kN => natEnc nextN | .kElem => (doubleBits (natEnc c)).reverse
        | .kOut => [true, false] ++ listBitEnc natEnc acc | _ => []⟩
      let st7 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt2 => cntBits.reverse | .kM => mRem
        | .kN => natEnc nextN | .kOut => listBitEnc natEnc (c :: acc) | _ => []⟩
      let st8 : Store unpackΓ Unpackσ := ⟨(none, false, false, true), fun j => match j with
        | .kCnt => cntBits | .kM => mRem
        | .kN => natEnc nextN | .kOut => listBitEnc natEnc (c :: acc) | _ => []⟩
      let st9 : Store unpackΓ Unpackσ := ⟨(none, false, false, decide (0 < r)), fun j => match j with
        | .kCnt => cntBits | .kM => mRem
        | .kN => natEnc nextN | .kOut => listBitEnc natEnc (c :: acc) | _ => []⟩
      have hheadB : cntBits.head?.isSome = decide (0 < B) := by
        dsimp only [cntBits]; cases B <;> simp [List.replicate_succ]
      have hpopM : popMPeekCntAct.run st0 = st1 := by
        dsimp only [popMPeekCntAct, Action.run, st0, st1]
        simp only [List.tail_cons, Function.update_self,
          Function.update_of_ne (by decide : UnpackK.kCnt ≠ UnpackK.kM), hheadB]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [Function.update]
      have r1 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.act popMPeekCntAct) st0 1 0 S st1 := by
        rw [← hpopM]
        exact RunsWithin.act_le _ st0
          (by rw [unpack_storeWorkSpace]; simp [st0, hcntLen, hmRem_len]; dsimp only [S]; omega)
          (by rw [hpopM, unpack_storeWorkSpace]; simp [st1, hcntLen, hmRem_len]; dsimp only [S]; omega)
      have r2 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
          (.loop (fun v => v.2.1) (.act takeStepAct)) st1 (2 * B + 1) 0 S st2 := by
        have hr := htakeLoop B [] mRem (natEnc curN) [] (listBitEnc natEnc acc) (by simp) le_rfl
          (by simp only [hmRem_len, List.length_nil]; dsimp only [S]; omega)
        rw [List.append_nil, List.append_nil, ← hrev_cnt B, hnextN_enc] at hr
        have hs1 : (⟨(none, decide (0 < B), false, true), fun j => match j with
            | .kCnt => (List.replicate B [true, false]).flatten | .kCnt2 => []
            | .kM => mRem | .kN => natEnc curN | .kElem => [] | .kOut => listBitEnc natEnc acc | _ => []⟩ : Store unpackΓ Unpackσ) = st1 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; cases j <;> rfl
        have hs2 : (⟨(none, false, false, true), fun j => match j with
            | .kCnt2 => cntBits.reverse | .kM => mRem | .kN => natEnc nextN
            | .kElem => (padBits B (natEnc curN)).reverse | .kOut => listBitEnc natEnc acc | _ => []⟩ : Store unpackΓ Unpackσ) = st2 := rfl
        rw [hs1] at hr
        exact runsWithin_congr_end hr hs2
      have r3 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
          (stripLeadFalseProg UnpackK.kElem unpackLens.toSlot) st2 (2 * B + 3) 0 S st3 := by
        have hr := stripLeadFalseProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
          UnpackK.kElem unpackLens.toSlot st2
        have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut st2 ≤ S := by
          rw [unpack_storeWorkSpace]; simp [st2, hcntLen, hmRem_len, padBits_length]; dsimp only [S]; omega
        refine runsWithin_congr_end (hr.mono (by simp [st2, padBits_length]) le_rfl hws)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st2, Function.update, hstrip_eq]
      have r4 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
          (transferMapStackProg UnpackK.kElem UnpackK.kTmp _root_.id unpackLens.toSlot) st3
          (2 * B + 2) 0 S st4 := by
        have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
          UnpackK.kElem UnpackK.kTmp (by decide) _root_.id unpackLens.toSlot st3
        have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut st3 ≤ S := by
          rw [unpack_storeWorkSpace]; simp [st3, hcntLen, hmRem_len]; dsimp only [S]; omega
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp [st3]; omega) le_rfl hws)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st3, Function.update]
      have r5 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
          (doublePushRevProg UnpackK.kTmp UnpackK.kElem unpackLens.toSlot) st4
          (2 * B + 2) 0 S st5 := by
        have hr := doublePushRevProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
          UnpackK.kTmp UnpackK.kElem (by decide) unpackLens.toSlot st4
        have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut st4 + (natEnc c).length ≤ S := by
          rw [unpack_storeWorkSpace]; simp [st4, hcntLen, hmRem_len]; dsimp only [S]; omega
        have hcond : ¬ (UnpackK.kElem = UnpackK.kIn ∨ UnpackK.kElem = UnpackK.kOut) := by decide
        have hcond2 : UnpackK.kTmp ≠ UnpackK.kIn ∧ UnpackK.kTmp ≠ UnpackK.kOut := by decide
        rw [ite_eq_right_iff.mpr (fun h => absurd h hcond),
            ite_eq_left_iff.mpr (fun h => absurd hcond2 h)] at hr
        refine runsWithin_congr_end (hr.mono (by simp [st4]; omega) le_rfl (by simpa [st4] using hws))
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st4, Function.update]
      have hsepO : pushSepOutAct.run st5 = st6 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [st5, Function.update]
      have r6 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.act pushSepOutAct) st5 1 0 S st6 := by
        rw [← hsepO]
        exact RunsWithin.act_le _ st5
          (by rw [unpack_storeWorkSpace]; simp [st5, hcntLen, hmRem_len, doubleBits_length]; dsimp only [S]; omega)
          (by rw [hsepO, unpack_storeWorkSpace]; simp [st6, hcntLen, hmRem_len, doubleBits_length]; dsimp only [S]; omega)
      have r7 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
          (transferMapStackProg UnpackK.kElem UnpackK.kOut _root_.id unpackLens.toSlot) st6
          (4 * B + 2) 0 S st7 := by
        have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
          UnpackK.kElem UnpackK.kOut (by decide) _root_.id unpackLens.toSlot st6
        have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut st6 ≤ S := by
          rw [unpack_storeWorkSpace]; simp [st6, hcntLen, hmRem_len, doubleBits_length]; dsimp only [S]; omega
        simp only [or_true, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp [st6, doubleBits_length]; omega) le_rfl hws)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st6, listBitEnc, Function.update, List.append_assoc]
      have r8 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
          (transferMapStackProg UnpackK.kCnt2 UnpackK.kCnt _root_.id unpackLens.toSlot) st7
          (4 * B + 2) 0 S st8 := by
        have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
          UnpackK.kCnt2 UnpackK.kCnt (by decide) _root_.id unpackLens.toSlot st7
        have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut st7 ≤ S := by
          rw [unpack_storeWorkSpace]; simp [st7, hcntLen, hmRem_len]; dsimp only [S]; omega
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp [st7, hcntLen]; omega) le_rfl hws)
          ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st7, Function.update]
      have hheadM : mRem.head?.isSome = decide (0 < r) := by
        dsimp only [mRem]; cases r <;> simp [List.replicate_succ]
      have hpeekM : peekMAct.run st8 = st9 := by
        dsimp only [peekMAct, Action.run, st8, st9]; rw [hheadM]
      have r9 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.act peekMAct) st8 1 0 S st9 := by
        rw [← hpeekM]
        exact RunsWithin.act_le _ st8
          (by rw [unpack_storeWorkSpace]; simp [st8, hcntLen, hmRem_len]; dsimp only [S]; omega)
          (by rw [hpeekM, unpack_storeWorkSpace]; simp [st9, hcntLen, hmRem_len]; dsimp only [S]; omega)
      have rBody := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq r9)))))))
      have rRest := ih nextN (c :: acc) (by omega) hnextN_len
      have hdiv : nextN / 2 ^ (r * B) = curN / 2 ^ ((r + 1) * B) := by
        dsimp only [nextN]; rw [Nat.div_div_eq_div_mul, ← pow_add]
        have : B + r * B = (r + 1) * B := by ring
        rw [this]
      have happ : (kroneckerUnpack B r nextN).reverse ++ c :: acc =
          (kroneckerUnpack B (r + 1) curN).reverse ++ acc := by
        simp [kroneckerUnpack, c, nextN, List.reverse_cons, List.append_assoc]
      rw [hdiv, happ] at rRest
      have rLoop := RunsWithin.loop_true (f := fun v : Unpackσ => v.2.2.2) rfl rBody rRest
      have hst0_eq : st0 = ⟨(none, false, false, decide (0 < r + 1)), fun j => match j with
        | .kCnt => cntBits | .kM => (List.replicate (r + 1) [true, false]).flatten
        | .kN => natEnc curN | .kOut => listBitEnc natEnc acc | _ => []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
        funext j; cases j <;> simp [mRem, List.replicate_succ]
      rw [hst0_eq] at rLoop
      have hmul : 20 * (B + 1) * (r + 1) = 20 * (B + 1) * r + 20 * (B + 1) := by ring
      exact rLoop.mono (by omega) (by simp) (by simp)
  -- Assemble init + outer loop + clear kCnt + clear kN
  set nBits := natEnc N
  let i0 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => doubleBits cntBits ++ [true, false] ++ (doubleBits mBits ++ [true, false] ++ nBits) | _ => []⟩
  let i1 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => doubleBits mBits ++ [true, false] ++ nBits | .kTmp => cntBits.reverse | _ => []⟩
  let i2 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => doubleBits mBits ++ [true, false] ++ nBits | .kCnt => cntBits | _ => []⟩
  let i3 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => nBits | .kCnt => cntBits | .kTmp => mBits.reverse | _ => []⟩
  let i4 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kIn => nBits | .kCnt => cntBits | .kM => mBits | _ => []⟩
  let i5 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kM => mBits | .kTmp => nBits.reverse | _ => []⟩
  let i6 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kM => mBits | .kN => nBits | _ => []⟩
  let i7 : Store unpackΓ Unpackσ := ⟨(none, false, false, decide (0 < m)), fun j => match j with
    | .kCnt => cntBits | .kM => mBits | .kN => nBits | _ => []⟩
  have hi0 : initStore UnpackK.kIn (none, false, false, false)
      ((pairBitEnc (listBitEnc unitEnc) (pairBitEnc (listBitEnc unitEnc) natEnc) p).map (Equiv.refl Bool)) = i0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp [pairBitEnc, hcntEq, hmEq, nBits, N]
  have ri1 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (decodeDoubleBlockProg UnpackK.kIn UnpackK.kTmp true unpackLens) i0 (4 * B + 4) 0 S i1 := by
    have hr := decodeDoubleBlockProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kIn UnpackK.kTmp true (by decide) unpackLens i0 cntBits (doubleBits mBits ++ [true, false] ++ nBits) rfl
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut i0 = 0 := by rw [unpack_storeWorkSpace]; simp [i0]
    have hcond : ¬ ((UnpackK.kIn ≠ UnpackK.kIn ∧ UnpackK.kIn ≠ UnpackK.kOut) ∨
        UnpackK.kTmp = UnpackK.kIn ∨ UnpackK.kTmp = UnpackK.kOut ∨ !true) := by decide
    simp only [hcond, ↓reduceIte, hws, zero_add, hcntLen] at hr
    refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i0, Function.update]
  have ri2 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (transferMapStackProg UnpackK.kTmp UnpackK.kCnt _root_.id unpackLens.toSlot) i1 (4 * B + 2) 0 S i2 := by
    have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kTmp UnpackK.kCnt (by decide) _root_.id unpackLens.toSlot i1
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut i1 = 2 * B := by rw [unpack_storeWorkSpace]; simp [i1, hcntLen]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i1, hcntLen]; omega) le_rfl (by dsimp only [S]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i1, Function.update]
  have ri3 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (decodeDoubleBlockProg UnpackK.kIn UnpackK.kTmp true unpackLens) i2 (4 * m + 4) 0 S i3 := by
    have hr := decodeDoubleBlockProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kIn UnpackK.kTmp true (by decide) unpackLens i2 mBits nBits rfl
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut i2 = 2 * B := by rw [unpack_storeWorkSpace]; simp [i2, hcntLen]
    have hcond : ¬ ((UnpackK.kIn ≠ UnpackK.kIn ∧ UnpackK.kIn ≠ UnpackK.kOut) ∨
        UnpackK.kTmp = UnpackK.kIn ∨ UnpackK.kTmp = UnpackK.kOut ∨ !true) := by decide
    simp only [hcond, ↓reduceIte, hws, hmLen] at hr
    refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i2, Function.update]
  have ri4 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (transferMapStackProg UnpackK.kTmp UnpackK.kM _root_.id unpackLens.toSlot) i3 (4 * m + 2) 0 S i4 := by
    have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kTmp UnpackK.kM (by decide) _root_.id unpackLens.toSlot i3
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut i3 = 2 * B + 2 * m := by
      rw [unpack_storeWorkSpace]; simp [i3, hcntLen, hmLen]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i3, hmLen]; omega) le_rfl (by dsimp only [S]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i3, Function.update]
  have ri5 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (transferMapStackProg UnpackK.kIn UnpackK.kTmp _root_.id unpackLens.toSlot) i4 (2 * nBits.length + 2) 0 S i5 := by
    have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kIn UnpackK.kTmp (by decide) _root_.id unpackLens.toSlot i4
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut i4 = 2 * B + 2 * m := by
      rw [unpack_storeWorkSpace]; simp [i4, hcntLen, hmLen]
    have hcond : ¬ ((UnpackK.kIn ≠ UnpackK.kIn ∧ UnpackK.kIn ≠ UnpackK.kOut) ∨
        UnpackK.kTmp = UnpackK.kIn ∨ UnpackK.kTmp = UnpackK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i4]) le_rfl (by simp [i4]; dsimp only [S, nBits]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i4, Function.update]
  have ri6 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (transferMapStackProg UnpackK.kTmp UnpackK.kN _root_.id unpackLens.toSlot) i5 (2 * nBits.length + 2) 0 S i6 := by
    have hr := transferMapStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kTmp UnpackK.kN (by decide) _root_.id unpackLens.toSlot i5
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut i5 = 2 * B + 2 * m + nBits.length := by
      rw [unpack_storeWorkSpace]; simp [i5, hcntLen, hmLen]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, ↓reduceIte, add_zero, hws] at hr
    refine runsWithin_congr_end (hr.mono (by simp [i5]) le_rfl (by dsimp only [S, nBits]; omega))
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [i5, Function.update]
  have hheadM0 : mBits.head?.isSome = decide (0 < m) := by
    dsimp only [mBits]; cases m <;> simp [List.replicate_succ]
  have hpeekM0 : peekMAct.run i6 = i7 := by
    dsimp only [peekMAct, Action.run, i6, i7]; rw [hheadM0]
  have ri7 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog) (.act peekMAct) i6 1 0 S i7 := by
    rw [← hpeekM0]
    exact RunsWithin.act_le _ i6
      (by rw [unpack_storeWorkSpace]; simp [i6, hcntLen, hmLen]; dsimp only [S, nBits]; omega)
      (by rw [hpeekM0, unpack_storeWorkSpace]; simp [i7, hcntLen, hmLen]; dsimp only [S, nBits]; omega)
  have rLoop := houter m N [] le_rfl le_rfl
  rw [List.append_nil] at rLoop
  have hi7_eq : i7 = ⟨(none, false, false, decide (0 < m)), fun j => match j with
    | .kCnt => cntBits | .kM => (List.replicate m [true, false]).flatten
    | .kN => natEnc N | .kOut => listBitEnc natEnc [] | _ => []⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp [mBits, nBits, listBitEnc]
  rw [← hi7_eq] at rLoop
  set remN := natEnc (N / 2 ^ (m * B))
  have hremN_len : remN.length ≤ (natEnc N).length := by
    dsimp only [remN]; rw [← natEnc_drop_eq_div_pow (m * B) N]; simp
  let e0 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kN => remN | .kOut => listBitEnc natEnc (kroneckerUnpack B m N).reverse | _ => []⟩
  let e1 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kN => remN | .kOut => listBitEnc natEnc (kroneckerUnpack B m N).reverse | _ => []⟩
  let e2 : Store unpackΓ Unpackσ := ⟨(none, false, false, false), fun j => match j with
    | .kOut => listBitEnc natEnc (kroneckerUnpack B m N).reverse | _ => []⟩
  have re1 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (clearStackProg UnpackK.kCnt unpackLens.toSlot) e0 (4 * B + 2) 0 S e1 := by
    have hr := clearStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kCnt unpackLens.toSlot e0
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut e0 ≤ S := by
      rw [unpack_storeWorkSpace]; simp [e0, hcntLen]; dsimp only [S]; omega
    refine runsWithin_congr_end (hr.mono (by simp [e0, hcntLen]; omega) le_rfl hws)
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [e0, Function.update]
  have re2 : RunsWithin UnpackK.kIn UnpackK.kOut (fun _ => prog)
      (clearStackProg UnpackK.kN unpackLens.toSlot) e1 (2 * (natEnc N).length + 2) 0 S e2 := by
    have hr := clearStackProg_spec (k₀ := UnpackK.kIn) (k₁ := UnpackK.kOut) (body := fun _ => prog)
      UnpackK.kN unpackLens.toSlot e1
    have hws : storeWorkSpace UnpackK.kIn UnpackK.kOut e1 ≤ S := by
      rw [unpack_storeWorkSpace]; simp [e1]; dsimp only [S]; omega
    refine runsWithin_congr_end (hr.mono (by simp [e1]; omega) le_rfl hws)
      ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; cases j <;> simp [e1, Function.update]
  have he2 : e2 = haltStore UnpackK.kOut (none, false, false, false)
      ((listBitEnc natEnc (kroneckerUnpack B m N).reverse).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp
  have he0_eq : (⟨(none, false, false, false), fun j => match j with
    | .kCnt => cntBits | .kN => natEnc (N / 2 ^ (m * B))
    | .kOut => listBitEnc natEnc (kroneckerUnpack B m N).reverse | _ => []⟩ : Store unpackΓ Unpackσ) = e0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> rfl
  rw [he0_eq] at rLoop
  rw [hi0, ← he2]
  exact (ri1.seq (ri2.seq (ri3.seq (ri4.seq (ri5.seq (ri6.seq (ri7.seq (rLoop.seq (re1.seq re2))))))))).mono
    (by have h1 : 20 * (B + 1) * m + 12 * B + 8 * m ≤ 30 * (B + 1) * (m + 1) := by nlinarith
        dsimp only [nBits]; omega) (by simp) (by simp)

private lemma tmKroneckerUnpackRaw_timeOf_le (p : List Unit × (List Unit × ℕ)) :
    tmKroneckerUnpackRaw.timeOf p ≤
      30 * (p.1.length + 1) * (p.2.1.length + 1) + 8 * (natEnc p.2.2).length + 42 := le_rfl

private lemma tmKroneckerUnpackRaw_spaceOf_le (p : List Unit × (List Unit × ℕ)) :
    tmKroneckerUnpackRaw.spaceOf p ≤
      10 * p.1.length + 6 * p.2.1.length + 2 * (natEnc p.2.2).length +
        p.2.1.length * (2 * p.1.length + 2) + 16 := by
  have hrep : ∀ l : List Unit, l = List.replicate l.length () := by
    intro l; induction l with
    | nil => rfl
    | cons u us ih => cases u; rw [List.length_cons, List.replicate_succ, ← ih]
  have hu1 : (listBitEnc unitEnc p.1).length = 2 * p.1.length := by
    conv_lhs => rw [hrep p.1]; exact listBitEnc_unitEnc_replicate p.1.length
  have hu2 : (listBitEnc unitEnc p.2.1).length = 2 * p.2.1.length := by
    conv_lhs => rw [hrep p.2.1]; exact listBitEnc_unitEnc_replicate p.2.1.length
  have hrev := listBitEnc_reverse_length natEnc (kroneckerUnpack p.1.length p.2.1.length p.2.2)
  have hout := listBitEnc_kroneckerUnpack_length_le p.1.length p.2.1.length p.2.2
  change 6 * p.1.length + 2 * p.2.1.length + (natEnc p.2.2).length + 8 + 0 + 1 +
    (pairBitEnc (listBitEnc unitEnc) (pairBitEnc (listBitEnc unitEnc) natEnc) p).length +
    (listBitEnc natEnc (kroneckerUnpack p.1.length p.2.1.length p.2.2).reverse).length ≤ _
  rw [pairBitEnc_length, pairBitEnc_length, hu1, hu2, hrev]; omega

attribute [irreducible] tmKroneckerUnpackRaw

/-- Linear-time Kronecker bit-unpacker `(B, (m, N)) ↦ kroneckerUnpack B m N` in
$O((B + 1)(m + \log B + 1) + (m + 1)(\log m + 1) + |N|)$ time and
$O((B + 1)(m + 1) + |N|)$ space. -/
noncomputable def tmKroneckerUnpack :
    TM2Spec nat3Enc (listBitEnc natEnc) (fun p => kroneckerUnpack p.1 p.2.1 p.2.2) :=
  let mB := TM2Spec.comp (TM2Spec.fst natEnc nat2Enc) tmNatToUnits
  let mM := TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits
  let mN := TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)
  let mPrep := TM2Spec.pair mB (TM2Spec.pair mM mN)
  let mRaw := TM2Spec.comp (TM2Spec.comp mPrep tmKroneckerUnpackRaw) (tmListReverse natEnc)
  mRaw.weaken (fun p => by simp) mRaw.timeOf mRaw.spaceOf (fun _ => le_rfl) (fun _ => le_rfl)

lemma tmKroneckerUnpack_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmKroneckerUnpack.timeOf p ≤
      1500000 * ((p.1 + 1) * ((natEnc p.1).length + p.2.1 + 1) +
        (p.2.1 + 1) * ((natEnc p.2.1).length + 1) + (natEnc p.2.2).length + 1) := by
  set B := p.1
  set m := p.2.1
  set N := p.2.2
  set Lb := (natEnc B).length
  set Lm := (natEnc m).length
  set Ln := (natEnc N).length
  set Q := (B + 1) * (Lb + m + 1) + (m + 1) * (Lm + 1) + Ln + 1
  have huB : (listBitEnc unitEnc (List.replicate B ())).length = 2 * B := listBitEnc_unitEnc_replicate B
  have huM : (listBitEnc unitEnc (List.replicate m ())).length = 2 * m := listBitEnc_unitEnc_replicate m
  have hOutL : (listBitEnc natEnc (kroneckerUnpack B m N)).length ≤ m * (2 * B + 2) :=
    listBitEnc_kroneckerUnpack_length_le B m N
  have hRevL : (listBitEnc natEnc (kroneckerUnpack B m N).reverse).length ≤ m * (2 * B + 2) := by
    rw [listBitEnc_reverse_length]; exact hOutL
  have hLbQ : Lb + 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hLmQ : Lm + 1 ≤ Q := by dsimp only [Q]; nlinarith
  have hLnQ : Ln + 1 ≤ Q := by dsimp only [Q]; omega
  have hBQ : B ≤ Q := by dsimp only [Q]; nlinarith
  have hmQ : m ≤ Q := by dsimp only [Q]; nlinarith
  have hBmQ : (B + 1) * (m + 1) ≤ 2 * Q := by dsimp only [Q]; nlinarith
  have hBLbQ : (B + 1) * (Lb + 1) ≤ Q := by dsimp only [Q]; nlinarith
  have hmLmQ : (m + 1) * (Lm + 1) ≤ Q := by dsimp only [Q]; omega
  have hOutQ : m * (2 * B + 2) ≤ 4 * Q := by dsimp only [Q]; nlinarith
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 6 * Q := by
    change (nat3Enc p).length ≤ 6 * Q
    rw [nat3Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln] at hLbQ hLmQ hLnQ; omega
  have hB : (TM2Spec.comp (TM2Spec.fst natEnc nat2Enc) tmNatToUnits).timeOf p ≤ 54000 * Q := by
    have hc := comp_t (TM2Spec.fst natEnc nat2Enc) tmNatToUnits p le_rfl (tmNatToUnits_timeOf_le B)
      (l := 10 * Q) (by dsimp only [B, m, N, Lb, Lm, Ln] at huB hInL hLbQ hBQ ⊢; rw [huB]; omega)
    simp only [tm2Spec_fst_timeOf, nat2Enc_length] at hc
    have h1 : 26000 * (B + 1) * (Lb + 1) ≤ 26000 * Q := by nlinarith
    exact le_trans hc (by dsimp only [B, m, N, Lb, Lm, Ln] at h1 hLbQ hLmQ hLnQ ⊢; omega)
  have hMproj : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).timeOf p ≤ 300 * Q := by
    have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
      (l := 10 * Q) (by simp only [nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln] at hInL hLmQ hLnQ ⊢; omega)
    simp only [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, nat2Enc_length] at hc
    exact le_trans hc (by dsimp only [B, m, N, Lb, Lm, Ln] at hLbQ hLmQ hLnQ ⊢; omega)
  have hM : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits).timeOf p ≤
      54000 * Q := by
    have hc := comp_t _ tmNatToUnits p hMproj (tmNatToUnits_timeOf_le m)
      (l := 10 * Q) (by dsimp only [B, m, N, Lb, Lm, Ln] at huM hInL hLmQ hmQ ⊢; rw [huM]; omega)
    have h1 : 26000 * (m + 1) * (Lm + 1) ≤ 26000 * Q := by nlinarith
    exact le_trans hc (by dsimp only [B, m, N, Lb, Lm, Ln] at h1 ⊢; omega)
  have hN : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).timeOf p ≤ 300 * Q := by
    have hc := comp_t (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
      (l := 10 * Q) (by simp only [nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln] at hInL hLmQ hLnQ ⊢; omega)
    simp only [tm2Spec_snd_timeOf, nat2Enc_length] at hc
    exact le_trans hc (by dsimp only [B, m, N, Lb, Lm, Ln] at hLbQ hLmQ hLnQ ⊢; omega)
  have hMN : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits)
      (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc))).timeOf p ≤ 110000 * Q := by
    have hp := pair_t _ _ p hM hN (l := 12 * Q)
      (by dsimp only [B, m, N, Lb, Lm, Ln] at huM hInL hmQ hLnQ ⊢; rw [huM]; omega)
    exact le_trans hp (by omega)
  have hPrep : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst natEnc nat2Enc) tmNatToUnits)
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits)
        (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)))).timeOf p ≤ 330000 * Q := by
    have hp := pair_t _ _ p hB hMN (l := 20 * Q)
      (by simp only [pairBitEnc_length]; dsimp only [B, m, N, Lb, Lm, Ln] at huB huM hLbQ hLmQ hLnQ hBQ hmQ ⊢
          rw [huB, huM]; omega)
    exact le_trans hp (by omega)
  have hRaw : tmKroneckerUnpackRaw.timeOf (List.replicate B (), (List.replicate m (), N)) ≤ 120 * Q := by
    have hr := tmKroneckerUnpackRaw_timeOf_le (List.replicate B (), (List.replicate m (), N))
    rw [List.length_replicate, List.length_replicate] at hr
    have hmul : 30 * (B + 1) * (m + 1) = 30 * ((B + 1) * (m + 1)) := by ring
    exact le_trans hr (by dsimp only [B, m, N, Ln] at hmul hBmQ hLnQ ⊢; omega)
  have hComp1 := comp_t _ tmKroneckerUnpackRaw p hPrep hRaw (l := 24 * Q)
    (by simp only [pairBitEnc_length, List.length_replicate]
        dsimp only [B, m, N, Lb, Lm, Ln] at huB huM hLbQ hLmQ hLnQ hRevL hOutQ hBQ hmQ ⊢
        rw [huB, huM]; omega)
  dsimp only [tmKroneckerUnpack, TM2Spec.weaken]
  have hRev : (tmListReverse natEnc).timeOf (kroneckerUnpack B m N).reverse ≤ 40 * Q := by
    have hr := tmListReverse_timeOf_le natEnc (kroneckerUnpack B m N).reverse
    exact le_trans hr (by omega)
  have hComp2 := comp_t _ (tmListReverse natEnc) p hComp1
    (by simpa [B, m, N] using hRev)
    (l := 24 * Q)
    (by simp only [List.length_replicate, List.reverse_reverse]
        dsimp only [B, m, N, Lb, Lm, Ln] at hInL hRevL hOutL hOutQ ⊢; omega)
  exact le_trans hComp2 (by omega)

lemma tmKroneckerUnpack_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmKroneckerUnpack.spaceOf p ≤
      1000 * ((natEnc p.1).length + (natEnc p.2.1).length + (natEnc p.2.2).length + 1) +
        400 * (p.1 + 1) * (p.2.1 + 1) := by
  set B := p.1
  set m := p.2.1
  set N := p.2.2
  set Lb := (natEnc B).length
  set Lm := (natEnc m).length
  set Ln := (natEnc N).length
  set L := Lb + Lm + Ln + 1
  set BM := (B + 1) * (m + 1)
  have huB : (listBitEnc unitEnc (List.replicate B ())).length = 2 * B := listBitEnc_unitEnc_replicate B
  have huM : (listBitEnc unitEnc (List.replicate m ())).length = 2 * m := listBitEnc_unitEnc_replicate m
  have hOutL : (listBitEnc natEnc (kroneckerUnpack B m N)).length ≤ m * (2 * B + 2) :=
    listBitEnc_kroneckerUnpack_length_le B m N
  have hRevL : (listBitEnc natEnc (kroneckerUnpack B m N).reverse).length ≤ m * (2 * B + 2) := by
    rw [listBitEnc_reverse_length]; exact hOutL
  have hB_BM : B ≤ BM := by dsimp only [BM]; nlinarith
  have hm_BM : m ≤ BM := by dsimp only [BM]; nlinarith
  have hOut_BM : m * (2 * B + 2) ≤ 2 * BM := by dsimp only [BM]; nlinarith
  have hInL : (pairBitEnc natEnc nat2Enc p).length ≤ 6 * L := by
    change (nat3Enc p).length ≤ 6 * L
    rw [nat3Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L]; omega
  have hB : (TM2Spec.comp (TM2Spec.fst natEnc nat2Enc) tmNatToUnits).spaceOf p ≤ 540 * L + 16 * BM := by
    refine comp_s_flat (TM2Spec.fst natEnc nat2Enc) tmNatToUnits p le_rfl (tmNatToUnits_spaceOf_le B)
      (l := 8 * L + 2 * BM) (s := 540 * L + 16 * BM)
      (by dsimp only [B, m, N, Lb, Lm, Ln, L] at huB hInL hB_BM ⊢; rw [huB]; omega)
      (by simp only [tm2Spec_fst_spaceOf, nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L]; omega)
      (by dsimp only [L]; omega)
  have hMproj : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)).spaceOf p ≤ 50 * L := by
    refine comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc) p le_rfl le_rfl
      (l := 12 * L) (s := 50 * L)
      (by simp only [nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L] at hInL ⊢; omega)
      (by simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L]; omega)
      (by simp only [tm2Spec_fst_spaceOf]; dsimp only [B, m, N, Lb, Lm, Ln, L]; omega)
  have hM : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits).spaceOf p ≤
      540 * L + 16 * BM := by
    refine comp_s_flat _ tmNatToUnits p hMproj (tmNatToUnits_spaceOf_le m)
      (l := 8 * L + 2 * BM) (s := 540 * L + 16 * BM)
      (by dsimp only [B, m, N, Lb, Lm, Ln, L] at huM hInL hm_BM ⊢; rw [huM]; omega)
      (by omega) (by dsimp only [L]; omega)
  have hN : (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)).spaceOf p ≤ 50 * L := by
    refine comp_s_flat (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc) p le_rfl le_rfl
      (l := 12 * L) (s := 50 * L)
      (by simp only [nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L] at hInL ⊢; omega)
      (by simp only [tm2Spec_snd_spaceOf, nat2Enc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L]; omega)
      (by simp only [tm2Spec_snd_spaceOf]; dsimp only [B, m, N, Lb, Lm, Ln, L]; omega)
  have hMN : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits)
      (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc))).spaceOf p ≤ 600 * L + 40 * BM := by
    exact pair_s_flat _ _ p hM hN (l := 12 * L + 4 * BM) (s := 600 * L + 40 * BM)
      (by dsimp only [B, m, N, Lb, Lm, Ln, L] at huM hInL hm_BM ⊢; rw [huM]; omega)
      (by omega) (by omega)
  have hPrep : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst natEnc nat2Enc) tmNatToUnits)
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.fst natEnc natEnc)) tmNatToUnits)
        (TM2Spec.comp (TM2Spec.snd natEnc nat2Enc) (TM2Spec.snd natEnc natEnc)))).spaceOf p ≤ 700 * L + 120 * BM := by
    exact pair_s_flat _ _ p hB hMN (l := 16 * L + 16 * BM) (s := 700 * L + 120 * BM)
      (by simp only [pairBitEnc_length]; dsimp only [B, m, N, Lb, Lm, Ln, L] at huB huM hB_BM hm_BM ⊢
          rw [huB, huM]; omega)
      (by omega) (by omega)
  have hRaw : tmKroneckerUnpackRaw.spaceOf (List.replicate B (), (List.replicate m (), N)) ≤ 10 * L + 30 * BM := by
    have hr := tmKroneckerUnpackRaw_spaceOf_le (List.replicate B (), (List.replicate m (), N))
    rw [List.length_replicate, List.length_replicate] at hr
    have hBM1 : 1 ≤ BM := by dsimp only [BM]; nlinarith
    exact le_trans hr (by dsimp only [B, m, N, Lb, Lm, Ln, L] at hB_BM hm_BM hOut_BM hBM1 ⊢; omega)
  have hComp1 := comp_s_flat _ tmKroneckerUnpackRaw p hPrep hRaw
    (l := 16 * L + 24 * BM) (s := 800 * L + 200 * BM)
    (by simp only [pairBitEnc_length, List.length_replicate]
        dsimp only [B, m, N, Lb, Lm, Ln, L] at huB huM hRevL hOut_BM hB_BM hm_BM ⊢
        rw [huB, huM]; omega)
    (by omega) (by omega)
  have hRev : (tmListReverse natEnc).spaceOf (kroneckerUnpack B m N).reverse ≤ 10 * L + 10 * BM := by
    have hr := tmListReverse_spaceOf_le natEnc (kroneckerUnpack B m N).reverse
    dsimp only [L]; omega
  dsimp only [tmKroneckerUnpack, TM2Spec.weaken]
  have hFinal := comp_s_flat _ (tmListReverse natEnc) p hComp1
    (by simpa [B, m, N] using hRev)
    (l := 16 * L + 20 * BM) (s := 1000 * L + 400 * BM)
    (by simp only [List.length_replicate, List.reverse_reverse]
        dsimp only [B, m, N, Lb, Lm, Ln, L] at hInL hRevL hOutL hOut_BM ⊢; omega)
    (by omega) (by omega)
  have hBM_eq : 400 * (B + 1) * (m + 1) = 400 * BM := by dsimp only [BM]; ring
  rw [hBM_eq]; exact hFinal

attribute [irreducible] tmListReverse tmListAppend tmListZip tmListScanStream
  tmKroneckerPack tmKroneckerUnpack


/-- Constant-overhead singleton list wrapper `x ↦ [x]` exploiting `listBitEnc ea [x] = pairBitEnc ea unitEnc (x, ())`. -/
noncomputable def tmSingleton {α : Type} (ea : α → List Bool) :
    TM2Spec ea (listBitEnc ea) (fun x => [x]) :=
  let m := TM2Spec.pair (TM2Spec.id ea) (TM2Spec.const ea unitEnc ())
  { tm := m.tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := m.outputAlphabet
    timeOf := m.timeOf
    spaceOf := m.spaceOf
    runs := fun x => by
      have hr := m.runs x
      simpa [pairBitEnc, listBitEnc, unitEnc] using hr }

lemma tmSingleton_cost {α : Type} (ea : α → List Bool) (x : α) :
    (tmSingleton ea).timeOf x ≤ 80 * ((ea x).length + 1) ∧
    (tmSingleton ea).spaceOf x ≤ 30 * ((ea x).length + 1) := by
  set L := (ea x).length + 1
  dsimp only [tmSingleton]
  constructor
  · have hp := pair_t (TM2Spec.id ea) (TM2Spec.const ea unitEnc ()) x le_rfl le_rfl (l := 2 * L)
      (by simp only [unitEnc, List.length_nil, L]; omega)
    simp only [tm2Spec_id_timeOf, tm2Spec_const_timeOf, L] at hp
    exact le_trans hp (by omega)
  · exact pair_s_flat (TM2Spec.id ea) (TM2Spec.const ea unitEnc ()) x le_rfl le_rfl
      (l := 2 * L) (s := 30 * L)
      (by simp only [unitEnc, List.length_nil, L]; omega)
      (by simp only [tm2Spec_id_spaceOf, L]; omega)
      (by simp only [tm2Spec_const_spaceOf, unitEnc, List.length_nil, L]; omega)

attribute [irreducible] tmSingleton

/-- When each step of `listScanRev` emits at most 1 element (`[]` or `[y]`), reversing the
accumulated output recovers `listScanFwd` identically. -/
lemma listScanRev_eq_fwd_reverse_of_len_le_one {σ α β : Type}
    {step : σ × α → List β × σ} (hlen : ∀ s x, (step (s, x)).1.length ≤ 1) :
    ∀ (xs : List α) (s : σ),
      (listScanRev step s xs).1 = (listScanFwd step s xs).1 ∧
      (listScanRev step s xs).2.reverse = (listScanFwd step s xs).2 := by
  intro xs
  induction xs with
  | nil => intro s; simp [listScanRev, listScanFwd]
  | cons x xs ih =>
    intro s
    have h1 := ih (step (s, x)).2
    have hrev : (step (s, x)).1.reverse = (step (s, x)).1 := by
      have hl := hlen s x
      cases hc : (step (s, x)).1 with
      | nil => rfl
      | cons b bs =>
        rw [hc] at hl
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hl
    simp only [listScanRev, listScanFwd, List.reverse_append, hrev, h1.1, h1.2, and_self]


/-- Indexed version of `listScanTime_le_uniform` where the state invariant depends on remaining length. -/
lemma listScanTime_le_indexed {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (tM : σ × α → ℕ)
    (I : ℕ → σ → Prop) (stepT : ℕ)
    (hstep : ∀ k s x, I (k + 1) s →
      let r := step (s, x)
      I k r.2 ∧
      2 * tM (s, x) + 18 * (es s).length + 12 * (ea x).length +
        16 * (listBitEnc eb r.1).length + 12 * (es r.2).length + 50 ≤ stepT) :
    ∀ xs : List α, ∀ s : σ, I xs.length s →
      listScanTime es ea eb step tM s xs ≤ xs.length * stepT := by
  intro xs
  induction xs with
  | nil => intro s _; simp [listScanTime]
  | cons x xs ih =>
    intro s hs
    rw [List.length_cons] at hs ⊢
    rcases hstep xs.length s x hs with ⟨hs', ht⟩
    have hrest := ih (step (s, x)).2 hs'
    simp only [listScanTime, Nat.add_mul, Nat.one_mul]
    omega

/-- Indexed version of `listScanSpace_le_uniform` where the state invariant depends on remaining length. -/
lemma listScanSpace_le_indexed {σ α β : Type} (es : σ → List Bool) (ea : α → List Bool)
    (eb : β → List Bool) (step : σ × α → List β × σ) (sM : σ × α → ℕ)
    (I : ℕ → σ → Prop) (stepS : ℕ)
    (hbase : ∀ s, I 0 s → 3 * (es s).length + 4 ≤ stepS)
    (hstep : ∀ k s x, I (k + 1) s →
      let r := step (s, x)
      I k r.2 ∧ sM (s, x) ≤ stepS ∧
      3 * (es s).length + 2 * (ea x).length +
        4 * (listBitEnc eb r.1).length + 2 * (es r.2).length + 8 ≤ stepS) :
    ∀ xs : List α, ∀ s : σ, I xs.length s →
      listScanSpace es ea eb step sM s xs ≤ stepS := by
  intro xs
  induction xs with
  | nil => intro s hs; exact hbase s hs
  | cons x xs ih =>
    intro s hs
    rw [List.length_cons] at hs
    rcases hstep xs.length s x hs with ⟨hs', hm, hlen⟩
    have hrest := ih (step (s, x)).2 hs'
    simp only [listScanSpace]
    exact max_le (max_le hm hlen) hrest


end CoreListKronecker
end PrimeFinTM2.TM2.PrimeCounting
