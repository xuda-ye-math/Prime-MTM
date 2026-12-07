import PrimeFinTM2.Model.MainStatements
import PrimeFinTM2.StackMachine.LoopAndStreamOutput

/-!
# Strict Input and Output Discipline and the All-Stacks Space Wrapper

Provides the bridges from the internal `TM2Spec` layer to the strict input and output discipline of
`PrimeFinTM2.Model.InputOutputDiscipline`:

1. **Syntactic Lifting of the Input and Output Discipline (`toFinTM2_ioDiscipline`)**:
   Extends `MachineFamilyEmbedding.lean`'s `noPush` / `noPop` checkers with `writeOnly` (no `pop` and no `peek`)
   and lifts them through `StackProg.toFinTM2` directly to `Model.TM2IODiscipline`.
2. **Wrappers with the Strict Input and Output Discipline for Theorems 1 and 2**:
   - `tm2SpecToStrictIOComputable`: wraps any `TM2Spec` into a `TM2ComputableInTimeSpace` with the strict
     input and output discipline
     carrying both `Model.TM2IODiscipline` and an all-stacks `totalSubSpace` peak bound.
   - `streamOutStrictIO_to_natList`: zero-buffer streaming machine with the strict input and
     output discipline for Theorem 1 carrying
     `Model.TM2IODiscipline` directly on the streaming `FinTM2`.
-/

open Turing Computability StateTransition Asymptotics Filter Real Finset BigOperators
open PrimeFinTM2.Model PrimeFinTM2.TM2

namespace PrimeFinTM2.TM2.Main

open StackProg

/-! ## Section 1: Syntactic `writeOnly` & `Model.TM2IODiscipline` Lifting -/

/-- Structural `writeOnly` checker on `StackProg.Action`: neither `pop k` nor `peek k`. -/
def Action.writeOnly {K : Type} {Γ : K → Type} {σ : Type} (k : K) : Action Γ σ → Prop
  | .done => True
  | .push _ _ a => Action.writeOnly k a
  | .peek k' _ a => k' ≠ k ∧ Action.writeOnly k a
  | .pop k' _ a => k' ≠ k ∧ Action.writeOnly k a
  | .load _ a => Action.writeOnly k a
  | .branch _ a b => Action.writeOnly k a ∧ Action.writeOnly k b

/-- Structural `writeOnly` checker on `StackProg.Prog`: neither `pop k` nor `peek k`. -/
def Prog.writeOnly {K : Type} {Γ : K → Type} {σ P : Type} (k : K) : Prog P Γ σ → Prop
  | .act a => Action.writeOnly k a
  | .seq p q => Prog.writeOnly k p ∧ Prog.writeOnly k q
  | .cond _ p q => Prog.writeOnly k p ∧ Prog.writeOnly k q
  | .loop _ p => Prog.writeOnly k p
  | .call _ => True

lemma specStmtNoPush_to_tm2 {K : Type} {Γ : K → Type} {Λ σ : Type}
    {k : K} {q : TM2.Stmt Γ Λ σ} (h : Model.stmtNoPush k q) :
    PrimeFinTM2.TM2.stmtNoPush k q := by
  induction q with
  | push _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | peek _ _ _ ih => exact ih h
  | pop _ _ _ ih => exact ih h
  | load _ _ ih => exact ih h
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | goto _ => trivial
  | halt => trivial

lemma specStmtWriteOnly_to_noPop {K : Type} {Γ : K → Type} {Λ σ : Type}
    {k : K} {q : TM2.Stmt Γ Λ σ} (h : Model.stmtWriteOnly k q) :
    PrimeFinTM2.TM2.stmtNoPop k q := by
  induction q with
  | push _ _ _ ih => exact ih h
  | peek _ _ _ ih => exact ih h.2
  | pop _ _ _ ih => exact ⟨h.1, ih h.2⟩
  | load _ _ ih => exact ih h
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | goto _ => trivial
  | halt => trivial

lemma Action.lift_specNoPush {K : Type} {Γ : K → Type} {σ P : Type} {body : P → Prog P Γ σ}
    (k : K) (a : Action Γ σ) (ha : a.noPush k)
    (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body)) (hexit : Model.stmtNoPush (some k) exit) :
    Model.stmtNoPush (some k) (a.lift exit) := by
  induction a with
  | done => exact hexit
  | push k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | peek _ _ a ih => exact ih ha
  | pop _ _ a ih => exact ih ha
  | load _ a ih => exact ih ha
  | branch _ a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

lemma Action.lift_specWriteOnly {K : Type} {Γ : K → Type} {σ P : Type} {body : P → Prog P Γ σ}
    (k : K) (a : Action Γ σ) (ha : Action.writeOnly k a)
    (exit : TM2.Stmt (MΓ body) (Lbl body) (Mσ body)) (hexit : Model.stmtWriteOnly (some k) exit) :
    Model.stmtWriteOnly (some k) (a.lift exit) := by
  induction a with
  | done => exact hexit
  | push _ _ a ih => exact ih ha
  | peek k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | pop k' _ a ih => exact ⟨fun h => ha.1 (Option.some.inj h), ih ha.2⟩
  | load _ a ih => exact ih ha
  | branch _ a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩

lemma Prog.compile_specNoPush {K : Type} {Γ : K → Type} {σ P : Type} (body : P → Prog P Γ σ)
    (k : K) (p : Prog P Γ σ) (hp : p.noPush k) (emb : p.Labels → Lbl body) (exit : Lbl body)
    (l : p.Labels) :
    Model.stmtNoPush (some k) (p.compile body emb exit l) := by
  induction p generalizing exit with
  | act a => exact Action.lift_specNoPush k a hp _ trivial
  | seq p q ihp ihq =>
    rcases l with l | l
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | cond _ p q ihp ihq =>
    rcases l with ⟨⟩ | (l | l)
    · exact ⟨trivial, trivial⟩
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | loop _ p ihp =>
    rcases l with ⟨⟩ | l
    · exact ⟨trivial, trivial⟩
    · exact ihp hp _ _ l
  | call _ => exact ⟨by simp, trivial⟩

lemma Prog.compile_specWriteOnly {K : Type} {Γ : K → Type} {σ P : Type} (body : P → Prog P Γ σ)
    (k : K) (p : Prog P Γ σ) (hp : Prog.writeOnly k p) (emb : p.Labels → Lbl body) (exit : Lbl body)
    (l : p.Labels) :
    Model.stmtWriteOnly (some k) (p.compile body emb exit l) := by
  induction p generalizing exit with
  | act a => exact Action.lift_specWriteOnly k a hp _ trivial
  | seq p q ihp ihq =>
    rcases l with l | l
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | cond _ p q ihp ihq =>
    rcases l with ⟨⟩ | (l | l)
    · exact ⟨trivial, trivial⟩
    · exact ihp hp.1 _ _ l
    · exact ihq hp.2 _ _ l
  | loop _ p ihp =>
    rcases l with ⟨⟩ | l
    · exact ⟨trivial, trivial⟩
    · exact ihp hp _ _ l
  | call _ => exact trivial

lemma toFinTM2_ioDiscipline {K : Type} {Γ : K → Type} {σ P : Type}
    [DecidableEq K] [Fintype K] [Fintype P] [Fintype σ]
    (k₀ k₁ : K) [Fintype (Γ k₀)] (s₀ : σ) (body : P → Prog P Γ σ) (main : P)
    (hne : k₀ ≠ k₁)
    (hnoPush : ∀ g, (body g).noPush k₀)
    (hwriteOnly : ∀ g, Prog.writeOnly k₁ (body g)) :
    Model.TM2IODiscipline (toFinTM2 k₀ k₁ s₀ body main) := by
  refine ⟨fun h => hne (Option.some.inj h), ?_, ?_⟩
  · intro l
    rcases l with _ | _ | ⟨g, lg⟩
    · exact ⟨by simp, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact Prog.compile_specNoPush body k₀ (body g) (hnoPush g) _ _ lg
  · intro l
    rcases l with _ | _ | ⟨g, lg⟩
    · exact trivial
    · exact ⟨by simp, ⟨trivial, trivial⟩⟩
    · exact Prog.compile_specWriteOnly body k₁ (body g) (hwriteOnly g) _ _ lg

lemma transferMapStackProg_writeOnly {K : Type} {Γ : K → Type} {σ P : Type}
    (src dst k : K) [Inhabited (Γ dst)] (hne : src ≠ k) (f : Γ src → Γ dst) (sl : Slot σ (Γ src)) :
    Prog.writeOnly k (transferMapStackProg (P := P) src dst f sl) :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

lemma famStmtToAction_writeOnly {I : Type} [DecidableEq I] {K : Type} {Γ : K → Type} {σ : Type}
    (subs : I → FinTM2) (i : I) (k : K) (q : TM2.Stmt (subs i).Γ (subs i).Λ (subs i).σ) :
    Action.writeOnly (.inl k) (famStmtToAction (Γ := Γ) (σ := σ) subs i q) := by
  induction q with
  | push _ _ _ ih => exact ih
  | peek _ _ _ ih => exact ⟨Sum.inr_ne_inl, ih⟩
  | pop _ _ _ ih => exact ⟨Sum.inr_ne_inl, ih⟩
  | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | goto _ => trivial
  | halt => trivial

lemma famDispatchList_writeOnly {I : Type} [DecidableEq I] {K : Type} {Γ : K → Type} {σ : Type}
    (subs : I → FinTM2) (i : I) (k : K) (ls : List (subs i).Λ) :
    Action.writeOnly (.inl k) (famDispatchList (Γ := Γ) (σ := σ) subs i ls) := by
  induction ls with
  | nil => trivial
  | cons _ _ ih => exact ⟨famStmtToAction_writeOnly subs i k _, ih⟩

lemma runFamilyProg_writeOnly {I : Type} [DecidableEq I] {K : Type} {Γ : K → Type} {σ P : Type}
    (subs : I → FinTM2) (i : I) (k : K) :
    Prog.writeOnly (.inl k) (runFamilyProg (Γ := Γ) (σ := σ) (P := P) subs i) := by
  exact ⟨trivial, famDispatchList_writeOnly subs i k _⟩

/-! ## Section 2: Strict Input and Output Discipline & All-Stacks Total-Space Wrapper for `TM2Spec` (Theorem 2) -/

private inductive StrictIOK | kIn | kTmpIn | kTmpOut | kOut deriving DecidableEq
private instance : Fintype StrictIOK where
  elems := {.kIn, .kTmpIn, .kTmpOut, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def strictIOΓ (αΓ βΓ : Type) : StrictIOK → Type
  | .kIn => αΓ
  | .kTmpIn => αΓ
  | .kTmpOut => βΓ
  | .kOut => βΓ

private abbrev StrictIOσ (αΓ βΓ : Type) := Option (αΓ ⊕ βΓ)

private def strictIOSlIn {αΓ βΓ : Type} : Slot (StrictIOσ αΓ βΓ) αΓ where
  get | some (.inl x) => some x | _ => none
  set _ | some x => some (.inl x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def strictIOSlOut {αΓ βΓ : Type} : Slot (StrictIOσ αΓ βΓ) βΓ where
  get | some (.inr x) => some x | _ => none
  set _ | some x => some (.inr x) | none => none
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

/-- Wraps any `M : TM2Spec ea eb f` in an explicit host `FinTM2` with the strict input and
output discipline, satisfying:
1. `Model.TM2IODiscipline M'.tm` (`k₀ ≠ k₁`, read/pop-only `k₀`, write-only `k₁`), and
2. peak **all-stacks** total space `(∑ k, (c.stk k).length) ≤ M'.space (ea a).length` at every step! -/
noncomputable def tm2SpecToStrictIOComputable
    {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (M : TM2Spec ea eb f)
    (time space : ℕ → ℕ)
    (hTime : ∀ a,
      2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 12 ≤ time (ea a).length)
    (hSpace : ∀ a,
      max (M.spaceOf a) (max (ea a).length (eb (f a)).length) + 1 +
        (ea a).length + (eb (f a)).length ≤ space (ea a).length) :
    Σ M' : TM2ComputableInTimeSpace ea eb f,
      PLift (Model.TM2IODiscipline M'.tm ∧
        ∀ a, ∀ i ≤ (M'.outputsFun a).steps, ∀ c : M'.tm.Cfg,
          (flip Bind.bind M'.tm.step)^[i]
            (some (initList M'.tm (List.map M'.inputAlphabet.invFun (ea a)))) = some c →
          (letI := M'.tm.kFin; ∑ k : M'.tm.K, (c.stk k).length) ≤ M'.space (ea a).length) := by
  let subs : Unit → FinTM2 := fun _ => M.tm
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpIn)) := ⟨(default : αΓ)⟩
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpOut)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kOut)) := ⟨(default : βΓ)⟩
  letI : Inhabited (FamΓ (strictIOΓ αΓ βΓ) subs (.inr ⟨(), M.tm.k₀⟩)) :=
    ⟨M.inputAlphabet.symm default⟩
  let slIn : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kIn)) :=
    strictIOSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slTmpIn : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpIn)) :=
    strictIOSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slSubOut : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inr ⟨(), M.tm.k₁⟩)) :=
    strictIOSlOut.liftFamEquiv M.outputAlphabet
  let slTmpOut : Slot (Famσ (StrictIOσ αΓ βΓ) subs) (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kTmpOut)) :=
    strictIOSlOut.liftFamEquiv (Equiv.refl βΓ)
  let prog : Prog Unit (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
    .seq (transferMapStackProg (.inl StrictIOK.kIn) (.inl StrictIOK.kTmpIn) _root_.id slIn)
    (.seq (transferMapStackProg (.inl StrictIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmpIn)
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl StrictIOK.kTmpOut) M.outputAlphabet slSubOut)
          (transferMapStackProg (.inl StrictIOK.kTmpOut) (.inl StrictIOK.kOut) _root_.id slTmpOut))))
  letI : Fintype (FamΓ (strictIOΓ αΓ βΓ) subs (.inl .kIn)) := inferInstanceAs (Fintype αΓ)
  let tmHost : FinTM2 :=
    toFinTM2 (K := FamK StrictIOK subs) (Γ := FamΓ (strictIOΓ αΓ βΓ) subs)
      (σ := Famσ (StrictIOσ αΓ βΓ) subs) (P := Unit)
      (.inl .kIn) (.inl .kOut) (none, none) (fun _ => prog) ()
  have hIO : Model.TM2IODiscipline tmHost := by
    refine toFinTM2_ioDiscipline (.inl StrictIOK.kIn) (.inl StrictIOK.kOut)
      (none, none) (fun _ => prog) () (by simp) ?_ ?_
    · intro _
      exact
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs () StrictIOK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         transferMapStackProg_noPush _ _ _ (by simp) _ _⟩⟩⟩⟩
    · intro _
      exact
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨runFamilyProg_writeOnly subs () StrictIOK.kOut,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
         transferMapStackProg_writeOnly _ _ _ (by simp) _ _⟩⟩⟩⟩
  have hrunOut : ∀ a : α,
      TM2OutputsInTimeSpace tmHost ((ea a).map (Equiv.refl αΓ).invFun)
        (some ((eb (f a)).map (Equiv.refl βΓ).invFun))
        (2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 12)
        (max (M.spaceOf a) (max (ea a).length (eb (f a)).length) + 1) := by
    intro a
    have hrun : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog) prog
        (initStore (.inl StrictIOK.kIn) (none, none) ((ea a).map (Equiv.refl αΓ)))
        (2 * M.timeOf a + 4 * (ea a).length + 4 * (eb (f a)).length + 10) 0
        (max (M.spaceOf a) (max (ea a).length (eb (f a)).length))
        (haltStore (.inl StrictIOK.kOut) (none, none) ((eb (f a)).map (Equiv.refl βΓ))) := by
      let _ := M.tm.kDecidableEq
      let _ := M.tm.kFin
      set la : List αΓ := ea a
      set lb : List βΓ := eb (f a)
      set S : ℕ := max (M.spaceOf a) (max la.length lb.length)
      rcases M.runs a with ⟨hM, hspM⟩
      have hfilt : (Finset.univ.filter (fun k : StrictIOK => k ≠ StrictIOK.kIn ∧ k ≠ StrictIOK.kOut)) =
          {.kTmpIn, .kTmpOut} := by ext k; cases k <;> simp
      let h0 : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kIn => la | _ => []
      let h1 : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kTmpIn => la.reverse | _ => []
      let hNil : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun _ => []
      let h4 : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kTmpOut => lb.reverse | _ => []
      let hEnd : ∀ k : StrictIOK, List (strictIOΓ αΓ βΓ k) := fun k => match k with | .kOut => lb | _ => []
      let s0 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs h0 (emptyFamStk subs)⟩
      let s1 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs h1 (emptyFamStk subs)⟩
      let s2 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (initList M.tm (la.map M.inputAlphabet.invFun)).stk)⟩
      let s3 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs hNil
          (Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk)⟩
      let s4 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs h4 (emptyFamStk subs)⟩
      let s5 : Store (FamΓ (strictIOΓ αΓ βΓ) subs) (Famσ (StrictIOσ αΓ βΓ) subs) :=
        ⟨(none, none), combineFamStk subs hEnd (emptyFamStk subs)⟩
      have hs0_eq : initStore (K := FamK StrictIOK subs) (Γ := FamΓ (strictIOΓ αΓ βΓ) subs)
          (.inl StrictIOK.kIn) ((none, none) : Famσ (StrictIOσ αΓ βΓ) subs)
          (la.map (Equiv.refl αΓ : αΓ ≃ FamΓ (strictIOΓ αΓ βΓ) subs (.inl StrictIOK.kIn))) = s0 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [h0, combineFamStk]
        · simp [combineFamStk, emptyFamStk]
      have hs5_eq : s5 = haltStore (K := FamK StrictIOK subs) (Γ := FamΓ (strictIOΓ αΓ βΓ) subs)
          (.inl StrictIOK.kOut) ((none, none) : Famσ (StrictIOσ αΓ βΓ) subs)
          (lb.map (Equiv.refl βΓ : βΓ ≃ FamΓ (strictIOΓ αΓ βΓ) subs (.inl StrictIOK.kOut))) := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [hEnd, combineFamStk]
        · simp [combineFamStk, emptyFamStk]
      have hws_hNil : storeWorkSpace StrictIOK.kIn StrictIOK.kOut
          (⟨none, hNil⟩ : Store (strictIOΓ αΓ βΓ) (StrictIOσ αΓ βΓ)) = 0 := by
        unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
      have r1 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl StrictIOK.kIn) (.inl StrictIOK.kTmpIn) _root_.id slIn)
          s0 (2 * la.length + 2) 0 S s1 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inl StrictIOK.kIn) (.inl StrictIOK.kTmpIn) (by simp) _root_.id slIn s0
        have hws : storeWorkSpace (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) s0 = 0 := by
          rw [storeWorkSpace_combineFam, totalFamSpace_empty]
          unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
        have hlen : (s0.stk (.inl StrictIOK.kIn)).length = la.length := rfl
        have hcond : ¬ (((Sum.inl StrictIOK.kIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kIn ∧
            (Sum.inl StrictIOK.kIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kOut) ∨
            (Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) = .inl StrictIOK.kIn ∨
            (Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) = .inl StrictIOK.kOut) := by simp
        simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s0, h0, h1, combineFamStk, Function.update]
        · simp [s0, combineFamStk, Function.update]
      have r2 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl StrictIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) M.inputAlphabet.invFun slTmpIn)
          s1 (2 * la.length + 2) 0 S s2 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inl StrictIOK.kTmpIn) (.inr ⟨(), M.tm.k₀⟩) Sum.inl_ne_inr
          M.inputAlphabet.invFun slTmpIn s1
        have hlen : (s1.stk (.inl StrictIOK.kTmpIn)).length = la.length := by
          change (h1 StrictIOK.kTmpIn).length = _; simp [h1]
        have hcond : ((Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kIn ∧
            (Sum.inl StrictIOK.kTmpIn : FamK StrictIOK subs) ≠ .inl StrictIOK.kOut) ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK StrictIOK subs) = .inl StrictIOK.kIn ∨
            (Sum.inr ⟨(), M.tm.k₀⟩ : FamK StrictIOK subs) = .inl StrictIOK.kOut := .inl (by simp)
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s1, h1, hNil, combineFamStk, Function.update]
        · by_cases hk : k = M.tm.k₀
          · subst k
            simp [s1, h1, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK StrictIOK subs) ≠ .inr ⟨(), M.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      have r3 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) s2 (2 * M.timeOf a + 2) 0 S s3 := by
        have hr := runFamilyProg_spec (K := StrictIOK) (Γ := strictIOΓ αΓ βΓ) (σ := StrictIOσ αΓ βΓ)
          subs () StrictIOK.kIn StrictIOK.kOut (fun _ => prog) none hNil hM hspM
        rw [hws_hNil, zero_add] at hr
        exact hr.mono le_rfl le_rfl (le_max_left _ _)
      have r4 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M.tm.k₁⟩) (.inl StrictIOK.kTmpOut) M.outputAlphabet slSubOut)
          s3 (2 * lb.length + 2) 0 S s4 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inr ⟨(), M.tm.k₁⟩) (.inl StrictIOK.kTmpOut) Sum.inr_ne_inl
          M.outputAlphabet slSubOut s3
        have hlen : (s3.stk (.inr ⟨(), M.tm.k₁⟩)).length = lb.length := by
          change ((Function.update (emptyFamStk subs) () (haltList M.tm (lb.map M.outputAlphabet.invFun)).stk) () M.tm.k₁).length = _
          simp [haltList]
        have hcond : ((Sum.inr ⟨(), M.tm.k₁⟩ : FamK StrictIOK subs) ≠ .inl StrictIOK.kIn ∧
            (Sum.inr ⟨(), M.tm.k₁⟩ : FamK StrictIOK subs) ≠ .inl StrictIOK.kOut) ∨
            (Sum.inl StrictIOK.kTmpOut : FamK StrictIOK subs) = .inl StrictIOK.kIn ∨
            (Sum.inl StrictIOK.kTmpOut : FamK StrictIOK subs) = .inl StrictIOK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s3, hNil, h4, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
        · by_cases hk : k = M.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK StrictIOK subs) ≠ .inr ⟨(), M.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      have r5 : RunsWithin (.inl StrictIOK.kIn) (.inl StrictIOK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl StrictIOK.kTmpOut) (.inl StrictIOK.kOut) _root_.id slTmpOut)
          s4 (2 * lb.length + 2) 0 S s5 := by
        have hr := transferMapStackProg_spec (k₀ := .inl StrictIOK.kIn) (k₁ := .inl StrictIOK.kOut)
          (body := fun _ => prog) (.inl StrictIOK.kTmpOut) (.inl StrictIOK.kOut) (by simp) _root_.id slTmpOut s4
        have hlen : (s4.stk (.inl StrictIOK.kTmpOut)).length = lb.length := by
          change (h4 StrictIOK.kTmpOut).length = _; simp [h4]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [s4, h4, hEnd, combineFamStk, Function.update]
        · simp [s4, combineFamStk, Function.update]
      rw [hs0_eq, ← hs5_eq]
      exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)
    exact (hrun.toTM2OutputsInTimeSpace (s₀ := (none, none)) (main := ())).mono
      (by omega) (by omega)
  let M' : TM2ComputableInTimeSpace ea eb f := {
    tm := tmHost
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl βΓ
    time := time
    space := space
    outputsFun := fun a =>
      (hrunOut a).mono (hTime a) (le_trans (by omega) (hSpace a))
  }
  refine ⟨M', ⟨⟨hIO, fun a i hi c hc => ?_⟩⟩⟩
  have htot := totalSubSpace_le_of_io_monotone tmHost
    (fun l => specStmtNoPush_to_tm2 (hIO.2.1 l))
    (fun l => specStmtWriteOnly_to_noPop (hIO.2.2 l))
    (hrunOut a) i hi c hc
  simp only [List.length_map] at htot
  exact le_trans htot (hSpace a)

/-! ## Section 3: Zero-Buffer Streaming Combinator with the Strict Input and Output Discipline (Theorem 1) -/

private inductive StrictStreamK | kIn | kInTmp | kTmp | kOut deriving DecidableEq
private instance : Fintype StrictStreamK where
  elems := {.kIn, .kInTmp, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def strictStreamΓ (αΓ outΓ : Type) : StrictStreamK → Type
  | .kIn => αΓ
  | .kInTmp => αΓ
  | .kTmp => Bool
  | .kOut => outΓ

private abbrev StrictStreamσ (αΓ outΓ : Type) := Option (αΓ ⊕ Bool ⊕ outΓ) × Bool × Bool

private def strictStreamSlIn {αΓ outΓ : Type} : Slot (StrictStreamσ αΓ outΓ) αΓ where
  get v := match v.1 with | some (.inl x) => some x | _ => none
  set v o := (o.map .inl, v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def strictStreamSlBool {αΓ outΓ : Type} : Slot (StrictStreamσ αΓ outΓ) Bool where
  get v := match v.1 with | some (.inr (.inl b)) => some b | _ => none
  set v o := (o.map (fun b => .inr (.inl b)), v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

private def strictStreamSlStepOut {αΓ outΓ : Type} : Slot (StrictStreamσ αΓ outΓ) (Bool ⊕ outΓ) where
  get v := match v.1 with | some (.inr x) => some x | _ => none
  set v o := (o.map .inr, v.2)
  get_set _ o := by cases o <;> rfl
  set_set _ _ _ := rfl

/-- Version of `TM2Spec.streamOut` with the strict input and output discipline: returns both the zero-buffer streaming
`TM2ComputableInTimeSpace` machine and its formal `Model.TM2IODiscipline` proof (`k₀ ≠ k₁`,
read/pop-only `k₀`, strictly write-only `k₁`). -/
noncomputable def streamOutStrictIO
    {α S αΓ outΓ : Type} [Fintype αΓ] [Fintype outΓ] [Inhabited αΓ] [Inhabited outΓ]
    {ea : α → List αΓ} {es : S → List Bool}
    {init : α → S} {step : S → (S × List outΓ) ⊕ List outΓ}
    (totalOut : α → List outΓ)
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
        (init a) (totalOut a) (stepTotalT (init a)) (stepPeakS (init a)))
    (time space : ℕ → ℕ)
    (hTime : ∀ a,
      2 * M_init.timeOf a + 4 * (ea a).length + 4 * (es (init a)).length +
        stepTotalT (init a) + 16 ≤ time (ea a).length)
    (hSpace : ∀ a,
      max (M_init.spaceOf a) (max (stepPeakS (init a)) (max (ea a).length (es (init a)).length)) + 1 ≤
        space (ea a).length) :
    Σ M : TM2ComputableInTimeSpace ea _root_.id totalOut, PLift (Model.TM2IODiscipline M.tm) := by
  let subs : Bool → FinTM2 := fun b => if b then M_step.tm else M_init.tm
  letI : Inhabited (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kInTmp)) := ⟨(default : αΓ)⟩
  letI : Inhabited (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kTmp)) := ⟨false⟩
  letI : Inhabited (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kOut)) := ⟨(default : outΓ)⟩
  letI : Inhabited (FamΓ (strictStreamΓ αΓ outΓ) subs (.inr ⟨false, M_init.tm.k₀⟩)) :=
    ⟨M_init.inputAlphabet.symm default⟩
  letI : Inhabited (FamΓ (strictStreamΓ αΓ outΓ) subs (.inr ⟨true, M_step.tm.k₀⟩)) :=
    ⟨M_step.inputAlphabet.symm false⟩
  let slIn : Slot (Famσ (StrictStreamσ αΓ outΓ) subs) (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kIn)) :=
    strictStreamSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slInTmp : Slot (Famσ (StrictStreamσ αΓ outΓ) subs) (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kInTmp)) :=
    strictStreamSlIn.liftFamEquiv (Equiv.refl αΓ)
  let slTmp : Slot (Famσ (StrictStreamσ αΓ outΓ) subs) (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kTmp)) :=
    strictStreamSlBool.liftFamEquiv (Equiv.refl Bool)
  let slInitOut : Slot (Famσ (StrictStreamσ αΓ outΓ) subs) (FamΓ (strictStreamΓ αΓ outΓ) subs (.inr ⟨false, M_init.tm.k₁⟩)) :=
    strictStreamSlBool.liftFamEquiv M_init.outputAlphabet
  let slStepOut : Slot (Famσ (StrictStreamσ αΓ outΓ) subs) (FamΓ (strictStreamΓ αΓ outΓ) subs (.inr ⟨true, M_step.tm.k₁⟩)) :=
    strictStreamSlStepOut.liftFamEquiv M_step.outputAlphabet
  let setFlagsInit : Action (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
    .load (fun v => ((none, true, false), v.2)) .done
  let setChunkFlag : Action (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
    .load (fun v => ((none, v.1.2.1, true), v.2)) .done
  let popChunkAct : Action (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
    .pop (.inr ⟨true, M_step.tm.k₁⟩)
      (fun v o =>
        match o.map M_step.outputAlphabet with
        | some (.inr y) => ((some (.inr (.inr y)), v.1.2.1, true), v.2)
        | some (.inl doneFlag) => ((none, !doneFlag, false), v.2)
        | none => ((none, false, false), v.2))
      (.branch (fun v => v.1.2.2)
        (.push (.inl StrictStreamK.kOut)
          (fun v => match v.1.1 with | some (.inr (.inr y)) => y | _ => default)
          (.load (fun v => ((none, v.1.2.1, true), v.2)) .done))
        .done)
  let extractBit : M_step.tm.Γ M_step.tm.k₁ → Bool := fun x =>
    match M_step.outputAlphabet x with | .inl b => b | .inr _ => false
  let chunkLoop : Prog Unit (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
    .seq (.act setChunkFlag) (.loop (fun v => v.1.2.2) (.act popChunkAct))
  let mainLoop : Prog Unit (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
    .loop (fun v => v.1.2.1)
      (.seq (runFamilyProg subs true)
      (.seq chunkLoop
      (.cond (fun v => v.1.2.1)
        (.seq (transferMapStackProg (.inr ⟨true, M_step.tm.k₁⟩) (.inl StrictStreamK.kTmp) extractBit slStepOut)
              (transferMapStackProg (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp))
        (.act .done))))
  let prog : Prog Unit (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
    .seq (transferMapStackProg (.inl StrictStreamK.kIn) (.inl StrictStreamK.kInTmp) _root_.id slIn)
    (.seq (transferMapStackProg (.inl StrictStreamK.kInTmp) (.inr ⟨false, M_init.tm.k₀⟩) M_init.inputAlphabet.invFun slInTmp)
    (.seq (runFamilyProg subs false)
    (.seq (transferMapStackProg (.inr ⟨false, M_init.tm.k₁⟩) (.inl StrictStreamK.kTmp) M_init.outputAlphabet slInitOut)
    (.seq (transferMapStackProg (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp)
    (.seq (.act setFlagsInit) mainLoop)))))
  letI : Fintype (FamΓ (strictStreamΓ αΓ outΓ) subs (.inl .kIn)) := inferInstanceAs (Fintype αΓ)
  let tmHost : FinTM2 :=
    toFinTM2 (K := FamK StrictStreamK subs) (Γ := FamΓ (strictStreamΓ αΓ outΓ) subs)
      (σ := Famσ (StrictStreamσ αΓ outΓ) subs) (P := Unit)
      (.inl .kIn) (.inl .kOut) ((none, false, false), none) (fun _ => prog) ()
  have hIO : Model.TM2IODiscipline tmHost := by
    refine toFinTM2_ioDiscipline (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut)
      ((none, false, false), none) (fun _ => prog) () (by simp) ?_ ?_
    · intro _
      refine
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs false StrictStreamK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨trivial,
         ⟨runFamilyProg_noPush subs true StrictStreamK.kIn,
         ⟨⟨trivial, ⟨⟨by simp, trivial⟩, trivial⟩⟩,
          ⟨⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
            transferMapStackProg_noPush _ _ _ (by simp) _ _⟩,
           trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · intro _
      refine
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨runFamilyProg_writeOnly subs false StrictStreamK.kOut,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
        ⟨trivial,
         ⟨runFamilyProg_writeOnly subs true StrictStreamK.kOut,
         ⟨⟨trivial, ⟨Sum.inr_ne_inl, ⟨trivial, trivial⟩⟩⟩,
          ⟨⟨transferMapStackProg_writeOnly _ _ _ (by simp) _ _,
            transferMapStackProg_writeOnly _ _ _ (by simp) _ _⟩,
           trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  refine ⟨{
    tm := tmHost
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl outΓ
    time := time
    space := space
    outputsFun := fun a => ?_
  }, ⟨hIO⟩⟩
  have hrun : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog) prog
      (initStore (.inl StrictStreamK.kIn) ((none, false, false), none) ((ea a).map (Equiv.refl αΓ)))
      (2 * M_init.timeOf a + 4 * (ea a).length + 4 * (es (init a)).length + stepTotalT (init a) + 14) 0
      (max (M_init.spaceOf a) (max (stepPeakS (init a)) (max (ea a).length (es (init a)).length)))
      (haltStore (.inl StrictStreamK.kOut) ((none, false, false), none) ((totalOut a).map (Equiv.refl outΓ))) := by
    let _ := M_init.tm.kDecidableEq
    let _ := M_init.tm.kFin
    let _ := M_step.tm.kDecidableEq
    let _ := M_step.tm.kFin
    have hfilt : (Finset.univ.filter (fun k : StrictStreamK => k ≠ StrictStreamK.kIn ∧ k ≠ StrictStreamK.kOut)) =
        {.kInTmp, .kTmp} := by ext k; cases k <;> simp
    let hOutOnly : List outΓ → ∀ k : StrictStreamK, List (strictStreamΓ αΓ outΓ k) := fun acc k =>
      match k with | .kOut => acc | _ => []
    have hws_hOutOnly : ∀ (acc : List outΓ) (v : StrictStreamσ αΓ outΓ),
        storeWorkSpace StrictStreamK.kIn StrictStreamK.kOut
          (⟨v, hOutOnly acc⟩ : Store (strictStreamΓ αΓ outΓ) (StrictStreamσ αΓ outΓ)) = 0 := by
      intro acc v; unfold storeWorkSpace
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
    have hchunk_loop : ∀ (doneFlag : Bool) (tail : List (M_step.tm.Γ M_step.tm.k₁))
        (ys acc : List outΓ) (B : ℕ),
        (ys.length + 1 + tail.length ≤ B) →
        RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.2.2) (.act popChunkAct))
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm ((ys.map (fun y => M_step.outputAlphabet.invFun (.inr y))) ++
                (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail))).stk)⟩
          (2 * ys.length + 3) 0 B
          ⟨((none, !doneFlag, false), none), combineFamStk subs (hOutOnly (ys.reverse ++ acc))
            (Function.update (emptyFamStk subs) true (haltList M_step.tm tail).stk)⟩ := by
      intro doneFlag tail ys
      induction ys with
      | nil =>
        intro acc B hB
        let stIn : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail)).stk)⟩
        let stOut : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, !doneFlag, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm tail).stk)⟩
        have hpop : popChunkAct.run stIn = stOut := by
          have hstk_val : stIn.stk (.inr ⟨true, M_step.tm.k₁⟩) =
              M_step.outputAlphabet.invFun (.inl doneFlag) :: tail := by
            simp [stIn, combineFamStk, haltList]
          dsimp only [popChunkAct, Action.run]
          rw [hstk_val]
          simp only [List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
            Equiv.apply_symm_apply, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨b, k⟩
          · simp [stIn, combineFamStk, Function.update]
          · cases b with
            | false => simp [stIn, combineFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₁
              · subst k; simp [combineFamStk, haltList, Function.update]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨true, M_step.tm.k₁⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [stIn, combineFamStk, haltList, Function.update, hk, hne]
        have htot_halt : ∀ l : List (M_step.tm.Γ M_step.tm.k₁),
            totalSubSpace M_step.tm (haltList M_step.tm l).stk = l.length := by
          intro l; unfold totalSubSpace haltList
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
          have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
              (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hz, add_zero]; simp
        have hwsIn : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) stIn ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]; simp only [List.length_cons]; omega
        have hwsOut : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) stOut ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]; omega
        have r1 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (.act popChunkAct) stIn 1 0 B stOut := by
          rw [← hpop]
          exact RunsWithin.act_le popChunkAct stIn hwsIn (by rw [hpop]; exact hwsOut)
        have r2 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (.loop (fun v => v.1.2.2) (.act popChunkAct)) stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
        exact (RunsWithin.loop_true (f := fun v => v.1.2.2) rfl r1 r2).mono
          (by simp : 1 + 1 + 1 ≤ 2 * ([] : List outΓ).length + 3)
          (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons y ys ih =>
        intro acc B hB
        let stIn : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm ((M_step.outputAlphabet.invFun (.inr y) ::
                ys.map (fun z => M_step.outputAlphabet.invFun (.inr z))) ++
                (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail))).stk)⟩
        let stNext : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly (y :: acc))
            (Function.update (emptyFamStk subs) true
              (haltList M_step.tm ((ys.map (fun z => M_step.outputAlphabet.invFun (.inr z))) ++
                (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail))).stk)⟩
        have hpop : popChunkAct.run stIn = stNext := by
          have hstk_val : stIn.stk (.inr ⟨true, M_step.tm.k₁⟩) =
              M_step.outputAlphabet.invFun (.inr y) ::
                (ys.map (fun z => M_step.outputAlphabet.invFun (.inr z)) ++
                  (M_step.outputAlphabet.invFun (.inl doneFlag) :: tail)) := by
            simp [stIn, combineFamStk, haltList]
          dsimp only [popChunkAct, Action.run]
          rw [hstk_val]
          simp only [List.head?_cons, Option.map_some, Equiv.invFun_as_coe,
            Equiv.apply_symm_apply, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; rcases j with k | ⟨b, k⟩
          · cases k <;> simp [stIn, hOutOnly, combineFamStk, Function.update]
          · cases b with
            | false => simp [stIn, combineFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₁
              · subst k; simp [combineFamStk, haltList, Function.update]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨true, M_step.tm.k₁⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [stIn, combineFamStk, haltList, Function.update, hk, hne]
        have htot_halt : ∀ l : List (M_step.tm.Γ M_step.tm.k₁),
            totalSubSpace M_step.tm (haltList M_step.tm l).stk = l.length := by
          intro l; unfold totalSubSpace haltList
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
          have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
              (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                (fun h => by rw [h]; exact l) (fun _ => [])).length = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
          rw [hz, add_zero]; simp
        have hwsIn : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) stIn ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]
          simp only [List.cons_append, List.length_cons, List.length_append, List.length_map] at hB ⊢; omega
        have hwsNext : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) stNext ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_update_empty, hws_hOutOnly, zero_add]
          change totalSubSpace M_step.tm _ ≤ B
          rw [htot_halt]
          simp only [List.length_append, List.length_map, List.length_cons] at hB ⊢; omega
        have r1 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (.act popChunkAct) stIn 1 0 B stNext := by
          rw [← hpop]
          exact RunsWithin.act_le popChunkAct stIn hwsIn (by rw [hpop]; exact hwsNext)
        have rRest := ih (y :: acc) B (by simp only [List.length_cons] at hB; omega)
        have hrev : ys.reverse ++ (y :: acc) = (y :: ys).reverse ++ acc := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hrev] at rRest
        exact (RunsWithin.loop_true rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    have hmain_loop : ∀ {st : S} {out : List outΓ} {t sp : ℕ},
        StreamTrace step
          (fun z => 2 * M_step.timeOf z +
            2 * (match step z with | .inl (_, ch) => ch.length | .inr ch => ch.length) +
            4 * (match step z with | .inl (z', _) => (es z').length | .inr _ => 0) + 16)
          (fun z => max (M_step.spaceOf z)
            (match step z with | .inl (z', _) => (es z').length | .inr _ => 0))
          st out t sp →
        ∀ (acc : List outΓ),
          RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog) mainLoop
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (initList M_step.tm ((es st).map M_step.inputAlphabet.invFun)).stk)⟩
            (t + 1) 0 sp
            ⟨((none, false, false), none), combineFamStk subs (hOutOnly (out ++ acc)) (emptyFamStk subs)⟩ := by
      intro st out t sp htr
      induction htr with
      | @done st ch hstep =>
        intro acc
        set encIn := (es st).map M_step.inputAlphabet.invFun
        set encOut := (streamStepEnc es (step st)).map M_step.outputAlphabet.invFun
        rcases M_step.runs st with ⟨hM, hspM⟩
        set Sst : ℕ := max (M_step.spaceOf st) (match step st with | .inl (st', _) => (es st').length | .inr _ => 0)
        have rM : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (runFamilyProg subs true)
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (initList M_step.tm encIn).stk)⟩
            (2 * M_step.timeOf st + 2) 0 Sst
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩ := by
          have hr := runFamilyProg_spec (K := StrictStreamK) (Γ := strictStreamΓ αΓ outΓ) (σ := StrictStreamσ αΓ outΓ)
            subs true StrictStreamK.kIn StrictStreamK.kOut (fun _ => prog) (none, true, false) (hOutOnly acc) hM hspM
          rw [hws_hOutOnly, zero_add] at hr
          exact hr.mono le_rfl le_rfl (le_max_left _ _)
        have hencOut : encOut = (ch.reverse.map (fun y => M_step.outputAlphabet.invFun (.inr y))) ++
            [M_step.outputAlphabet.invFun (.inl true)] := by
          simp [encOut, hstep, streamStepEnc, List.map_append, List.map_map, Function.comp_def]
        have hlen_le : ch.reverse.length + 1 + 0 ≤ Sst := by
          have hhalt_sp := hspM hM.steps le_rfl (haltList M_step.tm encOut) hM.evals_in_steps
          have htot_halt : totalSubSpace M_step.tm (haltList M_step.tm encOut).stk = encOut.length := by
            unfold totalSubSpace haltList
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
            have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
                (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                  (fun h => by rw [h]; exact encOut) (fun _ => [])).length = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [hz, add_zero]; simp
          rw [htot_halt, hencOut] at hhalt_sp
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hhalt_sp
          dsimp only [Sst]; omega
        let sAfterM : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        let sFlag : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        have hwsM : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) sAfterM ≤ Sst := rM.end_le_space
        have rFlag : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (.act setChunkFlag) sAfterM 1 0 Sst sFlag :=
          RunsWithin.act_le setChunkFlag sAfterM hwsM hwsM
        have rChunk := hchunk_loop true [] ch.reverse acc Sst hlen_le
        rw [← hencOut, List.reverse_reverse] at rChunk
        have hhalt_nil : Function.update (emptyFamStk subs) true (haltList M_step.tm []).stk = emptyFamStk subs := by
          funext b k
          cases b with
          | false => simp [Function.update, emptyFamStk]
          | true =>
            simp only [Function.update_self, haltList, emptyFamStk]
            by_cases hk : k = M_step.tm.k₁
            · subst k; simp
            · simp [hk]
        rw [hhalt_nil] at rChunk
        let sDone : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, false, false), none), combineFamStk subs (hOutOnly (ch ++ acc)) (emptyFamStk subs)⟩
        have hwsDone : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) sDone ≤ Sst := rChunk.end_le_space
        have rCond : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (.cond (fun v => v.1.2.1)
              (.seq (transferMapStackProg (.inr ⟨true, M_step.tm.k₁⟩) (.inl StrictStreamK.kTmp) extractBit slStepOut)
                    (transferMapStackProg (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp))
              (.act .done))
            sDone 2 0 Sst sDone :=
          RunsWithin.cond_false rfl (RunsWithin.act_le .done sDone hwsDone hwsDone)
        have rExit : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            mainLoop sDone 1 0 Sst sDone :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsDone
        have rBody := rM.seq ((rFlag.seq rChunk).seq rCond)
        refine (RunsWithin.loop_true rfl rBody rExit).mono ?_ (by simp) (by simp)
        rw [hstep]; simp only [List.length_reverse]; omega
      | @more st st' ch outRest t' sp' hstep rest ih =>
        intro acc
        set encIn := (es st).map M_step.inputAlphabet.invFun
        set encOut := (streamStepEnc es (step st)).map M_step.outputAlphabet.invFun
        set tailBits : List (M_step.tm.Γ M_step.tm.k₁) :=
          (es st').map (fun b => M_step.outputAlphabet.invFun (.inl b))
        rcases M_step.runs st with ⟨hM, hspM⟩
        set Sst : ℕ := max (M_step.spaceOf st) (match step st with | .inl (z', _) => (es z').length | .inr _ => 0)
        have rM : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (runFamilyProg subs true)
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (initList M_step.tm encIn).stk)⟩
            (2 * M_step.timeOf st + 2) 0 Sst
            ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
              (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩ := by
          have hr := runFamilyProg_spec (K := StrictStreamK) (Γ := strictStreamΓ αΓ outΓ) (σ := StrictStreamσ αΓ outΓ)
            subs true StrictStreamK.kIn StrictStreamK.kOut (fun _ => prog) (none, true, false) (hOutOnly acc) hM hspM
          rw [hws_hOutOnly, zero_add] at hr
          exact hr.mono le_rfl le_rfl (le_max_left _ _)
        have hencOut : encOut = (ch.reverse.map (fun y => M_step.outputAlphabet.invFun (.inr y))) ++
            (M_step.outputAlphabet.invFun (.inl false) :: tailBits) := by
          simp [encOut, tailBits, hstep, streamStepEnc, List.map_append, List.map_map, Function.comp_def]
        have hlen_le : ch.reverse.length + 1 + tailBits.length ≤ Sst := by
          have hhalt_sp := hspM hM.steps le_rfl (haltList M_step.tm encOut) hM.evals_in_steps
          have htot_halt : totalSubSpace M_step.tm (haltList M_step.tm encOut).stk = encOut.length := by
            unfold totalSubSpace haltList
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M_step.tm.k₁)]
            have hz : ∑ j ∈ Finset.univ.erase M_step.tm.k₁,
                (@dite (List (M_step.tm.Γ j)) (j = M_step.tm.k₁) (M_step.tm.kDecidableEq j M_step.tm.k₁)
                  (fun h => by rw [h]; exact encOut) (fun _ => [])).length = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [hz, add_zero]; simp
          rw [htot_halt, hencOut] at hhalt_sp
          simp only [List.length_append, List.length_map, List.length_cons] at hhalt_sp
          dsimp only [Sst]; omega
        let sAfterM : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        let sFlag : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, true), none), combineFamStk subs (hOutOnly acc)
            (Function.update (emptyFamStk subs) true (haltList M_step.tm encOut).stk)⟩
        have hwsM : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) sAfterM ≤ Sst := rM.end_le_space
        have rFlag : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (.act setChunkFlag) sAfterM 1 0 Sst sFlag :=
          RunsWithin.act_le setChunkFlag sAfterM hwsM hwsM
        have rChunk := hchunk_loop false tailBits ch.reverse acc Sst hlen_le
        rw [← hencOut, List.reverse_reverse] at rChunk
        let sAfterChunk : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly (ch ++ acc))
            (Function.update (emptyFamStk subs) true (haltList M_step.tm tailBits).stk)⟩
        let hTmpOut : ∀ k : StrictStreamK, List (strictStreamΓ αΓ outΓ k) := fun k =>
          match k with | .kTmp => (es st').reverse | .kOut => ch ++ acc | _ => []
        let sMid : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs hTmpOut (emptyFamStk subs)⟩
        let sNext : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
          ⟨((none, true, false), none), combineFamStk subs (hOutOnly (ch ++ acc))
            (Function.update (emptyFamStk subs) true
              (initList M_step.tm ((es st').map M_step.inputAlphabet.invFun)).stk)⟩
        have rT1 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (transferMapStackProg (.inr ⟨true, M_step.tm.k₁⟩) (.inl StrictStreamK.kTmp) extractBit slStepOut)
            sAfterChunk (2 * (es st').length + 2) 0 Sst sMid := by
          have hr := transferMapStackProg_spec (k₀ := .inl StrictStreamK.kIn) (k₁ := .inl StrictStreamK.kOut) (body := fun _ => prog)
            (.inr ⟨true, M_step.tm.k₁⟩) (.inl StrictStreamK.kTmp) Sum.inr_ne_inl extractBit slStepOut sAfterChunk
          have hlen : (sAfterChunk.stk (.inr ⟨true, M_step.tm.k₁⟩)).length = (es st').length := by
            change ((Function.update (emptyFamStk subs) true (haltList M_step.tm tailBits).stk) true M_step.tm.k₁).length = _
            simp [haltList, tailBits]
          have hcond : ((Sum.inr ⟨true, M_step.tm.k₁⟩ : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kIn ∧
              (Sum.inr ⟨true, M_step.tm.k₁⟩ : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kOut) ∨
              (Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) = .inl StrictStreamK.kIn ∨
              (Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) = .inl StrictStreamK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
          simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl rChunk.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨b, k⟩
          · cases k <;> simp [sAfterChunk, hOutOnly, hTmpOut, combineFamStk, haltList, tailBits,
              extractBit, Function.update, List.map_map, Function.comp_def, Equiv.invFun_as_coe]
          · cases b with
            | false => simp [sAfterChunk, combineFamStk, emptyFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₁
              · subst k; simp [combineFamStk, emptyFamStk, Function.update]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨true, M_step.tm.k₁⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [sAfterChunk, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
        have rT2 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
            (transferMapStackProg (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp)
            sMid (2 * (es st').length + 2) 0 Sst sNext := by
          have hr := transferMapStackProg_spec (k₀ := .inl StrictStreamK.kIn) (k₁ := .inl StrictStreamK.kOut) (body := fun _ => prog)
            (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) Sum.inl_ne_inr M_step.inputAlphabet.invFun slTmp sMid
          have hlen : (sMid.stk (.inl StrictStreamK.kTmp)).length = (es st').length := by
            change (hTmpOut StrictStreamK.kTmp).length = _; simp [hTmpOut]
          have hcond : ((Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kIn ∧
              (Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kOut) ∨
              (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StrictStreamK subs) = .inl StrictStreamK.kIn ∨
              (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StrictStreamK subs) = .inl StrictStreamK.kOut := .inl (by simp)
          simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl rT1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext j; rcases j with k | ⟨b, k⟩
          · cases k <;> simp [sMid, hTmpOut, hOutOnly, combineFamStk, Function.update]
          · cases b with
            | false => simp [sMid, combineFamStk, emptyFamStk, Function.update]
            | true =>
              by_cases hk : k = M_step.tm.k₀
              · subst k
                simp [sMid, hTmpOut, combineFamStk, emptyFamStk, initList, Function.update,
                  List.map_reverse]
              · have hne : (Sum.inr ⟨true, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨true, M_step.tm.k₀⟩ := by
                  intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
                simp [sMid, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
        have rCond := RunsWithin.cond_true (f := fun v => v.1.2.1) (q := .act .done) rfl (rT1.seq rT2)
        have rBody := rM.seq ((rFlag.seq rChunk).seq rCond)
        have rRest := ih (ch ++ acc)
        have happ : outRest ++ (ch ++ acc) = (outRest ++ ch) ++ acc := (List.append_assoc _ _ _).symm
        rw [happ] at rRest
        refine (RunsWithin.loop_true rfl rBody rRest).mono ?_ (by simp) (by simp [Sst])
        rw [hstep]; simp only [List.length_reverse]; omega
    set la := ea a
    set ls := es (init a)
    set Sbd : ℕ := max (M_init.spaceOf a) (max (stepPeakS (init a)) (max la.length ls.length))
    rcases M_init.runs a with ⟨hInit, hspInit⟩
    let h0 : ∀ k : StrictStreamK, List (strictStreamΓ αΓ outΓ k) := fun k => match k with | .kIn => la | _ => []
    let h1t : ∀ k : StrictStreamK, List (strictStreamΓ αΓ outΓ k) := fun k => match k with | .kInTmp => la.reverse | _ => []
    let h2t : ∀ k : StrictStreamK, List (strictStreamΓ αΓ outΓ k) := fun k => match k with | .kTmp => ls.reverse | _ => []
    let s0 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs h0 (emptyFamStk subs)⟩
    let s1 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs h1t (emptyFamStk subs)⟩
    let s2 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) false (initList M_init.tm (la.map M_init.inputAlphabet.invFun)).stk)⟩
    let s3 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) false (haltList M_init.tm (ls.map M_init.outputAlphabet.invFun)).stk)⟩
    let s4 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs h2t (emptyFamStk subs)⟩
    let s5 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) true (initList M_step.tm (ls.map M_step.inputAlphabet.invFun)).stk)⟩
    let s6 : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, true, false), none), combineFamStk subs (hOutOnly [])
        (Function.update (emptyFamStk subs) true (initList M_step.tm (ls.map M_step.inputAlphabet.invFun)).stk)⟩
    let sEnd : Store (FamΓ (strictStreamΓ αΓ outΓ) subs) (Famσ (StrictStreamσ αΓ outΓ) subs) :=
      ⟨((none, false, false), none), combineFamStk subs (hOutOnly (totalOut a)) (emptyFamStk subs)⟩
    have hs0_eq : initStore (K := FamK StrictStreamK subs) (Γ := FamΓ (strictStreamΓ αΓ outΓ) subs)
        (.inl StrictStreamK.kIn) (((none, false, false), none) : Famσ (StrictStreamσ αΓ outΓ) subs)
        (la.map (Equiv.refl αΓ : αΓ ≃ FamΓ (strictStreamΓ αΓ outΓ) subs (.inl StrictStreamK.kIn))) = s0 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [h0, combineFamStk]
      · simp [combineFamStk, emptyFamStk]
    have hsEnd_eq : sEnd = haltStore (K := FamK StrictStreamK subs) (Γ := FamΓ (strictStreamΓ αΓ outΓ) subs)
        (.inl StrictStreamK.kOut) (((none, false, false), none) : Famσ (StrictStreamσ αΓ outΓ) subs)
        ((totalOut a).map (Equiv.refl outΓ : outΓ ≃ FamΓ (strictStreamΓ αΓ outΓ) subs (.inl StrictStreamK.kOut))) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [hOutOnly, combineFamStk]
      · simp [combineFamStk, emptyFamStk]
    have r1 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl StrictStreamK.kIn) (.inl StrictStreamK.kInTmp) _root_.id slIn)
        s0 (2 * la.length + 2) 0 Sbd s1 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StrictStreamK.kIn) (k₁ := .inl StrictStreamK.kOut) (body := fun _ => prog)
        (.inl StrictStreamK.kIn) (.inl StrictStreamK.kInTmp) (by simp) _root_.id slIn s0
      have hws : storeWorkSpace (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) s0 = 0 := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty]
        unfold storeWorkSpace; rw [hfilt, Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
      have hlen : (s0.stk (.inl StrictStreamK.kIn)).length = la.length := rfl
      have hcond : ¬ (((Sum.inl StrictStreamK.kIn : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kIn ∧
          (Sum.inl StrictStreamK.kIn : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kOut) ∨
          (Sum.inl StrictStreamK.kInTmp : FamK StrictStreamK subs) = .inl StrictStreamK.kIn ∨
          (Sum.inl StrictStreamK.kInTmp : FamK StrictStreamK subs) = .inl StrictStreamK.kOut) := by simp
      simp only [hcond, ↓reduceIte, hws, zero_add, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s0, h0, h1t, combineFamStk, Function.update]
      · simp [s0, combineFamStk, Function.update]
    have r2 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl StrictStreamK.kInTmp) (.inr ⟨false, M_init.tm.k₀⟩) M_init.inputAlphabet.invFun slInTmp)
        s1 (2 * la.length + 2) 0 Sbd s2 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StrictStreamK.kIn) (k₁ := .inl StrictStreamK.kOut) (body := fun _ => prog)
        (.inl StrictStreamK.kInTmp) (.inr ⟨false, M_init.tm.k₀⟩) Sum.inl_ne_inr M_init.inputAlphabet.invFun slInTmp s1
      have hlen : (s1.stk (.inl StrictStreamK.kInTmp)).length = la.length := by
        change (h1t StrictStreamK.kInTmp).length = _; simp [h1t]
      have hcond : ((Sum.inl StrictStreamK.kInTmp : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kIn ∧
          (Sum.inl StrictStreamK.kInTmp : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kOut) ∨
          (Sum.inr ⟨false, M_init.tm.k₀⟩ : FamK StrictStreamK subs) = .inl StrictStreamK.kIn ∨
          (Sum.inr ⟨false, M_init.tm.k₀⟩ : FamK StrictStreamK subs) = .inl StrictStreamK.kOut := .inl (by simp)
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s1, h1t, hOutOnly, combineFamStk, Function.update]
      · cases b with
        | true => simp [s1, combineFamStk, emptyFamStk, Function.update]
        | false =>
          by_cases hk : k = M_init.tm.k₀
          · subst k
            simp [s1, h1t, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨false, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨false, M_init.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s1, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
    have r3 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        (runFamilyProg subs false) s2 (2 * M_init.timeOf a + 2) 0 Sbd s3 := by
      have hr := runFamilyProg_spec (K := StrictStreamK) (Γ := strictStreamΓ αΓ outΓ) (σ := StrictStreamσ αΓ outΓ)
        subs false StrictStreamK.kIn StrictStreamK.kOut (fun _ => prog) (none, false, false) (hOutOnly []) hInit hspInit
      rw [hws_hOutOnly, zero_add] at hr
      exact hr.mono le_rfl le_rfl (le_max_left _ _)
    have r4 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inr ⟨false, M_init.tm.k₁⟩) (.inl StrictStreamK.kTmp) M_init.outputAlphabet slInitOut)
        s3 (2 * ls.length + 2) 0 Sbd s4 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StrictStreamK.kIn) (k₁ := .inl StrictStreamK.kOut) (body := fun _ => prog)
        (.inr ⟨false, M_init.tm.k₁⟩) (.inl StrictStreamK.kTmp) Sum.inr_ne_inl M_init.outputAlphabet slInitOut s3
      have hlen : (s3.stk (.inr ⟨false, M_init.tm.k₁⟩)).length = ls.length := by
        change ((Function.update (emptyFamStk subs) false (haltList M_init.tm (ls.map M_init.outputAlphabet.invFun)).stk) false M_init.tm.k₁).length = _
        simp [haltList]
      have hcond : ((Sum.inr ⟨false, M_init.tm.k₁⟩ : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kIn ∧
          (Sum.inr ⟨false, M_init.tm.k₁⟩ : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kOut) ∨
          (Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) = .inl StrictStreamK.kIn ∨
          (Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) = .inl StrictStreamK.kOut := .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl r3.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s3, hOutOnly, h2t, combineFamStk, haltList, Function.update, Equiv.invFun_as_coe]
      · cases b with
        | true => simp [s3, combineFamStk, emptyFamStk, Function.update]
        | false =>
          by_cases hk : k = M_init.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨false, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨false, M_init.tm.k₁⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s3, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
    have r5 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        (transferMapStackProg (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slTmp)
        s4 (2 * ls.length + 2) 0 Sbd s5 := by
      have hr := transferMapStackProg_spec (k₀ := .inl StrictStreamK.kIn) (k₁ := .inl StrictStreamK.kOut) (body := fun _ => prog)
        (.inl StrictStreamK.kTmp) (.inr ⟨true, M_step.tm.k₀⟩) Sum.inl_ne_inr M_step.inputAlphabet.invFun slTmp s4
      have hlen : (s4.stk (.inl StrictStreamK.kTmp)).length = ls.length := by
        change (h2t StrictStreamK.kTmp).length = _; simp [h2t]
      have hcond : ((Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kIn ∧
          (Sum.inl StrictStreamK.kTmp : FamK StrictStreamK subs) ≠ .inl StrictStreamK.kOut) ∨
          (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StrictStreamK subs) = .inl StrictStreamK.kIn ∨
          (Sum.inr ⟨true, M_step.tm.k₀⟩ : FamK StrictStreamK subs) = .inl StrictStreamK.kOut := .inl (by simp)
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl r4.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; rcases j with k | ⟨b, k⟩
      · cases k <;> simp [s4, h2t, hOutOnly, combineFamStk, Function.update]
      · cases b with
        | false => simp [s4, combineFamStk, emptyFamStk, Function.update]
        | true =>
          by_cases hk : k = M_step.tm.k₀
          · subst k
            simp [s4, h2t, combineFamStk, emptyFamStk, initList, Function.update, List.map_reverse]
          · have hne : (Sum.inr ⟨true, k⟩ : FamK StrictStreamK subs) ≠ .inr ⟨true, M_step.tm.k₀⟩ := by
              intro h; exact hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
            simp [s4, combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
    have r6 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        (.act setFlagsInit) s5 1 0 Sbd s6 :=
      RunsWithin.act_le setFlagsInit s5 r5.end_le_space r5.end_le_space
    have r7 : RunsWithin (.inl StrictStreamK.kIn) (.inl StrictStreamK.kOut) (fun _ => prog)
        mainLoop s6 (stepTotalT (init a) + 1) 0 Sbd sEnd := by
      have hm := (hmain_loop (htrace a) []).mono le_rfl le_rfl (by omega : stepPeakS (init a) ≤ Sbd)
      simpa only [List.append_nil] using hm
    rw [hs0_eq, ← hsEnd_eq]
    exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))).mono (by omega) (by simp) (by simp)
  exact (hrun.toTM2OutputsInTimeSpace (s₀ := ((none, false, false), none)) (main := ())).mono
    (by have := hTime a; omega) (by have := hSpace a; omega)

/-- Streaming bridge `encodingNatBool.encode` → `encodeNatList` with the strict input and output
discipline, for Theorem 1. -/
noncomputable def streamOutStrictIO_to_natList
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
    Σ M : TM2ComputableInTimeSpace encodingNatBool.encode encodeNatList f,
      PLift (Model.TM2IODiscipline M.tm) :=
  let res := streamOutStrictIO (fun N => encodeNatList (f N)) M_init M_step stepTotalT stepPeakS
    (fun N => by convert htrace N using 1 <;> (funext st; cases step st <;> rfl))
    time space hTime hSpace
  ⟨{ tm := res.1.tm
     inputAlphabet := res.1.inputAlphabet
     outputAlphabet := res.1.outputAlphabet
     time := res.1.time
     space := res.1.space
     outputsFun := res.1.outputsFun }, res.2⟩

end PrimeFinTM2.TM2.Main
