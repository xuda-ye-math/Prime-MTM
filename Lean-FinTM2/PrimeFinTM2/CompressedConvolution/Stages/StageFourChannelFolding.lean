import PrimeFinTM2.CompressedConvolution.Stages.StageThreeAndStageFourCompanion

/-!
# Compressed Convolution Stage 4 Channel Folding (`FinTM2` Implementation)

Implements Stage 4 for each syndrome channel `t < B₁` on Mathlib's `Turing.FinTM2`:
1. `tmRawBoolsToListBool`: linear-time 1-pass `StackProg` converting the raw `List Bool` parity
   stream emitted by `tmCarryDetect.2` (`_root_.id`) into `listBitEnc boolBitEnc`.
2. `tmReplicateFalse`: produces `List.replicate n false` in `O((n + 1) * (|n| + 1))` time and
   tight `O(n + |n| + 1)` working space (via `tmNatToUnits` + `tmListMap`).
3. `tmStage4FoldRaw`, `tmStage4ClipPad`, `tmStage4PairRow`, `tmStage4Channel M`:
   chunks `I_t` (`2 Q J` integers) into `2 Q` rows of length `J`, streams each pair `(row_r, row_{r+Q})`
   through a rolling `B₂`-bit overlap buffer with `tmCarryDetect` (flushing via appended `[0]`),
   clips immediately to `numW3 = L / W₃` bits, XORs the `r < Q` and `r ≥ Q` halves, flattens to
   `Q * numW3` bits, and transposes `(Q, numW3) ↦ (numW3, Q)` via `tmFloydTransposeTyped`.
4. Exact equivalence `stage4ChannelFn_eq` proving `stage4ChannelFn = stage4FoldChannel`,
   and explicit time & working-space bounds `tmStage4Channel_bounds`.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.StackProg
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

attribute [local irreducible] tmCarryDetect tmFloydTransposeTyped tmListFlatten tmListScanMap
  tmListSlice tmZipList tmListLen tmListMap tmNatDiv tmNatDivMod
  tmListCons tmNatAdd tmNatSub tmNatLt tmNatLe tmNatEq

/-! ## Section 1: `tmRawBoolsToListBool` and `tmReplicateFalse` -/

private inductive Raw2ListK where
  | kIn | kOut | kTmp
  deriving DecidableEq

private instance : Fintype Raw2ListK :=
  ⟨⟨[Raw2ListK.kIn, Raw2ListK.kOut, Raw2ListK.kTmp], by decide⟩, fun k => by cases k <;> simp⟩

private lemma raw2List_filter :
    (Finset.univ.filter (fun k : Raw2ListK => k ≠ Raw2ListK.kIn ∧ k ≠ Raw2ListK.kOut)) =
      {Raw2ListK.kTmp} := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  cases k <;> simp

private lemma raw2List_ws (v : Option Bool × Bool) (stk : Raw2ListK → List Bool) :
    storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Option Bool × Bool)) =
      (stk Raw2ListK.kTmp).length := by
  unfold storeWorkSpace; rw [raw2List_filter]; simp

/-- Linear-time `TM2Spec` converting a raw `List Bool` (`_root_.id`) to `listBitEnc boolBitEnc`. -/
noncomputable def tmRawBoolsToListBool :
    TM2Spec _root_.id (listBitEnc boolBitEnc) _root_.id := by
  let peekIn : Action (fun _ : Raw2ListK => Bool) (Option Bool × Bool) :=
    .peek Raw2ListK.kIn (fun _ o => (o, o.isSome)) .done
  let revStep : Action (fun _ : Raw2ListK => Bool) (Option Bool × Bool) :=
    .pop Raw2ListK.kIn (fun _ o => (o, o.isSome))
      (.branch (fun v => v.2)
        (.push Raw2ListK.kTmp (fun v => v.1.getD false)
          (.peek Raw2ListK.kIn (fun _ o => (o, o.isSome)) .done))
        .done)
  let peekTmp : Action (fun _ : Raw2ListK => Bool) (Option Bool × Bool) :=
    .peek Raw2ListK.kTmp (fun _ o => (o, o.isSome)) .done
  let encStep : Action (fun _ : Raw2ListK => Bool) (Option Bool × Bool) :=
    .pop Raw2ListK.kTmp (fun _ o => (o, o.isSome))
      (.branch (fun v => v.2)
        (.push Raw2ListK.kOut (fun _ => false)
          (.push Raw2ListK.kOut (fun _ => true)
            (.push Raw2ListK.kOut (fun v => v.1.getD false)
              (.push Raw2ListK.kOut (fun _ => false)
                (.peek Raw2ListK.kTmp (fun _ o => (o, o.isSome)) .done)))))
        .done)
  let prog : Prog Unit (fun _ : Raw2ListK => Bool) (Option Bool × Bool) :=
    .seq (.act peekIn)
    (.seq (.loop (fun v => v.2) (.act revStep))
    (.seq (.act peekTmp)
          (.loop (fun v => v.2) (.act encStep))))
  refine TM2Spec.of_stackProg (K := Raw2ListK) (Γ := fun _ => Bool) (σ := Option Bool × Bool) (P := Unit)
    _root_.id (listBitEnc boolBitEnc) _root_.id
    Raw2ListK.kIn Raw2ListK.kOut (none, false) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, peekIn, revStep, peekTmp, encStep, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, peekIn, revStep, peekTmp, encStep, Prog.noPop, Action.noPop])
    (fun bs => 4 * bs.length + 10) 0 (fun bs => bs.length + 1) (fun bs => ?_)
  set B := bs.length + 1
  -- Loop 1: reverse `kIn` onto `kTmp`
  have hRev : ∀ (xs acc : List Bool), xs.length + acc.length ≤ B →
      RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog)
        (.loop (fun v => v.2) (.act revStep))
        ⟨(xs.head?, xs.head?.isSome), fun k => match k with | .kIn => xs | .kOut => [] | .kTmp => acc⟩
        (2 * xs.length + 1) 0 B
        ⟨(none, false), fun k => match k with | .kIn => [] | .kOut => [] | .kTmp => xs.reverse ++ acc⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hle
      have hws : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut
          (⟨(none, false), fun k : Raw2ListK => match k with | .kIn => [] | .kOut => [] | .kTmp => acc⟩ :
            Store (fun _ => Bool) (Option Bool × Bool)) ≤ B := by
        rw [raw2List_ws]; simp at hle ⊢; omega
      exact (RunsWithin.loop_false (f := fun v : Option Bool × Bool => v.2) rfl).mono (by simp) le_rfl hws
    | cons x rest ih =>
      intro acc hle
      let st0 : Store (fun _ => Bool) (Option Bool × Bool) :=
        ⟨(some x, true), fun k : Raw2ListK => match k with | .kIn => x :: rest | .kOut => [] | .kTmp => acc⟩
      let st1 : Store (fun _ => Bool) (Option Bool × Bool) :=
        ⟨(rest.head?, rest.head?.isSome), fun k : Raw2ListK => match k with | .kIn => rest | .kOut => [] | .kTmp => x :: acc⟩
      have hrun : revStep.run st0 = st1 := by
        dsimp only [revStep, Action.run, st0, st1]
        simp only [List.head?_cons, Option.isSome_some, ↓reduceIte, Option.getD_some, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
        · simp [Function.update]
        · funext k; cases k <;> simp [Function.update]
      have hws0 : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut st0 ≤ B := by
        rw [raw2List_ws]; dsimp only [st0]; simp only [List.length_cons] at hle; omega
      have hws1 : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut st1 ≤ B := by
        rw [raw2List_ws]; dsimp only [st1]; simp only [List.length_cons] at hle ⊢; omega
      have r1 : RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog) (.act revStep) st0 1 0 B st1 := by
        have h := RunsWithin.act_le (k₀ := Raw2ListK.kIn) (k₁ := Raw2ListK.kOut) (body := fun _ => prog)
          revStep st0 hws0 (hrun ▸ hws1)
        exact hrun ▸ h
      have rRest := ih (x :: acc) (by simp at hle ⊢; omega)
      have rLoop := RunsWithin.loop_true (f := fun v : Option Bool × Bool => v.2) (by rfl) r1 rRest
      have heq_end : (x :: rest).reverse ++ acc = rest.reverse ++ (x :: acc) := by simp
      rw [heq_end]
      exact rLoop.mono (by simp only [List.length_cons]; omega) (by simp) (by simp)
  -- Loop 2: pop from `kTmp` and push `[false, b, true, false]` onto `kOut`
  have hEnc : ∀ (ts outAcc : List Bool), ts.length ≤ B →
      RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog)
        (.loop (fun v => v.2) (.act encStep))
        ⟨(ts.head?, ts.head?.isSome), fun k => match k with | .kIn => [] | .kOut => outAcc | .kTmp => ts⟩
        (2 * ts.length + 1) 0 B
        ⟨(none, false), fun k => match k with | .kIn => [] | .kOut => listBitEnc boolBitEnc ts.reverse ++ outAcc | .kTmp => []⟩ := by
    intro ts
    induction ts with
    | nil =>
      intro outAcc hle
      have hws : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut
          (⟨(none, false), fun k : Raw2ListK => match k with | .kIn => [] | .kOut => outAcc | .kTmp => []⟩ :
            Store (fun _ => Bool) (Option Bool × Bool)) ≤ B := by
        rw [raw2List_ws]; simp
      have hnil : listBitEnc boolBitEnc ([] : List Bool).reverse ++ outAcc = outAcc := by simp [listBitEnc]
      rw [hnil]
      exact (RunsWithin.loop_false (f := fun v : Option Bool × Bool => v.2) rfl).mono (by simp) le_rfl hws
    | cons b rest ih =>
      intro outAcc hle
      let st0 : Store (fun _ => Bool) (Option Bool × Bool) :=
        ⟨(some b, true), fun k : Raw2ListK => match k with | .kIn => [] | .kOut => outAcc | .kTmp => b :: rest⟩
      let st1 : Store (fun _ => Bool) (Option Bool × Bool) :=
        ⟨(rest.head?, rest.head?.isSome),
          fun k : Raw2ListK => match k with | .kIn => [] | .kOut => false :: b :: true :: false :: outAcc | .kTmp => rest⟩
      have hrun : encStep.run st0 = st1 := by
        dsimp only [encStep, Action.run, st0, st1]
        simp only [List.head?_cons, Option.isSome_some, ↓reduceIte, Option.getD_some, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
        · simp [Function.update]
        · funext k; cases k <;> simp [Function.update]
      have hws0 : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut st0 ≤ B := by
        rw [raw2List_ws]; dsimp only [st0]; simp only [List.length_cons] at hle; omega
      have hws1 : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut st1 ≤ B := by
        rw [raw2List_ws]; dsimp only [st1]; simp only [List.length_cons] at hle ⊢; omega
      have r1 : RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog) (.act encStep) st0 1 0 B st1 := by
        have h := RunsWithin.act_le (k₀ := Raw2ListK.kIn) (k₁ := Raw2ListK.kOut) (body := fun _ => prog)
          encStep st0 hws0 (hrun ▸ hws1)
        exact hrun ▸ h
      have rRest := ih (false :: b :: true :: false :: outAcc) (by simp at hle; omega)
      have rLoop := RunsWithin.loop_true (f := fun v : Option Bool × Bool => v.2) (by rfl) r1 rRest
      have heq_out : listBitEnc boolBitEnc (b :: rest).reverse ++ outAcc =
          listBitEnc boolBitEnc rest.reverse ++ (false :: b :: true :: false :: outAcc) := by
        have h1 : listBitEnc boolBitEnc [b] = [false, b, true, false] := by
          cases b <;> rfl
        have h2 : ∀ xs ys : List Bool, listBitEnc boolBitEnc (xs ++ ys) =
            listBitEnc boolBitEnc xs ++ listBitEnc boolBitEnc ys := by
          intro xs ys; induction xs with
          | nil => simp [listBitEnc]
          | cons a as ih => simp [listBitEnc, ih, List.append_assoc]
        rw [List.reverse_cons, h2 rest.reverse [b], h1, List.append_assoc]; rfl
      rw [heq_out]
      exact rLoop.mono (by simp only [List.length_cons]; omega) (by simp) (by simp)
  -- Assemble all 4 phases
  let stInit : Store (fun _ => Bool) (Option Bool × Bool) :=
    ⟨(none, false), fun k : Raw2ListK => if k = Raw2ListK.kIn then bs else []⟩
  let stA : Store (fun _ => Bool) (Option Bool × Bool) :=
    ⟨(bs.head?, bs.head?.isSome), fun k : Raw2ListK => match k with | .kIn => bs | .kOut => [] | .kTmp => []⟩
  have hrunA : peekIn.run stInit = stA := by
    dsimp only [peekIn, Action.run, stInit, stA]
    refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
    funext k; cases k <;> simp
  have hwsInit : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut stInit ≤ B := by rw [raw2List_ws]; simp
  have hwsA : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut stA ≤ B := by rw [raw2List_ws]; simp
  have rA : RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog) (.act peekIn) stInit 1 0 B stA := by
    have h := RunsWithin.act_le (k₀ := Raw2ListK.kIn) (k₁ := Raw2ListK.kOut) (body := fun _ => prog)
      peekIn stInit hwsInit (hrunA ▸ hwsA)
    exact hrunA ▸ h
  have rB := hRev bs [] (by simp [B])
  let stB : Store (fun _ => Bool) (Option Bool × Bool) :=
    ⟨(none, false), fun k : Raw2ListK => match k with | .kIn => [] | .kOut => [] | .kTmp => bs.reverse⟩
  let stC : Store (fun _ => Bool) (Option Bool × Bool) :=
    ⟨(bs.reverse.head?, bs.reverse.head?.isSome),
      fun k : Raw2ListK => match k with | .kIn => [] | .kOut => [] | .kTmp => bs.reverse⟩
  have hrunC : peekTmp.run stB = stC := rfl
  have hwsB : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut stB ≤ B := by rw [raw2List_ws]; dsimp only [stB, B]; simp
  have hwsC : storeWorkSpace Raw2ListK.kIn Raw2ListK.kOut stC ≤ B := by rw [raw2List_ws]; dsimp only [stC, B]; simp
  have rC : RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog) (.act peekTmp) stB 1 0 B stC := by
    have h := RunsWithin.act_le (k₀ := Raw2ListK.kIn) (k₁ := Raw2ListK.kOut) (body := fun _ => prog)
      peekTmp stB hwsB (hrunC ▸ hwsC)
    exact hrunC ▸ h
  have rD := hEnc bs.reverse [] (by simp [B])
  have rB' : RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog)
      (.loop (fun v => v.2) (.act revStep)) stA (2 * bs.length + 1) 0 B stB := by
    simpa only [List.append_nil] using rB
  have rAll : RunsWithin Raw2ListK.kIn Raw2ListK.kOut (fun _ => prog) prog stInit (4 * bs.length + 10) 0 B
      ⟨(none, false), fun k : Raw2ListK => match k with
        | .kIn => [] | .kOut => listBitEnc boolBitEnc bs.reverse.reverse ++ [] | .kTmp => []⟩ :=
    (rA.seq (rB'.seq (rC.seq rD))).mono
      (by simp only [List.length_reverse]; omega) (by simp) (by simp)
  have hinit : initStore Raw2ListK.kIn (none, false) (List.map (Equiv.refl Bool) (_root_.id bs)) = stInit := by
    unfold initStore; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hfin : (⟨(none, false), fun k : Raw2ListK => match k with
      | .kIn => [] | .kOut => listBitEnc boolBitEnc bs.reverse.reverse ++ [] | .kTmp => []⟩ :
      Store (fun _ => Bool) (Option Bool × Bool)) =
      haltStore Raw2ListK.kOut (none, false) (List.map (Equiv.refl Bool) (listBitEnc boolBitEnc (_root_.id bs))) := by
    unfold haltStore; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  rw [hinit, ← hfin]
  exact rAll

lemma listBitEnc_boolBitEnc_length (bs : List Bool) :
    (listBitEnc boolBitEnc bs).length = 4 * bs.length := by
  induction bs with
  | nil => simp [listBitEnc]
  | cons b rest ih =>
    have hb : (boolBitEnc b).length = 1 := by cases b <;> rfl
    simp only [listBitEnc_length, List.map_cons, List.sum_cons, hb, List.length_cons] at ih ⊢
    omega

lemma isLinM_tmRawBoolsToListBool : IsLinM tmRawBoolsToListBool := by
  refine ⟨20, fun bs _ => ?_⟩
  dsimp only [_root_.id]
  have ht : tmRawBoolsToListBool.timeOf bs ≤ 4 * bs.length + 12 := le_rfl
  have ho : (listBitEnc boolBitEnc bs).length = 4 * bs.length := listBitEnc_boolBitEnc_length bs
  have hs : tmRawBoolsToListBool.spaceOf bs ≤ 20 * (bs.length + 1) := by
    change (bs.length + 1) + 0 + 1 + bs.length + (listBitEnc boolBitEnc bs).length ≤ 20 * (bs.length + 1)
    omega
  exact ⟨by omega, hs, by omega⟩

attribute [irreducible] tmRawBoolsToListBool

private abbrev RepBoolSt := ℕ × (List Bool × List Bool)
private abbrev repBoolStEnc : RepBoolSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))

private def repBoolStepFn (st : RepBoolSt) : RepBoolSt ⊕ List Bool :=
  let rem := st.1; let pow := st.2.1; let acc := st.2.2
  if decide (rem = 0) then .inr acc
  else
    let acc' := if decide (rem % 2 = 1) then pow ++ acc else acc
    let rem' := rem / 2
    if decide (rem' = 0) then .inr acc'
    else .inl (rem', (pow ++ pow, acc'))

private lemma list_replicate_flatten_double (k : ℕ) (pow : List Bool) :
    (List.replicate k (pow ++ pow)).flatten = (List.replicate (2 * k) pow).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (k + 1) = 1 + (1 + 2 * k) by omega,
      List.replicate_add, List.replicate_add, List.flatten_append, List.flatten_append]
    simp [List.append_assoc]

private lemma repBoolStep_inv (rem : ℕ) (pow acc : List Bool) :
    match repBoolStepFn (rem, (pow, acc)) with
    | .inr res => res = (List.replicate rem pow).flatten ++ acc
    | .inl st' => (List.replicate st'.1 st'.2.1).flatten ++ st'.2.2 =
        (List.replicate rem pow).flatten ++ acc ∧ st'.1 < rem ∧ 1 ≤ st'.1 ∧
        st'.2.1.length = 2 * pow.length ∧ st'.2.2.length ≤ pow.length + acc.length := by
  unfold repBoolStepFn; dsimp only
  by_cases h0 : rem = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    set acc' := if decide (rem % 2 = 1) then pow ++ acc else acc
    have hacc'_len : acc'.length ≤ pow.length + acc.length := by
      dsimp only [acc']; split_ifs <;> simp
    have hrem_eq : (List.replicate (2 * (rem / 2)) pow).flatten ++ acc' =
        (List.replicate rem pow).flatten ++ acc := by
      dsimp only [acc']
      by_cases hodd : rem % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        conv_rhs => rw [show rem = 2 * (rem / 2) + 1 by omega]
        rw [List.replicate_add, List.flatten_append, List.append_assoc]
        simp
      · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [show 2 * (rem / 2) = rem by omega]
    by_cases h1 : rem / 2 = 0
    · simp only [h1, decide_true, ↓reduceIte]
      have : 2 * (rem / 2) = 0 := by omega
      rw [this] at hrem_eq; simpa using hrem_eq
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by omega, by omega, by simp; omega, hacc'_len⟩
      rw [list_replicate_flatten_double, hrem_eq]

private lemma natEnc_length_sq_le (n : ℕ) :
    ((natEnc n).length + 1) ^ 2 ≤ 16 * (n + 1) := by
  have hpow : ∀ m : ℕ, 3 ≤ m → (m + 2) ^ 2 ≤ 16 * 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 3 ≤ k
      · have ih' := ih hk
        have hstep : (k + 3) ^ 2 ≤ 2 * (k + 2) ^ 2 := by nlinarith
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        nlinarith
      · have hk2 : k = 2 := by omega
        subst hk2; norm_num
  set k := (natEnc n).length
  by_cases hk : k ≤ 3
  · have : (k + 1) ^ 2 ≤ 16 := by nlinarith
    omega
  · have hge : 2 ^ (k - 1) ≤ n := by
      have hne : n ≠ 0 := by intro h0; subst h0; simp [k, natEnc_zero] at hk
      have hsz : n.size = k := by dsimp only [k]; rw [natEnc_length]
      have hgt : k - 1 < n.size := by omega
      exact (Nat.lt_size.mp hgt)
    have hp := hpow (k - 1) (by omega)
    have heq : k - 1 + 2 = k + 1 := by omega
    rw [heq] at hp
    nlinarith

private lemma natEnc_length_shiftR1_lt {rem : ℕ} (h : 1 ≤ rem) :
    (natEnc (rem / 2)).length + 1 = (natEnc rem).length := by
  rw [natEnc_length, natEnc_length]
  by_cases h1 : rem = 1
  · subst h1; decide
  · have h2 : 2 ≤ rem := by omega
    have hsz2 : 2 ≤ rem.size := by
      by_contra hlt; push Not at hlt
      have : rem < 2 ^ 1 := lt_of_lt_of_le (Nat.lt_size_self rem) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hle : (rem / 2).size ≤ rem.size - 1 := by
      rw [Nat.size_le]
      have hlt : rem < 2 ^ rem.size := Nat.lt_size_self rem
      have hpow : 2 ^ rem.size = 2 * 2 ^ (rem.size - 1) := by
        conv_lhs => rw [show rem.size = (rem.size - 1) + 1 by omega, pow_succ]
        ring
      omega
    have hge : rem.size - 1 ≤ (rem / 2).size := by
      have hlo : 2 ^ (rem.size - 1) ≤ rem := Nat.lt_size.mp (by omega)
      have hpow : 2 ^ (rem.size - 1) = 2 * 2 ^ (rem.size - 2) := by
        conv_lhs => rw [show rem.size - 1 = (rem.size - 2) + 1 by omega, pow_succ]
        ring
      have hdiv : 2 ^ (rem.size - 2) ≤ rem / 2 := by omega
      have hgt : rem.size - 2 < (rem / 2).size := Nat.lt_size.mpr hdiv
      omega
    omega

private noncomputable def rbs_mRem := TM2Spec.fst natEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
private noncomputable def rbs_mPA := TM2Spec.snd natEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
private noncomputable def rbs_mPow := TM2Spec.comp rbs_mPA (TM2Spec.fst (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
private noncomputable def rbs_mAcc := TM2Spec.comp rbs_mPA (TM2Spec.snd (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
private noncomputable def rbs_mIsZero := TM2Spec.comp (TM2Spec.pair rbs_mRem (TM2Spec.const repBoolStEnc natEnc 0)) tmNatEq
private noncomputable def rbs_mMod2 := TM2Spec.comp rbs_mRem tmNatMod2
private noncomputable def rbs_mAcc1 := TM2Spec.comp (TM2Spec.pair rbs_mPow rbs_mAcc) (tmListAppend boolBitEnc)
private noncomputable def rbs_mAcc' := TM2Spec.cond rbs_mMod2 rbs_mAcc1 rbs_mAcc
private noncomputable def rbs_mRem' := TM2Spec.comp rbs_mRem tmNatShiftR1
private noncomputable def rbs_mRem'Zero := TM2Spec.comp (TM2Spec.pair rbs_mRem' (TM2Spec.const repBoolStEnc natEnc 0)) tmNatEq
private noncomputable def rbs_mPow2 := TM2Spec.comp (TM2Spec.pair rbs_mPow rbs_mPow) (tmListAppend boolBitEnc)
private noncomputable def rbs_mNext := TM2Spec.pair rbs_mRem' (TM2Spec.pair rbs_mPow2 rbs_mAcc')
private noncomputable def rbs_mInl := TM2Spec.comp rbs_mNext (tmInl repBoolStEnc (listBitEnc boolBitEnc))
private noncomputable def rbs_mInrAcc := TM2Spec.comp rbs_mAcc (tmInr repBoolStEnc (listBitEnc boolBitEnc))
private noncomputable def rbs_mInrAcc' := TM2Spec.comp rbs_mAcc' (tmInr repBoolStEnc (listBitEnc boolBitEnc))

private noncomputable def tmRepBoolStep :
    TM2Spec repBoolStEnc (sumBitEnc repBoolStEnc (listBitEnc boolBitEnc)) repBoolStepFn :=
  tmSpecCongr (TM2Spec.cond rbs_mIsZero rbs_mInrAcc (TM2Spec.cond rbs_mRem'Zero rbs_mInrAcc' rbs_mInl))
    (fun ⟨_, ⟨_, _⟩⟩ => rfl)

private lemma tmRepBoolStep_bounds :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (st : RepBoolSt),
      let W := (natEnc st.1).length + st.2.1.length + st.2.2.length + 1
      tmRepBoolStep.timeOf st ≤ C * W ∧
      tmRepBoolStep.spaceOf st ≤ C * W := by
  rcases hasTSO_tmListAppend boolBitEnc with ⟨Capp, hCapp⟩
  set C0 := Capp + 1
  refine ⟨10 ^ 8 * C0, by dsimp only [C0]; omega, fun ⟨rem, ⟨pow, acc⟩⟩ => ?_⟩
  dsimp only
  set W := (natEnc rem).length + pow.length + acc.length + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hW_C : W ≤ C0 * W := Nat.le_mul_of_pos_left W hC1
  have hRemL : (natEnc rem).length ≤ W := by dsimp only [W]; omega
  have hRem'L : (natEnc (rem / 2)).length ≤ W := le_trans (natEnc_length_div_le rem 2) hRemL
  have hPowL : (listBitEnc boolBitEnc pow).length ≤ 4 * W := by rw [listBitEnc_boolBitEnc_length]; dsimp only [W]; omega
  have hAccL : (listBitEnc boolBitEnc acc).length ≤ 4 * W := by rw [listBitEnc_boolBitEnc_length]; dsimp only [W]; omega
  have hAcc1L : (listBitEnc boolBitEnc (pow ++ acc)).length ≤ 4 * W := by
    rw [listBitEnc_boolBitEnc_length, List.length_append]; dsimp only [W]; omega
  have hAcc'L : (listBitEnc boolBitEnc (if decide (rem % 2 = 1) then pow ++ acc else acc)).length ≤ 4 * W := by
    split_ifs; exact hAcc1L; exact hAccL
  have hPow2L : (listBitEnc boolBitEnc (pow ++ pow)).length ≤ 8 * W := by
    rw [listBitEnc_boolBitEnc_length, List.length_append]; dsimp only [W]; omega
  have hPAL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (pow, acc)).length ≤ 14 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (repBoolStEnc (rem, (pow, acc))).length ≤ 20 * W := by
    dsimp only [repBoolStEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have h0L : (natEnc 0).length ≤ 1 := by simp [natEnc_zero]
  have hBL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun b => by simp [boolBitEnc]
  have ⟨hRem_t, hRem_s⟩ := tm_fst_ts natEnc _ (rem, (pow, acc)) hRemL hPAL
  have ⟨hPA_t, hPA_s⟩ := tm_snd_ts natEnc _ (rem, (pow, acc)) hRemL hPAL
  have ⟨hPow_t, hPow_s⟩ := tm_comp_ts rbs_mPA (TM2Spec.fst _ _) (rem, (pow, acc)) hPA_t hPA_s
    (tm_fst_ts _ _ (pow, acc) hPowL hAccL).1 (tm_fst_ts _ _ (pow, acc) hPowL hAccL).2 hInL hPAL hPowL
  have ⟨hAcc_t, hAcc_s⟩ := tm_comp_ts rbs_mPA (TM2Spec.snd _ _) (rem, (pow, acc)) hPA_t hPA_s
    (tm_snd_ts _ _ (pow, acc) hPowL hAccL).1 (tm_snd_ts _ _ (pow, acc) hPowL hAccL).2 hInL hPAL hAccL
  have ⟨h0_t, h0_s⟩ := tm_const_ts repBoolStEnc natEnc 0 (rem, (pow, acc)) hInL h0L
  have ⟨hR0p_t, hR0p_s, hR0p_o⟩ := tm_pair_ts rbs_mRem (TM2Spec.const repBoolStEnc natEnc 0) (rem, (pow, acc))
    hRem_t hRem_s h0_t h0_s hInL hRemL h0L
  have hEq0_t : tmNatEq.timeOf (rem, 0) ≤ 20 * W := by have := tmNatEq_timeOf_le (rem, 0); dsimp only at this; simp [natEnc_zero] at this; omega
  have hEq0_s : tmNatEq.spaceOf (rem, 0) ≤ 20 * W := by have := tmNatEq_spaceOf_le (rem, 0); dsimp only at this; simp [natEnc_zero] at this; omega
  have ⟨hIZ_t, hIZ_s⟩ := tm_comp_ts _ tmNatEq (rem, (pow, acc)) hR0p_t hR0p_s hEq0_t hEq0_s hInL hR0p_o (hBL _)
  have hM2_t0 : tmNatMod2.timeOf rem ≤ 20 * W := by have := tmNatMod2_timeOf_le rem; omega
  have hM2_s0 : tmNatMod2.spaceOf rem ≤ 20 * W := by have := tmNatMod2_spaceOf_le rem; omega
  have ⟨hM2_t, hM2_s⟩ := tm_comp_ts rbs_mRem tmNatMod2 (rem, (pow, acc)) hRem_t hRem_s hM2_t0 hM2_s0 hInL hRemL (hBL _)
  have ⟨hPAp_t, hPAp_s, hPAp_o⟩ := tm_pair_ts rbs_mPow rbs_mAcc (rem, (pow, acc)) hPow_t hPow_s hAcc_t hAcc_s hInL hPowL hAccL
  have hApp1 := hCapp (pow, acc) trivial; dsimp only at hApp1
  have hApp1_t : (tmListAppend boolBitEnc).timeOf (pow, acc) ≤ 15 * (C0 * W) := by
    have h1 : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (pow, acc)).length + 1 ≤ 15 * W := by omega
    have h2 := Nat.mul_le_mul (show Capp ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (15 * W) = 15 * (C0 * W) := by ring
    exact le_trans hApp1.1 (h3 ▸ h2)
  have hApp1_s : (tmListAppend boolBitEnc).spaceOf (pow, acc) ≤ 15 * (C0 * W) := by
    have h1 : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (pow, acc)).length + 1 ≤ 15 * W := by omega
    have h2 := Nat.mul_le_mul (show Capp ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (15 * W) = 15 * (C0 * W) := by ring
    exact le_trans hApp1.2.1 (h3 ▸ h2)
  have ⟨hA1_t, hA1_s⟩ := tm_comp_ts _ (tmListAppend boolBitEnc) (rem, (pow, acc)) hPAp_t hPAp_s hApp1_t hApp1_s hInL hPAp_o hAcc1L
  have hA'br_t : (if decide (rem % 2 = 1) then rbs_mAcc1.timeOf (rem, (pow, acc)) else rbs_mAcc.timeOf (rem, (pow, acc))) ≤
      10 ^ 5 * (C0 * W) := by
    split_ifs
    · dsimp only [rbs_mAcc1]; linarith only [hA1_t, hW_C, hW1]
    · dsimp only [rbs_mAcc]; linarith only [hAcc_t, hW_C, hW1]
  have hA'br_s : (if decide (rem % 2 = 1) then rbs_mAcc1.spaceOf (rem, (pow, acc)) else rbs_mAcc.spaceOf (rem, (pow, acc))) ≤
      10 ^ 5 * (C0 * W) := by
    split_ifs
    · dsimp only [rbs_mAcc1]; linarith only [hA1_s, hW_C, hW1]
    · dsimp only [rbs_mAcc]; linarith only [hAcc_s, hW_C, hW1]
  have ⟨hA'_t, hA'_s⟩ := tm_cond_ts rbs_mMod2 rbs_mAcc1 rbs_mAcc (rem, (pow, acc)) hM2_t hM2_s hA'br_t hA'br_s hInL hAcc'L
  have hSr_t0 : tmNatShiftR1.timeOf rem ≤ 20 * W := by have := tmNatShiftR1_timeOf_le rem; omega
  have hSr_s0 : tmNatShiftR1.spaceOf rem ≤ 20 * W := by have := tmNatShiftR1_spaceOf_le rem; omega
  have ⟨hR'_t, hR'_s⟩ := tm_comp_ts rbs_mRem tmNatShiftR1 (rem, (pow, acc)) hRem_t hRem_s hSr_t0 hSr_s0 hInL hRemL hRem'L
  have ⟨hR'0p_t, hR'0p_s, hR'0p_o⟩ := tm_pair_ts rbs_mRem' (TM2Spec.const repBoolStEnc natEnc 0) (rem, (pow, acc))
    hR'_t hR'_s h0_t h0_s hInL hRem'L h0L
  have hEq0'_t : tmNatEq.timeOf (rem / 2, 0) ≤ 60 * W := by have := tmNatEq_timeOf_le (rem / 2, 0); dsimp only at this; simp [natEnc_zero] at this; omega
  have hEq0'_s : tmNatEq.spaceOf (rem / 2, 0) ≤ 60 * W := by have := tmNatEq_spaceOf_le (rem / 2, 0); dsimp only at this; simp [natEnc_zero] at this; omega
  have ⟨hR'Z_t, hR'Z_s⟩ := tm_comp_ts _ tmNatEq (rem, (pow, acc)) hR'0p_t hR'0p_s hEq0'_t hEq0'_s hInL hR'0p_o (hBL _)
  have ⟨hPPp_t, hPPp_s, hPPp_o⟩ := tm_pair_ts rbs_mPow rbs_mPow (rem, (pow, acc)) hPow_t hPow_s hPow_t hPow_s hInL hPowL hPowL
  have hApp2 := hCapp (pow, pow) trivial; dsimp only at hApp2
  have hPPL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (pow, pow)).length + 1 ≤ 15 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hApp2_t : (tmListAppend boolBitEnc).timeOf (pow, pow) ≤ 15 * (C0 * W) := by
    have h2 := Nat.mul_le_mul (show Capp ≤ C0 by dsimp only [C0]; omega) hPPL
    have h3 : C0 * (15 * W) = 15 * (C0 * W) := by ring
    exact le_trans hApp2.1 (h3 ▸ h2)
  have hApp2_s : (tmListAppend boolBitEnc).spaceOf (pow, pow) ≤ 15 * (C0 * W) := by
    have h2 := Nat.mul_le_mul (show Capp ≤ C0 by dsimp only [C0]; omega) hPPL
    have h3 : C0 * (15 * W) = 15 * (C0 * W) := by ring
    exact le_trans hApp2.2.1 (h3 ▸ h2)
  have ⟨hP2_t, hP2_s⟩ := tm_comp_ts _ (tmListAppend boolBitEnc) (rem, (pow, acc)) hPPp_t hPPp_s hApp2_t hApp2_s hInL hPPp_o hPow2L
  have ⟨hPA'p_t, hPA'p_s, hPA'p_o⟩ := tm_pair_ts rbs_mPow2 rbs_mAcc' (rem, (pow, acc)) hP2_t hP2_s hA'_t hA'_s hInL hPow2L hAcc'L
  have ⟨hNx_t, hNx_s, hNx_o⟩ := tm_pair_ts rbs_mRem' _ (rem, (pow, acc)) hR'_t hR'_s hPA'p_t hPA'p_s hInL hRem'L hPA'p_o
  have hNxL : (repBoolStEnc (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc))).length ≤ 40 * W := by
    dsimp only [repBoolStEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  have hInl_t0 : (tmInl repBoolStEnc (listBitEnc boolBitEnc)).timeOf (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc)) ≤ 400 * W := by
    have := tmInl_timeOf_le repBoolStEnc (listBitEnc boolBitEnc) (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc)); omega
  have hInl_s0 : (tmInl repBoolStEnc (listBitEnc boolBitEnc)).spaceOf (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc)) ≤ 400 * W := by
    have := tmInl_spaceOf_le repBoolStEnc (listBitEnc boolBitEnc) (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc)); omega
  have hInlL : (sumBitEnc repBoolStEnc (listBitEnc boolBitEnc) (.inl (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc)))).length ≤ 60 * W := by
    simp only [sumBitEnc, List.length_cons]; omega
  have ⟨hInl_t, hInl_s⟩ := tm_comp_ts rbs_mNext (tmInl _ _) (rem, (pow, acc)) hNx_t hNx_s hInl_t0 hInl_s0 hInL hNx_o hInlL
  have hInrA_t0 : (tmInr repBoolStEnc (listBitEnc boolBitEnc)).timeOf acc ≤ 50 * W := by
    have := tmInr_timeOf_le repBoolStEnc (listBitEnc boolBitEnc) acc; omega
  have hInrA_s0 : (tmInr repBoolStEnc (listBitEnc boolBitEnc)).spaceOf acc ≤ 50 * W := by
    have := tmInr_spaceOf_le repBoolStEnc (listBitEnc boolBitEnc) acc; omega
  have hInrAL : (sumBitEnc repBoolStEnc (listBitEnc boolBitEnc) (.inr acc)).length ≤ 5 * W := by
    simp only [sumBitEnc, List.length_cons]; omega
  have ⟨hInrA_t, hInrA_s⟩ := tm_comp_ts rbs_mAcc (tmInr _ _) (rem, (pow, acc)) hAcc_t hAcc_s hInrA_t0 hInrA_s0 hInL hAccL hInrAL
  have hInrA'_t0 : (tmInr repBoolStEnc (listBitEnc boolBitEnc)).timeOf (if decide (rem % 2 = 1) then pow ++ acc else acc) ≤ 50 * W := by
    have := tmInr_timeOf_le repBoolStEnc (listBitEnc boolBitEnc) (if decide (rem % 2 = 1) then pow ++ acc else acc); omega
  have hInrA'_s0 : (tmInr repBoolStEnc (listBitEnc boolBitEnc)).spaceOf (if decide (rem % 2 = 1) then pow ++ acc else acc) ≤ 50 * W := by
    have := tmInr_spaceOf_le repBoolStEnc (listBitEnc boolBitEnc) (if decide (rem % 2 = 1) then pow ++ acc else acc); omega
  have hInrA'L : (sumBitEnc repBoolStEnc (listBitEnc boolBitEnc) (.inr (if decide (rem % 2 = 1) then pow ++ acc else acc))).length ≤ 5 * W := by
    simp only [sumBitEnc, List.length_cons]; omega
  have ⟨hInrA'_t, hInrA'_s⟩ := tm_comp_ts rbs_mAcc' (tmInr _ _) (rem, (pow, acc)) hA'_t hA'_s hInrA'_t0 hInrA'_s0 hInL hAcc'L hInrA'L
  have hInnerOutL : (sumBitEnc repBoolStEnc (listBitEnc boolBitEnc)
      (if decide (rem / 2 = 0) then .inr (if decide (rem % 2 = 1) then pow ++ acc else acc)
        else .inl (rem / 2, (pow ++ pow, if decide (rem % 2 = 1) then pow ++ acc else acc)))).length ≤ 60 * W := by
    by_cases h1 : rem / 2 = 0
    · simp only [h1, decide_true, ↓reduceIte]; exact le_trans hInrA'L (by omega)
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hInlL
  have hInner_br_t : (if decide (rem / 2 = 0) then rbs_mInrAcc'.timeOf (rem, (pow, acc)) else rbs_mInl.timeOf (rem, (pow, acc))) ≤
      10 ^ 7 * (C0 * W) := by
    dsimp only [rbs_mInrAcc', rbs_mInl]; split_ifs <;> linarith only [hInrA'_t, hInl_t, hW_C, hW1]
  have hInner_br_s : (if decide (rem / 2 = 0) then rbs_mInrAcc'.spaceOf (rem, (pow, acc)) else rbs_mInl.spaceOf (rem, (pow, acc))) ≤
      10 ^ 7 * (C0 * W) := by
    dsimp only [rbs_mInrAcc', rbs_mInl]; split_ifs <;> linarith only [hInrA'_s, hInl_s, hW_C, hW1]
  have ⟨hInn_t, hInn_s⟩ := tm_cond_ts rbs_mRem'Zero rbs_mInrAcc' rbs_mInl (rem, (pow, acc))
    hR'Z_t hR'Z_s hInner_br_t hInner_br_s hInL hInnerOutL
  have hOutOutL : (sumBitEnc repBoolStEnc (listBitEnc boolBitEnc) (repBoolStepFn (rem, (pow, acc)))).length ≤ 60 * W := by
    unfold repBoolStepFn; dsimp only
    by_cases h0 : rem = 0
    · simp only [h0, decide_true, ↓reduceIte]; exact le_trans hInrAL (by omega)
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : rem / 2 = 0
      · simp only [h1, decide_true, ↓reduceIte]; exact le_trans hInrA'L (by omega)
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hInlL
  have hOuter_br_t : (if decide (rem = 0) then rbs_mInrAcc.timeOf (rem, (pow, acc))
      else (TM2Spec.cond rbs_mRem'Zero rbs_mInrAcc' rbs_mInl).timeOf (rem, (pow, acc))) ≤
      3 * 10 ^ 7 * (C0 * W) := by
    dsimp only [rbs_mInrAcc]; split_ifs <;> linarith only [hInrA_t, hInn_t, hW_C, hW1]
  have hOuter_br_s : (if decide (rem = 0) then rbs_mInrAcc.spaceOf (rem, (pow, acc))
      else (TM2Spec.cond rbs_mRem'Zero rbs_mInrAcc' rbs_mInl).spaceOf (rem, (pow, acc))) ≤
      3 * 10 ^ 7 * (C0 * W) := by
    dsimp only [rbs_mInrAcc]; split_ifs <;> linarith only [hInrA_s, hInn_s, hW_C, hW1]
  have ⟨hAll_t, hAll_s⟩ := tm_cond_ts rbs_mIsZero rbs_mInrAcc (TM2Spec.cond rbs_mRem'Zero rbs_mInrAcc' rbs_mInl)
    (rem, (pow, acc)) hIZ_t hIZ_s hOuter_br_t hOuter_br_s hInL hOutOutL
  have hm : 10 ^ 8 * C0 * W = 10 ^ 8 * (C0 * W) := by ring
  refine ⟨?_, ?_⟩
  · unfold tmRepBoolStep; rw [tmSpecCongr_timeOf]; linarith only [hAll_t, hW_C, hW1, hm]
  · unfold tmRepBoolStep; rw [tmSpecCongr_spaceOf]; linarith only [hAll_s, hW_C, hW1, hm]

private noncomputable def repBoolStepC : ℕ := Classical.choose tmRepBoolStep_bounds

private lemma repBoolStepC_spec :
    1 ≤ repBoolStepC ∧ ∀ st : RepBoolSt,
      let W := (natEnc st.1).length + st.2.1.length + st.2.2.length + 1
      tmRepBoolStep.timeOf st ≤ repBoolStepC * W ∧
      tmRepBoolStep.spaceOf st ≤ repBoolStepC * W :=
  Classical.choose_spec tmRepBoolStep_bounds

private noncomputable def tmRepBoolLoop :
    TM2Spec repBoolStEnc (listBitEnc boolBitEnc)
      (fun st => (List.replicate st.1 st.2.1).flatten ++ st.2.2) :=
  let Cstep := 4 * repBoolStepC + 400
  tmLoopBounded (fun st => (List.replicate st.1 st.2.1).flatten ++ st.2.2) tmRepBoolStep
    (fun st => Cstep * (4 * (st.1 * st.2.1.length + st.2.2.length) + 2 * st.2.1.length +
      ((natEnc st.1).length + 1) * ((st.2.2.length - st.2.1.length) + 1) +
      ((natEnc st.1).length + 1) ^ 2 + 1))
    (fun st => Cstep * (2 * (st.1 * st.2.1.length + st.2.2.length) + 2 * st.2.1.length +
      (natEnc st.1).length + 1))
    (fun st0 => by
      have hC1 : 1 ≤ repBoolStepC := repBoolStepC_spec.1
      let T : RepBoolSt → ℕ := fun x =>
        (2 * tmRepBoolStep.timeOf x + 4 * (repBoolStEnc x).length +
        4 * (match repBoolStepFn x with
          | .inl x' => (repBoolStEnc x').length | .inr b => (listBitEnc boolBitEnc b).length)) + 12
      let S : RepBoolSt → ℕ := fun x =>
        max (tmRepBoolStep.spaceOf x) (max (repBoolStEnc x).length
          (match repBoolStepFn x with
            | .inl x' => (repBoolStEnc x').length | .inr b => (listBitEnc boolBitEnc b).length))
      have hTS_step : ∀ x : RepBoolSt,
          let W := (natEnc x.1).length + x.2.1.length + x.2.2.length + 1
          T x ≤ Cstep * W ∧ S x ≤ Cstep * W := fun ⟨rem, ⟨pow, acc⟩⟩ => by
        dsimp only
        set W := (natEnc rem).length + pow.length + acc.length + 1
        have hsb : tmRepBoolStep.timeOf (rem, (pow, acc)) ≤ repBoolStepC * W ∧
            tmRepBoolStep.spaceOf (rem, (pow, acc)) ≤ repBoolStepC * W :=
          repBoolStepC_spec.2 (rem, (pow, acc))
        have hInL : (repBoolStEnc (rem, (pow, acc))).length ≤ 20 * W := by
          dsimp only [repBoolStEnc]; rw [pairBitEnc_length, pairBitEnc_length,
            listBitEnc_boolBitEnc_length, listBitEnc_boolBitEnc_length]; dsimp only [W]; omega
        have hmul : Cstep * W = 4 * (repBoolStepC * W) + 400 * W := by dsimp only [Cstep]; ring
        have hW1 : 1 ≤ W := by omega
        have hCW0 : 0 ≤ repBoolStepC * W := Nat.zero_le _
        dsimp only [T, S]
        cases hr : repBoolStepFn (rem, (pow, acc)) with
        | inl st' =>
          have hOutL : (repBoolStEnc st').length ≤ 40 * W := by
            unfold repBoolStepFn at hr; dsimp only at hr
            split_ifs at hr <;> try cases hr
            · dsimp only [repBoolStEnc]
              rw [pairBitEnc_length, pairBitEnc_length, listBitEnc_boolBitEnc_length, listBitEnc_boolBitEnc_length]
              have hdiv : (natEnc (rem / 2)).length ≤ (natEnc rem).length := natEnc_length_div_le rem 2
              simp only [List.length_append]; dsimp only [W]; omega
            · dsimp only [repBoolStEnc]
              rw [pairBitEnc_length, pairBitEnc_length, listBitEnc_boolBitEnc_length, listBitEnc_boolBitEnc_length]
              have hdiv : (natEnc (rem / 2)).length ≤ (natEnc rem).length := natEnc_length_div_le rem 2
              simp only [List.length_append]; dsimp only [W]; omega
          dsimp only
          exact ⟨by linarith only [hsb.1, hInL, hOutL, hmul, hW1, hCW0],
                 max_le (by linarith only [hsb.2, hmul, hW1, hCW0])
                   (max_le (by linarith only [hInL, hmul, hW1, hCW0])
                     (by linarith only [hOutL, hmul, hW1, hCW0]))⟩
        | inr b =>
          have hOutL : (listBitEnc boolBitEnc b).length ≤ 40 * W := by
            unfold repBoolStepFn at hr; dsimp only at hr
            split_ifs at hr <;> try cases hr
            · rw [listBitEnc_boolBitEnc_length]; dsimp only [W]; omega
            · rw [listBitEnc_boolBitEnc_length, List.length_append]; dsimp only [W]; omega
            · rw [listBitEnc_boolBitEnc_length]; dsimp only [W]; omega
          dsimp only
          exact ⟨by linarith only [hsb.1, hInL, hOutL, hmul, hW1, hCW0],
                 max_le (by linarith only [hsb.2, hmul, hW1, hCW0])
                   (max_le (by linarith only [hInL, hmul, hW1, hCW0])
                     (by linarith only [hOutL, hmul, hW1, hCW0]))⟩
      have hind : ∀ n : ℕ, ∀ x : RepBoolSt, x.1 = n →
          let Ntot := x.1 * x.2.1.length + x.2.2.length
          let M := x.2.2.length - x.2.1.length
          let accT := if x.1 = 0 then Cstep * (x.2.1.length + x.2.2.length + 1)
            else Cstep * ((4 * Ntot - 2 * x.2.1.length) +
              ((natEnc x.1).length + 1) * (M + 1) + ((natEnc x.1).length + 1) ^ 2 + 1)
          let accS := if x.1 = 0 then Cstep * (x.2.1.length + x.2.2.length + 1)
            else Cstep * (2 * Ntot + (natEnc x.1).length + 1)
          ∃ t s, t ≤ accT ∧ s ≤ accS ∧
            LoopTrace repBoolStepFn T S x ((List.replicate x.1 x.2.1).flatten ++ x.2.2) t s := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro ⟨rem, ⟨pow, acc⟩⟩ hrem
          subst hrem
          dsimp only
          have hts := hTS_step (rem, (pow, acc))
          dsimp only at hts
          have hinv := repBoolStep_inv rem pow acc
          cases hstep : repBoolStepFn (rem, (pow, acc)) with
          | inr res =>
            rw [hstep] at hinv
            subst hinv
            refine ⟨T (rem, (pow, acc)), S (rem, (pow, acc)), ?_, ?_, LoopTrace.done hstep⟩
            · by_cases h0 : rem = 0
              · subst h0; simp only [↓reduceIte, natEnc_zero, List.length_nil, zero_add] at hts ⊢; exact hts.1
              · simp only [h0, ↓reduceIte]
                have h1 : 1 ≤ rem := by omega
                have hpb : pow.length ≤ rem * pow.length := Nat.le_mul_of_pos_left _ h1
                have hsq : (natEnc rem).length + 1 ≤ ((natEnc rem).length + 1) ^ 2 := by nlinarith
                have hM : acc.length - pow.length + 1 ≤ ((natEnc rem).length + 1) * (acc.length - pow.length + 1) :=
                  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                refine le_trans hts.1 (Nat.mul_le_mul_left Cstep (by omega))
            · by_cases h0 : rem = 0
              · subst h0; simp only [↓reduceIte, natEnc_zero, List.length_nil, zero_add] at hts ⊢; exact hts.2
              · simp only [h0, ↓reduceIte]
                have hpb : pow.length ≤ rem * pow.length := Nat.le_mul_of_pos_left _ (by omega)
                exact le_trans hts.2 (Nat.mul_le_mul_left Cstep (by omega))
          | inl st' =>
            rw [hstep] at hinv
            rcases hinv with ⟨hfin, hlt, hpos', hpow', hacc'⟩
            have hrem_ne : rem ≠ 0 := by omega
            have hrem'_eq : st'.1 = rem / 2 := by
              unfold repBoolStepFn at hstep; dsimp only at hstep
              simp only [hrem_ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep
              split_ifs at hstep <;> cases hstep <;> rfl
            have hNtot_eq : st'.1 * st'.2.1.length + st'.2.2.length = rem * pow.length + acc.length := by
              have hlen := congrArg List.length hfin
              simp only [List.length_append] at hlen
              have hlen1 : ∀ (k : ℕ) (l : List Bool), (List.replicate k l).flatten.length = k * l.length := fun k l => by
                induction k with
                | zero => simp
                | succ k ihk => simp [List.replicate_succ, ihk, Nat.succ_mul, add_comm]
              rw [hlen1, hlen1] at hlen
              exact hlen
            rcases ih st'.1 hlt st' rfl with ⟨t', s', ht', hs', htr'⟩
            have hst'_ne : st'.1 ≠ 0 := by omega
            simp only [hst'_ne, ↓reduceIte, hrem_ne] at ht' hs' ⊢
            have hlen_lt : (natEnc st'.1).length + 1 = (natEnc rem).length := by
              rw [hrem'_eq]; exact natEnc_length_shiftR1_lt (by omega)
            have hM_le : st'.2.2.length - st'.2.1.length ≤ acc.length - pow.length := by omega
            have hNtot_ge : 2 * st'.2.1.length ≤ 4 * (rem * pow.length + acc.length) := by
              have : 2 * st'.2.1.length ≤ 2 * (st'.1 * st'.2.1.length) :=
                Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos')
              omega
            have hM_drop : (acc.length - pow.length + 1) + ((natEnc st'.1).length + 1) * (st'.2.2.length - st'.2.1.length + 1) ≤
                ((natEnc rem).length + 1) * (acc.length - pow.length + 1) := by
              have ha : ((natEnc st'.1).length + 1) * (st'.2.2.length - st'.2.1.length + 1) ≤
                  (natEnc rem).length * (acc.length - pow.length + 1) := by
                rw [hlen_lt]; exact Nat.mul_le_mul_left _ (by omega)
              have hb : ((natEnc rem).length + 1) * (acc.length - pow.length + 1) =
                  (natEnc rem).length * (acc.length - pow.length + 1) + (acc.length - pow.length + 1) := by ring
              omega
            have hSq_drop : (natEnc rem).length + ((natEnc st'.1).length + 1) ^ 2 ≤ ((natEnc rem).length + 1) ^ 2 := by
              rw [hlen_lt]; nlinarith
            have hT_tot : T (rem, (pow, acc)) + t' ≤
                Cstep * ((4 * (rem * pow.length + acc.length) - 2 * pow.length) +
                  ((natEnc rem).length + 1) * (acc.length - pow.length + 1) +
                  ((natEnc rem).length + 1) ^ 2 + 1) := by
              rw [hNtot_eq] at ht'
              have hsum : ((natEnc rem).length + pow.length + acc.length + 1) +
                  ((4 * (rem * pow.length + acc.length) - 2 * st'.2.1.length) +
                    ((natEnc st'.1).length + 1) * (st'.2.2.length - st'.2.1.length + 1) +
                    ((natEnc st'.1).length + 1) ^ 2 + 1) ≤
                  (4 * (rem * pow.length + acc.length) - 2 * pow.length) +
                    ((natEnc rem).length + 1) * (acc.length - pow.length + 1) +
                    ((natEnc rem).length + 1) ^ 2 + 1 := by
                have hacc_bd : acc.length ≤ pow.length + (acc.length - pow.length) := by omega
                omega
              calc T (rem, (pow, acc)) + t'
                  ≤ Cstep * ((natEnc rem).length + pow.length + acc.length + 1) +
                    Cstep * ((4 * (rem * pow.length + acc.length) - 2 * st'.2.1.length) +
                      ((natEnc st'.1).length + 1) * (st'.2.2.length - st'.2.1.length + 1) +
                      ((natEnc st'.1).length + 1) ^ 2 + 1) := Nat.add_le_add hts.1 ht'
                _ = Cstep * (((natEnc rem).length + pow.length + acc.length + 1) +
                      ((4 * (rem * pow.length + acc.length) - 2 * st'.2.1.length) +
                        ((natEnc st'.1).length + 1) * (st'.2.2.length - st'.2.1.length + 1) +
                        ((natEnc st'.1).length + 1) ^ 2 + 1)) := by ring
                _ ≤ _ := Nat.mul_le_mul_left Cstep hsum
            have hS_tot : max (S (rem, (pow, acc))) s' ≤
                Cstep * (2 * (rem * pow.length + acc.length) + (natEnc rem).length + 1) := by
              apply max_le
              · have hpb : pow.length ≤ rem * pow.length := Nat.le_mul_of_pos_left _ (by omega)
                exact le_trans hts.2 (Nat.mul_le_mul_left Cstep (by omega))
              · rw [hNtot_eq] at hs'
                exact le_trans hs' (Nat.mul_le_mul_left Cstep (by omega))
            refine ⟨T (rem, (pow, acc)) + t', max (S (rem, (pow, acc))) s', hT_tot, hS_tot, ?_⟩
            rw [← hfin]
            exact LoopTrace.more hstep htr'
      rcases hind st0.1 st0 rfl with ⟨t, s, ht, hs, htr⟩
      refine ⟨t, s, ?_, ?_, ?_⟩
      · by_cases h0 : st0.1 = 0
        · simp only [h0, ↓reduceIte] at ht
          exact le_trans ht (Nat.mul_le_mul_left Cstep (by omega))
        · simp only [h0, ↓reduceIte] at ht
          exact le_trans ht (Nat.mul_le_mul_left Cstep (by omega))
      · by_cases h0 : st0.1 = 0
        · simp only [h0, ↓reduceIte] at hs
          exact le_trans hs (Nat.mul_le_mul_left Cstep (by omega))
        · simp only [h0, ↓reduceIte] at hs
          exact le_trans hs (Nat.mul_le_mul_left Cstep (by omega))
      · convert htr using 2 <;> (dsimp only [T, S]; cases repBoolStepFn _ <;> rfl))

/-- Strictly linear-time, linear-space repeated-doubling replication of a boolean chunk:
`(n, blk) ↦ (List.replicate n blk).flatten` in `O(n * (blk.length + 1) + blk.length + 1)`
time and working space (ZERO `|n|` or `W` multiplier!). -/
noncomputable def tmReplicateBoolsLinear :
    TM2Spec (pairBitEnc natEnc (listBitEnc boolBitEnc)) (listBitEnc boolBitEnc)
      (fun p => (List.replicate p.1 p.2).flatten) :=
  let mN := TM2Spec.fst natEnc (listBitEnc boolBitEnc)
  let mBlk := TM2Spec.snd natEnc (listBitEnc boolBitEnc)
  let mNil := TM2Spec.const (pairBitEnc natEnc (listBitEnc boolBitEnc)) (listBitEnc boolBitEnc) []
  let mInit := TM2Spec.pair mN (TM2Spec.pair mBlk mNil)
  tmSpecCongr (TM2Spec.comp mInit tmRepBoolLoop) (fun p => by simp)

lemma tmReplicateBoolsLinear_bounds :
    ∃ C : ℕ, ∀ (n : ℕ) (blk : List Bool),
      let K := n * (blk.length + 1) + blk.length + 1
      tmReplicateBoolsLinear.timeOf (n, blk) ≤ C * K ∧
      tmReplicateBoolsLinear.spaceOf (n, blk) ≤ C * K ∧
      (listBitEnc boolBitEnc (List.replicate n blk).flatten).length ≤ 4 * K := by
  let Cstep := 4 * repBoolStepC + 400
  refine ⟨10 ^ 5 * Cstep, fun n blk => ?_⟩
  dsimp only
  set K := n * (blk.length + 1) + blk.length + 1
  have hC1 : 1 ≤ Cstep := by dsimp only [Cstep]; omega
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_C : K ≤ Cstep * K := Nat.le_mul_of_pos_left K hC1
  have hSq : ((natEnc n).length + 1) ^ 2 ≤ 16 * (n + 1) := natEnc_length_sq_le n
  have hnL : (natEnc n).length ≤ 16 * K := by
    have : (natEnc n).length + 1 ≤ ((natEnc n).length + 1) ^ 2 := by nlinarith
    have : n ≤ n * (blk.length + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
    dsimp only [K]; omega
  have hsqK : ((natEnc n).length + 1) ^ 2 ≤ 16 * K := by
    have : n ≤ n * (blk.length + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
    dsimp only [K]; omega
  have hBlkL : (listBitEnc boolBitEnc blk).length ≤ 4 * K := by
    rw [listBitEnc_boolBitEnc_length]; dsimp only [K]; omega
  have hNilL : (listBitEnc boolBitEnc ([] : List Bool)).length ≤ 1 := by simp [listBitEnc]
  have hInL : (pairBitEnc natEnc (listBitEnc boolBitEnc) (n, blk)).length ≤ 40 * K := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hStL : (repBoolStEnc (n, (blk, []))).length ≤ 50 * K := by
    dsimp only [repBoolStEnc]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only; omega
  have hFlatLen : (List.replicate n blk).flatten.length = n * blk.length := by
    induction n with
    | zero => simp
    | succ k _ => simp [List.replicate_succ, Nat.succ_mul, add_comm]
  have hOutL : (listBitEnc boolBitEnc (List.replicate n blk).flatten).length ≤ 4 * K := by
    rw [listBitEnc_boolBitEnc_length, hFlatLen]
    have : n * blk.length ≤ n * (blk.length + 1) := Nat.mul_le_mul_left n (Nat.le_succ _)
    dsimp only [K]; omega
  let mN := TM2Spec.fst natEnc (listBitEnc boolBitEnc)
  let mBlk := TM2Spec.snd natEnc (listBitEnc boolBitEnc)
  let mNil := TM2Spec.const (pairBitEnc natEnc (listBitEnc boolBitEnc)) (listBitEnc boolBitEnc) []
  let mInit := TM2Spec.pair mN (TM2Spec.pair mBlk mNil)
  have ⟨hN_t, hN_s⟩ := tm_fst_ts natEnc (listBitEnc boolBitEnc) (n, blk) hnL hBlkL
  have ⟨hB_t, hB_s⟩ := tm_snd_ts natEnc (listBitEnc boolBitEnc) (n, blk) hnL hBlkL
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts _ (listBitEnc boolBitEnc) [] (n, blk) hInL hNilL
  have ⟨hBZ_t, hBZ_s, hBZ_o⟩ := tm_pair_ts mBlk mNil (n, blk) hB_t hB_s hZ_t hZ_s hInL hBlkL hNilL
  have ⟨hInit_t, hInit_s, _⟩ := tm_pair_ts mN _ (n, blk) hN_t hN_s hBZ_t hBZ_s hInL hnL hBZ_o
  have hLoop_t : tmRepBoolLoop.timeOf (n, (blk, [])) ≤ 500 * (Cstep * K) := by
    unfold tmRepBoolLoop; rw [tmLoopBounded_timeOf]; dsimp only
    simp only [List.length_nil, Nat.zero_sub, add_zero, List.append_nil, zero_add]
    have h1 : 4 * (n * blk.length) + 2 * blk.length + ((natEnc n).length + 1) * 1 +
        ((natEnc n).length + 1) ^ 2 + 1 ≤ 40 * K := by
      have : n * blk.length ≤ n * (blk.length + 1) := Nat.mul_le_mul_left n (Nat.le_succ _)
      dsimp only [K]; omega
    have h2 : Cstep * (4 * (n * blk.length) + 2 * blk.length + ((natEnc n).length + 1) * 1 +
        ((natEnc n).length + 1) ^ 2 + 1) ≤ 40 * (Cstep * K) :=
      le_trans (Nat.mul_le_mul_left Cstep h1) (by ring_nf; exact le_rfl)
    change 4 * (repBoolStEnc (n, (blk, []))).length +
        Cstep * (4 * (n * blk.length) + 2 * blk.length + ((natEnc n).length + 1) * 1 +
          ((natEnc n).length + 1) ^ 2 + 1) +
        4 * (listBitEnc boolBitEnc (List.replicate n blk).flatten).length + 14 ≤ _
    linarith only [h2, hStL, hOutL, hK_C, hK1]
  have hLoop_s : tmRepBoolLoop.spaceOf (n, (blk, [])) ≤ 500 * (Cstep * K) := by
    unfold tmRepBoolLoop; rw [tmLoopBounded_spaceOf]; dsimp only
    simp only [List.length_nil, add_zero, List.append_nil]
    have h1 : 2 * (n * blk.length) + 2 * blk.length + (natEnc n).length + 1 ≤ 40 * K := by
      have : n * blk.length ≤ n * (blk.length + 1) := Nat.mul_le_mul_left n (Nat.le_succ _)
      dsimp only [K]; omega
    have h2 : Cstep * (2 * (n * blk.length) + 2 * blk.length + (natEnc n).length + 1) ≤ 40 * (Cstep * K) :=
      le_trans (Nat.mul_le_mul_left Cstep h1) (by ring_nf; exact le_rfl)
    have hmax : max (Cstep * (2 * (n * blk.length) + 2 * blk.length + (natEnc n).length + 1))
        (max (repBoolStEnc (n, (blk, []))).length (listBitEnc boolBitEnc (List.replicate n blk).flatten).length) ≤
        50 * (Cstep * K) :=
      max_le (le_trans h2 (Nat.mul_le_mul_right _ (by decide)))
        (max_le (by linarith only [hStL, hK_C]) (by linarith only [hOutL, hK_C]))
    change max (Cstep * (2 * (n * blk.length) + 2 * blk.length + (natEnc n).length + 1))
        (max (repBoolStEnc (n, (blk, []))).length (listBitEnc boolBitEnc (List.replicate n blk).flatten).length) + 1 +
      (repBoolStEnc (n, (blk, []))).length + (listBitEnc boolBitEnc (List.replicate n blk).flatten).length ≤ _
    linarith only [hmax, hStL, hOutL, hK_C, hK1]
  have hOutL' : (listBitEnc boolBitEnc ((List.replicate n blk).flatten ++ [])).length ≤ 4 * K := by
    simpa using hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mInit tmRepBoolLoop (n, blk) hInit_t hInit_s hLoop_t hLoop_s hInL hStL hOutL'
  have hm : 10 ^ 5 * Cstep * K = 10 ^ 5 * (Cstep * K) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · unfold tmReplicateBoolsLinear; rw [tmSpecCongr_timeOf]; linarith only [hAll_t, hK_C, hK1, hm]
  · unfold tmReplicateBoolsLinear; rw [tmSpecCongr_spaceOf]; linarith only [hAll_s, hK_C, hK1, hm]

attribute [irreducible] tmRepBoolStep tmRepBoolLoop tmReplicateBoolsLinear

private lemma replicateFalse_eq_linear (n : ℕ) :
    (List.replicate n [false]).flatten = List.replicate n false := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Strictly linear-time, linear-space `TM2Spec` for `n ↦ List.replicate n false`:
time `O(n + 1)` and working space `O(n + 1)` (ZERO `|n|` factor in either time or space!). -/
noncomputable def tmReplicateFalse :
    TM2Spec natEnc (listBitEnc boolBitEnc) (fun n : ℕ => List.replicate n false) :=
  tmSpecCongr
    (TM2Spec.comp
      (TM2Spec.pair (TM2Spec.id natEnc) (TM2Spec.const natEnc (listBitEnc boolBitEnc) [false]))
      tmReplicateBoolsLinear)
    replicateFalse_eq_linear

lemma hasTSO_tmReplicateFalse :
    HasTSO
      (fun n : ℕ => n + 1)
      (fun n : ℕ => n + 1)
      (fun n : ℕ => n + 1)
      tmReplicateFalse := by
  rcases tmReplicateBoolsLinear_bounds with ⟨Cr, hCr⟩
  set C0 := Cr + 1
  refine ⟨10 ^ 4 * C0, fun n _ => ?_⟩
  dsimp only
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hSq : ((natEnc n).length + 1) ^ 2 ≤ 16 * (n + 1) := natEnc_length_sq_le n
  have hnL : (natEnc n).length ≤ 16 * (n + 1) := by
    have : (natEnc n).length + 1 ≤ ((natEnc n).length + 1) ^ 2 := by nlinarith
    omega
  have hFL : (listBitEnc boolBitEnc [false]).length ≤ 4 := by rw [listBitEnc_boolBitEnc_length]; simp
  have hPairL : (pairBitEnc natEnc (listBitEnc boolBitEnc) (n, [false])).length ≤ 40 * (n + 1) := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (listBitEnc boolBitEnc (List.replicate n false)).length ≤ 4 * (n + 1) := by
    rw [listBitEnc_boolBitEnc_length, List.length_replicate]; omega
  have hOutL' : (listBitEnc boolBitEnc (List.replicate n [false]).flatten).length ≤ 4 * (n + 1) := by
    rw [replicateFalse_eq_linear]; exact hOutL
  have hId_t : (TM2Spec.id natEnc).timeOf n ≤ 200 * (n + 1) := by rw [tm2Spec_id_timeOf]; omega
  have hId_s : (TM2Spec.id natEnc).spaceOf n ≤ 200 * (n + 1) := by rw [tm2Spec_id_spaceOf]; omega
  have ⟨hC_t, hC_s⟩ := tm_const_ts natEnc (listBitEnc boolBitEnc) [false] n hnL hFL
  have ⟨hP_t, hP_s, _⟩ := tm_pair_ts (TM2Spec.id natEnc) (TM2Spec.const natEnc (listBitEnc boolBitEnc) [false]) n
    hId_t hId_s hC_t hC_s hnL hnL hFL
  have hr := hCr n [false]; dsimp only [List.length_singleton] at hr
  have hK3 : n * (1 + 1) + 1 + 1 ≤ 3 * (n + 1) := by omega
  have hR_t : tmReplicateBoolsLinear.timeOf (n, [false]) ≤ 3 * (C0 * (n + 1)) := by
    have h1 := Nat.mul_le_mul (show Cr ≤ C0 by dsimp only [C0]; omega) hK3
    have h2 : C0 * (3 * (n + 1)) = 3 * (C0 * (n + 1)) := by ring
    exact le_trans hr.1 (h2 ▸ h1)
  have hR_s : tmReplicateBoolsLinear.spaceOf (n, [false]) ≤ 3 * (C0 * (n + 1)) := by
    have h1 := Nat.mul_le_mul (show Cr ≤ C0 by dsimp only [C0]; omega) hK3
    have h2 : C0 * (3 * (n + 1)) = 3 * (C0 * (n + 1)) := by ring
    exact le_trans hr.2.1 (h2 ▸ h1)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ tmReplicateBoolsLinear n hP_t hP_s hR_t hR_s hnL hPairL hOutL'
  have hN_C : n + 1 ≤ C0 * (n + 1) := Nat.le_mul_of_pos_left _ hC1
  have hm : 10 ^ 4 * C0 * (n + 1) = 10 ^ 4 * (C0 * (n + 1)) := by ring
  refine ⟨?_, ?_, by rw [listBitEnc_boolBitEnc_length, List.length_replicate]; omega⟩
  · unfold tmReplicateFalse; rw [tmSpecCongr_timeOf]; linarith only [hAll_t, hN_C, hm]
  · unfold tmReplicateFalse; rw [tmSpecCongr_spaceOf]; linarith only [hAll_s, hN_C, hm]

attribute [irreducible] tmReplicateFalse


/-! ## Section 2: Pure Stage 4 Channel Specification & Exact Equivalence to `stage4FoldChannel` -/

/-- Parameters for Stage 4 Channel: `(((W1, Q), (B2, R4)), ((J, X), (L, x0)))`. -/
abbrev Stage4ChanParams := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev stage4ChanParamsEnc : Stage4ChanParams → List Bool := pairBitEnc nat4Enc nat4Enc

/-- Input for Stage 4 Channel: `(params, I_vals)`. -/
abbrev Stage4ChanIn := Stage4ChanParams × List ℕ
abbrev stage4ChanInEnc : Stage4ChanIn → List Bool := pairBitEnc stage4ChanParamsEnc (listBitEnc natEnc)

/-- Context for rolling overlap fold of one row: `(R4, (B2, twoB2))`. -/
abbrev Stage4FoldCtx := ℕ × (ℕ × ℕ)
abbrev stage4FoldCtxEnc : Stage4FoldCtx → List Bool := pairBitEnc natEnc nat2Enc

/-- State for rolling overlap fold: `(fctx, buf)`. -/
abbrev Stage4FoldSt := Stage4FoldCtx × List Bool
abbrev stage4FoldStEnc : Stage4FoldSt → List Bool := pairBitEnc stage4FoldCtxEnc (listBitEnc boolBitEnc)

/-- Row-pair context: `((R4, (B2, twoB2)), (shiftW3, numW3))`. -/
abbrev Stage4RowCtx := Stage4FoldCtx × (ℕ × ℕ)
abbrev stage4RowCtxEnc : Stage4RowCtx → List Bool := pairBitEnc stage4FoldCtxEnc nat2Enc

/-- Rolling overlap step: given `((fctx, buf), I)`, emits `buf ⊕ par[0..B2)` and advances `buf' = par[B2..2B2)`. -/
def stage4FoldStepFn (q : Stage4FoldSt × ℕ) : Stage4FoldSt × List Bool :=
  let fctx := q.1.1
  let R4 := fctx.1
  let B2 := fctx.2.1
  let twoB2 := fctx.2.2
  let buf := q.1.2
  let par := (carryDetectFn (R4, (twoB2, (q.2, 0)))).2
  let lo := (par.drop 0).take B2
  let hi := (par.drop B2).take B2
  ((fctx, hi), xorBoolLists (buf, lo))

/-- Raw folded parity vector of length `(row.length + 1) * B2` (appending `[0]` flushes final `B2`-bit buffer). -/
def stage4FoldRawFn (q : Stage4FoldCtx × List ℕ) : List Bool :=
  let initBuf := List.replicate q.1.2.1 false
  (listScanMap stage4FoldStepFn (q.1, initBuf) (q.2 ++ [0])).flatten

/-- Slice `[shift, shift + numW3)` from `bits` and right-pad with `false` to exact length `numW3`. -/
def stage4ClipPadFn (q : (ℕ × ℕ) × List Bool) : List Bool :=
  let sl := (q.2.drop q.1.1).take q.1.2
  sl ++ List.replicate (q.1.2 - sl.length) false

/-- Fold, shift-clip, and XOR a matched pair of rows `(row_r, row_{r+Q})`. -/
def stage4PairRowFn (q : Stage4RowCtx × (List ℕ × List ℕ)) : List Bool :=
  let f0 := stage4FoldRawFn (q.1.1, q.2.1)
  let f1 := false :: stage4FoldRawFn (q.1.1, q.2.2)
  let c0 := stage4ClipPadFn (q.1.2, f0)
  let c1 := stage4ClipPadFn (q.1.2, f1)
  xorBoolLists (c0, c1)

/-- Precompute `(rctx, (Q, (J, numW3)))` from `Stage4ChanParams`. -/
def stage4ChanBuildCtxFn (p : Stage4ChanParams) : Stage4RowCtx × (ℕ × (ℕ × ℕ)) :=
  let W1 := p.1.1.1
  let Q := p.1.1.2
  let B2 := p.1.2.1
  let R4 := p.1.2.2
  let J := p.2.1.1
  let X := p.2.1.2
  let L := p.2.2.1
  let x0 := p.2.2.2
  let W3 := Q * W1
  let twoB2 := B2 + B2
  let cap := (J + 1) * B2 + 1
  let rawShift := (X - x0) / W3
  let shiftW3 := if decide (cap < rawShift) then cap else rawShift
  let numW3 := L / W3
  (((R4, (B2, twoB2)), (shiftW3, numW3)), (Q, (J, numW3)))

/-- Full Stage 4 Channel functional specification. -/
def stage4ChannelFn (q : Stage4ChanIn) : List Bool :=
  let ctxs := stage4ChanBuildCtxFn q.1
  let rctx := ctxs.1
  let Q := ctxs.2.1
  let J := ctxs.2.2.1
  let numW3 := ctxs.2.2.2
  let rows := chunkExactFast (Q + Q) J q.2
  let rows0 := (rows.drop 0).take Q
  let rows1 := (rows.drop Q).take Q
  let outRows := listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p))
    rctx (rows0.zip rows1)
  if decide (numW3 = 0) then [] else matTransposeD false Q numW3 outRows.flatten

private lemma carryParities_zero_eq (R4 L : ℕ) :
    (carryDetectFn (R4, (L, (0, 0)))).2 = List.replicate L false := by
  apply List.ext_getElem
  · simp [carryDetectFn, carryParities]
  · intro i hi _
    simp [carryDetectFn, carryParities, carryDigit]

private lemma stage4FoldRaw_length (R4 B2 : ℕ) (row : List ℕ) :
    (stage4FoldRawFn ((R4, (B2, B2 + B2)), row)).length = (row.length + 1) * B2 := by
  have hgen : ∀ (xs : List ℕ) (buf : List Bool), buf.length = B2 →
      (listScanMap stage4FoldStepFn ((R4, (B2, B2 + B2)), buf) xs).flatten.length = xs.length * B2 := by
    intro xs
    induction xs with
    | nil => intro buf _; simp [listScanMap]
    | cons x rest ih =>
      intro buf hbuf
      have hpar_len : ((carryDetectFn (R4, (B2 + B2, (x, 0)))).2).length = B2 + B2 := by
        simp [carryDetectFn, carryParities]
      have hlo_len : (((carryDetectFn (R4, (B2 + B2, (x, 0)))).2).drop 0 |>.take B2).length = B2 := by
        simp [hpar_len]
      have hhi_len : (((carryDetectFn (R4, (B2 + B2, (x, 0)))).2).drop B2 |>.take B2).length = B2 := by
        simp [hpar_len]
      simp only [listScanMap, stage4FoldStepFn, List.flatten_cons, List.length_append,
        xorBoolLists_length, hbuf, hlo_len, min_self, List.length_cons]
      rw [ih _ hhi_len]; ring
  unfold stage4FoldRawFn
  have h := hgen (row ++ [0]) (List.replicate B2 false) (List.length_replicate ..)
  simpa only [List.length_append, List.length_singleton] using h

private lemma stage4FoldRaw_getD_eq {R4 B2 : ℕ} (hB2 : 1 ≤ B2) (row : List ℕ) (idx : ℕ) :
    (stage4FoldRawFn ((R4, (B2, B2 + B2)), row)).getD idx false =
      (Finset.range row.length).fold xor false fun k =>
        let par := (carryDetectFn (R4, (2 * B2, (row.getD k 0, 0)))).2
        (Finset.range (2 * B2)).fold xor false fun j =>
          if k * B2 + j = idx then par.getD j false else false := by
  have h2B2 : B2 + B2 = 2 * B2 := by ring
  -- Step 1: exact chunk-by-chunk characterization of `listScanMap stage4FoldStepFn`
  have hscan : ∀ (xs : List ℕ) (buf : List Bool), buf.length = B2 →
      ∀ m u, u < B2 →
        let flat := (listScanMap stage4FoldStepFn ((R4, (B2, B2 + B2)), buf) xs).flatten
        flat.getD (m * B2 + u) false =
          if m < xs.length then
            let prev := if m = 0 then buf.getD u false
                        else ((carryDetectFn (R4, (2 * B2, (xs.getD (m - 1) 0, 0)))).2).getD (B2 + u) false
            let cur := ((carryDetectFn (R4, (2 * B2, (xs.getD m 0, 0)))).2).getD u false
            xor prev cur
          else false := by
    intro xs
    induction xs with
    | nil =>
      intro buf _ m u _; simp [listScanMap]
    | cons x rest ih =>
      intro buf hbuf m u hu
      set parx := (carryDetectFn (R4, (B2 + B2, (x, 0)))).2
      have hpar_len : parx.length = B2 + B2 := by simp [parx, carryDetectFn, carryParities]
      have hlo_len : ((parx.drop 0).take B2).length = B2 := by simp [hpar_len]
      have hhi_len : ((parx.drop B2).take B2).length = B2 := by simp [hpar_len]
      set hd := xorBoolLists (buf, (parx.drop 0).take B2)
      set hi := (parx.drop B2).take B2
      have hhd_len : hd.length = B2 := by
        dsimp only [hd]; rw [xorBoolLists_length, hbuf, hlo_len, min_self]
      dsimp only
      simp only [listScanMap, stage4FoldStepFn, List.flatten_cons]
      cases m with
      | zero =>
        simp only [zero_mul, zero_add, List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega : u < hd.length)]
        have hhd_u : hd[u]'(by omega) = xor (buf.getD u false) (((parx.drop 0).take B2).getD u false) := by
          have h := xorBoolLists_getD buf ((parx.drop 0).take B2) u (by omega) (by omega)
          have hget : hd.getD u false = hd[u]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, hhd_len, hu]
          rw [← hget]; exact h
        rw [List.getElem?_eq_getElem (by omega : u < hd.length), Option.getD_some, hhd_u]
        have hlo_u : ((parx.drop 0).take B2).getD u false = parx.getD u false := by
          simp [List.getD_eq_getElem?_getD, hu, hpar_len, show u < B2 + B2 by omega]
        rw [hlo_u]
        simp [parx, h2B2]
      | succ m' =>
        have hsub : (m' + 1) * B2 + u - hd.length = m' * B2 + u := by
          have hadd : (m' + 1) * B2 + u = m' * B2 + u + B2 := by ring
          rw [hhd_len]; omega
        have hge : hd.length ≤ (m' + 1) * B2 + u := by rw [hhd_len]; nlinarith only [hB2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub, ← List.getD_eq_getElem?_getD]
        have hrec := ih hi hhi_len m' u hu
        dsimp only at hrec
        rw [hrec]
        simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        by_cases hm' : m' < rest.length
        · simp only [hm', ↓reduceIte]
          cases m' with
          | zero =>
            simp only [↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
            have hhi_u : hi.getD u false = parx.getD (B2 + u) false := by
              simp [hi, List.getD_eq_getElem?_getD, hu, hpar_len, show B2 + u < B2 + B2 by omega]
            rw [hhi_u]; simp [parx, h2B2]
          | succ m'' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
              List.getD_cons_succ]
        · simp [hm']
  -- Step 2: evaluate LHS at `m = idx / B2`, `u = idx % B2`
  set m := idx / B2
  set u := idx % B2
  have hu : u < B2 := Nat.mod_lt idx hB2
  have hidx_eq : m * B2 + u = idx := by rw [mul_comm]; exact Nat.div_add_mod idx B2
  have hLHS : (stage4FoldRawFn ((R4, (B2, B2 + B2)), row)).getD idx false =
      if m < row.length + 1 then
        let prev := if m = 0 then false
                    else ((carryDetectFn (R4, (2 * B2, (row.getD (m - 1) 0, 0)))).2).getD (B2 + u) false
        let cur := if m < row.length then ((carryDetectFn (R4, (2 * B2, (row.getD m 0, 0)))).2).getD u false
                   else false
        xor prev cur
      else false := by
    unfold stage4FoldRawFn
    rw [← hidx_eq, hscan (row ++ [0]) (List.replicate B2 false) (List.length_replicate ..) m u hu]
    simp only [List.length_append, List.length_singleton]
    by_cases hm : m < row.length + 1
    · simp only [hm, ↓reduceIte]
      have hprev : (if m = 0 then (List.replicate B2 false).getD u false
          else ((carryDetectFn (R4, (2 * B2, ((row ++ [0]).getD (m - 1) 0, 0)))).2).getD (B2 + u) false) =
          (if m = 0 then false
          else ((carryDetectFn (R4, (2 * B2, (row.getD (m - 1) 0, 0)))).2).getD (B2 + u) false) := by
        split_ifs with h0
        · simp [List.getD_eq_getElem?_getD, hu]
        · have hlt : m - 1 < row.length := Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) (by rw [add_comm]; exact hm)
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hcur : ((carryDetectFn (R4, (2 * B2, ((row ++ [0]).getD m 0, 0)))).2).getD u false =
          (if m < row.length then ((carryDetectFn (R4, (2 * B2, (row.getD m 0, 0)))).2).getD u false else false) := by
        split_ifs with hlt
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have hmeq : m = row.length := by omega
          have hget0 : (row ++ [0]).getD m 0 = 0 := by
            rw [hmeq, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp
          rw [hget0, carryParities_zero_eq]; simp [List.getD_eq_getElem?_getD, show u < 2 * B2 by omega]
      rw [hprev, hcur]
    · simp [hm]
  rw [hLHS]
  -- Step 3: collapse RHS nested `Finset.fold xor false`
  have hcomm : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
  have hassoc : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩
  have hfold_single : ∀ (n a : ℕ) (f : ℕ → Bool),
      (Finset.range n).fold xor false (fun j => if j = a then f j else false) =
        if a < n then f a else false := by
    intro n a f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, ih]
      by_cases h1 : n = a
      · subst h1; simp
      · by_cases h2 : a < n
        · simp [h1, h2, show a < n + 1 by omega]
        · have h3 : ¬ a < n + 1 := by omega
          simp [h1, h2, h3]
  have hinner : ∀ k < row.length,
      ((Finset.range (2 * B2)).fold xor false fun j =>
        if k * B2 + j = idx then ((carryDetectFn (R4, (2 * B2, (row.getD k 0, 0)))).2).getD j false else false) =
      if k = m then ((carryDetectFn (R4, (2 * B2, (row.getD m 0, 0)))).2).getD u false
      else if m = k + 1 then ((carryDetectFn (R4, (2 * B2, (row.getD (m - 1) 0, 0)))).2).getD (B2 + u) false
      else false := by
    intro k _
    by_cases hk1 : k = m
    · rw [hk1]
      simp only [↓reduceIte]
      have heq_f : ∀ j ∈ Finset.range (2 * B2),
          (if m * B2 + j = idx then ((carryDetectFn (R4, (2 * B2, (row.getD m 0, 0)))).2).getD j false else false) =
          (if j = u then ((carryDetectFn (R4, (2 * B2, (row.getD m 0, 0)))).2).getD j false else false) := by
        intro j _
        have hiff : (m * B2 + j = idx) ↔ j = u := by rw [← hidx_eq]; omega
        simp only [hiff]
      have hfc : ∀ (s : Finset ℕ) (f g : ℕ → Bool), (∀ x ∈ s, f x = g x) → s.fold xor false f = s.fold xor false g := by
        intro s f g hfg; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self ..), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
      rw [hfc _ _ _ heq_f, hfold_single]
      simp [show u < 2 * B2 by omega]
    · by_cases hk2 : m = k + 1
      · simp only [hk1, ↓reduceIte]
        rw [hk2, Nat.add_sub_cancel]
        have heq_f : ∀ j ∈ Finset.range (2 * B2),
            (if k * B2 + j = idx then ((carryDetectFn (R4, (2 * B2, (row.getD k 0, 0)))).2).getD j false else false) =
            (if j = B2 + u then ((carryDetectFn (R4, (2 * B2, (row.getD k 0, 0)))).2).getD j false else false) := by
          intro j _
          have hiff : (k * B2 + j = idx) ↔ j = B2 + u := by
            have : m * B2 = k * B2 + B2 := by rw [hk2]; ring
            rw [← hidx_eq, this]; omega
          simp only [hiff]
        have hfc : ∀ (s : Finset ℕ) (f g : ℕ → Bool), (∀ x ∈ s, f x = g x) → s.fold xor false f = s.fold xor false g := by
          intro s f g hfg; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self ..), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
        rw [hfc _ _ _ heq_f, hfold_single]
        simp [show B2 + u < 2 * B2 by omega]
      · simp only [hk1, hk2, ↓reduceIte]
        have hzero : ∀ j ∈ Finset.range (2 * B2),
            (if k * B2 + j = idx then ((carryDetectFn (R4, (2 * B2, (row.getD k 0, 0)))).2).getD j false else false) = false := by
          intro j hj
          have hj' : j < 2 * B2 := Finset.mem_range.mp hj
          have hne : k * B2 + j ≠ idx := by
            intro heq
            have hdiv : (k * B2 + j) / B2 = m := by rw [heq]
            have hdiv2 : (k * B2 + j) / B2 = k + j / B2 := by
              rw [add_comm, Nat.add_mul_div_right _ _ hB2, add_comm]
            have hjdiv : j / B2 = 0 ∨ j / B2 = 1 := by
              have hlt2 : j / B2 < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj')
              generalize j / B2 = q at hlt2
              omega
            rcases hjdiv with h0 | h1
            · exact hk1 (by rw [← hdiv, hdiv2, h0, add_zero])
            · exact hk2 (by rw [← hdiv, hdiv2, h1])
          simp [hne]
        have hfc0 : ∀ (s : Finset ℕ) (f : ℕ → Bool), (∀ x ∈ s, f x = false) → s.fold xor false f = false := by
          intro s f hf; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.fold_insert ha, hf a (Finset.mem_insert_self ..), ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]; rfl
        exact hfc0 _ _ hzero
  have hfc : ∀ (s : Finset ℕ) (f g : ℕ → Bool), (∀ x ∈ s, f x = g x) → s.fold xor false f = s.fold xor false g := by
    intro s f g hfg; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self ..), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
  rw [hfc _ _ _ (fun k hk => hinner k (Finset.mem_range.mp hk))]
  -- Split fold of `(if k = m then a else if m = k + 1 then b else false)` over `Finset.range row.length`!
  set b_cur := ((carryDetectFn (R4, (2 * B2, (row.getD m 0, 0)))).2).getD u false
  set b_prev := ((carryDetectFn (R4, (2 * B2, (row.getD (m - 1) 0, 0)))).2).getD (B2 + u) false
  have hfold_two : ∀ n : ℕ,
      (Finset.range n).fold xor false (fun k => if k = m then b_cur else if m = k + 1 then b_prev else false) =
        xor (if m ≠ 0 ∧ m - 1 < n then b_prev else false) (if m < n then b_cur else false) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, ih]
      by_cases h1 : n = m
      · rw [h1]
        have hlt1 : ¬ m < m := Nat.lt_irrefl m
        have hlt2 : m < m + 1 := Nat.lt_succ_self m
        by_cases h0 : m = 0
        · simp [h0]
        · have hsub1 : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero h0) (by decide)
          have hsub2 : m - 1 < m + 1 := Nat.lt_succ_of_lt hsub1
          simp [h0, hlt2, hsub1, hsub2, Bool.xor_comm]
      · by_cases h2 : m = n + 1
        · rw [h2]
          have hlt0 : ¬ n + 1 < n := by omega
          simp [hlt0]
        · have hiff1 : (m < n + 1) ↔ m < n := by
            constructor
            · intro hlt; exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm h1)
            · exact Nat.lt_succ_of_lt
          by_cases hm0 : m = 0
          · have h1' : n ≠ 0 := by rw [← hm0]; exact h1
            have hpos : 0 < n := Nat.pos_of_ne_zero h1'
            simp [hm0, h1', hpos]
          · have hiff2 : (m - 1 < n + 1) ↔ (m - 1 < n) := by
              constructor
              · intro hlt
                refine lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_
                intro heq; apply h2
                have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
                omega
              · exact Nat.lt_succ_of_lt
            simp [h1, h2, hiff1, hiff2, hm0]
  rw [hfold_two row.length]
  by_cases hm : m < row.length + 1
  · simp only [hm, ↓reduceIte]
    by_cases h0 : m = 0
    · simp [h0]
    · have hsub : m - 1 < row.length := Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) (by rw [add_comm]; exact hm)
      simp [h0, hsub]
  · have h1 : ¬ m < row.length := by omega
    have h2 : ¬ (m ≠ 0 ∧ m - 1 < row.length) := by omega
    simp [hm, h1, h2]

private lemma stage4ClipPad_length (shift numW3 : ℕ) (bits : List Bool) :
    (stage4ClipPadFn ((shift, numW3), bits)).length = numW3 := by
  unfold stage4ClipPadFn; simp

private lemma stage4ClipPad_getD (shift numW3 : ℕ) (bits : List Bool) (b3 : ℕ) (hb3 : b3 < numW3) :
    (stage4ClipPadFn ((shift, numW3), bits)).getD b3 false = bits.getD (shift + b3) false := by
  unfold stage4ClipPadFn
  set sl := (bits.drop shift).take numW3
  rw [List.getD_eq_getElem?_getD]
  by_cases h : b3 < sl.length
  · rw [List.getElem?_append_left h]
    have hlt : shift + b3 < bits.length := by
      have : sl.length ≤ bits.length - shift := by simp [sl]
      omega
    simp [sl, List.getD_eq_getElem?_getD, hb3, hlt]
  · rw [List.getElem?_append_right (by omega)]
    have hrep : b3 - sl.length < (List.replicate (numW3 - sl.length) false).length := by
      rw [List.length_replicate]; omega
    rw [List.getElem?_eq_getElem hrep, List.getElem_replicate, Option.getD_some]
    have hge : bits.length ≤ shift + b3 := by
      have : sl.length = min numW3 (bits.length - shift) := by simp [sl]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl

/-- **Exact Equivalence of `stage4ChannelFn` and `stage4FoldChannel`:**
Under standard `W₃`-alignment preconditions (`W₃ = Q * W₁ ∣ X, L, x₀`, `x₀ ≤ X`, `I_vals.length = 2 * Q * J`),
the TM-realized `stage4ChannelFn` computes the EXACT SAME bit list as `stage4FoldChannel`! -/
theorem stage4ChannelFn_eq
    {W1 Q B2 R4 J X L x0 : ℕ}
    (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (hB2 : 1 ≤ B2) (hJ : 1 ≤ J)
    (hW3X : Q * W1 ∣ X) (hW3L : Q * W1 ∣ L) (hW3x0 : Q * W1 ∣ x0)
    (hx0X : x0 ≤ X) (hIlen : I_vals.length = 2 * Q * J) :
    stage4ChannelFn ((((W1, Q), (B2, R4)), ((J, X), (L, x0))), I_vals) =
      stage4FoldChannel W1 Q B2 R4 J X L x0 I_vals := by
  set W3 := Q * W1
  have hW3 : 1 ≤ W3 := Nat.mul_pos hQ hW1
  set numW3 := L / W3
  set cap := (J + 1) * B2 + 1
  set rawShift := (X - x0) / W3
  set shiftW3 := if decide (cap < rawShift) then cap else rawShift
  have hL_divW1 : L / W1 = numW3 * Q := by
    rcases hW3L with ⟨kl, hkl⟩
    have h1 : numW3 = kl := by dsimp only [numW3]; rw [hkl, Nat.mul_div_cancel_left kl hW3]
    have h2 : L = W1 * (kl * Q) := by rw [hkl]; dsimp only [W3]; ring
    rw [h1, h2, Nat.mul_div_cancel_left _ hW1]
  have hX_divW1 : X / W1 = (X / W3) * Q := by
    rcases hW3X with ⟨kx, hkx⟩
    have h1 : X / W3 = kx := by rw [hkx, Nat.mul_div_cancel_left kx hW3]
    have h2 : X = W1 * (kx * Q) := by rw [hkx]; dsimp only [W3]; ring
    rw [h1, h2, Nat.mul_div_cancel_left _ hW1]
  have hrawShift_eq : rawShift = X / W3 - x0 / W3 := by
    rcases hW3X with ⟨kx, hkx⟩
    rcases hW3x0 with ⟨kx0, hkx0⟩
    have hle : kx0 ≤ kx := by nlinarith only [hx0X, hkx, hkx0, hW3]
    have hsub : X - x0 = W3 * (kx - kx0) := by rw [hkx, hkx0, Nat.mul_sub]
    dsimp only [rawShift]
    rw [hsub, hkx, hkx0, Nat.mul_div_cancel_left _ hW3, Nat.mul_div_cancel_left _ hW3,
      Nat.mul_div_cancel_left _ hW3]
  have hrawShift_add : x0 / W3 + rawShift = X / W3 := by
    rcases hW3X with ⟨kx, hkx⟩; rcases hW3x0 with ⟨kx0, hkx0⟩
    have hle : kx0 ≤ kx := by nlinarith only [hx0X, hkx, hkx0, hW3]
    rw [hrawShift_eq, hkx, hkx0, Nat.mul_div_cancel_left _ hW3, Nat.mul_div_cancel_left _ hW3]; omega
  unfold stage4ChannelFn stage4ChanBuildCtxFn
  dsimp only
  change (if decide (numW3 = 0) then [] else
      matTransposeD false Q numW3
        (listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p))
          ((R4, (B2, B2 + B2)), (shiftW3, numW3))
          ((((chunkExactFast (Q + Q) J I_vals).drop 0).take Q).zip
            (((chunkExactFast (Q + Q) J I_vals).drop Q).take Q))).flatten) =
    stage4FoldChannel W1 Q B2 R4 J X L x0 I_vals
  by_cases hnum0 : numW3 = 0
  · simp only [hnum0, decide_true, ↓reduceIte]
    unfold stage4FoldChannel
    rw [hL_divW1, hnum0, zero_mul]; rfl
  · simp only [hnum0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnum_pos : 1 ≤ numW3 := Nat.pos_of_ne_zero hnum0
    have h2Q : Q + Q = 2 * Q := by ring
    set rows := chunkExactFast (Q + Q) J I_vals
    have hrows_eq : rows = chunkExact (2 * Q) J I_vals := by
      dsimp only [rows]; rw [h2Q, chunkExactFast_eq_chunkExact I_vals hIlen]
    have hrows_len : rows.length = 2 * Q := by rw [hrows_eq, chunkExact_length]
    set rows0 := (rows.drop 0).take Q
    set rows1 := (rows.drop Q).take Q
    have hrows0_len : rows0.length = Q := by simp [rows0, hrows_len]; omega
    have hrows1_len : rows1.length = Q := by simp [rows1, hrows_len]; omega
    have hzip_len : (rows0.zip rows1).length = Q := by simp [hrows0_len, hrows1_len]
    set rctx : Stage4RowCtx := ((R4, (B2, B2 + B2)), (shiftW3, numW3))
    set outRows := listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p))
      rctx (rows0.zip rows1)
    have houtRows_eq : outRows = (rows0.zip rows1).map (fun pair => stage4PairRowFn (rctx, pair)) :=
      listScanMap_constState_eq (g := fun c x => stage4PairRowFn (c, x)) rctx (rows0.zip rows1)
    have houtRows_len : outRows.length = Q := by rw [houtRows_eq, List.length_map, hzip_len]
    have houtRow_len : ∀ row ∈ outRows, row.length = numW3 := by
      intro row hrow; rw [houtRows_eq] at hrow
      rcases List.mem_map.mp hrow with ⟨pair, _, rfl⟩
      dsimp only [stage4PairRowFn, rctx]
      rw [xorBoolLists_length, stage4ClipPad_length, stage4ClipPad_length, min_self]
    have hflat_len : outRows.flatten.length = Q * numW3 := by
      have hgen : ∀ l : List (List Bool), (∀ r ∈ l, r.length = numW3) → l.flatten.length = l.length * numW3 := fun l => by
        induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro h; simp only [List.flatten_cons, List.length_append, List.length_cons]
          rw [h hd List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]; ring
      rw [hgen outRows houtRow_len, houtRows_len]
    have hflat_getD : ∀ r' < Q, ∀ b3 < numW3,
        outRows.flatten.getD (r' * numW3 + b3) false = (outRows.getD r' []).getD b3 false := by
      have hgen : ∀ (l : List (List Bool)), (∀ r ∈ l, r.length = numW3) →
          ∀ r' < l.length, ∀ b3 < numW3, l.flatten.getD (r' * numW3 + b3) false = (l.getD r' []).getD b3 false := by
        intro l
        induction l with
        | nil => intro _ r' hr'; cases hr'
        | cons hd tl ih =>
          intro hlen r' hr' b3 hb3
          have hhd : hd.length = numW3 := hlen hd List.mem_cons_self
          cases r' with
          | zero =>
            simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : b3 < hd.length)]
          | succ r'' =>
            simp only [List.flatten_cons, List.getD_cons_succ]
            have hge : hd.length ≤ (r'' + 1) * numW3 + b3 := by rw [hhd]; nlinarith only [hnum_pos]
            have hsub : (r'' + 1) * numW3 + b3 - hd.length = r'' * numW3 + b3 := by
              have hadd : (r'' + 1) * numW3 + b3 = r'' * numW3 + b3 + numW3 := by ring
              rw [hhd]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub, ← List.getD_eq_getElem?_getD]
            exact ih (fun r hr => hlen r (List.mem_cons_of_mem _ hr)) r'' (by simp at hr'; omega) b3 hb3
      intro r' hr' b3 hb3
      exact hgen outRows houtRow_len r' (by omega) b3 hb3
    -- Compare lengths and each element `i < numW3 * Q = L / W1`!
    apply List.ext_getElem
    · rw [matTransposeD_length]; unfold stage4FoldChannel; rw [List.length_map, List.length_range, hL_divW1]
    · intro i hiL hiR
      have hi_lt : i < numW3 * Q := by rw [matTransposeD_length] at hiL; exact hiL
      set b3 := i / Q
      set r' := i % Q
      have hb3 : b3 < numW3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi_lt)
      have hr' : r' < Q := Nat.mod_lt i hQ
      have hi_eq : b3 * Q + r' = i := by rw [mul_comm]; exact Nat.div_add_mod i Q
      have hLHS_i : (matTransposeD false Q numW3 outRows.flatten)[i]'hiL =
          (outRows.getD r' []).getD b3 false := by
        have h1 : (matTransposeD false Q numW3 outRows.flatten)[i]'hiL =
            (matTransposeD false Q numW3 outRows.flatten).getD (b3 * Q + r') false := by
          rw [hi_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
        rw [h1, matTransposeD_getD false Q numW3 outRows.flatten hb3 hr', hflat_getD r' hr' b3 hb3]
      rw [hLHS_i]
      -- Extract `row0 = rows.getD r' []` and `row1 = rows.getD (Q + r') []`
      have hr0_eq : rows0.getD r' [] = (I_vals.drop (r' * J)).take J := by
        simp only [rows0, List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr']
        rw [hrows_eq]; unfold chunkExact
        rw [List.getElem?_map, List.getElem?_range (by omega : r' < 2 * Q)]; rfl
      have hr1_eq : rows1.getD r' [] = (I_vals.drop ((r' + Q) * J)).take J := by
        simp only [rows1, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr', List.getElem?_drop]
        rw [hrows_eq]; unfold chunkExact
        rw [List.getElem?_map, List.getElem?_range (by omega : Q + r' < 2 * Q), add_comm Q r']; rfl
      have hr0_len : (rows0.getD r' []).length = J := by
        rw [hr0_eq, List.length_take, List.length_drop, hIlen]
        have : (r' + 1) * J ≤ 2 * Q * J := Nat.mul_le_mul_right J (by omega)
        have : (r' + 1) * J = r' * J + J := by ring
        omega
      have hr1_len : (rows1.getD r' []).length = J := by
        rw [hr1_eq, List.length_take, List.length_drop, hIlen]
        have : (r' + Q + 1) * J ≤ 2 * Q * J := Nat.mul_le_mul_right J (by omega)
        have : (r' + Q + 1) * J = (r' + Q) * J + J := by ring
        omega
      have hr0_getD : ∀ k < J, (rows0.getD r' []).getD k 0 = I_vals.getD (r' * J + k) 0 := by
        intro k hk
        rw [hr0_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop,
          ← List.getD_eq_getElem?_getD]
      have hr1_getD : ∀ k < J, (rows1.getD r' []).getD k 0 = I_vals.getD ((r' + Q) * J + k) 0 := by
        intro k hk
        rw [hr1_eq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop,
          ← List.getD_eq_getElem?_getD]
      have hout_r' : outRows.getD r' [] = stage4PairRowFn (rctx, (rows0.getD r' [], rows1.getD r' [])) := by
        rw [houtRows_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
        have hzip_r' : (rows0.zip rows1)[r']? = some (rows0.getD r' [], rows1.getD r' []) := by
          rw [List.getElem?_zip_eq_some]
          exact ⟨by simp [List.getD_eq_getElem?_getD, hrows0_len, hr'],
                 by simp [List.getD_eq_getElem?_getD, hrows1_len, hr']⟩
        rw [hzip_r']; rfl
      rw [hout_r']
      -- Evaluate `stage4PairRowFn` at `b3`
      unfold stage4PairRowFn
      have hxor_b3 : (xorBoolLists (stage4ClipPadFn (rctx.2, stage4FoldRawFn (rctx.1, rows0.getD r' [])),
          stage4ClipPadFn (rctx.2, false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])))).getD b3 false =
          xor ((stage4FoldRawFn (rctx.1, rows0.getD r' [])).getD (shiftW3 + b3) false)
              ((false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])).getD (shiftW3 + b3) false) := by
        rw [xorBoolLists_getD _ _ b3 (by rw [stage4ClipPad_length]; exact hb3) (by rw [stage4ClipPad_length]; exact hb3),
          stage4ClipPad_getD shiftW3 numW3 _ b3 hb3, stage4ClipPad_getD shiftW3 numW3 _ b3 hb3]
      rw [hxor_b3]
      -- Unclamping: `shiftW3` vs `rawShift` agree on both `foldRaw` (length `(J+1)*B2`) and `false :: foldRaw` (length `(J+1)*B2+1`)!
      have hunclamp0 : (stage4FoldRawFn (rctx.1, rows0.getD r' [])).getD (shiftW3 + b3) false =
          (stage4FoldRawFn (rctx.1, rows0.getD r' [])).getD (rawShift + b3) false := by
        dsimp only [shiftW3]
        split_ifs with hcap
        · have hlt : (J + 1) * B2 + 1 < rawShift := of_decide_eq_true hcap
          have hlen0 : (stage4FoldRawFn (rctx.1, rows0.getD r' [])).length = (J + 1) * B2 := by
            rw [stage4FoldRaw_length, hr0_len]
          have hge1 : (stage4FoldRawFn (rctx.1, rows0.getD r' [])).length ≤ cap + b3 := by
            rw [hlen0]; dsimp only [cap]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
          have hge2 : (stage4FoldRawFn (rctx.1, rows0.getD r' [])).length ≤ rawShift + b3 := by
            rw [hlen0]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none hge2]
        · rfl
      have hunclamp1 : (false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])).getD (shiftW3 + b3) false =
          (false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])).getD (rawShift + b3) false := by
        dsimp only [shiftW3]
        split_ifs with hcap
        · have hlt : (J + 1) * B2 + 1 < rawShift := of_decide_eq_true hcap
          have hlen1 : (false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])).length = (J + 1) * B2 + 1 := by
            rw [List.length_cons, stage4FoldRaw_length, hr1_len]
          have hge1 : (false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])).length ≤ cap + b3 := by
            rw [hlen1]; dsimp only [cap]; exact Nat.le_add_right _ _
          have hge2 : (false :: stage4FoldRawFn (rctx.1, rows1.getD r' [])).length ≤ rawShift + b3 := by
            rw [hlen1]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none hge2]
        · rfl
      rw [hunclamp0, hunclamp1]
      -- Evaluate RHS `(stage4FoldChannel ...)[i]`
      have hRHS_i : (stage4FoldChannel W1 Q B2 R4 J X L x0 I_vals)[i]'hiR =
          let blk3 := X / W3 + b3
          (Finset.range (2 * Q)).fold xor false fun r =>
            if r % Q = r' then
              (Finset.range J).fold xor false fun k =>
                let par := (carryDetectFn (R4, (2 * B2, (I_vals.getD (r * J + k) 0, 0)))).2
                (Finset.range (2 * B2)).fold xor false fun j =>
                  if x0 / W3 + k * B2 + j + r / Q = blk3 then par.getD j false else false
            else false := by
        unfold stage4FoldChannel
        simp only [List.getElem_map, List.getElem_range]
        have hblk : X / W1 + i = (X / W3 + b3) * Q + r' := by rw [hX_divW1, ← hi_eq]; ring
        have hdiv : (X / W1 + i) / Q = X / W3 + b3 := by
          rw [hblk, add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hr', zero_add]
        have hmod : (X / W1 + i) % Q = r' := by
          rw [hblk, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr']
        dsimp only [W3]; rw [hdiv, hmod]
      rw [hRHS_i]
      -- Collapse outer `Finset.range (2 * Q)` fold into the 2 matching residues `r = r'` and `r = r' + Q`!
      have hcomm : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
      have hassoc : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩
      have hsplit2Q : ∀ (f : ℕ → Bool),
          (Finset.range (2 * Q)).fold xor false (fun r => if r % Q = r' then f r else false) =
            xor (f r') (f (r' + Q)) := by
        intro f
        have hfc : ∀ (s : Finset ℕ) (g1 g2 : ℕ → Bool), (∀ x ∈ s, g1 x = g2 x) →
            s.fold xor false g1 = s.fold xor false g2 := by
          intro s g1 g2 hfg; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self ..), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
        have htwo : ∀ n : ℕ,
            (Finset.range n).fold xor false (fun r => if r = r' then f r' else if r = r' + Q then f (r' + Q) else false) =
              xor (if r' < n then f r' else false) (if r' + Q < n then f (r' + Q) else false) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, ih]
            by_cases h1 : n = r'
            · rw [h1]
              have hlt1 : ¬ r' + Q < r' := by omega
              have hlt2 : ¬ r' + Q < r' + 1 := by omega
              simp [hlt1, hlt2]
            · by_cases h2 : n = r' + Q
              · rw [h2]
                simp only [show r' + Q ≠ r' by omega, ↓reduceIte, show r' < r' + Q by omega,
                  show r' < r' + Q + 1 by omega, show ¬ r' + Q < r' + Q by omega,
                  show r' + Q < r' + Q + 1 by omega, Bool.xor_false]
                exact Bool.xor_comm _ _
              · have hi1 : (r' < n + 1) ↔ r' < n := by omega
                have hi2 : (r' + Q < n + 1) ↔ r' + Q < n := by omega
                simp [h1, h2, hi1, hi2]
        have hcongr : ∀ r ∈ Finset.range (2 * Q),
            (if r % Q = r' then f r else false) =
            (if r = r' then f r' else if r = r' + Q then f (r' + Q) else false) := by
          intro r hr
          have hr_lt : r < 2 * Q := Finset.mem_range.mp hr
          by_cases h1 : r = r'
          · rw [h1, Nat.mod_eq_of_lt hr']; simp
          · by_cases h2 : r = r' + Q
            · rw [h2]; simp only [Nat.add_mod_right, Nat.mod_eq_of_lt hr', ↓reduceIte, show r' + Q ≠ r' by omega]
            · have hne : r % Q ≠ r' := by
                intro heq
                have hdiv : r / Q = 0 ∨ r / Q = 1 := by
                  have hlt2 : r / Q < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr_lt)
                  generalize r / Q = q at hlt2; omega
                have hdm := Nat.div_add_mod r Q
                rcases hdiv with hd0 | hd1
                · exact h1 (by rw [← hdm, hd0, mul_zero, zero_add, heq])
                · exact h2 (by rw [← hdm, hd1, mul_one, heq, add_comm])
              simp [h1, h2, hne]
        rw [hfc _ _ _ hcongr, htwo (2 * Q)]
        simp only [show r' < 2 * Q by omega, show r' + Q < 2 * Q by omega, ↓reduceIte]
      rw [hsplit2Q]
      -- Match each of the two halves!
      have hfc : ∀ (s : Finset ℕ) (g1 g2 : ℕ → Bool), (∀ x ∈ s, g1 x = g2 x) →
          s.fold xor false g1 = s.fold xor false g2 := by
        intro s g1 g2 hfg; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self ..), ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
      congr 1
      · -- Half 0 (`r = r'`, `r' / Q = 0`)
        dsimp only [rctx]
        rw [stage4FoldRaw_getD_eq hB2 (rows0.getD r' []) (rawShift + b3), hr0_len]
        refine hfc _ _ _ fun k hk => hfc _ _ _ fun j _ => ?_
        rw [hr0_getD k (Finset.mem_range.mp hk), Nat.div_eq_of_lt hr', add_zero]
        have hadd := hrawShift_add
        have hiff : (k * B2 + j = rawShift + b3) ↔ (x0 / W3 + k * B2 + j = X / W3 + b3) := by omega
        by_cases hc : k * B2 + j = rawShift + b3
        · simp only [hc, hiff.mp hc, ↓reduceIte]
        · simp only [hc, mt hiff.mpr hc, ↓reduceIte]
      · -- Half 1 (`r = r' + Q`, `(r' + Q) / Q = 1`)
        have hdiv1 : (r' + Q) / Q = 1 := by
          rw [Nat.add_div_right _ hQ, Nat.div_eq_of_lt hr']
        rw [hdiv1]
        cases hsb : rawShift + b3 with
        | zero =>
          simp only [List.getD_cons_zero]
          have hfc0 : ∀ (s : Finset ℕ) (f : ℕ → Bool), (∀ x ∈ s, f x = false) → s.fold xor false f = false := by
            intro s f hf; classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.fold_insert ha, hf a (Finset.mem_insert_self ..), ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]; rfl
          symm
          exact hfc0 _ _ fun k _ => hfc0 _ _ fun j _ => by
            have hadd := hrawShift_add
            have : x0 / W3 + k * B2 + j + 1 ≠ X / W3 + b3 := by omega
            simp [this]
        | succ m =>
          simp only [List.getD_cons_succ]
          dsimp only [rctx]
          rw [stage4FoldRaw_getD_eq hB2 (rows1.getD r' []) m, hr1_len]
          refine hfc _ _ _ fun k hk => hfc _ _ _ fun j _ => ?_
          rw [hr1_getD k (Finset.mem_range.mp hk)]
          have hadd := hrawShift_add
          have hiff : (k * B2 + j = m) ↔ (x0 / W3 + k * B2 + j + 1 = X / W3 + b3) := by omega
          by_cases hc : k * B2 + j = m
          · simp only [hc, hiff.mp hc, ↓reduceIte]
          · simp only [hc, mt hiff.mpr hc, ↓reduceIte]

/-! ## Section 3: `TM2Spec` Implementation & Complexity Bounds for Stage 4 Channel -/

private lemma isLinM_comp' {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec eb ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.comp M1 M2) := by
  have h := hasTSOOn_comp (fun _ _ => trivial) h1 h2
  rcases h1 with ⟨C1, hC1⟩
  refine hasTSOOn_mono (4 * C1 + 10) (fun _ _ => trivial) ?_ ?_ ?_ h <;>
  · intro x _; have h0 := (hC1 x trivial).2.2; dsimp only at h0 ⊢
    have hm : (4 * C1 + 10) * ((ea x).length + 1) = 4 * (C1 * ((ea x).length + 1)) + 10 * ((ea x).length + 1) := by ring
    omega

private lemma isLinM_pair' {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec ea ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.pair M1 M2) := by
  have h := hasTSOOn_pair h1 h2
  refine hasTSOOn_mono 8 (fun _ _ => trivial) ?_ ?_ ?_ h <;> (intro x _; omega)

private lemma isLinM_const' {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    IsLinM (TM2Spec.const ea eb c) := by
  refine ⟨12 * ((eb c).length + 1), fun x _ => ?_⟩
  dsimp only
  rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]
  have h1 : 1 ≤ (ea x).length + 1 := Nat.succ_pos _
  have h2 : (eb c).length + 1 ≤ ((eb c).length + 1) * ((ea x).length + 1) := Nat.le_mul_of_pos_right _ h1
  have h3 : (ea x).length + 1 ≤ ((eb c).length + 1) * ((ea x).length + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨by nlinarith only [h2, h3], by nlinarith only [h2, h3], by nlinarith only [h2]⟩

private lemma hasTSOOn_weaken' {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {P P' : α → Prop} {T S O : α → ℕ} {M : TM2Spec ea eb f}
    (hP : ∀ x, P' x → P x) (hM : HasTSOOn P T S O M) : HasTSOOn P' T S O M := by
  rcases hM with ⟨C, hC⟩; exact ⟨C, fun x hx => hC x (hP x hx)⟩

/-- `TM2Spec` for `stage4FoldStepFn`: one step of the rolling `B₂`-bit overlap buffer. -/
private noncomputable def tmStage4FoldStep :
    TM2Spec (pairBitEnc stage4FoldStEnc natEnc) (pairBitEnc stage4FoldStEnc (listBitEnc boolBitEnc))
      stage4FoldStepFn :=
  let mSt := TM2Spec.fst stage4FoldStEnc natEnc
  let mI := TM2Spec.snd stage4FoldStEnc natEnc
  let mFctx := TM2Spec.comp mSt (TM2Spec.fst stage4FoldCtxEnc (listBitEnc boolBitEnc))
  let mBuf := TM2Spec.comp mSt (TM2Spec.snd stage4FoldCtxEnc (listBitEnc boolBitEnc))
  let mR4 := TM2Spec.comp mFctx (TM2Spec.fst natEnc nat2Enc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mFctx (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mTwoB2 := TM2Spec.comp (TM2Spec.comp mFctx (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mZero := TM2Spec.const (pairBitEnc stage4FoldStEnc natEnc) natEnc 0
  let mCDIn := TM2Spec.pair mR4 (TM2Spec.pair mTwoB2 (TM2Spec.pair mI mZero))
  let mPar := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCDIn tmCarryDetect) (TM2Spec.snd boolBitEnc _root_.id))
    tmRawBoolsToListBool
  let mLo := TM2Spec.comp (TM2Spec.pair mZero (TM2Spec.pair mB2 mPar)) (tmListSlice boolBitEnc)
  let mHi := TM2Spec.comp (TM2Spec.pair mB2 (TM2Spec.pair mB2 mPar)) (tmListSlice boolBitEnc)
  let mOut := TM2Spec.comp (TM2Spec.pair mBuf mLo) tmXorBoolLists
  TM2Spec.pair (TM2Spec.pair mFctx mHi) mOut

private lemma hasTSO_tmStage4FoldStep :
    HasTSO
      (fun q : Stage4FoldSt × ℕ =>
        q.1.1.2.2 * (q.1.1.1 + 1) + q.1.1.1 + q.1.1.2.1 + q.1.1.2.2 +
          (pairBitEnc stage4FoldStEnc natEnc q).length + 1)
      (fun q : Stage4FoldSt × ℕ =>
        q.1.1.1 + q.1.1.2.1 + q.1.1.2.2 + (pairBitEnc stage4FoldStEnc natEnc q).length + 1)
      (fun q : Stage4FoldSt × ℕ =>
        q.1.1.2.1 + (pairBitEnc stage4FoldStEnc natEnc q).length + 1)
      tmStage4FoldStep := by
  have hSt := hasTSO_fst stage4FoldStEnc natEnc
  have hI := hasTSO_snd stage4FoldStEnc natEnc
  have hFctx := isLinM_comp' hSt (hasTSO_fst stage4FoldCtxEnc (listBitEnc boolBitEnc))
  have hBuf := isLinM_comp' hSt (hasTSO_snd stage4FoldCtxEnc (listBitEnc boolBitEnc))
  have hR4 := isLinM_comp' hFctx (hasTSO_fst natEnc nat2Enc)
  have hB2 := isLinM_comp' (isLinM_comp' hFctx (hasTSO_snd natEnc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hTwoB2 := isLinM_comp' (isLinM_comp' hFctx (hasTSO_snd natEnc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hZero := isLinM_const' (pairBitEnc stage4FoldStEnc natEnc) natEnc 0
  have hCDIn := isLinM_pair' hR4 (isLinM_pair' hTwoB2 (isLinM_pair' hI hZero))
  have hCD : HasTSO
      (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.1 * (p.1 + 1) + p.1 + p.2.1 + (carryDetectInEnc p).length + 1)
      (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.1 + p.2.1 + (carryDetectInEnc p).length + 1)
      (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.1 + 1)
      tmCarryDetect := by
    refine ⟨200, fun p _ => ?_⟩
    rcases p with ⟨R4, L, I, E⟩; dsimp only
    have ht := tmCarryDetect_timeOf_le R4 L I E
    have hs := tmCarryDetect_spaceOf_le R4 L I E
    have hin : (carryDetectInEnc (R4, (L, (I, E)))).length =
        2 * (natEnc R4).length + 2 * (natEnc L).length + 2 * (natEnc I).length + (natEnc E).length + 6 := by
      simp only [carryDetectInEnc, nat2Enc, pairBitEnc_length]; omega
    have hout : (carryDetectOutEnc (carryDetectFn (R4, (L, (I, E))))).length = L + 4 := by
      simp only [carryDetectOutEnc, carryDetectFn, pairBitEnc_length, boolBitEnc, List.length_singleton,
        _root_.id, carryParities, List.length_map, List.length_range]; omega
    have hmul : 60 * L * (R4 + 1) = 60 * (L * (R4 + 1)) := by ring
    exact ⟨by linarith only [ht, hin, hmul], by linarith only [hs, hin, hout], by omega⟩
  have hPar0 := hasTSOOn_comp (fun _ _ => trivial) hCDIn hCD
  have hPar1 := hasTSOOn_comp (fun _ _ => trivial) hPar0 (hasTSO_snd boolBitEnc _root_.id)
  have hPar := hasTSOOn_comp (fun _ _ => trivial) hPar1 isLinM_tmRawBoolsToListBool
  have hSlice : HasTSO
      (fun p : ℕ × (ℕ × List Bool) => p.1 + p.2.1 + (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) p).length + 1)
      (fun p : ℕ × (ℕ × List Bool) => p.1 + p.2.1 + (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) p).length + 1)
      (fun p : ℕ × (ℕ × List Bool) => p.2.1 + 1)
      (tmListSlice boolBitEnc) := by
    refine ⟨100, fun p _ => ?_⟩
    dsimp only
    have ht := tmListSlice_timeOf_le boolBitEnc p
    have hs := tmListSlice_spaceOf_le boolBitEnc p
    have hin : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc)) p).length =
        2 * (natEnc p.1).length + (2 * (natEnc p.2.1).length + (listBitEnc boolBitEnc p.2.2).length + 2) + 2 := by
      simp only [pairBitEnc_length]; omega
    have ho : (listBitEnc boolBitEnc ((p.2.2.drop p.1).take p.2.1)).length ≤ 4 * p.2.1 := by
      rw [listBitEnc_boolBitEnc_length]; simp
    exact ⟨by omega, by omega, by omega⟩
  have hLo := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hZero (hasTSOOn_pair hB2 hPar)) hSlice
  have hHi := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hB2 (hasTSOOn_pair hB2 hPar)) hSlice
  have hOut := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hBuf hLo) isLinM_tmXorBoolLists
  have hAll := hasTSOOn_pair (hasTSOOn_pair hFctx hHi) hOut
  unfold tmStage4FoldStep
  refine hasTSOOn_mono 2000 (fun _ _ => trivial) ?_ ?_ ?_ hAll
  · intro q _; dsimp only [_root_.id]
    have hcdl : (carryDetectInEnc (q.1.1.1, q.1.1.2.2, q.2, 0)).length ≤
        8 * (pairBitEnc stage4FoldStEnc natEnc q).length + 20 := by
      simp only [carryDetectInEnc, stage4FoldStEnc, stage4FoldCtxEnc, nat2Enc, pairBitEnc_length, natEnc_zero, List.length_nil]; omega
    have hpar_len : (listBitEnc boolBitEnc (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2).length = 4 * q.1.1.2.2 := by
      rw [listBitEnc_boolBitEnc_length]; simp [carryDetectFn, carryParities]
    have hlo_len : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
        (0, q.1.1.2.1, (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2)).length ≤
        4 * q.1.1.2.2 + 4 * (pairBitEnc stage4FoldStEnc natEnc q).length + 20 := by
      simp only [pairBitEnc_length, stage4FoldStEnc, stage4FoldCtxEnc, nat2Enc, hpar_len, natEnc_zero, List.length_nil]; omega
    have hhi_len : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
        (q.1.1.2.1, q.1.1.2.1, (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2)).length ≤
        4 * q.1.1.2.2 + 4 * (pairBitEnc stage4FoldStEnc natEnc q).length + 20 := by
      simp only [pairBitEnc_length, stage4FoldStEnc, stage4FoldCtxEnc, nat2Enc, hpar_len]; omega
    have hbuf_len : (listBitEnc boolBitEnc q.1.2).length ≤ (pairBitEnc stage4FoldStEnc natEnc q).length := by
      simp only [stage4FoldStEnc, pairBitEnc_length]; omega
    have hlo_out : (listBitEnc boolBitEnc (((carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.drop 0).take q.1.1.2.1)).length ≤
        4 * q.1.1.2.1 := by rw [listBitEnc_boolBitEnc_length]; simp
    have hxp_len : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)
        (q.1.2, ((carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.drop 0).take q.1.1.2.1)).length ≤
        4 * q.1.1.2.1 + 2 * (pairBitEnc stage4FoldStEnc natEnc q).length + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hcd_out : (pairBitEnc boolBitEnc _root_.id (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0))).length = q.1.1.2.2 + 4 := by
      simp only [carryDetectFn, pairBitEnc_length, boolBitEnc, List.length_singleton,
        _root_.id, carryParities, List.length_map, List.length_range]; omega
    have hraw_len : (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.length = q.1.1.2.2 := by
      simp [carryDetectFn, carryParities]
    omega
  · intro q _; dsimp only [_root_.id]
    have hcdl : (carryDetectInEnc (q.1.1.1, q.1.1.2.2, q.2, 0)).length ≤
        8 * (pairBitEnc stage4FoldStEnc natEnc q).length + 20 := by
      simp only [carryDetectInEnc, stage4FoldStEnc, stage4FoldCtxEnc, nat2Enc, pairBitEnc_length, natEnc_zero, List.length_nil]; omega
    have hpar_len : (listBitEnc boolBitEnc (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2).length = 4 * q.1.1.2.2 := by
      rw [listBitEnc_boolBitEnc_length]; simp [carryDetectFn, carryParities]
    have hlo_len : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
        (0, q.1.1.2.1, (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2)).length ≤
        4 * q.1.1.2.2 + 4 * (pairBitEnc stage4FoldStEnc natEnc q).length + 20 := by
      simp only [pairBitEnc_length, stage4FoldStEnc, stage4FoldCtxEnc, nat2Enc, hpar_len, natEnc_zero, List.length_nil]; omega
    have hhi_len : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc boolBitEnc))
        (q.1.1.2.1, q.1.1.2.1, (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2)).length ≤
        4 * q.1.1.2.2 + 4 * (pairBitEnc stage4FoldStEnc natEnc q).length + 20 := by
      simp only [pairBitEnc_length, stage4FoldStEnc, stage4FoldCtxEnc, nat2Enc, hpar_len]; omega
    have hbuf_len : (listBitEnc boolBitEnc q.1.2).length ≤ (pairBitEnc stage4FoldStEnc natEnc q).length := by
      simp only [stage4FoldStEnc, pairBitEnc_length]; omega
    have hlo_out : (listBitEnc boolBitEnc (((carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.drop 0).take q.1.1.2.1)).length ≤
        4 * q.1.1.2.1 := by rw [listBitEnc_boolBitEnc_length]; simp
    have hxp_len : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)
        (q.1.2, ((carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.drop 0).take q.1.1.2.1)).length ≤
        4 * q.1.1.2.1 + 2 * (pairBitEnc stage4FoldStEnc natEnc q).length + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hcd_out : (pairBitEnc boolBitEnc _root_.id (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0))).length = q.1.1.2.2 + 4 := by
      simp only [carryDetectFn, pairBitEnc_length, boolBitEnc, List.length_singleton,
        _root_.id, carryParities, List.length_map, List.length_range]; omega
    have hraw_len : (carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.length = q.1.1.2.2 := by
      simp [carryDetectFn, carryParities]
    omega
  · intro q _; dsimp only [_root_.id]
    have hlo_out : (listBitEnc boolBitEnc (((carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.drop 0).take q.1.1.2.1)).length ≤
        4 * q.1.1.2.1 := by rw [listBitEnc_boolBitEnc_length]; simp
    have hbuf_len : (listBitEnc boolBitEnc q.1.2).length ≤ (pairBitEnc stage4FoldStEnc natEnc q).length := by
      simp only [stage4FoldStEnc, pairBitEnc_length]; omega
    have hxp_len : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)
        (q.1.2, ((carryDetectFn (q.1.1.1, q.1.1.2.2, q.2, 0)).2.drop 0).take q.1.1.2.1)).length ≤
        4 * q.1.1.2.1 + 2 * (pairBitEnc stage4FoldStEnc natEnc q).length + 2 := by
      rw [pairBitEnc_length]; dsimp only; omega
    omega

attribute [irreducible] tmStage4FoldStep

private lemma stage4FoldRawFn_eq_comp (q : Stage4FoldCtx × List ℕ) :
    (listScanMap stage4FoldStepFn (q.1, List.replicate q.1.2.1 false) (q.2 ++ [0])).flatten =
      stage4FoldRawFn q := rfl

/-- `TM2Spec` for `stage4FoldRawFn`: rolling `B₂`-bit overlap fold of one row (appending `[0]` to flush). -/
private noncomputable def tmStage4FoldRaw :
    TM2Spec (pairBitEnc stage4FoldCtxEnc (listBitEnc natEnc)) (listBitEnc boolBitEnc) stage4FoldRawFn :=
  let mFctx := TM2Spec.fst stage4FoldCtxEnc (listBitEnc natEnc)
  let mRow := TM2Spec.snd stage4FoldCtxEnc (listBitEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mFctx (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mInitBuf := TM2Spec.comp mB2 tmReplicateFalse
  let mInitSt := TM2Spec.pair mFctx mInitBuf
  let mRowZ := TM2Spec.comp (TM2Spec.pair mRow (TM2Spec.const (pairBitEnc stage4FoldCtxEnc (listBitEnc natEnc)) (listBitEnc natEnc) [0]))
    (tmListAppend natEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mRowZ)
    (tmListScanMap stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep)
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten boolBitEnc)) stage4FoldRawFn_eq_comp

private lemma tmStage4FoldRaw_bounds :
    ∃ C : ℕ, ∀ (R4 B2 J W : ℕ) (row : List ℕ),
      1 ≤ B2 → 1 ≤ J → 1 ≤ W →
      row.length = J →
      (natEnc R4).length ≤ W → (natEnc B2).length ≤ W →
      (∀ x ∈ row, (natEnc x).length ≤ W) →
      let q : Stage4FoldCtx × List ℕ := ((R4, (B2, B2 + B2)), row)
      tmStage4FoldRaw.timeOf q ≤
        C * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1)) ∧
      tmStage4FoldRaw.spaceOf q ≤ C * (J * B2 + J * W + R4) ∧
      (stage4FoldRawFn q).length = (J + 1) * B2 := by
  rcases hasTSO_tmStage4FoldStep with ⟨Cs, hCs⟩
  rcases hasTSO_tmReplicateFalse with ⟨Crep, hCrep⟩
  rcases hasTSO_tmListAppend natEnc with ⟨Capp, hCapp⟩
  rcases hasTSO_tmListFlatten boolBitEnc with ⟨Cfl, hCfl⟩
  set Cbase := Cs + Crep + Capp + Cfl + 1
  refine ⟨10 ^ 6 * Cbase, fun R4 B2 J W row hB2 hJ hW hrowLen hR4L hB2L hrowEl => ?_⟩
  dsimp only
  set fctx : Stage4FoldCtx := (R4, (B2, B2 + B2))
  set q : Stage4FoldCtx × List ℕ := (fctx, row)
  set BT := J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1)
  set BS := J * B2 + J * W + R4
  have h1_Cbase : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hJB2_pos : 1 ≤ J * B2 := Nat.mul_pos hJ hB2
  have hJW_pos : 1 ≤ J * W := Nat.mul_pos hJ hW
  have hW_JW : W ≤ J * W := Nat.le_mul_of_pos_left W hJ
  have hB2_JB2 : B2 ≤ J * B2 := Nat.le_mul_of_pos_left B2 hJ
  have hJB2_BT : J * B2 ≤ BT := by
    dsimp only [BT]
    have h1 : J * B2 ≤ J * (B2 * (R4 + 1) + R4 + W) :=
      Nat.mul_le_mul_left J (by have : B2 ≤ B2 * (R4 + 1) := Nat.le_mul_of_pos_right B2 (Nat.succ_pos R4); omega)
    omega
  have hJW_BT : J * W ≤ BT := le_trans (Nat.mul_le_mul_left J (by omega)) (Nat.le_add_right _ _)
  have hJR4_BT : J * R4 ≤ BT := le_trans (Nat.mul_le_mul_left J (by omega)) (Nat.le_add_right _ _)
  have hR4_BT : R4 ≤ BT := le_trans (Nat.le_mul_of_pos_left R4 hJ) hJR4_BT
  have hJB2_BS : J * B2 ≤ BS := by dsimp only [BS]; omega
  have hJW_BS : J * W ≤ BS := by dsimp only [BS]; omega
  have hR4_BS : R4 ≤ BS := by dsimp only [BS]; omega
  have hBS_BT : BS ≤ BT := by
    have h1 : J * B2 + J * W + R4 ≤ J * (B2 * (R4 + 1) + R4 + W) := by
      have ha : B2 ≤ B2 * (R4 + 1) := Nat.le_mul_of_pos_right B2 (Nat.succ_pos R4)
      have hb : R4 ≤ J * R4 := Nat.le_mul_of_pos_left R4 hJ
      have hc : J * (B2 * (R4 + 1) + R4 + W) = J * (B2 * (R4 + 1)) + J * R4 + J * W := by ring
      have hd : J * B2 ≤ J * (B2 * (R4 + 1)) := Nat.mul_le_mul_left J ha
      omega
    dsimp only [BS, BT]; omega
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans h1_BS hBS_BT
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT h1_Cbase
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS h1_Cbase
  -- Bit lengths
  have hTwoB2L : (natEnc (B2 + B2)).length ≤ W + 1 := by
    have := natEnc_length_add_le B2 B2; omega
  have hFctxL : (stage4FoldCtxEnc fctx).length ≤ 16 * W := by
    simp only [stage4FoldCtxEnc, fctx, nat2Enc, pairBitEnc_length]; omega
  have hRowL : (listBitEnc natEnc row).length ≤ 4 * (J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W row hrowEl
    rw [hrowLen] at h1
    have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
    have h3 : J * (4 * W) = 4 * (J * W) := by ring
    omega
  have hInL : (pairBitEnc stage4FoldCtxEnc (listBitEnc natEnc) q).length ≤ 40 * (J * W) := by
    rw [pairBitEnc_length]; dsimp only [q]; linarith only [hFctxL, hRowL, hW_JW, hJW_pos]
  have hRowZL : (listBitEnc natEnc (row ++ [0])).length ≤ 6 * (J * W) := by
    rw [listBitEnc_append_len]
    have h0 : (listBitEnc natEnc [0]).length = 2 := by simp [listBitEnc, natEnc_zero, doubleBits]
    omega
  have hInitBufL : (listBitEnc boolBitEnc (List.replicate B2 false)).length = 4 * B2 := by
    rw [listBitEnc_boolBitEnc_length, List.length_replicate]
  have hInitStL : (stage4FoldStEnc (fctx, List.replicate B2 false)).length ≤ 34 * W + 4 * B2 := by
    rw [pairBitEnc_length, hInitBufL]; dsimp only; omega
  -- Scan map trace & bounds over `xs = row ++ [0]`
  have hScanTS : ∀ (xs : List ℕ) (buf : List Bool), buf.length = B2 →
      (∀ x ∈ xs, (natEnc x).length ≤ W) →
      listScanTime stage4FoldStepFn
        (fun p => 2 * tmStage4FoldStep.timeOf p +
          6 * (stage4FoldStEnc p.1).length + 8 * (natEnc p.2).length +
          18 * (stage4FoldStEnc (stage4FoldStepFn p).1).length +
          6 * (listBitEnc boolBitEnc (stage4FoldStepFn p).2).length + 52)
        (fctx, buf) xs ≤
        xs.length * (1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W)) ∧
      listScanSpace stage4FoldStepFn
        (fun p => tmStage4FoldStep.spaceOf p +
          4 * (stage4FoldStEnc p.1).length + 2 * (natEnc p.2).length +
          4 * (stage4FoldStEnc (stage4FoldStepFn p).1).length +
          2 * (listBitEnc boolBitEnc (stage4FoldStepFn p).2).length + 12)
        (fctx, buf) xs ≤
        1500 * (Cs + 1) * (B2 + R4 + W) ∧
      (listBitEnc (listBitEnc boolBitEnc) (listScanMap stage4FoldStepFn (fctx, buf) xs)).length ≤
        xs.length * (10 * B2) ∧
      (listBitEnc boolBitEnc (listScanMap stage4FoldStepFn (fctx, buf) xs).flatten).length =
        xs.length * (4 * B2) := by
    intro xs
    induction xs with
    | nil =>
      intro buf _ _
      simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons x rest ih =>
      intro buf hbuf hxsEl
      have hxL : (natEnc x).length ≤ W := hxsEl x List.mem_cons_self
      have hbufL : (listBitEnc boolBitEnc buf).length = 4 * B2 := by
        rw [listBitEnc_boolBitEnc_length, hbuf]
      have hstL : (stage4FoldStEnc (fctx, buf)).length ≤ 34 * W + 4 * B2 := by
        rw [pairBitEnc_length, hbufL]; dsimp only; omega
      have hstepInL : (pairBitEnc stage4FoldStEnc natEnc ((fctx, buf), x)).length ≤ 72 * W + 8 * B2 := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hstep := hCs ((fctx, buf), x) trivial; dsimp only [fctx] at hstep
      set parx := (carryDetectFn (R4, (B2 + B2, (x, 0)))).2
      have hparLen : parx.length = B2 + B2 := by simp [parx, carryDetectFn, carryParities]
      have hloLen : ((parx.drop 0).take B2).length = B2 := by simp [hparLen]
      have hhiLen : ((parx.drop B2).take B2).length = B2 := by simp [hparLen]
      have houtLen : (xorBoolLists (buf, (parx.drop 0).take B2)).length = B2 := by
        rw [xorBoolLists_length, hbuf, hloLen, min_self]
      have houtL : (listBitEnc boolBitEnc (xorBoolLists (buf, (parx.drop 0).take B2))).length = 4 * B2 := by
        rw [listBitEnc_boolBitEnc_length, houtLen]
      have hst2L : (stage4FoldStEnc (fctx, (parx.drop B2).take B2)).length ≤ 34 * W + 4 * B2 := by
        rw [pairBitEnc_length, listBitEnc_boolBitEnc_length, hhiLen]; dsimp only; omega
      have hrec := ih ((parx.drop B2).take B2) hhiLen
        (fun y hy => hxsEl y (List.mem_cons_of_mem x hy))
      have hstep_eq : stage4FoldStepFn ((fctx, buf), x) =
          ((fctx, (parx.drop B2).take B2), xorBoolLists (buf, (parx.drop 0).take B2)) := rfl
      have hb1 : B2 ≤ B2 * (R4 + 1) := Nat.le_mul_of_pos_right B2 (Nat.succ_pos R4)
      have hstep_t : tmStage4FoldStep.timeOf ((fctx, buf), x) ≤ 100 * Cs * (B2 * (R4 + 1) + R4 + W) := by
        have h1 : (B2 + B2) * (R4 + 1) + R4 + B2 + (B2 + B2) + (pairBitEnc stage4FoldStEnc natEnc ((fctx, buf), x)).length + 1 ≤
            100 * (B2 * (R4 + 1) + R4 + W) := by
          have hb2 : (B2 + B2) * (R4 + 1) = 2 * (B2 * (R4 + 1)) := by ring
          omega
        have h2 := Nat.mul_le_mul_left Cs h1
        have h3 : Cs * (100 * (B2 * (R4 + 1) + R4 + W)) = 100 * Cs * (B2 * (R4 + 1) + R4 + W) := by ring
        exact le_trans hstep.1 (h3 ▸ h2)
      have hstep_s : tmStage4FoldStep.spaceOf ((fctx, buf), x) ≤ 100 * Cs * (B2 + R4 + W) := by
        have h1 : R4 + B2 + (B2 + B2) + (pairBitEnc stage4FoldStEnc natEnc ((fctx, buf), x)).length + 1 ≤
            100 * (B2 + R4 + W) := by omega
        have h2 := Nat.mul_le_mul_left Cs h1
        have h3 : Cs * (100 * (B2 + R4 + W)) = 100 * Cs * (B2 + R4 + W) := by ring
        exact le_trans hstep.2.1 (h3 ▸ h2)
      simp only [listScanTime, listScanSpace, listScanMap, hstep_eq, List.flatten_cons,
        listBitEnc_append_len, List.length_cons]
      have hconsL : (listBitEnc (listBitEnc boolBitEnc)
          (xorBoolLists (buf, (parx.drop 0).take B2) ::
            listScanMap stage4FoldStepFn (fctx, (parx.drop B2).take B2) rest)).length =
          2 * (4 * B2) + 2 +
            (listBitEnc (listBitEnc boolBitEnc)
              (listScanMap stage4FoldStepFn (fctx, (parx.drop B2).take B2) rest)).length := by
        have h1 : (listBitEnc (listBitEnc boolBitEnc)
            (xorBoolLists (buf, (parx.drop 0).take B2) ::
              listScanMap stage4FoldStepFn (fctx, (parx.drop B2).take B2) rest)).length =
            2 * (listBitEnc boolBitEnc (xorBoolLists (buf, (parx.drop 0).take B2))).length + 2 +
              (listBitEnc (listBitEnc boolBitEnc)
                (listScanMap stage4FoldStepFn (fctx, (parx.drop B2).take B2) rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        rw [h1, houtL]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : (rest.length + 1) * (1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W)) =
            1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W) + rest.length * (1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W)) := by ring
        have h2 : 1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W) =
            1500 * Cs * (B2 * (R4 + 1) + R4 + W) + 1500 * (B2 * (R4 + 1) + R4 + W) := by ring
        linarith only [hstep_t, hstL, hxL, hst2L, houtL, hrec.1, h1, h2, hb1, hW]
      · have h2 : 1500 * (Cs + 1) * (B2 + R4 + W) = 1500 * Cs * (B2 + R4 + W) + 1500 * (B2 + R4 + W) := by ring
        exact max_le (by linarith only [hstep_s, hstL, hxL, hst2L, houtL, h2, hW]) hrec.2.1
      · rw [hconsL]
        have h1 : (rest.length + 1) * (10 * B2) = 10 * B2 + rest.length * (10 * B2) := by ring
        linarith only [hrec.2.2.1, h1, hB2]
      · rw [houtL, hrec.2.2.2]; ring
  have hRowZEl : ∀ x ∈ row ++ [0], (natEnc x).length ≤ W := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hrowEl x h1
    · simp only [List.mem_singleton] at h2; subst h2; simp [natEnc_zero]
  have hSTS := hScanTS (row ++ [0]) (List.replicate B2 false) (List.length_replicate ..) hRowZEl
  have hRowZLen : (row ++ [0]).length = J + 1 := by simp [hrowLen]
  rw [hRowZLen] at hSTS
  set scanRes := listScanMap stage4FoldStepFn (fctx, List.replicate B2 false) (row ++ [0])
  have hScanL : (listBitEnc (listBitEnc boolBitEnc) scanRes).length ≤ 20 * (J * B2) := by
    have h1 : (J + 1) * (10 * B2) ≤ (2 * J) * (10 * B2) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * J) * (10 * B2) = 20 * (J * B2) := by ring
    exact le_trans hSTS.2.2.1 (h2 ▸ h1)
  have hFlatL : (listBitEnc boolBitEnc scanRes.flatten).length ≤ 8 * (J * B2) := by
    have h1 : (J + 1) * (4 * B2) ≤ (2 * J) * (4 * B2) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * J) * (4 * B2) = 8 * (J * B2) := by ring
    exact le_trans (le_of_eq hSTS.2.2.2) (h2 ▸ h1)
  have hSM_t : (tmListScanMap stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep).timeOf
      ((fctx, List.replicate B2 false), row ++ [0]) ≤ 20000 * (Cbase * BT) := by
    have h0 := tmListScanMap_timeOf_le stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep
      ((fctx, List.replicate B2 false), row ++ [0])
    dsimp only at h0
    have h1 : (J + 1) * (1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W)) ≤ 3000 * (Cbase * BT) := by
      have ha : (J + 1) * (1500 * (Cs + 1) * (B2 * (R4 + 1) + R4 + W)) ≤ (2 * J) * (1500 * Cbase * (B2 * (R4 + 1) + R4 + W)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1500 (by dsimp only [Cbase]; omega)))
      have hb : (2 * J) * (1500 * Cbase * (B2 * (R4 + 1) + R4 + W)) = 3000 * (Cbase * (J * (B2 * (R4 + 1) + R4 + W))) := by ring
      have hc : J * (B2 * (R4 + 1) + R4 + W) ≤ BT := Nat.le_add_right _ _
      exact le_trans ha (hb ▸ Nat.mul_le_mul_left 3000 (Nat.mul_le_mul_left Cbase hc))
    have h2 : (pairBitEnc stage4FoldStEnc (listBitEnc natEnc) ((fctx, List.replicate B2 false), row ++ [0])).length ≤
        80 * (J * W) + 8 * (J * B2) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hInitStL, hRowZL, hW_JW, hB2_JB2, hJW_pos]
    have h3 : (stage4FoldStEnc (fctx, List.replicate B2 false)).length ≤ 34 * (J * W) + 4 * (J * B2) := by
      linarith only [hInitStL, hW_JW, hB2_JB2]
    linarith only [h0, hSTS.1, h1, h2, h3, hRowZL, hScanL, hJW_BT, hJB2_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep).spaceOf
      ((fctx, List.replicate B2 false), row ++ [0]) ≤ 20000 * (Cbase * BS) := by
    have h0 := tmListScanMap_spaceOf_le stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep
      ((fctx, List.replicate B2 false), row ++ [0])
    dsimp only at h0
    have h1 : 1500 * (Cs + 1) * (B2 + R4 + W) ≤ 1500 * (Cbase * BS) := by
      have ha : B2 + R4 + W ≤ BS := by dsimp only [BS]; linarith only [hB2_JB2, hW_JW]
      have hb : 1500 * (Cs + 1) * (B2 + R4 + W) ≤ 1500 * Cbase * BS := Nat.mul_le_mul (Nat.mul_le_mul_left 1500 (by dsimp only [Cbase]; omega)) ha
      have hc : 1500 * Cbase * BS = 1500 * (Cbase * BS) := by ring
      exact hc ▸ hb
    have h2 : (pairBitEnc stage4FoldStEnc (listBitEnc natEnc) ((fctx, List.replicate B2 false), row ++ [0])).length ≤
        80 * (J * W) + 8 * (J * B2) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hInitStL, hRowZL, hW_JW, hB2_JB2, hJW_pos]
    have h3 : (stage4FoldStEnc (fctx, List.replicate B2 false)).length ≤ 34 * (J * W) + 4 * (J * B2) := by
      linarith only [hInitStL, hW_JW, hB2_JB2]
    linarith only [h0, hSTS.2.1, h1, h2, h3, hRowZL, hScanL, hJW_BS, hJB2_BS, hBS_C, h1_BS]
  -- Combine submachines of `tmStage4FoldRaw`
  let mFctx := TM2Spec.fst stage4FoldCtxEnc (listBitEnc natEnc)
  let mRow := TM2Spec.snd stage4FoldCtxEnc (listBitEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mFctx (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mInitBuf := TM2Spec.comp mB2 tmReplicateFalse
  let mInitSt := TM2Spec.pair mFctx mInitBuf
  let mRowZ := TM2Spec.comp (TM2Spec.pair mRow (TM2Spec.const (pairBitEnc stage4FoldCtxEnc (listBitEnc natEnc)) (listBitEnc natEnc) [0]))
    (tmListAppend natEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mRowZ)
    (tmListScanMap stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep)
  have ⟨hF_t, hF_s⟩ := tm_fst_ts stage4FoldCtxEnc (listBitEnc natEnc) q hFctxL hRowL
  have ⟨hR_t, hR_s⟩ := tm_snd_ts stage4FoldCtxEnc (listBitEnc natEnc) q hFctxL hRowL
  have hF2L : (nat2Enc (B2, B2 + B2)).length ≤ 16 * W := by
    simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hFs_t, hFs_s⟩ := tm_snd_ts natEnc nat2Enc fctx hR4L hF2L
  have ⟨hFf_t, hFf_s⟩ := tm_fst_ts natEnc natEnc (B2, B2 + B2) hB2L hTwoB2L
  have ⟨hC1_t, hC1_s⟩ := tm_comp_ts mFctx (TM2Spec.snd natEnc nat2Enc) q hF_t hF_s hFs_t hFs_s hInL hFctxL hF2L
  have ⟨hB2_t0, hB2_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) q hC1_t hC1_s hFf_t hFf_s hInL hF2L hB2L
  have hB2_t : mB2.timeOf q ≤ 2000 * (J * W) := by linarith only [hB2_t0, hW_JW, hJW_pos]
  have hB2_s : mB2.spaceOf q ≤ 1000 * (J * W) := by linarith only [hB2_s0, hW_JW, hJW_pos]
  have hRep := hCrep B2 trivial; dsimp only at hRep
  have hRep_t : tmReplicateFalse.timeOf B2 ≤ 2 * (Cbase * BT) := by
    have h1 : B2 + 1 ≤ 2 * BT := by
      have : B2 ≤ B2 * ((natEnc B2).length + 1) := Nat.le_mul_of_pos_right B2 (Nat.succ_pos _)
      have : B2 * ((natEnc B2).length + 1) ≤ BT := Nat.le_add_left _ _
      omega
    have h4 : Crep * (2 * BT) ≤ Cbase * (2 * BT) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h5 : Cbase * (2 * BT) = 2 * (Cbase * BT) := by ring
    exact le_trans hRep.1 (le_trans (Nat.mul_le_mul_left Crep h1) (h5 ▸ h4))
  have hRep_s : tmReplicateFalse.spaceOf B2 ≤ 3 * (Cbase * BS) := by
    have h1 : B2 + 1 ≤ 3 * BS := by
      linarith only [hB2_JB2, hJB2_BS, h1_BS]
    have h2 : Crep * (3 * BS) ≤ Cbase * (3 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h3 : Cbase * (3 * BS) = 3 * (Cbase * BS) := by ring
    exact le_trans hRep.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) (h3 ▸ h2))
  have hInitBufL' : (listBitEnc boolBitEnc (List.replicate B2 false)).length ≤ 4 * (J * B2) := by
    rw [hInitBufL]; exact Nat.mul_le_mul_left 4 hB2_JB2
  have ⟨hIB_t0, hIB_s0⟩ := tm_comp_ts mB2 tmReplicateFalse q hB2_t hB2_s hRep_t hRep_s hInL hB2L hInitBufL'
  have hIB_t : mInitBuf.timeOf q ≤ 5000 * (Cbase * BT) := by linarith only [hIB_t0, hJW_BT, hJB2_BT, hW_JW, hBT_C, h1_BT]
  have hIB_s : mInitBuf.spaceOf q ≤ 2000 * (Cbase * BS) := by linarith only [hIB_s0, hJW_BS, hJB2_BS, hW_JW, hBS_C, h1_BS]
  have ⟨hIS_t0, hIS_s0, hIS_o⟩ := tm_pair_ts mFctx mInitBuf q hF_t hF_s hIB_t hIB_s hInL hFctxL hInitBufL'
  have hIS_t : mInitSt.timeOf q ≤ 15000 * (Cbase * BT) := by linarith only [hIS_t0, hJW_BT, hJB2_BT, hW_JW, hBT_C, h1_BT]
  have hIS_s : mInitSt.spaceOf q ≤ 5000 * (Cbase * BS) := by linarith only [hIS_s0, hJW_BS, hJB2_BS, hW_JW, hBS_C, h1_BS]
  have hZeroL : (listBitEnc natEnc [0]).length ≤ 2 := by simp [listBitEnc, natEnc_zero, doubleBits]
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts (pairBitEnc stage4FoldCtxEnc (listBitEnc natEnc)) (listBitEnc natEnc) [0] q hInL hZeroL
  have ⟨hRZ_p_t, hRZ_p_s, hRZ_p_o⟩ := tm_pair_ts mRow _ q hR_t hR_s hZ_t hZ_s hInL hRowL hZeroL
  have hApp := hCapp (row, [0]) trivial; dsimp only at hApp
  have hAppInL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (row, [0])).length ≤ 12 * (J * W) := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hRowL, hZeroL, hJW_pos]
  have hApp_t : (tmListAppend natEnc).timeOf (row, [0]) ≤ 15 * (Cbase * BT) := by
    have h1 : Capp * ((pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (row, [0])).length + 1) ≤ Cbase * (15 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hAppInL, hJW_BT, h1_BT])
    have h2 : Cbase * (15 * BT) = 15 * (Cbase * BT) := by ring
    exact le_trans hApp.1 (h2 ▸ h1)
  have hApp_s : (tmListAppend natEnc).spaceOf (row, [0]) ≤ 15 * (Cbase * BS) := by
    have h1 : Capp * ((pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (row, [0])).length + 1) ≤ Cbase * (15 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hAppInL, hJW_BS, h1_BS])
    have h2 : Cbase * (15 * BS) = 15 * (Cbase * BS) := by ring
    exact le_trans hApp.2.1 (h2 ▸ h1)
  have ⟨hRZ_t0, hRZ_s0⟩ := tm_comp_ts _ (tmListAppend natEnc) q hRZ_p_t hRZ_p_s hApp_t hApp_s hInL hRZ_p_o hRowZL
  have hRZ_t : mRowZ.timeOf q ≤ 2000 * (Cbase * BT) := by linarith only [hRZ_t0, hJW_BT, hW_JW, hBT_C, h1_BT]
  have hRZ_s : mRowZ.spaceOf q ≤ 500 * (Cbase * BS) := by linarith only [hRZ_s0, hJW_BS, hW_JW, hBS_C, h1_BS]
  have ⟨hPr_t, hPr_s, hPr_o⟩ := tm_pair_ts mInitSt mRowZ q hIS_t hIS_s hRZ_t hRZ_s hInL hIS_o hRowZL
  have ⟨hSc_t0, hSc_s0⟩ := tm_comp_ts _ (tmListScanMap stage4FoldStEnc natEnc (listBitEnc boolBitEnc) stage4FoldStepFn tmStage4FoldStep) q
    hPr_t hPr_s hSM_t hSM_s hInL hPr_o hScanL
  have hSc_t : mScan.timeOf q ≤ 2 * 10 ^ 5 * (Cbase * BT) := by linarith only [hSc_t0, hJW_BT, hJB2_BT, hW_JW, hBT_C, h1_BT]
  have hSc_s : mScan.spaceOf q ≤ 40000 * (Cbase * BS) := by linarith only [hSc_s0, hJW_BS, hJB2_BS, hW_JW, hBS_C, h1_BS]
  have hFl := hCfl scanRes trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten boolBitEnc).timeOf scanRes ≤ 21 * (Cbase * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) scanRes).length + 1) ≤ Cbase * (21 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hScanL, hJB2_BT, h1_BT])
    have h2 : Cbase * (21 * BT) = 21 * (Cbase * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten boolBitEnc).spaceOf scanRes ≤ 21 * (Cbase * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) scanRes).length + 1) ≤ Cbase * (21 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hScanL, hJB2_BS, h1_BS])
    have h2 : Cbase * (21 * BS) = 21 * (Cbase * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten boolBitEnc) q hSc_t hSc_s hFl_t hFl_s hInL hScanL hFlatL
  have hdistT : 10 ^ 6 * Cbase * BT = 10 ^ 6 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 6 * Cbase * BS = 10 ^ 6 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, by rw [stage4FoldRaw_length, hrowLen]⟩
  · dsimp only [tmStage4FoldRaw]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, hJW_BT, hJB2_BT, hBT_C, h1_BT]
  · dsimp only [tmStage4FoldRaw]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hJW_BS, hJB2_BS, hBS_C, h1_BS]

attribute [irreducible] tmStage4FoldRaw

private lemma stage4ClipPadFn_eq_comp (q : (ℕ × ℕ) × List Bool) :
    ((q.2.drop q.1.1).take q.1.2) ++ List.replicate (q.1.2 - ((q.2.drop q.1.1).take q.1.2).length) false =
      stage4ClipPadFn q := rfl

/-- `TM2Spec` for `stage4ClipPadFn`: slices `[shift, shift + numW3)` and right-pads with `false` to `numW3`. -/
private noncomputable def tmStage4ClipPad :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc boolBitEnc)) (listBitEnc boolBitEnc) stage4ClipPadFn :=
  let mP := TM2Spec.fst nat2Enc (listBitEnc boolBitEnc)
  let mBits := TM2Spec.snd nat2Enc (listBitEnc boolBitEnc)
  let mShift := TM2Spec.comp mP (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp mP (TM2Spec.snd natEnc natEnc)
  let mSl := TM2Spec.comp (TM2Spec.pair mShift (TM2Spec.pair mNum mBits)) (tmListSlice boolBitEnc)
  let mSlLen := TM2Spec.comp mSl (tmListLen boolBitEnc)
  let mPadN := TM2Spec.comp (TM2Spec.pair mNum mSlLen) tmNatSub
  let mPad := TM2Spec.comp mPadN tmReplicateFalse
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mSl mPad) (tmListAppend boolBitEnc)) stage4ClipPadFn_eq_comp

private lemma tmStage4ClipPad_bounds :
    ∃ C : ℕ, ∀ (shift numW3 Btot W : ℕ) (bits : List Bool),
      1 ≤ Btot → 1 ≤ W →
      shift ≤ Btot → bits.length ≤ Btot →
      (natEnc shift).length ≤ W → (natEnc numW3).length ≤ W →
      let q : (ℕ × ℕ) × List Bool := ((shift, numW3), bits)
      tmStage4ClipPad.timeOf q ≤ C * (Btot + W + numW3 + 1) ∧
      tmStage4ClipPad.spaceOf q ≤ C * (Btot + numW3 + W) ∧
      (stage4ClipPadFn q).length = numW3 := by
  rcases hasTSO_tmListLen boolBitEnc with ⟨Clen, hClen⟩
  rcases hasTSO_tmNatSub with ⟨Csub, hCsub⟩
  rcases hasTSO_tmReplicateFalse with ⟨Crep, hCrep⟩
  rcases hasTSO_tmListAppend boolBitEnc with ⟨Capp, hCapp⟩
  set Cbase := Clen + Csub + Crep + Capp + 1
  refine ⟨2 * 10 ^ 6 * Cbase, fun shift numW3 Btot W bits hBtot hW hsh hblen hshL hnumL => ?_⟩
  dsimp only
  set q : (ℕ × ℕ) × List Bool := ((shift, numW3), bits)
  set BT := Btot + W + numW3 + 1
  set BS := Btot + numW3 + W
  have h1_Cbase : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hnum_BT : numW3 + 1 ≤ BT := by dsimp only [BT]; omega
  have hBtot_BS : Btot ≤ BS := by dsimp only [BS]; omega
  have hnum_BS : numW3 ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have hBS_BT : BS ≤ BT := by dsimp only [BS, BT]; omega
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans h1_BS hBS_BT
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT h1_Cbase
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS h1_Cbase
  -- Bit lengths
  have hPL : (nat2Enc (shift, numW3)).length ≤ 5 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have hBitsL : (listBitEnc boolBitEnc bits).length ≤ 4 * Btot := by rw [listBitEnc_boolBitEnc_length]; omega
  have hInL : (pairBitEnc nat2Enc (listBitEnc boolBitEnc) q).length ≤ 14 * W + 4 * Btot := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  set sl := (bits.drop shift).take numW3
  have hsl_le : sl.length ≤ numW3 := by simp [sl]
  have hsl_le_B : sl.length ≤ Btot := by
    have : sl.length ≤ bits.length := by simp [sl]
    omega
  have hSlL : (listBitEnc boolBitEnc sl).length ≤ 4 * numW3 := by rw [listBitEnc_boolBitEnc_length]; omega
  have hSlLenL : (natEnc sl.length).length ≤ W := le_trans (natEnc_length_mono hsl_le) hnumL
  set padN := numW3 - sl.length
  have hpadN_le : padN ≤ numW3 := Nat.sub_le _ _
  have hpadNL : (natEnc padN).length ≤ (natEnc numW3).length := natEnc_length_mono hpadN_le
  have hpadNL_W : (natEnc padN).length ≤ W := le_trans hpadNL hnumL
  have hPadL : (listBitEnc boolBitEnc (List.replicate padN false)).length ≤ 4 * numW3 := by
    rw [listBitEnc_boolBitEnc_length, List.length_replicate]; omega
  have hOutL : (listBitEnc boolBitEnc (sl ++ List.replicate padN false)).length ≤ 4 * numW3 := by
    rw [listBitEnc_boolBitEnc_length, List.length_append, List.length_replicate]; omega
  -- Submachines
  let mP := TM2Spec.fst nat2Enc (listBitEnc boolBitEnc)
  let mBits := TM2Spec.snd nat2Enc (listBitEnc boolBitEnc)
  let mShift := TM2Spec.comp mP (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp mP (TM2Spec.snd natEnc natEnc)
  let mSl := TM2Spec.comp (TM2Spec.pair mShift (TM2Spec.pair mNum mBits)) (tmListSlice boolBitEnc)
  let mSlLen := TM2Spec.comp mSl (tmListLen boolBitEnc)
  let mPadN := TM2Spec.comp (TM2Spec.pair mNum mSlLen) tmNatSub
  let mPad := TM2Spec.comp mPadN tmReplicateFalse
  have ⟨hP_t, hP_s⟩ := tm_fst_ts nat2Enc (listBitEnc boolBitEnc) q hPL hBitsL
  have ⟨hB_t, hB_s⟩ := tm_snd_ts nat2Enc (listBitEnc boolBitEnc) q hPL hBitsL
  have ⟨hPf_t, hPf_s⟩ := tm_fst_ts natEnc natEnc (shift, numW3) hshL hnumL
  have ⟨hPs_t, hPs_s⟩ := tm_snd_ts natEnc natEnc (shift, numW3) hshL hnumL
  have ⟨hSh_t0, hSh_s0⟩ := tm_comp_ts mP (TM2Spec.fst natEnc natEnc) q hP_t hP_s hPf_t hPf_s hInL hPL hshL
  have ⟨hNm_t0, hNm_s0⟩ := tm_comp_ts mP (TM2Spec.snd natEnc natEnc) q hP_t hP_s hPs_t hPs_s hInL hPL hnumL
  have hSh_t : mShift.timeOf q ≤ 400 * BS := by linarith only [hSh_t0, hBtot_BS, hW_BS, h1_BS]
  have hSh_s : mShift.spaceOf q ≤ 100 * BS := by linarith only [hSh_s0, hBtot_BS, hW_BS, h1_BS]
  have hNm_t : mNum.timeOf q ≤ 400 * BS := by linarith only [hNm_t0, hBtot_BS, hW_BS, h1_BS]
  have hNm_s : mNum.spaceOf q ≤ 100 * BS := by linarith only [hNm_s0, hBtot_BS, hW_BS, h1_BS]
  have ⟨hNB_t, hNB_s, hNB_o⟩ := tm_pair_ts mNum mBits q hNm_t hNm_s hB_t hB_s hInL hnumL hBitsL
  have ⟨hSlIn_t, hSlIn_s, hSlIn_o⟩ := tm_pair_ts mShift _ q hSh_t hSh_s hNB_t hNB_s hInL hshL hNB_o
  have hSlice_t : (tmListSlice boolBitEnc).timeOf (shift, (numW3, bits)) ≤ 500 * BS := by
    have h0 := tmListSlice_timeOf_le boolBitEnc (shift, (numW3, bits))
    dsimp only at h0; linarith only [h0, hsh, hshL, hnumL, hBitsL, hBtot_BS, hnum_BS, hW_BS, h1_BS]
  have hSlice_s : (tmListSlice boolBitEnc).spaceOf (shift, (numW3, bits)) ≤ 100 * BS := by
    have h0 := tmListSlice_spaceOf_le boolBitEnc (shift, (numW3, bits))
    dsimp only at h0; linarith only [h0, hsh, hshL, hnumL, hBitsL, hBtot_BS, hnum_BS, hW_BS, h1_BS]
  have ⟨hSl_t0, hSl_s0⟩ := tm_comp_ts _ (tmListSlice boolBitEnc) q hSlIn_t hSlIn_s hSlice_t hSlice_s hInL hSlIn_o hSlL
  have hSl_t : mSl.timeOf q ≤ 10000 * BS := by linarith only [hSl_t0, hBtot_BS, hnum_BS, hW_BS, h1_BS]
  have hSl_s : mSl.spaceOf q ≤ 1000 * BS := by linarith only [hSl_s0, hBtot_BS, hnum_BS, hW_BS, h1_BS]
  have hLen := hClen sl trivial; dsimp only at hLen
  have hLen_t : (tmListLen boolBitEnc).timeOf sl ≤ 5 * (Cbase * BS) := by
    have h1 : Clen * ((listBitEnc boolBitEnc sl).length + 1) ≤ Cbase * (5 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hSlL, hnum_BS, h1_BS])
    have h2 : Cbase * (5 * BS) = 5 * (Cbase * BS) := by ring
    exact le_trans hLen.1 (h2 ▸ h1)
  have hLen_s : (tmListLen boolBitEnc).spaceOf sl ≤ 5 * (Cbase * BS) := by
    have h1 : Clen * ((listBitEnc boolBitEnc sl).length + 1) ≤ Cbase * (5 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hSlL, hnum_BS, h1_BS])
    have h2 : Cbase * (5 * BS) = 5 * (Cbase * BS) := by ring
    exact le_trans hLen.2.1 (h2 ▸ h1)
  have ⟨hSL_t0, hSL_s0⟩ := tm_comp_ts mSl (tmListLen boolBitEnc) q hSl_t hSl_s hLen_t hLen_s hInL hSlL hSlLenL
  have hSL_t : mSlLen.timeOf q ≤ 25000 * (Cbase * BS) := by linarith only [hSL_t0, hBtot_BS, hnum_BS, hW_BS, hBS_C, h1_BS]
  have hSL_s : mSlLen.spaceOf q ≤ 1500 * (Cbase * BS) := by linarith only [hSL_s0, hBtot_BS, hnum_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hPN_p_t, hPN_p_s, hPN_p_o⟩ := tm_pair_ts mNum mSlLen q hNm_t hNm_s hSL_t hSL_s hInL hnumL hSlLenL
  have hSub := hCsub (numW3, sl.length) trivial; dsimp only at hSub
  have hSubInL : (nat2Enc (numW3, sl.length)).length ≤ 5 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have hSub_t : tmNatSub.timeOf (numW3, sl.length) ≤ 6 * (Cbase * BS) := by
    have h1 : Csub * ((nat2Enc (numW3, sl.length)).length + 1) ≤ Cbase * (6 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hSubInL, hW_BS, h1_BS])
    have h2 : Cbase * (6 * BS) = 6 * (Cbase * BS) := by ring
    exact le_trans hSub.1 (h2 ▸ h1)
  have hSub_s : tmNatSub.spaceOf (numW3, sl.length) ≤ 6 * (Cbase * BS) := by
    have h1 : Csub * ((nat2Enc (numW3, sl.length)).length + 1) ≤ Cbase * (6 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hSubInL, hW_BS, h1_BS])
    have h2 : Cbase * (6 * BS) = 6 * (Cbase * BS) := by ring
    exact le_trans hSub.2.1 (h2 ▸ h1)
  have ⟨hPN_t0, hPN_s0⟩ := tm_comp_ts _ tmNatSub q hPN_p_t hPN_p_s hSub_t hSub_s hInL hPN_p_o hpadNL_W
  have hPN_t : mPadN.timeOf q ≤ 120000 * (Cbase * BS) := by linarith only [hPN_t0, hBtot_BS, hnum_BS, hW_BS, hBS_C, h1_BS]
  have hPN_s : mPadN.spaceOf q ≤ 2000 * (Cbase * BS) := by linarith only [hPN_s0, hBtot_BS, hnum_BS, hW_BS, hBS_C, h1_BS]
  have hRep := hCrep padN trivial; dsimp only at hRep
  have hRep_t : tmReplicateFalse.timeOf padN ≤ Cbase * BT := by
    have h1 : padN + 1 ≤ BT := by dsimp only [BT]; omega
    exact le_trans hRep.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) h1)
  have hRep_s : tmReplicateFalse.spaceOf padN ≤ 3 * (Cbase * BS) := by
    have h1 : padN + 1 ≤ 3 * BS := by linarith only [hpadN_le, hnum_BS, hW_BS, h1_BS]
    have h2 : Crep * (3 * BS) ≤ Cbase * (3 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h3 : Cbase * (3 * BS) = 3 * (Cbase * BS) := by ring
    exact le_trans hRep.2.1 (le_trans (Nat.mul_le_mul_left Crep h1) (h3 ▸ h2))
  have ⟨hPd_t0, hPd_s0⟩ := tm_comp_ts mPadN tmReplicateFalse q hPN_t hPN_s hRep_t hRep_s hInL hpadNL_W hPadL
  have hPd_t : mPad.timeOf q ≤ 300000 * (Cbase * BT) := by
    have hBS_C_BT : Cbase * BS ≤ Cbase * BT := Nat.mul_le_mul_left Cbase hBS_BT
    linarith only [hPd_t0, hBtot_BS, hnum_BS, hW_BS, hBS_C_BT, hBS_BT, hBT_C, h1_BT]
  have hPd_s : mPad.spaceOf q ≤ 3000 * (Cbase * BS) := by linarith only [hPd_s0, hBtot_BS, hnum_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hSP_t, hSP_s, hSP_o⟩ := tm_pair_ts mSl mPad q hSl_t hSl_s hPd_t hPd_s hInL hSlL hPadL
  have hApp := hCapp (sl, List.replicate padN false) trivial; dsimp only at hApp
  have hAppInL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (sl, List.replicate padN false)).length ≤ 14 * BS := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hSlL, hPadL, hnum_BS, h1_BS]
  have hApp_t : (tmListAppend boolBitEnc).timeOf (sl, List.replicate padN false) ≤ 15 * (Cbase * BT) := by
    have h1 : Capp * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (sl, List.replicate padN false)).length + 1) ≤
        Cbase * (15 * BT) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hAppInL, hBS_BT, h1_BT])
    have h2 : Cbase * (15 * BT) = 15 * (Cbase * BT) := by ring
    exact le_trans hApp.1 (h2 ▸ h1)
  have hApp_s : (tmListAppend boolBitEnc).spaceOf (sl, List.replicate padN false) ≤ 15 * (Cbase * BS) := by
    have h1 : Capp * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (sl, List.replicate padN false)).length + 1) ≤
        Cbase * (15 * BS) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hAppInL, h1_BS])
    have h2 : Cbase * (15 * BS) = 15 * (Cbase * BS) := by ring
    exact le_trans hApp.2.1 (h2 ▸ h1)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListAppend boolBitEnc) q hSP_t hSP_s hApp_t hApp_s hInL hSP_o hOutL
  have hdistT : 2 * 10 ^ 6 * Cbase * BT = 2 * 10 ^ 6 * (Cbase * BT) := by ring
  have hdistS : 2 * 10 ^ 6 * Cbase * BS = 2 * 10 ^ 6 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, stage4ClipPad_length shift numW3 bits⟩
  · dsimp only [tmStage4ClipPad]; rw [tmSpecCongr_timeOf]
    have hBS_C_BT : Cbase * BS ≤ Cbase * BT := Nat.mul_le_mul_left Cbase hBS_BT
    linarith only [hAll_t, hdistT, hBtot_BS, hnum_BS, hW_BS, hBS_C_BT, hBS_BT, hBT_C, h1_BT]
  · dsimp only [tmStage4ClipPad]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hBtot_BS, hnum_BS, hW_BS, hBS_C, h1_BS]

attribute [irreducible] tmStage4ClipPad

private lemma stage4PairRowFn_eq_comp (q : Stage4RowCtx × (List ℕ × List ℕ)) :
    xorBoolLists (stage4ClipPadFn (q.1.2, stage4FoldRawFn (q.1.1, q.2.1)),
      stage4ClipPadFn (q.1.2, false :: stage4FoldRawFn (q.1.1, q.2.2))) = stage4PairRowFn q := rfl

/-- `TM2Spec` for `stage4PairRowFn`: folds & clips `(row0, row1)` and XORs the length-`numW3` results. -/
private noncomputable def tmStage4PairRow :
    TM2Spec (pairBitEnc stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (listBitEnc boolBitEnc) stage4PairRowFn :=
  let mCtx := TM2Spec.fst stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mPair := TM2Spec.snd stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mFctx := TM2Spec.comp mCtx (TM2Spec.fst stage4FoldCtxEnc nat2Enc)
  let mSN := TM2Spec.comp mCtx (TM2Spec.snd stage4FoldCtxEnc nat2Enc)
  let mRow0 := TM2Spec.comp mPair (TM2Spec.fst (listBitEnc natEnc) (listBitEnc natEnc))
  let mRow1 := TM2Spec.comp mPair (TM2Spec.snd (listBitEnc natEnc) (listBitEnc natEnc))
  let mF0 := TM2Spec.comp (TM2Spec.pair mFctx mRow0) tmStage4FoldRaw
  let mF1raw := TM2Spec.comp (TM2Spec.pair mFctx mRow1) tmStage4FoldRaw
  let mFalse := TM2Spec.const (pairBitEnc stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))) boolBitEnc false
  let mF1 := TM2Spec.comp (TM2Spec.pair mFalse mF1raw) (tmListCons boolBitEnc)
  let mC0 := TM2Spec.comp (TM2Spec.pair mSN mF0) tmStage4ClipPad
  let mC1 := TM2Spec.comp (TM2Spec.pair mSN mF1) tmStage4ClipPad
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mC0 mC1) tmXorBoolLists) stage4PairRowFn_eq_comp

private lemma tmStage4PairRow_bounds :
    ∃ C : ℕ, ∀ (R4 B2 J shift numW3 W : ℕ) (row0 row1 : List ℕ),
      1 ≤ B2 → 1 ≤ J → 1 ≤ W →
      row0.length = J → row1.length = J →
      shift ≤ (J + 1) * B2 + 1 →
      (natEnc R4).length ≤ W → (natEnc B2).length ≤ W →
      (natEnc shift).length ≤ W → (natEnc numW3).length ≤ W →
      (∀ x ∈ row0, (natEnc x).length ≤ W) →
      (∀ x ∈ row1, (natEnc x).length ≤ W) →
      let q : Stage4RowCtx × (List ℕ × List ℕ) := (((R4, (B2, B2 + B2)), (shift, numW3)), (row0, row1))
      tmStage4PairRow.timeOf q ≤
        C * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + numW3 + 1) ∧
      tmStage4PairRow.spaceOf q ≤ C * (J * B2 + J * W + numW3 + R4) ∧
      (stage4PairRowFn q).length = numW3 := by
  rcases tmStage4FoldRaw_bounds with ⟨Cfr, hCfr⟩
  rcases tmStage4ClipPad_bounds with ⟨Ccp, hCcp⟩
  rcases hasTSO_tmListCons boolBitEnc with ⟨Ccons, hCcons⟩
  rcases isLinM_tmXorBoolLists with ⟨Cxor, hCxor⟩
  set Cbase := Cfr + Ccp + Ccons + Cxor + 1
  refine ⟨10 ^ 7 * Cbase, fun R4 B2 J shift numW3 W row0 row1 hB2 hJ hW hr0 hr1 hsh
      hR4L hB2L hshL hnumL hr0El hr1El => ?_⟩
  dsimp only
  set fctx : Stage4FoldCtx := (R4, (B2, B2 + B2))
  set rctx : Stage4RowCtx := (fctx, (shift, numW3))
  set q : Stage4RowCtx × (List ℕ × List ℕ) := (rctx, (row0, row1))
  set Btot := (J + 1) * B2 + 1
  set BT := J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + numW3 + 1
  set BS := J * B2 + J * W + numW3 + R4
  have h1_Cbase : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hJB2_pos : 1 ≤ J * B2 := Nat.mul_pos hJ hB2
  have hJW_pos : 1 ≤ J * W := Nat.mul_pos hJ hW
  have hW_JW : W ≤ J * W := Nat.le_mul_of_pos_left W hJ
  have hBtot_le : Btot ≤ 3 * (J * B2) := by
    dsimp only [Btot]
    have : (J + 1) * B2 ≤ (2 * J) * B2 := Nat.mul_le_mul_right B2 (by omega)
    have : (2 * J) * B2 = 2 * (J * B2) := by ring
    omega
  have hJB2_BT : J * B2 ≤ BT := by
    have h1 : J * B2 ≤ J * (B2 * (R4 + 1) + R4 + W) :=
      Nat.mul_le_mul_left J (by have : B2 ≤ B2 * (R4 + 1) := Nat.le_mul_of_pos_right B2 (Nat.succ_pos R4); omega)
    dsimp only [BT]; omega
  have hJW_BT : J * W ≤ BT := by
    have h1 : J * W ≤ J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left J (by omega)
    dsimp only [BT]; omega
  have hR4_BT : R4 ≤ BT := by
    have h1 : R4 ≤ J * R4 := Nat.le_mul_of_pos_left R4 hJ
    have h2 : J * R4 ≤ J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left J (by omega)
    dsimp only [BT]; omega
  have hnum_BT : numW3 + 1 ≤ BT := by dsimp only [BT]; omega
  have hJB2_BS : J * B2 ≤ BS := by dsimp only [BS]; omega
  have hJW_BS : J * W ≤ BS := by dsimp only [BS]; omega
  have hnum_BS : numW3 ≤ BS := by dsimp only [BS]; omega
  have hR4_BS : R4 ≤ BS := by dsimp only [BS]; omega
  have hBS_BT : BS ≤ BT := by
    have h1 : J * B2 + J * W + R4 ≤ J * (B2 * (R4 + 1) + R4 + W) := by
      have ha : B2 ≤ B2 * (R4 + 1) := Nat.le_mul_of_pos_right B2 (Nat.succ_pos R4)
      have hb : R4 ≤ J * R4 := Nat.le_mul_of_pos_left R4 hJ
      have hc : J * (B2 * (R4 + 1) + R4 + W) = J * (B2 * (R4 + 1)) + J * R4 + J * W := by ring
      have hd : J * B2 ≤ J * (B2 * (R4 + 1)) := Nat.mul_le_mul_left J ha
      omega
    dsimp only [BS, BT]; omega
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans h1_BS hBS_BT
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT h1_Cbase
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS h1_Cbase
  -- Bit lengths
  have hTwoB2L : (natEnc (B2 + B2)).length ≤ W + 1 := by have := natEnc_length_add_le B2 B2; omega
  have hFctxL : (stage4FoldCtxEnc fctx).length ≤ 16 * W := by
    simp only [stage4FoldCtxEnc, fctx, nat2Enc, pairBitEnc_length]; omega
  have hSNL : (nat2Enc (shift, numW3)).length ≤ 5 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have hCtxL : (stage4RowCtxEnc rctx).length ≤ 40 * W := by
    rw [pairBitEnc_length]; dsimp only [rctx]; omega
  have hRow0L : (listBitEnc natEnc row0).length ≤ 4 * (J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W row0 hr0El; rw [hr0] at h1
    have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
    have h3 : J * (4 * W) = 4 * (J * W) := by ring
    omega
  have hRow1L : (listBitEnc natEnc row1).length ≤ 4 * (J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W row1 hr1El; rw [hr1] at h1
    have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
    have h3 : J * (4 * W) = 4 * (J * W) := by ring
    omega
  have hPairL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (row0, row1)).length ≤ 14 * (J * W) := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hRow0L, hRow1L, hJW_pos]
  have hInL : (pairBitEnc stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) q).length ≤ 100 * (J * W) := by
    rw [pairBitEnc_length]; dsimp only [q]; linarith only [hCtxL, hPairL, hW_JW, hJW_pos]
  -- Submachines
  let mCtx := TM2Spec.fst stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mPair := TM2Spec.snd stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mFctx := TM2Spec.comp mCtx (TM2Spec.fst stage4FoldCtxEnc nat2Enc)
  let mSN := TM2Spec.comp mCtx (TM2Spec.snd stage4FoldCtxEnc nat2Enc)
  let mRow0 := TM2Spec.comp mPair (TM2Spec.fst (listBitEnc natEnc) (listBitEnc natEnc))
  let mRow1 := TM2Spec.comp mPair (TM2Spec.snd (listBitEnc natEnc) (listBitEnc natEnc))
  let mF0 := TM2Spec.comp (TM2Spec.pair mFctx mRow0) tmStage4FoldRaw
  let mF1raw := TM2Spec.comp (TM2Spec.pair mFctx mRow1) tmStage4FoldRaw
  let mFalse := TM2Spec.const (pairBitEnc stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))) boolBitEnc false
  let mF1 := TM2Spec.comp (TM2Spec.pair mFalse mF1raw) (tmListCons boolBitEnc)
  let mC0 := TM2Spec.comp (TM2Spec.pair mSN mF0) tmStage4ClipPad
  let mC1 := TM2Spec.comp (TM2Spec.pair mSN mF1) tmStage4ClipPad
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts _ _ q hCtxL hPairL
  have ⟨hPr_t, hPr_s⟩ := tm_snd_ts _ _ q hCtxL hPairL
  have ⟨hCf_t, hCf_s⟩ := tm_fst_ts stage4FoldCtxEnc nat2Enc rctx hFctxL hSNL
  have ⟨hCs_t, hCs_s⟩ := tm_snd_ts stage4FoldCtxEnc nat2Enc rctx hFctxL hSNL
  have ⟨hPf_t, hPf_s⟩ := tm_fst_ts (listBitEnc natEnc) (listBitEnc natEnc) (row0, row1) hRow0L hRow1L
  have ⟨hPs_t, hPs_s⟩ := tm_snd_ts (listBitEnc natEnc) (listBitEnc natEnc) (row0, row1) hRow0L hRow1L
  have ⟨hFc_t0, hFc_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hCf_t hCf_s hInL hCtxL hFctxL
  have ⟨hSN_t0, hSN_s0⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCtx_t hCtx_s hCs_t hCs_s hInL hCtxL hSNL
  have ⟨hR0_t0, hR0_s0⟩ := tm_comp_ts mPair (TM2Spec.fst _ _) q hPr_t hPr_s hPf_t hPf_s hInL hPairL hRow0L
  have ⟨hR1_t0, hR1_s0⟩ := tm_comp_ts mPair (TM2Spec.snd _ _) q hPr_t hPr_s hPs_t hPs_s hInL hPairL hRow1L
  have hFc_t : mFctx.timeOf q ≤ 2000 * (J * W) := by linarith only [hFc_t0, hW_JW, hJW_pos]
  have hFc_s : mFctx.spaceOf q ≤ 1000 * (J * W) := by linarith only [hFc_s0, hW_JW, hJW_pos]
  have hSN_t : mSN.timeOf q ≤ 2000 * (J * W) := by linarith only [hSN_t0, hW_JW, hJW_pos]
  have hSN_s : mSN.spaceOf q ≤ 1000 * (J * W) := by linarith only [hSN_s0, hW_JW, hJW_pos]
  have hR0_t : mRow0.timeOf q ≤ 2000 * (J * W) := by linarith only [hR0_t0, hW_JW, hJW_pos]
  have hR0_s : mRow0.spaceOf q ≤ 1000 * (J * W) := by linarith only [hR0_s0, hW_JW, hJW_pos]
  have hR1_t : mRow1.timeOf q ≤ 2000 * (J * W) := by linarith only [hR1_t0, hW_JW, hJW_pos]
  have hR1_s : mRow1.spaceOf q ≤ 1000 * (J * W) := by linarith only [hR1_s0, hW_JW, hJW_pos]
  -- `mF0` and `mF1raw`
  have hFR0 := hCfr R4 B2 J W row0 hB2 hJ hW hr0 hR4L hB2L hr0El; dsimp only at hFR0
  have hFR1 := hCfr R4 B2 J W row1 hB2 hJ hW hr1 hR4L hB2L hr1El; dsimp only at hFR1
  set f0 := stage4FoldRawFn (fctx, row0)
  set f1raw := stage4FoldRawFn (fctx, row1)
  have hf0_len : f0.length ≤ Btot := by rw [hFR0.2.2]; dsimp only [Btot]; omega
  have hf1raw_len : f1raw.length = (J + 1) * B2 := hFR1.2.2
  have hf1_len : (false :: f1raw).length ≤ Btot := by simp [hf1raw_len, Btot]
  have hf0_L : (listBitEnc boolBitEnc f0).length ≤ 12 * (J * B2) := by
    rw [listBitEnc_boolBitEnc_length]; linarith only [hf0_len, hBtot_le]
  have hf1raw_L : (listBitEnc boolBitEnc f1raw).length ≤ 12 * (J * B2) := by
    have hle : f1raw.length ≤ Btot := by rw [hf1raw_len]; dsimp only [Btot]; omega
    rw [listBitEnc_boolBitEnc_length]; linarith only [hle, hBtot_le]
  have hf1_L : (listBitEnc boolBitEnc (false :: f1raw)).length ≤ 12 * (J * B2) := by
    rw [listBitEnc_boolBitEnc_length]; linarith only [hf1_len, hBtot_le]
  have hFR0_t : tmStage4FoldRaw.timeOf (fctx, row0) ≤ Cbase * BT :=
    le_trans hFR0.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by dsimp only [BT]; omega))
  have hFR0_s : tmStage4FoldRaw.spaceOf (fctx, row0) ≤ Cbase * BS :=
    le_trans hFR0.2.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by dsimp only [BS]; omega))
  have hFR1_t : tmStage4FoldRaw.timeOf (fctx, row1) ≤ Cbase * BT :=
    le_trans hFR1.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by dsimp only [BT]; omega))
  have hFR1_s : tmStage4FoldRaw.spaceOf (fctx, row1) ≤ Cbase * BS :=
    le_trans hFR1.2.1 (Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by dsimp only [BS]; omega))
  have ⟨hF0p_t, hF0p_s, hF0p_o⟩ := tm_pair_ts mFctx mRow0 q hFc_t hFc_s hR0_t hR0_s hInL hFctxL hRow0L
  have ⟨hF1p_t, hF1p_s, hF1p_o⟩ := tm_pair_ts mFctx mRow1 q hFc_t hFc_s hR1_t hR1_s hInL hFctxL hRow1L
  have ⟨hF0_t0, hF0_s0⟩ := tm_comp_ts _ tmStage4FoldRaw q hF0p_t hF0p_s hFR0_t hFR0_s hInL hF0p_o hf0_L
  have ⟨hF1r_t0, hF1r_s0⟩ := tm_comp_ts _ tmStage4FoldRaw q hF1p_t hF1p_s hFR1_t hFR1_s hInL hF1p_o hf1raw_L
  have hF0_t : mF0.timeOf q ≤ 20000 * (Cbase * BT) := by linarith only [hF0_t0, hJW_BT, hJB2_BT, hW_JW, hBT_C, h1_BT]
  have hF0_s : mF0.spaceOf q ≤ 5000 * (Cbase * BS) := by linarith only [hF0_s0, hJW_BS, hJB2_BS, hW_JW, hBS_C, h1_BS]
  have hF1r_t : mF1raw.timeOf q ≤ 20000 * (Cbase * BT) := by linarith only [hF1r_t0, hJW_BT, hJB2_BT, hW_JW, hBT_C, h1_BT]
  have hF1r_s : mF1raw.spaceOf q ≤ 5000 * (Cbase * BS) := by linarith only [hF1r_s0, hJW_BS, hJB2_BS, hW_JW, hBS_C, h1_BS]
  -- `mF1 = false :: f1raw`
  have hFl_l : (boolBitEnc false).length ≤ 1 := by simp [boolBitEnc]
  have ⟨hFlc_t, hFlc_s⟩ := tm_const_ts _ boolBitEnc false q hInL hFl_l
  have ⟨hF1c_p_t, hF1c_p_s, hF1c_p_o⟩ := tm_pair_ts mFalse mF1raw q hFlc_t hFlc_s hF1r_t hF1r_s hInL hFl_l hf1raw_L
  have hCons := hCcons (false, f1raw) trivial; dsimp only at hCons
  have hConsInL : (pairBitEnc boolBitEnc (listBitEnc boolBitEnc) (false, f1raw)).length ≤ 16 * (J * B2) := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hFl_l, hf1raw_L, hJB2_pos]
  have hCons_t : (tmListCons boolBitEnc).timeOf (false, f1raw) ≤ 17 * (Cbase * BT) := by
    have h1 : Ccons * ((pairBitEnc boolBitEnc (listBitEnc boolBitEnc) (false, f1raw)).length + 1) ≤ Cbase * (17 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hConsInL, hJB2_BT, h1_BT])
    have h2 : Cbase * (17 * BT) = 17 * (Cbase * BT) := by ring
    exact le_trans hCons.1 (h2 ▸ h1)
  have hCons_s : (tmListCons boolBitEnc).spaceOf (false, f1raw) ≤ 17 * (Cbase * BS) := by
    have h1 : Ccons * ((pairBitEnc boolBitEnc (listBitEnc boolBitEnc) (false, f1raw)).length + 1) ≤ Cbase * (17 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hConsInL, hJB2_BS, h1_BS])
    have h2 : Cbase * (17 * BS) = 17 * (Cbase * BS) := by ring
    exact le_trans hCons.2.1 (h2 ▸ h1)
  have ⟨hF1_t0, hF1_s0⟩ := tm_comp_ts _ (tmListCons boolBitEnc) q hF1c_p_t hF1c_p_s hCons_t hCons_s hInL hF1c_p_o hf1_L
  have hF1_t : mF1.timeOf q ≤ 90000 * (Cbase * BT) := by linarith only [hF1_t0, hJW_BT, hJB2_BT, hW_JW, hBT_C, h1_BT]
  have hF1_s : mF1.spaceOf q ≤ 7000 * (Cbase * BS) := by linarith only [hF1_s0, hJW_BS, hJB2_BS, hW_JW, hBS_C, h1_BS]
  -- `mC0` and `mC1`
  have hBtot_pos : 1 ≤ Btot := by dsimp only [Btot]; omega
  have hCP0 := hCcp shift numW3 Btot W f0 hBtot_pos hW hsh hf0_len hshL hnumL; dsimp only at hCP0
  have hCP1 := hCcp shift numW3 Btot W (false :: f1raw) hBtot_pos hW hsh hf1_len hshL hnumL; dsimp only at hCP1
  have hCP_BT : Btot + W + numW3 + 1 ≤ 5 * BT := by
    linarith only [hBtot_le, hJB2_BT, hW_JW, hJW_BT, hnum_BT]
  have hCP_BS : Btot + numW3 + W ≤ 4 * BS := by dsimp only [BS]; linarith only [hBtot_le, hW_JW]
  have hCP0_t : tmStage4ClipPad.timeOf ((shift, numW3), f0) ≤ 5 * (Cbase * BT) := by
    have h1 : Ccp * (Btot + W + numW3 + 1) ≤ Cbase * (5 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) hCP_BT
    have h2 : Cbase * (5 * BT) = 5 * (Cbase * BT) := by ring
    exact le_trans hCP0.1 (h2 ▸ h1)
  have hCP0_s : tmStage4ClipPad.spaceOf ((shift, numW3), f0) ≤ 4 * (Cbase * BS) := by
    have h1 : Ccp * (Btot + numW3 + W) ≤ Cbase * (4 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) hCP_BS
    have h2 : Cbase * (4 * BS) = 4 * (Cbase * BS) := by ring
    exact le_trans hCP0.2.1 (h2 ▸ h1)
  have hCP1_t : tmStage4ClipPad.timeOf ((shift, numW3), false :: f1raw) ≤ 5 * (Cbase * BT) := by
    have h1 : Ccp * (Btot + W + numW3 + 1) ≤ Cbase * (5 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) hCP_BT
    have h2 : Cbase * (5 * BT) = 5 * (Cbase * BT) := by ring
    exact le_trans hCP1.1 (h2 ▸ h1)
  have hCP1_s : tmStage4ClipPad.spaceOf ((shift, numW3), false :: f1raw) ≤ 4 * (Cbase * BS) := by
    have h1 : Ccp * (Btot + numW3 + W) ≤ Cbase * (4 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) hCP_BS
    have h2 : Cbase * (4 * BS) = 4 * (Cbase * BS) := by ring
    exact le_trans hCP1.2.1 (h2 ▸ h1)
  set c0 := stage4ClipPadFn ((shift, numW3), f0)
  set c1 := stage4ClipPadFn ((shift, numW3), false :: f1raw)
  have hc0_L : (listBitEnc boolBitEnc c0).length ≤ 4 * numW3 := by rw [listBitEnc_boolBitEnc_length, hCP0.2.2]
  have hc1_L : (listBitEnc boolBitEnc c1).length ≤ 4 * numW3 := by rw [listBitEnc_boolBitEnc_length, hCP1.2.2]
  have ⟨hC0p_t, hC0p_s, hC0p_o⟩ := tm_pair_ts mSN mF0 q hSN_t hSN_s hF0_t hF0_s hInL hSNL hf0_L
  have ⟨hC1p_t, hC1p_s, hC1p_o⟩ := tm_pair_ts mSN mF1 q hSN_t hSN_s hF1_t hF1_s hInL hSNL hf1_L
  have ⟨hC0_t0, hC0_s0⟩ := tm_comp_ts _ tmStage4ClipPad q hC0p_t hC0p_s hCP0_t hCP0_s hInL hC0p_o hc0_L
  have ⟨hC1_t0, hC1_s0⟩ := tm_comp_ts _ tmStage4ClipPad q hC1p_t hC1p_s hCP1_t hCP1_s hInL hC1p_o hc1_L
  have hC0_t : mC0.timeOf q ≤ 10 ^ 5 * (Cbase * BT) := by linarith only [hC0_t0, hJW_BT, hJB2_BT, hW_JW, hnum_BT, hBT_C, h1_BT]
  have hC0_s : mC0.spaceOf q ≤ 10000 * (Cbase * BS) := by linarith only [hC0_s0, hJW_BS, hJB2_BS, hnum_BS, hW_JW, hBS_C, h1_BS]
  have hC1_t : mC1.timeOf q ≤ 4 * 10 ^ 5 * (Cbase * BT) := by linarith only [hC1_t0, hJW_BT, hJB2_BT, hW_JW, hnum_BT, hBT_C, h1_BT]
  have hC1_s : mC1.spaceOf q ≤ 12000 * (Cbase * BS) := by linarith only [hC1_s0, hJW_BS, hJB2_BS, hnum_BS, hW_JW, hBS_C, h1_BS]
  have ⟨hXp_t, hXp_s, hXp_o⟩ := tm_pair_ts mC0 mC1 q hC0_t hC0_s hC1_t hC1_s hInL hc0_L hc1_L
  have hXor := hCxor (c0, c1) trivial; dsimp only at hXor
  have hXorInL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (c0, c1)).length ≤ 14 * BS := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hc0_L, hc1_L, hnum_BS, h1_BS]
  have hXor_t : tmXorBoolLists.timeOf (c0, c1) ≤ 15 * (Cbase * BT) := by
    have h1 : Cxor * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (c0, c1)).length + 1) ≤ Cbase * (15 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hXorInL, hBS_BT, h1_BT])
    have h2 : Cbase * (15 * BT) = 15 * (Cbase * BT) := by ring
    exact le_trans hXor.1 (h2 ▸ h1)
  have hXor_s : tmXorBoolLists.spaceOf (c0, c1) ≤ 15 * (Cbase * BS) := by
    have h1 : Cxor * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (c0, c1)).length + 1) ≤ Cbase * (15 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hXorInL, h1_BS])
    have h2 : Cbase * (15 * BS) = 15 * (Cbase * BS) := by ring
    exact le_trans hXor.2.1 (h2 ▸ h1)
  have hOutLen : (xorBoolLists (c0, c1)).length = numW3 := by rw [xorBoolLists_length, hCP0.2.2, hCP1.2.2, min_self]
  have hOutL : (listBitEnc boolBitEnc (xorBoolLists (c0, c1))).length ≤ 4 * numW3 := by
    rw [listBitEnc_boolBitEnc_length, hOutLen]
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ tmXorBoolLists q hXp_t hXp_s hXor_t hXor_s hInL hXp_o hOutL
  have hdistT : 10 ^ 7 * Cbase * BT = 10 ^ 7 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 7 * Cbase * BS = 10 ^ 7 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, hOutLen⟩
  · dsimp only [tmStage4PairRow]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, hJW_BT, hJB2_BT, hnum_BT, hBT_C, h1_BT]
  · dsimp only [tmStage4PairRow]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hJW_BS, hJB2_BS, hnum_BS, hBS_C, h1_BS]

attribute [irreducible] tmStage4PairRow

/-- `TM2Spec` for the constant-state scan step `(rctx, pair) ↦ (rctx, stage4PairRowFn (rctx, pair))`. -/
private noncomputable def tmStage4PairRowStep :
    TM2Spec (pairBitEnc stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (pairBitEnc stage4RowCtxEnc (listBitEnc boolBitEnc))
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) :=
  TM2Spec.pair (TM2Spec.fst stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))) tmStage4PairRow

/-- `TM2Spec` for `stage4ChanBuildCtxFn` (2 `tmNatMul M` + 2 `tmNatDiv`). -/
private noncomputable def tmStage4ChanBuildCtx
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage4ChanParamsEnc (pairBitEnc stage4RowCtxEnc (pairBitEnc natEnc nat2Enc)) stage4ChanBuildCtxFn :=
  let mL := TM2Spec.fst nat4Enc nat4Enc
  let mR := TM2Spec.snd nat4Enc nat4Enc
  let mW1 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mQ := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mR4 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mX := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mLn := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mX0 := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mOne := TM2Spec.const stage4ChanParamsEnc natEnc 1
  let mW3 := TM2Spec.comp (TM2Spec.pair mQ mW1) (tmNatMul M)
  let mTwoB2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let mJ1 := TM2Spec.comp (TM2Spec.pair mJ mOne) tmNatAdd
  let mJ1B2 := TM2Spec.comp (TM2Spec.pair mJ1 mB2) (tmNatMul M)
  let mCap := TM2Spec.comp (TM2Spec.pair mJ1B2 mOne) tmNatAdd
  let mDiff := TM2Spec.comp (TM2Spec.pair mX mX0) tmNatSub
  let mRawShift := TM2Spec.comp (TM2Spec.pair mDiff mW3) tmNatDiv
  let mShiftW3 := TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mCap mRawShift) tmNatLt) mCap mRawShift
  let mNumW3 := TM2Spec.comp (TM2Spec.pair mLn mW3) tmNatDiv
  let mRctx := TM2Spec.pair (TM2Spec.pair mR4 (TM2Spec.pair mB2 mTwoB2)) (TM2Spec.pair mShiftW3 mNumW3)
  let mMeta := TM2Spec.pair mQ (TM2Spec.pair mJ mNumW3)
  TM2Spec.pair mRctx mMeta

private lemma hasTSO_tmNatDiv' :
    HasTSO (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => (natEnc p.1).length + 1) tmNatDiv := by
  refine ⟨10 ^ 9, fun p _ => ?_⟩
  dsimp only
  have ht := tmNatDiv_timeOf_le p
  have hs := tmNatDiv_spaceOf_le p
  have ho := natEnc_length_div_le p.1 p.2
  have h1 : 1 ≤ ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 := by nlinarith
  exact ⟨by nlinarith only [ht, h1], by omega, by omega⟩

set_option maxHeartbeats 600000 in
private lemma tmStage4ChanBuildCtx_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (W1 Q B2 R4 J X L x0 W : ℕ),
      1 ≤ W →
      (natEnc W1).length ≤ W → (natEnc Q).length ≤ W → (natEnc B2).length ≤ W →
      (natEnc R4).length ≤ W → (natEnc J).length ≤ W → (natEnc X).length ≤ W →
      (natEnc L).length ≤ W → (natEnc x0).length ≤ W →
      (natEnc (Q * W1)).length ≤ W → (natEnc ((J + 1) * B2 + 1)).length ≤ W →
      let p : Stage4ChanParams := (((W1, Q), (B2, R4)), ((J, X), (L, x0)))
      (tmStage4ChanBuildCtx M).timeOf p ≤ C * (mulTimeBound M (4 * W) + W ^ 2) ∧
      (tmStage4ChanBuildCtx M).spaceOf p ≤ C * (mulTimeBound M (4 * W) * maxPushCount M.tm + W) := by
  rcases hasTSO_tmNatDiv' with ⟨Cdiv, hCdiv⟩
  set Cbase := Cdiv + 1
  refine ⟨10 ^ 9 * Cbase, fun W1 Q B2 R4 J X L x0 W hW hW1L hQL hB2L hR4L hJL hXL hLL hx0L hW3L hCapL => ?_⟩
  dsimp only
  set p : Stage4ChanParams := (((W1, Q), (B2, R4)), ((J, X), (L, x0)))
  set W3 := Q * W1
  set twoB2 := B2 + B2
  set cap := (J + 1) * B2 + 1
  set rawShift := (X - x0) / W3
  set shiftW3 := if decide (cap < rawShift) then cap else rawShift
  set numW3 := L / W3
  set Tm := mulTimeBound M (4 * W)
  set Sm := Tm * maxPushCount M.tm
  set BT := Tm + W ^ 2
  set BS := Sm + W
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := by dsimp only [BT]; omega
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by dsimp only [Cbase]; omega)
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by dsimp only [Cbase]; omega)
  have hTwoB2L : (natEnc twoB2).length ≤ W + 1 := by have := natEnc_length_add_le B2 B2; dsimp only [twoB2]; omega
  have hJ1L : (natEnc (J + 1)).length ≤ W + 1 := by
    have := natEnc_length_add_le J 1
    have : (natEnc 1).length = 1 := by simp [natEnc_length]
    omega
  have hJ1B2L : (natEnc ((J + 1) * B2)).length ≤ W := le_trans (natEnc_length_mono (Nat.le_succ _)) hCapL
  have hDiffL : (natEnc (X - x0)).length ≤ W := le_trans (natEnc_length_sub_le X x0) hXL
  have hRawL : (natEnc rawShift).length ≤ W := le_trans (natEnc_length_div_le (X - x0) W3) hDiffL
  have hShiftL : (natEnc shiftW3).length ≤ W := by dsimp only [shiftW3]; split_ifs <;> assumption
  have hNumL : (natEnc numW3).length ≤ W := le_trans (natEnc_length_div_le L W3) hLL
  have hOneL : (natEnc 1).length = 1 := by simp [natEnc_length]
  have hpL_l : (nat4Enc p.1).length ≤ 30 * W := by simp only [p, nat4Enc, nat2Enc, pairBitEnc_length]; omega
  have hpR_l : (nat4Enc p.2).length ≤ 30 * W := by simp only [p, nat4Enc, nat2Enc, pairBitEnc_length]; omega
  have hPL : (stage4ChanParamsEnc p).length ≤ 100 * W := by
    rw [pairBitEnc_length]; omega
  have hp11_l : (nat2Enc p.1.1).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hp12_l : (nat2Enc p.1.2).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hp21_l : (nat2Enc p.2.1).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hp22_l : (nat2Enc p.2.2).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  -- Submachines
  let mL := TM2Spec.fst nat4Enc nat4Enc
  let mR := TM2Spec.snd nat4Enc nat4Enc
  let mW1 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mQ := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mR4 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mX := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mLn := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mX0 := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mOne := TM2Spec.const stage4ChanParamsEnc natEnc 1
  let mW3 := TM2Spec.comp (TM2Spec.pair mQ mW1) (tmNatMul M)
  let mTwoB2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let mJ1 := TM2Spec.comp (TM2Spec.pair mJ mOne) tmNatAdd
  let mJ1B2 := TM2Spec.comp (TM2Spec.pair mJ1 mB2) (tmNatMul M)
  let mCap := TM2Spec.comp (TM2Spec.pair mJ1B2 mOne) tmNatAdd
  let mDiff := TM2Spec.comp (TM2Spec.pair mX mX0) tmNatSub
  let mRawShift := TM2Spec.comp (TM2Spec.pair mDiff mW3) tmNatDiv
  let mShiftW3 := TM2Spec.cond (TM2Spec.comp (TM2Spec.pair mCap mRawShift) tmNatLt) mCap mRawShift
  let mNumW3 := TM2Spec.comp (TM2Spec.pair mLn mW3) tmNatDiv
  let mRctx := TM2Spec.pair (TM2Spec.pair mR4 (TM2Spec.pair mB2 mTwoB2)) (TM2Spec.pair mShiftW3 mNumW3)
  let mMeta := TM2Spec.pair mQ (TM2Spec.pair mJ mNumW3)
  -- Field extractors
  have ⟨hL_t, hL_s⟩ := tm_fst_ts nat4Enc nat4Enc p hpL_l hpR_l
  have ⟨hR_t, hR_s⟩ := tm_snd_ts nat4Enc nat4Enc p hpL_l hpR_l
  have ⟨h11f_t, h11f_s⟩ := tm_fst_ts nat2Enc nat2Enc p.1 hp11_l hp12_l
  have ⟨h12f_t, h12f_s⟩ := tm_snd_ts nat2Enc nat2Enc p.1 hp11_l hp12_l
  have ⟨h21f_t, h21f_s⟩ := tm_fst_ts nat2Enc nat2Enc p.2 hp21_l hp22_l
  have ⟨h22f_t, h22f_s⟩ := tm_snd_ts nat2Enc nat2Enc p.2 hp21_l hp22_l
  have ⟨h11_t, h11_s⟩ := tm_comp_ts mL (TM2Spec.fst _ _) p hL_t hL_s h11f_t h11f_s hPL hpL_l hp11_l
  have ⟨h12_t, h12_s⟩ := tm_comp_ts mL (TM2Spec.snd _ _) p hL_t hL_s h12f_t h12f_s hPL hpL_l hp12_l
  have ⟨h21_t, h21_s⟩ := tm_comp_ts mR (TM2Spec.fst _ _) p hR_t hR_s h21f_t h21f_s hPL hpR_l hp21_l
  have ⟨h22_t, h22_s⟩ := tm_comp_ts mR (TM2Spec.snd _ _) p hR_t hR_s h22f_t h22f_s hPL hpR_l hp22_l
  have ⟨hW1f_t, hW1f_s⟩ := tm_fst_ts natEnc natEnc p.1.1 hW1L hQL
  have ⟨hQf_t, hQf_s⟩ := tm_snd_ts natEnc natEnc p.1.1 hW1L hQL
  have ⟨hB2f_t, hB2f_s⟩ := tm_fst_ts natEnc natEnc p.1.2 hB2L hR4L
  have ⟨hR4f_t, hR4f_s⟩ := tm_snd_ts natEnc natEnc p.1.2 hB2L hR4L
  have ⟨hJf_t, hJf_s⟩ := tm_fst_ts natEnc natEnc p.2.1 hJL hXL
  have ⟨hXf_t, hXf_s⟩ := tm_snd_ts natEnc natEnc p.2.1 hJL hXL
  have ⟨hLnf_t, hLnf_s⟩ := tm_fst_ts natEnc natEnc p.2.2 hLL hx0L
  have ⟨hX0f_t, hX0f_s⟩ := tm_snd_ts natEnc natEnc p.2.2 hLL hx0L
  have ⟨hW1_t0, hW1_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h11_t h11_s hW1f_t hW1f_s hPL hp11_l hW1L
  have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h11_t h11_s hQf_t hQf_s hPL hp11_l hQL
  have ⟨hB2_t0, hB2_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h12_t h12_s hB2f_t hB2f_s hPL hp12_l hB2L
  have ⟨hR4_t0, hR4_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h12_t h12_s hR4f_t hR4f_s hPL hp12_l hR4L
  have ⟨hJ_t0, hJ_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h21_t h21_s hJf_t hJf_s hPL hp21_l hJL
  have ⟨hX_t0, hX_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h21_t h21_s hXf_t hXf_s hPL hp21_l hXL
  have ⟨hLn_t0, hLn_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h22_t h22_s hLnf_t hLnf_s hPL hp22_l hLL
  have ⟨hX0_t0, hX0_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h22_t h22_s hX0f_t hX0f_s hPL hp22_l hx0L
  have hW1_t : mW1.timeOf p ≤ 8000 * W := by linarith only [hW1_t0, hW]
  have hW1_s : mW1.spaceOf p ≤ 2000 * W := by linarith only [hW1_s0, hW]
  have hQ_t : mQ.timeOf p ≤ 8000 * W := by linarith only [hQ_t0, hW]
  have hQ_s : mQ.spaceOf p ≤ 2000 * W := by linarith only [hQ_s0, hW]
  have hB2_t : mB2.timeOf p ≤ 8000 * W := by linarith only [hB2_t0, hW]
  have hB2_s : mB2.spaceOf p ≤ 2000 * W := by linarith only [hB2_s0, hW]
  have hR4_t : mR4.timeOf p ≤ 8000 * W := by linarith only [hR4_t0, hW]
  have hR4_s : mR4.spaceOf p ≤ 2000 * W := by linarith only [hR4_s0, hW]
  have hJ_t : mJ.timeOf p ≤ 8000 * W := by linarith only [hJ_t0, hW]
  have hJ_s : mJ.spaceOf p ≤ 2000 * W := by linarith only [hJ_s0, hW]
  have hX_t : mX.timeOf p ≤ 8000 * W := by linarith only [hX_t0, hW]
  have hX_s : mX.spaceOf p ≤ 2000 * W := by linarith only [hX_s0, hW]
  have hLn_t : mLn.timeOf p ≤ 8000 * W := by linarith only [hLn_t0, hW]
  have hLn_s : mLn.spaceOf p ≤ 2000 * W := by linarith only [hLn_s0, hW]
  have hX0_t : mX0.timeOf p ≤ 8000 * W := by linarith only [hX0_t0, hW]
  have hX0_s : mX0.spaceOf p ≤ 2000 * W := by linarith only [hX0_s0, hW]
  have ⟨h1_t, h1_s⟩ := tm_const_ts stage4ChanParamsEnc natEnc 1 p hPL (le_of_eq hOneL)
  -- `mW3`
  have hmul_W3 : (tmNatMul M).timeOf (Q, W1) ≤ 100 * Tm + 200 * W ∧
      (tmNatMul M).spaceOf (Q, W1) ≤ 100 * Sm + 200 * W := by
    have ht := tmNatMul_timeOf_le M (Q, W1); have hs := tmNatMul_spaceOf_le M (Q, W1)
    have hmb : M.time ((natEnc Q).length + (natEnc W1).length) ≤ Tm := le_mulTimeBound M (by omega)
    have hsm : M.time ((natEnc Q).length + (natEnc W1).length) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hmb
    exact ⟨by linarith only [ht, hmb, hQL, hW1L, hW], by linarith only [hs, hsm, hQL, hW1L, hW]⟩
  have ⟨hQW_t, hQW_s, hQW_o⟩ := tm_pair_ts mQ mW1 p hQ_t hQ_s hW1_t hW1_s hPL hQL hW1L
  have ⟨hW3_t0, hW3_s0⟩ := tm_comp_ts _ (tmNatMul M) p hQW_t hQW_s hmul_W3.1 hmul_W3.2 hPL hQW_o hW3L
  have hW3_t : mW3.timeOf p ≤ 80000 * BT := by dsimp only [BT]; linarith only [hW3_t0, hW_sq, hW]
  have hW3_s : mW3.spaceOf p ≤ 10000 * BS := by dsimp only [BS]; linarith only [hW3_s0, hW]
  -- `mTwoB2`, `mJ1`, `mJ1B2`, `mCap`, `mDiff`
  have ⟨hBB_t, hBB_s, hBB_o⟩ := tm_pair_ts mB2 mB2 p hB2_t hB2_s hB2_t hB2_s hPL hB2L hB2L
  have hadd1_t : tmNatAdd.timeOf (B2, B2) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (B2, B2); dsimp only at h; omega
  have hadd1_s : tmNatAdd.spaceOf (B2, B2) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (B2, B2); dsimp only at h; omega
  have ⟨h2B_t0, h2B_s0⟩ := tm_comp_ts _ tmNatAdd p hBB_t hBB_s hadd1_t hadd1_s hPL hBB_o hTwoB2L
  have h2B_t : mTwoB2.timeOf p ≤ 80000 * W := by linarith only [h2B_t0, hW]
  have h2B_s : mTwoB2.spaceOf p ≤ 10000 * W := by linarith only [h2B_s0, hW]
  have ⟨hJ1p_t, hJ1p_s, hJ1p_o⟩ := tm_pair_ts mJ mOne p hJ_t hJ_s h1_t h1_s hPL hJL (le_of_eq hOneL)
  have hadd2_t : tmNatAdd.timeOf (J, 1) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (J, 1); dsimp only at h; omega
  have hadd2_s : tmNatAdd.spaceOf (J, 1) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (J, 1); dsimp only at h; omega
  have ⟨hJ1_t0, hJ1_s0⟩ := tm_comp_ts _ tmNatAdd p hJ1p_t hJ1p_s hadd2_t hadd2_s hPL hJ1p_o hJ1L
  have hJ1_t : mJ1.timeOf p ≤ 80000 * W := by linarith only [hJ1_t0, hW]
  have hJ1_s : mJ1.spaceOf p ≤ 10000 * W := by linarith only [hJ1_s0, hW]
  have hmul_JB : (tmNatMul M).timeOf (J + 1, B2) ≤ 100 * Tm + 300 * W ∧
      (tmNatMul M).spaceOf (J + 1, B2) ≤ 100 * Sm + 300 * W := by
    have ht := tmNatMul_timeOf_le M (J + 1, B2); have hs := tmNatMul_spaceOf_le M (J + 1, B2)
    have hmb : M.time ((natEnc (J + 1)).length + (natEnc B2).length) ≤ Tm := le_mulTimeBound M (by omega)
    have hsm : M.time ((natEnc (J + 1)).length + (natEnc B2).length) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hmb
    exact ⟨by linarith only [ht, hmb, hJ1L, hB2L, hW], by linarith only [hs, hsm, hJ1L, hB2L, hW]⟩
  have ⟨hJBp_t, hJBp_s, hJBp_o⟩ := tm_pair_ts mJ1 mB2 p hJ1_t hJ1_s hB2_t hB2_s hPL hJ1L hB2L
  have ⟨hJB_t0, hJB_s0⟩ := tm_comp_ts _ (tmNatMul M) p hJBp_t hJBp_s hmul_JB.1 hmul_JB.2 hPL hJBp_o hJ1B2L
  have hJB_t : mJ1B2.timeOf p ≤ 4 * 10 ^ 5 * BT := by dsimp only [BT]; linarith only [hJB_t0, hW_sq, hW]
  have hJB_s : mJ1B2.spaceOf p ≤ 20000 * BS := by dsimp only [BS]; linarith only [hJB_s0, hW]
  have ⟨hCp_t, hCp_s, hCp_o⟩ := tm_pair_ts mJ1B2 mOne p hJB_t hJB_s h1_t h1_s hPL hJ1B2L (le_of_eq hOneL)
  have hadd3_t : tmNatAdd.timeOf ((J + 1) * B2, 1) ≤ 60 * W := by have h := tmNatAdd_timeOf_le ((J + 1) * B2, 1); dsimp only at h; omega
  have hadd3_s : tmNatAdd.spaceOf ((J + 1) * B2, 1) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le ((J + 1) * B2, 1); dsimp only at h; omega
  have ⟨hCap_t0, hCap_s0⟩ := tm_comp_ts _ tmNatAdd p hCp_t hCp_s hadd3_t hadd3_s hPL hCp_o hCapL
  have hCap_t : mCap.timeOf p ≤ 3 * 10 ^ 6 * BT := by linarith only [hCap_t0, hW_BT, h1_BT]
  have hCap_s : mCap.spaceOf p ≤ 50000 * BS := by linarith only [hCap_s0, hW_BS, h1_BS]
  have ⟨hDp_t, hDp_s, hDp_o⟩ := tm_pair_ts mX mX0 p hX_t hX_s hX0_t hX0_s hPL hXL hx0L
  have hsub_t : tmNatSub.timeOf (X, x0) ≤ 60 * W := by have h := tmNatSub_timeOf_le (X, x0); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (X, x0) ≤ 60 * W := by have h := tmNatSub_spaceOf_le (X, x0); dsimp only at h; omega
  have ⟨hDiff_t0, hDiff_s0⟩ := tm_comp_ts _ tmNatSub p hDp_t hDp_s hsub_t hsub_s hPL hDp_o hDiffL
  have hDiff_t : mDiff.timeOf p ≤ 80000 * W := by linarith only [hDiff_t0, hW]
  have hDiff_s : mDiff.spaceOf p ≤ 10000 * W := by linarith only [hDiff_s0, hW]
  -- `mRawShift`, `mShiftW3`, `mNumW3`
  have hdiv1 := hCdiv (X - x0, W3) trivial; dsimp only at hdiv1
  have hdiv1_t : tmNatDiv.timeOf (X - x0, W3) ≤ 9 * (Cbase * BT) := by
    have h1 : ((natEnc (X - x0)).length + (natEnc W3).length + 1) ^ 2 ≤ (3 * W) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 : Cdiv * (9 * W ^ 2) ≤ Cbase * (9 * BT) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by dsimp only [BT]; omega)
    have h4 : Cbase * (9 * BT) = 9 * (Cbase * BT) := by ring
    exact le_trans hdiv1.1 (le_trans (Nat.mul_le_mul_left Cdiv (h2 ▸ h1)) (h4 ▸ h3))
  have hdiv1_s : tmNatDiv.spaceOf (X - x0, W3) ≤ 3 * (Cbase * BS) := by
    have h1 : (natEnc (X - x0)).length + (natEnc W3).length + 1 ≤ 3 * BS := by linarith only [hDiffL, hW3L, hW_BS, hW]
    have h2 : Cdiv * (3 * BS) ≤ Cbase * (3 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h3 : Cbase * (3 * BS) = 3 * (Cbase * BS) := by ring
    exact le_trans hdiv1.2.1 (le_trans (Nat.mul_le_mul_left Cdiv h1) (h3 ▸ h2))
  have ⟨hRSp_t, hRSp_s, hRSp_o⟩ := tm_pair_ts mDiff mW3 p hDiff_t hDiff_s hW3_t hW3_s hPL hDiffL hW3L
  have ⟨hRS_t0, hRS_s0⟩ := tm_comp_ts _ tmNatDiv p hRSp_t hRSp_s hdiv1_t hdiv1_s hPL hRSp_o hRawL
  have hRS_t : mRawShift.timeOf p ≤ 8 * 10 ^ 5 * (Cbase * BT) := by linarith only [hRS_t0, hW_BT, hBT_C, h1_BT]
  have hRS_s : mRawShift.spaceOf p ≤ 30000 * (Cbase * BS) := by linarith only [hRS_s0, hBS_C, hW_BS, h1_BS]
  have ⟨hCmpP_t, hCmpP_s, hCmpP_o⟩ := tm_pair_ts mCap mRawShift p hCap_t hCap_s hRS_t hRS_s hPL hCapL hRawL
  have hlt_t : tmNatLt.timeOf (cap, rawShift) ≤ 60 * W := by have h := tmNatLt_timeOf_le (cap, rawShift); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (cap, rawShift) ≤ 60 * W := by have h := tmNatLt_spaceOf_le (cap, rawShift); dsimp only at h; omega
  have hboolL : (boolBitEnc (decide (cap < rawShift))).length ≤ 1 := by simp [boolBitEnc]
  have ⟨hCmp_t0, hCmp_s0⟩ := tm_comp_ts _ tmNatLt p hCmpP_t hCmpP_s hlt_t hlt_s hPL hCmpP_o hboolL
  have hCmp_t : (TM2Spec.comp (TM2Spec.pair mCap mRawShift) tmNatLt).timeOf p ≤ 20 * 10 ^ 6 * (Cbase * BT) := by
    linarith only [hCmp_t0, hW_BT, hBT_C, h1_BT]
  have hCmp_s : (TM2Spec.comp (TM2Spec.pair mCap mRawShift) tmNatLt).spaceOf p ≤ 10 ^ 5 * (Cbase * BS) := by
    linarith only [hCmp_s0, hBS_C, hW_BS, h1_BS]
  have hBr_t : (if decide (cap < rawShift) then mCap.timeOf p else mRawShift.timeOf p) ≤ 3 * 10 ^ 6 * (Cbase * BT) := by
    split_ifs <;> linarith only [hCap_t, hRS_t, hBT_C]
  have hBr_s : (if decide (cap < rawShift) then mCap.spaceOf p else mRawShift.spaceOf p) ≤ 50000 * (Cbase * BS) := by
    split_ifs <;> linarith only [hCap_s, hRS_s, hBS_C]
  have ⟨hSW_t0, hSW_s0⟩ := tm_cond_ts (TM2Spec.comp (TM2Spec.pair mCap mRawShift) tmNatLt) mCap mRawShift p
    hCmp_t hCmp_s hBr_t hBr_s hPL hShiftL
  have hSW_t : mShiftW3.timeOf p ≤ 60 * 10 ^ 6 * (Cbase * BT) := by linarith only [hSW_t0, hW_BT, hBT_C, h1_BT]
  have hSW_s : mShiftW3.spaceOf p ≤ 2 * 10 ^ 5 * (Cbase * BS) := by linarith only [hSW_s0, hBS_C, hW_BS, h1_BS]
  -- `mNumW3`
  have hdiv2 := hCdiv (L, W3) trivial; dsimp only at hdiv2
  have hdiv2_t : tmNatDiv.timeOf (L, W3) ≤ 9 * (Cbase * BT) := by
    have h1 : ((natEnc L).length + (natEnc W3).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 : Cdiv * (9 * W ^ 2) ≤ Cbase * (9 * BT) := Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by dsimp only [BT]; omega)
    have h4 : Cbase * (9 * BT) = 9 * (Cbase * BT) := by ring
    exact le_trans hdiv2.1 (le_trans (Nat.mul_le_mul_left Cdiv (h2 ▸ h1)) (h4 ▸ h3))
  have hdiv2_s : tmNatDiv.spaceOf (L, W3) ≤ 3 * (Cbase * BS) := by
    have h1 : (natEnc L).length + (natEnc W3).length + 1 ≤ 3 * BS := by linarith only [hLL, hW3L, hW_BS, hW]
    have h2 : Cdiv * (3 * BS) ≤ Cbase * (3 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h3 : Cbase * (3 * BS) = 3 * (Cbase * BS) := by ring
    exact le_trans hdiv2.2.1 (le_trans (Nat.mul_le_mul_left Cdiv h1) (h3 ▸ h2))
  have ⟨hNWp_t, hNWp_s, hNWp_o⟩ := tm_pair_ts mLn mW3 p hLn_t hLn_s hW3_t hW3_s hPL hLL hW3L
  have ⟨hNW_t0, hNW_s0⟩ := tm_comp_ts _ tmNatDiv p hNWp_t hNWp_s hdiv2_t hdiv2_s hPL hNWp_o hNumL
  have hNW_t : mNumW3.timeOf p ≤ 5 * 10 ^ 5 * (Cbase * BT) := by linarith only [hNW_t0, hW_BT, hBT_C, h1_BT]
  have hNW_s : mNumW3.spaceOf p ≤ 25000 * (Cbase * BS) := by linarith only [hNW_s0, hBS_C, hW_BS, h1_BS]
  -- Assemble `mRctx` and `mMeta`
  have ⟨hB22_t, hB22_s, hB22_o⟩ := tm_pair_ts mB2 mTwoB2 p hB2_t hB2_s h2B_t h2B_s hPL hB2L hTwoB2L
  have ⟨hFc_t, hFc_s, hFc_o⟩ := tm_pair_ts mR4 _ p hR4_t hR4_s hB22_t hB22_s hPL hR4L hB22_o
  have ⟨hSN_t, hSN_s, hSN_o⟩ := tm_pair_ts mShiftW3 mNumW3 p hSW_t hSW_s hNW_t hNW_s hPL hShiftL hNumL
  have ⟨hRc_t, hRc_s, hRc_o⟩ := tm_pair_ts _ _ p hFc_t hFc_s hSN_t hSN_s hPL hFc_o hSN_o
  have ⟨hJN_t, hJN_s, hJN_o⟩ := tm_pair_ts mJ mNumW3 p hJ_t hJ_s hNW_t hNW_s hPL hJL hNumL
  have ⟨hMt_t, hMt_s, hMt_o⟩ := tm_pair_ts mQ _ p hQ_t hQ_s hJN_t hJN_s hPL hQL hJN_o
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mRctx mMeta p hRc_t hRc_s hMt_t hMt_s hPL hRc_o hMt_o
  -- Note: `hSW_t` is `60 * 10^6`, `hAll_t` is ~`500 * 10^6` — fits inside `10 ^ 9`!
  have hdistT : 10 ^ 9 * Cbase * BT = 10 ^ 9 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 9 * Cbase * BS = 10 ^ 9 * (Cbase * BS) := by ring
  exact ⟨by dsimp only [tmStage4ChanBuildCtx]; linarith only [hAll_t, hdistT, hW_BT, hBT_C, h1_BT],
         by dsimp only [tmStage4ChanBuildCtx]; linarith only [hAll_s, hdistS, hBS_C, hW_BS, h1_BS]⟩

attribute [irreducible] tmStage4ChanBuildCtx

private lemma stage4ChannelFn_eq_comp (a : Stage4ChanIn) :
    (let ctxs := stage4ChanBuildCtxFn a.1
     let rctx := ctxs.1; let Q := ctxs.2.1; let J := ctxs.2.2.1; let numW3 := ctxs.2.2.2
     let rows := chunkExactFast (Q + Q) J a.2
     let rows0 := (rows.drop 0).take Q
     let rows1 := (rows.drop Q).take Q
     let outRows := listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p))
       rctx (rows0.zip rows1)
     if decide (numW3 = 0) then [] else matTransposeD false Q numW3 outRows.flatten) =
    stage4ChannelFn a := rfl

/-- **Top-Level Stage 4 Channel `TM2Spec` (`tmStage4Channel M`):**
Chunks `I_t` (`2 Q J` integers), folds & clips each matched `(row_r, row_{r+Q})` pair with a
rolling `B₂`-bit overlap buffer, XORs them, flattens, and transposes `(Q, numW3) ↦ (numW3, Q)`. -/
noncomputable def tmStage4Channel
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage4ChanInEnc (listBitEnc boolBitEnc) stage4ChannelFn :=
  let mP := TM2Spec.fst stage4ChanParamsEnc (listBitEnc natEnc)
  let mI := TM2Spec.snd stage4ChanParamsEnc (listBitEnc natEnc)
  let mCtxs := TM2Spec.comp mP (tmStage4ChanBuildCtx M)
  let mRctx := TM2Spec.comp mCtxs (TM2Spec.fst stage4RowCtxEnc (pairBitEnc natEnc nat2Enc))
  let mMeta := TM2Spec.comp mCtxs (TM2Spec.snd stage4RowCtxEnc (pairBitEnc natEnc nat2Enc))
  let mQ := TM2Spec.comp mMeta (TM2Spec.fst natEnc nat2Enc)
  let mJ := TM2Spec.comp (TM2Spec.comp mMeta (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mNumW3 := TM2Spec.comp (TM2Spec.comp mMeta (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mZero := TM2Spec.const stage4ChanInEnc natEnc 0
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mRows := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2Q mJ) mI) (tmListChunkFast natEnc M)
  let mRows0 := TM2Spec.comp (TM2Spec.pair mZero (TM2Spec.pair mQ mRows)) (tmListSlice (listBitEnc natEnc))
  let mRows1 := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.pair mQ mRows)) (tmListSlice (listBitEnc natEnc))
  let mZip := TM2Spec.comp (TM2Spec.pair mRows0 mRows1) (tmZipList (listBitEnc natEnc) (listBitEnc natEnc))
  let mOutRows := TM2Spec.comp (TM2Spec.pair mRctx mZip)
    (tmListScanMap stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (listBitEnc boolBitEnc)
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) tmStage4PairRowStep)
  let mFlat := TM2Spec.comp mOutRows (tmListFlatten boolBitEnc)
  let mIsZero := TM2Spec.comp (TM2Spec.pair mNumW3 mZero) tmNatEq
  let mNil := TM2Spec.const stage4ChanInEnc (listBitEnc boolBitEnc) []
  let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQ mNumW3) mFlat) (tmFloydTransposeTyped boolBitEnc false M)
  tmSpecCongr (TM2Spec.cond mIsZero mNil mTrans) stage4ChannelFn_eq_comp

set_option maxHeartbeats 1200000 in
/-- **Time & Space Bounds for Stage 4 Channel (`tmStage4Channel M`):**
- Time: `O(Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * (|B2| + 1) + (numW3 + 1) * (|numW3| + 1)) +
    (Q * J * W + Q * numW3 + Q * mulTimeBound M (4 * W)) * (|Q| + |numW3| + 2) + W^2)`
- Space: `O(Q * J * W + J * B2 + Q * numW3 + R4 + mulTimeBound M (4 * W) * maxPushCount M.tm)`. -/
theorem tmStage4Channel_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (W1 Q B2 R4 J X L x0 W : ℕ) (I_vals : List ℕ),
      1 ≤ Q → 1 ≤ B2 → 1 ≤ J → 1 ≤ W →
      I_vals.length = 2 * Q * J →
      (natEnc W1).length ≤ W → (natEnc Q).length ≤ W → (natEnc B2).length ≤ W →
      (natEnc R4).length ≤ W → (natEnc J).length ≤ W → (natEnc X).length ≤ W →
      (natEnc L).length ≤ W → (natEnc x0).length ≤ W →
      (natEnc (Q * W1)).length ≤ W → (natEnc ((J + 1) * B2 + 1)).length ≤ W →
      (∀ x ∈ I_vals, (natEnc x).length ≤ W) →
      let q : Stage4ChanIn := ((((W1, Q), (B2, R4)), ((J, X), (L, x0))), I_vals)
      let numW3 := L / (Q * W1)
      let logQ := (natEnc Q).length + 2
      (tmStage4Channel M).timeOf q ≤
        C * (Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) +
          numW3 + 1) +
          (Q * J * W + Q * numW3 + Q * mulTimeBound M (4 * W)) * logQ + W ^ 2) ∧
      (tmStage4Channel M).spaceOf q ≤
        C * (Q * J * W + J * B2 + Q * numW3 + R4 + mulTimeBound M (4 * W) * maxPushCount M.tm) := by
  rcases tmStage4ChanBuildCtx_bounds M with ⟨Cbc, hCbc⟩
  rcases tmStage4PairRow_bounds with ⟨Cpr, hCpr⟩
  rcases hasTSOOn_tmListChunkFast natEnc M with ⟨Cchk, hCchk⟩
  rcases hasTSOOn_tmFloydTransposeTyped boolBitEnc false M with ⟨Ctr, hCtr⟩
  rcases hasTSO_tmListFlatten boolBitEnc with ⟨Cfl, hCfl⟩
  set Cbase := Cbc + Cpr + Cchk + Ctr + Cfl + 1
  refine ⟨10 ^ 11 * Cbase, fun W1 Q B2 R4 J X L x0 W I_vals hQ hB2 hJ hW hIlen
      hW1L hQL hB2L hR4L hJL hXL hLL hx0L hW3L hCapL hIel => ?_⟩
  dsimp only
  set p : Stage4ChanParams := (((W1, Q), (B2, R4)), ((J, X), (L, x0)))
  set q : Stage4ChanIn := (p, I_vals)
  set W3 := Q * W1
  set twoB2 := B2 + B2
  set cap := (J + 1) * B2 + 1
  set rawShift := (X - x0) / W3
  set shiftW3 := if decide (cap < rawShift) then cap else rawShift
  set numW3 := L / W3
  set rctx : Stage4RowCtx := ((R4, (B2, twoB2)), (shiftW3, numW3))
  set logQ := (natEnc Q).length + 2
  set Tm := mulTimeBound M (4 * W)
  set Sm := Tm * maxPushCount M.tm
  set BT := Q * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) +
      numW3 + 1) +
    (Q * J * W + Q * numW3 + Q * Tm) * logQ + W ^ 2
  set BS := Q * J * W + J * B2 + Q * numW3 + R4 + Sm
  have h1_Cbase : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hQJ_pos : 1 ≤ Q * J := Nat.mul_pos hQ hJ
  have hQJW_pos : 1 ≤ Q * J * W := Nat.mul_pos hQJ_pos hW
  have hW_QJW : W ≤ Q * J * W := Nat.le_mul_of_pos_left W hQJ_pos
  have hJW_QJW : J * W ≤ Q * J * W := by
    calc J * W = 1 * (J * W) := (one_mul _).symm
      _ ≤ Q * (J * W) := Nat.mul_le_mul_right _ hQ
      _ = Q * J * W := by ring
  have hQ_QJW : Q ≤ Q * J * W := by
    calc Q = Q * 1 := (mul_one Q).symm
      _ ≤ Q * (J * W) := Nat.mul_le_mul_left Q (Nat.mul_pos hJ hW)
      _ = Q * J * W := by ring
  have hQJW_BT : Q * J * W ≤ BT := by
    have h1 : Q * J * W ≤ (Q * J * W + Q * numW3 + Q * Tm) * logQ :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [logQ]; omega))
    dsimp only [BT]; omega
  have hQnum_BT : Q * numW3 ≤ BT := by
    have h1 : Q * numW3 ≤ (Q * J * W + Q * numW3 + Q * Tm) * logQ :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [logQ]; omega))
    dsimp only [BT]; omega
  have hTm_BT : Tm ≤ BT := by
    have h1 : Tm ≤ Q * Tm := Nat.le_mul_of_pos_left Tm hQ
    have h2 : Q * Tm ≤ (Q * J * W + Q * numW3 + Q * Tm) * logQ :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by dsimp only [logQ]; omega))
    dsimp only [BT]; omega
  have hWsq_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := by linarith only [hQJW_pos, hQJW_BT]
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT h1_Cbase
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS h1_Cbase
  have hQnum_BS : Q * numW3 ≤ BS := by dsimp only [BS]; omega
  have hQJW_BS : Q * J * W ≤ BS := by dsimp only [BS]; omega
  have hJB2_BS : J * B2 ≤ BS := by dsimp only [BS]; omega
  -- Bit lengths
  have hTwoB2L : (natEnc twoB2).length ≤ W + 1 := by have := natEnc_length_add_le B2 B2; dsimp only [twoB2]; omega
  have h2QL : (natEnc (Q + Q)).length ≤ W + 1 := by have := natEnc_length_add_le Q Q; omega
  have hRawL : (natEnc rawShift).length ≤ W :=
    le_trans (natEnc_length_div_le (X - x0) W3) (le_trans (natEnc_length_sub_le X x0) hXL)
  have hShiftL : (natEnc shiftW3).length ≤ W := by dsimp only [shiftW3]; split_ifs <;> assumption
  have hNumL : (natEnc numW3).length ≤ W := le_trans (natEnc_length_div_le L W3) hLL
  have hShift_le : shiftW3 ≤ (J + 1) * B2 + 1 := by
    dsimp only [shiftW3, cap]; split_ifs with h
    · exact le_rfl
    · have : ¬ cap < rawShift := by intro hlt; exact h (decide_eq_true hlt)
      dsimp only [cap] at this; omega
  have hPL : (stage4ChanParamsEnc p).length ≤ 100 * W := by
    simp only [stage4ChanParamsEnc, p, nat4Enc, nat2Enc, pairBitEnc_length]; omega
  have hIL : (listBitEnc natEnc I_vals).length ≤ 8 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W I_vals hIel
    rw [hIlen] at h1
    have h2 : 2 * Q * J * (2 * W + 2) ≤ 2 * Q * J * (4 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * Q * J * (4 * W) = 8 * (Q * J * W) := by ring
    omega
  have hInL : (stage4ChanInEnc q).length ≤ 210 * (Q * J * W) := by
    rw [pairBitEnc_length]; dsimp only [q]; linarith only [hPL, hIL, hW_QJW, hQJW_pos]
  have hRctxL : (stage4RowCtxEnc rctx).length ≤ 40 * W := by
    simp only [stage4RowCtxEnc, stage4FoldCtxEnc, rctx, nat2Enc, pairBitEnc_length]; omega
  have hMetaL : (pairBitEnc natEnc nat2Enc (Q, (J, numW3))).length ≤ 15 * W := by
    simp only [nat2Enc, pairBitEnc_length]; omega
  have hCtxsL : (pairBitEnc stage4RowCtxEnc (pairBitEnc natEnc nat2Enc) (rctx, (Q, (J, numW3)))).length ≤ 100 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  -- Chunked rows
  have h2Q : Q + Q = 2 * Q := by ring
  set rows := chunkExactFast (Q + Q) J I_vals
  have hrows_eq : rows = chunkExact (2 * Q) J I_vals := by
    dsimp only [rows]; rw [h2Q, chunkExactFast_eq_chunkExact I_vals hIlen]
  have hrows_len : rows.length = 2 * Q := by rw [hrows_eq, chunkExact_length]
  have hrows_el : ∀ r ∈ rows, r.length = J ∧ ∀ x ∈ r, (natEnc x).length ≤ W := by
    intro r hr; rw [hrows_eq] at hr
    rcases List.mem_map.mp hr with ⟨idx, hidx, rfl⟩
    have hidx' : idx < 2 * Q := List.mem_range.mp hidx
    refine ⟨?_, fun x hx => hIel x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
    rw [List.length_take, List.length_drop, hIlen]
    have h1 : (idx + 1) * J ≤ 2 * Q * J := Nat.mul_le_mul_right J (by omega)
    have h2 : (idx + 1) * J = idx * J + J := by ring
    omega
  have hrows_L : (listBitEnc (listBitEnc natEnc) rows).length ≤ 20 * (Q * J * W) := by
    have hr_l : ∀ r ∈ rows, (listBitEnc natEnc r).length ≤ 4 * (J * W) := fun r hr => by
      have h1 := listBitEnc_length_le_uniform natEnc W r (hrows_el r hr).2
      rw [(hrows_el r hr).1] at h1
      have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
      have h3 : J * (4 * W) = 4 * (J * W) := by ring
      omega
    have h1 := listBitEnc_length_le_uniform (listBitEnc natEnc) (4 * (J * W)) rows hr_l
    rw [hrows_len] at h1
    have h2 : 2 * Q * (2 * (4 * (J * W)) + 2) ≤ 2 * Q * (10 * (J * W)) :=
      Nat.mul_le_mul_left _ (by have : 1 ≤ J * W := Nat.mul_pos hJ hW; omega)
    have h3 : 2 * Q * (10 * (J * W)) = 20 * (Q * J * W) := by ring
    omega
  set rows0 := (rows.drop 0).take Q
  set rows1 := (rows.drop Q).take Q
  have hrows0_len : rows0.length = Q := by simp [rows0, hrows_len]; omega
  have hrows1_len : rows1.length = Q := by simp [rows1, hrows_len]; omega
  have hrows0_L : (listBitEnc (listBitEnc natEnc) rows0).length ≤ 20 * (Q * J * W) := by
    have h1 : ∀ r ∈ rows0, (listBitEnc natEnc r).length ≤ 4 * (J * W) := fun r hr => by
      have hr' := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      have h1 := listBitEnc_length_le_uniform natEnc W r (hrows_el r hr').2
      rw [(hrows_el r hr').1] at h1
      have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
      have h3 : J * (4 * W) = 4 * (J * W) := by ring
      omega
    have h2 := listBitEnc_length_le_uniform (listBitEnc natEnc) (4 * (J * W)) rows0 h1
    rw [hrows0_len] at h2
    have h3 : Q * (2 * (4 * (J * W)) + 2) ≤ Q * (10 * (J * W)) :=
      Nat.mul_le_mul_left Q (by have : 1 ≤ J * W := Nat.mul_pos hJ hW; omega)
    have h4 : Q * (10 * (J * W)) = 10 * (Q * J * W) := by ring
    omega
  have hrows1_L : (listBitEnc (listBitEnc natEnc) rows1).length ≤ 20 * (Q * J * W) := by
    have h1 : ∀ r ∈ rows1, (listBitEnc natEnc r).length ≤ 4 * (J * W) := fun r hr => by
      have hr' := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      have h1 := listBitEnc_length_le_uniform natEnc W r (hrows_el r hr').2
      rw [(hrows_el r hr').1] at h1
      have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
      have h3 : J * (4 * W) = 4 * (J * W) := by ring
      omega
    have h2 := listBitEnc_length_le_uniform (listBitEnc natEnc) (4 * (J * W)) rows1 h1
    rw [hrows1_len] at h2
    have h3 : Q * (2 * (4 * (J * W)) + 2) ≤ Q * (10 * (J * W)) :=
      Nat.mul_le_mul_left Q (by have : 1 ≤ J * W := Nat.mul_pos hJ hW; omega)
    have h4 : Q * (10 * (J * W)) = 10 * (Q * J * W) := by ring
    omega
  set zp := rows0.zip rows1
  have hzp_len : zp.length = Q := by simp [zp, hrows0_len, hrows1_len]
  have hzp_L : (listBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) zp).length ≤ 100 * (Q * J * W) := by
    have h := listBitEnc_zip_length_le (listBitEnc natEnc) (listBitEnc natEnc) rows0 rows1
    linarith only [h, hrows0_L, hrows1_L, hQJW_pos]
  -- Submachines matching `tmStage4Channel M`
  let mP := TM2Spec.fst stage4ChanParamsEnc (listBitEnc natEnc)
  let mI := TM2Spec.snd stage4ChanParamsEnc (listBitEnc natEnc)
  let mCtxs := TM2Spec.comp mP (tmStage4ChanBuildCtx M)
  let mRctx := TM2Spec.comp mCtxs (TM2Spec.fst stage4RowCtxEnc (pairBitEnc natEnc nat2Enc))
  let mMeta := TM2Spec.comp mCtxs (TM2Spec.snd stage4RowCtxEnc (pairBitEnc natEnc nat2Enc))
  let mQ := TM2Spec.comp mMeta (TM2Spec.fst natEnc nat2Enc)
  let mJ := TM2Spec.comp (TM2Spec.comp mMeta (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mNumW3 := TM2Spec.comp (TM2Spec.comp mMeta (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mZero := TM2Spec.const stage4ChanInEnc natEnc 0
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mRows := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2Q mJ) mI) (tmListChunkFast natEnc M)
  let mRows0 := TM2Spec.comp (TM2Spec.pair mZero (TM2Spec.pair mQ mRows)) (tmListSlice (listBitEnc natEnc))
  let mRows1 := TM2Spec.comp (TM2Spec.pair mQ (TM2Spec.pair mQ mRows)) (tmListSlice (listBitEnc natEnc))
  let mZip := TM2Spec.comp (TM2Spec.pair mRows0 mRows1) (tmZipList (listBitEnc natEnc) (listBitEnc natEnc))
  let mOutRows := TM2Spec.comp (TM2Spec.pair mRctx mZip)
    (tmListScanMap stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (listBitEnc boolBitEnc)
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) tmStage4PairRowStep)
  let mFlat := TM2Spec.comp mOutRows (tmListFlatten boolBitEnc)
  let mIsZero := TM2Spec.comp (TM2Spec.pair mNumW3 mZero) tmNatEq
  let mNil := TM2Spec.const stage4ChanInEnc (listBitEnc boolBitEnc) []
  let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mQ mNumW3) mFlat) (tmFloydTransposeTyped boolBitEnc false M)
  -- 1. Context & metadata extraction
  have ⟨hP_t, hP_s⟩ := tm_fst_ts stage4ChanParamsEnc (listBitEnc natEnc) q hPL hIL
  have ⟨hI_t, hI_s⟩ := tm_snd_ts stage4ChanParamsEnc (listBitEnc natEnc) q hPL hIL
  have hBC := hCbc W1 Q B2 R4 J X L x0 W hW hW1L hQL hB2L hR4L hJL hXL hLL hx0L hW3L hCapL; dsimp only at hBC
  have hBC_t : (tmStage4ChanBuildCtx M).timeOf p ≤ 2 * (Cbase * BT) := by
    have h1 : Cbc * (Tm + W ^ 2) ≤ Cbase * (2 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hTm_BT, hWsq_BT])
    have h2 : Cbase * (2 * BT) = 2 * (Cbase * BT) := by ring
    exact le_trans hBC.1 (h2 ▸ h1)
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have hBC_s : (tmStage4ChanBuildCtx M).spaceOf p ≤ 2 * (Cbase * BS) := by
    have h1 : Cbc * (Sm + W) ≤ Cbase * (2 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hSm_BS, hW_QJW, hQJW_BS])
    have h2 : Cbase * (2 * BS) = 2 * (Cbase * BS) := by ring
    exact le_trans hBC.2 (h2 ▸ h1)
  have ⟨hCx_t0, hCx_s0⟩ := tm_comp_ts mP (tmStage4ChanBuildCtx M) q hP_t hP_s hBC_t hBC_s hInL hPL hCtxsL
  have hCx_t : mCtxs.timeOf q ≤ 3000 * (Cbase * BT) := by linarith only [hCx_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hCx_s : mCtxs.spaceOf q ≤ 2000 * (Cbase * BS) := by linarith only [hCx_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have ⟨hRcF_t, hRcF_s⟩ := tm_fst_ts stage4RowCtxEnc (pairBitEnc natEnc nat2Enc) (rctx, (Q, (J, numW3))) hRctxL hMetaL
  have ⟨hMtF_t, hMtF_s⟩ := tm_snd_ts stage4RowCtxEnc (pairBitEnc natEnc nat2Enc) (rctx, (Q, (J, numW3))) hRctxL hMetaL
  have ⟨hRc_t0, hRc_s0⟩ := tm_comp_ts mCtxs (TM2Spec.fst _ _) q hCx_t hCx_s hRcF_t hRcF_s hInL hCtxsL hRctxL
  have ⟨hMt_t0, hMt_s0⟩ := tm_comp_ts mCtxs (TM2Spec.snd _ _) q hCx_t hCx_s hMtF_t hMtF_s hInL hCtxsL hMetaL
  have hRc_t : mRctx.timeOf q ≤ 8000 * (Cbase * BT) := by linarith only [hRc_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hRc_s : mRctx.spaceOf q ≤ 3000 * (Cbase * BS) := by linarith only [hRc_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have hMt_t : mMeta.timeOf q ≤ 8000 * (Cbase * BT) := by linarith only [hMt_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hMt_s : mMeta.spaceOf q ≤ 3000 * (Cbase * BS) := by linarith only [hMt_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have hJNL : (nat2Enc (J, numW3)).length ≤ 5 * W := by simp only [nat2Enc, pairBitEnc_length]; omega
  have ⟨hQf_t, hQf_s⟩ := tm_fst_ts natEnc nat2Enc (Q, (J, numW3)) hQL hJNL
  have ⟨hJNf_t, hJNf_s⟩ := tm_snd_ts natEnc nat2Enc (Q, (J, numW3)) hQL hJNL
  have ⟨hJf_t, hJf_s⟩ := tm_fst_ts natEnc natEnc (J, numW3) hJL hNumL
  have ⟨hNf_t, hNf_s⟩ := tm_snd_ts natEnc natEnc (J, numW3) hJL hNumL
  have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts mMeta (TM2Spec.fst _ _) q hMt_t hMt_s hQf_t hQf_s hInL hMetaL hQL
  have ⟨hJN_t0, hJN_s0⟩ := tm_comp_ts mMeta (TM2Spec.snd _ _) q hMt_t hMt_s hJNf_t hJNf_s hInL hMetaL hJNL
  have ⟨hJ_t0, hJ_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) q hJN_t0 hJN_s0 hJf_t hJf_s hInL hJNL hJL
  have ⟨hN_t0, hN_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) q hJN_t0 hJN_s0 hNf_t hNf_s hInL hJNL hNumL
  have hQ_t : mQ.timeOf q ≤ 20000 * (Cbase * BT) := by linarith only [hQ_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hQ_s : mQ.spaceOf q ≤ 4000 * (Cbase * BS) := by linarith only [hQ_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have hJ_t : mJ.timeOf q ≤ 40000 * (Cbase * BT) := by linarith only [hJ_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hJ_s : mJ.spaceOf q ≤ 6000 * (Cbase * BS) := by linarith only [hJ_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have hN_t : mNumW3.timeOf q ≤ 40000 * (Cbase * BT) := by linarith only [hN_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hN_s : mNumW3.spaceOf q ≤ 6000 * (Cbase * BS) := by linarith only [hN_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have h0L : (natEnc 0).length ≤ 1 := by simp [natEnc_zero]
  have ⟨h0_t, h0_s⟩ := tm_const_ts stage4ChanInEnc natEnc 0 q hInL h0L
  -- 2. `m2Q`, `mRows`, `mRows0`, `mRows1`, `mZip`
  have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ q hQ_t hQ_s hQ_t hQ_s hInL hQL hQL
  have haddQ_t : tmNatAdd.timeOf (Q, Q) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (Q, Q); dsimp only at h; omega
  have haddQ_s : tmNatAdd.spaceOf (Q, Q) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (Q, Q); dsimp only at h; omega
  have ⟨h2Q_t0, h2Q_s0⟩ := tm_comp_ts _ tmNatAdd q hQQ_t hQQ_s haddQ_t haddQ_s hInL hQQ_o h2QL
  have h2Q_t : m2Q.timeOf q ≤ 200000 * (Cbase * BT) := by linarith only [h2Q_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have h2Q_s : m2Q.spaceOf q ≤ 15000 * (Cbase * BS) := by linarith only [h2Q_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have ⟨h2QJ_t, h2QJ_s, h2QJ_o⟩ := tm_pair_ts m2Q mJ q h2Q_t h2Q_s hJ_t hJ_s hInL h2QL hJL
  have ⟨hChkP_t, hChkP_s, hChkP_o⟩ := tm_pair_ts _ mI q h2QJ_t h2QJ_s hI_t hI_s hInL h2QJ_o hIL
  have hChk := hCchk ((Q + Q, J), I_vals) (by dsimp only; rw [h2Q, hIlen]); dsimp only at hChk
  have h2QL_logQ : (natEnc (Q + Q)).length + 1 ≤ logQ := by
    have := natEnc_length_add_le Q Q; dsimp only [logQ]; omega
  have hmul_2QJ : mulTimeBound M ((natEnc (Q + Q)).length + (natEnc J).length) ≤ Tm :=
    mulTimeBound_mono M (by omega)
  have hChk_t : (tmListChunkFast natEnc M).timeOf ((Q + Q, J), I_vals) ≤ 30 * (Cbase * BT) := by
    have hinner : (listBitEnc natEnc I_vals).length + (Q + Q + 1) * ((natEnc (Q + Q)).length + (natEnc J).length + 1 +
        mulTimeBound M ((natEnc (Q + Q)).length + (natEnc J).length)) ≤ 20 * (Q * J * W + Q * Tm) := by
      have ha : (Q + Q + 1) * ((natEnc (Q + Q)).length + (natEnc J).length + 1 +
          mulTimeBound M ((natEnc (Q + Q)).length + (natEnc J).length)) ≤ (3 * Q) * (4 * W + Tm) :=
        Nat.mul_le_mul (by omega) (by linarith only [h2QL, hJL, hW, hmul_2QJ])
      have hb : (3 * Q) * (4 * W + Tm) = 12 * (Q * W) + 3 * (Q * Tm) := by ring
      have hc : Q * W ≤ Q * J * W := by
        calc Q * W = Q * 1 * W := by ring
          _ ≤ Q * J * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left Q hJ)
      have hd : 0 ≤ Q * Tm := Nat.zero_le _
      linarith only [hIL, ha, hb, hc, hd]
    have hprod : ((natEnc (Q + Q)).length + 1) * _ ≤ logQ * (20 * (Q * J * W + Q * Tm)) :=
      Nat.mul_le_mul (by omega) hinner
    have hprod2 : logQ * (20 * (Q * J * W + Q * Tm)) = 20 * ((Q * J * W + Q * Tm) * logQ) := by ring
    have hle_BT : (Q * J * W + Q * Tm) * logQ ≤ BT := by
      have : (Q * J * W + Q * Tm) * logQ ≤ (Q * J * W + Q * numW3 + Q * Tm) * logQ :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [BT]; omega
    have h1 : Cchk * (20 * BT) ≤ Cbase * (20 * BT) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h2 : Cbase * (20 * BT) = 20 * (Cbase * BT) := by ring
    exact le_trans hChk.1 (le_trans (Nat.mul_le_mul_left Cchk (le_trans hprod (hprod2 ▸ Nat.mul_le_mul_left 20 hle_BT)))
      (le_trans (h2 ▸ h1) (by linarith only [hBT_C])))
  have hChk_s : (tmListChunkFast natEnc M).spaceOf ((Q + Q, J), I_vals) ≤ 25 * (Cbase * BS) := by
    have hsm : mulTimeBound M ((natEnc (Q + Q)).length + (natEnc J).length) * maxPushCount M.tm ≤ Sm :=
      Nat.mul_le_mul_right _ hmul_2QJ
    have ha : (Q + Q + 1) * ((natEnc (Q + Q)).length + (natEnc J).length + 1) ≤ (3 * Q) * (4 * W) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hb : (3 * Q) * (4 * W) = 12 * (Q * W) := by ring
    have hc : Q * W ≤ Q * J * W := by
      calc Q * W = Q * 1 * W := by ring
        _ ≤ Q * J * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left Q hJ)
    have h1 : Cchk * (25 * BS) ≤ Cbase * (25 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
    have h2 : Cbase * (25 * BS) = 25 * (Cbase * BS) := by ring
    exact le_trans hChk.2.1 (le_trans (Nat.mul_le_mul_left Cchk (by linarith only [hIL, ha, hb, hc, hsm, hQJW_BS, hSm_BS]))
      (h2 ▸ h1))
  have ⟨hRws_t0, hRws_s0⟩ := tm_comp_ts _ (tmListChunkFast natEnc M) q hChkP_t hChkP_s hChk_t hChk_s hInL hChkP_o hrows_L
  have hRws_t : mRows.timeOf q ≤ 2 * 10 ^ 6 * (Cbase * BT) := by linarith only [hRws_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hRws_s : mRows.spaceOf q ≤ 50000 * (Cbase * BS) := by linarith only [hRws_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  -- `mRows0` & `mRows1`
  have ⟨hQR_t, hQR_s, hQR_o⟩ := tm_pair_ts mQ mRows q hQ_t hQ_s hRws_t hRws_s hInL hQL hrows_L
  have ⟨hS0p_t, hS0p_s, hS0p_o⟩ := tm_pair_ts mZero _ q h0_t h0_s hQR_t hQR_s hInL h0L hQR_o
  have ⟨hS1p_t, hS1p_s, hS1p_o⟩ := tm_pair_ts mQ _ q hQ_t hQ_s hQR_t hQR_s hInL hQL hQR_o
  have hSl0_t : (tmListSlice (listBitEnc natEnc)).timeOf (0, (Q, rows)) ≤ 2000 * (Q * J * W) := by
    have h0 := tmListSlice_timeOf_le (listBitEnc natEnc) (0, (Q, rows)); dsimp only at h0
    linarith only [h0, hQ_QJW, hQL, hW_QJW, hrows_L, h0L, hQJW_pos]
  have hSl0_s : (tmListSlice (listBitEnc natEnc)).spaceOf (0, (Q, rows)) ≤ 300 * (Q * J * W) := by
    have h0 := tmListSlice_spaceOf_le (listBitEnc natEnc) (0, (Q, rows)); dsimp only at h0
    linarith only [h0, hQ_QJW, hQL, hW_QJW, hrows_L, h0L, hQJW_pos]
  have hSl1_t : (tmListSlice (listBitEnc natEnc)).timeOf (Q, (Q, rows)) ≤ 2000 * (Q * J * W) := by
    have h0 := tmListSlice_timeOf_le (listBitEnc natEnc) (Q, (Q, rows)); dsimp only at h0
    linarith only [h0, hQ_QJW, hQL, hW_QJW, hrows_L, hQJW_pos]
  have hSl1_s : (tmListSlice (listBitEnc natEnc)).spaceOf (Q, (Q, rows)) ≤ 300 * (Q * J * W) := by
    have h0 := tmListSlice_spaceOf_le (listBitEnc natEnc) (Q, (Q, rows)); dsimp only at h0
    linarith only [h0, hQ_QJW, hQL, hW_QJW, hrows_L, hQJW_pos]
  have ⟨hR0_t0, hR0_s0⟩ := tm_comp_ts _ (tmListSlice (listBitEnc natEnc)) q hS0p_t hS0p_s hSl0_t hSl0_s hInL hS0p_o hrows0_L
  have ⟨hR1_t0, hR1_s0⟩ := tm_comp_ts _ (tmListSlice (listBitEnc natEnc)) q hS1p_t hS1p_s hSl1_t hSl1_s hInL hS1p_o hrows1_L
  have hR0_t : mRows0.timeOf q ≤ 2 * 10 ^ 7 * (Cbase * BT) := by linarith only [hR0_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hR0_s : mRows0.spaceOf q ≤ 10 ^ 5 * (Cbase * BS) := by linarith only [hR0_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have hR1_t : mRows1.timeOf q ≤ 2 * 10 ^ 7 * (Cbase * BT) := by linarith only [hR1_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hR1_s : mRows1.spaceOf q ≤ 10 ^ 5 * (Cbase * BS) := by linarith only [hR1_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have ⟨hZp_p_t, hZp_p_s, hZp_p_o⟩ := tm_pair_ts mRows0 mRows1 q hR0_t hR0_s hR1_t hR1_s hInL hrows0_L hrows1_L
  have hZip_t : (tmZipList (listBitEnc natEnc) (listBitEnc natEnc)).timeOf (rows0, rows1) ≤ 2000 * (Q * J * W) := by
    have h0 := tmZipList_timeOf_le (listBitEnc natEnc) (listBitEnc natEnc) (rows0, rows1); dsimp only at h0
    linarith only [h0, hrows0_L, hrows1_L, hQJW_pos]
  have hZip_s : (tmZipList (listBitEnc natEnc) (listBitEnc natEnc)).spaceOf (rows0, rows1) ≤ 1000 * (Q * J * W) := by
    have h0 := tmZipList_spaceOf_le (listBitEnc natEnc) (listBitEnc natEnc) (rows0, rows1); dsimp only at h0
    linarith only [h0, hrows0_L, hrows1_L, hQJW_pos]
  have ⟨hZp_t0, hZp_s0⟩ := tm_comp_ts _ (tmZipList (listBitEnc natEnc) (listBitEnc natEnc)) q
    hZp_p_t hZp_p_s hZip_t hZip_s hInL hZp_p_o hzp_L
  have hZp_t : mZip.timeOf q ≤ 2 * 10 ^ 8 * (Cbase * BT) := by linarith only [hZp_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hZp_s : mZip.spaceOf q ≤ 3 * 10 ^ 5 * (Cbase * BS) := by linarith only [hZp_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  -- 3. `mOutRows` via `tmListScanMap ... tmStage4PairRowStep`
  set outRows := listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx zp
  have houtRows_eq : outRows = zp.map (fun pr => stage4PairRowFn (rctx, pr)) :=
    listScanMap_constState_eq (g := fun c x => stage4PairRowFn (c, x)) rctx zp
  have hzp_mem : ∀ pr ∈ zp, pr.1 ∈ rows ∧ pr.2 ∈ rows := fun pr hpr => by
    have h1 := List.of_mem_zip hpr
    exact ⟨List.mem_of_mem_drop (List.mem_of_mem_take h1.1), List.mem_of_mem_drop (List.mem_of_mem_take h1.2)⟩
  have hStepB : ∀ pr ∈ zp,
      tmStage4PairRowStep.timeOf (rctx, pr) ≤
        2000 * Cbase * (J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + numW3 + 1) ∧
      tmStage4PairRowStep.spaceOf (rctx, pr) ≤ 2000 * Cbase * (J * B2 + J * W + numW3 + R4) ∧
      (stage4PairRowFn (rctx, pr)).length = numW3 := by
    intro pr hpr
    rcases pr with ⟨r0, r1⟩
    obtain ⟨hr0_m, hr1_m⟩ := hzp_mem (r0, r1) hpr
    obtain ⟨hr0_l, hr0_e⟩ := hrows_el r0 hr0_m
    obtain ⟨hr1_l, hr1_e⟩ := hrows_el r1 hr1_m
    have hpr_b := hCpr R4 B2 J shiftW3 numW3 W r0 r1 hB2 hJ hW hr0_l hr1_l hShift_le
      hR4L hB2L hShiftL hNumL hr0_e hr1_e
    dsimp only at hpr_b
    have hr0L : (listBitEnc natEnc r0).length ≤ 4 * (J * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc W r0 hr0_e; rw [hr0_l] at h1
      have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
      have h3 : J * (4 * W) = 4 * (J * W) := by ring
      omega
    have hr1L : (listBitEnc natEnc r1).length ≤ 4 * (J * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc W r1 hr1_e; rw [hr1_l] at h1
      have h2 : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
      have h3 : J * (4 * W) = 4 * (J * W) := by ring
      omega
    have hprL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (r0, r1)).length ≤ 14 * (J * W) := by
      rw [pairBitEnc_length]; dsimp only; have : 1 ≤ J * W := Nat.mul_pos hJ hW; omega
    have hinL : (pairBitEnc stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (rctx, (r0, r1))).length ≤
        100 * (J * W) := by
      rw [pairBitEnc_length]; dsimp only; have h1 : W ≤ J * W := Nat.le_mul_of_pos_left W hJ; omega
    have houtL : (listBitEnc boolBitEnc (stage4PairRowFn (rctx, (r0, r1)))).length ≤ 4 * numW3 := by
      rw [listBitEnc_boolBitEnc_length, hpr_b.2.2]
    have ⟨hf_t, hf_s⟩ := tm_fst_ts stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
      (rctx, (r0, r1)) hRctxL hprL
    have ⟨hp_t, hp_s, _⟩ := tm_pair_ts (TM2Spec.fst _ _) tmStage4PairRow (rctx, (r0, r1))
      hf_t hf_s hpr_b.1 hpr_b.2.1 hinL hRctxL houtL
    set rt := J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + numW3 + 1
    set rs := J * B2 + J * W + numW3 + R4
    have hJW_pos' : 1 ≤ J * W := Nat.mul_pos hJ hW
    have hW_JW' : W ≤ J * W := Nat.le_mul_of_pos_left W hJ
    have hJW_rt : J * W ≤ rt := by
      have : J * W ≤ J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left J (by omega)
      dsimp only [rt]; omega
    have hnum_rt : numW3 + 1 ≤ rt := by dsimp only [rt]; omega
    have hpr_t' : tmStage4PairRow.timeOf (rctx, (r0, r1)) ≤ Cbase * rt :=
      le_trans hpr_b.1 (Nat.mul_le_mul_right rt (by dsimp only [Cbase]; omega))
    have hpr_s' : tmStage4PairRow.spaceOf (rctx, (r0, r1)) ≤ Cbase * rs :=
      le_trans hpr_b.2.1 (Nat.mul_le_mul_right rs (by dsimp only [Cbase]; omega))
    have hrt_C : rt ≤ Cbase * rt := Nat.le_mul_of_pos_left rt h1_Cbase
    have hrs_C : rs ≤ Cbase * rs := Nat.le_mul_of_pos_left rs h1_Cbase
    have h1_rt : 1 ≤ rt := by linarith only [hJW_pos', hJW_rt]
    have h1_rs : 1 ≤ rs := by dsimp only [rs]; omega
    have hCpr_rt : Cpr * rt ≤ Cbase * rt :=
      Nat.mul_le_mul_right rt (by dsimp only [Cbase]; omega)
    have hCpr_rs : Cpr * rs ≤ Cbase * rs := Nat.mul_le_mul_right rs (by dsimp only [Cbase]; omega)
    have hmulT : 2000 * Cbase * rt = 2000 * (Cbase * rt) := by ring
    have hmulS : 2000 * Cbase * rs = 2000 * (Cbase * rs) := by ring
    refine ⟨?_, ?_, hpr_b.2.2⟩
    · dsimp only [tmStage4PairRowStep]
      linarith only [hp_t, hCpr_rt, hmulT, hW_JW', hJW_rt, hnum_rt, hrt_C, h1_rt]
    · dsimp only [tmStage4PairRowStep]
      have hJW_rs : J * W ≤ rs := by dsimp only [rs]; omega
      have hnum_rs : numW3 ≤ rs := by dsimp only [rs]; omega
      linarith only [hp_s, hCpr_rs, hmulS, hW_JW', hJW_rs, hnum_rs, hrs_C, h1_rs]
  -- Scan map bounds over `zp`
  set rt := J * (B2 * (R4 + 1) + R4 + W) + B2 * ((natEnc B2).length + 1) + numW3 + 1
  set rs := J * B2 + J * W + numW3 + R4
  have hQrt_BT : Q * rt ≤ BT := by dsimp only [BT, rt]; omega
  have hrs_BS : rs ≤ BS := by
    dsimp only [rs, BS]
    have h1 : numW3 ≤ Q * numW3 := Nat.le_mul_of_pos_left numW3 hQ
    linarith only [hJW_QJW, h1]
  have hScanTS : ∀ (l : List (List ℕ × List ℕ)), (∀ pr ∈ l, pr ∈ zp) →
      listScanTime (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p))
        (fun p => 2 * tmStage4PairRowStep.timeOf p +
          6 * (stage4RowCtxEnc p.1).length + 8 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) p.2).length +
          18 * (stage4RowCtxEnc p.1).length + 6 * (listBitEnc boolBitEnc (stage4PairRowFn p)).length + 52)
        rctx l ≤ l.length * (6000 * Cbase * rt) ∧
      listScanSpace (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p))
        (fun p => tmStage4PairRowStep.spaceOf p +
          4 * (stage4RowCtxEnc p.1).length + 2 * (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) p.2).length +
          4 * (stage4RowCtxEnc p.1).length + 2 * (listBitEnc boolBitEnc (stage4PairRowFn p)).length + 12)
        rctx l ≤ 4000 * Cbase * rs ∧
      (listBitEnc (listBitEnc boolBitEnc)
        (listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx l)).length ≤
        l.length * (8 * numW3 + 2) ∧
      (listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx l).flatten.length =
        l.length * numW3 := by
    intro l
    induction l with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons pr rest ih =>
      intro hl
      have hpr_mem := hl pr List.mem_cons_self
      have hst := hStepB pr hpr_mem
      have hrec := ih (fun x hx => hl x (List.mem_cons_of_mem pr hx))
      have houtL : (listBitEnc boolBitEnc (stage4PairRowFn (rctx, pr))).length = 4 * numW3 := by
        rw [listBitEnc_boolBitEnc_length, hst.2.2]
      have hprL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) pr).length ≤ 14 * (J * W) := by
        obtain ⟨hr0_m, hr1_m⟩ := hzp_mem pr hpr_mem
        obtain ⟨hr0_l, hr0_e⟩ := hrows_el pr.1 hr0_m
        obtain ⟨hr1_l, hr1_e⟩ := hrows_el pr.2 hr1_m
        have h0 : (listBitEnc natEnc pr.1).length ≤ 4 * (J * W) := by
          have ha := listBitEnc_length_le_uniform natEnc W pr.1 hr0_e; rw [hr0_l] at ha
          have hb : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
          have hc : J * (4 * W) = 4 * (J * W) := by ring
          omega
        have h1 : (listBitEnc natEnc pr.2).length ≤ 4 * (J * W) := by
          have ha := listBitEnc_length_le_uniform natEnc W pr.2 hr1_e; rw [hr1_l] at ha
          have hb : J * (2 * W + 2) ≤ J * (4 * W) := Nat.mul_le_mul_left J (by omega)
          have hc : J * (4 * W) = 4 * (J * W) := by ring
          omega
        rw [pairBitEnc_length]; have : 1 ≤ J * W := Nat.mul_pos hJ hW; omega
      simp only [listScanTime, listScanSpace, listScanMap, List.flatten_cons,
        List.length_append, List.length_cons, hst.2.2]
      have hconsL : (listBitEnc (listBitEnc boolBitEnc) (stage4PairRowFn (rctx, pr) ::
          listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx rest)).length =
          2 * (4 * numW3) + 2 + (listBitEnc (listBitEnc boolBitEnc)
            (listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx rest)).length := by
        have h1 : (listBitEnc (listBitEnc boolBitEnc) (stage4PairRowFn (rctx, pr) ::
            listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx rest)).length =
            2 * (listBitEnc boolBitEnc (stage4PairRowFn (rctx, pr))).length + 2 +
              (listBitEnc (listBitEnc boolBitEnc)
                (listScanMap (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) rctx rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        rw [h1, houtL]
      have hW_JW' : W ≤ J * W := Nat.le_mul_of_pos_left W hJ
      have hJW_pos' : 1 ≤ J * W := Nat.mul_pos hJ hW
      have hJW_rt : J * W ≤ rt := by
        have : J * W ≤ J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left J (by omega)
        dsimp only [rt]; omega
      have hnum_rt : numW3 + 1 ≤ rt := by dsimp only [rt]; omega
      have hrt_C : rt ≤ Cbase * rt := Nat.le_mul_of_pos_left rt h1_Cbase
      have hrs_C : rs ≤ Cbase * rs := Nat.le_mul_of_pos_left rs h1_Cbase
      have hJW_rs : J * W ≤ rs := by dsimp only [rs]; omega
      have hnum_rs : numW3 ≤ rs := by dsimp only [rs]; omega
      have h1_rs : 1 ≤ rs := by dsimp only [rs]; omega
      refine ⟨?_, ?_, ?_, by rw [hrec.2.2.2]; ring⟩
      · have h1 : (rest.length + 1) * (6000 * Cbase * rt) = 6000 * Cbase * rt + rest.length * (6000 * Cbase * rt) := by ring
        have h2 : 6000 * Cbase * rt = 6000 * (Cbase * rt) := by ring
        have h3 : 2000 * Cbase * rt = 2000 * (Cbase * rt) := by ring
        linarith only [hst.1, hrec.1, h1, h2, h3, hRctxL, hprL, houtL, hW_JW', hJW_rt, hnum_rt, hrt_C, hJW_pos']
      · have h2 : 4000 * Cbase * rs = 4000 * (Cbase * rs) := by ring
        have h3 : 2000 * Cbase * rs = 2000 * (Cbase * rs) := by ring
        exact max_le (by linarith only [hst.2.1, h2, h3, hRctxL, hprL, houtL, hW_JW', hJW_rs, hnum_rs, hrs_C, h1_rs]) hrec.2.1
      · rw [hconsL]
        have h1 : (rest.length + 1) * (8 * numW3 + 2) = (8 * numW3 + 2) + rest.length * (8 * numW3 + 2) := by ring
        linarith only [hrec.2.2.1, h1]
  have hSTS := hScanTS zp (fun _ h => h)
  rw [hzp_len] at hSTS
  have houtRows_L : (listBitEnc (listBitEnc boolBitEnc) outRows).length ≤ 8 * (Q * numW3) + 2 * Q := by
    have h1 : Q * (8 * numW3 + 2) = 8 * (Q * numW3) + 2 * Q := by ring
    exact le_trans hSTS.2.2.1 (le_of_eq h1)
  have hflat_len : outRows.flatten.length = Q * numW3 := hSTS.2.2.2
  have hflat_L : (listBitEnc boolBitEnc outRows.flatten).length = 4 * (Q * numW3) := by
    rw [listBitEnc_boolBitEnc_length, hflat_len]
  have hSM_t : (tmListScanMap stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (listBitEnc boolBitEnc)
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) tmStage4PairRowStep).timeOf (rctx, zp) ≤
      20000 * (Cbase * BT) := by
    have h0 := tmListScanMap_timeOf_le stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (listBitEnc boolBitEnc)
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) tmStage4PairRowStep (rctx, zp)
    dsimp only at h0
    have h1 : Q * (6000 * Cbase * rt) = 6000 * (Cbase * (Q * rt)) := by ring
    have h2 : Cbase * (Q * rt) ≤ Cbase * BT := Nat.mul_le_mul_left Cbase hQrt_BT
    have h3 : (pairBitEnc stage4RowCtxEnc (listBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))) (rctx, zp)).length ≤
        200 * (Q * J * W) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hRctxL, hzp_L, hW_QJW, hQJW_pos]
    linarith only [h0, hSTS.1, h1, h2, h3, hRctxL, hzp_L, houtRows_L, hQJW_BT, hQnum_BT, hQ_QJW, hW_QJW, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (listBitEnc boolBitEnc)
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) tmStage4PairRowStep).spaceOf (rctx, zp) ≤
      20000 * (Cbase * BS) := by
    have h0 := tmListScanMap_spaceOf_le stage4RowCtxEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) (listBitEnc boolBitEnc)
      (fun p : Stage4RowCtx × (List ℕ × List ℕ) => (p.1, stage4PairRowFn p)) tmStage4PairRowStep (rctx, zp)
    dsimp only at h0
    have h1 : 4000 * Cbase * rs = 4000 * (Cbase * rs) := by ring
    have h2 : Cbase * rs ≤ Cbase * BS := Nat.mul_le_mul_left Cbase hrs_BS
    have h3 : (pairBitEnc stage4RowCtxEnc (listBitEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))) (rctx, zp)).length ≤
        200 * (Q * J * W) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hRctxL, hzp_L, hW_QJW, hQJW_pos]
    linarith only [h0, hSTS.2.1, h1, h2, h3, hRctxL, hzp_L, houtRows_L, hQJW_BS, hQnum_BS, hQ_QJW, hW_QJW, hBS_C, h1_BS]
  have ⟨hORp_t, hORp_s, hORp_o⟩ := tm_pair_ts mRctx mZip q hRc_t hRc_s hZp_t hZp_s hInL hRctxL hzp_L
  have hOR_L_BT : (listBitEnc (listBitEnc boolBitEnc) outRows).length ≤ 10 * (Q * numW3 + Q * J * W) := by
    linarith only [houtRows_L, hQ_QJW]
  have ⟨hOR_t0, hOR_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmStage4PairRowStep) q
    hORp_t hORp_s hSM_t hSM_s hInL hORp_o hOR_L_BT
  have hOR_t : mOutRows.timeOf q ≤ 10 ^ 9 * (Cbase * BT) := by linarith only [hOR_t0, hQJW_BT, hQnum_BT, hW_QJW, hBT_C, h1_BT]
  have hOR_s : mOutRows.spaceOf q ≤ 10 ^ 6 * (Cbase * BS) := by linarith only [hOR_s0, hQJW_BS, hQnum_BS, hW_QJW, hBS_C, h1_BS]
  -- 4. `mFlat` via `tmListFlatten boolBitEnc`
  have hFl := hCfl outRows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten boolBitEnc).timeOf outRows ≤ 25 * (Cbase * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) outRows).length + 1) ≤ Cbase * (25 * BT) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hOR_L_BT, hQJW_BT, hQnum_BT, h1_BT])
    have h2 : Cbase * (25 * BT) = 25 * (Cbase * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten boolBitEnc).spaceOf outRows ≤ 25 * (Cbase * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) outRows).length + 1) ≤ Cbase * (25 * BS) :=
      Nat.mul_le_mul (by dsimp only [Cbase]; omega) (by linarith only [hOR_L_BT, hQJW_BS, hQnum_BS, h1_BS])
    have h2 : Cbase * (25 * BS) = 25 * (Cbase * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hflat_L_le : (listBitEnc boolBitEnc outRows.flatten).length ≤ 4 * (Q * numW3) := le_of_eq hflat_L
  have ⟨hFlt_t0, hFlt_s0⟩ := tm_comp_ts mOutRows (tmListFlatten boolBitEnc) q hOR_t hOR_s hFl_t hFl_s hInL hOR_L_BT hflat_L_le
  have hFlt_t : mFlat.timeOf q ≤ 3 * 10 ^ 9 * (Cbase * BT) := by linarith only [hFlt_t0, hQJW_BT, hQnum_BT, hBT_C, h1_BT]
  have hFlt_s : mFlat.spaceOf q ≤ 2 * 10 ^ 6 * (Cbase * BS) := by linarith only [hFlt_s0, hQJW_BS, hQnum_BS, hBS_C, h1_BS]
  -- 5. Conditional `mIsZero` / `mNil` / `mTrans`
  have ⟨hIZp_t, hIZp_s, hIZp_o⟩ := tm_pair_ts mNumW3 mZero q hN_t hN_s h0_t h0_s hInL hNumL h0L
  have heq_t : tmNatEq.timeOf (numW3, 0) ≤ 60 * W := by have h := tmNatEq_timeOf_le (numW3, 0); dsimp only at h; omega
  have heq_s : tmNatEq.spaceOf (numW3, 0) ≤ 60 * W := by have h := tmNatEq_spaceOf_le (numW3, 0); dsimp only at h; omega
  have hboolL : (boolBitEnc (decide (numW3 = 0))).length ≤ 1 := by simp [boolBitEnc]
  have ⟨hIZ_t0, hIZ_s0⟩ := tm_comp_ts _ tmNatEq q hIZp_t hIZp_s heq_t heq_s hInL hIZp_o hboolL
  have hIZ_t : mIsZero.timeOf q ≤ 2 * 10 ^ 5 * (Cbase * BT) := by linarith only [hIZ_t0, hQJW_BT, hW_QJW, hBT_C, h1_BT]
  have hIZ_s : mIsZero.spaceOf q ≤ 20000 * (Cbase * BS) := by linarith only [hIZ_s0, hQJW_BS, hW_QJW, hBS_C, h1_BS]
  have hNilL : (listBitEnc boolBitEnc ([] : List Bool)).length ≤ 1 := by simp [listBitEnc]
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts stage4ChanInEnc (listBitEnc boolBitEnc) [] q hInL hNilL
  have hOutCondL : (listBitEnc boolBitEnc (if decide (numW3 = 0) then [] else matTransposeD false Q numW3 outRows.flatten)).length ≤
      4 * (Q * numW3) + 1 := by
    split_ifs
    · simp [listBitEnc]
    · rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
      have : numW3 * Q = Q * numW3 := mul_comm _ _
      omega
  have hBr_ts : (if decide (numW3 = 0) then mNil.timeOf q else mTrans.timeOf q) ≤ 2 * 10 ^ 10 * (Cbase * BT) ∧
      (if decide (numW3 = 0) then mNil.spaceOf q else mTrans.spaceOf q) ≤ 10 ^ 7 * (Cbase * BS) := by
    split_ifs with h0
    · exact ⟨by linarith only [hNil_t, hQJW_BT, hBT_C, h1_BT],
             by linarith only [hNil_s, hQJW_BS, hBS_C, h1_BS]⟩
    · have hnum_pos : 1 ≤ numW3 := Nat.pos_of_ne_zero (fun hz => h0 (decide_eq_true hz))
      have ⟨hQN_t, hQN_s, hQN_o⟩ := tm_pair_ts mQ mNumW3 q hQ_t hQ_s hN_t hN_s hInL hQL hNumL
      have ⟨hTrP_t, hTrP_s, hTrP_o⟩ := tm_pair_ts _ mFlat q hQN_t hQN_s hFlt_t hFlt_s hInL hQN_o hflat_L_le
      have hTr := hCtr ((Q, numW3), outRows.flatten) ⟨hQ, hnum_pos, hflat_len⟩; dsimp only at hTr
      have hmul_QN : mulTimeBound M ((natEnc Q).length + (natEnc numW3).length) ≤ Tm :=
        mulTimeBound_mono M (by omega)
      have hlog_le : min (Nat.log 2 Q) (Nat.log 2 numW3) + 2 ≤ logQ := by
        have h1 : Nat.log 2 Q ≤ (natEnc Q).length := by
          rw [natEnc_length]
          exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) (Nat.lt_size_self Q))
        have h2 : min (Nat.log 2 Q) (Nat.log 2 numW3) ≤ Nat.log 2 Q := min_le_left _ _
        dsimp only [logQ]; omega
      have hTr_t : (tmFloydTransposeTyped boolBitEnc false M).timeOf ((Q, numW3), outRows.flatten) ≤ 20 * (Cbase * BT) := by
        have hbase : (listBitEnc boolBitEnc outRows.flatten).length + Q * numW3 + (natEnc Q).length + (natEnc numW3).length + 1 ≤
            8 * (Q * numW3 + Q * J * W) := by
          have h0 : 0 ≤ Q * numW3 := Nat.zero_le _
          rw [hflat_L]; linarith only [hQL, hNumL, hW_QJW, hQJW_pos, h0]
        have hprod : ((listBitEnc boolBitEnc outRows.flatten).length + Q * numW3 + (natEnc Q).length + (natEnc numW3).length + 1) *
            (min (Nat.log 2 Q) (Nat.log 2 numW3) + 2) ≤ 8 * ((Q * numW3 + Q * J * W) * logQ) := by
          have ha := Nat.mul_le_mul hbase hlog_le
          have hb : 8 * (Q * numW3 + Q * J * W) * logQ = 8 * ((Q * numW3 + Q * J * W) * logQ) := by ring
          exact hb ▸ ha
        have hle1 : (Q * numW3 + Q * J * W) * logQ ≤ BT := by
          have : (Q * numW3 + Q * J * W) * logQ ≤ (Q * J * W + Q * numW3 + Q * Tm) * logQ :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [BT]; omega
        have h1 : Ctr * (10 * BT) ≤ Cbase * (10 * BT) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
        have h2 : Cbase * (10 * BT) = 10 * (Cbase * BT) := by ring
        exact le_trans hTr.1 (le_trans (Nat.mul_le_mul_left Ctr (by linarith only [hprod, hle1, hmul_QN, hTm_BT]))
          (le_trans (h2 ▸ h1) (by linarith only [hBT_C])))
      have hTr_s : (tmFloydTransposeTyped boolBitEnc false M).spaceOf ((Q, numW3), outRows.flatten) ≤ 10 * (Cbase * BS) := by
        have hsm : mulTimeBound M ((natEnc Q).length + (natEnc numW3).length) * maxPushCount M.tm ≤ Sm :=
          Nat.mul_le_mul_right _ hmul_QN
        have h1 : Ctr * (10 * BS) ≤ Cbase * (10 * BS) := Nat.mul_le_mul_right _ (by dsimp only [Cbase]; omega)
        have h2 : Cbase * (10 * BS) = 10 * (Cbase * BS) := by ring
        exact le_trans hTr.2.1 (le_trans (Nat.mul_le_mul_left Ctr
          (by rw [hflat_L]; linarith only [hQL, hNumL, hW_QJW, hQJW_pos, hQJW_BS, hQnum_BS, hsm, hSm_BS]))
          (h2 ▸ h1))
      have hTrOutL : (listBitEnc boolBitEnc (matTransposeD false Q numW3 outRows.flatten)).length ≤ 4 * (Q * numW3) := by
        rw [listBitEnc_boolBitEnc_length, matTransposeD_length]
        exact le_of_eq (by ring)
      have ⟨hTrAll_t, hTrAll_s⟩ := tm_comp_ts _ (tmFloydTransposeTyped boolBitEnc false M) q
        hTrP_t hTrP_s hTr_t hTr_s hInL hTrP_o hTrOutL
      exact ⟨by linarith only [hTrAll_t, hQJW_BT, hQnum_BT, hW_QJW, hBT_C, h1_BT],
             by linarith only [hTrAll_s, hQJW_BS, hQnum_BS, hW_QJW, hBS_C, h1_BS]⟩
  have ⟨hAll_t, hAll_s⟩ := tm_cond_ts mIsZero mNil mTrans q hIZ_t hIZ_s hBr_ts.1 hBr_ts.2 hInL hOutCondL
  have hdistT : 10 ^ 11 * Cbase * BT = 10 ^ 11 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 11 * Cbase * BS = 10 ^ 11 * (Cbase * BS) := by ring
  refine ⟨?_, ?_⟩
  · dsimp only [tmStage4Channel]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, hQJW_BT, hQnum_BT, hBT_C, h1_BT]
  · dsimp only [tmStage4Channel]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hQJW_BS, hQnum_BS, hBS_C, h1_BS]

attribute [irreducible] tmStage4PairRowStep tmStage4Channel

end PrimeFinTM2.TM2.CompressedConvolution



