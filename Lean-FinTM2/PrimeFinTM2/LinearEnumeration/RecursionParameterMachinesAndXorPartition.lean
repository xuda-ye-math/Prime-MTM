import PrimeFinTM2.LinearEnumeration.RecursionParametersAndPreconditions

/-!
# Theorem 1 Recursion Parameter Machines and XOR Partition Lemmas

Provides:
1. Zero-overhead linear `SieveParams` extractors `tmSpK` and `tmSpL0` (completing the set from
   `GapEnumeration/MachineSubroutines.lean`).
2. Generic polynomial-width arithmetic `TM2Spec` DSL (`PolyMach`) building:
   - `tmThm1InitDerived M`: `p ↦ ((thm1NPrime p, thm1BatchT p), (thm1AlignUnit p, thm1ChunkSize p))`
   - `tmThm1IntervalParams M`: `(p, L) ↦ ((thm1OuterConvParams p L, thm1NearConvParams p L), (thm1NearE p, thm1NearL2 p L))`
   - `tmThm1AM M`: `(K0, M) ↦ thm1AM K0 M`
   - `tmThm1ChildInterval M`: `((U, a), (X, L)) ↦ thm1ChildInterval U X L a`
   all with flat unconditional `O(L² + mulTimeBound M (200 * L))` time and
   `O(L + mulTimeBound M (200 * L) * maxPushCount M.tm)` space bounds!
3. Pure syndrome-XOR algebraic lemmas for the recursive odd-square elimination partition:
   - `oddSquarePrimeIndicator_xor_largeElim_eq`: after XORing `elimOddSquaresFrom A_M X (X + L) P_base`,
     the remaining parity on `[X, X + L)` is `decide m.Prime ⊕ decide (∃ odd a ∈ [3, A_M), odd prime p, m = a² * p)`.
   - `remOddSq_xor_singleA_eq`: XORing `extractRunGaps a X (X + L) G_a` (where `gapDecode G_a`
     contains the odd primes in `[X_a, X_a + L_a)`) eliminates exact multiples `a² * p` and advances
     `curA ↦ curA + 2`!
   - `thm1RemIndicator_done`: at `curA ≥ A_M`, the remaining parity is identically `decide m.Prime`!
-/

open Turing Computability StateTransition Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.NumberTheory PrimeFinTM2.TM2
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

/-! ## Section 1: Linear `SieveParams` Extractors `tmSpK` and `tmSpL0` -/

private abbrev spEncG12' := pairBitEnc TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc
private abbrev spEncG34' := pairBitEnc TapeSubroutines.nat4Enc TapeSubroutines.nat4Enc
private abbrev spEncL' := pairBitEnc spEncG12' spEncG34'
private abbrev spEncR' := pairBitEnc TapeSubroutines.nat4Enc natEnc

private lemma isLinM_comp' {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec eb ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.comp M1 M2) := by
  rcases h1 with ⟨C1, hC1⟩; rcases h2 with ⟨C2, hC2⟩
  refine ⟨(4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4), fun x _ => ?_⟩
  rcases hC1 x trivial with ⟨ht1, hs1, ho1⟩
  rcases hC2 (f x) trivial with ⟨ht2, hs2, ho2⟩
  dsimp only at ht1 hs1 ho1 ht2 hs2 ho2 ⊢
  have hct := tm2Spec_comp_timeOf M1 M2 x
  have hcs := tm2Spec_comp_spaceOf_le M1 M2 x
  have hL : 1 ≤ (ea x).length + 1 := Nat.succ_pos _
  have hC1_le : (eb (f x)).length + 1 ≤ (C1 + 1) * ((ea x).length + 1) := by
    have : C1 * ((ea x).length + 1) + 1 ≤ (C1 + 1) * ((ea x).length + 1) := by nlinarith
    omega
  have hC2_le : (ec (g (f x))).length ≤ C2 * (C1 + 1) * ((ea x).length + 1) := by
    calc (ec (g (f x))).length ≤ C2 * ((eb (f x)).length + 1) := ho2
      _ ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := Nat.mul_le_mul_left C2 hC1_le
      _ = C2 * (C1 + 1) * ((ea x).length + 1) := by ring
  have hT2_le : M2.timeOf (f x) ≤ C2 * (C1 + 1) * ((ea x).length + 1) := by
    calc M2.timeOf (f x) ≤ C2 * ((eb (f x)).length + 1) := ht2
      _ ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := Nat.mul_le_mul_left C2 hC1_le
      _ = C2 * (C1 + 1) * ((ea x).length + 1) := by ring
  have hS2_le : M2.spaceOf (f x) ≤ C2 * (C1 + 1) * ((ea x).length + 1) := by
    calc M2.spaceOf (f x) ≤ C2 * ((eb (f x)).length + 1) := hs2
      _ ≤ C2 * ((C1 + 1) * ((ea x).length + 1)) := Nat.mul_le_mul_left C2 hC1_le
      _ = C2 * (C1 + 1) * ((ea x).length + 1) := by ring
  set L := (ea x).length + 1
  have hB1 : 6 * C1 + 6 * (C2 * (C1 + 1)) + 22 ≤ (4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4) := by nlinarith
  have hB2 : 2 * C1 + 3 * (C2 * (C1 + 1)) + 5 ≤ (4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4) := by nlinarith
  have hB3 : C2 * (C1 + 1) ≤ (4 * C1 + 4 * C2 + 24) * (C1 + C2 + 4) := by nlinarith
  have hM1 := Nat.mul_le_mul_right L hB1
  have hM2 := Nat.mul_le_mul_right L hB2
  have hM3 := Nat.mul_le_mul_right L hB3
  have hE1 : (6 * C1 + 6 * (C2 * (C1 + 1)) + 22) * L = 6 * (C1 * L) + 6 * (C2 * (C1 + 1) * L) + 22 * L := by ring
  have hE2 : (2 * C1 + 3 * (C2 * (C1 + 1)) + 5) * L = 2 * (C1 * L) + 3 * (C2 * (C1 + 1) * L) + 5 * L := by ring
  have hea : (ea x).length ≤ L := Nat.le_succ _
  have h1L : 18 ≤ 18 * L := by omega
  exact ⟨by linarith only [hct, ht1, ho1, hC2_le, hT2_le, hea, h1L, hE1, hM1],
         by linarith only [hcs, hs1, ho1, hC2_le, hS2_le, hea, hL, hE2, hM2],
         by linarith only [hC2_le, hM3]⟩

private noncomputable def tmSpR' := TM2Spec.comp tmSpToTuple (TM2Spec.snd spEncL' spEncR')
private noncomputable def tmSpG5' := TM2Spec.comp tmSpR' (TM2Spec.fst TapeSubroutines.nat4Enc natEnc)

noncomputable def tmSpK : TM2Spec paramsEnc natEnc (fun p => p.K) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG5' (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)) (fun _ => rfl)

noncomputable def tmSpL0 : TM2Spec paramsEnc natEnc (fun p => p.L0) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.comp tmSpG5' (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)) (fun _ => rfl)

private lemma isLinM_tmSpG5' : IsLinM tmSpG5' :=
  isLinM_comp' (isLinM_comp' isLinM_tmSpToTuple (hasTSO_snd _ _)) (hasTSO_fst _ _)

lemma isLinM_tmSpK : IsLinM tmSpK :=
  hasTSOOn_congr _ _ (isLinM_comp' (isLinM_comp' isLinM_tmSpG5' (hasTSO_fst _ _)) (hasTSO_snd _ _))

lemma isLinM_tmSpL0 : IsLinM tmSpL0 :=
  hasTSOOn_congr _ _ (isLinM_comp' (isLinM_comp' isLinM_tmSpG5' (hasTSO_snd _ _)) (hasTSO_fst _ _))

attribute [irreducible] tmSpK tmSpL0

lemma sp_all_field_lens_le (p : SieveParams) :
    let L := (paramsEnc p).length + 1
    (natEnc p.N1hat).length ≤ L ∧ (natEnc p.W1).length ≤ L ∧ (natEnc p.W2).length ≤ L ∧
    (natEnc p.W3).length ≤ L ∧ (natEnc p.Q).length ≤ L ∧ (natEnc p.R1).length ≤ L ∧
    (natEnc p.R2).length ≤ L ∧ (natEnc p.R3).length ≤ L ∧ (natEnc p.R4).length ≤ L ∧
    (natEnc p.B1).length ≤ L ∧ (natEnc p.B2).length ≤ L ∧ (natEnc p.L1).length ≤ L ∧
    (natEnc p.n).length ≤ L ∧ (natEnc p.K).length ≤ L ∧ (natEnc p.L0).length ≤ L ∧
    (natEnc p.irredF2).length ≤ L := by
  dsimp only [paramsEnc, paramsTupleEnc, paramsToTuple, TapeSubroutines.nat4Enc, nat2Enc]
  simp only [pairBitEnc_length]
  omega

/-! ## Section 2: Generic `PolyMach` DSL & Theorem 1 Parameter/Arithmetic Machines -/

private def pmL {ι : Type} (ei : ι → List Bool) (x : ι) : ℕ := (ei x).length + 1
private def pmT (M : MulSpec) {ι : Type} (ei : ι → List Bool) (x : ι) : ℕ :=
  (pmL ei x) ^ 2 + mulTimeBound M (200 * pmL ei x)
private def pmS (M : MulSpec) {ι : Type} (ei : ι → List Bool) (x : ι) : ℕ :=
  pmL ei x + mulTimeBound M (200 * pmL ei x) * maxPushCount M.tm

private abbrev PolyMach (M : MulSpec) {ι β : Type} (ei : ι → List Bool) (eb : β → List Bool) (f : ι → β) :=
  { m : TM2Spec ei eb f // HasTSO (pmT M ei) (pmS M ei) (pmL ei) m }

private lemma pmL_le_pmT (M : MulSpec) {ι : Type} (ei : ι → List Bool) (x : ι) :
    pmL ei x ≤ pmT M ei x := by
  have h1 : 1 ≤ pmL ei x := Nat.succ_pos _
  have hsq : pmL ei x ≤ (pmL ei x) ^ 2 := by nlinarith
  dsimp only [pmT]; omega

private lemma pmL_le_pmS (M : MulSpec) {ι : Type} (ei : ι → List Bool) (x : ι) :
    pmL ei x ≤ pmS M ei x := by
  dsimp only [pmS]; omega

private noncomputable def pmOfLin (M : MulSpec) {ι β : Type} {ei : ι → List Bool} {eb : β → List Bool}
    {f : ι → β} (m : TM2Spec ei eb f) (hm : IsLinM m) : PolyMach M ei eb f :=
  ⟨m, hasTSOOn_mono 1 (fun _ _ => trivial)
    (fun x _ => by simpa [pmL] using pmL_le_pmT M ei x)
    (fun x _ => by simpa [pmL] using pmL_le_pmS M ei x)
    (fun _ _ => by simp [pmL]) hm⟩

private noncomputable def pmConst (M : MulSpec) {ι : Type} (ei : ι → List Bool) (c : ℕ) :
    PolyMach M ei natEnc (fun _ => c) :=
  ⟨TM2Spec.const ei natEnc c,
    hasTSOOn_mono ((natEnc c).length + 1) (fun _ _ => trivial)
      (fun x _ => by have h1 := pmL_le_pmT M ei x; have h2 : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only [pmL] at h1 h2 ⊢; nlinarith)
      (fun x _ => by have h1 := pmL_le_pmS M ei x; have h2 : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only [pmL] at h1 h2 ⊢; nlinarith)
      (fun x _ => by have h2 : 1 ≤ pmL ei x := Nat.succ_pos _; nlinarith)
      (hasTSO_const ei natEnc c)⟩

private noncomputable def pmPair {M : MulSpec} {ι β γ : Type} {ei : ι → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : ι → β} {g : ι → γ}
    (mf : PolyMach M ei eb f) (mg : PolyMach M ei ec g) :
    PolyMach M ei (pairBitEnc eb ec) (fun x => (f x, g x)) :=
  ⟨TM2Spec.pair mf.1 mg.1,
    hasTSOOn_mono 8 (fun _ _ => trivial)
      (fun x _ => by have := pmL_le_pmT M ei x; have : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only [pmL] at *; omega)
      (fun x _ => by have := pmL_le_pmS M ei x; have : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only [pmL] at *; omega)
      (fun x _ => by have : 1 ≤ pmL ei x := Nat.succ_pos _; omega)
      (hasTSOOn_pair mf.2 mg.2)⟩

private noncomputable def pmCompLin {M : MulSpec} {ι β γ : Type} {ei : ι → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : ι → β} {g : β → γ}
    (mf : PolyMach M ei eb f) (mg : TM2Spec eb ec g) (hg : IsLinM mg) :
    PolyMach M ei ec (fun x => g (f x)) :=
  ⟨TM2Spec.comp mf.1 mg, by
    rcases mf.2 with ⟨Cf, hCf⟩
    refine hasTSOOn_mono (4 * Cf + 8) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) ⟨Cf, hCf⟩ hg)
    · intro x _
      have ho := (hCf x trivial).2.2
      have h1 := pmL_le_pmT M ei x; have h2 : 1 ≤ pmL ei x := Nat.succ_pos _
      dsimp only [pmL] at h1 h2 ho ⊢; nlinarith
    · intro x _
      have ho := (hCf x trivial).2.2
      have h1 := pmL_le_pmS M ei x; have h2 : 1 ≤ pmL ei x := Nat.succ_pos _
      dsimp only [pmL] at h1 h2 ho ⊢; nlinarith
    · intro x _
      have ho := (hCf x trivial).2.2; have h2 : 1 ≤ pmL ei x := Nat.succ_pos _; nlinarith⟩

private noncomputable def pmAdd {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f g : ι → ℕ}
    (mf : PolyMach M ei natEnc f) (mg : PolyMach M ei natEnc g) : PolyMach M ei natEnc (fun x => f x + g x) :=
  pmCompLin (pmPair mf mg) tmNatAdd hasTSO_tmNatAdd

private noncomputable def pmSub {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f g : ι → ℕ}
    (mf : PolyMach M ei natEnc f) (mg : PolyMach M ei natEnc g) : PolyMach M ei natEnc (fun x => f x - g x) :=
  pmCompLin (pmPair mf mg) tmNatSub hasTSO_tmNatSub

private noncomputable def pmBitLen {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f : ι → ℕ}
    (mf : PolyMach M ei natEnc f) : PolyMach M ei natEnc (fun x => (natEnc (f x)).length) :=
  pmCompLin (g := fun n => (natEnc n).length) mf tmNatBitLen hasTSO_tmNatBitLen

private noncomputable def pmCond {M : MulSpec} {ι β : Type} {ei : ι → List Bool} {eb : β → List Bool}
    {c : ι → Bool} {f g : ι → β}
    (mc : PolyMach M ei boolBitEnc c) (mf : PolyMach M ei eb f) (mg : PolyMach M ei eb g) :
    PolyMach M ei eb (fun x => if c x then f x else g x) :=
  ⟨TM2Spec.cond mc.1 mf.1 mg.1, by
    have hmf : HasTSOOn (fun x => True ∧ c x = true) (pmT M ei) (pmS M ei) (pmL ei) mf.1 :=
      hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) mf.2
    have hmg : HasTSOOn (fun x => True ∧ c x = false) (pmT M ei) (pmS M ei) (pmL ei) mg.1 :=
      hasTSOOn_mono 1 (fun _ h => h.1) (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega) mg.2
    exact hasTSOOn_mono 8 (fun _ _ => trivial)
      (fun x _ => by have := pmL_le_pmT M ei x; have : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only [pmL] at *; split_ifs <;> omega)
      (fun x _ => by have := pmL_le_pmS M ei x; have : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only [pmL] at *; split_ifs <;> omega)
      (fun x _ => by split_ifs <;> omega)
      (hasTSOOn_cond mc.2 hmf hmg)⟩

private noncomputable def pmMax {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f g : ι → ℕ}
    (mf : PolyMach M ei natEnc f) (mg : PolyMach M ei natEnc g) : PolyMach M ei natEnc (fun x => max (f x) (g x)) :=
  let mLe := pmCompLin (pmPair mf mg) tmNatLe hasTSO_tmNatLe
  let raw := pmCond mLe mg mf
  ⟨tmSpecCongr raw.1 (fun x => by
    dsimp only; by_cases h : f x ≤ g x
    · rw [decide_eq_true h, max_eq_right h]; rfl
    · rw [decide_eq_false h]; simp [max_eq_left (le_of_not_ge h)]),
    hasTSOOn_congr _ _ raw.2⟩

private noncomputable def pmMin {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f g : ι → ℕ}
    (mf : PolyMach M ei natEnc f) (mg : PolyMach M ei natEnc g) : PolyMach M ei natEnc (fun x => min (f x) (g x)) :=
  let mLe := pmCompLin (pmPair mf mg) tmNatLe hasTSO_tmNatLe
  let raw := pmCond mLe mf mg
  ⟨tmSpecCongr raw.1 (fun x => by
    dsimp only; by_cases h : f x ≤ g x
    · rw [decide_eq_true h, min_eq_left h]; rfl
    · rw [decide_eq_false h]; simp [min_eq_right (le_of_not_ge h)]),
    hasTSOOn_congr _ _ raw.2⟩

private noncomputable def pmDiv {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f g : ι → ℕ}
    (mf : PolyMach M ei natEnc f) (mg : PolyMach M ei natEnc g) : PolyMach M ei natEnc (fun x => f x / g x) :=
  let mPair := pmPair mf mg
  ⟨TM2Spec.comp mPair.1 tmNatDiv, by
    have hDivTSO : HasTSO (fun q : ℕ × ℕ => ((natEnc q.1).length + (natEnc q.2).length + 1) ^ 2)
        (fun q : ℕ × ℕ => (natEnc q.1).length + (natEnc q.2).length + 1)
        (fun q : ℕ × ℕ => (natEnc q.1).length + (natEnc q.2).length + 1) tmNatDiv := by
      refine ⟨10 ^ 9, fun q _ => ?_⟩
      dsimp only
      have ht := tmNatDiv_timeOf_le q
      have hs := tmNatDiv_spaceOf_le q
      have ho := natEnc_length_div_le q.1 q.2
      have h1 : 1 ≤ ((natEnc q.1).length + (natEnc q.2).length + 1) ^ 2 := by nlinarith
      exact ⟨by omega, by omega, by omega⟩
    rcases mf.2 with ⟨Cf, hCf⟩; rcases mg.2 with ⟨Cg, hCg⟩
    refine hasTSOOn_mono ((Cf + Cg + 4) ^ 2 + 4) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) mPair.2 hDivTSO)
    · intro x _
      have hof := (hCf x trivial).2.2; have hog := (hCg x trivial).2.2
      have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
      have hsum : (natEnc (f x)).length + (natEnc (g x)).length + 1 ≤ (Cf + Cg + 1) * pmL ei x := by nlinarith
      have hsq : ((natEnc (f x)).length + (natEnc (g x)).length + 1) ^ 2 ≤ (Cf + Cg + 1) ^ 2 * (pmL ei x) ^ 2 := by
        calc _ ≤ ((Cf + Cg + 1) * pmL ei x) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = (Cf + Cg + 1) ^ 2 * (pmL ei x) ^ 2 := by ring
      have hLT := pmL_le_pmT M ei x
      dsimp only [pmT, pmL] at hLT hL1 hsum hsq ⊢; nlinarith
    · intro x _
      have hof := (hCf x trivial).2.2; have hog := (hCg x trivial).2.2
      have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
      have hLS := pmL_le_pmS M ei x
      dsimp only [pmS, pmL] at hLS hL1 hof hog ⊢; nlinarith
    · intro x _
      have hof := (hCf x trivial).2.2; have hog := (hCg x trivial).2.2
      have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only; nlinarith⟩

private noncomputable def pmMul {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f g : ι → ℕ}
    (hf_len : ∀ x, (natEnc (f x)).length + (natEnc (g x)).length + 2 ≤ 200 * pmL ei x)
    (mf : PolyMach M ei natEnc f) (mg : PolyMach M ei natEnc g) : PolyMach M ei natEnc (fun x => f x * g x) :=
  let mPair := pmPair mf mg
  ⟨TM2Spec.comp mPair.1 (tmNatMul M), by
    rcases mf.2 with ⟨Cf, hCf⟩; rcases mg.2 with ⟨Cg, hCg⟩
    refine hasTSOOn_mono (4 * Cf + 4 * Cg + 16) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) mPair.2 (hasTSO_tmNatMul M))
    · intro x _
      have hof := (hCf x trivial).2.2; have hog := (hCg x trivial).2.2
      have hmo : mulTimeBound M ((natEnc (f x)).length + (natEnc (g x)).length) ≤ mulTimeBound M (200 * pmL ei x) :=
        mulTimeBound_mono M (by have := hf_len x; omega)
      have hLT := pmL_le_pmT M ei x; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
      have hfgT : (natEnc (f x)).length + (natEnc (g x)).length ≤ (Cf + Cg) * pmT M ei x := by
        calc _ ≤ (Cf + Cg) * pmL ei x := by linarith
          _ ≤ (Cf + Cg) * pmT M ei x := Nat.mul_le_mul_left _ hLT
      have hmulT : (4 * Cf + 4 * Cg + 16) * pmT M ei x = 4 * ((Cf + Cg) * pmT M ei x) + 16 * pmT M ei x := by ring
      have hpe : (ei x).length ≤ pmL ei x := Nat.le_succ _
      have hmoT : mulTimeBound M ((natEnc (f x)).length + (natEnc (g x)).length) ≤ pmT M ei x :=
        le_trans hmo (by dsimp only [pmT]; omega)
      linarith only [hLT, hL1, hpe, hmoT, hfgT, hmulT]
    · intro x _
      have hof := (hCf x trivial).2.2; have hog := (hCg x trivial).2.2
      have hmo : mulTimeBound M ((natEnc (f x)).length + (natEnc (g x)).length) * maxPushCount M.tm ≤
          mulTimeBound M (200 * pmL ei x) * maxPushCount M.tm :=
        Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by have := hf_len x; omega))
      have hLS := pmL_le_pmS M ei x; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
      have hfgS : (natEnc (f x)).length + (natEnc (g x)).length ≤ (Cf + Cg) * pmS M ei x := by
        calc _ ≤ (Cf + Cg) * pmL ei x := by linarith
          _ ≤ (Cf + Cg) * pmS M ei x := Nat.mul_le_mul_left _ hLS
      have hmulS : (4 * Cf + 4 * Cg + 16) * pmS M ei x = 4 * ((Cf + Cg) * pmS M ei x) + 16 * pmS M ei x := by ring
      have hpe : (ei x).length ≤ pmL ei x := Nat.le_succ _
      have hmoS : mulTimeBound M ((natEnc (f x)).length + (natEnc (g x)).length) * maxPushCount M.tm ≤ pmS M ei x :=
        le_trans hmo (by dsimp only [pmS]; omega)
      linarith only [hLS, hL1, hpe, hmoS, hfgS, hmulS]
    · intro x _
      have hof := (hCf x trivial).2.2; have hog := (hCg x trivial).2.2
      have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _; dsimp only; linarith⟩

private noncomputable def pmISqrt {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f : ι → ℕ}
    (mf : PolyMach M ei natEnc f) : PolyMach M ei natEnc (fun x => Nat.sqrt (f x)) :=
  ⟨TM2Spec.comp mf.1 tmNatISqrt, by
    have hSqTSO : HasTSO (fun n : ℕ => ((natEnc n).length + 1) ^ 2)
        (fun n : ℕ => (natEnc n).length + 1) (fun n : ℕ => (natEnc n).length + 1) tmNatISqrt := by
      refine ⟨10 ^ 9, fun n _ => ?_⟩
      dsimp only
      have ht := tmNatISqrt_timeOf_le n; have hs := tmNatISqrt_spaceOf_le n
      have ho : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length := natEnc_length_mono (Nat.sqrt_le_self n)
      have h1 : 1 ≤ ((natEnc n).length + 1) ^ 2 := by nlinarith
      exact ⟨by omega, by omega, by omega⟩
    rcases mf.2 with ⟨Cf, hCf⟩
    refine hasTSOOn_mono ((Cf + 4) ^ 2 + 4) (fun _ _ => trivial) ?_ ?_ ?_
      (hasTSOOn_comp (fun _ _ => trivial) mf.2 hSqTSO)
    · intro x _
      have hof := (hCf x trivial).2.2; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
      have hsum : (natEnc (f x)).length + 1 ≤ (Cf + 1) * pmL ei x := by nlinarith
      have hsq : ((natEnc (f x)).length + 1) ^ 2 ≤ (Cf + 1) ^ 2 * (pmL ei x) ^ 2 := by
        calc _ ≤ ((Cf + 1) * pmL ei x) ^ 2 := Nat.pow_le_pow_left hsum 2
          _ = (Cf + 1) ^ 2 * (pmL ei x) ^ 2 := by ring
      have hLT := pmL_le_pmT M ei x
      dsimp only [pmT, pmL] at hLT hL1 hsum hsq ⊢; nlinarith
    · intro x _
      have hof := (hCf x trivial).2.2; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
      have hLS := pmL_le_pmS M ei x; dsimp only [pmS, pmL] at hLS hL1 hof ⊢; nlinarith
    · intro x _
      have hof := (hCf x trivial).2.2; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _; nlinarith⟩

private noncomputable def pmTwoPow {M : MulSpec} {ι : Type} {ei : ι → List Bool} {f : ι → ℕ}
    (hf_val : ∀ x, f x ≤ 80 * pmL ei x)
    (mf : PolyMach M ei natEnc f) : PolyMach M ei natEnc (fun x => 2 ^ f x) :=
  let mPair := pmPair mf (pmConst M ei 1)
  let raw := TM2Spec.comp mPair.1 tmNatShiftL
  ⟨tmSpecCongr raw (fun x => by dsimp only [raw]; exact one_mul _), by
    rcases mf.2 with ⟨Cf, hCf⟩
    have hraw : HasTSO (pmT M ei) (pmS M ei) (pmL ei) raw :=
      hasTSOOn_mono (4 * Cf + 200) (fun _ _ => trivial)
        (fun x _ => by
          have hv := hf_val x; have hof := (hCf x trivial).2.2
          have h1 : (natEnc 1).length = 1 := natEnc_length_one
          have hLT := pmL_le_pmT M ei x; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
          have hofT : (natEnc (f x)).length ≤ Cf * pmT M ei x := le_trans hof (Nat.mul_le_mul_left Cf hLT)
          have hvT : f x ≤ 80 * pmT M ei x := le_trans hv (Nat.mul_le_mul_left 80 hLT)
          dsimp only [pmL] at hLT hL1 hof hv hofT hvT ⊢; linarith)
        (fun x _ => by
          have hv := hf_val x; have hof := (hCf x trivial).2.2
          have h1 : (natEnc 1).length = 1 := natEnc_length_one
          have hLS := pmL_le_pmS M ei x; have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _
          have hofS : (natEnc (f x)).length ≤ Cf * pmS M ei x := le_trans hof (Nat.mul_le_mul_left Cf hLS)
          have hvS : f x ≤ 80 * pmS M ei x := le_trans hv (Nat.mul_le_mul_left 80 hLS)
          dsimp only [pmL] at hLS hL1 hof hv hofS hvS ⊢; linarith)
        (fun x _ => by
          have hv := hf_val x; have hof := (hCf x trivial).2.2
          have h1 : (natEnc 1).length = 1 := natEnc_length_one
          have hL1 : 1 ≤ pmL ei x := Nat.succ_pos _; linarith)
        (hasTSOOn_comp (fun _ _ => trivial) mPair.2 hasTSO_tmNatShiftL)
    exact hasTSOOn_congr _ _ hraw⟩

/-! ### 2.1 `tmThm1InitDerived M` (`p ↦ ((n', batchT), (U, kChunk))`) -/

def thm1InitDerivedFn (p : SieveParams) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((thm1NPrime p, thm1BatchT p), (thm1AlignUnit p, thm1ChunkSize p))

private noncomputable def tmThm1InitDerivedBundled (M : MulSpec) :
    PolyMach M paramsEnc (pairBitEnc nat2Enc nat2Enc) thm1InitDerivedFn := by
  let mN1 := pmOfLin M tmSpN1 isLinM_tmSpN1
  let mW3 := pmOfLin M tmSpW3 isLinM_tmSpW3
  let mR1 := pmOfLin M tmSpR1 isLinM_tmSpR1
  let mB2 := pmOfLin M tmSpB2 isLinM_tmSpB2
  let mK := pmOfLin M tmSpK isLinM_tmSpK
  let mL0 := pmOfLin M tmSpL0 isLinM_tmSpL0
  let mNPrime : PolyMach M paramsEnc natEnc thm1NPrime := pmMul (fun p => by
      have h := sp_all_field_lens_le p; have h1 : 1 ≤ pmL paramsEnc p := Nat.succ_pos _
      dsimp only [pmL] at h1 ⊢; omega) mK mL0
  let mBitN : PolyMach M paramsEnc natEnc thm1ConvBitN := pmAdd (pmBitLen mNPrime) (pmConst M paramsEnc 1)
  let mLenN1 := pmBitLen mN1
  let mExp60 := pmMul (fun p => by
      have h60 : (natEnc 60).length ≤ 6 := by decide
      have h1 := (sp_all_field_lens_le p).1
      have h2 := natEnc_length_le_self (natEnc p.N1hat).length
      have hL1 : 1 ≤ pmL paramsEnc p := Nat.succ_pos _; dsimp only [pmL] at hL1 ⊢; omega)
    (pmConst M paramsEnc 60) mLenN1
  let mDenomT := pmTwoPow (fun p => by
      have h1 := (sp_all_field_lens_le p).1; dsimp only [pmL]; omega) mExp60
  let m2L4 := pmAdd (pmAdd mBitN mBitN) (pmConst M paramsEnc 4)
  let mBatchT : PolyMach M paramsEnc natEnc thm1BatchT :=
    let raw := pmMin mNPrime (pmMax m2L4 (pmAdd (pmDiv mNPrime mDenomT) (pmConst M paramsEnc 1)))
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm1BatchT; simp [two_mul]), hasTSOOn_congr _ _ raw.2⟩
  let mB2W3 := pmMul (fun p => by
      have h := sp_all_field_lens_le p; have h1 : 1 ≤ pmL paramsEnc p := Nat.succ_pos _
      dsimp only [pmL] at h1 ⊢; omega) mB2 mW3
  let mU : PolyMach M paramsEnc natEnc thm1AlignUnit :=
    let raw := pmAdd mB2W3 mB2W3
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm1AlignUnit; ring), hasTSOOn_congr _ _ raw.2⟩
  let mR1Sq := pmMul (fun p => by
      have h := sp_all_field_lens_le p; have h1 : 1 ≤ pmL paramsEnc p := Nat.succ_pos _
      dsimp only [pmL] at h1 ⊢; omega) mR1 mR1
  let mNumCh := pmMul (fun p => by
      have h := sp_all_field_lens_le p; have h1 : 1 ≤ pmL paramsEnc p := Nat.succ_pos _
      have hr := natEnc_length_mul_le p.R1 p.R1
      dsimp only [pmL] at h1 ⊢; omega) mL0 mR1Sq
  let mDenCh := pmMul (fun p => by
      have h := sp_all_field_lens_le p; have h1 : 1 ≤ pmL paramsEnc p := Nat.succ_pos _
      dsimp only [pmL] at h1 ⊢; omega) mN1 mN1
  let mChunk : PolyMach M paramsEnc natEnc thm1ChunkSize :=
    let raw := pmCond (pmCompLin (pmPair mN1 (pmConst M paramsEnc 0)) tmNatEq hasTSO_tmNatEq)
      (pmConst M paramsEnc 1) (pmMax (pmConst M paramsEnc 1) (pmDiv mNumCh mDenCh))
    ⟨tmSpecCongr raw.1 (fun p => by unfold thm1ChunkSize; by_cases h : p.N1hat = 0 <;> simp [h]),
      hasTSOOn_congr _ _ raw.2⟩
  exact pmPair (pmPair mNPrime mBatchT) (pmPair mU mChunk)

noncomputable def tmThm1InitDerived (M : MulSpec) :
    TM2Spec paramsEnc (pairBitEnc nat2Enc nat2Enc) thm1InitDerivedFn :=
  (tmThm1InitDerivedBundled M).1

theorem tmThm1InitDerived_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ p : SieveParams,
      let L := (paramsEnc p).length + 1
      (tmThm1InitDerived M).timeOf p ≤ C * (L ^ 2 + mulTimeBound M (200 * L)) ∧
      (tmThm1InitDerived M).spaceOf p ≤ C * (L + mulTimeBound M (200 * L) * maxPushCount M.tm) ∧
      (pairBitEnc nat2Enc nat2Enc (thm1InitDerivedFn p)).length ≤ C * L := by
  rcases (tmThm1InitDerivedBundled M).2 with ⟨C, hC⟩
  exact ⟨C, fun p => hC p trivial⟩

attribute [irreducible] tmThm1InitDerived

/-! ### 2.2 `tmThm1IntervalParams M` (`(p, L) ↦ ((cp, cpNear), (e, L2))`) -/

abbrev Thm1IvParams := (ConvParams × ConvParams) × (ℕ × ℕ)
abbrev thm1IvParamsEnc : Thm1IvParams → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc convParamsEnc) nat2Enc

def thm1IntervalParamsFn (q : SieveParams × ℕ) : Thm1IvParams :=
  ((thm1OuterConvParams q.1 q.2, thm1NearConvParams q.1 q.2), (thm1NearE q.1, thm1NearL2 q.1 q.2))

private lemma pl_lens (q : SieveParams × ℕ) :
    (paramsEnc q.1).length + 1 ≤ pmL (pairBitEnc paramsEnc natEnc) q ∧
    (natEnc q.2).length ≤ pmL (pairBitEnc paramsEnc natEnc) q := by
  dsimp only [pmL]; rw [pairBitEnc_length]; omega

private noncomputable def tmThm1IntervalParamsBundled (M : MulSpec) :
    PolyMach M (pairBitEnc paramsEnc natEnc) thm1IvParamsEnc thm1IntervalParamsFn := by
  let eIn := pairBitEnc paramsEnc natEnc
  let mP := pmOfLin M (TM2Spec.fst paramsEnc natEnc) (hasTSO_fst _ _)
  let mL := pmOfLin M (TM2Spec.snd paramsEnc natEnc) (hasTSO_snd _ _)
  let sp := fun {f : SieveParams → ℕ} (m : TM2Spec paramsEnc natEnc f) (hm : IsLinM m) =>
    pmCompLin mP m hm
  let mN1 := sp tmSpN1 isLinM_tmSpN1
  let mW1 := sp tmSpW1 isLinM_tmSpW1
  let mW2 := sp tmSpW2 isLinM_tmSpW2
  let mW3 := sp tmSpW3 isLinM_tmSpW3
  let mQ := sp tmSpQ isLinM_tmSpQ
  let mR2 := sp tmSpR2 isLinM_tmSpR2
  let mR4 := sp tmSpR4 isLinM_tmSpR4
  let mB1 := sp tmSpB1 isLinM_tmSpB1
  let mB2 := sp tmSpB2 isLinM_tmSpB2
  let mK := sp tmSpK isLinM_tmSpK
  let mL0 := sp tmSpL0 isLinM_tmSpL0
  let mIr := sp tmSpIrred isLinM_tmSpIrred
  let mNPrime : PolyMach M eIn natEnc (fun q => thm1NPrime q.1) := pmMul (fun q => by
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q; have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _
      dsimp only [eIn] at h1 ⊢; omega) mK mL0
  let mBitN : PolyMach M eIn natEnc (fun q => thm1ConvBitN q.1) := pmAdd (pmBitLen mNPrime) (pmConst M eIn 1)
  let mLenN1 := pmBitLen mN1
  let mB2R4 := pmMul (fun q => by
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q; have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _
      dsimp only [eIn] at h1 ⊢; omega) mB2 mR4
  let m12BitN := pmMul (fun q => by
      have h12 : (natEnc 12).length ≤ 4 := by decide
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q
      have hnp := natEnc_length_mul_le q.1.K q.1.L0
      have hl := natEnc_length_le_self (natEnc (thm1NPrime q.1)).length
      have ha := natEnc_length_add_le (natEnc (thm1NPrime q.1)).length 1
      have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _; rw [natEnc_length_one] at ha
      dsimp only [eIn] at h1 ⊢; unfold thm1ConvBitN thm1NPrime at *; omega) (pmConst M eIn 12) mBitN
  let mConvB : PolyMach M eIn natEnc (fun q => thm1ConvB q.1) :=
    let raw := pmAdd (pmAdd m12BitN (pmAdd mB2R4 mB2R4)) (pmConst M eIn 80)
    ⟨tmSpecCongr raw.1 (fun q => by unfold thm1ConvB; ring), hasTSOOn_congr _ _ raw.2⟩
  let m20BitN := pmMul (fun q => by
      have h20 : (natEnc 20).length ≤ 5 := by decide
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q
      have hnp := natEnc_length_mul_le q.1.K q.1.L0
      have hl := natEnc_length_le_self (natEnc (thm1NPrime q.1)).length
      have ha := natEnc_length_add_le (natEnc (thm1NPrime q.1)).length 1
      have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _; rw [natEnc_length_one] at ha
      dsimp only [eIn] at h1 ⊢; unfold thm1ConvBitN thm1NPrime at *; omega) (pmConst M eIn 20) mBitN
  let m4B2R4 := pmAdd (pmAdd mB2R4 mB2R4) (pmAdd mB2R4 mB2R4)
  let mConvB3 : PolyMach M eIn natEnc (fun q => thm1ConvB3 q.1) :=
    let raw := pmAdd (pmAdd (pmAdd (pmAdd mConvB mConvB) m20BitN) m4B2R4) (pmConst M eIn 100)
    ⟨tmSpecCongr raw.1 (fun q => by unfold thm1ConvB3; ring), hasTSOOn_congr _ _ raw.2⟩
  let mB2W3 := pmMul (fun q => by
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q; have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _
      dsimp only [eIn] at h1 ⊢; omega) mB2 mW3
  let mOutP := pmCond (pmCompLin (pmPair mB2W3 (pmConst M eIn 0)) tmNatEq hasTSO_tmNatEq)
    (pmConst M eIn 1) (pmMax (pmConst M eIn 1) (pmDiv (pmAdd mL mL) mB2W3))
  let mOutS := pmMax (pmConst M eIn 2) (pmBitLen (pmAdd mOutP mOutP))
  let mG12 := pmPair (pmPair mW1 mQ) (pmPair mB2 mR4)
  let mTail := pmPair (pmPair mB1 mR2) (pmPair mIr mW2)
  let mOuterCp : PolyMach M eIn convParamsEnc (fun q => thm1OuterConvParams q.1 q.2) :=
    let raw := pmPair (pmPair mG12 (pmPair (pmPair mOutP mOutS) (pmPair mConvB mConvB3))) mTail
    ⟨tmSpecCongr raw.1 (fun q => by
      unfold thm1OuterConvParams; dsimp only; rw [← two_mul q.2]
      by_cases h : q.1.B2 * q.1.W3 = 0 <;> simp [h, two_mul]), hasTSOOn_congr _ _ raw.2⟩
  let m10LenN1 := pmMul (fun q => by
      have h10 : (natEnc 10).length ≤ 4 := by decide
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q
      have h2 := natEnc_length_le_self (natEnc q.1.N1hat).length
      have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _; dsimp only [eIn] at h1 ⊢; omega) (pmConst M eIn 10) mLenN1
  let mNearE : PolyMach M eIn natEnc (fun q => thm1NearE q.1) :=
    pmMax (pmConst M eIn 1) (pmAdd m10LenN1 (pmConst M eIn 2))
  let mTwoE := pmTwoPow (fun q => by
      have h := sp_all_field_lens_le q.1; have hq := pl_lens q; have h1 : 1 ≤ pmL eIn q := Nat.succ_pos _
      dsimp only [eIn] at h1 ⊢; unfold thm1NearE; omega) mNearE
  let hTwoE_len : ∀ q : SieveParams × ℕ, (natEnc (2 ^ thm1NearE q.1)).length ≤ 14 * pmL (pairBitEnc paramsEnc natEnc) q := fun q => by
    have h := sp_all_field_lens_le q.1; have hq := pl_lens q; have h1 : 1 ≤ pmL (pairBitEnc paramsEnc natEnc) q := Nat.succ_pos _
    rw [natEnc_length_eq_log2_add_one (by positivity), Nat.log_pow (by decide : 1 < 2)]
    unfold thm1NearE; omega
  let m2TwoE := pmAdd mTwoE mTwoE
  let mUnit := pmMul (fun q => by
      have ha := natEnc_length_add_le (2 ^ thm1NearE q.1) (2 ^ thm1NearE q.1)
      have hb := natEnc_length_mul_le q.1.B2 q.1.W3
      have h1 := hTwoE_len q; have h := sp_all_field_lens_le q.1; have hq := pl_lens q
      have hpos : 1 ≤ pmL (pairBitEnc paramsEnc natEnc) q := Nat.succ_pos _; dsimp only [eIn]; omega) m2TwoE mB2W3
  let m4L := pmAdd (pmAdd mL mL) (pmAdd mL mL)
  let mNearP_q := pmMax (pmConst M eIn 1) (pmDiv (pmSub (pmAdd m4L mUnit) (pmConst M eIn 1)) mUnit)
  let mNearP : PolyMach M eIn natEnc (fun q => thm1NearP q.1 q.2) :=
    let raw := pmCond (pmCompLin (pmPair mUnit (pmConst M eIn 0)) tmNatEq hasTSO_tmNatEq)
      (pmConst M eIn 2) (pmAdd mNearP_q mNearP_q)
    ⟨tmSpecCongr raw.1 (fun q => by
      unfold thm1NearP; dsimp only
      have h4 : q.2 + q.2 + (q.2 + q.2) = 4 * q.2 := by ring
      have hu : (2 ^ thm1NearE q.1 + 2 ^ thm1NearE q.1) * (q.1.B2 * q.1.W3) = 2 * 2 ^ thm1NearE q.1 * q.1.B2 * q.1.W3 := by ring
      rw [h4, hu]; by_cases h : 2 * 2 ^ thm1NearE q.1 * q.1.B2 * q.1.W3 = 0
      · simp [h]
      · simp [h, ← two_mul]), hasTSOOn_congr _ _ raw.2⟩
  let mNearS := pmMax (pmConst M eIn 2) (pmBitLen (pmAdd mNearP mNearP))
  let mNearCp : PolyMach M eIn convParamsEnc (fun q => thm1NearConvParams q.1 q.2) :=
    let raw := pmPair (pmPair mG12 (pmPair (pmPair mNearP mNearS) (pmPair mConvB mConvB3))) mTail
    ⟨tmSpecCongr raw.1 (fun q => by unfold thm1NearConvParams; dsimp only; rw [← two_mul]),
      hasTSOOn_congr _ _ raw.2⟩
  let mNearL2 : PolyMach M eIn natEnc (fun q => thm1NearL2 q.1 q.2) :=
    let raw := pmMul (fun q => by
        have hpos : 1 ≤ pmL (pairBitEnc paramsEnc natEnc) q := Nat.succ_pos _
        have h := sp_all_field_lens_le q.1; have hq := pl_lens q
        have hBW := natEnc_length_mul_le q.1.B2 q.1.W3
        have hP_l : (natEnc (thm1NearP q.1 q.2)).length ≤ 25 * pmL (pairBitEnc paramsEnc natEnc) q := by
          unfold thm1NearP; dsimp only; split_ifs
          · have : (natEnc 2).length = 2 := rfl; omega
          · set u := 2 * 2 ^ thm1NearE q.1 * q.1.B2 * q.1.W3
            have hu_l : (natEnc u).length ≤ 20 * pmL (pairBitEnc paramsEnc natEnc) q := by
              have h1 := hTwoE_len q
              have hm1 := natEnc_length_mul_le 2 (2 ^ thm1NearE q.1)
              have hm2 := natEnc_length_mul_le (2 * 2 ^ thm1NearE q.1) q.1.B2
              have hm3 := natEnc_length_mul_le (2 * 2 ^ thm1NearE q.1 * q.1.B2) q.1.W3
              have h2l : (natEnc 2).length = 2 := rfl
              dsimp only [u]; omega
            have h4l : (natEnc (4 * q.2)).length ≤ pmL (pairBitEnc paramsEnc natEnc) q + 3 := by
              have hm := natEnc_length_mul_le 4 q.2; have h4 : (natEnc 4).length = 3 := rfl; omega
            have hdiv := natEnc_length_div_le (4 * q.2 + u - 1) u
            have hsub := natEnc_length_sub_le (4 * q.2 + u) 1
            have hadd := natEnc_length_add_le (4 * q.2) u
            have hm2 := natEnc_length_mul_le 2 (max 1 ((4 * q.2 + u - 1) / u))
            have h2l : (natEnc 2).length = 2 := rfl
            by_cases h1 : 1 ≤ (4 * q.2 + u - 1) / u
            · rw [max_eq_right h1] at hm2 ⊢; omega
            · rw [max_eq_left (by omega)] at hm2 ⊢; rw [natEnc_length_one] at hm2; omega
        dsimp only [eIn]; omega) mNearP mB2W3
    ⟨tmSpecCongr raw.1 (fun q => by unfold thm1NearL2; ring), hasTSOOn_congr _ _ raw.2⟩
  exact pmPair (pmPair mOuterCp mNearCp) (pmPair mNearE mNearL2)

noncomputable def tmThm1IntervalParams (M : MulSpec) :
    TM2Spec (pairBitEnc paramsEnc natEnc) thm1IvParamsEnc thm1IntervalParamsFn :=
  (tmThm1IntervalParamsBundled M).1

theorem tmThm1IntervalParams_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (p : SieveParams) (L_iv : ℕ),
      let L := (pairBitEnc paramsEnc natEnc (p, L_iv)).length + 1
      (tmThm1IntervalParams M).timeOf (p, L_iv) ≤ C * (L ^ 2 + mulTimeBound M (200 * L)) ∧
      (tmThm1IntervalParams M).spaceOf (p, L_iv) ≤ C * (L + mulTimeBound M (200 * L) * maxPushCount M.tm) ∧
      (thm1IvParamsEnc (thm1IntervalParamsFn (p, L_iv))).length ≤ C * L := by
  rcases (tmThm1IntervalParamsBundled M).2 with ⟨C, hC⟩
  exact ⟨C, fun p L_iv => hC (p, L_iv) trivial⟩

attribute [irreducible] tmThm1IntervalParams

/-! ### 2.3 `tmThm1AM M` (`(K0, M_val) ↦ thm1AM K0 M_val`) -/

private noncomputable def tmThm1AMBundled (M : MulSpec) :
    PolyMach M nat2Enc natEnc (fun q => thm1AM q.1 q.2) := by
  let mK := pmOfLin M (TM2Spec.fst natEnc natEnc) (hasTSO_fst _ _)
  let mM := pmOfLin M (TM2Spec.snd natEnc natEnc) (hasTSO_snd _ _)
  let mR := pmISqrt mK
  let mR2 := pmMul (fun q => by
      have h1 : (natEnc (Nat.sqrt q.1)).length ≤ (natEnc q.1).length := natEnc_length_mono (Nat.sqrt_le_self _)
      have h2 : (natEnc q.1).length ≤ pmL nat2Enc q := by dsimp only [pmL, nat2Enc]; rw [pairBitEnc_length]; omega
      have h3 : 1 ≤ pmL nat2Enc q := Nat.succ_pos _; dsimp only [nat2Enc] at h2 h3 ⊢; omega) mR mR
  let mCeilSq : PolyMach M nat2Enc natEnc (fun q => thm1CeilSqrt q.1) :=
    let raw := pmCond (pmCompLin (pmPair mR2 mK) tmNatEq hasTSO_tmNatEq) mR (pmAdd mR (pmConst M nat2Enc 1))
    ⟨tmSpecCongr raw.1 (fun q => by unfold thm1CeilSqrt; dsimp only; by_cases h : Nat.sqrt q.1 * Nat.sqrt q.1 = q.1 <;> simp [h]),
      hasTSOOn_congr _ _ raw.2⟩
  let mQuot := pmDiv (pmSub (pmAdd mCeilSq mM) (pmConst M nat2Enc 1)) mM
  let raw := pmCond (pmCompLin (pmPair mM (pmConst M nat2Enc 0)) tmNatEq hasTSO_tmNatEq)
    (pmConst M nat2Enc 3) (pmMax (pmConst M nat2Enc 3) mQuot)
  exact ⟨tmSpecCongr raw.1 (fun q => by unfold thm1AM; by_cases h : q.2 = 0 <;> simp [h]),
    hasTSOOn_congr _ _ raw.2⟩

noncomputable def tmThm1AM (M : MulSpec) :
    TM2Spec nat2Enc natEnc (fun q => thm1AM q.1 q.2) :=
  (tmThm1AMBundled M).1

theorem tmThm1AM_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (K0 M_val : ℕ),
      let L := (nat2Enc (K0, M_val)).length + 1
      (tmThm1AM M).timeOf (K0, M_val) ≤ C * (L ^ 2 + mulTimeBound M (200 * L)) ∧
      (tmThm1AM M).spaceOf (K0, M_val) ≤ C * (L + mulTimeBound M (200 * L) * maxPushCount M.tm) ∧
      (natEnc (thm1AM K0 M_val)).length ≤ C * L := by
  rcases (tmThm1AMBundled M).2 with ⟨C, hC⟩
  exact ⟨C, fun K0 M_val => hC (K0, M_val) trivial⟩

attribute [irreducible] tmThm1AM

/-! ### 2.4 `tmThm1ChildInterval M` (`((U, a), (X, L)) ↦ thm1ChildInterval U X L a`) -/

private noncomputable def tmThm1ChildIntervalBundled (M : MulSpec) :
    PolyMach M (pairBitEnc nat2Enc nat2Enc) nat2Enc (fun q => thm1ChildInterval q.1.1 q.2.1 q.2.2 q.1.2) := by
  let eIn := pairBitEnc nat2Enc nat2Enc
  let mUa := pmOfLin M (TM2Spec.fst nat2Enc nat2Enc) (hasTSO_fst _ _)
  let mXL := pmOfLin M (TM2Spec.snd nat2Enc nat2Enc) (hasTSO_snd _ _)
  let mU := pmCompLin mUa (TM2Spec.fst natEnc natEnc) (hasTSO_fst _ _)
  let mA := pmCompLin mUa (TM2Spec.snd natEnc natEnc) (hasTSO_snd _ _)
  let mX := pmCompLin mXL (TM2Spec.fst natEnc natEnc) (hasTSO_fst _ _)
  let mL := pmCompLin mXL (TM2Spec.snd natEnc natEnc) (hasTSO_snd _ _)
  have hLens : ∀ q : (ℕ × ℕ) × (ℕ × ℕ),
      (natEnc q.1.1).length ≤ pmL (pairBitEnc nat2Enc nat2Enc) q ∧ (natEnc q.1.2).length ≤ pmL (pairBitEnc nat2Enc nat2Enc) q ∧
      (natEnc q.2.1).length ≤ pmL (pairBitEnc nat2Enc nat2Enc) q ∧ (natEnc q.2.2).length ≤ pmL (pairBitEnc nat2Enc nat2Enc) q := fun q => by
    dsimp only [pmL, nat2Enc]; simp only [pairBitEnc_length]; omega
  let mA2 := pmMul (fun q => by have := hLens q; have : 1 ≤ pmL (pairBitEnc nat2Enc nat2Enc) q := Nat.succ_pos _; omega) mA mA
  let mLoRaw := pmDiv mX mA2
  let mHiRaw := pmDiv (pmSub (pmAdd (pmAdd mX mL) mA2) (pmConst M eIn 1)) mA2
  let mXa := pmMul (fun q => by
      have h := hLens q; have : 1 ≤ pmL (pairBitEnc nat2Enc nat2Enc) q := Nat.succ_pos _
      have hd1 := natEnc_length_div_le q.2.1 (q.1.2 * q.1.2)
      have hd2 := natEnc_length_div_le (q.2.1 / (q.1.2 * q.1.2)) q.1.1
      omega) (pmDiv mLoRaw mU) mU
  let mHiA := pmMul (fun q => by
      have h := hLens q; have : 1 ≤ pmL (pairBitEnc nat2Enc nat2Enc) q := Nat.succ_pos _
      have ha2 := natEnc_length_mul_le q.1.2 q.1.2
      have h1 := natEnc_length_add_le q.2.1 q.2.2
      have h2 := natEnc_length_add_le (q.2.1 + q.2.2) (q.1.2 * q.1.2)
      have h3 := natEnc_length_sub_le (q.2.1 + q.2.2 + q.1.2 * q.1.2) 1
      have h4 := natEnc_length_div_le (q.2.1 + q.2.2 + q.1.2 * q.1.2 - 1) (q.1.2 * q.1.2)
      have h5 := natEnc_length_add_le ((q.2.1 + q.2.2 + q.1.2 * q.1.2 - 1) / (q.1.2 * q.1.2)) q.1.1
      have h6 := natEnc_length_sub_le ((q.2.1 + q.2.2 + q.1.2 * q.1.2 - 1) / (q.1.2 * q.1.2) + q.1.1) 1
      have h7 := natEnc_length_div_le ((q.2.1 + q.2.2 + q.1.2 * q.1.2 - 1) / (q.1.2 * q.1.2) + q.1.1 - 1) q.1.1
      omega) (pmDiv (pmSub (pmAdd mHiRaw mU) (pmConst M eIn 1)) mU) mU
  let mZero := pmPair (pmConst M eIn 0) (pmConst M eIn 0)
  let mRes := pmPair mXa (pmSub mHiA mXa)
  let mU0 := pmCompLin (pmPair mU (pmConst M eIn 0)) tmNatEq hasTSO_tmNatEq
  let mA20 := pmCompLin (pmPair mA2 (pmConst M eIn 0)) tmNatEq hasTSO_tmNatEq
  let raw := pmCond mU0 mZero (pmCond mA20 mZero mRes)
  exact ⟨tmSpecCongr raw.1 (fun q => by
      unfold thm1ChildInterval; dsimp only
      by_cases hU : q.1.1 = 0
      · simp [hU]
      · by_cases hA : q.1.2 * q.1.2 = 0 <;> simp [hU, hA]),
    hasTSOOn_congr _ _ raw.2⟩

noncomputable def tmThm1ChildInterval (M : MulSpec) :
    TM2Spec (pairBitEnc nat2Enc nat2Enc) nat2Enc (fun q => thm1ChildInterval q.1.1 q.2.1 q.2.2 q.1.2) :=
  (tmThm1ChildIntervalBundled M).1

theorem tmThm1ChildInterval_bounds (M : MulSpec) :
    ∃ C : ℕ, ∀ (U a X L_iv : ℕ),
      let L := (pairBitEnc nat2Enc nat2Enc ((U, a), (X, L_iv))).length + 1
      (tmThm1ChildInterval M).timeOf ((U, a), (X, L_iv)) ≤ C * (L ^ 2 + mulTimeBound M (200 * L)) ∧
      (tmThm1ChildInterval M).spaceOf ((U, a), (X, L_iv)) ≤ C * (L + mulTimeBound M (200 * L) * maxPushCount M.tm) ∧
      (nat2Enc (thm1ChildInterval U X L_iv a)).length ≤ C * L := by
  rcases (tmThm1ChildIntervalBundled M).2 with ⟨C, hC⟩
  exact ⟨C, fun U a X L_iv => hC ((U, a), (X, L_iv)) trivial⟩

attribute [irreducible] tmThm1ChildInterval

/-! ## Section 3: Pure Syndrome-XOR Partition Correctness for `Rec(X, L, M)` -/

section RemIndicatorClassical
open scoped Classical

/-- Remaining odd-square-prime indicator on `[X, X + L)` for odd multipliers `a ∈ [curA, A)`:
`decide m.Prime ⊕ decide (∃ a p, Odd a ∧ curA ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a² * p)`. -/
noncomputable def thm1RemIndicator (curA A m : ℕ) : Bool :=
  xor (decide m.Prime)
    (decide (∃ a p : ℕ, Odd a ∧ curA ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p))

/-- At `curA ≥ A`, `thm1RemIndicator curA A m = decide m.Prime`. -/
lemma thm1RemIndicator_done {curA A : ℕ} (h : A ≤ curA) (m : ℕ) :
    thm1RemIndicator curA A m = decide m.Prime := by
  unfold thm1RemIndicator
  have hno : ¬ ∃ a p : ℕ, Odd a ∧ curA ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p := by
    rintro ⟨a, _, _, h1, h2, _⟩; omega
  rw [decide_eq_false hno, Bool.xor_false]

/-- **Base XOR Step (`E_large`):**
For any `X ≥ 3`, `L, M` with `(X + L) * M² ≤ 2 * K₀ * L₀`, `K₀ ≤ (M * A)²`, `3 ≤ A`, and
`gapDecode P_base = thm2OddPrimesBelow (2 * L₀)`, XORing `oddSquarePrimeIndicator m` with
`elimOddSquaresFrom A X (X + L) P_base` produces `thm1RemIndicator 3 A m` for every `m ∈ [X, X + L)`! -/
theorem oddSquarePrimeIndicator_xor_largeElim_eq
    {X L K0 L0 M A : ℕ} {P_base : List ℕ}
    (hX3 : 3 ≤ X) (hM : 1 ≤ M) (hA3 : 3 ≤ A) (hK_le : K0 ≤ (M * A) ^ 2)
    (hXL_hi : (X + L) * (M * M) ≤ 2 * (K0 * L0))
    (hP : gapDecode P_base = thm2OddPrimesBelow (2 * L0)) :
    ∀ m, X ≤ m → m < X + L →
      xor (oddSquarePrimeIndicator m)
          (decide ((gapDecode (elimOddSquaresFrom A X (X + L) P_base)).count m % 2 = 1)) =
        thm1RemIndicator 3 A m := by
  intro m hXm hmXL
  have hP_pw : (gapDecode P_base).Pairwise (· < ·) := by
    rw [hP]; exact thm2OddPrimesBelow_pairwise_lt (2 * L0)
  have hP_mem : ∀ p, p ∈ gapDecode P_base ↔ p.Prime ∧ 3 ≤ p ∧ p < 2 * L0 := by
    intro p; rw [hP, thm2OddPrimesBelow_mem_iff]
  have hP_pr : ∀ p ∈ gapDecode P_base, p.Prime := fun p hp => (hP_mem p).mp hp |>.1
  have hdec : gapDecode (elimOddSquaresFrom A X (X + L) P_base) =
      oddSquarePrimesIn A X (X + L) (gapDecode P_base) :=
    gapDecode_elimOddSquaresFrom A X (X + L) P_base
  have hE_nd : (oddSquarePrimesIn A X (X + L) (gapDecode P_base)).Nodup :=
    (oddSquarePrimesIn_pairwise_lt (hP_pw.imp ne_of_lt) hP_pr).imp ne_of_lt
  have hcnt : decide ((gapDecode (elimOddSquaresFrom A X (X + L) P_base)).count m % 2 = 1) =
      decide (m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base)) := by
    rw [hdec, List.Nodup.count hE_nd]
    by_cases hm : m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base) <;> simp [hm]
  rw [hcnt]
  have hE_iff : m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base) ↔
      ∃ a p, Odd a ∧ A ≤ a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p := by
    rw [mem_oddSquarePrimesIn]
    constructor
    · rintro ⟨a, p, haOdd, haA, hpMem, _, _, _, rfl⟩
      have hp := (hP_mem p).mp hpMem
      exact ⟨a, p, haOdd, haA, hp.1, by omega, rfl⟩
    · rintro ⟨a, p, haOdd, haA, hpPr, hpNe2, rfl⟩
      have hp3 : 3 ≤ p := by have := hpPr.two_le; omega
      have hp_lt : p < 2 * L0 := by
        have h1 : (a ^ 2 * p) * (M * M) < 2 * (K0 * L0) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hmXL (Nat.mul_pos hM hM)) hXL_hi
        have h2 : K0 ≤ (M * a) ^ 2 := le_trans hK_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left M haA) 2)
        have h3 : 2 * (K0 * L0) ≤ 2 * ((M * a) ^ 2 * L0) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L0 h2)
        have h4 : (M * a) ^ 2 * p < (M * a) ^ 2 * (2 * L0) := by
          have hr1 : (a ^ 2 * p) * (M * M) = (M * a) ^ 2 * p := by ring
          have hr2 : 2 * ((M * a) ^ 2 * L0) = (M * a) ^ 2 * (2 * L0) := by ring
          linarith only [h1, h3, hr1, hr2]
        exact Nat.lt_of_mul_lt_mul_left h4
      exact ⟨a, p, haOdd, haA, (hP_mem p).mpr ⟨hpPr, hp3, hp_lt⟩, by omega, hXm, hmXL, rfl⟩
  unfold oddSquarePrimeIndicator thm1RemIndicator
  by_cases hmp : m.Prime
  · have hA1 : ∃ a p, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p :=
      ⟨1, m, ⟨0, rfl⟩, hmp, by omega, by ring⟩
    have hno3 : ∀ a p, 3 ≤ a → p.Prime → m ≠ a ^ 2 * p := by
      intro a p ha3 hpPr heq
      have hdvd : a ^ 2 ∣ m := ⟨p, heq⟩
      rcases hmp.eq_one_or_self_of_dvd (a ^ 2) hdvd with h1 | h2
      · nlinarith
      · have hp2 : 2 ≤ p := hpPr.two_le; nlinarith
    have hE0 : ¬ (m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base)) := by
      rw [hE_iff]; rintro ⟨a, p, _, haA, hpPr, _, heq⟩; exact hno3 a p (by omega) hpPr heq
    have hR0 : ¬ ∃ a p, Odd a ∧ 3 ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p := by
      rintro ⟨a, p, _, ha3, _, hpPr, _, heq⟩; exact hno3 a p ha3 hpPr heq
    rw [decide_eq_true hA1, decide_eq_false hE0, decide_eq_true hmp, decide_eq_false hR0]
  · simp only [hmp, decide_false, Bool.false_xor]
    by_cases hrep : ∃ a p, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p
    · rcases hrep with ⟨a, p, haOdd, hpPr, hpNe2, hmEq⟩
      have ha3 : 3 ≤ a := by
        rcases haOdd with ⟨k, rfl⟩
        by_cases hk : k = 0
        · subst hk; simp at hmEq; subst hmEq; exact absurd hpPr hmp
        · omega
      have huniq : ∀ a' p', Odd a' → p'.Prime → m = a' ^ 2 * p' → a' = a ∧ p' = p := by
        intro a' p' _ hp' heq'
        have ha_pos : 0 < a := by omega
        have ha'_pos : 0 < a' := by
          rcases Nat.eq_zero_or_pos a' with rfl | hpos
          · simp at heq'; subst heq'; have := hpPr.two_le; nlinarith
          · exact hpos
        exact PrimeMTM.odd_square_prime_unique ha'_pos ha_pos hp' hpPr (heq'.symm.trans hmEq)
      by_cases haA : A ≤ a
      · have hE1 : m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base) :=
          hE_iff.mpr ⟨a, p, haOdd, haA, hpPr, hpNe2, hmEq⟩
        have hR0 : ¬ ∃ a' p', Odd a' ∧ 3 ≤ a' ∧ a' < A ∧ p'.Prime ∧ p' ≠ 2 ∧ m = a' ^ 2 * p' := by
          rintro ⟨a', p', ha'Odd, _, ha'Lt, hp'Pr, _, heq'⟩
          have := (huniq a' p' ha'Odd hp'Pr heq').1; omega
        have hI1 : ∃ a' p', Odd a' ∧ p'.Prime ∧ p' ≠ 2 ∧ m = a' ^ 2 * p' := ⟨a, p, haOdd, hpPr, hpNe2, hmEq⟩
        rw [decide_eq_true hI1, decide_eq_true hE1, decide_eq_false hR0]; rfl
      · have hE0 : ¬ (m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base)) := by
          rw [hE_iff]; rintro ⟨a', p', ha'Odd, ha'Ge, hp'Pr, _, heq'⟩
          have := (huniq a' p' ha'Odd hp'Pr heq').1; omega
        have hR1 : ∃ a' p', Odd a' ∧ 3 ≤ a' ∧ a' < A ∧ p'.Prime ∧ p' ≠ 2 ∧ m = a' ^ 2 * p' :=
          ⟨a, p, haOdd, ha3, by omega, hpPr, hpNe2, hmEq⟩
        have hI1 : ∃ a' p', Odd a' ∧ p'.Prime ∧ p' ≠ 2 ∧ m = a' ^ 2 * p' := ⟨a, p, haOdd, hpPr, hpNe2, hmEq⟩
        rw [decide_eq_true hI1, decide_eq_false hE0, decide_eq_true hR1]; rfl
    · have hE0 : ¬ (m ∈ oddSquarePrimesIn A X (X + L) (gapDecode P_base)) := by
        rw [hE_iff]; rintro ⟨a, p, haOdd, _, hpPr, hpNe2, heq⟩; exact hrep ⟨a, p, haOdd, hpPr, hpNe2, heq⟩
      have hR0 : ¬ ∃ a p, Odd a ∧ 3 ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p := by
        rintro ⟨a, p, haOdd, _, _, hpPr, hpNe2, heq⟩; exact hrep ⟨a, p, haOdd, hpPr, hpNe2, heq⟩
      rw [decide_eq_false hrep, decide_eq_false hE0, decide_eq_false hR0]; rfl

/-- **Single-Multiplier XOR Step (`E_a`):**
If `Odd curA`, `3 ≤ curA < A`, and `gapDecode G_a` is a strictly increasing list of odd primes
covering `[X / curA², ⌈(X + L) / curA²⌉)` (specifically, containing every odd prime `p` with
`X ≤ curA² * p < X + L`), then XORing `thm1RemIndicator curA A m` with `extractRunGaps curA X (X + L) G_a`
advances `curA` to `curA + 2` for every `m ∈ [X, X + L)`! -/
theorem remOddSq_xor_singleA_eq
    {X L curA A : ℕ} {G_a : List ℕ}
    (hOdd : Odd curA) (h3 : 3 ≤ curA) (hLt : curA < A)
    (hG_pw : (gapDecode G_a).Pairwise (· < ·))
    (hG_oddPr : ∀ p ∈ gapDecode G_a, p.Prime ∧ p ≠ 2)
    (hG_cov : ∀ p : ℕ, p.Prime → p ≠ 2 → X ≤ curA ^ 2 * p → curA ^ 2 * p < X + L → p ∈ gapDecode G_a) :
    ∀ m, X ≤ m → m < X + L →
      xor (thm1RemIndicator curA A m)
          (decide ((gapDecode (extractRunGaps curA X (X + L) G_a)).count m % 2 = 1)) =
        thm1RemIndicator (curA + 2) A m := by
  intro m hXm hmXL
  have hpos : 0 < curA := by omega
  have hdec : gapDecode (extractRunGaps curA X (X + L) G_a) = runFor curA X (X + L) (gapDecode G_a) :=
    gapDecode_extractRunGaps hpos G_a
  have hrun_nd : (runFor curA X (X + L) (gapDecode G_a)).Nodup := by
    unfold runFor
    have hpw_f := hG_pw.filter (fun p => decide (0 < p ∧ X ≤ curA ^ 2 * p ∧ curA ^ 2 * p < X + L))
    have hpw_m : (((gapDecode G_a).filter (fun p => decide (0 < p ∧ X ≤ curA ^ 2 * p ∧ curA ^ 2 * p < X + L))).map
        (curA ^ 2 * ·)).Pairwise (· < ·) :=
      List.Pairwise.map (curA ^ 2 * ·) (fun a b hab => Nat.mul_lt_mul_of_pos_left hab (by positivity)) hpw_f
    exact hpw_m.imp ne_of_lt
  have hcnt : decide ((gapDecode (extractRunGaps curA X (X + L) G_a)).count m % 2 = 1) =
      decide (m ∈ runFor curA X (X + L) (gapDecode G_a)) := by
    rw [hdec, List.Nodup.count hrun_nd]
    by_cases hm : m ∈ runFor curA X (X + L) (gapDecode G_a) <;> simp [hm]
  rw [hcnt]
  have hRun_iff : m ∈ runFor curA X (X + L) (gapDecode G_a) ↔
      ∃ p, p.Prime ∧ p ≠ 2 ∧ m = curA ^ 2 * p := by
    unfold runFor
    rw [List.mem_map]
    constructor
    · rintro ⟨p, hpF, rfl⟩
      have hpG := (List.mem_filter.mp hpF).1
      exact ⟨p, (hG_oddPr p hpG).1, (hG_oddPr p hpG).2, rfl⟩
    · rintro ⟨p, hpPr, hpNe2, rfl⟩
      refine ⟨p, List.mem_filter.mpr ⟨hG_cov p hpPr hpNe2 hXm hmXL, by simp [hpPr.pos, hXm, hmXL]⟩, rfl⟩
  unfold thm1RemIndicator
  rw [Bool.xor_assoc]
  congr 1
  by_cases hmCur : m ∈ runFor curA X (X + L) (gapDecode G_a)
  · rcases hRun_iff.mp hmCur with ⟨p, hpPr, hpNe2, hmEq⟩
    have hL1 : ∃ a p', Odd a ∧ curA ≤ a ∧ a < A ∧ p'.Prime ∧ p' ≠ 2 ∧ m = a ^ 2 * p' :=
      ⟨curA, p, hOdd, le_rfl, hLt, hpPr, hpNe2, hmEq⟩
    have hR0 : ¬ ∃ a p', Odd a ∧ curA + 2 ≤ a ∧ a < A ∧ p'.Prime ∧ p' ≠ 2 ∧ m = a ^ 2 * p' := by
      rintro ⟨a, p', _, ha2, _, hp'Pr, _, heq'⟩
      have := (PrimeMTM.odd_square_prime_unique (by omega) hpos hp'Pr hpPr (heq'.symm.trans hmEq)).1
      omega
    rw [decide_eq_true hL1, decide_eq_true hmCur, decide_eq_false hR0]; rfl
  · simp only [hmCur, decide_false, Bool.xor_false]
    have hiff : (∃ a p, Odd a ∧ curA ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p) ↔
        (∃ a p, Odd a ∧ curA + 2 ≤ a ∧ a < A ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p) := by
      constructor
      · rintro ⟨a, p, haOdd, haGe, haLt, hpPr, hpNe2, hmEq⟩
        have haNe : a ≠ curA := by
          intro heq; subst heq; exact hmCur (hRun_iff.mpr ⟨p, hpPr, hpNe2, hmEq⟩)
        have haGe2 : curA + 2 ≤ a := by
          rcases hOdd with ⟨k, rfl⟩; rcases haOdd with ⟨j, rfl⟩; omega
        exact ⟨a, p, haOdd, haGe2, haLt, hpPr, hpNe2, hmEq⟩
      · rintro ⟨a, p, haOdd, haGe, haLt, hpPr, hpNe2, hmEq⟩
        exact ⟨a, p, haOdd, by omega, haLt, hpPr, hpNe2, hmEq⟩
    exact decide_eq_decide.mpr hiff

/-- Every decoded element of `extractRunGaps a X X' P` lies in `[X, X')`. -/
lemma gapDecode_extractRunGaps_mem_Ico {a X X' : ℕ} (ha : 0 < a) (P : List ℕ) :
    ∀ x ∈ gapDecode (extractRunGaps a X X' P), X ≤ x ∧ x < X' := by
  intro x hx
  rw [gapDecode_extractRunGaps ha P] at hx
  unfold runFor at hx
  rcases List.mem_map.mp hx with ⟨p, hpF, rfl⟩
  have hdec := (List.mem_filter.mp hpF).2
  have h1 := decide_eq_true_eq.mp hdec
  exact ⟨h1.2.1, h1.2.2⟩

/-- Every decoded element of `elimOddSquaresFrom A X X' P` lies in `[X, X')`. -/
lemma gapDecode_elimOddSquaresFrom_mem_Ico (A X X' : ℕ) (P : List ℕ) :
    ∀ x ∈ gapDecode (elimOddSquaresFrom A X X' P), X ≤ x ∧ x < X' := by
  intro x hx
  rw [gapDecode_elimOddSquaresFrom A X X' P, mem_oddSquarePrimesIn] at hx
  rcases hx with ⟨a, p, _, _, _, _, hlo, hhi, rfl⟩
  exact ⟨hlo, hhi⟩

end RemIndicatorClassical

end PrimeFinTM2.TM2.Main

