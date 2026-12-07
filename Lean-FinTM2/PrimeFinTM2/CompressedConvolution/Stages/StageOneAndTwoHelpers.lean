import PrimeFinTM2.CompressedConvolution.Stages.ConvolutionMathematics
import PrimeFinTM2.CompressedConvolution.Transform.FixedPointBluesteinTransformAndCarryDetection
import PrimeFinTM2.FiniteFields.BinaryExtensionFieldOperations
import PrimeFinTM2.TapeSubroutines.MatrixTransposition
import PrimeFinTM2.TapeSubroutines.MergeSort
import PrimeFinTM2.TapeSubroutines.ListAndKroneckerPrimitives

/-!
# Helpers for Compressed Convolution Stages 1 and 2 on `Turing.FinTM2`

Helpers of the Stage 1 and Stage 2 machines: the predicated `HasTSOOn` flat complexity calculus,
`FxComplex` and channel helpers, list combinators, and zero-copy `tmMergeSortNatPair` /
`tmFloydTransposeTyped` wrappers.

Used by the Stage 1 to Stage 4 files of this folder.
-/

open Finset BigOperators Turing Computability
open PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields
open PrimeFinTM2.TM2.PrimeCounting

namespace PrimeFinTM2.TM2.CompressedConvolution

/-! ## Section 1: Predicated `HasTSOOn` Flat Complexity Calculus & Polymorphic Combinators -/

/-- Uniform predicated time `O(T)`, working-space `O(S)`, and output-length `O(O)` predicate
for `TM2Spec` machines (keeps bounds completely flat without nested `max` trees). -/
def HasTSOOn {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (P : α → Prop) (T S O : α → ℕ) (M : TM2Spec ea eb f) : Prop :=
  ∃ C : ℕ, ∀ x, P x →
    M.timeOf x ≤ C * T x ∧ M.spaceOf x ≤ C * S x ∧ (eb (f x)).length ≤ C * O x

/-- Unconditional `HasTSOOn`. -/
abbrev HasTSO {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (T S O : α → ℕ) (M : TM2Spec ea eb f) : Prop :=
  HasTSOOn (fun _ => True) T S O M

/-- Linear-time, linear-space, linear-output `TM2Spec`. -/
abbrev IsLinM {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (M : TM2Spec ea eb f) : Prop :=
  HasTSO (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) (fun x => (ea x).length + 1) M

lemma hasTSOOn_mono {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {P P' : α → Prop} {T S O T' S' O' : α → ℕ} {M : TM2Spec ea eb f} (K : ℕ)
    (hP : ∀ x, P' x → P x)
    (hT : ∀ x, P' x → T x ≤ K * T' x)
    (hS : ∀ x, P' x → S x ≤ K * S' x)
    (hO : ∀ x, P' x → O x ≤ K * O' x)
    (hM : HasTSOOn P T S O M) :
    HasTSOOn P' T' S' O' M := by
  rcases hM with ⟨C, hC⟩
  refine ⟨C * K, fun x hx => ?_⟩
  rcases hC x (hP x hx) with ⟨ht, hs, ho⟩
  exact ⟨le_trans ht (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hT x hx)),
    le_trans hs (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hS x hx)),
    le_trans ho (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (hO x hx))⟩

lemma hasTSOOn_of_hasTSO {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {P : α → Prop} {T S O : α → ℕ} {M : TM2Spec ea eb f} (hM : HasTSO T S O M) :
    HasTSOOn P T S O M := by
  rcases hM with ⟨C, hC⟩
  exact ⟨C, fun x _ => hC x trivial⟩

lemma hasTSO_id {α : Type} (ea : α → List Bool) : IsLinM (TM2Spec.id ea) := by
  refine ⟨10, fun x _ => ?_⟩
  dsimp only
  rw [tm2Spec_id_timeOf, tm2Spec_id_spaceOf]
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (b : β) :
    HasTSO (fun x => (ea x).length + (eb b).length + 1)
      (fun x => (ea x).length + (eb b).length + 1)
      (fun _ => (eb b).length + 1) (TM2Spec.const ea eb b) := by
  refine ⟨12, fun x _ => ?_⟩
  dsimp only
  rw [tm2Spec_const_timeOf, tm2Spec_const_spaceOf]
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_fst {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLinM (TM2Spec.fst ea eb) := by
  refine ⟨10, fun p _ => ?_⟩
  dsimp only
  rw [tm2Spec_fst_timeOf, tm2Spec_fst_spaceOf]
  have hp := pairBitEnc_length ea eb p
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_snd {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    IsLinM (TM2Spec.snd ea eb) := by
  refine ⟨10, fun p _ => ?_⟩
  dsimp only
  rw [tm2Spec_snd_timeOf, tm2Spec_snd_spaceOf]
  have hp := pairBitEnc_length ea eb p
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSOOn_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {P : α → Prop} {Q : β → Prop}
    {T1 S1 O1 : α → ℕ} {T2 S2 O2 : β → ℕ}
    {M1 : TM2Spec ea eb f} {M2 : TM2Spec eb ec g}
    (hPQ : ∀ x, P x → Q (f x))
    (h1 : HasTSOOn P T1 S1 O1 M1) (h2 : HasTSOOn Q T2 S2 O2 M2) :
    HasTSOOn P
      (fun x => T1 x + T2 (f x) + (ea x).length + O1 x + O2 (f x) + 1)
      (fun x => S1 x + S2 (f x) + (ea x).length + O1 x + O2 (f x) + 1)
      (fun x => O2 (f x))
      (TM2Spec.comp M1 M2) := by
  rcases h1 with ⟨C1, hC1⟩
  rcases h2 with ⟨C2, hC2⟩
  refine ⟨4 * C1 + 4 * C2 + 24, fun x hx => ?_⟩
  rcases hC1 x hx with ⟨ht1, hs1, ho1⟩
  rcases hC2 (f x) (hPQ x hx) with ⟨ht2, hs2, ho2⟩
  have hct := tm2Spec_comp_timeOf M1 M2 x
  have hcs := tm2Spec_comp_spaceOf_le M1 M2 x
  refine ⟨?_, ?_, ?_⟩
  · rw [hct]; nlinarith only [ht1, ht2, ho1, ho2]
  · nlinarith only [hcs, hs1, hs2, ho1, ho2]
  · calc (ec (g (f x))).length ≤ C2 * O2 (f x) := ho2
      _ ≤ (4 * C1 + 4 * C2 + 24) * O2 (f x) := Nat.mul_le_mul_right _ (by omega)

lemma hasTSOOn_pair {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {P : α → Prop}
    {T1 S1 O1 T2 S2 O2 : α → ℕ}
    {M1 : TM2Spec ea eb f} {M2 : TM2Spec ea ec g}
    (h1 : HasTSOOn P T1 S1 O1 M1) (h2 : HasTSOOn P T2 S2 O2 M2) :
    HasTSOOn P
      (fun x => T1 x + T2 x + (ea x).length + O1 x + O2 x + 1)
      (fun x => S1 x + S2 x + (ea x).length + O1 x + O2 x + 1)
      (fun x => O1 x + O2 x + 1)
      (TM2Spec.pair M1 M2) := by
  rcases h1 with ⟨C1, hC1⟩
  rcases h2 with ⟨C2, hC2⟩
  refine ⟨4 * C1 + 4 * C2 + 30, fun x hx => ?_⟩
  rcases hC1 x hx with ⟨ht1, hs1, ho1⟩
  rcases hC2 x hx with ⟨ht2, hs2, ho2⟩
  have hpt := tm2Spec_pair_timeOf M1 M2 x
  have hps := tm2Spec_pair_spaceOf_le M1 M2 x
  have hpo : (pairBitEnc eb ec (f x, g x)).length = 2 * (eb (f x)).length + (ec (g x)).length + 2 := by
    have := pairBitEnc_length eb ec (f x, g x); dsimp only at this; omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hpt]; nlinarith only [ht1, ht2, ho1, ho2]
  · nlinarith only [hps, hs1, hs2, ho1, ho2]
  · rw [hpo]; nlinarith only [ho1, ho2]

lemma hasTSOOn_cond {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β} {P : α → Prop}
    {Tp Sp Op Tt St Ot Tf Sf Of : α → ℕ}
    {Mp : TM2Spec ea boolBitEnc p} {Mt : TM2Spec ea eb f} {Mf : TM2Spec ea eb g}
    (hp : HasTSOOn P Tp Sp Op Mp)
    (ht : HasTSOOn (fun x => P x ∧ p x = true) Tt St Ot Mt)
    (hf : HasTSOOn (fun x => P x ∧ p x = false) Tf Sf Of Mf) :
    HasTSOOn P
      (fun x => Tp x + (if p x then Tt x else Tf x) + (ea x).length +
        (if p x then Ot x else Of x) + 1)
      (fun x => Sp x + (if p x then St x else Sf x) + (ea x).length +
        (if p x then Ot x else Of x) + 1)
      (fun x => if p x then Ot x else Of x)
      (TM2Spec.cond Mp Mt Mf) := by
  rcases hp with ⟨Cp, hCp⟩
  rcases ht with ⟨Ct, hCt⟩
  rcases hf with ⟨Cf, hCf⟩
  refine ⟨4 * Cp + 4 * Ct + 4 * Cf + 24, fun x hx => ?_⟩
  rcases hCp x hx with ⟨htp, hsp, _⟩
  have hct := tm2Spec_cond_timeOf Mp Mt Mf x
  have hcs := tm2Spec_cond_spaceOf_le Mp Mt Mf x
  cases hpx : p x
  · rcases hCf x ⟨hx, hpx⟩ with ⟨htf, hsf, hof⟩
    simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hct hcs ⊢
    refine ⟨by rw [hct]; nlinarith only [htp, htf, hof],
      by nlinarith only [hcs, hsp, hsf, hof],
      le_trans hof (Nat.mul_le_mul_right _ (by omega))⟩
  · rcases hCt x ⟨hx, hpx⟩ with ⟨htt, hst, hot⟩
    simp only [hpx, ↓reduceIte] at hct hcs ⊢
    refine ⟨by rw [hct]; nlinarith only [htp, htt, hot],
      by nlinarith only [hcs, hsp, hst, hot],
      le_trans hot (Nat.mul_le_mul_right _ (by omega))⟩

lemma hasTSOOn_congr {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f g : α → β} {P : α → Prop} {T S O : α → ℕ}
    (M : TM2Spec ea eb f) (hfg : ∀ x, f x = g x) (hM : HasTSOOn P T S O M) :
    HasTSOOn P T S O (tmSpecCongr M hfg) := by
  rcases hM with ⟨C, hC⟩
  refine ⟨C, fun x hx => ?_⟩
  rcases hC x hx with ⟨ht, hs, ho⟩
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf, ← hfg x]
  exact ⟨ht, hs, ho⟩

lemma list_range_succ' (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append]
    simp

lemma listBitEnc_length_le_uniform {α : Type} (ea : α → List Bool) (W : ℕ) (xs : List α)
    (hW : ∀ x ∈ xs, (ea x).length ≤ W) :
    (listBitEnc ea xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hx := hW x (List.mem_cons_self ..)
    have hr := ih fun y hy => hW y (List.mem_cons_of_mem x hy)
    simp only [listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
    have hmul : (rest.length + 1) * (2 * W + 2) = rest.length * (2 * W + 2) + (2 * W + 2) := by ring
    omega

lemma listBitEnc_length_ge_two_mul_len {α : Type} (ea : α → List Bool) (xs : List α) :
    2 * xs.length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    simp only [listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

lemma listBitEnc_map_id_eq {α : Type} (ea : α → List Bool) (xs : List α) :
    listBitEnc ea xs = listBitEnc _root_.id (xs.map ea) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, listBitEnc, id_eq, ih]

lemma elem_length_le_listBitEnc_of_mem {α : Type} (ea : α → List Bool) {x : α} {xs : List α}
    (hx : x ∈ xs) : (ea x).length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    simp only [listBitEnc_length, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; rw [listBitEnc_length] at this; omega

lemma listBitEnc_append_len {α : Type} (ea : α → List Bool) (xs ys : List α) :
    (listBitEnc ea (xs ++ ys)).length = (listBitEnc ea xs).length + (listBitEnc ea ys).length := by
  simp only [listBitEnc_length, List.map_append, List.sum_append]

lemma listBitEnc_reverse_len {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs.reverse).length = (listBitEnc ea xs).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.reverse_cons, listBitEnc_append_len, ih]
    simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

lemma hasTSO_tmNatAdd : IsLinM tmNatAdd := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have := tmNatAdd_timeOf_le p; have := tmNatAdd_spaceOf_le p
  have := natEnc_length_add_le p.1 p.2; have := pairBitEnc_length natEnc natEnc p
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatSub : IsLinM tmNatSub := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have := tmNatSub_timeOf_le p; have := tmNatSub_spaceOf_le p
  have := natEnc_length_sub_le p.1 p.2; have := pairBitEnc_length natEnc natEnc p
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatEq : IsLinM tmNatEq := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have := tmNatEq_timeOf_le p; have := tmNatEq_spaceOf_le p; have := pairBitEnc_length natEnc natEnc p
  simp only [boolBitEnc, List.length_singleton] at *
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatLt : IsLinM tmNatLt := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have := tmNatLt_timeOf_le p; have := tmNatLt_spaceOf_le p; have := pairBitEnc_length natEnc natEnc p
  simp only [boolBitEnc, List.length_singleton] at *
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatLe : IsLinM tmNatLe := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have := tmNatLe_timeOf_le p; have := tmNatLe_spaceOf_le p; have := pairBitEnc_length natEnc natEnc p
  simp only [boolBitEnc, List.length_singleton] at *
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatShiftL :
    HasTSO (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.2).length + 1) tmNatShiftL := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have ht := tmNatShiftL_timeOf_le p; have hs := tmNatShiftL_spaceOf_le p
  have ho : (natEnc (p.2 * 2 ^ p.1)).length ≤ p.1 + (natEnc p.2).length + 1 := by
    rcases p with ⟨k, v⟩; dsimp only
    by_cases h0 : v = 0
    · subst h0; simp [natEnc_length]
    · rw [natEnc_length, natEnc_length]
      have hlt : v * 2 ^ k < 2 ^ (v.size + k) := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self v) (by positivity)
      have hsz : (v * 2 ^ k).size ≤ v.size + k := Nat.size_le.mpr hlt
      omega
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatShiftR :
    HasTSO (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => (natEnc p.2).length + 1) tmNatShiftR := by
  refine ⟨40, fun p _ => ?_⟩
  dsimp only
  have ht := tmNatShiftR_timeOf_le p; have hs := tmNatShiftR_spaceOf_le p
  have ho := natEnc_length_div_le p.2 (2 ^ p.1)
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmNatMul (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSO
      (fun q : ℕ × ℕ => mulTimeBound M ((natEnc q.1).length + (natEnc q.2).length) +
        (natEnc q.1).length + (natEnc q.2).length + 1)
      (fun q => mulTimeBound M ((natEnc q.1).length + (natEnc q.2).length) * maxPushCount M.tm +
        (natEnc q.1).length + (natEnc q.2).length + 1)
      (fun q => (natEnc q.1).length + (natEnc q.2).length + 1) (tmNatMul M) := by
  refine ⟨100, fun q _ => ?_⟩
  dsimp only
  have ht := tmNatMul_timeOf_le M q
  have hs := tmNatMul_spaceOf_le M q
  have hmb : M.time ((natEnc q.1).length + (natEnc q.2).length) ≤
      mulTimeBound M ((natEnc q.1).length + (natEnc q.2).length) :=
    le_mulTimeBound M le_rfl
  have ho := natEnc_length_mul_le q.1 q.2
  refine ⟨by nlinarith only [ht, hmb], ?_, by omega⟩
  have hm2 : M.time ((natEnc q.1).length + (natEnc q.2).length) * maxPushCount M.tm ≤
      mulTimeBound M ((natEnc q.1).length + (natEnc q.2).length) * maxPushCount M.tm :=
    Nat.mul_le_mul_right _ hmb
  nlinarith only [hs, hm2]

lemma hasTSO_tmNatDivMod :
    HasTSO (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p => (natEnc p.1).length + (natEnc p.2).length + 1) tmNatDivMod := by
  refine ⟨300000000, fun p _ => ?_⟩
  dsimp only [nat2Enc]
  have ht := tmNatDivMod_timeOf_le p
  have hs := tmNatDivMod_spaceOf_le p
  have h1 := natEnc_length_div_le p.1 p.2
  have h2 : (natEnc (p.1 % p.2)).length ≤ (natEnc p.1).length := natEnc_length_mono (Nat.mod_le p.1 p.2)
  have hsq : 1 ≤ ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 := by nlinarith
  have hp := pairBitEnc_length natEnc natEnc (p.1 / p.2, p.1 % p.2)
  dsimp only at hp
  exact ⟨by nlinarith only [ht, hsq], by omega, by omega⟩

lemma hasTSO_tmListCons {α : Type} (ea : α → List Bool) : IsLinM (tmListCons ea) := by
  refine ⟨60, fun p _ => ?_⟩
  dsimp only
  have ht := tmListCons_timeOf_le ea p; have hs := tmListCons_spaceOf_le ea p
  have hp := pairBitEnc_length ea (listBitEnc ea) p
  have hcons : (listBitEnc ea (p.1 :: p.2)).length = 2 * (ea p.1).length + 2 + (listBitEnc ea p.2).length := by
    simp only [listBitEnc_length, List.map_cons, List.sum_cons]
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmListReverse {α : Type} (ea : α → List Bool) : IsLinM (tmListReverse ea) := by
  refine ⟨100, fun xs _ => ?_⟩
  dsimp only
  have ht := tmListReverse_timeOf_le ea xs; have hs := tmListReverse_spaceOf_le ea xs
  rw [listBitEnc_reverse_len]
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmListLen {α : Type} (ea : α → List Bool) : IsLinM (tmListLen ea) := by
  refine ⟨100, fun xs _ => ?_⟩
  dsimp only
  have ht := tmListLen_timeOf_le ea xs; have hs := tmListLen_spaceOf_le ea xs
  have ho : (natEnc xs.length).length ≤ (listBitEnc ea xs).length + 1 := by
    have := natEnc_length_le_self xs.length; have := listBitEnc_length_ge_two_mul_len ea xs; omega
  exact ⟨by omega, by omega, by omega⟩

lemma hasTSO_tmListAppend {α : Type} (ea : α → List Bool) : IsLinM (tmListAppend ea) := by
  refine ⟨100, fun p _ => ?_⟩
  dsimp only
  have ht := tmListAppend_timeOf_le ea p; have hs := tmListAppend_spaceOf_le ea p
  have hp := pairBitEnc_length (listBitEnc ea) (listBitEnc ea) p
  rw [listBitEnc_append_len]
  exact ⟨by omega, by omega, by omega⟩

/-! ### 1.1 Basic `FxComplex` & Channel `TM2Spec` Helpers -/

lemma intBitEnc_add_le (a b : ℤ) :
    (intBitEnc (a + b)).length ≤ (intBitEnc a).length + (intBitEnc b).length + 2 := by
  have hab : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
  have hs := Nat.size_le_size hab
  have ha := natEnc_length_add_le a.natAbs b.natAbs
  rw [natEnc_length, natEnc_length, natEnc_length] at ha
  simp only [intBitEnc_length, natEnc_length]
  omega

/-- `fxAdd` on `TM2Spec`: linear time & space. -/
noncomputable def tmFxAdd :
    TM2Spec (pairBitEnc fxComplexEnc fxComplexEnc) fxComplexEnc (fun p : FxComplex × FxComplex => fxAdd p.1 p.2) :=
  let mZ := TM2Spec.fst fxComplexEnc fxComplexEnc
  let mW := TM2Spec.snd fxComplexEnc fxComplexEnc
  let mRe := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp mZ (TM2Spec.fst intBitEnc intBitEnc))
                  (TM2Spec.comp mW (TM2Spec.fst intBitEnc intBitEnc)))
    tmIntAdd
  let mIm := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp mZ (TM2Spec.snd intBitEnc intBitEnc))
                  (TM2Spec.comp mW (TM2Spec.snd intBitEnc intBitEnc)))
    tmIntAdd
  tmSpecCongr (TM2Spec.pair mRe mIm) (fun _ => rfl)

lemma hasTSO_tmFxAdd : IsLinM tmFxAdd := by
  have hIntAdd : IsLinM tmIntAdd := by
    refine ⟨100000, fun p _ => ?_⟩
    dsimp only
    have ht := tmIntAdd_timeOf_le p
    have hs := tmIntAdd_spaceOf_le p
    have ho := intBitEnc_add_le p.1 p.2
    have hp := pairBitEnc_length intBitEnc intBitEnc p
    exact ⟨by omega, by omega, by omega⟩
  have hZ := hasTSO_fst fxComplexEnc fxComplexEnc
  have hW := hasTSO_snd fxComplexEnc fxComplexEnc
  have hZ1 := hasTSOOn_comp (fun _ _ => trivial) hZ (hasTSO_fst intBitEnc intBitEnc)
  have hW1 := hasTSOOn_comp (fun _ _ => trivial) hW (hasTSO_fst intBitEnc intBitEnc)
  have hZ2 := hasTSOOn_comp (fun _ _ => trivial) hZ (hasTSO_snd intBitEnc intBitEnc)
  have hW2 := hasTSOOn_comp (fun _ _ => trivial) hW (hasTSO_snd intBitEnc intBitEnc)
  have hRe := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hZ1 hW1) hIntAdd
  have hIm := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hZ2 hW2) hIntAdd
  have hAll := hasTSOOn_pair hRe hIm
  refine hasTSOOn_congr _ (fun _ => rfl) (hasTSOOn_mono 40 (fun _ _ => trivial) ?_ ?_ ?_ hAll) <;>
  · intro p _
    simp only [fxComplexEnc, pairBitEnc_length]
    omega

/-- Elementwise `fxAdd` on two `List FxComplex` of equal length. -/
def fxAddLists (p : List FxComplex × List FxComplex) : List FxComplex :=
  (p.1.zip p.2).map fun q => fxAdd q.1 q.2

noncomputable def tmFxAddLists :
    TM2Spec (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
      (listBitEnc fxComplexEnc) fxAddLists :=
  tmSpecCongr
    (TM2Spec.comp (tmZipList fxComplexEnc fxComplexEnc)
      (tmListMap (pairBitEnc fxComplexEnc fxComplexEnc) fxComplexEnc (fun q => fxAdd q.1 q.2) tmFxAdd))
    (fun _ => rfl)

lemma fxAddLists_length (u v : List FxComplex) :
    (fxAddLists (u, v)).length = min u.length v.length := by
  simp [fxAddLists]

lemma fxAddLists_getD (u v : List FxComplex) {i : ℕ} (hi1 : i < u.length) (hi2 : i < v.length) :
    (fxAddLists (u, v)).getD i (0, 0) = fxAdd (u.getD i (0, 0)) (v.getD i (0, 0)) := by
  simp [fxAddLists, List.getD_eq_getElem?_getD, hi1, hi2]

lemma hasTSO_tmFxAddLists : IsLinM tmFxAddLists := by
  have hZip : IsLinM (tmZipList fxComplexEnc fxComplexEnc) := by
    refine ⟨60, fun p _ => ?_⟩
    dsimp only
    have ht := tmZipList_timeOf_le fxComplexEnc fxComplexEnc p
    have hs := tmZipList_spaceOf_le fxComplexEnc fxComplexEnc p
    have hzl := listBitEnc_zip_length_le fxComplexEnc fxComplexEnc p.1 p.2
    have hp := pairBitEnc_length (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) p
    exact ⟨by omega, by omega, by omega⟩
  have hMap : IsLinM (tmListMap (pairBitEnc fxComplexEnc fxComplexEnc) fxComplexEnc
      (fun q => fxAdd q.1 q.2) tmFxAdd) := by
    rcases hasTSO_tmFxAdd with ⟨C, hC⟩
    have hlin_out : ∀ xs : List (FxComplex × FxComplex),
        (listBitEnc fxComplexEnc (xs.map fun q => fxAdd q.1 q.2)).length ≤
          (2 * C + 4) * ((listBitEnc (pairBitEnc fxComplexEnc fxComplexEnc) xs).length + 1) := by
      intro xs
      induction xs with
      | nil => simp [listBitEnc]
      | cons q rest ih =>
        have hq := (hC q trivial).2.2
        dsimp only at hq
        simp only [List.map_cons, listBitEnc_length, List.sum_cons] at ih ⊢
        nlinarith only [ih, hq]
    refine ⟨1000 * C + 10000, fun xs _ => ?_⟩
    dsimp only
    have hout := hlin_out xs
    have ht := tmListMap_timeOf_le_linear (pairBitEnc fxComplexEnc fxComplexEnc) fxComplexEnc
      (fun q => fxAdd q.1 q.2) tmFxAdd C C C C xs
      (fun q _ => by have := (hC q trivial).1; dsimp only at this; nlinarith)
      (fun q _ => by have := (hC q trivial).2.2; dsimp only at this; nlinarith)
    have hs := tmListMap_spaceOf_le (pairBitEnc fxComplexEnc fxComplexEnc) fxComplexEnc
      (fun q => fxAdd q.1 q.2) tmFxAdd xs
      ((2 * C + 2) * ((listBitEnc (pairBitEnc fxComplexEnc fxComplexEnc) xs).length + 1))
      (fun q hq => by
        have h1 := (hC q trivial).2.1
        have h2 := (hC q trivial).2.2
        have h3 := elem_length_le_listBitEnc_of_mem (pairBitEnc fxComplexEnc fxComplexEnc) hq
        dsimp only at h1 h2; nlinarith only [h1, h2, h3])
    exact ⟨by nlinarith only [ht, hout], by nlinarith only [hs, hout], by nlinarith only [hout]⟩
  have hc := hasTSOOn_comp (fun _ _ => trivial) hZip hMap
  refine hasTSOOn_congr _ (fun _ => rfl) (hasTSOOn_mono 20 (fun _ _ => trivial) ?_ ?_ ?_ hc) <;>
  · intro p _
    have hp := pairBitEnc_length (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) p
    have hzl := listBitEnc_zip_length_le fxComplexEnc fxComplexEnc p.1 p.2
    omega

/-- `fxRoundNat B z` on `TM2Spec`: `O(B + |z| + 1)` time and space. -/
noncomputable def tmFxRoundNat :
    TM2Spec (pairBitEnc natEnc fxComplexEnc) natEnc (fun p : ℕ × FxComplex => fxRoundNat p.1 p.2) :=
  let mB := TM2Spec.fst natEnc fxComplexEnc
  let mZRe := TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc)
  let mSM := TM2Spec.comp mZRe tmIntToSignMag
  let mNeg := TM2Spec.comp mSM (TM2Spec.fst boolBitEnc natEnc)
  let mAbs := TM2Spec.comp mSM (TM2Spec.snd boolBitEnc natEnc)
  let mBm1 := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.const _ natEnc 1)) tmNatSub
  let mHalf := TM2Spec.comp (TM2Spec.pair mBm1 (TM2Spec.const _ natEnc 1)) tmNatShiftL
  let mNum := TM2Spec.comp (TM2Spec.pair mAbs mHalf) tmNatAdd
  let mDiv := TM2Spec.comp (TM2Spec.pair mB mNum) tmNatShiftR
  tmSpecCongr (TM2Spec.cond mNeg (TM2Spec.const _ natEnc 0) mDiv)
    (fun p => by
      dsimp only [fxRoundNat]
      by_cases h : p.2.1 < 0 <;> simp [h])

lemma hasTSO_tmFxRoundNat :
    HasTSO (fun p => p.1 + (natEnc p.1).length + (fxComplexEnc p.2).length + 1)
      (fun p => p.1 + (natEnc p.1).length + (fxComplexEnc p.2).length + 1)
      (fun p => p.1 + (fxComplexEnc p.2).length + 1) tmFxRoundNat := by
  have hSM : IsLinM tmIntToSignMag := by
    refine ⟨40, fun z _ => ?_⟩
    dsimp only
    have ht := tmIntToSignMag_timeOf_le z
    have hs := tmIntToSignMag_spaceOf_le z
    have ho : (pairBitEnc boolBitEnc natEnc (decide (z < 0), z.natAbs)).length = (natEnc z.natAbs).length + 4 := by
      rw [pairBitEnc_length]; simp [boolBitEnc]; omega
    have hl := intBitEnc_length z
    exact ⟨by omega, by omega, by omega⟩
  have hB := hasTSO_fst natEnc fxComplexEnc
  have hZRe := hasTSOOn_comp (fun _ _ => trivial) (hasTSO_snd natEnc fxComplexEnc)
    (hasTSO_fst intBitEnc intBitEnc)
  have hZSM := hasTSOOn_comp (fun _ _ => trivial) hZRe hSM
  have hNeg := hasTSOOn_comp (fun _ _ => trivial) hZSM (hasTSO_fst boolBitEnc natEnc)
  have hAbs := hasTSOOn_comp (fun _ _ => trivial) hZSM (hasTSO_snd boolBitEnc natEnc)
  have hBm1 := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hB (hasTSO_const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) hasTSO_tmNatSub
  have hHalf := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hBm1 (hasTSO_const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) hasTSO_tmNatShiftL
  have hNum := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hAbs hHalf) hasTSO_tmNatAdd
  have hDiv := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hB hNum) hasTSO_tmNatShiftR
  have hCond := hasTSOOn_cond hNeg
    (hasTSOOn_of_hasTSO (hasTSO_const (pairBitEnc natEnc fxComplexEnc) natEnc 0))
    (hasTSOOn_of_hasTSO hDiv)
  refine hasTSOOn_congr _ (fun p => by dsimp only [fxRoundNat]; by_cases h : p.2.1 < 0 <;> simp [h])
      (hasTSOOn_mono 200 (fun _ _ => trivial) ?_ ?_ ?_ hCond) <;>
  · intro p _
    dsimp only
    have hbm1 : (natEnc (p.1 - 1)).length ≤ (natEnc p.1).length := natEnc_length_sub_le p.1 1
    have h1 : (natEnc 1).length = 1 := by simp [natEnc_length]
    have h0 : (natEnc 0).length = 0 := by simp [natEnc_length]
    have hpow : (natEnc (1 * 2 ^ (p.1 - 1))).length ≤ p.1 + 1 := by
      rw [one_mul, natEnc_length]
      have : (2 ^ (p.1 - 1)).size ≤ p.1 + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
      omega
    have hre_le : (natEnc p.2.1.natAbs).length ≤ (fxComplexEnc p.2).length := by
      simp [fxComplexEnc, pairBitEnc_length, intBitEnc_length]; omega
    have hnum_le : (natEnc (p.2.1.natAbs + 1 * 2 ^ (p.1 - 1))).length ≤ p.1 + (fxComplexEnc p.2).length + 2 := by
      have := natEnc_length_add_le p.2.1.natAbs (1 * 2 ^ (p.1 - 1)); omega
    cases decide (p.2.1 < 0) <;> simp only [pairBitEnc_length, natEnc_length_zero,
      fxComplexEnc, intBitEnc_length, boolBitEnc, List.length_singleton, Bool.false_eq_true, ↓reduceIte] at hbm1 hpow hre_le hnum_le ⊢ <;>
    omega

/-- On-the-fly channel `channelPhi B1 R2 P_f2 t u` on `TM2Spec` (returns `true` for companion
`t ≥ B1`, otherwise delegates to `tmEvalChannelPhi`). -/
noncomputable def tmChannelPhi :
    TM2Spec (pairBitEnc nat4Enc natEnc) boolBitEnc
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => channelPhi p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  let mP1 := TM2Spec.fst nat4Enc natEnc
  let mU := TM2Spec.snd nat4Enc natEnc
  let mB1 := TM2Spec.comp mP1 (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc))
  let mR2 := TM2Spec.comp mP1 (TM2Spec.comp (TM2Spec.fst nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc))
  let mPf2 := TM2Spec.comp mP1 (TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.fst natEnc natEnc))
  let mT := TM2Spec.comp mP1 (TM2Spec.comp (TM2Spec.snd nat2Enc nat2Enc) (TM2Spec.snd natEnc natEnc))
  let mLt := TM2Spec.comp (TM2Spec.pair mT mB1) tmNatLt
  let mEval := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mT) (TM2Spec.pair mR2 mPf2)) tmEvalChannelPhi
  tmSpecCongr (TM2Spec.cond mLt mEval (TM2Spec.const _ boolBitEnc true))
    (fun p => by dsimp only [channelPhi]; by_cases h : p.1.2.2 < p.1.1.1 <;> simp [h])

lemma hasTSO_tmChannelPhi :
    HasTSO
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        ((natEnc p.1.2.2).length + 1) *
          ((natEnc p.2).length + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1) ^ 2 +
        ((natEnc p.1.2.2).length + 1) ^ 2 + (natEnc p.1.1.1).length + 1)
      (fun p => (natEnc p.1.1.1).length + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length +
        (natEnc p.1.2.2).length + (natEnc p.2).length + 1)
      (fun _ => 1) tmChannelPhi := by
  have hLt : IsLinM tmNatLt := by
    refine ⟨40, fun p _ => ?_⟩
    have ht := tmNatLt_timeOf_le p; have hs := tmNatLt_spaceOf_le p
    have hp := pairBitEnc_length natEnc natEnc p
    simp only [boolBitEnc, List.length_singleton] at ht hs ⊢
    exact ⟨by omega, by omega, by omega⟩
  have hEv : HasTSO
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((natEnc x.1.2).length + 1) *
          ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        ((natEnc x.1.2).length + 1) ^ 2)
      (fun x => (natEnc x.1.1).length + (natEnc x.1.2).length +
        (natEnc x.2.1).length + (natEnc x.2.2).length + 1)
      (fun _ => 1) tmEvalChannelPhi := by
    rcases tmEvalChannelPhi_timeOf_le with ⟨Ct, hCt⟩
    rcases tmEvalChannelPhi_spaceOf_le with ⟨Cs, hCs⟩
    refine ⟨2 * Ct + 2 * Cs + 4, fun x _ => ?_⟩
    dsimp only
    have ht := hCt x; have hs := hCs x
    have hpos : 1 ≤ ((natEnc x.1.2).length + 1) *
        ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
        ((natEnc x.1.2).length + 1) ^ 2 := by nlinarith
    have hpos2 : 1 ≤ (natEnc x.1.1).length + (natEnc x.1.2).length +
        (natEnc x.2.1).length + (natEnc x.2.2).length + 1 := by omega
    refine ⟨?_, ?_, by simp [boolBitEnc]⟩
    · calc tmEvalChannelPhi.timeOf x
          ≤ Ct * (((natEnc x.1.2).length + 1) *
              ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
              ((natEnc x.1.2).length + 1) ^ 2) + Ct := ht
        _ ≤ (2 * Ct + 2 * Cs + 4) * (((natEnc x.1.2).length + 1) *
              ((natEnc x.1.1).length + (natEnc x.2.1).length + (natEnc x.2.2).length + 1) ^ 2 +
              ((natEnc x.1.2).length + 1) ^ 2) := by nlinarith only [hpos]
    · calc tmEvalChannelPhi.spaceOf x
          ≤ Cs * ((natEnc x.1.1).length + (natEnc x.1.2).length +
              (natEnc x.2.1).length + (natEnc x.2.2).length + 1) + Cs := hs
        _ ≤ (2 * Ct + 2 * Cs + 4) * ((natEnc x.1.1).length + (natEnc x.1.2).length +
              (natEnc x.2.1).length + (natEnc x.2.2).length + 1) := by nlinarith only [hpos2]
  have hP1 := hasTSO_fst nat4Enc natEnc
  have hU := hasTSO_snd nat4Enc natEnc
  have hB1 := hasTSOOn_comp (fun _ _ => trivial) hP1
    (hasTSOOn_comp (fun _ _ => trivial) (hasTSO_fst nat2Enc nat2Enc) (hasTSO_fst natEnc natEnc))
  have hR2 := hasTSOOn_comp (fun _ _ => trivial) hP1
    (hasTSOOn_comp (fun _ _ => trivial) (hasTSO_fst nat2Enc nat2Enc) (hasTSO_snd natEnc natEnc))
  have hPf2 := hasTSOOn_comp (fun _ _ => trivial) hP1
    (hasTSOOn_comp (fun _ _ => trivial) (hasTSO_snd nat2Enc nat2Enc) (hasTSO_fst natEnc natEnc))
  have hT := hasTSOOn_comp (fun _ _ => trivial) hP1
    (hasTSOOn_comp (fun _ _ => trivial) (hasTSO_snd nat2Enc nat2Enc) (hasTSO_snd natEnc natEnc))
  have hMLt := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hT hB1) hasTSO_tmNatLt
  have hMEv := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair (hasTSOOn_pair hU hT) (hasTSOOn_pair hR2 hPf2)) hEv
  have hCond := hasTSOOn_cond hMLt (hasTSOOn_of_hasTSO hMEv)
    (hasTSOOn_of_hasTSO (hasTSO_const (pairBitEnc nat4Enc natEnc) boolBitEnc true))
  refine hasTSOOn_congr _ (fun p => by dsimp only [channelPhi]; by_cases h : p.1.2.2 < p.1.1.1 <;> simp [h])
      (hasTSOOn_mono 800 (fun _ _ => trivial) ?_ ?_ ?_ hCond)
  · intro p _; dsimp only
    have hsq1 : (natEnc p.1.2.2).length + 1 ≤ ((natEnc p.1.2.2).length + 1) ^ 2 := by nlinarith
    have hsq2 : (natEnc p.2).length + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1 ≤
        ((natEnc p.1.2.2).length + 1) *
          ((natEnc p.2).length + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1) ^ 2 := by
      have ha : 1 ≤ (natEnc p.1.2.2).length + 1 := by omega
      have hb : (natEnc p.2).length + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1 ≤
          ((natEnc p.2).length + (natEnc p.1.1.2).length + (natEnc p.1.2.1).length + 1) ^ 2 := by nlinarith
      nlinarith only [ha, hb]
    cases decide (p.1.2.2 < p.1.1.1) <;>
      simp only [nat4Enc, nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton,
        Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · intro p _
    cases decide (p.1.2.2 < p.1.1.1) <;>
      simp only [nat4Enc, nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton,
        Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · intro p _; cases decide (p.1.2.2 < p.1.1.1) <;> simp [boolBitEnc]

/-! ### 1.2 Polymorphic List Combinators (`tmListFoldl`, `tmRange`, `tmReplicate`, `tmListFlatten`, `tmListChunk`) -/

/-- Uniform space bound for `PrimeCounting.listScanSpace`. -/
lemma listScanSpace_stream_le_uniform {σ α β : Type}
    {es : σ → List Bool} {ea : α → List Bool} {eb : β → List Bool}
    (step : σ × α → List β × σ) (S_m : σ × α → ℕ)
    (S_step L_st L_a L_b : ℕ) (s0 : σ) (xs : List α)
    (hs0 : (es s0).length ≤ L_st)
    (hInv : ∀ (k : ℕ) (s : σ) (a : α) (hk : k < xs.length),
      s = (PrimeCounting.listScanRev step s0 (xs.take k)).1 →
      a = xs[k] →
      S_m (s, a) ≤ S_step ∧ (es s).length ≤ L_st ∧ (ea a).length ≤ L_a ∧
        (listBitEnc eb (step (s, a)).1).length ≤ L_b ∧ (es (step (s, a)).2).length ≤ L_st) :
    PrimeCounting.listScanSpace es ea eb step S_m s0 xs ≤
      S_step + 6 * L_st + 4 * L_a + 4 * L_b + 8 := by
  induction xs generalizing s0 with
  | nil => simp only [PrimeCounting.listScanSpace]; omega
  | cons x rest ih =>
    have h0 := hInv 0 s0 x (by simp) (by simp [PrimeCounting.listScanRev]) rfl
    have hrec := ih (step (s0, x)).2 h0.2.2.2.2 (fun k s a hk hs ha => by
      have hk' : k + 1 < (x :: rest).length := by simp; omega
      have hs' : s = (PrimeCounting.listScanRev step s0 ((x :: rest).take (k + 1))).1 := by
        simpa [List.take_succ_cons, PrimeCounting.listScanRev] using hs
      exact hInv (k + 1) s a hk' hs' ha)
    simp only [PrimeCounting.listScanSpace]
    omega

/-- Polymorphic left-fold on `TM2Spec` built from `tmListScanStream` emitting `[]`. -/
noncomputable def tmListFoldl {σ α : Type}
    (es : σ → List Bool) (ea : α → List Bool) (step : σ × α → σ)
    (M_step : TM2Spec (pairBitEnc es ea) es step) :
    TM2Spec (pairBitEnc es (listBitEnc ea)) es (fun p : σ × List α => p.2.foldl (fun s a => step (s, a)) p.1) :=
  let mStep : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc unitBitEnc) es)
      (fun q => ([], step q)) :=
    TM2Spec.pair (TM2Spec.const (pairBitEnc es ea) (listBitEnc unitBitEnc) []) M_step
  let mRaw := TM2Spec.comp (tmListScanStream mStep) (TM2Spec.fst es (listBitEnc unitBitEnc))
  tmSpecCongr mRaw (fun p => by
    rcases p with ⟨s0, xs⟩
    dsimp only
    induction xs generalizing s0 with
    | nil => rfl
    | cons x rest ih =>
      simp only [PrimeCounting.listScanRev, List.foldl_cons]
      exact ih (step (s0, x)))

lemma tmListFoldl_timeOf_le {σ α : Type}
    (es : σ → List Bool) (ea : α → List Bool) (step : σ × α → σ)
    (M_step : TM2Spec (pairBitEnc es ea) es step)
    (s0 : σ) (xs : List α) (T_step L_st : ℕ)
    (hs0 : (es s0).length ≤ L_st)
    (hInv : ∀ (k : ℕ) (s : σ) (a : α) (hk : k < xs.length),
      s = (xs.take k).foldl (fun st x => step (st, x)) s0 →
      a = xs[k] →
      M_step.timeOf (s, a) ≤ T_step ∧ (es s).length ≤ L_st ∧ (es (step (s, a))).length ≤ L_st) :
    (tmListFoldl es ea step M_step).timeOf (s0, xs) ≤
      8 * xs.length * (T_step + 40 * L_st + 80) + 200 * (listBitEnc ea xs).length +
        100 * L_st + 400 := by
  set mStep : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc unitBitEnc) es)
      (fun q => ([], step q)) :=
    TM2Spec.pair (TM2Spec.const (pairBitEnc es ea) (listBitEnc unitBitEnc) []) M_step
  have hEq : ∀ (s : σ) (ys : List α),
      (PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s ys).1 =
        ys.foldl (fun st x => step (st, x)) s ∧
      (PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s ys).2 = [] := by
    intro s ys
    induction ys generalizing s with
    | nil => simp [PrimeCounting.listScanRev]
    | cons y rest ih =>
      simp only [PrimeCounting.listScanRev, List.foldl_cons]
      rcases ih (step (s, y)) with ⟨h1, h2⟩
      exact ⟨h1, by simp [h2]⟩
  have hStepT : ∀ q : σ × α, mStep.timeOf q ≤
      2 * M_step.timeOf q + 24 * (es q.1).length + 12 * (ea q.2).length +
        8 * (es (step q)).length + 60 := by
    intro q
    dsimp only [mStep]
    rw [tm2Spec_pair_timeOf, tm2Spec_const_timeOf]
    simp only [pairBitEnc_length, listBitEnc, List.length_nil]
    omega
  have hScanT := tmListScanStream_timeOf_le mStep (s0, xs)
  have hSum : PrimeCounting.listScanTime es ea unitBitEnc
      (fun q => ([], step q)) mStep.timeOf s0 xs ≤
      xs.length * (4 * T_step + 120 * L_st + 240) + 40 * (listBitEnc ea xs).length := by
    have hL : ∀ s ys, (∀ (k : ℕ) s' a (hk : k < ys.length),
          s' = (ys.take k).foldl (fun st x => step (st, x)) s → a = ys[k] →
          M_step.timeOf (s', a) ≤ T_step ∧ (es s').length ≤ L_st ∧ (es (step (s', a))).length ≤ L_st) →
        PrimeCounting.listScanTime es ea unitBitEnc (fun q => ([], step q)) mStep.timeOf s ys ≤
          ys.length * (4 * T_step + 120 * L_st + 240) + 40 * (listBitEnc ea ys).length := by
      intro s ys
      induction ys generalizing s with
      | nil => intro _; simp [PrimeCounting.listScanTime]
      | cons y rest ih =>
        intro hI
        have h0 := hI 0 s y (by simp) (by simp) rfl
        have hst := hStepT (s, y)
        dsimp only at hst
        have hr := ih (step (s, y)) (fun k s' a hk hs' ha =>
          hI (k + 1) s' a (by simp; omega) (by simpa [List.take_succ_cons] using hs') ha)
        simp only [PrimeCounting.listScanTime, List.length_cons, listBitEnc_length,
          List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hr ⊢
        have hmul : (rest.length + 1) * (4 * T_step + 120 * L_st + 240) =
            rest.length * (4 * T_step + 120 * L_st + 240) + (4 * T_step + 120 * L_st + 240) := by ring
        omega
    exact hL s0 xs hInv
  have hfin : (es (xs.foldl (fun st x => step (st, x)) s0)).length ≤ L_st := by
    cases hlen : xs.length with
    | zero => rw [List.length_eq_zero_iff.mp hlen]; exact hs0
    | succ m =>
      have hlast := hInv m ((xs.take m).foldl (fun st x => step (st, x)) s0) xs[m] (by omega) rfl rfl
      have htake : xs = xs.take m ++ [xs[m]] := by
        have h1 := List.take_append_drop m xs
        have h2 : xs.drop m = [xs[m]] := by
          rw [List.drop_eq_getElem_cons (by omega)]
          have : xs.drop (m + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [this]
        rw [h2] at h1; exact h1.symm
      conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2
  dsimp only [tmListFoldl, tmSpecCongr]
  rw [tm2Spec_comp_timeOf, tm2Spec_fst_timeOf, pairBitEnc_length]
  dsimp only [mStep] at hScanT hSum ⊢
  have hpair_eq : PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s0 xs =
      (xs.foldl (fun st x => step (st, x)) s0, []) :=
    Prod.ext (hEq s0 xs).1 (hEq s0 xs).2
  rw [hpair_eq] at hScanT ⊢
  have hpair := pairBitEnc_length es (listBitEnc unitBitEnc) (xs.foldl (fun st x => step (st, x)) s0, [])
  simp only [pairBitEnc_length, listBitEnc, List.length_nil] at hScanT hpair ⊢
  have hmul : 8 * xs.length * (T_step + 40 * L_st + 80) =
      2 * (xs.length * (4 * T_step + 160 * L_st + 320)) := by ring
  have hmul2 : xs.length * (4 * T_step + 120 * L_st + 240) ≤ xs.length * (4 * T_step + 160 * L_st + 320) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

lemma tmListFoldl_spaceOf_le {σ α : Type}
    (es : σ → List Bool) (ea : α → List Bool) (step : σ × α → σ)
    (M_step : TM2Spec (pairBitEnc es ea) es step)
    (s0 : σ) (xs : List α) (S_step L_st L_a : ℕ)
    (hs0 : (es s0).length ≤ L_st)
    (hInv : ∀ (k : ℕ) (s : σ) (a : α) (hk : k < xs.length),
      s = (xs.take k).foldl (fun st x => step (st, x)) s0 →
      a = xs[k] →
      M_step.spaceOf (s, a) ≤ S_step ∧ (es s).length ≤ L_st ∧ (ea a).length ≤ L_a ∧
        (es (step (s, a))).length ≤ L_st) :
    (tmListFoldl es ea step M_step).spaceOf (s0, xs) ≤
      S_step + 80 * L_st + 20 * L_a + 20 * (listBitEnc ea xs).length + 100 := by
  set mStep : TM2Spec (pairBitEnc es ea) (pairBitEnc (listBitEnc unitBitEnc) es)
      (fun q => ([], step q)) :=
    TM2Spec.pair (TM2Spec.const (pairBitEnc es ea) (listBitEnc unitBitEnc) []) M_step
  have hEq : ∀ (s : σ) (ys : List α),
      (PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s ys).1 =
        ys.foldl (fun st x => step (st, x)) s ∧
      (PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s ys).2 = [] := by
    intro s ys
    induction ys generalizing s with
    | nil => simp [PrimeCounting.listScanRev]
    | cons y rest ih =>
      simp only [PrimeCounting.listScanRev, List.foldl_cons]
      rcases ih (step (s, y)) with ⟨h1, h2⟩
      exact ⟨h1, by simp [h2]⟩
  have hStepS : ∀ q : σ × α, mStep.spaceOf q ≤
      M_step.spaceOf q + 10 * (es q.1).length + 6 * (ea q.2).length +
        2 * (es (step q)).length + 16 := by
    intro q
    dsimp only [mStep]
    have hps := tm2Spec_pair_spaceOf_le (TM2Spec.const (pairBitEnc es ea) (listBitEnc unitBitEnc) []) M_step q
    rw [tm2Spec_const_spaceOf, pairBitEnc_length] at hps
    have hnil : (listBitEnc unitBitEnc []).length = 0 := rfl
    rw [hnil] at hps
    omega
  have hSp : PrimeCounting.listScanSpace es ea unitBitEnc (fun q => ([], step q)) mStep.spaceOf s0 xs ≤
      S_step + 18 * L_st + 10 * L_a + 24 := by
    refine le_trans (listScanSpace_stream_le_uniform (fun q => ([], step q)) mStep.spaceOf
        (S_step + 12 * L_st + 6 * L_a + 16) L_st L_a 0 s0 xs hs0 (fun k s a hk hs ha => ?_)) (by omega)
    have hEq' := (hEq s0 (xs.take k)).1
    rw [hEq'] at hs
    obtain ⟨h1, h2, h3, h4⟩ := hInv k s a hk hs ha
    have hst := hStepS (s, a)
    dsimp only at hst
    exact ⟨by omega, h2, h3, by simp [listBitEnc], h4⟩
  have hfin : (es (xs.foldl (fun st x => step (st, x)) s0)).length ≤ L_st := by
    cases hlen : xs.length with
    | zero => rw [List.length_eq_zero_iff.mp hlen]; exact hs0
    | succ m =>
      have hlast := hInv m ((xs.take m).foldl (fun st x => step (st, x)) s0) xs[m] (by omega) rfl rfl
      have htake : xs = xs.take m ++ [xs[m]] := by
        have h1 := List.take_append_drop m xs
        have h2 : xs.drop m = [xs[m]] := by
          rw [List.drop_eq_getElem_cons (by omega)]
          have : xs.drop (m + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [this]
        rw [h2] at h1; exact h1.symm
      conv_lhs => rw [htake, List.foldl_append]
      exact hlast.2.2.2
  have hScanS := tmListScanStream_spaceOf_le mStep (s0, xs)
  dsimp only [tmListFoldl, tmSpecCongr]
  have hcs := tm2Spec_comp_spaceOf_le (tmListScanStream mStep) (TM2Spec.fst es (listBitEnc unitBitEnc)) (s0, xs)
  rw [tm2Spec_fst_spaceOf, pairBitEnc_length] at hcs
  dsimp only [mStep] at hScanS hcs hSp ⊢
  have hpair_eq : PrimeCounting.listScanRev (fun q : σ × α => (([] : List Unit), step q)) s0 xs =
      (xs.foldl (fun st x => step (st, x)) s0, []) :=
    Prod.ext (hEq s0 xs).1 (hEq s0 xs).2
  rw [hpair_eq] at hScanS hcs
  have hpair := pairBitEnc_length es (listBitEnc unitBitEnc) (xs.foldl (fun st x => step (st, x)) s0, [])
  have hpair_in := pairBitEnc_length es (listBitEnc ea) (s0, xs)
  simp only [listBitEnc, List.length_nil] at hScanS hcs hpair
  omega

private noncomputable def tmRangeStep :
    TM2Spec (pairBitEnc natEnc unitEnc) (pairBitEnc natEnc natEnc) (fun p : ℕ × Unit => (p.1 + 1, p.1)) :=
  let mInc := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc unitEnc)
    (TM2Spec.const (pairBitEnc natEnc unitEnc) natEnc 1)) tmNatAdd
  tmSpecCongr (TM2Spec.pair mInc (TM2Spec.fst natEnc unitEnc)) (fun _ => rfl)

private lemma isLinM_tmRangeStep : IsLinM tmRangeStep := by
  have hF := hasTSO_fst natEnc unitEnc
  have h1 := hasTSO_const (pairBitEnc natEnc unitEnc) natEnc 1
  have hInc := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hF h1) hasTSO_tmNatAdd
  have hP := hasTSOOn_pair hInc hF
  unfold tmRangeStep
  refine hasTSOOn_congr _ (fun _ => rfl) (hasTSOOn_mono 30 (fun _ _ => trivial) ?_ ?_ ?_ hP) <;>
  · intro p _
    have := natEnc_length_add_le p.1 1
    have h1l : (natEnc 1).length = 1 := by simp [natEnc_length]
    simp only [pairBitEnc_length, unitEnc, List.length_nil] at this ⊢; omega

attribute [irreducible] tmRangeStep

/-- Generate `List.range k` on `TM2Spec` in `O(k * (|k| + 1))` time and space. -/
noncomputable def tmRange : TM2Spec natEnc (listBitEnc natEnc) List.range :=
  let raw := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const natEnc natEnc 0) tmNatToUnits)
    (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep)
  tmSpecCongr raw (fun k => by
    dsimp only
    have h : ∀ (a n : ℕ), listScanMap (fun p : ℕ × Unit => (p.1 + 1, p.1)) a (List.replicate n ()) =
        (List.range n).map (fun i => a + i) := by
      intro a n
      induction n generalizing a with
      | zero => simp [listScanMap]
      | succ n ih =>
        simp only [List.replicate_succ, listScanMap, ih (a + 1), list_range_succ',
          List.map_cons, List.map_map, Function.comp_def, add_zero]
        congr 1
        refine List.map_congr_left fun i _ => by omega
    simpa using h 0 k)

lemma hasTSO_tmRange :
    HasTSO (fun k => (k + 1) * ((natEnc k).length + 1))
      (fun k => (k + 1) * ((natEnc k).length + 1))
      (fun k => (k + 1) * ((natEnc k).length + 1)) tmRange := by
  rcases isLinM_tmRangeStep with ⟨Cs, hCs⟩
  have hScanEq : ∀ (b m : ℕ), listScanMap (fun p : ℕ × Unit => (p.1 + 1, p.1)) b (List.replicate m ()) =
      (List.range m).map (fun i => b + i) := by
    intro b m; induction m generalizing b with
    | zero => simp [listScanMap]
    | succ m ih =>
      simp only [List.replicate_succ, listScanMap, ih (b + 1), list_range_succ',
        List.map_cons, List.map_map, Function.comp_def, add_zero]
      congr 1; refine List.map_congr_left fun i _ => by omega
  refine ⟨4000 * Cs + 400000, fun k _ => ?_⟩
  dsimp only
  set W := (natEnc k).length + 1 with hW_def
  have hW_eq : W = (natEnc k).length + 1 := rfl
  have hW1 : 1 ≤ W := by omega
  have hW_k : (natEnc k).length ≤ W := by omega
  have hU_t : tmNatToUnits.timeOf k ≤ 26000 * (k + 1) * W := tmNatToUnits_timeOf_le k
  have hU_s := tmNatToUnits_spaceOf_le k
  have hU_l := listBitEnc_unitEnc_replicate k
  have hOutL : (listBitEnc natEnc (List.range k)).length ≤ k * (2 * W + 2) := by
    refine le_trans (listBitEnc_length_le_uniform natEnc W _ fun x hx => ?_) (by simp)
    exact le_trans (natEnc_length_mono (by have := List.mem_range.mp hx; omega)) hW_k
  have hEq0 : listScanMap (fun p : ℕ × Unit => (p.1 + 1, p.1)) 0 (List.replicate k ()) = List.range k := by
    simpa using hScanEq 0 k
  have hSM_t : (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep).timeOf (0, List.replicate k ()) ≤
      (100 * Cs + 1000) * (k + 1) * W := by
    have hT0 : (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep).timeOf (0, List.replicate k ()) ≤
        10 * (natEnc 0).length +
        listScanTime (fun p : ℕ × Unit => (p.1 + 1, p.1))
          (fun q => 2 * tmRangeStep.timeOf q + 6 * (natEnc q.1).length + 8 * (unitEnc q.2).length +
            18 * (natEnc (q.1 + 1)).length + 6 * (natEnc q.1).length + 52) 0 (List.replicate k ()) +
        2 * (listBitEnc natEnc (List.range k)).length + 30 := by
      have h := tmListScanMap_timeOf_le natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep (0, List.replicate k ())
      dsimp only at h; rwa [hEq0] at h
    have hTime : ∀ (b m : ℕ), b + m ≤ k →
        listScanTime (fun p : ℕ × Unit => (p.1 + 1, p.1))
          (fun q => 2 * tmRangeStep.timeOf q + 6 * (natEnc q.1).length + 8 * (unitEnc q.2).length +
            18 * (natEnc (q.1 + 1)).length + 6 * (natEnc q.1).length + 52) b (List.replicate m ()) ≤
        m * ((10 * Cs + 120) * W) := by
      intro b m; induction m generalizing b with
      | zero => intro _; simp [listScanTime]
      | succ m ih =>
        intro hbm
        have hbW : (natEnc b).length ≤ W := le_trans (natEnc_length_mono (by omega)) hW_k
        have hb1W : (natEnc (b + 1)).length ≤ W := le_trans (natEnc_length_mono (by omega)) hW_k
        have hst := (hCs (b, ()) trivial).1
        dsimp only at hst
        simp only [pairBitEnc_length, unitEnc, List.length_nil] at hst
        have hr := ih (b + 1) (by omega)
        simp only [List.replicate_succ, listScanTime, unitEnc, List.length_nil] at hr ⊢
        have hmul : (m + 1) * ((10 * Cs + 120) * W) = m * ((10 * Cs + 120) * W) + (10 * Cs + 120) * W := by ring
        nlinarith only [hr, hst, hbW, hb1W, hW1, hmul]
    have h1 := hTime 0 k (by omega)
    have h1_bd : k * ((10 * Cs + 120) * W) ≤ (10 * Cs + 120) * (k + 1) * W := by
      calc k * ((10 * Cs + 120) * W) = (10 * Cs + 120) * k * W := by ring
        _ ≤ (10 * Cs + 120) * (k + 1) * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_left _ (by omega))
    have h2_bd : (10 * Cs + 120) * (k + 1) * W + 100 * (k + 1) * W ≤ (100 * Cs + 1000) * (k + 1) * W := by
      have : (10 * Cs + 120) * (k + 1) * W + 100 * (k + 1) * W = (10 * Cs + 220) * ((k + 1) * W) := by ring
      have h3 : (100 * Cs + 1000) * (k + 1) * W = (100 * Cs + 1000) * ((k + 1) * W) := by ring
      rw [this, h3]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [natEnc_length_zero] at hT0
    nlinarith only [hT0, h1, h1_bd, h2_bd, hOutL, hW1]
  have hSM_s : (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep).spaceOf (0, List.replicate k ()) ≤
      (40 * Cs + 400) * (k + 1) * W := by
    have hS0 : (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep).spaceOf (0, List.replicate k ()) ≤
        2 * (listBitEnc natEnc (List.range k)).length +
        (pairBitEnc natEnc (listBitEnc unitEnc) (0, List.replicate k ())).length +
        2 * (natEnc 0).length +
        listScanSpace (fun p : ℕ × Unit => (p.1 + 1, p.1))
          (fun q => tmRangeStep.spaceOf q + 4 * (natEnc q.1).length + 2 * (unitEnc q.2).length +
            4 * (natEnc (q.1 + 1)).length + 2 * (natEnc q.1).length + 12) 0 (List.replicate k ()) + 5 := by
      have h := tmListScanMap_spaceOf_le natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep (0, List.replicate k ())
      dsimp only at h; rwa [hEq0] at h
    rw [pairBitEnc_length, natEnc_length_zero, hU_l] at hS0
    have hSp : ∀ (b m : ℕ), b + m ≤ k →
        listScanSpace (fun p : ℕ × Unit => (p.1 + 1, p.1))
          (fun q => tmRangeStep.spaceOf q + 4 * (natEnc q.1).length + 2 * (unitEnc q.2).length +
            4 * (natEnc (q.1 + 1)).length + 2 * (natEnc q.1).length + 12) b (List.replicate m ()) ≤
        (5 * Cs + 30) * W := by
      intro b m; induction m generalizing b with
      | zero => intro _; simp [listScanSpace]
      | succ m ih =>
        intro hbm
        have hbW : (natEnc b).length ≤ W := le_trans (natEnc_length_mono (by omega)) hW_k
        have hb1W : (natEnc (b + 1)).length ≤ W := le_trans (natEnc_length_mono (by omega)) hW_k
        have hst := (hCs (b, ()) trivial).2.1
        dsimp only at hst
        simp only [pairBitEnc_length, unitEnc, List.length_nil] at hst
        have hr := ih (b + 1) (by omega)
        simp only [List.replicate_succ, listScanSpace, unitEnc, List.length_nil] at hr ⊢
        exact max_le (by nlinarith only [hst, hbW, hb1W, hW1]) hr
    have h1 := hSp 0 k (by omega)
    nlinarith only [hS0, h1, hOutL, hW1]
  dsimp only [tmRange, tmSpecCongr]
  rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_const_timeOf]
  have hcs := tm2Spec_comp_spaceOf_le
    (TM2Spec.pair (TM2Spec.const natEnc natEnc 0) tmNatToUnits)
    (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep) k
  have hps := tm2Spec_pair_spaceOf_le (TM2Spec.const natEnc natEnc 0) tmNatToUnits k
  rw [tm2Spec_const_spaceOf] at hps
  dsimp only at hcs ⊢
  rw [hEq0] at hcs ⊢
  simp only [pairBitEnc_length, natEnc_length_zero, hU_l] at hcs hps ⊢
  have hW_mul : (4000 * Cs + 400000) * ((k + 1) * ((natEnc k).length + 1)) =
      4000 * Cs * (k + 1) * W + 400000 * (k + 1) * W := by rw [hW_eq]; ring
  have hSM_t' : (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep).timeOf (0, List.replicate k ()) ≤
      100 * Cs * (k + 1) * W + 1000 * (k + 1) * W :=
    le_trans hSM_t (le_of_eq (by ring))
  have hSM_s' : (tmListScanMap natEnc unitEnc natEnc (fun p => (p.1 + 1, p.1)) tmRangeStep).spaceOf (0, List.replicate k ()) ≤
      40 * Cs * (k + 1) * W + 400 * (k + 1) * W :=
    le_trans hSM_s (le_of_eq (by ring))
  rw [hW_mul]
  have hCs_ge : 0 ≤ Cs * (k + 1) * W := Nat.zero_le _
  refine ⟨by nlinarith only [hU_t, hSM_t', hOutL, hW1, hW_k, hCs_ge],
    by nlinarith only [hcs, hps, hU_s, hSM_s', hOutL, hW1, hW_k, hCs_ge],
    by nlinarith only [hOutL, hW1, hCs_ge]⟩

private noncomputable def tmReplicateStep {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc ea unitEnc) (pairBitEnc ea ea) (fun p : α × Unit => (p.1, p.1)) :=
  TM2Spec.pair (TM2Spec.fst ea unitEnc) (TM2Spec.fst ea unitEnc)

private lemma isLinM_tmReplicateStep {α : Type} (ea : α → List Bool) : IsLinM (tmReplicateStep ea) := by
  have hP := hasTSOOn_pair (hasTSO_fst ea unitEnc) (hasTSO_fst ea unitEnc)
  unfold tmReplicateStep
  refine hasTSOOn_mono 10 (fun _ _ => trivial) ?_ ?_ ?_ hP <;>
  · intro q _; simp only [pairBitEnc_length, unitEnc, List.length_nil]; omega

attribute [irreducible] tmReplicateStep

/-- Generate `List.replicate k v` on `TM2Spec` in `O((k + 1) * (|k| + |v| + 1))` time & space. -/
noncomputable def tmReplicate {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc natEnc ea) (listBitEnc ea) (fun p : ℕ × α => List.replicate p.1 p.2) :=
  let mU := TM2Spec.comp (TM2Spec.fst natEnc ea) tmNatToUnits
  let raw := TM2Spec.comp (TM2Spec.pair (TM2Spec.snd natEnc ea) mU)
    (tmListScanMap ea unitEnc ea (fun p => (p.1, p.1)) (tmReplicateStep ea))
  tmSpecCongr raw (fun p => by
    rcases p with ⟨k, v⟩; dsimp only
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, listScanMap, ih])

lemma hasTSO_tmReplicate {α : Type} (ea : α → List Bool) :
    HasTSO (fun p : ℕ × α => (p.1 + 1) * ((natEnc p.1).length + (ea p.2).length + 1))
      (fun p => (p.1 + 1) * ((natEnc p.1).length + (ea p.2).length + 1))
      (fun p => (p.1 + 1) * ((ea p.2).length + 1)) (tmReplicate ea) := by
  rcases isLinM_tmReplicateStep ea with ⟨Cs, hCs⟩
  refine ⟨4000 * Cs + 400000, fun p _ => ?_⟩
  dsimp only
  rcases p with ⟨k, v⟩
  have hScanEq : listScanMap (fun q : α × Unit => (q.1, q.1)) v (List.replicate k ()) = List.replicate k v := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, listScanMap, ih]
  have hRepL : (listBitEnc ea (List.replicate k v)).length = k * (2 * (ea v).length + 2) := by
    clear hScanEq
    induction k with
    | zero => simp [listBitEnc]
    | succ k ih =>
      simp only [List.replicate_succ, listBitEnc_length, List.map_cons, List.sum_cons] at ih ⊢
      have : (k + 1) * (2 * (ea v).length + 2) = k * (2 * (ea v).length + 2) + (2 * (ea v).length + 2) := by ring
      omega
  set L := (natEnc k).length + (ea v).length + 1 with hL_def
  have hL_eq : L = (natEnc k).length + (ea v).length + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hL_v : (ea v).length ≤ L := by omega
  have hL_k : (natEnc k).length ≤ L := by omega
  have hScanT : (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)).timeOf (v, List.replicate k ()) ≤
      (100 * Cs + 1000) * (k + 1) * L := by
    have h0 : (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)).timeOf (v, List.replicate k ()) ≤
        10 * (ea v).length +
        listScanTime (fun q : α × Unit => (q.1, q.1))
          (fun q => 2 * (tmReplicateStep ea).timeOf q + 6 * (ea q.1).length + 8 * (unitEnc q.2).length +
            18 * (ea q.1).length + 6 * (ea q.1).length + 52) v (List.replicate k ()) +
        2 * (k * (2 * (ea v).length + 2)) + 30 := by
      have h := tmListScanMap_timeOf_le ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea) (v, List.replicate k ())
      dsimp only at h; rwa [hScanEq, hRepL] at h
    have hsum : ∀ m, listScanTime (fun q : α × Unit => (q.1, q.1))
        (fun q => 2 * (tmReplicateStep ea).timeOf q + 6 * (ea q.1).length + 8 * (unitEnc q.2).length +
          18 * (ea q.1).length + 6 * (ea q.1).length + 52) v (List.replicate m ()) ≤
        m * ((10 * Cs + 120) * L) := by
      intro m; induction m with
      | zero => simp [listScanTime]
      | succ m ih =>
        have hst := (hCs (v, ()) trivial).1
        dsimp only at hst
        simp only [pairBitEnc_length, unitEnc, List.length_nil] at hst
        simp only [List.replicate_succ, listScanTime, unitEnc, List.length_nil] at ih ⊢
        have hmul : (m + 1) * ((10 * Cs + 120) * L) = m * ((10 * Cs + 120) * L) + (10 * Cs + 120) * L := by ring
        nlinarith only [ih, hst, hL1, hL_v, hmul]
    have h1 := hsum k
    have h1_bd : k * ((10 * Cs + 120) * L) ≤ (10 * Cs + 120) * (k + 1) * L := by
      calc k * ((10 * Cs + 120) * L) = (10 * Cs + 120) * k * L := by ring
        _ ≤ (10 * Cs + 120) * (k + 1) * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ (by omega))
    have h2_bd : (10 * Cs + 120) * (k + 1) * L + 100 * (k + 1) * L ≤ (100 * Cs + 1000) * (k + 1) * L := by
      have : (10 * Cs + 120) * (k + 1) * L + 100 * (k + 1) * L = (10 * Cs + 220) * ((k + 1) * L) := by ring
      have h3 : (100 * Cs + 1000) * (k + 1) * L = (100 * Cs + 1000) * ((k + 1) * L) := by ring
      rw [this, h3]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith only [h0, h1, h1_bd, h2_bd, hL1, hL_v]
  have hScanS : (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)).spaceOf (v, List.replicate k ()) ≤
      (40 * Cs + 400) * (k + 1) * L := by
    have h0 : (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)).spaceOf (v, List.replicate k ()) ≤
        2 * (k * (2 * (ea v).length + 2)) +
        (2 * (ea v).length + 2 + 2 * k) +
        2 * (ea v).length +
        listScanSpace (fun q : α × Unit => (q.1, q.1))
          (fun q => (tmReplicateStep ea).spaceOf q + 4 * (ea q.1).length + 2 * (unitEnc q.2).length +
            4 * (ea q.1).length + 2 * (ea q.1).length + 12) v (List.replicate k ()) + 5 := by
      have h := tmListScanMap_spaceOf_le ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea) (v, List.replicate k ())
      dsimp only at h; rwa [hScanEq, hRepL, pairBitEnc_length, listBitEnc_unitEnc_replicate] at h
    have hsp : ∀ m, listScanSpace (fun q : α × Unit => (q.1, q.1))
        (fun q => (tmReplicateStep ea).spaceOf q + 4 * (ea q.1).length + 2 * (unitEnc q.2).length +
          4 * (ea q.1).length + 2 * (ea q.1).length + 12) v (List.replicate m ()) ≤
        (5 * Cs + 30) * L := by
      intro m; induction m with
      | zero => simp [listScanSpace]
      | succ m ih =>
        have hst := (hCs (v, ()) trivial).2.1
        dsimp only at hst
        simp only [pairBitEnc_length, unitEnc, List.length_nil] at hst
        simp only [List.replicate_succ, listScanSpace, unitEnc, List.length_nil] at ih ⊢
        exact max_le (by nlinarith only [hst, hL1, hL_v]) ih
    have h1 := hsp k
    nlinarith only [h0, h1, hL1, hL_v]
  have hUt : tmNatToUnits.timeOf k ≤ 26000 * (k + 1) * L :=
    le_trans (tmNatToUnits_timeOf_le k) (Nat.mul_le_mul_left _ (by omega))
  have hUs := tmNatToUnits_spaceOf_le k
  have hUl := listBitEnc_unitEnc_replicate k
  dsimp only [tmReplicate, tmSpecCongr]
  rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_snd_timeOf, tm2Spec_comp_timeOf, tm2Spec_fst_timeOf]
  have hcs := tm2Spec_comp_spaceOf_le
    (TM2Spec.pair (TM2Spec.snd natEnc ea) (TM2Spec.comp (TM2Spec.fst natEnc ea) tmNatToUnits))
    (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)) (k, v)
  have hps := tm2Spec_pair_spaceOf_le (TM2Spec.snd natEnc ea)
    (TM2Spec.comp (TM2Spec.fst natEnc ea) tmNatToUnits) (k, v)
  have hcs1 := tm2Spec_comp_spaceOf_le (TM2Spec.fst natEnc ea) tmNatToUnits (k, v)
  rw [tm2Spec_snd_spaceOf] at hps
  rw [tm2Spec_fst_spaceOf] at hcs1
  dsimp only at hcs ⊢
  rw [hScanEq, hRepL] at hcs ⊢
  simp only [pairBitEnc_length, hUl] at hcs hps hcs1 ⊢
  have hL_mul : (4000 * Cs + 400000) * ((k + 1) * ((natEnc k).length + (ea v).length + 1)) =
      4000 * Cs * (k + 1) * L + 400000 * (k + 1) * L := by rw [hL_eq]; ring
  have hScanT' : (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)).timeOf (v, List.replicate k ()) ≤
      100 * Cs * (k + 1) * L + 1000 * (k + 1) * L :=
    le_trans hScanT (le_of_eq (by ring))
  have hScanS' : (tmListScanMap ea unitEnc ea (fun q => (q.1, q.1)) (tmReplicateStep ea)).spaceOf (v, List.replicate k ()) ≤
      40 * Cs * (k + 1) * L + 400 * (k + 1) * L :=
    le_trans hScanS (le_of_eq (by ring))
  have hCs_ge : 0 ≤ Cs * (k + 1) * L := Nat.zero_le _
  rw [hL_mul]
  refine ⟨by nlinarith only [hUt, hScanT', hRepL, hL1, hL_v, hL_k, hCs_ge],
    by nlinarith only [hcs, hps, hcs1, hUs, hScanS', hL1, hL_v, hL_k, hCs_ge],
    by nlinarith only [hRepL]⟩

/-- Flatten `List (List α) → List α` in linear time and space via `tmListScanStream` + `tmListReverse`. -/
noncomputable def tmListFlatten {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc (listBitEnc ea)) (listBitEnc ea) List.flatten :=
  let stepM : TM2Spec (pairBitEnc unitEnc (listBitEnc ea)) (pairBitEnc (listBitEnc ea) unitEnc)
      (fun q => (q.2.reverse, q.1)) :=
    TM2Spec.pair (TM2Spec.comp (TM2Spec.snd unitEnc (listBitEnc ea)) (tmListReverse ea))
      (TM2Spec.fst unitEnc (listBitEnc ea))
  let mScan := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const (listBitEnc (listBitEnc ea)) unitEnc ()) (TM2Spec.id _))
    (tmListScanStream stepM)
  let mRaw := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd unitEnc (listBitEnc ea))) (tmListReverse ea)
  tmSpecCongr mRaw (fun xss => by
    dsimp only
    have h : ∀ (xss : List (List α)),
        (PrimeCounting.listScanRev (fun q : Unit × List α => (q.2.reverse, q.1)) () xss).2 =
          xss.flatten.reverse := by
      intro xss
      induction xss with
      | nil => rfl
      | cons xs rest ih =>
        simp only [PrimeCounting.listScanRev, List.flatten_cons, List.reverse_append, ih]
    rw [h, List.reverse_reverse])

lemma listBitEnc_flatten_le {α : Type} (ea : α → List Bool) (xss : List (List α)) :
    (listBitEnc ea xss.flatten).length ≤ (listBitEnc (listBitEnc ea) xss).length := by
  induction xss with
  | nil => simp [listBitEnc]
  | cons xs rest ih =>
    rw [List.flatten_cons, listBitEnc_append_len]
    simp only [listBitEnc_length, List.map_cons, List.sum_cons] at ih ⊢
    omega

lemma hasTSO_tmListFlatten {α : Type} (ea : α → List Bool) : IsLinM (tmListFlatten ea) := by
  set stepM : TM2Spec (pairBitEnc unitEnc (listBitEnc ea)) (pairBitEnc (listBitEnc ea) unitEnc)
      (fun q => (q.2.reverse, q.1)) :=
    TM2Spec.pair (TM2Spec.comp (TM2Spec.snd unitEnc (listBitEnc ea)) (tmListReverse ea))
      (TM2Spec.fst unitEnc (listBitEnc ea))
  have hStep : IsLinM stepM := by
    have h1 := hasTSOOn_comp (fun _ _ => trivial) (hasTSO_snd unitEnc (listBitEnc ea)) (hasTSO_tmListReverse ea)
    have hP := hasTSOOn_pair h1 (hasTSO_fst unitEnc (listBitEnc ea))
    refine hasTSOOn_mono 20 (fun _ _ => trivial) ?_ ?_ ?_ hP <;>
    · intro q _; simp only [pairBitEnc_length, unitEnc, List.length_nil]; omega
  rcases hStep with ⟨Cs, hCs⟩
  have hScanEq : ∀ (xss : List (List α)),
      PrimeCounting.listScanRev (fun q : Unit × List α => (q.2.reverse, q.1)) () xss =
        ((), xss.flatten.reverse) := by
    intro xss; induction xss with
    | nil => rfl
    | cons xs rest ih =>
      simp only [PrimeCounting.listScanRev, ih, List.flatten_cons, List.reverse_append]
  have hScan : IsLinM (tmListScanStream stepM) := by
    refine ⟨100 * Cs + 400, fun p _ => ?_⟩
    dsimp only
    rcases p with ⟨⟨⟩, xss⟩
    have ht := tmListScanStream_timeOf_le stepM ((), xss)
    have hs := tmListScanStream_spaceOf_le stepM ((), xss)
    dsimp only at ht hs
    rw [hScanEq] at ht hs ⊢
    have hflat := listBitEnc_flatten_le ea xss
    have hSumT : ∀ ys : List (List α),
        PrimeCounting.listScanTime unitEnc (listBitEnc ea) ea
          (fun q : Unit × List α => (q.2.reverse, q.1)) stepM.timeOf () ys ≤
        (10 * Cs + 40) * (listBitEnc (listBitEnc ea) ys).length := by
      intro ys; induction ys with
      | nil => simp [PrimeCounting.listScanTime]
      | cons y rest ih =>
        have hst := (hCs ((), y) trivial).1
        dsimp only at hst
        simp only [pairBitEnc_length, unitEnc, List.length_nil] at hst
        simp only [PrimeCounting.listScanTime, unitEnc, List.length_nil] at ih ⊢
        rw [listBitEnc_reverse_len]
        have hcons : (listBitEnc (listBitEnc ea) (y :: rest)).length =
            2 * (listBitEnc ea y).length + 2 + (listBitEnc (listBitEnc ea) rest).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        rw [hcons]
        nlinarith only [ih, hst]
    have hSumS : ∀ ys : List (List α),
        PrimeCounting.listScanSpace unitEnc (listBitEnc ea) ea
          (fun q : Unit × List α => (q.2.reverse, q.1)) stepM.spaceOf () ys ≤
        (5 * Cs + 20) * ((listBitEnc (listBitEnc ea) ys).length + 1) := by
      intro ys; induction ys with
      | nil => simp only [PrimeCounting.listScanSpace, unitEnc, List.length_nil, listBitEnc]; omega
      | cons y rest ih =>
        have hst := (hCs ((), y) trivial).2.1
        dsimp only at hst
        simp only [pairBitEnc_length, unitEnc, List.length_nil] at hst
        simp only [PrimeCounting.listScanSpace, unitEnc, List.length_nil] at ih ⊢
        rw [listBitEnc_reverse_len]
        have hcons : (listBitEnc (listBitEnc ea) (y :: rest)).length =
            2 * (listBitEnc ea y).length + 2 + (listBitEnc (listBitEnc ea) rest).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        rw [hcons]
        exact max_le (max_le (by nlinarith only [hst]) (by nlinarith)) (by nlinarith only [ih])
    have h1 := hSumT xss; have h2 := hSumS xss
    simp only [pairBitEnc_length, unitEnc, List.length_nil, listBitEnc_reverse_len] at ht hs ⊢
    exact ⟨by nlinarith only [ht, h1, hflat], by nlinarith only [hs, h2, hflat], by nlinarith only [hflat]⟩
  have h1 := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair (hasTSO_const (listBitEnc (listBitEnc ea)) unitEnc ()) (hasTSO_id _)) hScan
  have h2 := hasTSOOn_comp (fun _ _ => trivial) h1 (hasTSO_snd unitEnc (listBitEnc ea))
  have h3 := hasTSOOn_comp (fun _ _ => trivial) h2 (hasTSO_tmListReverse ea)
  refine hasTSOOn_congr _ (fun xss => by dsimp only; rw [hScanEq, List.reverse_reverse])
      (hasTSOOn_mono 40 (fun _ _ => trivial) ?_ ?_ ?_ h3) <;>
  · intro xss _; dsimp only
    have hflat := listBitEnc_flatten_le ea xss
    simp only [hScanEq, pairBitEnc_length, unitEnc, List.length_nil, listBitEnc_reverse_len]
    omega

/-- Split a flat list into chunks of size `c` (dropping any partial trailing chunk if `xs.length`
is not a multiple of `c`, and returning `[]` when `c = 0`). -/
def chunkStepFn {α : Type} (c : ℕ) (st : (ℕ × List α) × α) : List (List α) × (ℕ × List α) :=
  let cnt := st.1.1 + 1
  let acc := st.2 :: st.1.2
  if decide (cnt = c) then ([acc.reverse], (0, [])) else ([], (cnt, acc))

def chunkList {α : Type} (c : ℕ) (xs : List α) : List (List α) :=
  if c = 0 then []
  else (PrimeCounting.listScanRev (chunkStepFn c) (0, []) xs).2.reverse

lemma chunkList_eq_map_slice {α : Type} {c r : ℕ} (hc : 1 ≤ c) (xs : List α) (hlen : xs.length = r * c) :
    chunkList c xs = (List.range r).map fun i => (xs.drop (i * c)).take c := by
  have hc0 : c ≠ 0 := by omega
  unfold chunkList; simp only [hc0, ↓reduceIte]
  have hstep_chunk : ∀ (pre : List α) (acc : List α) (ys : List α) (rest : List α),
      pre.length + ys.length = c → ys.length ≥ 1 → acc.length = pre.length →
      PrimeCounting.listScanRev (chunkStepFn c) (pre.length, acc) (ys ++ rest) =
      let r1 := PrimeCounting.listScanRev (chunkStepFn c) (0, []) rest
      (r1.1, r1.2 ++ [acc.reverse ++ ys]) := by
    intro pre acc ys rest
    induction ys generalizing pre acc with
    | nil => intro _ h1; simp at h1
    | cons y ys ih =>
      intro hlen_c _ hacc
      simp only [List.cons_append, PrimeCounting.listScanRev, chunkStepFn]
      by_cases hys : ys = []
      · subst hys
        have heq : pre.length + 1 = c := by simpa using hlen_c
        simp [heq]
      · have hne : pre.length + 1 ≠ c := by
          have : 1 ≤ ys.length := List.length_pos_iff.mpr hys
          simp at hlen_c; omega
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hrec := ih (y :: pre) (y :: acc) (by simp at hlen_c ⊢; omega)
          (List.length_pos_iff.mpr hys) (by simp [hacc])
        simpa [List.reverse_cons, List.append_assoc] using hrec
  have hmain : ∀ (k : ℕ) (zs : List α), zs.length = k * c →
      (PrimeCounting.listScanRev (chunkStepFn c) (0, []) zs).2.reverse =
        (List.range k).map fun i => (zs.drop (i * c)).take c := by
    intro k
    induction k with
    | zero =>
      intro zs hzs
      rw [zero_mul] at hzs
      rw [List.length_eq_zero_iff.mp hzs]; simp [PrimeCounting.listScanRev]
    | succ k ih =>
      intro zs hzs
      have hsplit : zs = zs.take c ++ zs.drop c := (List.take_append_drop c zs).symm
      have htk : (zs.take c).length = c := by
        rw [List.length_take, hzs]
        have : c ≤ (k + 1) * c := Nat.le_mul_of_pos_left c (by omega)
        omega
      have hdr : (zs.drop c).length = k * c := by
        rw [List.length_drop, hzs]
        have : (k + 1) * c = k * c + c := by ring
        omega
      have h1 := hstep_chunk [] [] (zs.take c) (zs.drop c) (by simp [htk]) (by omega) rfl
      simp only [List.length_nil] at h1
      rw [← hsplit] at h1
      rw [h1]
      simp only [List.reverse_nil, List.nil_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      rw [ih (zs.drop c) hdr, list_range_succ']
      simp only [List.map_cons, zero_mul, List.drop_zero, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [List.drop_drop, show c + i * c = (i + 1) * c by ring]
  exact hmain r xs hlen

private def chunkStepFnFull {α : Type} (q : (ℕ × (ℕ × List α)) × α) :
    List (List α) × (ℕ × (ℕ × List α)) :=
  let c := q.1.1; let cnt := q.1.2.1 + 1; let acc := q.2 :: q.1.2.2
  if decide (cnt = c) then ([acc.reverse], (c, (0, []))) else ([], (c, (cnt, acc)))

private lemma listScanRev_chunkStepFnFull_snd {α : Type} (c cnt : ℕ) (acc ys : List α) :
    (PrimeCounting.listScanRev chunkStepFnFull (c, (cnt, acc)) ys).2 =
    (PrimeCounting.listScanRev (chunkStepFn c) (cnt, acc) ys).2 := by
  induction ys generalizing cnt acc with
  | nil => rfl
  | cons y rest ih =>
    simp only [PrimeCounting.listScanRev, chunkStepFnFull, chunkStepFn]
    by_cases h1 : cnt + 1 = c
    · simp only [h1, decide_true, ↓reduceIte, ih 0 []]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, ih (cnt + 1) (y :: acc)]

private noncomputable def tmListChunkStep {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))) ea)
      (pairBitEnc (listBitEnc (listBitEnc ea)) (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))))
      chunkStepFnFull :=
  let stEnc : (ℕ × (ℕ × List α)) → List Bool :=
    pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))
  let mSt := TM2Spec.fst stEnc ea
  let mX := TM2Spec.snd stEnc ea
  let mC := TM2Spec.comp mSt (TM2Spec.fst natEnc (pairBitEnc natEnc (listBitEnc ea)))
  let mCA := TM2Spec.comp mSt (TM2Spec.snd natEnc (pairBitEnc natEnc (listBitEnc ea)))
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mCA (TM2Spec.fst natEnc (listBitEnc ea)))
    (TM2Spec.const _ natEnc 1)) tmNatAdd
  let mAcc := TM2Spec.comp (TM2Spec.pair mX (TM2Spec.comp mCA (TM2Spec.snd natEnc (listBitEnc ea))))
    (tmListCons ea)
  let mEq := TM2Spec.comp (TM2Spec.pair mCnt mC) tmNatEq
  let mThen := TM2Spec.pair
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mAcc (tmListReverse ea))
      (TM2Spec.const _ (listBitEnc (listBitEnc ea)) [])) (tmListCons (listBitEnc ea)))
    (TM2Spec.pair mC (TM2Spec.pair (TM2Spec.const _ natEnc 0) (TM2Spec.const _ (listBitEnc ea) [])))
  let mElse := TM2Spec.pair (TM2Spec.const _ (listBitEnc (listBitEnc ea)) [])
    (TM2Spec.pair mC (TM2Spec.pair mCnt mAcc))
  tmSpecCongr (TM2Spec.cond mEq mThen mElse) (fun _ => rfl)

private lemma isLinM_tmListChunkStep {α : Type} (ea : α → List Bool) :
    IsLinM (tmListChunkStep ea) := by
  set stEnc : (ℕ × (ℕ × List α)) → List Bool :=
    pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))
  have hSt := hasTSO_fst stEnc ea
  have hX := hasTSO_snd stEnc ea
  have hC := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_fst natEnc (pairBitEnc natEnc (listBitEnc ea)))
  have hCA := hasTSOOn_comp (fun _ _ => trivial) hSt (hasTSO_snd natEnc (pairBitEnc natEnc (listBitEnc ea)))
  have hCnt0 := hasTSOOn_comp (fun _ _ => trivial) hCA (hasTSO_fst natEnc (listBitEnc ea))
  have hCnt := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hCnt0 (hasTSO_const (pairBitEnc stEnc ea) natEnc 1)) hasTSO_tmNatAdd
  have hAcc0 := hasTSOOn_comp (fun _ _ => trivial) hCA (hasTSO_snd natEnc (listBitEnc ea))
  have hAcc := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hX hAcc0) (hasTSO_tmListCons ea)
  have hMEq := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hCnt hC) hasTSO_tmNatEq
  have hMThen := hasTSOOn_pair
    (hasTSOOn_comp (fun _ _ => trivial)
      (hasTSOOn_pair (hasTSOOn_comp (fun _ _ => trivial) hAcc (hasTSO_tmListReverse ea))
        (hasTSO_const (pairBitEnc stEnc ea) (listBitEnc (listBitEnc ea)) [])) (hasTSO_tmListCons (listBitEnc ea)))
    (hasTSOOn_pair hC (hasTSOOn_pair (hasTSO_const (pairBitEnc stEnc ea) natEnc 0)
      (hasTSO_const (pairBitEnc stEnc ea) (listBitEnc ea) [])))
  have hMElse := hasTSOOn_pair (hasTSO_const (pairBitEnc stEnc ea) (listBitEnc (listBitEnc ea)) [])
    (hasTSOOn_pair hC (hasTSOOn_pair hCnt hAcc))
  have hCond := hasTSOOn_cond hMEq (hasTSOOn_of_hasTSO hMThen) (hasTSOOn_of_hasTSO hMElse)
  unfold tmListChunkStep
  refine hasTSOOn_congr _ (fun _ => rfl)
      (hasTSOOn_mono 200 (fun _ _ => trivial) ?_ ?_ ?_ hCond) <;>
  · intro q _; dsimp only
    have h1 : (natEnc 1).length = 1 := by simp [natEnc_length]
    have h0 : (natEnc 0).length = 0 := by simp [natEnc_length]
    have hadd := natEnc_length_add_le q.1.2.1 1
    have hrev : (listBitEnc ea (q.2 :: q.1.2.2).reverse).length = (listBitEnc ea (q.2 :: q.1.2.2)).length :=
      listBitEnc_reverse_len ea _
    have hcons : (listBitEnc ea (q.2 :: q.1.2.2)).length = 2 * (ea q.2).length + 2 + (listBitEnc ea q.1.2.2).length := by
      simp only [listBitEnc_length, List.map_cons, List.sum_cons]
    have hnil1 : (listBitEnc ea []).length = 0 := rfl
    have hnil2 : (listBitEnc (listBitEnc ea) []).length = 0 := rfl
    have hsing : (listBitEnc (listBitEnc ea) [(q.2 :: q.1.2.2).reverse]).length =
        2 * (listBitEnc ea (q.2 :: q.1.2.2)).length + 2 := by
      rw [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrev]; omega
    cases decide (q.1.2.1 + 1 = q.1.1) <;>
      simp only [stEnc, pairBitEnc_length, Bool.false_eq_true, ↓reduceIte,
        h1, h0, hrev, hcons, hnil1, hnil2] at hadd hsing ⊢ <;>
      omega

attribute [irreducible] tmListChunkStep

/-- `TM2Spec` for `chunkList c xs`. -/
noncomputable def tmListChunk {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc natEnc (listBitEnc ea)) (listBitEnc (listBitEnc ea))
      (fun p : ℕ × List α => chunkList p.1 p.2) :=
  let stEnc : (ℕ × (ℕ × List α)) → List Bool :=
    pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))
  let mInitSt := TM2Spec.pair (TM2Spec.fst natEnc (listBitEnc ea))
    (TM2Spec.pair (TM2Spec.const _ natEnc 0) (TM2Spec.const _ (listBitEnc ea) []))
  let mScan := TM2Spec.comp
    (TM2Spec.pair mInitSt (TM2Spec.snd natEnc (listBitEnc ea)))
    (tmListScanStream (tmListChunkStep ea))
  let mRun := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd stEnc (listBitEnc (listBitEnc ea))))
    (tmListReverse (listBitEnc ea))
  let mIs0 := TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (listBitEnc ea)) (TM2Spec.const _ natEnc 0)) tmNatEq
  tmSpecCongr (TM2Spec.cond mIs0 (TM2Spec.const _ (listBitEnc (listBitEnc ea)) []) mRun)
    (fun p => by
      rcases p with ⟨c, xs⟩
      dsimp only [chunkList]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1
        exact listScanRev_chunkStepFnFull_snd c 0 [] xs)

lemma hasTSOOn_tmListChunk {α : Type} (ea : α → List Bool) :
    HasTSOOn (fun p : ℕ × List α => 1 ≤ p.1 ∧ ∃ r, p.2.length = r * p.1)
      (fun p => ((natEnc p.1).length + 1) * (p.2.length + 1) +
        (p.1 + 1) * ((listBitEnc ea p.2).length + 1))
      (fun p => (natEnc p.1).length + (listBitEnc ea p.2).length + 1)
      (fun p => (listBitEnc ea p.2).length + 1)
      (tmListChunk ea) := by
  set stEnc : (ℕ × (ℕ × List α)) → List Bool :=
    pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))
  rcases isLinM_tmListChunkStep ea with ⟨Cs, hCs⟩
  have hChunkLen : ∀ (c : ℕ) (xs : List α), 1 ≤ c → (∃ r, xs.length = r * c) →
      (listBitEnc (listBitEnc ea) (chunkList c xs)).length ≤ 4 * (listBitEnc ea xs).length + 2 := by
    intro c xs hc ⟨r, hr⟩
    rw [chunkList_eq_map_slice hc xs hr]
    induction r generalizing xs with
    | zero => rw [zero_mul] at hr; simp [listBitEnc]
    | succ r ih =>
      have hsplit : xs = xs.take c ++ xs.drop c := (List.take_append_drop c xs).symm
      have htk : (xs.take c).length = c := by
        rw [List.length_take, hr]
        have : c ≤ (r + 1) * c := Nat.le_mul_of_pos_left c (by omega)
        omega
      have hdr : (xs.drop c).length = r * c := by
        rw [List.length_drop, hr]
        have : (r + 1) * c = r * c + c := by ring
        omega
      have hrec := ih (xs.drop c) hdr
      have hxs_len : (listBitEnc ea xs).length =
          (listBitEnc ea (xs.take c)).length + (listBitEnc ea (xs.drop c)).length := by
        conv_lhs => rw [hsplit, listBitEnc_append_len]
      have htk_ge2 : 2 ≤ (listBitEnc ea (xs.take c)).length := by
        have := listBitEnc_length_ge_two_mul_len ea (xs.take c); omega
      rw [list_range_succ']
      simp only [List.map_cons, zero_mul, List.drop_zero, List.map_map, Function.comp_def]
      have heq_map : (List.range r).map (fun x => (xs.drop ((x + 1) * c)).take c) =
          (List.range r).map (fun x => ((xs.drop c).drop (x * c)).take c) := by
        refine List.map_congr_left fun i _ => ?_
        rw [List.drop_drop, show c + i * c = (i + 1) * c by ring]
      rw [heq_map]
      have hcons_out : (listBitEnc (listBitEnc ea)
          (xs.take c :: (List.range r).map (fun x => ((xs.drop c).drop (x * c)).take c))).length =
          2 * (listBitEnc ea (xs.take c)).length + 2 +
          (listBitEnc (listBitEnc ea) ((List.range r).map (fun x => ((xs.drop c).drop (x * c)).take c))).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      rw [hcons_out]
      omega
  have hChunkScan : ∀ (c r : ℕ) (xs : List α), 1 ≤ c → xs.length = r * c →
      (PrimeCounting.listScanRev chunkStepFnFull (c, (0, [])) xs).1 = (c, (0, [])) ∧
      PrimeCounting.listScanTime stEnc ea (listBitEnc ea) chunkStepFnFull (tmListChunkStep ea).timeOf (c, (0, [])) xs ≤
        (80 * Cs + 400) * (((natEnc c).length + 1) * xs.length + c * (listBitEnc ea xs).length) ∧
      PrimeCounting.listScanSpace stEnc ea (listBitEnc ea) chunkStepFnFull (tmListChunkStep ea).spaceOf (c, (0, [])) xs ≤
        (40 * Cs + 200) * ((natEnc c).length + (listBitEnc ea xs).length + 1) := by
    intro c r xs hc hlen
    have hOneChunk : ∀ (cnt : ℕ) (acc ys rest : List α),
        cnt + ys.length = c → ys.length ≥ 1 →
        (PrimeCounting.listScanRev chunkStepFnFull (c, (cnt, acc)) (ys ++ rest)).1 =
          (PrimeCounting.listScanRev chunkStepFnFull (c, (0, [])) rest).1 ∧
        PrimeCounting.listScanTime stEnc ea (listBitEnc ea) chunkStepFnFull (tmListChunkStep ea).timeOf (c, (cnt, acc)) (ys ++ rest) ≤
          PrimeCounting.listScanTime stEnc ea (listBitEnc ea) chunkStepFnFull (tmListChunkStep ea).timeOf (c, (0, [])) rest +
          (80 * Cs + 400) * (((natEnc c).length + 1) * ys.length +
            ys.length * ((listBitEnc ea acc).length + (listBitEnc ea ys).length)) ∧
        PrimeCounting.listScanSpace stEnc ea (listBitEnc ea) chunkStepFnFull (tmListChunkStep ea).spaceOf (c, (cnt, acc)) (ys ++ rest) ≤
          max (PrimeCounting.listScanSpace stEnc ea (listBitEnc ea) chunkStepFnFull (tmListChunkStep ea).spaceOf (c, (0, [])) rest)
            ((40 * Cs + 200) * ((natEnc c).length + (listBitEnc ea acc).length + (listBitEnc ea ys).length + 1)) := by
      intro cnt acc ys rest
      induction ys generalizing cnt acc with
      | nil => intro _ h1; simp at h1
      | cons y ys ih =>
        intro hcy _
        have hcnt_le : (natEnc cnt).length ≤ (natEnc c).length := natEnc_length_mono (by omega)
        have hcnt1_le : (natEnc (cnt + 1)).length ≤ (natEnc c).length := natEnc_length_mono (by omega)
        have hstT := (hCs ((c, (cnt, acc)), y) trivial).1
        have hstS := (hCs ((c, (cnt, acc)), y) trivial).2.1
        dsimp only at hstT hstS
        have hstEnc : (pairBitEnc stEnc ea ((c, (cnt, acc)), y)).length ≤
            8 * (natEnc c).length + 2 * (listBitEnc ea acc).length + (ea y).length + 16 := by
          simp only [stEnc, pairBitEnc_length]; omega
        have hy_le : 2 * (ea y).length + 2 + (listBitEnc ea ys).length = (listBitEnc ea (y :: ys)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        have hy_acc : (listBitEnc ea (y :: acc)).length + (listBitEnc ea ys).length =
            (listBitEnc ea acc).length + (listBitEnc ea (y :: ys)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]; omega
        have hst_cur : (stEnc (c, (cnt, acc))).length ≤ 4 * (natEnc c).length + (listBitEnc ea acc).length + 4 := by
          simp only [stEnc, pairBitEnc_length]; omega
        simp only [List.cons_append, PrimeCounting.listScanRev, PrimeCounting.listScanTime,
          PrimeCounting.listScanSpace, chunkStepFnFull]
        by_cases hys : ys = []
        · subst hys
          have heq : cnt + 1 = c := by simpa using hcy
          simp only [heq, decide_true, ↓reduceIte, List.nil_append]
          have hout_l : (listBitEnc (listBitEnc ea) [(y :: acc).reverse]).length =
              2 * (listBitEnc ea (y :: acc)).length + 2 := by
            rw [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              listBitEnc_reverse_len]; omega
          have hst0_l : (stEnc (c, (0, []))).length = 2 * (natEnc c).length + 4 := by
            simp [stEnc, pairBitEnc_length, natEnc_length, listBitEnc]
          have hya_l : (listBitEnc ea (y :: acc)).length = (listBitEnc ea acc).length + (listBitEnc ea [y]).length := by
            simp [listBitEnc_length]; omega
          have hnil_l : (listBitEnc ea []).length = 0 := rfl
          rw [hnil_l, add_zero] at hy_le
          refine ⟨trivial, ?_, ?_⟩
          · rw [hout_l, hst0_l]
            simp only [List.length_singleton, mul_one, one_mul]
            nlinarith only [hstT, hstEnc, hst_cur, hy_le, hya_l]
          · rw [hout_l, hst0_l]
            exact max_le (max_le
              (le_trans (by nlinarith only [hstS, hstEnc, hy_le]) (le_max_right _ _))
              (le_trans (by nlinarith only [hst_cur, hy_le, hya_l]) (le_max_right _ _)))
              (le_max_left _ _)
        · have hne : cnt + 1 ≠ c := by
            have : 1 ≤ ys.length := List.length_pos_iff.mpr hys
            simp at hcy; omega
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hr1, hrT, hrS⟩ := ih (cnt + 1) (y :: acc) (by simp at hcy ⊢; omega) (List.length_pos_iff.mpr hys)
          have hst_nxt : (stEnc (c, (cnt + 1, y :: acc))).length ≤
              4 * (natEnc c).length + (listBitEnc ea acc).length + (listBitEnc ea (y :: ys)).length + 4 := by
            simp only [stEnc, pairBitEnc_length]; omega
          have hy_acc_sp : (natEnc c).length + (listBitEnc ea (y :: acc)).length + (listBitEnc ea ys).length + 1 =
              (natEnc c).length + (listBitEnc ea acc).length + (listBitEnc ea (y :: ys)).length + 1 := by omega
          refine ⟨hr1, ?_, ?_⟩
          · rw [hy_acc] at hrT
            have hnil2 : (listBitEnc (listBitEnc ea) []).length = 0 := rfl
            rw [hnil2]
            simp only [List.length_cons]
            nlinarith only [hrT, hstT, hstEnc, hst_cur, hst_nxt, hy_le]
          · rw [hy_acc_sp] at hrS
            have hnil2 : (listBitEnc (listBitEnc ea) []).length = 0 := rfl
            rw [hnil2]
            exact max_le (max_le
              (le_trans (by nlinarith only [hstS, hstEnc, hy_le]) (le_max_right _ _))
              (le_trans (by nlinarith only [hst_cur, hst_nxt, hy_le]) (le_max_right _ _)))
              hrS
    induction r generalizing xs with
    | zero =>
      rw [zero_mul] at hlen; rw [List.length_eq_zero_iff.mp hlen]
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, stEnc,
        pairBitEnc_length, natEnc_length_zero, listBitEnc, List.length_nil]
      exact ⟨trivial, Nat.zero_le _, by nlinarith⟩
    | succ r ih =>
      have hsplit : xs = xs.take c ++ xs.drop c := (List.take_append_drop c xs).symm
      have htk : (xs.take c).length = c := by
        rw [List.length_take, hlen]
        have : c ≤ (r + 1) * c := Nat.le_mul_of_pos_left c (by omega)
        omega
      have hdr : (xs.drop c).length = r * c := by
        rw [List.length_drop, hlen]
        have : (r + 1) * c = r * c + c := by ring
        omega
      obtain ⟨h1, hT, hS⟩ := hOneChunk 0 [] (xs.take c) (xs.drop c) (by omega) (by omega)
      rw [← hsplit] at h1 hT hS
      obtain ⟨ih1, ihT, ihS⟩ := ih (xs.drop c) hdr
      have hxs_len : (listBitEnc ea xs).length =
          (listBitEnc ea (xs.take c)).length + (listBitEnc ea (xs.drop c)).length := by
        conv_lhs => rw [hsplit, listBitEnc_append_len]
      have hlen_split : xs.length = (xs.take c).length + (xs.drop c).length := by
        conv_lhs => rw [hsplit, List.length_append]
      simp only [listBitEnc, List.length_nil, zero_add] at hT hS
      rw [htk] at hT
      refine ⟨h1.trans ih1, ?_, ?_⟩
      · have hdist : ((natEnc c).length + 1) * xs.length + c * (listBitEnc ea xs).length =
            (((natEnc c).length + 1) * (xs.drop c).length + c * (listBitEnc ea (xs.drop c)).length) +
            (((natEnc c).length + 1) * c + c * (listBitEnc ea (xs.take c)).length) := by
          rw [hlen_split, htk, hxs_len]; ring
        rw [hdist]; nlinarith only [hT, ihT]
      · exact le_trans hS (max_le (le_trans ihS (by nlinarith only [hxs_len])) (by nlinarith only [hxs_len]))
  set P := fun p : ℕ × List α => 1 ≤ p.1 ∧ ∃ r, p.2.length = r * p.1
  have hScanTSO : HasTSOOn (fun q : (ℕ × (ℕ × List α)) × List α =>
        q.1.2 = (0, []) ∧ 1 ≤ q.1.1 ∧ ∃ r, q.2.length = r * q.1.1)
      (fun q => ((natEnc q.1.1).length + 1) * (q.2.length + 1) + (q.1.1 + 1) * ((listBitEnc ea q.2).length + 1))
      (fun q => (natEnc q.1.1).length + (listBitEnc ea q.2).length + 1)
      (fun q => (natEnc q.1.1).length + (listBitEnc ea q.2).length + 1)
      (tmListScanStream (tmListChunkStep ea)) := by
    refine ⟨100 * Cs + 600, fun q hq => ?_⟩
    rcases q with ⟨⟨c, z⟩, xs⟩
    dsimp only at hq ⊢
    rcases hq with ⟨hz, hc, r, hr⟩
    subst hz
    obtain ⟨hfin, hT0, hS0⟩ := hChunkScan c r xs hc hr
    have hc0 : c ≠ 0 := by omega
    have hOutEq : (PrimeCounting.listScanRev chunkStepFnFull (c, (0, [])) xs).2.reverse = chunkList c xs := by
      unfold chunkList; simp only [hc0, ↓reduceIte]; congr 1
      exact listScanRev_chunkStepFnFull_snd c 0 [] xs
    have hOutL : (listBitEnc (listBitEnc ea) (PrimeCounting.listScanRev chunkStepFnFull (c, (0, [])) xs).2).length ≤
        4 * (listBitEnc ea xs).length + 2 := by
      rw [← listBitEnc_reverse_len, hOutEq]; exact hChunkLen c xs hc ⟨r, hr⟩
    have hSt0 : (stEnc (c, (0, []))).length = 2 * (natEnc c).length + 4 := by
      simp [stEnc, pairBitEnc_length, natEnc_length, listBitEnc]
    have hT := tmListScanStream_timeOf_le (tmListChunkStep ea) ((c, (0, [])), xs)
    have hS := tmListScanStream_spaceOf_le (tmListChunkStep ea) ((c, (0, [])), xs)
    dsimp only at hT hS
    rw [hfin, hSt0] at hT hS
    have hOutPair : (pairBitEnc stEnc (listBitEnc (listBitEnc ea))
        (PrimeCounting.listScanRev chunkStepFnFull (c, (0, [])) xs)).length ≤
        4 * (natEnc c).length + 4 * (listBitEnc ea xs).length + 12 := by
      have hp := pairBitEnc_length stEnc (listBitEnc (listBitEnc ea)) (PrimeCounting.listScanRev chunkStepFnFull (c, (0, [])) xs)
      rw [hfin, hSt0] at hp; omega
    refine ⟨by nlinarith only [hT, hT0, hc, hOutL], by nlinarith only [hS, hS0, hOutL], by nlinarith only [hOutPair]⟩
  have hInit := hasTSOOn_pair (hasTSOOn_of_hasTSO (P := P) (hasTSO_fst natEnc (listBitEnc ea)))
    (hasTSOOn_pair (hasTSOOn_of_hasTSO (P := P) (hasTSO_const _ natEnc 0))
      (hasTSOOn_of_hasTSO (P := P) (hasTSO_const _ (listBitEnc ea) [])))
  have hScan := hasTSOOn_comp (fun p hp => ⟨rfl, hp⟩)
    (hasTSOOn_pair hInit (hasTSOOn_of_hasTSO (P := P) (hasTSO_snd natEnc (listBitEnc ea)))) hScanTSO
  have hRun := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_comp (fun _ _ => trivial) hScan (hasTSO_snd stEnc (listBitEnc (listBitEnc ea))))
    (hasTSO_tmListReverse (listBitEnc ea))
  have hIs0 : IsLinM (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (listBitEnc ea)) (TM2Spec.const _ natEnc 0)) tmNatEq) := by
    have hc := hasTSOOn_comp (fun _ _ => trivial)
      (hasTSOOn_pair (hasTSO_fst natEnc (listBitEnc ea)) (hasTSO_const _ natEnc 0)) hasTSO_tmNatEq
    refine hasTSOOn_mono 20 (fun _ _ => trivial) ?_ ?_ ?_ hc <;>
    · intro p _; simp only [pairBitEnc_length, natEnc_length_zero]; omega
  have hTrueVac : HasTSOOn (fun p : ℕ × List α => P p ∧ decide (p.1 = 0) = true)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (TM2Spec.const (pairBitEnc natEnc (listBitEnc ea)) (listBitEnc (listBitEnc ea)) []) :=
    ⟨0, fun p ⟨⟨hc, _⟩, h0⟩ => by simp [show p.1 ≠ 0 by omega] at h0⟩
  have hRun' : HasTSOOn (fun p : ℕ × List α => P p ∧ decide (p.1 = 0) = false) _ _ _ _ :=
    ⟨hRun.choose, fun x hx => hRun.choose_spec x hx.1⟩
  have hCond := hasTSOOn_cond (hasTSOOn_of_hasTSO (P := P) hIs0) hTrueVac hRun'
  refine hasTSOOn_congr _ (fun p => by
      rcases p with ⟨c, xs⟩; dsimp only [chunkList]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1
        exact listScanRev_chunkStepFnFull_snd c 0 [] xs)
    (hasTSOOn_mono 200 (fun _ h => h) ?_ ?_ ?_ hCond)
  · intro p ⟨hc, r, hr⟩; dsimp only
    have hp0 : p.1 ≠ 0 := by omega
    have h0 : decide (p.1 = 0) = false := by simp [hp0]
    have hOutEq : (PrimeCounting.listScanRev chunkStepFnFull (p.1, (0, [])) p.2).2.reverse = chunkList p.1 p.2 := by
      unfold chunkList; simp only [hp0, ↓reduceIte]; congr 1
      exact listScanRev_chunkStepFnFull_snd p.1 0 [] p.2
    have hOutL : (listBitEnc (listBitEnc ea) (PrimeCounting.listScanRev chunkStepFnFull (p.1, (0, [])) p.2).2).length ≤
        4 * (listBitEnc ea p.2).length + 2 := by
      rw [← listBitEnc_reverse_len, hOutEq]; exact hChunkLen p.1 p.2 hc ⟨r, hr⟩
    have hSt0 : (stEnc (p.1, (0, []))).length = 2 * (natEnc p.1).length + 4 := by
      simp [stEnc, pairBitEnc_length, natEnc_length, listBitEnc]
    have hfin := (hChunkScan p.1 r p.2 hc hr).1
    simp only [h0, Bool.false_eq_true, ↓reduceIte, pairBitEnc_length, natEnc_length_zero,
      listBitEnc, List.length_nil, hSt0, hfin] at hOutL ⊢
    nlinarith only [hc, hOutL]
  · intro p ⟨hc, r, hr⟩
    have hp0 : p.1 ≠ 0 := by omega
    have h0 : decide (p.1 = 0) = false := by simp [hp0]
    have hOutEq : (PrimeCounting.listScanRev chunkStepFnFull (p.1, (0, [])) p.2).2.reverse = chunkList p.1 p.2 := by
      unfold chunkList; simp only [hp0, ↓reduceIte]; congr 1
      exact listScanRev_chunkStepFnFull_snd p.1 0 [] p.2
    have hOutL : (listBitEnc (listBitEnc ea) (PrimeCounting.listScanRev chunkStepFnFull (p.1, (0, [])) p.2).2).length ≤
        4 * (listBitEnc ea p.2).length + 2 := by
      rw [← listBitEnc_reverse_len, hOutEq]; exact hChunkLen p.1 p.2 hc ⟨r, hr⟩
    have hSt0 : (stEnc (p.1, (0, []))).length = 2 * (natEnc p.1).length + 4 := by
      simp [stEnc, pairBitEnc_length, natEnc_length, listBitEnc]
    have hfin := (hChunkScan p.1 r p.2 hc hr).1
    simp only [h0, Bool.false_eq_true, ↓reduceIte, pairBitEnc_length, natEnc_length_zero,
      listBitEnc, List.length_nil, hSt0, hfin] at hOutL ⊢
    omega
  · intro p ⟨hc, r, hr⟩
    have hp0 : p.1 ≠ 0 := by omega
    have h0 : decide (p.1 = 0) = false := by simp [hp0]
    have hOutEq : (PrimeCounting.listScanRev chunkStepFnFull (p.1, (0, [])) p.2).2.reverse = chunkList p.1 p.2 := by
      unfold chunkList; simp only [hp0, ↓reduceIte]; congr 1
      exact listScanRev_chunkStepFnFull_snd p.1 0 [] p.2
    have hOutL : (listBitEnc (listBitEnc ea) (PrimeCounting.listScanRev chunkStepFnFull (p.1, (0, [])) p.2).2).length ≤
        4 * (listBitEnc ea p.2).length + 2 := by
      rw [← listBitEnc_reverse_len, hOutEq]; exact hChunkLen p.1 p.2 hc ⟨r, hr⟩
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    omega

/-! ### 1.3 Zero-Copy `tmMergeSortNatPair` and `tmFloydTransposeTyped` Wrappers -/

/-- Merge-sort a `List (ℕ × ℕ)` by ascending first component (preserving all pairs & multiplicities),
implemented with ZERO overhead by wrapping `tmMergeSortRec`. -/
def mergeSortNatPair (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeSortRec (xs.map fun p => (p.1, natEnc p.2))).map fun r => (r.1, bitsToNat r.2)

lemma mergeSortNatPair_perm (xs : List (ℕ × ℕ)) : (mergeSortNatPair xs).Perm xs := by
  have hmap : (xs.map fun p => (p.1, natEnc p.2)).map (fun r => (r.1, bitsToNat r.2)) = xs := by
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp [bitsToNat_natEnc, ih]
  unfold mergeSortNatPair
  have h := (mergeSortRec_perm (xs.map fun p => (p.1, natEnc p.2))).map fun r => (r.1, bitsToNat r.2)
  rwa [hmap] at h

lemma mergeSortNatPair_sorted (xs : List (ℕ × ℕ)) :
    (mergeSortNatPair xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold mergeSortNatPair
  exact List.pairwise_map.mpr (mergeSortRec_sorted _)

lemma listBitEnc_nat2Enc_eq_recListEnc (xs : List (ℕ × ℕ)) :
    listBitEnc nat2Enc xs = recListEnc (xs.map fun p => (p.1, natEnc p.2)) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, recListEnc, listBitEnc, nat2Enc, recEnc, pairBitEnc, natEnc, id_eq]
    exact congrArg (_ ++ ·) ih

lemma listBitEnc_nat2Enc_mergeSortNatPair (xs : List (ℕ × ℕ)) :
    listBitEnc nat2Enc (mergeSortNatPair xs) =
      recListEnc (mergeSortRec (xs.map fun p => (p.1, natEnc p.2))) := by
  rw [listBitEnc_nat2Enc_eq_recListEnc]
  congr 1
  unfold mergeSortNatPair
  rw [List.map_map]
  have hmem : ∀ r ∈ mergeSortRec (xs.map fun p => (p.1, natEnc p.2)),
      ((fun p : ℕ × ℕ => (p.1, natEnc p.2)) ∘ (fun r : ℕ × List Bool => (r.1, bitsToNat r.2))) r = r := by
    intro r hr
    have hr' := (mergeSortRec_perm _).subset hr
    rcases List.mem_map.mp hr' with ⟨p, _, rfl⟩
    simp [bitsToNat_natEnc]
  exact (List.map_congr_left hmem).trans (List.map_id _)

/-- Zero-copy `TM2Spec` merge-sorting `List (ℕ × ℕ)` by ascending first component. -/
noncomputable def tmMergeSortNatPair :
    TM2Spec (listBitEnc nat2Enc) (listBitEnc nat2Enc) mergeSortNatPair where
  tm := tmMergeSortRec.tm
  inputAlphabet := tmMergeSortRec.inputAlphabet
  outputAlphabet := tmMergeSortRec.outputAlphabet
  timeOf := fun xs => tmMergeSortRec.timeOf (xs.map fun p => (p.1, natEnc p.2))
  spaceOf := fun xs => tmMergeSortRec.spaceOf (xs.map fun p => (p.1, natEnc p.2))
  runs := fun xs => by
    have h := tmMergeSortRec.runs (xs.map fun p => (p.1, natEnc p.2))
    have hin : recListEnc (xs.map fun p => (p.1, natEnc p.2)) = listBitEnc nat2Enc xs :=
      (listBitEnc_nat2Enc_eq_recListEnc xs).symm
    have hout : recListEnc (mergeSortRec (xs.map fun p => (p.1, natEnc p.2))) =
        listBitEnc nat2Enc (mergeSortNatPair xs) :=
      (listBitEnc_nat2Enc_mergeSortNatPair xs).symm
    change ∃ hi, _ at h ⊢
    simpa only [recListEnc, recEnc] using hin ▸ hout ▸ h

lemma tmMergeSortNatPair_timeOf_le (xs : List (ℕ × ℕ)) :
    tmMergeSortNatPair.timeOf xs ≤
      400 * (Nat.log 2 (xs.length + 1) + 2) *
        ((listBitEnc nat2Enc xs).length +
          xs.length * (maxKeyBitsRec (xs.map fun p => (p.1, natEnc p.2)) + 1) + 1) := by
  have h := tmMergeSortRec_timeOf_le (xs.map fun p => (p.1, natEnc p.2))
  rw [← listBitEnc_nat2Enc_eq_recListEnc, List.length_map] at h
  exact h

lemma tmMergeSortNatPair_spaceOf_le (xs : List (ℕ × ℕ)) :
    tmMergeSortNatPair.spaceOf xs ≤ 12 * (listBitEnc nat2Enc xs).length + 25 := by
  have h := tmMergeSortRec_spaceOf_le (xs.map fun p => (p.1, natEnc p.2))
  rw [← listBitEnc_nat2Enc_eq_recListEnc] at h
  exact h

/-- Typed matrix transpose of a flat `r × c` array `xs : List α` with default `d : α`. -/
def matTransposeD {α : Type} (d : α) (r c : ℕ) (xs : List α) : List α :=
  (List.range c).flatMap fun j => (List.range r).map fun i => xs.getD (i * c + j) d

lemma matTransposeD_length {α : Type} (d : α) (r c : ℕ) (xs : List α) :
    (matTransposeD d r c xs).length = c * r := by
  unfold matTransposeD
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

lemma matTransposeD_getD {α : Type} (d : α) (r c : ℕ) (xs : List α)
    {j i : ℕ} (hj : j < c) (hi : i < r) :
    (matTransposeD d r c xs).getD (j * r + i) d = xs.getD (i * c + j) d := by
  unfold matTransposeD
  have hget : ∀ (n : ℕ) (f : ℕ → ℕ → α) (j' i' : ℕ), j' < n → i' < r →
      (((List.range n).flatMap fun k => (List.range r).map fun i0 => f k i0)).getD (j' * r + i') d =
        f j' i' := by
    intro n f
    induction n with
    | zero => intro _ _ hj'; omega
    | succ n ih =>
      intro j' i' hj' hi'
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hpre_len : ((List.range n).flatMap fun k => (List.range r).map fun i0 => f k i0).length = n * r := by
        rw [List.length_flatMap]
        simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
      by_cases hlt : j' < n
      · have hidx : j' * r + i' < n * r := by
          have : (j' + 1) * r ≤ n * r := Nat.mul_le_mul_right r hlt
          have : (j' + 1) * r = j' * r + r := by ring
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        exact ih j' i' hlt hi'
      · have heq : j' = n := by omega
        subst j'
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        have hsub : n * r + i' - ((List.range n).flatMap fun k => (List.range r).map fun i0 => f k i0).length = i' := by
          omega
        rw [hsub]
        simp [hi']
  exact hget c (fun k i0 => xs.getD (i0 * c + k) d) j i hj hi

lemma matTranspose_map_eq {α : Type} (ea : α → List Bool) (d : α) (r c : ℕ) (xs : List α)
    (hlen : r * c ≤ xs.length) :
    matTranspose r c (xs.map ea) = (matTransposeD d r c xs).map ea := by
  unfold matTranspose matTransposeD
  rw [List.map_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hj' := List.mem_range.mp hj
  have hi' := List.mem_range.mp hi
  have hidx : i * c + j < xs.length := by
    have h1 : (i + 1) * c ≤ r * c := Nat.mul_le_mul_right c hi'
    have h2 : (i + 1) * c = i * c + c := by ring
    omega
  simp [List.getD_eq_getElem?_getD, hidx]

private lemma getD_append_replicate_default {α : Type} (d : α) (xs : List α) (k idx : ℕ) :
    (xs ++ List.replicate k d).getD idx d = xs.getD idx d := by
  by_cases h : idx < xs.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have h1 : (xs ++ List.replicate k d)[idx]? = (List.replicate k d)[idx - xs.length]? :=
      List.getElem?_append_right (by omega)
    have h2 : xs[idx]? = none := List.getElem?_eq_none (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, h2, Option.getD_none]
    by_cases h3 : idx - xs.length < k
    · simp [h3]
    · simp [h3]

private lemma matTransposeD_append_replicate {α : Type} (d : α) (r c k : ℕ) (xs : List α) :
    matTransposeD d r c (xs ++ List.replicate k d) = matTransposeD d r c xs := by
  unfold matTransposeD
  refine List.flatMap_congr fun j _ => List.map_congr_left fun i _ => ?_
  exact getD_append_replicate_default d xs k (i * c + j)

private abbrev TransposeSub (α : Type) := { p : (ℕ × ℕ) × List α // p.1.1 * p.1.2 ≤ p.2.length }

private def transposePadFn {α : Type} (d : α) (p : (ℕ × ℕ) × List α) : (ℕ × ℕ) × List α :=
  (p.1, if decide (p.2.length < p.1.1 * p.1.2) then p.2 ++ List.replicate (p.1.1 * p.1.2 - p.2.length) d else p.2)

private def transposePadSubFn {α : Type} (d : α) (p : (ℕ × ℕ) × List α) : TransposeSub α :=
  ⟨transposePadFn d p, by
    dsimp only [transposePadFn]
    by_cases h : p.2.length < p.1.1 * p.1.2
    · simp [h]; omega
    · simp [h]; omega⟩

private noncomputable def tmTransposePadSub {α : Type} (ea : α → List Bool) (d : α)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc ea))
      (fun q : TransposeSub α => pairBitEnc nat2Enc (listBitEnc ea) q.1) (transposePadSubFn d) :=
  let mRC := TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc ea)) (tmNatMul M)
  let mLen := TM2Spec.comp (TM2Spec.snd nat2Enc (listBitEnc ea)) (tmListLen ea)
  let mNeedPad := TM2Spec.comp (TM2Spec.pair mLen mRC) tmNatLt
  let mPadCnt := TM2Spec.comp (TM2Spec.pair mRC mLen) tmNatSub
  let mPadList := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.snd nat2Enc (listBitEnc ea))
      (TM2Spec.comp (TM2Spec.pair mPadCnt (TM2Spec.const _ ea d)) (tmReplicate ea)))
    (tmListAppend ea)
  let mPaddedRaw : TM2Spec (pairBitEnc nat2Enc (listBitEnc ea)) (pairBitEnc nat2Enc (listBitEnc ea)) (transposePadFn d) :=
    TM2Spec.pair (TM2Spec.fst nat2Enc (listBitEnc ea))
      (TM2Spec.cond mNeedPad mPadList (TM2Spec.snd nat2Enc (listBitEnc ea)))
  { tm := mPaddedRaw.tm
    inputAlphabet := mPaddedRaw.inputAlphabet
    outputAlphabet := mPaddedRaw.outputAlphabet
    timeOf := mPaddedRaw.timeOf
    spaceOf := mPaddedRaw.spaceOf
    runs := fun p => mPaddedRaw.runs p }

private noncomputable def tmFloydWrapSub {α : Type} (ea : α → List Bool) (d : α) :
    TM2Spec (fun q : TransposeSub α => pairBitEnc nat2Enc (listBitEnc ea) q.1) (listBitEnc ea)
      (fun q : TransposeSub α => matTransposeD d q.1.1.1 q.1.1.2 q.1.2) where
  tm := tmFloydTranspose.tm
  inputAlphabet := tmFloydTranspose.inputAlphabet
  outputAlphabet := tmFloydTranspose.outputAlphabet
  timeOf := fun q => tmFloydTranspose.timeOf (q.1.1, q.1.2.map ea)
  spaceOf := fun q => tmFloydTranspose.spaceOf (q.1.1, q.1.2.map ea)
  runs := fun q => by
    have h := tmFloydTranspose.runs (q.1.1, q.1.2.map ea)
    have hin : pairBitEnc (pairBitEnc encodingNatBool.encode encodingNatBool.encode)
        (listBitEnc _root_.id) (q.1.1, q.1.2.map ea) = pairBitEnc nat2Enc (listBitEnc ea) q.1 := by
      dsimp only [nat2Enc, pairBitEnc]
      rw [← listBitEnc_map_id_eq ea q.1.2]
    have hout : listBitEnc _root_.id (matTranspose q.1.1.1 q.1.1.2 (q.1.2.map ea)) =
        listBitEnc ea (matTransposeD d q.1.1.1 q.1.1.2 q.1.2) := by
      rw [matTranspose_map_eq ea d q.1.1.1 q.1.1.2 q.1.2 q.2, ← listBitEnc_map_id_eq ea]
    rwa [hin, hout] at h

/-- Zero-copy `TM2Spec` transposing a typed `r × c` array `xs : List α` (valid for ALL inputs,
doing zero padding whenever `r * c ≤ xs.length`!). -/
noncomputable def tmFloydTransposeTyped {α : Type} (ea : α → List Bool) (d : α)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc ea)) (listBitEnc ea)
      (fun p : (ℕ × ℕ) × List α => matTransposeD d p.1.1 p.1.2 p.2) :=
  tmSpecCongr (TM2Spec.comp (tmTransposePadSub ea d M) (tmFloydWrapSub ea d)) (fun p => by
    dsimp only [transposePadSubFn, transposePadFn]
    by_cases h : p.2.length < p.1.1 * p.1.2
    · simp only [h, decide_true, ↓reduceIte]; exact matTransposeD_append_replicate d _ _ _ _
    · simp [h])

lemma listBitEnc_matTransposeD_eq {α : Type} (ea : α → List Bool) (d : α) (r c : ℕ) (xs : List α)
    (hlen : xs.length = r * c) :
    (listBitEnc ea (matTransposeD d r c xs)).length = (listBitEnc ea xs).length := by
  have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  have hsum_flatMap : ∀ {β : Type} (l : List β) (g : β → List ℕ),
      (l.flatMap g).sum = (l.map fun b => (g b).sum).sum := by
    intro β l g; induction l with
    | nil => simp
    | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hxs_sum : (listBitEnc ea xs).length =
      ∑ idx ∈ Finset.range (r * c), (2 * (ea (xs.getD idx d)).length + 2) := by
    rw [listBitEnc_length]
    have h1 : ∀ (l : List α), (l.map fun a => 2 * (ea a).length + 2).sum =
        ∑ idx ∈ Finset.range l.length, (2 * (ea (l.getD idx d)).length + 2) := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
          List.getD_cons_zero]
        simp only [List.getD_cons_succ]
        rw [← ih, add_comm]
    rw [h1, hlen]
  have hmt_sum : (listBitEnc ea (matTransposeD d r c xs)).length =
      ∑ j ∈ Finset.range c, ∑ i ∈ Finset.range r, (2 * (ea (xs.getD (i * c + j) d)).length + 2) := by
    unfold matTransposeD
    rw [listBitEnc_length, List.map_flatMap, hsum_flatMap, hsum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.map_map]; dsimp only [Function.comp_def]; exact hsum_range r _
  rw [hmt_sum, hxs_sum, Finset.sum_comm]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun idx _ => (idx / c, idx % c)) ?_ ?_ ?_ ?_
  · intro idx hidx
    have hidx' := Finset.mem_range.mp hidx
    have hc : 0 < c := by
      by_contra hc0
      have hc_eq : c = 0 := by omega
      subst hc_eq; simp at hidx'
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')),
      Finset.mem_range.mpr (Nat.mod_lt idx hc)⟩
  · intro a1 _ a2 _ heq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    have hd1 := Nat.div_add_mod a1 c; have hd2 := Nat.div_add_mod a2 c
    rw [h1, h2] at hd1; omega
  · intro ⟨i, j⟩ hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
    have hc : 0 < c := by omega
    have hidx : i * c + j < r * c := by
      have h1 : (i + 1) * c ≤ r * c := Nat.mul_le_mul_right c hi'
      have h2 : (i + 1) * c = i * c + c := by ring
      omega
    refine ⟨i * c + j, Finset.mem_range.mpr hidx, Prod.ext ?_ ?_⟩
    · dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hj', zero_add]
    · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj']
  · intro idx hidx
    have hidx' := Finset.mem_range.mp hidx
    have hc : 0 < c := by
      by_contra hc0
      have hc_eq : c = 0 := by omega
      subst hc_eq; simp at hidx'
    have hdm := Nat.div_add_mod idx c
    dsimp only
    rw [mul_comm (idx / c) c, hdm]

lemma hasTSOOn_tmFloydTransposeTyped {α : Type} (ea : α → List Bool) (d : α)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSOOn (fun p : (ℕ × ℕ) × List α => 1 ≤ p.1.1 ∧ 1 ≤ p.1.2 ∧ p.2.length = p.1.1 * p.1.2)
      (fun p => ((listBitEnc ea p.2).length + p.1.1 * p.1.2 + (natEnc p.1.1).length + (natEnc p.1.2).length + 1) *
          (min (Nat.log 2 p.1.1) (Nat.log 2 p.1.2) + 2) +
        mulTimeBound M ((natEnc p.1.1).length + (natEnc p.1.2).length))
      (fun p => (listBitEnc ea p.2).length + p.1.1 * p.1.2 + (natEnc p.1.1).length + (natEnc p.1.2).length + 1 +
        mulTimeBound M ((natEnc p.1.1).length + (natEnc p.1.2).length) * maxPushCount M.tm)
      (fun p => (listBitEnc ea p.2).length + 1)
      (tmFloydTransposeTyped ea d M) := by
  set P := fun p : (ℕ × ℕ) × List α => 1 ≤ p.1.1 ∧ 1 ≤ p.1.2 ∧ p.2.length = p.1.1 * p.1.2
  have hRC := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_of_hasTSO (P := P) (hasTSO_fst nat2Enc (listBitEnc ea)))
    (hasTSO_tmNatMul M)
  have hL := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_of_hasTSO (P := P) (hasTSO_snd nat2Enc (listBitEnc ea)))
    (hasTSO_tmListLen ea)
  have hNeed := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hL hRC) hasTSO_tmNatLt
  have hTrueBranch : HasTSOOn (fun p : (ℕ × ℕ) × List α => P p ∧ decide (p.2.length < p.1.1 * p.1.2) = true)
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (TM2Spec.comp
        (TM2Spec.pair (TM2Spec.snd nat2Enc (listBitEnc ea))
          (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair
            (TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc ea)) (tmNatMul M))
            (TM2Spec.comp (TM2Spec.snd nat2Enc (listBitEnc ea)) (tmListLen ea))) tmNatSub)
            (TM2Spec.const _ ea d)) (tmReplicate ea)))
        (tmListAppend ea)) :=
    ⟨0, fun p ⟨⟨_, _, hlen⟩, ht⟩ => by simp [hlen] at ht⟩
  have hCond := hasTSOOn_cond hNeed hTrueBranch
    (hasTSOOn_of_hasTSO (hasTSO_snd nat2Enc (listBitEnc ea)))
  have hPaddedRaw0 := hasTSOOn_pair (hasTSOOn_of_hasTSO (P := P) (hasTSO_fst nat2Enc (listBitEnc ea))) hCond
  have hPaddedRaw := hasTSOOn_mono 400 (fun _ h => h)
    (T' := fun p => (listBitEnc ea p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 1 +
      mulTimeBound M ((natEnc p.1.1).length + (natEnc p.1.2).length))
    (S' := fun p => (listBitEnc ea p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 1 +
      mulTimeBound M ((natEnc p.1.1).length + (natEnc p.1.2).length) * maxPushCount M.tm)
    (O' := fun p => (listBitEnc ea p.2).length + (natEnc p.1.1).length + (natEnc p.1.2).length + 1)
    (by
      intro p ⟨_, _, hlen⟩; dsimp only
      have hneedF : decide (p.2.length < p.1.1 * p.1.2) = false := by simp [hlen]
      have hrc_len := natEnc_length_mul_le p.1.1 p.1.2
      have hxs_len_bits : (natEnc p.2.length).length ≤ (listBitEnc ea p.2).length + 1 := by
        have := natEnc_length_le_self p.2.length; have := listBitEnc_length_ge_two_mul_len ea p.2; omega
      simp only [hneedF, Bool.false_eq_true, ↓reduceIte, nat2Enc, pairBitEnc_length]; omega)
    (by
      intro p ⟨_, _, hlen⟩; dsimp only
      have hneedF : decide (p.2.length < p.1.1 * p.1.2) = false := by simp [hlen]
      have hrc_len := natEnc_length_mul_le p.1.1 p.1.2
      have hxs_len_bits : (natEnc p.2.length).length ≤ (listBitEnc ea p.2).length + 1 := by
        have := natEnc_length_le_self p.2.length; have := listBitEnc_length_ge_two_mul_len ea p.2; omega
      simp only [hneedF, Bool.false_eq_true, ↓reduceIte, nat2Enc, pairBitEnc_length]; omega)
    (by
      intro p ⟨_, _, hlen⟩; dsimp only
      have hneedF : decide (p.2.length < p.1.1 * p.1.2) = false := by simp [hlen]
      simp only [hneedF, Bool.false_eq_true, ↓reduceIte, nat2Enc, pairBitEnc_length]; omega)
    hPaddedRaw0
  rcases hPaddedRaw with ⟨Cp, hCp⟩
  refine ⟨10 * Cp + 1000000, fun p hp => ?_⟩
  dsimp only
  rcases p with ⟨⟨r, c⟩, xs⟩
  rcases hp with ⟨hr, hc, hlen⟩
  have hneedF : decide (xs.length < r * c) = false := by simp [hlen]
  rcases hCp ((r, c), xs) ⟨hr, hc, hlen⟩ with ⟨hpt, hps, _⟩
  dsimp only at hpt hps
  have hFT_t := tmFloydTranspose_timeOf_le hr hc (xs.map ea)
  have hFT_s := tmFloydTranspose_spaceOf_le hr hc (xs.map ea)
  rw [← listBitEnc_map_id_eq ea xs] at hFT_t hFT_s
  have hout_l := listBitEnc_matTransposeD_eq ea d r c xs hlen
  have hin_l : (pairBitEnc nat2Enc (listBitEnc ea) ((r, c), xs)).length =
      4 * (natEnc r).length + 2 * (natEnc c).length + (listBitEnc ea xs).length + 6 := by
    simp only [nat2Enc, pairBitEnc_length]; omega
  set lg := min (Nat.log 2 r) (Nat.log 2 c) + 2 with hlg_def
  have hlg2 : 2 ≤ lg := by omega
  dsimp only [tmFloydTransposeTyped, tmSpecCongr]
  rw [tm2Spec_comp_timeOf]
  have hcs := tm2Spec_comp_spaceOf_le (tmTransposePadSub ea d M) (tmFloydWrapSub ea d) ((r, c), xs)
  dsimp only [tmTransposePadSub, tmFloydWrapSub, transposePadSubFn, transposePadFn] at hcs ⊢
  simp only [hneedF, Bool.false_eq_true, ↓reduceIte] at hcs ⊢
  dsimp only at hcs hFT_s ⊢
  rw [hin_l, hout_l] at hcs ⊢
  refine ⟨?_, ?_, by nlinarith only [hout_l]⟩
  · have hmul_lg : (listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1 ≤
        ((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1) * lg :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hCp_t : Cp * ((listBitEnc ea xs).length + (natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length)) ≤
        Cp * (((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1) * lg +
          mulTimeBound M ((natEnc r).length + (natEnc c).length)) :=
      Nat.mul_le_mul_left Cp (by omega)
    have hFT_t' : tmFloydTranspose.timeOf ((r, c), xs.map ea) ≤
        200000 * (((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1) * lg) := by
      have h1 : (listBitEnc ea xs).length + r * c + 1 ≤
          (listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1 := by omega
      have h2 := Nat.mul_le_mul_right lg h1
      nlinarith only [hFT_t, h2]
    have hdist : (10 * Cp + 1000000) *
        (((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1) * lg +
          mulTimeBound M ((natEnc r).length + (natEnc c).length)) =
        10 * (Cp * (((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1) * lg +
          mulTimeBound M ((natEnc r).length + (natEnc c).length))) +
        1000000 * (((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1) * lg +
          mulTimeBound M ((natEnc r).length + (natEnc c).length)) := by ring
    rw [hdist]
    omega
  · have hCp_s : Cp * ((listBitEnc ea xs).length + (natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length) * maxPushCount M.tm) ≤
        Cp * ((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length) * maxPushCount M.tm) :=
      Nat.mul_le_mul_left Cp (by omega)
    have hdist : (10 * Cp + 1000000) *
        ((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length) * maxPushCount M.tm) =
        10 * (Cp * ((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length) * maxPushCount M.tm)) +
        1000000 * ((listBitEnc ea xs).length + r * c + (natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length) * maxPushCount M.tm) := by ring
    rw [hdist]
    omega

/-! ### 1.4 Fast $O(|xs| \log(r+2))$-Time Binary-Split Chunker (`tmListChunkFast`) -/

/-- Exact `r`-way chunking of a flat list `xs` of length `r * c` into `r` chunks of length `c`. -/
def chunkExact {α : Type} (r c : ℕ) (xs : List α) : List (List α) :=
  (List.range r).map fun i => (xs.drop (i * c)).take c

lemma chunkExact_length {α : Type} (r c : ℕ) (xs : List α) :
    (chunkExact r c xs).length = r := by
  simp [chunkExact]

lemma chunkExact_getD {α : Type} (r c : ℕ) (xs : List α) {i : ℕ} (hi : i < r) :
    (chunkExact r c xs).getD i [] = (xs.drop (i * c)).take c := by
  simp [chunkExact, List.getD_eq_getElem?_getD, hi]

lemma listBitEnc_chunkExact_le {α : Type} (ea : α → List Bool) (r c : ℕ) (xs : List α)
    (hlen : xs.length = r * c) :
    (listBitEnc (listBitEnc ea) (chunkExact r c xs)).length ≤
      2 * (listBitEnc ea xs).length + 2 * r := by
  unfold chunkExact
  induction r generalizing xs with
  | zero => simp [listBitEnc]
  | succ r ih =>
    have hsplit : xs = xs.take c ++ xs.drop c := (List.take_append_drop c xs).symm
    have hhdr : (xs.drop c).length = r * c := by
      rw [List.length_drop, hlen]
      have : (r + 1) * c = r * c + c := by ring
      omega
    have hrec := ih (xs.drop c) hhdr
    have hxs_len : (listBitEnc ea xs).length =
        (listBitEnc ea (xs.take c)).length + (listBitEnc ea (xs.drop c)).length := by
      conv_lhs => rw [hsplit, listBitEnc_append_len]
    rw [list_range_succ']
    simp only [List.map_cons, zero_mul, List.drop_zero, List.map_map, Function.comp_def]
    have heq : (List.range r).map (fun x => (xs.drop ((x + 1) * c)).take c) =
        (List.range r).map (fun x => ((xs.drop c).drop (x * c)).take c) := by
      refine List.map_congr_left fun i _ => ?_
      rw [List.drop_drop, show c + i * c = (i + 1) * c by ring]
    rw [heq]
    have hcons : (listBitEnc (listBitEnc ea)
        (xs.take c :: (List.range r).map (fun x => ((xs.drop c).drop (x * c)).take c))).length =
        2 * (listBitEnc ea (xs.take c)).length + 2 +
        (listBitEnc (listBitEnc ea) ((List.range r).map (fun x => ((xs.drop c).drop (x * c)).take c))).length := by
      simp only [listBitEnc_length, List.map_cons, List.sum_cons]
    rw [hcons]; omega

lemma hasTSO_tmNatBitLen : IsLinM tmNatBitLen := by
  refine ⟨20, fun n _ => ?_⟩
  dsimp only
  have ht := tmNatBitLen_timeOf_le n
  have hs := tmNatBitLen_spaceOf_le n
  have hl : (natEnc (natEnc n).length).length ≤ (natEnc n).length := natEnc_length_le_self _
  omega

/-- One binary-split scan step: splits `(cnt, seg)` with `cnt > 1` into `(cnt - cnt/2, right)` and
`(cnt/2, left)` (in reverse emission order so reversing the scan output restores left-to-right order). -/
private def splitChunkItem {α : Type} (q : ℕ × (ℕ × List α)) : List (ℕ × List α) × ℕ :=
  let c := q.1; let cnt := q.2.1; let seg := q.2.2
  if decide (1 < cnt) then
    let h := cnt / 2
    let rem := cnt - h
    let mid := h * c
    let remLen := rem * c
    ([(rem, (seg.drop mid).take remLen), (h, (seg.drop 0).take mid)], c)
  else
    ([(cnt, seg)], c)

private def splitChunkPass {α : Type} (c : ℕ) (chunks : List (ℕ × List α)) : List (ℕ × List α) :=
  (PrimeCounting.listScanRev splitChunkItem c chunks).2.reverse

private lemma splitChunkPass_eq_flatMap {α : Type} (c : ℕ) (chunks : List (ℕ × List α)) :
    splitChunkPass c chunks = chunks.flatMap fun p =>
      if 1 < p.1 then
        let h := p.1 / 2
        [(h, (p.2.drop 0).take (h * c)), (p.1 - h, (p.2.drop (h * c)).take ((p.1 - h) * c))]
      else [p] := by
  unfold splitChunkPass
  have hgen : ∀ ys : List (ℕ × List α),
      (PrimeCounting.listScanRev splitChunkItem c ys).1 = c ∧
      (PrimeCounting.listScanRev splitChunkItem c ys).2.reverse =
        ys.flatMap fun p =>
          if 1 < p.1 then
            let h := p.1 / 2
            [(h, (p.2.drop 0).take (h * c)), (p.1 - h, (p.2.drop (h * c)).take ((p.1 - h) * c))]
          else [p] := by
    intro ys; induction ys with
    | nil => simp [PrimeCounting.listScanRev]
    | cons p rest ih =>
      rcases p with ⟨cnt, seg⟩
      simp only [PrimeCounting.listScanRev, splitChunkItem, List.flatMap_cons]
      by_cases h1 : 1 < cnt
      · refine ⟨by simp [h1, ih.1], ?_⟩
        simp only [h1, decide_true, ↓reduceIte, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.cons_append, ih.2]
      · refine ⟨by simp [h1, ih.1], ?_⟩
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.reverse_append,
          List.reverse_singleton, List.singleton_append, ih.2]
  exact (hgen chunks).2

private lemma splitChunkPass_iter_eq {α : Type} (c : ℕ) :
    ∀ (d r : ℕ) (xs : List α), 1 ≤ r → r ≤ 2 ^ d → xs.length = r * c →
      (List.replicate d ()).foldl (fun acc _ => splitChunkPass c acc) [(r, xs)] =
        (List.range r).map fun i => (1, (xs.drop (i * c)).take c) := by
  intro d
  induction d with
  | zero =>
    intro r xs hr1 hrle hlen
    have hr : r = 1 := by simp at hrle; omega
    subst hr
    simp only [List.replicate_zero, List.foldl_nil, List.range_one, List.map_cons, List.map_nil,
      zero_mul, List.drop_zero, one_mul] at hlen ⊢
    rw [← hlen, List.take_length]
  | succ d ih =>
    intro r xs hr1 hrle hlen
    rw [List.replicate_succ, List.foldl_cons, splitChunkPass_eq_flatMap]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hfold_app : ∀ (n : ℕ) (l1 l2 : List (ℕ × List α)),
        (List.replicate n ()).foldl (fun acc _ => splitChunkPass c acc) (l1 ++ l2) =
        (List.replicate n ()).foldl (fun acc _ => splitChunkPass c acc) l1 ++
        (List.replicate n ()).foldl (fun acc _ => splitChunkPass c acc) l2 := by
      intro n; induction n with
      | zero => intro _ _; simp
      | succ n ihn =>
        intro l1 l2
        simp only [List.replicate_succ, List.foldl_cons]
        have hpass : splitChunkPass c (l1 ++ l2) = splitChunkPass c l1 ++ splitChunkPass c l2 := by
          simp only [splitChunkPass_eq_flatMap, List.flatMap_append]
        rw [hpass]; exact ihn _ _
    by_cases hgt : 1 < r
    · simp only [hgt, ↓reduceIte, List.drop_zero]
      set h := r / 2
      have hh1 : 1 ≤ h := by omega
      have hrem1 : 1 ≤ r - h := by omega
      have hhle : h ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      have hremle : r - h ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      have hmid_le : h * c ≤ r * c := Nat.mul_le_mul_right c (by omega)
      have hrem_eq : h * c + (r - h) * c = r * c := by
        have : h + (r - h) = r := by omega
        calc h * c + (r - h) * c = (h + (r - h)) * c := by ring
          _ = r * c := by rw [this]
      have hLlen : (xs.take (h * c)).length = h * c := by rw [List.length_take, hlen]; omega
      have hRlen : ((xs.drop (h * c)).take ((r - h) * c)).length = (r - h) * c := by
        rw [List.length_take, List.length_drop, hlen]; omega
      have hpair : [(h, xs.take (h * c)), (r - h, (xs.drop (h * c)).take ((r - h) * c))] =
          [(h, xs.take (h * c))] ++ [(r - h, (xs.drop (h * c)).take ((r - h) * c))] := rfl
      rw [hpair, hfold_app, ih h _ hh1 hhle hLlen, ih (r - h) _ hrem1 hremle hRlen]
      have hrange_split : List.range r = List.range h ++ (List.range (r - h)).map (fun j => h + j) := by
        have : r = h + (r - h) := by omega
        conv_lhs => rw [this, List.range_add]
      rw [hrange_split, List.map_append, List.map_map]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have hi' := List.mem_range.mp hi
        have hic : (i + 1) * c ≤ h * c := Nat.mul_le_mul_right c hi'
        have hic2 : (i + 1) * c = i * c + c := by ring
        congr 1
        rw [List.drop_take, List.take_take]
        have : min c (h * c - i * c) = c := by omega
        rw [this]
      · refine List.map_congr_left fun j hj => ?_
        have hj' := List.mem_range.mp hj
        have hjc : (j + 1) * c ≤ (r - h) * c := Nat.mul_le_mul_right c hj'
        have hjc2 : (j + 1) * c = j * c + c := by ring
        congr 1
        dsimp only [Function.comp_def]
        rw [List.drop_take, List.take_take, List.drop_drop]
        have hmin : min c ((r - h) * c - j * c) = c := by omega
        have hadd : h * c + j * c = (h + j) * c := by ring
        rw [hmin, hadd]
    · have hr : r = 1 := by omega
      subst hr
      simp only [lt_self_iff_false, ↓reduceIte]
      exact ih 1 xs le_rfl (Nat.one_le_pow d 2 (by decide)) hlen

private noncomputable def tmSplitChunkItem {α : Type} (ea : α → List Bool)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea)))
      (pairBitEnc (listBitEnc (pairBitEnc natEnc (listBitEnc ea))) natEnc)
      splitChunkItem :=
  let itemEnc := pairBitEnc natEnc (listBitEnc ea)
  let inEnc := pairBitEnc natEnc itemEnc
  let mC := TM2Spec.fst natEnc itemEnc
  let mItem := TM2Spec.snd natEnc itemEnc
  let mCnt := TM2Spec.comp mItem (TM2Spec.fst natEnc (listBitEnc ea))
  let mSeg := TM2Spec.comp mItem (TM2Spec.snd natEnc (listBitEnc ea))
  let mGt := TM2Spec.comp (TM2Spec.pair (TM2Spec.const inEnc natEnc 1) mCnt) tmNatLt
  let mH := TM2Spec.comp (TM2Spec.pair (TM2Spec.const inEnc natEnc 1) mCnt) tmNatShiftR
  let mRem := TM2Spec.comp (TM2Spec.pair mCnt mH) tmNatSub
  let mMid := TM2Spec.comp (TM2Spec.pair mH mC) (tmNatMul M)
  let mRemLen := TM2Spec.comp (TM2Spec.pair mRem mC) (tmNatMul M)
  let mLeft := TM2Spec.comp (TM2Spec.pair (TM2Spec.const inEnc natEnc 0) (TM2Spec.pair mMid mSeg)) (tmListSlice ea)
  let mRight := TM2Spec.comp (TM2Spec.pair mMid (TM2Spec.pair mRemLen mSeg)) (tmListSlice ea)
  let mPairL := TM2Spec.pair mH mLeft
  let mPairR := TM2Spec.pair mRem mRight
  let mList2 := TM2Spec.comp
    (TM2Spec.pair mPairR
      (TM2Spec.comp (TM2Spec.pair mPairL (TM2Spec.const inEnc (listBitEnc itemEnc) [])) (tmListCons itemEnc)))
    (tmListCons itemEnc)
  let mList1 := TM2Spec.comp (TM2Spec.pair mItem (TM2Spec.const inEnc (listBitEnc itemEnc) [])) (tmListCons itemEnc)
  tmSpecCongr (TM2Spec.pair (TM2Spec.cond mGt mList2 mList1) mC) (fun q => by
    dsimp only [splitChunkItem]
    by_cases h : 1 < q.2.1 <;> simp [h])

private lemma listBitEnc_drop_le {α : Type} (ea : α → List Bool) (m : ℕ) (ys : List α) :
    (listBitEnc ea (ys.drop m)).length ≤ (listBitEnc ea ys).length := by
  induction m generalizing ys with
  | zero => simp
  | succ m ih =>
    cases ys with
    | nil => simp
    | cons y rest =>
      simp only [List.drop_succ_cons]
      have h1 := ih rest
      have h2 : (listBitEnc ea (y :: rest)).length = 2 * (ea y).length + 2 + (listBitEnc ea rest).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      omega

private lemma listBitEnc_take_le {α : Type} (ea : α → List Bool) (m : ℕ) (ys : List α) :
    (listBitEnc ea (ys.take m)).length ≤ (listBitEnc ea ys).length := by
  induction m generalizing ys with
  | zero => simp [listBitEnc]
  | succ m ih =>
    cases ys with
    | nil => simp
    | cons y rest =>
      simp only [List.take_succ_cons]
      have h1 := ih rest
      have h2 : (listBitEnc ea (y :: rest.take m)).length =
          2 * (ea y).length + 2 + (listBitEnc ea (rest.take m)).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      have h3 : (listBitEnc ea (y :: rest)).length =
          2 * (ea y).length + 2 + (listBitEnc ea rest).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      omega

private lemma hasTSOOn_tmSplitChunkItem {α : Type} (ea : α → List Bool)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSOOn (fun q : ℕ × (ℕ × List α) => q.2.2.length = q.2.1 * q.1)
      (fun q => (listBitEnc ea q.2.2).length + (natEnc q.1).length + (natEnc q.2.1).length + 1 +
        mulTimeBound M ((natEnc q.2.1).length + (natEnc q.1).length))
      (fun q => (listBitEnc ea q.2.2).length + (natEnc q.1).length + (natEnc q.2.1).length + 1 +
        mulTimeBound M ((natEnc q.2.1).length + (natEnc q.1).length) * maxPushCount M.tm)
      (fun q => (listBitEnc ea q.2.2).length + (natEnc q.1).length + (natEnc q.2.1).length + 1)
      (tmSplitChunkItem ea M) := by
  set itemEnc := pairBitEnc natEnc (listBitEnc ea)
  set inEnc := pairBitEnc natEnc itemEnc
  set P := fun q : ℕ × (ℕ × List α) => q.2.2.length = q.2.1 * q.1
  have hC := hasTSOOn_of_hasTSO (P := P) (hasTSO_fst natEnc itemEnc)
  have hItem := hasTSOOn_of_hasTSO (P := P) (hasTSO_snd natEnc itemEnc)
  have hCnt := hasTSOOn_comp (fun _ _ => trivial) hItem (hasTSO_fst natEnc (listBitEnc ea))
  have hSeg := hasTSOOn_comp (fun _ _ => trivial) hItem (hasTSO_snd natEnc (listBitEnc ea))
  have hGt := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair (hasTSOOn_of_hasTSO (hasTSO_const inEnc natEnc 1)) hCnt) hasTSO_tmNatLt
  have hH := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair (hasTSOOn_of_hasTSO (hasTSO_const inEnc natEnc 1)) hCnt) hasTSO_tmNatShiftR
  have hRem := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hCnt hH) hasTSO_tmNatSub
  have hMid := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hH hC) (hasTSO_tmNatMul M)
  have hRemLen := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hRem hC) (hasTSO_tmNatMul M)
  have hSlice : HasTSO (fun p : ℕ × (ℕ × List α) =>
        p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length + 1)
      (fun p => p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length + 1)
      (fun p => (listBitEnc ea p.2.2).length + 1) (tmListSlice ea) := by
    refine ⟨100, fun p _ => ?_⟩
    dsimp only
    have ht := tmListSlice_timeOf_le ea p
    have hs := tmListSlice_spaceOf_le ea p
    have ho := le_trans (listBitEnc_take_le ea p.2.1 _) (listBitEnc_drop_le ea p.1 p.2.2)
    exact ⟨by omega, by omega, by omega⟩
  have hLeft := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair (hasTSOOn_of_hasTSO (hasTSO_const inEnc natEnc 0)) (hasTSOOn_pair hMid hSeg)) hSlice
  have hRight := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hMid (hasTSOOn_pair hRemLen hSeg)) hSlice
  have hList2 := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair (hasTSOOn_pair hRem hRight)
      (hasTSOOn_comp (fun _ _ => trivial)
        (hasTSOOn_pair (hasTSOOn_pair hH hLeft) (hasTSOOn_of_hasTSO (hasTSO_const inEnc (listBitEnc itemEnc) [])))
        (hasTSO_tmListCons itemEnc)))
    (hasTSO_tmListCons itemEnc)
  have hList1 := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hItem (hasTSOOn_of_hasTSO (hasTSO_const inEnc (listBitEnc itemEnc) [])))
    (hasTSO_tmListCons itemEnc)
  have hL2' : HasTSOOn (fun q => P q ∧ decide (1 < q.2.1) = true) _ _ _ _ :=
    ⟨hList2.choose, fun q hq => hList2.choose_spec q hq.1⟩
  have hL1' : HasTSOOn (fun q => P q ∧ decide (1 < q.2.1) = false) _ _ _ _ :=
    ⟨hList1.choose, fun q hq => hList1.choose_spec q hq.1⟩
  have hCond := hasTSOOn_cond hGt hL2' hL1'
  have hAll := hasTSOOn_pair hCond hC
  unfold tmSplitChunkItem
  refine hasTSOOn_congr _ (fun q => by
      dsimp only [splitChunkItem]; by_cases h : 1 < q.2.1 <;> simp [h])
    (hasTSOOn_mono 2000 (fun _ h => h) ?_ ?_ ?_ hAll) <;>
  · intro q hq; dsimp only
    have hq' : q.2.2.length = q.2.1 * q.1 := hq
    have h1 : (natEnc 1).length = 1 := by simp [natEnc_length]
    have h0 : (natEnc 0).length = 0 := by simp [natEnc_length]
    have hnil : (listBitEnc (pairBitEnc natEnc (listBitEnc ea)) []).length = 0 := rfl
    have hdiv_le : q.2.1 / 2 ^ 1 ≤ q.2.1 := Nat.div_le_self _ _
    have hrem_le : q.2.1 - q.2.1 / 2 ^ 1 ≤ q.2.1 := Nat.sub_le _ _
    have hh_len : (natEnc (q.2.1 / 2 ^ 1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono hdiv_le
    have hrem_len : (natEnc (q.2.1 - q.2.1 / 2 ^ 1)).length ≤ (natEnc q.2.1).length := natEnc_length_mono hrem_le
    have hmid_le : (q.2.1 / 2 ^ 1) * q.1 ≤ q.2.2.length := by rw [hq']; exact Nat.mul_le_mul_right q.1 hdiv_le
    have hremlen_le : (q.2.1 - q.2.1 / 2 ^ 1) * q.1 ≤ q.2.2.length := by rw [hq']; exact Nat.mul_le_mul_right q.1 hrem_le
    have hseg_len_le : 2 * q.2.2.length ≤ (listBitEnc ea q.2.2).length := listBitEnc_length_ge_two_mul_len ea q.2.2
    have hmid_bits : (natEnc ((q.2.1 / 2 ^ 1) * q.1)).length ≤ (natEnc q.2.1).length + (natEnc q.1).length :=
      le_trans (natEnc_length_mul_le _ _) (by omega)
    have hremlen_bits : (natEnc ((q.2.1 - q.2.1 / 2 ^ 1) * q.1)).length ≤ (natEnc q.2.1).length + (natEnc q.1).length :=
      le_trans (natEnc_length_mul_le _ _) (by omega)
    have htm1 : mulTimeBound M ((natEnc (q.2.1 / 2 ^ 1)).length + (natEnc q.1).length) ≤
        mulTimeBound M ((natEnc q.2.1).length + (natEnc q.1).length) := mulTimeBound_mono M (by omega)
    have htm2 : mulTimeBound M ((natEnc (q.2.1 - q.2.1 / 2 ^ 1)).length + (natEnc q.1).length) ≤
        mulTimeBound M ((natEnc q.2.1).length + (natEnc q.1).length) := mulTimeBound_mono M (by omega)
    have hsm1 : mulTimeBound M ((natEnc (q.2.1 / 2 ^ 1)).length + (natEnc q.1).length) * maxPushCount M.tm ≤
        mulTimeBound M ((natEnc q.2.1).length + (natEnc q.1).length) * maxPushCount M.tm :=
      Nat.mul_le_mul_right _ htm1
    have hsm2 : mulTimeBound M ((natEnc (q.2.1 - q.2.1 / 2 ^ 1)).length + (natEnc q.1).length) * maxPushCount M.tm ≤
        mulTimeBound M ((natEnc q.2.1).length + (natEnc q.1).length) * maxPushCount M.tm :=
      Nat.mul_le_mul_right _ htm2
    have hL_le : (listBitEnc ea ((q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))).length ≤ (listBitEnc ea q.2.2).length :=
      le_trans (listBitEnc_take_le ea _ _) (listBitEnc_drop_le ea _ _)
    have hR_le : (listBitEnc ea ((q.2.2.drop ((q.2.1 / 2 ^ 1) * q.1)).take ((q.2.1 - q.2.1 / 2 ^ 1) * q.1))).length ≤
        (listBitEnc ea q.2.2).length :=
      le_trans (listBitEnc_take_le ea _ _) (listBitEnc_drop_le ea _ _)
    have hlist2_le : (listBitEnc itemEnc
        [(q.2.1 - q.2.1 / 2 ^ 1, (q.2.2.drop ((q.2.1 / 2 ^ 1) * q.1)).take ((q.2.1 - q.2.1 / 2 ^ 1) * q.1)),
         (q.2.1 / 2 ^ 1, (q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))]).length ≤
        4 * (listBitEnc ea q.2.2).length + 8 * (natEnc q.2.1).length + 16 := by
      have h1_c : (listBitEnc itemEnc
          [(q.2.1 - q.2.1 / 2 ^ 1, (q.2.2.drop ((q.2.1 / 2 ^ 1) * q.1)).take ((q.2.1 - q.2.1 / 2 ^ 1) * q.1)),
           (q.2.1 / 2 ^ 1, (q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))]).length =
          2 * (itemEnc (q.2.1 - q.2.1 / 2 ^ 1, (q.2.2.drop ((q.2.1 / 2 ^ 1) * q.1)).take ((q.2.1 - q.2.1 / 2 ^ 1) * q.1))).length + 2 +
          (2 * (itemEnc (q.2.1 / 2 ^ 1, (q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))).length + 2) := by
        simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1_c]; simp only [itemEnc, pairBitEnc_length]; omega
    have hlist1_le : (listBitEnc itemEnc [q.2]).length ≤ 2 * (listBitEnc ea q.2.2).length + 4 * (natEnc q.2.1).length + 8 := by
      have h1_c : (listBitEnc itemEnc [q.2]).length = 2 * (itemEnc q.2).length + 2 := by
        simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1_c]; simp only [itemEnc, pairBitEnc_length]; omega
    have hsing_le : (listBitEnc itemEnc
        [(q.2.1 / 2 ^ 1, (q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))]).length ≤
        2 * (listBitEnc ea q.2.2).length + 4 * (natEnc q.2.1).length + 8 := by
      have h1_c : (listBitEnc itemEnc [(q.2.1 / 2 ^ 1, (q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))]).length =
          2 * (itemEnc (q.2.1 / 2 ^ 1, (q.2.2.drop 0).take ((q.2.1 / 2 ^ 1) * q.1))).length + 2 := by
        simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1_c]; simp only [itemEnc, pairBitEnc_length]; omega
    dsimp only [inEnc, itemEnc] at hlist2_le hlist1_le hsing_le ⊢
    cases decide (1 < q.2.1) <;>
      simp only [pairBitEnc_length, Bool.false_eq_true, ↓reduceIte,
        h1, h0, hnil] at hlist2_le hlist1_le hsing_le ⊢ <;>
      omega

attribute [irreducible] tmSplitChunkItem

private noncomputable def tmSplitChunkPass {α : Type} (ea : α → List Bool)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc (pairBitEnc natEnc (listBitEnc (pairBitEnc natEnc (listBitEnc ea)))) unitEnc)
      (pairBitEnc natEnc (listBitEnc (pairBitEnc natEnc (listBitEnc ea))))
      (fun q : (ℕ × List (ℕ × List α)) × Unit => (q.1.1, splitChunkPass q.1.1 q.1.2)) :=
  let itemEnc := pairBitEnc natEnc (listBitEnc ea)
  let mSt := TM2Spec.fst (pairBitEnc natEnc (listBitEnc itemEnc)) unitEnc
  let mScan := TM2Spec.comp mSt (tmListScanStream (tmSplitChunkItem ea M))
  let mC := TM2Spec.comp mSt (TM2Spec.fst natEnc (listBitEnc itemEnc))
  let mRev := TM2Spec.comp (TM2Spec.comp mScan (TM2Spec.snd natEnc (listBitEnc itemEnc))) (tmListReverse itemEnc)
  tmSpecCongr (TM2Spec.pair mC mRev) (fun _ => rfl)

/-- Exact pure function computed by `tmListChunkFast` (equals `chunkExact r c xs` whenever
`xs.length = r * c`). -/
def chunkExactFast {α : Type} (r c : ℕ) (xs : List α) : List (List α) :=
  if r = 0 then []
  else ((List.replicate (natEnc r).length ()).foldl (fun acc _ => splitChunkPass c acc) [(r, xs)]).map Prod.snd

lemma chunkExactFast_eq_chunkExact {α : Type} {r c : ℕ} (xs : List α) (hlen : xs.length = r * c) :
    chunkExactFast r c xs = chunkExact r c xs := by
  unfold chunkExactFast chunkExact
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [hr, ↓reduceIte]
    have hle : r ≤ 2 ^ (natEnc r).length := by
      rw [natEnc_length]; exact le_of_lt (Nat.size_le.mp le_rfl)
    rw [splitChunkPass_iter_eq c (natEnc r).length r xs (by omega) hle hlen, List.map_map]
    rfl

/-- Fast binary-split chunker on `TM2Spec`: splits `xs` of length `r * c` into `chunkExact r c xs`
in `O((|r| + 1) * (|xs| + r * (|r| + |c| + T_mul(|r| + |c|))))` time and
`O(|xs| + r * (|r| + |c|) + S_mul(|r| + |c|))` space! -/
noncomputable def tmListChunkFast {α : Type} (ea : α → List Bool)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc ea)) (listBitEnc (listBitEnc ea))
      (fun p : (ℕ × ℕ) × List α => chunkExactFast p.1.1 p.1.2 p.2) :=
  let itemEnc := pairBitEnc natEnc (listBitEnc ea)
  let inEnc := pairBitEnc nat2Enc (listBitEnc ea)
  let mRC := TM2Spec.fst nat2Enc (listBitEnc ea)
  let mR := TM2Spec.comp mRC (TM2Spec.fst natEnc natEnc)
  let mC := TM2Spec.comp mRC (TM2Spec.snd natEnc natEnc)
  let mXs := TM2Spec.snd nat2Enc (listBitEnc ea)
  let mIs0 := TM2Spec.comp (TM2Spec.pair mR (TM2Spec.const inEnc natEnc 0)) tmNatEq
  let mUnits := TM2Spec.comp (TM2Spec.comp mR tmNatBitLen) tmNatToUnits
  let mInitList := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.pair mR mXs) (TM2Spec.const inEnc (listBitEnc itemEnc) []))
    (tmListCons itemEnc)
  let mInitSt := TM2Spec.pair mC mInitList
  let mFold := TM2Spec.comp (TM2Spec.pair mInitSt mUnits)
    (tmListFoldl (pairBitEnc natEnc (listBitEnc itemEnc)) unitEnc _ (tmSplitChunkPass ea M))
  let mChunks := TM2Spec.comp (TM2Spec.comp mFold (TM2Spec.snd natEnc (listBitEnc itemEnc)))
    (tmListMap itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea)))
  tmSpecCongr (TM2Spec.cond mIs0 (TM2Spec.const inEnc (listBitEnc (listBitEnc ea)) []) mChunks)
    (fun p => by
      rcases p with ⟨⟨r, c⟩, xs⟩
      dsimp only [chunkExactFast]
      by_cases hr : r = 0
      · subst hr; simp
      · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hfold_eq : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
            (List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st =
            (st.1, (List.replicate n ()).foldl (fun acc _ => splitChunkPass st.1 acc) st.2) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
        rw [hfold_eq])

private lemma splitChunkPass_inv {α : Type} (ea : α → List Bool) (c r Lxs : ℕ)
    (chunks : List (ℕ × List α))
    (h1 : ∀ p ∈ chunks, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2.length = p.1 * c)
    (h2 : (chunks.map Prod.fst).sum = r)
    (h3 : (chunks.map fun p => (listBitEnc ea p.2).length).sum ≤ Lxs) :
    let chunks' := splitChunkPass c chunks
    (∀ p ∈ chunks', 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2.length = p.1 * c) ∧
    (chunks'.map Prod.fst).sum = r ∧
    (chunks'.map fun p => (listBitEnc ea p.2).length).sum ≤ Lxs := by
  dsimp only
  rw [splitChunkPass_eq_flatMap]
  have hseg_sum : ∀ (seg : List α) (m len : ℕ), m + len = seg.length →
      (listBitEnc ea ((seg.drop 0).take m)).length + (listBitEnc ea ((seg.drop m).take len)).length =
        (listBitEnc ea seg).length := by
    intro seg m len hml
    have hsplit : seg = seg.take m ++ seg.drop m := (List.take_append_drop m seg).symm
    have hdr : (seg.drop m).length = len := by rw [List.length_drop]; omega
    simp only [List.drop_zero]
    rw [← hdr, List.take_length]
    conv_rhs => rw [hsplit, listBitEnc_append_len]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨q, hq, hpq⟩
    obtain ⟨hq1, hqr, hqlen⟩ := h1 q hq
    by_cases hgt : 1 < q.1
    · simp only [hgt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl
      · have hle : q.1 / 2 * c ≤ q.2.length := by rw [hqlen]; exact Nat.mul_le_mul_right c (Nat.div_le_self _ _)
        refine ⟨by omega, by omega, ?_⟩
        simp only [List.drop_zero, List.length_take]; omega
      · have hle : q.1 / 2 * c + (q.1 - q.1 / 2) * c = q.2.length := by
          rw [hqlen]; have : q.1 / 2 + (q.1 - q.1 / 2) = q.1 := by omega
          calc q.1 / 2 * c + (q.1 - q.1 / 2) * c = (q.1 / 2 + (q.1 - q.1 / 2)) * c := by ring
            _ = q.1 * c := by rw [this]
        refine ⟨by omega, by omega, ?_⟩
        simp only [List.length_take, List.length_drop]; omega
    · simp only [hgt, ↓reduceIte, List.mem_singleton] at hpq
      subst hpq; exact ⟨hq1, hqr, hqlen⟩
  · have hsum_fm : ∀ ys : List (ℕ × List α),
        (∀ p ∈ ys, 1 ≤ p.1) →
        ((ys.flatMap fun p => if 1 < p.1 then
            let h := p.1 / 2
            [(h, (p.2.drop 0).take (h * c)), (p.1 - h, (p.2.drop (h * c)).take ((p.1 - h) * c))]
          else [p]).map Prod.fst).sum = (ys.map Prod.fst).sum := by
      intro ys; induction ys with
      | nil => intro _; simp
      | cons y rest ih =>
        intro hy
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        rw [ih fun p hp => hy p (List.mem_cons_of_mem y hp)]
        by_cases hgt : 1 < y.1
        · simp [hgt]; omega
        · simp [hgt]
    rw [hsum_fm chunks (fun p hp => (h1 p hp).1), h2]
  · have hsum_len : ∀ ys : List (ℕ × List α),
        (∀ p ∈ ys, p.2.length = p.1 * c) →
        ((ys.flatMap fun p => if 1 < p.1 then
            let h := p.1 / 2
            [(h, (p.2.drop 0).take (h * c)), (p.1 - h, (p.2.drop (h * c)).take ((p.1 - h) * c))]
          else [p]).map fun p => (listBitEnc ea p.2).length).sum =
          (ys.map fun p => (listBitEnc ea p.2).length).sum := by
      intro ys; induction ys with
      | nil => intro _; simp
      | cons y rest ih =>
        intro hy
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        rw [ih fun p hp => hy p (List.mem_cons_of_mem y hp)]
        by_cases hgt : 1 < y.1
        · simp only [hgt, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hylen := hy y (List.mem_cons_self ..)
          have hml : y.1 / 2 * c + (y.1 - y.1 / 2) * c = y.2.length := by
            rw [hylen]; have : y.1 / 2 + (y.1 - y.1 / 2) = y.1 := by omega
            calc y.1 / 2 * c + (y.1 - y.1 / 2) * c = (y.1 / 2 + (y.1 - y.1 / 2)) * c := by ring
              _ = y.1 * c := by rw [this]
          rw [hseg_sum y.2 _ _ hml]
        · simp [hgt]
    rw [hsum_len chunks (fun p hp => (h1 p hp).2.2)]; exact h3

private lemma listBitEnc_chunks_le {α : Type} (ea : α → List Bool) (r Lxs : ℕ)
    (chunks : List (ℕ × List α))
    (h1 : ∀ p ∈ chunks, 1 ≤ p.1 ∧ p.1 ≤ r)
    (h2 : (chunks.map Prod.fst).sum = r)
    (h3 : (chunks.map fun p => (listBitEnc ea p.2).length).sum ≤ Lxs) :
    chunks.length ≤ r ∧
    (listBitEnc (pairBitEnc natEnc (listBitEnc ea)) chunks).length ≤
      2 * Lxs + r * (4 * (natEnc r).length + 6) := by
  have hlen_le : ∀ ys : List (ℕ × List α), (∀ p ∈ ys, 1 ≤ p.1) → ys.length ≤ (ys.map Prod.fst).sum := by
    intro ys; induction ys with
    | nil => intro _; simp
    | cons y rest ih =>
      intro hy; simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := hy y (List.mem_cons_self ..); have := ih fun p hp => hy p (List.mem_cons_of_mem y hp); omega
  have hclen : chunks.length ≤ r := by rw [← h2]; exact hlen_le chunks (fun p hp => (h1 p hp).1)
  have henc : ∀ ys : List (ℕ × List α), (∀ p ∈ ys, p.1 ≤ r) →
      (listBitEnc (pairBitEnc natEnc (listBitEnc ea)) ys).length ≤
        2 * (ys.map fun p => (listBitEnc ea p.2).length).sum + ys.length * (4 * (natEnc r).length + 6) := by
    intro ys; induction ys with
    | nil => intro _; simp [listBitEnc]
    | cons y rest ih =>
      intro hy
      have hyr := natEnc_length_mono (hy y (List.mem_cons_self ..))
      have hrec := ih fun p hp => hy p (List.mem_cons_of_mem y hp)
      have hcons : (listBitEnc (pairBitEnc natEnc (listBitEnc ea)) (y :: rest)).length =
          2 * (2 * (natEnc y.1).length + 2 + (listBitEnc ea y.2).length) + 2 +
          (listBitEnc (pairBitEnc natEnc (listBitEnc ea)) rest).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons, pairBitEnc_length]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hmul : (rest.length + 1) * (4 * (natEnc r).length + 6) =
          rest.length * (4 * (natEnc r).length + 6) + (4 * (natEnc r).length + 6) := by ring
      omega
  have h4 := henc chunks (fun p hp => (h1 p hp).2)
  have h5 : chunks.length * (4 * (natEnc r).length + 6) ≤ r * (4 * (natEnc r).length + 6) :=
    Nat.mul_le_mul_right _ hclen
  exact ⟨hclen, by omega⟩

lemma hasTSOOn_tmListChunkFast {α : Type} (ea : α → List Bool)
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    HasTSOOn (fun p : (ℕ × ℕ) × List α => p.2.length = p.1.1 * p.1.2)
      (fun p => ((natEnc p.1.1).length + 1) *
        ((listBitEnc ea p.2).length + (p.1.1 + 1) * ((natEnc p.1.1).length + (natEnc p.1.2).length + 1 +
          mulTimeBound M ((natEnc p.1.1).length + (natEnc p.1.2).length))))
      (fun p => (listBitEnc ea p.2).length + (p.1.1 + 1) * ((natEnc p.1.1).length + (natEnc p.1.2).length + 1) +
        mulTimeBound M ((natEnc p.1.1).length + (natEnc p.1.2).length) * maxPushCount M.tm)
      (fun p => (listBitEnc ea p.2).length + p.1.1 + 1)
      (tmListChunkFast ea M) := by
  let itemEnc := pairBitEnc natEnc (listBitEnc ea)
  let inEnc := pairBitEnc nat2Enc (listBitEnc ea)
  let stEnc := pairBitEnc natEnc (listBitEnc itemEnc)
  rcases hasTSOOn_tmSplitChunkItem ea M with ⟨Ci, hCi⟩
  -- Uniform pass bounds for `tmSplitChunkPass ea M`:
  have hPassBds : ∀ (c r Lxs : ℕ) (chunks : List (ℕ × List α)),
      (∀ p ∈ chunks, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2.length = p.1 * c) →
      (chunks.map Prod.fst).sum = r →
      (chunks.map fun p => (listBitEnc ea p.2).length).sum ≤ Lxs →
      (tmSplitChunkPass ea M).timeOf ((c, chunks), ()) ≤
        (400 * Ci + 20000) * (Lxs + (r + 1) * ((natEnc r).length + (natEnc c).length + 1 +
          mulTimeBound M ((natEnc r).length + (natEnc c).length))) ∧
      (tmSplitChunkPass ea M).spaceOf ((c, chunks), ()) ≤
        (40 * Ci + 800) * (Lxs + (r + 1) * ((natEnc r).length + (natEnc c).length + 1) +
          mulTimeBound M ((natEnc r).length + (natEnc c).length) * maxPushCount M.tm) := by
    intro c r Lxs chunks h1 h2 h3
    obtain ⟨hclen, hch_enc⟩ := listBitEnc_chunks_le ea r Lxs chunks (fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1⟩) h2 h3
    obtain ⟨h1', h2', h3'⟩ := splitChunkPass_inv ea c r Lxs chunks h1 h2 h3
    obtain ⟨_, hch'_enc⟩ := listBitEnc_chunks_le ea r Lxs (splitChunkPass c chunks) (fun p hp => ⟨(h1' p hp).1, (h1' p hp).2.1⟩) h2' h3'
    set Tmul := mulTimeBound M ((natEnc r).length + (natEnc c).length)
    set Smul := Tmul * maxPushCount M.tm
    let B := (natEnc r).length + (natEnc c).length + 1
    have hB1 : 1 ≤ B := by omega
    have hscan_eq : PrimeCounting.listScanRev splitChunkItem c chunks = (c, (splitChunkPass c chunks).reverse) := by
      have hfst : ∀ ys : List (ℕ × List α), (PrimeCounting.listScanRev splitChunkItem c ys).1 = c := by
        intro ys; induction ys with
        | nil => rfl
        | cons y rest ih =>
          simp only [PrimeCounting.listScanRev, splitChunkItem]
          by_cases hgt : 1 < y.1 <;> simp [hgt, ih]
      exact Prod.ext (hfst chunks) (by unfold splitChunkPass; rw [List.reverse_reverse])
    have hScanSumT : ∀ ys : List (ℕ × List α),
        (∀ p ∈ ys, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2.length = p.1 * c) →
        PrimeCounting.listScanTime natEnc itemEnc itemEnc splitChunkItem (tmSplitChunkItem ea M).timeOf c ys ≤
          (18 * Ci + 100) * ((ys.map fun p => (listBitEnc ea p.2).length).sum +
            ys.length * (B + Tmul)) := by
      intro ys; induction ys with
      | nil => intro _; simp [PrimeCounting.listScanTime]
      | cons y rest ih =>
        intro hy
        obtain ⟨hy1, hyr, hylen⟩ := hy y (List.mem_cons_self ..)
        have hrec := ih fun p hp => hy p (List.mem_cons_of_mem y hp)
        have hci := hCi (c, y) hylen
        dsimp only at hci
        have hybits := natEnc_length_mono hyr
        have htm : mulTimeBound M ((natEnc y.1).length + (natEnc c).length) ≤ Tmul := mulTimeBound_mono M (by omega)
        have hct : (tmSplitChunkItem ea M).timeOf (c, y) ≤ Ci * ((listBitEnc ea y.2).length + B + Tmul) :=
          le_trans hci.1 (Nat.mul_le_mul_left Ci (by omega))
        have hco : (listBitEnc itemEnc (splitChunkItem (c, y)).1).length ≤ Ci * ((listBitEnc ea y.2).length + B) := by
          have ho := hci.2.2
          have hp := pairBitEnc_length (listBitEnc itemEnc) natEnc (splitChunkItem (c, y))
          have : (listBitEnc itemEnc (splitChunkItem (c, y)).1).length ≤
              (pairBitEnc (listBitEnc itemEnc) natEnc (splitChunkItem (c, y))).length := by omega
          exact le_trans (le_trans this ho) (Nat.mul_le_mul_left Ci (by omega))
        have hfst_y : (splitChunkItem (c, y)).2 = c := by unfold splitChunkItem; by_cases h : 1 < y.1 <;> simp [h]
        simp only [PrimeCounting.listScanTime, hfst_y, List.map_cons, List.sum_cons, List.length_cons]
        have hyenc : (itemEnc y).length ≤ 2 * (natEnc r).length + (listBitEnc ea y.2).length + 2 := by
          simp only [itemEnc, pairBitEnc_length]; omega
        have hdist : (18 * Ci + 100) * ((listBitEnc ea y.2).length + (rest.map fun p => (listBitEnc ea p.2).length).sum +
              (rest.length + 1) * (B + Tmul)) =
            (18 * Ci + 100) * ((rest.map fun p => (listBitEnc ea p.2).length).sum + rest.length * (B + Tmul)) +
            (18 * Ci + 100) * ((listBitEnc ea y.2).length + B + Tmul) := by ring
        rw [hdist]
        have hstep_bd : 2 * (tmSplitChunkItem ea M).timeOf (c, y) + 18 * (natEnc c).length + 12 * (itemEnc y).length +
            16 * (listBitEnc itemEnc (splitChunkItem (c, y)).1).length + 12 * (natEnc c).length + 50 ≤
            (18 * Ci + 100) * ((listBitEnc ea y.2).length + B + Tmul) := by
          have h1 : (18 * Ci + 100) * ((listBitEnc ea y.2).length + B + Tmul) =
              18 * (Ci * ((listBitEnc ea y.2).length + B + Tmul)) + 100 * ((listBitEnc ea y.2).length + B + Tmul) := by ring
          have h2 : Ci * ((listBitEnc ea y.2).length + B) ≤ Ci * ((listBitEnc ea y.2).length + B + Tmul) :=
            Nat.mul_le_mul_left Ci (by omega)
          rw [h1]; omega
        omega
    have hScanSumS : ∀ ys : List (ℕ × List α),
        (∀ p ∈ ys, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2.length = p.1 * c) →
        (∀ p ∈ ys, (listBitEnc ea p.2).length ≤ Lxs) →
        PrimeCounting.listScanSpace natEnc itemEnc itemEnc splitChunkItem (tmSplitChunkItem ea M).spaceOf c ys ≤
          (4 * Ci + 20) * (Lxs + B + Smul) := by
      intro ys; induction ys with
      | nil =>
        intro _ _; simp only [PrimeCounting.listScanSpace]
        have : (4 * Ci + 20) * (Lxs + B + Smul) = 4 * Ci * (Lxs + B + Smul) + 20 * (Lxs + B + Smul) := by ring
        rw [this]; omega
      | cons y rest ih =>
        intro hy hyle
        obtain ⟨hy1, hyr, hylen⟩ := hy y (List.mem_cons_self ..)
        have hyl : (listBitEnc ea y.2).length ≤ Lxs := hyle y (List.mem_cons_self ..)
        have hrec := ih (fun p hp => hy p (List.mem_cons_of_mem y hp)) (fun p hp => hyle p (List.mem_cons_of_mem y hp))
        have hci := hCi (c, y) hylen
        dsimp only at hci
        have hybits := natEnc_length_mono hyr
        have hsm : mulTimeBound M ((natEnc y.1).length + (natEnc c).length) * maxPushCount M.tm ≤ Smul :=
          Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
        have hcs : (tmSplitChunkItem ea M).spaceOf (c, y) ≤ Ci * (Lxs + B + Smul) :=
          le_trans hci.2.1 (Nat.mul_le_mul_left Ci (by omega))
        have hco : (listBitEnc itemEnc (splitChunkItem (c, y)).1).length ≤ Ci * (Lxs + B) := by
          have ho := hci.2.2
          have hp := pairBitEnc_length (listBitEnc itemEnc) natEnc (splitChunkItem (c, y))
          have : (listBitEnc itemEnc (splitChunkItem (c, y)).1).length ≤
              (pairBitEnc (listBitEnc itemEnc) natEnc (splitChunkItem (c, y))).length := by omega
          exact le_trans (le_trans this ho) (Nat.mul_le_mul_left Ci (by omega))
        have hfst_y : (splitChunkItem (c, y)).2 = c := by unfold splitChunkItem; by_cases h : 1 < y.1 <;> simp [h]
        simp only [PrimeCounting.listScanSpace, hfst_y]
        have hyenc : (itemEnc y).length ≤ 2 * (natEnc r).length + Lxs + 2 := by
          simp only [itemEnc, pairBitEnc_length]; omega
        have hdist : (4 * Ci + 20) * (Lxs + B + Smul) =
            4 * (Ci * (Lxs + B + Smul)) + 20 * (Lxs + B + Smul) := by ring
        have hci_le : Ci * (Lxs + B) ≤ Ci * (Lxs + B + Smul) := Nat.mul_le_mul_left Ci (by omega)
        refine max_le (max_le (by rw [hdist]; omega) (by rw [hdist]; omega)) hrec
    have hScanT0 := tmListScanStream_timeOf_le (tmSplitChunkItem ea M) (c, chunks)
    have hScanS0 := tmListScanStream_spaceOf_le (tmSplitChunkItem ea M) (c, chunks)
    dsimp only at hScanT0 hScanS0
    rw [hscan_eq] at hScanT0 hScanS0
    dsimp only at hScanT0 hScanS0
    have hSumT := hScanSumT chunks h1
    have hSumS := hScanSumS chunks h1 (fun p hp => by
      have hmem : (listBitEnc ea p.2).length ∈ chunks.map fun q => (listBitEnc ea q.2).length :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      exact le_trans (List.le_sum_of_mem hmem) h3)
    have hrb_mul : r * (4 * (natEnc r).length + 6) ≤ 4 * (r * B) + 6 * r := by
      have : 4 * (natEnc r).length + 6 ≤ 4 * B + 6 := by omega
      calc r * (4 * (natEnc r).length + 6) ≤ r * (4 * B + 6) := Nat.mul_le_mul_left r this
        _ = 4 * (r * B) + 6 * r := by ring
    have hrb_sum : (r + 1) * B = r * B + B := by ring
    have hr_le : r ≤ r * B := Nat.le_mul_of_pos_right r (by omega)
    have hch_bd : (listBitEnc itemEnc chunks).length ≤ 10 * (Lxs + (r + 1) * B) := by
      dsimp only [itemEnc]; omega
    have hst_bd : (stEnc (c, chunks)).length ≤ 12 * (Lxs + (r + 1) * B) := by
      simp only [stEnc, pairBitEnc_length]; omega
    have hch'_bd : (listBitEnc itemEnc (splitChunkPass c chunks)).length ≤ 10 * (Lxs + (r + 1) * B) := by
      dsimp only [itemEnc]; omega
    have hclen_mul : chunks.length * (B + Tmul) ≤ (r + 1) * (B + Tmul) := Nat.mul_le_mul_right _ (by omega)
    have hScanT : (tmListScanStream (tmSplitChunkItem ea M)).timeOf (c, chunks) ≤
        (18 * Ci + 600) * (Lxs + (r + 1) * (B + Tmul)) := by
      have h1_le : (18 * Ci + 100) * ((chunks.map fun p => (listBitEnc ea p.2).length).sum + chunks.length * (B + Tmul)) ≤
          (18 * Ci + 100) * (Lxs + (r + 1) * (B + Tmul)) := Nat.mul_le_mul_left _ (by omega)
      have h2_le : Lxs + (r + 1) * B ≤ Lxs + (r + 1) * (B + Tmul) := by
        have := Nat.mul_le_mul_left (r + 1) (show B ≤ B + Tmul by omega); omega
      have hdist : (18 * Ci + 600) * (Lxs + (r + 1) * (B + Tmul)) =
          (18 * Ci + 100) * (Lxs + (r + 1) * (B + Tmul)) + 500 * (Lxs + (r + 1) * (B + Tmul)) := by ring
      have hrev_l := listBitEnc_reverse_len itemEnc (splitChunkPass c chunks)
      have hpos : 1 ≤ Lxs + (r + 1) * (B + Tmul) := by
        have : 0 < (r + 1) * (B + Tmul) := Nat.mul_pos (by omega) (by omega); omega
      have hB_le' : B ≤ (r + 1) * B := Nat.le_mul_of_pos_left B (by omega)
      dsimp only [itemEnc] at hScanT0 hSumT hch_bd hch'_bd hrev_l
      rw [hdist]; omega
    have hScanS : (tmListScanStream (tmSplitChunkItem ea M)).spaceOf (c, chunks) ≤
        (4 * Ci + 200) * (Lxs + (r + 1) * B + Smul) := by
      have h1_le : (4 * Ci + 20) * (Lxs + B + Smul) ≤ (4 * Ci + 20) * (Lxs + (r + 1) * B + Smul) :=
        Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_left B (show 1 ≤ r + 1 by omega); omega)
      have hdist : (4 * Ci + 200) * (Lxs + (r + 1) * B + Smul) =
          (4 * Ci + 20) * (Lxs + (r + 1) * B + Smul) + 180 * (Lxs + (r + 1) * B + Smul) := by ring
      have hrev_l := listBitEnc_reverse_len itemEnc (splitChunkPass c chunks)
      have hpos : 1 ≤ Lxs + (r + 1) * B + Smul := by
        have : 0 < (r + 1) * B := Nat.mul_pos (by omega) (by omega); omega
      have hB_le' : B ≤ (r + 1) * B := Nat.le_mul_of_pos_left B (by omega)
      dsimp only [itemEnc] at hScanS0 hSumS hch_bd hch'_bd hrev_l
      rw [hdist]; omega
    have hRevT := tmListReverse_timeOf_le itemEnc (splitChunkPass c chunks).reverse
    have hRevS := tmListReverse_spaceOf_le itemEnc (splitChunkPass c chunks).reverse
    rw [listBitEnc_reverse_len] at hRevT hRevS
    have h2_le : Lxs + (r + 1) * B ≤ Lxs + (r + 1) * (B + Tmul) := by
      have := Nat.mul_le_mul_left (r + 1) (show B ≤ B + Tmul by omega); omega
    have hposT : 1 ≤ Lxs + (r + 1) * (B + Tmul) := by
      have : 0 < (r + 1) * (B + Tmul) := Nat.mul_pos (by omega) (by omega); omega
    have hposS : 1 ≤ Lxs + (r + 1) * B + Smul := by
      have : 0 < (r + 1) * B := Nat.mul_pos (by omega) (by omega); omega
    have hB_le : B ≤ (r + 1) * B := Nat.le_mul_of_pos_left B (by omega)
    dsimp only [tmSplitChunkPass, tmSpecCongr]
    rw [tm2Spec_pair_timeOf, tm2Spec_comp_timeOf, tm2Spec_fst_timeOf, tm2Spec_fst_timeOf,
        tm2Spec_comp_timeOf, tm2Spec_comp_timeOf, tm2Spec_comp_timeOf, tm2Spec_fst_timeOf,
        tm2Spec_snd_timeOf]
    dsimp only
    rw [hscan_eq]
    dsimp only
    rw [List.reverse_reverse]
    dsimp only [itemEnc, stEnc] at hch_bd hch'_bd hst_bd hRevT hRevS ⊢
    simp only [pairBitEnc_length, unitEnc, List.length_nil, listBitEnc_reverse_len]
    constructor
    · have hdist : (400 * Ci + 20000) * (Lxs + (r + 1) * (B + Tmul)) =
          400 * (Ci * (Lxs + (r + 1) * (B + Tmul))) + 20000 * (Lxs + (r + 1) * (B + Tmul)) := by ring
      have hdist2 : (18 * Ci + 600) * (Lxs + (r + 1) * (B + Tmul)) =
          18 * (Ci * (Lxs + (r + 1) * (B + Tmul))) + 600 * (Lxs + (r + 1) * (B + Tmul)) := by ring
      rw [hdist]; rw [hdist2] at hScanT
      omega
    · have hps := tm2Spec_pair_spaceOf_le
        (TM2Spec.comp (TM2Spec.fst stEnc unitEnc) (TM2Spec.fst natEnc (listBitEnc itemEnc)))
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst stEnc unitEnc) (tmListScanStream (tmSplitChunkItem ea M)))
          (TM2Spec.snd natEnc (listBitEnc itemEnc))) (tmListReverse itemEnc)) ((c, chunks), ())
      have hcs1 := tm2Spec_comp_spaceOf_le (TM2Spec.fst stEnc unitEnc) (TM2Spec.fst natEnc (listBitEnc itemEnc)) ((c, chunks), ())
      have hcs2 := tm2Spec_comp_spaceOf_le
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst stEnc unitEnc) (tmListScanStream (tmSplitChunkItem ea M)))
          (TM2Spec.snd natEnc (listBitEnc itemEnc))) (tmListReverse itemEnc) ((c, chunks), ())
      have hcs3 := tm2Spec_comp_spaceOf_le
        (TM2Spec.comp (TM2Spec.fst stEnc unitEnc) (tmListScanStream (tmSplitChunkItem ea M)))
        (TM2Spec.snd natEnc (listBitEnc itemEnc)) ((c, chunks), ())
      have hcs4 := tm2Spec_comp_spaceOf_le (TM2Spec.fst stEnc unitEnc) (tmListScanStream (tmSplitChunkItem ea M)) ((c, chunks), ())
      rw [tm2Spec_fst_spaceOf, tm2Spec_fst_spaceOf] at hcs1
      rw [tm2Spec_snd_spaceOf] at hcs3
      rw [tm2Spec_fst_spaceOf] at hcs4
      dsimp only at hps hcs1 hcs2 hcs3 hcs4
      rw [hscan_eq] at hps hcs2 hcs3 hcs4
      dsimp only at hps hcs2 hcs3 hcs4
      rw [List.reverse_reverse] at hps hcs2
      dsimp only [itemEnc, stEnc] at hps hcs1 hcs2 hcs3 hcs4
      simp only [pairBitEnc_length, unitEnc, List.length_nil, listBitEnc_reverse_len] at hps hcs1 hcs2 hcs3 hcs4
      have hdist : (40 * Ci + 800) * (Lxs + (r + 1) * B + Smul) =
          40 * (Ci * (Lxs + (r + 1) * B + Smul)) + 800 * (Lxs + (r + 1) * B + Smul) := by ring
      have hdist2 : (4 * Ci + 200) * (Lxs + (r + 1) * B + Smul) =
          4 * (Ci * (Lxs + (r + 1) * B + Smul)) + 200 * (Lxs + (r + 1) * B + Smul) := by ring
      rw [hdist]; rw [hdist2] at hScanS
      omega
  -- Now assemble `tmListChunkFast ea M` directly!
  refine ⟨100000 * Ci + 40000000, fun p hp => ?_⟩
  rcases p with ⟨⟨r, c⟩, xs⟩
  dsimp only at hp ⊢
  let Lxs := (listBitEnc ea xs).length
  let B := (natEnc r).length + (natEnc c).length + 1
  set Tmul := mulTimeBound M ((natEnc r).length + (natEnc c).length)
  set Smul := Tmul * maxPushCount M.tm
  have hB1 : 1 ≤ B := by omega
  have hLxs_out : (listBitEnc (listBitEnc ea) (chunkExactFast r c xs)).length ≤ 2 * Lxs + 2 * r := by
    rw [chunkExactFast_eq_chunkExact xs hp]; exact listBitEnc_chunkExact_le ea r c xs hp
  have hin_len : (inEnc ((r, c), xs)).length = 4 * (natEnc r).length + 2 * (natEnc c).length + Lxs + 6 := by
    simp only [inEnc, nat2Enc, pairBitEnc_length]; omega
  -- Case split on `r = 0` vs `1 ≤ r`!
  have hbool : ∀ b : Bool, (boolBitEnc b).length = 1 := fun _ => rfl
  have hIs0_t : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc ea)) (TM2Spec.fst natEnc natEnc))
      (TM2Spec.const inEnc natEnc 0)) tmNatEq).timeOf ((r, c), xs) ≤ 400 * (Lxs + B) + 800 := by
    rw [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_comp_timeOf, tm2Spec_fst_timeOf,
        tm2Spec_fst_timeOf, tm2Spec_const_timeOf]
    have hte := tmNatEq_timeOf_le (r, 0)
    dsimp only at hte ⊢
    simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero, hbool] at hte ⊢
    omega
  have hIs0_s : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc ea)) (TM2Spec.fst natEnc natEnc))
      (TM2Spec.const inEnc natEnc 0)) tmNatEq).spaceOf ((r, c), xs) ≤ 100 * (Lxs + B) + 400 := by
    have hcs := tm2Spec_comp_spaceOf_le
      (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc ea)) (TM2Spec.fst natEnc natEnc))
        (TM2Spec.const inEnc natEnc 0)) tmNatEq ((r, c), xs)
    have hps := tm2Spec_pair_spaceOf_le
      (TM2Spec.comp (TM2Spec.fst nat2Enc (listBitEnc ea)) (TM2Spec.fst natEnc natEnc))
      (TM2Spec.const inEnc natEnc 0) ((r, c), xs)
    have hcs1 := tm2Spec_comp_spaceOf_le (TM2Spec.fst nat2Enc (listBitEnc ea)) (TM2Spec.fst natEnc natEnc) ((r, c), xs)
    rw [tm2Spec_fst_spaceOf, tm2Spec_fst_spaceOf] at hcs1
    rw [tm2Spec_const_spaceOf] at hps
    have hse := tmNatEq_spaceOf_le (r, 0)
    dsimp only at hcs hps hcs1 hse
    dsimp only [inEnc, nat2Enc] at hcs hps hcs1 hse ⊢
    simp only [pairBitEnc_length, natEnc_length_zero, hbool] at hcs hps hcs1 hse
    omega
  by_cases hr0 : r = 0
  · subst hr0
    dsimp only [tmListChunkFast, tmSpecCongr]
    have hB_le : B ≤ 1 * (B + Tmul) := by omega
    have hOut0 : (listBitEnc (listBitEnc ea) (chunkExactFast 0 c xs)).length ≤
        (100000 * Ci + 40000000) * (Lxs + 0 + 1) := by
      calc (listBitEnc (listBitEnc ea) (chunkExactFast 0 c xs)).length
          ≤ 2 * Lxs + 2 * 0 := hLxs_out
        _ ≤ 40000000 * (Lxs + 0 + 1) := by omega
        _ ≤ (100000 * Ci + 40000000) * (Lxs + 0 + 1) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, ?_, hOut0⟩
    · rw [tm2Spec_cond_timeOf]
      dsimp only
      simp only [decide_true, ↓reduceIte, tm2Spec_const_timeOf]
      have hnil0 : (listBitEnc (listBitEnc ea) []).length = 0 := rfl
      rw [hnil0]
      have h1 : ((natEnc 0).length + 1) * (Lxs + (0 + 1) * (B + Tmul)) = Lxs + B + Tmul := by
        simp [natEnc_length]; omega
      rw [h1]
      have h2 : (100000 * Ci + 40000000) * (Lxs + B + Tmul) =
          100000 * Ci * (Lxs + B + Tmul) + 40000000 * (Lxs + B + Tmul) := by ring
      rw [h2]
      dsimp only [inEnc, nat2Enc] at hIs0_t hin_len ⊢
      rw [hin_len]; omega
    · refine le_trans (tm2Spec_cond_spaceOf_le _ _ _ _) ?_
      dsimp only
      simp only [decide_true, ↓reduceIte, tm2Spec_const_spaceOf]
      have hnil0 : (listBitEnc (listBitEnc ea) []).length = 0 := rfl
      rw [hnil0]
      have h2 : (100000 * Ci + 40000000) * (Lxs + (0 + 1) * B + Smul) =
          100000 * Ci * (Lxs + B + Smul) + 40000000 * (Lxs + B + Smul) := by ring
      rw [h2]
      dsimp only [inEnc, nat2Enc] at hIs0_s hin_len ⊢
      rw [hin_len]; omega
  · have hr1 : 1 ≤ r := by omega
    have hdec : decide (r = 0) = false := by simp [hr0]
    let d := (natEnc r).length
    have hInvIter : ∀ k : ℕ,
        let chunks := ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).2
        (∀ q ∈ chunks, 1 ≤ q.1 ∧ q.1 ≤ r ∧ q.2.length = q.1 * c) ∧
        (chunks.map Prod.fst).sum = r ∧
        (chunks.map fun q => (listBitEnc ea q.2).length).sum ≤ Lxs := by
      intro k
      have hfold_eq : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
          (List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st =
          (st.1, (List.replicate n ()).foldl (fun acc _ => splitChunkPass st.1 acc) st.2) := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
      dsimp only; rw [hfold_eq]
      induction k with
      | zero =>
        simp only [List.replicate_zero, List.foldl_nil, List.mem_singleton, forall_eq, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact ⟨⟨hr1, le_rfl, hp⟩, trivial, le_rfl⟩
      | succ k ih =>
        rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact splitChunkPass_inv ea c r Lxs _ ih.1 ih.2.1 ih.2.2
    have hSt_le : ∀ k : ℕ,
        (stEnc ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)]))).length ≤
          12 * (Lxs + (r + 1) * B) := by
      intro k
      have hfold_fst : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
          ((List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st).1 = st.1 := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
      have hI := hInvIter k
      obtain ⟨_, henc⟩ := listBitEnc_chunks_le ea r Lxs _ (fun q hq => ⟨(hI.1 q hq).1, (hI.1 q hq).2.1⟩) hI.2.1 hI.2.2
      have hmul : r * (4 * (natEnc r).length + 6) ≤ 4 * (r * B) + 6 * r := by
        have : 4 * (natEnc r).length + 6 ≤ 4 * B + 6 := by omega
        calc r * (4 * (natEnc r).length + 6) ≤ r * (4 * B + 6) := Nat.mul_le_mul_left r this
          _ = 4 * (r * B) + 6 * r := by ring
      have hr_le : r ≤ r * B := Nat.le_mul_of_pos_right r (by omega)
      have hrb : (r + 1) * B = r * B + B := by ring
      dsimp only [stEnc, itemEnc]
      simp only [pairBitEnc_length, hfold_fst]
      omega
    have hFoldT := tmListFoldl_timeOf_le stEnc unitEnc _ (tmSplitChunkPass ea M)
      (c, [(r, xs)]) (List.replicate d ())
      ((400 * Ci + 20000) * (Lxs + (r + 1) * (B + Tmul))) (12 * (Lxs + (r + 1) * B))
      (by simpa using hSt_le 0)
      (fun k s a hk hs ha => by
        have htk : (List.replicate d ()).take k = List.replicate k () := by
          rw [List.take_replicate, min_eq_left (by simp at hk; omega)]
        rw [htk] at hs; subst hs
        have hfold_fst : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
            ((List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st).1 = st.1 := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
        have hI := hInvIter k
        have ha' : a = () := by cases a; rfl
        subst ha'
        have hpb := (hPassBds c r Lxs _ hI.1 hI.2.1 hI.2.2).1
        have hst_cur := hSt_le k
        have hst_nxt : (stEnc ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)]) |>.1,
            splitChunkPass ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).1
              ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).2)).length ≤
            12 * (Lxs + (r + 1) * B) := by
          have h := hSt_le (k + 1)
          rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil] at h
          exact h
        have hfst_k := hfold_fst k (c, [(r, xs)])
        refine ⟨?_, hst_cur, hst_nxt⟩
        have heq_p : (((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])), ()) =
            ((c, ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).2), ()) := by
          congr 1; exact Prod.ext hfst_k rfl
        rw [heq_p]; exact hpb)
    have hFoldS := tmListFoldl_spaceOf_le stEnc unitEnc _ (tmSplitChunkPass ea M)
      (c, [(r, xs)]) (List.replicate d ())
      ((40 * Ci + 800) * (Lxs + (r + 1) * B + Smul)) (12 * (Lxs + (r + 1) * B)) 0
      (by simpa using hSt_le 0)
      (fun k s a hk hs ha => by
        have htk : (List.replicate d ()).take k = List.replicate k () := by
          rw [List.take_replicate, min_eq_left (by simp at hk; omega)]
        rw [htk] at hs; subst hs
        have hfold_fst : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
            ((List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st).1 = st.1 := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
        have hI := hInvIter k
        have ha' : a = () := by cases a; rfl
        subst ha'
        have hpb := (hPassBds c r Lxs _ hI.1 hI.2.1 hI.2.2).2
        have hst_cur := hSt_le k
        have hst_nxt : (stEnc ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)]) |>.1,
            splitChunkPass ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).1
              ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).2)).length ≤
            12 * (Lxs + (r + 1) * B) := by
          have h := hSt_le (k + 1)
          rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil] at h
          exact h
        have hfst_k := hfold_fst k (c, [(r, xs)])
        refine ⟨?_, hst_cur, by simp [unitEnc], hst_nxt⟩
        have heq_p : (((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])), ()) =
            ((c, ((List.replicate k ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).2), ()) := by
          congr 1; exact Prod.ext hfst_k rfl
        rw [heq_p]; exact hpb)
    -- Bound the remaining tiny pieces (`mUnits`, `mInitSt`, `tmListMap Prod.snd`) and assemble!
    have hUnits_l : (listBitEnc unitEnc (List.replicate d ())).length = 2 * d := listBitEnc_unitEnc_replicate d
    have hUnits_t : tmNatToUnits.timeOf d ≤ 26000 * ((d + 1) * B) := by
      have h := tmNatToUnits_timeOf_le d
      have hd_b : (natEnc d).length + 1 ≤ B := by
        have := natEnc_length_le_self d; omega
      have h1 := le_trans h (Nat.mul_le_mul_left _ hd_b)
      have h2 : 26000 * (d + 1) * B = 26000 * ((d + 1) * B) := by ring
      rw [h2] at h1; exact h1
    have hUnits_s : tmNatToUnits.spaceOf d ≤ 600 * B := by
      have h := tmNatToUnits_spaceOf_le d
      have := natEnc_length_le_self d; omega
    have hBL_t : tmNatBitLen.timeOf r ≤ 16 * d + 9 := tmNatBitLen_timeOf_le r
    have hBL_s : tmNatBitLen.spaceOf r ≤ 3 * B + 2 := le_trans (tmNatBitLen_spaceOf_le r) (by omega)
    let finalChunks := ((List.replicate d ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)])).2
    have hFinEnc : (listBitEnc itemEnc finalChunks).length ≤ 12 * (Lxs + (r + 1) * B) := by
      have h := hSt_le d
      simp only [stEnc, pairBitEnc_length] at h
      dsimp only [finalChunks]; omega
    have hMapT : (tmListMap itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea))).timeOf finalChunks ≤
        50000 * (Lxs + (r + 1) * B) + 50000 := by
      have hout_m : (listBitEnc (listBitEnc ea) (finalChunks.map Prod.snd)).length ≤ 2 * Lxs + 2 * r := by
        have hfold_eq : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
            (List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st =
            (st.1, (List.replicate n ()).foldl (fun acc _ => splitChunkPass st.1 acc) st.2) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
        have hfc : finalChunks.map Prod.snd = chunkExactFast r c xs := by
          dsimp only [finalChunks, chunkExactFast, d]; rw [hfold_eq]; simp [hr0]
        rw [hfc]; exact hLxs_out
      have h := tmListMap_timeOf_le_linear itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea))
        10 1 10 0 finalChunks
        (fun q _ => by rw [tm2Spec_snd_timeOf]; dsimp only [itemEnc]; rw [pairBitEnc_length]; omega)
        (fun q _ => by dsimp only [itemEnc]; rw [pairBitEnc_length]; omega)
      have hr_le : r ≤ (r + 1) * B := by
        have h1 : r ≤ r * B := Nat.le_mul_of_pos_right r (by omega)
        have h2 : (r + 1) * B = r * B + B := by ring
        omega
      omega
    have hMapS : (tmListMap itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea))).spaceOf finalChunks ≤
        2000 * (Lxs + (r + 1) * B) + 2000 := by
      have h := tmListMap_spaceOf_le itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea))
        finalChunks (6 * (listBitEnc itemEnc finalChunks).length + 10)
        (fun q hq => by
          rw [tm2Spec_snd_spaceOf]
          have hmem := elem_length_le_listBitEnc_of_mem itemEnc hq
          have hp := pairBitEnc_length natEnc (listBitEnc ea) q
          dsimp only [itemEnc] at hmem ⊢
          omega)
      have hout_m : (listBitEnc (listBitEnc ea) (finalChunks.map Prod.snd)).length ≤ 2 * Lxs + 2 * r := by
        have hfold_eq : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
            (List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st =
            (st.1, (List.replicate n ()).foldl (fun acc _ => splitChunkPass st.1 acc) st.2) := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
        have hfc : finalChunks.map Prod.snd = chunkExactFast r c xs := by
          dsimp only [finalChunks, chunkExactFast, d]; rw [hfold_eq]; simp [hr0]
        rw [hfc]; exact hLxs_out
      have hr_le : r ≤ (r + 1) * B := by
        have h1 : r ≤ r * B := Nat.le_mul_of_pos_right r (by omega)
        have h2 : (r + 1) * B = r * B + B := by ring
        omega
      omega
    have hInit_l : (stEnc (c, [(r, xs)])).length ≤ 12 * (Lxs + (r + 1) * B) := hSt_le 0
    have hFold_l : (stEnc ((List.replicate d ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) (c, [(r, xs)]))).length ≤
        12 * (Lxs + (r + 1) * B) := hSt_le d
    have h2_le : Lxs + (r + 1) * B ≤ Lxs + (r + 1) * (B + Tmul) := by
      have := Nat.mul_le_mul_left (r + 1) (show B ≤ B + Tmul by omega); omega
    have hposT : 1 ≤ Lxs + (r + 1) * (B + Tmul) := by
      have : 0 < (r + 1) * (B + Tmul) := Nat.mul_pos (by omega) (by omega); omega
    have hposS : 1 ≤ Lxs + (r + 1) * B + Smul := by
      have : 0 < (r + 1) * B := Nat.mul_pos (by omega) (by omega); omega
    have hB_le : B ≤ (r + 1) * B := Nat.le_mul_of_pos_left B (by omega)
    have hLB_le : Lxs + (r + 1) * (B + Tmul) ≤ (d + 1) * (Lxs + (r + 1) * (B + Tmul)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hU_le : (d + 1) * B ≤ (d + 1) * (Lxs + (r + 1) * (B + Tmul)) :=
      Nat.mul_le_mul_left (d + 1) (by omega)
    have hFoldT_bd : (tmListFoldl stEnc unitEnc _ (tmSplitChunkPass ea M)).timeOf ((c, [(r, xs)]), List.replicate d ()) ≤
        (4000 * Ci + 200000) * ((d + 1) * (Lxs + (r + 1) * (B + Tmul))) := by
      simp only [List.length_replicate, hUnits_l] at hFoldT
      have harith : ∀ (M_t M_b : ℕ), M_b ≤ M_t → 1 ≤ M_t →
          8 * d * ((400 * Ci + 20000) * M_t + 40 * (12 * M_b) + 80) + 200 * (2 * d) + 100 * (12 * M_b) + 400 ≤
          (4000 * Ci + 200000) * ((d + 1) * M_t) := by
        intro M_t M_b hmb h1m
        have ha : (400 * Ci + 20000) * M_t + 40 * (12 * M_b) + 80 ≤ (400 * Ci + 20600) * M_t := by
          have : (400 * Ci + 20600) * M_t = (400 * Ci + 20000) * M_t + 600 * M_t := by ring
          rw [this]; omega
        have h1 : 8 * d * ((400 * Ci + 20000) * M_t + 40 * (12 * M_b) + 80) ≤ (4000 * Ci + 165000) * ((d + 1) * M_t) := by
          calc 8 * d * ((400 * Ci + 20000) * M_t + 40 * (12 * M_b) + 80)
              ≤ 8 * d * ((400 * Ci + 20600) * M_t) := Nat.mul_le_mul_left _ ha
            _ = (3200 * Ci + 164800) * (d * M_t) := by ring
            _ ≤ (4000 * Ci + 165000) * ((d + 1) * M_t) :=
                Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right M_t (Nat.le_succ d))
        have hdm : d ≤ (d + 1) * M_t := le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ h1m)
        have hbm : M_b ≤ (d + 1) * M_t := le_trans hmb (Nat.le_mul_of_pos_left _ (by omega))
        have h1dm : 1 ≤ (d + 1) * M_t := le_trans h1m (Nat.le_mul_of_pos_left _ (by omega))
        have hrem : 200 * (2 * d) + 100 * (12 * M_b) + 400 ≤ 35000 * ((d + 1) * M_t) := by omega
        have hdist : (4000 * Ci + 200000) * ((d + 1) * M_t) =
            (4000 * Ci + 165000) * ((d + 1) * M_t) + 35000 * ((d + 1) * M_t) := by ring
        rw [hdist]; omega
      exact le_trans hFoldT (harith _ _ h2_le hposT)
    have hFoldS_bd : (tmListFoldl stEnc unitEnc _ (tmSplitChunkPass ea M)).spaceOf ((c, [(r, xs)]), List.replicate d ()) ≤
        (40 * Ci + 2000) * (Lxs + (r + 1) * B + Smul) := by
      simp only [hUnits_l] at hFoldS
      have harith : ∀ (M_s M_b : ℕ), M_b ≤ M_s → d ≤ M_s → 1 ≤ M_s →
          (40 * Ci + 800) * M_s + 80 * (12 * M_b) + 20 * 0 + 20 * (2 * d) + 100 ≤ (40 * Ci + 2000) * M_s := by
        intro M_s M_b hmb hd1 h1s
        have hdist : (40 * Ci + 2000) * M_s = (40 * Ci + 800) * M_s + 1200 * M_s := by ring
        rw [hdist]; omega
      have hd_le : d ≤ Lxs + (r + 1) * B + Smul :=
        le_trans (show d ≤ B by omega) (le_trans hB_le (by omega))
      exact le_trans hFoldS (harith _ _ (by omega) hd_le hposS)
    -- Final assembly for `r ≥ 1` via `tm2Spec_cond_timeOf` and `tm2Spec_cond_spaceOf_le`!
    dsimp only [tmListChunkFast, tmSpecCongr]
    have hfold_eq : ∀ (n : ℕ) (st : ℕ × List (ℕ × List α)),
        (List.replicate n ()).foldl (fun s _ => (s.1, splitChunkPass s.1 s.2)) st =
        (st.1, (List.replicate n ()).foldl (fun acc _ => splitChunkPass st.1 acc) st.2) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro st; simp only [List.replicate_succ, List.foldl_cons]; exact ih _
    have hfc_out : (listBitEnc (listBitEnc ea) (finalChunks.map Prod.snd)).length ≤ 2 * Lxs + 2 * r := by
      have hfc : finalChunks.map Prod.snd = chunkExactFast r c xs := by
        dsimp only [finalChunks, chunkExactFast, d]; rw [hfold_eq]; simp [hr0]
      rw [hfc]; exact hLxs_out
    have hnil_i : (listBitEnc itemEnc []).length = 0 := rfl
    have hConsT : (tmListCons itemEnc).timeOf ((r, xs), []) ≤ 40 * (Lxs + B) + 80 := by
      have h := tmListCons_timeOf_le itemEnc ((r, xs), [])
      rw [hnil_i] at h; dsimp only [itemEnc] at h ⊢; rw [pairBitEnc_length] at h; dsimp only at h; omega
    have hConsS : (tmListCons itemEnc).spaceOf ((r, xs), []) ≤ 20 * (Lxs + B) + 40 := by
      have h := tmListCons_spaceOf_le itemEnc ((r, xs), [])
      rw [hnil_i] at h; dsimp only [itemEnc] at h ⊢; rw [pairBitEnc_length] at h; dsimp only at h; omega
    have hInitList_l : (listBitEnc itemEnc [(r, xs)]).length ≤ 2 * Lxs + 4 * B + 6 := by
      have h1_c : (listBitEnc itemEnc [(r, xs)]).length = 2 * (itemEnc (r, xs)).length + 2 := by
        simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [h1_c]; dsimp only [itemEnc]; rw [pairBitEnc_length]; dsimp only; omega
    have hD_bits : (natEnc d).length ≤ B := le_trans (natEnc_length_le_self d) (by omega)
    have hr_le : r ≤ (r + 1) * B := by
      have h1 : r ≤ r * B := Nat.le_mul_of_pos_right r (by omega)
      have h2 : (r + 1) * B = r * B + B := by ring
      omega
    have hOut_r : (listBitEnc (listBitEnc ea) (chunkExactFast r c xs)).length ≤
        (100000 * Ci + 40000000) * (Lxs + r + 1) := by
      calc (listBitEnc (listBitEnc ea) (chunkExactFast r c xs)).length
          ≤ 2 * Lxs + 2 * r := hLxs_out
        _ ≤ 40000000 * (Lxs + r + 1) := by omega
        _ ≤ (100000 * Ci + 40000000) * (Lxs + r + 1) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, ?_, hOut_r⟩
    · -- Time bound: expand `mChunks.timeOf` flatly!
      rw [tm2Spec_cond_timeOf]
      dsimp only
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      simp only [tm2Spec_comp_timeOf, tm2Spec_pair_timeOf, tm2Spec_fst_timeOf,
        tm2Spec_snd_timeOf, tm2Spec_const_timeOf]
      have hte0 := tmNatEq_timeOf_le (r, 0)
      dsimp only at hte0
      simp only [natEnc_length_zero] at hte0
      dsimp only [inEnc, stEnc, itemEnc, nat2Enc, finalChunks, d] at hIs0_t hFoldT_bd hMapT hConsT hInit_l hFold_l hFinEnc hInitList_l hfc_out hnil_i hUnits_l hUnits_t hBL_t hD_bits hU_le hLB_le ⊢
      simp only [pairBitEnc_length, hnil_i, natEnc_length_zero, hbool] at hInit_l hFold_l ⊢
      rw [hUnits_l]
      have hdist : (100000 * Ci + 40000000) * (((natEnc r).length + 1) * (Lxs + (r + 1) * (B + Tmul))) =
          100000 * (Ci * (((natEnc r).length + 1) * (Lxs + (r + 1) * (B + Tmul)))) +
          40000000 * (((natEnc r).length + 1) * (Lxs + (r + 1) * (B + Tmul))) := by ring
      have hdist2 : (4000 * Ci + 200000) * (((natEnc r).length + 1) * (Lxs + (r + 1) * (B + Tmul))) =
          4000 * (Ci * (((natEnc r).length + 1) * (Lxs + (r + 1) * (B + Tmul)))) +
          200000 * (((natEnc r).length + 1) * (Lxs + (r + 1) * (B + Tmul))) := by ring
      rw [hdist]; rw [hdist2] at hFoldT_bd
      clear hPassBds hInvIter hSt_le hFoldT hFoldS hFoldS_bd hMapS hConsS hUnits_s hBL_s hIs0_s hIs0_t hLxs_out hposS hOut_r hfold_eq
      omega
    · -- Space bound: chain `tm2Spec_comp_spaceOf_le` & `tm2Spec_pair_spaceOf_le` flatly!
      refine le_trans (tm2Spec_cond_spaceOf_le _ _ _ _) ?_
      dsimp only
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      clear hPassBds hInvIter hSt_le hFoldT hFoldS hFoldT_bd hMapT hConsT hUnits_t hBL_t hIs0_t hLxs_out hposT hOut_r hfold_eq h2_le hLB_le hU_le
      let mRC := TM2Spec.fst nat2Enc (listBitEnc ea)
      let mR := TM2Spec.comp mRC (TM2Spec.fst natEnc natEnc)
      let mC := TM2Spec.comp mRC (TM2Spec.snd natEnc natEnc)
      let mXs := TM2Spec.snd nat2Enc (listBitEnc ea)
      let mUnits := TM2Spec.comp (TM2Spec.comp mR tmNatBitLen) tmNatToUnits
      let mInitList := TM2Spec.comp
        (TM2Spec.pair (TM2Spec.pair mR mXs) (TM2Spec.const inEnc (listBitEnc itemEnc) []))
        (tmListCons itemEnc)
      let mInitSt := TM2Spec.pair mC mInitList
      let mFold := TM2Spec.comp (TM2Spec.pair mInitSt mUnits)
        (tmListFoldl stEnc unitEnc _ (tmSplitChunkPass ea M))
      have hR_s : mR.spaceOf ((r, c), xs) ≤ 30 * (Lxs + B) + 60 := by
        have h := tm2Spec_comp_spaceOf_le mRC (TM2Spec.fst natEnc natEnc) ((r, c), xs)
        rw [tm2Spec_fst_spaceOf, tm2Spec_fst_spaceOf] at h
        dsimp only at h; simp only [nat2Enc, pairBitEnc_length] at h; dsimp only [mR]; omega
      have hC_s : mC.spaceOf ((r, c), xs) ≤ 30 * (Lxs + B) + 60 := by
        have h := tm2Spec_comp_spaceOf_le mRC (TM2Spec.snd natEnc natEnc) ((r, c), xs)
        rw [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf] at h
        dsimp only at h; simp only [nat2Enc, pairBitEnc_length] at h; dsimp only [mC]; omega
      have hUnits_sp : mUnits.spaceOf ((r, c), xs) ≤ 100 * Lxs + 1000 * B + 400 := by
        have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.comp mR tmNatBitLen) tmNatToUnits ((r, c), xs)
        have h2 := tm2Spec_comp_spaceOf_le mR tmNatBitLen ((r, c), xs)
        dsimp only at h1 h2
        dsimp only [inEnc, nat2Enc, d] at hin_len hUnits_l hUnits_s hD_bits h1 h2
        rw [hUnits_l] at h1; rw [hin_len] at h1 h2
        dsimp only [mUnits]; omega
      have hInitList_sp : mInitList.spaceOf ((r, c), xs) ≤ 300 * (Lxs + B) + 600 := by
        have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair (TM2Spec.pair mR mXs) (TM2Spec.const inEnc (listBitEnc itemEnc) []))
          (tmListCons itemEnc) ((r, c), xs)
        have h2 := tm2Spec_pair_spaceOf_le (TM2Spec.pair mR mXs) (TM2Spec.const inEnc (listBitEnc itemEnc) []) ((r, c), xs)
        have h3 := tm2Spec_pair_spaceOf_le mR mXs ((r, c), xs)
        rw [tm2Spec_const_spaceOf] at h2; rw [tm2Spec_snd_spaceOf] at h3
        dsimp only at h1 h2 h3
        dsimp only [mInitList, inEnc, itemEnc, nat2Enc] at h1 h2 h3 hnil_i hInitList_l hConsS ⊢
        simp only [pairBitEnc_length, hnil_i] at h1 h2 h3
        omega
      have hInitSt_sp : mInitSt.spaceOf ((r, c), xs) ≤ 1000 * (Lxs + (r + 1) * B) + 2000 := by
        have h := tm2Spec_pair_spaceOf_le mC mInitList ((r, c), xs)
        dsimp only at h
        dsimp only [inEnc, itemEnc, nat2Enc] at hin_len h hInitList_l
        rw [hin_len] at h
        dsimp only [mInitSt]; omega
      have hFold_sp : mFold.spaceOf ((r, c), xs) ≤ (40 * Ci + 12000) * (Lxs + (r + 1) * B + Smul) := by
        have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.pair mInitSt mUnits)
          (tmListFoldl stEnc unitEnc _ (tmSplitChunkPass ea M)) ((r, c), xs)
        have h2 := tm2Spec_pair_spaceOf_le mInitSt mUnits ((r, c), xs)
        dsimp only at h1 h2
        dsimp only [mFold, inEnc, stEnc, itemEnc, nat2Enc, d] at hin_len hInit_l hInitList_l hFold_l hFoldS_bd hUnits_l h1 h2 ⊢
        rw [hin_len] at h1 h2
        simp only [pairBitEnc_length] at h1 h2 hInit_l hFold_l
        rw [hUnits_l] at h1 h2
        have hdist : (40 * Ci + 12000) * (Lxs + (r + 1) * B + Smul) =
            (40 * Ci + 2000) * (Lxs + (r + 1) * B + Smul) + 10000 * (Lxs + (r + 1) * B + Smul) := by ring
        rw [hdist]; omega
      have hChunks_sp : (TM2Spec.comp (TM2Spec.comp mFold (TM2Spec.snd natEnc (listBitEnc itemEnc)))
          (tmListMap itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea)))).spaceOf ((r, c), xs) ≤
          (40 * Ci + 30000) * (Lxs + (r + 1) * B + Smul) := by
        have h1 := tm2Spec_comp_spaceOf_le (TM2Spec.comp mFold (TM2Spec.snd natEnc (listBitEnc itemEnc)))
          (tmListMap itemEnc (listBitEnc ea) Prod.snd (TM2Spec.snd natEnc (listBitEnc ea))) ((r, c), xs)
        have h2 := tm2Spec_comp_spaceOf_le mFold (TM2Spec.snd natEnc (listBitEnc itemEnc)) ((r, c), xs)
        rw [tm2Spec_snd_spaceOf] at h2
        dsimp only at h1 h2
        dsimp only [inEnc, stEnc, itemEnc, nat2Enc, finalChunks, d] at hin_len hFold_l hFinEnc hMapS hfc_out h1 h2 ⊢
        rw [hin_len] at h1 h2
        simp only [pairBitEnc_length] at h1 h2 hFold_l
        have hdist : (40 * Ci + 30000) * (Lxs + (r + 1) * B + Smul) =
            (40 * Ci + 12000) * (Lxs + (r + 1) * B + Smul) + 18000 * (Lxs + (r + 1) * B + Smul) := by ring
        rw [hdist]; omega
      have hdist : (100000 * Ci + 40000000) * (Lxs + (r + 1) * B + Smul) =
          100000 * (Ci * (Lxs + (r + 1) * B + Smul)) + 40000000 * (Lxs + (r + 1) * B + Smul) := by ring
      have hdist2 : (40 * Ci + 30000) * (Lxs + (r + 1) * B + Smul) =
          40 * (Ci * (Lxs + (r + 1) * B + Smul)) + 30000 * (Lxs + (r + 1) * B + Smul) := by ring
      rw [hdist]; rw [hdist2] at hChunks_sp
      dsimp only [mFold, mInitSt, mInitList, mUnits, mXs, mC, mR, mRC, inEnc, stEnc, itemEnc, nat2Enc, finalChunks, d] at hChunks_sp hIs0_s hfc_out hin_len ⊢
      rw [hin_len]
      clear hR_s hC_s hUnits_sp hInitList_sp hInitSt_sp hFold_sp hFoldS_bd hMapS hFinEnc hFold_l hInit_l hInitList_l hConsS hUnits_s hBL_s hUnits_l hD_bits hnil_i hbool hdec hCi
      omega

attribute [irreducible] tmSplitChunkPass tmListChunkFast

end PrimeFinTM2.TM2.CompressedConvolution
