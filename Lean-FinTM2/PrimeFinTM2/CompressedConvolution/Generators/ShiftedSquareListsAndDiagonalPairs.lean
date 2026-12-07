import PrimeFinTM2.CompressedConvolution.SingleConvolution.ChannelLoopAndTopLevelBounds
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve
import PrimeFinTM2.FiniteFields.BinaryExtensionFieldOperations

/-!
# Shifted Square-List & `H₃` Diagonal Generators

Provides verified `FinTM2` generators for **Proposition 1** and **Remark 4** of
`Paper/main.tex` Section 4.3:

1. **`tmOddSquaresShifted M`**: `(lo, hi) ↦ oddSquaresShifted lo hi`
   in $O((\sqrt{\mathrm{hi}} - \sqrt{\mathrm{lo}} + 2)(M(4 W) + W) + W^2)$ time and
   $O((\sqrt{\mathrm{hi}} - \sqrt{\mathrm{lo}} + 2) W + M(4 W) \cdot \mathrm{push})$ space.
2. **`tmScaledSquaresShifted M`**: `(c, (lo, hi)) ↦ scaledSquaresShifted c lo hi`
   (used for `H₁` with `c = 4` and `H₂` with `c = 2`).
3. **`tmH3ReversedSquares M`**: `(lo, hi) ↦ h3ReversedSquares lo hi` (used for `H₃`).
4. **`h3DiagPoints` & `tmH3DiagPoints M`**: enumerates all `H₃` near-diagonal pairs
   `σ' = σ` (`a^2, 4 b^2 ∈ [y_I + σ L_2, y_I + (σ + 1) L_2)`, `a ≥ 2 b`, `a^2 - 2 b^2 ∈ [X, X + L)`),
   with exact multiplicity theorem `h3DiagPoints_count` matching `nearDiagCount` in
   `h3_interval_partition` and pure-`ℕ` dyadic pair-count bound
   `h3DiagPoints_length_le : ≤ 24 * (L₂ * (Nat.log 2 (h + 1) + 2) + h + 1)`.
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.CompressedConvolution

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatISqrt tmNatDiv tmNatMod tmNatAdd tmNatSub tmNatEq tmNatLe
  tmNatLt tmNatMod2 tmRange tmListScanMap tmListFlatten tmReplicate
  tmMergeSortNat tmPrimesUpToSmall tmEvalChannelPhi

/-! ## Section 1: Shared Bit-Length & Combinator Helpers -/

lemma natEnc_len_mul_le (a b : ℕ) :
    (natEnc (a * b)).length ≤ (natEnc a).length + (natEnc b).length := by
  by_cases ha : a = 0
  · subst ha; simp [natEnc_zero]
  by_cases hb : b = 0
  · subst hb; simp [natEnc_zero]
  rw [natEnc_length, natEnc_length, natEnc_length]
  exact Nat.size_le.mpr (by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b))

lemma natEnc_len_sq_le (a : ℕ) : (natEnc (a * a)).length ≤ 2 * (natEnc a).length := by
  have := natEnc_len_mul_le a a; omega

lemma natEnc_len_sqrt_le (n : ℕ) : (natEnc (Nat.sqrt n)).length ≤ (natEnc n).length :=
  natEnc_length_mono (Nat.sqrt_le_self n)

lemma natEnc_len_log2_le (n : ℕ) : (natEnc (Nat.log 2 n)).length ≤ (natEnc n).length :=
  natEnc_length_mono (Nat.log_le_self 2 n)

lemma tmNatMul_bounds_simple
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (a b W : ℕ) (hW : 1 ≤ W) (ha : (natEnc a).length ≤ W) (hb : (natEnc b).length ≤ W) :
    (tmNatMul M).timeOf (a, b) ≤ 200 * (mulTimeBound M (2 * W) + W) ∧
    (tmNatMul M).spaceOf (a, b) ≤ 200 * (mulTimeBound M (2 * W) * maxPushCount M.tm + W) := by
  have ht := tmNatMul_timeOf_le M (a, b)
  have hs := tmNatMul_spaceOf_le M (a, b)
  dsimp only at ht hs
  have hm : M.time ((natEnc a).length + (natEnc b).length) ≤ mulTimeBound M (2 * W) :=
    le_mulTimeBound M (by omega)
  have hms : M.time ((natEnc a).length + (natEnc b).length) * maxPushCount M.tm ≤
      mulTimeBound M (2 * W) * maxPushCount M.tm :=
    Nat.mul_le_mul_right _ hm
  constructor
  · omega
  · omega

lemma listBitEnc_natEnc_length_le {xs : List ℕ} {W : ℕ}
    (hW : 1 ≤ W) (hxs : ∀ x ∈ xs, (natEnc x).length ≤ W) :
    (listBitEnc natEnc xs).length ≤ 4 * (xs.length * W) := by
  have h := listBitEnc_length_le_uniform natEnc W xs hxs
  have h1 : xs.length * (2 * W + 2) ≤ xs.length * (4 * W) := Nat.mul_le_mul_left _ (by omega)
  have h2 : xs.length * (4 * W) = 4 * (xs.length * W) := by ring
  omega

lemma tmListScanMap_const_bounds {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {g : α → β → γ}
    (Mstep : TM2Spec (pairBitEnc ea eb) (pairBitEnc ea ec) (fun p => (p.1, g p.1 p.2)))
    (ctx : α) (xs : List β) (Sctx Sx Tstep Sstep Sout : ℕ)
    (hCtx : (ea ctx).length ≤ Sctx)
    (hStep : ∀ x ∈ xs,
      (eb x).length ≤ Sx ∧
      Mstep.timeOf (ctx, x) ≤ Tstep ∧
      Mstep.spaceOf (ctx, x) ≤ Sstep ∧
      (ec (g ctx x)).length ≤ Sout) :
    let out := listScanMap (fun p => (p.1, g p.1 p.2)) ctx xs
    (tmListScanMap ea eb ec _ Mstep).timeOf (ctx, xs) ≤
      xs.length * (2 * Tstep + 24 * Sctx + 10 * Sx + 8 * Sout + 60) +
        10 * Sctx + 4 * (listBitEnc eb xs).length + 4 * (listBitEnc ec out).length + 40 ∧
    (tmListScanMap ea eb ec _ Mstep).spaceOf (ctx, xs) ≤
      Sstep + 14 * Sctx + 4 * Sx + 4 * Sout +
        3 * (listBitEnc eb xs).length + 2 * (listBitEnc ec out).length + 30 ∧
    out = xs.map (g ctx) ∧
    (listBitEnc ec out).length ≤ xs.length * (2 * Sout + 2) := by
  have hout_eq : listScanMap (fun p => (p.1, g p.1 p.2)) ctx xs = xs.map (g ctx) :=
    listScanMap_constState_eq (g := g) ctx xs
  have haux : ∀ (ls : List β), (∀ x ∈ ls, x ∈ xs) →
      listScanTime (fun p => (p.1, g p.1 p.2))
        (fun p => 2 * Mstep.timeOf p + 6 * (ea p.1).length + 8 * (eb p.2).length +
          18 * (ea p.1).length + 6 * (ec (g p.1 p.2)).length + 52) ctx ls ≤
        ls.length * (2 * Tstep + 24 * Sctx + 10 * Sx + 8 * Sout + 60) ∧
      listScanSpace (fun p => (p.1, g p.1 p.2))
        (fun p => Mstep.spaceOf p + 4 * (ea p.1).length + 2 * (eb p.2).length +
          4 * (ea p.1).length + 2 * (ec (g p.1 p.2)).length + 12) ctx ls ≤
        Sstep + 8 * Sctx + 2 * Sx + 2 * Sout + 12 ∧
      (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx ls)).length ≤
        ls.length * (2 * Sout + 2) := by
    intro ls; induction ls with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons x rest ih =>
      intro hls
      have hx := hStep x (hls x List.mem_cons_self)
      have hr := ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
      simp only [listScanTime, listScanSpace, listScanMap, List.length_cons]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (rest.length + 1) * (2 * Tstep + 24 * Sctx + 10 * Sx + 8 * Sout + 60) =
            (2 * Tstep + 24 * Sctx + 10 * Sx + 8 * Sout + 60) +
              rest.length * (2 * Tstep + 24 * Sctx + 10 * Sx + 8 * Sout + 60) := by ring
        linarith only [hx.1, hx.2.1, hx.2.2.2, hCtx, hr.1, h1]
      · refine max_le ?_ hr.2.1
        linarith only [hx.1, hx.2.2.1, hx.2.2.2, hCtx]
      · have hcons : (listBitEnc ec (g ctx x :: listScanMap (fun p => (p.1, g p.1 p.2)) ctx rest)).length =
            2 * (ec (g ctx x)).length + 2 +
              (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        have h1 : (rest.length + 1) * (2 * Sout + 2) = (2 * Sout + 2) + rest.length * (2 * Sout + 2) := by ring
        rw [hcons]; linarith only [hx.2.2.2, hr.2.2, h1]
  have hS := haux xs (fun _ h => h)
  have ht := tmListScanMap_timeOf_le ea eb ec _ Mstep (ctx, xs)
  have hs := tmListScanMap_spaceOf_le ea eb ec _ Mstep (ctx, xs)
  dsimp only at ht hs
  have hpin : (pairBitEnc ea (listBitEnc eb) (ctx, xs)).length =
      2 * (ea ctx).length + 2 + (listBitEnc eb xs).length := pairBitEnc_length _ _ _
  refine ⟨?_, ?_, hout_eq, hS.2.2⟩
  · linarith only [ht, hS.1, hpin, hCtx]
  · linarith only [hs, hS.2.1, hpin, hCtx]

/-- `tmMaxNat`: `(a, b) ↦ max a b` in linear time and space. -/
noncomputable def tmMaxNat : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => max p.1 p.2) :=
  tmSpecCongr
    (TM2Spec.cond tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc))
    (fun p => by
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)])

/-- `tmMinNat`: `(a, b) ↦ min a b` in linear time and space. -/
noncomputable def tmMinNat : TM2Spec nat2Enc natEnc (fun p : ℕ × ℕ => min p.1 p.2) :=
  tmSpecCongr
    (TM2Spec.cond tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc))
    (fun p => by
      by_cases h : p.1 ≤ p.2
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)])

lemma isLinM_tmMaxNat : IsLinM tmMaxNat := by
  refine ⟨200, fun p _ => ?_⟩
  dsimp only [tmMaxNat, nat2Enc]
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf]
  have hL : (pairBitEnc natEnc natEnc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
    pairBitEnc_length _ _ _
  have hOut : (natEnc (max p.1 p.2)).length ≤ (natEnc p.1).length + (natEnc p.2).length := by
    by_cases h : p.1 ≤ p.2
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (le_of_not_ge h)]; omega
  have hle_t := tmNatLe_timeOf_le p
  have hle_s := tmNatLe_spaceOf_le p
  have hct := tm2Spec_cond_timeOf tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p
  have hcs := tm2Spec_cond_spaceOf_le tmNatLe (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc) p
  have hbr_t : (if decide (p.1 ≤ p.2) then (TM2Spec.snd natEnc natEnc).timeOf p
      else (TM2Spec.fst natEnc natEnc).timeOf p) ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 12 := by
    split_ifs <;> simp [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf] <;> omega
  have hbr_s : (if decide (p.1 ≤ p.2) then (TM2Spec.snd natEnc natEnc).spaceOf p
      else (TM2Spec.fst natEnc natEnc).spaceOf p) ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 12 := by
    split_ifs <;> simp [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf] <;> omega
  have hfn_eq : (if decide (p.1 ≤ p.2) then p.2 else p.1) = max p.1 p.2 := by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  rw [hfn_eq] at hct hcs
  refine ⟨by omega, by omega, by omega⟩

lemma isLinM_tmMinNat : IsLinM tmMinNat := by
  refine ⟨200, fun p _ => ?_⟩
  dsimp only [tmMinNat, nat2Enc]
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf]
  have hL : (pairBitEnc natEnc natEnc p).length = 2 * (natEnc p.1).length + 2 + (natEnc p.2).length :=
    pairBitEnc_length _ _ _
  have hOut : (natEnc (min p.1 p.2)).length ≤ (natEnc p.1).length + (natEnc p.2).length := by
    by_cases h : p.1 ≤ p.2
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (le_of_not_ge h)]; omega
  have hle_t := tmNatLe_timeOf_le p
  have hle_s := tmNatLe_spaceOf_le p
  have hct := tm2Spec_cond_timeOf tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
  have hcs := tm2Spec_cond_spaceOf_le tmNatLe (TM2Spec.fst natEnc natEnc) (TM2Spec.snd natEnc natEnc) p
  have hbr_t : (if decide (p.1 ≤ p.2) then (TM2Spec.fst natEnc natEnc).timeOf p
      else (TM2Spec.snd natEnc natEnc).timeOf p) ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 12 := by
    split_ifs <;> simp [tm2Spec_fst_timeOf, tm2Spec_snd_timeOf] <;> omega
  have hbr_s : (if decide (p.1 ≤ p.2) then (TM2Spec.fst natEnc natEnc).spaceOf p
      else (TM2Spec.snd natEnc natEnc).spaceOf p) ≤ 4 * (natEnc p.1).length + 4 * (natEnc p.2).length + 12 := by
    split_ifs <;> simp [tm2Spec_fst_spaceOf, tm2Spec_snd_spaceOf] <;> omega
  have hfn_eq : (if decide (p.1 ≤ p.2) then p.1 else p.2) = min p.1 p.2 := by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  rw [hfn_eq] at hct hcs
  refine ⟨by omega, by omega, by omega⟩

attribute [irreducible] tmMaxNat tmMinNat

/-- Singleton list wrapper `x ↦ [x]` over `ea`. -/
noncomputable def tmListSingleton {α : Type} (ea : α → List Bool) :
    TM2Spec ea (listBitEnc ea) (fun x => [x]) :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id ea) (TM2Spec.const ea (listBitEnc ea) [])) (tmListCons ea))
    (fun _ => rfl)

lemma isLinM_tmListSingleton {α : Type} (ea : α → List Bool) :
    IsLinM (tmListSingleton ea) := by
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons ea
  refine ⟨20 * Cc + 500, fun x _ => ?_⟩
  dsimp only [tmListSingleton]
  rw [tmSpecCongr_timeOf, tmSpecCongr_spaceOf]
  have hNil : (listBitEnc ea ([] : List α)).length = 0 := rfl
  have hSing : (listBitEnc ea [x]).length = 2 * (ea x).length + 2 := by
    simp [listBitEnc_length]
  have ⟨hId_t, hId_s⟩ := tm_id_ts ea x le_rfl
  have ⟨hC_t, hC_s⟩ := tm_const_ts ea (listBitEnc ea) [] x le_rfl (le_of_eq hNil)
  have ⟨hP_t, hP_s, hP_o⟩ := tm_pair_ts (TM2Spec.id ea) (TM2Spec.const ea (listBitEnc ea) []) x
    hId_t hId_s hC_t hC_s le_rfl le_rfl (le_of_eq hNil)
  have hc := hCc (x, []) trivial; dsimp only at hc
  have hpin : (pairBitEnc ea (listBitEnc ea) (x, [])).length = 2 * (ea x).length + 2 := by
    rw [pairBitEnc_length, hNil]
  have hct : (tmListCons ea).timeOf (x, []) ≤ Cc * (2 * (ea x).length + 3) := by
    rw [hpin] at hc; exact hc.1
  have hcs : (tmListCons ea).spaceOf (x, []) ≤ Cc * (2 * (ea x).length + 3) := by
    rw [hpin] at hc; exact hc.2.1
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListCons ea) x hP_t hP_s hct hcs le_rfl hP_o (le_of_eq hSing)
  have hm1 : Cc * (2 * (ea x).length + 3) ≤ 3 * Cc * ((ea x).length + 1) := by
    have : 2 * (ea x).length + 3 ≤ 3 * ((ea x).length + 1) := by omega
    calc Cc * (2 * (ea x).length + 3) ≤ Cc * (3 * ((ea x).length + 1)) := Nat.mul_le_mul_left _ this
      _ = 3 * Cc * ((ea x).length + 1) := by ring
  have hrew : (20 * Cc + 500) * ((ea x).length + 1) =
      20 * (Cc * ((ea x).length + 1)) + 500 * ((ea x).length + 1) := by ring
  have hrew2 : 3 * Cc * ((ea x).length + 1) = 3 * (Cc * ((ea x).length + 1)) := by ring
  refine ⟨by linarith only [hAll_t, hm1, hrew, hrew2],
          by linarith only [hAll_s, hm1, hrew, hrew2],
          by rw [hSing]; omega⟩

attribute [irreducible] tmListSingleton

private lemma tmSpecCongr_timeOf_le {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (M : TM2Spec ea eb f) (h : ∀ a, f a = g a) (a : α) {k : ℕ} (hk : M.timeOf a ≤ k) :
    (tmSpecCongr M h).timeOf a ≤ k := hk

private lemma tmSpecCongr_spaceOf_le {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (M : TM2Spec ea eb f) (h : ∀ a, f a = g a) (a : α) {k : ℕ} (hk : M.spaceOf a ≤ k) :
    (tmSpecCongr M h).spaceOf a ≤ k := hk


lemma tm_cond_ts3 {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {c : α → Bool} {f1 f2 : α → β}
    (Mc : TM2Spec ea boolBitEnc c) (M1 : TM2Spec ea eb f1) (M2 : TM2Spec ea eb f2)
    (a : α) {tc sc t1 s1 t2 s2 inL outL : ℕ}
    (htc : Mc.timeOf a ≤ tc) (hsc : Mc.spaceOf a ≤ sc)
    (ht1 : M1.timeOf a ≤ t1) (hs1 : M1.spaceOf a ≤ s1)
    (ht2 : M2.timeOf a ≤ t2) (hs2 : M2.spaceOf a ≤ s2)
    (hin : (ea a).length ≤ inL)
    (ho1 : (eb (f1 a)).length ≤ outL) (ho2 : (eb (f2 a)).length ≤ outL) :
    (TM2Spec.cond Mc M1 M2).timeOf a ≤ 2 * tc + 2 * (t1 + t2) + 6 * inL + 4 * outL + 20 ∧
    (TM2Spec.cond Mc M1 M2).spaceOf a ≤ sc + s1 + s2 + 3 * inL + 2 * outL + 1 ∧
    (eb (if c a then f1 a else f2 a)).length ≤ outL := by
  have ht := tm2Spec_cond_timeOf Mc M1 M2 a
  have hs := tm2Spec_cond_spaceOf_le Mc M1 M2 a
  cases hc : c a <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at ht hs ⊢ <;>
    exact ⟨by omega, by omega, by assumption⟩

lemma filterMap_ite_eq_map_flatten {α β : Type} (xs : List α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    xs.filterMap (fun a => if p a then some (f a) else none) =
      (xs.map (fun a => if p a then [f a] else [])).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filterMap_cons, List.map_cons, List.flatten_cons]
    by_cases h : p a <;> simp [h, ih]

lemma filterMap_length_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp <;> omega

/-! ## Section 2: `tmOddSquaresShifted` -/

private def oddSqStepFn (ctx : ℕ × (ℕ × ℕ)) (d : ℕ) : List ℕ :=
  let lo := ctx.1; let hi := ctx.2.1; let a := ctx.2.2 + d
  let a2 := a * a
  if decide (a % 2 = 1) then
    if decide (lo ≤ a2) then
      if decide (a2 < hi) then [a2 - lo] else []
    else []
  else []

private lemma oddSquaresShifted_eq_flatten (lo hi : ℕ) :
    oddSquaresShifted lo hi =
      (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, oddSqStepFn p.1 p.2))
        (lo, (hi, Nat.sqrt lo)) (List.range (Nat.sqrt hi + 1 - Nat.sqrt lo + 1))).flatten := by
  rw [listScanMap_constState_eq]
  unfold oddSquaresShifted
  rw [List.filterMap_map]; dsimp only [Function.comp_def]; rw [filterMap_ite_eq_map_flatten]
  congr 1; apply List.map_congr_left
  intro d _
  unfold oddSqStepFn; dsimp only
  have hsq : (Nat.sqrt lo + d) ^ 2 = (Nat.sqrt lo + d) * (Nat.sqrt lo + d) := sq _
  rw [hsq]
  by_cases h1 : (Nat.sqrt lo + d) % 2 = 1 <;>
    by_cases h2 : lo ≤ (Nat.sqrt lo + d) * (Nat.sqrt lo + d) <;>
    by_cases h3 : (Nat.sqrt lo + d) * (Nat.sqrt lo + d) < hi <;>
    simp [h1, h2, h3]

private noncomputable def tmOddSqStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat3Enc natEnc) (pairBitEnc nat3Enc (listBitEnc natEnc))
      (fun p => (p.1, oddSqStepFn p.1 p.2)) :=
  let eIn := pairBitEnc nat3Enc natEnc
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mD := TM2Spec.snd nat3Enc natEnc
  let mLo := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mHiSt := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mHi := TM2Spec.comp mHiSt (TM2Spec.fst natEnc natEnc)
  let mSt := TM2Spec.comp mHiSt (TM2Spec.snd natEnc natEnc)
  let mA := TM2Spec.comp (TM2Spec.pair mSt mD) tmNatAdd
  let mA2 := TM2Spec.comp (TM2Spec.pair mA mA) (tmNatMul M)
  let mOdd := TM2Spec.comp mA tmNatMod2
  let mLoLe := TM2Spec.comp (TM2Spec.pair mLo mA2) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair mA2 mHi) tmNatLt
  let mVal := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mA2 mLo) tmNatSub) (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  let mRes := TM2Spec.cond mOdd (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil
  tmSpecCongr (TM2Spec.pair mCtx mRes) (fun _ => rfl)

/-- `TM2Spec` generating `oddSquaresShifted lo hi` (`{a^2 - lo : a odd, lo ≤ a^2 < hi}`). -/
noncomputable def tmOddSquaresShifted
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (listBitEnc natEnc) (fun p : ℕ × ℕ => oddSquaresShifted p.1 p.2) :=
  let mLo := TM2Spec.fst natEnc natEnc
  let mHi := TM2Spec.snd natEnc natEnc
  let mASt := TM2Spec.comp mLo tmNatISqrt
  let mAEnd := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mHi tmNatISqrt) (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mAEnd mASt) tmNatSub)
    (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mCtx := TM2Spec.pair mLo (TM2Spec.pair mHi mASt)
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmOddSqStep M))
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten natEnc)) (fun p => (oddSquaresShifted_eq_flatten p.1 p.2).symm)

private lemma tmOddSqStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (lo hi aSt d W : ℕ), 1 ≤ W →
      (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      (natEnc aSt).length ≤ W → (natEnc d).length ≤ 2 * W →
      (natEnc (aSt + d)).length ≤ 2 * W →
      (tmOddSqStep M).timeOf ((lo, (hi, aSt)), d) ≤ C * (mulTimeBound M (4 * W) + W) ∧
      (tmOddSqStep M).spaceOf ((lo, (hi, aSt)), d) ≤ C * (mulTimeBound M (4 * W) * maxPushCount M.tm + W) ∧
      (listBitEnc natEnc (oddSqStepFn (lo, (hi, aSt)) d)).length ≤ 10 * W := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 9 * C0, fun lo hi aSt d W hW hlo hhi hst hd haL => ?_⟩
  set ctx := (lo, (hi, aSt)); set q := (ctx, d); set a := aSt + d; set a2 := a * a
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  have ha2L : (natEnc a2).length ≤ 4 * W := by dsimp only [a2]; have := natEnc_len_sq_le a; omega
  have hvalL : (natEnc (a2 - lo)).length ≤ 4 * W := le_trans (natEnc_length_sub_le a2 lo) ha2L
  have hctxL : (nat3Enc ctx).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (lo, (hi, aSt))
    have h2 := pairBitEnc_length natEnc natEnc (hi, aSt)
    dsimp only [nat3Enc, nat2Enc, ctx] at h1 h2 ⊢; omega
  have hhiStL : (nat2Enc (hi, aSt)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 22 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hOutL : (listBitEnc natEnc (oddSqStepFn ctx d)).length ≤ 10 * W := by
    unfold oddSqStepFn; dsimp only [ctx]
    split_ifs
    · simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change 2 * (natEnc (a2 - lo)).length + 2 ≤ 10 * W; omega
    · simp [listBitEnc]
    · simp [listBitEnc]
    · simp [listBitEnc]
  have hResOut : (listBitEnc natEnc [a2 - lo]).length ≤ 10 * W := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
  have hW_C0T : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ (by omega))
  have hTm_C0T : Tm ≤ C0 * (Tm + W) := le_trans (Nat.le_add_right Tm W) (Nat.le_mul_of_pos_left _ (by omega))
  have hC0W_T : C0 * W ≤ C0 * (Tm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Tm)
  have hW_C0S : W ≤ C0 * (Sm + W) := le_trans (Nat.le_add_left W Sm) (Nat.le_mul_of_pos_left _ (by omega))
  have hSm_C0S : Sm ≤ C0 * (Sm + W) := le_trans (Nat.le_add_right Sm W) (Nat.le_mul_of_pos_left _ (by omega))
  have hC0W_S : C0 * W ≤ C0 * (Sm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Sm)
  have hadd_t : tmNatAdd.timeOf (aSt, d) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (aSt, d); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (aSt, d) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (aSt, d); dsimp only at h; omega
  have hmul := tmNatMul_bounds_simple M a a (2 * W) (by omega) haL haL
  have hmul_t : (tmNatMul M).timeOf (a, a) ≤ 400 * (Tm + W) := by
    have h4 : 2 * (2 * W) = 4 * W := by ring
    rw [h4] at hmul; linarith only [hmul.1]
  have hmul_s : (tmNatMul M).spaceOf (a, a) ≤ 400 * (Sm + W) := by
    have h4 : 2 * (2 * W) = 4 * W := by ring
    rw [h4] at hmul; dsimp only [Sm, Tm]; omega
  have hmod2_t : tmNatMod2.timeOf a ≤ 20 * W := by have h := tmNatMod2_timeOf_le a; omega
  have hmod2_s : tmNatMod2.spaceOf a ≤ 20 * W := by have h := tmNatMod2_spaceOf_le a; omega
  have hle_t : tmNatLe.timeOf (lo, a2) ≤ 100 * W := by have h := tmNatLe_timeOf_le (lo, a2); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (lo, a2) ≤ 100 * W := by have h := tmNatLe_spaceOf_le (lo, a2); dsimp only at h; omega
  have hlt_t : tmNatLt.timeOf (a2, hi) ≤ 100 * W := by have h := tmNatLt_timeOf_le (a2, hi); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (a2, hi) ≤ 100 * W := by have h := tmNatLt_spaceOf_le (a2, hi); dsimp only at h; omega
  have hsub_t : tmNatSub.timeOf (a2, lo) ≤ 120 * W := by have h := tmNatSub_timeOf_le (a2, lo); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (a2, lo) ≤ 120 * W := by have h := tmNatSub_spaceOf_le (a2, lo); dsimp only at h; omega
  have hsg := hCs (a2 - lo) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf (a2 - lo) ≤ 5 * (C0 * W) := by
    have h1 : Cs * ((natEnc (a2 - lo)).length + 1) ≤ C0 * (5 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (5 * W) = 5 * (C0 * W) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf (a2 - lo) ≤ 5 * (C0 * W) := by
    have h1 : Cs * ((natEnc (a2 - lo)).length + 1) ≤ C0 * (5 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (5 * W) = 5 * (C0 * W) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat3Enc natEnc
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mD := TM2Spec.snd nat3Enc natEnc
  let mLo := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mHiSt := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mHi := TM2Spec.comp mHiSt (TM2Spec.fst natEnc natEnc)
  let mSt := TM2Spec.comp mHiSt (TM2Spec.snd natEnc natEnc)
  let mA := TM2Spec.comp (TM2Spec.pair mSt mD) tmNatAdd
  let mA2 := TM2Spec.comp (TM2Spec.pair mA mA) (tmNatMul M)
  let mOdd := TM2Spec.comp mA tmNatMod2
  let mLoLe := TM2Spec.comp (TM2Spec.pair mLo mA2) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair mA2 mHi) tmNatLt
  let mVal := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mA2 mLo) tmNatSub) (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat3Enc natEnc q hctxL hd
  have ⟨hD_t, hD_s⟩ := tm_snd_ts nat3Enc natEnc q hctxL hd
  have ⟨hLof_t, hLof_s⟩ := tm_fst_ts natEnc nat2Enc ctx hlo hhiStL
  have ⟨hHSf_t, hHSf_s⟩ := tm_snd_ts natEnc nat2Enc ctx hlo hhiStL
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hLof_t hLof_s hInL hctxL hlo
  have ⟨hHS_t, hHS_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hHSf_t hHSf_s hInL hctxL hhiStL
  have ⟨hHif_t, hHif_s⟩ := tm_fst_ts natEnc natEnc (hi, aSt) hhi hst
  have ⟨hStf_t, hStf_s⟩ := tm_snd_ts natEnc natEnc (hi, aSt) hhi hst
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts mHiSt (TM2Spec.fst _ _) q hHS_t hHS_s hHif_t hHif_s hInL hhiStL hhi
  have ⟨hSt_t, hSt_s⟩ := tm_comp_ts mHiSt (TM2Spec.snd _ _) q hHS_t hHS_s hStf_t hStf_s hInL hhiStL hst
  have ⟨hAp_t, hAp_s, hAp_o⟩ := tm_pair_ts mSt mD q hSt_t hSt_s hD_t hD_s hInL hst hd
  have ⟨hA_t, hA_s⟩ := tm_comp_ts _ tmNatAdd q hAp_t hAp_s hadd_t hadd_s hInL hAp_o haL
  have ⟨hA2p_t, hA2p_s, hA2p_o⟩ := tm_pair_ts mA mA q hA_t hA_s hA_t hA_s hInL haL haL
  have ⟨hA2_t, hA2_s⟩ := tm_comp_ts _ (tmNatMul M) q hA2p_t hA2p_s hmul_t hmul_s hInL hA2p_o ha2L
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hOdd_t, hOdd_s⟩ := tm_comp_ts mA tmNatMod2 q hA_t hA_s hmod2_t hmod2_s hInL haL (hbL _)
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts mLo mA2 q hLo_t hLo_s hA2_t hA2_s hInL hlo ha2L
  have ⟨hLoLe_t, hLoLe_s⟩ := tm_comp_ts _ tmNatLe q hLp_t hLp_s hle_t hle_s hInL hLp_o (hbL _)
  have ⟨hHp_t, hHp_s, hHp_o⟩ := tm_pair_ts mA2 mHi q hA2_t hA2_s hHi_t hHi_s hInL ha2L hhi
  have ⟨hLtHi_t, hLtHi_s⟩ := tm_comp_ts _ tmNatLt q hHp_t hHp_s hlt_t hlt_s hInL hHp_o (hbL _)
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts mA2 mLo q hA2_t hA2_s hLo_t hLo_s hInL ha2L hlo
  have ⟨hSub_t, hSub_s⟩ := tm_comp_ts _ tmNatSub q hSp_t hSp_s hsub_t hsub_s hInL hSp_o hvalL
  have ⟨hVal_t, hVal_s⟩ := tm_comp_ts _ (tmListSingleton natEnc) q hSub_t hSub_s hsg_t hsg_s hInL hvalL hResOut
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] q hInL hNilL
  have hNilW : (listBitEnc natEnc ([] : List ℕ)).length ≤ 10 * W := le_trans hNilL (by omega)
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mLtHi mVal mNil q hLtHi_t hLtHi_s hVal_t hVal_s hNil_t hNil_s hInL hResOut hNilW
  have ⟨hC2_t, hC2_s, hC2_o⟩ := tm_cond_ts3 mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil q hLoLe_t hLoLe_s hC1_t hC1_s hNil_t hNil_s hInL hC1_o hNilW
  let mRes := TM2Spec.cond mOdd (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil
  have ⟨hRes_t, hRes_s, hRes_o⟩ := tm_cond_ts3 mOdd (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil q hOdd_t hOdd_s hC2_t hC2_s hNil_t hNil_s hInL hC2_o hNilW
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRes q hCx_t hCx_s hRes_t hRes_s hInL hctxL hRes_o
  have hmT : 10 ^ 9 * C0 * (Tm + W) = 10 ^ 9 * (C0 * (Tm + W)) := by ring
  have hmS : 10 ^ 9 * C0 * (Sm + W) = 10 ^ 9 * (C0 * (Sm + W)) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (TM2Spec.pair mCtx mRes).timeOf q ≤ 10 ^ 9 * C0 * (Tm + W); linarith only [hAll_t, hW_C0T, hTm_C0T, hC0W_T, hW, hmT]
  · change (TM2Spec.pair mCtx mRes).spaceOf q ≤ 10 ^ 9 * C0 * (Sm + W); linarith only [hAll_s, hW_C0S, hSm_C0S, hC0W_S, hW, hmS]

attribute [irreducible] tmOddSqStep

lemma oddSquaresShifted_length_le (lo hi : ℕ) :
    (oddSquaresShifted lo hi).length ≤ Nat.sqrt hi - Nat.sqrt lo + 2 := by
  unfold oddSquaresShifted
  refine le_trans (filterMap_length_le _ _) ?_
  simp only [List.length_map, List.length_range]; omega

/-- Complexity bounds for `tmOddSquaresShifted M`. -/
theorem tmOddSquaresShifted_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (lo hi W : ℕ), 1 ≤ W →
      (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      let cnt := Nat.sqrt hi - Nat.sqrt lo + 2
      (tmOddSquaresShifted M).timeOf (lo, hi) ≤ C * (cnt * (mulTimeBound M (4 * W) + W) + W ^ 2) ∧
      (tmOddSquaresShifted M).spaceOf (lo, hi) ≤ C * (cnt * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (oddSquaresShifted lo hi)).length ≤ 4 * (cnt * W) := by
  obtain ⟨Cst, hCst⟩ := tmOddSqStep_bounds M
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cst + Crng + Cfl + 1
  refine ⟨10 ^ 14 * C0, fun lo hi W hW hlo hhi => ?_⟩
  set aSt := Nat.sqrt lo; set aEnd := Nat.sqrt hi + 1; set count := aEnd - aSt + 1
  set cnt := Nat.sqrt hi - Nat.sqrt lo + 2
  have hcnt_le : count ≤ cnt := by dsimp only [count, aEnd, aSt, cnt]; omega
  have hcnt1 : 1 ≤ cnt := by omega
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  set BT := cnt * (Tm + W) + W ^ 2; set BS := cnt * W + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hcntW_BT : cnt * W ≤ BT := le_trans (Nat.mul_le_mul_left cnt (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hcnt1) (by dsimp only [BS]; omega)
  have hcntW_BS : cnt * W ≤ BS := by dsimp only [BS]; omega
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCst_C : Cst ≤ C0 := by dsimp only [C0]; omega
  have hCrng_C : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have haStL : (natEnc aSt).length ≤ W := le_trans (natEnc_len_sqrt_le lo) hlo
  have hsqrtHiL : (natEnc (Nat.sqrt hi)).length ≤ W := le_trans (natEnc_len_sqrt_le hi) hhi
  have haEndL : (natEnc aEnd).length ≤ 2 * W := by
    dsimp only [aEnd]; have := natEnc_length_add_le (Nat.sqrt hi) 1; rw [natEnc_length_one] at this; omega
  have hsubL : (natEnc (aEnd - aSt)).length ≤ 2 * W := le_trans (natEnc_length_sub_le _ _) haEndL
  have hcntL : (natEnc count).length ≤ 3 * W := by
    dsimp only [count]; have := natEnc_length_add_le (aEnd - aSt) 1; rw [natEnc_length_one] at this; omega
  have hInL : (nat2Enc (lo, hi)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (listBitEnc natEnc (oddSquaresShifted lo hi)).length ≤ 4 * (cnt * W) := by
    have hmem : ∀ x ∈ oddSquaresShifted lo hi, (natEnc x).length ≤ W := by
      intro x hx
      rcases (oddSquaresShifted_mem_iff lo hi x).mp hx with ⟨a, _, _, hlt, rfl⟩
      exact le_trans (natEnc_length_mono (by omega : a ^ 2 - lo ≤ hi)) hhi
    have h1 := listBitEnc_natEnc_length_le hW hmem
    have h2 := oddSquaresShifted_length_le lo hi
    have h3 : (oddSquaresShifted lo hi).length * W ≤ cnt * W := Nat.mul_le_mul_right W h2
    linarith only [h1, h3]
  set ctx := (lo, (hi, aSt))
  have hctxL : (nat3Enc ctx).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (lo, (hi, aSt))
    have h2 := pairBitEnc_length natEnc natEnc (hi, aSt)
    dsimp only [nat3Enc, nat2Enc, ctx] at h1 h2 ⊢; omega
  have hStep : ∀ d ∈ List.range count,
      (natEnc d).length ≤ 2 * W ∧
      (tmOddSqStep M).timeOf (ctx, d) ≤ Cst * (Tm + W) ∧
      (tmOddSqStep M).spaceOf (ctx, d) ≤ Cst * (Sm + W) ∧
      (listBitEnc natEnc (oddSqStepFn ctx d)).length ≤ 10 * W := by
    intro d hd
    have hd_lt : d < count := List.mem_range.mp hd
    have hd_le : aSt + d ≤ aEnd ∨ aEnd < aSt := by dsimp only [count, aEnd, aSt] at hd_lt ⊢; omega
    have haL : (natEnc (aSt + d)).length ≤ 2 * W := by
      rcases hd_le with hle | hgt
      · exact le_trans (natEnc_length_mono hle) haEndL
      · have hd0 : d = 0 := by dsimp only [count] at hd_lt; omega
        subst hd0; simp only [add_zero]; omega
    have hdL : (natEnc d).length ≤ 2 * W := le_trans (natEnc_length_mono (Nat.le_add_left d aSt)) haL
    have h := hCst lo hi aSt d W hW hlo hhi haStL hdL haL
    exact ⟨hdL, h.1, h.2.1, h.2.2⟩
  have hRng := hCrng count trivial; dsimp only at hRng
  have hRngSz : (count + 1) * ((natEnc count).length + 1) ≤ 8 * (cnt * W) := by
    have h1 : count + 1 ≤ 2 * cnt := by omega
    have h2 : (natEnc count).length + 1 ≤ 4 * W := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (2 * cnt) * (4 * W) = 8 * (cnt * W) := by ring
    omega
  have hRng_t : tmRange.timeOf count ≤ 8 * (C0 * BT) := by
    have h1 : Crng * (8 * (cnt * W)) ≤ C0 * (8 * BT) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BT])
    have h2 : C0 * (8 * BT) = 8 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf count ≤ 8 * (C0 * BS) := by
    have h1 : Crng * (8 * (cnt * W)) ≤ C0 * (8 * BS) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BS])
    have h2 : C0 * (8 * BS) = 8 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRngL : (listBitEnc natEnc (List.range count)).length ≤ 8 * (cnt * W) := by
    have hmem : ∀ d ∈ List.range count, (natEnc d).length ≤ 2 * W := fun d hd => (hStep d hd).1
    have h1 := listBitEnc_natEnc_length_le (by omega : 1 ≤ 2 * W) hmem
    rw [List.length_range] at h1
    have h2 : count * (2 * W) ≤ cnt * (2 * W) := Nat.mul_le_mul_right _ hcnt_le
    have h3 : 4 * (cnt * (2 * W)) = 8 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM := tmListScanMap_const_bounds (tmOddSqStep M) ctx (List.range count)
    (9 * W) (2 * W) (Cst * (Tm + W)) (Cst * (Sm + W)) (10 * W) hctxL hStep
  dsimp only at hSM
  set rows := listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, oddSqStepFn p.1 p.2)) ctx (List.range count)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 22 * (cnt * W) := by
    have h1 := hSM.2.2.2
    rw [List.length_range] at h1
    have h2 : count * (2 * (10 * W) + 2) ≤ cnt * (22 * W) := Nat.mul_le_mul hcnt_le (by omega)
    have h3 : cnt * (22 * W) = 22 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM_t : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmOddSqStep M)).timeOf (ctx, List.range count) ≤
      1200 * (C0 * BT) := by
    have h1 := hSM.1
    rw [List.length_range] at h1
    have h2 : count * (2 * (Cst * (Tm + W)) + 24 * (9 * W) + 10 * (2 * W) + 8 * (10 * W) + 60) ≤
        500 * (C0 * (cnt * (Tm + W))) := by
      have ha : 2 * (Cst * (Tm + W)) + 24 * (9 * W) + 10 * (2 * W) + 8 * (10 * W) + 60 ≤ 500 * (C0 * (Tm + W)) := by
        have h_cst : Cst * (Tm + W) ≤ C0 * (Tm + W) := Nat.mul_le_mul_right _ hCst_C
        have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cst, h_w, hW]
      have hb := Nat.mul_le_mul hcnt_le ha
      have hc : cnt * (500 * (C0 * (Tm + W))) = 500 * (C0 * (cnt * (Tm + W))) := by ring
      omega
    have h3 : C0 * (cnt * (Tm + W)) ≤ C0 * BT := Nat.mul_le_mul_left C0 (by dsimp only [BT]; omega)
    linarith only [h1, h2, h3, hRngL, hRowsL, hW_BT, hcntW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmOddSqStep M)).spaceOf (ctx, List.range count) ≤
      800 * (C0 * BS) := by
    have h1 := hSM.2.1
    have h2 : Cst * (Sm + W) ≤ 2 * (C0 * BS) := by
      have : Cst * (Sm + W) ≤ C0 * (2 * BS) := Nat.mul_le_mul hCst_C (by linarith only [hSm_BS, hW_BS])
      have : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [h1, h2, hRngL, hRowsL, hW_BS, hcntW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 23 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (23 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BT, h1_BT])
    have h2 : C0 * (23 * BT) = 23 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 23 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (23 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BS, h1_BS])
    have h2 : C0 * (23 * BS) = 23 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hsq1_t : tmNatISqrt.timeOf lo ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le lo
    have h1 : ((natEnc lo).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq1_s : tmNatISqrt.spaceOf lo ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le lo; omega
  have hsq2_t : tmNatISqrt.timeOf hi ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le hi
    have h1 : ((natEnc hi).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq2_s : tmNatISqrt.spaceOf hi ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le hi; omega
  have hadd1_t : tmNatAdd.timeOf (Nat.sqrt hi, 1) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (Nat.sqrt hi, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd1_s : tmNatAdd.spaceOf (Nat.sqrt hi, 1) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (Nat.sqrt hi, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hsub1_t : tmNatSub.timeOf (aEnd, aSt) ≤ 100 * W := by have h := tmNatSub_timeOf_le (aEnd, aSt); dsimp only at h; omega
  have hsub1_s : tmNatSub.spaceOf (aEnd, aSt) ≤ 100 * W := by have h := tmNatSub_spaceOf_le (aEnd, aSt); dsimp only at h; omega
  have hadd2_t : tmNatAdd.timeOf (aEnd - aSt, 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (aEnd - aSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd2_s : tmNatAdd.spaceOf (aEnd - aSt, 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (aEnd - aSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  -- Submachines of `tmOddSquaresShifted M`:
  let mLo := TM2Spec.fst natEnc natEnc
  let mHi := TM2Spec.snd natEnc natEnc
  let mASt := TM2Spec.comp mLo tmNatISqrt
  let mAEnd := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mHi tmNatISqrt) (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mAEnd mASt) tmNatSub)
    (TM2Spec.const nat2Enc natEnc 1)) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mCtx := TM2Spec.pair mLo (TM2Spec.pair mHi mASt)
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmOddSqStep M))
  have ⟨hLo_t, hLo_s⟩ := tm_fst_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hHi_t, hHi_s⟩ := tm_snd_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hASt_t, hASt_s⟩ := tm_comp_ts mLo tmNatISqrt (lo, hi) hLo_t hLo_s hsq1_t hsq1_s hInL hlo haStL
  have ⟨hSHi_t, hSHi_s⟩ := tm_comp_ts mHi tmNatISqrt (lo, hi) hHi_t hHi_s hsq2_t hsq2_s hInL hhi hsqrtHiL
  have ⟨h1_t, h1_s⟩ := tm_const_ts nat2Enc natEnc 1 (lo, hi) hInL h1L
  have ⟨hAEndP_t, hAEndP_s, hAEndP_o⟩ := tm_pair_ts _ _ (lo, hi) hSHi_t hSHi_s h1_t h1_s hInL hsqrtHiL h1L
  have ⟨hAEnd_t, hAEnd_s⟩ := tm_comp_ts _ tmNatAdd (lo, hi) hAEndP_t hAEndP_s hadd1_t hadd1_s hInL hAEndP_o haEndL
  have ⟨hSubP_t, hSubP_s, hSubP_o⟩ := tm_pair_ts mAEnd mASt (lo, hi) hAEnd_t hAEnd_s hASt_t hASt_s hInL haEndL haStL
  have ⟨hSub_t, hSub_s⟩ := tm_comp_ts _ tmNatSub (lo, hi) hSubP_t hSubP_s hsub1_t hsub1_s hInL hSubP_o hsubL
  have ⟨hCntP_t, hCntP_s, hCntP_o⟩ := tm_pair_ts _ _ (lo, hi) hSub_t hSub_s h1_t h1_s hInL hsubL h1L
  have ⟨hCnt_t, hCnt_s⟩ := tm_comp_ts _ tmNatAdd (lo, hi) hCntP_t hCntP_s hadd2_t hadd2_s hInL hCntP_o hcntL
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mCnt tmRange (lo, hi) hCnt_t hCnt_s hRng_t hRng_s hInL hcntL hRngL
  have ⟨hHiSt_t, hHiSt_s, hHiSt_o⟩ := tm_pair_ts mHi mASt (lo, hi) hHi_t hHi_s hASt_t hASt_s hInL hhi haStL
  have ⟨hCx_t, hCx_s, hCx_o⟩ := tm_pair_ts mLo _ (lo, hi) hLo_t hLo_s hHiSt_t hHiSt_s hInL hlo hHiSt_o
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mCtx mRng (lo, hi) hCx_t hCx_s hRg_t hRg_s hInL hCx_o hRngL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmOddSqStep M)) (lo, hi)
    hScP_t hScP_s hSM_t hSM_s hInL hScP_o hRowsL
  have hOutL' : (listBitEnc natEnc rows.flatten).length ≤ 4 * (cnt * W) := by
    rw [← oddSquaresShifted_eq_flatten lo hi]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) (lo, hi)
    hSc_t hSc_s hFl_t hFl_s hInL hRowsL hOutL'
  have hmT : 10 ^ 14 * C0 * BT = 10 ^ 14 * (C0 * BT) := by ring
  have hmS : 10 ^ 14 * C0 * BS = 10 ^ 14 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).timeOf (lo, hi) ≤ 10 ^ 14 * C0 * BT
    linarith only [hAll_t, hW_BT, hW2_BT, hcntW_BT, hBT_C, h1_BT, hmT]
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).spaceOf (lo, hi) ≤ 10 ^ 14 * C0 * BS
    linarith only [hAll_s, hW_BS, hcntW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmOddSquaresShifted

/-! ## Section 3: `tmScaledSquaresShifted` & `tmH3ReversedSquares` -/

private def scaledSqStepFn (ctx : ℕ × (ℕ × (ℕ × ℕ))) (d : ℕ) : List ℕ :=
  let c := ctx.1; let lo := ctx.2.1; let hi := ctx.2.2.1; let b := ctx.2.2.2 + d
  let cb2 := c * (b * b)
  if decide (1 ≤ b) then
    if decide (lo ≤ cb2) then
      if decide (cb2 < hi) then [cb2 - lo] else []
    else []
  else []

private lemma scaledSquaresShifted_eq_flatten (c lo hi : ℕ) :
    scaledSquaresShifted c lo hi =
      (listScanMap (fun p : (ℕ × (ℕ × (ℕ × ℕ))) × ℕ => (p.1, scaledSqStepFn p.1 p.2))
        (c, (lo, (hi, max 1 (Nat.sqrt (lo / max 1 c)))))
        (List.range (Nat.sqrt hi + 1 - max 1 (Nat.sqrt (lo / max 1 c)) + 1))).flatten := by
  rw [listScanMap_constState_eq]
  unfold scaledSquaresShifted
  rw [List.filterMap_map]; dsimp only [Function.comp_def]; rw [filterMap_ite_eq_map_flatten]
  congr 1; apply List.map_congr_left
  intro d _
  unfold scaledSqStepFn; dsimp only
  have hsq : (max 1 (Nat.sqrt (lo / max 1 c)) + d) ^ 2 =
      (max 1 (Nat.sqrt (lo / max 1 c)) + d) * (max 1 (Nat.sqrt (lo / max 1 c)) + d) := sq _
  rw [hsq]
  by_cases h1 : 1 ≤ max 1 (Nat.sqrt (lo / max 1 c)) + d <;>
    by_cases h2 : lo ≤ c * ((max 1 (Nat.sqrt (lo / max 1 c)) + d) * (max 1 (Nat.sqrt (lo / max 1 c)) + d)) <;>
    by_cases h3 : c * ((max 1 (Nat.sqrt (lo / max 1 c)) + d) * (max 1 (Nat.sqrt (lo / max 1 c)) + d)) < hi <;>
    simp [h1, h2, h3]

private abbrev nat4R := ℕ × (ℕ × (ℕ × ℕ))
private abbrev nat4REnc : nat4R → List Bool := pairBitEnc natEnc nat3Enc

private noncomputable def tmScaledSqStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat4REnc natEnc) (pairBitEnc nat4REnc (listBitEnc natEnc))
      (fun p => (p.1, scaledSqStepFn p.1 p.2)) :=
  let eIn := pairBitEnc nat4REnc natEnc
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mD := TM2Spec.snd nat4REnc natEnc
  let mC := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mRest := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mLo := TM2Spec.comp mRest (TM2Spec.fst natEnc nat2Enc)
  let mHiSt := TM2Spec.comp mRest (TM2Spec.snd natEnc nat2Enc)
  let mHi := TM2Spec.comp mHiSt (TM2Spec.fst natEnc natEnc)
  let mSt := TM2Spec.comp mHiSt (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.pair mSt mD) tmNatAdd
  let mB2 := TM2Spec.comp (TM2Spec.pair mB mB) (tmNatMul M)
  let mCB2 := TM2Spec.comp (TM2Spec.pair mC mB2) (tmNatMul M)
  let mGe1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 1) mB) tmNatLe
  let mLoLe := TM2Spec.comp (TM2Spec.pair mLo mCB2) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair mCB2 mHi) tmNatLt
  let mVal := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mCB2 mLo) tmNatSub) (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  let mRes := TM2Spec.cond mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil
  tmSpecCongr (TM2Spec.pair mCtx mRes) (fun _ => rfl)

/-- `TM2Spec` generating `scaledSquaresShifted c lo hi` (`{c * b^2 - lo : b ≥ 1, lo ≤ c * b^2 < hi}`). -/
noncomputable def tmScaledSquaresShifted
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc (listBitEnc natEnc) (fun p : ℕ × (ℕ × ℕ) => scaledSquaresShifted p.1 p.2.1 p.2.2) :=
  let mC := TM2Spec.fst natEnc nat2Enc
  let mLH := TM2Spec.snd natEnc nat2Enc
  let mLo := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let m1 := TM2Spec.const nat3Enc natEnc 1
  let mC1 := TM2Spec.comp (TM2Spec.pair m1 mC) tmMaxNat
  let mBSt := TM2Spec.comp (TM2Spec.pair m1
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mLo mC1) tmNatDiv) tmNatISqrt)) tmMaxNat
  let mBEnd := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mHi tmNatISqrt) m1) tmNatAdd
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mBEnd mBSt) tmNatSub) m1) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mCtx := TM2Spec.pair mC (TM2Spec.pair mLo (TM2Spec.pair mHi mBSt))
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmScaledSqStep M))
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten natEnc))
    (fun p => (scaledSquaresShifted_eq_flatten p.1 p.2.1 p.2.2).symm)

private lemma tmScaledSqStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c lo hi bSt d W : ℕ), 1 ≤ W →
      (natEnc c).length ≤ W → (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      (natEnc bSt).length ≤ W → (natEnc d).length ≤ 2 * W →
      (natEnc (bSt + d)).length ≤ 2 * W →
      (tmScaledSqStep M).timeOf ((c, (lo, (hi, bSt))), d) ≤ C * (mulTimeBound M (8 * W) + W) ∧
      (tmScaledSqStep M).spaceOf ((c, (lo, (hi, bSt))), d) ≤ C * (mulTimeBound M (8 * W) * maxPushCount M.tm + W) ∧
      (listBitEnc natEnc (scaledSqStepFn (c, (lo, (hi, bSt))) d)).length ≤ 14 * W := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 10 * C0, fun c lo hi bSt d W hW hc hlo hhi hst hd hbL => ?_⟩
  set ctx : nat4R := (c, (lo, (hi, bSt))); set q := (ctx, d)
  set b := bSt + d; set b2 := b * b; set cb2 := c * b2
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  have hb2L : (natEnc b2).length ≤ 4 * W := by dsimp only [b2]; have := natEnc_len_sq_le b; omega
  have hcb2L : (natEnc cb2).length ≤ 5 * W := by dsimp only [cb2]; have := natEnc_len_mul_le c b2; omega
  have hvalL : (natEnc (cb2 - lo)).length ≤ 5 * W := le_trans (natEnc_length_sub_le cb2 lo) hcb2L
  have hhiStL : (nat2Enc (hi, bSt)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hrestL : (nat3Enc (lo, (hi, bSt))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (lo, (hi, bSt))
    dsimp only [nat3Enc] at h1 ⊢; omega
  have hctxL : (nat4REnc ctx).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc ctx
    dsimp only [nat4REnc, ctx] at h1 ⊢; omega
  have hInL : (pairBitEnc nat4REnc natEnc q).length ≤ 30 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hOutL : (listBitEnc natEnc (scaledSqStepFn ctx d)).length ≤ 14 * W := by
    unfold scaledSqStepFn; dsimp only [ctx]
    split_ifs
    · simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change 2 * (natEnc (cb2 - lo)).length + 2 ≤ 14 * W; omega
    · simp [listBitEnc]
    · simp [listBitEnc]
    · simp [listBitEnc]
  have hResOut : (listBitEnc natEnc [cb2 - lo]).length ≤ 14 * W := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hW_C0T : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ (by omega))
  have hTm_C0T : Tm ≤ C0 * (Tm + W) := le_trans (Nat.le_add_right Tm W) (Nat.le_mul_of_pos_left _ (by omega))
  have hC0W_T : C0 * W ≤ C0 * (Tm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Tm)
  have hW_C0S : W ≤ C0 * (Sm + W) := le_trans (Nat.le_add_left W Sm) (Nat.le_mul_of_pos_left _ (by omega))
  have hSm_C0S : Sm ≤ C0 * (Sm + W) := le_trans (Nat.le_add_right Sm W) (Nat.le_mul_of_pos_left _ (by omega))
  have hC0W_S : C0 * W ≤ C0 * (Sm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Sm)
  have hadd_t : tmNatAdd.timeOf (bSt, d) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (bSt, d); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (bSt, d) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (bSt, d); dsimp only at h; omega
  have hmul1 := tmNatMul_bounds_simple M b b (2 * W) (by omega) hbL hbL
  have hmul1_t : (tmNatMul M).timeOf (b, b) ≤ 400 * (Tm + W) := by
    have hmo : mulTimeBound M (2 * (2 * W)) ≤ Tm := mulTimeBound_mono M (by omega)
    linarith only [hmul1.1, hmo]
  have hmul1_s : (tmNatMul M).spaceOf (b, b) ≤ 400 * (Sm + W) := by
    have hmo : mulTimeBound M (2 * (2 * W)) * maxPushCount M.tm ≤ Sm :=
      Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
    linarith only [hmul1.2, hmo]
  have hmul2 := tmNatMul_bounds_simple M c b2 (4 * W) (by omega) (by omega) hb2L
  have hmul2_t : (tmNatMul M).timeOf (c, b2) ≤ 800 * (Tm + W) := by
    have h8 : 2 * (4 * W) = 8 * W := by ring
    rw [h8] at hmul2; linarith only [hmul2.1]
  have hmul2_s : (tmNatMul M).spaceOf (c, b2) ≤ 800 * (Sm + W) := by
    have h8 : 2 * (4 * W) = 8 * W := by ring
    rw [h8] at hmul2; dsimp only [Sm, Tm]; omega
  have hle1_t : tmNatLe.timeOf (1, b) ≤ 80 * W := by have h := tmNatLe_timeOf_le (1, b); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle1_s : tmNatLe.spaceOf (1, b) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (1, b); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle2_t : tmNatLe.timeOf (lo, cb2) ≤ 120 * W := by have h := tmNatLe_timeOf_le (lo, cb2); dsimp only at h; omega
  have hle2_s : tmNatLe.spaceOf (lo, cb2) ≤ 120 * W := by have h := tmNatLe_spaceOf_le (lo, cb2); dsimp only at h; omega
  have hlt_t : tmNatLt.timeOf (cb2, hi) ≤ 120 * W := by have h := tmNatLt_timeOf_le (cb2, hi); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (cb2, hi) ≤ 120 * W := by have h := tmNatLt_spaceOf_le (cb2, hi); dsimp only at h; omega
  have hsub_t : tmNatSub.timeOf (cb2, lo) ≤ 140 * W := by have h := tmNatSub_timeOf_le (cb2, lo); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (cb2, lo) ≤ 140 * W := by have h := tmNatSub_spaceOf_le (cb2, lo); dsimp only at h; omega
  have hsg := hCs (cb2 - lo) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf (cb2 - lo) ≤ 6 * (C0 * W) := by
    have h1 : Cs * ((natEnc (cb2 - lo)).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf (cb2 - lo) ≤ 6 * (C0 * W) := by
    have h1 : Cs * ((natEnc (cb2 - lo)).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat4REnc natEnc
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mD := TM2Spec.snd nat4REnc natEnc
  let mC := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mRest := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mLo := TM2Spec.comp mRest (TM2Spec.fst natEnc nat2Enc)
  let mHiSt := TM2Spec.comp mRest (TM2Spec.snd natEnc nat2Enc)
  let mHi := TM2Spec.comp mHiSt (TM2Spec.fst natEnc natEnc)
  let mSt := TM2Spec.comp mHiSt (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.pair mSt mD) tmNatAdd
  let mB2 := TM2Spec.comp (TM2Spec.pair mB mB) (tmNatMul M)
  let mCB2 := TM2Spec.comp (TM2Spec.pair mC mB2) (tmNatMul M)
  let mGe1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 1) mB) tmNatLe
  let mLoLe := TM2Spec.comp (TM2Spec.pair mLo mCB2) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair mCB2 mHi) tmNatLt
  let mVal := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mCB2 mLo) tmNatSub) (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat4REnc natEnc q hctxL hd
  have ⟨hD_t, hD_s⟩ := tm_snd_ts nat4REnc natEnc q hctxL hd
  have ⟨hCf_t, hCf_s⟩ := tm_fst_ts natEnc nat3Enc ctx hc hrestL
  have ⟨hRf_t, hRf_s⟩ := tm_snd_ts natEnc nat3Enc ctx hc hrestL
  have ⟨hC_t, hC_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hCf_t hCf_s hInL hctxL hc
  have ⟨hR_t, hR_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hRf_t hRf_s hInL hctxL hrestL
  have ⟨hLof_t, hLof_s⟩ := tm_fst_ts natEnc nat2Enc (lo, (hi, bSt)) hlo hhiStL
  have ⟨hHSf_t, hHSf_s⟩ := tm_snd_ts natEnc nat2Enc (lo, (hi, bSt)) hlo hhiStL
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mRest (TM2Spec.fst _ _) q hR_t hR_s hLof_t hLof_s hInL hrestL hlo
  have ⟨hHS_t, hHS_s⟩ := tm_comp_ts mRest (TM2Spec.snd _ _) q hR_t hR_s hHSf_t hHSf_s hInL hrestL hhiStL
  have ⟨hHif_t, hHif_s⟩ := tm_fst_ts natEnc natEnc (hi, bSt) hhi hst
  have ⟨hStf_t, hStf_s⟩ := tm_snd_ts natEnc natEnc (hi, bSt) hhi hst
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts mHiSt (TM2Spec.fst _ _) q hHS_t hHS_s hHif_t hHif_s hInL hhiStL hhi
  have ⟨hSt_t, hSt_s⟩ := tm_comp_ts mHiSt (TM2Spec.snd _ _) q hHS_t hHS_s hStf_t hStf_s hInL hhiStL hst
  have ⟨hBp_t, hBp_s, hBp_o⟩ := tm_pair_ts mSt mD q hSt_t hSt_s hD_t hD_s hInL hst hd
  have ⟨hB_t, hB_s⟩ := tm_comp_ts _ tmNatAdd q hBp_t hBp_s hadd_t hadd_s hInL hBp_o hbL
  have ⟨hB2p_t, hB2p_s, hB2p_o⟩ := tm_pair_ts mB mB q hB_t hB_s hB_t hB_s hInL hbL hbL
  have ⟨hB2_t, hB2_s⟩ := tm_comp_ts _ (tmNatMul M) q hB2p_t hB2p_s hmul1_t hmul1_s hInL hB2p_o hb2L
  have ⟨hCBp_t, hCBp_s, hCBp_o⟩ := tm_pair_ts mC mB2 q hC_t hC_s hB2_t hB2_s hInL hc hb2L
  have ⟨hCB2_t, hCB2_s⟩ := tm_comp_ts _ (tmNatMul M) q hCBp_t hCBp_s hmul2_t hmul2_s hInL hCBp_o hcb2L
  have ⟨h1c_t, h1c_s⟩ := tm_const_ts eIn natEnc 1 q hInL h1L
  have ⟨hG1p_t, hG1p_s, hG1p_o⟩ := tm_pair_ts _ mB q h1c_t h1c_s hB_t hB_s hInL h1L hbL
  have hbL' : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hGe1_t, hGe1_s⟩ := tm_comp_ts _ tmNatLe q hG1p_t hG1p_s hle1_t hle1_s hInL hG1p_o (hbL' _)
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts mLo mCB2 q hLo_t hLo_s hCB2_t hCB2_s hInL hlo hcb2L
  have ⟨hLoLe_t, hLoLe_s⟩ := tm_comp_ts _ tmNatLe q hLp_t hLp_s hle2_t hle2_s hInL hLp_o (hbL' _)
  have ⟨hHp_t, hHp_s, hHp_o⟩ := tm_pair_ts mCB2 mHi q hCB2_t hCB2_s hHi_t hHi_s hInL hcb2L hhi
  have ⟨hLtHi_t, hLtHi_s⟩ := tm_comp_ts _ tmNatLt q hHp_t hHp_s hlt_t hlt_s hInL hHp_o (hbL' _)
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts mCB2 mLo q hCB2_t hCB2_s hLo_t hLo_s hInL hcb2L hlo
  have ⟨hSub_t, hSub_s⟩ := tm_comp_ts _ tmNatSub q hSp_t hSp_s hsub_t hsub_s hInL hSp_o hvalL
  have ⟨hVal_t, hVal_s⟩ := tm_comp_ts _ (tmListSingleton natEnc) q hSub_t hSub_s hsg_t hsg_s hInL hvalL hResOut
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] q hInL hNilL
  have hNilW : (listBitEnc natEnc ([] : List ℕ)).length ≤ 14 * W := le_trans hNilL (by omega)
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mLtHi mVal mNil q hLtHi_t hLtHi_s hVal_t hVal_s hNil_t hNil_s hInL hResOut hNilW
  have ⟨hC2_t, hC2_s, hC2_o⟩ := tm_cond_ts3 mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil q hLoLe_t hLoLe_s hC1_t hC1_s hNil_t hNil_s hInL hC1_o hNilW
  let mRes := TM2Spec.cond mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil
  have ⟨hRes_t0, hRes_s0, hRes_o⟩ := tm_cond_ts3 mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil q hGe1_t hGe1_s hC2_t hC2_s hNil_t hNil_s hInL hC2_o hNilW
  have hRes_t : mRes.timeOf q ≤ 10 ^ 9 * (C0 * (Tm + W)) := by dsimp only [mRes]; linarith only [hRes_t0, hW_C0T, hTm_C0T, hC0W_T, hW]
  have hRes_s : mRes.spaceOf q ≤ 10 ^ 9 * (C0 * (Sm + W)) := by dsimp only [mRes]; linarith only [hRes_s0, hW_C0S, hSm_C0S, hC0W_S, hW]
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRes q hCx_t hCx_s hRes_t hRes_s hInL hctxL hRes_o
  have hmT : 10 ^ 10 * C0 * (Tm + W) = 10 ^ 10 * (C0 * (Tm + W)) := by ring
  have hmS : 10 ^ 10 * C0 * (Sm + W) = 10 ^ 10 * (C0 * (Sm + W)) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (TM2Spec.pair mCtx mRes).timeOf q ≤ 10 ^ 10 * C0 * (Tm + W); linarith only [hAll_t, hW_C0T, hTm_C0T, hC0W_T, hW, hmT]
  · change (TM2Spec.pair mCtx mRes).spaceOf q ≤ 10 ^ 10 * C0 * (Sm + W); linarith only [hAll_s, hW_C0S, hSm_C0S, hC0W_S, hW, hmS]

attribute [irreducible] tmScaledSqStep

lemma scaledSquaresShifted_length_le (c lo hi : ℕ) :
    (scaledSquaresShifted c lo hi).length ≤ Nat.sqrt hi + 2 := by
  unfold scaledSquaresShifted
  refine le_trans (filterMap_length_le _ _) ?_
  simp only [List.length_map, List.length_range]; omega

/-- Complexity bounds for `tmScaledSquaresShifted M`. -/
theorem tmScaledSquaresShifted_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c lo hi W : ℕ), 1 ≤ c → 1 ≤ W →
      (natEnc c).length ≤ W → (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      let cnt := Nat.sqrt hi + 2
      (tmScaledSquaresShifted M).timeOf (c, (lo, hi)) ≤ C * (cnt * (mulTimeBound M (8 * W) + W) + W ^ 2) ∧
      (tmScaledSquaresShifted M).spaceOf (c, (lo, hi)) ≤ C * (cnt * W + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (scaledSquaresShifted c lo hi)).length ≤ 4 * (cnt * W) := by
  obtain ⟨Cst, hCst⟩ := tmScaledSqStep_bounds M
  obtain ⟨Cmx, hCmx⟩ := isLinM_tmMaxNat
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cst + Cmx + Cdiv + Crng + Cfl + 1
  refine ⟨10 ^ 14 * C0, fun c lo hi W hc1 hW hc hlo hhi => ?_⟩
  set bSt := max 1 (Nat.sqrt (lo / max 1 c)); set bEnd := Nat.sqrt hi + 1; set count := bEnd - bSt + 1
  set cnt := Nat.sqrt hi + 2
  have hcnt_le : count ≤ cnt := by dsimp only [count, bEnd, bSt, cnt]; omega
  have hcnt1 : 1 ≤ cnt := by omega
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  set BT := cnt * (Tm + W) + W ^ 2; set BS := cnt * W + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hcntW_BT : cnt * W ≤ BT := le_trans (Nat.mul_le_mul_left cnt (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hcnt1) (by dsimp only [BS]; omega)
  have hcntW_BS : cnt * W ≤ BS := by dsimp only [BS]; omega
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCst_C : Cst ≤ C0 := by dsimp only [C0]; omega
  have hCmx_C : Cmx ≤ C0 := by dsimp only [C0]; omega
  have hCdiv_C : Cdiv ≤ C0 := by dsimp only [C0]; omega
  have hCrng_C : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hc1L : (natEnc (max 1 c)).length ≤ W := by rw [max_eq_right hc1]; exact hc
  have hdivL : (natEnc (lo / max 1 c)).length ≤ W := le_trans (natEnc_length_div_le lo _) hlo
  have hsqDivL : (natEnc (Nat.sqrt (lo / max 1 c))).length ≤ W := le_trans (natEnc_len_sqrt_le _) hdivL
  have hbStL : (natEnc bSt).length ≤ W := by
    dsimp only [bSt]; by_cases h : 1 ≤ Nat.sqrt (lo / max 1 c)
    · rw [max_eq_right h]; exact hsqDivL
    · rw [max_eq_left (by omega), natEnc_length_one]; omega
  have hsqrtHiL : (natEnc (Nat.sqrt hi)).length ≤ W := le_trans (natEnc_len_sqrt_le hi) hhi
  have hbEndL : (natEnc bEnd).length ≤ 2 * W := by
    dsimp only [bEnd]; have := natEnc_length_add_le (Nat.sqrt hi) 1; rw [natEnc_length_one] at this; omega
  have hsubL : (natEnc (bEnd - bSt)).length ≤ 2 * W := le_trans (natEnc_length_sub_le _ _) hbEndL
  have hcntL : (natEnc count).length ≤ 3 * W := by
    dsimp only [count]; have := natEnc_length_add_le (bEnd - bSt) 1; rw [natEnc_length_one] at this; omega
  have hLH_L : (nat2Enc (lo, hi)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (nat3Enc (c, (lo, hi))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (c, (lo, hi))
    dsimp only [nat3Enc] at h1 ⊢; omega
  have hOutL : (listBitEnc natEnc (scaledSquaresShifted c lo hi)).length ≤ 4 * (cnt * W) := by
    have hmem : ∀ x ∈ scaledSquaresShifted c lo hi, (natEnc x).length ≤ W := by
      intro x hx
      rcases (scaledSquaresShifted_mem_iff hc1 lo hi x).mp hx with ⟨b, _, _, hlt, rfl⟩
      exact le_trans (natEnc_length_mono (by omega : c * b ^ 2 - lo ≤ hi)) hhi
    have h1 := listBitEnc_natEnc_length_le hW hmem
    have h2 := scaledSquaresShifted_length_le c lo hi
    have h3 : (scaledSquaresShifted c lo hi).length * W ≤ cnt * W := Nat.mul_le_mul_right W h2
    linarith only [h1, h3]
  set ctx : nat4R := (c, (lo, (hi, bSt)))
  have hctxL : (nat4REnc ctx).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc ctx
    have h2 := pairBitEnc_length natEnc nat2Enc (lo, (hi, bSt))
    have h3 := pairBitEnc_length natEnc natEnc (hi, bSt)
    dsimp only [nat4REnc, nat3Enc, nat2Enc, ctx] at h1 h2 h3 ⊢; omega
  have hStep : ∀ d ∈ List.range count,
      (natEnc d).length ≤ 2 * W ∧
      (tmScaledSqStep M).timeOf (ctx, d) ≤ Cst * (Tm + W) ∧
      (tmScaledSqStep M).spaceOf (ctx, d) ≤ Cst * (Sm + W) ∧
      (listBitEnc natEnc (scaledSqStepFn ctx d)).length ≤ 14 * W := by
    intro d hd
    have hd_lt : d < count := List.mem_range.mp hd
    have hd_le : bSt + d ≤ bEnd ∨ bEnd < bSt := by
      dsimp only [count, bEnd, bSt] at hd_lt ⊢; omega
    have hbdL : (natEnc (bSt + d)).length ≤ 2 * W := by
      rcases hd_le with hle | hgt
      · exact le_trans (natEnc_length_mono hle) hbEndL
      · have hd0 : d = 0 := by dsimp only [count] at hd_lt; omega
        subst hd0; simp only [add_zero]; omega
    have hdL : (natEnc d).length ≤ 2 * W := le_trans (natEnc_length_mono (Nat.le_add_left d bSt)) hbdL
    have h := hCst c lo hi bSt d W hW hc hlo hhi hbStL hdL hbdL
    exact ⟨hdL, h.1, h.2.1, h.2.2⟩
  have hRng := hCrng count trivial; dsimp only at hRng
  have hRngSz : (count + 1) * ((natEnc count).length + 1) ≤ 8 * (cnt * W) := by
    have h1 : count + 1 ≤ 2 * cnt := by omega
    have h2 : (natEnc count).length + 1 ≤ 4 * W := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (2 * cnt) * (4 * W) = 8 * (cnt * W) := by ring
    omega
  have hRng_t : tmRange.timeOf count ≤ 8 * (C0 * BT) := by
    have h1 : Crng * (8 * (cnt * W)) ≤ C0 * (8 * BT) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BT])
    have h2 : C0 * (8 * BT) = 8 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf count ≤ 8 * (C0 * BS) := by
    have h1 : Crng * (8 * (cnt * W)) ≤ C0 * (8 * BS) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BS])
    have h2 : C0 * (8 * BS) = 8 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRngL : (listBitEnc natEnc (List.range count)).length ≤ 8 * (cnt * W) := by
    have hmem : ∀ d ∈ List.range count, (natEnc d).length ≤ 2 * W := fun d hd => (hStep d hd).1
    have h1 := listBitEnc_natEnc_length_le (by omega : 1 ≤ 2 * W) hmem
    rw [List.length_range] at h1
    have h2 : count * (2 * W) ≤ cnt * (2 * W) := Nat.mul_le_mul_right _ hcnt_le
    have h3 : 4 * (cnt * (2 * W)) = 8 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM := tmListScanMap_const_bounds (tmScaledSqStep M) ctx (List.range count)
    (13 * W) (2 * W) (Cst * (Tm + W)) (Cst * (Sm + W)) (14 * W) hctxL hStep
  dsimp only at hSM
  set rows := listScanMap (fun p : nat4R × ℕ => (p.1, scaledSqStepFn p.1 p.2)) ctx (List.range count)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 30 * (cnt * W) := by
    have h1 := hSM.2.2.2; rw [List.length_range] at h1
    have h2 : count * (2 * (14 * W) + 2) ≤ cnt * (30 * W) := Nat.mul_le_mul hcnt_le (by omega)
    have h3 : cnt * (30 * W) = 30 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM_t : (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmScaledSqStep M)).timeOf (ctx, List.range count) ≤
      2000 * (C0 * BT) := by
    have h1 := hSM.1; rw [List.length_range] at h1
    have h2 : count * (2 * (Cst * (Tm + W)) + 24 * (13 * W) + 10 * (2 * W) + 8 * (14 * W) + 60) ≤
        800 * (C0 * (cnt * (Tm + W))) := by
      have ha : 2 * (Cst * (Tm + W)) + 24 * (13 * W) + 10 * (2 * W) + 8 * (14 * W) + 60 ≤ 800 * (C0 * (Tm + W)) := by
        have h_cst : Cst * (Tm + W) ≤ C0 * (Tm + W) := Nat.mul_le_mul_right _ hCst_C
        have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cst, h_w, hW]
      have hb := Nat.mul_le_mul hcnt_le ha
      have hc : cnt * (800 * (C0 * (Tm + W))) = 800 * (C0 * (cnt * (Tm + W))) := by ring
      omega
    have h3 : C0 * (cnt * (Tm + W)) ≤ C0 * BT := Nat.mul_le_mul_left C0 (by dsimp only [BT]; omega)
    linarith only [h1, h2, h3, hRngL, hRowsL, hW_BT, hcntW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmScaledSqStep M)).spaceOf (ctx, List.range count) ≤
      500 * (C0 * BS) := by
    have h1 := hSM.2.1
    have h2 : Cst * (Sm + W) ≤ 2 * (C0 * BS) := by
      have : Cst * (Sm + W) ≤ C0 * (2 * BS) := Nat.mul_le_mul hCst_C (by linarith only [hSm_BS, hW_BS])
      have : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [h1, h2, hRngL, hRowsL, hW_BS, hcntW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 31 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (31 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BT, h1_BT])
    have h2 : C0 * (31 * BT) = 31 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 31 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (31 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BS, h1_BS])
    have h2 : C0 * (31 * BS) = 31 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hmx1 := hCmx (1, c) trivial; dsimp only at hmx1
  have hmx1_t : tmMaxNat.timeOf (1, c) ≤ 6 * (C0 * W) := by
    have h1 : Cmx * ((nat2Enc (1, c)).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmx_C (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx1.1 (h2 ▸ h1)
  have hmx1_s : tmMaxNat.spaceOf (1, c) ≤ 6 * (C0 * W) := by
    have h1 : Cmx * ((nat2Enc (1, c)).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmx_C (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx1.2.1 (h2 ▸ h1)
  have hdiv := hCdiv (lo, max 1 c) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (lo, max 1 c) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc lo).length + (natEnc (max 1 c)).length + 1) ^ 2 ≤ (3 * W) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 : Cdiv * (9 * W ^ 2) ≤ C0 * (9 * BT) := Nat.mul_le_mul hCdiv_C (by linarith only [hW2_BT])
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (le_trans (Nat.mul_le_mul_left Cdiv (h2 ▸ h1)) (h4 ▸ h3))
  have hdiv_s : tmNatDiv.spaceOf (lo, max 1 c) ≤ 3 * (C0 * BS) := by
    have h1 : (natEnc lo).length + (natEnc (max 1 c)).length + 1 ≤ 3 * BS := by linarith only [hlo, hc1L, hW_BS, hW]
    have h2 : Cdiv * (3 * BS) ≤ C0 * (3 * BS) := Nat.mul_le_mul_right _ hCdiv_C
    have h3 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (le_trans (Nat.mul_le_mul_left Cdiv h1) (h3 ▸ h2))
  have hsq1_t : tmNatISqrt.timeOf (lo / max 1 c) ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le (lo / max 1 c)
    have h1 : ((natEnc (lo / max 1 c)).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq1_s : tmNatISqrt.spaceOf (lo / max 1 c) ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le (lo / max 1 c); omega
  have hmx2 := hCmx (1, Nat.sqrt (lo / max 1 c)) trivial; dsimp only at hmx2
  have hmx2_t : tmMaxNat.timeOf (1, Nat.sqrt (lo / max 1 c)) ≤ 6 * (C0 * W) := by
    have h1 : Cmx * ((nat2Enc (1, Nat.sqrt (lo / max 1 c))).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmx_C (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx2.1 (h2 ▸ h1)
  have hmx2_s : tmMaxNat.spaceOf (1, Nat.sqrt (lo / max 1 c)) ≤ 6 * (C0 * W) := by
    have h1 : Cmx * ((nat2Enc (1, Nat.sqrt (lo / max 1 c))).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmx_C (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx2.2.1 (h2 ▸ h1)
  have hsq2_t : tmNatISqrt.timeOf hi ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le hi
    have h1 : ((natEnc hi).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq2_s : tmNatISqrt.spaceOf hi ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le hi; omega
  have hadd1_t : tmNatAdd.timeOf (Nat.sqrt hi, 1) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (Nat.sqrt hi, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd1_s : tmNatAdd.spaceOf (Nat.sqrt hi, 1) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (Nat.sqrt hi, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hsub1_t : tmNatSub.timeOf (bEnd, bSt) ≤ 100 * W := by have h := tmNatSub_timeOf_le (bEnd, bSt); dsimp only at h; omega
  have hsub1_s : tmNatSub.spaceOf (bEnd, bSt) ≤ 100 * W := by have h := tmNatSub_spaceOf_le (bEnd, bSt); dsimp only at h; omega
  have hadd2_t : tmNatAdd.timeOf (bEnd - bSt, 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (bEnd - bSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd2_s : tmNatAdd.spaceOf (bEnd - bSt, 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (bEnd - bSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hC0W_T : C0 * W ≤ C0 * BT := Nat.mul_le_mul_left C0 hW_BT
  have hC0W_S : C0 * W ≤ C0 * BS := Nat.mul_le_mul_left C0 hW_BS
  -- Submachines of `tmScaledSquaresShifted M`:
  let mC := TM2Spec.fst natEnc nat2Enc
  let mLH := TM2Spec.snd natEnc nat2Enc
  let mLo := TM2Spec.comp mLH (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mLH (TM2Spec.snd natEnc natEnc)
  let m1 := TM2Spec.const nat3Enc natEnc 1
  let mC1 := TM2Spec.comp (TM2Spec.pair m1 mC) tmMaxNat
  let mBSt := TM2Spec.comp (TM2Spec.pair m1
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mLo mC1) tmNatDiv) tmNatISqrt)) tmMaxNat
  let mBEnd := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mHi tmNatISqrt) m1) tmNatAdd
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mBEnd mBSt) tmNatSub) m1) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mCtx := TM2Spec.pair mC (TM2Spec.pair mLo (TM2Spec.pair mHi mBSt))
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmScaledSqStep M))
  set inp := (c, (lo, hi))
  have ⟨hC_t, hC_s⟩ := tm_fst_ts natEnc nat2Enc inp hc hLH_L
  have ⟨hLH_t, hLH_s⟩ := tm_snd_ts natEnc nat2Enc inp hc hLH_L
  have ⟨hLof_t, hLof_s⟩ := tm_fst_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hHif_t, hHif_s⟩ := tm_snd_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mLH (TM2Spec.fst _ _) inp hLH_t hLH_s hLof_t hLof_s hInL hLH_L hlo
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts mLH (TM2Spec.snd _ _) inp hLH_t hLH_s hHif_t hHif_s hInL hLH_L hhi
  have ⟨h1_t, h1_s⟩ := tm_const_ts nat3Enc natEnc 1 inp hInL h1L
  have ⟨hC1p_t, hC1p_s, hC1p_o⟩ := tm_pair_ts m1 mC inp h1_t h1_s hC_t hC_s hInL h1L hc
  have ⟨hC1_t, hC1_s⟩ := tm_comp_ts _ tmMaxNat inp hC1p_t hC1p_s hmx1_t hmx1_s hInL hC1p_o hc1L
  have ⟨hDp_t, hDp_s, hDp_o⟩ := tm_pair_ts mLo mC1 inp hLo_t hLo_s hC1_t hC1_s hInL hlo hc1L
  have ⟨hDv_t, hDv_s⟩ := tm_comp_ts _ tmNatDiv inp hDp_t hDp_s hdiv_t hdiv_s hInL hDp_o hdivL
  have ⟨hSqD_t, hSqD_s⟩ := tm_comp_ts _ tmNatISqrt inp hDv_t hDv_s hsq1_t hsq1_s hInL hdivL hsqDivL
  have ⟨hBStp_t, hBStp_s, hBStp_o⟩ := tm_pair_ts m1 _ inp h1_t h1_s hSqD_t hSqD_s hInL h1L hsqDivL
  have ⟨hBSt_t, hBSt_s⟩ := tm_comp_ts _ tmMaxNat inp hBStp_t hBStp_s hmx2_t hmx2_s hInL hBStp_o hbStL
  have ⟨hSHi_t, hSHi_s⟩ := tm_comp_ts mHi tmNatISqrt inp hHi_t hHi_s hsq2_t hsq2_s hInL hhi hsqrtHiL
  have ⟨hBEndP_t, hBEndP_s, hBEndP_o⟩ := tm_pair_ts _ m1 inp hSHi_t hSHi_s h1_t h1_s hInL hsqrtHiL h1L
  have ⟨hBEnd_t, hBEnd_s⟩ := tm_comp_ts _ tmNatAdd inp hBEndP_t hBEndP_s hadd1_t hadd1_s hInL hBEndP_o hbEndL
  have ⟨hSubP_t, hSubP_s, hSubP_o⟩ := tm_pair_ts mBEnd mBSt inp hBEnd_t hBEnd_s hBSt_t hBSt_s hInL hbEndL hbStL
  have ⟨hSub_t, hSub_s⟩ := tm_comp_ts _ tmNatSub inp hSubP_t hSubP_s hsub1_t hsub1_s hInL hSubP_o hsubL
  have ⟨hCntP_t, hCntP_s, hCntP_o⟩ := tm_pair_ts _ m1 inp hSub_t hSub_s h1_t h1_s hInL hsubL h1L
  have ⟨hCnt_t, hCnt_s⟩ := tm_comp_ts _ tmNatAdd inp hCntP_t hCntP_s hadd2_t hadd2_s hInL hCntP_o hcntL
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mCnt tmRange inp hCnt_t hCnt_s hRng_t hRng_s hInL hcntL hRngL
  have ⟨hHiSt_t, hHiSt_s, hHiSt_o⟩ := tm_pair_ts mHi mBSt inp hHi_t hHi_s hBSt_t hBSt_s hInL hhi hbStL
  have ⟨hLoHS_t, hLoHS_s, hLoHS_o⟩ := tm_pair_ts mLo _ inp hLo_t hLo_s hHiSt_t hHiSt_s hInL hlo hHiSt_o
  have ⟨hCx_t, hCx_s, hCx_o⟩ := tm_pair_ts mC _ inp hC_t hC_s hLoHS_t hLoHS_s hInL hc hLoHS_o
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mCtx mRng inp hCx_t hCx_s hRg_t hRg_s hInL hCx_o hRngL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmScaledSqStep M)) inp
    hScP_t hScP_s hSM_t hSM_s hInL hScP_o hRowsL
  have hOutL' : (listBitEnc natEnc rows.flatten).length ≤ 4 * (cnt * W) := by
    rw [← scaledSquaresShifted_eq_flatten c lo hi]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) inp
    hSc_t hSc_s hFl_t hFl_s hInL hRowsL hOutL'
  have hmT : 10 ^ 14 * C0 * BT = 10 ^ 14 * (C0 * BT) := by ring
  have hmS : 10 ^ 14 * C0 * BS = 10 ^ 14 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).timeOf inp ≤ 10 ^ 14 * C0 * BT
    linarith only [hAll_t, hW_BT, hW2_BT, hcntW_BT, hC0W_T, hBT_C, h1_BT, hmT]
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).spaceOf inp ≤ 10 ^ 14 * C0 * BS
    linarith only [hAll_s, hW_BS, hcntW_BS, hC0W_S, hBS_C, h1_BS, hmS]

attribute [irreducible] tmScaledSquaresShifted

/-- Step function for `tmH3ReversedSquares`. -/
private def h3RevStepFn (ctx : ℕ × (ℕ × ℕ)) (d : ℕ) : List ℕ :=
  let lo := ctx.1; let hi := ctx.2.1; let b := ctx.2.2 + d
  let b2 := b * b; let twoB2 := b2 + b2; let fourB2 := twoB2 + twoB2
  if decide (1 ≤ b) then
    if decide (lo ≤ fourB2) then
      if decide (fourB2 < hi) then [hi / 2 - twoB2] else []
    else []
  else []

private lemma h3ReversedSquares_eq_flatten (lo hi : ℕ) :
    h3ReversedSquares lo hi =
      (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h3RevStepFn p.1 p.2))
        (lo, (hi, max 1 (Nat.sqrt (lo / 4))))
        (List.range (Nat.sqrt (hi / 4) + 1 - max 1 (Nat.sqrt (lo / 4)) + 1))).flatten := by
  rw [listScanMap_constState_eq]
  unfold h3ReversedSquares
  rw [List.filterMap_map]; dsimp only [Function.comp_def]; rw [filterMap_ite_eq_map_flatten]
  congr 1; apply List.map_congr_left
  intro d _
  unfold h3RevStepFn; dsimp only
  set b := max 1 (Nat.sqrt (lo / 4)) + d
  have h2 : 2 * b ^ 2 = b * b + b * b := by ring
  have h4 : 4 * b ^ 2 = (b * b + b * b) + (b * b + b * b) := by ring
  rw [h2, h4]
  by_cases h1 : 1 ≤ b <;>
    by_cases h2' : lo ≤ (b * b + b * b) + (b * b + b * b) <;>
    by_cases h3' : (b * b + b * b) + (b * b + b * b) < hi <;>
    simp [h1, h2', h3']

private noncomputable def tmH3RevStepCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let eIn := pairBitEnc nat3Enc natEnc
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mD := TM2Spec.snd nat3Enc natEnc
  let mLo := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mHiSt := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mHi := TM2Spec.comp mHiSt (TM2Spec.fst natEnc natEnc)
  let mSt := TM2Spec.comp mHiSt (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.pair mSt mD) tmNatAdd
  let mB2 := TM2Spec.comp (TM2Spec.pair mB mB) (tmNatMul M)
  let m2B2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let m4B2 := TM2Spec.comp (TM2Spec.pair m2B2 m2B2) tmNatAdd
  let mGe1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 1) mB) tmNatLe
  let mLoLe := TM2Spec.comp (TM2Spec.pair mLo m4B2) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair m4B2 mHi) tmNatLt
  let mHiHalf := TM2Spec.comp mHi tmNatShiftR1
  let mVal := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mHiHalf m2B2) tmNatSub) (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  let mRes := TM2Spec.cond mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil
  TM2Spec.pair mCtx mRes

private noncomputable def tmH3RevStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat3Enc natEnc) (pairBitEnc nat3Enc (listBitEnc natEnc))
      (fun p => (p.1, h3RevStepFn p.1 p.2)) :=
  tmSpecCongr (tmH3RevStepCore M) (fun _ => rfl)

/-- `TM2Spec` generating `h3ReversedSquares lo hi` (`{hi / 2 - 2 * b^2 : b ≥ 1, lo ≤ 4 * b^2 < hi}`). -/
noncomputable def tmH3ReversedSquares
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc (listBitEnc natEnc) (fun p : ℕ × ℕ => h3ReversedSquares p.1 p.2) :=
  let mLo := TM2Spec.fst natEnc natEnc
  let mHi := TM2Spec.snd natEnc natEnc
  let m1 := TM2Spec.const nat2Enc natEnc 1
  let mLo4 := TM2Spec.comp (TM2Spec.comp mLo tmNatShiftR1) tmNatShiftR1
  let mHi4 := TM2Spec.comp (TM2Spec.comp mHi tmNatShiftR1) tmNatShiftR1
  let mBSt := TM2Spec.comp (TM2Spec.pair m1 (TM2Spec.comp mLo4 tmNatISqrt)) tmMaxNat
  let mBEnd := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mHi4 tmNatISqrt) m1) tmNatAdd
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mBEnd mBSt) tmNatSub) m1) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mCtx := TM2Spec.pair mLo (TM2Spec.pair mHi mBSt)
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmH3RevStep M))
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten natEnc)) (fun p => by
    have h1 : p.1 / 2 / 2 = p.1 / 4 := by omega
    have h2 : p.2 / 2 / 2 = p.2 / 4 := by omega
    dsimp only [Function.comp_apply]
    rw [h1, h2]
    exact (h3ReversedSquares_eq_flatten p.1 p.2).symm)

private lemma tmH3RevStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (lo hi bSt d W : ℕ), 1 ≤ W →
      (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      (natEnc bSt).length ≤ W → (natEnc d).length ≤ 2 * W →
      (natEnc (bSt + d)).length ≤ 2 * W →
      (tmH3RevStep M).timeOf ((lo, (hi, bSt)), d) ≤ C * (mulTimeBound M (4 * W) + W) ∧
      (tmH3RevStep M).spaceOf ((lo, (hi, bSt)), d) ≤ C * (mulTimeBound M (4 * W) * maxPushCount M.tm + W) ∧
      (listBitEnc natEnc (h3RevStepFn (lo, (hi, bSt)) d)).length ≤ 10 * W := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 10 * C0, fun lo hi bSt d W hW hlo hhi hst hd hbL => ?_⟩
  set ctx := (lo, (hi, bSt)); set q := (ctx, d)
  set b := bSt + d; set b2 := b * b; set twoB2 := b2 + b2; set fourB2 := twoB2 + twoB2
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  have hb2L : (natEnc b2).length ≤ 4 * W := by dsimp only [b2]; have := natEnc_len_sq_le b; omega
  have h2b2L : (natEnc twoB2).length ≤ 5 * W := by dsimp only [twoB2]; have := natEnc_length_add_le b2 b2; omega
  have h4b2L : (natEnc fourB2).length ≤ 6 * W := by dsimp only [fourB2]; have := natEnc_length_add_le twoB2 twoB2; omega
  have hhi2L : (natEnc (hi / 2)).length ≤ W := le_trans (natEnc_length_div_le hi 2) hhi
  have hvalL : (natEnc (hi / 2 - twoB2)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hhi2L
  have hctxL : (nat3Enc ctx).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (lo, (hi, bSt))
    have h2 := pairBitEnc_length natEnc natEnc (hi, bSt)
    dsimp only [nat3Enc, nat2Enc, ctx] at h1 h2 ⊢; omega
  have hhiStL : (nat2Enc (hi, bSt)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 22 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hOutL : (listBitEnc natEnc (h3RevStepFn ctx d)).length ≤ 10 * W := by
    unfold h3RevStepFn; dsimp only [ctx]
    split_ifs
    · simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change 2 * (natEnc (hi / 2 - twoB2)).length + 2 ≤ 10 * W; omega
    · simp [listBitEnc]
    · simp [listBitEnc]
    · simp [listBitEnc]
  have hResOut : (listBitEnc natEnc [hi / 2 - twoB2]).length ≤ 10 * W := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hW_C0T : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ (by omega))
  have hTm_C0T : Tm ≤ C0 * (Tm + W) := le_trans (Nat.le_add_right Tm W) (Nat.le_mul_of_pos_left _ (by omega))
  have hC0W_T : C0 * W ≤ C0 * (Tm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Tm)
  have hW_C0S : W ≤ C0 * (Sm + W) := le_trans (Nat.le_add_left W Sm) (Nat.le_mul_of_pos_left _ (by omega))
  have hSm_C0S : Sm ≤ C0 * (Sm + W) := le_trans (Nat.le_add_right Sm W) (Nat.le_mul_of_pos_left _ (by omega))
  have hC0W_S : C0 * W ≤ C0 * (Sm + W) := Nat.mul_le_mul_left C0 (Nat.le_add_left W Sm)
  have hadd_t : tmNatAdd.timeOf (bSt, d) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (bSt, d); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (bSt, d) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (bSt, d); dsimp only at h; omega
  have hmul := tmNatMul_bounds_simple M b b (2 * W) (by omega) hbL hbL
  have hmul_t : (tmNatMul M).timeOf (b, b) ≤ 400 * (Tm + W) := by
    have h4 : 2 * (2 * W) = 4 * W := by ring
    rw [h4] at hmul; linarith only [hmul.1]
  have hmul_s : (tmNatMul M).spaceOf (b, b) ≤ 400 * (Sm + W) := by
    have h4 : 2 * (2 * W) = 4 * W := by ring
    rw [h4] at hmul; dsimp only [Sm, Tm]; omega
  have hadd2_t : tmNatAdd.timeOf (b2, b2) ≤ 200 * W := by have h := tmNatAdd_timeOf_le (b2, b2); dsimp only at h; omega
  have hadd2_s : tmNatAdd.spaceOf (b2, b2) ≤ 200 * W := by have h := tmNatAdd_spaceOf_le (b2, b2); dsimp only at h; omega
  have hadd4_t : tmNatAdd.timeOf (twoB2, twoB2) ≤ 240 * W := by have h := tmNatAdd_timeOf_le (twoB2, twoB2); dsimp only at h; omega
  have hadd4_s : tmNatAdd.spaceOf (twoB2, twoB2) ≤ 240 * W := by have h := tmNatAdd_spaceOf_le (twoB2, twoB2); dsimp only at h; omega
  have hle1_t : tmNatLe.timeOf (1, b) ≤ 80 * W := by have h := tmNatLe_timeOf_le (1, b); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle1_s : tmNatLe.spaceOf (1, b) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (1, b); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle2_t : tmNatLe.timeOf (lo, fourB2) ≤ 140 * W := by have h := tmNatLe_timeOf_le (lo, fourB2); dsimp only at h; omega
  have hle2_s : tmNatLe.spaceOf (lo, fourB2) ≤ 140 * W := by have h := tmNatLe_spaceOf_le (lo, fourB2); dsimp only at h; omega
  have hlt_t : tmNatLt.timeOf (fourB2, hi) ≤ 140 * W := by have h := tmNatLt_timeOf_le (fourB2, hi); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (fourB2, hi) ≤ 140 * W := by have h := tmNatLt_spaceOf_le (fourB2, hi); dsimp only at h; omega
  have hsh_t : tmNatShiftR1.timeOf hi ≤ 20 * W := by have h := tmNatShiftR1_timeOf_le hi; omega
  have hsh_s : tmNatShiftR1.spaceOf hi ≤ 20 * W := by have h := tmNatShiftR1_spaceOf_le hi; omega
  have hsub_t : tmNatSub.timeOf (hi / 2, twoB2) ≤ 140 * W := by have h := tmNatSub_timeOf_le (hi / 2, twoB2); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (hi / 2, twoB2) ≤ 140 * W := by have h := tmNatSub_spaceOf_le (hi / 2, twoB2); dsimp only at h; omega
  have hsg := hCs (hi / 2 - twoB2) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf (hi / 2 - twoB2) ≤ 2 * (C0 * W) := by
    have h1 : Cs * ((natEnc (hi / 2 - twoB2)).length + 1) ≤ C0 * (2 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * W) = 2 * (C0 * W) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf (hi / 2 - twoB2) ≤ 2 * (C0 * W) := by
    have h1 : Cs * ((natEnc (hi / 2 - twoB2)).length + 1) ≤ C0 * (2 * W) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * W) = 2 * (C0 * W) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat3Enc natEnc
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mD := TM2Spec.snd nat3Enc natEnc
  let mLo := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mHiSt := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mHi := TM2Spec.comp mHiSt (TM2Spec.fst natEnc natEnc)
  let mSt := TM2Spec.comp mHiSt (TM2Spec.snd natEnc natEnc)
  let mB := TM2Spec.comp (TM2Spec.pair mSt mD) tmNatAdd
  let mB2 := TM2Spec.comp (TM2Spec.pair mB mB) (tmNatMul M)
  let m2B2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let m4B2 := TM2Spec.comp (TM2Spec.pair m2B2 m2B2) tmNatAdd
  let mGe1 := TM2Spec.comp (TM2Spec.pair (TM2Spec.const eIn natEnc 1) mB) tmNatLe
  let mLoLe := TM2Spec.comp (TM2Spec.pair mLo m4B2) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair m4B2 mHi) tmNatLt
  let mHiHalf := TM2Spec.comp mHi tmNatShiftR1
  let mVal := TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mHiHalf m2B2) tmNatSub) (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat3Enc natEnc q hctxL hd
  have ⟨hD_t, hD_s⟩ := tm_snd_ts nat3Enc natEnc q hctxL hd
  have ⟨hLof_t, hLof_s⟩ := tm_fst_ts natEnc nat2Enc ctx hlo hhiStL
  have ⟨hHSf_t, hHSf_s⟩ := tm_snd_ts natEnc nat2Enc ctx hlo hhiStL
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hLof_t hLof_s hInL hctxL hlo
  have ⟨hHS_t, hHS_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hHSf_t hHSf_s hInL hctxL hhiStL
  have ⟨hHif_t, hHif_s⟩ := tm_fst_ts natEnc natEnc (hi, bSt) hhi hst
  have ⟨hStf_t, hStf_s⟩ := tm_snd_ts natEnc natEnc (hi, bSt) hhi hst
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts mHiSt (TM2Spec.fst _ _) q hHS_t hHS_s hHif_t hHif_s hInL hhiStL hhi
  have ⟨hSt_t, hSt_s⟩ := tm_comp_ts mHiSt (TM2Spec.snd _ _) q hHS_t hHS_s hStf_t hStf_s hInL hhiStL hst
  have ⟨hBp_t, hBp_s, hBp_o⟩ := tm_pair_ts mSt mD q hSt_t hSt_s hD_t hD_s hInL hst hd
  have ⟨hB_t, hB_s⟩ := tm_comp_ts _ tmNatAdd q hBp_t hBp_s hadd_t hadd_s hInL hBp_o hbL
  have ⟨hB2p_t, hB2p_s, hB2p_o⟩ := tm_pair_ts mB mB q hB_t hB_s hB_t hB_s hInL hbL hbL
  have ⟨hB2_t, hB2_s⟩ := tm_comp_ts _ (tmNatMul M) q hB2p_t hB2p_s hmul_t hmul_s hInL hB2p_o hb2L
  have ⟨h2p_t, h2p_s, h2p_o⟩ := tm_pair_ts mB2 mB2 q hB2_t hB2_s hB2_t hB2_s hInL hb2L hb2L
  have ⟨h2B2_t, h2B2_s⟩ := tm_comp_ts _ tmNatAdd q h2p_t h2p_s hadd2_t hadd2_s hInL h2p_o h2b2L
  have ⟨h4p_t, h4p_s, h4p_o⟩ := tm_pair_ts m2B2 m2B2 q h2B2_t h2B2_s h2B2_t h2B2_s hInL h2b2L h2b2L
  have ⟨h4B2_t, h4B2_s⟩ := tm_comp_ts _ tmNatAdd q h4p_t h4p_s hadd4_t hadd4_s hInL h4p_o h4b2L
  have ⟨h1c_t, h1c_s⟩ := tm_const_ts eIn natEnc 1 q hInL h1L
  have ⟨hG1p_t, hG1p_s, hG1p_o⟩ := tm_pair_ts _ mB q h1c_t h1c_s hB_t hB_s hInL h1L hbL
  have hbL' : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hGe1_t, hGe1_s⟩ := tm_comp_ts _ tmNatLe q hG1p_t hG1p_s hle1_t hle1_s hInL hG1p_o (hbL' _)
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts mLo m4B2 q hLo_t hLo_s h4B2_t h4B2_s hInL hlo h4b2L
  have ⟨hLoLe_t, hLoLe_s⟩ := tm_comp_ts _ tmNatLe q hLp_t hLp_s hle2_t hle2_s hInL hLp_o (hbL' _)
  have ⟨hHp_t, hHp_s, hHp_o⟩ := tm_pair_ts m4B2 mHi q h4B2_t h4B2_s hHi_t hHi_s hInL h4b2L hhi
  have ⟨hLtHi_t, hLtHi_s⟩ := tm_comp_ts _ tmNatLt q hHp_t hHp_s hlt_t hlt_s hInL hHp_o (hbL' _)
  have ⟨hHH_t, hHH_s⟩ := tm_comp_ts mHi tmNatShiftR1 q hHi_t hHi_s hsh_t hsh_s hInL hhi hhi2L
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts mHiHalf m2B2 q hHH_t hHH_s h2B2_t h2B2_s hInL hhi2L h2b2L
  have ⟨hSub_t, hSub_s⟩ := tm_comp_ts _ tmNatSub q hSp_t hSp_s hsub_t hsub_s hInL hSp_o hvalL
  have ⟨hVal_t, hVal_s⟩ := tm_comp_ts _ (tmListSingleton natEnc) q hSub_t hSub_s hsg_t hsg_s hInL hvalL hResOut
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] q hInL hNilL
  have hNilW : (listBitEnc natEnc ([] : List ℕ)).length ≤ 10 * W := le_trans hNilL (by omega)
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mLtHi mVal mNil q hLtHi_t hLtHi_s hVal_t hVal_s hNil_t hNil_s hInL hResOut hNilW
  have ⟨hC2_t, hC2_s, hC2_o⟩ := tm_cond_ts3 mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil q hLoLe_t hLoLe_s hC1_t hC1_s hNil_t hNil_s hInL hC1_o hNilW
  let mRes := TM2Spec.cond mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil
  have ⟨hRes_t0, hRes_s0, hRes_o⟩ := tm_cond_ts3 mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil q hGe1_t hGe1_s hC2_t hC2_s hNil_t hNil_s hInL hC2_o hNilW
  have hRes_t : mRes.timeOf q ≤ 10 ^ 9 * (C0 * (Tm + W)) := by dsimp only [mRes]; linarith only [hRes_t0, hW_C0T, hTm_C0T, hC0W_T, hW]
  have hRes_s : mRes.spaceOf q ≤ 10 ^ 9 * (C0 * (Sm + W)) := by dsimp only [mRes]; linarith only [hRes_s0, hW_C0S, hSm_C0S, hC0W_S, hW]
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRes q hCx_t hCx_s hRes_t hRes_s hInL hctxL hRes_o
  have hmT : 10 ^ 10 * C0 * (Tm + W) = 10 ^ 10 * (C0 * (Tm + W)) := by ring
  have hmS : 10 ^ 10 * C0 * (Sm + W) = 10 ^ 10 * (C0 * (Sm + W)) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmH3RevStep M).timeOf q = (TM2Spec.pair mCtx mRes).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmH3RevStepCore M = TM2Spec.pair mCtx mRes)
    rw [heq]; linarith only [hAll_t, hW_C0T, hTm_C0T, hC0W_T, hW, hmT]
  · have heq : (tmH3RevStep M).spaceOf q = (TM2Spec.pair mCtx mRes).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmH3RevStepCore M = TM2Spec.pair mCtx mRes)
    rw [heq]; linarith only [hAll_s, hW_C0S, hSm_C0S, hC0W_S, hW, hmS]

attribute [irreducible] tmH3RevStep

lemma h3ReversedSquares_length_le (lo hi : ℕ) :
    (h3ReversedSquares lo hi).length ≤ Nat.sqrt (hi / 4) - Nat.sqrt (lo / 4) + 2 := by
  unfold h3ReversedSquares
  refine le_trans (filterMap_length_le _ _) ?_
  simp only [List.length_map, List.length_range]; omega

/-- Complexity bounds for `tmH3ReversedSquares M`. -/
theorem tmH3ReversedSquares_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (lo hi W : ℕ), 1 ≤ W →
      (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      let cnt := Nat.sqrt (hi / 4) - Nat.sqrt (lo / 4) + 2
      (tmH3ReversedSquares M).timeOf (lo, hi) ≤ C * (cnt * (mulTimeBound M (4 * W) + W) + W ^ 2) ∧
      (tmH3ReversedSquares M).spaceOf (lo, hi) ≤ C * (cnt * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (h3ReversedSquares lo hi)).length ≤ 4 * (cnt * W) := by
  obtain ⟨Cst, hCst⟩ := tmH3RevStep_bounds M
  obtain ⟨Cmx, hCmx⟩ := isLinM_tmMaxNat
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cst + Cmx + Crng + Cfl + 1
  refine ⟨10 ^ 14 * C0, fun lo hi W hW hlo hhi => ?_⟩
  set bSt := max 1 (Nat.sqrt (lo / 4)); set bEnd := Nat.sqrt (hi / 4) + 1; set count := bEnd - bSt + 1
  set cnt := Nat.sqrt (hi / 4) - Nat.sqrt (lo / 4) + 2
  have hcnt_le : count ≤ cnt := by dsimp only [count, bEnd, bSt, cnt]; omega
  have hcnt1 : 1 ≤ cnt := by omega
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  set BT := cnt * (Tm + W) + W ^ 2; set BS := cnt * W + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hcntW_BT : cnt * W ≤ BT := le_trans (Nat.mul_le_mul_left cnt (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hcnt1) (by dsimp only [BS]; omega)
  have hcntW_BS : cnt * W ≤ BS := by dsimp only [BS]; omega
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCst_C : Cst ≤ C0 := by dsimp only [C0]; omega
  have hCmx_C : Cmx ≤ C0 := by dsimp only [C0]; omega
  have hCrng_C : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hlo2L : (natEnc (lo / 2)).length ≤ W := le_trans (natEnc_length_div_le lo 2) hlo
  have hlo4L : (natEnc (lo / 4)).length ≤ W := le_trans (natEnc_length_div_le lo 4) hlo
  have hhi2L : (natEnc (hi / 2)).length ≤ W := le_trans (natEnc_length_div_le hi 2) hhi
  have hhi4L : (natEnc (hi / 4)).length ≤ W := le_trans (natEnc_length_div_le hi 4) hhi
  have hsqLo4L : (natEnc (Nat.sqrt (lo / 4))).length ≤ W := le_trans (natEnc_len_sqrt_le _) hlo4L
  have hsqHi4L : (natEnc (Nat.sqrt (hi / 4))).length ≤ W := le_trans (natEnc_len_sqrt_le _) hhi4L
  have hbStL : (natEnc bSt).length ≤ W := by
    dsimp only [bSt]; by_cases h : 1 ≤ Nat.sqrt (lo / 4)
    · rw [max_eq_right h]; exact hsqLo4L
    · rw [max_eq_left (by omega), natEnc_length_one]; omega
  have hbEndL : (natEnc bEnd).length ≤ 2 * W := by
    dsimp only [bEnd]; have := natEnc_length_add_le (Nat.sqrt (hi / 4)) 1; rw [natEnc_length_one] at this; omega
  have hsubL : (natEnc (bEnd - bSt)).length ≤ 2 * W := le_trans (natEnc_length_sub_le _ _) hbEndL
  have hcntL : (natEnc count).length ≤ 3 * W := by
    dsimp only [count]; have := natEnc_length_add_le (bEnd - bSt) 1; rw [natEnc_length_one] at this; omega
  have hInL : (nat2Enc (lo, hi)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hOutL : (listBitEnc natEnc (h3ReversedSquares lo hi)).length ≤ 4 * (cnt * W) := by
    have hmem : ∀ x ∈ h3ReversedSquares lo hi, (natEnc x).length ≤ W := by
      intro x hx
      unfold h3ReversedSquares at hx
      rcases List.mem_filterMap.mp hx with ⟨b, _, hb⟩
      split_ifs at hb
      have hx_eq := Option.some.inj hb
      rw [← hx_eq]; exact le_trans (natEnc_length_mono (by omega : hi / 2 - 2 * b ^ 2 ≤ hi)) hhi
    have h1 := listBitEnc_natEnc_length_le hW hmem
    have h2 := h3ReversedSquares_length_le lo hi
    have h3 : (h3ReversedSquares lo hi).length * W ≤ cnt * W := Nat.mul_le_mul_right W h2
    linarith only [h1, h3]
  set ctx := (lo, (hi, bSt))
  have hctxL : (nat3Enc ctx).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (lo, (hi, bSt))
    have h2 := pairBitEnc_length natEnc natEnc (hi, bSt)
    dsimp only [nat3Enc, nat2Enc, ctx] at h1 h2 ⊢; omega
  have hStep : ∀ d ∈ List.range count,
      (natEnc d).length ≤ 2 * W ∧
      (tmH3RevStep M).timeOf (ctx, d) ≤ Cst * (Tm + W) ∧
      (tmH3RevStep M).spaceOf (ctx, d) ≤ Cst * (Sm + W) ∧
      (listBitEnc natEnc (h3RevStepFn ctx d)).length ≤ 10 * W := by
    intro d hd
    have hd_lt : d < count := List.mem_range.mp hd
    have hd_le : bSt + d ≤ bEnd ∨ bEnd < bSt := by dsimp only [count, bEnd, bSt] at hd_lt ⊢; omega
    have hbdL : (natEnc (bSt + d)).length ≤ 2 * W := by
      rcases hd_le with hle | hgt
      · exact le_trans (natEnc_length_mono hle) hbEndL
      · have hd0 : d = 0 := by dsimp only [count] at hd_lt; omega
        subst hd0; simp only [add_zero]; omega
    have hdL : (natEnc d).length ≤ 2 * W := le_trans (natEnc_length_mono (Nat.le_add_left d bSt)) hbdL
    have h := hCst lo hi bSt d W hW hlo hhi hbStL hdL hbdL
    exact ⟨hdL, h.1, h.2.1, h.2.2⟩
  have hRng := hCrng count trivial; dsimp only at hRng
  have hRngSz : (count + 1) * ((natEnc count).length + 1) ≤ 8 * (cnt * W) := by
    have h1 : count + 1 ≤ 2 * cnt := by omega
    have h2 : (natEnc count).length + 1 ≤ 4 * W := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : (2 * cnt) * (4 * W) = 8 * (cnt * W) := by ring
    omega
  have hRng_t : tmRange.timeOf count ≤ 8 * (C0 * BT) := by
    have h1 : Crng * (8 * (cnt * W)) ≤ C0 * (8 * BT) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BT])
    have h2 : C0 * (8 * BT) = 8 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf count ≤ 8 * (C0 * BS) := by
    have h1 : Crng * (8 * (cnt * W)) ≤ C0 * (8 * BS) := Nat.mul_le_mul hCrng_C (by linarith only [hcntW_BS])
    have h2 : C0 * (8 * BS) = 8 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRngL : (listBitEnc natEnc (List.range count)).length ≤ 8 * (cnt * W) := by
    have hmem : ∀ d ∈ List.range count, (natEnc d).length ≤ 2 * W := fun d hd => (hStep d hd).1
    have h1 := listBitEnc_natEnc_length_le (by omega : 1 ≤ 2 * W) hmem
    rw [List.length_range] at h1
    have h2 : count * (2 * W) ≤ cnt * (2 * W) := Nat.mul_le_mul_right _ hcnt_le
    have h3 : 4 * (cnt * (2 * W)) = 8 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM := tmListScanMap_const_bounds (tmH3RevStep M) ctx (List.range count)
    (9 * W) (2 * W) (Cst * (Tm + W)) (Cst * (Sm + W)) (10 * W) hctxL hStep
  dsimp only at hSM
  set rows := listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h3RevStepFn p.1 p.2)) ctx (List.range count)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 22 * (cnt * W) := by
    have h1 := hSM.2.2.2; rw [List.length_range] at h1
    have h2 : count * (2 * (10 * W) + 2) ≤ cnt * (22 * W) := Nat.mul_le_mul hcnt_le (by omega)
    have h3 : cnt * (22 * W) = 22 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM_t : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmH3RevStep M)).timeOf (ctx, List.range count) ≤
      1200 * (C0 * BT) := by
    have h1 := hSM.1; rw [List.length_range] at h1
    have h2 : count * (2 * (Cst * (Tm + W)) + 24 * (9 * W) + 10 * (2 * W) + 8 * (10 * W) + 60) ≤
        500 * (C0 * (cnt * (Tm + W))) := by
      have ha : 2 * (Cst * (Tm + W)) + 24 * (9 * W) + 10 * (2 * W) + 8 * (10 * W) + 60 ≤ 500 * (C0 * (Tm + W)) := by
        have h_cst : Cst * (Tm + W) ≤ C0 * (Tm + W) := Nat.mul_le_mul_right _ hCst_C
        have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cst, h_w, hW]
      have hb := Nat.mul_le_mul hcnt_le ha
      have hc : cnt * (500 * (C0 * (Tm + W))) = 500 * (C0 * (cnt * (Tm + W))) := by ring
      omega
    have h3 : C0 * (cnt * (Tm + W)) ≤ C0 * BT := Nat.mul_le_mul_left C0 (by dsimp only [BT]; omega)
    linarith only [h1, h2, h3, hRngL, hRowsL, hW_BT, hcntW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmH3RevStep M)).spaceOf (ctx, List.range count) ≤
      800 * (C0 * BS) := by
    have h1 := hSM.2.1
    have h2 : Cst * (Sm + W) ≤ 2 * (C0 * BS) := by
      have : Cst * (Sm + W) ≤ C0 * (2 * BS) := Nat.mul_le_mul hCst_C (by linarith only [hSm_BS, hW_BS])
      have : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [h1, h2, hRngL, hRowsL, hW_BS, hcntW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 23 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (23 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BT, h1_BT])
    have h2 : C0 * (23 * BT) = 23 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 23 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (23 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hcntW_BS, h1_BS])
    have h2 : C0 * (23 * BS) = 23 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hshLo1_t : tmNatShiftR1.timeOf lo ≤ 20 * W := by have h := tmNatShiftR1_timeOf_le lo; omega
  have hshLo1_s : tmNatShiftR1.spaceOf lo ≤ 20 * W := by have h := tmNatShiftR1_spaceOf_le lo; omega
  have hshLo2_t : tmNatShiftR1.timeOf (lo / 2) ≤ 20 * W := by have h := tmNatShiftR1_timeOf_le (lo / 2); omega
  have hshLo2_s : tmNatShiftR1.spaceOf (lo / 2) ≤ 20 * W := by have h := tmNatShiftR1_spaceOf_le (lo / 2); omega
  have hshHi1_t : tmNatShiftR1.timeOf hi ≤ 20 * W := by have h := tmNatShiftR1_timeOf_le hi; omega
  have hshHi1_s : tmNatShiftR1.spaceOf hi ≤ 20 * W := by have h := tmNatShiftR1_spaceOf_le hi; omega
  have hshHi2_t : tmNatShiftR1.timeOf (hi / 2) ≤ 20 * W := by have h := tmNatShiftR1_timeOf_le (hi / 2); omega
  have hshHi2_s : tmNatShiftR1.spaceOf (hi / 2) ≤ 20 * W := by have h := tmNatShiftR1_spaceOf_le (hi / 2); omega
  have hlo_div : lo / 2 / 2 = lo / 4 := by omega
  have hhi_div : hi / 2 / 2 = hi / 4 := by omega
  have hsq1_t : tmNatISqrt.timeOf (lo / 2 / 2) ≤ 10 ^ 9 * W ^ 2 := by
    rw [hlo_div]; have h := tmNatISqrt_timeOf_le (lo / 4)
    have h1 : ((natEnc (lo / 4)).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq1_s : tmNatISqrt.spaceOf (lo / 2 / 2) ≤ 40000 * W := by
    rw [hlo_div]; have := tmNatISqrt_spaceOf_le (lo / 4); omega
  have hsq2_t : tmNatISqrt.timeOf (hi / 2 / 2) ≤ 10 ^ 9 * W ^ 2 := by
    rw [hhi_div]; have h := tmNatISqrt_timeOf_le (hi / 4)
    have h1 : ((natEnc (hi / 4)).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq2_s : tmNatISqrt.spaceOf (hi / 2 / 2) ≤ 40000 * W := by
    rw [hhi_div]; have := tmNatISqrt_spaceOf_le (hi / 4); omega
  have hmx := hCmx (1, Nat.sqrt (lo / 4)) trivial; dsimp only at hmx
  have hmx_t : tmMaxNat.timeOf (1, Nat.sqrt (lo / 2 / 2)) ≤ 6 * (C0 * W) := by
    rw [hlo_div]
    have h1 : Cmx * ((nat2Enc (1, Nat.sqrt (lo / 4))).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmx_C (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx.1 (h2 ▸ h1)
  have hmx_s : tmMaxNat.spaceOf (1, Nat.sqrt (lo / 2 / 2)) ≤ 6 * (C0 * W) := by
    rw [hlo_div]
    have h1 : Cmx * ((nat2Enc (1, Nat.sqrt (lo / 4))).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmx_C (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx.2.1 (h2 ▸ h1)
  have hadd1_t : tmNatAdd.timeOf (Nat.sqrt (hi / 2 / 2), 1) ≤ 60 * W := by
    rw [hhi_div]; have h := tmNatAdd_timeOf_le (Nat.sqrt (hi / 4), 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd1_s : tmNatAdd.spaceOf (Nat.sqrt (hi / 2 / 2), 1) ≤ 60 * W := by
    rw [hhi_div]; have h := tmNatAdd_spaceOf_le (Nat.sqrt (hi / 4), 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hsub1_t : tmNatSub.timeOf (bEnd, bSt) ≤ 100 * W := by have h := tmNatSub_timeOf_le (bEnd, bSt); dsimp only at h; omega
  have hsub1_s : tmNatSub.spaceOf (bEnd, bSt) ≤ 100 * W := by have h := tmNatSub_spaceOf_le (bEnd, bSt); dsimp only at h; omega
  have hadd2_t : tmNatAdd.timeOf (bEnd - bSt, 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (bEnd - bSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd2_s : tmNatAdd.spaceOf (bEnd - bSt, 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (bEnd - bSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hC0W_T : C0 * W ≤ C0 * BT := Nat.mul_le_mul_left C0 hW_BT
  have hC0W_S : C0 * W ≤ C0 * BS := Nat.mul_le_mul_left C0 hW_BS
  -- Submachines of `tmH3ReversedSquares M`:
  let mLo := TM2Spec.fst natEnc natEnc
  let mHi := TM2Spec.snd natEnc natEnc
  let m1 := TM2Spec.const nat2Enc natEnc 1
  let mLo4 := TM2Spec.comp (TM2Spec.comp mLo tmNatShiftR1) tmNatShiftR1
  let mHi4 := TM2Spec.comp (TM2Spec.comp mHi tmNatShiftR1) tmNatShiftR1
  let mBSt := TM2Spec.comp (TM2Spec.pair m1 (TM2Spec.comp mLo4 tmNatISqrt)) tmMaxNat
  let mBEnd := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp mHi4 tmNatISqrt) m1) tmNatAdd
  let mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mBEnd mBSt) tmNatSub) m1) tmNatAdd
  let mRng := TM2Spec.comp mCnt tmRange
  let mCtx := TM2Spec.pair mLo (TM2Spec.pair mHi mBSt)
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmH3RevStep M))
  have ⟨hLo_t, hLo_s⟩ := tm_fst_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hHi_t, hHi_s⟩ := tm_snd_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨h1_t, h1_s⟩ := tm_const_ts nat2Enc natEnc 1 (lo, hi) hInL h1L
  have ⟨hL2_t, hL2_s⟩ := tm_comp_ts mLo tmNatShiftR1 (lo, hi) hLo_t hLo_s hshLo1_t hshLo1_s hInL hlo hlo2L
  have ⟨hL4_t, hL4_s⟩ := tm_comp_ts _ tmNatShiftR1 (lo, hi) hL2_t hL2_s hshLo2_t hshLo2_s hInL hlo2L (hlo_div.symm ▸ hlo4L)
  have ⟨hH2_t, hH2_s⟩ := tm_comp_ts mHi tmNatShiftR1 (lo, hi) hHi_t hHi_s hshHi1_t hshHi1_s hInL hhi hhi2L
  have ⟨hH4_t, hH4_s⟩ := tm_comp_ts _ tmNatShiftR1 (lo, hi) hH2_t hH2_s hshHi2_t hshHi2_s hInL hhi2L (hhi_div.symm ▸ hhi4L)
  have ⟨hSL4_t, hSL4_s⟩ := tm_comp_ts mLo4 tmNatISqrt (lo, hi) hL4_t hL4_s hsq1_t hsq1_s hInL (hlo_div.symm ▸ hlo4L) (hlo_div.symm ▸ hsqLo4L)
  have ⟨hBStP_t, hBStP_s, hBStP_o⟩ := tm_pair_ts m1 _ (lo, hi) h1_t h1_s hSL4_t hSL4_s hInL h1L (hlo_div.symm ▸ hsqLo4L)
  have hbStL' : (natEnc (max 1 (Nat.sqrt (lo / 2 / 2)))).length ≤ W := by rw [hlo_div]; exact hbStL
  have hbEndL' : (natEnc (Nat.sqrt (hi / 2 / 2) + 1)).length ≤ 2 * W := by rw [hhi_div]; exact hbEndL
  have ⟨hBSt_t, hBSt_s⟩ := tm_comp_ts _ tmMaxNat (lo, hi) hBStP_t hBStP_s hmx_t hmx_s hInL hBStP_o hbStL'
  have ⟨hSH4_t, hSH4_s⟩ := tm_comp_ts mHi4 tmNatISqrt (lo, hi) hH4_t hH4_s hsq2_t hsq2_s hInL (hhi_div.symm ▸ hhi4L) (hhi_div.symm ▸ hsqHi4L)
  have ⟨hBEndP_t, hBEndP_s, hBEndP_o⟩ := tm_pair_ts _ m1 (lo, hi) hSH4_t hSH4_s h1_t h1_s hInL (hhi_div.symm ▸ hsqHi4L) h1L
  have ⟨hBEnd_t, hBEnd_s⟩ := tm_comp_ts _ tmNatAdd (lo, hi) hBEndP_t hBEndP_s hadd1_t hadd1_s hInL hBEndP_o hbEndL'
  have hsub1_t' : tmNatSub.timeOf (Nat.sqrt (hi / 2 / 2) + 1, max 1 (Nat.sqrt (lo / 2 / 2))) ≤ 100 * W := by
    rw [hhi_div, hlo_div]; exact hsub1_t
  have hsub1_s' : tmNatSub.spaceOf (Nat.sqrt (hi / 2 / 2) + 1, max 1 (Nat.sqrt (lo / 2 / 2))) ≤ 100 * W := by
    rw [hhi_div, hlo_div]; exact hsub1_s
  have hsubL' : (natEnc (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)))).length ≤ 2 * W := by
    rw [hhi_div, hlo_div]; exact hsubL
  have ⟨hSubP_t, hSubP_s, hSubP_o⟩ := tm_pair_ts mBEnd mBSt (lo, hi) hBEnd_t hBEnd_s hBSt_t hBSt_s hInL hbEndL' hbStL'
  have ⟨hSub_t, hSub_s⟩ := tm_comp_ts _ tmNatSub (lo, hi) hSubP_t hSubP_s hsub1_t' hsub1_s' hInL hSubP_o hsubL'
  have hadd2_t' : tmNatAdd.timeOf (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)), 1) ≤ 80 * W := by
    rw [hhi_div, hlo_div]; exact hadd2_t
  have hadd2_s' : tmNatAdd.spaceOf (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)), 1) ≤ 80 * W := by
    rw [hhi_div, hlo_div]; exact hadd2_s
  have hcntL' : (natEnc (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1)).length ≤ 3 * W := by
    rw [hhi_div, hlo_div]; exact hcntL
  have ⟨hCntP_t, hCntP_s, hCntP_o⟩ := tm_pair_ts _ m1 (lo, hi) hSub_t hSub_s h1_t h1_s hInL hsubL' h1L
  have ⟨hCnt_t, hCnt_s⟩ := tm_comp_ts _ tmNatAdd (lo, hi) hCntP_t hCntP_s hadd2_t' hadd2_s' hInL hCntP_o hcntL'
  have hRng_t' : tmRange.timeOf (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1) ≤ 8 * (C0 * BT) := by
    rw [hhi_div, hlo_div]; exact hRng_t
  have hRng_s' : tmRange.spaceOf (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1) ≤ 8 * (C0 * BS) := by
    rw [hhi_div, hlo_div]; exact hRng_s
  have hRngL' : (listBitEnc natEnc (List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1))).length ≤ 8 * (cnt * W) := by
    rw [hhi_div, hlo_div]; exact hRngL
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mCnt tmRange (lo, hi) hCnt_t hCnt_s hRng_t' hRng_s' hInL hcntL' hRngL'
  have ⟨hHiSt_t, hHiSt_s, hHiSt_o⟩ := tm_pair_ts mHi mBSt (lo, hi) hHi_t hHi_s hBSt_t hBSt_s hInL hhi hbStL'
  have ⟨hCx_t, hCx_s, hCx_o⟩ := tm_pair_ts mLo _ (lo, hi) hLo_t hLo_s hHiSt_t hHiSt_s hInL hlo hHiSt_o
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mCtx mRng (lo, hi) hCx_t hCx_s hRg_t hRg_s hInL hCx_o hRngL'
  have hSM_t' : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmH3RevStep M)).timeOf
      ((lo, (hi, max 1 (Nat.sqrt (lo / 2 / 2)))), List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1)) ≤ 1200 * (C0 * BT) := by
    rw [hhi_div, hlo_div]; exact hSM_t
  have hSM_s' : (tmListScanMap nat3Enc natEnc (listBitEnc natEnc) _ (tmH3RevStep M)).spaceOf
      ((lo, (hi, max 1 (Nat.sqrt (lo / 2 / 2)))), List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1)) ≤ 800 * (C0 * BS) := by
    rw [hhi_div, hlo_div]; exact hSM_s
  have hRowsL' : (listBitEnc (listBitEnc natEnc) (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h3RevStepFn p.1 p.2))
      (lo, (hi, max 1 (Nat.sqrt (lo / 2 / 2)))) (List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1)))).length ≤ 22 * (cnt * W) := by
    rw [hhi_div, hlo_div]; exact hRowsL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmH3RevStep M)) (lo, hi)
    hScP_t hScP_s hSM_t' hSM_s' hInL hScP_o hRowsL'
  have hFl_t' : (tmListFlatten natEnc).timeOf (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h3RevStepFn p.1 p.2))
      (lo, (hi, max 1 (Nat.sqrt (lo / 2 / 2)))) (List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1))) ≤ 23 * (C0 * BT) := by
    rw [hhi_div, hlo_div]; exact hFl_t
  have hFl_s' : (tmListFlatten natEnc).spaceOf (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h3RevStepFn p.1 p.2))
      (lo, (hi, max 1 (Nat.sqrt (lo / 2 / 2)))) (List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1))) ≤ 23 * (C0 * BS) := by
    rw [hhi_div, hlo_div]; exact hFl_s
  have hOutL' : (listBitEnc natEnc (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h3RevStepFn p.1 p.2))
      (lo, (hi, max 1 (Nat.sqrt (lo / 2 / 2)))) (List.range (Nat.sqrt (hi / 2 / 2) + 1 - max 1 (Nat.sqrt (lo / 2 / 2)) + 1))).flatten).length ≤ 4 * (cnt * W) := by
    rw [hhi_div, hlo_div, ← h3ReversedSquares_eq_flatten lo hi]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) (lo, hi)
    hSc_t hSc_s hFl_t' hFl_s' hInL hRowsL' hOutL'
  have hmT : 10 ^ 14 * C0 * BT = 10 ^ 14 * (C0 * BT) := by ring
  have hmS : 10 ^ 14 * C0 * BS = 10 ^ 14 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).timeOf (lo, hi) ≤ 10 ^ 14 * C0 * BT
    linarith only [hAll_t, hW_BT, hW2_BT, hcntW_BT, hC0W_T, hBT_C, h1_BT, hmT]
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).spaceOf (lo, hi) ≤ 10 ^ 14 * C0 * BS
    linarith only [hAll_s, hW_BS, hcntW_BS, hC0W_S, hBS_C, h1_BS, hmS]

attribute [irreducible] tmH3ReversedSquares

/-! ## Section 4: `H₃` Diagonal Pair Generator (`h3DiagPoints` & `tmH3DiagPoints`) -/

/-- Pure `H₃` diagonal pair values in `[X, X + L)` for a single block `[lo, hiB)` with `a² < hiA`. -/
def h3DiagBlock (X L lo hiA hiB : ℕ) : List ℕ :=
  ((oddSquaresShifted lo hiA).map fun u =>
    ((h3ReversedSquares lo hiB).map fun v =>
      let a2 := lo + u; let b2 := hiB / 2 - v
      if decide (b2 + b2 ≤ a2) then
        let m := a2 - b2
        if decide (X ≤ m) then
          if decide (m < X + L) then [m] else []
        else []
      else []).flatten).flatten

/-- All `H₃` diagonal pair values `a^2 - 2 b^2 ∈ [X, X + L)` across `σ ∈ [0, h)` (with multiplicities). -/
def h3DiagPoints (X L yI h L2 : ℕ) : List ℕ :=
  ((List.range h).map fun σ =>
    let lo := yI + σ * L2
    let hiB := lo + L2
    let hiA := min hiB (2 * X + 2 * L)
    h3DiagBlock X L lo hiA hiB).flatten

/-- Elementary pure-`ℕ` bound: `Nat.sqrt (A + L2) - Nat.sqrt A ≤ L2 / (2 * Nat.sqrt A + 1) + 1`. -/
private lemma sqrt_add_sub_le (A L2 : ℕ) :
    Nat.sqrt (A + L2) - Nat.sqrt A ≤ L2 / (2 * Nat.sqrt A + 1) + 1 := by
  set s := Nat.sqrt A; set t := Nat.sqrt (A + L2)
  have hst : s ≤ t := Nat.sqrt_le_sqrt (Nat.le_add_right A L2)
  by_cases h1 : t ≤ s + 1
  · have hts : t - s ≤ 1 := by omega
    exact le_trans hts (Nat.le_add_left 1 _)
  · have hge2 : s + 2 ≤ t := by omega
    have hA_lt : A < (s + 1) * (s + 1) := Nat.lt_succ_sqrt A
    have ht_le : t * t ≤ A + L2 := Nat.sqrt_le (A + L2)
    have hmul : (t - s - 1) * (2 * s + 1) ≤ L2 := by
      have hts : 2 * s + 1 ≤ t + s := by omega
      have h1' : (t - s - 1) * (2 * s + 1) ≤ (t - s - 1) * (t + s) := Nat.mul_le_mul_left _ hts
      have h2' : (t - s) * (t + s) = t * t - s * s := by
        have : (t - s) * (t + s) + s * s = t * t := by
          zify [hst]; ring
        omega
      have h3' : (t - s - 1) * (t + s) + (t + s) = (t - s) * (t + s) := by
        have : t - s = (t - s - 1) + 1 := by omega
        calc (t - s - 1) * (t + s) + (t + s) = ((t - s - 1) + 1) * (t + s) := by ring
          _ = (t - s) * (t + s) := by rw [← this]
      have h4' : t * t - s * s ≤ 2 * s + L2 := by
        have : t * t ≤ s * s + 2 * s + L2 := by nlinarith only [hA_lt, ht_le]
        omega
      omega
    have hdiv : t - s - 1 ≤ L2 / (2 * s + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * s + 1)).mpr hmul
    dsimp only [s, t] at hdiv ⊢; omega

/-- Dyadic harmonic sum bound in pure `ℕ`: `∑_{σ ∈ [1, h)} (L2 / σ) ≤ (Nat.log 2 (h + 1) + 1) * L2`. -/
private lemma sum_div_harmonic_le (h L2 : ℕ) :
    (∑ σ ∈ Finset.Ico 1 h, L2 / σ) ≤ (Nat.log 2 (h + 1) + 1) * L2 := by
  have hdyad : ∀ (k : ℕ), (∑ σ ∈ Finset.Ico 1 (2 ^ k), L2 / σ) ≤ k * L2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ico 1 (2 ^ (k + 1)) = Finset.Ico 1 (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hdisj : Disjoint (Finset.Ico 1 (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hblk : ∑ σ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), L2 / σ ≤ L2 := by
        have hterm : ∀ σ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), L2 / σ ≤ L2 / 2 ^ k := fun σ hσ =>
          Nat.div_le_div_left (Finset.mem_Ico.mp hσ).1 (Nat.two_pow_pos k)
        calc ∑ σ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), L2 / σ
            ≤ ∑ _σ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), L2 / 2 ^ k := Finset.sum_le_sum hterm
          _ = (2 ^ (k + 1) - 2 ^ k) * (L2 / 2 ^ k) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          _ = 2 ^ k * (L2 / 2 ^ k) := by
              have : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
                have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                rw [hp, Nat.add_sub_cancel]
              rw [this]
          _ ≤ L2 := Nat.mul_div_le L2 (2 ^ k)
      have hmul : (k + 1) * L2 = k * L2 + L2 := by ring
      omega
  have hle_pow : h ≤ 2 ^ (Nat.log 2 (h + 1) + 1) :=
    le_trans (Nat.le_succ h) (le_of_lt (Nat.lt_pow_succ_log_self (by decide) (h + 1)))
  have hsub : Finset.Ico 1 h ⊆ Finset.Ico 1 (2 ^ (Nat.log 2 (h + 1) + 1)) := by
    intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
  exact le_trans (Finset.sum_le_sum_of_subset hsub) (hdyad _)

/-- **Diagonal Pair-Count Bound (`O(L₂ log h + h)`):**
Total number of candidate pairs `(a, b)` checked in `h3DiagPoints` (and hence `(h3DiagPoints ...).length`)
is at most `32 * (L₂ * (Nat.log 2 (h + 1) + 2) + h + 1)`. -/
theorem h3DiagPoints_pair_count_le (yI h L2 : ℕ) :
    (∑ σ ∈ Finset.range h,
      (Nat.sqrt (yI + (σ + 1) * L2) - Nat.sqrt (yI + σ * L2) + 2) *
        (Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2)) ≤
      32 * (L2 * (Nat.log 2 (h + 1) + 2) + h + 1) := by
  by_cases hh : h = 0
  · subst hh; simp
  have h0_lt : 0 < h := Nat.pos_of_ne_zero hh
  have hsplit : Finset.range h = {0} ∪ Finset.Ico 1 h := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 h) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have h0 : (Nat.sqrt (yI + (0 + 1) * L2) - Nat.sqrt (yI + 0 * L2) + 2) *
      (Nat.sqrt ((yI + (0 + 1) * L2) / 4) - Nat.sqrt ((yI + 0 * L2) / 4) + 2) ≤ 6 * L2 + 20 := by
    have hsqrt_sub : ∀ a b : ℕ, Nat.sqrt (a + b) - Nat.sqrt a ≤ Nat.sqrt b + 1 := fun a b => by
      have h1 : a + b < (Nat.sqrt a + Nat.sqrt b + 2) ^ 2 := by
        have ha := Nat.lt_succ_sqrt a; have hb := Nat.lt_succ_sqrt b
        nlinarith only [ha, hb]
      have h2 : Nat.sqrt (a + b) < Nat.sqrt a + Nat.sqrt b + 2 := Nat.sqrt_lt'.mpr h1
      omega
    have ha := hsqrt_sub yI L2
    have hb : Nat.sqrt ((yI + L2) / 4) - Nat.sqrt (yI / 4) ≤ Nat.sqrt L2 + 2 := by
      have hdiv : (yI + L2) / 4 ≤ yI / 4 + (L2 + 1) := by omega
      have h1 := Nat.sqrt_le_sqrt hdiv
      have h2 := hsqrt_sub (yI / 4) (L2 + 1)
      have h3 : Nat.sqrt (L2 + 1) ≤ Nat.sqrt L2 + 1 := by
        have hlt : L2 + 1 < (Nat.sqrt L2 + 2) ^ 2 := by
          have := Nat.lt_succ_sqrt L2; nlinarith only [this]
        have := Nat.sqrt_lt'.mpr hlt; omega
      have h1' : Nat.sqrt ((yI + L2) / 4) - Nat.sqrt (yI / 4) ≤ Nat.sqrt (yI / 4 + (L2 + 1)) - Nat.sqrt (yI / 4) :=
        Nat.sub_le_sub_right h1 _
      omega
    simp only [zero_add, one_mul, zero_mul, add_zero]
    have hsq : Nat.sqrt L2 * Nat.sqrt L2 ≤ L2 := Nat.sqrt_le L2
    have hmul : (Nat.sqrt (yI + L2) - Nat.sqrt yI + 2) *
        (Nat.sqrt ((yI + L2) / 4) - Nat.sqrt (yI / 4) + 2) ≤ (Nat.sqrt L2 + 3) * (Nat.sqrt L2 + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hmul, hsq]
  have hrest : ∀ σ ∈ Finset.Ico 1 h,
      (Nat.sqrt (yI + (σ + 1) * L2) - Nat.sqrt (yI + σ * L2) + 2) *
        (Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2) ≤
        4 * (L2 / σ) + 32 := by
    intro σ hσ
    have hσ1 : 1 ≤ σ := (Finset.mem_Ico.mp hσ).1
    set A := yI + σ * L2
    have hrew : yI + (σ + 1) * L2 = A + L2 := by dsimp only [A]; ring
    rw [hrew]
    have ha := sqrt_add_sub_le A L2
    have hdivA : (A + L2) / 4 ≤ A / 4 + (L2 / 4 + 1) := by omega
    have hb1 : Nat.sqrt ((A + L2) / 4) - Nat.sqrt (A / 4) ≤
        (L2 / 4 + 1) / (2 * Nat.sqrt (A / 4) + 1) + 1 :=
      le_trans (Nat.sub_le_sub_right (Nat.sqrt_le_sqrt hdivA) _) (sqrt_add_sub_le (A / 4) (L2 / 4 + 1))
    have hsq_half : Nat.sqrt A ≤ 2 * Nat.sqrt (A / 4) + 1 := by
      have h1 : A / 4 < (Nat.sqrt (A / 4) + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (A / 4)
      have hdiv4 : A ≤ 4 * (A / 4) + 3 := by omega
      have h2 : A < (2 * Nat.sqrt (A / 4) + 2) ^ 2 := by nlinarith only [h1, hdiv4]
      have h3 : Nat.sqrt A < 2 * Nat.sqrt (A / 4) + 2 := Nat.sqrt_lt'.mpr h2
      omega
    have hq_le : (L2 / 4 + 1) / (2 * Nat.sqrt (A / 4) + 1) ≤ L2 / (2 * Nat.sqrt A + 1) + 1 := by
      have h1 : (L2 / 4) / (2 * Nat.sqrt (A / 4) + 1) ≤ L2 / (2 * Nat.sqrt A + 1) := by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left (by omega) (by omega)
      have h2 : (L2 / 4 + 1) / (2 * Nat.sqrt (A / 4) + 1) ≤ (L2 / 4) / (2 * Nat.sqrt (A / 4) + 1) + 1 := by
        have hpos : 0 < 2 * Nat.sqrt (A / 4) + 1 := by omega
        exact (Nat.div_le_iff_le_mul_add_pred hpos).mpr (by
          have := Nat.div_add_mod (L2 / 4) (2 * Nat.sqrt (A / 4) + 1)
          have := Nat.mod_lt (L2 / 4) hpos
          nlinarith)
      omega
    set q := L2 / (2 * Nat.sqrt A + 1)
    have hq_sq : q * q ≤ L2 / σ := by
      have h1 : q * (2 * Nat.sqrt A + 1) ≤ L2 := Nat.div_mul_le_self L2 _
      have h2 : A < (Nat.sqrt A + 1) * (Nat.sqrt A + 1) := Nat.lt_succ_sqrt A
      have h3 : 4 * A ≤ (2 * Nat.sqrt A + 1) * (2 * Nat.sqrt A + 1) + 4 * Nat.sqrt A + 4 := by nlinarith only [h2]
      -- Even simpler: `σ * L2 ≤ A < (Nat.sqrt A + 1)^2 ≤ (2 * Nat.sqrt A + 1)^2`!
      have h4 : σ * L2 ≤ (2 * Nat.sqrt A + 1) * (2 * Nat.sqrt A + 1) := by
        have hσL : σ * L2 ≤ A := by dsimp only [A]; omega
        nlinarith only [hσL, h2]
      have h5 : (q * q) * (σ * L2) ≤ L2 * L2 := by
        calc (q * q) * (σ * L2)
            ≤ (q * q) * ((2 * Nat.sqrt A + 1) * (2 * Nat.sqrt A + 1)) := Nat.mul_le_mul_left _ h4
          _ = (q * (2 * Nat.sqrt A + 1)) * (q * (2 * Nat.sqrt A + 1)) := by ring
          _ ≤ L2 * L2 := Nat.mul_le_mul h1 h1
      by_cases hL0 : L2 = 0
      · subst hL0; simp [q]
      · have h6 : q * q * σ ≤ L2 := by
          have : (q * q * σ) * L2 ≤ L2 * L2 := by
            have : (q * q * σ) * L2 = (q * q) * (σ * L2) := by ring
            rw [this]; exact h5
          exact Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero hL0)
        exact (Nat.le_div_iff_mul_le (by omega : 0 < σ)).mpr h6
    have hprod : (q + 3) * (q + 4) ≤ 2 * (q * q) + 28 := by
      -- `(q+3)(q+4) = q^2 + 7q + 12 ≤ 2 q^2 + 28` since `q^2 - 7q + 16 ≥ 0` (always true for `q : ℕ`!)
      by_cases hq7 : q ≤ 7
      · nlinarith only [hq7]
      · nlinarith only [hq7]
    have hle1 : Nat.sqrt (A + L2) - Nat.sqrt A + 2 ≤ q + 3 := by omega
    have hle2 : Nat.sqrt ((A + L2) / 4) - Nat.sqrt (A / 4) + 2 ≤ q + 4 := by omega
    have hle3 := Nat.mul_le_mul hle1 hle2
    omega
  have hsum_rest := Finset.sum_le_sum hrest
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsum_rest
  have hharm := sum_div_harmonic_le h L2
  have hmul_h : (Nat.log 2 (h + 1) + 1) * L2 = L2 * (Nat.log 2 (h + 1) + 1) := mul_comm _ _
  have hdist : 32 * (L2 * (Nat.log 2 (h + 1) + 2) + h + 1) =
      32 * (L2 * (Nat.log 2 (h + 1) + 1)) + 32 * L2 + 32 * h + 32 := by ring
  omega

theorem h3DiagPoints_length_le (X L yI h L2 : ℕ) :
    (h3DiagPoints X L yI h L2).length ≤ 32 * (L2 * (Nat.log 2 (h + 1) + 2) + h + 1) := by
  unfold h3DiagPoints
  rw [List.length_flatten, List.map_map]
  have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  rw [hsum_rng]
  refine le_trans (Finset.sum_le_sum fun σ _ => ?_) (h3DiagPoints_pair_count_le yI h L2)
  dsimp only [Function.comp_apply, h3DiagBlock]
  have hblk_len : ∀ (us vs : List ℕ) (f : ℕ → ℕ → List ℕ),
      (∀ u v, (f u v).length ≤ 1) →
      ((us.map fun u => (vs.map fun v => f u v).flatten).flatten).length ≤ us.length * vs.length := by
    intro us vs f hf
    have hinner : ∀ u, ((vs.map fun v => f u v).flatten).length ≤ vs.length := by
      intro u; induction vs with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have := hf u v; omega
    induction us with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      have hu := hinner u
      have : (us.length + 1) * vs.length = vs.length + us.length * vs.length := by ring
      omega
  refine le_trans (hblk_len _ _ _ (fun _ _ => by split_ifs <;> simp)) ?_
  have ha := oddSquaresShifted_length_le (yI + σ * L2) (min (yI + σ * L2 + L2) (2 * X + 2 * L))
  have hb := h3ReversedSquares_length_le (yI + σ * L2) (yI + σ * L2 + L2)
  have hrew : yI + σ * L2 + L2 = yI + (σ + 1) * L2 := by ring
  have hmin : Nat.sqrt (min (yI + σ * L2 + L2) (2 * X + 2 * L)) ≤ Nat.sqrt (yI + (σ + 1) * L2) :=
    Nat.sqrt_le_sqrt (hrew ▸ min_le_left _ _)
  have hb' : (h3ReversedSquares (yI + σ * L2) (yI + σ * L2 + L2)).length ≤
      Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2 := by
    rw [← hrew]; exact hb
  exact Nat.mul_le_mul (by omega) hb'

/-- **Exact Multiplicity Theorem for `h3DiagPoints`:**
For every `m ∈ [X, X + L)`, `(h3DiagPoints X L yI h L2).count m` equals the exact `nearDiagCount`
sum in `h3_interval_partition`! -/
theorem h3DiagPoints_count {X L yI h L2 m : ℕ}
    (hyI_ev : 2 ∣ yI) (hL2_ev : 2 ∣ L2) (hm_lo : X ≤ m) (hm_hi : m < X + L) :
    (h3DiagPoints X L yI h L2).count m =
      ∑ σ ∈ Finset.range h,
        ((Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 m).filter fun p =>
          Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = m ∧
          yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
          yI + σ * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ + 1) * L2).card := by
  unfold h3DiagPoints
  have hcount_flatten : ∀ (ls : List (List ℕ)), ls.flatten.count m = (ls.map (fun l => l.count m)).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons l ls ih => simp [List.count_append, ih]
  have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  rw [hcount_flatten, List.map_map, hsum_rng]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only [Function.comp_apply, h3DiagBlock]
  set lo := yI + σ * L2
  set hiB := lo + L2
  have hhiB_eq : hiB = yI + (σ + 1) * L2 := by dsimp only [hiB, lo]; ring
  set hiA := min hiB (2 * X + 2 * L)
  have hhiB_ev : 2 ∣ hiB := by
    rcases hyI_ev with ⟨yH, hyH⟩; rcases hL2_ev with ⟨lH, hlH⟩
    exact ⟨yH + (σ + 1) * lH, by rw [hhiB_eq, hyH, hlH]; ring⟩
  rw [hcount_flatten, List.map_map]
  have hmap_sum : ∀ (l : List ℕ) (f : ℕ → ℕ), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
    intro l f hl; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      have hnot : a ∉ l.toFinset := by simpa using hl.1
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hl.2]
  rw [hmap_sum _ _ (oddSquaresShifted_nodup lo hiA)]
  have hinner : ∀ u ∈ (oddSquaresShifted lo hiA).toFinset,
      ((h3ReversedSquares lo hiB).map fun v =>
        if decide ((hiB / 2 - v) + (hiB / 2 - v) ≤ lo + u) then
          if decide (X ≤ lo + u - (hiB / 2 - v)) then
            if decide (lo + u - (hiB / 2 - v) < X + L) then [lo + u - (hiB / 2 - v)] else []
          else []
        else []).flatten.count m =
      ∑ v ∈ (h3ReversedSquares lo hiB).toFinset,
        if (hiB / 2 - v) + (hiB / 2 - v) ≤ lo + u ∧ lo + u - (hiB / 2 - v) = m then 1 else 0 := by
    intro u _
    rw [hcount_flatten, List.map_map, hmap_sum _ _ (h3ReversedSquares_nodup hhiB_ev)]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [Function.comp_apply]
    by_cases h1 : (hiB / 2 - v) + (hiB / 2 - v) ≤ lo + u
    · by_cases h2 : lo + u - (hiB / 2 - v) = m
      · simp [h1, h2, hm_lo, hm_hi]
      · simp only [h1, decide_true, ↓reduceIte, h2, and_false]
        split_ifs <;> simp [h2]
    · simp [h1]
  trans ∑ u ∈ (oddSquaresShifted lo hiA).toFinset, ∑ v ∈ (h3ReversedSquares lo hiB).toFinset,
      if (hiB / 2 - v) + (hiB / 2 - v) ≤ lo + u ∧ lo + u - (hiB / 2 - v) = m then 1 else 0
  · exact Finset.sum_congr rfl hinner
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  symm
  rw [← hhiB_eq]
  refine Finset.card_bij (fun p _ => (p.1 ^ 2 - lo, hiB / 2 - 2 * p.2 ^ 2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨_, _⟩, ⟨hb1, _⟩⟩, ha_odd, h2ba, hsub, hloA, hhiA', hloB, hhiB'⟩
    have h2b_le : 2 * p.2 ^ 2 ≤ hiB / 2 := by omega
    have h4b_le : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [h2ba]
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    exact ⟨⟨(oddSquaresShifted_mem_iff lo hiA _).mpr ⟨p.1, ha_odd, hloA, hhiA', rfl⟩,
            (h3ReversedSquares_mem_iff hhiB_ev _).mpr ⟨p.2, hb1, hloB, hhiB', rfl⟩⟩,
           by omega, by omega⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter] at hp1 hp2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hsq1 : p1.1 ^ 2 = p2.1 ^ 2 := by omega
    have ha : p1.1 = p2.1 := by nlinarith only [hsq1]
    have h2b1 : 2 * p1.2 ^ 2 ≤ hiB / 2 := by omega
    have h2b2 : 2 * p2.2 ^ 2 ≤ hiB / 2 := by omega
    have hsq2 : p1.2 ^ 2 = p2.2 ^ 2 := by omega
    have hb : p1.2 = p2.2 := by nlinarith only [hsq2]
    exact Prod.ext ha hb
  · intro uv huv
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at huv
    rcases huv with ⟨⟨hu, hv⟩, hle, hsub⟩
    rcases (oddSquaresShifted_mem_iff lo hiA uv.1).mp hu with ⟨a, ha_odd, hloA, hhiA', hax⟩
    rcases (h3ReversedSquares_mem_iff hhiB_ev uv.2).mp hv with ⟨b, hb1, hloB, hhiB', hby⟩
    have h2b_le : 2 * b ^ 2 ≤ hiB / 2 := by omega
    have h4b_le : 4 * b ^ 2 ≤ a ^ 2 := by omega
    have h2ba : 2 * b ≤ a := by nlinarith only [h4b_le]
    have hsub' : a ^ 2 - 2 * b ^ 2 = m := by omega
    have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
    have ha_le : a ≤ 2 * m := by
      have : a ^ 2 ≤ 2 * m := by omega
      nlinarith only [ha1, this]
    have hb_le : b ≤ m := by
      have : b ^ 2 ≤ m := by omega
      nlinarith only [hb1, this]
    refine ⟨(a, b), ?_, Prod.ext hax hby⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, ha_odd, h2ba, hsub', hloA, hhiA', hloB, hhiB'⟩

/-- Context for inner `v`-loop of `h3DiagBlock`: `(X, (X + L, (lo + u, hiB / 2)))`. -/
private def h3DiagVStepFn (ctx : ℕ × (ℕ × (ℕ × ℕ))) (v : ℕ) : List ℕ :=
  let X := ctx.1; let Xhi := ctx.2.1; let a2 := ctx.2.2.1; let b2 := ctx.2.2.2 - v
  if decide (b2 + b2 ≤ a2) then
    let m := a2 - b2
    if decide (X ≤ m) then
      if decide (m < Xhi) then [m] else []
    else []
  else []

private noncomputable def tmH3DiagVStep :
    TM2Spec (pairBitEnc nat4REnc natEnc) (pairBitEnc nat4REnc (listBitEnc natEnc))
      (fun p => (p.1, h3DiagVStepFn p.1 p.2)) :=
  let eIn := pairBitEnc nat4REnc natEnc
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mV := TM2Spec.snd nat4REnc natEnc
  let mX := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mR1 := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mXhi := TM2Spec.comp mR1 (TM2Spec.fst natEnc nat2Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mA2 := TM2Spec.comp mR2 (TM2Spec.fst natEnc natEnc)
  let mHH := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.pair mHH mV) tmNatSub
  let m2B2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let mLe := TM2Spec.comp (TM2Spec.pair m2B2 mA2) tmNatLe
  let mM := TM2Spec.comp (TM2Spec.pair mA2 mB2) tmNatSub
  let mLo := TM2Spec.comp (TM2Spec.pair mX mM) tmNatLe
  let mHi := TM2Spec.comp (TM2Spec.pair mM mXhi) tmNatLt
  let mVal := TM2Spec.comp mM (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  let mRes := TM2Spec.cond mLe (TM2Spec.cond mLo (TM2Spec.cond mHi mVal mNil) mNil) mNil
  tmSpecCongr (TM2Spec.pair mCtx mRes) (fun _ => rfl)

private lemma isLinM_tmH3DiagVStep : IsLinM tmH3DiagVStep := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 9 * C0, fun q _ => ?_⟩
  rcases q with ⟨⟨X, ⟨Xhi, ⟨a2, hh⟩⟩⟩, v⟩
  set ctx : nat4R := (X, (Xhi, (a2, hh)))
  set L := (pairBitEnc nat4REnc natEnc (ctx, v)).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hW_parts : (natEnc X).length + (natEnc Xhi).length + (natEnc a2).length +
      (natEnc hh).length + (natEnc v).length ≤ L := by
    have h0 := pairBitEnc_length nat4REnc natEnc (ctx, v)
    have h1 := pairBitEnc_length natEnc nat3Enc (X, (Xhi, (a2, hh)))
    have h2 := pairBitEnc_length natEnc nat2Enc (Xhi, (a2, hh))
    have h3 := pairBitEnc_length natEnc natEnc (a2, hh)
    dsimp only [L, nat4REnc, nat3Enc, nat2Enc, ctx] at h0 h1 h2 h3 ⊢; omega
  have hInL : (pairBitEnc nat4REnc natEnc (ctx, v)).length ≤ L := by dsimp only [L]; omega
  have hctxL : (nat4REnc ctx).length ≤ L := by
    have := pairBitEnc_length nat4REnc natEnc (ctx, v); dsimp only [L] at this ⊢; omega
  have hR1L : (nat3Enc (Xhi, (a2, hh))).length ≤ L := by
    have := pairBitEnc_length natEnc nat3Enc ctx; dsimp only [nat4REnc, ctx] at hctxL this; omega
  have hR2L : (nat2Enc (a2, hh)).length ≤ L := by
    have := pairBitEnc_length natEnc nat2Enc (Xhi, (a2, hh)); dsimp only [nat3Enc] at hR1L this; omega
  have hXL : (natEnc X).length ≤ L := by omega
  have hXhiL : (natEnc Xhi).length ≤ L := by omega
  have hA2L : (natEnc a2).length ≤ L := by omega
  have hHHL : (natEnc hh).length ≤ L := by omega
  have hvL : (natEnc v).length ≤ L := by omega
  set b2 := hh - v; set m := a2 - b2
  have hb2L : (natEnc b2).length ≤ L := le_trans (natEnc_length_sub_le hh v) hHHL
  have h2b2L : (natEnc (b2 + b2)).length ≤ 2 * L := by have := natEnc_length_add_le b2 b2; omega
  have hmL : (natEnc m).length ≤ L := le_trans (natEnc_length_sub_le a2 b2) hA2L
  have hResOut : (listBitEnc natEnc [m]).length ≤ 4 * L := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 1 := by simp [listBitEnc]
  have hOutL : (listBitEnc natEnc (h3DiagVStepFn ctx v)).length ≤ 4 * L := by
    unfold h3DiagVStepFn; dsimp only [ctx]
    split_ifs
    · simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change 2 * (natEnc m).length + 2 ≤ 4 * L; omega
    · simp [listBitEnc]
    · simp [listBitEnc]
    · simp [listBitEnc]
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hL_C : L ≤ C0 * L := Nat.le_mul_of_pos_left L hC1
  have hsub1_t : tmNatSub.timeOf (hh, v) ≤ 80 * L := by have h := tmNatSub_timeOf_le (hh, v); dsimp only at h; omega
  have hsub1_s : tmNatSub.spaceOf (hh, v) ≤ 80 * L := by have h := tmNatSub_spaceOf_le (hh, v); dsimp only at h; omega
  have hadd_t : tmNatAdd.timeOf (b2, b2) ≤ 80 * L := by have h := tmNatAdd_timeOf_le (b2, b2); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (b2, b2) ≤ 80 * L := by have h := tmNatAdd_spaceOf_le (b2, b2); dsimp only at h; omega
  have hle1_t : tmNatLe.timeOf (b2 + b2, a2) ≤ 100 * L := by have h := tmNatLe_timeOf_le (b2 + b2, a2); dsimp only at h; omega
  have hle1_s : tmNatLe.spaceOf (b2 + b2, a2) ≤ 100 * L := by have h := tmNatLe_spaceOf_le (b2 + b2, a2); dsimp only at h; omega
  have hsub2_t : tmNatSub.timeOf (a2, b2) ≤ 80 * L := by have h := tmNatSub_timeOf_le (a2, b2); dsimp only at h; omega
  have hsub2_s : tmNatSub.spaceOf (a2, b2) ≤ 80 * L := by have h := tmNatSub_spaceOf_le (a2, b2); dsimp only at h; omega
  have hle2_t : tmNatLe.timeOf (X, m) ≤ 80 * L := by have h := tmNatLe_timeOf_le (X, m); dsimp only at h; omega
  have hle2_s : tmNatLe.spaceOf (X, m) ≤ 80 * L := by have h := tmNatLe_spaceOf_le (X, m); dsimp only at h; omega
  have hlt_t : tmNatLt.timeOf (m, Xhi) ≤ 80 * L := by have h := tmNatLt_timeOf_le (m, Xhi); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (m, Xhi) ≤ 80 * L := by have h := tmNatLt_spaceOf_le (m, Xhi); dsimp only at h; omega
  have hsg := hCs m trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf m ≤ 2 * (C0 * L) := by
    have h1 : Cs * ((natEnc m).length + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * L) = 2 * (C0 * L) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf m ≤ 2 * (C0 * L) := by
    have h1 : Cs * ((natEnc m).length + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * L) = 2 * (C0 * L) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat4REnc natEnc
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mV := TM2Spec.snd nat4REnc natEnc
  let mX := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mR1 := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mXhi := TM2Spec.comp mR1 (TM2Spec.fst natEnc nat2Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mA2 := TM2Spec.comp mR2 (TM2Spec.fst natEnc natEnc)
  let mHH := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.pair mHH mV) tmNatSub
  let m2B2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let mLe := TM2Spec.comp (TM2Spec.pair m2B2 mA2) tmNatLe
  let mM := TM2Spec.comp (TM2Spec.pair mA2 mB2) tmNatSub
  let mLo := TM2Spec.comp (TM2Spec.pair mX mM) tmNatLe
  let mHi := TM2Spec.comp (TM2Spec.pair mM mXhi) tmNatLt
  let mVal := TM2Spec.comp mM (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat4REnc natEnc (ctx, v) hctxL hvL
  have ⟨hV_t, hV_s⟩ := tm_snd_ts nat4REnc natEnc (ctx, v) hctxL hvL
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat3Enc ctx hXL hR1L
  have ⟨hR1f_t, hR1f_s⟩ := tm_snd_ts natEnc nat3Enc ctx hXL hR1L
  have ⟨hX_t, hX_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) (ctx, v) hCx_t hCx_s hXf_t hXf_s hInL hctxL hXL
  have ⟨hR1_t, hR1_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) (ctx, v) hCx_t hCx_s hR1f_t hR1f_s hInL hctxL hR1L
  have ⟨hXhif_t, hXhif_s⟩ := tm_fst_ts natEnc nat2Enc (Xhi, (a2, hh)) hXhiL hR2L
  have ⟨hR2f_t, hR2f_s⟩ := tm_snd_ts natEnc nat2Enc (Xhi, (a2, hh)) hXhiL hR2L
  have ⟨hXhi_t, hXhi_s⟩ := tm_comp_ts mR1 (TM2Spec.fst _ _) (ctx, v) hR1_t hR1_s hXhif_t hXhif_s hInL hR1L hXhiL
  have ⟨hR2_t, hR2_s⟩ := tm_comp_ts mR1 (TM2Spec.snd _ _) (ctx, v) hR1_t hR1_s hR2f_t hR2f_s hInL hR1L hR2L
  have ⟨hA2f_t, hA2f_s⟩ := tm_fst_ts natEnc natEnc (a2, hh) hA2L hHHL
  have ⟨hHHf_t, hHHf_s⟩ := tm_snd_ts natEnc natEnc (a2, hh) hA2L hHHL
  have ⟨hA2_t, hA2_s⟩ := tm_comp_ts mR2 (TM2Spec.fst _ _) (ctx, v) hR2_t hR2_s hA2f_t hA2f_s hInL hR2L hA2L
  have ⟨hHH_t, hHH_s⟩ := tm_comp_ts mR2 (TM2Spec.snd _ _) (ctx, v) hR2_t hR2_s hHHf_t hHHf_s hInL hR2L hHHL
  have ⟨hB2p_t, hB2p_s, hB2p_o⟩ := tm_pair_ts mHH mV (ctx, v) hHH_t hHH_s hV_t hV_s hInL hHHL hvL
  have ⟨hB2_t, hB2_s⟩ := tm_comp_ts _ tmNatSub (ctx, v) hB2p_t hB2p_s hsub1_t hsub1_s hInL hB2p_o hb2L
  have ⟨h2p_t, h2p_s, h2p_o⟩ := tm_pair_ts mB2 mB2 (ctx, v) hB2_t hB2_s hB2_t hB2_s hInL hb2L hb2L
  have ⟨h2B2_t, h2B2_s⟩ := tm_comp_ts _ tmNatAdd (ctx, v) h2p_t h2p_s hadd_t hadd_s hInL h2p_o h2b2L
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hLep_t, hLep_s, hLep_o⟩ := tm_pair_ts m2B2 mA2 (ctx, v) h2B2_t h2B2_s hA2_t hA2_s hInL h2b2L hA2L
  have ⟨hLe_t, hLe_s⟩ := tm_comp_ts _ tmNatLe (ctx, v) hLep_t hLep_s hle1_t hle1_s hInL hLep_o (hbL _)
  have ⟨hMp_t, hMp_s, hMp_o⟩ := tm_pair_ts mA2 mB2 (ctx, v) hA2_t hA2_s hB2_t hB2_s hInL hA2L hb2L
  have ⟨hM_t, hM_s⟩ := tm_comp_ts _ tmNatSub (ctx, v) hMp_t hMp_s hsub2_t hsub2_s hInL hMp_o hmL
  have ⟨hLop_t, hLop_s, hLop_o⟩ := tm_pair_ts mX mM (ctx, v) hX_t hX_s hM_t hM_s hInL hXL hmL
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts _ tmNatLe (ctx, v) hLop_t hLop_s hle2_t hle2_s hInL hLop_o (hbL _)
  have ⟨hHip_t, hHip_s, hHip_o⟩ := tm_pair_ts mM mXhi (ctx, v) hM_t hM_s hXhi_t hXhi_s hInL hmL hXhiL
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts _ tmNatLt (ctx, v) hHip_t hHip_s hlt_t hlt_s hInL hHip_o (hbL _)
  have ⟨hVal_t, hVal_s⟩ := tm_comp_ts mM (tmListSingleton natEnc) (ctx, v) hM_t hM_s hsg_t hsg_s hInL hmL hResOut
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] (ctx, v) hInL hNilL
  have hNilL' : (listBitEnc natEnc ([] : List ℕ)).length ≤ 4 * L := le_trans hNilL (by omega)
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mHi mVal mNil (ctx, v) hHi_t hHi_s hVal_t hVal_s hNil_t hNil_s hInL hResOut hNilL'
  have ⟨hC2_t, hC2_s, hC2_o⟩ := tm_cond_ts3 mLo (TM2Spec.cond mHi mVal mNil) mNil (ctx, v) hLo_t hLo_s hC1_t hC1_s hNil_t hNil_s hInL hC1_o hNilL'
  let mRes := TM2Spec.cond mLe (TM2Spec.cond mLo (TM2Spec.cond mHi mVal mNil) mNil) mNil
  have ⟨hRes_t, hRes_s, hRes_o⟩ := tm_cond_ts3 mLe (TM2Spec.cond mLo (TM2Spec.cond mHi mVal mNil) mNil) mNil (ctx, v) hLe_t hLe_s hC2_t hC2_s hNil_t hNil_s hInL hC2_o hNilL'
  have ⟨hAll_t, hAll_s, hAll_o⟩ := tm_pair_ts mCtx mRes (ctx, v) hCx_t hCx_s hRes_t hRes_s hInL hctxL hRes_o
  have hm : 10 ^ 9 * C0 * L = 10 ^ 9 * (C0 * L) := by ring
  refine ⟨?_, ?_, ?_⟩
  · change (TM2Spec.pair mCtx mRes).timeOf (ctx, v) ≤ 10 ^ 9 * C0 * L; linarith only [hAll_t, hL_C, hL1, hm]
  · change (TM2Spec.pair mCtx mRes).spaceOf (ctx, v) ≤ 10 ^ 9 * C0 * L; linarith only [hAll_s, hL_C, hL1, hm]
  · change (pairBitEnc nat4REnc (listBitEnc natEnc) (ctx, h3DiagVStepFn ctx v)).length ≤ 10 ^ 9 * C0 * L
    rw [pairBitEnc_length]; dsimp only; linarith only [hctxL, hOutL, hL_C, hL1, hm]

attribute [irreducible] tmH3DiagVStep

private abbrev H3DiagUCtx := nat4R × List ℕ
private abbrev h3DiagUCtxEnc : H3DiagUCtx → List Bool := pairBitEnc nat4REnc (listBitEnc natEnc)

/-- Outer `u`-step for `h3DiagBlock`: ctx = `((X, (X + L, (lo, hiB / 2))), vs)`. -/
private def h3DiagUStepFn (ctx : H3DiagUCtx) (u : ℕ) : List ℕ :=
  let X := ctx.1.1; let Xhi := ctx.1.2.1; let lo := ctx.1.2.2.1; let hh := ctx.1.2.2.2
  (ctx.2.map fun v => h3DiagVStepFn (X, (Xhi, (lo + u, hh))) v).flatten

private noncomputable def tmH3DiagUStepCore :=
  let mCtx := TM2Spec.fst h3DiagUCtxEnc natEnc
  let mU := TM2Spec.snd h3DiagUCtxEnc natEnc
  let mP4 := TM2Spec.comp mCtx (TM2Spec.fst nat4REnc (listBitEnc natEnc))
  let mVs := TM2Spec.comp mCtx (TM2Spec.snd nat4REnc (listBitEnc natEnc))
  let mX := TM2Spec.comp mP4 (TM2Spec.fst natEnc nat3Enc)
  let mR1 := TM2Spec.comp mP4 (TM2Spec.snd natEnc nat3Enc)
  let mXhi := TM2Spec.comp mR1 (TM2Spec.fst natEnc nat2Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mLo := TM2Spec.comp mR2 (TM2Spec.fst natEnc natEnc)
  let mHH := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  let mA2 := TM2Spec.comp (TM2Spec.pair mLo mU) tmNatAdd
  let mVCtx := TM2Spec.pair mX (TM2Spec.pair mXhi (TM2Spec.pair mA2 mHH))
  let mScan := TM2Spec.comp (TM2Spec.pair mVCtx mVs)
    (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ tmH3DiagVStep)
  let mRes := TM2Spec.comp mScan (tmListFlatten natEnc)
  TM2Spec.pair mCtx mRes

private noncomputable def tmH3DiagUStep :
    TM2Spec (pairBitEnc h3DiagUCtxEnc natEnc) (pairBitEnc h3DiagUCtxEnc (listBitEnc natEnc))
      (fun p => (p.1, h3DiagUStepFn p.1 p.2)) :=
  tmSpecCongr tmH3DiagUStepCore (fun p => by
    dsimp only [Function.comp_apply, h3DiagUStepFn]
    rw [listScanMap_constState_eq])

private lemma tmH3DiagUStep_bounds :
    ∃ C : ℕ, ∀ (X Xhi lo hh u W : ℕ) (vs : List ℕ), 1 ≤ W →
      (natEnc X).length ≤ W → (natEnc Xhi).length ≤ W → (natEnc lo).length ≤ W →
      (natEnc hh).length ≤ W → (natEnc u).length ≤ W →
      (∀ v ∈ vs, (natEnc v).length ≤ W) →
      let ctx : H3DiagUCtx := ((X, (Xhi, (lo, hh))), vs)
      (tmH3DiagUStep).timeOf (ctx, u) ≤ C * ((vs.length + 1) * W) ∧
      (tmH3DiagUStep).spaceOf (ctx, u) ≤ C * ((vs.length + 1) * W) ∧
      (listBitEnc natEnc (h3DiagUStepFn ctx u)).length ≤ 8 * ((vs.length + 1) * W) := by
  obtain ⟨Cv, hCv⟩ := isLinM_tmH3DiagVStep
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cv + Cfl + 1
  refine ⟨10 ^ 9 * C0, fun X Xhi lo hh u W vs hW hX hXhi hlo hhh hu hvs => ?_⟩
  set ctx : H3DiagUCtx := ((X, (Xhi, (lo, hh))), vs); set q := (ctx, u)
  set K := vs.length + 1
  set a2 := lo + u
  have ha2L : (natEnc a2).length ≤ 2 * W := by dsimp only [a2]; have := natEnc_length_add_le lo u; omega
  have hvsL : (listBitEnc natEnc vs).length ≤ 4 * (K * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hvs
    have h2 : vs.length * W ≤ K * W := Nat.mul_le_mul_right W (by omega)
    linarith only [h1, h2]
  have hP4L : (nat4REnc (X, (Xhi, (lo, hh)))).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc (X, (Xhi, (lo, hh)))
    have h2 := pairBitEnc_length natEnc nat2Enc (Xhi, (lo, hh))
    have h3 := pairBitEnc_length natEnc natEnc (lo, hh)
    dsimp only [nat4REnc, nat3Enc, nat2Enc] at h1 h2 h3 ⊢; omega
  have hR1L : (nat3Enc (Xhi, (lo, hh))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (Xhi, (lo, hh))
    have h2 := pairBitEnc_length natEnc natEnc (lo, hh)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hR2L : (nat2Enc (lo, hh)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hVCtxL : (nat4REnc (X, (Xhi, (a2, hh)))).length ≤ 15 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc (X, (Xhi, (a2, hh)))
    have h2 := pairBitEnc_length natEnc nat2Enc (Xhi, (a2, hh))
    have h3 := pairBitEnc_length natEnc natEnc (a2, hh)
    dsimp only [nat4REnc, nat3Enc, nat2Enc] at h1 h2 h3 ⊢; omega
  have hW_KW : W ≤ K * W := Nat.le_mul_of_pos_left W (by omega)
  have h1_KW : 1 ≤ K * W := le_trans hW hW_KW
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hKW_C : K * W ≤ C0 * (K * W) := Nat.le_mul_of_pos_left _ hC1
  have hCv_C : Cv ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hctxL : (h3DiagUCtxEnc ctx).length ≤ 34 * (K * W) := by
    dsimp only [h3DiagUCtxEnc, ctx]; rw [pairBitEnc_length]; dsimp only; linarith only [hP4L, hvsL, hW_KW, h1_KW]
  have hInL : (pairBitEnc h3DiagUCtxEnc natEnc q).length ≤ 72 * (K * W) := by
    rw [pairBitEnc_length]; dsimp only [q]; linarith only [hctxL, hu, hW_KW, h1_KW]
  set vctx : nat4R := (X, (Xhi, (a2, hh)))
  have hStep : ∀ v ∈ vs,
      (natEnc v).length ≤ W ∧
      tmH3DiagVStep.timeOf (vctx, v) ≤ 34 * (C0 * W) ∧
      tmH3DiagVStep.spaceOf (vctx, v) ≤ 34 * (C0 * W) ∧
      (listBitEnc natEnc (h3DiagVStepFn vctx v)).length ≤ 6 * W := by
    intro v hv
    have hvL := hvs v hv
    have hcv := hCv (vctx, v) trivial; dsimp only at hcv
    have hin : (pairBitEnc nat4REnc natEnc (vctx, v)).length + 1 ≤ 34 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h1 : Cv * ((pairBitEnc nat4REnc natEnc (vctx, v)).length + 1) ≤ 34 * (C0 * W) := by
      have ha := Nat.mul_le_mul hCv_C hin
      have hb : C0 * (34 * W) = 34 * (C0 * W) := by ring
      omega
    have ho : (listBitEnc natEnc (h3DiagVStepFn vctx v)).length ≤ 6 * W := by
      unfold h3DiagVStepFn; dsimp only [vctx]
      split_ifs
      · simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hmL : (natEnc (a2 - (hh - v))).length ≤ 2 * W := le_trans (natEnc_length_sub_le _ _) ha2L
        omega
      · simp [listBitEnc]
      · simp [listBitEnc]
      · simp [listBitEnc]
    exact ⟨hvL, le_trans hcv.1 h1, le_trans hcv.2.1 h1, ho⟩
  have hSM := tmListScanMap_const_bounds tmH3DiagVStep vctx vs (15 * W) W
    (34 * (C0 * W)) (34 * (C0 * W)) (6 * W) hVCtxL hStep
  dsimp only at hSM
  set rows := listScanMap (fun p : nat4R × ℕ => (p.1, h3DiagVStepFn p.1 p.2)) vctx vs
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 14 * (K * W) := by
    have h1 : vs.length * (2 * (6 * W) + 2) ≤ K * (14 * W) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : K * (14 * W) = 14 * (K * W) := by ring
    linarith only [hSM.2.2.2, h1, h2]
  have hOutL : (listBitEnc natEnc (h3DiagUStepFn ctx u)).length ≤ 8 * (K * W) := by
    have hlen : (h3DiagUStepFn ctx u).length ≤ vs.length := by
      unfold h3DiagUStepFn; dsimp only [ctx]
      have haux : ∀ (ls : List ℕ), ((ls.map fun v => h3DiagVStepFn (X, (Xhi, (lo + u, hh))) v).flatten).length ≤ ls.length := by
        intro ls; induction ls with
        | nil => simp
        | cons v rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          have : (h3DiagVStepFn (X, (Xhi, (lo + u, hh))) v).length ≤ 1 := by
            unfold h3DiagVStepFn; dsimp only; split_ifs <;> simp
          omega
      exact haux vs
    have hmem : ∀ z ∈ h3DiagUStepFn ctx u, (natEnc z).length ≤ 2 * W := by
      intro z hz; unfold h3DiagUStepFn at hz; dsimp only [ctx] at hz
      rw [List.mem_flatten] at hz
      rcases hz with ⟨l, hl, hzl⟩
      rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
      unfold h3DiagVStepFn at hzl; dsimp only at hzl
      split_ifs at hzl <;> simp at hzl
      subst hzl; exact le_trans (natEnc_length_sub_le _ _) ha2L
    have h1 := listBitEnc_natEnc_length_le (by omega : 1 ≤ 2 * W) hmem
    have h2 : (h3DiagUStepFn ctx u).length * (2 * W) ≤ K * (2 * W) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 4 * (K * (2 * W)) = 8 * (K * W) := by ring
    linarith only [h1, h2, h3]
  have hSM_t : (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ tmH3DiagVStep).timeOf (vctx, vs) ≤
      2000 * (C0 * (K * W)) := by
    have h1 : vs.length * (2 * (34 * (C0 * W)) + 24 * (15 * W) + 10 * W + 8 * (6 * W) + 60) ≤
        800 * (C0 * (K * W)) := by
      have ha : 2 * (34 * (C0 * W)) + 24 * (15 * W) + 10 * W + 8 * (6 * W) + 60 ≤ 800 * (C0 * W) := by
        have : W ≤ C0 * W := Nat.le_mul_of_pos_left W hC1; linarith only [this, hW]
      have hb := Nat.mul_le_mul (by omega : vs.length ≤ K) ha
      have hc : K * (800 * (C0 * W)) = 800 * (C0 * (K * W)) := by ring
      omega
    linarith only [hSM.1, h1, hvsL, hRowsL, hW_KW, hKW_C, h1_KW]
  have hSM_s : (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ tmH3DiagVStep).spaceOf (vctx, vs) ≤
      500 * (C0 * (K * W)) := by
    have h1 : 34 * (C0 * W) ≤ 34 * (C0 * (K * W)) := Nat.mul_le_mul_left 34 (Nat.mul_le_mul_left C0 hW_KW)
    linarith only [hSM.2.1, h1, hvsL, hRowsL, hW_KW, hKW_C, h1_KW]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 15 * (C0 * (K * W)) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (15 * (K * W)) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, h1_KW])
    have h2 : C0 * (15 * (K * W)) = 15 * (C0 * (K * W)) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 15 * (C0 * (K * W)) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (15 * (K * W)) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, h1_KW])
    have h2 : C0 * (15 * (K * W)) = 15 * (C0 * (K * W)) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hadd_t : tmNatAdd.timeOf (lo, u) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (lo, u); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (lo, u) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (lo, u); dsimp only at h; omega
  let mCtx := TM2Spec.fst h3DiagUCtxEnc natEnc
  let mU := TM2Spec.snd h3DiagUCtxEnc natEnc
  let mP4 := TM2Spec.comp mCtx (TM2Spec.fst nat4REnc (listBitEnc natEnc))
  let mVs := TM2Spec.comp mCtx (TM2Spec.snd nat4REnc (listBitEnc natEnc))
  let mX := TM2Spec.comp mP4 (TM2Spec.fst natEnc nat3Enc)
  let mR1 := TM2Spec.comp mP4 (TM2Spec.snd natEnc nat3Enc)
  let mXhi := TM2Spec.comp mR1 (TM2Spec.fst natEnc nat2Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mLo := TM2Spec.comp mR2 (TM2Spec.fst natEnc natEnc)
  let mHH := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  let mA2 := TM2Spec.comp (TM2Spec.pair mLo mU) tmNatAdd
  let mVCtx := TM2Spec.pair mX (TM2Spec.pair mXhi (TM2Spec.pair mA2 mHH))
  let mScan := TM2Spec.comp (TM2Spec.pair mVCtx mVs)
    (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ tmH3DiagVStep)
  let mRes := TM2Spec.comp mScan (tmListFlatten natEnc)
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts h3DiagUCtxEnc natEnc q hctxL hu
  have ⟨hU_t, hU_s⟩ := tm_snd_ts h3DiagUCtxEnc natEnc q hctxL hu
  have ⟨hP4f_t, hP4f_s⟩ := tm_fst_ts nat4REnc (listBitEnc natEnc) ctx hP4L hvsL
  have ⟨hVsf_t, hVsf_s⟩ := tm_snd_ts nat4REnc (listBitEnc natEnc) ctx hP4L hvsL
  have ⟨hP4_t, hP4_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hP4f_t hP4f_s hInL hctxL hP4L
  have ⟨hVs_t, hVs_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hVsf_t hVsf_s hInL hctxL hvsL
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat3Enc (X, (Xhi, (lo, hh))) hX hR1L
  have ⟨hR1f_t, hR1f_s⟩ := tm_snd_ts natEnc nat3Enc (X, (Xhi, (lo, hh))) hX hR1L
  have ⟨hX_t, hX_s⟩ := tm_comp_ts mP4 (TM2Spec.fst _ _) q hP4_t hP4_s hXf_t hXf_s hInL hP4L hX
  have ⟨hR1_t, hR1_s⟩ := tm_comp_ts mP4 (TM2Spec.snd _ _) q hP4_t hP4_s hR1f_t hR1f_s hInL hP4L hR1L
  have ⟨hXhif_t, hXhif_s⟩ := tm_fst_ts natEnc nat2Enc (Xhi, (lo, hh)) hXhi hR2L
  have ⟨hR2f_t, hR2f_s⟩ := tm_snd_ts natEnc nat2Enc (Xhi, (lo, hh)) hXhi hR2L
  have ⟨hXhi_t, hXhi_s⟩ := tm_comp_ts mR1 (TM2Spec.fst _ _) q hR1_t hR1_s hXhif_t hXhif_s hInL hR1L hXhi
  have ⟨hR2_t, hR2_s⟩ := tm_comp_ts mR1 (TM2Spec.snd _ _) q hR1_t hR1_s hR2f_t hR2f_s hInL hR1L hR2L
  have ⟨hLof_t, hLof_s⟩ := tm_fst_ts natEnc natEnc (lo, hh) hlo hhh
  have ⟨hHHf_t, hHHf_s⟩ := tm_snd_ts natEnc natEnc (lo, hh) hlo hhh
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mR2 (TM2Spec.fst _ _) q hR2_t hR2_s hLof_t hLof_s hInL hR2L hlo
  have ⟨hHH_t, hHH_s⟩ := tm_comp_ts mR2 (TM2Spec.snd _ _) q hR2_t hR2_s hHHf_t hHHf_s hInL hR2L hhh
  have ⟨hA2p_t, hA2p_s, hA2p_o⟩ := tm_pair_ts mLo mU q hLo_t hLo_s hU_t hU_s hInL hlo hu
  have ⟨hA2_t, hA2_s⟩ := tm_comp_ts _ tmNatAdd q hA2p_t hA2p_s hadd_t hadd_s hInL hA2p_o ha2L
  have ⟨hAH_t, hAH_s, hAH_o⟩ := tm_pair_ts mA2 mHH q hA2_t hA2_s hHH_t hHH_s hInL ha2L hhh
  have ⟨hXAH_t, hXAH_s, hXAH_o⟩ := tm_pair_ts mXhi _ q hXhi_t hXhi_s hAH_t hAH_s hInL hXhi hAH_o
  have ⟨hVC_t, hVC_s, hVC_o⟩ := tm_pair_ts mX _ q hX_t hX_s hXAH_t hXAH_s hInL hX hXAH_o
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mVCtx mVs q hVC_t hVC_s hVs_t hVs_s hInL hVC_o hvsL
  have ⟨hSc_t0, hSc_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmH3DiagVStep) q
    hScP_t hScP_s hSM_t hSM_s hInL hScP_o hRowsL
  have hSc_t : mScan.timeOf q ≤ 10 ^ 8 * (C0 * (K * W)) := by dsimp only [mScan]; linarith only [hSc_t0, hW_KW, hKW_C, h1_KW, hW]
  have hSc_s : mScan.spaceOf q ≤ 10 ^ 8 * (C0 * (K * W)) := by dsimp only [mScan]; linarith only [hSc_s0, hW_KW, hKW_C, h1_KW, hW]
  have hOutL' : (listBitEnc natEnc rows.flatten).length ≤ 8 * (K * W) := by
    have : rows = vs.map (h3DiagVStepFn vctx) := hSM.2.2.1
    rw [this]; exact hOutL
  have ⟨hRes_t, hRes_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) q hSc_t hSc_s hFl_t hFl_s hInL hRowsL hOutL'
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRes q hCx_t hCx_s hRes_t hRes_s hInL hctxL hOutL'
  have hm : 10 ^ 9 * C0 * (K * W) = 10 ^ 9 * (C0 * (K * W)) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : tmH3DiagUStep.timeOf q = (TM2Spec.pair mCtx mRes).timeOf q := congrArg (fun M => M.timeOf q) (rfl : tmH3DiagUStepCore = TM2Spec.pair mCtx mRes)
    rw [heq]; linarith only [hAll_t, hW_KW, hKW_C, h1_KW, hm]
  · have heq : tmH3DiagUStep.spaceOf q = (TM2Spec.pair mCtx mRes).spaceOf q := congrArg (fun M => M.spaceOf q) (rfl : tmH3DiagUStepCore = TM2Spec.pair mCtx mRes)
    rw [heq]; linarith only [hAll_s, hW_KW, hKW_C, h1_KW, hm]

attribute [irreducible] tmH3DiagUStep

/-- Single-`σ` diagonal block step: ctx = `(X, (L, (yI, L2)))`, input `σ`. -/
private def h3DiagSigStepFn (ctx : nat4R) (σ : ℕ) : List ℕ :=
  let X := ctx.1; let L := ctx.2.1; let yI := ctx.2.2.1; let L2 := ctx.2.2.2
  let lo := yI + σ * L2; let hiB := lo + L2; let hiA := min hiB (2 * X + 2 * L)
  h3DiagBlock X L lo hiA hiB

private noncomputable def tmH3DiagSigLo
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mSig := TM2Spec.snd nat4REnc natEnc
  let mR1 := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mYI := TM2Spec.comp mR2 (TM2Spec.fst natEnc natEnc)
  let mL2 := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  TM2Spec.comp (TM2Spec.pair mYI (TM2Spec.comp (TM2Spec.pair mSig mL2) (tmNatMul M))) tmNatAdd

private noncomputable def tmH3DiagSigHiB
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mR1 := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mL2 := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  TM2Spec.comp (TM2Spec.pair (tmH3DiagSigLo M) mL2) tmNatAdd

private noncomputable def tmH3DiagSigXhi :=
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mX := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mR1 := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mL := TM2Spec.comp mR1 (TM2Spec.fst natEnc nat2Enc)
  TM2Spec.comp (TM2Spec.pair mX mL) tmNatAdd

private noncomputable def tmH3DiagSigHiA
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let m2Xhi := TM2Spec.comp (TM2Spec.pair tmH3DiagSigXhi tmH3DiagSigXhi) tmNatAdd
  TM2Spec.comp (TM2Spec.pair (tmH3DiagSigHiB M) m2Xhi) tmMinNat

private noncomputable def tmH3DiagSigStepCore
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mX := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mUs := TM2Spec.comp (TM2Spec.pair (tmH3DiagSigLo M) (tmH3DiagSigHiA M)) (tmOddSquaresShifted M)
  let mVs := TM2Spec.comp (TM2Spec.pair (tmH3DiagSigLo M) (tmH3DiagSigHiB M)) (tmH3ReversedSquares M)
  let mHH := TM2Spec.comp (tmH3DiagSigHiB M) tmNatShiftR1
  let mUCtx := TM2Spec.pair (TM2Spec.pair mX (TM2Spec.pair tmH3DiagSigXhi (TM2Spec.pair (tmH3DiagSigLo M) mHH))) mVs
  let mScan := TM2Spec.comp (TM2Spec.pair mUCtx mUs)
    (tmListScanMap h3DiagUCtxEnc natEnc (listBitEnc natEnc) _ tmH3DiagUStep)
  let mRes := TM2Spec.comp mScan (tmListFlatten natEnc)
  TM2Spec.pair mCtx mRes

private noncomputable def tmH3DiagSigStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat4REnc natEnc) (pairBitEnc nat4REnc (listBitEnc natEnc))
      (fun p => (p.1, h3DiagSigStepFn p.1 p.2)) :=
  tmSpecCongr (tmH3DiagSigStepCore M) (fun p => by
    dsimp only [Function.comp_apply]
    rw [listScanMap_constState_eq]
    have h2 : (p.1.1 + p.1.2.1) + (p.1.1 + p.1.2.1) = 2 * p.1.1 + 2 * p.1.2.1 := by ring
    rw [h2]; rfl)

private lemma tmH3DiagSigStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (X L yI L2 σ W : ℕ), 1 ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc yI).length ≤ W →
      (natEnc L2).length ≤ W → (natEnc σ).length ≤ W →
      (natEnc (yI + (σ + 1) * L2)).length ≤ W →
      (natEnc (2 * X + 2 * L)).length ≤ W →
      let lo := yI + σ * L2; let hiB := yI + (σ + 1) * L2
      let na := Nat.sqrt hiB - Nat.sqrt lo + 2
      let nb := Nat.sqrt (hiB / 4) - Nat.sqrt (lo / 4) + 2
      (tmH3DiagSigStep M).timeOf ((X, (L, (yI, L2))), σ) ≤
        C * ((na + nb) * (mulTimeBound M (4 * W) + W) + na * nb * W + W ^ 2) ∧
      (tmH3DiagSigStep M).spaceOf ((X, (L, (yI, L2))), σ) ≤
        C * (na * nb * W + (na + nb) * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (h3DiagSigStepFn (X, (L, (yI, L2))) σ)).length ≤ 4 * (na * nb * W) := by
  obtain ⟨Co, hCo⟩ := tmOddSquaresShifted_bounds M
  obtain ⟨Cr, hCr⟩ := tmH3ReversedSquares_bounds M
  obtain ⟨Cu, hCu⟩ := tmH3DiagUStep_bounds
  obtain ⟨Cmn, hCmn⟩ := isLinM_tmMinNat
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Co + Cr + Cu + Cmn + Cfl + 1
  refine ⟨10 ^ 12 * C0, fun X L yI L2 σ W hW hX hL hyI hL2 hσ hhiB h2Xhi => ?_⟩
  set ctx : nat4R := (X, (L, (yI, L2))); set q := (ctx, σ)
  set lo := yI + σ * L2; set hiB := lo + L2; set hiA := min hiB (2 * X + 2 * L)
  have hhiB_eq : hiB = yI + (σ + 1) * L2 := by dsimp only [hiB, lo]; ring
  set na := Nat.sqrt (yI + (σ + 1) * L2) - Nat.sqrt lo + 2
  set nb := Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt (lo / 4) + 2
  have hna1 : 1 ≤ na := by omega
  have hnb1 : 1 ≤ nb := by omega
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  set BT := (na + nb) * (Tm + W) + na * nb * W + W ^ 2
  set BS := na * nb * W + (na + nb) * W + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega : 1 ≤ na + nb)) (by dsimp only [BS]; omega)
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCo_C : Co ≤ C0 := by dsimp only [C0]; omega
  have hCr_C : Cr ≤ C0 := by dsimp only [C0]; omega
  have hCu_C : Cu ≤ C0 := by dsimp only [C0]; omega
  have hCmn_C : Cmn ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hsigL2_le : σ * L2 ≤ yI + (σ + 1) * L2 := by
    have : (σ + 1) * L2 = σ * L2 + L2 := by ring
    omega
  have hsigL2L : (natEnc (σ * L2)).length ≤ W := le_trans (natEnc_length_mono hsigL2_le) hhiB
  have hloL : (natEnc lo).length ≤ W := le_trans (natEnc_length_mono (by rw [← hhiB_eq]; omega)) hhiB
  have hhiBL : (natEnc hiB).length ≤ W := hhiB_eq.symm ▸ hhiB
  have h2eq : (X + L) + (X + L) = 2 * X + 2 * L := by ring
  have hXhiL : (natEnc (X + L)).length ≤ W := le_trans (natEnc_length_mono (by omega : X + L ≤ 2 * X + 2 * L)) h2Xhi
  have h2XhiL : (natEnc ((X + L) + (X + L))).length ≤ W := h2eq.symm ▸ h2Xhi
  have hhiAL : (natEnc hiA).length ≤ W := le_trans (natEnc_length_mono (min_le_left _ _)) hhiBL
  have hHHL : (natEnc (hiB / 2)).length ≤ W := le_trans (natEnc_length_div_le hiB 2) hhiBL
  have hctxL : (nat4REnc ctx).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc ctx
    have h2 := pairBitEnc_length natEnc nat2Enc (L, (yI, L2))
    have h3 := pairBitEnc_length natEnc natEnc (yI, L2)
    dsimp only [nat4REnc, nat3Enc, nat2Enc, ctx] at h1 h2 h3 ⊢; omega
  have hR1L : (nat3Enc (L, (yI, L2))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (L, (yI, L2))
    have h2 := pairBitEnc_length natEnc natEnc (yI, L2)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hR2L : (nat2Enc (yI, L2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat4REnc natEnc q).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  set us := oddSquaresShifted lo hiA; set vs := h3ReversedSquares lo hiB
  have hus_len : us.length ≤ na := by
    have h1 := oddSquaresShifted_length_le lo hiA
    have h2 : Nat.sqrt hiA ≤ Nat.sqrt (yI + (σ + 1) * L2) := Nat.sqrt_le_sqrt (hhiB_eq ▸ min_le_left _ _)
    dsimp only [us, na]; omega
  have hvs_len : vs.length ≤ nb := by
    have h1 := h3ReversedSquares_length_le lo hiB
    dsimp only [vs, nb]; rw [← hhiB_eq]; exact h1
  have hoB := hCo lo hiA W hW hloL hhiAL
  have hrB := hCr lo hiB W hW hloL hhiBL
  have hnaA_le : Nat.sqrt hiA - Nat.sqrt lo + 2 ≤ na := by
    have : Nat.sqrt hiA ≤ Nat.sqrt (yI + (σ + 1) * L2) := Nat.sqrt_le_sqrt (hhiB_eq ▸ min_le_left _ _)
    omega
  have hnbB_eq : Nat.sqrt (hiB / 4) - Nat.sqrt (lo / 4) + 2 = nb := by rw [hhiB_eq]
  have hUs_t : (tmOddSquaresShifted M).timeOf (lo, hiA) ≤ C0 * BT := by
    have h1 : (Nat.sqrt hiA - Nat.sqrt lo + 2) * (Tm + W) + W ^ 2 ≤ BT := by
      have ha : (Nat.sqrt hiA - Nat.sqrt lo + 2) * (Tm + W) ≤ (na + nb) * (Tm + W) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [BT]; omega
    exact le_trans hoB.1 (Nat.mul_le_mul hCo_C h1)
  have hUs_s : (tmOddSquaresShifted M).spaceOf (lo, hiA) ≤ C0 * BS := by
    have h1 : (Nat.sqrt hiA - Nat.sqrt lo + 2) * W + Sm ≤ BS := by
      have ha : (Nat.sqrt hiA - Nat.sqrt lo + 2) * W ≤ (na + nb) * W := Nat.mul_le_mul_right W (by omega)
      dsimp only [BS]; omega
    exact le_trans hoB.2.1 (Nat.mul_le_mul hCo_C h1)
  have hUsL : (listBitEnc natEnc us).length ≤ 4 * (na * W) := by
    have h1 : (Nat.sqrt hiA - Nat.sqrt lo + 2) * W ≤ na * W := Nat.mul_le_mul_right W hnaA_le
    linarith only [hoB.2.2, h1]
  have hVs_t : (tmH3ReversedSquares M).timeOf (lo, hiB) ≤ C0 * BT := by
    rw [hnbB_eq] at hrB
    have h1 : nb * (Tm + W) + W ^ 2 ≤ BT := by
      have ha : nb * (Tm + W) ≤ (na + nb) * (Tm + W) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [BT]; omega
    exact le_trans hrB.1 (Nat.mul_le_mul hCr_C h1)
  have hVs_s : (tmH3ReversedSquares M).spaceOf (lo, hiB) ≤ C0 * BS := by
    rw [hnbB_eq] at hrB
    have h1 : nb * W + Sm ≤ BS := by
      have ha : nb * W ≤ (na + nb) * W := Nat.mul_le_mul_right W (by omega)
      dsimp only [BS]; omega
    exact le_trans hrB.2.1 (Nat.mul_le_mul hCr_C h1)
  have hVsL : (listBitEnc natEnc vs).length ≤ 4 * (nb * W) := by
    rw [hnbB_eq] at hrB; exact hrB.2.2
  have hnaW_BT : na * W ≤ BT := le_trans (Nat.mul_le_mul_right W (by omega : na ≤ na + nb))
    (le_trans (Nat.mul_le_mul_left (na + nb) (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega))
  have hnbW_BT : nb * W ≤ BT := le_trans (Nat.mul_le_mul_right W (by omega : nb ≤ na + nb))
    (le_trans (Nat.mul_le_mul_left (na + nb) (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega))
  have hnabW_BT : na * nb * W ≤ BT := by dsimp only [BT]; omega
  have hnaW_BS : na * W ≤ BS := le_trans (Nat.mul_le_mul_right W (by omega : na ≤ na + nb)) (by dsimp only [BS]; omega)
  have hnbW_BS : nb * W ≤ BS := le_trans (Nat.mul_le_mul_right W (by omega : nb ≤ na + nb)) (by dsimp only [BS]; omega)
  have hnabW_BS : na * nb * W ≤ BS := by dsimp only [BS]; omega
  have hUs_mem : ∀ u ∈ us, (natEnc u).length ≤ W := fun u hu => by
    rcases (oddSquaresShifted_mem_iff lo hiA u).mp hu with ⟨a, _, _, hlt, rfl⟩
    exact le_trans (natEnc_length_mono (by omega : a ^ 2 - lo ≤ hiA)) hhiAL
  have hVs_mem : ∀ v ∈ vs, (natEnc v).length ≤ W := fun v hv => by
    unfold vs h3ReversedSquares at hv
    rcases List.mem_filterMap.mp hv with ⟨b, _, hb⟩
    split_ifs at hb; have hx := Option.some.inj hb
    rw [← hx]; exact le_trans (natEnc_length_mono (by omega : hiB / 2 - 2 * b ^ 2 ≤ hiB)) hhiBL
  set uctx : H3DiagUCtx := ((X, (X + L, (lo, hiB / 2))), vs)
  have hP4uL : (nat4REnc (X, (X + L, (lo, hiB / 2)))).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc (X, (X + L, (lo, hiB / 2)))
    have h2 := pairBitEnc_length natEnc nat2Enc (X + L, (lo, hiB / 2))
    have h3 := pairBitEnc_length natEnc natEnc (lo, hiB / 2)
    dsimp only [nat4REnc, nat3Enc, nat2Enc] at h1 h2 h3 ⊢; omega
  have hUCtxL : (h3DiagUCtxEnc uctx).length ≤ 34 * (nb * W) := by
    dsimp only [h3DiagUCtxEnc, uctx]; rw [pairBitEnc_length]; dsimp only
    have hW_nbW : W ≤ nb * W := Nat.le_mul_of_pos_left W hnb1
    linarith only [hP4uL, hVsL, hW_nbW, hW]
  have hStep : ∀ u ∈ us,
      (natEnc u).length ≤ W ∧
      tmH3DiagUStep.timeOf (uctx, u) ≤ 2 * (C0 * (nb * W)) ∧
      tmH3DiagUStep.spaceOf (uctx, u) ≤ 2 * (C0 * (nb * W)) ∧
      (listBitEnc natEnc (h3DiagUStepFn uctx u)).length ≤ 16 * (nb * W) := by
    intro u hu
    have huL := hUs_mem u hu
    have hcu := hCu X (X + L) lo (hiB / 2) u W vs hW hX hXhiL hloL hHHL huL hVs_mem
    dsimp only at hcu
    have hnb2 : (vs.length + 1) * W ≤ 2 * (nb * W) := by
      have : vs.length + 1 ≤ 2 * nb := by omega
      have h1 := Nat.mul_le_mul_right W this
      have h2 : 2 * nb * W = 2 * (nb * W) := by ring
      omega
    have h1 : Cu * ((vs.length + 1) * W) ≤ 2 * (C0 * (nb * W)) := by
      have ha := Nat.mul_le_mul hCu_C hnb2
      have hb : C0 * (2 * (nb * W)) = 2 * (C0 * (nb * W)) := by ring
      omega
    exact ⟨huL, le_trans hcu.1 h1, le_trans hcu.2.1 h1, by linarith only [hcu.2.2, hnb2]⟩
  have hSM := tmListScanMap_const_bounds tmH3DiagUStep uctx us (34 * (nb * W)) W
    (2 * (C0 * (nb * W))) (2 * (C0 * (nb * W))) (16 * (nb * W)) hUCtxL hStep
  dsimp only at hSM
  set rows := listScanMap (fun p : H3DiagUCtx × ℕ => (p.1, h3DiagUStepFn p.1 p.2)) uctx us
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 34 * (na * nb * W) := by
    have h1 : us.length * (2 * (16 * (nb * W)) + 2) ≤ na * (34 * (nb * W)) := by
      have hnbW1 : 1 ≤ nb * W := le_trans hW (Nat.le_mul_of_pos_left W hnb1)
      exact Nat.mul_le_mul hus_len (by omega)
    have h2 : na * (34 * (nb * W)) = 34 * (na * nb * W) := by ring
    linarith only [hSM.2.2.2, h1, h2]
  have hOutL : (listBitEnc natEnc (h3DiagSigStepFn ctx σ)).length ≤ 4 * (na * nb * W) := by
    have hmem : ∀ z ∈ h3DiagSigStepFn ctx σ, (natEnc z).length ≤ W := by
      intro z hz; unfold h3DiagSigStepFn h3DiagBlock at hz; dsimp only [ctx] at hz
      rw [List.mem_flatten] at hz; rcases hz with ⟨l1, hl1, hz1⟩
      rcases List.mem_map.mp hl1 with ⟨u, _, rfl⟩
      rw [List.mem_flatten] at hz1; rcases hz1 with ⟨l2, hl2, hz2⟩
      rcases List.mem_map.mp hl2 with ⟨v, _, rfl⟩
      split_ifs at hz2 with hc1 hc2 hc3 <;> simp at hz2
      subst hz2
      exact le_trans (natEnc_length_mono (le_of_lt (of_decide_eq_true hc3))) hXhiL
    have hlen : (h3DiagSigStepFn ctx σ).length ≤ na * nb := by
      unfold h3DiagSigStepFn h3DiagBlock; dsimp only [ctx]
      have h1 : ∀ (ls1 ls2 : List ℕ) (f : ℕ → ℕ → List ℕ), (∀ a b, (f a b).length ≤ 1) →
          ((ls1.map fun a => (ls2.map fun b => f a b).flatten).flatten).length ≤ ls1.length * ls2.length := by
        intro ls1 ls2 f hf
        have hin : ∀ a, ((ls2.map fun b => f a b).flatten).length ≤ ls2.length := by
          intro a; induction ls2 with
          | nil => simp
          | cons b r2 ih2 =>
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
            have := hf a b; omega
        induction ls1 with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          have ha := hin a
          have : (rest.length + 1) * ls2.length = ls2.length + rest.length * ls2.length := by ring
          omega
      exact le_trans (h1 _ _ _ (fun _ _ => by split_ifs <;> simp)) (Nat.mul_le_mul hus_len hvs_len)
    have h2 := listBitEnc_natEnc_length_le hW hmem
    have h3 : (h3DiagSigStepFn ctx σ).length * W ≤ na * nb * W := Nat.mul_le_mul_right W hlen
    linarith only [h2, h3]
  have hSM_t : (tmListScanMap h3DiagUCtxEnc natEnc (listBitEnc natEnc) _ tmH3DiagUStep).timeOf (uctx, us) ≤
      2000 * (C0 * BT) := by
    have hnbW1 : 1 ≤ nb * W := le_trans hW (Nat.le_mul_of_pos_left W hnb1)
    have hW_nbW : W ≤ nb * W := Nat.le_mul_of_pos_left W hnb1
    have hnbW_C : nb * W ≤ C0 * (nb * W) := Nat.le_mul_of_pos_left _ hC1
    have h1 : us.length * (2 * (2 * (C0 * (nb * W))) + 24 * (34 * (nb * W)) + 10 * W + 8 * (16 * (nb * W)) + 60) ≤
        1200 * (C0 * (na * nb * W)) := by
      have ha : 2 * (2 * (C0 * (nb * W))) + 24 * (34 * (nb * W)) + 10 * W + 8 * (16 * (nb * W)) + 60 ≤
          1200 * (C0 * (nb * W)) := by linarith only [hnbW_C, hW_nbW, hnbW1]
      have hb := Nat.mul_le_mul hus_len ha
      have hc : na * (1200 * (C0 * (nb * W))) = 1200 * (C0 * (na * nb * W)) := by ring
      omega
    have h2 : C0 * (na * nb * W) ≤ C0 * BT := Nat.mul_le_mul_left C0 hnabW_BT
    linarith only [hSM.1, h1, h2, hUsL, hRowsL, hnaW_BT, hnbW_BT, hnabW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap h3DiagUCtxEnc natEnc (listBitEnc natEnc) _ tmH3DiagUStep).spaceOf (uctx, us) ≤
      1000 * (C0 * BS) := by
    have h1 : C0 * (nb * W) ≤ C0 * BS := Nat.mul_le_mul_left C0 hnbW_BS
    linarith only [hSM.2.1, h1, hUsL, hRowsL, hW_BS, hnaW_BS, hnbW_BS, hnabW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 35 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (35 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hnabW_BT, h1_BT])
    have h2 : C0 * (35 * BT) = 35 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 35 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (35 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hnabW_BS, h1_BS])
    have h2 : C0 * (35 * BS) = 35 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hmul := tmNatMul_bounds_simple M σ L2 W hW hσ hL2
  have hTm2 : mulTimeBound M (2 * W) ≤ Tm := mulTimeBound_mono M (by omega)
  have hSm2 : mulTimeBound M (2 * W) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ hTm2
  have hTm_BT : Tm ≤ BT := le_trans (Nat.le_add_right Tm W) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ na + nb)) (by dsimp only [BT]; omega))
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have hmul_t : (tmNatMul M).timeOf (σ, L2) ≤ 400 * BT := by linarith only [hmul.1, hTm2, hTm_BT, hW_BT]
  have hmul_s : (tmNatMul M).spaceOf (σ, L2) ≤ 400 * BS := by linarith only [hmul.2, hSm2, hSm_BS, hW_BS]
  have hmn := hCmn (hiB, (X + L) + (X + L)) trivial; dsimp only at hmn
  have hmn_t : tmMinNat.timeOf (hiB, (X + L) + (X + L)) ≤ 6 * (C0 * W) := by
    have h1 : Cmn * ((nat2Enc (hiB, (X + L) + (X + L))).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmn_C (by rw [pairBitEnc_length]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmn.1 (h2 ▸ h1)
  have hmn_s : tmMinNat.spaceOf (hiB, (X + L) + (X + L)) ≤ 6 * (C0 * W) := by
    have h1 : Cmn * ((nat2Enc (hiB, (X + L) + (X + L))).length + 1) ≤ C0 * (6 * W) :=
      Nat.mul_le_mul hCmn_C (by rw [pairBitEnc_length]; dsimp only; omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmn.2.1 (h2 ▸ h1)
  have hadd1_t : tmNatAdd.timeOf (X, L) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (X, L); dsimp only at h; omega
  have hadd1_s : tmNatAdd.spaceOf (X, L) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (X, L); dsimp only at h; omega
  have hadd2_t : tmNatAdd.timeOf (X + L, X + L) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (X + L, X + L); dsimp only at h; omega
  have hadd2_s : tmNatAdd.spaceOf (X + L, X + L) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (X + L, X + L); dsimp only at h; omega
  have hadd3_t : tmNatAdd.timeOf (yI, σ * L2) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (yI, σ * L2); dsimp only at h; omega
  have hadd3_s : tmNatAdd.spaceOf (yI, σ * L2) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (yI, σ * L2); dsimp only at h; omega
  have hadd4_t : tmNatAdd.timeOf (lo, L2) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (lo, L2); dsimp only at h; omega
  have hadd4_s : tmNatAdd.spaceOf (lo, L2) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (lo, L2); dsimp only at h; omega
  have hsh_t : tmNatShiftR1.timeOf hiB ≤ 20 * W := by have h := tmNatShiftR1_timeOf_le hiB; omega
  have hsh_s : tmNatShiftR1.spaceOf hiB ≤ 20 * W := by have h := tmNatShiftR1_spaceOf_le hiB; omega
  have hC0W_T : C0 * W ≤ C0 * BT := Nat.mul_le_mul_left C0 hW_BT
  have hC0W_S : C0 * W ≤ C0 * BS := Nat.mul_le_mul_left C0 hW_BS
  -- Submachines of `tmH3DiagSigStep M`:
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mSig := TM2Spec.snd nat4REnc natEnc
  let mX := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat3Enc)
  let mR1 := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat3Enc)
  let mL := TM2Spec.comp mR1 (TM2Spec.fst natEnc nat2Enc)
  let mR2 := TM2Spec.comp mR1 (TM2Spec.snd natEnc nat2Enc)
  let mYI := TM2Spec.comp mR2 (TM2Spec.fst natEnc natEnc)
  let mL2 := TM2Spec.comp mR2 (TM2Spec.snd natEnc natEnc)
  let mXhi := tmH3DiagSigXhi
  let m2Xhi := TM2Spec.comp (TM2Spec.pair mXhi mXhi) tmNatAdd
  let mLo := tmH3DiagSigLo M
  let mHiB := tmH3DiagSigHiB M
  let mHiA := tmH3DiagSigHiA M
  let mUs := TM2Spec.comp (TM2Spec.pair mLo mHiA) (tmOddSquaresShifted M)
  let mVs := TM2Spec.comp (TM2Spec.pair mLo mHiB) (tmH3ReversedSquares M)
  let mHH := TM2Spec.comp mHiB tmNatShiftR1
  let mUCtx := TM2Spec.pair (TM2Spec.pair mX (TM2Spec.pair mXhi (TM2Spec.pair mLo mHH))) mVs
  let mScan := TM2Spec.comp (TM2Spec.pair mUCtx mUs)
    (tmListScanMap h3DiagUCtxEnc natEnc (listBitEnc natEnc) _ tmH3DiagUStep)
  let mRes := TM2Spec.comp mScan (tmListFlatten natEnc)
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat4REnc natEnc q hctxL hσ
  have ⟨hSg_t, hSg_s⟩ := tm_snd_ts nat4REnc natEnc q hctxL hσ
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat3Enc ctx hX hR1L
  have ⟨hR1f_t, hR1f_s⟩ := tm_snd_ts natEnc nat3Enc ctx hX hR1L
  have ⟨hX_t, hX_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hXf_t hXf_s hInL hctxL hX
  have ⟨hR1_t, hR1_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hR1f_t hR1f_s hInL hctxL hR1L
  have ⟨hLf_t, hLf_s⟩ := tm_fst_ts natEnc nat2Enc (L, (yI, L2)) hL hR2L
  have ⟨hR2f_t, hR2f_s⟩ := tm_snd_ts natEnc nat2Enc (L, (yI, L2)) hL hR2L
  have ⟨hL_t, hL_s⟩ := tm_comp_ts mR1 (TM2Spec.fst _ _) q hR1_t hR1_s hLf_t hLf_s hInL hR1L hL
  have ⟨hR2_t, hR2_s⟩ := tm_comp_ts mR1 (TM2Spec.snd _ _) q hR1_t hR1_s hR2f_t hR2f_s hInL hR1L hR2L
  have ⟨hYIf_t, hYIf_s⟩ := tm_fst_ts natEnc natEnc (yI, L2) hyI hL2
  have ⟨hL2f_t, hL2f_s⟩ := tm_snd_ts natEnc natEnc (yI, L2) hyI hL2
  have ⟨hYI_t, hYI_s⟩ := tm_comp_ts mR2 (TM2Spec.fst _ _) q hR2_t hR2_s hYIf_t hYIf_s hInL hR2L hyI
  have ⟨hL2_t, hL2_s⟩ := tm_comp_ts mR2 (TM2Spec.snd _ _) q hR2_t hR2_s hL2f_t hL2f_s hInL hR2L hL2
  have ⟨hXLp_t, hXLp_s, hXLp_o⟩ := tm_pair_ts mX mL q hX_t hX_s hL_t hL_s hInL hX hL
  have ⟨hXhi_t0, hXhi_s0⟩ := tm_comp_ts _ tmNatAdd q hXLp_t hXLp_s hadd1_t hadd1_s hInL hXLp_o hXhiL
  have hXhi_t : mXhi.timeOf q ≤ 10 ^ 5 * BT := by exact le_trans hXhi_t0 (by linarith only [hW_BT, h1_BT])
  have hXhi_s : mXhi.spaceOf q ≤ 10 ^ 5 * BS := by exact le_trans hXhi_s0 (by linarith only [hW_BS, h1_BS])
  have ⟨h2Xp_t, h2Xp_s, h2Xp_o⟩ := tm_pair_ts mXhi mXhi q hXhi_t hXhi_s hXhi_t hXhi_s hInL hXhiL hXhiL
  have ⟨h2X_t, h2X_s⟩ := tm_comp_ts _ tmNatAdd q h2Xp_t h2Xp_s hadd2_t hadd2_s hInL h2Xp_o h2XhiL
  have ⟨hSLp_t, hSLp_s, hSLp_o⟩ := tm_pair_ts mSig mL2 q hSg_t hSg_s hL2_t hL2_s hInL hσ hL2
  have ⟨hSL_t, hSL_s⟩ := tm_comp_ts _ (tmNatMul M) q hSLp_t hSLp_s hmul_t hmul_s hInL hSLp_o hsigL2L
  have ⟨hLop_t, hLop_s, hLop_o⟩ := tm_pair_ts mYI _ q hYI_t hYI_s hSL_t hSL_s hInL hyI hsigL2L
  have ⟨hLo_t0, hLo_s0⟩ := tm_comp_ts _ tmNatAdd q hLop_t hLop_s hadd3_t hadd3_s hInL hLop_o hloL
  have hLo_t : mLo.timeOf q ≤ 10 ^ 5 * BT := by exact le_trans hLo_t0 (by linarith only [hW_BT, h1_BT])
  have hLo_s : mLo.spaceOf q ≤ 10 ^ 5 * BS := by exact le_trans hLo_s0 (by linarith only [hW_BS, h1_BS])
  have ⟨hHBp_t, hHBp_s, hHBp_o⟩ := tm_pair_ts mLo mL2 q hLo_t hLo_s hL2_t hL2_s hInL hloL hL2
  have ⟨hHiB_t0, hHiB_s0⟩ := tm_comp_ts _ tmNatAdd q hHBp_t hHBp_s hadd4_t hadd4_s hInL hHBp_o hhiBL
  have hHiB_t : mHiB.timeOf q ≤ 10 ^ 6 * BT := by exact le_trans hHiB_t0 (by linarith only [hW_BT, h1_BT])
  have hHiB_s : mHiB.spaceOf q ≤ 10 ^ 6 * BS := by exact le_trans hHiB_s0 (by linarith only [hW_BS, h1_BS])
  have ⟨hHAp_t, hHAp_s, hHAp_o⟩ := tm_pair_ts mHiB m2Xhi q hHiB_t hHiB_s h2X_t h2X_s hInL hhiBL h2XhiL
  have hhiAL' : (natEnc (min hiB ((X + L) + (X + L)))).length ≤ W := by rw [h2eq]; exact hhiAL
  have ⟨hHiA_t0, hHiA_s0⟩ := tm_comp_ts _ tmMinNat q hHAp_t hHAp_s hmn_t hmn_s hInL hHAp_o hhiAL'
  have hHiA_t : mHiA.timeOf q ≤ 10 ^ 7 * (C0 * BT) := by exact le_trans hHiA_t0 (by linarith only [hW_BT, hC0W_T, hBT_C, h1_BT])
  have hHiA_s : mHiA.spaceOf q ≤ 10 ^ 7 * (C0 * BS) := by exact le_trans hHiA_s0 (by linarith only [hW_BS, hC0W_S, hBS_C, h1_BS])
  have ⟨hUsp_t, hUsp_s, hUsp_o⟩ := tm_pair_ts mLo mHiA q hLo_t hLo_s hHiA_t hHiA_s hInL hloL hhiAL'
  have hUs_t' : (tmOddSquaresShifted M).timeOf (lo, min hiB ((X + L) + (X + L))) ≤ C0 * BT := by rw [h2eq]; exact hUs_t
  have hUs_s' : (tmOddSquaresShifted M).spaceOf (lo, min hiB ((X + L) + (X + L))) ≤ C0 * BS := by rw [h2eq]; exact hUs_s
  have hUsL' : (listBitEnc natEnc (oddSquaresShifted lo (min hiB ((X + L) + (X + L))))).length ≤ 4 * (na * W) := by
    rw [h2eq]; exact hUsL
  have ⟨hUsM_t0, hUsM_s0⟩ := tm_comp_ts _ (tmOddSquaresShifted M) q hUsp_t hUsp_s hUs_t' hUs_s' hInL hUsp_o hUsL'
  have hUsM_t : mUs.timeOf q ≤ 10 ^ 8 * (C0 * BT) := by dsimp only [mUs]; linarith only [hUsM_t0, hW_BT, hW2_BT, hnaW_BT, hnbW_BT, hnabW_BT, hC0W_T, hBT_C, h1_BT, hW]
  have hUsM_s : mUs.spaceOf q ≤ 10 ^ 8 * (C0 * BS) := by dsimp only [mUs]; linarith only [hUsM_s0, hW_BS, hnaW_BS, hnbW_BS, hnabW_BS, hC0W_S, hBS_C, h1_BS, hW]
  have ⟨hVsp_t, hVsp_s, hVsp_o⟩ := tm_pair_ts mLo mHiB q hLo_t hLo_s hHiB_t hHiB_s hInL hloL hhiBL
  have ⟨hVsM_t0, hVsM_s0⟩ := tm_comp_ts _ (tmH3ReversedSquares M) q hVsp_t hVsp_s hVs_t hVs_s hInL hVsp_o hVsL
  have hVsM_t : mVs.timeOf q ≤ 10 ^ 8 * (C0 * BT) := by dsimp only [mVs]; linarith only [hVsM_t0, hW_BT, hW2_BT, hnaW_BT, hnbW_BT, hnabW_BT, hC0W_T, hBT_C, h1_BT, hW]
  have hVsM_s : mVs.spaceOf q ≤ 10 ^ 8 * (C0 * BS) := by dsimp only [mVs]; linarith only [hVsM_s0, hW_BS, hnaW_BS, hnbW_BS, hnabW_BS, hC0W_S, hBS_C, h1_BS, hW]
  have ⟨hHH_t, hHH_s⟩ := tm_comp_ts mHiB tmNatShiftR1 q hHiB_t hHiB_s hsh_t hsh_s hInL hhiBL hHHL
  have ⟨hLHp_t, hLHp_s, hLHp_o⟩ := tm_pair_ts mLo mHH q hLo_t hLo_s hHH_t hHH_s hInL hloL hHHL
  have ⟨hXLHp_t, hXLHp_s, hXLHp_o⟩ := tm_pair_ts mXhi _ q hXhi_t hXhi_s hLHp_t hLHp_s hInL hXhiL hLHp_o
  have ⟨hP4u_t, hP4u_s, hP4u_o⟩ := tm_pair_ts mX _ q hX_t hX_s hXLHp_t hXLHp_s hInL hX hXLHp_o
  have ⟨hUC_t, hUC_s, hUC_o⟩ := tm_pair_ts _ mVs q hP4u_t hP4u_s hVsM_t hVsM_s hInL hP4u_o hVsL
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mUCtx mUs q hUC_t hUC_s hUsM_t hUsM_s hInL hUC_o hUsL'
  have hSM_t' : (tmListScanMap h3DiagUCtxEnc natEnc (listBitEnc natEnc) _ tmH3DiagUStep).timeOf
      (uctx, oddSquaresShifted lo (min hiB ((X + L) + (X + L)))) ≤ 2000 * (C0 * BT) := by rw [h2eq]; exact hSM_t
  have hSM_s' : (tmListScanMap h3DiagUCtxEnc natEnc (listBitEnc natEnc) _ tmH3DiagUStep).spaceOf
      (uctx, oddSquaresShifted lo (min hiB ((X + L) + (X + L)))) ≤ 1000 * (C0 * BS) := by rw [h2eq]; exact hSM_s
  have hRowsL' : (listBitEnc (listBitEnc natEnc) (listScanMap (fun p : H3DiagUCtx × ℕ => (p.1, h3DiagUStepFn p.1 p.2))
      uctx (oddSquaresShifted lo (min hiB ((X + L) + (X + L)))))).length ≤ 34 * (na * nb * W) := by rw [h2eq]; exact hRowsL
  have ⟨hSc_t0, hSc_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmH3DiagUStep) q
    hScP_t hScP_s hSM_t' hSM_s' hInL hScP_o hRowsL'
  have hSc_t : mScan.timeOf q ≤ 10 ^ 10 * (C0 * BT) := by dsimp only [mScan]; linarith only [hSc_t0, hW_BT, hW2_BT, hnaW_BT, hnbW_BT, hnabW_BT, hC0W_T, hBT_C, h1_BT, hW]
  have hSc_s : mScan.spaceOf q ≤ 10 ^ 10 * (C0 * BS) := by dsimp only [mScan]; linarith only [hSc_s0, hW_BS, hnaW_BS, hnbW_BS, hnabW_BS, hC0W_S, hBS_C, h1_BS, hW]
  have hFl_t' : (tmListFlatten natEnc).timeOf (listScanMap (fun p : H3DiagUCtx × ℕ => (p.1, h3DiagUStepFn p.1 p.2))
      uctx (oddSquaresShifted lo (min hiB ((X + L) + (X + L))))) ≤ 35 * (C0 * BT) := by rw [h2eq]; exact hFl_t
  have hFl_s' : (tmListFlatten natEnc).spaceOf (listScanMap (fun p : H3DiagUCtx × ℕ => (p.1, h3DiagUStepFn p.1 p.2))
      uctx (oddSquaresShifted lo (min hiB ((X + L) + (X + L))))) ≤ 35 * (C0 * BS) := by rw [h2eq]; exact hFl_s
  have hOutL' : (listBitEnc natEnc (listScanMap (fun p : H3DiagUCtx × ℕ => (p.1, h3DiagUStepFn p.1 p.2))
      uctx (oddSquaresShifted lo (min hiB ((X + L) + (X + L))))).flatten).length ≤ 4 * (na * nb * W) := by
    rw [h2eq, listScanMap_constState_eq]; exact hOutL
  have ⟨hRes_t, hRes_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) q hSc_t hSc_s hFl_t' hFl_s' hInL hRowsL' hOutL'
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRes q hCx_t hCx_s hRes_t hRes_s hInL hctxL hOutL'
  have hmT : 10 ^ 12 * C0 * BT = 10 ^ 12 * (C0 * BT) := by ring
  have hmS : 10 ^ 12 * C0 * BS = 10 ^ 12 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : (tmH3DiagSigStep M).timeOf q = (TM2Spec.pair mCtx mRes).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmH3DiagSigStepCore M = TM2Spec.pair mCtx mRes)
    rw [heq]; change _ ≤ 10 ^ 12 * C0 * BT; linarith only [hAll_t, hW_BT, hW2_BT, hnaW_BT, hnbW_BT, hnabW_BT, hC0W_T, hBT_C, h1_BT, hmT]
  · have heq : (tmH3DiagSigStep M).spaceOf q = (TM2Spec.pair mCtx mRes).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmH3DiagSigStepCore M = TM2Spec.pair mCtx mRes)
    rw [heq]; change _ ≤ 10 ^ 12 * C0 * BS; linarith only [hAll_s, hW_BS, hnaW_BS, hnbW_BS, hnabW_BS, hC0W_S, hBS_C, h1_BS, hmS]

attribute [irreducible] tmH3DiagSigStep

/-- `TM2Spec` generating `h3DiagPoints X L yI h L2` (`H₃` diagonal pairs `σ' = σ`). -/
noncomputable def tmH3DiagPoints
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat4REnc natEnc) (listBitEnc natEnc)
      (fun p : (ℕ × (ℕ × (ℕ × ℕ))) × ℕ => h3DiagPoints p.1.1 p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2) :=
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mH := TM2Spec.snd nat4REnc natEnc
  let mRng := TM2Spec.comp mH tmRange
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmH3DiagSigStep M))
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten natEnc)) (fun p => by
    dsimp only [Function.comp_apply]
    rw [listScanMap_constState_eq]; rfl)

/-- **Complexity Bounds for `tmH3DiagPoints M` (`O((L₂ log h + h)(M(4 W) + W) + h W²)` time,
`O((L₂ log h + h) W + M(4 W) push)` space):** -/
theorem tmH3DiagPoints_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (X L yI h L2 W : ℕ), 1 ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc yI).length ≤ W →
      (natEnc h).length ≤ W → (natEnc L2).length ≤ W →
      (natEnc (yI + h * L2)).length ≤ W →
      (natEnc (2 * X + 2 * L)).length ≤ W →
      let D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
      (tmH3DiagPoints M).timeOf ((X, (L, (yI, L2))), h) ≤
        C * (D * (mulTimeBound M (4 * W) + W) + (h + 1) * W ^ 2) ∧
      (tmH3DiagPoints M).spaceOf ((X, (L, (yI, L2))), h) ≤
        C * (D * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (h3DiagPoints X L yI h L2)).length ≤ 128 * (D * W) := by
  obtain ⟨Csig, hCsig⟩ := tmH3DiagSigStep_bounds M
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Csig + Crng + Cfl + 1
  refine ⟨10 ^ 9 * C0, fun X L yI h L2 W hW hX hL hyI hh hL2 hyh h2Xhi => ?_⟩
  set ctx : nat4R := (X, (L, (yI, L2))); set q := (ctx, h)
  set D := L2 * (Nat.log 2 (h + 1) + 2) + h + 1
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  set BT := D * (Tm + W) + (h + 1) * W ^ 2
  set BS := D * W + Sm
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hW_DW : W ≤ D * W := Nat.le_mul_of_pos_left W hD1
  have hDW_BT : D * W ≤ BT := le_trans (Nat.mul_le_mul_left D (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hDW_BS : D * W ≤ BS := by dsimp only [BS]; omega
  have hW_BT : W ≤ BT := le_trans hW_DW hDW_BT
  have hW_BS : W ≤ BS := le_trans hW_DW hDW_BS
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hCsig_C : Csig ≤ C0 := by dsimp only [C0]; omega
  have hCrng_C : Crng ≤ C0 := by dsimp only [C0]; omega
  have hCfl_C : Cfl ≤ C0 := by dsimp only [C0]; omega
  have hctxL : (nat4REnc ctx).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc ctx
    have h2 := pairBitEnc_length natEnc nat2Enc (L, (yI, L2))
    have h3 := pairBitEnc_length natEnc natEnc (yI, L2)
    dsimp only [nat4REnc, nat3Enc, nat2Enc, ctx] at h1 h2 h3 ⊢; omega
  have hInL : (pairBitEnc nat4REnc natEnc q).length ≤ 30 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  -- Helper: bound sum of `listScanTime` and `listScanSpace` over `σ ∈ List.range h` using `h3DiagPoints_pair_count_le`!
  have hna_nb_le : ∀ σ < h,
      let lo := yI + σ * L2; let hiB := yI + (σ + 1) * L2
      let na := Nat.sqrt hiB - Nat.sqrt lo + 2
      let nb := Nat.sqrt (hiB / 4) - Nat.sqrt (lo / 4) + 2
      na + nb ≤ na * nb ∧ na * nb ≤ 32 * D := by
    intro σ hσ; dsimp only
    set na := Nat.sqrt (yI + (σ + 1) * L2) - Nat.sqrt (yI + σ * L2) + 2
    set nb := Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2
    have h1 : na + nb ≤ na * nb := by
      have ha2 : 2 ≤ na := by omega
      have hb2 : 2 ≤ nb := by omega
      nlinarith only [ha2, hb2]
    have h2 : na * nb ≤ ∑ s ∈ Finset.range h,
        (Nat.sqrt (yI + (s + 1) * L2) - Nat.sqrt (yI + s * L2) + 2) *
          (Nat.sqrt ((yI + (s + 1) * L2) / 4) - Nat.sqrt ((yI + s * L2) / 4) + 2) := by
      dsimp only [na, nb]
      exact Finset.single_le_sum (f := fun s => (Nat.sqrt (yI + (s + 1) * L2) - Nat.sqrt (yI + s * L2) + 2) *
        (Nat.sqrt ((yI + (s + 1) * L2) / 4) - Nat.sqrt ((yI + s * L2) / 4) + 2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hσ)
    exact ⟨h1, le_trans h2 (h3DiagPoints_pair_count_le yI h L2)⟩
  have hScan : ∀ (ss : List ℕ), (∀ σ ∈ ss, σ < h) →
      listScanTime (fun p : nat4R × ℕ => (p.1, h3DiagSigStepFn p.1 p.2))
        (fun p => 2 * (tmH3DiagSigStep M).timeOf p + 6 * (nat4REnc p.1).length + 8 * (natEnc p.2).length +
          18 * (nat4REnc p.1).length + 6 * (listBitEnc natEnc (h3DiagSigStepFn p.1 p.2)).length + 52)
        ctx ss ≤
        (ss.map fun σ =>
          let lo := yI + σ * L2; let hiB := yI + (σ + 1) * L2
          let na := Nat.sqrt hiB - Nat.sqrt lo + 2
          let nb := Nat.sqrt (hiB / 4) - Nat.sqrt (lo / 4) + 2
          4 * C0 * (na * nb * (Tm + W) + W ^ 2) + 400 * (na * nb * W)).sum ∧
      listScanSpace (fun p : nat4R × ℕ => (p.1, h3DiagSigStepFn p.1 p.2))
        (fun p => (tmH3DiagSigStep M).spaceOf p + 4 * (nat4REnc p.1).length + 2 * (natEnc p.2).length +
          4 * (nat4REnc p.1).length + 2 * (listBitEnc natEnc (h3DiagSigStepFn p.1 p.2)).length + 12)
        ctx ss ≤ 1000 * (C0 * BS) ∧
      (listBitEnc (listBitEnc natEnc) (listScanMap (fun p : nat4R × ℕ => (p.1, h3DiagSigStepFn p.1 p.2)) ctx ss)).length ≤
        (ss.map fun σ =>
          let lo := yI + σ * L2; let hiB := yI + (σ + 1) * L2
          let na := Nat.sqrt hiB - Nat.sqrt lo + 2
          let nb := Nat.sqrt (hiB / 4) - Nat.sqrt (lo / 4) + 2
          10 * (na * nb * W)).sum := by
    intro ss; induction ss with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons σ rest ih =>
      intro hss
      have hσ := hss σ List.mem_cons_self
      have hrec := ih (fun x hx => hss x (List.mem_cons_of_mem σ hx))
      have hσL : (natEnc σ).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hσ)) hh
      have hhiBL : (natEnc (yI + (σ + 1) * L2)).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.add_le_add_left (Nat.mul_le_mul_right L2 hσ) yI)) hyh
      have hst := hCsig X L yI L2 σ W hW hX hL hyI hL2 hσL hhiBL h2Xhi
      dsimp only at hst
      set na := Nat.sqrt (yI + (σ + 1) * L2) - Nat.sqrt (yI + σ * L2) + 2
      set nb := Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2
      have hna_eq : Nat.sqrt (yI + (σ + 1) * L2) - Nat.sqrt (yI + σ * L2) + 2 = na := rfl
      have hnb_eq : Nat.sqrt ((yI + (σ + 1) * L2) / 4) - Nat.sqrt ((yI + σ * L2) / 4) + 2 = nb := rfl
      have hnb_le := hna_nb_le σ hσ; dsimp only at hnb_le
      rw [hna_eq, hnb_eq] at hnb_le
      have hna1' : 1 ≤ na := by dsimp only [na]; omega
      have hnb1' : 1 ≤ nb := by dsimp only [nb]; omega
      have hnab1 : 1 ≤ na * nb := by nlinarith only [hna1', hnb1']
      have hW_nabW : W ≤ na * nb * W := Nat.le_mul_of_pos_left W hnab1
      simp only [listScanTime, listScanSpace, listScanMap, List.map_cons, List.sum_cons]
      refine ⟨?_, ?_, ?_⟩
      · have ht1 : (tmH3DiagSigStep M).timeOf (ctx, σ) ≤ 2 * C0 * (na * nb * (Tm + W) + W ^ 2) := by
          have ha : (na + nb) * (Tm + W) + na * nb * W + W ^ 2 ≤ 2 * (na * nb * (Tm + W) + W ^ 2) := by
            have h1 : (na + nb) * (Tm + W) ≤ na * nb * (Tm + W) := Nat.mul_le_mul_right _ hnb_le.1
            have h2 : na * nb * W ≤ na * nb * (Tm + W) := Nat.mul_le_mul_left _ (Nat.le_add_left W Tm)
            omega
          have hb := Nat.mul_le_mul hCsig_C ha
          have hc : C0 * (2 * (na * nb * (Tm + W) + W ^ 2)) = 2 * C0 * (na * nb * (Tm + W) + W ^ 2) := by ring
          exact le_trans hst.1 (hc ▸ hb)
        rw [hna_eq, hnb_eq]; linarith only [ht1, hrec.1, hctxL, hσL, hst.2.2, hW_nabW, hW]
      · refine max_le ?_ hrec.2.1
        have hs1 : (tmH3DiagSigStep M).spaceOf (ctx, σ) ≤ 64 * (C0 * BS) := by
          have ha : na * nb * W + (na + nb) * W + Sm ≤ 64 * BS := by
            have h1 : na * nb * W ≤ 32 * (D * W) := by
              have := Nat.mul_le_mul_right W hnb_le.2; linarith only [this]
            have h2 : (na + nb) * W ≤ na * nb * W := Nat.mul_le_mul_right W hnb_le.1
            dsimp only [BS]; omega
          have hb := Nat.mul_le_mul hCsig_C ha
          have hc : C0 * (64 * BS) = 64 * (C0 * BS) := by ring
          exact le_trans hst.2.1 (hc ▸ hb)
        have hnabW_BS : na * nb * W ≤ 32 * BS := by
          have := Nat.mul_le_mul_right W hnb_le.2; linarith only [this, hDW_BS]
        linarith only [hs1, hctxL, hσL, hst.2.2, hnabW_BS, hW_BS, hBS_C, h1_BS]
      · have hcons : (listBitEnc (listBitEnc natEnc) (h3DiagSigStepFn ctx σ ::
            listScanMap (fun p : nat4R × ℕ => (p.1, h3DiagSigStepFn p.1 p.2)) ctx rest)).length =
            2 * (listBitEnc natEnc (h3DiagSigStepFn ctx σ)).length + 2 +
              (listBitEnc (listBitEnc natEnc) (listScanMap (fun p : nat4R × ℕ => (p.1, h3DiagSigStepFn p.1 p.2)) ctx rest)).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        refine le_trans (le_of_eq hcons) ?_
        change _ ≤ 10 * (na * nb * W) + _
        linarith only [hst.2.2, hrec.2.2, hW_nabW, hW]
  have hSC := hScan (List.range h) (fun σ hσ => List.mem_range.mp hσ)
  have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  set rows := listScanMap (fun p : nat4R × ℕ => (p.1, h3DiagSigStepFn p.1 p.2)) ctx (List.range h)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 320 * (D * W) := by
    have h1 := hSC.2.2
    rw [hsum_rng] at h1
    have h2 : (∑ i ∈ Finset.range h, 10 * ((Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
        (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * W)) =
        (∑ i ∈ Finset.range h, (Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
          (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2)) * (10 * W) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    have h3 : (∑ i ∈ Finset.range h, (Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
        (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2)) * (10 * W) ≤ 32 * D * (10 * W) :=
      Nat.mul_le_mul_right (10 * W) (h3DiagPoints_pair_count_le yI h L2)
    have h4 : 32 * D * (10 * W) = 320 * (D * W) := by ring
    linarith only [h1, h3, h4]
  have hOutL : (listBitEnc natEnc (h3DiagPoints X L yI h L2)).length ≤ 128 * (D * W) := by
    have hmem : ∀ z ∈ h3DiagPoints X L yI h L2, (natEnc z).length ≤ W := by
      intro z hz; unfold h3DiagPoints h3DiagBlock at hz
      rw [List.mem_flatten] at hz; rcases hz with ⟨l0, hl0, hz0⟩
      rcases List.mem_map.mp hl0 with ⟨σ, _, rfl⟩
      rw [List.mem_flatten] at hz0; rcases hz0 with ⟨l1, hl1, hz1⟩
      rcases List.mem_map.mp hl1 with ⟨u, _, rfl⟩
      rw [List.mem_flatten] at hz1; rcases hz1 with ⟨l2, hl2, hz2⟩
      rcases List.mem_map.mp hl2 with ⟨v, _, rfl⟩
      dsimp only at hz2; split_ifs at hz2 with hc1 hc2 hc3 <;> simp at hz2
      subst hz2
      exact le_trans (natEnc_length_mono (le_trans (le_of_lt (of_decide_eq_true hc3)) (by omega : X + L ≤ 2 * X + 2 * L))) h2Xhi
    have h1 := listBitEnc_natEnc_length_le hW hmem
    have h2 : (h3DiagPoints X L yI h L2).length * W ≤ 32 * D * W :=
      Nat.mul_le_mul_right W (h3DiagPoints_length_le X L yI h L2)
    have h3 : 4 * (32 * D * W) = 128 * (D * W) := by ring
    linarith only [h1, h2, h3]
  have hRng := hCrng h trivial; dsimp only at hRng
  have hRngSz : (h + 1) * ((natEnc h).length + 1) ≤ 2 * (D * W) := by
    have h1 := Nat.mul_le_mul (by dsimp only [D]; omega : h + 1 ≤ D) (by omega : (natEnc h).length + 1 ≤ 2 * W)
    have h2 : D * (2 * W) = 2 * (D * W) := by ring
    omega
  have hRng_t : tmRange.timeOf h ≤ 2 * (C0 * BT) := by
    have h1 : Crng * (2 * (D * W)) ≤ C0 * (2 * BT) := Nat.mul_le_mul hCrng_C (by linarith only [hDW_BT])
    have h2 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf h ≤ 2 * (C0 * BS) := by
    have h1 : Crng * (2 * (D * W)) ≤ C0 * (2 * BS) := Nat.mul_le_mul hCrng_C (by linarith only [hDW_BS])
    have h2 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRngL : (listBitEnc natEnc (List.range h)).length ≤ 4 * (D * W) := by
    have h1 := listBitEnc_natEnc_length_le hW (fun σ hσ => le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hσ))) hh)
    rw [List.length_range] at h1
    have h2 : h * W ≤ D * W := Nat.mul_le_mul_right W (by dsimp only [D]; omega)
    linarith only [h1, h2]
  have hSM_t : (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmH3DiagSigStep M)).timeOf (ctx, List.range h) ≤
      20000 * (C0 * BT) := by
    have h0 := tmListScanMap_timeOf_le nat4REnc natEnc (listBitEnc natEnc) _ (tmH3DiagSigStep M) (ctx, List.range h)
    dsimp only at h0
    have hpin : (pairBitEnc nat4REnc (listBitEnc natEnc) (ctx, List.range h)).length ≤ 34 * (D * W) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hctxL, hRngL, hW_DW, hW]
    have hsum_t : (List.map (fun σ =>
          let lo := yI + σ * L2; let hiB := yI + (σ + 1) * L2
          let na := Nat.sqrt hiB - Nat.sqrt lo + 2
          let nb := Nat.sqrt (hiB / 4) - Nat.sqrt (lo / 4) + 2
          4 * C0 * (na * nb * (Tm + W) + W ^ 2) + 400 * (na * nb * W)) (List.range h)).sum ≤
        15000 * (C0 * BT) := by
      rw [hsum_rng]
      set S := ∑ i ∈ Finset.range h,
        (Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
          (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2)
      have hrew : (∑ i ∈ Finset.range h,
          (4 * C0 * ((Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
            (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * (Tm + W) + W ^ 2) +
            400 * ((Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
              (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * W))) =
          S * (4 * C0 * (Tm + W) + 400 * W) + h * (4 * C0 * W ^ 2) := by
        rw [Finset.sum_add_distrib]
        have hA : (∑ i ∈ Finset.range h,
            4 * C0 * ((Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
              (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * (Tm + W) + W ^ 2)) =
            S * (4 * C0 * (Tm + W)) + h * (4 * C0 * W ^ 2) := by
          have : ∀ i, 4 * C0 * ((Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
              (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * (Tm + W) + W ^ 2) =
            (Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
              (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * (4 * C0 * (Tm + W)) +
            4 * C0 * W ^ 2 := fun i => by ring
          simp_rw [this]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hB : (∑ i ∈ Finset.range h,
            400 * ((Nat.sqrt (yI + (i + 1) * L2) - Nat.sqrt (yI + i * L2) + 2) *
              (Nat.sqrt ((yI + (i + 1) * L2) / 4) - Nat.sqrt ((yI + i * L2) / 4) + 2) * W)) =
            S * (400 * W) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hA, hB]; ring
      rw [hrew]
      have hS_le : S ≤ 32 * D := h3DiagPoints_pair_count_le yI h L2
      have h1 : S * (4 * C0 * (Tm + W) + 400 * W) ≤ 14000 * (C0 * (D * (Tm + W))) := by
        have ha : 4 * C0 * (Tm + W) + 400 * W ≤ 404 * (C0 * (Tm + W)) := by
          have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
          have h_4 : 4 * C0 * (Tm + W) = 4 * (C0 * (Tm + W)) := by ring
          linarith only [h_w, h_4]
        have hb := Nat.mul_le_mul hS_le ha
        have hc : 32 * D * (404 * (C0 * (Tm + W))) = 12928 * (C0 * (D * (Tm + W))) := by ring
        omega
      have h2 : h * (4 * C0 * W ^ 2) ≤ 4 * (C0 * ((h + 1) * W ^ 2)) := by
        have ha : h * (4 * C0 * W ^ 2) = 4 * (C0 * (h * W ^ 2)) := by ring
        have hb : h * W ^ 2 ≤ (h + 1) * W ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ h)
        have hc := Nat.mul_le_mul_left (4 * C0) hb
        linarith only [ha, hc]
      have h3 : C0 * (D * (Tm + W)) + C0 * ((h + 1) * W ^ 2) = C0 * BT := by dsimp only [BT]; ring
      omega
    linarith only [h0, hSC.1, hsum_t, hpin, hctxL, hRngL, hRowsL, hDW_BT, hW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmH3DiagSigStep M)).spaceOf (ctx, List.range h) ≤
      2000 * (C0 * BS) := by
    have h0 := tmListScanMap_spaceOf_le nat4REnc natEnc (listBitEnc natEnc) _ (tmH3DiagSigStep M) (ctx, List.range h)
    dsimp only at h0
    have hpin : (pairBitEnc nat4REnc (listBitEnc natEnc) (ctx, List.range h)).length ≤ 34 * (D * W) := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hctxL, hRngL, hW_DW, hW]
    linarith only [h0, hSC.2.1, hpin, hctxL, hRngL, hRowsL, hDW_BS, hW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 321 * (C0 * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (321 * BT) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hDW_BT, h1_BT])
    have h2 : C0 * (321 * BT) = 321 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 321 * (C0 * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) rows).length + 1) ≤ C0 * (321 * BS) :=
      Nat.mul_le_mul hCfl_C (by linarith only [hRowsL, hDW_BS, h1_BS])
    have h2 : C0 * (321 * BS) = 321 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  let mCtx := TM2Spec.fst nat4REnc natEnc
  let mH := TM2Spec.snd nat4REnc natEnc
  let mRng := TM2Spec.comp mH tmRange
  let mScan := TM2Spec.comp (TM2Spec.pair mCtx mRng)
    (tmListScanMap nat4REnc natEnc (listBitEnc natEnc) _ (tmH3DiagSigStep M))
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat4REnc natEnc q hctxL hh
  have ⟨hH_t, hH_s⟩ := tm_snd_ts nat4REnc natEnc q hctxL hh
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mH tmRange q hH_t hH_s hRng_t hRng_s hInL hh hRngL
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mCtx mRng q hCx_t hCx_s hRg_t hRg_s hInL hctxL hRngL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmH3DiagSigStep M)) q
    hScP_t hScP_s hSM_t hSM_s hInL hScP_o hRowsL
  have hOutL' : (listBitEnc natEnc rows.flatten).length ≤ 128 * (D * W) := by
    have : rows = (List.range h).map (h3DiagSigStepFn ctx) := listScanMap_constState_eq (g := h3DiagSigStepFn) ctx (List.range h)
    rw [this]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten natEnc) q hSc_t hSc_s hFl_t hFl_s hInL hRowsL hOutL'
  have hmT : 10 ^ 9 * C0 * BT = 10 ^ 9 * (C0 * BT) := by ring
  have hmS : 10 ^ 9 * C0 * BS = 10 ^ 9 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).timeOf q ≤ 10 ^ 9 * C0 * BT; linarith only [hAll_t, hDW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (TM2Spec.comp mScan (tmListFlatten natEnc)).spaceOf q ≤ 10 ^ 9 * C0 * BS; linarith only [hAll_s, hDW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmH3DiagPoints

end PrimeFinTM2.TM2.CompressedConvolution
