import PrimeFinTM2.CompressedConvolution.Stages.StageTwoFourierAccumulation

/-!
# Compressed Convolution Stage 3 and Stage 4 Companion (`FinTM2` Implementation)

This module implements Stage 3 and the Stage 4 companion carry check of Lemma 9 and Remark 4
(`Paper/main.tex` Section 4.3) on Mathlib's `Turing.FinTM2`,
bridging `tmConvStage2Accum` (`StageTwoFourierAccumulation.lean`) to `stage4FlagsFromCompanion`:

1. **Bool / Syndrome-Tape XOR & Nat-to-Fx helpers**:
   `tmXorBoolLists`, `tmXorSyndromeTape`, `tmNatPairToFx`.
2. **Stage 3 (`tmConvStage3 M`)**:
   Flattens `Zmat` (`J × 2 Q`), transposes `(J, 2 Q) ↦ (2 Q, J)` via `tmFloydTransposeTyped`,
   chunks into `2 Q` rows of length `J`, runs `tmBluesteinIDFT M` + `tmFxRoundNat` on each row,
   and flattens to `2 Q J` exact integer base-`2^{R₄}` digits (`stage3Fn_spec`,
   `tmConvStage3_bounds`).
3. **Stage 4 Companion (`tmStage4Companion M`)**:
   Streams `(I_comp, E_comp)` through `tmCarryDetect` and emits flagged `W₂`-block indices
   in `[X, X + L)`, proven identically equal to `stage4FlagsFromCompanion`, with
   output-sensitive space `O(Q * J * W + B2 * W + |rawFlags| * W)` (`tmStage4Companion_bounds`).

Stage 4 for the syndrome channels (`tmStage4Channel M`) is in `StageFourChannelFolding.lean`.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

attribute [local irreducible] tmBluesteinIDFT tmCarryDetect tmFxRoundNat tmHalfAngleOmega
  tmFloydTransposeTyped tmListFlatten tmListScanMap tmListFoldl tmListSlice tmReplicate
  tmRange tmZipList tmListLen tmListMap tmSignMagToInt tmNatDiv tmNatDivMod

/-! ## Section 1: Bool XOR, Syndrome-Tape XOR, and `ℕ × ℕ → FxComplex` Helpers -/

/-- Elementwise XOR of two `Bool` lists. -/
def xorBoolLists (p : List Bool × List Bool) : List Bool :=
  (p.1.zip p.2).map fun ab => xor ab.1 ab.2

lemma xorBoolLists_length (a b : List Bool) :
    (xorBoolLists (a, b)).length = min a.length b.length := by
  simp [xorBoolLists]

lemma xorBoolLists_getD (a b : List Bool) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (xorBoolLists (a, b)).getD i false = xor (a.getD i false) (b.getD i false) := by
  simp [xorBoolLists, List.getD_eq_getElem?_getD, ha, hb]

/-- Row-wise XOR of two compressed syndrome tapes `List (List Bool)`. -/
abbrev SyndromeTape := List (List Bool)
abbrev syndromeTapeEnc : SyndromeTape → List Bool := listBitEnc (listBitEnc boolBitEnc)

def xorSyndromeTape (p : SyndromeTape × SyndromeTape) : SyndromeTape :=
  (p.1.zip p.2).map xorBoolLists

lemma xorSyndromeTape_length (A B : SyndromeTape) :
    (xorSyndromeTape (A, B)).length = min A.length B.length := by
  simp [xorSyndromeTape]

lemma xorSyndromeTape_getD (A B : SyndromeTape) (i t : ℕ)
    (hiA : i < A.length) (hiB : i < B.length)
    (htA : t < (A.getD i []).length) (htB : t < (B.getD i []).length) :
    ((xorSyndromeTape (A, B)).getD i []).getD t false =
      xor ((A.getD i []).getD t false) ((B.getD i []).getD t false) := by
  have hlt : i < (A.zip B).length := by simp; omega
  have hA : A[i] = A.getD i [] := by simp [List.getD_eq_getElem?_getD, hiA]
  have hB : B[i] = B.getD i [] := by simp [List.getD_eq_getElem?_getD, hiB]
  simp only [xorSyndromeTape, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, List.getElem_zip]
  rw [hA, hB]
  exact xorBoolLists_getD _ _ t htA htB

lemma list_length_le_listBitEnc_length {α : Type} (ea : α → List Bool) (xs : List α) :
    xs.length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hcons : (listBitEnc ea (x :: rest)).length = 2 * (ea x).length + 2 + (listBitEnc ea rest).length := by
      simp only [listBitEnc_length, List.map_cons, List.sum_cons]
    simp only [List.length_cons]; omega

lemma isLinM_tmBoolXor : IsLinM tmBoolXor := by
  let C :=
    tmBoolXor.timeOf (false, false) + tmBoolXor.timeOf (false, true) +
    tmBoolXor.timeOf (true, false) + tmBoolXor.timeOf (true, true) +
    tmBoolXor.spaceOf (false, false) + tmBoolXor.spaceOf (false, true) +
    tmBoolXor.spaceOf (true, false) + tmBoolXor.spaceOf (true, true) + 10
  refine ⟨C, fun p _ => ?_⟩
  dsimp only
  rcases p with ⟨a, b⟩
  have hp : (pairBitEnc boolBitEnc boolBitEnc (a, b)).length = 5 := by
    rw [pairBitEnc_length]; cases a <;> cases b <;> rfl
  have ho : (boolBitEnc (xor a b)).length = 1 := by cases a <;> cases b <;> rfl
  rw [hp, ho]
  cases a <;> cases b <;> dsimp only [C] <;> exact ⟨by omega, by omega, by omega⟩

attribute [local irreducible] tmBoolXor

/-- `TM2Spec` for elementwise XOR of two `Bool` lists. -/
noncomputable def tmXorBoolLists :
    TM2Spec (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (listBitEnc boolBitEnc) xorBoolLists :=
  tmSpecCongr
    (TM2Spec.comp (tmZipList boolBitEnc boolBitEnc)
      (tmListMap (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p => xor p.1 p.2) tmBoolXor))
    (fun _ => rfl)

lemma isLinM_tmXorBoolLists : IsLinM tmXorBoolLists := by
  obtain ⟨Cx, hCx⟩ := isLinM_tmBoolXor
  refine ⟨1000 * Cx + 50000, fun p _ => ?_⟩
  dsimp only
  set S := (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) p).length + 1
  have hS_pos : 1 ≤ S := Nat.succ_pos _
  have hp := pairBitEnc_length (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) p
  have hl1 : (listBitEnc boolBitEnc p.1).length ≤ S := by omega
  have hl2 : (listBitEnc boolBitEnc p.2).length ≤ S := by omega
  have hzip_l : (listBitEnc (pairBitEnc boolBitEnc boolBitEnc) (p.1.zip p.2)).length ≤ 10 * S := by
    have h := listBitEnc_zip_length_le boolBitEnc boolBitEnc p.1 p.2; omega
  have hlen_zip : (p.1.zip p.2).length ≤ S := by
    have h1 : (p.1.zip p.2).length ≤ p.1.length := by simp
    have h2 := list_length_le_listBitEnc_length boolBitEnc p.1
    omega
  have hout_l : (listBitEnc boolBitEnc (xorBoolLists p)).length ≤ 4 * S := by
    have h := listBitEnc_length_le_uniform boolBitEnc 1 (xorBoolLists p) (fun b _ => by cases b <;> rfl)
    have hlen : (xorBoolLists p).length = min p.1.length p.2.length := by simp [xorBoolLists]
    have h2 := list_length_le_listBitEnc_length boolBitEnc p.1
    rw [hlen] at h; omega
  have hz_t : (tmZipList boolBitEnc boolBitEnc).timeOf p ≤ 200 * S :=
    le_trans (tmZipList_timeOf_le boolBitEnc boolBitEnc p) (by omega)
  have hz_s : (tmZipList boolBitEnc boolBitEnc).spaceOf p ≤ 100 * S :=
    le_trans (tmZipList_spaceOf_le boolBitEnc boolBitEnc p) (by omega)
  have hm_t : (tmListMap (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun q => xor q.1 q.2) tmBoolXor).timeOf (p.1.zip p.2) ≤
      (400 * Cx + 20000) * S := by
    have h0 := tmListMap_timeOf_le_linear (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc
      (fun q => xor q.1 q.2) tmBoolXor Cx 1 Cx 1 (p.1.zip p.2)
      (fun q _ => by
        have h := (hCx q trivial).1; dsimp only at h
        have hm : Cx * ((pairBitEnc boolBitEnc boolBitEnc q).length + 1) =
            Cx * (pairBitEnc boolBitEnc boolBitEnc q).length + Cx := by ring
        omega)
      (fun q _ => by cases q.1 <;> cases q.2 <;> simp [boolBitEnc])
    have h1 : (16 * Cx + 180 * 1 + 16 * Cx + 180 * 1 + 1200) *
        (listBitEnc (pairBitEnc boolBitEnc boolBitEnc) (p.1.zip p.2)).length ≤ (320 * Cx + 16000) * S := by
      calc _ ≤ (32 * Cx + 1600) * (10 * S) := Nat.mul_le_mul (by omega) hzip_l
        _ = (320 * Cx + 16000) * S := by ring
    have hout_l' : (listBitEnc boolBitEnc ((p.1.zip p.2).map fun q => xor q.1 q.2)).length ≤ 4 * S := hout_l
    have h3 : (320 * Cx + 16000) * S + 1000 * S = (320 * Cx + 17000) * S := by ring
    have h4 : (320 * Cx + 17000) * S ≤ (400 * Cx + 20000) * S := Nat.mul_le_mul_right S (by omega)
    linarith only [h0, h1, hout_l', h3, h4, hS_pos]
  have hm_s : (tmListMap (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun q => xor q.1 q.2) tmBoolXor).spaceOf (p.1.zip p.2) ≤
      (200 * Cx + 1000) * S := by
    have h0 := tmListMap_spaceOf_le (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc
      (fun q => xor q.1 q.2) tmBoolXor (p.1.zip p.2) (8 * Cx + 10)
      (fun q _ => by
        have h := (hCx q trivial).2.1; dsimp only at h
        have hq : (pairBitEnc boolBitEnc boolBitEnc q).length = 5 := by
          rw [pairBitEnc_length]; cases q.1 <;> cases q.2 <;> rfl
        have hb : (boolBitEnc (xor q.1 q.2)).length = 1 := by cases q.1 <;> cases q.2 <;> rfl
        rw [hq] at h; omega)
    have h1 : 16 * (8 * Cx + 10) ≤ (128 * Cx + 160) * S := by
      calc 16 * (8 * Cx + 10) = 128 * Cx + 160 := by ring
        _ ≤ (128 * Cx + 160) * S := Nat.le_mul_of_pos_right _ hS_pos
    have h2 : (128 * Cx + 160) * S + 500 * S = (128 * Cx + 660) * S := by ring
    have h3 : (128 * Cx + 660) * S ≤ (200 * Cx + 1000) * S := Nat.mul_le_mul_right S (by omega)
    have hout_l' : (listBitEnc boolBitEnc ((p.1.zip p.2).map fun q => xor q.1 q.2)).length ≤ 4 * S := hout_l
    linarith only [h0, h1, h2, h3, hzip_l, hout_l', hS_pos]
  have ⟨hT, hS⟩ := tm_comp_ts (tmZipList boolBitEnc boolBitEnc)
    (tmListMap (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun q => xor q.1 q.2) tmBoolXor)
    p hz_t hz_s hm_t hm_s (by omega : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) p).length ≤ S) hzip_l hout_l
  have hd1 : 2 * ((400 * Cx + 20000) * S) + 1000 * S ≤ (1000 * Cx + 50000) * S := by
    have h1 : 2 * ((400 * Cx + 20000) * S) + 1000 * S = (800 * Cx + 41000) * S := by ring
    rw [h1]; exact Nat.mul_le_mul_right S (by linarith only [])
  have hd2 : (200 * Cx + 1000) * S + 1000 * S ≤ (1000 * Cx + 50000) * S := by
    have h2 : (200 * Cx + 1000) * S + 1000 * S = (200 * Cx + 2000) * S := by ring
    rw [h2]; exact Nat.mul_le_mul_right S (by linarith only [])
  have hd3 : 5 * S ≤ (1000 * Cx + 50000) * S := Nat.mul_le_mul_right S (by linarith only [])
  have ht_eq : tmXorBoolLists.timeOf p = (TM2Spec.comp (tmZipList boolBitEnc boolBitEnc)
      (tmListMap (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun q => xor q.1 q.2) tmBoolXor)).timeOf p := rfl
  have hs_eq : tmXorBoolLists.spaceOf p = (TM2Spec.comp (tmZipList boolBitEnc boolBitEnc)
      (tmListMap (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun q => xor q.1 q.2) tmBoolXor)).spaceOf p := rfl
  exact ⟨by rw [ht_eq]; linarith only [hT, hd1, hS_pos],
         by rw [hs_eq]; linarith only [hS, hd2, hS_pos],
         by linarith only [hout_l, hd3, hS_pos]⟩

attribute [irreducible] tmXorBoolLists

/-- `TM2Spec` for row-wise XOR of two compressed syndrome tapes `SyndromeTape × SyndromeTape → SyndromeTape`. -/
noncomputable def tmXorSyndromeTape :
    TM2Spec (pairBitEnc syndromeTapeEnc syndromeTapeEnc) syndromeTapeEnc xorSyndromeTape :=
  tmSpecCongr
    (TM2Spec.comp (tmZipList (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (tmListMap (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
        (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists))
    (fun _ => rfl)

lemma isLinM_tmXorSyndromeTape : IsLinM tmXorSyndromeTape := by
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  refine ⟨1000 * Cx + 60000, fun p _ => ?_⟩
  dsimp only
  set S := (pairBitEnc syndromeTapeEnc syndromeTapeEnc p).length + 1
  have hS_pos : 1 ≤ S := Nat.succ_pos _
  have hp := pairBitEnc_length syndromeTapeEnc syndromeTapeEnc p
  have hl1 : (syndromeTapeEnc p.1).length ≤ S := by omega
  have hl2 : (syndromeTapeEnc p.2).length ≤ S := by omega
  have hzip_l : (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (p.1.zip p.2)).length ≤ 10 * S := by
    have h := listBitEnc_zip_length_le (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) p.1 p.2
    dsimp only [syndromeTapeEnc] at hl1 hl2; omega
  have hlen_zip : (p.1.zip p.2).length ≤ S := by
    have h1 : (p.1.zip p.2).length ≤ p.1.length := by simp
    have h2 := list_length_le_listBitEnc_length (listBitEnc boolBitEnc) p.1
    dsimp only [syndromeTapeEnc] at hl1; omega
  have hrow_out : ∀ q : List Bool × List Bool,
      (listBitEnc boolBitEnc (xorBoolLists q)).length ≤ 4 * (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length := by
    intro q
    have h1 := listBitEnc_length_le_uniform boolBitEnc 1 (xorBoolLists q) (fun b _ => by cases b <;> rfl)
    have hlen : (xorBoolLists q).length = min q.1.length q.2.length := by simp [xorBoolLists]
    have h2 := list_length_le_listBitEnc_length boolBitEnc q.1
    have h3 := pairBitEnc_length (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q
    rw [hlen] at h1; omega
  have hout_l : (syndromeTapeEnc (xorSyndromeTape p)).length ≤ 40 * S := by
    have hgen : ∀ l : List (List Bool × List Bool),
        (syndromeTapeEnc (l.map xorBoolLists)).length ≤
          4 * (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) l).length := fun l => by
      induction l with
      | nil => simp [syndromeTapeEnc, listBitEnc]
      | cons q rest ih =>
        have hq := hrow_out q
        have h1 : (syndromeTapeEnc (xorBoolLists q :: rest.map xorBoolLists)).length =
            2 * (listBitEnc boolBitEnc (xorBoolLists q)).length + 2 + (syndromeTapeEnc (rest.map xorBoolLists)).length := by
          simp only [syndromeTapeEnc, listBitEnc_length, List.map_cons, List.sum_cons]
        have h2 : (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (q :: rest)).length =
            2 * (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length + 2 +
            (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) rest).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        rw [List.map_cons, h1, h2]; omega
    exact le_trans (hgen (p.1.zip p.2)) (by omega)
  have hz_t : (tmZipList (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)).timeOf p ≤ 200 * S := by
    have h0 := tmZipList_timeOf_le (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) p
    dsimp only [syndromeTapeEnc] at hl1 hl2; omega
  have hz_s : (tmZipList (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)).spaceOf p ≤ 100 * S := by
    have h0 := tmZipList_spaceOf_le (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) p
    dsimp only [syndromeTapeEnc] at hl1 hl2; omega
  have hm_t : (tmListMap (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists).timeOf (p.1.zip p.2) ≤ (400 * Cx + 25000) * S := by
    have h0 := tmListMap_timeOf_le_linear (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists Cx 4 Cx 0 (p.1.zip p.2)
      (fun q _ => by
        have h := (hCx q trivial).1; dsimp only at h
        have hm : Cx * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length + 1) =
            Cx * (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length + Cx := by ring
        omega)
      (fun q _ => by have h := hrow_out q; omega)
    have h1 : (16 * Cx + 180 * 4 + 16 * Cx + 180 * 0 + 1200) *
        (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (p.1.zip p.2)).length ≤
        (320 * Cx + 20000) * S := by
      calc _ ≤ (32 * Cx + 2000) * (10 * S) := Nat.mul_le_mul (by omega) hzip_l
        _ = (320 * Cx + 20000) * S := by ring
    have hout_l' : (listBitEnc (listBitEnc boolBitEnc) ((p.1.zip p.2).map xorBoolLists)).length ≤ 40 * S := hout_l
    have h3 : (320 * Cx + 20000) * S + 2000 * S = (320 * Cx + 22000) * S := by ring
    have h4 : (320 * Cx + 22000) * S ≤ (400 * Cx + 25000) * S := Nat.mul_le_mul_right S (by omega)
    linarith only [h0, h1, hout_l', h3, h4, hS_pos]
  have hm_s : (tmListMap (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists).spaceOf (p.1.zip p.2) ≤ (200 * Cx + 2000) * S := by
    have h0 := tmListMap_spaceOf_le (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists (p.1.zip p.2) (10 * Cx * S + 50 * S)
      (fun q hq => by
        have h := (hCx q trivial).2.1; dsimp only at h
        have hq_le : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length + 1 ≤ 10 * S := by
          have hmem' : 2 * (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length + 2 ≤
              (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (p.1.zip p.2)).length := by
            have hgen : ∀ l : List (List Bool × List Bool), q ∈ l →
                2 * (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) q).length + 2 ≤
                (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) l).length := fun l => by
              induction l with
              | nil => intro h; cases h
              | cons y ys ih =>
                intro h
                have hcons : (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (y :: ys)).length =
                    2 * (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) y).length + 2 +
                    (listBitEnc (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) ys).length := by
                  simp only [listBitEnc_length, List.map_cons, List.sum_cons]
                rw [hcons]
                rcases List.mem_cons.mp h with rfl | hy
                · omega
                · have := ih hy; omega
            exact hgen (p.1.zip p.2) hq
          omega
        have hsp : tmXorBoolLists.spaceOf q ≤ 10 * Cx * S := by
          calc _ ≤ Cx * (10 * S) := le_trans h (Nat.mul_le_mul_left Cx hq_le)
            _ = 10 * Cx * S := by ring
        have hro := hrow_out q
        omega)
    have h1 : 16 * (10 * Cx * S + 50 * S) + 1000 * S = (160 * Cx + 1800) * S := by ring
    have h2 : (160 * Cx + 1800) * S ≤ (200 * Cx + 2000) * S := Nat.mul_le_mul_right S (by omega)
    have hout_l' : (listBitEnc (listBitEnc boolBitEnc) ((p.1.zip p.2).map xorBoolLists)).length ≤ 40 * S := hout_l
    linarith only [h0, h1, h2, hzip_l, hout_l', hS_pos]
  have ⟨hT, hS⟩ := tm_comp_ts (tmZipList (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
    (tmListMap (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists)
    p hz_t hz_s hm_t hm_s (by omega : (pairBitEnc syndromeTapeEnc syndromeTapeEnc p).length ≤ S) hzip_l hout_l
  have hd1 : 2 * ((400 * Cx + 25000) * S) + 2000 * S ≤ (1000 * Cx + 60000) * S := by
    have h1 : 2 * ((400 * Cx + 25000) * S) + 2000 * S = (800 * Cx + 52000) * S := by ring
    rw [h1]; exact Nat.mul_le_mul_right S (by linarith only [])
  have hd2 : (200 * Cx + 2000) * S + 2000 * S ≤ (1000 * Cx + 60000) * S := by
    have h2 : (200 * Cx + 2000) * S + 2000 * S = (200 * Cx + 4000) * S := by ring
    rw [h2]; exact Nat.mul_le_mul_right S (by linarith only [])
  have hd3 : 41 * S ≤ (1000 * Cx + 60000) * S := Nat.mul_le_mul_right S (by linarith only [])
  have ht_eq : tmXorSyndromeTape.timeOf p = (TM2Spec.comp (tmZipList (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (tmListMap (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
        (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists)).timeOf p := rfl
  have hs_eq : tmXorSyndromeTape.spaceOf p = (TM2Spec.comp (tmZipList (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
      (tmListMap (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
        (listBitEnc boolBitEnc) xorBoolLists tmXorBoolLists)).spaceOf p := rfl
  exact ⟨by rw [ht_eq]; linarith only [hT, hd1, hS_pos],
         by rw [hs_eq]; linarith only [hS, hd2, hS_pos],
         by linarith only [hout_l, hd3, hS_pos]⟩

attribute [irreducible] tmXorSyndromeTape

/-- `TM2Spec` casting a pair of non-negative integers `(a, b) : ℕ × ℕ` to `((a : ℤ), (b : ℤ)) : FxComplex`. -/
noncomputable def tmNatPairToFx :
    TM2Spec nat2Enc fxComplexEnc (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) :=
  let mF := TM2Spec.const nat2Enc boolBitEnc false
  let mRe := TM2Spec.comp (TM2Spec.pair mF (TM2Spec.fst natEnc natEnc)) tmSignMagToInt
  let mIm := TM2Spec.comp (TM2Spec.pair mF (TM2Spec.snd natEnc natEnc)) tmSignMagToInt
  tmSpecCongr (TM2Spec.pair mRe mIm) (fun p => by simp [signMagToInt])

lemma isLinM_tmNatPairToFx : IsLinM tmNatPairToFx := by
  have hSM : IsLinM tmSignMagToInt := by
    refine ⟨40, fun p _ => ?_⟩
    dsimp only
    have ht := tmSignMagToInt_timeOf_le p
    have hs := tmSignMagToInt_spaceOf_le p
    have hp := pairBitEnc_length boolBitEnc natEnc p
    have ho : (intBitEnc (signMagToInt p)).length = (natEnc p.2).length + 1 := by
      rw [intBitEnc_length, signMagToInt_natAbs]
    simp only [boolBitEnc, List.length_singleton] at hp
    exact ⟨by omega, by omega, by omega⟩
  have hF := hasTSO_const nat2Enc boolBitEnc false
  have hRe := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hF (hasTSO_fst natEnc natEnc)) hSM
  have hIm := hasTSOOn_comp (fun _ _ => trivial) (hasTSOOn_pair hF (hasTSO_snd natEnc natEnc)) hSM
  refine hasTSOOn_congr _ (fun p => by simp [signMagToInt])
    (hasTSOOn_mono 200 (fun _ _ => trivial) ?_ ?_ ?_ (hasTSOOn_pair hRe hIm)) <;>
  · intro p _
    dsimp only [nat2Enc, fxComplexEnc]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]
    omega

attribute [irreducible] tmNatPairToFx

/-! ## Section 2: Stage 3 (`tmConvStage3 M`) — Transpose + Batched Bluestein IDFT + Rounding -/

lemma bluesteinIDFTFn_length (B B3 s : ℕ) (ω : FxComplex) (b : List FxComplex) :
    (bluesteinIDFTFn (B, (B3, (s, (ω, b))))).length = b.length := by
  dsimp only [bluesteinIDFTFn]
  rw [List.length_map, bluesteinDFTFn_length]

lemma bluesteinIDFTFn_elem_bitLen_le (B B3 s : ℕ) (ω : FxComplex) (b : List FxComplex) (W : ℕ)
    (hB3W : 3 * B3 + 14 ≤ W)
    (hch : ∀ j < 2 * b.length,
      (fxComplexEnc (chirpState B (fxConj ω) j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B (fxConj ω) j).2).length ≤ W) :
    ∀ z ∈ bluesteinIDFTFn (B, (B3, (s, (ω, b)))), (fxComplexEnc z).length ≤ 12 * W + 18 := by
  intro z hz
  dsimp only [bluesteinIDFTFn] at hz
  rcases List.mem_map.mp hz with ⟨c, hc, rfl⟩
  exact le_trans (fxComplexEnc_shiftR_length_le s c)
    (bluesteinDFTFn_elem_bitLen_le B B3 (fxConj ω) b W hB3W hch c hc)

lemma fxRoundNat_enc_le (B : ℕ) (z : FxComplex) :
    (natEnc (fxRoundNat B z)).length ≤ B + (fxComplexEnc z).length + 2 := by
  dsimp only [fxRoundNat]
  split_ifs with h
  · simp [natEnc_length]
  · have h1 : (z.1.natAbs + 2 ^ (B - 1)) / 2 ^ B ≤ z.1.natAbs + 2 ^ (B - 1) := Nat.div_le_self _ _
    have h2 : (natEnc (z.1.natAbs + 2 ^ (B - 1))).length ≤ max (natEnc z.1.natAbs).length (natEnc (2 ^ (B - 1))).length + 1 := by
      have := natEnc_length_add_le z.1.natAbs (2 ^ (B - 1)); omega
    have h3 : (natEnc (2 ^ (B - 1))).length ≤ B + 1 := by
      rw [natEnc_length, Nat.size_pow]; omega
    have h4 : (natEnc z.1.natAbs).length ≤ (fxComplexEnc z).length := by
      dsimp only [fxComplexEnc]; rw [pairBitEnc_length, intBitEnc_length]; omega
    exact le_trans (natEnc_length_mono h1) (by omega)

/-- Constant context for one Stage-3 IDFT+rounding row: `((B, B3), (s, ω))`. -/
abbrev Stage3Ctx := (ℕ × ℕ) × (ℕ × FxComplex)
abbrev stage3CtxEnc : Stage3Ctx → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc fxComplexEnc)

/-- Stage-3 row function: Bluestein IDFT followed by exact rounding to `ℕ`. -/
def stage3RowFn (ctx : Stage3Ctx) (row : List FxComplex) : List ℕ :=
  (bluesteinIDFTFn (ctx.1.1, (ctx.1.2, (ctx.2.1, (ctx.2.2, row))))).map (fun z => fxRoundNat ctx.1.1 z)

/-- Stage-3 input: `((cp, ω), Zmat)` where `Zmat` has `J` rows of length `2 * Q`. -/
abbrev Stage3In := (ConvParams × FxComplex) × List (List FxComplex)
abbrev stage3InEnc : Stage3In → List Bool :=
  pairBitEnc (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))

/-- Pure mathematical Stage-3 function producing the flat length-`2 * Q * J` integer table. -/
def stage3Fn (q : Stage3In) : List ℕ :=
  let cp := q.1.1; let ω := q.1.2; let Zmat := q.2
  let Q := cpQ cp; let J := cpJ cp; let B := cpB cp; let B3 := cpB3 cp; let s := cpS cp
  let flat := Zmat.flatten
  let trans := matTransposeD (0, 0) J (2 * Q) flat
  let rows := chunkExactFast (2 * Q) J trans
  (rows.map (stage3RowFn ((B, B3), (s, ω)))).flatten

/-- **Exact Algebraic Specification of `stage3Fn`:**
Entry `r * J + k` (`r < 2 * Q`, `k < J`) equals the rounded Bluestein IDFT at node `k` of
the `r`-th column `(Zmat[0][r], ..., Zmat[J-1][r])`. -/
theorem stage3Fn_spec (cp : ConvParams) (ω : FxComplex) (Zmat : List (List FxComplex))
    (_hQ : 1 ≤ cpQ cp)
    (hZlen : Zmat.length = cpJ cp)
    (hZrow : ∀ row ∈ Zmat, row.length = 2 * cpQ cp)
    (hIDFT_exact : ∀ r < 2 * cpQ cp,
      let col := (List.range (cpJ cp)).map fun k => (Zmat.getD k []).getD r (0, 0)
      bluesteinIDFTFn (cpB cp, (cpB3 cp, (cpS cp, (ω, col)))) =
        bluesteinIDFTFixed (cpB cp) (cpS cp) ω col) :
    let res := stage3Fn ((cp, ω), Zmat)
    res.length = 2 * cpQ cp * cpJ cp ∧
    ∀ r < 2 * cpQ cp, ∀ k < cpJ cp,
      res.getD (r * cpJ cp + k) 0 =
        fxRoundNat (cpB cp)
          ((bluesteinIDFTFixed (cpB cp) (cpS cp) ω
            ((List.range (cpJ cp)).map fun k' => (Zmat.getD k' []).getD r (0, 0))).getD k (0, 0)) := by
  set Q := cpQ cp; set J := cpJ cp; set B := cpB cp; set B3 := cpB3 cp; set s := cpS cp
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  set flat := Zmat.flatten
  have hflat_len : flat.length = J * (2 * Q) := by
    have hgen : ∀ (l : List (List FxComplex)), (∀ row ∈ l, row.length = 2 * Q) →
        l.flatten.length = l.length * (2 * Q) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro h
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [h hd List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
        ring
    rw [hgen Zmat hZrow, hZlen]
  have hflat_get : ∀ k < J, ∀ r < 2 * Q,
      flat.getD (k * (2 * Q) + r) (0, 0) = (Zmat.getD k []).getD r (0, 0) := by
    have hgen : ∀ (l : List (List FxComplex)), (∀ row ∈ l, row.length = 2 * Q) →
        ∀ k < l.length, ∀ r < 2 * Q,
          l.flatten.getD (k * (2 * Q) + r) (0, 0) = (l.getD k []).getD r (0, 0) := fun l => by
      induction l with
      | nil => intro _ k hk; simp at hk
      | cons hd tl ih =>
        intro h k hk r hr
        have hhd : hd.length = 2 * Q := h hd List.mem_cons_self
        cases k with
        | zero =>
          simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : r < hd.length), List.getElem?_cons_zero, Option.getD_some]
        | succ k' =>
          have hge : hd.length ≤ (k' + 1) * (2 * Q) + r := by
            rw [hhd]; calc 2 * Q = 1 * (2 * Q) := (one_mul _).symm
              _ ≤ (k' + 1) * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ _ := Nat.le_add_right _ _
          have hsub : (k' + 1) * (2 * Q) + r - hd.length = k' * (2 * Q) + r := by
            rw [hhd]
            have : (k' + 1) * (2 * Q) = k' * (2 * Q) + 2 * Q := by ring
            omega
          simp only [List.flatten_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, hsub, List.getElem?_cons_succ]
          exact ih (fun row hrow => h row (List.mem_cons_of_mem _ hrow)) k' (by rw [List.length_cons] at hk; omega) r hr
    intro k hk r hr
    exact hgen Zmat hZrow k (by rw [hZlen]; exact hk) r hr
  set trans := matTransposeD ((0, 0) : FxComplex) J (2 * Q) flat
  have htrans_len : trans.length = (2 * Q) * J := by
    dsimp only [trans]; rw [matTransposeD_length]
  set rows := chunkExactFast (2 * Q) J trans
  have hrows_eq : rows = chunkExact (2 * Q) J trans := chunkExactFast_eq_chunkExact trans htrans_len
  have hrows_len : rows.length = 2 * Q := by rw [hrows_eq, chunkExact_length]
  have hrows_get : ∀ r < 2 * Q, rows.getD r [] = (List.range J).map fun k' => (Zmat.getD k' []).getD r (0, 0) := by
    intro r hr
    rw [hrows_eq]
    have hchunk : (chunkExact (2 * Q) J trans).getD r [] = (trans.drop (r * J)).take J := by
      simp [chunkExact, List.getD_eq_getElem?_getD, hr]
    rw [hchunk]
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, htrans_len, List.length_map, List.length_range]
      have h1 : (r + 1) * J ≤ 2 * Q * J := Nat.mul_le_mul_right J (by omega)
      have h2 : (r + 1) * J = r * J + J := by ring
      omega
    · intro k hk1 hk2
      rw [List.length_map, List.length_range] at hk2
      have hidx : r * J + k < trans.length := by
        rw [htrans_len]
        have h1 : (r + 1) * J ≤ 2 * Q * J := Nat.mul_le_mul_right J (by omega)
        have h2 : (r + 1) * J = r * J + J := by ring
        omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      have hgetT : trans[r * J + k] = trans.getD (r * J + k) (0, 0) := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hgetT]
      dsimp only [trans]
      rw [matTransposeD_getD _ J (2 * Q) flat hr hk2, hflat_get k hk2 r hr]
  set outRows := rows.map (stage3RowFn ((B, B3), (s, ω)))
  have houtRow_len : ∀ row ∈ outRows, row.length = J := by
    intro row hrow
    rcases List.mem_map.mp hrow with ⟨orig, horig, rfl⟩
    rcases List.mem_iff_getElem.mp horig with ⟨r, hr, rfl⟩
    have hr' : r < 2 * Q := by rw [← hrows_len]; exact hr
    have horig_eq : rows[r] = rows.getD r [] := by simp [List.getD_eq_getElem?_getD, hr]
    dsimp only [stage3RowFn]
    rw [List.length_map, bluesteinIDFTFn_length, horig_eq, hrows_get r hr', List.length_map, List.length_range]
  have houtRows_len : outRows.length = 2 * Q := by simp [outRows, hrows_len]
  refine ⟨?_, ?_⟩
  · have hgen : ∀ (l : List (List ℕ)), (∀ row ∈ l, row.length = J) → l.flatten.length = l.length * J := fun l => by
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro h
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [h hd List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
        ring
    dsimp only [stage3Fn]
    change outRows.flatten.length = 2 * Q * J
    rw [hgen outRows houtRow_len, houtRows_len]
  · intro r hr k hk
    have hgen : ∀ (l : List (List ℕ)), (∀ row ∈ l, row.length = J) →
        ∀ r < l.length, ∀ k < J, l.flatten.getD (r * J + k) 0 = (l.getD r []).getD k 0 := fun l => by
      induction l with
      | nil => intro _ r hr; simp at hr
      | cons hd tl ih =>
        intro h r hr k hk
        have hhd : hd.length = J := h hd List.mem_cons_self
        cases r with
        | zero =>
          simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : k < hd.length), List.getElem?_cons_zero, Option.getD_some]
        | succ r' =>
          have hge : hd.length ≤ (r' + 1) * J + k := by
            rw [hhd]; calc J = 1 * J := (one_mul J).symm
              _ ≤ (r' + 1) * J := Nat.mul_le_mul_right J (by omega)
              _ ≤ _ := Nat.le_add_right _ _
          have hsub : (r' + 1) * J + k - hd.length = r' * J + k := by
            rw [hhd]
            have : (r' + 1) * J = r' * J + J := by ring
            omega
          simp only [List.flatten_cons, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, hsub, List.getElem?_cons_succ]
          exact ih (fun row hrow => h row (List.mem_cons_of_mem _ hrow)) r' (by rw [List.length_cons] at hr; omega) k hk
    dsimp only [stage3Fn]
    change outRows.flatten.getD (r * J + k) 0 = _
    rw [hgen outRows houtRow_len r (by rw [houtRows_len]; exact hr) k hk]
    have hrow_r : outRows.getD r [] = stage3RowFn ((B, B3), (s, ω)) (rows.getD r []) := by
      have hr' : r < rows.length := by rw [hrows_len]; exact hr
      simp [outRows, List.getD_eq_getElem?_getD, hr']
    rw [hrow_r, hrows_get r hr]
    dsimp only [stage3RowFn]
    rw [hIDFT_exact r hr]
    set col := (List.range J).map fun k' => (Zmat.getD k' []).getD r (0, 0)
    have hlen_idft : (bluesteinIDFTFixed B s ω col).length = J := by
      rw [← hIDFT_exact r hr, bluesteinIDFTFn_length]; simp
    have hk_idft : k < (bluesteinIDFTFixed B s ω col).length := by rw [hlen_idft]; exact hk
    simp [List.getD_eq_getElem?_getD, hk_idft]

/-- Step machine for rounding a `List FxComplex` with constant precision `B`. -/
private noncomputable def tmStage3RoundStep :
    TM2Spec (pairBitEnc natEnc fxComplexEnc) (pairBitEnc natEnc natEnc)
      (fun q : ℕ × FxComplex => (q.1, fxRoundNat q.1 q.2)) :=
  TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxRoundNat

/-- Row-step machine for `tmConvStage3 M`: runs `tmBluesteinIDFT M` and rounds each output entry to `ℕ`. -/
private noncomputable def tmStage3RowStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc stage3CtxEnc (listBitEnc fxComplexEnc))
      (pairBitEnc stage3CtxEnc (listBitEnc natEnc))
      (fun q : Stage3Ctx × List FxComplex => (q.1, stage3RowFn q.1 q.2)) :=
  let mCtx := TM2Spec.fst stage3CtxEnc (listBitEnc fxComplexEnc)
  let mRow := TM2Spec.snd stage3CtxEnc (listBitEnc fxComplexEnc)
  let mBB3 := TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc fxComplexEnc))
  let mSOm := TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc fxComplexEnc))
  let mB := TM2Spec.comp mBB3 (TM2Spec.fst natEnc natEnc)
  let mB3 := TM2Spec.comp mBB3 (TM2Spec.snd natEnc natEnc)
  let mS := TM2Spec.comp mSOm (TM2Spec.fst natEnc fxComplexEnc)
  let mOm := TM2Spec.comp mSOm (TM2Spec.snd natEnc fxComplexEnc)
  let mIDFT := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.pair mB3 (TM2Spec.pair mS (TM2Spec.pair mOm mRow))))
    (tmBluesteinIDFT M)
  let mRound := TM2Spec.comp (TM2Spec.pair mB mIDFT)
    (tmListScanMap natEnc fxComplexEnc natEnc (fun q => (q.1, fxRoundNat q.1 q.2)) tmStage3RoundStep)
  tmSpecCongr (TM2Spec.pair mCtx mRound) (fun q => by
    dsimp only [stage3RowFn]
    rw [listScanMap_constState_eq (g := fun B z => fxRoundNat B z)])

/-- Helper 1 for `tmConvStage3 M`: extracts `((B, B3), (s, ω))` from `Stage3In`. -/
private noncomputable def tmStage3ExtractCtx :
    TM2Spec stage3InEnc stage3CtxEnc
      (fun q : Stage3In => ((cpB q.1.1, cpB3 q.1.1), (cpS q.1.1, q.1.2))) :=
  let mCO := TM2Spec.fst (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))
  let mCp := TM2Spec.comp mCO (TM2Spec.fst convParamsEnc fxComplexEnc)
  let mOm := TM2Spec.comp mCO (TM2Spec.snd convParamsEnc fxComplexEnc)
  TM2Spec.pair (TM2Spec.pair (TM2Spec.comp mCp tmCpB) (TM2Spec.comp mCp tmCpB3))
    (TM2Spec.pair (TM2Spec.comp mCp tmCpS) mOm)

/-- Helper 2 for `tmConvStage3 M`: flattens `Zmat`, transposes `(J, 2 Q) ↦ (2 Q, J)`, and chunks into `2 Q` rows. -/
private noncomputable def tmStage3TransposeChunk
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage3InEnc (listBitEnc (listBitEnc fxComplexEnc))
      (fun q : Stage3In =>
        chunkExactFast (cpQ q.1.1 + cpQ q.1.1) (cpJ q.1.1)
          (matTransposeD (0, 0) (cpJ q.1.1) (cpQ q.1.1 + cpQ q.1.1) q.2.flatten)) :=
  let mCO := TM2Spec.fst (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))
  let mCp := TM2Spec.comp mCO (TM2Spec.fst convParamsEnc fxComplexEnc)
  let mZ := TM2Spec.snd (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))
  let mQ := TM2Spec.comp mCp tmCpQ
  let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
  let mJ := TM2Spec.comp mCp tmCpJ
  let mFlat := TM2Spec.comp mZ (tmListFlatten fxComplexEnc)
  let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ m2Q) mFlat)
    (tmFloydTransposeTyped fxComplexEnc (0, 0) M)
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair m2Q mJ) mTrans) (tmListChunkFast fxComplexEnc M)

/-- **Stage 3 (`tmConvStage3 M`)**: transposes `Zmat`, batches `2 * Q` Bluestein IDFTs + exact rounding,
and flattens to a length-`2 * Q * J` list of non-negative integers. -/
noncomputable def tmConvStage3
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage3InEnc (listBitEnc natEnc) stage3Fn :=
  let mRows := TM2Spec.comp (TM2Spec.pair tmStage3ExtractCtx (tmStage3TransposeChunk M))
    (tmListScanMap stage3CtxEnc (listBitEnc fxComplexEnc) (listBitEnc natEnc)
      (fun q => (q.1, stage3RowFn q.1 q.2)) (tmStage3RowStep M))
  tmSpecCongr (TM2Spec.comp mRows (tmListFlatten natEnc)) (fun q => by
    dsimp only [stage3Fn]
    have h2q : cpQ q.1.1 + cpQ q.1.1 = 2 * cpQ q.1.1 := by omega
    rw [h2q, listScanMap_constState_eq (g := stage3RowFn)])

set_option maxHeartbeats 600000 in
/-- **Complexity & Output Bounds for `tmConvStage3 M`:** -/
theorem tmConvStage3_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (cp : ConvParams) (ω : FxComplex) (Zmat : List (List FxComplex)) (W : ℕ),
      1 ≤ cpQ cp →
      (convParamsEnc cp).length + cpB cp + cpB3 cp + cpS cp + 100 ≤ W →
      3 * cpB3 cp + 14 ≤ W →
      (fxComplexEnc ω).length ≤ W →
      Zmat.length = cpJ cp →
      (∀ row ∈ Zmat, row.length = 2 * cpQ cp ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W) →
      (∀ j < 2 * cpJ cp,
        (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).1).length ≤ W ∧
        (fxComplexEnc (chirpState (cpB cp) (fxConj ω) j).2).length ≤ W) →
      let q : Stage3In := ((cp, ω), Zmat)
      let res := stage3Fn q
      let Q := cpQ cp; let J := cpJ cp; let B3 := cpB3 cp
      let L_QJ := Nat.log 2 (Q + 1) + 4
      (tmConvStage3 M).timeOf q ≤
        C * (Q * (mulTimeBound M (3 * J * B3) + J * (mulTimeBound M (2 * W) + W) * L_QJ)) ∧
      (tmConvStage3 M).spaceOf q ≤
        C * (mulTimeBound M (3 * J * B3) * maxPushCount M.tm +
          mulTimeBound M (2 * W) * maxPushCount M.tm + Q * J * W) ∧
      res.length = 2 * Q * J ∧
      (∀ x ∈ res, (natEnc x).length ≤ 14 * W) := by
  obtain ⟨Crnd, hCrnd⟩ := hasTSO_tmFxRoundNat
  obtain ⟨CflF, hCflF⟩ := hasTSO_tmListFlatten fxComplexEnc
  obtain ⟨CflN, hCflN⟩ := hasTSO_tmListFlatten natEnc
  obtain ⟨Ctr, hCtr⟩ := hasTSOOn_tmFloydTransposeTyped fxComplexEnc ((0, 0) : FxComplex) M
  obtain ⟨Cchk, hCchk⟩ := hasTSOOn_tmListChunkFast fxComplexEnc M
  obtain ⟨Cb, hCb⟩ := isLinM_tmCpB
  obtain ⟨Cb3, hCb3⟩ := isLinM_tmCpB3
  obtain ⟨Cs, hCs⟩ := isLinM_tmCpS
  obtain ⟨Cq, hCq⟩ := isLinM_tmCpQ
  obtain ⟨Cj, hCj⟩ := hasTSO_tmCpJ
  let Cbase := Crnd + CflF + CflN + Ctr + Cchk + Cb + Cb3 + Cs + Cq + Cj + 1
  refine ⟨10 ^ 22 * Cbase, fun cp ω Zmat W hQ hW hB3W hω hZlen hZrow hch => ?_⟩
  set Q := cpQ cp; set J := cpJ cp; set B := cpB cp; set B3 := cpB3 cp; set s := cpS cp
  set L_QJ := Nat.log 2 (Q + 1) + 4
  set Tp := mulTimeBound M (3 * J * B3); set T2 := mulTimeBound M (2 * W)
  set Sp := Tp * maxPushCount M.tm; set S2 := T2 * maxPushCount M.tm
  set BT := Q * (Tp + J * (T2 + W) * L_QJ)
  set BS := Sp + S2 + Q * J * W
  set q : Stage3In := ((cp, ω), Zmat)
  have hCbase_pos : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hJ1 : 1 ≤ J := by dsimp only [J, cpJ]; exact Nat.one_le_two_pow
  have hW100 : 100 ≤ W := by omega
  have hW_pos : 1 ≤ W := by omega
  have h2q_eq : Q + Q = 2 * Q := by omega
  have hcp_l : (convParamsEnc cp).length ≤ W := by omega
  have hB_cp : (natEnc B).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, B, cpB]; simp only [pairBitEnc_length]; omega
  have hB3_cp : (natEnc B3).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, B3, cpB3]; simp only [pairBitEnc_length]; omega
  have hs_cp : (natEnc s).length ≤ (convParamsEnc cp).length := by
    dsimp only [convParamsEnc, nat4Enc, nat2Enc, s, cpS]; simp only [pairBitEnc_length]; omega
  have hB_l : (natEnc B).length ≤ W := by omega
  have hB3_l : (natEnc B3).length ≤ W := by omega
  have hs_l : (natEnc s).length ≤ W := by omega
  have hBW : B + (natEnc B).length + 1 ≤ W := by omega
  have hB3W_sum : B3 + (natEnc B3).length + 1 ≤ W := by omega
  have hsW : s + (natEnc s).length + 1 ≤ W := by omega
  have hQ_l : (natEnc Q).length ≤ W := by
    have : (natEnc Q).length ≤ (convParamsEnc cp).length := by
      dsimp only [convParamsEnc, nat4Enc, nat2Enc, Q, cpQ]; simp only [pairBitEnc_length]; omega
    omega
  have h2Q_l : (natEnc (Q + Q)).length ≤ W + 1 := by have := natEnc_length_add_le Q Q; omega
  have hJ_l : (natEnc J).length ≤ W := by
    rw [natEnc_length]; dsimp only [J, cpJ]; rw [Nat.size_pow]; omega
  have hQJW_pos : 1 ≤ Q * J * W := Nat.mul_pos (Nat.mul_pos hQ hJ1) hW_pos
  have hW_QJW : W ≤ Q * J * W := Nat.le_mul_of_pos_left W (Nat.mul_pos hQ hJ1)
  have hJW_QJW : J * W ≤ Q * J * W := by
    calc J * W = 1 * (J * W) := (one_mul _).symm
      _ ≤ Q * (J * W) := Nat.mul_le_mul_right _ hQ
      _ = Q * J * W := by ring
  have hQJW_BT : Q * J * W ≤ BT := by
    have h1 : J * W ≤ J * (T2 + W) * L_QJ := by
      calc J * W ≤ J * (T2 + W) := Nat.mul_le_mul_left J (Nat.le_add_left _ _)
        _ ≤ J * (T2 + W) * L_QJ := Nat.le_mul_of_pos_right _ (by dsimp only [L_QJ]; omega)
    calc Q * J * W = Q * (J * W) := by ring
      _ ≤ Q * (Tp + J * (T2 + W) * L_QJ) := Nat.mul_le_mul_left Q (le_trans h1 (Nat.le_add_left _ _))
  have hQJW_BS : Q * J * W ≤ BS := Nat.le_add_left _ _
  have h1_BT : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT hCbase_pos
  have h1_BS : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS hCbase_pos
  -- Step A: Lengths & element bounds of `flat`, `trans`, `rows`
  set flat := Zmat.flatten
  have hflat_len : flat.length = J * (2 * Q) := by
    have hgen : ∀ (l : List (List FxComplex)), (∀ row ∈ l, row.length = 2 * Q) →
        l.flatten.length = l.length * (2 * Q) := fun l => by
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro h; simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [h hd List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]; ring
    rw [hgen Zmat (fun r hr => (hZrow r hr).1), hZlen]
  have hflat_el : ∀ z ∈ flat, (fxComplexEnc z).length ≤ W := by
    intro z hz; rcases List.mem_flatten.mp hz with ⟨row, hrow, hz'⟩
    exact (hZrow row hrow).2 z hz'
  have hZmat_l : (listBitEnc (listBitEnc fxComplexEnc) Zmat).length ≤ 14 * (Q * J * W) := by
    have hrow_l : ∀ row ∈ Zmat, (listBitEnc fxComplexEnc row).length ≤ 6 * (Q * W) := fun row hr => by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc W row (hZrow row hr).2
      rw [(hZrow row hr).1] at h1
      calc _ ≤ (2 * Q) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
        _ = 6 * (Q * W) := by ring
    have h1 := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) (6 * (Q * W)) Zmat hrow_l
    rw [hZlen] at h1
    have hQW_pos : 1 ≤ Q * W := Nat.mul_pos hQ hW_pos
    calc _ ≤ J * (14 * (Q * W)) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
      _ = 14 * (Q * J * W) := by ring
  have hflat_l : (listBitEnc fxComplexEnc flat).length ≤ 6 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W flat hflat_el
    rw [hflat_len] at h1
    calc _ ≤ (J * (2 * Q)) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 6 * (Q * J * W) := by ring
  set trans := matTransposeD ((0, 0) : FxComplex) J (2 * Q) flat
  have htrans_len : trans.length = (2 * Q) * J := matTransposeD_length _ _ _ _
  have hZ_l : (fxComplexEnc (0, 0)).length = 5 := by dsimp only [fxComplexEnc]; rw [pairBitEnc_length]; rfl
  have htrans_el : ∀ z ∈ trans, (fxComplexEnc z).length ≤ W := by
    intro z hz
    rcases List.mem_iff_getElem.mp hz with ⟨idx, hidx, rfl⟩
    have hget : trans[idx] = trans.getD idx (0, 0) := by simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    have hidx' : idx < (2 * Q) * J := by rw [← htrans_len]; exact hidx
    have hr : idx / J < 2 * Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx')
    have hk : idx % J < J := Nat.mod_lt _ hJ1
    have hdm : idx / J * J + idx % J = idx := by rw [mul_comm]; exact Nat.div_add_mod idx J
    rw [← hdm]; dsimp only [trans]; rw [matTransposeD_getD _ J (2 * Q) flat hr hk]
    have hidx2 : idx % J * (2 * Q) + idx / J < flat.length := by
      rw [hflat_len]
      have h1 : (idx % J + 1) * (2 * Q) ≤ J * (2 * Q) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (idx % J + 1) * (2 * Q) = idx % J * (2 * Q) + 2 * Q := by ring
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2, Option.getD_some]
    exact hflat_el _ (List.getElem_mem hidx2)
  have htrans_l : (listBitEnc fxComplexEnc trans).length ≤ 6 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform fxComplexEnc W trans htrans_el
    rw [htrans_len] at h1
    calc _ ≤ (2 * Q * J) * (3 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 6 * (Q * J * W) := by ring
  set rows := chunkExactFast (2 * Q) J trans
  have hrows_eq : rows = chunkExact (2 * Q) J trans := chunkExactFast_eq_chunkExact trans htrans_len
  have hrows_len : rows.length = 2 * Q := by rw [hrows_eq, chunkExact_length]
  have hrows_el : ∀ row ∈ rows, row.length = J ∧ ∀ z ∈ row, (fxComplexEnc z).length ≤ W := by
    intro row hrow
    rw [hrows_eq] at hrow
    rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
    have hr' : r < 2 * Q := List.mem_range.mp hr
    refine ⟨?_, fun z hz => htrans_el z (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩
    rw [List.length_take, List.length_drop, htrans_len]
    have h1 : (r + 1) * J ≤ 2 * Q * J := Nat.mul_le_mul_right J (by omega)
    have h2 : (r + 1) * J = r * J + J := by ring
    omega
  have hrows_l : (listBitEnc (listBitEnc fxComplexEnc) rows).length ≤ 14 * (Q * J * W) := by
    have hr_l : ∀ row ∈ rows, (listBitEnc fxComplexEnc row).length ≤ 3 * (J * W) := fun row hr => by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc W row (hrows_el row hr).2
      rw [(hrows_el row hr).1] at h1
      calc _ ≤ J * (3 * W) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 3 * (J * W) := by ring
    have h1 := listBitEnc_length_le_uniform (listBitEnc fxComplexEnc) (3 * (J * W)) rows hr_l
    rw [hrows_len] at h1
    have hJW_100 : 100 ≤ J * W := by have := Nat.mul_le_mul hJ1 hW100; omega
    calc _ ≤ (2 * Q) * (7 * (J * W)) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 14 * (Q * J * W) := by ring
  -- Step B: Bound `tmStage3RowStep M` on every `row ∈ rows`!
  set s3ctx : Stage3Ctx := ((B, B3), (s, ω))
  have hs3ctx_l : (stage3CtxEnc s3ctx).length ≤ 10 * W := by
    dsimp only [stage3CtxEnc, s3ctx, nat2Enc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
    dsimp only; omega
  have hrow_step : ∀ row ∈ rows,
      (tmStage3RowStep M).timeOf (s3ctx, row) ≤ 5 * 10 ^ 19 * (Cbase * (Tp + J * (T2 + W) * L_QJ)) ∧
      (tmStage3RowStep M).spaceOf (s3ctx, row) ≤ 10 ^ 10 * (Cbase * BS) ∧
      (stage3RowFn s3ctx row).length = J ∧
      (∀ x ∈ stage3RowFn s3ctx row, (natEnc x).length ≤ 14 * W) ∧
      (listBitEnc natEnc (stage3RowFn s3ctx row)).length ≤ 30 * (J * W) := by
    intro row hrow
    have hrl : row.length = J := (hrows_el row hrow).1
    have hrel : ∀ z ∈ row, (fxComplexEnc z).length ≤ W := (hrows_el row hrow).2
    have hrow_l : (listBitEnc fxComplexEnc row).length ≤ 3 * (J * W) := by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc W row hrel; rw [hrl] at h1
      calc _ ≤ J * (3 * W) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 3 * (J * W) := by ring
    set idftOut := bluesteinIDFTFn (B, (B3, (s, (ω, row))))
    have hidft_len : idftOut.length = J := by rw [bluesteinIDFTFn_length, hrl]
    have hidft_el : ∀ z ∈ idftOut, (fxComplexEnc z).length ≤ 13 * W := fun z hz =>
      le_trans (bluesteinIDFTFn_elem_bitLen_le B B3 s ω row W hB3W (by rwa [hrl]) z hz) (by omega)
    have hidft_l : (listBitEnc fxComplexEnc idftOut).length ≤ 28 * (J * W) := by
      have h1 := listBitEnc_length_le_uniform fxComplexEnc (13 * W) idftOut hidft_el; rw [hidft_len] at h1
      calc _ ≤ J * (28 * W) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 28 * (J * W) := by ring
    have hres_el : ∀ x ∈ stage3RowFn s3ctx row, (natEnc x).length ≤ 14 * W := by
      intro x hx; dsimp only [stage3RowFn] at hx
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      exact le_trans (fxRoundNat_enc_le B z) (by have := hidft_el z hz; omega)
    have hres_len : (stage3RowFn s3ctx row).length = J := by
      dsimp only [stage3RowFn]; rw [List.length_map, hidft_len]
    have hres_l : (listBitEnc natEnc (stage3RowFn s3ctx row)).length ≤ 30 * (J * W) := by
      have h1 := listBitEnc_length_le_uniform natEnc (14 * W) (stage3RowFn s3ctx row) hres_el
      rw [hres_len] at h1
      calc _ ≤ J * (30 * W) := le_trans h1 (Nat.mul_le_mul_left J (by omega))
        _ = 30 * (J * W) := by ring
    have hidft_b := tmBluesteinIDFT_bounds M B B3 s ω row W hBW hB3W_sum hsW hB3W hω hrel (by rwa [hrl])
    rw [hrl] at hidft_b
    set rowBT := Tp + J * (T2 + W) * L_QJ
    have hJW_rBT : J * W ≤ rowBT := by
      have h1 : J * W ≤ J * (T2 + W) * L_QJ := by
        calc J * W ≤ J * (T2 + W) := Nat.mul_le_mul_left J (Nat.le_add_left _ _)
          _ ≤ J * (T2 + W) * L_QJ := Nat.le_mul_of_pos_right _ (by dsimp only [L_QJ]; omega)
      omega
    have hJT2_rBT : J * T2 ≤ rowBT := by
      have h1 : J * T2 ≤ J * (T2 + W) * L_QJ := by
        calc J * T2 ≤ J * (T2 + W) := Nat.mul_le_mul_left J (Nat.le_add_right _ _)
          _ ≤ J * (T2 + W) * L_QJ := Nat.le_mul_of_pos_right _ (by dsimp only [L_QJ]; omega)
      omega
    have hW_rBT : W ≤ rowBT := le_trans (Nat.le_mul_of_pos_left W hJ1) hJW_rBT
    have h1_rBT : rowBT ≤ Cbase * rowBT := Nat.le_mul_of_pos_left _ hCbase_pos
    have hidft_t : (tmBluesteinIDFT M).timeOf (B, (B3, (s, (ω, row)))) ≤ 10 ^ 18 * rowBT := by
      have h1 : J * (10 ^ 12 * T2 + 2 * 10 ^ 17 * W + 2 * 10 ^ 17) ≤ 5 * 10 ^ 17 * rowBT := by
        have ha : J * (10 ^ 12 * T2 + 2 * 10 ^ 17 * W + 2 * 10 ^ 17) =
            10 ^ 12 * (J * T2) + 2 * 10 ^ 17 * (J * W) + 2 * 10 ^ 17 * J := by ring
        have hb : J ≤ J * W := Nat.le_mul_of_pos_right J hW_pos
        linarith only [ha, hb, hJT2_rBT, hJW_rBT]
      have h2 : 2 ^ 34 * Tp ≤ 2 ^ 34 * rowBT := Nat.mul_le_mul_left _ (by dsimp only [rowBT]; omega)
      have hb1 : (tmBluesteinIDFT M).timeOf (B, (B3, (s, (ω, row)))) ≤
          2 ^ 34 * Tp + J * (10 ^ 12 * T2 + 2 * 10 ^ 17 * W + 2 * 10 ^ 17) + 10 ^ 16 * W + 10 ^ 16 := hidft_b.1
      have h1r : 1 ≤ rowBT := by linarith only [hW_rBT, hW_pos]
      linarith only [hb1, h1, h2, hW_rBT, h1r]
    have hidft_s : (tmBluesteinIDFT M).spaceOf (B, (B3, (s, (ω, row)))) ≤ 5 * 10 ^ 9 * BS := by
      have h1 : J * (2 * 10 ^ 9 * W + 2 * 10 ^ 9) ≤ 4 * 10 ^ 9 * (J * W) := by
        have ha : J * (2 * 10 ^ 9 * W + 2 * 10 ^ 9) = 2 * 10 ^ 9 * (J * W) + 2 * 10 ^ 9 * J := by ring
        have hb : J ≤ J * W := Nat.le_mul_of_pos_right J hW_pos
        linarith only [ha, hb]
      have h2 : J * W ≤ BS := le_trans hJW_QJW hQJW_BS
      have h3 : W ≤ BS := le_trans hW_QJW hQJW_BS
      have hb2 : (tmBluesteinIDFT M).spaceOf (B, (B3, (s, (ω, row)))) ≤
          160 * Tp * maxPushCount M.tm + 72 * T2 * maxPushCount M.tm +
            J * (2 * 10 ^ 9 * W + 2 * 10 ^ 9) + 2 * 10 ^ 8 * W + 2 * 10 ^ 8 := hidft_b.2
      have h160 : 160 * Tp * maxPushCount M.tm = 160 * Sp := by dsimp only [Sp]; ring
      have h72 : 72 * T2 * maxPushCount M.tm = 72 * S2 := by dsimp only [S2]; ring
      have hSp_BS : Sp ≤ BS := by dsimp only [BS]; omega
      have hS2_BS : S2 ≤ BS := by dsimp only [BS]; omega
      have h1BS : 1 ≤ BS := by linarith only [h3, hW_pos]
      linarith only [hb2, h160, h72, h1, h2, h3, hSp_BS, hS2_BS, h1BS]
    -- Bound the rounding `tmListScanMap` over `idftOut` (length `J`)!
    have hrnd_step : ∀ z ∈ idftOut,
        tmStage3RoundStep.timeOf (B, z) ≤ 1000 * (Crnd + 1) * W ∧
        tmStage3RoundStep.spaceOf (B, z) ≤ 1000 * (Crnd + 1) * W ∧
        (natEnc (fxRoundNat B z)).length ≤ 14 * W := by
      intro z hz
      have hzl := hidft_el z hz
      have hrb := hCrnd (B, z) trivial; dsimp only at hrb
      have hpair_l : (pairBitEnc natEnc fxComplexEnc (B, z)).length ≤ 16 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have ⟨hF_t, hF_s⟩ := tm_fst_ts natEnc fxComplexEnc (B, z) hB_l hzl
      have hr_t : tmFxRoundNat.timeOf (B, z) ≤ 20 * (Crnd * W) := by
        calc _ ≤ Crnd * (20 * W) := le_trans hrb.1 (Nat.mul_le_mul_left Crnd (by omega))
          _ = 20 * (Crnd * W) := by ring
      have hr_s : tmFxRoundNat.spaceOf (B, z) ≤ 20 * (Crnd * W) := by
        calc _ ≤ Crnd * (20 * W) := le_trans hrb.2.1 (Nat.mul_le_mul_left Crnd (by omega))
          _ = 20 * (Crnd * W) := by ring
      have hro : (natEnc (fxRoundNat B z)).length ≤ 14 * W := le_trans (fxRoundNat_enc_le B z) (by omega)
      have ⟨hP_t, hP_s, _⟩ := tm_pair_ts (TM2Spec.fst natEnc fxComplexEnc) tmFxRoundNat (B, z) hF_t hF_s hr_t hr_s hpair_l hB_l hro
      have hd : 1000 * (Crnd + 1) * W = 1000 * (Crnd * W) + 1000 * W := by ring
      exact ⟨by unfold tmStage3RoundStep; omega, by unfold tmStage3RoundStep; omega, hro⟩
    have hrnd_scan := tmListScanMap_constState_bounds natEnc fxComplexEnc natEnc
      (fun B z => fxRoundNat B z) tmStage3RoundStep B idftOut
      (fun _ => 1000 * (Crnd + 1) * W) (fun _ => 14 * W) (1000 * (Crnd + 1) * W)
      (fun z hz => (hrnd_step z hz).1) (fun z hz => (hrnd_step z hz).2.1) (fun z hz => (hrnd_step z hz).2.2)
    have hsumT : (idftOut.map fun _ => 1000 * (Crnd + 1) * W).sum = 1000 * ((Crnd + 1) * (J * W)) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hidft_len]; ring
    have hsumO : (idftOut.map fun _ => 14 * W).sum = 14 * (J * W) := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, hidft_len]; ring
    have hCrnd_le : Crnd + 1 ≤ Cbase := by dsimp only [Cbase]; omega
    have hCrnd_JW : (Crnd + 1) * (J * W) ≤ Cbase * rowBT := Nat.mul_le_mul hCrnd_le hJW_rBT
    have hCrnd_W_BS : (Crnd + 1) * W ≤ Cbase * BS := Nat.mul_le_mul hCrnd_le (le_trans hW_QJW hQJW_BS)
    have hrnd_t : (tmListScanMap natEnc fxComplexEnc natEnc (fun p => (p.1, fxRoundNat p.1 p.2)) tmStage3RoundStep).timeOf (B, idftOut) ≤
        5000 * (Cbase * rowBT) := by
      have h0 := hrnd_scan.1; rw [hsumT, hsumO, hidft_len] at h0
      have h24 : 24 * (J + 1) * ((natEnc B).length + 3) ≤ 100 * (J * W) := by
        calc _ ≤ 24 * (2 * J) * (2 * W) := Nat.mul_le_mul (Nat.mul_le_mul_left 24 (by omega)) (by omega)
          _ = 96 * (J * W) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      have hJ_JW : J ≤ J * W := Nat.le_mul_of_pos_right J hW_pos
      have h1r : 1 ≤ rowBT := by linarith only [hW_rBT, hW_pos]
      linarith only [h0, h24, hidft_l, hCrnd_JW, hJW_rBT, hW_rBT, hJ_JW, h1_rBT, h1r]
    have hrnd_s : (tmListScanMap natEnc fxComplexEnc natEnc (fun p => (p.1, fxRoundNat p.1 p.2)) tmStage3RoundStep).spaceOf (B, idftOut) ≤
        5000 * (Cbase * BS) := by
      have h0 := hrnd_scan.2.1; rw [hsumO, hidft_len] at h0
      have h1 : J * W ≤ BS := le_trans hJW_QJW hQJW_BS
      have h2 : W ≤ BS := le_trans hW_QJW hQJW_BS
      have h3 : 1000 * (Crnd + 1) * W = 1000 * ((Crnd + 1) * W) := by ring
      have hJ_JW : J ≤ J * W := Nat.le_mul_of_pos_right J hW_pos
      have h1BS : 1 ≤ BS := by linarith only [h2, hW_pos]
      linarith only [h0, h1, h2, h3, hidft_l, hB_l, hCrnd_W_BS, hJ_JW, h1_BS, h1BS]
    -- Chain `tmStage3RowStep M`!
    have hpin_l : (pairBitEnc stage3CtxEnc (listBitEnc fxComplexEnc) (s3ctx, row)).length ≤ 25 * (J * W) := by
      rw [pairBitEnc_length]; dsimp only; have : W ≤ J * W := Nat.le_mul_of_pos_left W hJ1; omega
    have hBB3_l : (nat2Enc (B, B3)).length ≤ 4 * W := by dsimp only [nat2Enc]; rw [pairBitEnc_length]; dsimp only; omega
    have hSOm_l : (pairBitEnc natEnc fxComplexEnc (s, ω)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
    let mCtx := TM2Spec.fst stage3CtxEnc (listBitEnc fxComplexEnc)
    let mRow := TM2Spec.snd stage3CtxEnc (listBitEnc fxComplexEnc)
    let mBB3 := TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc fxComplexEnc))
    let mSOm := TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc fxComplexEnc))
    let mB := TM2Spec.comp mBB3 (TM2Spec.fst natEnc natEnc)
    let mB3 := TM2Spec.comp mBB3 (TM2Spec.snd natEnc natEnc)
    let mS := TM2Spec.comp mSOm (TM2Spec.fst natEnc fxComplexEnc)
    let mOm := TM2Spec.comp mSOm (TM2Spec.snd natEnc fxComplexEnc)
    let mIDFT := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.pair mB3 (TM2Spec.pair mS (TM2Spec.pair mOm mRow))))
      (tmBluesteinIDFT M)
    let mRound := TM2Spec.comp (TM2Spec.pair mB mIDFT)
      (tmListScanMap natEnc fxComplexEnc natEnc (fun p => (p.1, fxRoundNat p.1 p.2)) tmStage3RoundStep)
    have hJW_BS' : J * W ≤ BS := le_trans hJW_QJW hQJW_BS
    have hW_BS' : W ≤ BS := le_trans hW_QJW hQJW_BS
    have h1_JW : 1 ≤ J * W := Nat.mul_pos hJ1 hW_pos
    have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts _ _ (s3ctx, row) hs3ctx_l hrow_l
    have ⟨hRow_t, hRow_s⟩ := tm_snd_ts _ _ (s3ctx, row) hs3ctx_l hrow_l
    have ⟨hBB3f_t, hBB3f_s⟩ := tm_fst_ts _ _ s3ctx hBB3_l hSOm_l
    have ⟨hBB3_t0, hBB3_s0⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) (s3ctx, row) hCtx_t hCtx_s hBB3f_t hBB3f_s hpin_l hs3ctx_l hBB3_l
    have hBB3_t : mBB3.timeOf (s3ctx, row) ≤ 500 * (J * W) := by linarith only [hBB3_t0, hW_pos, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hBB3_s : mBB3.spaceOf (s3ctx, row) ≤ 200 * (J * W) := by linarith only [hBB3_s0, hW_pos, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hSOmf_t, hSOmf_s⟩ := tm_snd_ts _ _ s3ctx hBB3_l hSOm_l
    have ⟨hSOm_t0, hSOm_s0⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) (s3ctx, row) hCtx_t hCtx_s hSOmf_t hSOmf_s hpin_l hs3ctx_l hSOm_l
    have hSOm_t : mSOm.timeOf (s3ctx, row) ≤ 500 * (J * W) := by linarith only [hSOm_t0, hW_pos, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hSOm_s : mSOm.spaceOf (s3ctx, row) ≤ 200 * (J * W) := by linarith only [hSOm_s0, hW_pos, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hBf_t, hBf_s⟩ := tm_fst_ts natEnc natEnc (B, B3) hB_l hB3_l
    have ⟨hB_t0, hB_s0⟩ := tm_comp_ts mBB3 (TM2Spec.fst _ _) (s3ctx, row) hBB3_t hBB3_s hBf_t hBf_s hpin_l hBB3_l hB_l
    have hB_t : mB.timeOf (s3ctx, row) ≤ 1500 * (J * W) := by linarith only [hB_t0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hB_s : mB.spaceOf (s3ctx, row) ≤ 400 * (J * W) := by linarith only [hB_s0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hB3f_t, hB3f_s⟩ := tm_snd_ts natEnc natEnc (B, B3) hB_l hB3_l
    have ⟨hB3_t0, hB3_s0⟩ := tm_comp_ts mBB3 (TM2Spec.snd _ _) (s3ctx, row) hBB3_t hBB3_s hB3f_t hB3f_s hpin_l hBB3_l hB3_l
    have hB3_t : mB3.timeOf (s3ctx, row) ≤ 1500 * (J * W) := by linarith only [hB3_t0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hB3_s : mB3.spaceOf (s3ctx, row) ≤ 400 * (J * W) := by linarith only [hB3_s0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hSf_t, hSf_s⟩ := tm_fst_ts natEnc fxComplexEnc (s, ω) hs_l hω
    have ⟨hS_t0, hS_s0⟩ := tm_comp_ts mSOm (TM2Spec.fst _ _) (s3ctx, row) hSOm_t hSOm_s hSf_t hSf_s hpin_l hSOm_l hs_l
    have hS_t : mS.timeOf (s3ctx, row) ≤ 1500 * (J * W) := by linarith only [hS_t0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hS_s : mS.spaceOf (s3ctx, row) ≤ 400 * (J * W) := by linarith only [hS_s0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hOmf_t, hOmf_s⟩ := tm_snd_ts natEnc fxComplexEnc (s, ω) hs_l hω
    have ⟨hOm_t0, hOm_s0⟩ := tm_comp_ts mSOm (TM2Spec.snd _ _) (s3ctx, row) hSOm_t hSOm_s hOmf_t hOmf_s hpin_l hSOm_l hω
    have hOm_t : mOm.timeOf (s3ctx, row) ≤ 1500 * (J * W) := by linarith only [hOm_t0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hOm_s : mOm.spaceOf (s3ctx, row) ≤ 400 * (J * W) := by linarith only [hOm_s0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hP1_t, hP1_s, hP1_o⟩ := tm_pair_ts mOm mRow (s3ctx, row) hOm_t hOm_s hRow_t hRow_s hpin_l hω hrow_l
    have ⟨hP2_t, hP2_s, hP2_o⟩ := tm_pair_ts mS _ (s3ctx, row) hS_t hS_s hP1_t hP1_s hpin_l hs_l hP1_o
    have ⟨hP3_t, hP3_s, hP3_o⟩ := tm_pair_ts mB3 _ (s3ctx, row) hB3_t hB3_s hP2_t hP2_s hpin_l hB3_l hP2_o
    have ⟨hP4_t0, hP4_s0, hP4_o⟩ := tm_pair_ts mB _ (s3ctx, row) hB_t hB_s hP3_t hP3_s hpin_l hB_l hP3_o
    have hP4_t : (TM2Spec.pair mB (TM2Spec.pair mB3 (TM2Spec.pair mS (TM2Spec.pair mOm mRow)))).timeOf (s3ctx, row) ≤ 50000 * (J * W) := by
      linarith only [hP4_t0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hP4_s : (TM2Spec.pair mB (TM2Spec.pair mB3 (TM2Spec.pair mS (TM2Spec.pair mOm mRow)))).spaceOf (s3ctx, row) ≤ 5000 * (J * W) := by
      linarith only [hP4_s0, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hID_t0, hID_s0⟩ := tm_comp_ts _ (tmBluesteinIDFT M) (s3ctx, row) hP4_t hP4_s hidft_t hidft_s hpin_l hP4_o hidft_l
    have hID_t : mIDFT.timeOf (s3ctx, row) ≤ 3 * 10 ^ 18 * (Cbase * rowBT) := by
      linarith only [hID_t0, hJW_rBT, h1_rBT, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hID_s : mIDFT.spaceOf (s3ctx, row) ≤ 6 * 10 ^ 9 * (Cbase * BS) := by
      linarith only [hID_s0, hJW_BS', h1_BS, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hBI_t, hBI_s, hBI_o⟩ := tm_pair_ts mB mIDFT (s3ctx, row) hB_t hB_s hID_t hID_s hpin_l hB_l hidft_l
    have hrnd_out_l : (listBitEnc natEnc (listScanMap (fun p : ℕ × FxComplex => (p.1, fxRoundNat p.1 p.2)) B idftOut)).length ≤ 30 * (J * W) := by
      rw [listScanMap_constState_eq (g := fun B z => fxRoundNat B z)]; exact hres_l
    have ⟨hRd_t0, hRd_s0⟩ := tm_comp_ts (TM2Spec.pair mB mIDFT) _ (s3ctx, row) hBI_t hBI_s hrnd_t hrnd_s hpin_l hBI_o hrnd_out_l
    have hRd_t : mRound.timeOf (s3ctx, row) ≤ 2 * 10 ^ 19 * (Cbase * rowBT) := by
      linarith only [hRd_t0, hJW_rBT, h1_rBT, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have hRd_s : mRound.spaceOf (s3ctx, row) ≤ 7 * 10 ^ 9 * (Cbase * BS) := by
      linarith only [hRd_s0, hJW_BS', h1_BS, h1_JW, show W ≤ J * W from Nat.le_mul_of_pos_left W hJ1]
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRound (s3ctx, row) hCtx_t hCtx_s hRd_t hRd_s hpin_l hs3ctx_l hrnd_out_l
    refine ⟨?_, ?_, hres_len, hres_el, hres_l⟩
    · have ht : (tmStage3RowStep M).timeOf (s3ctx, row) = (TM2Spec.pair mCtx mRound).timeOf (s3ctx, row) := rfl
      rw [ht]; linarith only [hAll_t, hJW_rBT, hW_rBT, h1_rBT, h1_JW]
    · have hs : (tmStage3RowStep M).spaceOf (s3ctx, row) = (TM2Spec.pair mCtx mRound).spaceOf (s3ctx, row) := rfl
      rw [hs]; linarith only [hAll_s, hJW_BS', hW_BS', h1_BS, h1_JW]
  -- Step C: Apply `tmListScanMap_constState_bounds` over `rows` (length `2 * Q`) + bound prefix/suffix!
  have hscan := tmListScanMap_constState_bounds stage3CtxEnc (listBitEnc fxComplexEnc) (listBitEnc natEnc)
    stage3RowFn (tmStage3RowStep M) s3ctx rows
    (fun _ => 5 * 10 ^ 19 * (Cbase * (Tp + J * (T2 + W) * L_QJ)))
    (fun _ => 30 * (J * W)) (10 ^ 10 * (Cbase * BS))
    (fun row hr => (hrow_step row hr).1) (fun row hr => (hrow_step row hr).2.1)
    (fun row hr => (hrow_step row hr).2.2.2.2)
  have hsumT : (rows.map fun _ => 5 * 10 ^ 19 * (Cbase * (Tp + J * (T2 + W) * L_QJ))).sum =
      10 ^ 20 * (Cbase * BT) := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hrows_len]; dsimp only [BT]; ring
  have hsumO : (rows.map fun _ => 30 * (J * W)).sum = 60 * (Q * J * W) := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hrows_len]; ring
  have hscan_t : (tmListScanMap stage3CtxEnc (listBitEnc fxComplexEnc) (listBitEnc natEnc)
      (fun p => (p.1, stage3RowFn p.1 p.2)) (tmStage3RowStep M)).timeOf (s3ctx, rows) ≤ 3 * 10 ^ 20 * (Cbase * BT) := by
    have h0 := hscan.1; rw [hsumT, hsumO, hrows_len] at h0
    have h24 : 24 * (2 * Q + 1) * ((stage3CtxEnc s3ctx).length + 3) ≤ 1000 * (Q * J * W) := by
      calc _ ≤ 24 * (3 * Q) * (11 * W) := Nat.mul_le_mul (Nat.mul_le_mul_left 24 (by omega)) (by omega)
        _ = 792 * (Q * W) := by ring
        _ ≤ 1000 * (Q * (J * W)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left Q (Nat.le_mul_of_pos_left W hJ1))
        _ = 1000 * (Q * J * W) := by ring
    have h2Q_QJW : 2 * Q ≤ Q * J * W := by
      calc 2 * Q = Q * 2 := by ring
        _ ≤ Q * (J * W) := Nat.mul_le_mul_left Q (by have := Nat.mul_le_mul hJ1 hW100; omega)
        _ = Q * J * W := by ring
    linarith only [h0, h24, hrows_l, h2Q_QJW, hQJW_BT, h1_BT, hQJW_pos]
  have hscan_s : (tmListScanMap stage3CtxEnc (listBitEnc fxComplexEnc) (listBitEnc natEnc)
      (fun p => (p.1, stage3RowFn p.1 p.2)) (tmStage3RowStep M)).spaceOf (s3ctx, rows) ≤ 2 * 10 ^ 10 * (Cbase * BS) := by
    have h0 := hscan.2.1; rw [hsumO, hrows_len] at h0
    have h2Q_QJW : 2 * Q ≤ Q * J * W := by
      calc 2 * Q = Q * 2 := by ring
        _ ≤ Q * (J * W) := Nat.mul_le_mul_left Q (by have := Nat.mul_le_mul hJ1 hW100; omega)
        _ = Q * J * W := by ring
    linarith only [h0, hrows_l, hs3ctx_l, h2Q_QJW, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]
  set outRows := rows.map (stage3RowFn s3ctx)
  have houtRows_l : (listBitEnc (listBitEnc natEnc) outRows).length ≤ 130 * (Q * J * W) := by
    have h0 := hscan.2.2; rw [hsumO, hrows_len] at h0
    have : 2 * Q ≤ Q * J * W := by
      calc 2 * Q ≤ Q * (2 * 1) := by ring_nf; exact le_rfl
        _ ≤ Q * (J * W) := Nat.mul_le_mul_left Q (by have := Nat.mul_le_mul hJ1 hW100; omega)
        _ = Q * J * W := by ring
    omega
  have hres_len : outRows.flatten.length = 2 * Q * J := by
    have hgen : ∀ l : List (List ℕ), (∀ r ∈ l, r.length = J) → l.flatten.length = l.length * J := fun l => by
      induction l with
      | nil => intro _; simp
      | cons hd tl ih => intro h; simp only [List.flatten_cons, List.length_append, List.length_cons]; rw [h hd List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]; ring
    rw [hgen outRows (fun r hr => by rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩; exact (hrow_step row hrow).2.2.1),
      List.length_map, hrows_len]
  have hres_el : ∀ x ∈ outRows.flatten, (natEnc x).length ≤ 14 * W := by
    intro x hx; rcases List.mem_flatten.mp hx with ⟨r, hr, hx'⟩
    rcases List.mem_map.mp hr with ⟨row, hrow, rfl⟩
    exact (hrow_step row hrow).2.2.2.1 x hx'
  have hres_l : (listBitEnc natEnc outRows.flatten).length ≤ 60 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc (14 * W) outRows.flatten hres_el
    rw [hres_len] at h1
    calc _ ≤ (2 * Q * J) * (30 * W) := le_trans h1 (Nat.mul_le_mul_left _ (by omega))
      _ = 60 * (Q * J * W) := by ring
  -- Bound `tmStage3ExtractCtx` and `tmStage3TransposeChunk M` and compose!
  have hco_l : (pairBitEnc convParamsEnc fxComplexEnc (cp, ω)).length ≤ 4 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hin_l : (stage3InEnc q).length ≤ 25 * (Q * J * W) := by
    dsimp only [stage3InEnc, q]; rw [pairBitEnc_length]; dsimp only; omega
  have hflF_b := hCflF Zmat trivial; dsimp only at hflF_b
  have hflF_t : (tmListFlatten fxComplexEnc).timeOf Zmat ≤ 15 * (Cbase * BT) := by
    calc _ ≤ CflF * (15 * BT) := le_trans hflF_b.1 (Nat.mul_le_mul_left CflF (by omega))
      _ = 15 * (CflF * BT) := by ring
      _ ≤ 15 * (Cbase * BT) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
  have hflF_s : (tmListFlatten fxComplexEnc).spaceOf Zmat ≤ 15 * (Cbase * BS) := by
    calc _ ≤ CflF * (15 * BS) := le_trans hflF_b.2.1 (Nat.mul_le_mul_left CflF (by omega))
      _ = 15 * (CflF * BS) := by ring
      _ ≤ 15 * (Cbase * BS) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
  have htr_b := hCtr ((J, 2 * Q), flat) ⟨hJ1, by dsimp only [Q] at *; omega, hflat_len⟩; dsimp only at htr_b
  have htm_J2Q : mulTimeBound M ((natEnc J).length + (natEnc (2 * Q)).length) ≤ T2 := by
    apply mulTimeBound_mono M
    have : (natEnc (2 * Q)).length ≤ W := by
      have : (natEnc (2 * Q)).length ≤ (natEnc Q).length + 1 := by
        have := natEnc_length_add_le Q Q; rw [show Q + Q = 2 * Q by omega] at this; omega
      have hQ99 : (natEnc Q).length + 1 ≤ W := by
        have : (natEnc Q).length ≤ (convParamsEnc cp).length := by
          dsimp only [convParamsEnc, nat4Enc, nat2Enc, Q, cpQ]; simp only [pairBitEnc_length]; omega
        omega
      omega
    omega
  have htr_t : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).timeOf ((J, 2 * Q), flat) ≤ 20 * (Cbase * BT) := by
    have hlog : min (Nat.log 2 J) (Nat.log 2 (2 * Q)) + 2 ≤ L_QJ := by
      have h1 : min (Nat.log 2 J) (Nat.log 2 (2 * Q)) ≤ Nat.log 2 (2 * Q) := min_le_right _ _
      have h2 : Nat.log 2 (2 * Q) ≤ Nat.log 2 (Q + 1) + 1 := by
        have hlt : 2 * Q < 2 ^ (Nat.log 2 (Q + 1) + 2) := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q + 1)
          calc 2 * Q < 2 * (Q + 1) := by omega
            _ < 2 * 2 ^ (Nat.log 2 (Q + 1) + 1) := Nat.mul_lt_mul_of_pos_left this (by decide)
            _ = 2 ^ (Nat.log 2 (Q + 1) + 2) := by ring
        have := Nat.log_lt_of_lt_pow (by omega : 2 * Q ≠ 0) hlt
        omega
      dsimp only [L_QJ]; omega
    have hmul_arg : ((listBitEnc fxComplexEnc flat).length + J * (2 * Q) + (natEnc J).length + (natEnc (2 * Q)).length + 1) *
        (min (Nat.log 2 J) (Nat.log 2 (2 * Q)) + 2) ≤ 15 * BT := by
      have h1 : (listBitEnc fxComplexEnc flat).length + J * (2 * Q) + (natEnc J).length + (natEnc (2 * Q)).length + 1 ≤ 15 * (Q * J * W) := by
        have ha : J * (2 * Q) ≤ 2 * (Q * J * W) := by
          calc J * (2 * Q) = 2 * (Q * J) := by ring
            _ ≤ 2 * (Q * J * W) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hW_pos)
        have hb : (natEnc (2 * Q)).length ≤ W + 1 := by rw [← h2q_eq]; exact h2Q_l
        omega
      have h2 : (Q * J * W) * L_QJ ≤ BT := by
        have ha : J * W * L_QJ ≤ J * (T2 + W) * L_QJ :=
          Nat.mul_le_mul_right L_QJ (Nat.mul_le_mul_left J (Nat.le_add_left _ _))
        calc Q * J * W * L_QJ = Q * (J * W * L_QJ) := by ring
          _ ≤ Q * (Tp + J * (T2 + W) * L_QJ) := Nat.mul_le_mul_left Q (le_trans ha (Nat.le_add_left _ _))
      calc _ ≤ (15 * (Q * J * W)) * L_QJ := Nat.mul_le_mul h1 hlog
        _ = 15 * ((Q * J * W) * L_QJ) := by ring
        _ ≤ 15 * BT := Nat.mul_le_mul_left 15 h2
    have hT2_BT : T2 ≤ BT := by
      have ha : T2 ≤ J * (T2 + W) * L_QJ := by
        calc T2 ≤ T2 + W := Nat.le_add_right _ _
          _ ≤ J * (T2 + W) := Nat.le_mul_of_pos_left _ hJ1
          _ ≤ J * (T2 + W) * L_QJ := Nat.le_mul_of_pos_right _ (by dsimp only [L_QJ]; omega)
      calc T2 ≤ Tp + J * (T2 + W) * L_QJ := le_trans ha (Nat.le_add_left _ _)
        _ ≤ Q * (Tp + J * (T2 + W) * L_QJ) := Nat.le_mul_of_pos_left _ hQ
    calc _ ≤ Ctr * (20 * BT) := le_trans htr_b.1 (Nat.mul_le_mul_left Ctr (by omega))
      _ = 20 * (Ctr * BT) := by ring
      _ ≤ 20 * (Cbase * BT) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
  have htr_s : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).spaceOf ((J, 2 * Q), flat) ≤ 20 * (Cbase * BS) := by
    have hS2_le : mulTimeBound M ((natEnc J).length + (natEnc (2 * Q)).length) * maxPushCount M.tm ≤ S2 :=
      Nat.mul_le_mul_right _ htm_J2Q
    have ha : J * (2 * Q) ≤ 2 * (Q * J * W) := by
      calc J * (2 * Q) = 2 * (Q * J) := by ring
        _ ≤ 2 * (Q * J * W) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hW_pos)
    have hb : (natEnc (2 * Q)).length ≤ W + 1 := by rw [← h2q_eq]; exact h2Q_l
    calc _ ≤ Ctr * (20 * BS) := le_trans htr_b.2.1 (Nat.mul_le_mul_left Ctr (by omega))
      _ = 20 * (Ctr * BS) := by ring
      _ ≤ 20 * (Cbase * BS) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
  have hchk_b := hCchk ((2 * Q, J), trans) htrans_len; dsimp only at hchk_b
  have h2Q_log : (natEnc (2 * Q)).length + 1 ≤ L_QJ := by
    rw [natEnc_length]
    have h1 : (2 * Q).size ≤ Nat.log 2 (Q + 1) + 2 := Nat.size_le.mpr (by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q + 1)
      calc 2 * Q < 2 * (Q + 1) := by omega
        _ < 2 * 2 ^ (Nat.log 2 (Q + 1) + 1) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
        _ = 2 ^ (Nat.log 2 (Q + 1) + 2) := by ring)
    dsimp only [L_QJ]; omega
  have htm_2QJ : mulTimeBound M ((natEnc (2 * Q)).length + (natEnc J).length) ≤ T2 := by
    rw [add_comm]; exact htm_J2Q
  have hchk_t : (tmListChunkFast fxComplexEnc M).timeOf ((2 * Q, J), trans) ≤ 25 * (Cbase * BT) := by
    have h1 : (listBitEnc fxComplexEnc trans).length +
        (2 * Q + 1) * ((natEnc (2 * Q)).length + (natEnc J).length + 1 +
          mulTimeBound M ((natEnc (2 * Q)).length + (natEnc J).length)) ≤
        20 * (Q * (J * W)) + 3 * (Q * T2) := by
      have ha : (2 * Q + 1) * ((natEnc (2 * Q)).length + (natEnc J).length + 1) ≤ 10 * (Q * (J * W)) := by
        have hlen2 : (natEnc (2 * Q)).length ≤ W + 1 := by rw [← h2q_eq]; exact h2Q_l
        calc _ ≤ (3 * Q) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
          _ = 9 * (Q * W) := by ring
          _ ≤ 10 * (Q * (J * W)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left Q (Nat.le_mul_of_pos_left W hJ1))
      have hb : (2 * Q + 1) * mulTimeBound M ((natEnc (2 * Q)).length + (natEnc J).length) ≤ 3 * (Q * T2) := by
        calc _ ≤ (3 * Q) * T2 := Nat.mul_le_mul (by omega) htm_2QJ
          _ = 3 * (Q * T2) := by ring
      have hc : (2 * Q + 1) * ((natEnc (2 * Q)).length + (natEnc J).length + 1 +
            mulTimeBound M ((natEnc (2 * Q)).length + (natEnc J).length)) =
          (2 * Q + 1) * ((natEnc (2 * Q)).length + (natEnc J).length + 1) +
          (2 * Q + 1) * mulTimeBound M ((natEnc (2 * Q)).length + (natEnc J).length) := by ring
      have hd : Q * (J * W) = Q * J * W := by ring
      omega
    have h2 : L_QJ * (20 * (Q * (J * W)) + 3 * (Q * T2)) ≤ 25 * BT := by
      have ha : L_QJ * (20 * (Q * (J * W)) + 3 * (Q * T2)) =
          20 * (Q * (J * W * L_QJ)) + 3 * (Q * (T2 * L_QJ)) := by ring
      have hb : Q * (J * W * L_QJ) ≤ Q * (J * (T2 + W) * L_QJ) :=
        Nat.mul_le_mul_left Q (Nat.mul_le_mul_right L_QJ (Nat.mul_le_mul_left J (Nat.le_add_left _ _)))
      have hc : Q * (T2 * L_QJ) ≤ Q * (J * (T2 + W) * L_QJ) :=
        Nat.mul_le_mul_left Q (Nat.mul_le_mul_right L_QJ (le_trans (Nat.le_add_right T2 W) (Nat.le_mul_of_pos_left _ hJ1)))
      have hd : Q * (J * (T2 + W) * L_QJ) ≤ BT := Nat.mul_le_mul_left Q (Nat.le_add_left _ _)
      omega
    exact le_trans hchk_b.1 (by
      have := Nat.mul_le_mul h2Q_log h1
      calc Cchk * _ ≤ Cchk * (25 * BT) := Nat.mul_le_mul_left Cchk (le_trans this h2)
        _ = 25 * (Cchk * BT) := by ring
        _ ≤ 25 * (Cbase * BT) := Nat.mul_le_mul_left 25 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega)))
  have hchk_s : (tmListChunkFast fxComplexEnc M).spaceOf ((2 * Q, J), trans) ≤ 25 * (Cbase * BS) := by
    have ha : (2 * Q + 1) * ((natEnc (2 * Q)).length + (natEnc J).length + 1) ≤ 9 * (Q * J * W) := by
      have hlen2 : (natEnc (2 * Q)).length ≤ W + 1 := by rw [← h2q_eq]; exact h2Q_l
      calc _ ≤ (3 * Q) * (3 * W) := Nat.mul_le_mul (by omega) (by omega)
        _ = 9 * (Q * W) := by ring
        _ ≤ 9 * (Q * (J * W)) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left Q (Nat.le_mul_of_pos_left W hJ1))
        _ = 9 * (Q * J * W) := by ring
    have hS2_le : mulTimeBound M ((natEnc (2 * Q)).length + (natEnc J).length) * maxPushCount M.tm ≤ S2 :=
      Nat.mul_le_mul_right _ htm_2QJ
    calc _ ≤ Cchk * (25 * BS) := le_trans hchk_b.2.1 (Nat.mul_le_mul_left Cchk (by omega))
      _ = 25 * (Cchk * BS) := by ring
      _ ≤ 25 * (Cbase * BS) := Nat.mul_le_mul_left 25 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
  have hflN_b := hCflN outRows trivial; dsimp only at hflN_b
  have hflN_t : (tmListFlatten natEnc).timeOf outRows ≤ 140 * (Cbase * BT) := by
    calc _ ≤ CflN * (140 * BT) := le_trans hflN_b.1 (Nat.mul_le_mul_left CflN (by omega))
      _ = 140 * (CflN * BT) := by ring
      _ ≤ 140 * (Cbase * BT) := Nat.mul_le_mul_left 140 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
  have hflN_s : (tmListFlatten natEnc).spaceOf outRows ≤ 140 * (Cbase * BS) := by
    calc _ ≤ CflN * (140 * BS) := le_trans hflN_b.2.1 (Nat.mul_le_mul_left CflN (by omega))
      _ = 140 * (CflN * BS) := by ring
      _ ≤ 140 * (Cbase * BS) := Nat.mul_le_mul_left 140 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
  -- Bound `tmStage3ExtractCtx` and `tmStage3TransposeChunk M` cleanly (after all `omega`s)!
  have hCtx_b : tmStage3ExtractCtx.timeOf q ≤ 10 ^ 5 * (Cbase * BT) ∧ tmStage3ExtractCtx.spaceOf q ≤ 10 ^ 4 * (Cbase * BS) := by
    let mCO := TM2Spec.fst (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))
    let mCp := TM2Spec.comp mCO (TM2Spec.fst convParamsEnc fxComplexEnc)
    let mOm := TM2Spec.comp mCO (TM2Spec.snd convParamsEnc fxComplexEnc)
    have ⟨hCO_t, hCO_s⟩ := tm_fst_ts _ _ q hco_l hZmat_l
    have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc fxComplexEnc (cp, ω) hcp_l hω
    have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mCO (TM2Spec.fst _ _) q hCO_t hCO_s hCpf_t hCpf_s hin_l hco_l hcp_l
    have hCp_t : mCp.timeOf q ≤ 2000 * (Q * J * W) := by linarith only [hCp_t0, hW_QJW, hQJW_pos]
    have hCp_s : mCp.spaceOf q ≤ 1000 * (Q * J * W) := by linarith only [hCp_s0, hW_QJW, hQJW_pos]
    have ⟨hOmf_t, hOmf_s⟩ := tm_snd_ts convParamsEnc fxComplexEnc (cp, ω) hcp_l hω
    have ⟨hOm_t0, hOm_s0⟩ := tm_comp_ts mCO (TM2Spec.snd _ _) q hCO_t hCO_s hOmf_t hOmf_s hin_l hco_l hω
    have hOm_t : mOm.timeOf q ≤ 2000 * (Q * J * W) := by linarith only [hOm_t0, hW_QJW, hQJW_pos]
    have hOm_s : mOm.spaceOf q ≤ 1000 * (Q * J * W) := by linarith only [hOm_s0, hW_QJW, hQJW_pos]
    have hB_cp := hCb cp trivial; dsimp only at hB_cp
    have hB3_cp := hCb3 cp trivial; dsimp only at hB3_cp
    have hS_cp := hCs cp trivial; dsimp only at hS_cp
    have hBf_t : tmCpB.timeOf cp ≤ 2 * (Cbase * BT) := by
      calc tmCpB.timeOf cp ≤ Cb * (2 * BT) := le_trans hB_cp.1 (Nat.mul_le_mul_left Cb (by linarith only [hcp_l, hW_QJW, hQJW_BT, hW_pos]))
        _ = 2 * (Cb * BT) := by ring
        _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
    have hBf_s : tmCpB.spaceOf cp ≤ 2 * (Cbase * BS) := by
      calc tmCpB.spaceOf cp ≤ Cb * (2 * BS) := le_trans hB_cp.2.1 (Nat.mul_le_mul_left Cb (by linarith only [hcp_l, hW_QJW, hQJW_BS, hW_pos]))
        _ = 2 * (Cb * BS) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
    have hB3f_t : tmCpB3.timeOf cp ≤ 2 * (Cbase * BT) := by
      calc tmCpB3.timeOf cp ≤ Cb3 * (2 * BT) := le_trans hB3_cp.1 (Nat.mul_le_mul_left Cb3 (by linarith only [hcp_l, hW_QJW, hQJW_BT, hW_pos]))
        _ = 2 * (Cb3 * BT) := by ring
        _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
    have hB3f_s : tmCpB3.spaceOf cp ≤ 2 * (Cbase * BS) := by
      calc tmCpB3.spaceOf cp ≤ Cb3 * (2 * BS) := le_trans hB3_cp.2.1 (Nat.mul_le_mul_left Cb3 (by linarith only [hcp_l, hW_QJW, hQJW_BS, hW_pos]))
        _ = 2 * (Cb3 * BS) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
    have hSf_t : tmCpS.timeOf cp ≤ 2 * (Cbase * BT) := by
      calc tmCpS.timeOf cp ≤ Cs * (2 * BT) := le_trans hS_cp.1 (Nat.mul_le_mul_left Cs (by linarith only [hcp_l, hW_QJW, hQJW_BT, hW_pos]))
        _ = 2 * (Cs * BT) := by ring
        _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
    have hSf_s : tmCpS.spaceOf cp ≤ 2 * (Cbase * BS) := by
      calc tmCpS.spaceOf cp ≤ Cs * (2 * BS) := le_trans hS_cp.2.1 (Nat.mul_le_mul_left Cs (by linarith only [hcp_l, hW_QJW, hQJW_BS, hW_pos]))
        _ = 2 * (Cs * BS) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
    have ⟨hB_t, hB_s⟩ := tm_comp_ts mCp tmCpB q hCp_t hCp_s hBf_t hBf_s hin_l hcp_l hB_l
    have ⟨hB3_t, hB3_s⟩ := tm_comp_ts mCp tmCpB3 q hCp_t hCp_s hB3f_t hB3f_s hin_l hcp_l hB3_l
    have ⟨hS_t, hS_s⟩ := tm_comp_ts mCp tmCpS q hCp_t hCp_s hSf_t hSf_s hin_l hcp_l hs_l
    have ⟨hBB3_t, hBB3_s, hBB3_o⟩ := tm_pair_ts _ _ q hB_t hB_s hB3_t hB3_s hin_l hB_l hB3_l
    have ⟨hSOm_t, hSOm_s, hSOm_o⟩ := tm_pair_ts _ mOm q hS_t hS_s hOm_t hOm_s hin_l hs_l hω
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts _ _ q hBB3_t hBB3_s hSOm_t hSOm_s hin_l hBB3_o hSOm_o
    exact ⟨by change (TM2Spec.pair _ _).timeOf q ≤ _; linarith only [hAll_t, hW_QJW, hQJW_BT, h1_BT, hQJW_pos],
           by change (TM2Spec.pair _ _).spaceOf q ≤ _; linarith only [hAll_s, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]⟩
  have hTC_b : (tmStage3TransposeChunk M).timeOf q ≤ 4 * 10 ^ 6 * (Cbase * BT) ∧
      (tmStage3TransposeChunk M).spaceOf q ≤ 10 ^ 5 * (Cbase * BS) := by
    let mCO := TM2Spec.fst (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))
    let mCp := TM2Spec.comp mCO (TM2Spec.fst convParamsEnc fxComplexEnc)
    let mZ := TM2Spec.snd (pairBitEnc convParamsEnc fxComplexEnc) (listBitEnc (listBitEnc fxComplexEnc))
    let mQ := TM2Spec.comp mCp tmCpQ
    let m2Q := TM2Spec.comp (TM2Spec.pair mQ mQ) tmNatAdd
    let mJ := TM2Spec.comp mCp tmCpJ
    let mFlat := TM2Spec.comp mZ (tmListFlatten fxComplexEnc)
    let mTrans := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mJ m2Q) mFlat)
      (tmFloydTransposeTyped fxComplexEnc (0, 0) M)
    have ⟨hCO_t, hCO_s⟩ := tm_fst_ts _ _ q hco_l hZmat_l
    have ⟨hZ_t, hZ_s⟩ := tm_snd_ts _ _ q hco_l hZmat_l
    have ⟨hCpf_t, hCpf_s⟩ := tm_fst_ts convParamsEnc fxComplexEnc (cp, ω) hcp_l hω
    have ⟨hCp_t0, hCp_s0⟩ := tm_comp_ts mCO (TM2Spec.fst _ _) q hCO_t hCO_s hCpf_t hCpf_s hin_l hco_l hcp_l
    have hCp_t : mCp.timeOf q ≤ 2000 * (Q * J * W) := by linarith only [hCp_t0, hW_QJW, hQJW_pos]
    have hCp_s : mCp.spaceOf q ≤ 1000 * (Q * J * W) := by linarith only [hCp_s0, hW_QJW, hQJW_pos]
    have hQ_cp := hCq cp trivial; dsimp only at hQ_cp
    have hJ_cp := hCj cp trivial; dsimp only at hJ_cp
    have hQf_t : tmCpQ.timeOf cp ≤ 2 * (Cbase * BT) := by
      calc tmCpQ.timeOf cp ≤ Cq * (2 * BT) := le_trans hQ_cp.1 (Nat.mul_le_mul_left Cq (by linarith only [hcp_l, hW_QJW, hQJW_BT, hW_pos]))
        _ = 2 * (Cq * BT) := by ring
        _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
    have hQf_s : tmCpQ.spaceOf cp ≤ 2 * (Cbase * BS) := by
      calc tmCpQ.spaceOf cp ≤ Cq * (2 * BS) := le_trans hQ_cp.2.1 (Nat.mul_le_mul_left Cq (by linarith only [hcp_l, hW_QJW, hQJW_BS, hW_pos]))
        _ = 2 * (Cq * BS) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
    have hJf_t : tmCpJ.timeOf cp ≤ 2 * (Cbase * BT) := by
      calc tmCpJ.timeOf cp ≤ Cj * (2 * BT) := le_trans hJ_cp.1 (Nat.mul_le_mul_left Cj (by linarith only [hW, hW_QJW, hQJW_BT, hW_pos]))
        _ = 2 * (Cj * BT) := by ring
        _ ≤ 2 * (Cbase * BT) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BT (by dsimp only [Cbase]; omega))
    have hJf_s : tmCpJ.spaceOf cp ≤ 2 * (Cbase * BS) := by
      calc tmCpJ.spaceOf cp ≤ Cj * (2 * BS) := le_trans hJ_cp.2.1 (Nat.mul_le_mul_left Cj (by linarith only [hW, hW_QJW, hQJW_BS, hW_pos]))
        _ = 2 * (Cj * BS) := by ring
        _ ≤ 2 * (Cbase * BS) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right BS (by dsimp only [Cbase]; omega))
    have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts mCp tmCpQ q hCp_t hCp_s hQf_t hQf_s hin_l hcp_l hQ_l
    have hQ_t : mQ.timeOf q ≤ 5000 * (Cbase * BT) := by linarith only [hQ_t0, hW_QJW, hQJW_BT, h1_BT, hQJW_pos]
    have hQ_s : mQ.spaceOf q ≤ 2000 * (Cbase * BS) := by linarith only [hQ_s0, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]
    have ⟨hJ_t0, hJ_s0⟩ := tm_comp_ts mCp tmCpJ q hCp_t hCp_s hJf_t hJf_s hin_l hcp_l hJ_l
    have hJ_t : mJ.timeOf q ≤ 5000 * (Cbase * BT) := by linarith only [hJ_t0, hW_QJW, hQJW_BT, h1_BT, hQJW_pos]
    have hJ_s : mJ.spaceOf q ≤ 2000 * (Cbase * BS) := by linarith only [hJ_s0, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]
    have ⟨hQQ_t, hQQ_s, hQQ_o⟩ := tm_pair_ts mQ mQ q hQ_t hQ_s hQ_t hQ_s hin_l hQ_l hQ_l
    have hadd_t : tmNatAdd.timeOf (Q, Q) ≤ 60 * W := by have h0 := tmNatAdd_timeOf_le (Q, Q); dsimp only at h0; linarith only [h0, hQ_l, hW_pos]
    have hadd_s : tmNatAdd.spaceOf (Q, Q) ≤ 60 * W := by have h0 := tmNatAdd_spaceOf_le (Q, Q); dsimp only at h0; linarith only [h0, hQ_l, hW_pos]
    have ⟨h2Q_t0, h2Q_s0⟩ := tm_comp_ts _ tmNatAdd q hQQ_t hQQ_s hadd_t hadd_s hin_l hQQ_o h2Q_l
    have h2Q_t : m2Q.timeOf q ≤ 50000 * (Cbase * BT) := by linarith only [h2Q_t0, hW_QJW, hQJW_BT, h1_BT, hQJW_pos]
    have h2Q_s : m2Q.spaceOf q ≤ 6000 * (Cbase * BS) := by linarith only [h2Q_s0, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]
    have ⟨hFl_t0, hFl_s0⟩ := tm_comp_ts mZ (tmListFlatten fxComplexEnc) q hZ_t hZ_s hflF_t hflF_s hin_l hZmat_l hflat_l
    have hFl_t : mFlat.timeOf q ≤ 2000 * (Cbase * BT) := by linarith only [hFl_t0, hW_QJW, hQJW_BT, h1_BT, hQJW_pos]
    have hFl_s : mFlat.spaceOf q ≤ 1000 * (Cbase * BS) := by linarith only [hFl_s0, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]
    have ⟨hJ2Q_t, hJ2Q_s, hJ2Q_o⟩ := tm_pair_ts mJ m2Q q hJ_t hJ_s h2Q_t h2Q_s hin_l hJ_l h2Q_l
    have ⟨hTrIn_t, hTrIn_s, hTrIn_o⟩ := tm_pair_ts _ mFlat q hJ2Q_t hJ2Q_s hFl_t hFl_s hin_l hJ2Q_o hflat_l
    have htr_t' : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).timeOf ((J, Q + Q), flat) ≤ 20 * (Cbase * BT) := by rw [h2q_eq]; exact htr_t
    have htr_s' : (tmFloydTransposeTyped fxComplexEnc (0, 0) M).spaceOf ((J, Q + Q), flat) ≤ 20 * (Cbase * BS) := by rw [h2q_eq]; exact htr_s
    have htrans_l' : (listBitEnc fxComplexEnc (matTransposeD ((0, 0) : FxComplex) J (Q + Q) flat)).length ≤ 6 * (Q * J * W) := by rw [h2q_eq]; exact htrans_l
    have ⟨hTr_t0, hTr_s0⟩ := tm_comp_ts _ (tmFloydTransposeTyped fxComplexEnc (0, 0) M) q hTrIn_t hTrIn_s htr_t' htr_s' hin_l hTrIn_o htrans_l'
    have hTr_t : mTrans.timeOf q ≤ 5 * 10 ^ 5 * (Cbase * BT) := by linarith only [hTr_t0, hW_QJW, hQJW_BT, h1_BT, hQJW_pos]
    have hTr_s : mTrans.spaceOf q ≤ 20000 * (Cbase * BS) := by linarith only [hTr_s0, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]
    have ⟨h2QJ_t, h2QJ_s, h2QJ_o⟩ := tm_pair_ts m2Q mJ q h2Q_t h2Q_s hJ_t hJ_s hin_l h2Q_l hJ_l
    have ⟨hChkIn_t, hChkIn_s, hChkIn_o⟩ := tm_pair_ts _ mTrans q h2QJ_t h2QJ_s hTr_t hTr_s hin_l h2QJ_o htrans_l'
    have hchk_t' : (tmListChunkFast fxComplexEnc M).timeOf ((Q + Q, J), matTransposeD ((0, 0) : FxComplex) J (Q + Q) flat) ≤ 25 * (Cbase * BT) := by rw [h2q_eq]; exact le_trans hchk_t (by linarith only [h1_BT])
    have hchk_s' : (tmListChunkFast fxComplexEnc M).spaceOf ((Q + Q, J), matTransposeD ((0, 0) : FxComplex) J (Q + Q) flat) ≤ 25 * (Cbase * BS) := by rw [h2q_eq]; exact hchk_s
    have hrows_l' : (listBitEnc (listBitEnc fxComplexEnc) (chunkExactFast (Q + Q) J (matTransposeD ((0, 0) : FxComplex) J (Q + Q) flat))).length ≤ 14 * (Q * J * W) := by rw [h2q_eq]; exact hrows_l
    have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListChunkFast fxComplexEnc M) q hChkIn_t hChkIn_s hchk_t' hchk_s' hin_l hChkIn_o hrows_l'
    exact ⟨by change (TM2Spec.comp _ (tmListChunkFast fxComplexEnc M)).timeOf q ≤ _; linarith only [hAll_t, hW_QJW, hQJW_BT, h1_BT, hQJW_pos],
           by change (TM2Spec.comp _ (tmListChunkFast fxComplexEnc M)).spaceOf q ≤ _; linarith only [hAll_s, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]⟩
  -- Final composition for `tmConvStage3 M`!
  have hrows_arg_eq : chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten) = rows := by
    dsimp only [rows, trans, flat]; rw [show cpQ cp = Q from rfl, show cpJ cp = J from rfl, h2q_eq]
  have hrows_l'' : (listBitEnc (listBitEnc fxComplexEnc)
      (chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten))).length ≤ 14 * (Q * J * W) := by
    rw [hrows_arg_eq]; exact hrows_l
  have ⟨hPr_t, hPr_s, hPr_o⟩ := tm_pair_ts tmStage3ExtractCtx (tmStage3TransposeChunk M) q
    hCtx_b.1 hCtx_b.2 hTC_b.1 hTC_b.2 hin_l hs3ctx_l hrows_l''
  let mScanSpec := tmListScanMap stage3CtxEnc (listBitEnc fxComplexEnc) (listBitEnc natEnc)
    (fun p => (p.1, stage3RowFn p.1 p.2)) (tmStage3RowStep M)
  have hscan_t' : mScanSpec.timeOf (s3ctx, chunkExactFast (cpQ cp + cpQ cp) (cpJ cp)
      (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten)) ≤ 3 * 10 ^ 20 * (Cbase * BT) := by
    rw [hrows_arg_eq]; exact hscan_t
  have hscan_s' : mScanSpec.spaceOf (s3ctx, chunkExactFast (cpQ cp + cpQ cp) (cpJ cp)
      (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten)) ≤ 2 * 10 ^ 10 * (Cbase * BS) := by
    rw [hrows_arg_eq]; exact hscan_s
  have houtRows_eq : listScanMap (fun p : Stage3Ctx × List FxComplex => (p.1, stage3RowFn p.1 p.2)) s3ctx
      (chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten)) = outRows := by
    rw [hrows_arg_eq, listScanMap_constState_eq (g := stage3RowFn)]
  have houtRows_l' : (listBitEnc (listBitEnc natEnc)
      (listScanMap (fun p : Stage3Ctx × List FxComplex => (p.1, stage3RowFn p.1 p.2)) s3ctx
        (chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten)))).length ≤ 130 * (Q * J * W) := by
    rw [houtRows_eq]; exact houtRows_l
  have ⟨hMR_t, hMR_s⟩ := tm_comp_ts (TM2Spec.pair tmStage3ExtractCtx (tmStage3TransposeChunk M)) mScanSpec q
    hPr_t hPr_s hscan_t' hscan_s' hin_l hPr_o houtRows_l'
  have hflN_t' : (tmListFlatten natEnc).timeOf
      (listScanMap (fun p : Stage3Ctx × List FxComplex => (p.1, stage3RowFn p.1 p.2)) s3ctx
        (chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten))) ≤ 140 * (Cbase * BT) := by
    rw [houtRows_eq]; exact hflN_t
  have hflN_s' : (tmListFlatten natEnc).spaceOf
      (listScanMap (fun p : Stage3Ctx × List FxComplex => (p.1, stage3RowFn p.1 p.2)) s3ctx
        (chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten))) ≤ 140 * (Cbase * BS) := by
    rw [houtRows_eq]; exact hflN_s
  have hres_l' : (listBitEnc natEnc
      (listScanMap (fun p : Stage3Ctx × List FxComplex => (p.1, stage3RowFn p.1 p.2)) s3ctx
        (chunkExactFast (cpQ cp + cpQ cp) (cpJ cp) (matTransposeD ((0, 0) : FxComplex) (cpJ cp) (cpQ cp + cpQ cp) Zmat.flatten))).flatten).length ≤ 60 * (Q * J * W) := by
    rw [houtRows_eq]; exact hres_l
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.comp (TM2Spec.pair tmStage3ExtractCtx (tmStage3TransposeChunk M)) mScanSpec)
    (tmListFlatten natEnc) q hMR_t hMR_s hflN_t' hflN_s' hin_l houtRows_l' hres_l'
  have hdistT : 10 ^ 22 * Cbase * BT = 10 ^ 22 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 22 * Cbase * BS = 10 ^ 22 * (Cbase * BS) := by ring
  refine ⟨?_, ?_, hres_len, hres_el⟩
  · have ht : (tmConvStage3 M).timeOf q =
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmStage3ExtractCtx (tmStage3TransposeChunk M)) mScanSpec) (tmListFlatten natEnc)).timeOf q := rfl
    change (tmConvStage3 M).timeOf q ≤ 10 ^ 22 * Cbase * BT
    rw [ht]; linarith only [hAll_t, hdistT, hW_QJW, hQJW_BT, h1_BT, hQJW_pos]
  · have hs : (tmConvStage3 M).spaceOf q =
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair tmStage3ExtractCtx (tmStage3TransposeChunk M)) mScanSpec) (tmListFlatten natEnc)).spaceOf q := rfl
    change (tmConvStage3 M).spaceOf q ≤ 10 ^ 22 * Cbase * BS
    rw [hs]; linarith only [hAll_s, hdistS, hW_QJW, hQJW_BS, h1_BS, hQJW_pos]

attribute [irreducible] tmStage3RoundStep tmStage3RowStep tmStage3ExtractCtx tmStage3TransposeChunk tmConvStage3

private lemma list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma isLinM_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec eb ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.comp M1 M2) := by
  have h := hasTSOOn_comp (fun _ _ => trivial) h1 h2
  rcases h1 with ⟨C1, hC1⟩
  refine hasTSOOn_mono (4 * C1 + 10) (fun _ _ => trivial) ?_ ?_ ?_ h <;>
  · intro x _; have h0 := (hC1 x trivial).2.2; dsimp only at h0 ⊢
    have hm : (4 * C1 + 10) * ((ea x).length + 1) = 4 * (C1 * ((ea x).length + 1)) + 10 * ((ea x).length + 1) := by ring
    omega

private lemma isLinM_pair {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {M1 : TM2Spec ea eb f} {M2 : TM2Spec ea ec g}
    (h1 : IsLinM M1) (h2 : IsLinM M2) : IsLinM (TM2Spec.pair M1 M2) := by
  refine hasTSOOn_mono 10 (fun _ _ => trivial) ?_ ?_ ?_ (hasTSOOn_pair h1 h2) <;>
  · intro x _; omega

private lemma isLinM_const {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (c : β) :
    IsLinM (TM2Spec.const ea eb c) := by
  refine hasTSOOn_mono ((eb c).length + 2) (fun _ _ => trivial) ?_ ?_ ?_ (hasTSO_const ea eb c) <;>
  · intro x _
    have hm : ((eb c).length + 2) * ((ea x).length + 1) =
        (eb c).length * (ea x).length + (eb c).length + 2 * (ea x).length + 2 := by ring
    omega

private lemma hasTSOOn_weaken {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {P P' : α → Prop} {T S O : α → ℕ} {M : TM2Spec ea eb f}
    (hP : ∀ x, P' x → P x) (h : HasTSOOn P T S O M) : HasTSOOn P' T S O M := by
  rcases h with ⟨C, hC⟩; exact ⟨C, fun x hx => hC x (hP x hx)⟩

/-! ## Section 3: Stage 4 Companion Carry Detection & Output-Sensitive Flag Emission -/

/-- Parameter tuple for Stage 4 companion: `(((W1, W2), (Q, B2)), ((R4, J), (X, (L, x0))))`. -/
abbrev Stage4CompParams := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))

abbrev stage4CompParamsEnc : Stage4CompParams → List Bool :=
  pairBitEnc (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))

/-- Context for Stage 4 Pass 1 (filtering bad `(r, k)` pairs): `((W1, R4), (2 * B2, (J, B2 * W3)))`. -/
abbrev Stage4FilterCtx := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))

abbrev stage4FilterCtxEnc : Stage4FilterCtx → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)

/-- Dynamic state for Stage 4 Pass 1: `(k, (rowBase, curBase))`. -/
abbrev Stage4FilterDyn := ℕ × (ℕ × ℕ)

abbrev stage4FilterDynEnc : Stage4FilterDyn → List Bool :=
  pairBitEnc natEnc nat2Enc

abbrev Stage4FilterSt := Stage4FilterCtx × Stage4FilterDyn

abbrev stage4FilterStEnc : Stage4FilterSt → List Bool :=
  pairBitEnc stage4FilterCtxEnc stage4FilterDynEnc

/-- Context for Stage 4 Pass 2 (emitting flags for each bad base): `((W2, W3), (2 * B2, (X, X + L)))`. -/
abbrev Stage4EmitCtx := (ℕ × ℕ) × (ℕ × (ℕ × ℕ))

abbrev stage4EmitCtxEnc : Stage4EmitCtx → List Bool :=
  pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc)

/-- Full input for `tmStage4Companion M`. -/
abbrev Stage4CompIn := Stage4CompParams × (List ℕ × List ℕ)

abbrev stage4CompInEnc : Stage4CompIn → List Bool :=
  pairBitEnc stage4CompParamsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))

/-- Pure Pass-1 context and Pass-2 context derived from `Stage4CompParams`. -/
def stage4BuildCtxFn (p : Stage4CompParams) : Stage4FilterCtx × Stage4EmitCtx :=
  let W1 := p.1.1.1
  let W2 := p.1.1.2
  let Q := p.1.2.1
  let B2 := p.1.2.2
  let R4 := p.2.1.1
  let J := p.2.1.2
  let X := p.2.2.1
  let L := p.2.2.2.1
  let W3 := Q * W1
  let B2W3 := B2 * W3
  let twoB2 := B2 + B2
  let Xhi := X + L
  (((W1, R4), (twoB2, (J, B2W3))), ((W2, W3), (twoB2, (X, Xhi))))

/-- Pass-1 dynamic state update. -/
def stage4FilterNextDyn (st : Stage4FilterSt) : Stage4FilterDyn :=
  let W1 := st.1.1.1
  let J := st.1.2.2.1
  let B2W3 := st.1.2.2.2
  let k := st.2.1
  let rowBase := st.2.2.1
  let curBase := st.2.2.2
  if decide (k + 1 < J) then
    (k + 1, (rowBase, curBase + B2W3))
  else
    (0, (rowBase + W1, rowBase + W1))

/-- Pass-1 output: `[curBase]` when carry detection flags overflow, else `[]`. -/
def stage4FilterOut (q : Stage4FilterSt × (ℕ × ℕ)) : List ℕ :=
  let R4 := q.1.1.1.2
  let twoB2 := q.1.1.2.1
  let curBase := q.1.2.2.2
  if (carryDetectFn (R4, (twoB2, q.2))).1 then [curBase] else []

/-- Combined Pass-1 scan step. -/
def stage4FilterStepFn (q : Stage4FilterSt × (ℕ × ℕ)) : Stage4FilterSt × List ℕ :=
  ((q.1.1, stage4FilterNextDyn q.1), stage4FilterOut q)

/-- List of bad base positions `x0 + r * W1 + k * (B2 * W3)` emitted by Pass 1. -/
def stage4BadBases (W1 Q B2 R4 J x0 : ℕ) (I_vals E_vals : List ℕ) : List ℕ :=
  let W3 := Q * W1
  (List.range (2 * Q)).flatMap fun r =>
    (List.range J).flatMap fun k =>
      let idx := r * J + k
      if (carryDetectFn (R4, (2 * B2, (I_vals.getD idx 0, E_vals.getD idx 0)))).1 then
        [x0 + r * W1 + k * (B2 * W3)]
      else []

/-- Pass-2 single-offset output: `[curPos / W2]` if `X ≤ curPos < Xhi`, else `[]`. -/
def stage4EmitOut (q : Stage4EmitCtx × ℕ) : List ℕ :=
  let W2 := q.1.1.1
  let X := q.1.2.2.1
  let Xhi := q.1.2.2.2
  let curPos := q.2
  if decide (X ≤ curPos) then
    if decide (curPos < Xhi) then [curPos / W2] else []
  else []

/-- Pass-2 inner scan step over `2 * B2` units. -/
def stage4EmitUnitStepFn (q : (Stage4EmitCtx × ℕ) × Unit) : (Stage4EmitCtx × ℕ) × List ℕ :=
  ((q.1.1, q.1.2 + q.1.1.1.2), stage4EmitOut q.1)

/-- Pass-2 flag emission for a single bad base position. -/
def stage4EmitOneFn (q : Stage4EmitCtx × ℕ) : List ℕ :=
  (listScanMap stage4EmitUnitStepFn q (List.replicate q.1.2.1 ())).flatten

/-- Full Stage 4 companion functional specification (two-pass output-sensitive). -/
def stage4CompanionFn (q : Stage4CompIn) : List ℕ :=
  let ctxs := stage4BuildCtxFn q.1
  let x0 := q.1.2.2.2.2
  let badBases := (listScanMap stage4FilterStepFn (ctxs.1, (0, (x0, x0))) (q.2.1.zip q.2.2)).flatten
  (listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) ctxs.2 badBases).flatten

/-- Generic `listScanMap` final-state helper. -/
private def listScanFinal {S α β : Type} (step : S × α → S × β) : S → List α → S
  | st, [] => st
  | st, x :: xs => listScanFinal step (step (st, x)).1 xs

private lemma listScanMap_append {S α β : Type} (step : S × α → S × β) (st : S) (xs ys : List α) :
    listScanMap step st (xs ++ ys) =
      listScanMap step st xs ++ listScanMap step (listScanFinal step st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, listScanMap, listScanFinal, ih]

private lemma listScanFinal_append {S α β : Type} (step : S × α → S × β) (st : S) (xs ys : List α) :
    listScanFinal step st (xs ++ ys) = listScanFinal step (listScanFinal step st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, listScanFinal, ih]

private lemma list_getD_zip_nat (xs ys : List ℕ) (i : ℕ) (hx : i < xs.length) (hy : i < ys.length) :
    (xs.zip ys).getD i (0, 0) = (xs.getD i 0, ys.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hx, hy]

private lemma stage4Filter_chunk (W1 R4 twoB2 J B2W3 : ℕ) (_hJ : 1 ≤ J) :
    ∀ (d k rowBase : ℕ) (ys : List (ℕ × ℕ)),
      1 ≤ d → k + d = J → ys.length = d →
      let fctx : Stage4FilterCtx := ((W1, R4), (twoB2, (J, B2W3)))
      listScanFinal stage4FilterStepFn (fctx, (k, (rowBase, rowBase + k * B2W3))) ys =
        (fctx, (0, (rowBase + W1, rowBase + W1))) ∧
      (listScanMap stage4FilterStepFn (fctx, (k, (rowBase, rowBase + k * B2W3))) ys).flatten =
        (List.range d).flatMap fun t =>
          if (carryDetectFn (R4, (twoB2, ys.getD t (0, 0)))).1 then
            [rowBase + (k + t) * B2W3]
          else [] := by
  intro d
  induction d with
  | zero => intro _ _ _ h1; omega
  | succ d' ih =>
    intro k rowBase ys _ hkd hlen
    cases ys with
    | nil => simp at hlen
    | cons ie rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases d' with
      | zero =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          have hlt : ¬ (k + 1 < J) := by omega
          simp [listScanFinal, listScanMap, stage4FilterStepFn, stage4FilterNextDyn,
            stage4FilterOut, hlt]
      | succ d'' =>
        have hlt : k + 1 < J := by omega
        have hadd : rowBase + k * B2W3 + B2W3 = rowBase + (k + 1) * B2W3 := by ring
        have hrec := ih (k + 1) rowBase rest (by omega) (by omega) hlen
        dsimp only at hrec ⊢
        simp only [listScanFinal, listScanMap, stage4FilterStepFn, stage4FilterNextDyn,
          stage4FilterOut, hlt, decide_true, ↓reduceIte, hadd, List.flatten_cons]
        refine ⟨hrec.1, ?_⟩
        conv_rhs => rw [list_range_succ', List.flatMap_cons, List.flatMap_map]
        simp only [List.getD_cons_zero, add_zero]
        congr 1
        rw [hrec.2]
        refine list_flatMap_congr fun t _ => ?_
        simp only [List.getD_cons_succ, show k + (t + 1) = k + 1 + t by omega]

private lemma stage4Filter_rows (W1 R4 twoB2 J B2W3 : ℕ) (hJ : 1 ≤ J) :
    ∀ (m rowBase : ℕ) (xs : List (ℕ × ℕ)),
      xs.length = m * J →
      let fctx : Stage4FilterCtx := ((W1, R4), (twoB2, (J, B2W3)))
      (listScanMap stage4FilterStepFn (fctx, (0, (rowBase, rowBase))) xs).flatten =
        (List.range m).flatMap fun r =>
          (List.range J).flatMap fun k =>
            if (carryDetectFn (R4, (twoB2, xs.getD (r * J + k) (0, 0)))).1 then
              [rowBase + r * W1 + k * B2W3]
            else [] := by
  intro m
  induction m with
  | zero =>
    intro rowBase xs hlen
    cases xs with
    | nil => simp [listScanMap]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro rowBase xs hlen
    have hsplit : xs = xs.take J ++ xs.drop J := (List.take_append_drop J xs).symm
    have htake_len : (xs.take J).length = J := by
      rw [List.length_take]; exact Nat.min_eq_left (by nlinarith)
    have hdrop_len : (xs.drop J).length = m * J := by
      rw [List.length_drop, hlen]
      have : (m + 1) * J = m * J + J := by ring
      omega
    have hch := stage4Filter_chunk W1 R4 twoB2 J B2W3 hJ J 0 rowBase (xs.take J) hJ (by omega) htake_len
    simp only [Nat.zero_mul, add_zero, Nat.zero_add] at hch
    have hrec := ih (rowBase + W1) (xs.drop J) hdrop_len
    dsimp only at hch hrec ⊢
    conv_lhs => rw [hsplit, listScanMap_append, List.flatten_append, hch.1, hch.2, hrec]
    rw [list_range_succ', List.flatMap_cons, List.flatMap_map]
    congr 1
    · refine list_flatMap_congr fun k hk => ?_
      have hkJ : k < J := List.mem_range.mp hk
      have hget : (xs.take J).getD k (0, 0) = xs.getD k (0, 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkJ]
      simp only [Nat.zero_mul, add_zero, Nat.zero_add, hget]
    · refine list_flatMap_congr fun r hr => ?_
      refine list_flatMap_congr fun k hk => ?_
      have hget : (xs.drop J).getD (r * J + k) (0, 0) = xs.getD ((r + 1) * J + k) (0, 0) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; ring
      have hpos : rowBase + W1 + r * W1 + k * B2W3 = rowBase + (r + 1) * W1 + k * B2W3 := by ring
      simp only [hget, hpos]

/-- Exact equality between Pass 1 of `tmStage4Companion` and `stage4BadBases`. -/
lemma stage4Filter_eq_badBases {W1 W2 Q B2 R4 J X L x0 : ℕ}
    (hJ : 1 ≤ J) {I_vals E_vals : List ℕ}
    (hIlen : I_vals.length = 2 * Q * J) (hElen : E_vals.length = 2 * Q * J) :
    let p : Stage4CompParams := (((W1, W2), (Q, B2)), ((R4, J), (X, (L, x0))))
    let fctx := (stage4BuildCtxFn p).1
    (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten =
      stage4BadBases W1 Q B2 R4 J x0 I_vals E_vals := by
  intro p fctx
  have hzip_len : (I_vals.zip E_vals).length = (2 * Q) * J := by
    rw [List.length_zip, hIlen, hElen, min_self]
  have hrows := stage4Filter_rows W1 R4 (B2 + B2) J (B2 * (Q * W1)) hJ (2 * Q) x0 (I_vals.zip E_vals) hzip_len
  dsimp only [fctx, stage4BuildCtxFn, p] at hrows ⊢
  rw [hrows]
  unfold stage4BadBases
  refine list_flatMap_congr fun r hr => list_flatMap_congr fun k hk => ?_
  have hr' : r < 2 * Q := List.mem_range.mp hr
  have hk' : k < J := List.mem_range.mp hk
  have hidx_lt : r * J + k < 2 * Q * J := by
    have : r * J + J ≤ 2 * Q * J := by
      have : r + 1 ≤ 2 * Q := by omega
      calc r * J + J = (r + 1) * J := by ring
        _ ≤ 2 * Q * J := Nat.mul_le_mul_right J this
    omega
  have hget := list_getD_zip_nat I_vals E_vals (r * J + k) (by omega) (by omega)
  have h2B : B2 + B2 = 2 * B2 := by ring
  rw [hget, h2B]

/-- Exact formula for `stage4EmitOneFn`. -/
lemma stage4EmitOneFn_eq (W2 W3 twoB2 X Xhi : ℕ) :
    ∀ (n curPos : ℕ),
      let ectx : Stage4EmitCtx := ((W2, W3), (twoB2, (X, Xhi)))
      (listScanMap stage4EmitUnitStepFn (ectx, curPos) (List.replicate n ())).flatten =
        (List.range n).filterMap fun j =>
          let pos := curPos + j * W3
          if X ≤ pos ∧ pos < Xhi then some (pos / W2) else none := by
  intro n
  induction n with
  | zero => intro curPos; simp [listScanMap]
  | succ n ih =>
    intro curPos
    simp only [List.replicate_succ, listScanMap, stage4EmitUnitStepFn, stage4EmitOut,
      List.flatten_cons, ih (curPos + W3), list_range_succ', List.filterMap_cons,
      List.filterMap_map, Nat.zero_mul, add_zero]
    have htail : (List.range n).filterMap (fun j =>
        let pos := curPos + W3 + j * W3
        if X ≤ pos ∧ pos < Xhi then some (pos / W2) else none) =
      (List.range n).filterMap ((fun j =>
        let pos := curPos + j * W3
        if X ≤ pos ∧ pos < Xhi then some (pos / W2) else none) ∘ (fun j => j + 1)) := by
      refine List.filterMap_congr fun j _ => ?_
      simp only [Function.comp_def, show curPos + (j + 1) * W3 = curPos + W3 + j * W3 by ring]
    rw [htail]
    by_cases h1 : X ≤ curPos <;> by_cases h2 : curPos < Xhi <;> simp [h1, h2]

/-- **Exact Stage 4 Companion Correctness:**
`stage4CompanionFn` equals `stage4FlagsFromCompanion` identically! -/
theorem stage4CompanionFn_eq {W1 W2 Q B2 R4 J X L x0 : ℕ}
    (hJ : 1 ≤ J) {I_vals E_vals : List ℕ}
    (hIlen : I_vals.length = 2 * Q * J) (hElen : E_vals.length = 2 * Q * J) :
    stage4CompanionFn ((((W1, W2), (Q, B2)), ((R4, J), (X, (L, x0)))), (I_vals, E_vals)) =
      stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I_vals E_vals := by
  unfold stage4CompanionFn
  dsimp only
  rw [stage4Filter_eq_badBases hJ hIlen hElen]
  rw [listScanMap_constState_eq (g := fun ectx b => stage4EmitOneFn (ectx, b))]
  unfold stage4BadBases stage4FlagsFromCompanion
  rw [show ∀ (l : List ℕ) (f : ℕ → List ℕ), (l.map f).flatten = l.flatMap f from fun l f => by
    induction l with | nil => rfl | cons a l ih => simp [ih]]
  simp only [List.flatMap_assoc]
  refine list_flatMap_congr fun r hr => list_flatMap_congr fun k hk => ?_
  cases hflag : (carryDetectFn (R4, (2 * B2, (I_vals.getD (r * J + k) 0, E_vals.getD (r * J + k) 0)))).1
  · simp
  · simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold stage4EmitOneFn
    dsimp only [stage4BuildCtxFn]
    rw [stage4EmitOneFn_eq]
    have h2B : B2 + B2 = 2 * B2 := by ring
    rw [h2B]
    refine List.filterMap_congr fun j _ => ?_
    have hpos : x0 + r * W1 + k * (B2 * (Q * W1)) + j * (Q * W1) =
        x0 + (k * B2 + j + r / Q) * (Q * W1) + r % Q * W1 := by
      have hdiv := Nat.div_add_mod r Q
      have hmul : (Q * (r / Q) + r % Q) * W1 = r * W1 := by rw [hdiv]
      linarith only [hmul, show (Q * (r / Q) + r % Q) * W1 = (r / Q) * (Q * W1) + r % Q * W1 by ring,
        show (k * B2 + j + r / Q) * (Q * W1) = k * (B2 * (Q * W1)) + j * (Q * W1) + (r / Q) * (Q * W1) by ring]
    simp [hpos]

/-- Exact cardinality formula for `stage4BadBases`, matching the `badRK` count in `stage4_overflow_witness_bound`. -/
lemma stage4BadBases_length_eq_card (W1 Q B2 R4 J x0 : ℕ) (I_vals E_vals : List ℕ) :
    (stage4BadBases W1 Q B2 R4 J x0 I_vals E_vals).length =
      ((Finset.range (2 * Q) ×ˢ Finset.range J).filter fun rk =>
        (carryDetectFn (R4, (2 * B2, (I_vals.getD (rk.1 * J + rk.2) 0, E_vals.getD (rk.1 * J + rk.2) 0)))).1 = true).card := by
  unfold stage4BadBases
  have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  rw [List.length_flatMap, hsum_range]
  have hinner : ∀ r ∈ Finset.range (2 * Q),
      ((List.range J).flatMap fun k =>
        if (carryDetectFn (R4, (2 * B2, (I_vals.getD (r * J + k) 0, E_vals.getD (r * J + k) 0)))).1 then
          [x0 + r * W1 + k * (B2 * (Q * W1))]
        else []).length =
      ∑ k ∈ Finset.range J,
        if (carryDetectFn (R4, (2 * B2, (I_vals.getD (r * J + k) 0, E_vals.getD (r * J + k) 0)))).1 = true then 1 else 0 := by
    intro r _
    rw [List.length_flatMap, hsum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (carryDetectFn (R4, (2 * B2, (I_vals.getD (r * J + k) 0, E_vals.getD (r * J + k) 0)))).1 <;> simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_filter]
  simp

/-- Every base in `stage4BadBases` is bounded by `x0 + 2 * Q * W1 + J * (B2 * (Q * W1))`. -/
lemma stage4BadBases_mem_le (W1 Q B2 R4 J x0 : ℕ) (I_vals E_vals : List ℕ)
    {b : ℕ} (hb : b ∈ stage4BadBases W1 Q B2 R4 J x0 I_vals E_vals) :
    b ≤ x0 + 2 * Q * W1 + J * (B2 * (Q * W1)) := by
  unfold stage4BadBases at hb
  simp only [List.mem_flatMap, List.mem_range] at hb
  rcases hb with ⟨r, hr, k, hk, hmem⟩
  split_ifs at hmem with hcond
  · simp only [List.mem_singleton] at hmem
    subst hmem
    have h1 : r * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega)
    have h2 : k * (B2 * (Q * W1)) ≤ J * (B2 * (Q * W1)) := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp at hmem

/-! ### 3.1 `TM2Spec` Machines for Stage 4 Companion -/

/-- `TM2Spec` for `stage4FilterNextDyn` (`IsLinM`). -/
private noncomputable def tmStage4FilterNextDyn :
    TM2Spec stage4FilterStEnc stage4FilterDynEnc stage4FilterNextDyn :=
  let mCtx := TM2Spec.fst stage4FilterCtxEnc stage4FilterDynEnc
  let mDyn := TM2Spec.snd stage4FilterCtxEnc stage4FilterDynEnc
  let mW1 := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mB2W3 := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mK := TM2Spec.comp mDyn (TM2Spec.fst natEnc nat2Enc)
  let mRow := TM2Spec.comp (TM2Spec.comp mDyn (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mCur := TM2Spec.comp (TM2Spec.comp mDyn (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mK1 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const stage4FilterStEnc natEnc 1)) tmNatAdd
  let mCond := TM2Spec.comp (TM2Spec.pair mK1 mJ) tmNatLt
  let mCur' := TM2Spec.comp (TM2Spec.pair mCur mB2W3) tmNatAdd
  let mTrue := TM2Spec.pair mK1 (TM2Spec.pair mRow mCur')
  let mRow' := TM2Spec.comp (TM2Spec.pair mRow mW1) tmNatAdd
  let mFalse := TM2Spec.pair (TM2Spec.const stage4FilterStEnc natEnc 0) (TM2Spec.pair mRow' mRow')
  TM2Spec.cond mCond mTrue mFalse

private lemma isLinM_tmStage4FilterNextDyn : IsLinM tmStage4FilterNextDyn := by
  have hCtx := hasTSO_fst stage4FilterCtxEnc stage4FilterDynEnc
  have hDyn := hasTSO_snd stage4FilterCtxEnc stage4FilterDynEnc
  have hW1 := isLinM_comp (isLinM_comp hCtx (hasTSO_fst nat2Enc (pairBitEnc natEnc nat2Enc))) (hasTSO_fst natEnc natEnc)
  have hJ := isLinM_comp (isLinM_comp (isLinM_comp hCtx (hasTSO_snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (hasTSO_snd natEnc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hB2W3 := isLinM_comp (isLinM_comp (isLinM_comp hCtx (hasTSO_snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (hasTSO_snd natEnc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hK := isLinM_comp hDyn (hasTSO_fst natEnc nat2Enc)
  have hRow := isLinM_comp (isLinM_comp hDyn (hasTSO_snd natEnc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hCur := isLinM_comp (isLinM_comp hDyn (hasTSO_snd natEnc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hK1 := isLinM_comp (isLinM_pair hK (isLinM_const stage4FilterStEnc natEnc 1)) hasTSO_tmNatAdd
  have hCond := isLinM_comp (isLinM_pair hK1 hJ) hasTSO_tmNatLt
  have hCur' := isLinM_comp (isLinM_pair hCur hB2W3) hasTSO_tmNatAdd
  have hTrue := isLinM_pair hK1 (isLinM_pair hRow hCur')
  have hRow' := isLinM_comp (isLinM_pair hRow hW1) hasTSO_tmNatAdd
  have hFalse := isLinM_pair (isLinM_const stage4FilterStEnc natEnc 0) (isLinM_pair hRow' hRow')
  have hAll := hasTSOOn_cond hCond (hasTSOOn_weaken (fun _ h => h.1) hTrue) (hasTSOOn_weaken (fun _ h => h.1) hFalse)
  unfold tmStage4FilterNextDyn
  refine hasTSOOn_mono 6 (fun _ _ => trivial) ?_ ?_ ?_ hAll <;>
  · intro x _; dsimp only [stage4FilterStEnc]; split_ifs <;> omega

/-- `TM2Spec` for `stage4FilterOut` (runs `tmCarryDetect` once, zero divisions). -/
private noncomputable def tmStage4FilterOut :
    TM2Spec (pairBitEnc stage4FilterStEnc nat2Enc) (listBitEnc natEnc) stage4FilterOut :=
  let mSt := TM2Spec.fst stage4FilterStEnc nat2Enc
  let mIE := TM2Spec.snd stage4FilterStEnc nat2Enc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst stage4FilterCtxEnc stage4FilterDynEnc)
  let mR4 := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.snd natEnc natEnc)
  let mTwoB2 := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc nat2Enc)
  let mCDIn := TM2Spec.pair mR4 (TM2Spec.pair mTwoB2 mIE)
  let mFlag := TM2Spec.comp (TM2Spec.comp mCDIn tmCarryDetect) (TM2Spec.fst boolBitEnc _root_.id)
  let mCur := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mSt (TM2Spec.snd stage4FilterCtxEnc stage4FilterDynEnc))
    (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mSing := TM2Spec.comp (TM2Spec.pair mCur (TM2Spec.const (pairBitEnc stage4FilterStEnc nat2Enc) (listBitEnc natEnc) []))
    (tmListCons natEnc)
  let mNil := TM2Spec.const (pairBitEnc stage4FilterStEnc nat2Enc) (listBitEnc natEnc) []
  TM2Spec.cond mFlag mSing mNil

private lemma hasTSO_tmStage4FilterOut :
    HasTSO
      (fun q : Stage4FilterSt × (ℕ × ℕ) =>
        q.1.1.2.1 * (q.1.1.1.2 + 1) + q.1.1.1.2 + q.1.1.2.1 +
          (pairBitEnc stage4FilterStEnc nat2Enc q).length + 1)
      (fun q : Stage4FilterSt × (ℕ × ℕ) =>
        q.1.1.1.2 + q.1.1.2.1 + (pairBitEnc stage4FilterStEnc nat2Enc q).length + 1)
      (fun q : Stage4FilterSt × (ℕ × ℕ) =>
        (pairBitEnc stage4FilterStEnc nat2Enc q).length + 1)
      tmStage4FilterOut := by
  have hSt := hasTSO_fst stage4FilterStEnc nat2Enc
  have hIE := hasTSO_snd stage4FilterStEnc nat2Enc
  have hCtx := isLinM_comp hSt (hasTSO_fst stage4FilterCtxEnc stage4FilterDynEnc)
  have hR4 := isLinM_comp (isLinM_comp hCtx (hasTSO_fst nat2Enc (pairBitEnc natEnc nat2Enc))) (hasTSO_snd natEnc natEnc)
  have hTwoB2 := isLinM_comp (isLinM_comp hCtx (hasTSO_snd nat2Enc (pairBitEnc natEnc nat2Enc))) (hasTSO_fst natEnc nat2Enc)
  have hCDIn := isLinM_pair hR4 (isLinM_pair hTwoB2 hIE)
  have hCD : HasTSO
      (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.1 * (p.1 + 1) + p.1 + p.2.1 + (carryDetectInEnc p).length + 1)
      (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.1 + p.2.1 + (carryDetectInEnc p).length + 1)
      (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.1 + 1)
      tmCarryDetect := by
    refine ⟨200, fun p _ => ?_⟩
    rcases p with ⟨R4, L, I, E⟩
    dsimp only
    have ht := tmCarryDetect_timeOf_le R4 L I E
    have hs := tmCarryDetect_spaceOf_le R4 L I E
    have hin : (carryDetectInEnc (R4, (L, (I, E)))).length =
        2 * (natEnc R4).length + 2 * (natEnc L).length + 2 * (natEnc I).length + (natEnc E).length + 6 := by
      simp only [carryDetectInEnc, nat2Enc, pairBitEnc_length]; omega
    have hout : (carryDetectOutEnc (carryDetectFn (R4, (L, (I, E))))).length = L + 4 := by
      simp only [carryDetectOutEnc, carryDetectFn, pairBitEnc_length, boolBitEnc, List.length_singleton,
        _root_.id, carryParities, List.length_map, List.length_range]
      omega
    have hmul : 60 * L * (R4 + 1) = 60 * (L * (R4 + 1)) := by ring
    exact ⟨by linarith only [ht, hin, hmul], by linarith only [hs, hin, hout], by omega⟩
  have hCDComp := hasTSOOn_comp (fun _ _ => trivial) hCDIn hCD
  have hFlag0 := hasTSOOn_comp (fun _ _ => trivial) hCDComp (hasTSO_fst boolBitEnc _root_.id)
  have hCur := isLinM_comp (isLinM_comp (isLinM_comp hSt (hasTSO_snd stage4FilterCtxEnc stage4FilterDynEnc))
    (hasTSO_snd natEnc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hSing := isLinM_comp (isLinM_pair hCur (isLinM_const (pairBitEnc stage4FilterStEnc nat2Enc) (listBitEnc natEnc) []))
    (hasTSO_tmListCons natEnc)
  have hNil := isLinM_const (pairBitEnc stage4FilterStEnc nat2Enc) (listBitEnc natEnc) []
  have hAll := hasTSOOn_cond hFlag0
    (hasTSOOn_weaken (fun _ h => h.1) hSing)
    (hasTSOOn_weaken (fun _ h => h.1) hNil)
  unfold tmStage4FilterOut
  refine hasTSOOn_mono 100 (fun _ _ => trivial) ?_ ?_ ?_ hAll
  · intro q _; dsimp only
    have hcdl : (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc) (q.1.1.1.2, (q.1.1.2.1, q.2))).length ≤
        4 * (pairBitEnc stage4FilterStEnc nat2Enc q).length + 20 := by
      simp [stage4FilterStEnc, stage4FilterCtxEnc, stage4FilterDynEnc, nat2Enc, pairBitEnc_length]; omega
    have hcdout : (pairBitEnc boolBitEnc _root_.id (carryDetectFn (q.1.1.1.2, (q.1.1.2.1, q.2)))).length = q.1.1.2.1 + 4 := by
      simp only [carryDetectFn, pairBitEnc_length, boolBitEnc, List.length_singleton,
        _root_.id, carryParities, List.length_map, List.length_range]; omega
    dsimp only [carryDetectInEnc, carryDetectOutEnc]
    split_ifs <;> omega
  · intro q _; dsimp only
    have hcdl : (pairBitEnc natEnc (pairBitEnc natEnc nat2Enc) (q.1.1.1.2, (q.1.1.2.1, q.2))).length ≤
        4 * (pairBitEnc stage4FilterStEnc nat2Enc q).length + 20 := by
      simp [stage4FilterStEnc, stage4FilterCtxEnc, stage4FilterDynEnc, nat2Enc, pairBitEnc_length]; omega
    have hcdout : (pairBitEnc boolBitEnc _root_.id (carryDetectFn (q.1.1.1.2, (q.1.1.2.1, q.2)))).length = q.1.1.2.1 + 4 := by
      simp only [carryDetectFn, pairBitEnc_length, boolBitEnc, List.length_singleton,
        _root_.id, carryParities, List.length_map, List.length_range]; omega
    dsimp only [carryDetectInEnc, carryDetectOutEnc]
    split_ifs <;> omega
  · intro q _; split_ifs <;> omega

/-- Combined Pass-1 scan step `TM2Spec`. -/
private noncomputable def tmStage4FilterStep :
    TM2Spec (pairBitEnc stage4FilterStEnc nat2Enc) (pairBitEnc stage4FilterStEnc (listBitEnc natEnc))
      stage4FilterStepFn :=
  let mSt := TM2Spec.fst stage4FilterStEnc nat2Enc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst stage4FilterCtxEnc stage4FilterDynEnc)
  let mNextSt := TM2Spec.pair mCtx (TM2Spec.comp mSt tmStage4FilterNextDyn)
  TM2Spec.pair mNextSt tmStage4FilterOut

private lemma hasTSO_tmStage4FilterStep :
    HasTSO
      (fun q : Stage4FilterSt × (ℕ × ℕ) =>
        q.1.1.2.1 * (q.1.1.1.2 + 1) + q.1.1.1.2 + q.1.1.2.1 +
          (pairBitEnc stage4FilterStEnc nat2Enc q).length + 1)
      (fun q : Stage4FilterSt × (ℕ × ℕ) =>
        q.1.1.1.2 + q.1.1.2.1 + (pairBitEnc stage4FilterStEnc nat2Enc q).length + 1)
      (fun q : Stage4FilterSt × (ℕ × ℕ) =>
        (pairBitEnc stage4FilterStEnc nat2Enc q).length + 1)
      tmStage4FilterStep := by
  have hSt : IsLinM (TM2Spec.fst stage4FilterStEnc nat2Enc) := hasTSO_fst _ _
  have hCtx : IsLinM (TM2Spec.comp (TM2Spec.fst stage4FilterStEnc nat2Enc)
      (TM2Spec.fst stage4FilterCtxEnc stage4FilterDynEnc)) := isLinM_comp hSt (hasTSO_fst _ _)
  have hNextSt : IsLinM (TM2Spec.pair _ (TM2Spec.comp _ tmStage4FilterNextDyn)) :=
    isLinM_pair hCtx (isLinM_comp hSt isLinM_tmStage4FilterNextDyn)
  have hP := hasTSOOn_pair hNextSt hasTSO_tmStage4FilterOut
  unfold tmStage4FilterStep
  refine hasTSOOn_mono 10 (fun _ _ => trivial) ?_ ?_ ?_ hP <;>
  · intro q _; omega

attribute [irreducible] tmStage4FilterNextDyn tmStage4FilterOut tmStage4FilterStep

/-- `TM2Spec` for `stage4EmitOut` (`O(|in|^2)` time via one `tmNatDiv`, `O(|in|)` space). -/
private noncomputable def tmStage4EmitOut :
    TM2Spec (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc) stage4EmitOut :=
  let mCtx := TM2Spec.fst stage4EmitCtxEnc natEnc
  let mPos := TM2Spec.snd stage4EmitCtxEnc natEnc
  let mW2 := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc natEnc)
  let mX := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mXhi := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mGeX := TM2Spec.comp (TM2Spec.pair mX mPos) tmNatLe
  let mLtHi := TM2Spec.comp (TM2Spec.pair mPos mXhi) tmNatLt
  let mQuot := TM2Spec.comp (TM2Spec.pair mPos mW2) tmNatDiv
  let mSing := TM2Spec.comp (TM2Spec.pair mQuot (TM2Spec.const (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc) []))
    (tmListCons natEnc)
  let mNil := TM2Spec.const (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc) []
  TM2Spec.cond mGeX (TM2Spec.cond mLtHi mSing mNil) mNil

private lemma hasTSO_tmStage4EmitOut :
    HasTSO
      (fun q : Stage4EmitCtx × ℕ => ((pairBitEnc stage4EmitCtxEnc natEnc q).length + 1) ^ 2)
      (fun q : Stage4EmitCtx × ℕ => (pairBitEnc stage4EmitCtxEnc natEnc q).length + 1)
      (fun q : Stage4EmitCtx × ℕ => (pairBitEnc stage4EmitCtxEnc natEnc q).length + 1)
      tmStage4EmitOut := by
  have hCtx := hasTSO_fst stage4EmitCtxEnc natEnc
  have hPos := hasTSO_snd stage4EmitCtxEnc natEnc
  have hW2 := isLinM_comp (isLinM_comp hCtx (hasTSO_fst nat2Enc (pairBitEnc natEnc nat2Enc))) (hasTSO_fst natEnc natEnc)
  have hX := isLinM_comp (isLinM_comp (isLinM_comp hCtx (hasTSO_snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (hasTSO_snd natEnc nat2Enc)) (hasTSO_fst natEnc natEnc)
  have hXhi := isLinM_comp (isLinM_comp (isLinM_comp hCtx (hasTSO_snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (hasTSO_snd natEnc nat2Enc)) (hasTSO_snd natEnc natEnc)
  have hGeX := isLinM_comp (isLinM_pair hX hPos) hasTSO_tmNatLe
  have hLtHi := isLinM_comp (isLinM_pair hPos hXhi) hasTSO_tmNatLt
  have hDiv : HasTSO
      (fun p : ℕ × ℕ => ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2)
      (fun p : ℕ × ℕ => (natEnc p.1).length + (natEnc p.2).length + 1)
      (fun p : ℕ × ℕ => (natEnc p.1).length + 1)
      tmNatDiv := by
    refine ⟨600000000, fun p _ => ?_⟩
    dsimp only
    have ht := tmNatDiv_timeOf_le p
    have hs := tmNatDiv_spaceOf_le p
    have ho := natEnc_length_div_le p.1 p.2
    have h1 : 1 ≤ ((natEnc p.1).length + (natEnc p.2).length + 1) ^ 2 := by nlinarith
    exact ⟨by nlinarith only [ht, h1], by linarith only [hs], by omega⟩
  have hQuot := hasTSOOn_comp (fun _ _ => trivial) (isLinM_pair hPos hW2) hDiv
  have hSing := hasTSOOn_comp (fun _ _ => trivial)
    (hasTSOOn_pair hQuot (isLinM_const (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc) []))
    (hasTSO_tmListCons natEnc)
  have hNil := isLinM_const (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc) []
  have hInner := hasTSOOn_cond hLtHi
    (hasTSOOn_weaken (fun _ h => h.1) hSing)
    (hasTSOOn_weaken (fun _ h => h.1) hNil)
  have hAll := hasTSOOn_cond hGeX
    (hasTSOOn_weaken (fun _ h => h.1) hInner)
    (hasTSOOn_weaken (fun _ h => h.1) hNil)
  unfold tmStage4EmitOut
  refine hasTSOOn_mono 100 (fun _ _ => trivial) ?_ ?_ ?_ hAll
  · intro q _; dsimp only
    have hl : (natEnc q.2).length + (natEnc q.1.1.1).length + 1 ≤
        (pairBitEnc stage4EmitCtxEnc natEnc q).length + 1 := by
      simp [stage4EmitCtxEnc, nat2Enc, pairBitEnc_length]; omega
    have hpair_d : (pairBitEnc natEnc (listBitEnc natEnc) (q.2 / q.1.1.1, [])).length ≤
        2 * (pairBitEnc stage4EmitCtxEnc natEnc q).length + 2 := by
      rw [pairBitEnc_length]; dsimp only
      have hdiv := natEnc_length_div_le q.2 q.1.1.1
      simp only [listBitEnc, List.length_nil]
      have hq2 : (natEnc q.2).length ≤ (pairBitEnc stage4EmitCtxEnc natEnc q).length := by
        rw [pairBitEnc_length]; omega
      omega
    have hsq : ((natEnc q.2).length + (natEnc q.1.1.1).length + 1) ^ 2 ≤
        ((pairBitEnc stage4EmitCtxEnc natEnc q).length + 1) ^ 2 := Nat.pow_le_pow_left hl 2
    have hlin : (pairBitEnc stage4EmitCtxEnc natEnc q).length + 1 ≤
        ((pairBitEnc stage4EmitCtxEnc natEnc q).length + 1) ^ 2 := by nlinarith
    split_ifs <;> nlinarith only [hl, hpair_d, hsq, hlin]
  · intro q _; dsimp only
    have hl : (natEnc q.2).length + (natEnc q.1.1.1).length + 1 ≤
        (pairBitEnc stage4EmitCtxEnc natEnc q).length + 1 := by
      simp [stage4EmitCtxEnc, nat2Enc, pairBitEnc_length]; omega
    have hpair_d : (pairBitEnc natEnc (listBitEnc natEnc) (q.2 / q.1.1.1, [])).length ≤
        2 * (pairBitEnc stage4EmitCtxEnc natEnc q).length + 2 := by
      rw [pairBitEnc_length]; dsimp only
      have hdiv := natEnc_length_div_le q.2 q.1.1.1
      simp only [listBitEnc, List.length_nil]
      have hq2 : (natEnc q.2).length ≤ (pairBitEnc stage4EmitCtxEnc natEnc q).length := by
        rw [pairBitEnc_length]; omega
      omega
    split_ifs <;> omega
  · intro q _; dsimp only
    have hpair_d : (pairBitEnc natEnc (listBitEnc natEnc) (q.2 / q.1.1.1, [])).length ≤
        2 * (pairBitEnc stage4EmitCtxEnc natEnc q).length + 2 := by
      rw [pairBitEnc_length]; dsimp only
      have hdiv := natEnc_length_div_le q.2 q.1.1.1
      simp only [listBitEnc, List.length_nil]
      have hq2 : (natEnc q.2).length ≤ (pairBitEnc stage4EmitCtxEnc natEnc q).length := by
        rw [pairBitEnc_length]; omega
      omega
    split_ifs <;> omega

/-- `TM2Spec` for `stage4EmitUnitStepFn`. -/
private noncomputable def tmStage4EmitUnitStep :
    TM2Spec (pairBitEnc (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc)
      (pairBitEnc (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc))
      stage4EmitUnitStepFn :=
  let mSt := TM2Spec.fst (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc
  let mCtx := TM2Spec.comp mSt (TM2Spec.fst stage4EmitCtxEnc natEnc)
  let mPos := TM2Spec.comp mSt (TM2Spec.snd stage4EmitCtxEnc natEnc)
  let mW3 := TM2Spec.comp (TM2Spec.comp mCtx (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.snd natEnc natEnc)
  let mNextPos := TM2Spec.comp (TM2Spec.pair mPos mW3) tmNatAdd
  TM2Spec.pair (TM2Spec.pair mCtx mNextPos) (TM2Spec.comp mSt tmStage4EmitOut)

private lemma hasTSO_tmStage4EmitUnitStep :
    HasTSO
      (fun q : (Stage4EmitCtx × ℕ) × Unit => ((pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 1) ^ 2)
      (fun q : (Stage4EmitCtx × ℕ) × Unit => (pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 1)
      (fun q : (Stage4EmitCtx × ℕ) × Unit => (pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 1)
      tmStage4EmitUnitStep := by
  have hSt : IsLinM (TM2Spec.fst (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc) := hasTSO_fst _ _
  have hCtx : IsLinM (TM2Spec.comp _ (TM2Spec.fst stage4EmitCtxEnc natEnc)) := isLinM_comp hSt (hasTSO_fst _ _)
  have hPos : IsLinM (TM2Spec.comp _ (TM2Spec.snd stage4EmitCtxEnc natEnc)) := isLinM_comp hSt (hasTSO_snd _ _)
  have hW3 : IsLinM (TM2Spec.comp (TM2Spec.comp _ (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc)))
      (TM2Spec.snd natEnc natEnc)) := isLinM_comp (isLinM_comp hCtx (hasTSO_fst _ _)) (hasTSO_snd _ _)
  have hNextSt : IsLinM (TM2Spec.pair _ (TM2Spec.comp (TM2Spec.pair _ _) tmNatAdd)) :=
    isLinM_pair hCtx (isLinM_comp (isLinM_pair hPos hW3) hasTSO_tmNatAdd)
  have hOut := hasTSOOn_comp (fun _ _ => trivial) hSt hasTSO_tmStage4EmitOut
  have hP := hasTSOOn_pair hNextSt hOut
  unfold tmStage4EmitUnitStep
  refine hasTSOOn_mono 20 (fun _ _ => trivial) ?_ ?_ ?_ hP
  · intro q _
    simp only [pairBitEnc_length, unitEnc, List.length_nil]
    have hlin : (pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 1 ≤
        ((pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 1) ^ 2 := by nlinarith
    nlinarith only [hlin]
  · intro q _; simp only [pairBitEnc_length, unitEnc, List.length_nil]; omega
  · intro q _; simp only [pairBitEnc_length, unitEnc, List.length_nil]; omega

private lemma stage4EmitOneFn_eq_comp (a : Stage4EmitCtx × ℕ) :
    (listScanMap stage4EmitUnitStepFn a (List.replicate a.1.2.1 ())).flatten = stage4EmitOneFn a := rfl

/-- `TM2Spec` for `stage4EmitOneFn` (emits flags for one bad base over `2 * B2` steps). -/
private noncomputable def tmStage4EmitOne :
    TM2Spec (pairBitEnc stage4EmitCtxEnc natEnc) (listBitEnc natEnc) stage4EmitOneFn :=
  let mId := TM2Spec.id (pairBitEnc stage4EmitCtxEnc natEnc)
  let mTwoB2 := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst stage4EmitCtxEnc natEnc)
    (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc nat2Enc)
  let mUnits := TM2Spec.comp mTwoB2 tmNatToUnits
  let mScan := TM2Spec.comp (TM2Spec.pair mId mUnits)
    (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep)
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten natEnc)) stage4EmitOneFn_eq_comp

private lemma tmStage4EmitOne_bounds :
    ∃ C : ℕ, ∀ (ectx : Stage4EmitCtx) (base W : ℕ),
      1 ≤ W →
      (stage4EmitCtxEnc ectx).length ≤ 60 * W →
      (natEnc (base + ectx.2.1 * ectx.1.2)).length ≤ W →
      tmStage4EmitOne.timeOf (ectx, base) ≤ C * ((ectx.2.1 + 1) * W ^ 2) ∧
      tmStage4EmitOne.spaceOf (ectx, base) ≤ C * ((ectx.2.1 + 1) * W) ∧
      (listBitEnc natEnc (stage4EmitOneFn (ectx, base))).length ≤ 4 * (ectx.2.1 * W + ectx.2.1) := by
  rcases hasTSO_tmStage4EmitUnitStep with ⟨Cs, hCs⟩
  rcases hasTSO_tmListFlatten natEnc with ⟨Cfl, hCfl⟩
  refine ⟨2 * 10 ^ 8 * (Cs + Cfl + 1), fun ectx base W hW hCtxL hEndL => ?_⟩
  rcases ectx with ⟨⟨W2, W3⟩, ⟨twoB2, ⟨X, Xhi⟩⟩⟩
  dsimp only at hCtxL hEndL ⊢
  set ectx0 : Stage4EmitCtx := ((W2, W3), (twoB2, (X, Xhi)))
  have hCtxL0 : (stage4EmitCtxEnc ectx0).length ≤ 60 * W := hCtxL
  have hBaseL : (natEnc base).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right _ _)) hEndL
  have hTwoB2L : (natEnc twoB2).length ≤ 60 * W := by
    have : (natEnc twoB2).length ≤ (stage4EmitCtxEnc ectx0).length := by
      simp [stage4EmitCtxEnc, ectx0, nat2Enc, pairBitEnc_length]; omega
    omega
  have hInL : (pairBitEnc stage4EmitCtxEnc natEnc (ectx0, base)).length ≤ 130 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  -- Length bound on scan output `List (List ℕ)` and flattened output
  have hPosL : ∀ j ≤ twoB2, (natEnc (base + j * W3)).length ≤ W := fun j hj =>
    le_trans (natEnc_length_mono (Nat.add_le_add_left (Nat.mul_le_mul_right W3 hj) base)) hEndL
  have hScanLen : ∀ (n cur : ℕ), cur + n * W3 ≤ base + twoB2 * W3 →
      (listBitEnc (listBitEnc natEnc) (listScanMap stage4EmitUnitStepFn (ectx0, cur) (List.replicate n ()))).length ≤
        n * (4 * W + 6) ∧
      (listBitEnc natEnc (listScanMap stage4EmitUnitStepFn (ectx0, cur) (List.replicate n ())).flatten).length ≤
        n * (2 * W + 2) := by
    intro n
    induction n with
    | zero => intro cur _; simp [listScanMap, listBitEnc]
    | succ n ih =>
      intro cur hle
      have hcurL : (natEnc cur).length ≤ W := le_trans (natEnc_length_mono (by nlinarith)) hEndL
      have hout1 : (listBitEnc natEnc (stage4EmitOut (ectx0, cur))).length ≤ 2 * W + 2 := by
        unfold stage4EmitOut; dsimp only [ectx0]
        split_ifs
        · have hq := le_trans (natEnc_length_div_le cur W2) hcurL
          simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
        · simp [listBitEnc]
        · simp [listBitEnc]
      have hrec := ih (cur + W3) (by
        have hstep_eq : cur + W3 + n * W3 = cur + (n + 1) * W3 := by ring
        omega)
      have hstep_fn : stage4EmitUnitStepFn ((ectx0, cur), ()) = ((ectx0, cur + W3), stage4EmitOut (ectx0, cur)) := rfl
      rw [List.replicate_succ, listScanMap, hstep_fn]; dsimp only
      rw [List.flatten_cons, listBitEnc_append_len]
      have hconsL : (listBitEnc (listBitEnc natEnc) (stage4EmitOut (ectx0, cur) ::
          listScanMap stage4EmitUnitStepFn (ectx0, cur + W3) (List.replicate n ()))).length =
          2 * (listBitEnc natEnc (stage4EmitOut (ectx0, cur))).length + 2 +
          (listBitEnc (listBitEnc natEnc) (listScanMap stage4EmitUnitStepFn (ectx0, cur + W3) (List.replicate n ()))).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      rw [hconsL]
      have hmul1 : (n + 1) * (4 * W + 6) = n * (4 * W + 6) + (4 * W + 6) := by ring
      have hmul2 : (n + 1) * (2 * W + 2) = n * (2 * W + 2) + (2 * W + 2) := by ring
      rcases hrec with ⟨hrec1, hrec2⟩
      exact ⟨by omega, by omega⟩
  have hSL := hScanLen twoB2 base le_rfl
  set scanRes := listScanMap stage4EmitUnitStepFn (ectx0, base) (List.replicate twoB2 ())
  have hScanL : (listBitEnc (listBitEnc natEnc) scanRes).length ≤ 10 * ((twoB2 + 1) * W) := by
    have h1 : twoB2 * (4 * W + 6) ≤ twoB2 * (10 * W) := Nat.mul_le_mul_left twoB2 (by omega)
    have h2 : twoB2 * (10 * W) ≤ 10 * ((twoB2 + 1) * W) := by nlinarith
    omega
  have hFlatL : (listBitEnc natEnc scanRes.flatten).length ≤ 4 * (twoB2 * W + twoB2) := by
    have : twoB2 * (2 * W + 2) ≤ 4 * (twoB2 * W + twoB2) := by nlinarith
    omega
  have hFlatL2 : (listBitEnc natEnc scanRes.flatten).length ≤ 8 * ((twoB2 + 1) * W) := by
    nlinarith only [hFlatL, hW]
  -- Scan time & space by induction
  have hStLen : ∀ cur : ℕ, (natEnc cur).length ≤ W →
      (pairBitEnc stage4EmitCtxEnc natEnc (ectx0, cur)).length ≤ 130 * W := fun cur hc => by
    rw [pairBitEnc_length]; dsimp only; omega
  have hScanTS : ∀ (n cur : ℕ), cur + n * W3 ≤ base + twoB2 * W3 →
      listScanTime stage4EmitUnitStepFn
        (fun q => 2 * tmStage4EmitUnitStep.timeOf q +
          6 * (pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 8 * (unitEnc q.2).length +
          18 * (pairBitEnc stage4EmitCtxEnc natEnc (stage4EmitUnitStepFn q).1).length +
          6 * (listBitEnc natEnc (stage4EmitUnitStepFn q).2).length + 52)
        (ectx0, cur) (List.replicate n ()) ≤ n * (40000 * (Cs + 1) * W ^ 2) ∧
      listScanSpace stage4EmitUnitStepFn
        (fun q => tmStage4EmitUnitStep.spaceOf q +
          4 * (pairBitEnc stage4EmitCtxEnc natEnc q.1).length + 2 * (unitEnc q.2).length +
          4 * (pairBitEnc stage4EmitCtxEnc natEnc (stage4EmitUnitStepFn q).1).length +
          2 * (listBitEnc natEnc (stage4EmitUnitStepFn q).2).length + 12)
        (ectx0, cur) (List.replicate n ()) ≤ 2000 * (Cs + 1) * W := by
    intro n
    induction n with
    | zero => intro cur _; simp [listScanTime, listScanSpace]
    | succ n ih =>
      intro cur hle
      have hcurL : (natEnc cur).length ≤ W := le_trans (natEnc_length_mono (by nlinarith)) hEndL
      have hcur1L : (natEnc (cur + W3)).length ≤ W :=
        le_trans (natEnc_length_mono (by
          have hstep_le : cur + W3 ≤ cur + (n + 1) * W3 := by nlinarith
          omega)) hEndL
      have hst1 := hStLen cur hcurL
      have hst2 := hStLen (cur + W3) hcur1L
      have hstep := hCs ((ectx0, cur), ()) trivial
      dsimp only at hstep
      have hsq1 : ((pairBitEnc stage4EmitCtxEnc natEnc (ectx0, cur)).length + 1) ^ 2 ≤ (131 * W) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hstep_t : tmStage4EmitUnitStep.timeOf ((ectx0, cur), ()) ≤ 18000 * Cs * W ^ 2 := by
        have h1 : Cs * ((pairBitEnc stage4EmitCtxEnc natEnc (ectx0, cur)).length + 1) ^ 2 ≤ Cs * (131 * W) ^ 2 :=
          Nat.mul_le_mul_left Cs hsq1
        have h2 : Cs * (131 * W) ^ 2 = 17161 * Cs * W ^ 2 := by ring
        nlinarith only [hstep.1, h1, h2]
      have hstep_s : tmStage4EmitUnitStep.spaceOf ((ectx0, cur), ()) ≤ 131 * Cs * W := by
        have h1 : Cs * ((pairBitEnc stage4EmitCtxEnc natEnc (ectx0, cur)).length + 1) ≤ Cs * (131 * W) :=
          Nat.mul_le_mul_left Cs (by omega)
        nlinarith only [hstep.2.1, h1]
      have hout1 : (listBitEnc natEnc (stage4EmitOut (ectx0, cur))).length ≤ 2 * W + 2 := by
        unfold stage4EmitOut; dsimp only [ectx0]
        split_ifs
        · have hq := le_trans (natEnc_length_div_le cur W2) hcurL
          simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
        · simp [listBitEnc]
        · simp [listBitEnc]
      have hrec := ih (cur + W3) (by
        have hstep_eq : cur + W3 + n * W3 = cur + (n + 1) * W3 := by ring
        omega)
      simp only [List.replicate_succ, listScanTime, listScanSpace, stage4EmitUnitStepFn,
        unitEnc, List.length_nil] at hrec ⊢
      have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
      refine ⟨?_, max_le ?_ hrec.2⟩
      · have h1 : (n + 1) * (40000 * (Cs + 1) * W ^ 2) = n * (40000 * (Cs + 1) * W ^ 2) + 40000 * (Cs + 1) * W ^ 2 := by ring
        have h2 : 40000 * (Cs + 1) * W ^ 2 = 40000 * Cs * W ^ 2 + 40000 * W ^ 2 := by ring
        nlinarith only [hstep_t, hst1, hst2, hout1, hrec.1, h1, h2, hW, hW_sq]
      · have h2 : 2000 * (Cs + 1) * W = 2000 * Cs * W + 2000 * W := by ring
        nlinarith only [hstep_s, hst1, hst2, hout1, h2, hW]
  have hSTS := hScanTS twoB2 base le_rfl
  have hSM_t : (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep).timeOf ((ectx0, base), List.replicate twoB2 ()) ≤
      50000 * (Cs + 1) * ((twoB2 + 1) * W ^ 2) := by
    have h0 := tmListScanMap_timeOf_le (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep ((ectx0, base), List.replicate twoB2 ())
    dsimp only at h0
    have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
    have hlin : (twoB2 + 1) * W ≤ (twoB2 + 1) * W ^ 2 := Nat.mul_le_mul_left _ hW_sq
    have hmul : twoB2 * (40000 * (Cs + 1) * W ^ 2) ≤ 40000 * (Cs + 1) * ((twoB2 + 1) * W ^ 2) := by nlinarith
    have h1 : 1 ≤ (twoB2 + 1) * W ^ 2 := by nlinarith only [hW]
    nlinarith only [h0, hInL, hSTS.1, hScanL, hW, hW_sq, hlin, hmul, h1]
  have hSM_s : (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep).spaceOf ((ectx0, base), List.replicate twoB2 ()) ≤
      3000 * (Cs + 1) * ((twoB2 + 1) * W) := by
    have h0 := tmListScanMap_spaceOf_le (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep ((ectx0, base), List.replicate twoB2 ())
    dsimp only at h0
    rw [pairBitEnc_length, listBitEnc_unitEnc_replicate] at h0
    have h1 : 1 ≤ (twoB2 + 1) * W := by nlinarith only [hW]
    have h2 : 2000 * (Cs + 1) * W ≤ 2000 * (Cs + 1) * ((twoB2 + 1) * W) := by nlinarith
    nlinarith only [h0, hInL, hSTS.2, hScanL, h1, h2, hW]
  -- Combine `mId`, `mUnits`, `mScan`, `tmListFlatten`
  set BT := (twoB2 + 1) * W ^ 2
  set BS := (twoB2 + 1) * W
  have hW_BS : W ≤ BS := by dsimp only [BS]; nlinarith only [hW]
  have hBS_BT : BS ≤ BT := by dsimp only [BS, BT]; exact Nat.mul_le_mul_left _ (by nlinarith only [hW])
  have h1_BS : 1 ≤ BS := by dsimp only [BS]; nlinarith only [hW]
  have hBS_C : BS ≤ (Cs + Cfl + 1) * BS := Nat.le_mul_of_pos_left BS (by omega)
  have hBT_C : BT ≤ (Cs + Cfl + 1) * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hId_t : (TM2Spec.id (pairBitEnc stage4EmitCtxEnc natEnc)).timeOf (ectx0, base) ≤ 600 * BS := by
    rw [tm2Spec_id_timeOf]; linarith only [hInL, hW_BS, h1_BS]
  have hId_s : (TM2Spec.id (pairBitEnc stage4EmitCtxEnc natEnc)).spaceOf (ectx0, base) ≤ 600 * BS := by
    rw [tm2Spec_id_spaceOf]; linarith only [hInL, hW_BS, h1_BS]
  have ⟨hF1_t, hF1_s⟩ := tm_fst_ts stage4EmitCtxEnc natEnc (ectx0, base) hCtxL0 hBaseL
  have hE1L : (nat2Enc (W2, W3)).length ≤ 60 * W := by
    have h := pairBitEnc_length nat2Enc (pairBitEnc natEnc nat2Enc) ((W2, W3), (twoB2, (X, Xhi)))
    dsimp only [stage4EmitCtxEnc, ectx0] at h hCtxL0; omega
  have hSubL : (pairBitEnc natEnc nat2Enc (twoB2, (X, Xhi))).length ≤ 60 * W := by
    have h := pairBitEnc_length nat2Enc (pairBitEnc natEnc nat2Enc) ((W2, W3), (twoB2, (X, Xhi)))
    dsimp only [stage4EmitCtxEnc, ectx0] at h hCtxL0; omega
  have hSubR : (nat2Enc (X, Xhi)).length ≤ 60 * W := by
    have h := pairBitEnc_length natEnc nat2Enc (twoB2, (X, Xhi))
    dsimp only at h; omega
  have ⟨hS1_t, hS1_s⟩ := tm_snd_ts nat2Enc (pairBitEnc natEnc nat2Enc) ectx0 hE1L hSubL
  have ⟨hF2_t, hF2_s⟩ := tm_fst_ts natEnc nat2Enc (twoB2, (X, Xhi)) hTwoB2L hSubR
  let mC1 := TM2Spec.comp (TM2Spec.fst stage4EmitCtxEnc natEnc) (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))
  let mT2 := TM2Spec.comp mC1 (TM2Spec.fst natEnc nat2Enc)
  let mUn := TM2Spec.comp mT2 tmNatToUnits
  let mPr := TM2Spec.pair (TM2Spec.id (pairBitEnc stage4EmitCtxEnc natEnc)) mUn
  let mSc := TM2Spec.comp mPr (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep)
  have ⟨hC1_t, hC1_s⟩ := tm_comp_ts (TM2Spec.fst stage4EmitCtxEnc natEnc)
    (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)) (ectx0, base) hF1_t hF1_s hS1_t hS1_s hInL hCtxL0 hSubL
  have ⟨hT2_t, hT2_s⟩ := tm_comp_ts mC1 (TM2Spec.fst natEnc nat2Enc) (ectx0, base) hC1_t hC1_s hF2_t hF2_s hInL hSubL hTwoB2L
  have hU_t : tmNatToUnits.timeOf twoB2 ≤ 2000000 * BS := by
    have h0 := tmNatToUnits_timeOf_le twoB2
    have h1 : (twoB2 + 1) * ((natEnc twoB2).length + 1) ≤ 61 * BS := by
      dsimp only [BS]; nlinarith only [hTwoB2L, hW]
    nlinarith only [h0, h1]
  have hU_s : tmNatToUnits.spaceOf twoB2 ≤ 50000 * BS := by
    have h0 := tmNatToUnits_spaceOf_le twoB2
    have h1 : twoB2 ≤ BS := by dsimp only [BS]; nlinarith only [hW]
    nlinarith only [h0, hTwoB2L, hW_BS, h1, h1_BS]
  have hU_l : (listBitEnc unitEnc (List.replicate twoB2 ())).length ≤ 2 * BS := by
    rw [listBitEnc_unitEnc_replicate]; dsimp only [BS]; nlinarith only [hW]
  have ⟨hUn_t0, hUn_s0⟩ := tm_comp_ts mT2 tmNatToUnits (ectx0, base) hT2_t hT2_s hU_t hU_s hInL hTwoB2L hU_l
  have hUn_t : mUn.timeOf (ectx0, base) ≤ 10 ^ 7 * BS := by
    linarith only [hUn_t0, hW_BS, h1_BS]
  have hUn_s : mUn.spaceOf (ectx0, base) ≤ 100000 * BS := by
    linarith only [hUn_s0, hW_BS, h1_BS]
  have ⟨hPr_t, hPr_s, hPr_o⟩ := tm_pair_ts (TM2Spec.id (pairBitEnc stage4EmitCtxEnc natEnc)) mUn (ectx0, base) hId_t hId_s hUn_t hUn_s hInL hInL hU_l
  have hSM_t' : (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep).timeOf ((ectx0, base), List.replicate twoB2 ()) ≤
      50000 * (Cs + Cfl + 1) * BT := by
    have : 50000 * (Cs + 1) * BT ≤ 50000 * (Cs + Cfl + 1) * BT := Nat.mul_le_mul_right BT (by omega)
    exact le_trans hSM_t this
  have hSM_s' : (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep).spaceOf ((ectx0, base), List.replicate twoB2 ()) ≤
      3000 * (Cs + Cfl + 1) * BS := by
    have : 3000 * (Cs + 1) * BS ≤ 3000 * (Cs + Cfl + 1) * BS := Nat.mul_le_mul_right BS (by omega)
    exact le_trans hSM_s this
  have ⟨hSc_t0, hSc_s0⟩ := tm_comp_ts mPr (tmListScanMap (pairBitEnc stage4EmitCtxEnc natEnc) unitEnc (listBitEnc natEnc)
      stage4EmitUnitStepFn tmStage4EmitUnitStep) (ectx0, base) hPr_t hPr_s hSM_t' hSM_s' hInL hPr_o hScanL
  have hSc_t : mSc.timeOf (ectx0, base) ≤ 6 * 10 ^ 7 * ((Cs + Cfl + 1) * BT) := by
    have hmul : 50000 * (Cs + Cfl + 1) * BT = 50000 * ((Cs + Cfl + 1) * BT) := by ring
    linarith only [hSc_t0, hmul, hW_BS, hBS_BT, h1_BS, hBT_C]
  have hSc_s : mSc.spaceOf (ectx0, base) ≤ 5 * 10 ^ 5 * ((Cs + Cfl + 1) * BS) := by
    have hmul : 3000 * (Cs + Cfl + 1) * BS = 3000 * ((Cs + Cfl + 1) * BS) := by ring
    linarith only [hSc_s0, hmul, hW_BS, h1_BS, hBS_C]
  have hFl := hCfl scanRes trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf scanRes ≤ 11 * ((Cs + Cfl + 1) * BT) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) scanRes).length + 1) ≤ Cfl * (11 * BS) :=
      Nat.mul_le_mul_left Cfl (by linarith only [hScanL, h1_BS])
    have h2 : Cfl * (11 * BS) ≤ (Cs + Cfl + 1) * (11 * BT) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 11 hBS_BT)
    have h3 : (Cs + Cfl + 1) * (11 * BT) = 11 * ((Cs + Cfl + 1) * BT) := by ring
    exact le_trans hFl.1 (le_trans h1 (h3 ▸ h2))
  have hFl_s : (tmListFlatten natEnc).spaceOf scanRes ≤ 11 * ((Cs + Cfl + 1) * BS) := by
    have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) scanRes).length + 1) ≤ Cfl * (11 * BS) :=
      Nat.mul_le_mul_left Cfl (by linarith only [hScanL, h1_BS])
    have h2 : Cfl * (11 * BS) ≤ (Cs + Cfl + 1) * (11 * BS) := Nat.mul_le_mul_right (11 * BS) (by omega)
    have h3 : (Cs + Cfl + 1) * (11 * BS) = 11 * ((Cs + Cfl + 1) * BS) := by ring
    exact le_trans hFl.2.1 (le_trans h1 (h3 ▸ h2))
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mSc (tmListFlatten natEnc) (ectx0, base) hSc_t hSc_s hFl_t hFl_s hInL hScanL hFlatL2
  have hdistT : 2 * 10 ^ 8 * (Cs + Cfl + 1) * BT = 2 * 10 ^ 8 * ((Cs + Cfl + 1) * BT) := by ring
  have hdistS : 2 * 10 ^ 8 * (Cs + Cfl + 1) * BS = 2 * 10 ^ 8 * ((Cs + Cfl + 1) * BS) := by ring
  refine ⟨?_, ?_, hFlatL⟩
  · dsimp only [tmStage4EmitOne]; rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, hW_BS, hBS_BT, h1_BS, hBT_C]
  · dsimp only [tmStage4EmitOne]; rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hW_BS, h1_BS, hBS_C]

attribute [irreducible] tmStage4EmitOut tmStage4EmitUnitStep tmStage4EmitOne

/-- `TM2Spec` for Pass-2 scan step `(ectx, base) ↦ (ectx, stage4EmitOneFn (ectx, base))`. -/
private noncomputable def tmStage4EmitStep :
    TM2Spec (pairBitEnc stage4EmitCtxEnc natEnc) (pairBitEnc stage4EmitCtxEnc (listBitEnc natEnc))
      (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) :=
  TM2Spec.pair (TM2Spec.fst stage4EmitCtxEnc natEnc) tmStage4EmitOne

/-- `TM2Spec` for `stage4BuildCtxFn` (2 calls to `tmNatMul M`). -/
private noncomputable def tmStage4BuildCtx
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage4CompParamsEnc (pairBitEnc stage4FilterCtxEnc stage4EmitCtxEnc) stage4BuildCtxFn :=
  let mL := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))
  let mR := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))
  let mW1 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mW2 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mQ := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mB2 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mR4 := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc natEnc)
  let mJ := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.snd natEnc natEnc)
  let mX := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc nat2Enc)
  let mLn := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)))
    (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
  let mW3 := TM2Spec.comp (TM2Spec.pair mQ mW1) (tmNatMul M)
  let mB2W3 := TM2Spec.comp (TM2Spec.pair mB2 mW3) (tmNatMul M)
  let mTwoB2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
  let mXhi := TM2Spec.comp (TM2Spec.pair mX mLn) tmNatAdd
  let mFctx := TM2Spec.pair (TM2Spec.pair mW1 mR4) (TM2Spec.pair mTwoB2 (TM2Spec.pair mJ mB2W3))
  let mEctx := TM2Spec.pair (TM2Spec.pair mW2 mW3) (TM2Spec.pair mTwoB2 (TM2Spec.pair mX mXhi))
  TM2Spec.pair mFctx mEctx

/-- `TM2Spec` for Stage 4 Pass 1: `((fctx, x0), (I_vals, E_vals)) ↦ badBases`. -/
private noncomputable def tmStage4CompPass1 :
    TM2Spec (pairBitEnc (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (listBitEnc natEnc)
      (fun q => (listScanMap stage4FilterStepFn (q.1.1, (0, (q.1.2, q.1.2))) (q.2.1.zip q.2.2)).flatten) :=
  let mFctx := TM2Spec.comp (TM2Spec.fst (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
    (TM2Spec.fst stage4FilterCtxEnc natEnc)
  let mX0 := TM2Spec.comp (TM2Spec.fst (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
    (TM2Spec.snd stage4FilterCtxEnc natEnc)
  let mZero := TM2Spec.const (pairBitEnc (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
    natEnc 0
  let mInitSt := TM2Spec.pair mFctx (TM2Spec.pair mZero (TM2Spec.pair mX0 mX0))
  let mZip := TM2Spec.comp (TM2Spec.snd (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
    (tmZipList natEnc natEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mInitSt mZip)
    (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc) stage4FilterStepFn tmStage4FilterStep)
  TM2Spec.comp mScan (tmListFlatten natEnc)

/-- `TM2Spec` for Stage 4 Pass 2: `(ectx, badBases) ↦ rawFlags`. -/
private noncomputable def tmStage4CompPass2 :
    TM2Spec (pairBitEnc stage4EmitCtxEnc (listBitEnc natEnc)) (listBitEnc natEnc)
      (fun q => (listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) q.1 q.2).flatten) :=
  TM2Spec.comp
    (tmListScanMap stage4EmitCtxEnc natEnc (listBitEnc natEnc)
      (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) tmStage4EmitStep)
    (tmListFlatten natEnc)

private lemma stage4CompanionFn_eq_comp (a : Stage4CompIn) :
    (listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p))
      (stage4BuildCtxFn a.1).2
      (listScanMap stage4FilterStepFn ((stage4BuildCtxFn a.1).1, (0, (a.1.2.2.2.2, a.1.2.2.2.2)))
        (a.2.1.zip a.2.2)).flatten).flatten =
    stage4CompanionFn a := rfl

/-- **Top-Level Stage 4 Companion `TM2Spec` (`tmStage4Companion M`):**
Two-pass output-sensitive carry certification and raw `W₂`-block flag emission on `[X, X + L)`. -/
noncomputable def tmStage4Companion
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec stage4CompInEnc (listBitEnc natEnc) stage4CompanionFn :=
  let mP := TM2Spec.fst stage4CompParamsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mIE := TM2Spec.snd stage4CompParamsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mCtxs := TM2Spec.comp mP (tmStage4BuildCtx M)
  let mFctx := TM2Spec.comp mCtxs (TM2Spec.fst stage4FilterCtxEnc stage4EmitCtxEnc)
  let mEctx := TM2Spec.comp mCtxs (TM2Spec.snd stage4FilterCtxEnc stage4EmitCtxEnc)
  let mX0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mP
    (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))))
    (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mBad := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mFctx mX0) mIE) tmStage4CompPass1
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mEctx mBad) tmStage4CompPass2) stage4CompanionFn_eq_comp

set_option maxHeartbeats 1600000 in
/-- **Time & Space Bounds for Stage 4 Companion (`tmStage4Companion M`):**
Exact output-sensitive bounds:
- Time: `O(Q * J * (B2 * (R4 + 1) + R4 + W) + (numBad + 1) * (B2 + 1) * W^2 + mulTimeBound M (4 * W))`
- Space: `O(Q * J * W + (numBad + 1) * (B2 + 1) * W + R4 + B2 + mulTimeBound M (4 * W) * maxPushCount M.tm)`
where `numBad = (stage4BadBases W1 Q B2 R4 J x0 I_vals E_vals).length`! -/
theorem tmStage4Companion_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (W1 W2 Q B2 R4 J X L x0 W : ℕ) (I_vals E_vals : List ℕ),
      1 ≤ Q → 1 ≤ J → 1 ≤ W →
      I_vals.length = 2 * Q * J → E_vals.length = 2 * Q * J →
      (natEnc W1).length ≤ W → (natEnc W2).length ≤ W → (natEnc Q).length ≤ W →
      (natEnc B2).length ≤ W → (natEnc R4).length ≤ W → (natEnc J).length ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc x0).length ≤ W →
      (natEnc (Q * W1)).length ≤ W → (natEnc (B2 * (Q * W1))).length ≤ W →
      (natEnc (X + L)).length ≤ W →
      (natEnc (x0 + 2 * Q * W1 + J * (B2 * (Q * W1)) + (B2 + B2) * (Q * W1))).length ≤ W →
      (∀ x ∈ I_vals, (natEnc x).length ≤ W) →
      (∀ x ∈ E_vals, (natEnc x).length ≤ W) →
      let q : Stage4CompIn := ((((W1, W2), (Q, B2)), ((R4, J), (X, (L, x0)))), (I_vals, E_vals))
      let numBad := (stage4BadBases W1 Q B2 R4 J x0 I_vals E_vals).length
      (tmStage4Companion M).timeOf q ≤
        C * (Q * J * (B2 * (R4 + 1) + R4 + W) + (numBad + 1) * (B2 + 1) * W ^ 2 +
          mulTimeBound M (4 * W)) ∧
      (tmStage4Companion M).spaceOf q ≤
        C * (Q * J * W + (numBad + 1) * (B2 + 1) * W + R4 + B2 +
          mulTimeBound M (4 * W) * maxPushCount M.tm) := by
  rcases hasTSO_tmStage4FilterStep with ⟨Cfs, hCfs⟩
  rcases tmStage4EmitOne_bounds with ⟨Ceo, hCeo⟩
  rcases hasTSO_tmListFlatten natEnc with ⟨Cfl, hCfl⟩
  set Cbase := Cfs + Ceo + Cfl + 1
  refine ⟨10 ^ 12 * Cbase, fun W1 W2 Q B2 R4 J X L x0 W I_vals E_vals
      hQ hJ hW hIlen hElen hW1L hW2L hQL hB2L hR4L hJL hXL hLL hx0L hW3L hB2W3L hXhiL hMaxL hIel hEel => ?_⟩
  dsimp only
  set p : Stage4CompParams := (((W1, W2), (Q, B2)), ((R4, J), (X, (L, x0))))
  set q : Stage4CompIn := (p, (I_vals, E_vals))
  set W3 := Q * W1
  set B2W3 := B2 * W3
  set twoB2 := B2 + B2
  set Xhi := X + L
  set fctx : Stage4FilterCtx := ((W1, R4), (twoB2, (J, B2W3)))
  set ectx : Stage4EmitCtx := ((W2, W3), (twoB2, (X, Xhi)))
  set badBases := stage4BadBases W1 Q B2 R4 J x0 I_vals E_vals
  set numBad := badBases.length
  set Tm := mulTimeBound M (4 * W)
  set Sm := mulTimeBound M (4 * W) * maxPushCount M.tm
  set BT := Q * J * (B2 * (R4 + 1) + R4 + W) + (numBad + 1) * (B2 + 1) * W ^ 2 + Tm
  set BS := Q * J * W + (numBad + 1) * (B2 + 1) * W + R4 + B2 + Sm
  have h1_Cbase : 1 ≤ Cbase := by dsimp only [Cbase]; omega
  have hQJ_pos : 1 ≤ Q * J := Nat.mul_pos hQ hJ
  have hQJW_pos : 1 ≤ Q * J * W := Nat.mul_pos hQJ_pos hW
  have hW_QJW : W ≤ Q * J * W := Nat.le_mul_of_pos_left W hQJ_pos
  have hQJ_QJW : Q * J ≤ Q * J * W := Nat.le_mul_of_pos_right (Q * J) hW
  have hQJW_BS : Q * J * W ≤ BS := by dsimp only [BS]; omega
  have hQJW_BT : Q * J * W ≤ BT := by
    dsimp only [BT]
    have : Q * J * W ≤ Q * J * (B2 * (R4 + 1) + R4 + W) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hNB_BS : (numBad + 1) * (B2 + 1) * W ≤ BS := by dsimp only [BS]; omega
  have hNB_BT : (numBad + 1) * (B2 + 1) * W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hNBW_BT : (numBad + 1) * (B2 + 1) * W ≤ BT := by
    have : (numBad + 1) * (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W ^ 2 :=
      Nat.mul_le_mul_left _ (by nlinarith only [hW])
    omega
  have hTm_BT : Tm ≤ BT := by dsimp only [BT]; omega
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have hR4_BS : R4 ≤ BS := by dsimp only [BS]; omega
  have hB2_BS : B2 ≤ BS := by dsimp only [BS]; omega
  have h1_BS : 1 ≤ BS := by omega
  have h1_BT : 1 ≤ BT := by omega
  have hBT_C : BT ≤ Cbase * BT := Nat.le_mul_of_pos_left BT (by omega)
  have hBS_C : BS ≤ Cbase * BS := Nat.le_mul_of_pos_left BS (by omega)
  -- Basic bit-length bounds
  have hTwoB2L : (natEnc twoB2).length ≤ W + 1 := by
    have := natEnc_length_add_le B2 B2; dsimp only [twoB2]; omega
  have hFctxL : (stage4FilterCtxEnc fctx).length ≤ 60 * W := by
    simp only [stage4FilterCtxEnc, fctx, nat2Enc, pairBitEnc_length]; omega
  have hEctxL : (stage4EmitCtxEnc ectx).length ≤ 60 * W := by
    simp only [stage4EmitCtxEnc, ectx, nat2Enc, pairBitEnc_length]; omega
  have hPL : (stage4CompParamsEnc p).length ≤ 100 * W := by
    simp only [stage4CompParamsEnc, p, nat2Enc, pairBitEnc_length]; omega
  have hIL : (listBitEnc natEnc I_vals).length ≤ 8 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W I_vals hIel
    rw [hIlen] at h1
    have h2 : 2 * Q * J * (2 * W + 2) ≤ 2 * Q * J * (4 * W) := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [h1, h2]
  have hEL : (listBitEnc natEnc E_vals).length ≤ 8 * (Q * J * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W E_vals hEel
    rw [hElen] at h1
    have h2 : 2 * Q * J * (2 * W + 2) ≤ 2 * Q * J * (4 * W) := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [h1, h2]
  have hIEL : (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc) (I_vals, E_vals)).length ≤ 26 * (Q * J * W) := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hIL, hEL, hQJW_pos]
  have hInL : (stage4CompInEnc q).length ≤ 235 * (Q * J * W) := by
    dsimp only [stage4CompInEnc, q]; rw [pairBitEnc_length]; dsimp only; linarith only [hPL, hIEL, hW_QJW, hQJW_pos]
  have hZipL : (listBitEnc nat2Enc (I_vals.zip E_vals)).length ≤ 24 * (Q * J * W) := by
    have h1 := listBitEnc_zip_length_le natEnc natEnc I_vals E_vals
    dsimp only [nat2Enc]; linarith only [h1, hIL, hEL]
  have hBadMemL : ∀ b ∈ badBases, (natEnc b).length ≤ W := fun b hb =>
    le_trans (natEnc_length_mono (le_trans (stage4BadBases_mem_le W1 Q B2 R4 J x0 I_vals E_vals hb)
      (Nat.le_add_right _ _))) hMaxL
  have hBadL : (listBitEnc natEnc badBases).length ≤ 4 * ((numBad + 1) * (B2 + 1) * W) := by
    have h1 := listBitEnc_length_le_uniform natEnc W badBases hBadMemL
    have h2 : numBad * (2 * W + 2) ≤ numBad * (4 * W) := Nat.mul_le_mul_left _ (by omega)
    have h3 : numBad * (4 * W) ≤ 4 * ((numBad + 1) * (B2 + 1) * W) := by nlinarith
    exact le_trans h1 (le_trans h2 h3)
  have hBadL_BS : (listBitEnc natEnc badBases).length ≤ 4 * BS := by linarith only [hBadL, hNB_BS]
  -- 1. Bounds on `tmStage4BuildCtx M` on `p`
  have hBC_b : (tmStage4BuildCtx M).timeOf p ≤ 2 * 10 ^ 7 * BT ∧
      (tmStage4BuildCtx M).spaceOf p ≤ 10 ^ 6 * BS := by
    have hmul_W3 : (tmNatMul M).timeOf (Q, W1) ≤ 100 * (Tm + 2 * W + 1) ∧
        (tmNatMul M).spaceOf (Q, W1) ≤ 100 * (Sm + 2 * W + 1) := by
      have h1 := tmNatMul_timeOf_le M (Q, W1)
      have h2 := tmNatMul_spaceOf_le M (Q, W1)
      have hmb : M.time ((natEnc Q).length + (natEnc W1).length) ≤ Tm :=
        le_mulTimeBound M (by omega)
      have hms : M.time ((natEnc Q).length + (natEnc W1).length) * maxPushCount M.tm ≤ Sm :=
        Nat.mul_le_mul_right _ hmb
      exact ⟨by nlinarith only [h1, hmb, hQL, hW1L, hW], by nlinarith only [h2, hms, hQL, hW1L, hW]⟩
    have hmul_B2W3 : (tmNatMul M).timeOf (B2, W3) ≤ 100 * (Tm + 2 * W + 1) ∧
        (tmNatMul M).spaceOf (B2, W3) ≤ 100 * (Sm + 2 * W + 1) := by
      have h1 := tmNatMul_timeOf_le M (B2, W3)
      have h2 := tmNatMul_spaceOf_le M (B2, W3)
      have hmb : M.time ((natEnc B2).length + (natEnc W3).length) ≤ Tm :=
        le_mulTimeBound M (by omega)
      have hms : M.time ((natEnc B2).length + (natEnc W3).length) * maxPushCount M.tm ≤ Sm :=
        Nat.mul_le_mul_right _ hmb
      exact ⟨by nlinarith only [h1, hmb, hB2L, hW3L, hW], by nlinarith only [h2, hms, hB2L, hW3L, hW]⟩
    -- Use HasTSO on `tmStage4BuildCtx` projections via direct `tm_fst_ts`/`tm_snd_ts`/`tm_comp_ts`/`tm_pair_ts`
    let mL := TM2Spec.fst (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))
    let mR := TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))
    let mW1 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
    let mW2 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.fst nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
    let mQ := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.fst natEnc natEnc)
    let mB2 := TM2Spec.comp (TM2Spec.comp mL (TM2Spec.snd nat2Enc nat2Enc)) (TM2Spec.snd natEnc natEnc)
    let mR4 := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc natEnc)
    let mJ := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.fst nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.snd natEnc natEnc)
    let mX := TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.fst natEnc nat2Enc)
    let mLn := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mR (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc)))
      (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.fst natEnc natEnc)
    -- Bound each of the 8 scalar projections cleanly using `tm_fst_ts`/`tm_snd_ts`/`tm_comp_ts`!
    have hpL_l : (pairBitEnc nat2Enc nat2Enc p.1).length ≤ 50 * W := by
      simp only [p, nat2Enc, pairBitEnc_length]; omega
    have hpR_l : (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc) p.2).length ≤ 50 * W := by
      simp only [p, nat2Enc, pairBitEnc_length]; omega
    have ⟨hL_t, hL_s⟩ := tm_fst_ts _ _ p hpL_l hpR_l
    have ⟨hR_t, hR_s⟩ := tm_snd_ts _ _ p hpL_l hpR_l
    have hp11_l : (nat2Enc p.1.1).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
    have hp12_l : (nat2Enc p.1.2).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
    have hp21_l : (nat2Enc p.2.1).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
    have hp22_l : (pairBitEnc natEnc nat2Enc p.2.2).length ≤ 25 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
    have hp222_l : (nat2Enc p.2.2.2).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
    have ⟨hp11_t, hp11_s⟩ := tm_fst_ts nat2Enc nat2Enc p.1 hp11_l hp12_l
    have ⟨hp12_t, hp12_s⟩ := tm_snd_ts nat2Enc nat2Enc p.1 hp11_l hp12_l
    have ⟨hp21_t, hp21_s⟩ := tm_fst_ts nat2Enc (pairBitEnc natEnc nat2Enc) p.2 hp21_l hp22_l
    have ⟨hp22_t, hp22_s⟩ := tm_snd_ts nat2Enc (pairBitEnc natEnc nat2Enc) p.2 hp21_l hp22_l
    have ⟨h11_t, h11_s⟩ := tm_comp_ts mL (TM2Spec.fst nat2Enc nat2Enc) p hL_t hL_s hp11_t hp11_s hPL hpL_l hp11_l
    have ⟨h12_t, h12_s⟩ := tm_comp_ts mL (TM2Spec.snd nat2Enc nat2Enc) p hL_t hL_s hp12_t hp12_s hPL hpL_l hp12_l
    have ⟨h21_t, h21_s⟩ := tm_comp_ts mR (TM2Spec.fst nat2Enc _) p hR_t hR_s hp21_t hp21_s hPL hpR_l hp21_l
    have ⟨h22_t, h22_s⟩ := tm_comp_ts mR (TM2Spec.snd nat2Enc _) p hR_t hR_s hp22_t hp22_s hPL hpR_l hp22_l
    have ⟨hW1f_t, hW1f_s⟩ := tm_fst_ts natEnc natEnc p.1.1 hW1L hW2L
    have ⟨hW2f_t, hW2f_s⟩ := tm_snd_ts natEnc natEnc p.1.1 hW1L hW2L
    have ⟨hQf_t, hQf_s⟩ := tm_fst_ts natEnc natEnc p.1.2 hQL hB2L
    have ⟨hB2f_t, hB2f_s⟩ := tm_snd_ts natEnc natEnc p.1.2 hQL hB2L
    have ⟨hR4f_t, hR4f_s⟩ := tm_fst_ts natEnc natEnc p.2.1 hR4L hJL
    have ⟨hJf_t, hJf_s⟩ := tm_snd_ts natEnc natEnc p.2.1 hR4L hJL
    have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat2Enc p.2.2 hXL hp222_l
    have ⟨h222f_t, h222f_s⟩ := tm_snd_ts natEnc nat2Enc p.2.2 hXL hp222_l
    have ⟨hLnf_t, hLnf_s⟩ := tm_fst_ts natEnc natEnc p.2.2.2 hLL hx0L
    have ⟨hW1_t0, hW1_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h11_t h11_s hW1f_t hW1f_s hPL hp11_l hW1L
    have ⟨hW2_t0, hW2_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h11_t h11_s hW2f_t hW2f_s hPL hp11_l hW2L
    have ⟨hQ_t0, hQ_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h12_t h12_s hQf_t hQf_s hPL hp12_l hQL
    have ⟨hB2_t0, hB2_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h12_t h12_s hB2f_t hB2f_s hPL hp12_l hB2L
    have ⟨hR4_t0, hR4_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h21_t h21_s hR4f_t hR4f_s hPL hp21_l hR4L
    have ⟨hJ_t0, hJ_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc natEnc) p h21_t h21_s hJf_t hJf_s hPL hp21_l hJL
    have ⟨hX_t0, hX_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc nat2Enc) p h22_t h22_s hXf_t hXf_s hPL hp22_l hXL
    have ⟨h222_t0, h222_s0⟩ := tm_comp_ts _ (TM2Spec.snd natEnc nat2Enc) p h22_t h22_s h222f_t h222f_s hPL hp22_l hp222_l
    have ⟨hLn_t0, hLn_s0⟩ := tm_comp_ts _ (TM2Spec.fst natEnc natEnc) p h222_t0 h222_s0 hLnf_t hLnf_s hPL hp222_l hLL
    have hW1_t : mW1.timeOf p ≤ 8000 * W := by linarith only [hW1_t0, hW]
    have hW1_s : mW1.spaceOf p ≤ 2000 * W := by linarith only [hW1_s0, hW]
    have hW2_t : mW2.timeOf p ≤ 8000 * W := by linarith only [hW2_t0, hW]
    have hW2_s : mW2.spaceOf p ≤ 2000 * W := by linarith only [hW2_s0, hW]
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
    have hLn_t : mLn.timeOf p ≤ 20000 * W := by linarith only [hLn_t0, hW]
    have hLn_s : mLn.spaceOf p ≤ 4000 * W := by linarith only [hLn_s0, hW]
    -- `W3 = Q * W1`, `B2W3 = B2 * W3`, `twoB2 = B2 + B2`, `Xhi = X + L`
    let mW3 := TM2Spec.comp (TM2Spec.pair mQ mW1) (tmNatMul M)
    let mB2W3 := TM2Spec.comp (TM2Spec.pair mB2 mW3) (tmNatMul M)
    let mTwoB2 := TM2Spec.comp (TM2Spec.pair mB2 mB2) tmNatAdd
    let mXhi := TM2Spec.comp (TM2Spec.pair mX mLn) tmNatAdd
    have ⟨hQW1_t, hQW1_s, hQW1_o⟩ := tm_pair_ts mQ mW1 p hQ_t hQ_s hW1_t hW1_s hPL hQL hW1L
    have ⟨hW3_t0, hW3_s0⟩ := tm_comp_ts _ (tmNatMul M) p hQW1_t hQW1_s hmul_W3.1 hmul_W3.2 hPL hQW1_o hW3L
    have hW3_t : mW3.timeOf p ≤ 10 ^ 5 * W + 200 * Tm := by linarith only [hW3_t0, hW]
    have hW3_s : mW3.spaceOf p ≤ 10000 * W + 100 * Sm := by linarith only [hW3_s0, hW]
    have ⟨hBW3_t, hBW3_s, hBW3_o⟩ := tm_pair_ts mB2 mW3 p hB2_t hB2_s hW3_t hW3_s hPL hB2L hW3L
    have ⟨hB2W3_t0, hB2W3_s0⟩ := tm_comp_ts _ (tmNatMul M) p hBW3_t hBW3_s hmul_B2W3.1 hmul_B2W3.2 hPL hBW3_o hB2W3L
    have hB2W3_t : mB2W3.timeOf p ≤ 5 * 10 ^ 5 * W + 1000 * Tm := by linarith only [hB2W3_t0, hW]
    have hB2W3_s : mB2W3.spaceOf p ≤ 20000 * W + 200 * Sm := by linarith only [hB2W3_s0, hW]
    have ⟨hBB_t, hBB_s, hBB_o⟩ := tm_pair_ts mB2 mB2 p hB2_t hB2_s hB2_t hB2_s hPL hB2L hB2L
    have hadd1_t : tmNatAdd.timeOf (B2, B2) ≤ 60 * W := by have h0 := tmNatAdd_timeOf_le (B2, B2); dsimp only at h0; linarith only [h0, hB2L, hW]
    have hadd1_s : tmNatAdd.spaceOf (B2, B2) ≤ 60 * W := by have h0 := tmNatAdd_spaceOf_le (B2, B2); dsimp only at h0; linarith only [h0, hB2L, hW]
    have ⟨h2B_t0, h2B_s0⟩ := tm_comp_ts _ tmNatAdd p hBB_t hBB_s hadd1_t hadd1_s hPL hBB_o hTwoB2L
    have h2B_t : mTwoB2.timeOf p ≤ 80000 * W := by linarith only [h2B_t0, hW]
    have h2B_s : mTwoB2.spaceOf p ≤ 10000 * W := by linarith only [h2B_s0, hW]
    have ⟨hXLp_t, hXLp_s, hXLp_o⟩ := tm_pair_ts mX mLn p hX_t hX_s hLn_t hLn_s hPL hXL hLL
    have hadd2_t : tmNatAdd.timeOf (X, L) ≤ 60 * W := by have h0 := tmNatAdd_timeOf_le (X, L); dsimp only at h0; linarith only [h0, hXL, hLL, hW]
    have hadd2_s : tmNatAdd.spaceOf (X, L) ≤ 60 * W := by have h0 := tmNatAdd_spaceOf_le (X, L); dsimp only at h0; linarith only [h0, hXL, hLL, hW]
    have ⟨hXh_t0, hXh_s0⟩ := tm_comp_ts _ tmNatAdd p hXLp_t hXLp_s hadd2_t hadd2_s hPL hXLp_o hXhiL
    have hXh_t : mXhi.timeOf p ≤ 150000 * W := by linarith only [hXh_t0, hW]
    have hXh_s : mXhi.spaceOf p ≤ 12000 * W := by linarith only [hXh_s0, hW]
    -- Assemble `mFctx` and `mEctx`
    have ⟨hpA_t, hpA_s, hpA_o⟩ := tm_pair_ts mW1 mR4 p hW1_t hW1_s hR4_t hR4_s hPL hW1L hR4L
    have ⟨hpB_t, hpB_s, hpB_o⟩ := tm_pair_ts mJ mB2W3 p hJ_t hJ_s hB2W3_t hB2W3_s hPL hJL hB2W3L
    have ⟨hpC_t, hpC_s, hpC_o⟩ := tm_pair_ts mTwoB2 _ p h2B_t h2B_s hpB_t hpB_s hPL hTwoB2L hpB_o
    have ⟨hFc_t, hFc_s, hFc_o⟩ := tm_pair_ts _ _ p hpA_t hpA_s hpC_t hpC_s hPL hpA_o hpC_o
    have ⟨hpD_t, hpD_s, hpD_o⟩ := tm_pair_ts mW2 mW3 p hW2_t hW2_s hW3_t hW3_s hPL hW2L hW3L
    have ⟨hpE_t, hpE_s, hpE_o⟩ := tm_pair_ts mX mXhi p hX_t hX_s hXh_t hXh_s hPL hXL hXhiL
    have ⟨hpF_t, hpF_s, hpF_o⟩ := tm_pair_ts mTwoB2 _ p h2B_t h2B_s hpE_t hpE_s hPL hTwoB2L hpE_o
    have ⟨hEc_t, hEc_s, hEc_o⟩ := tm_pair_ts _ _ p hpD_t hpD_s hpF_t hpF_s hPL hpD_o hpF_o
    have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts _ _ p hFc_t hFc_s hEc_t hEc_s hPL hFc_o hEc_o
    exact ⟨by change (TM2Spec.pair _ _).timeOf p ≤ _; linarith only [hAll_t, hW_QJW, hQJW_BT, hTm_BT, h1_BT],
           by change (TM2Spec.pair _ _).spaceOf p ≤ _; linarith only [hAll_s, hW_QJW, hQJW_BS, hSm_BS, h1_BS]⟩
  -- 2. Bounds on `tmStage4CompPass1` on `((fctx, x0), (I_vals, E_vals))`
  set p1In := ((fctx, x0), (I_vals, E_vals))
  have hp1InL : (pairBitEnc (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)) p1In).length ≤
      290 * (Q * J * W) := by
    dsimp only [p1In]; rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
    linarith only [hFctxL, hx0L, hIEL, hW_QJW, hQJW_pos]
  have hP1_b : tmStage4CompPass1.timeOf p1In ≤ 10 ^ 8 * (Cbase * BT) ∧
      tmStage4CompPass1.spaceOf p1In ≤ 10 ^ 6 * (Cbase * BS) := by
    set initSt : Stage4FilterSt := (fctx, (0, (x0, x0)))
    have hInitStL : (stage4FilterStEnc initSt).length ≤ 130 * W := by
      have h1 := pairBitEnc_length stage4FilterCtxEnc stage4FilterDynEnc (fctx, (0, (x0, x0)))
      have h2 := pairBitEnc_length natEnc nat2Enc (0, (x0, x0))
      have h3 := pairBitEnc_length natEnc natEnc (x0, x0)
      dsimp only [stage4FilterStEnc, initSt, stage4FilterDynEnc, nat2Enc] at h1 h2 h3 ⊢
      rw [natEnc_length_zero] at h2
      omega
    have hScan1Eq : (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)).flatten = badBases := by
      simpa only [initSt, badBases, fctx, stage4BuildCtxFn, p] using
        stage4Filter_eq_badBases (W2 := W2) (X := X) (L := L) hJ hIlen hElen
    have hlist_gen : ∀ (l : List (List ℕ)),
        (listBitEnc (listBitEnc natEnc) l).length ≤ 2 * l.length + 2 * (listBitEnc natEnc l.flatten).length := by
      intro l
      induction l with
      | nil => simp [listBitEnc]
      | cons a l ih =>
        rw [List.flatten_cons, listBitEnc_append_len]
        have hcons : (listBitEnc (listBitEnc natEnc) (a :: l)).length =
            2 * (listBitEnc natEnc a).length + 2 + (listBitEnc (listBitEnc natEnc) l).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        rw [hcons, List.length_cons]
        omega
    -- Length of intermediate `List (List ℕ)` emitted by Pass 1 scan
    have hScan1L : (listBitEnc (listBitEnc natEnc) (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))).length ≤
        8 * (Q * J * W) + 8 * BS := by
      have hlen_sc : (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)).length = 2 * Q * J := by
        rw [listScanMap_length, List.length_zip, hIlen, hElen, min_self]
      have h0 := hlist_gen (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))
      rw [hlen_sc, hScan1Eq] at h0
      have h4QJ : 2 * (2 * Q * J) = 4 * (Q * J) := by ring
      linarith only [h0, h4QJ, hBadL_BS, hQJ_QJW, hQJW_pos]
    have hStB : ∀ a b c : ℕ, (natEnc a).length ≤ W → (natEnc b).length ≤ W → (natEnc c).length ≤ W →
        (stage4FilterStEnc (fctx, (a, (b, c)))).length ≤ 135 * W := fun a b c ha hb hc => by
      have h1 := pairBitEnc_length stage4FilterCtxEnc stage4FilterDynEnc (fctx, (a, (b, c)))
      have h2 := pairBitEnc_length natEnc nat2Enc (a, (b, c))
      have h3 := pairBitEnc_length natEnc natEnc (b, c)
      dsimp only [stage4FilterStEnc, stage4FilterDynEnc, nat2Enc] at h1 h2 h3 ⊢
      omega
    -- Time and space of Pass-1 `listScanMap` via invariant on `(k, rowBase, curBase)`
    have hInvStep : ∀ (st : Stage4FilterSt) (xs : List (ℕ × ℕ)) (r0 k0 : ℕ),
        st = (fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))) →
        k0 < J → r0 * J + k0 + xs.length ≤ 2 * Q * J →
        (∀ ie ∈ xs, (natEnc ie.1).length ≤ W ∧ (natEnc ie.2).length ≤ W) →
        listScanTime stage4FilterStepFn
          (fun x => 2 * tmStage4FilterStep.timeOf x + 6 * (stage4FilterStEnc x.1).length +
            8 * (nat2Enc x.2).length + 18 * (stage4FilterStEnc (stage4FilterStepFn x).1).length +
            6 * (listBitEnc natEnc (stage4FilterStepFn x).2).length + 52) st xs ≤
          xs.length * (5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W)) ∧
        listScanSpace stage4FilterStepFn
          (fun x => tmStage4FilterStep.spaceOf x + 4 * (stage4FilterStEnc x.1).length +
            2 * (nat2Enc x.2).length + 4 * (stage4FilterStEnc (stage4FilterStepFn x).1).length +
            2 * (listBitEnc natEnc (stage4FilterStepFn x).2).length + 12) st xs ≤
          2000 * (Cfs + 1) * (R4 + B2 + W) := by
      intro st xs
      induction xs generalizing st with
      | nil => intro _ _ _ _ _ _; simp [listScanTime, listScanSpace]
      | cons ie rest ih =>
        intro r0 k0 hst hk0 hlen hmem
        subst hst
        have hr0_lt : r0 < 2 * Q := by
          simp only [List.length_cons] at hlen
          have : r0 * J < 2 * Q * J := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have hie := hmem ie (List.mem_cons_self ..)
        have hstL : (stage4FilterStEnc (fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3)))).length ≤ 135 * W := by
          have hk0L : (natEnc k0).length ≤ W := le_trans (natEnc_length_mono (by omega)) hJL
          have hrowL : (natEnc (x0 + r0 * W1)).length ≤ W := le_trans (natEnc_length_mono (by
            have : r0 * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega); omega)) hMaxL
          have hcurL : (natEnc (x0 + r0 * W1 + k0 * B2W3)).length ≤ W := le_trans (natEnc_length_mono (by
            have h1 : r0 * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega)
            have h2 : k0 * B2W3 ≤ J * B2W3 := Nat.mul_le_mul_right B2W3 (by omega)
            omega)) hMaxL
          exact hStB _ _ _ hk0L hrowL hcurL
        have hieL : (nat2Enc ie).length ≤ 5 * W := by
          dsimp only [nat2Enc]; rw [pairBitEnc_length]; omega
        have hqL : (pairBitEnc stage4FilterStEnc nat2Enc ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie)).length ≤ 280 * W := by
          rw [pairBitEnc_length]; dsimp only; omega
        have hstep := hCfs ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie) trivial
        have hstep_t0 : tmStage4FilterStep.timeOf ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie) ≤
            Cfs * (twoB2 * (R4 + 1) + R4 + twoB2 +
              (pairBitEnc stage4FilterStEnc nat2Enc ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie)).length + 1) :=
          hstep.1
        have hstep_s0 : tmStage4FilterStep.spaceOf ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie) ≤
            Cfs * (R4 + twoB2 +
              (pairBitEnc stage4FilterStEnc nat2Enc ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie)).length + 1) :=
          hstep.2.1
        have houtL : (listBitEnc natEnc (stage4FilterOut ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie))).length ≤ 4 * W := by
          unfold stage4FilterOut
          dsimp only
          have hcurL : (natEnc (x0 + r0 * W1 + k0 * B2W3)).length ≤ W := le_trans (natEnc_length_mono (by
            have h1 : r0 * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega)
            have h2 : k0 * B2W3 ≤ J * B2W3 := Nat.mul_le_mul_right B2W3 (by omega)
            omega)) hMaxL
          split_ifs
          · simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
          · simp [listBitEnc]
        -- Next state satisfies invariant AND has bit-length `≤ 135 * W`
        have hnext : ∃ r1 k1,
            (stage4FilterStepFn ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie)).1 =
              (fctx, (k1, (x0 + r1 * W1, x0 + r1 * W1 + k1 * B2W3))) ∧
            k1 < J ∧ r1 * J + k1 + rest.length ≤ 2 * Q * J ∧
            (stage4FilterStEnc (stage4FilterStepFn ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie)).1).length ≤ 135 * W := by
          by_cases hk1 : k0 + 1 < J
          · refine ⟨r0, k0 + 1, ?_, hk1, by simp only [List.length_cons] at hlen; omega, ?_⟩
            · simp only [stage4FilterStepFn, stage4FilterNextDyn, fctx, hk1, decide_true, ↓reduceIte]
              congr 3; ring
            · simp only [stage4FilterStepFn, stage4FilterNextDyn, fctx, hk1, decide_true, ↓reduceIte]
              have hk1L : (natEnc (k0 + 1)).length ≤ W := le_trans (natEnc_length_mono (by omega)) hJL
              have hrowL : (natEnc (x0 + r0 * W1)).length ≤ W := le_trans (natEnc_length_mono (by
                have : r0 * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega); omega)) hMaxL
              have hcurL : (natEnc (x0 + r0 * W1 + k0 * B2W3 + B2W3)).length ≤ W := le_trans (natEnc_length_mono (by
                have h1 : r0 * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega)
                have h2 : (k0 + 1) * B2W3 ≤ J * B2W3 := Nat.mul_le_mul_right B2W3 (by omega)
                have h3 : k0 * B2W3 + B2W3 = (k0 + 1) * B2W3 := by ring
                omega)) hMaxL
              exact hStB _ _ _ hk1L hrowL hcurL
          · refine ⟨r0 + 1, 0, ?_, hJ, ?_, ?_⟩
            · simp only [stage4FilterStepFn, stage4FilterNextDyn, fctx, hk1, decide_false, Bool.false_eq_true, ↓reduceIte,
                Nat.zero_mul, add_zero]
              congr 3 <;> ring
            · simp only [List.length_cons] at hlen
              have h1 : (r0 + 1) * J = r0 * J + J := by ring
              omega
            · simp only [stage4FilterStepFn, stage4FilterNextDyn, fctx, hk1, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hrowL : (natEnc (x0 + r0 * W1 + W1)).length ≤ W := le_trans (natEnc_length_mono (by
                have h1 : (r0 + 1) * W1 ≤ 2 * Q * W1 := Nat.mul_le_mul_right W1 (by omega)
                have h2 : r0 * W1 + W1 = (r0 + 1) * W1 := by ring
                omega)) hMaxL
              exact hStB 0 _ _ (by rw [natEnc_length_zero]; omega) hrowL hrowL
        rcases hnext with ⟨r1, k1, hne, hk1, hlen1, hnextL⟩
        have hrec := ih _ r1 k1 hne hk1 hlen1 (fun x hx => hmem x (List.mem_cons_of_mem ie hx))
        simp only [listScanTime, listScanSpace, List.length_cons] at hrec ⊢
        have ht_bound : tmStage4FilterStep.timeOf ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie) ≤
            Cfs * (2 * B2 * (R4 + 1) + R4 + 2 * B2 + 281 * W) := by
          refine le_trans hstep_t0 (Nat.mul_le_mul_left Cfs ?_)
          have h1 : twoB2 * (R4 + 1) = 2 * B2 * (R4 + 1) := by dsimp only [twoB2]; ring
          have h2 : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
          omega
        have hs_bound : tmStage4FilterStep.spaceOf ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie) ≤
            Cfs * (R4 + 2 * B2 + 281 * W) := by
          refine le_trans hstep_s0 (Nat.mul_le_mul_left Cfs ?_)
          have h2 : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
          omega
        have hB2_le : B2 ≤ B2 * (R4 + 1) := Nat.le_mul_of_pos_right B2 (by omega)
        have houtL' : (listBitEnc natEnc (stage4FilterStepFn ((fctx, (k0, (x0 + r0 * W1, x0 + r0 * W1 + k0 * B2W3))), ie)).2).length ≤ 4 * W := houtL
        refine ⟨?_, max_le ?_ hrec.2⟩
        · have h1 : (rest.length + 1) * (5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W)) =
              rest.length * (5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W)) +
              5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W) := by ring
          have h2 : 2 * (Cfs * (2 * B2 * (R4 + 1) + R4 + 2 * B2 + 281 * W)) ≤
              600 * (Cfs * (B2 * (R4 + 1) + R4 + W)) := by
            have ha : 2 * B2 * (R4 + 1) + R4 + 2 * B2 + 281 * W ≤ 300 * (B2 * (R4 + 1) + R4 + W) := by
              linarith only [hB2_le]
            calc 2 * (Cfs * (2 * B2 * (R4 + 1) + R4 + 2 * B2 + 281 * W))
                ≤ 2 * (Cfs * (300 * (B2 * (R4 + 1) + R4 + W))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Cfs ha)
              _ = 600 * (Cfs * (B2 * (R4 + 1) + R4 + W)) := by ring
          have h3 : 5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W) =
              5000 * (Cfs * (B2 * (R4 + 1) + R4 + W)) + 5000 * (B2 * (R4 + 1) + R4 + W) := by ring
          have hW_b : W ≤ B2 * (R4 + 1) + R4 + W := Nat.le_add_left _ _
          have h0_c : 0 ≤ Cfs * (B2 * (R4 + 1) + R4 + W) := Nat.zero_le _
          linarith only [ht_bound, hstL, hieL, hnextL, houtL', hrec.1, h1, h2, h3, hW_b, hW, h0_c]
        · have h2 : Cfs * (R4 + 2 * B2 + 281 * W) ≤ 300 * (Cfs * (R4 + B2 + W)) := by
            calc Cfs * (R4 + 2 * B2 + 281 * W) ≤ Cfs * (300 * (R4 + B2 + W)) := Nat.mul_le_mul_left Cfs (by omega)
              _ = 300 * (Cfs * (R4 + B2 + W)) := by ring
          have h3 : 2000 * (Cfs + 1) * (R4 + B2 + W) = 2000 * (Cfs * (R4 + B2 + W)) + 2000 * (R4 + B2 + W) := by ring
          have hW_s : W ≤ R4 + B2 + W := Nat.le_add_left _ _
          have h0_c : 0 ≤ Cfs * (R4 + B2 + W) := Nat.zero_le _
          linarith only [hs_bound, hstL, hieL, hnextL, houtL', h2, h3, hW_s, hW, h0_c]
    have hZmem : ∀ ie ∈ I_vals.zip E_vals, (natEnc ie.1).length ≤ W ∧ (natEnc ie.2).length ≤ W := fun ie hie => by
      have h1 := List.of_mem_zip hie
      exact ⟨hIel ie.1 h1.1, hEel ie.2 h1.2⟩
    have hZlen : (I_vals.zip E_vals).length = 2 * Q * J := by
      rw [List.length_zip, hIlen, hElen, min_self]
    have hScan1TS := hInvStep initSt (I_vals.zip E_vals) 0 0 (by simp [initSt]) hJ (by rw [hZlen]; omega) hZmem
    rw [hZlen] at hScan1TS
    have hSM1_t : (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc)
        stage4FilterStepFn tmStage4FilterStep).timeOf (initSt, I_vals.zip E_vals) ≤
        20000 * (Cbase * BT) := by
      have h0 := tmListScanMap_timeOf_le stage4FilterStEnc nat2Enc (listBitEnc natEnc)
        stage4FilterStepFn tmStage4FilterStep (initSt, I_vals.zip E_vals)
      dsimp only at h0
      have h1 : 2 * Q * J * (5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W)) ≤ 10000 * (Cbase * BT) := by
        have ha : Cfs + 1 ≤ Cbase := by dsimp only [Cbase]; omega
        have hb : Q * J * (B2 * (R4 + 1) + R4 + W) ≤ BT := by dsimp only [BT]; omega
        calc 2 * Q * J * (5000 * (Cfs + 1) * (B2 * (R4 + 1) + R4 + W))
            = 10000 * ((Cfs + 1) * (Q * J * (B2 * (R4 + 1) + R4 + W))) := by ring
          _ ≤ 10000 * (Cbase * BT) := Nat.mul_le_mul_left 10000 (Nat.mul_le_mul ha hb)
      have hBS_to_BT : (listBitEnc (listBitEnc natEnc) (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))).length ≤
          16 * BT := by
        have hlen_sc : (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)).length = 2 * Q * J := by
          rw [listScanMap_length, hZlen]
        have h2 := hlist_gen (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))
        rw [hlen_sc, hScan1Eq] at h2
        have h4QJ : 2 * (2 * Q * J) = 4 * (Q * J) := by ring
        linarith only [h2, h4QJ, hBadL, hNBW_BT, hQJ_QJW, hQJW_BT]
      linarith only [h0, hInitStL, hScan1TS.1, h1, hBS_to_BT, hW_QJW, hQJW_BT, hBT_C, h1_BT]
    have hSM1_s : (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc)
        stage4FilterStepFn tmStage4FilterStep).spaceOf (initSt, I_vals.zip E_vals) ≤
        20000 * (Cbase * BS) := by
      have h0 := tmListScanMap_spaceOf_le stage4FilterStEnc nat2Enc (listBitEnc natEnc)
        stage4FilterStepFn tmStage4FilterStep (initSt, I_vals.zip E_vals)
      dsimp only at h0
      rw [pairBitEnc_length] at h0
      have h1 : 2000 * (Cfs + 1) * (R4 + B2 + W) ≤ 6000 * (Cbase * BS) := by
        have ha : Cfs + 1 ≤ Cbase := by dsimp only [Cbase]; omega
        have hb : R4 + B2 + W ≤ 3 * BS := by linarith only [hR4_BS, hB2_BS, hW_QJW, hQJW_BS]
        calc 2000 * (Cfs + 1) * (R4 + B2 + W)
            ≤ 2000 * Cbase * (3 * BS) := Nat.mul_le_mul (Nat.mul_le_mul_left 2000 ha) hb
          _ = 6000 * (Cbase * BS) := by ring
      linarith only [h0, hScan1L, hInitStL, hZipL, hScan1TS.2, h1, hW_QJW, hQJW_BS, hBS_C, h1_BS]
    -- Wire up `tmStage4CompPass1`
    let mFctx := TM2Spec.comp (TM2Spec.fst (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (TM2Spec.fst stage4FilterCtxEnc natEnc)
    let mX0 := TM2Spec.comp (TM2Spec.fst (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (TM2Spec.snd stage4FilterCtxEnc natEnc)
    let mZero := TM2Spec.const (pairBitEnc (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      natEnc 0
    let mInitSt := TM2Spec.pair mFctx (TM2Spec.pair mZero (TM2Spec.pair mX0 mX0))
    let mZip := TM2Spec.comp (TM2Spec.snd (pairBitEnc stage4FilterCtxEnc natEnc) (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)))
      (tmZipList natEnc natEnc)
    have hfx_l : (pairBitEnc stage4FilterCtxEnc natEnc (fctx, x0)).length ≤ 130 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have ⟨hL1_t, hL1_s⟩ := tm_fst_ts _ _ p1In hfx_l hIEL
    have ⟨hR1_t, hR1_s⟩ := tm_snd_ts _ _ p1In hfx_l hIEL
    have ⟨hFf_t, hFf_s⟩ := tm_fst_ts stage4FilterCtxEnc natEnc (fctx, x0) hFctxL hx0L
    have ⟨hXf_t, hXf_s⟩ := tm_snd_ts stage4FilterCtxEnc natEnc (fctx, x0) hFctxL hx0L
    have ⟨hFc_t0, hFc_s0⟩ := tm_comp_ts _ (TM2Spec.fst stage4FilterCtxEnc natEnc) p1In hL1_t hL1_s hFf_t hFf_s hp1InL hfx_l hFctxL
    have ⟨hX0_t0, hX0_s0⟩ := tm_comp_ts _ (TM2Spec.snd stage4FilterCtxEnc natEnc) p1In hL1_t hL1_s hXf_t hXf_s hp1InL hfx_l hx0L
    have hFc_t : mFctx.timeOf p1In ≤ 5000 * (Q * J * W) := by linarith only [hFc_t0, hW_QJW, hQJW_pos]
    have hFc_s : mFctx.spaceOf p1In ≤ 2000 * (Q * J * W) := by linarith only [hFc_s0, hW_QJW, hQJW_pos]
    have hX0_t : mX0.timeOf p1In ≤ 5000 * (Q * J * W) := by linarith only [hX0_t0, hW_QJW, hQJW_pos]
    have hX0_s : mX0.spaceOf p1In ≤ 2000 * (Q * J * W) := by linarith only [hX0_s0, hW_QJW, hQJW_pos]
    have hZ0_t : mZero.timeOf p1In ≤ 1000 * (Q * J * W) := by
      dsimp only [mZero]; rw [tm2Spec_const_timeOf]; linarith only [hp1InL, hQJW_pos]
    have hZ0_s : mZero.spaceOf p1In ≤ 1000 * (Q * J * W) := by
      dsimp only [mZero]; rw [tm2Spec_const_spaceOf, natEnc_length_zero]
      linarith only [hp1InL, hQJW_pos]
    have h0L : (natEnc 0).length ≤ W := by rw [natEnc_length_zero]; omega
    have ⟨hXX_t, hXX_s, hXX_o⟩ := tm_pair_ts mX0 mX0 p1In hX0_t hX0_s hX0_t hX0_s hp1InL hx0L hx0L
    have ⟨h0XX_t, h0XX_s, h0XX_o⟩ := tm_pair_ts mZero _ p1In hZ0_t hZ0_s hXX_t hXX_s hp1InL h0L hXX_o
    have ⟨hIS_t0, hIS_s0, _⟩ := tm_pair_ts mFctx _ p1In hFc_t hFc_s h0XX_t h0XX_s hp1InL hFctxL h0XX_o
    have hIS_t : mInitSt.timeOf p1In ≤ 2 * 10 ^ 5 * (Q * J * W) := by linarith only [hIS_t0, hW_QJW, hQJW_pos]
    have hIS_s : mInitSt.spaceOf p1In ≤ 2 * 10 ^ 4 * (Q * J * W) := by linarith only [hIS_s0, hW_QJW, hQJW_pos]
    have hzip_t : (tmZipList natEnc natEnc).timeOf (I_vals, E_vals) ≤ 800 * (Q * J * W) := by
      have h0 := tmZipList_timeOf_le natEnc natEnc (I_vals, E_vals); dsimp only at h0
      linarith only [h0, hIL, hEL, hQJW_pos]
    have hzip_s : (tmZipList natEnc natEnc).spaceOf (I_vals, E_vals) ≤ 500 * (Q * J * W) := by
      have h0 := tmZipList_spaceOf_le natEnc natEnc (I_vals, E_vals); dsimp only at h0
      linarith only [h0, hIL, hEL, hQJW_pos]
    have ⟨hZp_t0, hZp_s0⟩ := tm_comp_ts _ (tmZipList natEnc natEnc) p1In hR1_t hR1_s hzip_t hzip_s hp1InL hIEL hZipL
    have hZp_t : mZip.timeOf p1In ≤ 5000 * (Q * J * W) := by linarith only [hZp_t0, hW_QJW, hQJW_pos]
    have hZp_s : mZip.spaceOf p1In ≤ 2000 * (Q * J * W) := by linarith only [hZp_s0, hW_QJW, hQJW_pos]
    have ⟨hPr_t, hPr_s, hPr_o⟩ := tm_pair_ts mInitSt mZip p1In hIS_t hIS_s hZp_t hZp_s hp1InL hInitStL hZipL
    have hScan1L_BT : (listBitEnc (listBitEnc natEnc) (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))).length ≤ 16 * BT := by
      have hlen_sc : (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)).length = 2 * Q * J := by
        rw [listScanMap_length, hZlen]
      have h2 := hlist_gen (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))
      rw [hlen_sc, hScan1Eq] at h2
      have h4QJ : 2 * (2 * Q * J) = 4 * (Q * J) := by ring
      linarith only [h2, h4QJ, hBadL, hNBW_BT, hQJ_QJW, hQJW_BT]
    have hScan1L_BS : (listBitEnc (listBitEnc natEnc) (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))).length ≤ 16 * BS := by
      linarith only [hScan1L, hQJW_BS]
    have hSc_t0 : (TM2Spec.comp (TM2Spec.pair mInitSt mZip)
        (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc) stage4FilterStepFn tmStage4FilterStep)).timeOf p1In ≤
        2 * 10 ^ 6 * (Cbase * BT) := by
      have ⟨ht, _⟩ := tm_comp_ts (TM2Spec.pair mInitSt mZip)
        (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc) stage4FilterStepFn tmStage4FilterStep) p1In
        hPr_t hPr_s hSM1_t hSM1_s hp1InL hPr_o hScan1L_BT
      linarith only [ht, hW_QJW, hQJW_BT, hBT_C, h1_BT]
    have hSc_s0 : (TM2Spec.comp (TM2Spec.pair mInitSt mZip)
        (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc) stage4FilterStepFn tmStage4FilterStep)).spaceOf p1In ≤
        10 ^ 5 * (Cbase * BS) := by
      have ⟨_, hs⟩ := tm_comp_ts (TM2Spec.pair mInitSt mZip)
        (tmListScanMap stage4FilterStEnc nat2Enc (listBitEnc natEnc) stage4FilterStepFn tmStage4FilterStep) p1In
        hPr_t hPr_s hSM1_t hSM1_s hp1InL hPr_o hScan1L_BS
      linarith only [hs, hW_QJW, hQJW_BS, hBS_C, h1_BS]
    have hFl := hCfl (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)) trivial; dsimp only at hFl
    have hCfl_le : Cfl ≤ Cbase := by dsimp only [Cbase]; omega
    have hFl_t : (tmListFlatten natEnc).timeOf (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)) ≤ 20 * (Cbase * BT) := by
      have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))).length + 1) ≤ Cfl * (17 * BT) :=
        Nat.mul_le_mul_left Cfl (by linarith only [hScan1L_BT, h1_BT])
      have h2 : Cfl * (17 * BT) ≤ 20 * (Cbase * BT) := by
        calc Cfl * (17 * BT) = 17 * (Cfl * BT) := by ring
          _ ≤ 20 * (Cbase * BT) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right BT hCfl_le)
      exact le_trans hFl.1 (le_trans h1 h2)
    have hFl_s : (tmListFlatten natEnc).spaceOf (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)) ≤ 20 * (Cbase * BS) := by
      have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals))).length + 1) ≤ Cfl * (17 * BS) :=
        Nat.mul_le_mul_left Cfl (by linarith only [hScan1L_BS, h1_BS])
      have h2 : Cfl * (17 * BS) ≤ 20 * (Cbase * BS) := by
        calc Cfl * (17 * BS) = 17 * (Cfl * BS) := by ring
          _ ≤ 20 * (Cbase * BS) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right BS hCfl_le)
      exact le_trans hFl.2.1 (le_trans h1 h2)
    have hBadL_BT' : (listBitEnc natEnc (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)).flatten).length ≤ 4 * BT := by
      rw [hScan1Eq]; linarith only [hBadL, hNBW_BT]
    have hBadL_BS' : (listBitEnc natEnc (listScanMap stage4FilterStepFn initSt (I_vals.zip E_vals)).flatten).length ≤ 4 * BS := by
      rw [hScan1Eq]; exact hBadL_BS
    have ⟨hAll_t, _⟩ := tm_comp_ts _ (tmListFlatten natEnc) p1In hSc_t0 hSc_s0 hFl_t hFl_s hp1InL hScan1L_BT hBadL_BT'
    have ⟨_, hAll_s⟩ := tm_comp_ts _ (tmListFlatten natEnc) p1In hSc_t0 hSc_s0 hFl_t hFl_s hp1InL hScan1L_BS hBadL_BS'
    exact ⟨by change (TM2Spec.comp _ (tmListFlatten natEnc)).timeOf p1In ≤ _; linarith only [hAll_t, hW_QJW, hQJW_BT, hBT_C, h1_BT],
           by change (TM2Spec.comp _ (tmListFlatten natEnc)).spaceOf p1In ≤ _; linarith only [hAll_s, hW_QJW, hQJW_BS, hBS_C, h1_BS]⟩
  -- 3. Bounds on `tmStage4CompPass2` on `(ectx, badBases)`
  set p2In := (ectx, badBases)
  have hp2InL_BS : (pairBitEnc stage4EmitCtxEnc (listBitEnc natEnc) p2In).length ≤ 130 * BS := by
    dsimp only [p2In]; rw [pairBitEnc_length]; dsimp only; linarith only [hEctxL, hBadL_BS, hW_QJW, hQJW_BS, h1_BS]
  have hp2InL_BT : (pairBitEnc stage4EmitCtxEnc (listBitEnc natEnc) p2In).length ≤ 130 * BT := by
    dsimp only [p2In]; rw [pairBitEnc_length]; dsimp only; linarith only [hEctxL, hBadL, hNBW_BT, hW_QJW, hQJW_BT, h1_BT]
  have hP2_b : tmStage4CompPass2.timeOf p2In ≤ 10 ^ 8 * (Cbase * BT) ∧
      tmStage4CompPass2.spaceOf p2In ≤ 10 ^ 6 * (Cbase * BS) ∧
      (listBitEnc natEnc (listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) ectx badBases).flatten).length ≤
        32 * ((numBad + 1) * (B2 + 1) * W) := by
    set scan2 := listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) ectx badBases
    have hEmitEach : ∀ b ∈ badBases,
        tmStage4EmitOne.timeOf (ectx, b) ≤ Ceo * ((twoB2 + 1) * W ^ 2) ∧
        tmStage4EmitOne.spaceOf (ectx, b) ≤ Ceo * ((twoB2 + 1) * W) ∧
        (listBitEnc natEnc (stage4EmitOneFn (ectx, b))).length ≤ 4 * (twoB2 * W + twoB2) := fun b hb => by
      have hEnd : (natEnc (b + twoB2 * W3)).length ≤ W :=
        le_trans (natEnc_length_mono (Nat.add_le_add_right (stage4BadBases_mem_le W1 Q B2 R4 J x0 I_vals E_vals hb) _)) hMaxL
      exact hCeo ectx b W hW hEctxL hEnd
    have hScan2L : (listBitEnc (listBitEnc natEnc) scan2).length ≤ 40 * ((numBad + 1) * (B2 + 1) * W) := by
      have hsc_eq : scan2 = badBases.map (fun b => stage4EmitOneFn (ectx, b)) :=
        listScanMap_constState_eq (g := fun e b => stage4EmitOneFn (e, b)) ectx badBases
      rw [hsc_eq]
      have h1 := listBitEnc_length_le_uniform (listBitEnc natEnc) (16 * (B2 + 1) * W)
        (badBases.map (fun b => stage4EmitOneFn (ectx, b))) (fun y hy => by
          rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
          have h0 := (hEmitEach b hb).2.2
          have h2B : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
          rw [h2B] at h0; nlinarith only [h0, hW])
      rw [List.length_map] at h1
      have h2 : numBad * (2 * (16 * (B2 + 1) * W) + 2) ≤ 40 * ((numBad + 1) * (B2 + 1) * W) := by
        have ha : 2 * (16 * (B2 + 1) * W) + 2 ≤ 40 * ((B2 + 1) * W) := by nlinarith only [hW]
        calc numBad * (2 * (16 * (B2 + 1) * W) + 2) ≤ (numBad + 1) * (40 * ((B2 + 1) * W)) := Nat.mul_le_mul (by omega) ha
          _ = 40 * ((numBad + 1) * (B2 + 1) * W) := by ring
      exact le_trans h1 h2
    have hFlat2L : (listBitEnc natEnc scan2.flatten).length ≤ 32 * ((numBad + 1) * (B2 + 1) * W) := by
      have hsc_eq : scan2 = badBases.map (fun b => stage4EmitOneFn (ectx, b)) :=
        listScanMap_constState_eq (g := fun e b => stage4EmitOneFn (e, b)) ectx badBases
      have hgen : ∀ l : List ℕ, (∀ b ∈ l, (listBitEnc natEnc (stage4EmitOneFn (ectx, b))).length ≤ 16 * (B2 + 1) * W) →
          (listBitEnc natEnc (l.map (fun b => stage4EmitOneFn (ectx, b))).flatten).length ≤ l.length * (16 * (B2 + 1) * W) := by
        intro l; induction l with
        | nil => intro _; simp [listBitEnc]
        | cons b l ih =>
          intro hall
          simp only [List.map_cons, List.flatten_cons, listBitEnc_append_len, List.length_cons]
          have h1 := hall b (List.mem_cons_self ..)
          have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem b hx))
          nlinarith only [h1, h2]
      rw [hsc_eq]
      have h3 := hgen badBases (fun b hb => by
        have h1 := (hEmitEach b hb).2.2
        have h2B : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
        rw [h2B] at h1; nlinarith only [h1, hW])
      have h4 : numBad * (16 * (B2 + 1) * W) ≤ 32 * ((numBad + 1) * (B2 + 1) * W) := by
        have ha : 16 * (B2 + 1) * W ≤ 32 * ((B2 + 1) * W) := by nlinarith only [hW]
        calc numBad * (16 * (B2 + 1) * W) ≤ (numBad + 1) * (32 * ((B2 + 1) * W)) := Nat.mul_le_mul (by omega) ha
          _ = 32 * ((numBad + 1) * (B2 + 1) * W) := by ring
      exact le_trans h3 h4
    have hStep2 : ∀ b ∈ badBases,
        tmStage4EmitStep.timeOf (ectx, b) ≤ 5000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2)) ∧
        tmStage4EmitStep.spaceOf (ectx, b) ≤ 5000 * ((Ceo + 1) * ((B2 + 1) * W)) := fun b hb => by
      have hbL := hBadMemL b hb
      have hIn1 : (pairBitEnc stage4EmitCtxEnc natEnc (ectx, b)).length ≤ 130 * W := by
        rw [pairBitEnc_length]; dsimp only; omega
      have ⟨hF_t, hF_s⟩ := tm_fst_ts stage4EmitCtxEnc natEnc (ectx, b) hEctxL hbL
      have hE := hEmitEach b hb
      have h2B : twoB2 + 1 ≤ 2 * (B2 + 1) := by dsimp only [twoB2]; omega
      have hE_t : tmStage4EmitOne.timeOf (ectx, b) ≤ 2 * (Ceo * ((B2 + 1) * W ^ 2)) := by
        have : (twoB2 + 1) * W ^ 2 ≤ 2 * ((B2 + 1) * W ^ 2) := by
          calc (twoB2 + 1) * W ^ 2 ≤ (2 * (B2 + 1)) * W ^ 2 := Nat.mul_le_mul_right _ h2B
            _ = 2 * ((B2 + 1) * W ^ 2) := by ring
        calc tmStage4EmitOne.timeOf (ectx, b) ≤ Ceo * ((twoB2 + 1) * W ^ 2) := hE.1
          _ ≤ Ceo * (2 * ((B2 + 1) * W ^ 2)) := Nat.mul_le_mul_left Ceo this
          _ = 2 * (Ceo * ((B2 + 1) * W ^ 2)) := by ring
      have hE_s : tmStage4EmitOne.spaceOf (ectx, b) ≤ 2 * (Ceo * ((B2 + 1) * W)) := by
        have : (twoB2 + 1) * W ≤ 2 * ((B2 + 1) * W) := by
          calc (twoB2 + 1) * W ≤ (2 * (B2 + 1)) * W := Nat.mul_le_mul_right _ h2B
            _ = 2 * ((B2 + 1) * W) := by ring
        calc tmStage4EmitOne.spaceOf (ectx, b) ≤ Ceo * ((twoB2 + 1) * W) := hE.2.1
          _ ≤ Ceo * (2 * ((B2 + 1) * W)) := Nat.mul_le_mul_left Ceo this
          _ = 2 * (Ceo * ((B2 + 1) * W)) := by ring
      have hEo : (listBitEnc natEnc (stage4EmitOneFn (ectx, b))).length ≤ 16 * ((B2 + 1) * W) := by
        have h2B' : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
        rw [h2B'] at hE; nlinarith only [hE.2.2, hW]
      have ⟨hP_t, hP_s, _⟩ := tm_pair_ts (TM2Spec.fst stage4EmitCtxEnc natEnc) tmStage4EmitOne (ectx, b)
        hF_t hF_s hE_t hE_s hIn1 hEctxL hEo
      have hW_BW : W ≤ (B2 + 1) * W := by nlinarith only [hW]
      have hBW_sq : (B2 + 1) * W ≤ (B2 + 1) * W ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hW])
      have h1_BW : 1 ≤ (B2 + 1) * W := by nlinarith only [hW]
      have h0_T : 0 ≤ Ceo * ((B2 + 1) * W ^ 2) := Nat.zero_le _
      have h0_S : 0 ≤ Ceo * ((B2 + 1) * W) := Nat.zero_le _
      have hdistT : 5000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2)) = 5000 * (Ceo * ((B2 + 1) * W ^ 2)) + 5000 * ((B2 + 1) * W ^ 2) := by ring
      have hdistS : 5000 * ((Ceo + 1) * ((B2 + 1) * W)) = 5000 * (Ceo * ((B2 + 1) * W)) + 5000 * ((B2 + 1) * W) := by ring
      exact ⟨by change (TM2Spec.pair _ tmStage4EmitOne).timeOf (ectx, b) ≤ _;
                linarith only [hP_t, hW_BW, hBW_sq, h1_BW, h0_T, hdistT],
             by change (TM2Spec.pair _ tmStage4EmitOne).spaceOf (ectx, b) ≤ _;
                linarith only [hP_s, hW_BW, h1_BW, h0_S, hdistS]⟩
    have hSM2_t : (tmListScanMap stage4EmitCtxEnc natEnc (listBitEnc natEnc)
        (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) tmStage4EmitStep).timeOf p2In ≤
        50000 * (Cbase * BT) := by
      have h0 := tmListScanMap_timeOf_le stage4EmitCtxEnc natEnc (listBitEnc natEnc)
        (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) tmStage4EmitStep p2In
      dsimp only [p2In] at h0
      have hT_unif : listScanTime (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p))
          (fun x => 2 * tmStage4EmitStep.timeOf x + 6 * (stage4EmitCtxEnc x.1).length +
            8 * (natEnc x.2).length + 18 * (stage4EmitCtxEnc x.1).length +
            6 * (listBitEnc natEnc (stage4EmitOneFn x)).length + 52) ectx badBases ≤
          numBad * (15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2))) := by
        have hgen : ∀ l : List ℕ, (∀ b ∈ l, b ∈ badBases) →
            listScanTime (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p))
              (fun x => 2 * tmStage4EmitStep.timeOf x + 6 * (stage4EmitCtxEnc x.1).length +
                8 * (natEnc x.2).length + 18 * (stage4EmitCtxEnc x.1).length +
                6 * (listBitEnc natEnc (stage4EmitOneFn x)).length + 52) ectx l ≤
              l.length * (15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2))) := by
          intro l; induction l with
          | nil => intro _; simp [listScanTime]
          | cons b l ih =>
            intro hsub
            have hb := hsub b (List.mem_cons_self ..)
            have hs := (hStep2 b hb).1
            have hbL := hBadMemL b hb
            have hEo : (listBitEnc natEnc (stage4EmitOneFn (ectx, b))).length ≤ 16 * ((B2 + 1) * W) := by
              have h1 := (hEmitEach b hb).2.2
              have h2B' : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
              rw [h2B'] at h1; nlinarith only [h1, hW]
            have hW_BW : W ≤ (B2 + 1) * W := by nlinarith only [hW]
            have hBW_sq : (B2 + 1) * W ≤ (B2 + 1) * W ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [hW])
            have h1_BW : 1 ≤ (B2 + 1) * W := by nlinarith only [hW]
            have hBW_C : (B2 + 1) * W ^ 2 ≤ (Ceo + 1) * ((B2 + 1) * W ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
            have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem b hx))
            simp only [listScanTime, List.length_cons] at hrec ⊢
            have hmul : (l.length + 1) * (15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2))) =
                l.length * (15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2))) + 15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2)) := by ring
            linarith only [hs, hEctxL, hbL, hEo, hW_BW, hBW_sq, h1_BW, hBW_C, hrec, hmul]
        exact hgen badBases (fun _ h => h)
      have h1 : numBad * (15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2))) ≤ 15000 * (Cbase * BT) := by
        have ha : Ceo + 1 ≤ Cbase := by dsimp only [Cbase]; omega
        have hb : numBad * ((B2 + 1) * W ^ 2) ≤ BT := by
          have hle : numBad * ((B2 + 1) * W ^ 2) ≤ (numBad + 1) * (B2 + 1) * W ^ 2 := by
            calc numBad * ((B2 + 1) * W ^ 2) ≤ (numBad + 1) * ((B2 + 1) * W ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ _)
              _ = (numBad + 1) * (B2 + 1) * W ^ 2 := by ring
          omega
        calc numBad * (15000 * ((Ceo + 1) * ((B2 + 1) * W ^ 2)))
            = 15000 * ((Ceo + 1) * (numBad * ((B2 + 1) * W ^ 2))) := by ring
          _ ≤ 15000 * (Cbase * BT) := Nat.mul_le_mul_left 15000 (Nat.mul_le_mul ha hb)
      linarith only [h0, hEctxL, hT_unif, h1, hScan2L, hNBW_BT, hW_QJW, hQJW_BT, hBT_C, h1_BT]
    have hSM2_s : (tmListScanMap stage4EmitCtxEnc natEnc (listBitEnc natEnc)
        (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) tmStage4EmitStep).spaceOf p2In ≤
        50000 * (Cbase * BS) := by
      have h0 := tmListScanMap_spaceOf_le stage4EmitCtxEnc natEnc (listBitEnc natEnc)
        (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) tmStage4EmitStep p2In
      dsimp only [p2In] at h0
      have hS_unif : listScanSpace (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p))
          (fun x => tmStage4EmitStep.spaceOf x + 4 * (stage4EmitCtxEnc x.1).length +
            2 * (natEnc x.2).length + 4 * (stage4EmitCtxEnc x.1).length +
            2 * (listBitEnc natEnc (stage4EmitOneFn x)).length + 12) ectx badBases ≤
          8000 * ((Ceo + 1) * ((B2 + 1) * W)) := by
        have hgen : ∀ l : List ℕ, (∀ b ∈ l, b ∈ badBases) →
            listScanSpace (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p))
              (fun x => tmStage4EmitStep.spaceOf x + 4 * (stage4EmitCtxEnc x.1).length +
                2 * (natEnc x.2).length + 4 * (stage4EmitCtxEnc x.1).length +
                2 * (listBitEnc natEnc (stage4EmitOneFn x)).length + 12) ectx l ≤
              8000 * ((Ceo + 1) * ((B2 + 1) * W)) := by
          intro l; induction l with
          | nil => intro _; simp [listScanSpace]
          | cons b l ih =>
            intro hsub
            have hb := hsub b (List.mem_cons_self ..)
            have hs := (hStep2 b hb).2
            have hbL := hBadMemL b hb
            have hEo : (listBitEnc natEnc (stage4EmitOneFn (ectx, b))).length ≤ 16 * ((B2 + 1) * W) := by
              have h1 := (hEmitEach b hb).2.2
              have h2B' : twoB2 = 2 * B2 := by dsimp only [twoB2]; ring
              rw [h2B'] at h1; nlinarith only [h1, hW]
            have hW_BW : W ≤ (B2 + 1) * W := by nlinarith only [hW]
            have h1_BW : 1 ≤ (B2 + 1) * W := by nlinarith only [hW]
            have hBW_C : (B2 + 1) * W ≤ (Ceo + 1) * ((B2 + 1) * W) := Nat.le_mul_of_pos_left _ (by omega)
            have hrec := ih (fun x hx => hsub x (List.mem_cons_of_mem b hx))
            simp only [listScanSpace] at hrec ⊢
            exact max_le (by linarith only [hs, hEctxL, hbL, hEo, hW_BW, h1_BW, hBW_C]) hrec
        exact hgen badBases (fun _ h => h)
      have h1 : 8000 * ((Ceo + 1) * ((B2 + 1) * W)) ≤ 8000 * (Cbase * BS) := by
        have ha : Ceo + 1 ≤ Cbase := by dsimp only [Cbase]; omega
        have hb : (B2 + 1) * W ≤ BS := by
          have hle : (B2 + 1) * W ≤ (numBad + 1) * (B2 + 1) * W := by
            calc (B2 + 1) * W ≤ (numBad + 1) * ((B2 + 1) * W) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
              _ = (numBad + 1) * (B2 + 1) * W := by ring
          omega
        exact Nat.mul_le_mul_left 8000 (Nat.mul_le_mul ha hb)
      linarith only [h0, hScan2L, hp2InL_BS, hEctxL, hS_unif, h1, hNB_BS, hW_QJW, hQJW_BS, hBS_C, h1_BS]
    have hFl2 := hCfl scan2 trivial; dsimp only at hFl2
    have hScan2L_BT : (listBitEnc (listBitEnc natEnc) scan2).length ≤ 40 * BT := by linarith only [hScan2L, hNBW_BT]
    have hScan2L_BS : (listBitEnc (listBitEnc natEnc) scan2).length ≤ 40 * BS := by linarith only [hScan2L, hNB_BS]
    have hFlat2L_BT : (listBitEnc natEnc scan2.flatten).length ≤ 32 * BT := by linarith only [hFlat2L, hNBW_BT]
    have hFlat2L_BS : (listBitEnc natEnc scan2.flatten).length ≤ 32 * BS := by linarith only [hFlat2L, hNB_BS]
    have hCfl_le : Cfl ≤ Cbase := by dsimp only [Cbase]; omega
    have hFl2_t : (tmListFlatten natEnc).timeOf scan2 ≤ 50 * (Cbase * BT) := by
      have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) scan2).length + 1) ≤ Cfl * (41 * BT) :=
        Nat.mul_le_mul_left Cfl (by linarith only [hScan2L_BT, h1_BT])
      have h2 : Cfl * (41 * BT) ≤ 50 * (Cbase * BT) := by
        calc Cfl * (41 * BT) = 41 * (Cfl * BT) := by ring
          _ ≤ 50 * (Cbase * BT) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right BT hCfl_le)
      exact le_trans hFl2.1 (le_trans h1 h2)
    have hFl2_s : (tmListFlatten natEnc).spaceOf scan2 ≤ 50 * (Cbase * BS) := by
      have h1 : Cfl * ((listBitEnc (listBitEnc natEnc) scan2).length + 1) ≤ Cfl * (41 * BS) :=
        Nat.mul_le_mul_left Cfl (by linarith only [hScan2L_BS, h1_BS])
      have h2 : Cfl * (41 * BS) ≤ 50 * (Cbase * BS) := by
        calc Cfl * (41 * BS) = 41 * (Cfl * BS) := by ring
          _ ≤ 50 * (Cbase * BS) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right BS hCfl_le)
      exact le_trans hFl2.2.1 (le_trans h1 h2)
    have ⟨hAll_t, _⟩ := tm_comp_ts _ (tmListFlatten natEnc) p2In hSM2_t hSM2_s hFl2_t hFl2_s hp2InL_BT hScan2L_BT hFlat2L_BT
    have ⟨_, hAll_s⟩ := tm_comp_ts _ (tmListFlatten natEnc) p2In hSM2_t hSM2_s hFl2_t hFl2_s hp2InL_BS hScan2L_BS hFlat2L_BS
    exact ⟨by change (TM2Spec.comp _ (tmListFlatten natEnc)).timeOf p2In ≤ _; linarith only [hAll_t, hBT_C, h1_BT],
           by change (TM2Spec.comp _ (tmListFlatten natEnc)).spaceOf p2In ≤ _; linarith only [hAll_s, hBS_C, h1_BS],
           hFlat2L⟩
  -- 4. Final composition for `tmStage4Companion M`
  let mP := TM2Spec.fst stage4CompParamsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mIE := TM2Spec.snd stage4CompParamsEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))
  let mCtxs := TM2Spec.comp mP (tmStage4BuildCtx M)
  let mFctx := TM2Spec.comp mCtxs (TM2Spec.fst stage4FilterCtxEnc stage4EmitCtxEnc)
  let mEctx := TM2Spec.comp mCtxs (TM2Spec.snd stage4FilterCtxEnc stage4EmitCtxEnc)
  let mX0 := TM2Spec.comp (TM2Spec.comp (TM2Spec.comp (TM2Spec.comp mP
    (TM2Spec.snd (pairBitEnc nat2Enc nat2Enc) (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc))))
    (TM2Spec.snd nat2Enc (pairBitEnc natEnc nat2Enc))) (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mBad := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mFctx mX0) mIE) tmStage4CompPass1
  have ⟨hP_t, hP_s⟩ := tm_fst_ts _ _ q hPL hIEL
  have ⟨hIE_t, hIE_s⟩ := tm_snd_ts _ _ q hPL hIEL
  have hCtxsL : (pairBitEnc stage4FilterCtxEnc stage4EmitCtxEnc (fctx, ectx)).length ≤ 200 * W := by
    rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hCx_t0, _⟩ := tm_comp_ts mP (tmStage4BuildCtx M) q hP_t hP_s hBC_b.1 hBC_b.2 hInL hPL hCtxsL
  have ⟨_, hCx_s0⟩ := tm_comp_ts mP (tmStage4BuildCtx M) q hP_t hP_s hBC_b.1 hBC_b.2 hInL hPL hCtxsL
  have hCx_t : mCtxs.timeOf q ≤ 6 * 10 ^ 7 * BT := by linarith only [hCx_t0, hW_QJW, hQJW_BT, h1_BT]
  have hCx_s : mCtxs.spaceOf q ≤ 2 * 10 ^ 6 * BS := by linarith only [hCx_s0, hW_QJW, hQJW_BS, h1_BS]
  have ⟨hFcf_t, hFcf_s⟩ := tm_fst_ts stage4FilterCtxEnc stage4EmitCtxEnc (fctx, ectx) hFctxL hEctxL
  have ⟨hEcf_t, hEcf_s⟩ := tm_snd_ts stage4FilterCtxEnc stage4EmitCtxEnc (fctx, ectx) hFctxL hEctxL
  have ⟨hFc_t0, hFc_s0⟩ := tm_comp_ts mCtxs (TM2Spec.fst _ _) q hCx_t hCx_s hFcf_t hFcf_s hInL hCtxsL hFctxL
  have ⟨hEc_t0, hEc_s0⟩ := tm_comp_ts mCtxs (TM2Spec.snd _ _) q hCx_t hCx_s hEcf_t hEcf_s hInL hCtxsL hEctxL
  have hFc_t : mFctx.timeOf q ≤ 2 * 10 ^ 8 * BT := by linarith only [hFc_t0, hW_QJW, hQJW_BT, h1_BT]
  have hFc_s : mFctx.spaceOf q ≤ 3 * 10 ^ 6 * BS := by linarith only [hFc_s0, hW_QJW, hQJW_BS, h1_BS]
  have hEc_t : mEctx.timeOf q ≤ 2 * 10 ^ 8 * BT := by linarith only [hEc_t0, hW_QJW, hQJW_BT, h1_BT]
  have hEc_s : mEctx.spaceOf q ≤ 3 * 10 ^ 6 * BS := by linarith only [hEc_s0, hW_QJW, hQJW_BS, h1_BS]
  -- `mX0`
  have hpL_l : (pairBitEnc nat2Enc nat2Enc p.1).length ≤ 50 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hpR_l : (pairBitEnc nat2Enc (pairBitEnc natEnc nat2Enc) p.2).length ≤ 50 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hp21_l : (nat2Enc p.2.1).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hp22_l : (pairBitEnc natEnc nat2Enc p.2.2).length ≤ 25 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have hp222_l : (nat2Enc p.2.2.2).length ≤ 10 * W := by simp only [p, nat2Enc, pairBitEnc_length]; omega
  have ⟨hs1_t, hs1_s⟩ := tm_snd_ts _ _ p hpL_l hpR_l
  have ⟨hs2_t, hs2_s⟩ := tm_snd_ts _ _ p.2 hp21_l hp22_l
  have ⟨hs3_t, hs3_s⟩ := tm_snd_ts natEnc nat2Enc p.2.2 hXL hp222_l
  have ⟨hs4_t, hs4_s⟩ := tm_snd_ts natEnc natEnc p.2.2.2 hLL hx0L
  have ⟨hx1_t, hx1_s⟩ := tm_comp_ts mP (TM2Spec.snd _ _) q hP_t hP_s hs1_t hs1_s hInL hPL hpR_l
  have ⟨hx2_t, hx2_s⟩ := tm_comp_ts _ (TM2Spec.snd _ _) q hx1_t hx1_s hs2_t hs2_s hInL hpR_l hp22_l
  have ⟨hx3_t, hx3_s⟩ := tm_comp_ts _ (TM2Spec.snd _ _) q hx2_t hx2_s hs3_t hs3_s hInL hp22_l hp222_l
  have ⟨hx4_t, hx4_s⟩ := tm_comp_ts _ (TM2Spec.snd _ _) q hx3_t hx3_s hs4_t hs4_s hInL hp222_l hx0L
  have hX0_t : mX0.timeOf q ≤ 10 ^ 5 * (Q * J * W) := by linarith only [hx4_t, hW_QJW, hQJW_pos]
  have hX0_s : mX0.spaceOf q ≤ 2 * 10 ^ 4 * (Q * J * W) := by linarith only [hx4_s, hW_QJW, hQJW_pos]
  -- `mBad`
  have ⟨hFX_t, hFX_s, hFX_o⟩ := tm_pair_ts mFctx mX0 q hFc_t hFc_s hX0_t hX0_s hInL hFctxL hx0L
  have ⟨hP1In_t, hP1In_s, hP1In_o⟩ := tm_pair_ts _ mIE q hFX_t hFX_s hIE_t hIE_s hInL hFX_o hIEL
  have hPass1_eq : (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten = badBases := by
    simpa only [fctx, stage4BuildCtxFn, p, badBases] using
      stage4Filter_eq_badBases (W2 := W2) (X := X) (L := L) hJ hIlen hElen
  have hBadL_BT : (listBitEnc natEnc (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten).length ≤ 4 * BT := by
    rw [hPass1_eq]; linarith only [hBadL, hNBW_BT]
  have hBadL_BS2 : (listBitEnc natEnc (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten).length ≤ 4 * BS := by
    rw [hPass1_eq]; exact hBadL_BS
  have ⟨hBd_t0, _⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mFctx mX0) mIE) tmStage4CompPass1 q
    hP1In_t hP1In_s hP1_b.1 hP1_b.2 hInL hP1In_o hBadL_BT
  have ⟨_, hBd_s0⟩ := tm_comp_ts (TM2Spec.pair (TM2Spec.pair mFctx mX0) mIE) tmStage4CompPass1 q
    hP1In_t hP1In_s hP1_b.1 hP1_b.2 hInL hP1In_o hBadL_BS2
  have hBd_t : mBad.timeOf q ≤ 5 * 10 ^ 9 * (Cbase * BT) := by linarith only [hBd_t0, hW_QJW, hQJW_BT, hBT_C, h1_BT]
  have hBd_s : mBad.spaceOf q ≤ 5 * 10 ^ 7 * (Cbase * BS) := by linarith only [hBd_s0, hW_QJW, hQJW_BS, hBS_C, h1_BS]
  -- Final Pass 2 composition
  have ⟨hEB_t0, _, hEB_oT⟩ := tm_pair_ts mEctx mBad q hEc_t hEc_s hBd_t hBd_s hInL hEctxL hBadL_BT
  have ⟨_, hEB_s0, hEB_oS⟩ := tm_pair_ts mEctx mBad q hEc_t hEc_s hBd_t hBd_s hInL hEctxL hBadL_BS2
  have hEB_arg_eq : (ectx, (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten) = p2In := by
    dsimp only [p2In]; congr 1
  have hP2_t' : tmStage4CompPass2.timeOf (ectx, (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten) ≤
      10 ^ 8 * (Cbase * BT) := by
    rw [hEB_arg_eq]; exact hP2_b.1
  have hP2_s' : tmStage4CompPass2.spaceOf (ectx, (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten) ≤
      10 ^ 6 * (Cbase * BS) := by
    rw [hEB_arg_eq]; exact hP2_b.2.1
  have hOutL_BT : (listBitEnc natEnc (listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) ectx
      (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten).flatten).length ≤ 32 * BT := by
    rw [hPass1_eq]; linarith only [hP2_b.2.2, hNBW_BT]
  have hOutL_BS : (listBitEnc natEnc (listScanMap (fun p : Stage4EmitCtx × ℕ => (p.1, stage4EmitOneFn p)) ectx
      (listScanMap stage4FilterStepFn (fctx, (0, (x0, x0))) (I_vals.zip E_vals)).flatten).flatten).length ≤ 32 * BS := by
    rw [hPass1_eq]; linarith only [hP2_b.2.2, hNB_BS]
  have ⟨hAll_t, _⟩ := tm_comp_ts (TM2Spec.pair mEctx mBad) tmStage4CompPass2 q hEB_t0 hEB_s0 hP2_t' hP2_s' hInL hEB_oT hOutL_BT
  have ⟨_, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mEctx mBad) tmStage4CompPass2 q hEB_t0 hEB_s0 hP2_t' hP2_s' hInL hEB_oS hOutL_BS
  have hdistT : 10 ^ 12 * Cbase * BT = 10 ^ 12 * (Cbase * BT) := by ring
  have hdistS : 10 ^ 12 * Cbase * BS = 10 ^ 12 * (Cbase * BS) := by ring
  refine ⟨?_, ?_⟩
  · dsimp only [tmStage4Companion]
    rw [tmSpecCongr_timeOf]
    linarith only [hAll_t, hdistT, hW_QJW, hQJW_BT, hBT_C, h1_BT]
  · dsimp only [tmStage4Companion]
    rw [tmSpecCongr_spaceOf]
    linarith only [hAll_s, hdistS, hW_QJW, hQJW_BS, hBS_C, h1_BS]

attribute [irreducible] tmStage4EmitStep tmStage4BuildCtx tmStage4CompPass1 tmStage4CompPass2 tmStage4Companion

end PrimeFinTM2.TM2.CompressedConvolution

