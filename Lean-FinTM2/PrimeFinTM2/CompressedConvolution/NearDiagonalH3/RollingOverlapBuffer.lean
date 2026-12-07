import PrimeFinTM2.CompressedConvolution.NearDiagonalH3.DyadicStageTwoAssembly
import PrimeFinTM2.CompressedConvolution.Generators.ShiftedSquareListsAndDiagonalPairs
import PrimeFinTM2.CompressedConvolution.SingleConvolution.ChannelLoopAndTopLevelBounds

/-!
# `H₃` Dyadic Rolling Overlap Buffer and Clip/Pad

Supporting TM2 infrastructure for the `H₃` near-diagonal off-diagonal machine (`OffDiagonalEvaluation.lean`):
1. **3-Chunk Rolling Overlap XOR Buffer (`rollingFold4ChunksFn`, `tmRollingFold4Chunks`)**:
   Streams `m` bit-vectors of length `4 * c` shifted by `c` bits each through a 3-chunk rolling
   XOR state `(c0, (c1, c2))` (flushed via 3 appended zero vectors of length `4 * c`), plus
   `tmBoolClipPad` for clipping/padding to `[X, X + L)`.
-/

namespace PrimeFinTM2.TM2.CompressedConvolution

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields
open Computability

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmNatShiftL tmRange
  tmListScanMap tmListFlatten tmReplicate tmListSlice tmListRev tmZipList
  tmFloydTransposeTyped tmListFoldl tmListMap

/-! ## Local Encoding & Projection Helpers -/

private lemma fst_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).timeOf p ≤ 4 * L + 10 := by
  rw [tm2Spec_fst_timeOf, pairBitEnc_length] at *; omega

private lemma fst_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.fst ea eb).spaceOf p ≤ 3 * L + 6 := by
  rw [tm2Spec_fst_spaceOf, pairBitEnc_length] at *; omega

private lemma snd_t {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).timeOf p ≤ 4 * L + 10 := by
  rw [tm2Spec_snd_timeOf, pairBitEnc_length] at *; omega

private lemma snd_s {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {p : α × β} {L : ℕ}
    (hL : (pairBitEnc ea eb p).length ≤ L) :
    (TM2Spec.snd ea eb).spaceOf p ≤ 3 * L + 6 := by
  rw [tm2Spec_snd_spaceOf, pairBitEnc_length] at *; omega

private lemma listBitEnc_bound_le {α : Type} (ea : α → List Bool) {xs : List α} {W : ℕ}
    (h : ∀ x ∈ xs, (ea x).length ≤ W) :
    (listBitEnc ea xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    nlinarith only [hx, hr]

private lemma listBitEnc_bool_len (bs : List Bool) :
    (listBitEnc boolBitEnc bs).length = 4 * bs.length := by
  induction bs with
  | nil => simp [listBitEnc]
  | cons b rest ih =>
    simp only [listBitEnc, boolBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    omega

/-! ## Section 1: 3-Chunk Rolling Overlap XOR Buffer & Clip/Pad -/

/-- State `(c, (c0, (c1, c2)))` for the 3-chunk rolling overlap XOR buffer. -/
abbrev Roll4St := ℕ × (List Bool × (List Bool × List Bool))
abbrev roll4StEnc : Roll4St → List Bool :=
  pairBitEnc natEnc (pairBitEnc (listBitEnc boolBitEnc)
    (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)))

/-- Single step of the 3-chunk rolling XOR buffer on a length-`4 * c` bit vector `v`. -/
def roll4StepFn (p : Roll4St × List Bool) : Roll4St × List Bool :=
  let c := p.1.1
  let c0 := p.1.2.1; let c1 := p.1.2.2.1; let c2 := p.1.2.2.2
  let v := p.2
  let a0 := (v.drop 0).take c
  let a1 := (v.drop c).take c
  let a2 := (v.drop (c + c)).take c
  let a3 := (v.drop (c + c + c)).take c
  ((c, (xorBoolLists (c1, a1), (xorBoolLists (c2, a2), a3))), xorBoolLists (c0, a0))

/-- Fold a list of length-`(4 * c)` bit vectors shifted by `c` bits each into a single
length-`((vecs.length + 3) * c)` bit vector (flushing the 3 trailing chunks with 3 zero vectors). -/
def rollingFold4ChunksFn (p : ℕ × List (List Bool)) : List Bool :=
  let c := p.1; let vecs := p.2
  let zc := List.replicate c false
  let z4 := List.replicate (c + c + c + c) false
  (listScanMap roll4StepFn (c, (zc, (zc, zc))) (vecs ++ [z4, z4, z4])).flatten

/-! ### Pure Correctness of `rollingFold4ChunksFn` and `stage4ClipPadFn` -/

private lemma roll4Step_out_len {c : ℕ} {c0 c1 c2 v : List Bool}
    (h0 : c0.length = c) (h1 : c1.length = c) (h2 : c2.length = c) (hv : v.length = 4 * c) :
    let r := roll4StepFn ((c, (c0, (c1, c2))), v)
    r.1.1 = c ∧ r.1.2.1.length = c ∧ r.1.2.2.1.length = c ∧ r.1.2.2.2.length = c ∧ r.2.length = c := by
  dsimp only [roll4StepFn]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp [xorBoolLists_length, h0, h1, h2, hv] <;> omega

private lemma roll4_scan_spec (c : ℕ) :
    ∀ (xs : List (List Bool)) (c0 c1 c2 : List Bool),
      c0.length = c → c1.length = c → c2.length = c →
      (∀ v ∈ xs, v.length = 4 * c) →
      let res := listScanMap roll4StepFn (c, (c0, (c1, c2))) xs
      res.length = xs.length ∧
      (∀ r ∈ res, r.length = c) ∧
      ∀ (k : ℕ), k < xs.length → ∀ (r : ℕ), r < c →
        (res.getD k []).getD r false =
          let initBit := if k = 0 then c0.getD r false else if k = 1 then c1.getD r false
            else if k = 2 then c2.getD r false else false
          let vBit := (Finset.range xs.length).fold xor false fun w =>
            if w ≤ k ∧ k < w + 4 then (xs.getD w []).getD ((k - w) * c + r) false else false
          xor initBit vBit := by
  intro xs
  induction xs with
  | nil =>
    intro c0 c1 c2 _ _ _ _
    simp [listScanMap]
  | cons v rest ih =>
    intro c0 c1 c2 h0 h1 h2 hvs
    have hv : v.length = 4 * c := hvs v List.mem_cons_self
    have hrest : ∀ u ∈ rest, u.length = 4 * c := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    have hst := roll4Step_out_len h0 h1 h2 hv
    set a0 := (v.drop 0).take c
    set a1 := (v.drop c).take c
    set a2 := (v.drop (c + c)).take c
    set a3 := (v.drop (c + c + c)).take c
    have ha0L : a0.length = c := by simp [a0, hv]; omega
    have ha1L : a1.length = c := by simp [a1, hv]; omega
    have ha2L : a2.length = c := by simp [a2, hv]; omega
    have ha3L : a3.length = c := by simp [a3, hv]; omega
    have ha_get : ∀ (j r : ℕ), j < 4 → r < c →
        ((v.drop (j * c)).take c).getD r false = v.getD (j * c + r) false := fun j r hj hr => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    have hsub := ih (xorBoolLists (c1, a1)) (xorBoolLists (c2, a2)) a3 hst.2.1 hst.2.2.1 hst.2.2.2.1 hrest
    dsimp only [a0, a1, a2, a3] at hsub ⊢
    rw [listScanMap]; dsimp only [roll4StepFn]
    refine ⟨by simp [hsub.1], ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
      · exact hst.2.2.2.2
      · exact hsub.2.1 r hr'
    · intro k hk r hr
      -- Split `Finset.range (rest.length + 1)` into `0` and `w + 1`:
      have hfold_split : ∀ (f : ℕ → Bool),
          (Finset.range (rest.length + 1)).fold xor false f =
            xor (f 0) ((Finset.range rest.length).fold xor false (fun w => f (w + 1))) := by
        intro f
        have h1 : Finset.range (rest.length + 1) = insert 0 ((Finset.range rest.length).image (· + 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          cases x with
          | zero => simp
          | succ y => simp
        rw [h1, Finset.fold_insert (by simp), Finset.fold_image (fun a _ b _ hab => Nat.add_right_cancel hab)]
        rfl
      rw [List.length_cons, hfold_split]
      cases k with
      | zero =>
        have hrest0 : ((Finset.range rest.length).fold xor false fun w =>
            if w + 1 ≤ 0 ∧ 0 < w + 1 + 4 then ((v :: rest).getD (w + 1) []).getD ((0 - (w + 1)) * c + r) false else false) = false := by
          have : ∀ w ∈ Finset.range rest.length,
              (if w + 1 ≤ 0 ∧ 0 < w + 1 + 4 then ((v :: rest).getD (w + 1) []).getD ((0 - (w + 1)) * c + r) false else false) = false := by
            intro w _; simp
          calc _ = (Finset.range rest.length).fold xor false (fun _ => false) := Finset.fold_congr this
            _ = false := by
              clear this; induction rest.length with
              | zero => simp
              | succ n ihn => rw [Finset.range_add_one, Finset.fold_insert (by simp), ihn]; rfl
        rw [hrest0, Bool.xor_false]
        simp only [List.getD_cons_zero, ↓reduceIte, le_refl, Nat.zero_lt_succ, and_self, Nat.sub_zero,
          Nat.zero_mul, zero_add]
        rw [xorBoolLists_getD _ _ r (by rw [h0]; exact hr) (by rw [ha0L]; exact hr)]
        have h0' := ha_get 0 r (by decide) hr; simp only [Nat.zero_mul, zero_add] at h0'
        rw [h0']
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        simp only [List.getD_cons_succ]
        have hrec := hsub.2.2 k' hk' r hr
        rw [hrec]
        have htail_eq :
            ((Finset.range rest.length).fold xor false fun w =>
              if w + 1 ≤ k' + 1 ∧ k' + 1 < w + 1 + 4 then (rest.getD w []).getD ((k' + 1 - (w + 1)) * c + r) false else false) =
            ((Finset.range rest.length).fold xor false fun w =>
              if w ≤ k' ∧ k' < w + 4 then (rest.getD w []).getD ((k' - w) * c + r) false else false) := by
          refine Finset.fold_congr fun w _ => ?_
          have hiff : (w + 1 ≤ k' + 1 ∧ k' + 1 < w + 1 + 4) ↔ (w ≤ k' ∧ k' < w + 4) := by omega
          have hsub' : k' + 1 - (w + 1) = k' - w := by omega
          simp only [hiff, hsub']
        rw [htail_eq]
        set tailB := (Finset.range rest.length).fold xor false fun w =>
          if w ≤ k' ∧ k' < w + 4 then (rest.getD w []).getD ((k' - w) * c + r) false else false
        rcases k' with _ | _ | _ | k3
        · -- k = 1 (k' = 0)
          simp only [List.getD_cons_zero, Nat.zero_add, ↓reduceIte, one_ne_zero,
            Nat.zero_le, show 1 < 0 + 4 by decide, and_self, Nat.sub_zero, one_mul]
          rw [xorBoolLists_getD _ _ r (by rw [h1]; exact hr) (by rw [ha1L]; exact hr)]
          have h1' := ha_get 1 r (by decide) hr; simp only [one_mul] at h1'
          rw [h1']; cases c1.getD r false <;> cases v.getD (c + r) false <;> cases tailB <;> rfl
        · -- k = 2 (k' = 1)
          simp only [List.getD_cons_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff,
            Nat.zero_le, show 2 < 0 + 4 by decide, and_self, Nat.sub_zero]
          rw [xorBoolLists_getD _ _ r (by rw [h2]; exact hr) (by rw [ha2L]; exact hr)]
          have h2' := ha_get 2 r (by decide) hr; rw [show 2 * c = c + c by ring] at h2'
          rw [show 2 * c = c + c by ring, h2']
          cases c2.getD r false <;> cases v.getD (c + c + r) false <;> cases tailB <;> rfl
        · -- k = 3 (k' = 2)
          simp only [List.getD_cons_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff,
            Nat.zero_le, show 3 < 0 + 4 by decide, and_self, Nat.sub_zero]
          have h3' := ha_get 3 r (by decide) hr; rw [show 3 * c = c + c + c by ring] at h3'
          rw [show 3 * c = c + c + c by ring, h3']
          cases v.getD (c + c + c + r) false <;> cases tailB <;> rfl
        · -- k ≥ 4 (k' = k3 + 3)
          have hne0 : k3 + 3 ≠ 0 := by omega
          have hne1 : k3 + 3 ≠ 1 := by omega
          have hne2 : k3 + 3 ≠ 2 := by omega
          have hne0' : k3 + 4 ≠ 0 := by omega
          have hne1' : k3 + 4 ≠ 1 := by omega
          have hne2' : k3 + 4 ≠ 2 := by omega
          have hge4 : ¬ (k3 + 4 < 0 + 4) := by omega
          simp only [hne0, hne1, hne2, hne0', hne1', hne2', hge4, ↓reduceIte, and_false, Bool.false_xor]

theorem rollingFold4Chunks_length (c : ℕ) (vecs : List (List Bool))
    (hv : ∀ v ∈ vecs, v.length = 4 * c) :
    (rollingFold4ChunksFn (c, vecs)).length = (vecs.length + 3) * c := by
  unfold rollingFold4ChunksFn
  set zc := List.replicate c false
  set z4 := List.replicate (c + c + c + c) false
  have hvs : ∀ v ∈ vecs ++ [z4, z4, z4], v.length = 4 * c := by
    intro v hvm; rcases List.mem_append.mp hvm with h1 | h2
    · exact hv v h1
    · rcases List.mem_cons.mp h2 with rfl | h2
      · simp [z4]; omega
      · rcases List.mem_cons.mp h2 with rfl | h2
        · simp [z4]; omega
        · rcases List.mem_singleton.mp h2 with rfl; simp [z4]; omega
  have hsc := roll4_scan_spec c (vecs ++ [z4, z4, z4]) zc zc zc (by simp [zc]) (by simp [zc]) (by simp [zc]) hvs
  dsimp only at hsc
  set res := listScanMap roll4StepFn (c, (zc, (zc, zc))) (vecs ++ [z4, z4, z4])
  have hmap : res.map List.length = List.replicate (vecs.length + 3) c := by
    refine List.ext_getElem (by simp [hsc.1]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_replicate]
    exact hsc.2.1 _ (List.getElem_mem _)
  rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]

theorem rollingFold4Chunks_getD {c : ℕ} (hc : 1 ≤ c) (vecs : List (List Bool))
    (hv : ∀ v ∈ vecs, v.length = 4 * c) (p : ℕ) (hp : p < (vecs.length + 3) * c) :
    (rollingFold4ChunksFn (c, vecs)).getD p false =
      (Finset.range vecs.length).fold xor false fun w =>
        if w * c ≤ p ∧ p < (w + 4) * c then (vecs.getD w []).getD (p - w * c) false else false := by
  unfold rollingFold4ChunksFn
  set zc := List.replicate c false
  set z4 := List.replicate (c + c + c + c) false
  set xs := vecs ++ [z4, z4, z4]
  have hvs : ∀ v ∈ xs, v.length = 4 * c := by
    intro v hvm; rcases List.mem_append.mp hvm with h1 | h2
    · exact hv v h1
    · rcases List.mem_cons.mp h2 with rfl | h2
      · simp [z4]; omega
      · rcases List.mem_cons.mp h2 with rfl | h2
        · simp [z4]; omega
        · rcases List.mem_singleton.mp h2 with rfl; simp [z4]; omega
  have hsc := roll4_scan_spec c xs zc zc zc (by simp [zc]) (by simp [zc]) (by simp [zc]) hvs
  dsimp only at hsc
  set res := listScanMap roll4StepFn (c, (zc, (zc, zc))) xs
  set k := p / c; set r := p % c
  have hr : r < c := Nat.mod_lt p hc
  have hk : k < vecs.length + 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)
  have hk_xs : k < xs.length := by simp [xs]; exact hk
  have hp_eq : p = k * c + r := by rw [mul_comm, Nat.div_add_mod]
  -- Helper: `(res.flatten).getD (k * c + r) false = (res.getD k []).getD r false` when every chunk has length `c`:
  have hflat_getD : ∀ (ls : List (List Bool)) (k0 r0 : ℕ),
      (∀ row ∈ ls, row.length = c) → k0 < ls.length → r0 < c →
      ls.flatten.getD (k0 * c + r0) false = (ls.getD k0 []).getD r0 false := by
    intro ls; induction ls with
    | nil => intro _ _ _ h _; simp at h
    | cons hd tl ih =>
      intro k0 r0 hall hk0 hr0
      have hhd : hd.length = c := hall hd List.mem_cons_self
      cases k0 with
      | zero =>
        simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hhd]; exact hr0), ← List.getD_eq_getElem?_getD]
      | succ k' =>
        simp only [List.flatten_cons, List.getD_cons_succ]
        rw [show (k' + 1) * c + r0 = c + (k' * c + r0) by ring]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hhd]; omega)]
        rw [hhd, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        exact ih k' r0 (fun u hu => hall u (List.mem_cons_of_mem hd hu)) (by simpa using hk0) hr0
  rw [hp_eq, hflat_getD res k r hsc.2.1 (by rw [hsc.1]; exact hk_xs) hr]
  rw [hsc.2.2 k hk_xs r hr]
  have hinit0 : (if k = 0 then zc.getD r false else if k = 1 then zc.getD r false else if k = 2 then zc.getD r false else false) = false := by
    have hzr : zc.getD r false = false := by
      dsimp only [zc]; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hr]
    rw [hzr]; simp
  rw [hinit0, Bool.false_xor]
  -- Drop the 3 zero-padding vectors from the `Finset.range (vecs.length + 3)` fold:
  have hxsL : xs.length = vecs.length + 3 := by simp [xs]
  rw [hxsL]
  have hsplit_range : ∀ (n m : ℕ) (f : ℕ → Bool),
      (∀ w, n ≤ w → w < n + m → f w = false) →
      (Finset.range (n + m)).fold xor false f = (Finset.range n).fold xor false f := by
    intro n m f hzero
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Finset.range_add_one, Finset.fold_insert (by simp)]
      rw [hzero (n + m) (by omega) (by omega), Bool.false_xor]
      exact ih (fun w hw1 hw2 => hzero w hw1 (by omega))
  rw [hsplit_range vecs.length 3 _ (fun w hw1 hw2 => by
    split_ifs with hcnd
    · have hget : xs.getD w [] = z4 := by
        dsimp only [xs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hw1]
        have hsub : w - vecs.length < 3 := by omega
        rcases hsub_eq : w - vecs.length with _ | _ | _ | n
        · simp
        · simp
        · simp
        · omega
      rw [hget]
      rw [List.getD_eq_getElem?_getD]
      by_cases hlt : (k - w) * c + r < (c + c + c + c)
      · simp [z4, hlt]
      · rw [List.getElem?_eq_none (by simp [z4]; omega)]; rfl
    · rfl)]
  refine Finset.fold_congr fun w hw => ?_
  have hw_lt : w < vecs.length := Finset.mem_range.mp hw
  have hget : xs.getD w [] = vecs.getD w [] := by
    dsimp only [xs]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hw_lt, ← List.getD_eq_getElem?_getD]
  have hiff : (w ≤ k ∧ k < w + 4) ↔ (w * c ≤ k * c + r ∧ k * c + r < (w + 4) * c) := by
    constructor
    · rintro ⟨h1, h2⟩
      have ha : w * c ≤ k * c := Nat.mul_le_mul_right c h1
      have hb : (k + 1) * c ≤ (w + 4) * c := Nat.mul_le_mul_right c h2
      have hkc : (k + 1) * c = k * c + c := by ring
      omega
    · rintro ⟨h1, h2⟩
      have h1' : w ≤ k := by
        by_contra hlt; push Not at hlt
        have : (k + 1) * c ≤ w * c := Nat.mul_le_mul_right c hlt
        have hkc : (k + 1) * c = k * c + c := by ring
        omega
      have h2' : k < w + 4 := by
        by_contra hge; push Not at hge
        have : (w + 4) * c ≤ k * c := Nat.mul_le_mul_right c hge
        omega
      exact ⟨h1', h2'⟩
  by_cases hwk : w ≤ k ∧ k < w + 4
  · have hwk' := hiff.mp hwk
    split_ifs
    rw [hget]
    have hidx : (k - w) * c + r = k * c + r - w * c := by
      have : w * c ≤ k * c := Nat.mul_le_mul_right c hwk.1
      rw [Nat.sub_mul]; omega
    rw [hidx]
  · have hwk' : ¬ (w * c ≤ k * c + r ∧ k * c + r < (w + 4) * c) := fun h => hwk (hiff.mpr h)
    split_ifs; rfl

lemma stage4ClipPad_length_pub (shift numW1 : ℕ) (bits : List Bool) :
    (stage4ClipPadFn ((shift, numW1), bits)).length = numW1 := by
  unfold stage4ClipPadFn; simp

lemma stage4ClipPad_getD_pub (shift numW1 : ℕ) (bits : List Bool) (i : ℕ) (hi : i < numW1) :
    (stage4ClipPadFn ((shift, numW1), bits)).getD i false = bits.getD (shift + i) false := by
  unfold stage4ClipPadFn
  set sl := (bits.drop shift).take numW1
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < sl.length
  · rw [List.getElem?_append_left h, List.getElem?_take_of_lt hi, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_right (by omega)]
    have hlt2 : i - sl.length < numW1 - sl.length := by omega
    simp only [List.getElem?_replicate, hlt2, ↓reduceIte, Option.getD_some]
    have hge : bits.length ≤ shift + i := by
      have hsl : sl.length = min numW1 (bits.length - shift) := by simp [sl]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl

/-! ### TM2 Machines for `roll4StepFn`, `rollingFold4ChunksFn`, and `stage4ClipPadFn` -/

noncomputable def tmRoll4Step :
    TM2Spec (pairBitEnc roll4StEnc (listBitEnc boolBitEnc))
      (pairBitEnc roll4StEnc (listBitEnc boolBitEnc)) roll4StepFn :=
  let eIn := pairBitEnc roll4StEnc (listBitEnc boolBitEnc)
  let mSt := TM2Spec.fst roll4StEnc (listBitEnc boolBitEnc)
  let mV := TM2Spec.snd roll4StEnc (listBitEnc boolBitEnc)
  let mC := TM2Spec.comp mSt (TM2Spec.fst natEnc _)
  let mCs := TM2Spec.comp mSt (TM2Spec.snd natEnc _)
  let mC0 := TM2Spec.comp mCs (TM2Spec.fst (listBitEnc boolBitEnc) _)
  let mC12 := TM2Spec.comp mCs (TM2Spec.snd (listBitEnc boolBitEnc) _)
  let mC1 := TM2Spec.comp mC12 (TM2Spec.fst (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
  let mC2 := TM2Spec.comp mC12 (TM2Spec.snd (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
  let m0 := TM2Spec.const eIn natEnc 0
  let m2C := TM2Spec.comp (TM2Spec.pair mC mC) tmNatAdd
  let m3C := TM2Spec.comp (TM2Spec.pair m2C mC) tmNatAdd
  let mCV := TM2Spec.pair mC mV
  let mA0 := TM2Spec.comp (TM2Spec.pair m0 mCV) (tmListSlice boolBitEnc)
  let mA1 := TM2Spec.comp (TM2Spec.pair mC mCV) (tmListSlice boolBitEnc)
  let mA2 := TM2Spec.comp (TM2Spec.pair m2C mCV) (tmListSlice boolBitEnc)
  let mA3 := TM2Spec.comp (TM2Spec.pair m3C mCV) (tmListSlice boolBitEnc)
  let mOut := TM2Spec.comp (TM2Spec.pair mC0 mA0) tmXorBoolLists
  let mN1 := TM2Spec.comp (TM2Spec.pair mC1 mA1) tmXorBoolLists
  let mN2 := TM2Spec.comp (TM2Spec.pair mC2 mA2) tmXorBoolLists
  let mNewSt := TM2Spec.pair mC (TM2Spec.pair mN1 (TM2Spec.pair mN2 mA3))
  tmSpecCongr (TM2Spec.pair mNewSt mOut) (fun _ => rfl)

attribute [irreducible] tmRoll4Step

set_option maxHeartbeats 600000 in
lemma tmRoll4Step_bounds :
    ∃ C : ℕ, ∀ (c W : ℕ) (c0 c1 c2 v : List Bool),
      1 ≤ W → (natEnc c).length ≤ W →
      c0.length = c → c1.length = c → c2.length = c → v.length = 4 * c →
      let inp : Roll4St × List Bool := ((c, (c0, (c1, c2))), v)
      tmRoll4Step.timeOf inp ≤ C * (c + W) ∧
      tmRoll4Step.spaceOf inp ≤ C * (c + W) := by
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  set C0 := Cx + 20
  have hCx_le : Cx ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 8 * C0, fun c W c0 c1 c2 v hW hcW h0 h1 h2 hv => ?_⟩
  set st : Roll4St := (c, (c0, (c1, c2)))
  set inp : Roll4St × List Bool := (st, v)
  set S := c + W
  have h1_S : 1 ≤ S := by dsimp only [S]; omega
  have h0L : (natEnc 0).length ≤ W := by rw [natEnc_length]; simp
  have h2cL : (natEnc (c + c)).length ≤ 3 * W := by
    rw [natEnc_length]; rw [natEnc_length] at hcW
    have hlt : c + c < 2 ^ (c.size + 1) := by have := Nat.lt_size_self c; rw [pow_succ]; omega
    have := Nat.size_le.mpr hlt; omega
  have h3cL : (natEnc (c + c + c)).length ≤ 3 * W := by
    rw [natEnc_length]; rw [natEnc_length] at hcW
    have hlt : c + c + c < 2 ^ (c.size + 2) := by have := Nat.lt_size_self c; rw [pow_add]; omega
    have := Nat.size_le.mpr hlt; omega
  have hc0L : (listBitEnc boolBitEnc c0).length ≤ 4 * S := by rw [listBitEnc_bool_len, h0]; omega
  have hc1L : (listBitEnc boolBitEnc c1).length ≤ 4 * S := by rw [listBitEnc_bool_len, h1]; omega
  have hc2L : (listBitEnc boolBitEnc c2).length ≤ 4 * S := by rw [listBitEnc_bool_len, h2]; omega
  have hvL : (listBitEnc boolBitEnc v).length ≤ 16 * S := by rw [listBitEnc_bool_len, hv]; omega
  have hc12L : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (c1, c2)).length ≤ 14 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hcsL : (pairBitEnc (listBitEnc boolBitEnc) (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) (c0, (c1, c2))).length ≤ 24 * S := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hstL : (roll4StEnc st).length ≤ 30 * S := by
    dsimp only [roll4StEnc, st]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc roll4StEnc (listBitEnc boolBitEnc) inp).length ≤ 80 * S := by
    dsimp only [inp]; rw [pairBitEnc_length]; dsimp only; omega
  have haL : ∀ k, (listBitEnc boolBitEnc ((v.drop k).take c)).length ≤ 4 * S := fun k => by
    rw [listBitEnc_bool_len]; simp; omega
  have hxorL : ∀ a b : List Bool, a.length = c → b.length ≤ c →
      (listBitEnc boolBitEnc (xorBoolLists (a, b))).length ≤ 4 * S := fun a b ha hb => by
    rw [listBitEnc_bool_len, xorBoolLists_length, ha]; omega
  let eIn := pairBitEnc roll4StEnc (listBitEnc boolBitEnc)
  let mSt := TM2Spec.fst roll4StEnc (listBitEnc boolBitEnc)
  let mV := TM2Spec.snd roll4StEnc (listBitEnc boolBitEnc)
  let mC := TM2Spec.comp mSt (TM2Spec.fst natEnc _)
  let mCs := TM2Spec.comp mSt (TM2Spec.snd natEnc _)
  let mC0 := TM2Spec.comp mCs (TM2Spec.fst (listBitEnc boolBitEnc) _)
  let mC12 := TM2Spec.comp mCs (TM2Spec.snd (listBitEnc boolBitEnc) _)
  let mC1 := TM2Spec.comp mC12 (TM2Spec.fst (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
  let mC2 := TM2Spec.comp mC12 (TM2Spec.snd (listBitEnc boolBitEnc) (listBitEnc boolBitEnc))
  let m0 := TM2Spec.const eIn natEnc 0
  let m2C := TM2Spec.comp (TM2Spec.pair mC mC) tmNatAdd
  let m3C := TM2Spec.comp (TM2Spec.pair m2C mC) tmNatAdd
  let mCV := TM2Spec.pair mC mV
  let mA0 := TM2Spec.comp (TM2Spec.pair m0 mCV) (tmListSlice boolBitEnc)
  let mA1 := TM2Spec.comp (TM2Spec.pair mC mCV) (tmListSlice boolBitEnc)
  let mA2 := TM2Spec.comp (TM2Spec.pair m2C mCV) (tmListSlice boolBitEnc)
  let mA3 := TM2Spec.comp (TM2Spec.pair m3C mCV) (tmListSlice boolBitEnc)
  let mOut := TM2Spec.comp (TM2Spec.pair mC0 mA0) tmXorBoolLists
  let mN1 := TM2Spec.comp (TM2Spec.pair mC1 mA1) tmXorBoolLists
  let mN2 := TM2Spec.comp (TM2Spec.pair mC2 mA2) tmXorBoolLists
  let mNewSt := TM2Spec.pair mC (TM2Spec.pair mN1 (TM2Spec.pair mN2 mA3))
  have hSt_t : mSt.timeOf inp ≤ 350 * S := le_trans (fst_t hInL) (by omega)
  have hSt_s : mSt.spaceOf inp ≤ 260 * S := le_trans (fst_s hInL) (by omega)
  have hV_t : mV.timeOf inp ≤ 350 * S := le_trans (snd_t hInL) (by omega)
  have hV_s : mV.spaceOf inp ≤ 260 * S := le_trans (snd_s hInL) (by omega)
  have ⟨hC_t0, hC_s0⟩ := tm_comp_ts mSt (TM2Spec.fst natEnc _) inp hSt_t hSt_s
    (le_trans (fst_t hstL) (by omega) : _ ≤ 130 * S) (le_trans (fst_s hstL) (by omega) : _ ≤ 100 * S)
    hInL hstL (by omega : (natEnc c).length ≤ S)
  have hC_t : mC.timeOf inp ≤ 2000 * S := le_trans hC_t0 (by omega)
  have hC_s : mC.spaceOf inp ≤ 1000 * S := le_trans hC_s0 (by omega)
  have ⟨hCs_t0, hCs_s0⟩ := tm_comp_ts mSt (TM2Spec.snd natEnc _) inp hSt_t hSt_s
    (le_trans (snd_t hstL) (by omega) : _ ≤ 130 * S) (le_trans (snd_s hstL) (by omega) : _ ≤ 100 * S)
    hInL hstL hcsL
  have hCs_t : mCs.timeOf inp ≤ 2000 * S := le_trans hCs_t0 (by omega)
  have hCs_s : mCs.spaceOf inp ≤ 1000 * S := le_trans hCs_s0 (by omega)
  have ⟨hC0_t0, hC0_s0⟩ := tm_comp_ts mCs (TM2Spec.fst (listBitEnc boolBitEnc) _) inp hCs_t hCs_s
    (le_trans (fst_t hcsL) (by omega) : _ ≤ 110 * S) (le_trans (fst_s hcsL) (by omega) : _ ≤ 80 * S)
    hInL hcsL hc0L
  have hC0_t : mC0.timeOf inp ≤ 6000 * S := le_trans hC0_t0 (by omega)
  have hC0_s : mC0.spaceOf inp ≤ 2000 * S := le_trans hC0_s0 (by omega)
  have ⟨hC12_t0, hC12_s0⟩ := tm_comp_ts mCs (TM2Spec.snd (listBitEnc boolBitEnc) _) inp hCs_t hCs_s
    (le_trans (snd_t hcsL) (by omega) : _ ≤ 110 * S) (le_trans (snd_s hcsL) (by omega) : _ ≤ 80 * S)
    hInL hcsL hc12L
  have hC12_t : mC12.timeOf inp ≤ 6000 * S := le_trans hC12_t0 (by omega)
  have hC12_s : mC12.spaceOf inp ≤ 2000 * S := le_trans hC12_s0 (by omega)
  have ⟨hC1_t0, hC1_s0⟩ := tm_comp_ts mC12 (TM2Spec.fst (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) inp hC12_t hC12_s
    (le_trans (fst_t hc12L) (by omega) : _ ≤ 70 * S) (le_trans (fst_s hc12L) (by omega) : _ ≤ 50 * S)
    hInL hc12L hc1L
  have hC1_t : mC1.timeOf inp ≤ 15000 * S := le_trans hC1_t0 (by omega)
  have hC1_s : mC1.spaceOf inp ≤ 4000 * S := le_trans hC1_s0 (by omega)
  have ⟨hC2_t0, hC2_s0⟩ := tm_comp_ts mC12 (TM2Spec.snd (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) inp hC12_t hC12_s
    (le_trans (snd_t hc12L) (by omega) : _ ≤ 70 * S) (le_trans (snd_s hc12L) (by omega) : _ ≤ 50 * S)
    hInL hc12L hc2L
  have hC2_t : mC2.timeOf inp ≤ 15000 * S := le_trans hC2_t0 (by omega)
  have hC2_s : mC2.spaceOf inp ≤ 4000 * S := le_trans hC2_s0 (by omega)
  have ⟨h0_t, h0_s⟩ := tm_const_ts eIn natEnc 0 inp hInL (by omega : (natEnc 0).length ≤ S)
  have ⟨h2CP_t, h2CP_s, h2CP_o⟩ := tm_pair_ts mC mC inp hC_t hC_s hC_t hC_s hInL (by omega : (natEnc c).length ≤ S) (by omega : (natEnc c).length ≤ S)
  have ⟨h2C_t0, h2C_s0⟩ := tm_comp_ts (TM2Spec.pair mC mC) tmNatAdd inp h2CP_t h2CP_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mC, mSt, inp, st]; omega) : _ ≤ 100 * S)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mC, mSt, inp, st]; omega) : _ ≤ 100 * S)
    hInL h2CP_o (by dsimp only [mC, mSt, inp, st]; omega : _ ≤ 3 * S)
  have h2C_t : m2C.timeOf inp ≤ 30000 * S := le_trans h2C_t0 (by omega)
  have h2C_s : m2C.spaceOf inp ≤ 4000 * S := le_trans h2C_s0 (by omega)
  have ⟨h3CP_t, h3CP_s, h3CP_o⟩ := tm_pair_ts m2C mC inp h2C_t h2C_s hC_t hC_s hInL (by dsimp only [mC, mSt, inp, st]; omega : _ ≤ 3 * S) (by omega : (natEnc c).length ≤ S)
  have ⟨h3C_t0, h3C_s0⟩ := tm_comp_ts (TM2Spec.pair m2C mC) tmNatAdd inp h3CP_t h3CP_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [m2C, mC, mSt, inp, st]; omega) : _ ≤ 150 * S)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [m2C, mC, mSt, inp, st]; omega) : _ ≤ 150 * S)
    hInL h3CP_o (by dsimp only [m2C, mC, mSt, inp, st]; omega : _ ≤ 3 * S)
  have h3C_t : m3C.timeOf inp ≤ 150000 * S := le_trans h3C_t0 (by omega)
  have h3C_s : m3C.spaceOf inp ≤ 12000 * S := le_trans h3C_s0 (by omega)
  have ⟨hCV_t0, hCV_s0, hCV_o⟩ := tm_pair_ts mC mV inp hC_t hC_s hV_t hV_s hInL (by omega : (natEnc c).length ≤ S) hvL
  have hCV_t : mCV.timeOf inp ≤ 10000 * S := le_trans hCV_t0 (by omega)
  have hCV_s : mCV.spaceOf inp ≤ 3000 * S := le_trans hCV_s0 (by omega)
  have hsl_ts : ∀ (off : ℕ), off ≤ 3 * c → (natEnc off).length ≤ 3 * W →
      (tmListSlice boolBitEnc).timeOf (off, (c, v)) ≤ 1500 * S ∧
      (tmListSlice boolBitEnc).spaceOf (off, (c, v)) ≤ 400 * S := fun off hoff hoffL => by
    have ht := tmListSlice_timeOf_le boolBitEnc (off, (c, v)); dsimp only at ht
    have hs := tmListSlice_spaceOf_le boolBitEnc (off, (c, v)); dsimp only at hs
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have ⟨hA0P_t, hA0P_s, hA0P_o⟩ := tm_pair_ts m0 mCV inp h0_t h0_s hCV_t hCV_s hInL (by omega : (natEnc 0).length ≤ S) hCV_o
  have ⟨hA0_t0, hA0_s0⟩ := tm_comp_ts (TM2Spec.pair m0 mCV) (tmListSlice boolBitEnc) inp hA0P_t hA0P_s
    (hsl_ts 0 (by omega) (by omega)).1 (hsl_ts 0 (by omega) (by omega)).2 hInL hA0P_o (haL 0)
  have hA0_t : mA0.timeOf inp ≤ 80000 * S := le_trans hA0_t0 (by omega)
  have hA0_s : mA0.spaceOf inp ≤ 12000 * S := le_trans hA0_s0 (by omega)
  have ⟨hA1P_t, hA1P_s, hA1P_o⟩ := tm_pair_ts mC mCV inp hC_t hC_s hCV_t hCV_s hInL (by omega : (natEnc c).length ≤ S) hCV_o
  have ⟨hA1_t0, hA1_s0⟩ := tm_comp_ts (TM2Spec.pair mC mCV) (tmListSlice boolBitEnc) inp hA1P_t hA1P_s
    (hsl_ts c (by omega) (by omega)).1 (hsl_ts c (by omega) (by omega)).2 hInL hA1P_o (haL c)
  have hA1_t : mA1.timeOf inp ≤ 80000 * S := le_trans hA1_t0 (by omega)
  have hA1_s : mA1.spaceOf inp ≤ 12000 * S := le_trans hA1_s0 (by omega)
  have ⟨hA2P_t, hA2P_s, hA2P_o⟩ := tm_pair_ts m2C mCV inp h2C_t h2C_s hCV_t hCV_s hInL (by dsimp only [mC, mSt, inp, st]; omega : _ ≤ 3 * S) hCV_o
  have ⟨hA2_t0, hA2_s0⟩ := tm_comp_ts (TM2Spec.pair m2C mCV) (tmListSlice boolBitEnc) inp hA2P_t hA2P_s
    (hsl_ts (c + c) (by omega) h2cL).1 (hsl_ts (c + c) (by omega) h2cL).2 hInL hA2P_o (haL (c + c))
  have hA2_t : mA2.timeOf inp ≤ 200000 * S := le_trans hA2_t0 (by omega)
  have hA2_s : mA2.spaceOf inp ≤ 20000 * S := le_trans hA2_s0 (by omega)
  have ⟨hA3P_t, hA3P_s, hA3P_o⟩ := tm_pair_ts m3C mCV inp h3C_t h3C_s hCV_t hCV_s hInL (by dsimp only [m2C, mC, mSt, inp, st]; omega : _ ≤ 3 * S) hCV_o
  have ⟨hA3_t0, hA3_s0⟩ := tm_comp_ts (TM2Spec.pair m3C mCV) (tmListSlice boolBitEnc) inp hA3P_t hA3P_s
    (hsl_ts (c + c + c) (by omega) h3cL).1 (hsl_ts (c + c + c) (by omega) h3cL).2 hInL hA3P_o (haL (c + c + c))
  have hA3_t : mA3.timeOf inp ≤ 700000 * S := le_trans hA3_t0 (by omega)
  have hA3_s : mA3.spaceOf inp ≤ 40000 * S := le_trans hA3_s0 (by omega)
  have hxor_ts : ∀ (a b : List Bool), (listBitEnc boolBitEnc a).length ≤ 4 * S → (listBitEnc boolBitEnc b).length ≤ 4 * S →
      tmXorBoolLists.timeOf (a, b) ≤ 15 * (C0 * S) ∧ tmXorBoolLists.spaceOf (a, b) ≤ 15 * (C0 * S) := fun a b ha hb => by
    have h0 := hCx (a, b) trivial; dsimp only at h0
    have hlen : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (a, b)).length + 1 ≤ 15 * S := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h1 : Cx * (15 * S) ≤ 15 * (C0 * S) := by
      calc Cx * (15 * S) = 15 * (Cx * S) := by ring
        _ ≤ 15 * (C0 * S) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right S hCx_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Cx hlen) h1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Cx hlen) h1)⟩
  have hS_C0S : S ≤ C0 * S := Nat.le_mul_of_pos_left S h1_C0
  have ⟨hOutP_t, hOutP_s, hOutP_o⟩ := tm_pair_ts mC0 mA0 inp hC0_t hC0_s hA0_t hA0_s hInL hc0L (haL 0)
  have ⟨hOut_t0, hOut_s0⟩ := tm_comp_ts (TM2Spec.pair mC0 mA0) tmXorBoolLists inp hOutP_t hOutP_s
    (hxor_ts c0 ((v.drop 0).take c) hc0L (haL 0)).1 (hxor_ts c0 ((v.drop 0).take c) hc0L (haL 0)).2
    hInL hOutP_o (hxorL c0 _ h0 (by simp only [List.length_take]; exact Nat.min_le_left _ _))
  have hOut_t : mOut.timeOf inp ≤ 400000 * (C0 * S) := le_trans hOut_t0 (by omega)
  have hOut_s : mOut.spaceOf inp ≤ 30000 * (C0 * S) := le_trans hOut_s0 (by omega)
  have ⟨hN1P_t, hN1P_s, hN1P_o⟩ := tm_pair_ts mC1 mA1 inp hC1_t hC1_s hA1_t hA1_s hInL hc1L (haL c)
  have ⟨hN1_t0, hN1_s0⟩ := tm_comp_ts (TM2Spec.pair mC1 mA1) tmXorBoolLists inp hN1P_t hN1P_s
    (hxor_ts c1 ((v.drop c).take c) hc1L (haL c)).1 (hxor_ts c1 ((v.drop c).take c) hc1L (haL c)).2
    hInL hN1P_o (hxorL c1 _ h1 (by simp only [List.length_take]; exact Nat.min_le_left _ _))
  have hN1_t : mN1.timeOf inp ≤ 400000 * (C0 * S) := le_trans hN1_t0 (by omega)
  have hN1_s : mN1.spaceOf inp ≤ 30000 * (C0 * S) := le_trans hN1_s0 (by omega)
  have ⟨hN2P_t, hN2P_s, hN2P_o⟩ := tm_pair_ts mC2 mA2 inp hC2_t hC2_s hA2_t hA2_s hInL hc2L (haL (c + c))
  have ⟨hN2_t0, hN2_s0⟩ := tm_comp_ts (TM2Spec.pair mC2 mA2) tmXorBoolLists inp hN2P_t hN2P_s
    (hxor_ts c2 ((v.drop (c + c)).take c) hc2L (haL (c + c))).1 (hxor_ts c2 ((v.drop (c + c)).take c) hc2L (haL (c + c))).2
    hInL hN2P_o (hxorL c2 _ h2 (by simp only [List.length_take]; exact Nat.min_le_left _ _))
  have hN2_t : mN2.timeOf inp ≤ 10 ^ 6 * (C0 * S) := le_trans hN2_t0 (by omega)
  have hN2_s : mN2.spaceOf inp ≤ 50000 * (C0 * S) := le_trans hN2_s0 (by omega)
  have ⟨h23_t, h23_s, h23_o⟩ := tm_pair_ts mN2 mA3 inp hN2_t hN2_s hA3_t hA3_s hInL (hxorL c2 _ h2 (by simp only [List.length_take]; exact Nat.min_le_left _ _)) (haL (c + c + c))
  have ⟨h123_t, h123_s, h123_o⟩ := tm_pair_ts mN1 (TM2Spec.pair mN2 mA3) inp hN1_t hN1_s h23_t h23_s hInL (hxorL c1 _ h1 (by simp only [List.length_take]; exact Nat.min_le_left _ _)) h23_o
  have ⟨hNS_t, hNS_s, hNS_o⟩ := tm_pair_ts mC (TM2Spec.pair mN1 (TM2Spec.pair mN2 mA3)) inp hC_t hC_s h123_t h123_s hInL (by omega : (natEnc c).length ≤ S) h123_o
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mNewSt mOut inp hNS_t hNS_s hOut_t hOut_s hInL hNS_o (hxorL c0 _ h0 (by simp only [List.length_take]; exact Nat.min_le_left _ _))
  have hEqT : tmRoll4Step.timeOf inp = (TM2Spec.pair mNewSt mOut).timeOf inp := by
    unfold tmRoll4Step; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : tmRoll4Step.spaceOf inp = (TM2Spec.pair mNewSt mOut).spaceOf inp := by
    unfold tmRoll4Step; exact tmSpecCongr_spaceOf _ _ inp
  have hE1 : 10 ^ 8 * C0 * S = 10 ^ 8 * (C0 * S) := by ring
  dsimp only; rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 8 * C0 * S; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 8 * C0 * S; omega)⟩

noncomputable def tmRollingFold4Chunks :
    TM2Spec (pairBitEnc natEnc (listBitEnc (listBitEnc boolBitEnc))) (listBitEnc boolBitEnc)
      rollingFold4ChunksFn :=
  let eIn := pairBitEnc natEnc (listBitEnc (listBitEnc boolBitEnc))
  let mC := TM2Spec.fst natEnc (listBitEnc (listBitEnc boolBitEnc))
  let mVecs := TM2Spec.snd natEnc (listBitEnc (listBitEnc boolBitEnc))
  let mZc := TM2Spec.comp mC tmReplicateFalse
  let m2C := TM2Spec.comp (TM2Spec.pair mC mC) tmNatAdd
  let m4C := TM2Spec.comp (TM2Spec.pair m2C m2C) tmNatAdd
  let mZ4 := TM2Spec.comp m4C tmReplicateFalse
  let m3 := TM2Spec.const eIn natEnc 3
  let mPad3 := TM2Spec.comp (TM2Spec.pair m3 mZ4) (tmReplicate (listBitEnc boolBitEnc))
  let mAllVecs := TM2Spec.comp (TM2Spec.pair mVecs mPad3) (tmListAppend (listBitEnc boolBitEnc))
  let mSt0 := TM2Spec.pair mC (TM2Spec.pair mZc (TM2Spec.pair mZc mZc))
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mAllVecs)
    (tmListScanMap roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step)
  tmSpecCongr (TM2Spec.comp mScan (tmListFlatten boolBitEnc)) (fun p => by
    dsimp only [rollingFold4ChunksFn]
    have h4 : p.1 + p.1 + (p.1 + p.1) = p.1 + p.1 + p.1 + p.1 := by ring
    rw [h4]; rfl)

attribute [irreducible] tmRollingFold4Chunks

set_option maxHeartbeats 1000000 in
lemma tmRollingFold4Chunks_bounds :
    ∃ C : ℕ, ∀ (c W : ℕ) (vecs : List (List Bool)),
      1 ≤ W → (natEnc c).length ≤ W →
      (∀ v ∈ vecs, v.length = 4 * c) →
      let inp : ℕ × List (List Bool) := (c, vecs)
      tmRollingFold4Chunks.timeOf inp ≤ C * ((vecs.length + 1) * (c + W) + W) ∧
      tmRollingFold4Chunks.spaceOf inp ≤ C * ((vecs.length + 1) * (c + 1) + W) := by
  obtain ⟨Cr4, hCr4⟩ := tmRoll4Step_bounds
  obtain ⟨CrepF, hCrepF⟩ := hasTSO_tmReplicateFalse
  obtain ⟨CrepL, hCrepL⟩ := hasTSO_tmReplicate (listBitEnc boolBitEnc)
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend (listBitEnc boolBitEnc)
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten boolBitEnc
  set C0 := Cr4 + CrepF + CrepL + Capp + Cfl + 20
  have hCr4_le : Cr4 ≤ C0 := by dsimp only [C0]; omega
  have hCrepF_le : CrepF ≤ C0 := by dsimp only [C0]; omega
  have hCrepL_le : CrepL ≤ C0 := by dsimp only [C0]; omega
  have hCapp_le : Capp ≤ C0 := by dsimp only [C0]; omega
  have hCfl_le : Cfl ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨10 ^ 8 * C0, fun c W vecs hW hcW hvs => ?_⟩
  set inp : ℕ × List (List Bool) := (c, vecs)
  set N := vecs.length
  set Ttot := (N + 1) * (c + W) + W
  set Stot := (N + 1) * (c + 1) + W
  have h1_T : 1 ≤ Ttot := by dsimp only [Ttot]; omega
  have h1_S : 1 ≤ Stot := by dsimp only [Stot]; omega
  have hcW_T : c + W ≤ Ttot := le_trans (Nat.le_mul_of_pos_left (c + W) (Nat.succ_pos N)) (by dsimp only [Ttot]; exact Nat.le_add_right _ _)
  have hcW_S : c + W ≤ Stot := by
    have : c + 1 ≤ (N + 1) * (c + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    dsimp only [Stot]; omega
  have hS_T : Stot ≤ Ttot := by
    have h1 : c + 1 ≤ c + W := by omega
    have h2 : (N + 1) * (c + 1) ≤ (N + 1) * (c + W) := Nat.mul_le_mul_left _ h1
    dsimp only [Stot, Ttot]; omega
  have hNC_S : (N + 1) * (c + 1) ≤ Stot := by dsimp only [Stot]; omega
  have hNC_T : (N + 1) * (c + 1) ≤ Ttot := le_trans hNC_S hS_T
  -- Encoding lengths:
  have hVecsL : (listBitEnc (listBitEnc boolBitEnc) vecs).length ≤ 34 * ((N + 1) * (c + 1)) := by
    have h0 := listBitEnc_bound_le (listBitEnc boolBitEnc) (xs := vecs) (W := 16 * c) fun v hv => by
      rw [listBitEnc_bool_len, hvs v hv]; omega
    calc _ ≤ N * (2 * (16 * c) + 2) := h0
      _ ≤ (N + 1) * (34 * (c + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 34 * ((N + 1) * (c + 1)) := by ring
  have hInL : (pairBitEnc natEnc (listBitEnc (listBitEnc boolBitEnc)) inp).length ≤ 40 * Stot := by
    dsimp only [inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hZcL : (listBitEnc boolBitEnc (List.replicate c false)).length ≤ 4 * (c + 1) := by
    rw [listBitEnc_bool_len, List.length_replicate]; omega
  have hZ4L : (listBitEnc boolBitEnc (List.replicate (c + c + (c + c)) false)).length ≤ 16 * (c + 1) := by
    rw [listBitEnc_bool_len, List.length_replicate]; omega
  have hPad3L : (listBitEnc (listBitEnc boolBitEnc) (List.replicate 3 (List.replicate (c + c + (c + c)) false))).length ≤ 105 * (c + 1) := by
    have h0 := listBitEnc_bound_le (listBitEnc boolBitEnc) (xs := List.replicate 3 (List.replicate (c + c + (c + c)) false)) (W := 16 * (c + 1)) fun x hx => by
      rw [List.eq_of_mem_replicate hx]; exact hZ4L
    rw [List.length_replicate] at h0; omega
  set allVecs := vecs ++ List.replicate 3 (List.replicate (c + c + (c + c)) false)
  have hAllL : (listBitEnc (listBitEnc boolBitEnc) allVecs).length ≤ 150 * Stot := by
    rw [listBitEnc_append, List.length_append]
    have : c + 1 ≤ Stot := by omega
    omega
  have hSt0L : (roll4StEnc (c, (List.replicate c false, (List.replicate c false, List.replicate c false)))).length ≤ 30 * (c + W) := by
    dsimp only [roll4StEnc]; simp only [pairBitEnc_length]
    rw [listBitEnc_bool_len, List.length_replicate]; omega
  have h2cL : (natEnc (c + c)).length ≤ 3 * W := by
    rw [natEnc_length]; rw [natEnc_length] at hcW
    have hlt : c + c < 2 ^ (c.size + 1) := by have := Nat.lt_size_self c; rw [pow_succ]; omega
    have := Nat.size_le.mpr hlt; omega
  have h4cL : (natEnc (c + c + (c + c))).length ≤ 3 * W := by
    rw [natEnc_length]; rw [natEnc_length] at hcW
    have hlt : c + c + (c + c) < 2 ^ (c.size + 2) := by have := Nat.lt_size_self c; rw [pow_add]; omega
    have := Nat.size_le.mpr hlt; omega
  have h3L : (natEnc 3).length ≤ 3 * W := by rw [natEnc_length]; have : (3 : ℕ).size = 2 := rfl; rw [this]; omega
  -- Scan invariant over `allVecs` (length `N + 3`):
  have hAllV_ok : ∀ v ∈ allVecs, v.length = 4 * c := by
    intro v hv; rcases List.mem_append.mp hv with h1 | h2
    · exact hvs v h1
    · rw [List.eq_of_mem_replicate h2, List.length_replicate]; omega
  set st0 : Roll4St := (c, (List.replicate c false, (List.replicate c false, List.replicate c false)))
  have hStLen : ∀ (s : Roll4St), s.1 = c → s.2.1.length = c → s.2.2.1.length = c → s.2.2.2.length = c →
      (roll4StEnc s).length ≤ 30 * (c + W) := fun ⟨sc, ⟨s0, ⟨s1, s2⟩⟩⟩ hsc h0' h1' h2' => by
    dsimp only at hsc h0' h1' h2'; subst hsc
    dsimp only [roll4StEnc]; simp only [pairBitEnc_length]
    rw [listBitEnc_bool_len, listBitEnc_bool_len, listBitEnc_bool_len, h0', h1', h2']; omega
  -- Bound `listScanTime` and `listScanSpace` via simple induction:
  have hScanTime_le : ∀ {S α : Type} (step : S × α → S × List Bool) (f : S × α → ℕ)
      (P : S → Prop) (B : ℕ) (s0 : S) (xs : List α),
      P s0 → (∀ s a, P s → a ∈ xs → P (step (s, a)).1 ∧ f (s, a) ≤ B) →
      listScanTime step f s0 xs ≤ xs.length * B := by
    intro S α step f P B s0 xs hP0 hstep
    induction xs generalizing s0 with
    | nil => simp [listScanTime]
    | cons a rest ih =>
      simp only [listScanTime, List.length_cons]
      have h1 := hstep s0 a hP0 List.mem_cons_self
      have h2 := ih (step (s0, a)).1 h1.1 (fun s b hs hb => hstep s b hs (List.mem_cons_of_mem a hb))
      nlinarith only [h1.2, h2]
  have hScanSpace_le : ∀ {S α : Type} (step : S × α → S × List Bool) (f : S × α → ℕ)
      (P : S → Prop) (B : ℕ) (s0 : S) (xs : List α),
      P s0 → (∀ s a, P s → a ∈ xs → P (step (s, a)).1 ∧ f (s, a) ≤ B) →
      listScanSpace step f s0 xs ≤ B := by
    intro S α step f P B s0 xs hP0 hstep
    induction xs generalizing s0 with
    | nil => simp [listScanSpace]
    | cons a rest ih =>
      simp only [listScanSpace]
      have h1 := hstep s0 a hP0 List.mem_cons_self
      have h2 := ih (step (s0, a)).1 h1.1 (fun s b hs hb => hstep s b hs (List.mem_cons_of_mem a hb))
      exact max_le h1.2 h2
  set Pst : Roll4St → Prop := fun s => s.1 = c ∧ s.2.1.length = c ∧ s.2.2.1.length = c ∧ s.2.2.2.length = c
  have hPst0 : Pst st0 := ⟨rfl, by simp [st0], by simp [st0], by simp [st0]⟩
  have hScanResL : (listBitEnc (listBitEnc boolBitEnc) (listScanMap roll4StepFn st0 allVecs)).length ≤ 40 * Stot := by
    have hsc := roll4_scan_spec c allVecs (List.replicate c false) (List.replicate c false) (List.replicate c false)
      (List.length_replicate) (List.length_replicate) (List.length_replicate) hAllV_ok
    dsimp only at hsc
    have h0 := listBitEnc_bound_le (listBitEnc boolBitEnc) (xs := listScanMap roll4StepFn st0 allVecs) (W := 4 * c) fun r hr => by
      rw [listBitEnc_bool_len, hsc.2.1 r hr]
    dsimp only [st0] at h0
    rw [hsc.1, show allVecs.length = N + 3 by simp [allVecs, N]] at h0
    calc _ ≤ (N + 3) * (2 * (4 * c) + 2) := h0
      _ ≤ (4 * (N + 1)) * (10 * (c + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 40 * ((N + 1) * (c + 1)) := by ring
      _ ≤ 40 * Stot := Nat.mul_le_mul_left 40 hNC_S
  have hOutL : (listBitEnc boolBitEnc (listScanMap roll4StepFn st0 allVecs).flatten).length ≤ 40 * Stot := by
    have hle : ∀ ls : List (List Bool), (listBitEnc boolBitEnc ls.flatten).length ≤ (listBitEnc (listBitEnc boolBitEnc) ls).length := by
      intro ls; induction ls with
      | nil => simp [listBitEnc]
      | cons hd tl ih => simp only [List.flatten_cons, listBitEnc_append, List.length_append, listBitEnc, doubleBits_length, List.length_cons, List.length_nil]; omega
    exact le_trans (hle _) hScanResL
  have hSc_t : (tmListScanMap roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step).timeOf (st0, allVecs) ≤ 10 ^ 4 * (C0 * Ttot) := by
    have hraw := tmListScanMap_timeOf_le roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step (st0, allVecs)
    dsimp only at hraw
    let fT : Roll4St × List Bool → ℕ := fun q =>
      2 * tmRoll4Step.timeOf q + 6 * (roll4StEnc q.1).length + 8 * (listBitEnc boolBitEnc q.2).length +
      18 * (roll4StEnc (roll4StepFn q).1).length + 6 * (listBitEnc boolBitEnc (roll4StepFn q).2).length + 52
    have hstepB : ∀ s a, Pst s → a ∈ allVecs → Pst (roll4StepFn (s, a)).1 ∧ fT (s, a) ≤ 1000 * (C0 * (c + W)) := by
      rintro ⟨sc, ⟨s0, ⟨s1, s2⟩⟩⟩ a ⟨hsc, h0', h1', h2'⟩ ha
      dsimp only [Pst, fT] at hsc h0' h1' h2' ⊢; subst sc
      have hv_ok := hAllV_ok a ha
      have hst' := roll4Step_out_len h0' h1' h2' hv_ok
      have hrb := hCr4 c W s0 s1 s2 a hW hcW h0' h1' h2' hv_ok
      have hrb' : tmRoll4Step.timeOf ((c, (s0, (s1, s2))), a) ≤ C0 * (c + W) := le_trans hrb.1 (Nat.mul_le_mul_right _ hCr4_le)
      have hsL1 := hStLen (c, (s0, (s1, s2))) rfl h0' h1' h2'
      have hsL2 := hStLen (roll4StepFn ((c, (s0, (s1, s2))), a)).1 hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1
      have haL' : (listBitEnc boolBitEnc a).length ≤ 16 * (c + W) := by rw [listBitEnc_bool_len, hv_ok]; omega
      have hoL' : (listBitEnc boolBitEnc (roll4StepFn ((c, (s0, (s1, s2))), a)).2).length ≤ 4 * (c + W) := by
        rw [listBitEnc_bool_len, hst'.2.2.2.2]; omega
      have hcw_C : c + W ≤ C0 * (c + W) := Nat.le_mul_of_pos_left _ h1_C0
      exact ⟨⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1⟩, by omega⟩
    have hlt := hScanTime_le roll4StepFn fT Pst (1000 * (C0 * (c + W))) st0 allVecs hPst0 hstepB
    rw [show allVecs.length = N + 3 by simp [allVecs, N]] at hlt
    have hmul : (N + 3) * (1000 * (C0 * (c + W))) ≤ 4000 * (C0 * Ttot) := by
      calc _ ≤ (4 * (N + 1)) * (1000 * (C0 * (c + W))) := Nat.mul_le_mul_right _ (by omega)
        _ = 4000 * (C0 * ((N + 1) * (c + W))) := by ring
        _ ≤ 4000 * (C0 * Ttot) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C0 (by dsimp only [Ttot]; omega))
    have hT_C : Ttot ≤ C0 * Ttot := Nat.le_mul_of_pos_left Ttot h1_C0
    change _ ≤ 10 * (roll4StEnc st0).length + listScanTime roll4StepFn fT st0 allVecs +
      2 * (listBitEnc (listBitEnc boolBitEnc) (listScanMap roll4StepFn st0 allVecs)).length + 30 at hraw
    exact le_trans hraw (by change _ ≤ 10 ^ 4 * (C0 * Ttot); omega)
  have hSc_s : (tmListScanMap roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step).spaceOf (st0, allVecs) ≤ 10 ^ 4 * (C0 * Stot) := by
    have hraw := tmListScanMap_spaceOf_le roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step (st0, allVecs)
    dsimp only at hraw
    let fS : Roll4St × List Bool → ℕ := fun q =>
      tmRoll4Step.spaceOf q + 4 * (roll4StEnc q.1).length + 2 * (listBitEnc boolBitEnc q.2).length +
      4 * (roll4StEnc (roll4StepFn q).1).length + 2 * (listBitEnc boolBitEnc (roll4StepFn q).2).length + 12
    have hstepB : ∀ s a, Pst s → a ∈ allVecs → Pst (roll4StepFn (s, a)).1 ∧ fS (s, a) ≤ 500 * (C0 * Stot) := by
      rintro ⟨sc, ⟨s0, ⟨s1, s2⟩⟩⟩ a ⟨hsc, h0', h1', h2'⟩ ha
      dsimp only [Pst, fS] at hsc h0' h1' h2' ⊢; subst sc
      have hv_ok := hAllV_ok a ha
      have hst' := roll4Step_out_len h0' h1' h2' hv_ok
      have hrb := hCr4 c W s0 s1 s2 a hW hcW h0' h1' h2' hv_ok
      have hrb' : tmRoll4Step.spaceOf ((c, (s0, (s1, s2))), a) ≤ C0 * Stot :=
        le_trans hrb.2 (Nat.mul_le_mul hCr4_le hcW_S)
      have hsL1 := hStLen (c, (s0, (s1, s2))) rfl h0' h1' h2'
      have hsL2 := hStLen (roll4StepFn ((c, (s0, (s1, s2))), a)).1 hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1
      have haL' : (listBitEnc boolBitEnc a).length ≤ 16 * (c + W) := by rw [listBitEnc_bool_len, hv_ok]; omega
      have hoL' : (listBitEnc boolBitEnc (roll4StepFn ((c, (s0, (s1, s2))), a)).2).length ≤ 4 * (c + W) := by
        rw [listBitEnc_bool_len, hst'.2.2.2.2]; omega
      have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
      exact ⟨⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1⟩, by omega⟩
    have hls := hScanSpace_le roll4StepFn fS Pst (500 * (C0 * Stot)) st0 allVecs hPst0 hstepB
    have hP0L : (pairBitEnc roll4StEnc (listBitEnc (listBitEnc boolBitEnc)) (st0, allVecs)).length ≤ 250 * Stot := by
      rw [pairBitEnc_length]; dsimp only; omega
    have hS_C : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
    change _ ≤ 2 * (listBitEnc (listBitEnc boolBitEnc) (listScanMap roll4StepFn st0 allVecs)).length +
      (pairBitEnc roll4StEnc (listBitEnc (listBitEnc boolBitEnc)) (st0, allVecs)).length +
      2 * (roll4StEnc st0).length + listScanSpace roll4StepFn fS st0 allVecs + 5 at hraw
    exact le_trans hraw (by change _ ≤ 10 ^ 4 * (C0 * Stot); omega)
  -- Submachines matching `tmRollingFold4Chunks`:
  let eIn := pairBitEnc natEnc (listBitEnc (listBitEnc boolBitEnc))
  let mC := TM2Spec.fst natEnc (listBitEnc (listBitEnc boolBitEnc))
  let mVecs := TM2Spec.snd natEnc (listBitEnc (listBitEnc boolBitEnc))
  let mZc := TM2Spec.comp mC tmReplicateFalse
  let m2C := TM2Spec.comp (TM2Spec.pair mC mC) tmNatAdd
  let m4C := TM2Spec.comp (TM2Spec.pair m2C m2C) tmNatAdd
  let mZ4 := TM2Spec.comp m4C tmReplicateFalse
  let m3 := TM2Spec.const eIn natEnc 3
  let mPad3 := TM2Spec.comp (TM2Spec.pair m3 mZ4) (tmReplicate (listBitEnc boolBitEnc))
  let mAllVecs := TM2Spec.comp (TM2Spec.pair mVecs mPad3) (tmListAppend (listBitEnc boolBitEnc))
  let mSt0 := TM2Spec.pair mC (TM2Spec.pair mZc (TM2Spec.pair mZc mZc))
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mAllVecs)
    (tmListScanMap roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step)
  have hC_t : mC.timeOf inp ≤ 200 * Stot := le_trans (fst_t hInL) (by omega)
  have hC_s : mC.spaceOf inp ≤ 150 * Stot := le_trans (fst_s hInL) (by omega)
  have hV_t : mVecs.timeOf inp ≤ 200 * Stot := le_trans (snd_t hInL) (by omega)
  have hV_s : mVecs.spaceOf inp ≤ 150 * Stot := le_trans (snd_s hInL) (by omega)
  have ⟨h3_t, h3_s⟩ := tm_const_ts eIn natEnc 3 inp hInL h3L
  have hRepF_ts : ∀ (k : ℕ), k ≤ 4 * c → (natEnc k).length ≤ 3 * W →
      tmReplicateFalse.timeOf k ≤ 20 * (C0 * Ttot) ∧
      tmReplicateFalse.spaceOf k ≤ 20 * (C0 * Stot) := fun k hk _ => by
    have h0 := hCrepF k trivial; dsimp only at h0
    have hT1 : k + 1 ≤ 20 * Ttot := by
      have : c + 1 ≤ Ttot := by omega
      omega
    have hS1 : k + 1 ≤ 20 * Stot := by
      have : c + 1 ≤ Stot := by omega
      omega
    have h1 : CrepF * (20 * Ttot) ≤ 20 * (C0 * Ttot) := by
      calc CrepF * (20 * Ttot) = 20 * (CrepF * Ttot) := by ring
        _ ≤ 20 * (C0 * Ttot) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right Ttot hCrepF_le)
    have h2 : CrepF * (20 * Stot) ≤ 20 * (C0 * Stot) := by
      calc CrepF * (20 * Stot) = 20 * (CrepF * Stot) := by ring
        _ ≤ 20 * (C0 * Stot) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right Stot hCrepF_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left CrepF hT1) h1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left CrepF hS1) h2)⟩
  have hS_C0T : Stot ≤ C0 * Ttot := le_trans hS_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hS_C0S : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  have ⟨hZc_t0, hZc_s0⟩ := tm_comp_ts mC tmReplicateFalse inp hC_t hC_s
    (hRepF_ts c (by omega) (by omega)).1 (hRepF_ts c (by omega) (by omega)).2 hInL (by omega : (natEnc c).length ≤ W) hZcL
  have hZc_t : mZc.timeOf inp ≤ 2000 * (C0 * Ttot) := le_trans hZc_t0 (by omega)
  have hZc_s : mZc.spaceOf inp ≤ 1000 * (C0 * Stot) := le_trans hZc_s0 (by omega)
  have ⟨h2CP_t, h2CP_s, h2CP_o⟩ := tm_pair_ts mC mC inp hC_t hC_s hC_t hC_s hInL (by omega : (natEnc c).length ≤ W) (by omega : (natEnc c).length ≤ W)
  have ⟨h2C_t0, h2C_s0⟩ := tm_comp_ts (TM2Spec.pair mC mC) tmNatAdd inp h2CP_t h2CP_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [mC, inp]; omega) : _ ≤ 100 * W)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [mC, inp]; omega) : _ ≤ 100 * W)
    hInL h2CP_o h2cL
  have h2C_t : m2C.timeOf inp ≤ 5000 * Stot := le_trans h2C_t0 (by omega)
  have h2C_s : m2C.spaceOf inp ≤ 2000 * Stot := le_trans h2C_s0 (by omega)
  have ⟨h4CP_t, h4CP_s, h4CP_o⟩ := tm_pair_ts m2C m2C inp h2C_t h2C_s h2C_t h2C_s hInL h2cL h2cL
  have ⟨h4C_t0, h4C_s0⟩ := tm_comp_ts (TM2Spec.pair m2C m2C) tmNatAdd inp h4CP_t h4CP_s
    (le_trans (tmNatAdd_timeOf_le _) (by dsimp only [m2C, mC, inp]; omega) : _ ≤ 200 * W)
    (le_trans (tmNatAdd_spaceOf_le _) (by dsimp only [m2C, mC, inp]; omega) : _ ≤ 200 * W)
    hInL h4CP_o h4cL
  have h4C_t : m4C.timeOf inp ≤ 50000 * Stot := le_trans h4C_t0 (by omega)
  have h4C_s : m4C.spaceOf inp ≤ 12000 * Stot := le_trans h4C_s0 (by omega)
  have ⟨hZ4_t0, hZ4_s0⟩ := tm_comp_ts m4C tmReplicateFalse inp h4C_t h4C_s
    (hRepF_ts (c + c + (c + c)) (by omega) h4cL).1 (hRepF_ts (c + c + (c + c)) (by omega) h4cL).2 hInL h4cL hZ4L
  have hZ4_t : mZ4.timeOf inp ≤ 2 * 10 ^ 5 * (C0 * Ttot) := le_trans hZ4_t0 (by omega)
  have hZ4_s : mZ4.spaceOf inp ≤ 3 * 10 ^ 4 * (C0 * Stot) := le_trans hZ4_s0 (by omega)
  have hRepL_ts : (tmReplicate (listBitEnc boolBitEnc)).timeOf (3, List.replicate (c + c + (c + c)) false) ≤ 100 * (C0 * Ttot) ∧
      (tmReplicate (listBitEnc boolBitEnc)).spaceOf (3, List.replicate (c + c + (c + c)) false) ≤ 100 * (C0 * Stot) := by
    have h0 := hCrepL (3, List.replicate (c + c + (c + c)) false) trivial; dsimp only at h0
    have h1 : (3 + 1) * ((natEnc 3).length + (listBitEnc boolBitEnc (List.replicate (c + c + (c + c)) false)).length + 1) ≤ 100 * Stot := by
      have : c + 1 ≤ Stot := by omega
      omega
    have h2 : CrepL * (100 * Stot) ≤ 100 * (C0 * Stot) := by
      calc CrepL * (100 * Stot) = 100 * (CrepL * Stot) := by ring
        _ ≤ 100 * (C0 * Stot) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right Stot hCrepL_le)
    have h3 : 100 * (C0 * Stot) ≤ 100 * (C0 * Ttot) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left C0 hS_T)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left CrepL h1) (le_trans h2 h3)),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left CrepL h1) h2)⟩
  have ⟨hP3P_t, hP3P_s, hP3P_o⟩ := tm_pair_ts m3 mZ4 inp h3_t h3_s hZ4_t hZ4_s hInL h3L hZ4L
  have ⟨hP3_t0, hP3_s0⟩ := tm_comp_ts (TM2Spec.pair m3 mZ4) (tmReplicate (listBitEnc boolBitEnc)) inp hP3P_t hP3P_s
    hRepL_ts.1 hRepL_ts.2 hInL hP3P_o hPad3L
  have hP3_t : mPad3.timeOf inp ≤ 10 ^ 6 * (C0 * Ttot) := le_trans hP3_t0 (by omega)
  have hP3_s : mPad3.spaceOf inp ≤ 10 ^ 5 * (C0 * Stot) := le_trans hP3_s0 (by omega)
  have hApp_ts : (tmListAppend (listBitEnc boolBitEnc)).timeOf (vecs, List.replicate 3 (List.replicate (c + c + (c + c)) false)) ≤ 200 * (C0 * Ttot) ∧
      (tmListAppend (listBitEnc boolBitEnc)).spaceOf (vecs, List.replicate 3 (List.replicate (c + c + (c + c)) false)) ≤ 200 * (C0 * Stot) := by
    have h0 := hCapp (vecs, List.replicate 3 (List.replicate (c + c + (c + c)) false)) trivial; dsimp only at h0
    have h1 : (pairBitEnc (listBitEnc (listBitEnc boolBitEnc)) (listBitEnc (listBitEnc boolBitEnc))
        (vecs, List.replicate 3 (List.replicate (c + c + (c + c)) false))).length + 1 ≤ 200 * Stot := by
      rw [pairBitEnc_length]; dsimp only
      have : c + 1 ≤ Stot := by omega
      omega
    have h2 : Capp * (200 * Stot) ≤ 200 * (C0 * Stot) := by
      calc Capp * (200 * Stot) = 200 * (Capp * Stot) := by ring
        _ ≤ 200 * (C0 * Stot) := Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right Stot hCapp_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) (le_trans h2 (Nat.mul_le_mul_left 200 (Nat.mul_le_mul_left C0 hS_T)))),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2)⟩
  have ⟨hAVP_t, hAVP_s, hAVP_o⟩ := tm_pair_ts mVecs mPad3 inp hV_t hV_s hP3_t hP3_s hInL (le_trans hVecsL (by omega) : _ ≤ 34 * Stot) hPad3L
  have ⟨hAV_t0, hAV_s0⟩ := tm_comp_ts (TM2Spec.pair mVecs mPad3) (tmListAppend (listBitEnc boolBitEnc)) inp hAVP_t hAVP_s
    hApp_ts.1 hApp_ts.2 hInL hAVP_o hAllL
  have hAV_t : mAllVecs.timeOf inp ≤ 6 * 10 ^ 6 * (C0 * Ttot) := le_trans hAV_t0 (by omega)
  have hAV_s : mAllVecs.spaceOf inp ≤ 5 * 10 ^ 5 * (C0 * Stot) := le_trans hAV_s0 (by omega)
  have ⟨hZc2_t, hZc2_s, hZc2_o⟩ := tm_pair_ts mZc mZc inp hZc_t hZc_s hZc_t hZc_s hInL hZcL hZcL
  have ⟨hZc3_t, hZc3_s, hZc3_o⟩ := tm_pair_ts mZc (TM2Spec.pair mZc mZc) inp hZc_t hZc_s hZc2_t hZc2_s hInL hZcL hZc2_o
  have ⟨hSt0_t, hSt0_s, _⟩ := tm_pair_ts mC (TM2Spec.pair mZc (TM2Spec.pair mZc mZc)) inp hC_t hC_s hZc3_t hZc3_s hInL (by omega : (natEnc c).length ≤ W) hZc3_o
  have ⟨hScP_t, hScP_s, hScP_o⟩ := tm_pair_ts mSt0 mAllVecs inp hSt0_t hSt0_s hAV_t hAV_s hInL hSt0L hAllL
  have ⟨hScM_t0, hScM_s0⟩ := tm_comp_ts (TM2Spec.pair mSt0 mAllVecs)
    (tmListScanMap roll4StEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) roll4StepFn tmRoll4Step) inp
    hScP_t hScP_s hSc_t hSc_s hInL hScP_o hScanResL
  have hFl_ts : (tmListFlatten boolBitEnc).timeOf (listScanMap roll4StepFn st0 allVecs) ≤ 50 * (C0 * Ttot) ∧
      (tmListFlatten boolBitEnc).spaceOf (listScanMap roll4StepFn st0 allVecs) ≤ 50 * (C0 * Stot) := by
    have h0 := hCfl (listScanMap roll4StepFn st0 allVecs) trivial
    have h1 : Cfl * ((listBitEnc (listBitEnc boolBitEnc) (listScanMap roll4StepFn st0 allVecs)).length + 1) ≤ 50 * (C0 * Stot) := by
      calc _ ≤ C0 * (50 * Stot) := Nat.mul_le_mul hCfl_le (by omega)
        _ = 50 * (C0 * Stot) := by ring
    exact ⟨le_trans h0.1 (le_trans h1 (Nat.mul_le_mul_left 50 (Nat.mul_le_mul_left C0 hS_T))),
      le_trans h0.2.1 h1⟩
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten boolBitEnc) inp hScM_t0 hScM_s0
    hFl_ts.1 hFl_ts.2 hInL hScanResL hOutL
  have hEqT : tmRollingFold4Chunks.timeOf inp = (TM2Spec.comp mScan (tmListFlatten boolBitEnc)).timeOf inp := by
    unfold tmRollingFold4Chunks; exact tmSpecCongr_timeOf _ _ inp
  have hEqS : tmRollingFold4Chunks.spaceOf inp = (TM2Spec.comp mScan (tmListFlatten boolBitEnc)).spaceOf inp := by
    unfold tmRollingFold4Chunks; exact tmSpecCongr_spaceOf _ _ inp
  have hE1 : 10 ^ 8 * C0 * Ttot = 10 ^ 8 * (C0 * Ttot) := by ring
  have hE2 : 10 ^ 8 * C0 * Stot = 10 ^ 8 * (C0 * Stot) := by ring
  dsimp only; rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 10 ^ 8 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 10 ^ 8 * C0 * Stot; omega)⟩

/-- Public TM2 machine computing `stage4ClipPadFn : ((shift, numW1), bits) ↦ (bits.drop shift).take numW1 ++ 0...0`. -/
noncomputable def tmBoolClipPad :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc boolBitEnc)) (listBitEnc boolBitEnc) stage4ClipPadFn :=
  let mP := TM2Spec.fst nat2Enc (listBitEnc boolBitEnc)
  let mBits := TM2Spec.snd nat2Enc (listBitEnc boolBitEnc)
  let mShift := TM2Spec.comp mP (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp mP (TM2Spec.snd natEnc natEnc)
  let mSl := TM2Spec.comp (TM2Spec.pair mShift (TM2Spec.pair mNum mBits)) (tmListSlice boolBitEnc)
  let mSlLen := TM2Spec.comp mSl (tmListLen boolBitEnc)
  let mPadN := TM2Spec.comp (TM2Spec.pair mNum mSlLen) tmNatSub
  let mPad := TM2Spec.comp mPadN tmReplicateFalse
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mSl mPad) (tmListAppend boolBitEnc)) (fun _ => rfl)

attribute [irreducible] tmBoolClipPad

set_option maxHeartbeats 600000 in
lemma tmBoolClipPad_bounds :
    ∃ C : ℕ, ∀ (shift numW1 Btot W : ℕ) (bits : List Bool),
      1 ≤ Btot → 1 ≤ W → shift ≤ Btot → bits.length ≤ Btot →
      (natEnc shift).length ≤ W → (natEnc numW1).length ≤ W →
      let q : (ℕ × ℕ) × List Bool := ((shift, numW1), bits)
      tmBoolClipPad.timeOf q ≤ C * (Btot + numW1 + W) ∧
      tmBoolClipPad.spaceOf q ≤ C * (Btot + numW1 + W) := by
  obtain ⟨Clen, hClen⟩ := hasTSO_tmListLen boolBitEnc
  obtain ⟨CrepF, hCrepF⟩ := hasTSO_tmReplicateFalse
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend boolBitEnc
  set C0 := Clen + CrepF + Capp + 20
  have hClen_le : Clen ≤ C0 := by dsimp only [C0]; omega
  have hCrepF_le : CrepF ≤ C0 := by dsimp only [C0]; omega
  have hCapp_le : Capp ≤ C0 := by dsimp only [C0]; omega
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  refine ⟨5 * 10 ^ 6 * C0, fun shift numW1 Btot W bits hBtot hW hsh hblen hshL hnumL => ?_⟩
  set q : (ℕ × ℕ) × List Bool := ((shift, numW1), bits)
  set Ttot := Btot + numW1 + W
  set Stot := Btot + numW1 + W
  have hS_T : Stot ≤ Ttot := le_rfl
  have h1_S : 1 ≤ Stot := by dsimp only [Stot]; omega
  have hS_C0T : Stot ≤ C0 * Ttot := le_trans hS_T (Nat.le_mul_of_pos_left Ttot h1_C0)
  have hS_C0S : Stot ≤ C0 * Stot := Nat.le_mul_of_pos_left Stot h1_C0
  have hPL : (nat2Enc (shift, numW1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hBitsL : (listBitEnc boolBitEnc bits).length ≤ 4 * Btot := by rw [listBitEnc_bool_len]; omega
  have hInL : (pairBitEnc nat2Enc (listBitEnc boolBitEnc) q).length ≤ 18 * Stot := by
    dsimp only [q]; rw [pairBitEnc_length]; dsimp only; omega
  set sl := (bits.drop shift).take numW1
  have hsl_len : sl.length ≤ numW1 := by simp [sl]
  have hsl_enc : (listBitEnc boolBitEnc sl).length ≤ 4 * Stot := by rw [listBitEnc_bool_len]; omega
  have hslLenL : (natEnc sl.length).length ≤ W := le_trans (natEnc_length_mono hsl_len) hnumL
  have hpadNL : (natEnc (numW1 - sl.length)).length ≤ W := le_trans (natEnc_length_mono (Nat.sub_le _ _)) hnumL
  have hpadL : (listBitEnc boolBitEnc (List.replicate (numW1 - sl.length) false)).length ≤ 4 * Stot := by
    rw [listBitEnc_bool_len, List.length_replicate]; omega
  have hOutL : (listBitEnc boolBitEnc (stage4ClipPadFn q)).length ≤ 4 * Stot := by
    rw [listBitEnc_bool_len, stage4ClipPad_length_pub]; omega
  let mP := TM2Spec.fst nat2Enc (listBitEnc boolBitEnc)
  let mBits := TM2Spec.snd nat2Enc (listBitEnc boolBitEnc)
  let mShift := TM2Spec.comp mP (TM2Spec.fst natEnc natEnc)
  let mNum := TM2Spec.comp mP (TM2Spec.snd natEnc natEnc)
  let mSl := TM2Spec.comp (TM2Spec.pair mShift (TM2Spec.pair mNum mBits)) (tmListSlice boolBitEnc)
  let mSlLen := TM2Spec.comp mSl (tmListLen boolBitEnc)
  let mPadN := TM2Spec.comp (TM2Spec.pair mNum mSlLen) tmNatSub
  let mPad := TM2Spec.comp mPadN tmReplicateFalse
  have hP_t : mP.timeOf q ≤ 100 * Stot := le_trans (fst_t hInL) (by omega)
  have hP_s : mP.spaceOf q ≤ 70 * Stot := le_trans (fst_s hInL) (by omega)
  have hB_t : mBits.timeOf q ≤ 100 * Stot := le_trans (snd_t hInL) (by omega)
  have hB_s : mBits.spaceOf q ≤ 70 * Stot := le_trans (snd_s hInL) (by omega)
  have ⟨hSh_t0, hSh_s0⟩ := tm_comp_ts mP (TM2Spec.fst natEnc natEnc) q hP_t hP_s
    (le_trans (fst_t hPL) (by omega) : _ ≤ 40 * W) (le_trans (fst_s hPL) (by omega) : _ ≤ 30 * W) hInL hPL hshL
  have ⟨hNm_t0, hNm_s0⟩ := tm_comp_ts mP (TM2Spec.snd natEnc natEnc) q hP_t hP_s
    (le_trans (snd_t hPL) (by omega) : _ ≤ 40 * W) (le_trans (snd_s hPL) (by omega) : _ ≤ 30 * W) hInL hPL hnumL
  have hSh_t : mShift.timeOf q ≤ 600 * Stot := le_trans hSh_t0 (by omega)
  have hSh_s : mShift.spaceOf q ≤ 250 * Stot := le_trans hSh_s0 (by omega)
  have hNm_t : mNum.timeOf q ≤ 600 * Stot := le_trans hNm_t0 (by omega)
  have hNm_s : mNum.spaceOf q ≤ 250 * Stot := le_trans hNm_s0 (by omega)
  have ⟨hNB_t, hNB_s, hNB_o⟩ := tm_pair_ts mNum mBits q hNm_t hNm_s hB_t hB_s hInL hnumL hBitsL
  have ⟨hSlP_t, hSlP_s, hSlP_o⟩ := tm_pair_ts mShift (TM2Spec.pair mNum mBits) q hSh_t hSh_s hNB_t hNB_s hInL hshL hNB_o
  have hSl_ts : (tmListSlice boolBitEnc).timeOf (shift, (numW1, bits)) ≤ 400 * Stot ∧
      (tmListSlice boolBitEnc).spaceOf (shift, (numW1, bits)) ≤ 100 * Stot := by
    have ht := tmListSlice_timeOf_le boolBitEnc (shift, (numW1, bits)); dsimp only at ht
    have hs := tmListSlice_spaceOf_le boolBitEnc (shift, (numW1, bits)); dsimp only at hs
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have ⟨hSl_t0, hSl_s0⟩ := tm_comp_ts (TM2Spec.pair mShift (TM2Spec.pair mNum mBits)) (tmListSlice boolBitEnc) q
    hSlP_t hSlP_s hSl_ts.1 hSl_ts.2 hInL hSlP_o hsl_enc
  have hSl_t : mSl.timeOf q ≤ 15000 * Stot := le_trans hSl_t0 (by omega)
  have hSl_s : mSl.spaceOf q ≤ 4000 * Stot := le_trans hSl_s0 (by omega)
  have hLen_ts : (tmListLen boolBitEnc).timeOf sl ≤ 5 * (C0 * Stot) ∧
      (tmListLen boolBitEnc).spaceOf sl ≤ 5 * (C0 * Stot) := by
    have h0 := hClen sl trivial
    have h1 : Clen * ((listBitEnc boolBitEnc sl).length + 1) ≤ 5 * (C0 * Stot) := by
      calc _ ≤ C0 * (5 * Stot) := Nat.mul_le_mul hClen_le (by omega)
        _ = 5 * (C0 * Stot) := by ring
    exact ⟨le_trans h0.1 h1, le_trans h0.2.1 h1⟩
  have ⟨hSL_t0, hSL_s0⟩ := tm_comp_ts mSl (tmListLen boolBitEnc) q hSl_t hSl_s hLen_ts.1 hLen_ts.2 hInL hsl_enc hslLenL
  have ⟨hPNP_t, hPNP_s, hPNP_o⟩ := tm_pair_ts mNum mSlLen q hNm_t hNm_s hSL_t0 hSL_s0 hInL hnumL hslLenL
  have hSub_ts : tmNatSub.timeOf (numW1, sl.length) ≤ 100 * W ∧ tmNatSub.spaceOf (numW1, sl.length) ≤ 100 * W := by
    have ht := tmNatSub_timeOf_le (numW1, sl.length); dsimp only at ht
    have hs := tmNatSub_spaceOf_le (numW1, sl.length); dsimp only at hs
    exact ⟨le_trans ht (by omega), le_trans hs (by omega)⟩
  have ⟨hPN_t0, hPN_s0⟩ := tm_comp_ts (TM2Spec.pair mNum mSlLen) tmNatSub q hPNP_t hPNP_s
    hSub_ts.1 hSub_ts.2 hInL hPNP_o hpadNL
  have hPN_t : mPadN.timeOf q ≤ 2 * 10 ^ 5 * (C0 * Stot) := le_trans hPN_t0 (by omega)
  have hPN_s : mPadN.spaceOf q ≤ 4 * 10 ^ 4 * (C0 * Stot) := le_trans hPN_s0 (by omega)
  have hRep_ts : tmReplicateFalse.timeOf (numW1 - sl.length) ≤ 10 * (C0 * Ttot) ∧
      tmReplicateFalse.spaceOf (numW1 - sl.length) ≤ 10 * (C0 * Stot) := by
    have h0 := hCrepF (numW1 - sl.length) trivial; dsimp only at h0
    have hT1 : numW1 - sl.length + 1 ≤ 10 * Ttot := by dsimp only [Ttot]; omega
    have hS1 : numW1 - sl.length + 1 ≤ 10 * Stot := by dsimp only [Stot]; omega
    have h1 : CrepF * (10 * Ttot) ≤ 10 * (C0 * Ttot) := by
      calc CrepF * (10 * Ttot) = 10 * (CrepF * Ttot) := by ring
        _ ≤ 10 * (C0 * Ttot) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right Ttot hCrepF_le)
    have h2 : CrepF * (10 * Stot) ≤ 10 * (C0 * Stot) := by
      calc CrepF * (10 * Stot) = 10 * (CrepF * Stot) := by ring
        _ ≤ 10 * (C0 * Stot) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right Stot hCrepF_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left CrepF hT1) h1),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left CrepF hS1) h2)⟩
  have ⟨hPd_t0, hPd_s0⟩ := tm_comp_ts mPadN tmReplicateFalse q hPN_t hPN_s
    hRep_ts.1 hRep_ts.2 hInL hpadNL hpadL
  have hApp_ts : (tmListAppend boolBitEnc).timeOf (sl, List.replicate (numW1 - sl.length) false) ≤ 20 * (C0 * Stot) ∧
      (tmListAppend boolBitEnc).spaceOf (sl, List.replicate (numW1 - sl.length) false) ≤ 20 * (C0 * Stot) := by
    have h0 := hCapp (sl, List.replicate (numW1 - sl.length) false) trivial; dsimp only at h0
    have h1 : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (sl, List.replicate (numW1 - sl.length) false)).length + 1 ≤ 20 * Stot := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h2 : Capp * (20 * Stot) ≤ 20 * (C0 * Stot) := by
      calc Capp * (20 * Stot) = 20 * (Capp * Stot) := by ring
        _ ≤ 20 * (C0 * Stot) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right Stot hCapp_le)
    exact ⟨le_trans h0.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2),
      le_trans h0.2.1 (le_trans (Nat.mul_le_mul_left Capp h1) h2)⟩
  have ⟨hApP_t, hApP_s, hApP_o⟩ := tm_pair_ts mSl mPad q hSl_t hSl_s hPd_t0 hPd_s0 hInL hsl_enc hpadL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair mSl mPad) (tmListAppend boolBitEnc) q hApP_t hApP_s
    hApp_ts.1 hApp_ts.2 hInL hApP_o hOutL
  have hEqT : tmBoolClipPad.timeOf q = (TM2Spec.comp (TM2Spec.pair mSl mPad) (tmListAppend boolBitEnc)).timeOf q := by
    unfold tmBoolClipPad; exact tmSpecCongr_timeOf _ _ q
  have hEqS : tmBoolClipPad.spaceOf q = (TM2Spec.comp (TM2Spec.pair mSl mPad) (tmListAppend boolBitEnc)).spaceOf q := by
    unfold tmBoolClipPad; exact tmSpecCongr_spaceOf _ _ q
  have hC0ST : C0 * Stot ≤ C0 * Ttot := Nat.mul_le_mul_left C0 hS_T
  have hE1 : 5 * 10 ^ 6 * C0 * Ttot = 5 * 10 ^ 6 * (C0 * Ttot) := by ring
  have hE2 : 5 * 10 ^ 6 * C0 * Stot = 5 * 10 ^ 6 * (C0 * Stot) := by ring
  dsimp only; rw [hEqT, hEqS]
  exact ⟨le_trans hAll_t (by change _ ≤ 5 * 10 ^ 6 * C0 * Ttot; omega),
    le_trans hAll_s (by change _ ≤ 5 * 10 ^ 6 * C0 * Stot; omega)⟩

end PrimeFinTM2.TM2.CompressedConvolution
