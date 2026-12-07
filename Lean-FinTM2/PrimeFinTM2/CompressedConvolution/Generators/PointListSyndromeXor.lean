import PrimeFinTM2.CompressedConvolution.Generators.HigherPowerTriples

/-!
# Linear-Pass Point-List Syndrome XOR

Provides a verified `FinTM2` procedure `tmXorPointsIntoTape` that takes an existing flat
`FlatSyndromeTape` `T_in` of length `(L / W1) * B1` for an interval `[X, X + L)`, parameters
`((X, (L, W1)), (B1, (R2, P_f2)))`, and an arbitrary (possibly unsorted, with multiplicities)
point list `pts : List ℕ`, and XORs the exact `Φ`-syndrome of
`fun m => decide (pts.count m % 2 = 1)` restricted to `[X, X + L)` into `T_in`.

Used in **Proposition 1** and **Remark 4** to fold both:
1. the `H₃` diagonal pairs `h3DiagPoints`, and
2. the higher-power triples `genHigherPowerTriples n`
into the compressed syndrome tape `T_I` in one sort + linear pass (ZERO lookup tables).
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.FiniteFields

namespace PrimeFinTM2.TM2.CompressedConvolution

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmRange tmListScanMap
  tmListFlatten tmReplicate tmMergeSortNat tmEvalChannelPhi

/-! ## Section 1: Pure Point-List Syndrome XOR Pipeline & Algebraic Correctness -/

/-- Parameter bundle for `tmXorPointsIntoTape`: `((X, (L, W1)), (B1, (R2, P_f2)))`. -/
abbrev PointXorParams := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))
abbrev pointXorParamsEnc : PointXorParams → List Bool := pairBitEnc nat3Enc nat3Enc

/-- Encoding of a `(subblockIdx, syndromeVec)` record. -/
abbrev IdxVec := ℕ × List Bool
abbrev idxVecEnc : IdxVec → List Bool := pairBitEnc natEnc (listBitEnc boolBitEnc)

/-- Encoding of the collapse-stream state `(hasCur, (curIdx, curVec))`. -/
abbrev CollapseXorSt := Bool × IdxVec
abbrev collapseXorStEnc : CollapseXorSt → List Bool := pairBitEnc boolBitEnc idxVecEnc

/-- Step 1: filter `pts` to `[X, X + L)` preserving multiplicities. -/
def ptFilterStepFn (ctx : ℕ × ℕ) (x : ℕ) : List ℕ :=
  if decide (ctx.1 ≤ x) then
    if decide (x < ctx.2) then [x] else []
  else []

def ptFilterInInterval (X L : ℕ) (pts : List ℕ) : List ℕ :=
  (listScanMap (fun q : (ℕ × ℕ) × ℕ => (q.1, ptFilterStepFn q.1 q.2)) (X, X + L) pts).flatten

/-- Step 3: map `x ∈ [X, X + L)` to `((x - X) / W1, [Φ((x - X) % W1, t) | t < B1])`. -/
def ptToIdxVec (X W1 B1 R2 P_f2 x : ℕ) : IdxVec :=
  let d := x - X
  let q := d / W1
  let u := d % W1
  (q, (List.range B1).map fun t => evalChannelPhi ((u, t), (R2, P_f2)))

/-- Step 4: collapse adjacent equal subblock indices by XORing their `B1`-bit vectors. -/
def collapseXorStep (p : CollapseXorSt × IdxVec) : List IdxVec × CollapseXorSt :=
  let st := p.1; let r := p.2
  if st.1 then
    if decide (st.2.1 = r.1) then
      ([], (true, (st.2.1, xorBoolLists (st.2.2, r.2))))
    else
      ([st.2], (true, r))
  else
    ([], (true, r))

def collapseXorVecs (recs : List IdxVec) : List IdxVec :=
  let res := PrimeCounting.listScanRev collapseXorStep (false, (0, [])) recs
  let withLast := if res.1.1 then res.1.2 :: res.2 else res.2
  withLast.reverse

/-- Step 5: expand strictly-ascending `(i, vec)` with sentinel `(numBlocks, [])` into a flat tape. -/
abbrev ExpandSt := List Bool × ℕ
abbrev expandStEnc : ExpandSt → List Bool := pairBitEnc (listBitEnc boolBitEnc) natEnc

def expandXorStep (p : ExpandSt × IdxVec) : ExpandSt × List Bool :=
  let zeroBlk := p.1.1; let prevIdx := p.1.2
  let i := p.2.1; let vec := p.2.2
  let gap := i - prevIdx
  ((zeroBlk, i + 1), (List.replicate gap zeroBlk).flatten ++ vec)

def expandSparseSyndrome (numBlocks B1 : ℕ) (grouped : List IdxVec) : FlatSyndromeTape :=
  let zeroBlk := List.replicate B1 false
  (listScanMap expandXorStep (zeroBlk, 0) (grouped ++ [(numBlocks, [])])).flatten

/-- Full pure specification of `tmXorPointsIntoTape`. -/
def xorPointsIntoTapeFn (inp : FlatSyndromeTape × (PointXorParams × List ℕ)) : FlatSyndromeTape :=
  let T_in := inp.1
  let X := inp.2.1.1.1; let L := inp.2.1.1.2.1; let W1 := inp.2.1.1.2.2
  let B1 := inp.2.1.2.1; let R2 := inp.2.1.2.2.1; let P_f2 := inp.2.1.2.2.2
  let pts := inp.2.2
  let ptsIn := ptFilterInInterval X L pts
  let ptsSorted := mergeSortNat ptsIn
  let recs := ptsSorted.map (ptToIdxVec X W1 B1 R2 P_f2)
  let grouped := collapseXorVecs recs
  let deltaT := expandSparseSyndrome (L / W1) B1 grouped
  xorBoolLists (T_in, deltaT)

/-! ### Pure Algebraic Correctness Proofs -/

lemma ptFilterInInterval_count (X L : ℕ) (pts : List ℕ) (m : ℕ) :
    (ptFilterInInterval X L pts).count m = if X ≤ m ∧ m < X + L then pts.count m else 0 := by
  unfold ptFilterInInterval
  rw [listScanMap_constState_eq]
  induction pts with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.count_append, ih]
    unfold ptFilterStepFn; dsimp only
    by_cases h1 : X ≤ x <;> by_cases h2 : x < X + L <;> by_cases h3 : X ≤ m ∧ m < X + L
    · simp only [h1, h2, h3, decide_true, ↓reduceIte, List.count_cons]
      by_cases hxm : x = m
      · subst hxm; simp; omega
      · simp [hxm]
    · simp only [h1, h2, h3, decide_true, ↓reduceIte, List.count_singleton]
      have hne : m ≠ x := by intro heq; subst heq; exact h3 ⟨h1, h2⟩
      simp [Ne.symm hne]
    · simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.count_nil, zero_add, List.count_cons]
      have hne : x ≠ m := by intro heq; subst heq; exact h2 h3.2
      simp [hne, beq_iff_eq]
    · simp [h1, h2, h3]
    · simp only [h1, h3, decide_false, Bool.false_eq_true, ↓reduceIte, List.count_nil, zero_add, List.count_cons]
      have hne : x ≠ m := by intro heq; subst heq; exact h1 h3.1
      simp [hne, beq_iff_eq]
    · simp [h1, h3]
    · simp only [h1, h3, decide_false, Bool.false_eq_true, ↓reduceIte, List.count_nil, zero_add, List.count_cons]
      have hne : x ≠ m := by intro heq; subst heq; exact h1 h3.1
      simp [hne, beq_iff_eq]
    · simp [h1, h3]

lemma ptFilterInInterval_mem {X L : ℕ} {pts : List ℕ} {m : ℕ}
    (hm : m ∈ ptFilterInInterval X L pts) : X ≤ m ∧ m < X + L := by
  have hc : 0 < (ptFilterInInterval X L pts).count m := List.count_pos_iff.mpr hm
  rw [ptFilterInInterval_count] at hc
  by_contra h; simp [h] at hc

lemma ptFilterInInterval_length_le (X L : ℕ) (pts : List ℕ) :
    (ptFilterInInterval X L pts).length ≤ pts.length := by
  unfold ptFilterInInterval
  rw [listScanMap_constState_eq]
  induction pts with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 : (ptFilterStepFn (X, X + L) x).length ≤ 1 := by unfold ptFilterStepFn; dsimp only; split_ifs <;> simp
    omega

/-- XOR of bit `t` across all records in `recs` with first component `key`. -/
def xorKeyBit (recs : List IdxVec) (key t : ℕ) : Bool :=
  recs.foldl (fun acc r => if r.1 = key then xor acc (r.2.getD t false) else acc) false

private lemma xorKeyBit_foldl_init (recs : List IdxVec) (key t : ℕ) (b : Bool) :
    recs.foldl (fun acc r => if r.1 = key then xor acc (r.2.getD t false) else acc) b =
      xor b (xorKeyBit recs key t) := by
  unfold xorKeyBit
  induction recs generalizing b with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons]
    split_ifs
    · rw [ih, ih (xor false (r.2.getD t false))]
      set z := List.foldl (fun acc r => if r.1 = key then xor acc (r.2.getD t false) else acc) false rest
      cases b <;> cases (r.2.getD t false) <;> cases z <;> rfl
    · rw [ih]

lemma xorKeyBit_cons (r : IdxVec) (rest : List IdxVec) (key t : ℕ) :
    xorKeyBit (r :: rest) key t =
      xor (if r.1 = key then r.2.getD t false else false) (xorKeyBit rest key t) := by
  conv_lhs => unfold xorKeyBit; rw [List.foldl_cons]
  split_ifs
  · rw [xorKeyBit_foldl_init]; simp
  · simp [xorKeyBit]

lemma xorKeyBit_append (l1 l2 : List IdxVec) (key t : ℕ) :
    xorKeyBit (l1 ++ l2) key t = xor (xorKeyBit l1 key t) (xorKeyBit l2 key t) := by
  induction l1 with
  | nil => simp [xorKeyBit]
  | cons r rest ih =>
    simp only [List.cons_append, xorKeyBit_cons, ih]
    cases (if r.1 = key then r.2.getD t false else false) <;>
      cases xorKeyBit rest key t <;> cases xorKeyBit l2 key t <;> rfl

lemma xorKeyBit_reverse (l : List IdxVec) (key t : ℕ) :
    xorKeyBit l.reverse key t = xorKeyBit l key t := by
  induction l with
  | nil => simp [xorKeyBit]
  | cons r rest ih =>
    simp only [List.reverse_cons, xorKeyBit_append, ih]
    have hsing : xorKeyBit [r] key t = if r.1 = key then r.2.getD t false else false := by
      rw [xorKeyBit_cons]
      have h0 : xorKeyBit [] key t = false := rfl
      rw [h0, Bool.xor_false]
    rw [hsing, xorKeyBit_cons]
    cases xorKeyBit rest key t <;> cases (if r.1 = key then r.2.getD t false else false) <;> rfl

lemma xorKeyBit_zero_of_not_mem {l : List IdxVec} {key t : ℕ}
    (h : ∀ r ∈ l, r.1 ≠ key) : xorKeyBit l key t = false := by
  induction l with
  | nil => simp [xorKeyBit]
  | cons r rest ih =>
    rw [xorKeyBit_cons, ih (fun x hx => h x (List.mem_cons_of_mem r hx))]
    simp [h r List.mem_cons_self]

/-- Correctness invariant for `collapseXorVecs` on key-sorted input `recs`. -/
lemma collapseXorVecs_spec (B1 : ℕ) (recs : List IdxVec)
    (hsorted : (recs.map Prod.fst).Pairwise (· ≤ ·))
    (hlen : ∀ r ∈ recs, r.2.length = B1) :
    let out := collapseXorVecs recs
    (out.map Prod.fst).Pairwise (· < ·) ∧
    (∀ r ∈ out, r.2.length = B1 ∧ r.1 ∈ recs.map Prod.fst) ∧
    (∀ key t, t < B1 → xorKeyBit out key t = xorKeyBit recs key t) := by
  -- Prove invariant of `listScanRev collapseXorStep st ls` generalizing `st`.
  have hinv : ∀ (ls : List IdxVec) (st : CollapseXorSt),
      (ls.map Prod.fst).Pairwise (· ≤ ·) →
      (∀ r ∈ ls, r.2.length = B1) →
      (st.1 = true → st.2.2.length = B1 ∧ (∀ r ∈ ls, st.2.1 ≤ r.1)) →
      let res := PrimeCounting.listScanRev collapseXorStep st ls
      let flush := (if res.1.1 then res.1.2 :: res.2 else res.2).reverse
      (flush.map Prod.fst).Pairwise (· < ·) ∧
      (∀ r ∈ flush, r.2.length = B1 ∧ (r.1 ∈ ls.map Prod.fst ∨ (st.1 = true ∧ r.1 = st.2.1))) ∧
      (∀ key t, t < B1 →
        xorKeyBit flush key t =
          xor (if st.1 = true ∧ st.2.1 = key then st.2.2.getD t false else false) (xorKeyBit ls key t)) ∧
      (st.1 = true → ∀ r ∈ flush, st.2.1 ≤ r.1) := by
    intro ls; induction ls with
    | nil =>
      intro st _ _ hst
      rcases st with ⟨has, ⟨ci, cv⟩⟩
      simp only [PrimeCounting.listScanRev]
      cases has
      · simp [xorKeyBit]
      · simp only [↓reduceIte, List.reverse_singleton, List.map_singleton, List.pairwise_singleton]
        have hst' := hst rfl
        refine ⟨trivial, fun r hr => ?_, ?_, fun _ r hr => ?_⟩
        · rcases List.mem_singleton.mp hr with rfl
          exact ⟨hst'.1, Or.inr ⟨trivial, rfl⟩⟩
        · intro key t _
          rw [xorKeyBit_cons]
          have h0 : xorKeyBit [] key t = false := rfl
          rw [h0, Bool.xor_false, Bool.xor_false]
          simp
        · rcases List.mem_singleton.mp hr with rfl
          exact le_rfl
    | cons r rest ih =>
      intro st hsort hrlen hst
      rw [List.map_cons, List.pairwise_cons] at hsort
      have hr_len : r.2.length = B1 := hrlen r List.mem_cons_self
      have hrest_len : ∀ x ∈ rest, x.2.length = B1 := fun x hx => hrlen x (List.mem_cons_of_mem r hx)
      have hrest_ge : ∀ x ∈ rest, r.1 ≤ x.1 := fun x hx => hsort.1 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases st with ⟨has, ⟨ci, cv⟩⟩
      cases has
      · -- `has = false`: step emits `[]`, new state `(true, r)`
        have hstep : collapseXorStep ((false, (ci, cv)), r) = ([], (true, r)) := rfl
        simp only [PrimeCounting.listScanRev, hstep, List.append_nil]
        have hrec := ih (true, r) hsort.2 hrest_len (fun _ => ⟨hr_len, hrest_ge⟩)
        dsimp only at hrec ⊢
        refine ⟨hrec.1, ?_, ?_, fun h => by cases h⟩
        · intro x hx
          rcases hrec.2.1 x hx with ⟨hxlen, hx1 | ⟨_, hx2⟩⟩
          · exact ⟨hxlen, Or.inl (List.mem_cons_of_mem r.1 hx1)⟩
          · exact ⟨hxlen, Or.inl (hx2 ▸ List.mem_cons_self)⟩
        · intro key t ht
          rw [hrec.2.2.1 key t ht, xorKeyBit_cons]
          simp
      · -- `has = true`
        have hst' := hst rfl
        dsimp only at hst'
        have hci_le_r : ci ≤ r.1 := hst'.2 r List.mem_cons_self
        by_cases heq : ci = r.1
        · -- Same key: XOR into accumulator, emit `[]`
          have hstep : collapseXorStep ((true, (ci, cv)), r) = ([], (true, (ci, xorBoolLists (cv, r.2)))) := by
            unfold collapseXorStep; simp [heq]
          simp only [PrimeCounting.listScanRev, hstep, List.append_nil]
          have hxor_len : (xorBoolLists (cv, r.2)).length = B1 := by
            rw [xorBoolLists_length, hst'.1, hr_len, min_self]
          have hrec := ih (true, (ci, xorBoolLists (cv, r.2))) hsort.2 hrest_len
            (fun _ => ⟨hxor_len, fun x hx => le_trans hci_le_r (hrest_ge x hx)⟩)
          dsimp only at hrec ⊢
          refine ⟨hrec.1, ?_, ?_, fun _ => hrec.2.2.2 rfl⟩
          · intro x hx
            rcases hrec.2.1 x hx with ⟨hxlen, hx1 | ⟨_, hx2⟩⟩
            · exact ⟨hxlen, Or.inl (List.mem_cons_of_mem r.1 hx1)⟩
            · exact ⟨hxlen, Or.inr ⟨trivial, hx2⟩⟩
          · intro key t ht
            rw [hrec.2.2.1 key t ht, xorKeyBit_cons]
            by_cases hk : ci = key
            · have hrk : r.1 = key := heq ▸ hk
              simp only [true_and, hk, hrk, ↓reduceIte]
              rw [xorBoolLists_getD _ _ t (by rw [hst'.1]; exact ht) (by rw [hr_len]; exact ht)]
              cases cv.getD t false <;> cases r.2.getD t false <;> cases xorKeyBit rest key t <;> rfl
            · have hrk : r.1 ≠ key := heq ▸ hk
              simp only [true_and, hk, hrk, ↓reduceIte, Bool.false_xor]
        · -- Strictly greater key (`ci < r.1`): emit `(ci, cv)`, start new group `(true, r)`
          have hci_lt_r : ci < r.1 := lt_of_le_of_ne hci_le_r heq
          have hstep : collapseXorStep ((true, (ci, cv)), r) = ([(ci, cv)], (true, r)) := by
            unfold collapseXorStep; simp [heq]
          simp only [PrimeCounting.listScanRev, hstep]
          have hrec := ih (true, r) hsort.2 hrest_len (fun _ => ⟨hr_len, hrest_ge⟩)
          dsimp only at hrec ⊢
          set res := PrimeCounting.listScanRev collapseXorStep (true, r) rest
          set flushR := (if res.1.1 then res.1.2 :: res.2 else res.2).reverse
          have hflush_eq : (if res.1.1 then res.1.2 :: (res.2 ++ [(ci, cv)]) else res.2 ++ [(ci, cv)]).reverse =
              (ci, cv) :: flushR := by
            dsimp only [flushR]
            cases res.1.1 <;> simp
          rw [hflush_eq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun y hy => ?_, hrec.1⟩
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            exact lt_of_lt_of_le hci_lt_r (hrec.2.2.2 rfl x hx)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact ⟨hst'.1, Or.inr ⟨trivial, rfl⟩⟩
            · rcases hrec.2.1 x hxr with ⟨hxlen, hx1 | ⟨_, hx2⟩⟩
              · exact ⟨hxlen, Or.inl (List.mem_cons_of_mem r.1 hx1)⟩
              · exact ⟨hxlen, Or.inl (hx2 ▸ List.mem_cons_self)⟩
          · intro key t ht
            rw [xorKeyBit_cons, hrec.2.2.1 key t ht, xorKeyBit_cons]
            simp only [true_and]
          · intro _ x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact le_rfl
            · exact le_trans hci_le_r (hrec.2.2.2 rfl x hxr)
  have h := hinv recs (false, (0, [])) hsorted hlen (fun hf => by cases hf)
  dsimp only at h
  refine ⟨h.1, fun r hr => ?_, fun key t ht => ?_⟩
  · rcases h.2.1 r hr with ⟨h1, h2 | ⟨hf, _⟩⟩
    · exact ⟨h1, h2⟩
    · cases hf
  · have h3 := h.2.2.1 key t ht
    simpa [collapseXorVecs] using h3

/-- Correctness of `expandSparseSyndrome` on strictly ascending `grouped`. -/
lemma expandSparseSyndrome_spec (numBlocks B1 : ℕ) (grouped : List IdxVec)
    (hinc : (grouped.map Prod.fst).Pairwise (· < ·))
    (hlen : ∀ r ∈ grouped, r.2.length = B1 ∧ r.1 < numBlocks) :
    let deltaT := expandSparseSyndrome numBlocks B1 grouped
    deltaT.length = numBlocks * B1 ∧
    (∀ i < numBlocks, ∀ t < B1,
      deltaT.getD (i * B1 + t) false = xorKeyBit grouped i t) := by
  have haux : ∀ (prev : ℕ) (gs : List IdxVec),
      (gs.map Prod.fst).Pairwise (· < ·) →
      (∀ r ∈ gs, prev ≤ r.1 ∧ r.1 < numBlocks ∧ r.2.length = B1) →
      prev ≤ numBlocks →
      let out := (listScanMap expandXorStep (List.replicate B1 false, prev) (gs ++ [(numBlocks, [])])).flatten
      out.length = (numBlocks - prev) * B1 ∧
      (∀ i, prev ≤ i → i < numBlocks → ∀ t < B1,
        out.getD ((i - prev) * B1 + t) false = xorKeyBit gs i t) := by
    intro prev gs; induction gs generalizing prev with
    | nil =>
      intro _ _ hpn
      simp only [List.nil_append, listScanMap, expandXorStep, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      have hlen_rep : (List.replicate (numBlocks - prev) (List.replicate B1 false)).flatten.length =
          (numBlocks - prev) * B1 := by
        simp
      refine ⟨hlen_rep, fun i hpi hin t ht => ?_⟩
      have hfalse : ∀ (k idx : ℕ), ((List.replicate k (List.replicate B1 false)).flatten).getD idx false = false := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro idx
          simp only [List.replicate_succ, List.flatten_cons, List.getD_eq_getElem?_getD]
          by_cases hlt : idx < B1
          · rw [List.getElem?_append_left (by simp [hlt])]
            simp [hlt]
          · rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.length_replicate]
            rw [← List.getD_eq_getElem?_getD]; exact ihk (idx - B1)
      rw [hfalse, xorKeyBit]; rfl
    | cons r rest ih =>
      intro hsort hmem hpn
      rw [List.map_cons, List.pairwise_cons] at hsort
      have hr := hmem r List.mem_cons_self
      have hrest : ∀ x ∈ rest, r.1 + 1 ≤ x.1 ∧ x.1 < numBlocks ∧ x.2.length = B1 := fun x hx => by
        have hx' := hmem x (List.mem_cons_of_mem r hx)
        have hlt := hsort.1 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
        exact ⟨by omega, hx'.2.1, hx'.2.2⟩
      have hrec := ih (r.1 + 1) hsort.2 hrest (by omega)
      dsimp only at hrec
      simp only [List.cons_append, listScanMap, expandXorStep, List.flatten_cons]
      set gap := r.1 - prev
      set zeros := (List.replicate gap (List.replicate B1 false)).flatten
      set tail := (listScanMap expandXorStep (List.replicate B1 false, r.1 + 1) (rest ++ [(numBlocks, [])])).flatten
      have hzeros_len : zeros.length = gap * B1 := by
        dsimp only [zeros]; simp
      have hzeros_false : ∀ idx, zeros.getD idx false = false := by
        dsimp only [zeros]; clear hrec ih hzeros_len
        induction gap with
        | zero => intro _; simp
        | succ k ihk =>
          intro idx; simp only [List.replicate_succ, List.flatten_cons, List.getD_eq_getElem?_getD]
          by_cases hlt : idx < B1
          · rw [List.getElem?_append_left (by simp [hlt])]; simp [hlt]
          · rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.length_replicate]
            rw [← List.getD_eq_getElem?_getD]; exact ihk (idx - B1)
      refine ⟨?_, ?_⟩
      · rw [List.length_append, List.length_append, hzeros_len, hr.2.2, hrec.1]
        have h1 : numBlocks - prev = gap + 1 + (numBlocks - (r.1 + 1)) := by dsimp only [gap]; omega
        rw [h1]; ring
      · intro i hpi hin t ht
        rw [List.append_assoc]
        by_cases hi_lt : i < r.1
        · have hidx_lt : (i - prev) * B1 + t < zeros.length := by
            rw [hzeros_len]
            have h1 : (i - prev) + 1 ≤ gap := by dsimp only [gap]; omega
            have h2 := Nat.mul_le_mul_right B1 h1
            have h3 : ((i - prev) + 1) * B1 = (i - prev) * B1 + B1 := by ring
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt, ← List.getD_eq_getElem?_getD, hzeros_false]
          symm
          exact xorKeyBit_zero_of_not_mem (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxr
            · omega
            · have := (hrest x hxr).1; omega)
        · by_cases hi_eq : i = r.1
          · subst hi_eq
            have hidx_eq : (r.1 - prev) * B1 + t = zeros.length + t := by rw [hzeros_len]
            rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            rw [List.getElem?_append_left (by rw [hr.2.2]; exact ht), ← List.getD_eq_getElem?_getD]
            rw [xorKeyBit_cons, xorKeyBit_zero_of_not_mem (fun x hx => by have := (hrest x hx).1; omega)]
            simp
          · have hi_gt : r.1 + 1 ≤ i := by omega
            have hge1 : zeros.length ≤ (i - prev) * B1 + t := by
              rw [hzeros_len]
              have : gap ≤ i - prev := by dsimp only [gap]; omega
              have := Nat.mul_le_mul_right B1 this; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge1]
            have hge2 : r.2.length ≤ (i - prev) * B1 + t - zeros.length := by
              rw [hzeros_len, hr.2.2]
              have h1 : gap + 1 ≤ i - prev := by dsimp only [gap]; omega
              have h2 := Nat.mul_le_mul_right B1 h1
              have h3 : (gap + 1) * B1 = gap * B1 + B1 := by ring
              omega
            rw [List.getElem?_append_right hge2, ← List.getD_eq_getElem?_getD]
            have hsub : (i - prev) * B1 + t - zeros.length - r.2.length = (i - (r.1 + 1)) * B1 + t := by
              rw [hzeros_len, hr.2.2]
              have h1 : i - prev = gap + 1 + (i - (r.1 + 1)) := by dsimp only [gap]; omega
              rw [h1]
              have h2 : (gap + 1 + (i - (r.1 + 1))) * B1 = gap * B1 + B1 + (i - (r.1 + 1)) * B1 := by ring
              omega
            rw [hsub, hrec.2 i hi_gt hin t ht, xorKeyBit_cons]
            have hne : r.1 ≠ i := by omega
            simp [hne]
  have h := haux 0 grouped hinc (fun r hr => ⟨Nat.zero_le _, (hlen r hr).2, (hlen r hr).1⟩) (Nat.zero_le _)
  simpa [expandSparseSyndrome] using h

/-- Parity-XOR identity: XORing `evalChannelPhi ((u, t), (R2, P_f2))` over all `x ∈ pts` falling in
subblock `i` (`[X + i * W1, X + (i + 1) * W1)`) equals `syndromeBit W1 R2 P_f2 t (fun u => decide (pts.count (X + i * W1 + u) % 2 = 1))`. -/
lemma xorKeyBit_ptToIdxVec_eq_syndromeBit
    (X L W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) (pts : List ℕ)
    (i : ℕ) (hi : i < L / W1) (t : ℕ) (ht : t < B1) :
    let ptsIn := ptFilterInInterval X L pts
    let recs := (mergeSortNat ptsIn).map (ptToIdxVec X W1 B1 R2 P_f2)
    xorKeyBit recs i t =
      syndromeBit W1 R2 P_f2 t (fun u => decide (pts.count (X + i * W1 + u) % 2 = 1)) := by
  dsimp only
  -- First show `xorKeyBit (l.map (ptToIdxVec ...)) i t = decide ((∑ x ∈ l, if ... then 1 else 0) % 2 = 1)`.
  have hxor_parity : ∀ (l : List ℕ),
      xorKeyBit (l.map (ptToIdxVec X W1 B1 R2 P_f2)) i t =
        decide ((l.map fun x =>
          if (x - X) / W1 = i ∧ evalChannelPhi (((x - X) % W1, t), (R2, P_f2)) = true then (1 : ℕ) else 0).sum % 2 = 1) := by
    intro l; induction l with
    | nil => simp [xorKeyBit]
    | cons x rest ih =>
      simp only [List.map_cons, xorKeyBit_cons, ih, List.sum_cons]
      unfold ptToIdxVec; dsimp only
      have hget : ((List.range B1).map (fun t => evalChannelPhi (((x - X) % W1, t), (R2, P_f2)))).getD t false =
          evalChannelPhi (((x - X) % W1, t), (R2, P_f2)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
        rfl
      rw [hget]
      by_cases h1 : (x - X) / W1 = i <;>
        cases h2 : evalChannelPhi (((x - X) % W1, t), (R2, P_f2))
      · simp [h1]
      · simp only [h1, ↓reduceIte, Bool.true_xor]
        rcases Nat.mod_two_eq_zero_or_one (List.map (fun x => if (x - X) / W1 = i ∧ evalChannelPhi (((x - X) % W1, t), (R2, P_f2)) = true then 1 else 0) rest).sum with hm | hm <;>
          simp [Nat.add_mod, hm]
      · simp [h1]
      · simp [h1]
  rw [hxor_parity]
  -- By `mergeSortNat_perm`, the list sum over `mergeSortNat ptsIn` equals the list sum over `ptsIn`,
  -- which equals `∑ u ∈ Finset.range W1, pts.count (X + i * W1 + u) * (if evalChannelPhi ((u, t), (R2, P_f2)) then 1 else 0)`!
  have hperm_sum : ((mergeSortNat (ptFilterInInterval X L pts)).map fun x =>
      if (x - X) / W1 = i ∧ evalChannelPhi (((x - X) % W1, t), (R2, P_f2)) = true then (1 : ℕ) else 0).sum =
      ((ptFilterInInterval X L pts).map fun x =>
      if (x - X) / W1 = i ∧ evalChannelPhi (((x - X) % W1, t), (R2, P_f2)) = true then (1 : ℕ) else 0).sum :=
    ((mergeSortNat_perm _).map _).sum_eq
  rw [hperm_sum]
  have hcount_sum : ∀ (l : List ℕ), (∀ x ∈ l, X ≤ x) →
      (l.map fun x => if (x - X) / W1 = i ∧ evalChannelPhi (((x - X) % W1, t), (R2, P_f2)) = true then (1 : ℕ) else 0).sum =
      ∑ u ∈ Finset.range W1, l.count (X + i * W1 + u) *
        (if evalChannelPhi ((u, t), (R2, P_f2)) = true then (1 : ℕ) else 0) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hl
      have hxX : X ≤ x := hl x List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
      have hsplit : ∑ u ∈ Finset.range W1, (x :: rest).count (X + i * W1 + u) *
            (if evalChannelPhi ((u, t), (R2, P_f2)) = true then (1 : ℕ) else 0) =
          (∑ u ∈ Finset.range W1, (if x = X + i * W1 + u then (1 : ℕ) else 0) *
            (if evalChannelPhi ((u, t), (R2, P_f2)) = true then (1 : ℕ) else 0)) +
          ∑ u ∈ Finset.range W1, rest.count (X + i * W1 + u) *
            (if evalChannelPhi ((u, t), (R2, P_f2)) = true then (1 : ℕ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [List.count_cons]
        by_cases hxu : x = X + i * W1 + u
        · subst hxu; simp only [beq_self_eq_true, ↓reduceIte, one_mul]; ring
        · simp [hxu]
      rw [hsplit]
      congr 1
      by_cases hq : (x - X) / W1 = i
      · have hu_lt : (x - X) % W1 < W1 := Nat.mod_lt _ (by omega)
        have hx_eq : x = X + i * W1 + (x - X) % W1 := by
          have hdm := Nat.div_add_mod (x - X) W1
          rw [hq, mul_comm] at hdm; omega
        rw [Finset.sum_eq_single ((x - X) % W1)]
        · rw [← hx_eq]; simp [hq]
        · intro u _ hne
          have hxne : x ≠ X + i * W1 + u := by omega
          simp [hxne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hu_lt) hnot
      · symm
        simp only [hq, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu_lt := Finset.mem_range.mp hu
        have hxne : x ≠ X + i * W1 + u := by
          intro heq
          have : (x - X) / W1 = i := by
            have h1 : x - X = u + i * W1 := by omega
            rw [h1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu_lt, zero_add]
          exact hq this
        simp [hxne]
  rw [hcount_sum _ (fun x hx => (ptFilterInInterval_mem hx).1)]
  unfold syndromeBit
  refine congrArg (fun k => decide (k = 1)) ?_
  -- Match mod 2 of the two sums!
  have hmod2 : ∀ (s : Finset ℕ) (f g : ℕ → ℕ), (∀ u ∈ s, f u % 2 = g u % 2) → (∑ u ∈ s, f u) % 2 = (∑ u ∈ s, g u) % 2 := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := hfg a (Finset.mem_insert_self a s)
      have h2 := ih (fun u hu => hfg u (Finset.mem_insert_of_mem hu))
      omega
  refine hmod2 (Finset.range W1) _ _ fun u hu => ?_
  have hu_lt := Finset.mem_range.mp hu
  have hbound : X + i * W1 + u < X + L := by
    have h1 : (i + 1) * W1 ≤ (L / W1) * W1 := Nat.mul_le_mul_right W1 hi
    have h2 : (L / W1) * W1 ≤ L := Nat.div_mul_le_self L W1
    have h3 : (i + 1) * W1 = i * W1 + W1 := by ring
    omega
  rw [ptFilterInInterval_count]
  have hin : X ≤ X + i * W1 + u ∧ X + i * W1 + u < X + L := ⟨by omega, hbound⟩
  simp only [hin]
  cases evalChannelPhi ((u, t), (R2, P_f2))
  · simp
  · rcases Nat.mod_two_eq_zero_or_one (pts.count (X + i * W1 + u)) with hm | hm <;> simp [hm]

/-- **Top-Level Correctness of `xorPointsIntoTapeFn` (`tmXorPointsIntoTape_correct`):** -/
theorem tmXorPointsIntoTape_correct
    (X L W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) (hW1L : W1 ∣ L)
    (T_in : FlatSyndromeTape) (hTin : T_in.length = (L / W1) * B1)
    (pts : List ℕ) :
    let out := xorPointsIntoTapeFn (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), pts))
    out.length = (L / W1) * B1 ∧
    (∀ i < L / W1, ∀ t < B1,
      out.getD (i * B1 + t) false =
        xor (T_in.getD (i * B1 + t) false)
          (syndromeBit W1 R2 P_f2 t (fun u => decide (pts.count (X + i * W1 + u) % 2 = 1)))) := by
  dsimp only [xorPointsIntoTapeFn]
  set ptsIn := ptFilterInInterval X L pts
  set ptsSorted := mergeSortNat ptsIn
  set recs := ptsSorted.map (ptToIdxVec X W1 B1 R2 P_f2)
  set grouped := collapseXorVecs recs
  have hsorted : (recs.map Prod.fst).Pairwise (· ≤ ·) := by
    dsimp only [recs]; rw [List.map_map]
    exact (mergeSortNat_sorted ptsIn).map _ (fun a b hab => by
      dsimp only [Function.comp_apply, ptToIdxVec]
      exact Nat.div_le_div_right (Nat.sub_le_sub_right hab X))
  have hrlen : ∀ r ∈ recs, r.2.length = B1 := by
    intro r hr; rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    simp [ptToIdxVec]
  have hcol := collapseXorVecs_spec B1 recs hsorted hrlen
  dsimp only at hcol
  have hglen : ∀ r ∈ grouped, r.2.length = B1 ∧ r.1 < L / W1 := by
    intro r hr
    rcases hcol.2.1 r hr with ⟨hlen1, hmem1⟩
    refine ⟨hlen1, ?_⟩
    rcases List.mem_map.mp hmem1 with ⟨r0, hr0, heq1⟩
    rcases List.mem_map.mp hr0 with ⟨x, hx, rfl⟩
    rw [← heq1]; dsimp only [ptToIdxVec]
    have hx_in : x ∈ ptsIn := (mergeSortNat_perm ptsIn).subset hx
    have ⟨hx1, hx2⟩ := ptFilterInInterval_mem hx_in
    rcases hW1L with ⟨Q, hQ⟩
    have hLdiv : L / W1 = Q := by rw [hQ, Nat.mul_div_cancel_left Q (by omega)]
    rw [hLdiv]; rw [hQ] at hx2
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
  have hexp := expandSparseSyndrome_spec (L / W1) B1 grouped hcol.1 hglen
  dsimp only at hexp
  refine ⟨?_, ?_⟩
  · rw [xorBoolLists_length, hTin, hexp.1, min_self]
  · intro i hi t ht
    have hidx : i * B1 + t < (L / W1) * B1 := by
      have h1 : (i + 1) * B1 ≤ (L / W1) * B1 := Nat.mul_le_mul_right B1 hi
      have h2 : (i + 1) * B1 = i * B1 + B1 := by ring
      omega
    rw [xorBoolLists_getD _ _ (i * B1 + t) (by rw [hTin]; exact hidx) (by rw [hexp.1]; exact hidx)]
    rw [hexp.2 i hi t ht, hcol.2.2 i t ht]
    exact congrArg (xor (T_in.getD (i * B1 + t) false))
      (xorKeyBit_ptToIdxVec_eq_syndromeBit X L W1 B1 R2 P_f2 hW1 pts i hi t ht)

/-! ## Section 2: `TM2Spec` Implementation & Bounds for `tmXorPointsIntoTape` -/

-- Step 1: `tmPtFilterInInterval`
private noncomputable def tmPtFilterStepCore :=
  let eIn := pairBitEnc nat2Enc natEnc
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mX := TM2Spec.snd nat2Enc natEnc
  let mLo := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let mGe := TM2Spec.comp (TM2Spec.pair mLo mX) tmNatLe
  let mLt := TM2Spec.comp (TM2Spec.pair mX mHi) tmNatLt
  let mSing := TM2Spec.comp mX (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  TM2Spec.pair mCtx (TM2Spec.cond mGe (TM2Spec.cond mLt mSing mNil) mNil)

private noncomputable def tmPtFilterStep :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc nat2Enc (listBitEnc natEnc))
      (fun q => (q.1, ptFilterStepFn q.1 q.2)) :=
  tmSpecCongr tmPtFilterStepCore (fun _ => rfl)

private lemma isLinM_tmPtFilterStep : IsLinM tmPtFilterStep := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 6 * C0, fun q _ => ?_⟩
  rcases q with ⟨⟨lo, hi⟩, x⟩
  set L := (pairBitEnc nat2Enc natEnc ((lo, hi), x)).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hInL : (pairBitEnc nat2Enc natEnc ((lo, hi), x)).length ≤ L := by dsimp only [L]; omega
  have hctxL : (nat2Enc (lo, hi)).length ≤ L := by
    have := pairBitEnc_length nat2Enc natEnc ((lo, hi), x); dsimp only [L] at this ⊢; omega
  have hparts : (natEnc lo).length + (natEnc hi).length + (natEnc x).length ≤ L := by
    have h0 := pairBitEnc_length nat2Enc natEnc ((lo, hi), x)
    have h1 := pairBitEnc_length natEnc natEnc (lo, hi)
    dsimp only [L, nat2Enc] at h0 h1 ⊢; omega
  have hloL : (natEnc lo).length ≤ L := by omega
  have hhiL : (natEnc hi).length ≤ L := by omega
  have hxL : (natEnc x).length ≤ L := by omega
  have hSingL : (listBitEnc natEnc [x]).length ≤ 4 * L := by simp [listBitEnc_length]; omega
  have hNilL : (listBitEnc natEnc ([] : List ℕ)).length ≤ 4 * L := by simp [listBitEnc]
  have hOutL : (listBitEnc natEnc (ptFilterStepFn (lo, hi) x)).length ≤ 4 * L := by
    unfold ptFilterStepFn; dsimp only; split_ifs <;> [exact hSingL; exact hNilL; exact hNilL]
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hL_C : L ≤ C0 * L := Nat.le_mul_of_pos_left L hC1
  have hle_t : tmNatLe.timeOf (lo, x) ≤ 60 * L := by have h := tmNatLe_timeOf_le (lo, x); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (lo, x) ≤ 60 * L := by have h := tmNatLe_spaceOf_le (lo, x); dsimp only at h; omega
  have hlt_t : tmNatLt.timeOf (x, hi) ≤ 60 * L := by have h := tmNatLt_timeOf_le (x, hi); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (x, hi) ≤ 60 * L := by have h := tmNatLt_spaceOf_le (x, hi); dsimp only at h; omega
  have hsg := hCs x trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf x ≤ 2 * (C0 * L) := by
    have h1 : Cs * ((natEnc x).length + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * L) = 2 * (C0 * L) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natEnc).spaceOf x ≤ 2 * (C0 * L) := by
    have h1 : Cs * ((natEnc x).length + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * L) = 2 * (C0 * L) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat2Enc natEnc
  let mCtx := TM2Spec.fst nat2Enc natEnc
  let mX := TM2Spec.snd nat2Enc natEnc
  let mLo := TM2Spec.comp mCtx (TM2Spec.fst natEnc natEnc)
  let mHi := TM2Spec.comp mCtx (TM2Spec.snd natEnc natEnc)
  let mGe := TM2Spec.comp (TM2Spec.pair mLo mX) tmNatLe
  let mLt := TM2Spec.comp (TM2Spec.pair mX mHi) tmNatLt
  let mSing := TM2Spec.comp mX (tmListSingleton natEnc)
  let mNil := TM2Spec.const eIn (listBitEnc natEnc) []
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat2Enc natEnc ((lo, hi), x) hctxL hxL
  have ⟨hX_t, hX_s⟩ := tm_snd_ts nat2Enc natEnc ((lo, hi), x) hctxL hxL
  have ⟨hLf_t, hLf_s⟩ := tm_fst_ts natEnc natEnc (lo, hi) hloL hhiL
  have ⟨hHf_t, hHf_s⟩ := tm_snd_ts natEnc natEnc (lo, hi) hloL hhiL
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) ((lo, hi), x) hCx_t hCx_s hLf_t hLf_s hInL hctxL hloL
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) ((lo, hi), x) hCx_t hCx_s hHf_t hHf_s hInL hctxL hhiL
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have ⟨hGp_t, hGp_s, hGp_o⟩ := tm_pair_ts mLo mX ((lo, hi), x) hLo_t hLo_s hX_t hX_s hInL hloL hxL
  have ⟨hGe_t, hGe_s⟩ := tm_comp_ts _ tmNatLe ((lo, hi), x) hGp_t hGp_s hle_t hle_s hInL hGp_o (hbL _)
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts mX mHi ((lo, hi), x) hX_t hX_s hHi_t hHi_s hInL hxL hhiL
  have ⟨hLt_t, hLt_s⟩ := tm_comp_ts _ tmNatLt ((lo, hi), x) hLp_t hLp_s hlt_t hlt_s hInL hLp_o (hbL _)
  have ⟨hSg_t, hSg_s⟩ := tm_comp_ts mX (tmListSingleton natEnc) ((lo, hi), x) hX_t hX_s hsg_t hsg_s hInL hxL hSingL
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] ((lo, hi), x) hInL hNilL
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mLt mSing mNil ((lo, hi), x) hLt_t hLt_s hSg_t hSg_s hNil_t hNil_s hInL hSingL hNilL
  have ⟨hC2_t, hC2_s, hC2_o⟩ := tm_cond_ts3 mGe (TM2Spec.cond mLt mSing mNil) mNil ((lo, hi), x) hGe_t hGe_s hC1_t hC1_s hNil_t hNil_s hInL hC1_o hNilL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx (TM2Spec.cond mGe (TM2Spec.cond mLt mSing mNil) mNil) ((lo, hi), x) hCx_t hCx_s hC2_t hC2_s hInL hctxL hC2_o
  have hm : 10 ^ 6 * C0 * L = 10 ^ 6 * (C0 * L) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have heq : tmPtFilterStep.timeOf ((lo, hi), x) = (TM2Spec.pair mCtx (TM2Spec.cond mGe (TM2Spec.cond mLt mSing mNil) mNil)).timeOf ((lo, hi), x) :=
      congrArg (fun X => X.timeOf ((lo, hi), x)) (rfl : tmPtFilterStepCore = TM2Spec.pair mCtx (TM2Spec.cond mGe (TM2Spec.cond mLt mSing mNil) mNil))
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * L; linarith only [hAll_t, hL_C, hL1, hm]
  · have heq : tmPtFilterStep.spaceOf ((lo, hi), x) = (TM2Spec.pair mCtx (TM2Spec.cond mGe (TM2Spec.cond mLt mSing mNil) mNil)).spaceOf ((lo, hi), x) :=
      congrArg (fun X => X.spaceOf ((lo, hi), x)) (rfl : tmPtFilterStepCore = TM2Spec.pair mCtx (TM2Spec.cond mGe (TM2Spec.cond mLt mSing mNil) mNil))
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * L; linarith only [hAll_s, hL_C, hL1, hm]
  · change (pairBitEnc nat2Enc (listBitEnc natEnc) ((lo, hi), ptFilterStepFn (lo, hi) x)).length ≤ 10 ^ 6 * C0 * L
    rw [pairBitEnc_length]; dsimp only; linarith only [hctxL, hOutL, hL_C, hL1, hm]

attribute [irreducible] tmPtFilterStep

-- Step 3: `tmEvalPhiVec` (`((u, (R2, P_f2)), B1) ↦ (List.range B1).map (fun t => evalChannelPhi ((u, t), (R2, P_f2)))`)
private noncomputable def tmPhiChanStepCore :=
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mT := TM2Spec.snd nat3Enc natEnc
  let mU := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mBit := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mT) mRP) tmEvalChannelPhi
  TM2Spec.pair mCtx mBit

private noncomputable def tmPhiChanStep :
    TM2Spec (pairBitEnc nat3Enc natEnc) (pairBitEnc nat3Enc boolBitEnc)
      (fun q => (q.1, evalChannelPhi ((q.1.1, q.2), q.1.2))) :=
  tmSpecCongr tmPhiChanStepCore (fun _ => rfl)

private lemma tmPhiChanStep_bounds :
    ∃ C : ℕ, ∀ (u R2 P_f2 t W : ℕ), 1 ≤ W →
      (natEnc u).length ≤ W → (natEnc R2).length ≤ W → (natEnc P_f2).length ≤ W → (natEnc t).length ≤ W →
      tmPhiChanStep.timeOf ((u, (R2, P_f2)), t) ≤ C * W ^ 3 ∧
      tmPhiChanStep.spaceOf ((u, (R2, P_f2)), t) ≤ C * W := by
  obtain ⟨Ct, hCt⟩ := tmEvalChannelPhi_timeOf_le
  obtain ⟨Cs, hCs⟩ := tmEvalChannelPhi_spaceOf_le
  set C0 := Ct + Cs + 1
  refine ⟨10 ^ 5 * C0, fun u R2 P_f2 t W hW hu hR2 hPf2 ht => ?_⟩
  set ctx := (u, (R2, P_f2)); set q := (ctx, t)
  have hW2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW, hW2]
  have hW_3 : W ≤ W ^ 3 := le_trans hW2 hW3
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hW_C : W ≤ C0 * W := Nat.le_mul_of_pos_left W hC1
  have hW3_C : W ^ 3 ≤ C0 * W ^ 3 := Nat.le_mul_of_pos_left (W ^ 3) hC1
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hctxL : (nat3Enc ctx).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (u, (R2, P_f2))
    dsimp only [nat3Enc, ctx] at h1 ⊢; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 22 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hev_t : tmEvalChannelPhi.timeOf ((u, t), (R2, P_f2)) ≤ 100 * (C0 * W ^ 3) := by
    have h0 := hCt ((u, t), (R2, P_f2)); dsimp only at h0
    have h1 : (natEnc t).length + 1 ≤ 2 * W := by omega
    have h2 : ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 ≤ (4 * W) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : (2 * W) * (4 * W) ^ 2 = 32 * W ^ 3 := by ring
    have h4 : ((natEnc t).length + 1) ^ 2 ≤ 4 * W ^ 2 := by
      have ha := Nat.pow_le_pow_left h1 2
      have hb : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
      rw [hb] at ha; exact ha
    have h5 : ((natEnc t).length + 1) * ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 ≤ 32 * W ^ 3 :=
      le_trans (Nat.mul_le_mul h1 h2) (le_of_eq h3)
    have h6 : Ct * (36 * W ^ 3) + Ct ≤ C0 * (37 * W ^ 3) := by
      have ha : Ct ≤ C0 := by dsimp only [C0]; omega
      have hb : 1 ≤ W ^ 3 := le_trans hW hW_3
      nlinarith only [ha, hb]
    have h7 : C0 * (37 * W ^ 3) = 37 * (C0 * W ^ 3) := by ring
    have h8 : Ct * (((natEnc t).length + 1) * ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 +
        ((natEnc t).length + 1) ^ 2) + Ct ≤ Ct * (36 * W ^ 3) + Ct := by
      have := Nat.mul_le_mul_left Ct (by omega : ((natEnc t).length + 1) * ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 + ((natEnc t).length + 1) ^ 2 ≤ 36 * W ^ 3)
      omega
    linarith only [h0, h8, h6, h7, hW3_C, hW_3, hW]
  have hev_s : tmEvalChannelPhi.spaceOf ((u, t), (R2, P_f2)) ≤ 10 * (C0 * W) := by
    have h0 := hCs ((u, t), (R2, P_f2)); dsimp only at h0
    have h1 : Cs * ((natEnc u).length + (natEnc t).length + (natEnc R2).length + (natEnc P_f2).length + 1) + Cs ≤ C0 * (6 * W) := by
      have ha : Cs ≤ C0 := by dsimp only [C0]; omega
      nlinarith only [ha, hu, ht, hR2, hPf2, hW]
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    linarith only [h0, h1, h2, hW_C, hW]
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mT := TM2Spec.snd nat3Enc natEnc
  let mU := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mBit := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mT) mRP) tmEvalChannelPhi
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat3Enc natEnc q hctxL ht
  have ⟨hT_t, hT_s⟩ := tm_snd_ts nat3Enc natEnc q hctxL ht
  have ⟨hUf_t, hUf_s⟩ := tm_fst_ts natEnc nat2Enc ctx hu hRPL
  have ⟨hRPf_t, hRPf_s⟩ := tm_snd_ts natEnc nat2Enc ctx hu hRPL
  have ⟨hU_t, hU_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hUf_t hUf_s hInL hctxL hu
  have ⟨hRP_t, hRP_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hRPf_t hRPf_s hInL hctxL hRPL
  have ⟨hUT_t, hUT_s, hUT_o⟩ := tm_pair_ts mU mT q hU_t hU_s hT_t hT_s hInL hu ht
  have ⟨hArg_t, hArg_s, hArg_o⟩ := tm_pair_ts _ mRP q hUT_t hUT_s hRP_t hRP_s hInL hUT_o hRPL
  have hbL : (boolBitEnc (evalChannelPhi ((u, t), (R2, P_f2)))).length ≤ 1 := le_rfl
  have ⟨hBit_t, hBit_s⟩ := tm_comp_ts _ tmEvalChannelPhi q hArg_t hArg_s hev_t hev_s hInL hArg_o hbL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mBit q hCx_t hCx_s hBit_t hBit_s hInL hctxL hbL
  have hmT : 10 ^ 5 * C0 * W ^ 3 = 10 ^ 5 * (C0 * W ^ 3) := by ring
  have hmS : 10 ^ 5 * C0 * W = 10 ^ 5 * (C0 * W) := by ring
  refine ⟨?_, ?_⟩
  · have heq : tmPhiChanStep.timeOf q = (TM2Spec.pair mCtx mBit).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmPhiChanStepCore = TM2Spec.pair mCtx mBit)
    rw [heq]; change _ ≤ 10 ^ 5 * C0 * W ^ 3; linarith only [hAll_t, hW_3, hW3_C, hW, hmT]
  · have heq : tmPhiChanStep.spaceOf q = (TM2Spec.pair mCtx mBit).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmPhiChanStepCore = TM2Spec.pair mCtx mBit)
    rw [heq]; change _ ≤ 10 ^ 5 * C0 * W; linarith only [hAll_s, hW_C, hW, hmS]

attribute [irreducible] tmPhiChanStep

-- Step 3b: `tmPtToIdxVecStep`: `(params, x) ↦ (params, ptToIdxVec X W1 B1 R2 P_f2 x)`
private noncomputable def tmPtToIdxVecStepCore :=
  let mP := TM2Spec.fst pointXorParamsEnc natEnc
  let mXval := TM2Spec.snd pointXorParamsEnc natEnc
  let mXLW := TM2Spec.comp mP (TM2Spec.fst nat3Enc nat3Enc)
  let mBRP := TM2Spec.comp mP (TM2Spec.snd nat3Enc nat3Enc)
  let mX := TM2Spec.comp mXLW (TM2Spec.fst natEnc nat2Enc)
  let mW1 := TM2Spec.comp (TM2Spec.comp mXLW (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mB1 := TM2Spec.comp mBRP (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mBRP (TM2Spec.snd natEnc nat2Enc)
  let mD := TM2Spec.comp (TM2Spec.pair mXval mX) tmNatSub
  let mDM := TM2Spec.comp (TM2Spec.pair mD mW1) tmNatDivMod
  let mQ := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mU := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mRng := TM2Spec.comp mB1 tmRange
  let mVec := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mRP) mRng)
    (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiChanStep)
  TM2Spec.pair mP (TM2Spec.pair mQ mVec)

private lemma listBitEnc_bool_length (l : List Bool) :
    (listBitEnc boolBitEnc l).length = 4 * l.length := by
  induction l with
  | nil => simp [listBitEnc]
  | cons b r ih =>
    have hb : (boolBitEnc b).length = 1 := by cases b <;> rfl
    simp only [listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons, hb] at ih ⊢
    omega

private noncomputable def tmPtToIdxVecStep :
    TM2Spec (pairBitEnc pointXorParamsEnc natEnc) (pairBitEnc pointXorParamsEnc idxVecEnc)
      (fun q => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) :=
  tmSpecCongr tmPtToIdxVecStepCore (fun q => by
    dsimp only [tmPtToIdxVecStepCore, Function.comp_apply, ptToIdxVec]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact listScanMap_constState_eq (g := fun (ctx : ℕ × (ℕ × ℕ)) (t : ℕ) => evalChannelPhi ((ctx.1, t), ctx.2)) _ _)

private lemma tmPtToIdxVecStep_bounds :
    ∃ C : ℕ, ∀ (X L W1 B1 R2 P_f2 x W : ℕ), 1 ≤ W →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc W1).length ≤ W →
      (natEnc B1).length ≤ W → (natEnc R2).length ≤ W → (natEnc P_f2).length ≤ W →
      (natEnc x).length ≤ W →
      let p : PointXorParams := ((X, (L, W1)), (B1, (R2, P_f2)))
      tmPtToIdxVecStep.timeOf (p, x) ≤ C * ((B1 + 1) * W ^ 3) ∧
      tmPtToIdxVecStep.spaceOf (p, x) ≤ C * ((B1 + 1) * W) ∧
      (idxVecEnc (ptToIdxVec X W1 B1 R2 P_f2 x)).length ≤ 4 * (B1 + 1) + 4 * W := by
  obtain ⟨Cch, hCch⟩ := tmPhiChanStep_bounds
  obtain ⟨Cdm, hCdm⟩ := hasTSO_tmNatDivMod
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  set C0 := Cch + Cdm + Crng + 1
  refine ⟨10 ^ 8 * C0, fun X L W1 B1 R2 P_f2 x W hW hX hL hW1 hB1 hR2 hPf2 hx => ?_⟩
  set p : PointXorParams := ((X, (L, W1)), (B1, (R2, P_f2))); set q := (p, x)
  set d := x - X; set quo := d / W1; set u := d % W1
  have hW2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW, hW2]
  have hW_3 : W ≤ W ^ 3 := le_trans hW2 hW3
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  set BT := (B1 + 1) * W ^ 3; set BS := (B1 + 1) * W
  have hW3_BT : W ^ 3 ≤ BT := Nat.le_mul_of_pos_left _ (by omega : 1 ≤ B1 + 1)
  have hW2_BT : W ^ 2 ≤ BT := le_trans hW3 hW3_BT
  have hW_BT : W ≤ BT := le_trans hW_3 hW3_BT
  have hB1W_BT : (B1 + 1) * W ≤ BT := Nat.mul_le_mul_left (B1 + 1) hW_3
  have hB1_BT : B1 + 1 ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hW) hB1W_BT
  have hW_BS : W ≤ BS := Nat.le_mul_of_pos_left W (by omega : 1 ≤ B1 + 1)
  have hB1_BS : B1 + 1 ≤ BS := Nat.le_mul_of_pos_right _ hW
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXLWL : (nat3Enc (X, (L, W1))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (X, (L, W1))
    have h2 := pairBitEnc_length natEnc natEnc (L, W1)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hLW1L : (nat2Enc (L, W1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hBRPL : (nat3Enc (B1, (R2, P_f2))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (B1, (R2, P_f2))
    have h2 := pairBitEnc_length natEnc natEnc (R2, P_f2)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hpL : (pointXorParamsEnc p).length ≤ 30 * W := by
    dsimp only [pointXorParamsEnc, p]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc pointXorParamsEnc natEnc q).length ≤ 65 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hdL : (natEnc d).length ≤ W := le_trans (natEnc_length_sub_le x X) hx
  have hqL : (natEnc quo).length ≤ W := le_trans (natEnc_length_div_le d W1) hdL
  have huL : (natEnc u).length ≤ W := le_trans (natEnc_length_mono (Nat.mod_le d W1)) hdL
  have hdmL : (nat2Enc (quo, u)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hURPL : (nat3Enc (u, (R2, P_f2))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (u, (R2, P_f2))
    dsimp only [nat3Enc] at h1 ⊢; omega
  have hRng := hCrng B1 trivial; dsimp only at hRng
  have hRngSz : (B1 + 1) * ((natEnc B1).length + 1) ≤ 2 * BS := by
    have h1 := Nat.mul_le_mul_left (B1 + 1) (by omega : (natEnc B1).length + 1 ≤ 2 * W)
    have h2 : (B1 + 1) * (2 * W) = 2 * BS := by dsimp only [BS]; ring
    omega
  have hRng_t : tmRange.timeOf B1 ≤ 2 * (C0 * BT) := by
    have h1 : Crng * (2 * BS) ≤ C0 * (2 * BT) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS]; linarith only [hB1W_BT])
    have h2 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hRng.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRng_s : tmRange.spaceOf B1 ≤ 2 * (C0 * BS) := by
    have h1 : Crng * (2 * BS) ≤ C0 * (2 * BS) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
    have h2 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (le_trans (Nat.mul_le_mul_left Crng hRngSz) (h2 ▸ h1))
  have hRngL : (listBitEnc natEnc (List.range B1)).length ≤ 4 * BS := by
    have h1 := listBitEnc_natEnc_length_le hW (fun t ht => le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp ht))) hB1)
    rw [List.length_range] at h1
    have h2 : B1 * W ≤ BS := Nat.mul_le_mul_right W (by omega)
    omega
  have hStep : ∀ t ∈ List.range B1,
      (natEnc t).length ≤ W ∧
      tmPhiChanStep.timeOf ((u, (R2, P_f2)), t) ≤ Cch * W ^ 3 ∧
      tmPhiChanStep.spaceOf ((u, (R2, P_f2)), t) ≤ Cch * W ∧
      (boolBitEnc (evalChannelPhi (((u, (R2, P_f2)).1, t), (u, (R2, P_f2)).2))).length ≤ 1 := by
    intro t ht
    have htL : (natEnc t).length ≤ W := le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp ht))) hB1
    have h := hCch u R2 P_f2 t W hW huL hR2 hPf2 htL
    exact ⟨htL, h.1, h.2, le_rfl⟩
  have hSM := tmListScanMap_const_bounds (g := fun ctx t => evalChannelPhi ((ctx.1, t), ctx.2))
    tmPhiChanStep (u, (R2, P_f2)) (List.range B1)
    (9 * W) W (Cch * W ^ 3) (Cch * W) 1 hURPL hStep
  dsimp only at hSM
  set vec := listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => (q.1, evalChannelPhi ((q.1.1, q.2), q.1.2))) (u, (R2, P_f2)) (List.range B1)
  have hVecL : (listBitEnc boolBitEnc vec).length ≤ 4 * B1 := by
    have h1 := hSM.2.2.2; rw [List.length_range] at h1; omega
  have hOutL : (idxVecEnc (ptToIdxVec X W1 B1 R2 P_f2 x)).length ≤ 4 * (B1 + 1) + 4 * W := by
    dsimp only [idxVecEnc, ptToIdxVec]; rw [pairBitEnc_length]; dsimp only
    have h1 : vec = (List.range B1).map (fun t => evalChannelPhi ((u, t), (R2, P_f2))) := hSM.2.2.1
    rw [← h1]; dsimp only [quo, d] at hqL; omega
  have hW3_C : W ^ 3 ≤ C0 * W ^ 3 := Nat.le_mul_of_pos_left _ hC1
  have hBS_BT : BS ≤ BT := hB1W_BT
  have hSM_t : (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiChanStep).timeOf ((u, (R2, P_f2)), List.range B1) ≤
      500 * (C0 * BT) := by
    have h1 := hSM.1; rw [List.length_range] at h1
    have h2 : B1 * (2 * (Cch * W ^ 3) + 24 * (9 * W) + 10 * W + 8 * 1 + 60) ≤ 300 * (C0 * BT) := by
      have ha : 2 * (Cch * W ^ 3) + 24 * (9 * W) + 10 * W + 8 * 1 + 60 ≤ 300 * (C0 * W ^ 3) := by
        have h_ch : Cch * W ^ 3 ≤ C0 * W ^ 3 := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
        have h_w : W ≤ C0 * W ^ 3 := le_trans hW_3 hW3_C
        linarith only [h_ch, h_w, hW]
      have hb := Nat.mul_le_mul (by omega : B1 ≤ B1 + 1) ha
      have hc : (B1 + 1) * (300 * (C0 * W ^ 3)) = 300 * (C0 * BT) := by dsimp only [BT]; ring
      omega
    linarith only [h1, h2, hRngL, hVecL, hBS_BT, hB1W_BT, hB1_BT, hW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiChanStep).spaceOf ((u, (R2, P_f2)), List.range B1) ≤
      200 * (C0 * BS) := by
    have h1 : Cch * W ≤ C0 * BS := Nat.mul_le_mul (by dsimp only [C0]; omega) hW_BS
    linarith only [hSM.2.1, h1, hRngL, hVecL, hB1_BS, hW_BS, hBS_C, h1_BS]
  have hsub_t : tmNatSub.timeOf (x, X) ≤ 60 * W := by have h := tmNatSub_timeOf_le (x, X); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (x, X) ≤ 60 * W := by have h := tmNatSub_spaceOf_le (x, X); dsimp only at h; omega
  have hdm := hCdm (d, W1) trivial; dsimp only at hdm
  have hdm_t : tmNatDivMod.timeOf (d, W1) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc d).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 : Cdm * (9 * W ^ 2) ≤ C0 * (9 * BT) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by linarith only [hW2_BT])
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdm.1 (le_trans (Nat.mul_le_mul_left Cdm (h2 ▸ h1)) (h4 ▸ h3))
  have hdm_s : tmNatDivMod.spaceOf (d, W1) ≤ 3 * (C0 * BS) := by
    have h1 : (natEnc d).length + (natEnc W1).length + 1 ≤ 3 * BS := by linarith only [hdL, hW1, hW_BS, hW]
    have h2 : Cdm * (3 * BS) ≤ C0 * (3 * BS) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
    have h3 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdm.2.1 (le_trans (Nat.mul_le_mul_left Cdm h1) (h3 ▸ h2))
  let mP := TM2Spec.fst pointXorParamsEnc natEnc
  let mXval := TM2Spec.snd pointXorParamsEnc natEnc
  let mXLW := TM2Spec.comp mP (TM2Spec.fst nat3Enc nat3Enc)
  let mBRP := TM2Spec.comp mP (TM2Spec.snd nat3Enc nat3Enc)
  let mX := TM2Spec.comp mXLW (TM2Spec.fst natEnc nat2Enc)
  let mW1 := TM2Spec.comp (TM2Spec.comp mXLW (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
  let mB1 := TM2Spec.comp mBRP (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mBRP (TM2Spec.snd natEnc nat2Enc)
  let mD := TM2Spec.comp (TM2Spec.pair mXval mX) tmNatSub
  let mDM := TM2Spec.comp (TM2Spec.pair mD mW1) tmNatDivMod
  let mQ := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mU := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mRng := TM2Spec.comp mB1 tmRange
  let mVec := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mRP) mRng)
    (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiChanStep)
  have ⟨hP_t, hP_s⟩ := tm_fst_ts pointXorParamsEnc natEnc q hpL hx
  have ⟨hXv_t, hXv_s⟩ := tm_snd_ts pointXorParamsEnc natEnc q hpL hx
  have ⟨hXLWf_t, hXLWf_s⟩ := tm_fst_ts nat3Enc nat3Enc p hXLWL hBRPL
  have ⟨hBRPf_t, hBRPf_s⟩ := tm_snd_ts nat3Enc nat3Enc p hXLWL hBRPL
  have ⟨hXLW_t, hXLW_s⟩ := tm_comp_ts mP (TM2Spec.fst _ _) q hP_t hP_s hXLWf_t hXLWf_s hInL hpL hXLWL
  have ⟨hBRP_t, hBRP_s⟩ := tm_comp_ts mP (TM2Spec.snd _ _) q hP_t hP_s hBRPf_t hBRPf_s hInL hpL hBRPL
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat2Enc (X, (L, W1)) hX hLW1L
  have ⟨hLWf_t, hLWf_s⟩ := tm_snd_ts natEnc nat2Enc (X, (L, W1)) hX hLW1L
  have ⟨hX_t, hX_s⟩ := tm_comp_ts mXLW (TM2Spec.fst _ _) q hXLW_t hXLW_s hXf_t hXf_s hInL hXLWL hX
  have ⟨hLW_t, hLW_s⟩ := tm_comp_ts mXLW (TM2Spec.snd _ _) q hXLW_t hXLW_s hLWf_t hLWf_s hInL hXLWL hLW1L
  have ⟨hW1f_t, hW1f_s⟩ := tm_snd_ts natEnc natEnc (L, W1) hL hW1
  have ⟨hW1_t, hW1_s⟩ := tm_comp_ts _ (TM2Spec.snd _ _) q hLW_t hLW_s hW1f_t hW1f_s hInL hLW1L hW1
  have ⟨hB1f_t, hB1f_s⟩ := tm_fst_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1 hRPL
  have ⟨hRPf_t, hRPf_s⟩ := tm_snd_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1 hRPL
  have ⟨hB1_t, hB1_s⟩ := tm_comp_ts mBRP (TM2Spec.fst _ _) q hBRP_t hBRP_s hB1f_t hB1f_s hInL hBRPL hB1
  have ⟨hRP_t, hRP_s⟩ := tm_comp_ts mBRP (TM2Spec.snd _ _) q hBRP_t hBRP_s hRPf_t hRPf_s hInL hBRPL hRPL
  have ⟨hDp_t, hDp_s, hDp_o⟩ := tm_pair_ts mXval mX q hXv_t hXv_s hX_t hX_s hInL hx hX
  have ⟨hD_t, hD_s⟩ := tm_comp_ts _ tmNatSub q hDp_t hDp_s hsub_t hsub_s hInL hDp_o hdL
  have ⟨hDMp_t, hDMp_s, hDMp_o⟩ := tm_pair_ts mD mW1 q hD_t hD_s hW1_t hW1_s hInL hdL hW1
  have ⟨hDM_t, hDM_s⟩ := tm_comp_ts _ tmNatDivMod q hDMp_t hDMp_s hdm_t hdm_s hInL hDMp_o hdmL
  have ⟨hQf_t, hQf_s⟩ := tm_fst_ts natEnc natEnc (quo, u) hqL huL
  have ⟨hUf_t, hUf_s⟩ := tm_snd_ts natEnc natEnc (quo, u) hqL huL
  have ⟨hQ_t, hQ_s⟩ := tm_comp_ts mDM (TM2Spec.fst _ _) q hDM_t hDM_s hQf_t hQf_s hInL hdmL hqL
  have ⟨hU_t, hU_s⟩ := tm_comp_ts mDM (TM2Spec.snd _ _) q hDM_t hDM_s hUf_t hUf_s hInL hdmL huL
  have ⟨hRg_t, hRg_s⟩ := tm_comp_ts mB1 tmRange q hB1_t hB1_s hRng_t hRng_s hInL hB1 hRngL
  have ⟨hURPp_t, hURPp_s, hURPp_o⟩ := tm_pair_ts mU mRP q hU_t hU_s hRP_t hRP_s hInL huL hRPL
  have ⟨hVp_t, hVp_s, hVp_o⟩ := tm_pair_ts _ mRng q hURPp_t hURPp_s hRg_t hRg_s hInL hURPp_o hRngL
  have ⟨hVec_t0, hVec_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmPhiChanStep) q hVp_t hVp_s hSM_t hSM_s hInL hVp_o hVecL
  have hVec_t : mVec.timeOf q ≤ 10 ^ 7 * (C0 * BT) := by dsimp only [mVec]; linarith only [hVec_t0, hBS_BT, hW_BT, hB1W_BT, hB1_BT, hBT_C, h1_BT, hW]
  have hVec_s : mVec.spaceOf q ≤ 10 ^ 7 * (C0 * BS) := by dsimp only [mVec]; linarith only [hVec_s0, hW_BS, hB1_BS, hBS_C, h1_BS]
  have ⟨hQV_t, hQV_s, hQV_o⟩ := tm_pair_ts mQ mVec q hQ_t hQ_s hVec_t hVec_s hInL hqL hVecL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mP (TM2Spec.pair mQ mVec) q hP_t hP_s hQV_t hQV_s hInL hpL hQV_o
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : tmPtToIdxVecStep.timeOf q = (TM2Spec.pair mP (TM2Spec.pair mQ mVec)).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmPtToIdxVecStepCore = TM2Spec.pair mP (TM2Spec.pair mQ mVec))
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * BT; linarith only [hAll_t, hW_BT, hB1W_BT, hB1_BT, hBT_C, h1_BT, hmT]
  · have heq : tmPtToIdxVecStep.spaceOf q = (TM2Spec.pair mP (TM2Spec.pair mQ mVec)).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmPtToIdxVecStepCore = TM2Spec.pair mP (TM2Spec.pair mQ mVec))
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * BS; linarith only [hAll_s, hW_BS, hB1_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmPtToIdxVecStep

-- Step 4: `tmCollapseXorStep` and `tmCollapseXorVecs`
private noncomputable def tmCollapseXorStepCore :=
  let eIn := pairBitEnc collapseXorStEnc idxVecEnc
  let mSt := TM2Spec.fst collapseXorStEnc idxVecEnc
  let mRec := TM2Spec.snd collapseXorStEnc idxVecEnc
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc idxVecEnc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc idxVecEnc)
  let mCurI := TM2Spec.comp mCur (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mCurV := TM2Spec.comp mCur (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mRecI := TM2Spec.comp mRec (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mRecV := TM2Spec.comp mRec (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mEq := TM2Spec.comp (TM2Spec.pair mCurI mRecI) tmNatEq
  let mXorV := TM2Spec.comp (TM2Spec.pair mCurV mRecV) tmXorBoolLists
  let mTrue := TM2Spec.const eIn boolBitEnc true
  let mNil := TM2Spec.const eIn (listBitEnc idxVecEnc) []
  let mSame := TM2Spec.pair mNil (TM2Spec.pair mTrue (TM2Spec.pair mCurI mXorV))
  let mDiff := TM2Spec.pair (TM2Spec.comp mCur (tmListSingleton idxVecEnc)) (TM2Spec.pair mTrue mRec)
  let mFirst := TM2Spec.pair mNil (TM2Spec.pair mTrue mRec)
  TM2Spec.cond mHas (TM2Spec.cond mEq mSame mDiff) mFirst

private noncomputable def tmCollapseXorStep :
    TM2Spec (pairBitEnc collapseXorStEnc idxVecEnc) (pairBitEnc (listBitEnc idxVecEnc) collapseXorStEnc)
      collapseXorStep :=
  tmSpecCongr tmCollapseXorStepCore (fun _ => rfl)

private lemma isLinM_tmCollapseXorStep : IsLinM tmCollapseXorStep := by
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton idxVecEnc
  set C0 := Cx + Cs + 1
  refine ⟨10 ^ 7 * C0, fun q _ => ?_⟩
  rcases q with ⟨⟨has, ⟨ci, cv⟩⟩, ⟨ri, rv⟩⟩
  set st : CollapseXorSt := (has, (ci, cv)); set rec : IdxVec := (ri, rv)
  set L := (pairBitEnc collapseXorStEnc idxVecEnc (st, rec)).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hInL : (pairBitEnc collapseXorStEnc idxVecEnc (st, rec)).length ≤ L := by dsimp only [L]; omega
  have hstL : (collapseXorStEnc st).length ≤ L := by
    have := pairBitEnc_length collapseXorStEnc idxVecEnc (st, rec); dsimp only [L] at this ⊢; omega
  have hrecL : (idxVecEnc rec).length ≤ L := by
    have := pairBitEnc_length collapseXorStEnc idxVecEnc (st, rec); dsimp only [L] at this ⊢; omega
  have hcurL : (idxVecEnc (ci, cv)).length ≤ L := by
    have := pairBitEnc_length boolBitEnc idxVecEnc st; dsimp only [collapseXorStEnc, st] at hstL this; omega
  have hciL : (natEnc ci).length ≤ L := by
    have := pairBitEnc_length natEnc (listBitEnc boolBitEnc) (ci, cv); dsimp only [idxVecEnc] at hcurL this; omega
  have hcvL : (listBitEnc boolBitEnc cv).length ≤ L := by
    have := pairBitEnc_length natEnc (listBitEnc boolBitEnc) (ci, cv); dsimp only [idxVecEnc] at hcurL this; omega
  have hriL : (natEnc ri).length ≤ L := by
    have := pairBitEnc_length natEnc (listBitEnc boolBitEnc) (ri, rv); dsimp only [idxVecEnc, rec] at hrecL this; omega
  have hrvL : (listBitEnc boolBitEnc rv).length ≤ L := by
    have := pairBitEnc_length natEnc (listBitEnc boolBitEnc) (ri, rv); dsimp only [idxVecEnc, rec] at hrecL this; omega
  have hxvL : (listBitEnc boolBitEnc (xorBoolLists (cv, rv))).length ≤ 2 * L := by
    have h1 := listBitEnc_length_le_uniform boolBitEnc 1 (xorBoolLists (cv, rv)) (fun _ _ => le_rfl)
    have h2 : (listBitEnc boolBitEnc cv).length = 4 * cv.length := listBitEnc_bool_length cv
    rw [xorBoolLists_length] at h1; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hL_C : L ≤ C0 * L := Nat.le_mul_of_pos_left L hC1
  have heq_t : tmNatEq.timeOf (ci, ri) ≤ 60 * L := by have h := tmNatEq_timeOf_le (ci, ri); dsimp only at h; omega
  have heq_s : tmNatEq.spaceOf (ci, ri) ≤ 60 * L := by have h := tmNatEq_spaceOf_le (ci, ri); dsimp only at h; omega
  have hxor := hCx (cv, rv) trivial; dsimp only at hxor
  have hxor_t : tmXorBoolLists.timeOf (cv, rv) ≤ 6 * (C0 * L) := by
    have h1 : Cx * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (cv, rv)).length + 1) ≤ C0 * (6 * L) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by rw [pairBitEnc_length]; dsimp only; omega)
    have h2 : C0 * (6 * L) = 6 * (C0 * L) := by ring
    exact le_trans hxor.1 (h2 ▸ h1)
  have hxor_s : tmXorBoolLists.spaceOf (cv, rv) ≤ 6 * (C0 * L) := by
    have h1 : Cx * ((pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (cv, rv)).length + 1) ≤ C0 * (6 * L) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by rw [pairBitEnc_length]; dsimp only; omega)
    have h2 : C0 * (6 * L) = 6 * (C0 * L) := by ring
    exact le_trans hxor.2.1 (h2 ▸ h1)
  have hsg := hCs (ci, cv) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton idxVecEnc).timeOf (ci, cv) ≤ 2 * (C0 * L) := by
    have h1 : Cs * ((idxVecEnc (ci, cv)).length + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * L) = 2 * (C0 * L) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton idxVecEnc).spaceOf (ci, cv) ≤ 2 * (C0 * L) := by
    have h1 : Cs * ((idxVecEnc (ci, cv)).length + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (2 * L) = 2 * (C0 * L) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  have hbL : ∀ b : Bool, (boolBitEnc b).length ≤ 1 := fun _ => le_rfl
  have hNilL : (listBitEnc idxVecEnc ([] : List IdxVec)).length ≤ 1 := by simp [listBitEnc]
  have hSingL : (listBitEnc idxVecEnc [(ci, cv)]).length ≤ 4 * L := by simp [listBitEnc_length]; omega
  let eIn := pairBitEnc collapseXorStEnc idxVecEnc
  let mSt := TM2Spec.fst collapseXorStEnc idxVecEnc
  let mRec := TM2Spec.snd collapseXorStEnc idxVecEnc
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc idxVecEnc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc idxVecEnc)
  let mCurI := TM2Spec.comp mCur (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mCurV := TM2Spec.comp mCur (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mRecI := TM2Spec.comp mRec (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mRecV := TM2Spec.comp mRec (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mEq := TM2Spec.comp (TM2Spec.pair mCurI mRecI) tmNatEq
  let mXorV := TM2Spec.comp (TM2Spec.pair mCurV mRecV) tmXorBoolLists
  let mTrue := TM2Spec.const eIn boolBitEnc true
  let mNil := TM2Spec.const eIn (listBitEnc idxVecEnc) []
  let mSame := TM2Spec.pair mNil (TM2Spec.pair mTrue (TM2Spec.pair mCurI mXorV))
  let mDiff := TM2Spec.pair (TM2Spec.comp mCur (tmListSingleton idxVecEnc)) (TM2Spec.pair mTrue mRec)
  let mFirst := TM2Spec.pair mNil (TM2Spec.pair mTrue mRec)
  have ⟨hSt_t, hSt_s⟩ := tm_fst_ts collapseXorStEnc idxVecEnc (st, rec) hstL hrecL
  have ⟨hRc_t, hRc_s⟩ := tm_snd_ts collapseXorStEnc idxVecEnc (st, rec) hstL hrecL
  have ⟨hHf_t, hHf_s⟩ := tm_fst_ts boolBitEnc idxVecEnc st (hbL _) hcurL
  have ⟨hCf_t, hCf_s⟩ := tm_snd_ts boolBitEnc idxVecEnc st (hbL _) hcurL
  have ⟨hHas_t, hHas_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) (st, rec) hSt_t hSt_s hHf_t hHf_s hInL hstL (hbL _)
  have ⟨hCur_t, hCur_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) (st, rec) hSt_t hSt_s hCf_t hCf_s hInL hstL hcurL
  have ⟨hCIf_t, hCIf_s⟩ := tm_fst_ts natEnc (listBitEnc boolBitEnc) (ci, cv) hciL hcvL
  have ⟨hCVf_t, hCVf_s⟩ := tm_snd_ts natEnc (listBitEnc boolBitEnc) (ci, cv) hciL hcvL
  have ⟨hCI_t, hCI_s⟩ := tm_comp_ts mCur (TM2Spec.fst _ _) (st, rec) hCur_t hCur_s hCIf_t hCIf_s hInL hcurL hciL
  have ⟨hCV_t, hCV_s⟩ := tm_comp_ts mCur (TM2Spec.snd _ _) (st, rec) hCur_t hCur_s hCVf_t hCVf_s hInL hcurL hcvL
  have ⟨hRIf_t, hRIf_s⟩ := tm_fst_ts natEnc (listBitEnc boolBitEnc) (ri, rv) hriL hrvL
  have ⟨hRVf_t, hRVf_s⟩ := tm_snd_ts natEnc (listBitEnc boolBitEnc) (ri, rv) hriL hrvL
  have ⟨hRI_t, hRI_s⟩ := tm_comp_ts mRec (TM2Spec.fst _ _) (st, rec) hRc_t hRc_s hRIf_t hRIf_s hInL hrecL hriL
  have ⟨hRV_t, hRV_s⟩ := tm_comp_ts mRec (TM2Spec.snd _ _) (st, rec) hRc_t hRc_s hRVf_t hRVf_s hInL hrecL hrvL
  have ⟨hEqp_t, hEqp_s, hEqp_o⟩ := tm_pair_ts mCurI mRecI (st, rec) hCI_t hCI_s hRI_t hRI_s hInL hciL hriL
  have ⟨hEq_t, hEq_s⟩ := tm_comp_ts _ tmNatEq (st, rec) hEqp_t hEqp_s heq_t heq_s hInL hEqp_o (hbL _)
  have ⟨hXp_t, hXp_s, hXp_o⟩ := tm_pair_ts mCurV mRecV (st, rec) hCV_t hCV_s hRV_t hRV_s hInL hcvL hrvL
  have ⟨hXV_t, hXV_s⟩ := tm_comp_ts _ tmXorBoolLists (st, rec) hXp_t hXp_s hxor_t hxor_s hInL hXp_o hxvL
  have ⟨hTr_t, hTr_s⟩ := tm_const_ts eIn boolBitEnc true (st, rec) hInL (hbL _)
  have ⟨hNl_t, hNl_s⟩ := tm_const_ts eIn (listBitEnc idxVecEnc) [] (st, rec) hInL hNilL
  have ⟨hS1_t, hS1_s, hS1_o⟩ := tm_pair_ts mCurI mXorV (st, rec) hCI_t hCI_s hXV_t hXV_s hInL hciL hxvL
  have ⟨hS2_t, hS2_s, hS2_o⟩ := tm_pair_ts mTrue _ (st, rec) hTr_t hTr_s hS1_t hS1_s hInL (hbL _) hS1_o
  have ⟨hSm_t0, hSm_s0, hSm_o⟩ := tm_pair_ts mNil _ (st, rec) hNl_t hNl_s hS2_t hS2_s hInL hNilL hS2_o
  have hSm_t : mSame.timeOf (st, rec) ≤ 10 ^ 5 * (C0 * L) := by dsimp only [mSame]; linarith only [hSm_t0, hL_C, hL1]
  have hSm_s : mSame.spaceOf (st, rec) ≤ 10 ^ 5 * (C0 * L) := by dsimp only [mSame]; linarith only [hSm_s0, hL_C, hL1]
  have ⟨hSg_t, hSg_s⟩ := tm_comp_ts mCur (tmListSingleton idxVecEnc) (st, rec) hCur_t hCur_s hsg_t hsg_s hInL hcurL hSingL
  have ⟨hTR_t, hTR_s, hTR_o⟩ := tm_pair_ts mTrue mRec (st, rec) hTr_t hTr_s hRc_t hRc_s hInL (hbL _) hrecL
  have ⟨hDf_t0, hDf_s0, hDf_o⟩ := tm_pair_ts _ _ (st, rec) hSg_t hSg_s hTR_t hTR_s hInL hSingL hTR_o
  have hDf_t : mDiff.timeOf (st, rec) ≤ 10 ^ 5 * (C0 * L) := by dsimp only [mDiff]; linarith only [hDf_t0, hL_C, hL1]
  have hDf_s : mDiff.spaceOf (st, rec) ≤ 10 ^ 5 * (C0 * L) := by dsimp only [mDiff]; linarith only [hDf_s0, hL_C, hL1]
  have ⟨hFr_t0, hFr_s0, hFr_o⟩ := tm_pair_ts mNil _ (st, rec) hNl_t hNl_s hTR_t hTR_s hInL hNilL hTR_o
  have hFr_t : mFirst.timeOf (st, rec) ≤ 10 ^ 5 * (C0 * L) := by dsimp only [mFirst]; linarith only [hFr_t0, hL_C, hL1]
  have hFr_s : mFirst.spaceOf (st, rec) ≤ 10 ^ 5 * (C0 * L) := by dsimp only [mFirst]; linarith only [hFr_s0, hL_C, hL1]
  have hOutB : ∀ o, o ≤ 20 * L → o ≤ 20 * L := fun _ h => h
  have hSm_o' : (pairBitEnc (listBitEnc idxVecEnc) collapseXorStEnc ([], (true, (ci, xorBoolLists (cv, rv))))).length ≤ 20 * L := by
    dsimp only [collapseXorStEnc, idxVecEnc]
    rw [pairBitEnc_length, pairBitEnc_length, pairBitEnc_length]
    simp only [listBitEnc, boolBitEnc, List.length_nil, List.length_singleton]; omega
  have hDf_o' : (pairBitEnc (listBitEnc idxVecEnc) collapseXorStEnc ([(ci, cv)], (true, rec))).length ≤ 20 * L := by
    dsimp only [collapseXorStEnc]
    rw [pairBitEnc_length, pairBitEnc_length]
    simp only [boolBitEnc, List.length_singleton]; omega
  have hFr_o' : (pairBitEnc (listBitEnc idxVecEnc) collapseXorStEnc ([], (true, rec))).length ≤ 20 * L := by
    dsimp only [collapseXorStEnc]
    rw [pairBitEnc_length, pairBitEnc_length]
    simp only [listBitEnc, boolBitEnc, List.length_nil, List.length_singleton]; omega
  have ⟨hC1_t, hC1_s, hC1_o⟩ := tm_cond_ts3 mEq mSame mDiff (st, rec) hEq_t hEq_s hSm_t hSm_s hDf_t hDf_s hInL hSm_o' hDf_o'
  have ⟨hAll_t, hAll_s, hAll_o⟩ := tm_cond_ts3 mHas (TM2Spec.cond mEq mSame mDiff) mFirst (st, rec) hHas_t hHas_s hC1_t hC1_s hFr_t hFr_s hInL hC1_o hFr_o'
  have hm : 10 ^ 7 * C0 * L = 10 ^ 7 * (C0 * L) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have heq : tmCollapseXorStep.timeOf (st, rec) = (TM2Spec.cond mHas (TM2Spec.cond mEq mSame mDiff) mFirst).timeOf (st, rec) :=
      congrArg (fun X => X.timeOf (st, rec)) (rfl : tmCollapseXorStepCore = TM2Spec.cond mHas (TM2Spec.cond mEq mSame mDiff) mFirst)
    rw [heq]; change _ ≤ 10 ^ 7 * C0 * L; linarith only [hAll_t, hL_C, hL1, hm]
  · have heq : tmCollapseXorStep.spaceOf (st, rec) = (TM2Spec.cond mHas (TM2Spec.cond mEq mSame mDiff) mFirst).spaceOf (st, rec) :=
      congrArg (fun X => X.spaceOf (st, rec)) (rfl : tmCollapseXorStepCore = TM2Spec.cond mHas (TM2Spec.cond mEq mSame mDiff) mFirst)
    rw [heq]; change _ ≤ 10 ^ 7 * C0 * L; linarith only [hAll_s, hL_C, hL1, hm]
  · change (pairBitEnc (listBitEnc idxVecEnc) collapseXorStEnc (collapseXorStep (st, rec))).length ≤ 10 ^ 7 * C0 * L
    have ho : (pairBitEnc (listBitEnc idxVecEnc) collapseXorStEnc (collapseXorStep (st, rec))).length ≤ 20 * L := by
      unfold collapseXorStep; dsimp only [st]; cases has
      · exact hFr_o'
      · simp only [↓reduceIte]
        split_ifs
        · exact hSm_o'
        · exact hDf_o'
    linarith only [ho, hL_C, hL1, hm]

attribute [irreducible] tmCollapseXorStep

private noncomputable def tmCollapseXorVecsCore :=
  let eIn := listBitEnc idxVecEnc
  let mScan := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const eIn collapseXorStEnc (false, (0, []))) (TM2Spec.id eIn))
    (tmListScanStream tmCollapseXorStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst collapseXorStEnc (listBitEnc idxVecEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd collapseXorStEnc (listBitEnc idxVecEnc))
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc idxVecEnc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc idxVecEnc)
  let mWithLast := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons idxVecEnc)) mOut
  TM2Spec.comp mWithLast (tmListReverse idxVecEnc)

noncomputable def tmCollapseXorVecs :
    TM2Spec (listBitEnc idxVecEnc) (listBitEnc idxVecEnc) collapseXorVecs :=
  tmSpecCongr tmCollapseXorVecsCore (fun _ => rfl)

lemma tmCollapseXorVecs_bounds :
    ∃ C : ℕ, ∀ (B1 W : ℕ) (recs : List IdxVec), 1 ≤ W →
      (∀ r ∈ recs, (natEnc r.1).length ≤ W ∧ r.2.length = B1) →
      tmCollapseXorVecs.timeOf recs ≤ C * ((recs.length + 1) * (B1 + W)) ∧
      tmCollapseXorVecs.spaceOf recs ≤ C * ((recs.length + 1) * (B1 + W)) ∧
      (listBitEnc idxVecEnc (collapseXorVecs recs)).length ≤ 20 * ((recs.length + 1) * (B1 + W)) := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmCollapseXorStep
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons idxVecEnc
  obtain ⟨Cr, hCr⟩ := hasTSO_tmListReverse idxVecEnc
  set C0 := Cs + Cc + Cr + 1
  refine ⟨10 ^ 6 * C0, fun B1 W recs hW hrecs => ?_⟩
  have hrec_enc : ∀ r : IdxVec, (natEnc r.1).length ≤ W → r.2.length ≤ B1 →
      (idxVecEnc r).length ≤ 4 * (B1 + W) := fun r hr1 hr2 => by
    dsimp only [idxVecEnc]; rw [pairBitEnc_length]
    have hb : (listBitEnc boolBitEnc r.2).length = 4 * r.2.length := listBitEnc_bool_length r.2
    omega
  have hst_enc : ∀ st : CollapseXorSt, (natEnc st.2.1).length ≤ W → st.2.2.length ≤ B1 →
      (collapseXorStEnc st).length ≤ 4 * (B1 + W) + 4 := fun st h1 h2 => by
    dsimp only [collapseXorStEnc]; rw [pairBitEnc_length]
    have := hrec_enc st.2 h1 h2; simp only [boolBitEnc, List.length_singleton]; omega
  -- Stream invariant on `listScanRev collapseXorStep`
  have hinv : ∀ (ls : List IdxVec) (st : CollapseXorSt),
      (∀ r ∈ ls, (natEnc r.1).length ≤ W ∧ r.2.length = B1) →
      (natEnc st.2.1).length ≤ W → st.2.2.length ≤ B1 →
      let res := PrimeCounting.listScanRev collapseXorStep st ls
      (natEnc res.1.2.1).length ≤ W ∧ res.1.2.2.length ≤ B1 ∧
      res.2.length ≤ ls.length ∧
      (∀ r ∈ res.2, (natEnc r.1).length ≤ W ∧ r.2.length ≤ B1) ∧
      PrimeCounting.listScanTime collapseXorStEnc idxVecEnc idxVecEnc collapseXorStep tmCollapseXorStep.timeOf st ls ≤
        ls.length * (600 * (C0 * (B1 + W))) ∧
      PrimeCounting.listScanSpace collapseXorStEnc idxVecEnc idxVecEnc collapseXorStep tmCollapseXorStep.spaceOf st ls ≤
        200 * (C0 * (B1 + W)) := by
    intro ls; induction ls with
    | nil =>
      intro st _ h1 h2
      have hstL := hst_enc st h1 h2
      have hBW_C : B1 + W ≤ C0 * (B1 + W) := Nat.le_mul_of_pos_left _ (by dsimp only [C0]; omega)
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_nil,
        List.not_mem_nil, false_implies, implies_true, zero_mul]
      exact ⟨h1, h2, le_rfl, trivial, le_rfl, by linarith only [hstL, hBW_C, hW]⟩
    | cons r rest ih =>
      intro st hls h1 h2
      have hr := hls r List.mem_cons_self
      have hstL := hst_enc st h1 h2
      have hrL := hrec_enc r hr.1 (le_of_eq hr.2)
      have hstep_ok :
          let p' := collapseXorStep (st, r)
          (natEnc p'.2.2.1).length ≤ W ∧ p'.2.2.2.length ≤ B1 ∧
          p'.1.length ≤ 1 ∧ (∀ x ∈ p'.1, (natEnc x.1).length ≤ W ∧ x.2.length ≤ B1) ∧
          (listBitEnc idxVecEnc p'.1).length ≤ 10 * (B1 + W) := by
        unfold collapseXorStep; dsimp only
        cases st.1
        · simp [listBitEnc]; exact ⟨hr.1, le_of_eq hr.2⟩
        · simp only [↓reduceIte]
          split_ifs
          · simp [listBitEnc]
            exact ⟨h1, by rw [xorBoolLists_length]; exact le_trans (min_le_left _ _) h2⟩
          · simp only [List.length_singleton, le_refl, List.mem_singleton, forall_eq, true_and]
            refine ⟨hr.1, le_of_eq hr.2, ⟨h1, h2⟩, ?_⟩
            have := hrec_enc st.2 h1 h2; simp [listBitEnc_length]; omega
      have hrec := ih (collapseXorStep (st, r)).2 (fun x hx => hls x (List.mem_cons_of_mem r hx))
        hstep_ok.1 hstep_ok.2.1
      have hcs := hCs (st, r) trivial; dsimp only at hcs
      have hpin : (pairBitEnc collapseXorStEnc idxVecEnc (st, r)).length + 1 ≤ 25 * (B1 + W) := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hst'_L := hst_enc (collapseXorStep (st, r)).2 hstep_ok.1 hstep_ok.2.1
      have hcs_t : tmCollapseXorStep.timeOf (st, r) ≤ 25 * (C0 * (B1 + W)) := by
        have ha := Nat.mul_le_mul (by dsimp only [C0]; omega : Cs ≤ C0) hpin
        have hb : C0 * (25 * (B1 + W)) = 25 * (C0 * (B1 + W)) := by ring
        exact le_trans hcs.1 (hb ▸ ha)
      have hcs_s : tmCollapseXorStep.spaceOf (st, r) ≤ 25 * (C0 * (B1 + W)) := by
        have ha := Nat.mul_le_mul (by dsimp only [C0]; omega : Cs ≤ C0) hpin
        have hb : C0 * (25 * (B1 + W)) = 25 * (C0 * (B1 + W)) := by ring
        exact le_trans hcs.2.1 (hb ▸ ha)
      have hBW_C : B1 + W ≤ C0 * (B1 + W) := Nat.le_mul_of_pos_left _ (by dsimp only [C0]; omega)
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.length_append, List.length_cons]
      refine ⟨hrec.1, hrec.2.1, by omega, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hrec.2.2.2.1 x hx1
        · exact hstep_ok.2.2.2.1 x hx2
      · have hdist : (rest.length + 1) * (600 * (C0 * (B1 + W))) =
            600 * (C0 * (B1 + W)) + rest.length * (600 * (C0 * (B1 + W))) := by ring
        linarith only [hcs_t, hstL, hrL, hst'_L, hstep_ok.2.2.2.2, hrec.2.2.2.2.1, hBW_C, hdist, hW]
      · refine max_le (max_le (by linarith only [hcs_s, hBW_C, hW]) ?_) hrec.2.2.2.2.2
        linarith only [hstL, hrL, hst'_L, hstep_ok.2.2.2.2, hBW_C, hW]
  have hI := hinv recs (false, (0, [])) hrecs (by simp [natEnc_zero]) (Nat.zero_le _)
  set res := PrimeCounting.listScanRev collapseXorStep (false, (0, [])) recs
  set K := (recs.length + 1) * (B1 + W)
  have hBW_K : B1 + W ≤ K := Nat.le_mul_of_pos_left _ (by omega : 1 ≤ recs.length + 1)
  have hW_K : W ≤ K := le_trans (Nat.le_add_left W B1) hBW_K
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hInL : (listBitEnc idxVecEnc recs).length ≤ 10 * K := by
    have h1 := listBitEnc_length_le_uniform idxVecEnc (4 * (B1 + W)) recs (fun r hr => hrec_enc r (hrecs r hr).1 (le_of_eq (hrecs r hr).2))
    have h2 : recs.length * (2 * (4 * (B1 + W)) + 2) ≤ (recs.length + 1) * (10 * (B1 + W)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (recs.length + 1) * (10 * (B1 + W)) = 10 * K := by dsimp only [K]; ring
    omega
  have hSt0L : (collapseXorStEnc (false, (0, []))).length ≤ 10 * W := by
    have := hst_enc (false, (0, [])) (by simp [natEnc_zero]) (Nat.zero_le _)
    dsimp only [collapseXorStEnc, idxVecEnc]; rw [pairBitEnc_length, pairBitEnc_length]
    simp [boolBitEnc, natEnc_zero, listBitEnc]; omega
  have hStResL : (collapseXorStEnc res.1).length ≤ 8 * (B1 + W) := by
    have := hst_enc res.1 hI.1 hI.2.1; omega
  have hCurResL : (idxVecEnc res.1.2).length ≤ 4 * (B1 + W) := hrec_enc res.1.2 hI.1 hI.2.1
  have hOutResL : (listBitEnc idxVecEnc res.2).length ≤ 10 * K := by
    have h1 := listBitEnc_length_le_uniform idxVecEnc (4 * (B1 + W)) res.2 (fun r hr => hrec_enc r (hI.2.2.2.1 r hr).1 (hI.2.2.2.1 r hr).2)
    have h2 : res.2.length * (2 * (4 * (B1 + W)) + 2) ≤ (recs.length + 1) * (10 * (B1 + W)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (recs.length + 1) * (10 * (B1 + W)) = 10 * K := by dsimp only [K]; ring
    omega
  have hResPairL : (pairBitEnc collapseXorStEnc (listBitEnc idxVecEnc) res).length ≤ 28 * K := by
    rw [pairBitEnc_length]; linarith only [hStResL, hOutResL, hBW_K, h1_K]
  have hConsOutL : (listBitEnc idxVecEnc (res.1.2 :: res.2)).length ≤ 20 * K := by
    simp only [listBitEnc_length, List.map_cons, List.sum_cons]
    rw [← listBitEnc_length]; linarith only [hCurResL, hOutResL, hBW_K, h1_K]
  have hOutResL' : (listBitEnc idxVecEnc res.2).length ≤ 20 * K := by omega
  have hWithLastL : (listBitEnc idxVecEnc (if res.1.1 then res.1.2 :: res.2 else res.2)).length ≤ 20 * K := by
    split_ifs <;> [exact hConsOutL; exact hOutResL']
  have hFinalL : (listBitEnc idxVecEnc (collapseXorVecs recs)).length ≤ 20 * K := by
    unfold collapseXorVecs; rw [listBitEnc_reverse_len]; exact hWithLastL
  have hScan_t : (tmListScanStream tmCollapseXorStep).timeOf ((false, (0, [])), recs) ≤ 1000 * (C0 * K) := by
    have h0 := tmListScanStream_timeOf_le tmCollapseXorStep ((false, (0, [])), recs)
    dsimp only at h0
    have h1 : recs.length * (600 * (C0 * (B1 + W))) ≤ 600 * (C0 * K) := by
      have ha := Nat.mul_le_mul_right (600 * (C0 * (B1 + W))) (by omega : recs.length ≤ recs.length + 1)
      have hb : (recs.length + 1) * (600 * (C0 * (B1 + W))) = 600 * (C0 * K) := by dsimp only [K]; ring
      omega
    linarith only [h0, hI.2.2.2.2.1, h1, hSt0L, hInL, hStResL, hBW_K, hW_K, hK_C, h1_K]
  have hScan_s : (tmListScanStream tmCollapseXorStep).spaceOf ((false, (0, [])), recs) ≤ 500 * (C0 * K) := by
    have h0 := tmListScanStream_spaceOf_le tmCollapseXorStep ((false, (0, [])), recs)
    dsimp only at h0
    have h1 : C0 * (B1 + W) ≤ C0 * K := Nat.mul_le_mul_left C0 hBW_K
    linarith only [h0, hI.2.2.2.2.2, h1, hSt0L, hInL, hStResL, hOutResL, hBW_K, hW_K, hK_C, h1_K]
  have hcn := hCc (res.1.2, res.2) trivial; dsimp only at hcn
  have hcn_t : (tmListCons idxVecEnc).timeOf (res.1.2, res.2) ≤ 24 * (C0 * K) := by
    have h1 : Cc * ((pairBitEnc idxVecEnc (listBitEnc idxVecEnc) (res.1.2, res.2)).length + 1) ≤ C0 * (24 * K) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by rw [pairBitEnc_length]; dsimp only; linarith only [hCurResL, hOutResL, hBW_K, h1_K])
    have h2 : C0 * (24 * K) = 24 * (C0 * K) := by ring
    exact le_trans hcn.1 (h2 ▸ h1)
  have hcn_s : (tmListCons idxVecEnc).spaceOf (res.1.2, res.2) ≤ 24 * (C0 * K) := by
    have h1 : Cc * ((pairBitEnc idxVecEnc (listBitEnc idxVecEnc) (res.1.2, res.2)).length + 1) ≤ C0 * (24 * K) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by rw [pairBitEnc_length]; dsimp only; linarith only [hCurResL, hOutResL, hBW_K, h1_K])
    have h2 : C0 * (24 * K) = 24 * (C0 * K) := by ring
    exact le_trans hcn.2.1 (h2 ▸ h1)
  have hrv := hCr (if res.1.1 then res.1.2 :: res.2 else res.2) trivial; dsimp only at hrv
  have hrv_t : (tmListReverse idxVecEnc).timeOf (if res.1.1 then res.1.2 :: res.2 else res.2) ≤ 21 * (C0 * K) := by
    have h1 : Cr * ((listBitEnc idxVecEnc (if res.1.1 then res.1.2 :: res.2 else res.2)).length + 1) ≤ C0 * (21 * K) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by linarith only [hWithLastL, h1_K])
    have h2 : C0 * (21 * K) = 21 * (C0 * K) := by ring
    exact le_trans hrv.1 (h2 ▸ h1)
  have hrv_s : (tmListReverse idxVecEnc).spaceOf (if res.1.1 then res.1.2 :: res.2 else res.2) ≤ 21 * (C0 * K) := by
    have h1 : Cr * ((listBitEnc idxVecEnc (if res.1.1 then res.1.2 :: res.2 else res.2)).length + 1) ≤ C0 * (21 * K) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) (by linarith only [hWithLastL, h1_K])
    have h2 : C0 * (21 * K) = 21 * (C0 * K) := by ring
    exact le_trans hrv.2.1 (h2 ▸ h1)
  let eIn := listBitEnc idxVecEnc
  let mScan := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const eIn collapseXorStEnc (false, (0, []))) (TM2Spec.id eIn))
    (tmListScanStream tmCollapseXorStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst collapseXorStEnc (listBitEnc idxVecEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd collapseXorStEnc (listBitEnc idxVecEnc))
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc idxVecEnc)
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc idxVecEnc)
  let mWithLast := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons idxVecEnc)) mOut
  have ⟨hC0_t, hC0_s⟩ := tm_const_ts eIn collapseXorStEnc (false, (0, [])) recs hInL hSt0L
  have ⟨hId_t, hId_s⟩ := tm_id_ts eIn recs hInL
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts _ _ recs hC0_t hC0_s hId_t hId_s hInL hSt0L hInL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanStream tmCollapseXorStep) recs hSp_t hSp_s hScan_t hScan_s hInL hSp_o hResPairL
  have ⟨hStf_t, hStf_s⟩ := tm_fst_ts collapseXorStEnc (listBitEnc idxVecEnc) res hStResL hOutResL
  have ⟨hOf_t, hOf_s⟩ := tm_snd_ts collapseXorStEnc (listBitEnc idxVecEnc) res hStResL hOutResL
  have ⟨hSt_t, hSt_s⟩ := tm_comp_ts mScan (TM2Spec.fst _ _) recs hSc_t hSc_s hStf_t hStf_s hInL hResPairL hStResL
  have ⟨hOut_t, hOut_s⟩ := tm_comp_ts mScan (TM2Spec.snd _ _) recs hSc_t hSc_s hOf_t hOf_s hInL hResPairL hOutResL
  have hbL : (boolBitEnc res.1.1).length ≤ 1 := le_rfl
  have ⟨hHf_t, hHf_s⟩ := tm_fst_ts boolBitEnc idxVecEnc res.1 hbL hCurResL
  have ⟨hCf_t, hCf_s⟩ := tm_snd_ts boolBitEnc idxVecEnc res.1 hbL hCurResL
  have ⟨hHas_t, hHas_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) recs hSt_t hSt_s hHf_t hHf_s hInL hStResL hbL
  have ⟨hCur_t, hCur_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) recs hSt_t hSt_s hCf_t hCf_s hInL hStResL hCurResL
  have ⟨hCp_t, hCp_s, hCp_o⟩ := tm_pair_ts mCur mOut recs hCur_t hCur_s hOut_t hOut_s hInL hCurResL hOutResL
  have ⟨hCn_t, hCn_s⟩ := tm_comp_ts _ (tmListCons idxVecEnc) recs hCp_t hCp_s hcn_t hcn_s hInL hCp_o hConsOutL
  have ⟨hWL_t, hWL_s, hWL_o⟩ := tm_cond_ts3 mHas (TM2Spec.comp (TM2Spec.pair mCur mOut) (tmListCons idxVecEnc)) mOut recs
    hHas_t hHas_s hCn_t hCn_s hOut_t hOut_s hInL hConsOutL hOutResL'
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mWithLast (tmListReverse idxVecEnc) recs hWL_t hWL_s hrv_t hrv_s hInL hWL_o hFinalL
  have hm : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_, hFinalL⟩
  · have heq : tmCollapseXorVecs.timeOf recs = (TM2Spec.comp mWithLast (tmListReverse idxVecEnc)).timeOf recs :=
      congrArg (fun X => X.timeOf recs) (rfl : tmCollapseXorVecsCore = TM2Spec.comp mWithLast (tmListReverse idxVecEnc))
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_t, hBW_K, hW_K, hK_C, h1_K, hm]
  · have heq : tmCollapseXorVecs.spaceOf recs = (TM2Spec.comp mWithLast (tmListReverse idxVecEnc)).spaceOf recs :=
      congrArg (fun X => X.spaceOf recs) (rfl : tmCollapseXorVecsCore = TM2Spec.comp mWithLast (tmListReverse idxVecEnc))
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_s, hBW_K, hW_K, hK_C, h1_K, hm]

attribute [irreducible] tmCollapseXorVecs

-- Step 5: `tmExpandXorStep` & `tmExpandSparseSyndrome`
private noncomputable def tmExpandXorStepCore :=
  let eIn := pairBitEnc expandStEnc idxVecEnc
  let mSt := TM2Spec.fst expandStEnc idxVecEnc
  let mRec := TM2Spec.snd expandStEnc idxVecEnc
  let mZ := TM2Spec.comp mSt (TM2Spec.fst (listBitEnc boolBitEnc) natEnc)
  let mPrev := TM2Spec.comp mSt (TM2Spec.snd (listBitEnc boolBitEnc) natEnc)
  let mI := TM2Spec.comp mRec (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mVec := TM2Spec.comp mRec (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mGap := TM2Spec.comp (TM2Spec.pair mI mPrev) tmNatSub
  let mI1 := TM2Spec.comp (TM2Spec.pair mI (TM2Spec.const eIn natEnc 1)) tmNatAdd
  let mFlat := TM2Spec.comp (TM2Spec.pair mGap mZ) tmReplicateBoolsLinear
  let mOut := TM2Spec.comp (TM2Spec.pair mFlat mVec) (tmListAppend boolBitEnc)
  TM2Spec.pair (TM2Spec.pair mZ mI1) mOut

private noncomputable def tmExpandXorStep :
    TM2Spec (pairBitEnc expandStEnc idxVecEnc) (pairBitEnc expandStEnc (listBitEnc boolBitEnc)) expandXorStep :=
  tmSpecCongr tmExpandXorStepCore (fun _ => rfl)

private lemma tmExpandXorStep_bounds :
    ∃ C : ℕ, ∀ (zeroBlk vec : List Bool) (prev i B1 W : ℕ), 1 ≤ W →
      zeroBlk.length = B1 → vec.length ≤ B1 →
      (natEnc prev).length ≤ W → (natEnc i).length ≤ W →
      let gap := i - prev
      tmExpandXorStep.timeOf ((zeroBlk, prev), (i, vec)) ≤ C * ((gap + 1) * (B1 + 1) + W) ∧
      tmExpandXorStep.spaceOf ((zeroBlk, prev), (i, vec)) ≤ C * ((gap + 1) * (B1 + 1) + W) ∧
      (listBitEnc boolBitEnc (expandXorStep ((zeroBlk, prev), (i, vec))).2).length ≤ 4 * ((gap + 1) * B1) := by
  obtain ⟨Crep, hCrep⟩ := tmReplicateBoolsLinear_bounds
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend boolBitEnc
  set C0 := Crep + Capp + 1
  refine ⟨10 ^ 6 * C0, fun zeroBlk vec prev i B1 W hW hz hv hprev hi => ?_⟩
  set st : ExpandSt := (zeroBlk, prev); set rec : IdxVec := (i, vec); set q := (st, rec)
  set gap := i - prev; set K := (gap + 1) * (B1 + 1) + W
  have hGB_K : (gap + 1) * (B1 + 1) ≤ K := by dsimp only [K]; omega
  have hB1_K : B1 + 1 ≤ K := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos gap)) hGB_K
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hblen : ∀ (l : List Bool), (listBitEnc boolBitEnc l).length = 4 * l.length := listBitEnc_bool_length
  have hzL : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * B1 := by rw [hblen, hz]
  have hvL : (listBitEnc boolBitEnc vec).length ≤ 4 * B1 := by rw [hblen]; omega
  have hstL : (expandStEnc st).length ≤ 8 * B1 + 3 * W := by
    dsimp only [expandStEnc, st]; rw [pairBitEnc_length]; dsimp only; omega
  have hrecL : (idxVecEnc rec).length ≤ 4 * B1 + 4 * W := by
    dsimp only [idxVecEnc, rec]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc expandStEnc idxVecEnc q).length ≤ 20 * B1 + 12 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hgapL : (natEnc gap).length ≤ W := le_trans (natEnc_length_sub_le i prev) hi
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hi1L : (natEnc (i + 1)).length ≤ 2 * W := by
    have := natEnc_length_add_le i 1; rw [natEnc_length_one] at this; omega
  have hFlatLen : (List.replicate gap zeroBlk).flatten.length = gap * B1 := by
    induction gap with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, hz, ih]; ring
  have hFlatL : (listBitEnc boolBitEnc (List.replicate gap zeroBlk).flatten).length ≤ 4 * (gap * B1) := by
    rw [hblen, hFlatLen]
  have hOutL : (listBitEnc boolBitEnc ((List.replicate gap zeroBlk).flatten ++ vec)).length ≤ 4 * ((gap + 1) * B1) := by
    rw [listBitEnc_append_len, hblen, hblen, hFlatLen]
    have : (gap + 1) * B1 = gap * B1 + B1 := by ring
    omega
  have hgB1_K : gap * B1 ≤ K := le_trans (Nat.mul_le_mul (Nat.le_succ gap) (Nat.le_succ B1)) hGB_K
  have hg1B1_K : (gap + 1) * B1 ≤ K := le_trans (Nat.mul_le_mul_left (gap + 1) (Nat.le_succ B1)) hGB_K
  have hsub_t : tmNatSub.timeOf (i, prev) ≤ 60 * W := by have h := tmNatSub_timeOf_le (i, prev); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (i, prev) ≤ 60 * W := by have h := tmNatSub_spaceOf_le (i, prev); dsimp only at h; omega
  have hadd_t : tmNatAdd.timeOf (i, 1) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (i, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd_s : tmNatAdd.spaceOf (i, 1) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (i, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hrep := hCrep gap zeroBlk; dsimp only at hrep
  have hrep_sz : gap * (zeroBlk.length + 1) + zeroBlk.length + 1 ≤ K := by
    rw [hz]; have : gap * (B1 + 1) + B1 + 1 = (gap + 1) * (B1 + 1) := by ring
    omega
  have hfl_t : tmReplicateBoolsLinear.timeOf (gap, zeroBlk) ≤ C0 * K :=
    le_trans hrep.1 (Nat.mul_le_mul (by dsimp only [C0]; omega : Crep ≤ C0) hrep_sz)
  have hfl_s : tmReplicateBoolsLinear.spaceOf (gap, zeroBlk) ≤ C0 * K :=
    le_trans hrep.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega : Crep ≤ C0) hrep_sz)
  have happ := hCapp ((List.replicate gap zeroBlk).flatten, vec) trivial; dsimp only at happ
  have happ_t : (tmListAppend boolBitEnc).timeOf ((List.replicate gap zeroBlk).flatten, vec) ≤ 15 * (C0 * K) := by
    have h1 : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) ((List.replicate gap zeroBlk).flatten, vec)).length + 1 ≤ 15 * K := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hFlatL, hvL, hgB1_K, hB1_K, h1_K]
    have h2 := Nat.mul_le_mul (by dsimp only [C0]; omega : Capp ≤ C0) h1
    have h3 : C0 * (15 * K) = 15 * (C0 * K) := by ring
    exact le_trans happ.1 (h3 ▸ h2)
  have happ_s : (tmListAppend boolBitEnc).spaceOf ((List.replicate gap zeroBlk).flatten, vec) ≤ 15 * (C0 * K) := by
    have h1 : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) ((List.replicate gap zeroBlk).flatten, vec)).length + 1 ≤ 15 * K := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hFlatL, hvL, hgB1_K, hB1_K, h1_K]
    have h2 := Nat.mul_le_mul (by dsimp only [C0]; omega : Capp ≤ C0) h1
    have h3 : C0 * (15 * K) = 15 * (C0 * K) := by ring
    exact le_trans happ.2.1 (h3 ▸ h2)
  let eIn := pairBitEnc expandStEnc idxVecEnc
  let mSt := TM2Spec.fst expandStEnc idxVecEnc
  let mRec := TM2Spec.snd expandStEnc idxVecEnc
  let mZ := TM2Spec.comp mSt (TM2Spec.fst (listBitEnc boolBitEnc) natEnc)
  let mPrev := TM2Spec.comp mSt (TM2Spec.snd (listBitEnc boolBitEnc) natEnc)
  let mI := TM2Spec.comp mRec (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mVec := TM2Spec.comp mRec (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mGap := TM2Spec.comp (TM2Spec.pair mI mPrev) tmNatSub
  let mI1 := TM2Spec.comp (TM2Spec.pair mI (TM2Spec.const eIn natEnc 1)) tmNatAdd
  let mFlat := TM2Spec.comp (TM2Spec.pair mGap mZ) tmReplicateBoolsLinear
  let mOut := TM2Spec.comp (TM2Spec.pair mFlat mVec) (tmListAppend boolBitEnc)
  have ⟨hSt_t, hSt_s⟩ := tm_fst_ts expandStEnc idxVecEnc q hstL hrecL
  have ⟨hRc_t, hRc_s⟩ := tm_snd_ts expandStEnc idxVecEnc q hstL hrecL
  have ⟨hZf_t, hZf_s⟩ := tm_fst_ts (listBitEnc boolBitEnc) natEnc st hzL hprev
  have ⟨hPf_t, hPf_s⟩ := tm_snd_ts (listBitEnc boolBitEnc) natEnc st hzL hprev
  have ⟨hZ_t, hZ_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) q hSt_t hSt_s hZf_t hZf_s hInL hstL hzL
  have ⟨hPr_t, hPr_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) q hSt_t hSt_s hPf_t hPf_s hInL hstL hprev
  have ⟨hIf_t, hIf_s⟩ := tm_fst_ts natEnc (listBitEnc boolBitEnc) rec hi hvL
  have ⟨hVf_t, hVf_s⟩ := tm_snd_ts natEnc (listBitEnc boolBitEnc) rec hi hvL
  have ⟨hI_t, hI_s⟩ := tm_comp_ts mRec (TM2Spec.fst _ _) q hRc_t hRc_s hIf_t hIf_s hInL hrecL hi
  have ⟨hV_t, hV_s⟩ := tm_comp_ts mRec (TM2Spec.snd _ _) q hRc_t hRc_s hVf_t hVf_s hInL hrecL hvL
  have ⟨hGp_t, hGp_s, hGp_o⟩ := tm_pair_ts mI mPrev q hI_t hI_s hPr_t hPr_s hInL hi hprev
  have ⟨hGap_t, hGap_s⟩ := tm_comp_ts _ tmNatSub q hGp_t hGp_s hsub_t hsub_s hInL hGp_o hgapL
  have ⟨h1c_t, h1c_s⟩ := tm_const_ts eIn natEnc 1 q hInL h1L
  have ⟨hI1p_t, hI1p_s, hI1p_o⟩ := tm_pair_ts mI _ q hI_t hI_s h1c_t h1c_s hInL hi h1L
  have ⟨hI1_t, hI1_s⟩ := tm_comp_ts _ tmNatAdd q hI1p_t hI1p_s hadd_t hadd_s hInL hI1p_o hi1L
  have ⟨hRp_t, hRp_s, hRp_o⟩ := tm_pair_ts mGap mZ q hGap_t hGap_s hZ_t hZ_s hInL hgapL hzL
  have ⟨hFl_t, hFl_s⟩ := tm_comp_ts _ tmReplicateBoolsLinear q hRp_t hRp_s hfl_t hfl_s hInL hRp_o hFlatL
  have ⟨hOp_t, hOp_s, hOp_o⟩ := tm_pair_ts mFlat mVec q hFl_t hFl_s hV_t hV_s hInL hFlatL hvL
  have ⟨hOut_t0, hOut_s0⟩ := tm_comp_ts _ (tmListAppend boolBitEnc) q hOp_t hOp_s happ_t happ_s hInL hOp_o hOutL
  have hOut_t : mOut.timeOf q ≤ 10 ^ 5 * (C0 * K) := by dsimp only [mOut]; linarith only [hOut_t0, hgB1_K, hg1B1_K, hB1_K, hW_K, hK_C, h1_K]
  have hOut_s : mOut.spaceOf q ≤ 10 ^ 5 * (C0 * K) := by dsimp only [mOut]; linarith only [hOut_s0, hgB1_K, hg1B1_K, hB1_K, hW_K, hK_C, h1_K]
  have ⟨hNSt_t, hNSt_s, hNSt_o⟩ := tm_pair_ts mZ mI1 q hZ_t hZ_s hI1_t hI1_s hInL hzL hi1L
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts (TM2Spec.pair mZ mI1) mOut q hNSt_t hNSt_s hOut_t hOut_s hInL hNSt_o hOutL
  have hm : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : tmExpandXorStep.timeOf q = (TM2Spec.pair (TM2Spec.pair mZ mI1) mOut).timeOf q :=
      congrArg (fun X => X.timeOf q) (rfl : tmExpandXorStepCore = TM2Spec.pair (TM2Spec.pair mZ mI1) mOut)
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_t, hg1B1_K, hB1_K, hW_K, hK_C, h1_K, hm]
  · have heq : tmExpandXorStep.spaceOf q = (TM2Spec.pair (TM2Spec.pair mZ mI1) mOut).spaceOf q :=
      congrArg (fun X => X.spaceOf q) (rfl : tmExpandXorStepCore = TM2Spec.pair (TM2Spec.pair mZ mI1) mOut)
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_s, hg1B1_K, hB1_K, hW_K, hK_C, h1_K, hm]

attribute [irreducible] tmExpandXorStep

private noncomputable def tmExpandSparseSyndromeCore :=
  let eIn := pairBitEnc nat2Enc (listBitEnc idxVecEnc)
  let mNB := TM2Spec.fst nat2Enc (listBitEnc idxVecEnc)
  let mGrp := TM2Spec.snd nat2Enc (listBitEnc idxVecEnc)
  let mNum := TM2Spec.comp mNB (TM2Spec.fst natEnc natEnc)
  let mB1 := TM2Spec.comp mNB (TM2Spec.snd natEnc natEnc)
  let mZero := TM2Spec.comp (TM2Spec.pair mB1 (TM2Spec.const eIn boolBitEnc false)) (tmReplicate boolBitEnc)
  let mSt0 := TM2Spec.pair mZero (TM2Spec.const eIn natEnc 0)
  let mSent := TM2Spec.comp (TM2Spec.pair mNum (TM2Spec.const eIn (listBitEnc boolBitEnc) [])) (tmListSingleton idxVecEnc)
  let mLst := TM2Spec.comp (TM2Spec.pair mGrp mSent) (tmListAppend idxVecEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mLst)
    (tmListScanMap expandStEnc idxVecEnc (listBitEnc boolBitEnc) _ tmExpandXorStep)
  TM2Spec.comp mScan (tmListFlatten boolBitEnc)

noncomputable def tmExpandSparseSyndrome :
    TM2Spec (pairBitEnc nat2Enc (listBitEnc idxVecEnc)) flatSyndromeTapeEnc
      (fun q => expandSparseSyndrome q.1.1 q.1.2 q.2) :=
  tmSpecCongr tmExpandSparseSyndromeCore (fun _ => rfl)

lemma tmExpandSparseSyndrome_bounds :
    ∃ C : ℕ, ∀ (numBlocks B1 W : ℕ) (grouped : List IdxVec), 1 ≤ W →
      (natEnc numBlocks).length ≤ W → (natEnc B1).length ≤ W →
      (grouped.map Prod.fst).Pairwise (· < ·) →
      (∀ r ∈ grouped, r.2.length = B1 ∧ r.1 < numBlocks) →
      let K := (numBlocks + 1) * (B1 + 1) + (grouped.length + 1) * (B1 + W) + (B1 + 1) * W
      tmExpandSparseSyndrome.timeOf ((numBlocks, B1), grouped) ≤ C * K ∧
      tmExpandSparseSyndrome.spaceOf ((numBlocks, B1), grouped) ≤ C * K := by
  obtain ⟨Cst, hCst⟩ := tmExpandXorStep_bounds
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicate boolBitEnc
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton idxVecEnc
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend idxVecEnc
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten boolBitEnc
  set C0 := Cst + Crep + Cs + Capp + Cfl + 1
  refine ⟨10 ^ 7 * C0, fun numBlocks B1 W grouped hW hnum hB1 hinc hmem => ?_⟩
  set K0 := (numBlocks + 1) * (B1 + 1) + (grouped.length + 1) * (B1 + W)
  set K := K0 + (B1 + 1) * W
  have hK0_K : K0 ≤ K := by dsimp only [K]; omega
  have hB1W_K : (B1 + 1) * W ≤ K := by dsimp only [K]; omega
  have hNB_K : (numBlocks + 1) * (B1 + 1) ≤ K := le_trans (Nat.le_add_right _ _) hK0_K
  have hGW_K : (grouped.length + 1) * (B1 + W) ≤ K := le_trans (Nat.le_add_left _ _) hK0_K
  have hBW_K : B1 + W ≤ K := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hGW_K
  have hW_K : W ≤ K := le_trans (Nat.le_add_left W B1) hBW_K
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hblen : ∀ (l : List Bool), (listBitEnc boolBitEnc l).length = 4 * l.length := listBitEnc_bool_length
  set zeroBlk := List.replicate B1 false
  have hzlen : zeroBlk.length = B1 := List.length_replicate
  have hzL : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * B1 := by rw [hblen, hzlen]
  have hScan : ∀ (prev : ℕ) (gs : List IdxVec),
      prev ≤ numBlocks →
      gs.length ≤ grouped.length →
      (gs.map Prod.fst).Pairwise (· < ·) →
      (∀ r ∈ gs, prev ≤ r.1 ∧ r.1 < numBlocks ∧ r.2.length = B1) →
      listScanTime expandXorStep
        (fun p => 2 * tmExpandXorStep.timeOf p + 6 * (expandStEnc p.1).length + 8 * (idxVecEnc p.2).length +
          18 * (expandStEnc (expandXorStep p).1).length + 6 * (listBitEnc boolBitEnc (expandXorStep p).2).length + 52)
        (zeroBlk, prev) (gs ++ [(numBlocks, [])]) ≤
        400 * C0 * (((numBlocks - prev) + 1) * (B1 + 1) + (gs.length + 1) * (B1 + W)) ∧
      listScanSpace expandXorStep
        (fun p => tmExpandXorStep.spaceOf p + 4 * (expandStEnc p.1).length + 2 * (idxVecEnc p.2).length +
          4 * (expandStEnc (expandXorStep p).1).length + 2 * (listBitEnc boolBitEnc (expandXorStep p).2).length + 12)
        (zeroBlk, prev) (gs ++ [(numBlocks, [])]) ≤
        200 * (C0 * K) ∧
      (listBitEnc (listBitEnc boolBitEnc) (listScanMap expandXorStep (zeroBlk, prev) (gs ++ [(numBlocks, [])]))).length ≤
        10 * (((numBlocks - prev) + 1) * (B1 + 1)) := by
    intro prev gs; induction gs generalizing prev with
    | nil =>
      intro hpn _ _ _
      simp only [List.nil_append, List.length_nil, listScanTime, listScanSpace, listScanMap]
      have hprevL : (natEnc prev).length ≤ W := le_trans (natEnc_length_mono hpn) hnum
      have hst := hCst zeroBlk [] prev numBlocks B1 W hW hzlen (Nat.zero_le _) hprevL hnum
      dsimp only at hst
      have hst0L : (expandStEnc (zeroBlk, prev)).length ≤ 8 * B1 + 3 * W := by
        dsimp only [expandStEnc]; rw [pairBitEnc_length]; dsimp only; omega
      have hst1L : (expandStEnc (zeroBlk, numBlocks + 1)).length ≤ 8 * B1 + 5 * W := by
        dsimp only [expandStEnc]; rw [pairBitEnc_length]; dsimp only
        have := natEnc_length_add_le numBlocks 1; rw [natEnc_length_one] at this; omega
      have hrecL : (idxVecEnc (numBlocks, [])).length ≤ 4 * W := by
        dsimp only [idxVecEnc]; rw [pairBitEnc_length]; simp [listBitEnc]; omega
      set M := (numBlocks - prev + 1) * (B1 + 1) + (0 + 1) * (B1 + W)
      have hM_K : M ≤ K := by
        dsimp only [M]
        have h1 : (numBlocks - prev + 1) * (B1 + 1) ≤ (numBlocks + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (0 + 1) * (B1 + W) ≤ (grouped.length + 1) * (B1 + W) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [K, K0]; omega
      have hM_C : M ≤ C0 * M := Nat.le_mul_of_pos_left M hC1
      have hCst_M : Cst * ((numBlocks - prev + 1) * (B1 + 1) + W) ≤ C0 * M :=
        Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [M]; omega)
      have hB1_M : (numBlocks - prev + 1) * B1 ≤ M := by
        have : (numBlocks - prev + 1) * B1 ≤ (numBlocks - prev + 1) * (B1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        dsimp only [M]; omega
      have hBW_M : B1 + W ≤ M := by dsimp only [M]; omega
      have hW_M : W ≤ M := by omega
      have h1_M : 1 ≤ M := le_trans hW hW_M
      have hmul400 : 400 * C0 * M = 400 * (C0 * M) := by ring
      refine ⟨?_, ?_, ?_⟩
      · have hexp1 : (expandXorStep ((zeroBlk, prev), (numBlocks, []))).1 = (zeroBlk, numBlocks + 1) := rfl
        rw [hexp1]
        linarith only [hst.1, hst.2.2, hst0L, hst1L, hrecL, hCst_M, hB1_M, hBW_M, hW_M, h1_M, hM_C, hmul400]
      · refine max_le ?_ (Nat.zero_le _)
        have hexp1 : (expandXorStep ((zeroBlk, prev), (numBlocks, []))).1 = (zeroBlk, numBlocks + 1) := rfl
        rw [hexp1]
        have hCst_K : Cst * ((numBlocks - prev + 1) * (B1 + 1) + W) ≤ C0 * K :=
          le_trans hCst_M (Nat.mul_le_mul_left C0 hM_K)
        have hB1_K : (numBlocks - prev + 1) * B1 ≤ K := le_trans hB1_M hM_K
        linarith only [hst.2.1, hst.2.2, hst0L, hst1L, hrecL, hCst_K, hB1_K, hBW_K, hK_C, hW_K, h1_K]
      · rw [listBitEnc_length]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hst22 := hst.2.2
        have hB1_le : (numBlocks - prev + 1) * B1 ≤ (numBlocks - prev + 1) * (B1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        have h1_le : 1 ≤ (numBlocks - prev + 1) * (B1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
    | cons r rest ih =>
      intro hpn hglen hsort hgs
      rw [List.map_cons, List.pairwise_cons] at hsort
      have hr := hgs r List.mem_cons_self
      have hrest : ∀ x ∈ rest, r.1 + 1 ≤ x.1 ∧ x.1 < numBlocks ∧ x.2.length = B1 := fun x hx => by
        have hx' := hgs x (List.mem_cons_of_mem r hx)
        have hlt := hsort.1 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
        exact ⟨by omega, hx'.2.1, hx'.2.2⟩
      have hrec := ih (r.1 + 1) (by omega) (by simp at hglen; omega) hsort.2 hrest
      have hprevL : (natEnc prev).length ≤ W := le_trans (natEnc_length_mono hpn) hnum
      have hr1L : (natEnc r.1).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hr.2.1)) hnum
      have hst := hCst zeroBlk r.2 prev r.1 B1 W hW hzlen (le_of_eq hr.2.2) hprevL hr1L
      dsimp only at hst
      have hst0L : (expandStEnc (zeroBlk, prev)).length ≤ 8 * B1 + 3 * W := by
        dsimp only [expandStEnc]; rw [pairBitEnc_length]; dsimp only; omega
      have hst1L : (expandStEnc (zeroBlk, r.1 + 1)).length ≤ 8 * B1 + 5 * W := by
        dsimp only [expandStEnc]; rw [pairBitEnc_length]; dsimp only
        have := natEnc_length_add_le r.1 1; rw [natEnc_length_one] at this; omega
      have hrecL : (idxVecEnc r).length ≤ 4 * B1 + 4 * W := by
        dsimp only [idxVecEnc]; rw [pairBitEnc_length]; rw [hblen, hr.2.2]; omega
      set g := r.1 - prev
      have hsum_idx : (numBlocks - prev) + 1 = (g + 1) + ((numBlocks - (r.1 + 1)) + 1) := by dsimp only [g]; omega
      set Mstep := (g + 1) * (B1 + 1) + (B1 + W)
      have hMstep_K : Mstep ≤ K := by
        dsimp only [Mstep]
        have h1 : (g + 1) * (B1 + 1) ≤ (numBlocks + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [K, K0]
        have h2 : B1 + W ≤ (grouped.length + 1) * (B1 + W) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      have hMstep_C : Mstep ≤ C0 * Mstep := Nat.le_mul_of_pos_left Mstep hC1
      have hCst_Ms : Cst * ((g + 1) * (B1 + 1) + W) ≤ C0 * Mstep :=
        Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [Mstep]; omega)
      have hB1_Ms : (g + 1) * B1 ≤ Mstep := by
        have : (g + 1) * B1 ≤ (g + 1) * (B1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        dsimp only [Mstep]; omega
      have hBW_Ms : B1 + W ≤ Mstep := by dsimp only [Mstep]; omega
      have hW_Ms : W ≤ Mstep := by omega
      have h1_Ms : 1 ≤ Mstep := le_trans hW hW_Ms
      simp only [List.cons_append, List.length_cons, listScanTime, listScanSpace, listScanMap]
      have hexp1 : (expandXorStep ((zeroBlk, prev), r)).1 = (zeroBlk, r.1 + 1) := rfl
      rw [hexp1]
      refine ⟨?_, ?_, ?_⟩
      · have hdist : 400 * C0 * (((numBlocks - prev) + 1) * (B1 + 1) + (rest.length + 1 + 1) * (B1 + W)) =
            400 * (C0 * Mstep) + 400 * C0 * (((numBlocks - (r.1 + 1)) + 1) * (B1 + 1) + (rest.length + 1) * (B1 + W)) := by
          rw [hsum_idx]; dsimp only [Mstep]; ring
        linarith only [hst.1, hst.2.2, hst0L, hst1L, hrecL, hCst_Ms, hB1_Ms, hBW_Ms, hW_Ms, h1_Ms, hMstep_C, hrec.1, hdist]
      · refine max_le ?_ hrec.2.1
        have hCst_K : Cst * ((g + 1) * (B1 + 1) + W) ≤ C0 * K :=
          le_trans hCst_Ms (Nat.mul_le_mul_left C0 hMstep_K)
        have hB1_K : (g + 1) * B1 ≤ K := le_trans hB1_Ms hMstep_K
        linarith only [hst.2.1, hst.2.2, hst0L, hst1L, hrecL, hCst_K, hB1_K, hBW_K, hK_C, hW_K, h1_K]
      · have hcons : (listBitEnc (listBitEnc boolBitEnc) ((expandXorStep ((zeroBlk, prev), r)).2 ::
            listScanMap expandXorStep (zeroBlk, r.1 + 1) (rest ++ [(numBlocks, [])]))).length =
            2 * (listBitEnc boolBitEnc (expandXorStep ((zeroBlk, prev), r)).2).length + 2 +
              (listBitEnc (listBitEnc boolBitEnc) (listScanMap expandXorStep (zeroBlk, r.1 + 1) (rest ++ [(numBlocks, [])]))).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        have hdist : 10 * (((numBlocks - prev) + 1) * (B1 + 1)) =
            10 * ((g + 1) * (B1 + 1)) + 10 * (((numBlocks - (r.1 + 1)) + 1) * (B1 + 1)) := by
          rw [hsum_idx]; ring
        have hB1_le : (g + 1) * B1 ≤ (g + 1) * (B1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        have h1_le : 1 ≤ (g + 1) * (B1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rw [hcons]; linarith only [hst.2.2, hrec.2.2, hB1_le, h1_le, hdist]
  have hSC := hScan 0 grouped (Nat.zero_le _) le_rfl hinc (fun r hr => ⟨Nat.zero_le _, (hmem r hr).2, (hmem r hr).1⟩)
  simp only [Nat.sub_zero] at hSC
  have hNB_L : (nat2Enc (numBlocks, B1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hGrpL : (listBitEnc idxVecEnc grouped).length ≤ 10 * K := by
    have h1 := listBitEnc_length_le_uniform idxVecEnc (4 * (B1 + W)) grouped (fun r hr => by
      dsimp only [idxVecEnc]; rw [pairBitEnc_length, hblen, (hmem r hr).1]
      have := le_trans (natEnc_length_mono (le_of_lt (hmem r hr).2)) hnum; omega)
    have h2 : grouped.length * (2 * (4 * (B1 + W)) + 2) ≤ (grouped.length + 1) * (10 * (B1 + W)) :=
      Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have h3 : (grouped.length + 1) * (10 * (B1 + W)) = 10 * ((grouped.length + 1) * (B1 + W)) := by ring
    omega
  have hInL : (pairBitEnc nat2Enc (listBitEnc idxVecEnc) ((numBlocks, B1), grouped)).length ≤ 22 * K := by
    rw [pairBitEnc_length]; dsimp only; linarith only [hNB_L, hGrpL, hW_K, h1_K]
  have hSt0L : (expandStEnc (zeroBlk, 0)).length ≤ 8 * B1 + 4 := by
    dsimp only [expandStEnc]; rw [pairBitEnc_length]; simp [natEnc_zero]; omega
  have hSentItemL : (idxVecEnc (numBlocks, [])).length ≤ 4 * W := by
    dsimp only [idxVecEnc]; rw [pairBitEnc_length]; simp [listBitEnc]; omega
  have hSentL : (listBitEnc idxVecEnc [(numBlocks, [])]).length ≤ 10 * W := by
    simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
  have hLstL : (listBitEnc idxVecEnc (grouped ++ [(numBlocks, [])])).length ≤ 20 * K := by
    rw [listBitEnc_append_len]; linarith only [hGrpL, hSentL, hW_K]
  set rows := listScanMap expandXorStep (zeroBlk, 0) (grouped ++ [(numBlocks, [])])
  have hRowsL : (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 10 * K := by
    linarith only [hSC.2.2, hNB_K]
  have hOutL : (listBitEnc boolBitEnc rows.flatten).length ≤ 4 * K := by
    have hexp := expandSparseSyndrome_spec numBlocks B1 grouped hinc hmem
    dsimp only [expandSparseSyndrome] at hexp
    rw [hblen, hexp.1]
    have : numBlocks * B1 ≤ (numBlocks + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hSM_t : (tmListScanMap expandStEnc idxVecEnc (listBitEnc boolBitEnc) _ tmExpandXorStep).timeOf ((zeroBlk, 0), grouped ++ [(numBlocks, [])]) ≤
      1000 * (C0 * K) := by
    have h0 := tmListScanMap_timeOf_le expandStEnc idxVecEnc (listBitEnc boolBitEnc) _ tmExpandXorStep ((zeroBlk, 0), grouped ++ [(numBlocks, [])])
    dsimp only at h0
    have h1 : 400 * C0 * K0 = 400 * (C0 * K0) := by ring
    have h2 : C0 * K0 ≤ C0 * K := Nat.mul_le_mul_left C0 hK0_K
    have hSC1 : listScanTime expandXorStep
        (fun q =>
          2 * tmExpandXorStep.timeOf q + 6 * (expandStEnc q.1).length + 8 * (idxVecEnc q.2).length +
            18 * (expandStEnc (expandXorStep q).1).length +
            6 * (listBitEnc boolBitEnc (expandXorStep q).2).length + 52)
        (zeroBlk, 0) (grouped ++ [(numBlocks, [])]) ≤ 400 * C0 * K0 := hSC.1
    dsimp only [rows] at hRowsL
    linarith only [h0, hSC1, h1, h2, hSt0L, hLstL, hRowsL, hBW_K, hK_C, h1_K]
  have hSM_s : (tmListScanMap expandStEnc idxVecEnc (listBitEnc boolBitEnc) _ tmExpandXorStep).spaceOf ((zeroBlk, 0), grouped ++ [(numBlocks, [])]) ≤
      500 * (C0 * K) := by
    have h0 := tmListScanMap_spaceOf_le expandStEnc idxVecEnc (listBitEnc boolBitEnc) _ tmExpandXorStep ((zeroBlk, 0), grouped ++ [(numBlocks, [])])
    dsimp only at h0
    have hpin : (pairBitEnc expandStEnc (listBitEnc idxVecEnc) ((zeroBlk, 0), grouped ++ [(numBlocks, [])])).length ≤ 50 * K := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hSt0L, hLstL, hBW_K, h1_K]
    linarith only [h0, hSC.2.1, hpin, hSt0L, hRowsL, hBW_K, hK_C, h1_K]
  have hrep := hCrep (B1, false) trivial; dsimp only at hrep
  have hrep_sz : (B1 + 1) * ((natEnc B1).length + (boolBitEnc false).length + 1) ≤ 3 * K := by
    have h1 : (B1 + 1) * ((natEnc B1).length + (boolBitEnc false).length + 1) ≤ (B1 + 1) * (3 * W) :=
      Nat.mul_le_mul_left (B1 + 1) (by simp only [boolBitEnc, List.length_singleton]; omega)
    have h2 : (B1 + 1) * (3 * W) = 3 * ((B1 + 1) * W) := by ring
    omega
  have hrep_t : (tmReplicate boolBitEnc).timeOf (B1, false) ≤ 3 * (C0 * K) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Crep ≤ C0) hrep_sz
    have h2 : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.1 (h2 ▸ h1)
  have hrep_s : (tmReplicate boolBitEnc).spaceOf (B1, false) ≤ 3 * (C0 * K) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Crep ≤ C0) hrep_sz
    have h2 : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.2.1 (h2 ▸ h1)
  have hsg := hCs (numBlocks, []) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton idxVecEnc).timeOf (numBlocks, []) ≤ 5 * (C0 * K) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cs ≤ C0) (by linarith only [hSentItemL, hW_K, h1_K] : (idxVecEnc (numBlocks, [])).length + 1 ≤ 5 * K)
    have h2 : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton idxVecEnc).spaceOf (numBlocks, []) ≤ 5 * (C0 * K) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cs ≤ C0) (by linarith only [hSentItemL, hW_K, h1_K] : (idxVecEnc (numBlocks, [])).length + 1 ≤ 5 * K)
    have h2 : C0 * (5 * K) = 5 * (C0 * K) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  have happ := hCapp (grouped, [(numBlocks, [])]) trivial; dsimp only at happ
  have happ_t : (tmListAppend idxVecEnc).timeOf (grouped, [(numBlocks, [])]) ≤ 35 * (C0 * K) := by
    have h1 : (pairBitEnc (listBitEnc idxVecEnc) (listBitEnc idxVecEnc) (grouped, [(numBlocks, [])])).length + 1 ≤ 35 * K := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hGrpL, hSentL, hW_K, h1_K]
    have h2 := Nat.mul_le_mul (by dsimp only [C0]; omega : Capp ≤ C0) h1
    have h3 : C0 * (35 * K) = 35 * (C0 * K) := by ring
    exact le_trans happ.1 (h3 ▸ h2)
  have happ_s : (tmListAppend idxVecEnc).spaceOf (grouped, [(numBlocks, [])]) ≤ 35 * (C0 * K) := by
    have h1 : (pairBitEnc (listBitEnc idxVecEnc) (listBitEnc idxVecEnc) (grouped, [(numBlocks, [])])).length + 1 ≤ 35 * K := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hGrpL, hSentL, hW_K, h1_K]
    have h2 := Nat.mul_le_mul (by dsimp only [C0]; omega : Capp ≤ C0) h1
    have h3 : C0 * (35 * K) = 35 * (C0 * K) := by ring
    exact le_trans happ.2.1 (h3 ▸ h2)
  have hfl := hCfl rows trivial; dsimp only at hfl
  have hfl_t : (tmListFlatten boolBitEnc).timeOf rows ≤ 11 * (C0 * K) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cfl ≤ C0) (by linarith only [hRowsL, h1_K] : (listBitEnc (listBitEnc boolBitEnc) rows).length + 1 ≤ 11 * K)
    have h2 : C0 * (11 * K) = 11 * (C0 * K) := by ring
    exact le_trans hfl.1 (h2 ▸ h1)
  have hfl_s : (tmListFlatten boolBitEnc).spaceOf rows ≤ 11 * (C0 * K) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cfl ≤ C0) (by linarith only [hRowsL, h1_K] : (listBitEnc (listBitEnc boolBitEnc) rows).length + 1 ≤ 11 * K)
    have h2 : C0 * (11 * K) = 11 * (C0 * K) := by ring
    exact le_trans hfl.2.1 (h2 ▸ h1)
  let eIn := pairBitEnc nat2Enc (listBitEnc idxVecEnc)
  let mNB := TM2Spec.fst nat2Enc (listBitEnc idxVecEnc)
  let mGrp := TM2Spec.snd nat2Enc (listBitEnc idxVecEnc)
  let mNum := TM2Spec.comp mNB (TM2Spec.fst natEnc natEnc)
  let mB1 := TM2Spec.comp mNB (TM2Spec.snd natEnc natEnc)
  let mZero := TM2Spec.comp (TM2Spec.pair mB1 (TM2Spec.const eIn boolBitEnc false)) (tmReplicate boolBitEnc)
  let mSt0 := TM2Spec.pair mZero (TM2Spec.const eIn natEnc 0)
  let mSent := TM2Spec.comp (TM2Spec.pair mNum (TM2Spec.const eIn (listBitEnc boolBitEnc) [])) (tmListSingleton idxVecEnc)
  let mLst := TM2Spec.comp (TM2Spec.pair mGrp mSent) (tmListAppend idxVecEnc)
  let mScan := TM2Spec.comp (TM2Spec.pair mSt0 mLst)
    (tmListScanMap expandStEnc idxVecEnc (listBitEnc boolBitEnc) _ tmExpandXorStep)
  set inp := ((numBlocks, B1), grouped)
  have ⟨hNB_t, hNB_s⟩ := tm_fst_ts nat2Enc (listBitEnc idxVecEnc) inp hNB_L hGrpL
  have ⟨hGp_t, hGp_s⟩ := tm_snd_ts nat2Enc (listBitEnc idxVecEnc) inp hNB_L hGrpL
  have ⟨hNmf_t, hNmf_s⟩ := tm_fst_ts natEnc natEnc (numBlocks, B1) hnum hB1
  have ⟨hB1f_t, hB1f_s⟩ := tm_snd_ts natEnc natEnc (numBlocks, B1) hnum hB1
  have ⟨hNm_t, hNm_s⟩ := tm_comp_ts mNB (TM2Spec.fst _ _) inp hNB_t hNB_s hNmf_t hNmf_s hInL hNB_L hnum
  have ⟨hB1_t, hB1_s⟩ := tm_comp_ts mNB (TM2Spec.snd _ _) inp hNB_t hNB_s hB1f_t hB1f_s hInL hNB_L hB1
  have hFL : (boolBitEnc false).length ≤ 1 := le_rfl
  have ⟨hFc_t, hFc_s⟩ := tm_const_ts eIn boolBitEnc false inp hInL hFL
  have ⟨hZp_t, hZp_s, hZp_o⟩ := tm_pair_ts mB1 _ inp hB1_t hB1_s hFc_t hFc_s hInL hB1 hFL
  have ⟨hZ_t, hZ_s⟩ := tm_comp_ts _ (tmReplicate boolBitEnc) inp hZp_t hZp_s hrep_t hrep_s hInL hZp_o hzL
  have h0L : (natEnc 0).length ≤ 1 := by simp [natEnc_zero]
  have ⟨h0c_t, h0c_s⟩ := tm_const_ts eIn natEnc 0 inp hInL h0L
  have ⟨hSt0_t, hSt0_s, hSt0_o⟩ := tm_pair_ts mZero _ inp hZ_t hZ_s h0c_t h0c_s hInL hzL h0L
  have hNilBL : (listBitEnc boolBitEnc ([] : List Bool)).length ≤ 1 := by simp [listBitEnc]
  have ⟨hNBc_t, hNBc_s⟩ := tm_const_ts eIn (listBitEnc boolBitEnc) [] inp hInL hNilBL
  have ⟨hSnp_t, hSnp_s, hSnp_o⟩ := tm_pair_ts mNum _ inp hNm_t hNm_s hNBc_t hNBc_s hInL hnum hNilBL
  have ⟨hSn_t, hSn_s⟩ := tm_comp_ts _ (tmListSingleton idxVecEnc) inp hSnp_t hSnp_s hsg_t hsg_s hInL hSnp_o hSentL
  have ⟨hLp_t, hLp_s, hLp_o⟩ := tm_pair_ts mGrp mSent inp hGp_t hGp_s hSn_t hSn_s hInL hGrpL hSentL
  have ⟨hLs_t, hLs_s⟩ := tm_comp_ts _ (tmListAppend idxVecEnc) inp hLp_t hLp_s happ_t happ_s hInL hLp_o hLstL
  have ⟨hScp_t, hScp_s, hScp_o⟩ := tm_pair_ts mSt0 mLst inp hSt0_t hSt0_s hLs_t hLs_s hInL hSt0_o hLstL
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmExpandXorStep) inp hScp_t hScp_s hSM_t hSM_s hInL hScp_o hRowsL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mScan (tmListFlatten boolBitEnc) inp hSc_t hSc_s hfl_t hfl_s hInL hRowsL hOutL
  have hm : 10 ^ 7 * C0 * K = 10 ^ 7 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · have heq : tmExpandSparseSyndrome.timeOf inp = (TM2Spec.comp mScan (tmListFlatten boolBitEnc)).timeOf inp :=
      congrArg (fun X => X.timeOf inp) (rfl : tmExpandSparseSyndromeCore = TM2Spec.comp mScan (tmListFlatten boolBitEnc))
    rw [heq]; change _ ≤ 10 ^ 7 * C0 * K; linarith only [hAll_t, hBW_K, hW_K, hK_C, h1_K, hm]
  · have heq : tmExpandSparseSyndrome.spaceOf inp = (TM2Spec.comp mScan (tmListFlatten boolBitEnc)).spaceOf inp :=
      congrArg (fun X => X.spaceOf inp) (rfl : tmExpandSparseSyndromeCore = TM2Spec.comp mScan (tmListFlatten boolBitEnc))
    rw [heq]; change _ ≤ 10 ^ 7 * C0 * K; linarith only [hAll_s, hBW_K, hW_K, hK_C, h1_K, hm]

attribute [irreducible] tmExpandSparseSyndrome

/-! ### Top-Level `tmXorPointsIntoTape` -/

abbrev PointXorIn := FlatSyndromeTape × (PointXorParams × List ℕ)
abbrev pointXorInEnc : PointXorIn → List Bool :=
  pairBitEnc flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc))

private noncomputable def pxTin :=
  TM2Spec.fst flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def pxPP :=
  TM2Spec.snd flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def pxPar :=
  TM2Spec.comp pxPP (TM2Spec.fst pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def pxPts :=
  TM2Spec.comp pxPP (TM2Spec.snd pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def pxXLW := TM2Spec.comp pxPar (TM2Spec.fst nat3Enc nat3Enc)
private noncomputable def pxBRP := TM2Spec.comp pxPar (TM2Spec.snd nat3Enc nat3Enc)
private noncomputable def pxX := TM2Spec.comp pxXLW (TM2Spec.fst natEnc nat2Enc)
private noncomputable def pxLW1 := TM2Spec.comp pxXLW (TM2Spec.snd natEnc nat2Enc)
private noncomputable def pxL := TM2Spec.comp pxLW1 (TM2Spec.fst natEnc natEnc)
private noncomputable def pxW1 := TM2Spec.comp pxLW1 (TM2Spec.snd natEnc natEnc)
private noncomputable def pxB1 := TM2Spec.comp pxBRP (TM2Spec.fst natEnc nat2Enc)
private noncomputable def pxXhi := TM2Spec.comp (TM2Spec.pair pxX pxL) tmNatAdd
private noncomputable def pxFiltScan :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair pxX pxXhi) pxPts)
    (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ tmPtFilterStep)
private noncomputable def pxPtsIn := TM2Spec.comp pxFiltScan (tmListFlatten natEnc)
private noncomputable def pxPtsSorted := TM2Spec.comp pxPtsIn tmMergeSortNat
private noncomputable def pxRecs :=
  TM2Spec.comp (TM2Spec.pair pxPar pxPtsSorted)
    (tmListScanMap pointXorParamsEnc natEnc idxVecEnc _ tmPtToIdxVecStep)
private noncomputable def pxGrp := TM2Spec.comp pxRecs tmCollapseXorVecs
private noncomputable def pxNum := TM2Spec.comp (TM2Spec.pair pxL pxW1) tmNatDiv
private noncomputable def pxDelta :=
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair pxNum pxB1) pxGrp) tmExpandSparseSyndrome

private noncomputable def tmXorPointsIntoTapeCore :=
  TM2Spec.comp (TM2Spec.pair pxTin pxDelta) tmXorBoolLists

/-- **`tmXorPointsIntoTape`:** XORs the exact `Φ`-syndrome of an arbitrary point list `pts`
restricted to `[X, X + L)` into an existing flat syndrome tape `T_in` in one sort + linear pass. -/
noncomputable def tmXorPointsIntoTape :
    TM2Spec pointXorInEnc flatSyndromeTapeEnc xorPointsIntoTapeFn :=
  tmSpecCongr tmXorPointsIntoTapeCore (fun inp => by
    dsimp only [tmXorPointsIntoTapeCore, pxTin, pxPP, pxPar, pxPts, pxXLW, pxBRP, pxX, pxLW1,
      pxL, pxW1, pxB1, pxXhi, pxFiltScan, pxPtsIn, pxPtsSorted, pxRecs, pxGrp, pxNum, pxDelta,
      Function.comp_apply, xorPointsIntoTapeFn, ptFilterInInterval]
    rw [listScanMap_constState_eq
      (g := fun (q : PointXorParams) (x : ℕ) => ptToIdxVec q.1.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 x)])

/-- **Complexity Bounds for `tmXorPointsIntoTape`:** -/
theorem tmXorPointsIntoTape_bounds :
    ∃ C : ℕ, ∀ (X L W1 B1 R2 P_f2 W : ℕ) (T_in : FlatSyndromeTape) (pts : List ℕ),
      1 ≤ W → 1 ≤ W1 → W1 ∣ L →
      T_in.length = (L / W1) * B1 →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc (X + L)).length ≤ W →
      (natEnc W1).length ≤ W → (natEnc B1).length ≤ W → (natEnc R2).length ≤ W →
      (natEnc P_f2).length ≤ W →
      (∀ x ∈ pts, (natEnc x).length ≤ W) →
      let inp : PointXorIn := (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), pts))
      let N := L / W1 + 1
      let P := pts.length + 1
      tmXorPointsIntoTape.timeOf inp ≤
        C * (N * (B1 + 1) + P * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 P + 2))) ∧
      tmXorPointsIntoTape.spaceOf inp ≤
        C * (N * (B1 + 1) + P * (B1 + W) + (B1 + 1) * W) := by
  obtain ⟨Cf, hCf⟩ := isLinM_tmPtFilterStep
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  obtain ⟨Cpt, hCpt⟩ := tmPtToIdxVecStep_bounds
  obtain ⟨Ccol, hCcol⟩ := tmCollapseXorVecs_bounds
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Cexp, hCexp⟩ := tmExpandSparseSyndrome_bounds
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  set C0 := Cf + Cfl + Cpt + Ccol + Cdiv + Cexp + Cx + 1
  refine ⟨10 ^ 12 * C0, fun X L W1 B1 R2 P_f2 W T_in pts hW hW1 hW1L hTin hX hL hXL hW1L_b hB1 hR2 hPf2 hpts => ?_⟩
  set par : PointXorParams := ((X, (L, W1)), (B1, (R2, P_f2)))
  set inp : PointXorIn := (T_in, (par, pts))
  set N := L / W1 + 1; set P := pts.length + 1
  set BT := N * (B1 + 1) + P * ((B1 + 1) * W ^ 3 + W * (Nat.log 2 P + 2))
  set BS := N * (B1 + 1) + P * (B1 + W) + (B1 + 1) * W
  have hW2 : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW3 : W ^ 2 ≤ W ^ 3 := by nlinarith only [hW, hW2]
  have hW_3 : W ≤ W ^ 3 := le_trans hW2 hW3
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hP1 : 1 ≤ P := Nat.succ_le_succ (Nat.zero_le _)
  have hNBW_BT : N * (B1 + 1) ≤ BT := Nat.le_add_right _ _
  have hPBW_BT : P * (B1 + W) ≤ BT := by
    have h1 : B1 + W ≤ (B1 + 1) * W ^ 3 := by
      have ha : B1 + W ≤ (B1 + 1) * W := by nlinarith only [hW]
      exact le_trans ha (Nat.mul_le_mul_left (B1 + 1) hW_3)
    exact le_trans (Nat.mul_le_mul_left P (le_trans h1 (Nat.le_add_right _ _))) (Nat.le_add_left _ _)
  have hB1W_BT : (B1 + 1) * W ≤ BT :=
    le_trans (Nat.mul_le_mul_left (B1 + 1) hW_3)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_mul_of_pos_left _ hP1) (Nat.le_add_left _ _)))
  have hW2_BT : W ^ 2 ≤ BT :=
    le_trans hW3 (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ B1 + 1))
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_mul_of_pos_left _ hP1) (Nat.le_add_left _ _))))
  have hW_BT : W ≤ BT := le_trans hW2 hW2_BT
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have hNBW_BS : N * (B1 + 1) ≤ BS := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hPBW_BS : P * (B1 + W) ≤ BS := le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hB1W_BS : (B1 + 1) * W ≤ BS := Nat.le_add_left _ _
  have hBW_BS : B1 + W ≤ BS := le_trans (Nat.le_mul_of_pos_left _ hP1) hPBW_BS
  have hW_BS : W ≤ BS := le_trans (Nat.le_add_left W B1) hBW_BS
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hblen : ∀ (l : List Bool), (listBitEnc boolBitEnc l).length = 4 * l.length := listBitEnc_bool_length
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * (N * (B1 + 1)) := by
    dsimp only [flatSyndromeTapeEnc]; rw [hblen, hTin]
    have : (L / W1) * B1 ≤ N * (B1 + 1) := Nat.mul_le_mul (by dsimp only [N]; omega) (Nat.le_succ B1)
    omega
  have hXLWL : (nat3Enc (X, (L, W1))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (X, (L, W1))
    have h2 := pairBitEnc_length natEnc natEnc (L, W1)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hLW1L : (nat2Enc (L, W1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hBRPL : (nat3Enc (B1, (R2, P_f2))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (B1, (R2, P_f2))
    have h2 := pairBitEnc_length natEnc natEnc (R2, P_f2)
    dsimp only [nat3Enc, nat2Enc] at h1 h2 ⊢; omega
  have hParL : (pointXorParamsEnc par).length ≤ 30 * W := by
    dsimp only [pointXorParamsEnc, par]; rw [pairBitEnc_length]; dsimp only; omega
  have hPtsL : (listBitEnc natEnc pts).length ≤ 4 * (P * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hpts
    have h2 : pts.length * W ≤ P * W := Nat.mul_le_mul_right W (by dsimp only [P]; omega)
    omega
  have hPW_PBW : P * W ≤ P * (B1 + W) := Nat.mul_le_mul_left P (by omega)
  have hPPL : (pairBitEnc pointXorParamsEnc (listBitEnc natEnc) (par, pts)).length ≤ 66 * (P * (B1 + W)) := by
    rw [pairBitEnc_length]; dsimp only
    have hW_P : W ≤ P * (B1 + W) := le_trans (Nat.le_add_left W B1) (Nat.le_mul_of_pos_left _ hP1)
    linarith only [hParL, hPtsL, hPW_PBW, hW_P, hW]
  have hInL : (pointXorInEnc inp).length ≤ 8 * (N * (B1 + 1)) + 68 * (P * (B1 + W)) := by
    dsimp only [pointXorInEnc, inp]; rw [pairBitEnc_length]; dsimp only
    have h1_P : 1 ≤ P * (B1 + W) := le_trans hW (le_trans (Nat.le_add_left W B1) (Nat.le_mul_of_pos_left _ hP1))
    linarith only [hTinL, hPPL, h1_P]
  have hInL_BT : (pointXorInEnc inp).length ≤ 80 * BT := by linarith only [hInL, hNBW_BT, hPBW_BT]
  have hInL_BS : (pointXorInEnc inp).length ≤ 80 * BS := by linarith only [hInL, hNBW_BS, hPBW_BS]
  -- Intermediate objects & their bounds
  have hXXhiL : (nat2Enc (X, X + L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hFiltStep : ∀ x ∈ pts,
      (natEnc x).length ≤ W ∧
      tmPtFilterStep.timeOf ((X, X + L), x) ≤ 14 * (C0 * W) ∧
      tmPtFilterStep.spaceOf ((X, X + L), x) ≤ 14 * (C0 * W) ∧
      (listBitEnc natEnc (ptFilterStepFn (X, X + L) x)).length ≤ 4 * W := by
    intro x hx
    have hxL := hpts x hx
    have hf := hCf ((X, X + L), x) trivial; dsimp only at hf
    have hpin : (pairBitEnc nat2Enc natEnc ((X, X + L), x)).length + 1 ≤ 14 * W := by
      rw [pairBitEnc_length]; dsimp only; omega
    have h1 : Cf * ((pairBitEnc nat2Enc natEnc ((X, X + L), x)).length + 1) ≤ 14 * (C0 * W) := by
      have ha := Nat.mul_le_mul (by dsimp only [C0]; omega : Cf ≤ C0) hpin
      have hb : C0 * (14 * W) = 14 * (C0 * W) := by ring
      omega
    have ho : (listBitEnc natEnc (ptFilterStepFn (X, X + L) x)).length ≤ 4 * W := by
      unfold ptFilterStepFn; dsimp only; split_ifs <;> simp [listBitEnc_length]; omega
    exact ⟨hxL, le_trans hf.1 h1, le_trans hf.2.1 h1, ho⟩
  have hFS := tmListScanMap_const_bounds tmPtFilterStep (X, X + L) pts (5 * W) W
    (14 * (C0 * W)) (14 * (C0 * W)) (4 * W) hXXhiL hFiltStep
  dsimp only at hFS
  set fRows := listScanMap (fun q : (ℕ × ℕ) × ℕ => (q.1, ptFilterStepFn q.1 q.2)) (X, X + L) pts
  have hFRowsL : (listBitEnc (listBitEnc natEnc) fRows).length ≤ 10 * (P * W) := by
    have h1 := hFS.2.2.2
    have h2 : pts.length * (2 * (4 * W) + 2) ≤ P * (10 * W) := Nat.mul_le_mul (by dsimp only [P]; omega) (by omega)
    have h3 : P * (10 * W) = 10 * (P * W) := by ring
    omega
  have hFS_t : (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ tmPtFilterStep).timeOf ((X, X + L), pts) ≤ 600 * (C0 * BT) := by
    have h1 : pts.length * (2 * (14 * (C0 * W)) + 24 * (5 * W) + 10 * W + 8 * (4 * W) + 60) ≤ 300 * (C0 * (P * W)) := by
      have ha : 2 * (14 * (C0 * W)) + 24 * (5 * W) + 10 * W + 8 * (4 * W) + 60 ≤ 300 * (C0 * W) := by
        have : W ≤ C0 * W := Nat.le_mul_of_pos_left W hC1; linarith only [this, hW]
      have hb := Nat.mul_le_mul (by dsimp only [P]; omega : pts.length ≤ P) ha
      have hc : P * (300 * (C0 * W)) = 300 * (C0 * (P * W)) := by ring
      omega
    have h2 : C0 * (P * W) ≤ C0 * BT := Nat.mul_le_mul_left C0 (le_trans hPW_PBW hPBW_BT)
    linarith only [hFS.1, h1, h2, hPtsL, hFRowsL, hPW_PBW, hPBW_BT, hW_BT, hBT_C, h1_BT]
  have hFS_s : (tmListScanMap nat2Enc natEnc (listBitEnc natEnc) _ tmPtFilterStep).spaceOf ((X, X + L), pts) ≤ 200 * (C0 * BS) := by
    have h1 : C0 * W ≤ C0 * BS := Nat.mul_le_mul_left C0 hW_BS
    linarith only [hFS.2.1, h1, hPtsL, hFRowsL, hPW_PBW, hPBW_BS, hW_BS, hBS_C, h1_BS]
  set ptsIn := ptFilterInInterval X L pts
  have hptsIn_eq : fRows.flatten = ptsIn := rfl
  have hptsIn_len : ptsIn.length ≤ pts.length := ptFilterInInterval_length_le X L pts
  have hptsIn_mem : ∀ x ∈ ptsIn, (natEnc x).length ≤ W := fun x hx =>
    le_trans (natEnc_length_mono (le_of_lt (ptFilterInInterval_mem hx).2)) hXL
  have hptsInL : (listBitEnc natEnc ptsIn).length ≤ 4 * (P * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hptsIn_mem
    have h2 : ptsIn.length * W ≤ P * W := Nat.mul_le_mul_right W (by dsimp only [P]; omega)
    omega
  have hFl := hCfl fRows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf fRows ≤ 11 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cfl ≤ C0) (by linarith only [hFRowsL, hPW_PBW, hPBW_BT, h1_BT] : (listBitEnc (listBitEnc natEnc) fRows).length + 1 ≤ 11 * BT)
    have h2 : C0 * (11 * BT) = 11 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf fRows ≤ 11 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cfl ≤ C0) (by linarith only [hFRowsL, hPW_PBW, hPBW_BS, h1_BS] : (listBitEnc (listBitEnc natEnc) fRows).length + 1 ≤ 11 * BS)
    have h2 : C0 * (11 * BS) = 11 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  set ptsSorted := mergeSortNat ptsIn
  have hptsSorted_len : ptsSorted.length = ptsIn.length := (mergeSortNat_perm ptsIn).length_eq
  have hptsSorted_mem : ∀ x ∈ ptsSorted, (natEnc x).length ≤ W := fun x hx =>
    hptsIn_mem x ((mergeSortNat_perm ptsIn).subset hx)
  have hptsSortedL : (listBitEnc natEnc ptsSorted).length ≤ 4 * (P * W) := by
    have h1 := listBitEnc_natEnc_length_le hW hptsSorted_mem
    rw [hptsSorted_len] at h1
    have h2 : ptsIn.length * W ≤ P * W := Nat.mul_le_mul_right W (by dsimp only [P]; omega); omega
  have hSort_t : tmMergeSortNat.timeOf ptsIn ≤ 10 ^ 5 * BT := by
    have h0 := tmMergeSortNat_timeOf_le ptsIn
    have hmk : maxKeyBitsNat ptsIn ≤ W := by
      unfold maxKeyBitsNat maxKeyBitsRec
      have hfold : ∀ (acc : ℕ) (xs : List Record), acc ≤ W → (∀ r ∈ xs, (natEnc r.1).length ≤ W) →
          xs.foldl (fun m r => max m (natEnc r.1).length) acc ≤ W := by
        intro acc xs; induction xs generalizing acc with
        | nil => intro ha _; exact ha
        | cons r rest ih =>
          intro ha hr; exact ih (max acc (natEnc r.1).length) (max_le ha (hr r List.mem_cons_self))
            (fun y hy => hr y (List.mem_cons_of_mem r hy))
      exact hfold 0 _ (Nat.zero_le W) (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact hptsIn_mem x hx)
    have h1 : (natListEnc ptsIn).length ≤ 4 * (P * W) := hptsInL
    have h2 : ptsIn.length * (maxKeyBitsNat ptsIn + 1) ≤ 2 * (P * W) := by
      have ha := Nat.mul_le_mul (by dsimp only [P]; omega : ptsIn.length ≤ P) (by omega : maxKeyBitsNat ptsIn + 1 ≤ 2 * W)
      have hb : P * (2 * W) = 2 * (P * W) := by ring
      omega
    have hlog_mono : Nat.log 2 (ptsIn.length + 1) + 2 ≤ Nat.log 2 P + 2 :=
      Nat.add_le_add_right (Nat.log_mono_right (by dsimp only [P]; omega)) 2
    have h3 : (Nat.log 2 (ptsIn.length + 1) + 2) * ((natListEnc ptsIn).length + ptsIn.length * (maxKeyBitsNat ptsIn + 1) + 1) ≤
        (Nat.log 2 P + 2) * (7 * (P * W)) := by
      have hPW1 : 1 ≤ P * W := le_trans hW (Nat.le_mul_of_pos_left W hP1)
      exact Nat.mul_le_mul hlog_mono (by omega)
    have h4 : (Nat.log 2 P + 2) * (7 * (P * W)) = 7 * (P * (W * (Nat.log 2 P + 2))) := by ring
    have h5 : P * (W * (Nat.log 2 P + 2)) ≤ BT :=
      le_trans (Nat.mul_le_mul_left P (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
    linarith only [h0, h3, h4, h5]
  have hSort_s : tmMergeSortNat.spaceOf ptsIn ≤ 150 * BS := by
    have h0 := tmMergeSortNat_spaceOf_le ptsIn
    have h1 : (natListEnc ptsIn).length ≤ 4 * (P * W) := hptsInL
    linarith only [h0, h1, hPW_PBW, hPBW_BS, h1_BS]
  -- Map `ptsSorted` to `recs` via `tmPtToIdxVecStep`
  have hPtStep : ∀ x ∈ ptsSorted,
      (natEnc x).length ≤ W ∧
      tmPtToIdxVecStep.timeOf (par, x) ≤ Cpt * ((B1 + 1) * W ^ 3) ∧
      tmPtToIdxVecStep.spaceOf (par, x) ≤ Cpt * ((B1 + 1) * W) ∧
      (idxVecEnc (ptToIdxVec par.1.1 par.1.2.2 par.2.1 par.2.2.1 par.2.2.2 x)).length ≤ 4 * (B1 + 1) + 4 * W := by
    intro x hx
    have hxL := hptsSorted_mem x hx
    have h := hCpt X L W1 B1 R2 P_f2 x W hW hX hL hW1L_b hB1 hR2 hPf2 hxL
    exact ⟨hxL, h.1, h.2.1, h.2.2⟩
  have hRecSM := tmListScanMap_const_bounds
    (g := fun (q : PointXorParams) (x : ℕ) => ptToIdxVec q.1.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 x)
    tmPtToIdxVecStep par ptsSorted (30 * W) W
    (Cpt * ((B1 + 1) * W ^ 3)) (Cpt * ((B1 + 1) * W)) (4 * (B1 + 1) + 4 * W) hParL hPtStep
  dsimp only at hRecSM
  set recs := ptsSorted.map (ptToIdxVec X W1 B1 R2 P_f2)
  have hrecs_scan : listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted = recs :=
    hRecSM.2.2.1
  have hRecsL : (listBitEnc idxVecEnc recs).length ≤ 18 * (P * (B1 + W)) := by
    have h1 := hRecSM.2.2.2; rw [hrecs_scan, hptsSorted_len] at h1
    have h2 : ptsIn.length * (2 * (4 * (B1 + 1) + 4 * W) + 2) ≤ P * (18 * (B1 + W)) :=
      Nat.mul_le_mul (by dsimp only [P]; omega) (by omega)
    have h3 : P * (18 * (B1 + W)) = 18 * (P * (B1 + W)) := by ring
    omega
  have hRecSM_t : (tmListScanMap pointXorParamsEnc natEnc idxVecEnc _ tmPtToIdxVecStep).timeOf (par, ptsSorted) ≤
      2000 * (C0 * BT) := by
    have h1 := hRecSM.1; rw [hrecs_scan, hptsSorted_len] at h1
    have h2 : ptsIn.length * (2 * (Cpt * ((B1 + 1) * W ^ 3)) + 24 * (30 * W) + 10 * W + 8 * (4 * (B1 + 1) + 4 * W) + 60) ≤
        1000 * (C0 * (P * ((B1 + 1) * W ^ 3))) := by
      have ha : 2 * (Cpt * ((B1 + 1) * W ^ 3)) + 24 * (30 * W) + 10 * W + 8 * (4 * (B1 + 1) + 4 * W) + 60 ≤
          1000 * (C0 * ((B1 + 1) * W ^ 3)) := by
        have h_cpt : Cpt * ((B1 + 1) * W ^ 3) ≤ C0 * ((B1 + 1) * W ^ 3) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
        have h_w : W ≤ C0 * ((B1 + 1) * W ^ 3) := le_trans hW_3 (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ B1 + 1)) (Nat.le_mul_of_pos_left _ hC1))
        have h_b1 : B1 + 1 ≤ C0 * ((B1 + 1) * W ^ 3) := le_trans (Nat.le_mul_of_pos_right _ (le_trans hW hW_3)) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cpt, h_w, h_b1, hW]
      have hb := Nat.mul_le_mul (by dsimp only [P]; omega : ptsIn.length ≤ P) ha
      have hc : P * (1000 * (C0 * ((B1 + 1) * W ^ 3))) = 1000 * (C0 * (P * ((B1 + 1) * W ^ 3))) := by ring
      omega
    have h3 : C0 * (P * ((B1 + 1) * W ^ 3)) ≤ C0 * BT :=
      Nat.mul_le_mul_left C0 (le_trans (Nat.mul_le_mul_left P (Nat.le_add_right _ _)) (Nat.le_add_left _ _))
    linarith only [h1, h2, h3, hptsSortedL, hRecsL, hPW_PBW, hPBW_BT, hW_BT, hBT_C, h1_BT]
  have hRecSM_s : (tmListScanMap pointXorParamsEnc natEnc idxVecEnc _ tmPtToIdxVecStep).spaceOf (par, ptsSorted) ≤
      600 * (C0 * BS) := by
    have h1 := hRecSM.2.1; rw [hrecs_scan] at h1
    have h2 : Cpt * ((B1 + 1) * W) ≤ C0 * BS := Nat.mul_le_mul (by dsimp only [C0]; omega) hB1W_BS
    linarith only [h1, h2, hptsSortedL, hRecsL, hPW_PBW, hPBW_BS, hBW_BS, hW_BS, hBS_C, h1_BS]
  -- Collapse `recs` via `tmCollapseXorVecs`
  have hrecs_inv : ∀ r ∈ recs, (natEnc r.1).length ≤ W ∧ r.2.length = B1 := by
    intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
    refine ⟨?_, by simp [ptToIdxVec]⟩
    dsimp only [ptToIdxVec]
    exact le_trans (natEnc_length_div_le _ _) (le_trans (natEnc_length_sub_le _ _) (hptsSorted_mem x hx))
  have hCol := hCcol B1 W recs hW hrecs_inv
  have hrecs_len_le : recs.length + 1 ≤ P := by dsimp only [recs, P]; rw [List.length_map, hptsSorted_len]; omega
  have hCol_sz : (recs.length + 1) * (B1 + W) ≤ P * (B1 + W) := Nat.mul_le_mul_right _ hrecs_len_le
  have hCol_t : tmCollapseXorVecs.timeOf recs ≤ C0 * BT :=
    le_trans hCol.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (le_trans hCol_sz hPBW_BT))
  have hCol_s : tmCollapseXorVecs.spaceOf recs ≤ C0 * BS :=
    le_trans hCol.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (le_trans hCol_sz hPBW_BS))
  set grp := collapseXorVecs recs
  have hGrpL : (listBitEnc idxVecEnc grp).length ≤ 20 * (P * (B1 + W)) := by linarith only [hCol.2.2, hCol_sz]
  -- Expand `grp` via `tmExpandSparseSyndrome`
  have hsorted : (recs.map Prod.fst).Pairwise (· ≤ ·) := by
    dsimp only [recs]; rw [List.map_map]
    exact (mergeSortNat_sorted ptsIn).map _ (fun a b hab => by
      dsimp only [Function.comp_apply, ptToIdxVec]; exact Nat.div_le_div_right (Nat.sub_le_sub_right hab X))
  have hcol_spec := collapseXorVecs_spec B1 recs hsorted (fun r hr => (hrecs_inv r hr).2)
  dsimp only at hcol_spec
  have hgrp_ok : ∀ r ∈ grp, r.2.length = B1 ∧ r.1 < L / W1 := by
    intro r hr; rcases hcol_spec.2.1 r hr with ⟨hl1, hm1⟩
    refine ⟨hl1, ?_⟩
    rcases List.mem_map.mp hm1 with ⟨r0, hr0, heq1⟩
    rcases List.mem_map.mp hr0 with ⟨x, hx, rfl⟩
    rw [← heq1]; dsimp only [ptToIdxVec]
    have ⟨hx1, hx2⟩ := ptFilterInInterval_mem ((mergeSortNat_perm ptsIn).subset hx)
    rcases hW1L with ⟨Q, hQ⟩
    have hLdiv : L / W1 = Q := by rw [hQ, Nat.mul_div_cancel_left Q (by omega)]
    rw [hLdiv]; rw [hQ] at hx2; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
  have hnumL : (natEnc (L / W1)).length ≤ W := le_trans (natEnc_length_div_le L W1) hL
  have hExp := hCexp (L / W1) B1 W grp hW hnumL hB1 hcol_spec.1 hgrp_ok
  dsimp only at hExp
  have hgrp_len_P : grp.length + 1 ≤ P := by
    have hnd : (grp.map Prod.fst).Nodup := hcol_spec.1.imp (fun h => ne_of_lt h)
    have hsub : (grp.map Prod.fst).toFinset ⊆ (recs.map Prod.fst).toFinset := by
      intro k hk
      rcases List.mem_map.mp (List.mem_toFinset.mp hk) with ⟨r, hr, rfl⟩
      exact List.mem_toFinset.mpr (hcol_spec.2.1 r hr).2
    have h1 : grp.length ≤ recs.length := by
      calc grp.length = (grp.map Prod.fst).length := (List.length_map _).symm
        _ = (grp.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (recs.map Prod.fst).toFinset.card := Finset.card_le_card hsub
        _ ≤ (recs.map Prod.fst).length := List.toFinset_card_le _
        _ = recs.length := List.length_map _
    have h2 : recs.length = (mergeSortNat ptsIn).length := by dsimp only [recs, ptsSorted]; simp
    have h3 : (mergeSortNat ptsIn).length = ptsIn.length := (mergeSortNat_perm ptsIn).length_eq
    have h4 : ptsIn.length ≤ pts.length := ptFilterInInterval_length_le _ _ _
    dsimp only [P]; omega
  have hgrpBW_BT : (grp.length + 1) * (B1 + W) ≤ BT :=
    le_trans (Nat.mul_le_mul_right (B1 + W) hgrp_len_P) hPBW_BT
  have hgrpBW_BS : (grp.length + 1) * (B1 + W) ≤ BS :=
    le_trans (Nat.mul_le_mul_right (B1 + W) hgrp_len_P) hPBW_BS
  have hExp_t : tmExpandSparseSyndrome.timeOf ((L / W1, B1), grp) ≤ 3 * (C0 * BT) := by
    have h1 : N * (B1 + 1) + (grp.length + 1) * (B1 + W) + (B1 + 1) * W ≤ 3 * BT := by
      linarith only [hNBW_BT, hgrpBW_BT, hB1W_BT]
    have h2 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cexp ≤ C0) h1
    have h3 : C0 * (3 * BT) = 3 * (C0 * BT) := by ring
    exact le_trans hExp.1 (h3 ▸ h2)
  have hExp_s : tmExpandSparseSyndrome.spaceOf ((L / W1, B1), grp) ≤ 3 * (C0 * BS) := by
    have h1 : N * (B1 + 1) + (grp.length + 1) * (B1 + W) + (B1 + 1) * W ≤ 3 * BS := by
      linarith only [hNBW_BS, hgrpBW_BS, hB1W_BS]
    have h2 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cexp ≤ C0) h1
    have h3 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hExp.2 (h3 ▸ h2)
  set deltaT := expandSparseSyndrome (L / W1) B1 grp
  have hDeltaL : (flatSyndromeTapeEnc deltaT).length ≤ 4 * (N * (B1 + 1)) := by
    have hexp := expandSparseSyndrome_spec (L / W1) B1 grp hcol_spec.1 hgrp_ok
    dsimp only [flatSyndromeTapeEnc]; rw [hblen, hexp.1]
    have : (L / W1) * B1 ≤ N * (B1 + 1) := Nat.mul_le_mul (by dsimp only [N]; omega) (Nat.le_succ B1)
    omega
  -- Final XOR via `tmXorBoolLists`
  have hXor := hCx (T_in, deltaT) trivial; dsimp only at hXor
  have hXor_sz : (pairBitEnc flatSyndromeTapeEnc flatSyndromeTapeEnc (T_in, deltaT)).length + 1 ≤ 15 * (N * (B1 + 1)) := by
    rw [pairBitEnc_length]; dsimp only
    have h1_N : 1 ≤ N * (B1 + 1) := Nat.mul_pos hN1 (Nat.succ_pos B1)
    linarith only [hTinL, hDeltaL, h1_N]
  have hXor_t : tmXorBoolLists.timeOf (T_in, deltaT) ≤ 15 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cx ≤ C0) (le_trans hXor_sz (Nat.mul_le_mul_left 15 hNBW_BT))
    have h2 : C0 * (15 * BT) = 15 * (C0 * BT) := by ring
    exact le_trans hXor.1 (h2 ▸ h1)
  have hXor_s : tmXorBoolLists.spaceOf (T_in, deltaT) ≤ 15 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (by dsimp only [C0]; omega : Cx ≤ C0) (le_trans hXor_sz (Nat.mul_le_mul_left 15 hNBW_BS))
    have h2 : C0 * (15 * BS) = 15 * (C0 * BS) := by ring
    exact le_trans hXor.2.1 (h2 ▸ h1)
  have hFinalL : (flatSyndromeTapeEnc (xorBoolLists (T_in, deltaT))).length ≤ 4 * (N * (B1 + 1)) := by
    have hexp := expandSparseSyndrome_spec (L / W1) B1 grp hcol_spec.1 hgrp_ok
    dsimp only [flatSyndromeTapeEnc]; rw [hblen, xorBoolLists_length, hTin, hexp.1, min_self]
    have : (L / W1) * B1 ≤ N * (B1 + 1) := Nat.mul_le_mul (by dsimp only [N]; omega) (Nat.le_succ B1)
    omega
  have hadd_t : tmNatAdd.timeOf (X, L) ≤ 60 * W := by have h := tmNatAdd_timeOf_le (X, L); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (X, L) ≤ 60 * W := by have h := tmNatAdd_spaceOf_le (X, L); dsimp only at h; omega
  have hdiv := hCdiv (L, W1) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (L, W1) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc L).length + (natEnc W1).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 : Cdiv * (9 * W ^ 2) ≤ C0 * (9 * BT) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by linarith only [hW2_BT])
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (le_trans (Nat.mul_le_mul_left Cdiv (h2 ▸ h1)) (h4 ▸ h3))
  have hdiv_s : tmNatDiv.spaceOf (L, W1) ≤ 3 * (C0 * BS) := by
    have h1 : (natEnc L).length + (natEnc W1).length + 1 ≤ 3 * BS := by linarith only [hL, hW1L_b, hW_BS, hW]
    have h2 : Cdiv * (3 * BS) ≤ C0 * (3 * BS) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
    have h3 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (le_trans (Nat.mul_le_mul_left Cdiv h1) (h3 ▸ h2))
  -- Assemble outer composition using the module-level sub-machines so `rfl` is O(1)!
  have ⟨hTin_t, hTin_s⟩ := tm_fst_ts flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc)) inp hTinL hPPL
  have ⟨hPP_t, hPP_s⟩ := tm_snd_ts flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc)) inp hTinL hPPL
  have ⟨hPf_t, hPf_s⟩ := tm_fst_ts pointXorParamsEnc (listBitEnc natEnc) (par, pts) hParL hPtsL
  have ⟨hPtsf_t, hPtsf_s⟩ := tm_snd_ts pointXorParamsEnc (listBitEnc natEnc) (par, pts) hParL hPtsL
  have ⟨hPar_t0, _⟩ := tm_comp_ts pxPP (TM2Spec.fst _ _) inp hPP_t hPP_s hPf_t hPf_s hInL_BT hPPL hParL
  have ⟨_, hPar_s0⟩ := tm_comp_ts pxPP (TM2Spec.fst _ _) inp hPP_t hPP_s hPf_t hPf_s hInL_BS hPPL hParL
  have hPar_t : pxPar.timeOf inp ≤ 5000 * BT := by dsimp only [pxPar]; linarith only [hPar_t0, hNBW_BT, hPBW_BT, hPW_PBW, hW_BT, h1_BT]
  have hPar_s : pxPar.spaceOf inp ≤ 5000 * BS := by dsimp only [pxPar]; linarith only [hPar_s0, hNBW_BS, hPBW_BS, hPW_PBW, hW_BS, h1_BS]
  have ⟨hPts_t0, _⟩ := tm_comp_ts pxPP (TM2Spec.snd _ _) inp hPP_t hPP_s hPtsf_t hPtsf_s hInL_BT hPPL hPtsL
  have ⟨_, hPts_s0⟩ := tm_comp_ts pxPP (TM2Spec.snd _ _) inp hPP_t hPP_s hPtsf_t hPtsf_s hInL_BS hPPL hPtsL
  have hPts_t : pxPts.timeOf inp ≤ 5000 * BT := by dsimp only [pxPts]; linarith only [hPts_t0, hNBW_BT, hPBW_BT, hPW_PBW, hW_BT, h1_BT]
  have hPts_s : pxPts.spaceOf inp ≤ 5000 * BS := by dsimp only [pxPts]; linarith only [hPts_s0, hNBW_BS, hPBW_BS, hPW_PBW, hW_BS, h1_BS]
  have ⟨hXLWf_t, hXLWf_s⟩ := tm_fst_ts nat3Enc nat3Enc par hXLWL hBRPL
  have ⟨hBRPf_t, hBRPf_s⟩ := tm_snd_ts nat3Enc nat3Enc par hXLWL hBRPL
  have ⟨hXLW_t, _⟩ := tm_comp_ts pxPar (TM2Spec.fst _ _) inp hPar_t hPar_s hXLWf_t hXLWf_s hInL_BT hParL hXLWL
  have ⟨_, hXLW_s⟩ := tm_comp_ts pxPar (TM2Spec.fst _ _) inp hPar_t hPar_s hXLWf_t hXLWf_s hInL_BS hParL hXLWL
  have ⟨hBRP_t, _⟩ := tm_comp_ts pxPar (TM2Spec.snd _ _) inp hPar_t hPar_s hBRPf_t hBRPf_s hInL_BT hParL hBRPL
  have ⟨_, hBRP_s⟩ := tm_comp_ts pxPar (TM2Spec.snd _ _) inp hPar_t hPar_s hBRPf_t hBRPf_s hInL_BS hParL hBRPL
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat2Enc (X, (L, W1)) hX hLW1L
  have ⟨hLWf_t, hLWf_s⟩ := tm_snd_ts natEnc nat2Enc (X, (L, W1)) hX hLW1L
  have ⟨hX_t, _⟩ := tm_comp_ts pxXLW (TM2Spec.fst _ _) inp hXLW_t hXLW_s hXf_t hXf_s hInL_BT hXLWL hX
  have ⟨_, hX_s⟩ := tm_comp_ts pxXLW (TM2Spec.fst _ _) inp hXLW_t hXLW_s hXf_t hXf_s hInL_BS hXLWL hX
  have ⟨hLW_t, _⟩ := tm_comp_ts pxXLW (TM2Spec.snd _ _) inp hXLW_t hXLW_s hLWf_t hLWf_s hInL_BT hXLWL hLW1L
  have ⟨_, hLW_s⟩ := tm_comp_ts pxXLW (TM2Spec.snd _ _) inp hXLW_t hXLW_s hLWf_t hLWf_s hInL_BS hXLWL hLW1L
  have ⟨hLf_t, hLf_s⟩ := tm_fst_ts natEnc natEnc (L, W1) hL hW1L_b
  have ⟨hW1f_t, hW1f_s⟩ := tm_snd_ts natEnc natEnc (L, W1) hL hW1L_b
  have ⟨hL_t, _⟩ := tm_comp_ts pxLW1 (TM2Spec.fst _ _) inp hLW_t hLW_s hLf_t hLf_s hInL_BT hLW1L hL
  have ⟨_, hL_s⟩ := tm_comp_ts pxLW1 (TM2Spec.fst _ _) inp hLW_t hLW_s hLf_t hLf_s hInL_BS hLW1L hL
  have ⟨hW1_t, _⟩ := tm_comp_ts pxLW1 (TM2Spec.snd _ _) inp hLW_t hLW_s hW1f_t hW1f_s hInL_BT hLW1L hW1L_b
  have ⟨_, hW1_s⟩ := tm_comp_ts pxLW1 (TM2Spec.snd _ _) inp hLW_t hLW_s hW1f_t hW1f_s hInL_BS hLW1L hW1L_b
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hB1f_t, hB1f_s⟩ := tm_fst_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1 hRPL
  have ⟨hB1_t, _⟩ := tm_comp_ts pxBRP (TM2Spec.fst _ _) inp hBRP_t hBRP_s hB1f_t hB1f_s hInL_BT hBRPL hB1
  have ⟨_, hB1_s⟩ := tm_comp_ts pxBRP (TM2Spec.fst _ _) inp hBRP_t hBRP_s hB1f_t hB1f_s hInL_BS hBRPL hB1
  have ⟨hXLp_t, _, hXLp_o⟩ := tm_pair_ts pxX pxL inp hX_t hX_s hL_t hL_s hInL_BT hX hL
  have ⟨_, hXLp_s, _⟩ := tm_pair_ts pxX pxL inp hX_t hX_s hL_t hL_s hInL_BS hX hL
  have ⟨hXhi_t, _⟩ := tm_comp_ts _ tmNatAdd inp hXLp_t hXLp_s hadd_t hadd_s hInL_BT hXLp_o hXL
  have ⟨_, hXhi_s⟩ := tm_comp_ts _ tmNatAdd inp hXLp_t hXLp_s hadd_t hadd_s hInL_BS hXLp_o hXL
  have ⟨hXXp_t, _, hXXp_o⟩ := tm_pair_ts pxX pxXhi inp hX_t hX_s hXhi_t hXhi_s hInL_BT hX hXL
  have ⟨_, hXXp_s, _⟩ := tm_pair_ts pxX pxXhi inp hX_t hX_s hXhi_t hXhi_s hInL_BS hX hXL
  have ⟨hFSp_t, _, hFSp_o⟩ := tm_pair_ts _ pxPts inp hXXp_t hXXp_s hPts_t hPts_s hInL_BT hXXp_o hPtsL
  have ⟨_, hFSp_s, _⟩ := tm_pair_ts _ pxPts inp hXXp_t hXXp_s hPts_t hPts_s hInL_BS hXXp_o hPtsL
  have ⟨hFSc_t0, _⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmPtFilterStep) inp hFSp_t hFSp_s hFS_t hFS_s hInL_BT hFSp_o hFRowsL
  have ⟨_, hFSc_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmPtFilterStep) inp hFSp_t hFSp_s hFS_t hFS_s hInL_BS hFSp_o hFRowsL
  have hFSc_t : pxFiltScan.timeOf inp ≤ 10 ^ 7 * (C0 * BT) := by dsimp only [pxFiltScan]; linarith only [hFSc_t0, hPW_PBW, hPBW_BT, hW_BT, hBT_C, h1_BT]
  have hFSc_s : pxFiltScan.spaceOf inp ≤ 10 ^ 7 * (C0 * BS) := by dsimp only [pxFiltScan]; linarith only [hFSc_s0, hPW_PBW, hPBW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hPI_t, _⟩ := tm_comp_ts pxFiltScan (tmListFlatten natEnc) inp hFSc_t hFSc_s hFl_t hFl_s hInL_BT hFRowsL hptsInL
  have ⟨_, hPI_s⟩ := tm_comp_ts pxFiltScan (tmListFlatten natEnc) inp hFSc_t hFSc_s hFl_t hFl_s hInL_BS hFRowsL hptsInL
  have ⟨hPS_t0, _⟩ := tm_comp_ts pxPtsIn tmMergeSortNat inp hPI_t hPI_s hSort_t hSort_s hInL_BT hptsInL hptsSortedL
  have ⟨_, hPS_s0⟩ := tm_comp_ts pxPtsIn tmMergeSortNat inp hPI_t hPI_s hSort_t hSort_s hInL_BS hptsInL hptsSortedL
  have hPS_t : pxPtsSorted.timeOf inp ≤ 10 ^ 8 * (C0 * BT) := by dsimp only [pxPtsSorted]; linarith only [hPS_t0, hPW_PBW, hPBW_BT, hW_BT, hBT_C, h1_BT]
  have hPS_s : pxPtsSorted.spaceOf inp ≤ 10 ^ 8 * (C0 * BS) := by dsimp only [pxPtsSorted]; linarith only [hPS_s0, hPW_PBW, hPBW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hRp_t, _, hRp_o⟩ := tm_pair_ts pxPar pxPtsSorted inp hPar_t hPar_s hPS_t hPS_s hInL_BT hParL hptsSortedL
  have ⟨_, hRp_s, _⟩ := tm_pair_ts pxPar pxPtsSorted inp hPar_t hPar_s hPS_t hPS_s hInL_BS hParL hptsSortedL
  have hRecsL' : (listBitEnc idxVecEnc (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted)).length ≤ 18 * (P * (B1 + W)) := by
    rw [hrecs_scan]; exact hRecsL
  have ⟨hRc_t0, _⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmPtToIdxVecStep) inp hRp_t hRp_s hRecSM_t hRecSM_s hInL_BT hRp_o hRecsL'
  have ⟨_, hRc_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmPtToIdxVecStep) inp hRp_t hRp_s hRecSM_t hRecSM_s hInL_BS hRp_o hRecsL'
  have hRc_t : pxRecs.timeOf inp ≤ 10 ^ 9 * (C0 * BT) := by dsimp only [pxRecs]; linarith only [hRc_t0, hPW_PBW, hPBW_BT, hW_BT, hBT_C, h1_BT]
  have hRc_s : pxRecs.spaceOf inp ≤ 10 ^ 9 * (C0 * BS) := by dsimp only [pxRecs]; linarith only [hRc_s0, hPW_PBW, hPBW_BS, hW_BS, hBS_C, h1_BS]
  have hCol_t' : tmCollapseXorVecs.timeOf (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted) ≤ C0 * BT := by
    rw [hrecs_scan]; exact hCol_t
  have hCol_s' : tmCollapseXorVecs.spaceOf (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted) ≤ C0 * BS := by
    rw [hrecs_scan]; exact hCol_s
  have hGrpL' : (listBitEnc idxVecEnc (collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted))).length ≤ 20 * (P * (B1 + W)) := by
    rw [hrecs_scan]; exact hGrpL
  have ⟨hGrp_t, _⟩ := tm_comp_ts pxRecs tmCollapseXorVecs inp hRc_t hRc_s hCol_t' hCol_s' hInL_BT hRecsL' hGrpL'
  have ⟨_, hGrp_s⟩ := tm_comp_ts pxRecs tmCollapseXorVecs inp hRc_t hRc_s hCol_t' hCol_s' hInL_BS hRecsL' hGrpL'
  have ⟨hNmp_t, _, hNmp_o⟩ := tm_pair_ts pxL pxW1 inp hL_t hL_s hW1_t hW1_s hInL_BT hL hW1L_b
  have ⟨_, hNmp_s, _⟩ := tm_pair_ts pxL pxW1 inp hL_t hL_s hW1_t hW1_s hInL_BS hL hW1L_b
  have ⟨hNm_t, _⟩ := tm_comp_ts _ tmNatDiv inp hNmp_t hNmp_s hdiv_t hdiv_s hInL_BT hNmp_o hnumL
  have ⟨_, hNm_s⟩ := tm_comp_ts _ tmNatDiv inp hNmp_t hNmp_s hdiv_t hdiv_s hInL_BS hNmp_o hnumL
  have ⟨hNBp_t, _, hNBp_o⟩ := tm_pair_ts pxNum pxB1 inp hNm_t hNm_s hB1_t hB1_s hInL_BT hnumL hB1
  have ⟨_, hNBp_s, _⟩ := tm_pair_ts pxNum pxB1 inp hNm_t hNm_s hB1_t hB1_s hInL_BS hnumL hB1
  have ⟨hDp_t, _, hDp_o⟩ := tm_pair_ts _ pxGrp inp hNBp_t hNBp_s hGrp_t hGrp_s hInL_BT hNBp_o hGrpL'
  have ⟨_, hDp_s, _⟩ := tm_pair_ts _ pxGrp inp hNBp_t hNBp_s hGrp_t hGrp_s hInL_BS hNBp_o hGrpL'
  have hExp_t' : tmExpandSparseSyndrome.timeOf ((L / W1, B1), collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted)) ≤ 3 * (C0 * BT) := by
    rw [hrecs_scan]; exact hExp_t
  have hExp_s' : tmExpandSparseSyndrome.spaceOf ((L / W1, B1), collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted)) ≤ 3 * (C0 * BS) := by
    rw [hrecs_scan]; exact hExp_s
  have hDeltaL' : (flatSyndromeTapeEnc (expandSparseSyndrome (L / W1) B1 (collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted)))).length ≤ 4 * (N * (B1 + 1)) := by
    rw [hrecs_scan]; exact hDeltaL
  have ⟨hDl_t0, _⟩ := tm_comp_ts _ tmExpandSparseSyndrome inp hDp_t hDp_s hExp_t' hExp_s' hInL_BT hDp_o hDeltaL'
  have ⟨_, hDl_s0⟩ := tm_comp_ts _ tmExpandSparseSyndrome inp hDp_t hDp_s hExp_t' hExp_s' hInL_BS hDp_o hDeltaL'
  have hDl_t : pxDelta.timeOf inp ≤ 10 ^ 10 * (C0 * BT) := by dsimp only [pxDelta]; linarith only [hDl_t0, hNBW_BT, hPBW_BT, hW_BT, hBT_C, h1_BT]
  have hDl_s : pxDelta.spaceOf inp ≤ 10 ^ 10 * (C0 * BS) := by dsimp only [pxDelta]; linarith only [hDl_s0, hNBW_BS, hPBW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hFp_t, _, hFp_o⟩ := tm_pair_ts pxTin pxDelta inp hTin_t hTin_s hDl_t hDl_s hInL_BT hTinL hDeltaL'
  have ⟨_, hFp_s, _⟩ := tm_pair_ts pxTin pxDelta inp hTin_t hTin_s hDl_t hDl_s hInL_BS hTinL hDeltaL'
  have hXor_t' : tmXorBoolLists.timeOf (T_in, expandSparseSyndrome (L / W1) B1 (collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted))) ≤ 15 * (C0 * BT) := by
    rw [hrecs_scan]; exact hXor_t
  have hXor_s' : tmXorBoolLists.spaceOf (T_in, expandSparseSyndrome (L / W1) B1 (collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted))) ≤ 15 * (C0 * BS) := by
    rw [hrecs_scan]; exact hXor_s
  have hFinalL' : (flatSyndromeTapeEnc (xorBoolLists (T_in, expandSparseSyndrome (L / W1) B1 (collapseXorVecs (listScanMap (fun q : PointXorParams × ℕ => (q.1, ptToIdxVec q.1.1.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)) par ptsSorted))))).length ≤ 4 * (N * (B1 + 1)) := by
    rw [hrecs_scan]; exact hFinalL
  have ⟨hAll_t, _⟩ := tm_comp_ts _ tmXorBoolLists inp hFp_t hFp_s hXor_t' hXor_s' hInL_BT hFp_o hFinalL'
  have ⟨_, hAll_s⟩ := tm_comp_ts _ tmXorBoolLists inp hFp_t hFp_s hXor_t' hXor_s' hInL_BS hFp_o hFinalL'
  have hmT : 10 ^ 12 * C0 * BT = 10 ^ 12 * (C0 * BT) := by ring
  have hmS : 10 ^ 12 * C0 * BS = 10 ^ 12 * (C0 * BS) := by ring
  refine ⟨?_, ?_⟩
  · have heq : tmXorPointsIntoTape.timeOf inp = (TM2Spec.comp (TM2Spec.pair pxTin pxDelta) tmXorBoolLists).timeOf inp :=
      congrArg (fun X => X.timeOf inp) (rfl : tmXorPointsIntoTapeCore = TM2Spec.comp (TM2Spec.pair pxTin pxDelta) tmXorBoolLists)
    rw [heq]; change _ ≤ 10 ^ 12 * C0 * BT; linarith only [hAll_t, hNBW_BT, hPBW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · have heq : tmXorPointsIntoTape.spaceOf inp = (TM2Spec.comp (TM2Spec.pair pxTin pxDelta) tmXorBoolLists).spaceOf inp :=
      congrArg (fun X => X.spaceOf inp) (rfl : tmXorPointsIntoTapeCore = TM2Spec.comp (TM2Spec.pair pxTin pxDelta) tmXorBoolLists)
    rw [heq]; change _ ≤ 10 ^ 12 * C0 * BS; linarith only [hAll_s, hNBW_BS, hPBW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmXorPointsIntoTape

end PrimeFinTM2.TM2.CompressedConvolution

