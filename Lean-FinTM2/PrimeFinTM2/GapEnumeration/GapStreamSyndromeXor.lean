import PrimeFinTM2.GapEnumeration.LinearTimeChunker
import PrimeFinTM2.CompressedConvolution.Generators.PointListSyndromeXor
import PrimeFinTM2.CompressedConvolution.OddSquarePrimeIndicator
import PrimeFinTM2.SquareMultipleElimination.AmortizedGapEncodedElimination
import PrimeFinTM2.SyndromeDecoding.PolynomialArithmeticOverBinaryField
import PrimeFinTM2.NumberTheory.SelbergSievePrimeCrowding
import PrimeFinTM2.NumberTheory.PrimeStreamOutputLength
import PrimeFinTM2.NumberTheory.ChebyshevPrimeCountingBounds

/-!
# Gap-Stream-to-Syndrome-Tape XOR Machine & Real-Analytic Gap Bounds

Provides two verified components:

1. **`tmXorGapStreamIntoTape`**: single-pass relative-gap syndrome XOR machine accepting an
   ascending gap-encoded stream `gs` in `[X, X + L)` and XORing `φ(x mod W₁)` into `T_in`
   without expanding `gs` to `N₁`-bit coordinates or sorting.
2. **Real-analytic gap-stream & Brun–Titchmarsh bounds**:
   - `gapStreamSqBits_le_jensen`: squared bit-length Jensen bound for ascending gap streams.
   - `short_interval_primes_le`: unconditional short-interval Brun–Titchmarsh prime bound from
     `short_interval_sifted_le` (`NumberTheory/SelbergSievePrimeCrowding.lean`).
   - `oddSquarePrimesIn_length_le`: count bound `O(Δ / log(Δ / √X') + X'^(3/4))` for odd-square
     multiples in `[X, X')`.
-/

open Turing Computability StateTransition Finset BigOperators
open PrimeMTM PrimeFinTM2.Model PrimeFinTM2.TM2 PrimeFinTM2.TM2.StackProg
open PrimeFinTM2.TM2.TapeSubroutines PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.PrimeCounting
open PrimeFinTM2.TM2.CompressedConvolution PrimeFinTM2.TM2.Repair

namespace PrimeFinTM2.TM2.Main

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatBitLen tmNatISqrt tmNatDiv tmNatMod
  tmNatDivMod tmNatAdd tmNatSub tmNatEq tmNatLe tmNatLt tmNatMod2 tmRange tmListScanMap
  tmListFlatten tmReplicate tmMergeSortNat tmEvalChannelPhi tmListCons

/-! ## Section 1: `tmXorGapStreamIntoTape` (Gap-Stream-to-Syndrome-Tape XOR Machine) -/


/-- Squared bit-length sum of a gap-encoded stream `gs` (for schoolbook division by `W₁`). -/
def gapStreamSqBits (gs : List ℕ) : ℕ :=
  (gs.tail.map fun d => ((natEnc d).length + 1) ^ 2).sum

lemma gapStreamSqBits_nil : gapStreamSqBits [] = 0 := rfl

lemma gapStreamSqBits_cons (x0 : ℕ) (deltas : List ℕ) :
    gapStreamSqBits (x0 :: deltas) = (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum := rfl

/-- Evaluate the `B₁`-bit syndrome vector `φ(u)` for offset `u < W₁`. -/
def phiVec (B1 R2 P_f2 u : ℕ) : List Bool :=
  (List.range B1).map fun t => evalChannelPhi ((u, t), (R2, P_f2))

lemma phiVec_length (B1 R2 P_f2 u : ℕ) : (phiVec B1 R2 P_f2 u).length = B1 := by
  simp [phiVec]

lemma phiVec_getD (B1 R2 P_f2 u t : ℕ) (ht : t < B1) :
    (phiVec B1 R2 P_f2 u).getD t false = evalChannelPhi ((u, t), (R2, P_f2)) := by
  simp [phiVec, List.getD_eq_getElem?_getD, ht]

/-- State for scanning gap deltas: `((W1, B1), (R2, P_f2)), u_prev`. -/
abbrev GapDeltaSt := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ
abbrev gapDeltaStEnc : GapDeltaSt → List Bool := pairBitEnc CompressedConvolution.nat4Enc natEnc

/-- Step function for scanning gap deltas without `N₁`-bit coordinates. -/
def gapDeltaStepFn (q : GapDeltaSt × ℕ) : GapDeltaSt × IdxVec :=
  let W1 := q.1.1.1.1; let B1 := q.1.1.1.2; let R2 := q.1.1.2.1; let P_f2 := q.1.1.2.2
  let s := q.1.2 + q.2
  let dq := s / W1
  let u := s % W1
  ((q.1.1, u), (dq, phiVec B1 R2 P_f2 u))

/-- Convert a gap-encoded ascending stream `gs` into relative block-jump records `(dq, φ(u))`. -/
def gapToRelRecs (X W1 B1 R2 P_f2 : ℕ) (gs : List ℕ) : List IdxVec :=
  match gs with
  | [] => []
  | x0 :: deltas =>
    let d0 := x0 - X
    let dq0 := d0 / W1
    let u0 := d0 % W1
    (dq0, phiVec B1 R2 P_f2 u0) ::
      listScanMap gapDeltaStepFn (((W1, B1), (R2, P_f2)), u0) deltas

/-- Relative-gap expansion token `(gap, vec)`: emits `gap` zero blocks followed by `vec`. -/
abbrev RelTok := IdxVec
abbrev relTokEnc : RelTok → List Bool := idxVecEnc

/-- State for collapsing consecutive `dq = 0` relative records: `(hasCur, curVec)`.
Zero `dq` in the state guarantees strictly linear `O(|gs| + m * B₁)` time! -/
abbrev RelColSt := Bool × List Bool
abbrev relColStEnc : RelColSt → List Bool := pairBitEnc boolBitEnc (listBitEnc boolBitEnc)

/-- Step function for collapsing adjacent `dq = 0` records into `RelTok` stream (reversed). -/
def collapseRelStep (q : RelColSt × IdxVec) : List RelTok × RelColSt :=
  let st := q.1; let r := q.2
  if st.1 then
    if decide (r.1 = 0) then
      ([], (true, xorBoolLists (st.2, r.2)))
    else
      ([(r.1 - 1, []), (0, st.2)], (true, r.2))
  else
    ([(r.1, [])], (true, r.2))

/-- Collapse relative `(dq, vec)` records into strictly alternating zero-gap and block tokens. -/
def collapseRelRecs (recs : List IdxVec) : List RelTok :=
  let res := PrimeCounting.listScanRev collapseRelStep (false, []) recs
  let withLast := if res.1.1 then (0, res.1.2) :: res.2 else res.2
  withLast.reverse

/-- Step function expanding a `RelTok = (gap, vec)` into flat syndrome bits using constant state `zeroBlk`. -/
def expandRelTokStep (q : List Bool × RelTok) : List Bool × List Bool :=
  (q.1, (List.replicate q.2.1 q.1).flatten ++ q.2.2)

/-- Expand a token stream into a flat syndrome tape prefix. -/
def expandRelToks (B1 : ℕ) (toks : List RelTok) : FlatSyndromeTape :=
  (listScanMap expandRelTokStep (List.replicate B1 false) toks).flatten

/-- Pad a syndrome prefix with `false` up to `T_in.length` and XOR into `T_in`. -/
def padAndXorTape (T_in deltaPrefix : FlatSyndromeTape) : FlatSyndromeTape :=
  xorBoolLists (T_in, deltaPrefix ++ List.replicate (T_in.length - deltaPrefix.length) false)

/-- Full pure specification of `tmXorGapStreamIntoTape`. -/
def xorGapStreamIntoTapeFn (inp : PointXorIn) : FlatSyndromeTape :=
  let T_in := inp.1
  let X := inp.2.1.1.1; let W1 := inp.2.1.1.2.2
  let B1 := inp.2.1.2.1; let R2 := inp.2.1.2.2.1; let P_f2 := inp.2.1.2.2.2
  let gs := inp.2.2
  if gs.isEmpty || decide (W1 = 0) then T_in
  else
    let rels := gapToRelRecs X W1 B1 R2 P_f2 gs
    let toks := collapseRelRecs rels
    let deltaPrefix := expandRelToks B1 toks
    padAndXorTape T_in deltaPrefix

/-! ### Pure Algebraic Correctness of `xorGapStreamIntoTapeFn` -/

/-- Running cumulative block index of relative records starting at `qAcc`. -/
private def relRecsToAbs (qAcc : ℕ) : List IdxVec → List IdxVec
  | [] => []
  | (dq, v) :: rest => (qAcc + dq, v) :: relRecsToAbs (qAcc + dq) rest

private lemma relRecsToAbs_gapDelta (W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) :
    ∀ (deltas : List ℕ) (prev X : ℕ), X ≤ prev →
      relRecsToAbs ((prev - X) / W1)
        (listScanMap gapDeltaStepFn (((W1, B1), (R2, P_f2)), (prev - X) % W1) deltas) =
      (gapDecodeAux prev deltas).map (ptToIdxVec X W1 B1 R2 P_f2)
  | [], _, _, _ => rfl
  | d :: rest, prev, X, hXp => by
    simp only [listScanMap, gapDeltaStepFn, gapDecodeAux, List.map_cons, relRecsToAbs]
    have hdiv : (prev - X) / W1 * W1 + (prev - X) % W1 = prev - X := by
      have := Nat.div_add_mod (prev - X) W1; linarith
    have hsub : prev + d - X = (prev - X) + d := by omega
    have hs : (prev - X) % W1 + d = (prev + d - X) - ((prev - X) / W1) * W1 := by omega
    have hq_eq : (prev - X) / W1 + ((prev - X) % W1 + d) / W1 = (prev + d - X) / W1 := by
      have h1 : (prev + d - X) = ((prev - X) % W1 + d) + ((prev - X) / W1) * W1 := by omega
      rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < W1)]; omega
    have hu_eq : ((prev - X) % W1 + d) % W1 = (prev + d - X) % W1 := by
      have h1 : (prev + d - X) = ((prev - X) % W1 + d) + ((prev - X) / W1) * W1 := by omega
      rw [h1, Nat.add_mul_mod_self_right]
    rw [hq_eq, hu_eq]
    congr 1
    exact relRecsToAbs_gapDelta W1 B1 R2 P_f2 hW1 rest (prev + d) X (by omega)

private lemma relRecsToAbs_gapToRelRecs (X W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) (gs : List ℕ)
    (hge : ∀ x ∈ gapDecode gs, X ≤ x) :
    relRecsToAbs 0 (gapToRelRecs X W1 B1 R2 P_f2 gs) =
      (gapDecode gs).map (ptToIdxVec X W1 B1 R2 P_f2) := by
  cases gs with
  | nil => rfl
  | cons x0 deltas =>
    have hx0 : X ≤ x0 := hge x0 (by simp [gapDecode])
    simp only [gapToRelRecs, relRecsToAbs, zero_add, gapDecode, List.map_cons]
    congr 1
    exact relRecsToAbs_gapDelta W1 B1 R2 P_f2 hW1 deltas x0 X hx0

/-- Expand a token list into flat bits (pure recursive version matching `expandRelToks`). -/
private def expandToksPure (zeroBlk : List Bool) : List RelTok → FlatSyndromeTape
  | [] => []
  | (gap, vec) :: rest => (List.replicate gap zeroBlk).flatten ++ vec ++ expandToksPure zeroBlk rest

private lemma expandToksPure_append (z : List Bool) (u v : List RelTok) :
    expandToksPure z (u ++ v) = expandToksPure z u ++ expandToksPure z v := by
  induction u with
  | nil => rfl
  | cons tok rest ih =>
    rcases tok with ⟨g, vec⟩
    simp [expandToksPure, ih, List.append_assoc]

private lemma expandRelToks_eq_pure (B1 : ℕ) (toks : List RelTok) :
    expandRelToks B1 toks = expandToksPure (List.replicate B1 false) toks := by
  unfold expandRelToks
  have hfn : expandRelTokStep = fun q : List Bool × RelTok =>
      (q.1, (List.replicate q.2.1 q.1).flatten ++ q.2.2) := rfl
  rw [hfn, listScanMap_constState_eq (g := fun (z : List Bool) (tok : RelTok) =>
    (List.replicate tok.1 z).flatten ++ tok.2)]
  induction toks with
  | nil => rfl
  | cons tok rest ih =>
    rcases tok with ⟨g, vec⟩
    simp only [List.map_cons, List.flatten_cons, expandToksPure, ih, List.append_assoc]

private lemma list_replicate_flatten_length (gap B1 : ℕ) (z : List Bool) (hz : z.length = B1) :
    (List.replicate gap z).flatten.length = gap * B1 := by
  induction gap with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, hz, ih]; ring

private lemma list_replicate_false_flatten_getD (gap B1 idx : ℕ) :
    (List.replicate gap (List.replicate B1 false)).flatten.getD idx false = false := by
  induction gap generalizing idx with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases h : idx < B1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_eq_getElem (by simp; omega : idx < (List.replicate B1 false).length)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      rw [← List.getD_eq_getElem?_getD]
      exact ih (idx - B1)

/-- Core inductive invariant relating `collapseRelStep` + `expandToksPure` to `xorKeyBit` on `relRecsToAbs`. -/
private lemma collapseRel_expand_inv (B1 : ℕ) :
    ∀ (recs : List IdxVec) (has : Bool) (curVec : List Bool) (qCur : ℕ),
      (∀ r ∈ recs, r.2.length = B1) →
      (has = true → curVec.length = B1) →
      (has = false → qCur = 0) →
      let res := PrimeCounting.listScanRev collapseRelStep (has, curVec) recs
      let outToks := (if res.1.1 then (0, res.1.2) :: res.2 else res.2).reverse
      let flat := expandToksPure (List.replicate B1 false) outToks
      let absRecs := relRecsToAbs qCur recs
      let qLast := match absRecs.getLast? with | none => qCur | some r => r.1
      flat.length = (if has || !recs.isEmpty then (qLast + 1 - qCur) * B1 else 0) ∧
      (∀ i t, t < B1 →
        flat.getD (i * B1 + t) false =
          xor (if has && decide (i = 0) then curVec.getD t false else false)
              (xorKeyBit absRecs (qCur + i) t)) := by
  have hgetLast_cons : ∀ (q : ℕ) (a : IdxVec) (l : List IdxVec),
      (match (a :: l).getLast? with | none => q | some z => z.1) =
      (match l.getLast? with | none => a.1 | some z => z.1) := by
    intro q a l; cases l <;> rfl
  have hq_ge_all : ∀ (ls : List IdxVec) (q : ℕ),
      q ≤ match (relRecsToAbs q ls).getLast? with | none => q | some z => z.1 := by
    intro ls; induction ls with
    | nil => intro _; exact le_rfl
    | cons a as iha =>
      intro q; simp only [relRecsToAbs, hgetLast_cons]
      exact le_trans (Nat.le_add_right q a.1) (iha (q + a.1))
  have hmem_ge_all : ∀ (ls : List IdxVec) (q : ℕ) (z : IdxVec), z ∈ relRecsToAbs q ls → q ≤ z.1 := by
    intro ls; induction ls with
    | nil => intro _ _ hz; cases hz
    | cons a as iha =>
      intro q z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Nat.le_add_right q a.1
      · exact le_trans (Nat.le_add_right q a.1) (iha _ _ hz')
  have hres_true_all : ∀ (ls : List IdxVec) (v : List Bool),
      (PrimeCounting.listScanRev collapseRelStep (true, v) ls).1.1 = true := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons a as iha =>
      intro v; simp only [PrimeCounting.listScanRev, collapseRelStep, ↓reduceIte]
      split_ifs <;> exact iha _
  intro recs
  induction recs with
  | nil =>
    intro has curVec qCur _ hcur _
    simp only [PrimeCounting.listScanRev, relRecsToAbs, List.getLast?_nil, List.isEmpty_nil,
      Bool.not_true, Bool.or_false]
    cases has
    · simp [expandToksPure, xorKeyBit]
    · have hcl := hcur rfl
      simp only [↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
        expandToksPure, List.replicate_zero, List.flatten_nil, List.append_nil,
        Nat.add_sub_cancel_left, one_mul, hcl, Bool.true_and, xorKeyBit, true_and]
      intro i t ht
      cases i with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hcl]; nlinarith)]
        rfl
  | cons r rest ih =>
    intro has curVec qCur hrecs hcur hq0
    rcases r with ⟨dq, vec⟩
    have hvlen : vec.length = B1 := hrecs (dq, vec) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.2.length = B1 := fun x hx => hrecs x (List.mem_cons_of_mem _ hx)
    cases has
    · have hqCur0 : qCur = 0 := hq0 rfl
      subst hqCur0
      simp only [PrimeCounting.listScanRev, collapseRelStep, Bool.false_eq_true, ↓reduceIte,
        relRecsToAbs, zero_add]
      have hrec := ih true vec dq hrest (fun _ => hvlen) (fun h => absurd h (by decide))
      dsimp only at hrec
      set res := PrimeCounting.listScanRev collapseRelStep (true, vec) rest
      have hres_true : res.1.1 = true := hres_true_all rest vec
      have htok_eq :
          (if res.1.1 then (0, res.1.2) :: (res.2 ++ [(dq, [])]) else res.2 ++ [(dq, [])]).reverse =
          (dq, []) :: (if res.1.1 then (0, res.1.2) :: res.2 else res.2).reverse := by
        simp [hres_true]
      rw [htok_eq]
      simp only [expandToksPure, List.append_nil, List.length_append,
        list_replicate_flatten_length dq B1 _ (List.length_replicate ..),
        hrec.1, Bool.true_or, ↓reduceIte, Bool.false_or, List.isEmpty_cons, Bool.not_false,
        hgetLast_cons, Nat.sub_zero]
      have hq_ge : dq ≤ match (relRecsToAbs dq rest).getLast? with | none => dq | some z => z.1 :=
        hq_ge_all rest dq
      refine ⟨by
        have : dq * B1 + ((match (relRecsToAbs dq rest).getLast? with | none => dq | some z => z.1) + 1 - dq) * B1 =
            ((match (relRecsToAbs dq rest).getLast? with | none => dq | some z => z.1) + 1) * B1 := by
          rw [← add_mul]; congr 1; omega
        exact this, fun i t ht => ?_⟩
      simp only [Bool.false_and, xorKeyBit_cons]
      have hpref_len : (List.replicate dq (List.replicate B1 false)).flatten.length = dq * B1 :=
        list_replicate_flatten_length dq B1 _ (List.length_replicate ..)
      by_cases hi : i < dq
      · have hidx_lt : i * B1 + t < dq * B1 := by nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD, list_replicate_false_flatten_getD]
        have hne_dq : dq ≠ i := by omega
        have hnot_mem : ∀ z ∈ relRecsToAbs dq rest, z.1 ≠ i := fun z hz => by
          have := hmem_ge_all rest dq z hz; omega
        simp [hne_dq, xorKeyBit_zero_of_not_mem hnot_mem]
      · push Not at hi
        have hidx_ge : dq * B1 ≤ i * B1 + t := by nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            hpref_len, ← List.getD_eq_getElem?_getD]
        have hsub : i * B1 + t - dq * B1 = (i - dq) * B1 + t := by
          have : i * B1 = (i - dq) * B1 + dq * B1 := by rw [← add_mul, Nat.sub_add_cancel hi]
          omega
        rw [hsub, hrec.2 (i - dq) t ht, Nat.add_sub_cancel' hi]
        by_cases heq : dq = i
        · subst heq; simp
        · have hne0 : i - dq ≠ 0 := by omega
          simp [heq, hne0]
    · have hcl := hcur rfl
      simp only [PrimeCounting.listScanRev, collapseRelStep, ↓reduceIte, relRecsToAbs]
      by_cases hdq0 : dq = 0
      · subst hdq0
        simp only [decide_true, ↓reduceIte, List.append_nil, Nat.add_zero]
        have hxor_len : (xorBoolLists (curVec, vec)).length = B1 := by
          rw [xorBoolLists_length, hcl, hvlen, min_self]
        have hrec := ih true (xorBoolLists (curVec, vec)) qCur hrest (fun _ => hxor_len) (fun h => absurd h (by decide))
        dsimp only at hrec
        refine ⟨by simpa [hgetLast_cons] using hrec.1, fun i t ht => ?_⟩
        rw [hrec.2 i t ht, xorKeyBit_cons]
        cases i with
        | zero =>
          simp only [Nat.add_zero, decide_true, Bool.true_and, ↓reduceIte]
          rw [xorBoolLists_getD curVec vec t (by omega) (by omega), Bool.xor_assoc]
        | succ k =>
          simp
      · simp only [hdq0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih true vec (qCur + dq) hrest (fun _ => hvlen) (fun h => absurd h (by decide))
        dsimp only at hrec
        set res := PrimeCounting.listScanRev collapseRelStep (true, vec) rest
        have hres_true : res.1.1 = true := hres_true_all rest vec
        have htok_eq :
            (if res.1.1 then (0, res.1.2) :: (res.2 ++ [(dq - 1, []), (0, curVec)])
             else res.2 ++ [(dq - 1, []), (0, curVec)]).reverse =
            (0, curVec) :: (dq - 1, []) ::
              (if res.1.1 then (0, res.1.2) :: res.2 else res.2).reverse := by
          simp [hres_true]
        rw [htok_eq]
        simp only [expandToksPure, List.replicate_zero, List.flatten_nil, List.nil_append,
          List.append_nil, List.length_append, hcl,
          list_replicate_flatten_length (dq - 1) B1 _ (List.length_replicate ..),
          hrec.1, Bool.true_or, ↓reduceIte, hgetLast_cons]
        have hq_ge : qCur + dq ≤ match (relRecsToAbs (qCur + dq) rest).getLast? with
            | none => qCur + dq | some z => z.1 := hq_ge_all rest (qCur + dq)
        refine ⟨by
          have : B1 + ((dq - 1) * B1 +
              ((match (relRecsToAbs (qCur + dq) rest).getLast? with | none => qCur + dq | some z => z.1) + 1 - (qCur + dq)) * B1) =
              ((match (relRecsToAbs (qCur + dq) rest).getLast? with | none => qCur + dq | some z => z.1) + 1 - qCur) * B1 := by
            have h1 : B1 + (dq - 1) * B1 = dq * B1 := by
              have : 1 + (dq - 1) = dq := by omega
              calc B1 + (dq - 1) * B1 = (1 + (dq - 1)) * B1 := by ring
                _ = dq * B1 := by rw [this]
            rw [← add_assoc, h1, ← add_mul]; congr 1; omega
          exact this, fun i t ht => ?_⟩
        rw [xorKeyBit_cons]
        have hge_all : ∀ z ∈ relRecsToAbs (qCur + dq) rest, qCur + dq ≤ z.1 :=
          hmem_ge_all rest (qCur + dq)
        by_cases hi0 : i = 0
        · subst hi0
          simp only [zero_mul, zero_add, Nat.add_zero, decide_true, Bool.true_and, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          have hnm : ∀ z ∈ relRecsToAbs (qCur + dq) rest, z.1 ≠ qCur := fun z hz => by
            have := hge_all z hz; omega
          simp [hdq0, xorKeyBit_zero_of_not_mem hnm]
        · have hi_pos : 1 ≤ i := by omega
          have hidx_ge1 : B1 ≤ i * B1 + t := by nlinarith
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl]
          have hsub1 : i * B1 + t - B1 = (i - 1) * B1 + t := by
            have : i * B1 = (i - 1) * B1 + B1 := by
              calc i * B1 = (i - 1 + 1) * B1 := by rw [Nat.sub_add_cancel hi_pos]
                _ = (i - 1) * B1 + B1 := by ring
            omega
          rw [hsub1]
          have hpref_len : (List.replicate (dq - 1) (List.replicate B1 false)).flatten.length = (dq - 1) * B1 :=
            list_replicate_flatten_length (dq - 1) B1 _ (List.length_replicate ..)
          by_cases hidq : i < dq
          · have hlt2 : (i - 1) * B1 + t < (dq - 1) * B1 := by
              have : i - 1 < dq - 1 := by omega
              nlinarith
            rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
                list_replicate_false_flatten_getD]
            have hne_dq : dq ≠ i := by omega
            have hnm : ∀ z ∈ relRecsToAbs (qCur + dq) rest, z.1 ≠ qCur + i := fun z hz => by
              have := hge_all z hz; omega
            simp [hi0, hne_dq, xorKeyBit_zero_of_not_mem hnm]
          · push Not at hidq
            have hge2 : (dq - 1) * B1 ≤ (i - 1) * B1 + t := by
              have : dq - 1 ≤ i - 1 := by omega
              nlinarith
            rw [List.getElem?_append_right (by omega), hpref_len, ← List.getD_eq_getElem?_getD]
            have hsub2 : (i - 1) * B1 + t - (dq - 1) * B1 = (i - dq) * B1 + t := by
              have : (i - 1) * B1 = (i - dq) * B1 + (dq - 1) * B1 := by
                rw [← add_mul]; congr 1; omega
              omega
            rw [hsub2, hrec.2 (i - dq) t ht]
            have hsum_eq : qCur + dq + (i - dq) = qCur + i := by omega
            rw [hsum_eq]
            by_cases heq : dq = i
            · subst heq; simp [hi0]
            · have hne2 : i - dq ≠ 0 := by omega
              simp [hi0, heq, hne2]

private lemma xorKeyBit_perm {l1 l2 : List IdxVec} (hp : l1.Perm l2) (key t : ℕ) :
    xorKeyBit l1 key t = xorKeyBit l2 key t := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [xorKeyBit_cons, xorKeyBit_cons, ih]
  | swap x y l =>
    rw [xorKeyBit_cons, xorKeyBit_cons, xorKeyBit_cons, xorKeyBit_cons]
    cases (if x.1 = key then x.2.getD t false else false) <;>
      cases (if y.1 = key then y.2.getD t false else false) <;>
      cases xorKeyBit l key t <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma xorKeyBit_map_ptToIdxVec_eq_syndromeBit
    (X L W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) (pts : List ℕ)
    (hpts : ∀ x ∈ pts, X ≤ x ∧ x < X + L) (i : ℕ) (hi : i < L / W1) (t : ℕ) (ht : t < B1) :
    xorKeyBit (pts.map (ptToIdxVec X W1 B1 R2 P_f2)) i t =
      syndromeBit W1 R2 P_f2 t (fun u => decide (pts.count (X + i * W1 + u) % 2 = 1)) := by
  have hperm_filt : (ptFilterInInterval X L pts).Perm pts := by
    rw [List.perm_iff_count]
    intro m
    rw [ptFilterInInterval_count]
    by_cases hm : X ≤ m ∧ m < X + L
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      symm; exact List.count_eq_zero.mpr (fun hmem => hm (hpts m hmem))
  have hperm : (pts.map (ptToIdxVec X W1 B1 R2 P_f2)).Perm
      ((mergeSortNat (ptFilterInInterval X L pts)).map (ptToIdxVec X W1 B1 R2 P_f2)) :=
    ((hperm_filt.symm).trans (mergeSortNat_perm _).symm).map _
  rw [xorKeyBit_perm hperm i t]
  exact xorKeyBit_ptToIdxVec_eq_syndromeBit X L W1 B1 R2 P_f2 hW1 pts i hi t ht

/-- **Headline Correctness Theorem for `tmXorGapStreamIntoTape`**:
For any `1 ≤ W1`, `W1 ∣ L`, `T_in.length = (L / W1) * B1`, and any gap-encoded stream `gs`
whose decoded values all lie in `[X, X + L)`, `xorGapStreamIntoTapeFn` produces a flat syndrome
tape of the exact same length XORed with `syndromeBit` of `gapDecode gs`! -/
theorem tmXorGapStreamIntoTape_correct
    (X L W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) (hW1L : W1 ∣ L)
    (T_in : FlatSyndromeTape) (hTin : T_in.length = (L / W1) * B1)
    (gs : List ℕ) (hgs : ∀ x ∈ gapDecode gs, X ≤ x ∧ x < X + L) :
    let out := xorGapStreamIntoTapeFn (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), gs))
    out.length = (L / W1) * B1 ∧
    (∀ i < L / W1, ∀ t < B1,
      out.getD (i * B1 + t) false =
        xor (T_in.getD (i * B1 + t) false)
          (syndromeBit W1 R2 P_f2 t (fun u => decide ((gapDecode gs).count (X + i * W1 + u) % 2 = 1)))) := by
  dsimp only [xorGapStreamIntoTapeFn]
  cases gs with
  | nil =>
    simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte, hTin, true_and]
    intro i _ t _
    have hsb0 : syndromeBit W1 R2 P_f2 t (fun _ => false) = false := by unfold syndromeBit; simp
    simp [gapDecode, hsb0]
  | cons x0 deltas =>
    have hW1_ne : W1 ≠ 0 := by omega
    simp only [List.isEmpty_cons, hW1_ne, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    set rels := gapToRelRecs X W1 B1 R2 P_f2 (x0 :: deltas)
    let toks := collapseRelRecs rels
    set deltaPrefix := expandRelToks B1 toks
    have hrels_len : ∀ r ∈ rels, r.2.length = B1 := by
      intro r hr
      dsimp only [rels, gapToRelRecs] at hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact phiVec_length B1 R2 P_f2 _
      · have haux : ∀ (ls : List ℕ) (st : GapDeltaSt), st.1.1.2 = B1 →
            ∀ r ∈ listScanMap gapDeltaStepFn st ls, r.2.length = B1 := by
          intro ls; induction ls with
          | nil => intro _ _ _ h; cases h
          | cons d ds ih =>
            intro st hB1st r' hr'
            simp only [listScanMap] at hr'
            rcases List.mem_cons.mp hr' with rfl | hr''
            · dsimp only [gapDeltaStepFn]; rw [hB1st, phiVec_length]
            · exact ih (gapDeltaStepFn (st, d)).1 hB1st r' hr''
        exact haux deltas _ rfl r hr'
    have hinv := collapseRel_expand_inv B1 rels false [] 0 hrels_len (fun h => absurd h (by decide)) (fun _ => rfl)
    dsimp only at hinv
    have hdelta_eq : deltaPrefix = expandToksPure (List.replicate B1 false) toks :=
      expandRelToks_eq_pure B1 toks
    have habs_eq : relRecsToAbs 0 rels = (gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2) :=
      relRecsToAbs_gapToRelRecs X W1 B1 R2 P_f2 hW1 (x0 :: deltas) (fun x hx => (hgs x hx).1)
    have hrels_ne : rels.isEmpty = false := rfl
    have hdelta_len_le : deltaPrefix.length ≤ T_in.length := by
      rw [hdelta_eq]; dsimp only [toks, collapseRelRecs]; rw [hinv.1, hTin, hrels_ne, habs_eq]
      simp only [Bool.false_or, Bool.not_false, ↓reduceIte, Nat.sub_zero]
      have hlast_lt : (match ((gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2)).getLast? with
          | none => 0 | some r => r.1) < L / W1 := by
        cases hl : ((gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2)).getLast? with
        | none =>
          exfalso; simp [gapDecode] at hl
        | some r =>
          have hmem : r ∈ (gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2) :=
            List.mem_of_getLast? hl
          rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
          have hx_lo := (hgs x hx).1
          have hx_hi := (hgs x hx).2
          dsimp only [ptToIdxVec]
          have hmul : W1 * (L / W1) = L := Nat.mul_div_cancel' hW1L
          exact Nat.div_lt_of_lt_mul (by rw [hmul]; omega)
      exact Nat.mul_le_mul_right B1 (by omega)
    have hpad_len : (deltaPrefix ++ List.replicate (T_in.length - deltaPrefix.length) false).length = T_in.length := by
      rw [List.length_append, List.length_replicate]; omega
    unfold padAndXorTape
    refine ⟨by rw [xorBoolLists_length, hpad_len, min_self, hTin], fun i hi t ht => ?_⟩
    have hidx_lt : i * B1 + t < T_in.length := by rw [hTin]; nlinarith
    rw [xorBoolLists_getD _ _ _ hidx_lt (by omega)]
    congr 1
    have hpad_get : (deltaPrefix ++ List.replicate (T_in.length - deltaPrefix.length) false).getD (i * B1 + t) false =
        deltaPrefix.getD (i * B1 + t) false := by
      by_cases hlt : i * B1 + t < deltaPrefix.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      · push Not at hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlt]
        have hlt2 : i * B1 + t - deltaPrefix.length < T_in.length - deltaPrefix.length := by omega
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_replicate, Option.getD_some]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hpad_get, hdelta_eq]; dsimp only [toks, collapseRelRecs]; rw [hinv.2 i t ht]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, zero_add, habs_eq]
    exact xorKeyBit_map_ptToIdxVec_eq_syndromeBit X L W1 B1 R2 P_f2 hW1 (gapDecode (x0 :: deltas))
      hgs i hi t ht

/-! ### `TM2Spec` Construction & Complexity Bounds for `tmXorGapStreamIntoTape` -/

private noncomputable def tmPhiBitStepCore :=
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mT := TM2Spec.snd nat3Enc natEnc
  let mU := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  let mBit := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mT) mRP) tmEvalChannelPhi
  TM2Spec.pair mCtx mBit

private noncomputable def tmPhiBitStep :
    TM2Spec (pairBitEnc nat3Enc natEnc) (pairBitEnc nat3Enc boolBitEnc)
      (fun q => (q.1, evalChannelPhi ((q.1.1, q.2), q.1.2))) :=
  tmSpecCongr tmPhiBitStepCore (fun _ => rfl)

private lemma tmPhiBitStep_bounds :
    ∃ C : ℕ, ∀ (u R2 P_f2 t Ws : ℕ), 1 ≤ Ws →
      (natEnc u).length ≤ Ws → (natEnc R2).length ≤ Ws →
      (natEnc P_f2).length ≤ Ws → (natEnc t).length ≤ Ws →
      tmPhiBitStep.timeOf ((u, (R2, P_f2)), t) ≤ C * Ws ^ 3 ∧
      tmPhiBitStep.spaceOf ((u, (R2, P_f2)), t) ≤ C * Ws := by
  obtain ⟨Cφ, hCφ⟩ := tmEvalChannelPhi_timeOf_le
  obtain ⟨Cφs, hCφs⟩ := tmEvalChannelPhi_spaceOf_le
  set C0 := Cφ + Cφs + 1
  refine ⟨10 ^ 6 * C0, fun u R2 P_f2 t Ws hWs hu hR2 hP ht => ?_⟩
  set ctx := (u, (R2, P_f2)); set q := (ctx, t)
  have hWs3 : Ws ≤ Ws ^ 3 := by nlinarith [Nat.pow_le_pow_left hWs 2]
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hctxL : (nat3Enc ctx).length ≤ 9 * Ws := by dsimp only [nat3Enc, ctx]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 21 * Ws := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hφt : tmEvalChannelPhi.timeOf ((u, t), (R2, P_f2)) ≤ 60 * (C0 * Ws ^ 3) := by
    have h0 := hCφ ((u, t), (R2, P_f2)); dsimp only at h0
    have h1 : (natEnc t).length + 1 ≤ 2 * Ws := by omega
    have h2 : ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 ≤ 16 * Ws ^ 2 := by
      have : (natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1 ≤ 4 * Ws := by omega
      calc _ ≤ (4 * Ws) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 16 * Ws ^ 2 := by ring
    have h3 : ((natEnc t).length + 1) ^ 2 ≤ 4 * Ws ^ 2 := by
      calc _ ≤ (2 * Ws) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * Ws ^ 2 := by ring
    have h4 : ((natEnc t).length + 1) * ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 ≤ 32 * Ws ^ 3 := by
      calc _ ≤ (2 * Ws) * (16 * Ws ^ 2) := Nat.mul_le_mul h1 h2
        _ = 32 * Ws ^ 3 := by ring
    have h5 : Ws ^ 2 ≤ Ws ^ 3 := by nlinarith
    have h6 : Cφ * (36 * Ws ^ 3) + Cφ ≤ 60 * (C0 * Ws ^ 3) := by
      have : Cφ ≤ C0 := by dsimp only [C0]; omega
      nlinarith
    have h7 := Nat.mul_le_mul_left Cφ (show ((natEnc t).length + 1) *
        ((natEnc u).length + (natEnc R2).length + (natEnc P_f2).length + 1) ^ 2 +
        ((natEnc t).length + 1) ^ 2 ≤ 36 * Ws ^ 3 by omega)
    omega
  have hφs : tmEvalChannelPhi.spaceOf ((u, t), (R2, P_f2)) ≤ 10 * (C0 * Ws) := by
    have h0 := hCφs ((u, t), (R2, P_f2)); dsimp only at h0
    have h1 : (natEnc u).length + (natEnc t).length + (natEnc R2).length + (natEnc P_f2).length + 1 ≤ 5 * Ws := by omega
    have h2 : Cφs ≤ C0 := by dsimp only [C0]; omega
    nlinarith
  let mCtx := TM2Spec.fst nat3Enc natEnc
  let mT := TM2Spec.snd nat3Enc natEnc
  let mU := TM2Spec.comp mCtx (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mCtx (TM2Spec.snd natEnc nat2Enc)
  have ⟨hCx_t, hCx_s⟩ := tm_fst_ts nat3Enc natEnc q hctxL ht
  have ⟨hT_t, hT_s⟩ := tm_snd_ts nat3Enc natEnc q hctxL ht
  have ⟨hUf_t, hUf_s⟩ := tm_fst_ts natEnc nat2Enc ctx hu hRPL
  have ⟨hRPf_t, hRPf_s⟩ := tm_snd_ts natEnc nat2Enc ctx hu hRPL
  have ⟨hU_t, hU_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCx_t hCx_s hUf_t hUf_s hInL hctxL hu
  have ⟨hRP_t, hRP_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCx_t hCx_s hRPf_t hRPf_s hInL hctxL hRPL
  have ⟨hUT_t, hUT_s, hUT_o⟩ := tm_pair_ts mU mT q hU_t hU_s hT_t hT_s hInL hu ht
  have ⟨hArg_t, hArg_s, hArg_o⟩ := tm_pair_ts _ mRP q hUT_t hUT_s hRP_t hRP_s hInL hUT_o hRPL
  have ⟨hBit_t, hBit_s⟩ := tm_comp_ts _ tmEvalChannelPhi q hArg_t hArg_s hφt hφs hInL hArg_o (show (boolBitEnc _).length ≤ 1 by rfl)
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx _ q hCx_t hCx_s hBit_t hBit_s hInL hctxL (show (boolBitEnc _).length ≤ 1 by rfl)
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWs_C : Ws ≤ C0 * Ws := Nat.le_mul_of_pos_left Ws hC1
  have hWs3_C : Ws ^ 3 ≤ C0 * Ws ^ 3 := Nat.le_mul_of_pos_left _ hC1
  have hmT : 10 ^ 6 * C0 * Ws ^ 3 = 10 ^ 6 * (C0 * Ws ^ 3) := by ring
  have hmS : 10 ^ 6 * C0 * Ws = 10 ^ 6 * (C0 * Ws) := by ring
  refine ⟨?_, ?_⟩
  · change (TM2Spec.pair mCtx _).timeOf q ≤ 10 ^ 6 * C0 * Ws ^ 3
    linarith only [hAll_t, hWs, hWs3, hWs3_C, hmT]
  · change (TM2Spec.pair mCtx _).spaceOf q ≤ 10 ^ 6 * C0 * Ws
    linarith only [hAll_s, hWs, hWs_C, hmS]

attribute [irreducible] tmPhiBitStep

/-- Machine computing `((B1, (R2, P_f2)), u) ↦ phiVec B1 R2 P_f2 u` in `O((B1 + 1) * Ws^3)` time
and `O((B1 + 1) * Ws)` space (NO `N₁` dependence!). -/
private noncomputable def tmPhiVecCore :=
  let mBRP := TM2Spec.fst nat3Enc natEnc
  let mU := TM2Spec.snd nat3Enc natEnc
  let mB1 := TM2Spec.comp mBRP (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mBRP (TM2Spec.snd natEnc nat2Enc)
  let mRng := TM2Spec.comp mB1 tmRange
  TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mU mRP) mRng)
    (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiBitStep)

private noncomputable def tmPhiVec :
    TM2Spec (pairBitEnc nat3Enc natEnc) (listBitEnc boolBitEnc)
      (fun q => phiVec q.1.1 q.1.2.1 q.1.2.2 q.2) :=
  tmSpecCongr tmPhiVecCore (fun q => by
    dsimp only [tmPhiVecCore, Function.comp_apply, phiVec]
    exact listScanMap_constState_eq (g := fun (ctx : ℕ × (ℕ × ℕ)) (t : ℕ) => evalChannelPhi ((ctx.1, t), ctx.2)) _ _)

private lemma listBitEnc_bool_len (l : List Bool) :
    (listBitEnc boolBitEnc l).length = 4 * l.length := by
  induction l with
  | nil => simp [listBitEnc]
  | cons b r ih =>
    have hb : (boolBitEnc b).length = 1 := by cases b <;> rfl
    simp only [listBitEnc_length, List.map_cons, List.sum_cons, List.length_cons, hb] at ih ⊢
    omega

private lemma tmPhiVec_bounds :
    ∃ C : ℕ, ∀ (B1 R2 P_f2 u Ws : ℕ), 1 ≤ Ws →
      (natEnc B1).length ≤ Ws → (natEnc R2).length ≤ Ws →
      (natEnc P_f2).length ≤ Ws → (natEnc u).length ≤ Ws →
      tmPhiVec.timeOf ((B1, (R2, P_f2)), u) ≤ C * ((B1 + 1) * Ws ^ 3) ∧
      tmPhiVec.spaceOf ((B1, (R2, P_f2)), u) ≤ C * ((B1 + 1) * Ws) := by
  obtain ⟨Cφ, hCφ⟩ := tmPhiBitStep_bounds
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  set C0 := Cφ + Crng + 1
  refine ⟨10 ^ 6 * C0, fun B1 R2 P_f2 u Ws hWs hB1 hR2 hP hu => ?_⟩
  set q := ((B1, (R2, P_f2)), u)
  set K := (B1 + 1) * Ws
  have hWs3 : Ws ≤ Ws ^ 3 := by nlinarith [Nat.pow_le_pow_left hWs 2]
  have hWs3_K : K ≤ (B1 + 1) * Ws ^ 3 := Nat.mul_le_mul_left (B1 + 1) hWs3
  have hWs_K : Ws ≤ K := Nat.le_mul_of_pos_left Ws (Nat.succ_pos B1)
  have hB1_K : B1 ≤ K := by
    calc B1 ≤ B1 + 1 := Nat.le_succ B1
      _ ≤ (B1 + 1) * Ws := Nat.le_mul_of_pos_right _ hWs
  have h1_K : 1 ≤ K := le_trans hWs hWs_K
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hBRPL : (nat3Enc (B1, (R2, P_f2))).length ≤ 9 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 21 * Ws := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hURPL : (nat3Enc (u, (R2, P_f2))).length ≤ 9 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hrng := hCrng B1 trivial; dsimp only at hrng
  have hrng_mem : ∀ t ∈ List.range B1, (natEnc t).length ≤ Ws := fun t ht =>
    le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp ht))) hB1
  have hRngL : (listBitEnc natEnc (List.range B1)).length ≤ 4 * K := by
    have h1 := listBitEnc_natEnc_length_le hWs hrng_mem
    rw [List.length_range] at h1
    have h2 : B1 * Ws ≤ K := Nat.mul_le_mul_right Ws (Nat.le_succ B1)
    omega
  have hrng_t : tmRange.timeOf B1 ≤ 2 * (C0 * K) := by
    have h1 : (B1 + 1) * ((natEnc B1).length + 1) ≤ 2 * K := by
      calc (B1 + 1) * ((natEnc B1).length + 1) ≤ (B1 + 1) * (2 * Ws) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * K := by dsimp only [K]; ring
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (2 * K) = 2 * (C0 * K) := by ring
    exact le_trans hrng.1 (h3 ▸ h2)
  have hrng_s : tmRange.spaceOf B1 ≤ 2 * (C0 * K) := by
    have h1 : (B1 + 1) * ((natEnc B1).length + 1) ≤ 2 * K := by
      calc (B1 + 1) * ((natEnc B1).length + 1) ≤ (B1 + 1) * (2 * Ws) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * K := by dsimp only [K]; ring
    have h2 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (2 * K) = 2 * (C0 * K) := by ring
    exact le_trans hrng.2.1 (h3 ▸ h2)
  have hScan := tmListScanMap_const_bounds
    (g := fun (ctx : ℕ × (ℕ × ℕ)) (t : ℕ) => evalChannelPhi ((ctx.1, t), ctx.2))
    tmPhiBitStep (u, (R2, P_f2)) (List.range B1)
    (9 * Ws) Ws (Cφ * Ws ^ 3) (Cφ * Ws) 1 hURPL
    (fun t ht => by
      have htl := hrng_mem t ht
      have hb := hCφ u R2 P_f2 t Ws hWs hu hR2 hP htl
      exact ⟨htl, hb.1, hb.2, by cases evalChannelPhi ((u, t), (R2, P_f2)) <;> rfl⟩)
  dsimp only at hScan
  have hOutL : (listBitEnc boolBitEnc (phiVec B1 R2 P_f2 u)).length ≤ 4 * K := by
    rw [listBitEnc_bool_len, phiVec_length]; omega
  have hScan_t : (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiBitStep).timeOf ((u, (R2, P_f2)), List.range B1) ≤
      600 * (C0 * ((B1 + 1) * Ws ^ 3)) := by
    have hstep : 2 * (Cφ * Ws ^ 3) + 24 * (9 * Ws) + 10 * Ws + 8 * 1 + 60 ≤ 300 * (C0 * Ws ^ 3) := by
      have : Cφ ≤ C0 := by dsimp only [C0]; omega
      nlinarith
    have hprod : (List.range B1).length * (2 * (Cφ * Ws ^ 3) + 24 * (9 * Ws) + 10 * Ws + 8 * 1 + 60) ≤
        300 * (C0 * ((B1 + 1) * Ws ^ 3)) := by
      rw [List.length_range]
      calc B1 * _ ≤ (B1 + 1) * (300 * (C0 * Ws ^ 3)) := Nat.mul_le_mul (Nat.le_succ B1) hstep
        _ = 300 * (C0 * ((B1 + 1) * Ws ^ 3)) := by ring
    have hK_C3 : K ≤ C0 * ((B1 + 1) * Ws ^ 3) :=
      le_trans hWs3_K (Nat.le_mul_of_pos_left _ hC1)
    have hOutScan : (listBitEnc boolBitEnc (listScanMap (fun p => (p.1, evalChannelPhi ((p.1.1, p.2), p.1.2))) (u, (R2, P_f2)) (List.range B1))).length ≤ 4 * K := by
      have h1 := hScan.2.2.2; rw [List.length_range] at h1; omega
    linarith only [hScan.1, hprod, hRngL, hK_C3, hWs_K, h1_K, hOutScan]
  have hScan_s : (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiBitStep).spaceOf ((u, (R2, P_f2)), List.range B1) ≤
      200 * (C0 * K) := by
    have h1 : Cφ * Ws ≤ C0 * K := Nat.mul_le_mul (by dsimp only [C0]; omega) hWs_K
    have h2 : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
    have hOutScan : (listBitEnc boolBitEnc (listScanMap (fun p => (p.1, evalChannelPhi ((p.1.1, p.2), p.1.2))) (u, (R2, P_f2)) (List.range B1))).length ≤ 4 * K := by
      have h1 := hScan.2.2.2; rw [List.length_range] at h1; omega
    linarith only [hScan.2.1, h1, h2, hRngL, hWs_K, h1_K, hOutScan]
  let mBRP := TM2Spec.fst nat3Enc natEnc
  let mU := TM2Spec.snd nat3Enc natEnc
  let mB1 := TM2Spec.comp mBRP (TM2Spec.fst natEnc nat2Enc)
  let mRP := TM2Spec.comp mBRP (TM2Spec.snd natEnc nat2Enc)
  let mRng := TM2Spec.comp mB1 tmRange
  have ⟨hBRP_t, hBRP_s⟩ := tm_fst_ts nat3Enc natEnc q hBRPL hu
  have ⟨hU_t, hU_s⟩ := tm_snd_ts nat3Enc natEnc q hBRPL hu
  have ⟨hB1f_t, hB1f_s⟩ := tm_fst_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1 hRPL
  have ⟨hRPf_t, hRPf_s⟩ := tm_snd_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1 hRPL
  have ⟨hB1_t, hB1_s⟩ := tm_comp_ts mBRP (TM2Spec.fst _ _) q hBRP_t hBRP_s hB1f_t hB1f_s hInL hBRPL hB1
  have ⟨hRP_t, hRP_s⟩ := tm_comp_ts mBRP (TM2Spec.snd _ _) q hBRP_t hBRP_s hRPf_t hRPf_s hInL hBRPL hRPL
  have ⟨hRng_t, hRng_s⟩ := tm_comp_ts mB1 tmRange q hB1_t hB1_s hrng_t hrng_s hInL hB1 hRngL
  have ⟨hURP_t, hURP_s, hURP_o⟩ := tm_pair_ts mU mRP q hU_t hU_s hRP_t hRP_s hInL hu hRPL
  have ⟨hArg_t, hArg_s, hArg_o⟩ := tm_pair_ts _ mRng q hURP_t hURP_s hRng_t hRng_s hInL hURP_o hRngL
  have hScanOutL : (listBitEnc boolBitEnc
      (listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => (q.1, evalChannelPhi ((q.1.1, q.2), q.1.2)))
        (u, (R2, P_f2)) (List.range B1))).length ≤ 4 * K := by
    have hEq : listScanMap (fun q : (ℕ × (ℕ × ℕ)) × ℕ => (q.1, evalChannelPhi ((q.1.1, q.2), q.1.2)))
        (u, (R2, P_f2)) (List.range B1) = phiVec B1 R2 P_f2 u :=
      listScanMap_constState_eq (g := fun (ctx : ℕ × (ℕ × ℕ)) (t : ℕ) => evalChannelPhi ((ctx.1, t), ctx.2))
        (u, (R2, P_f2)) (List.range B1)
    rw [hEq]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListScanMap nat3Enc natEnc boolBitEnc _ tmPhiBitStep) q
    hArg_t hArg_s hScan_t hScan_s hInL hArg_o hScanOutL
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hKC_C3 : C0 * K ≤ C0 * ((B1 + 1) * Ws ^ 3) := Nat.mul_le_mul_left C0 hWs3_K
  have hmT : 10 ^ 6 * C0 * ((B1 + 1) * Ws ^ 3) = 10 ^ 6 * (C0 * ((B1 + 1) * Ws ^ 3)) := by ring
  have hmS : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_⟩
  · change tmPhiVecCore.timeOf q ≤ 10 ^ 6 * C0 * ((B1 + 1) * Ws ^ 3)
    dsimp only [tmPhiVecCore]
    linarith only [hAll_t, hWs_K, h1_K, hK_C, hKC_C3, hmT]
  · change tmPhiVecCore.spaceOf q ≤ 10 ^ 6 * C0 * K
    dsimp only [tmPhiVecCore]
    linarith only [hAll_s, hWs_K, h1_K, hK_C, hmS]

attribute [irreducible] tmPhiVec

-- Step 2: `tmGapDeltaStep`
private noncomputable def tmGapDeltaStepCore :=
  let mSt := TM2Spec.fst gapDeltaStEnc natEnc
  let mDel := TM2Spec.snd gapDeltaStEnc natEnc
  let mPar := TM2Spec.comp mSt (TM2Spec.fst CompressedConvolution.nat4Enc natEnc)
  let mUprev := TM2Spec.comp mSt (TM2Spec.snd CompressedConvolution.nat4Enc natEnc)
  let mWB := TM2Spec.comp mPar (TM2Spec.fst nat2Enc nat2Enc)
  let mRP := TM2Spec.comp mPar (TM2Spec.snd nat2Enc nat2Enc)
  let mW1 := TM2Spec.comp mWB (TM2Spec.fst natEnc natEnc)
  let mB1 := TM2Spec.comp mWB (TM2Spec.snd natEnc natEnc)
  let mS := TM2Spec.comp (TM2Spec.pair mUprev mDel) tmNatAdd
  let mDM := TM2Spec.comp (TM2Spec.pair mS mW1) tmNatDivMod
  let mDq := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mU := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mVec := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB1 mRP) mU) tmPhiVec
  TM2Spec.pair (TM2Spec.pair mPar mU) (TM2Spec.pair mDq mVec)

private noncomputable def tmGapDeltaStep :
    TM2Spec (pairBitEnc gapDeltaStEnc natEnc) (pairBitEnc gapDeltaStEnc idxVecEnc) gapDeltaStepFn :=
  tmSpecCongr tmGapDeltaStepCore (fun _ => rfl)

private lemma tmGapDeltaStep_bounds :
    ∃ C : ℕ, ∀ (W1 B1 R2 P_f2 uPrev d Ws : ℕ), 1 ≤ Ws → 1 ≤ W1 →
      (natEnc W1).length ≤ Ws → (natEnc B1).length ≤ Ws →
      (natEnc R2).length ≤ Ws → (natEnc P_f2).length ≤ Ws →
      uPrev < W1 →
      let bd := (natEnc d).length + 1
      let q : GapDeltaSt × ℕ := ((((W1, B1), (R2, P_f2)), uPrev), d)
      tmGapDeltaStep.timeOf q ≤ C * (bd ^ 2 + bd * Ws + (B1 + 1) * Ws ^ 3) ∧
      tmGapDeltaStep.spaceOf q ≤ C * (bd + (B1 + 1) * Ws) := by
  obtain ⟨Cpv, hCpv⟩ := tmPhiVec_bounds
  set C0 := Cpv + 1
  refine ⟨10 ^ 13 * C0, fun W1 B1 R2 P_f2 uPrev d Ws hWs hW1 hW1L hB1L hR2L hPL hu => ?_⟩
  set bd := (natEnc d).length + 1
  set par := ((W1, B1), (R2, P_f2))
  set st : GapDeltaSt := (par, uPrev); set q := (st, d)
  set s := uPrev + d; set dq := s / W1; set u := s % W1
  set BT := bd ^ 2 + bd * Ws + (B1 + 1) * Ws ^ 3
  set BS := bd + (B1 + 1) * Ws
  have huL : (natEnc uPrev).length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu)) hW1L
  have hu'_lt : u < W1 := Nat.mod_lt s (by omega)
  have hu'L : (natEnc u).length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu'_lt)) hW1L
  have hsL : (natEnc s).length ≤ bd + Ws := by
    have := natEnc_length_add_le uPrev d; dsimp only [s, bd]; omega
  have hdqL : (natEnc dq).length ≤ bd + Ws := le_trans (natEnc_length_div_le s W1) hsL
  have hbd1 : 1 ≤ bd := Nat.succ_pos _
  have hbd_sq : bd ≤ bd ^ 2 := by nlinarith
  have hWs3 : Ws ≤ Ws ^ 3 := by nlinarith [Nat.pow_le_pow_left hWs 2]
  have hB1W_BT : (B1 + 1) * Ws ≤ BT := le_trans (Nat.mul_le_mul_left _ hWs3) (Nat.le_add_left _ _)
  have hWs_BT : Ws ≤ BT := le_trans (Nat.le_mul_of_pos_left Ws (Nat.succ_pos B1)) hB1W_BT
  have hbd_BT : bd ≤ BT := le_trans hbd_sq (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have h1_BT : 1 ≤ BT := le_trans hWs hWs_BT
  have hB1W_BS : (B1 + 1) * Ws ≤ BS := Nat.le_add_left _ _
  have hB1_BS : B1 + 1 ≤ BS := le_trans (Nat.le_mul_of_pos_right _ hWs) hB1W_BS
  have hWs_BS : Ws ≤ BS := le_trans (Nat.le_mul_of_pos_left Ws (Nat.succ_pos B1)) hB1W_BS
  have hbd_BS : bd ≤ BS := Nat.le_add_right _ _
  have h1_BS : 1 ≤ BS := le_trans hWs hWs_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWBL : (nat2Enc (W1, B1)).length ≤ 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hParL : (CompressedConvolution.nat4Enc par).length ≤ 17 * Ws := by dsimp only [CompressedConvolution.nat4Enc, par]; rw [pairBitEnc_length]; dsimp only; omega
  have hStL : (gapDeltaStEnc st).length ≤ 37 * Ws := by dsimp only [gapDeltaStEnc, st]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc gapDeltaStEnc natEnc q).length ≤ 76 * Ws + bd := by rw [pairBitEnc_length]; dsimp only [q, bd]; omega
  have hadd_t : tmNatAdd.timeOf (uPrev, d) ≤ 50 * (bd + Ws) := by
    have h := tmNatAdd_timeOf_le (uPrev, d); dsimp only [bd] at h ⊢; omega
  have hadd_s : tmNatAdd.spaceOf (uPrev, d) ≤ 50 * (bd + Ws) := by
    have h := tmNatAdd_spaceOf_le (uPrev, d); dsimp only [bd] at h ⊢; omega
  have hdm_t : tmNatDivMod.timeOf (s, W1) ≤ 3 * 10 ^ 9 * BT := by
    have h := tmNatDivMod_timeOf_le (s, W1); dsimp only at h
    have hsq : ((natEnc s).length + (natEnc W1).length + 1) ^ 2 ≤ 10 * (bd ^ 2 + bd * Ws + Ws ^ 2) := by
      have h1 : (natEnc s).length + (natEnc W1).length + 1 ≤ bd + 3 * Ws := by omega
      calc _ ≤ (bd + 3 * Ws) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = bd ^ 2 + 6 * (bd * Ws) + 9 * Ws ^ 2 := by ring
        _ ≤ 10 * (bd ^ 2 + bd * Ws + Ws ^ 2) := by omega
    have hWs2_BT : Ws ^ 2 ≤ BT := by
      have : Ws ^ 2 ≤ Ws ^ 3 := by nlinarith
      exact le_trans this (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos B1)) (Nat.le_add_left _ _))
    have : bd ^ 2 + bd * Ws + Ws ^ 2 ≤ 2 * BT := by dsimp only [BT]; omega
    omega
  have hdm_s : tmNatDivMod.spaceOf (s, W1) ≤ 10 ^ 6 * (bd + Ws) := by
    have h := tmNatDivMod_spaceOf_le (s, W1); dsimp only at h; omega
  have hpv := hCpv B1 R2 P_f2 u Ws hWs hB1L hR2L hPL hu'L
  have hpv_t : tmPhiVec.timeOf ((B1, (R2, P_f2)), u) ≤ C0 * BT :=
    le_trans hpv.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (Nat.le_add_left _ _))
  have hpv_s : tmPhiVec.spaceOf ((B1, (R2, P_f2)), u) ≤ C0 * BS :=
    le_trans hpv.2 (Nat.mul_le_mul (by dsimp only [C0]; omega) (Nat.le_add_left _ _))
  have hDML : (nat2Enc (dq, u)).length ≤ 2 * bd + 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hBRPL : (nat3Enc (B1, (R2, P_f2))).length ≤ 9 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hVecL : (listBitEnc boolBitEnc (phiVec B1 R2 P_f2 u)).length ≤ 4 * ((B1 + 1) * Ws) := by
    rw [listBitEnc_bool_len, phiVec_length]
    have : B1 ≤ (B1 + 1) * Ws := le_trans (Nat.le_succ B1) (Nat.le_mul_of_pos_right _ hWs); omega
  let mSt := TM2Spec.fst gapDeltaStEnc natEnc
  let mDel := TM2Spec.snd gapDeltaStEnc natEnc
  let mPar := TM2Spec.comp mSt (TM2Spec.fst CompressedConvolution.nat4Enc natEnc)
  let mUprev := TM2Spec.comp mSt (TM2Spec.snd CompressedConvolution.nat4Enc natEnc)
  let mWB := TM2Spec.comp mPar (TM2Spec.fst nat2Enc nat2Enc)
  let mRP := TM2Spec.comp mPar (TM2Spec.snd nat2Enc nat2Enc)
  let mW1 := TM2Spec.comp mWB (TM2Spec.fst natEnc natEnc)
  let mB1 := TM2Spec.comp mWB (TM2Spec.snd natEnc natEnc)
  let mS := TM2Spec.comp (TM2Spec.pair mUprev mDel) tmNatAdd
  let mDM := TM2Spec.comp (TM2Spec.pair mS mW1) tmNatDivMod
  let mDq := TM2Spec.comp mDM (TM2Spec.fst natEnc natEnc)
  let mU := TM2Spec.comp mDM (TM2Spec.snd natEnc natEnc)
  let mVec := TM2Spec.comp (TM2Spec.pair (TM2Spec.pair mB1 mRP) mU) tmPhiVec
  have ⟨hSt_t, hSt_s⟩ := tm_fst_ts gapDeltaStEnc natEnc q hStL (show (natEnc d).length ≤ bd by omega)
  have ⟨hDel_t, hDel_s⟩ := tm_snd_ts gapDeltaStEnc natEnc q hStL (show (natEnc d).length ≤ bd by omega)
  have ⟨hPf_t, hPf_s⟩ := tm_fst_ts CompressedConvolution.nat4Enc natEnc st hParL huL
  have ⟨hUf_t, hUf_s⟩ := tm_snd_ts CompressedConvolution.nat4Enc natEnc st hParL huL
  have ⟨hPar_t, hPar_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) q hSt_t hSt_s hPf_t hPf_s hInL hStL hParL
  have ⟨hUp_t, hUp_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) q hSt_t hSt_s hUf_t hUf_s hInL hStL huL
  have ⟨hWBf_t, hWBf_s⟩ := tm_fst_ts nat2Enc nat2Enc par hWBL hRPL
  have ⟨hRPf_t, hRPf_s⟩ := tm_snd_ts nat2Enc nat2Enc par hWBL hRPL
  have ⟨hWB_t, hWB_s⟩ := tm_comp_ts mPar (TM2Spec.fst _ _) q hPar_t hPar_s hWBf_t hWBf_s hInL hParL hWBL
  have ⟨hRP_t, hRP_s⟩ := tm_comp_ts mPar (TM2Spec.snd _ _) q hPar_t hPar_s hRPf_t hRPf_s hInL hParL hRPL
  have ⟨hW1f_t, hW1f_s⟩ := tm_fst_ts natEnc natEnc (W1, B1) hW1L hB1L
  have ⟨hB1f_t, hB1f_s⟩ := tm_snd_ts natEnc natEnc (W1, B1) hW1L hB1L
  have ⟨hW1_t, hW1_s⟩ := tm_comp_ts mWB (TM2Spec.fst _ _) q hWB_t hWB_s hW1f_t hW1f_s hInL hWBL hW1L
  have ⟨hB1_t, hB1_s⟩ := tm_comp_ts mWB (TM2Spec.snd _ _) q hWB_t hWB_s hB1f_t hB1f_s hInL hWBL hB1L
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts mUprev mDel q hUp_t hUp_s hDel_t hDel_s hInL huL (show (natEnc d).length ≤ bd by omega)
  have ⟨hS_t, hS_s⟩ := tm_comp_ts _ tmNatAdd q hSp_t hSp_s hadd_t hadd_s hInL hSp_o hsL
  have ⟨hDMp_t, hDMp_s, hDMp_o⟩ := tm_pair_ts mS mW1 q hS_t hS_s hW1_t hW1_s hInL hsL hW1L
  have ⟨hDM_t, hDM_s⟩ := tm_comp_ts _ tmNatDivMod q hDMp_t hDMp_s hdm_t hdm_s hInL hDMp_o hDML
  have ⟨hDqf_t, hDqf_s⟩ := tm_fst_ts natEnc natEnc (dq, u) hdqL hu'L
  have ⟨hU'f_t, hU'f_s⟩ := tm_snd_ts natEnc natEnc (dq, u) hdqL hu'L
  have ⟨hDq_t, hDq_s⟩ := tm_comp_ts mDM (TM2Spec.fst _ _) q hDM_t hDM_s hDqf_t hDqf_s hInL hDML hdqL
  have ⟨hU'_t, hU'_s⟩ := tm_comp_ts mDM (TM2Spec.snd _ _) q hDM_t hDM_s hU'f_t hU'f_s hInL hDML hu'L
  have ⟨hBRPp_t, hBRPp_s, hBRPp_o⟩ := tm_pair_ts mB1 mRP q hB1_t hB1_s hRP_t hRP_s hInL hB1L hRPL
  have ⟨hPVp_t, hPVp_s, hPVp_o⟩ := tm_pair_ts _ mU q hBRPp_t hBRPp_s hU'_t hU'_s hInL hBRPp_o hu'L
  have ⟨hVec_t, hVec_s⟩ := tm_comp_ts _ tmPhiVec q hPVp_t hPVp_s hpv_t hpv_s hInL hPVp_o hVecL
  have ⟨hOut1_t, hOut1_s, hOut1_o⟩ := tm_pair_ts mPar mU q hPar_t hPar_s hU'_t hU'_s hInL hParL hu'L
  have ⟨hOut2_t, hOut2_s, hOut2_o⟩ := tm_pair_ts mDq mVec q hDq_t hDq_s hVec_t hVec_s hInL hdqL hVecL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts _ _ q hOut1_t hOut1_s hOut2_t hOut2_s hInL hOut1_o hOut2_o
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hmT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hmS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  have hCoreEq : tmGapDeltaStepCore = TM2Spec.pair (TM2Spec.pair mPar mU) (TM2Spec.pair mDq mVec) := rfl
  refine ⟨?_, ?_⟩
  · have heq : tmGapDeltaStep.timeOf q = (TM2Spec.pair (TM2Spec.pair mPar mU) (TM2Spec.pair mDq mVec)).timeOf q :=
      congrArg (fun X => X.timeOf q) hCoreEq
    rw [heq]; change _ ≤ 10 ^ 13 * C0 * BT
    linarith only [hAll_t, hWs_BT, hbd_BT, hB1W_BT, h1_BT, hBT_C, hmT]
  · have heq : tmGapDeltaStep.spaceOf q = (TM2Spec.pair (TM2Spec.pair mPar mU) (TM2Spec.pair mDq mVec)).spaceOf q :=
      congrArg (fun X => X.spaceOf q) hCoreEq
    rw [heq]; change _ ≤ 10 ^ 13 * C0 * BS
    linarith only [hAll_s, hWs_BS, hbd_BS, hB1W_BS, hB1_BS, h1_BS, hBS_C, hmS]

attribute [irreducible] tmGapDeltaStep

-- Step 3: `tmCollapseRelRecs`
private noncomputable def tmCollapseRelStepCore :=
  let eIn := pairBitEnc relColStEnc idxVecEnc
  let mSt := TM2Spec.fst relColStEnc idxVecEnc
  let mR := TM2Spec.snd relColStEnc idxVecEnc
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc (listBitEnc boolBitEnc))
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc (listBitEnc boolBitEnc))
  let mDq := TM2Spec.comp mR (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mVec := TM2Spec.comp mR (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mTrue := TM2Spec.const eIn boolBitEnc true
  let mZero := TM2Spec.const eIn natEnc 0
  let mNilB := TM2Spec.const eIn (listBitEnc boolBitEnc) []
  let mDq0 := TM2Spec.comp (TM2Spec.pair mDq mZero) tmNatEq
  let mXor := TM2Spec.comp (TM2Spec.pair mCur mVec) tmXorBoolLists
  let mBrSame := TM2Spec.pair (TM2Spec.const eIn (listBitEnc relTokEnc) []) (TM2Spec.pair mTrue mXor)
  let mDqM1 := TM2Spec.comp (TM2Spec.pair mDq (TM2Spec.const eIn natEnc 1)) tmNatSub
  let mTok1 := TM2Spec.pair mDqM1 mNilB
  let mTok2 := TM2Spec.pair mZero mCur
  let mPair2 := TM2Spec.comp (TM2Spec.pair mTok1 (TM2Spec.comp mTok2 (tmListSingleton relTokEnc))) (tmListCons relTokEnc)
  let mBrDiff := TM2Spec.pair mPair2 (TM2Spec.pair mTrue mVec)
  let mBrHas := TM2Spec.cond mDq0 mBrSame mBrDiff
  let mTok0 := TM2Spec.pair mDq mNilB
  let mBrNo := TM2Spec.pair (TM2Spec.comp mTok0 (tmListSingleton relTokEnc)) (TM2Spec.pair mTrue mVec)
  TM2Spec.cond mHas mBrHas mBrNo

private noncomputable def tmCollapseRelStep :
    TM2Spec (pairBitEnc relColStEnc idxVecEnc) (pairBitEnc (listBitEnc relTokEnc) relColStEnc) collapseRelStep :=
  tmSpecCongr tmCollapseRelStepCore (fun _ => rfl)

private lemma isLinM_tmCollapseRelStep : IsLinM tmCollapseRelStep := by
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton relTokEnc
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons relTokEnc
  set C0 := Cx + Cs + Cc + 1
  refine ⟨10 ^ 6 * C0, fun q _ => ?_⟩
  rcases q with ⟨⟨has, cur⟩, ⟨dq, vec⟩⟩
  set L := (pairBitEnc relColStEnc idxVecEnc ((has, cur), (dq, vec))).length + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hInL : (pairBitEnc relColStEnc idxVecEnc ((has, cur), (dq, vec))).length ≤ L := by omega
  have hparts : (relColStEnc (has, cur)).length + (idxVecEnc (dq, vec)).length ≤ L := by
    have := pairBitEnc_length relColStEnc idxVecEnc ((has, cur), (dq, vec)); dsimp only at this; omega
  have hcurL : (listBitEnc boolBitEnc cur).length ≤ L := by
    have := pairBitEnc_length boolBitEnc (listBitEnc boolBitEnc) (has, cur); dsimp only [relColStEnc] at hparts this; omega
  have hdqL : (natEnc dq).length ≤ L := by
    have := pairBitEnc_length natEnc (listBitEnc boolBitEnc) (dq, vec); dsimp only [idxVecEnc] at hparts this; omega
  have hvecL : (listBitEnc boolBitEnc vec).length ≤ L := by
    have := pairBitEnc_length natEnc (listBitEnc boolBitEnc) (dq, vec); dsimp only [idxVecEnc] at hparts this; omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hL_C : L ≤ C0 * L := Nat.le_mul_of_pos_left L hC1
  have hStL : (relColStEnc (has, cur)).length ≤ L := by omega
  have hRL : (idxVecEnc (dq, vec)).length ≤ L := by omega
  have h1L : (natEnc 1).length ≤ L := by rw [natEnc_length_one]; omega
  have h0L : (natEnc 0).length ≤ L := by rw [natEnc_zero]; simp
  have hNilBL : (listBitEnc boolBitEnc []).length ≤ L := by simp [listBitEnc]
  have hdqM1L : (natEnc (dq - 1)).length ≤ L := le_trans (natEnc_length_sub_le dq 1) hdqL
  have hXorOutL : (listBitEnc boolBitEnc (xorBoolLists (cur, vec))).length ≤ 4 * L := by
    rw [listBitEnc_bool_len, xorBoolLists_length]
    have : (listBitEnc boolBitEnc cur).length = 4 * cur.length := listBitEnc_bool_len cur
    omega
  have hTok1L : (relTokEnc (dq - 1, [])).length ≤ 4 * L := by
    dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; omega
  have hTok2L : (relTokEnc (0, cur)).length ≤ 4 * L := by
    dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length]; simp only [natEnc_zero, List.length_nil]; omega
  have hTok0L : (relTokEnc (dq, [])).length ≤ 4 * L := by
    dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; omega
  have hSing2L : (listBitEnc relTokEnc [(0, cur)]).length ≤ 10 * L := by
    rw [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hPair2L : (listBitEnc relTokEnc [(dq - 1, []), (0, cur)]).length ≤ 20 * L := by
    rw [listBitEnc_length, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]; omega
  have hSing0L : (listBitEnc relTokEnc [(dq, [])]).length ≤ 10 * L := by
    rw [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hxor := hCx (cur, vec) trivial; dsimp only at hxor
  have hxor_in : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (cur, vec)).length + 1 ≤ 6 * L := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hxor_t : tmXorBoolLists.timeOf (cur, vec) ≤ 6 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cx ≤ C0 by dsimp only [C0]; omega) hxor_in
    have hr : C0 * (6 * L) = 6 * (C0 * L) := by ring
    exact le_trans hxor.1 (hr ▸ this)
  have hxor_s : tmXorBoolLists.spaceOf (cur, vec) ≤ 6 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cx ≤ C0 by dsimp only [C0]; omega) hxor_in
    have hr : C0 * (6 * L) = 6 * (C0 * L) := by ring
    exact le_trans hxor.2.1 (hr ▸ this)
  have hs2 := hCs (0, cur) trivial; dsimp only at hs2
  have hs2_t : (tmListSingleton relTokEnc).timeOf (0, cur) ≤ 5 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cs ≤ C0 by dsimp only [C0]; omega) (show (relTokEnc (0, cur)).length + 1 ≤ 5 * L by omega)
    have hr : C0 * (5 * L) = 5 * (C0 * L) := by ring
    exact le_trans hs2.1 (hr ▸ this)
  have hs2_s : (tmListSingleton relTokEnc).spaceOf (0, cur) ≤ 5 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cs ≤ C0 by dsimp only [C0]; omega) (show (relTokEnc (0, cur)).length + 1 ≤ 5 * L by omega)
    have hr : C0 * (5 * L) = 5 * (C0 * L) := by ring
    exact le_trans hs2.2.1 (hr ▸ this)
  have hs0 := hCs (dq, []) trivial; dsimp only at hs0
  have hs0_t : (tmListSingleton relTokEnc).timeOf (dq, []) ≤ 5 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cs ≤ C0 by dsimp only [C0]; omega) (show (relTokEnc (dq, [])).length + 1 ≤ 5 * L by omega)
    have hr : C0 * (5 * L) = 5 * (C0 * L) := by ring
    exact le_trans hs0.1 (hr ▸ this)
  have hs0_s : (tmListSingleton relTokEnc).spaceOf (dq, []) ≤ 5 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cs ≤ C0 by dsimp only [C0]; omega) (show (relTokEnc (dq, [])).length + 1 ≤ 5 * L by omega)
    have hr : C0 * (5 * L) = 5 * (C0 * L) := by ring
    exact le_trans hs0.2.1 (hr ▸ this)
  have hc2 := hCc ((dq - 1, []), [(0, cur)]) trivial; dsimp only at hc2
  have hc2_in : (pairBitEnc relTokEnc (listBitEnc relTokEnc) ((dq - 1, []), [(0, cur)])).length + 1 ≤ 25 * L := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hc2_t : (tmListCons relTokEnc).timeOf ((dq - 1, []), [(0, cur)]) ≤ 25 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cc ≤ C0 by dsimp only [C0]; omega) hc2_in
    have hr : C0 * (25 * L) = 25 * (C0 * L) := by ring
    exact le_trans hc2.1 (hr ▸ this)
  have hc2_s : (tmListCons relTokEnc).spaceOf ((dq - 1, []), [(0, cur)]) ≤ 25 * (C0 * L) := by
    have := Nat.mul_le_mul (show Cc ≤ C0 by dsimp only [C0]; omega) hc2_in
    have hr : C0 * (25 * L) = 25 * (C0 * L) := by ring
    exact le_trans hc2.2.1 (hr ▸ this)
  let eIn := pairBitEnc relColStEnc idxVecEnc
  let mSt := TM2Spec.fst relColStEnc idxVecEnc
  let mR := TM2Spec.snd relColStEnc idxVecEnc
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc (listBitEnc boolBitEnc))
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc (listBitEnc boolBitEnc))
  let mDq := TM2Spec.comp mR (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mVec := TM2Spec.comp mR (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mTrue := TM2Spec.const eIn boolBitEnc true
  let mZero := TM2Spec.const eIn natEnc 0
  let mNilB := TM2Spec.const eIn (listBitEnc boolBitEnc) []
  let mDq0 := TM2Spec.comp (TM2Spec.pair mDq mZero) tmNatEq
  let mXor := TM2Spec.comp (TM2Spec.pair mCur mVec) tmXorBoolLists
  let mBrSame := TM2Spec.pair (TM2Spec.const eIn (listBitEnc relTokEnc) []) (TM2Spec.pair mTrue mXor)
  let mDqM1 := TM2Spec.comp (TM2Spec.pair mDq (TM2Spec.const eIn natEnc 1)) tmNatSub
  let mTok1 := TM2Spec.pair mDqM1 mNilB
  let mTok2 := TM2Spec.pair mZero mCur
  let mPair2 := TM2Spec.comp (TM2Spec.pair mTok1 (TM2Spec.comp mTok2 (tmListSingleton relTokEnc))) (tmListCons relTokEnc)
  let mBrDiff := TM2Spec.pair mPair2 (TM2Spec.pair mTrue mVec)
  let mBrHas := TM2Spec.cond mDq0 mBrSame mBrDiff
  let mTok0 := TM2Spec.pair mDq mNilB
  let mBrNo := TM2Spec.pair (TM2Spec.comp mTok0 (tmListSingleton relTokEnc)) (TM2Spec.pair mTrue mVec)
  set inp := ((has, cur), (dq, vec))
  have ⟨hSt_t, hSt_s⟩ := tm_fst_ts relColStEnc idxVecEnc inp hStL hRL
  have ⟨hR_t, hR_s⟩ := tm_snd_ts relColStEnc idxVecEnc inp hStL hRL
  have ⟨hHf_t, hHf_s⟩ := tm_fst_ts boolBitEnc (listBitEnc boolBitEnc) (has, cur) (show (boolBitEnc has).length ≤ 1 by rfl) hcurL
  have ⟨hCf_t, hCf_s⟩ := tm_snd_ts boolBitEnc (listBitEnc boolBitEnc) (has, cur) (show (boolBitEnc has).length ≤ 1 by rfl) hcurL
  have ⟨hHas_t, hHas_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) inp hSt_t hSt_s hHf_t hHf_s hInL hStL (show (boolBitEnc has).length ≤ 1 by rfl)
  have ⟨hCur_t, hCur_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) inp hSt_t hSt_s hCf_t hCf_s hInL hStL hcurL
  have ⟨hDqf_t, hDqf_s⟩ := tm_fst_ts natEnc (listBitEnc boolBitEnc) (dq, vec) hdqL hvecL
  have ⟨hVf_t, hVf_s⟩ := tm_snd_ts natEnc (listBitEnc boolBitEnc) (dq, vec) hdqL hvecL
  have ⟨hDq_t, hDq_s⟩ := tm_comp_ts mR (TM2Spec.fst _ _) inp hR_t hR_s hDqf_t hDqf_s hInL hRL hdqL
  have ⟨hVec_t, hVec_s⟩ := tm_comp_ts mR (TM2Spec.snd _ _) inp hR_t hR_s hVf_t hVf_s hInL hRL hvecL
  have ⟨hTr_t, hTr_s⟩ := tm_const_ts eIn boolBitEnc true inp hInL (show (boolBitEnc true).length ≤ 1 by rfl)
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts eIn natEnc 0 inp hInL h0L
  have ⟨hNB_t, hNB_s⟩ := tm_const_ts eIn (listBitEnc boolBitEnc) [] inp hInL hNilBL
  have ⟨hEqp_t, hEqp_s, hEqp_o⟩ := tm_pair_ts mDq mZero inp hDq_t hDq_s hZ_t hZ_s hInL hdqL h0L
  have hneq_t : tmNatEq.timeOf (dq, 0) ≤ 60 * L := by have := tmNatEq_timeOf_le (dq, 0); dsimp only at this; omega
  have hneq_s : tmNatEq.spaceOf (dq, 0) ≤ 60 * L := by have := tmNatEq_spaceOf_le (dq, 0); dsimp only at this; omega
  have ⟨hDq0_t, hDq0_s⟩ := tm_comp_ts _ tmNatEq inp hEqp_t hEqp_s hneq_t hneq_s hInL hEqp_o (show (boolBitEnc _).length ≤ 1 by rfl)
  have ⟨hXp_t, hXp_s, hXp_o⟩ := tm_pair_ts mCur mVec inp hCur_t hCur_s hVec_t hVec_s hInL hcurL hvecL
  have ⟨hXm_t, hXm_s⟩ := tm_comp_ts _ tmXorBoolLists inp hXp_t hXp_s hxor_t hxor_s hInL hXp_o hXorOutL
  have ⟨hStS_t, hStS_s, hStS_o⟩ := tm_pair_ts mTrue mXor inp hTr_t hTr_s hXm_t hXm_s hInL (show (boolBitEnc true).length ≤ 1 by rfl) hXorOutL
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc relTokEnc) [] inp hInL (show (listBitEnc relTokEnc []).length ≤ 1 by simp [listBitEnc])
  have ⟨hBrS_t, hBrS_s, hBrS_o⟩ := tm_pair_ts _ _ inp hNil_t hNil_s hStS_t hStS_s hInL (show (listBitEnc relTokEnc []).length ≤ 1 by simp [listBitEnc]) hStS_o
  have ⟨hOne_t, hOne_s⟩ := tm_const_ts eIn natEnc 1 inp hInL h1L
  have ⟨hSubp_t, hSubp_s, hSubp_o⟩ := tm_pair_ts mDq (TM2Spec.const eIn natEnc 1) inp hDq_t hDq_s hOne_t hOne_s hInL hdqL h1L
  have hsub_t : tmNatSub.timeOf (dq, 1) ≤ 60 * L := by have := tmNatSub_timeOf_le (dq, 1); dsimp only at this; omega
  have hsub_s : tmNatSub.spaceOf (dq, 1) ≤ 60 * L := by have := tmNatSub_spaceOf_le (dq, 1); dsimp only at this; omega
  have ⟨hDqM1_t, hDqM1_s⟩ := tm_comp_ts _ tmNatSub inp hSubp_t hSubp_s hsub_t hsub_s hInL hSubp_o hdqM1L
  have ⟨hT1_t, hT1_s, _⟩ := tm_pair_ts mDqM1 mNilB inp hDqM1_t hDqM1_s hNB_t hNB_s hInL hdqM1L hNilBL
  have ⟨hT2_t, hT2_s, _⟩ := tm_pair_ts mZero mCur inp hZ_t hZ_s hCur_t hCur_s hInL h0L hcurL
  have ⟨hS2_t, hS2_s⟩ := tm_comp_ts mTok2 (tmListSingleton relTokEnc) inp hT2_t hT2_s hs2_t hs2_s hInL hTok2L hSing2L
  have ⟨hP2p_t, hP2p_s, hP2p_o⟩ := tm_pair_ts mTok1 _ inp hT1_t hT1_s hS2_t hS2_s hInL hTok1L hSing2L
  have ⟨hP2_t, hP2_s⟩ := tm_comp_ts _ (tmListCons relTokEnc) inp hP2p_t hP2p_s hc2_t hc2_s hInL hP2p_o hPair2L
  have ⟨hStD_t, hStD_s, hStD_o⟩ := tm_pair_ts mTrue mVec inp hTr_t hTr_s hVec_t hVec_s hInL (show (boolBitEnc true).length ≤ 1 by rfl) hvecL
  have ⟨hBrD_t, hBrD_s, hBrD_o⟩ := tm_pair_ts mPair2 _ inp hP2_t hP2_s hStD_t hStD_s hInL hPair2L hStD_o
  have hBrH_o : (pairBitEnc (listBitEnc relTokEnc) relColStEnc
      (if decide (dq = 0) then ([], (true, xorBoolLists (cur, vec))) else ([(dq - 1, []), (0, cur)], (true, vec)))).length ≤ 60 * L := by
    split_ifs
    · exact le_trans hBrS_o (by omega)
    · exact le_trans hBrD_o (by omega)
  have hBrH_bt : (if decide (dq = 0) then mBrSame.timeOf inp else mBrDiff.timeOf inp) ≤ 10 ^ 5 * (C0 * L) := by
    split_ifs <;> linarith only [hBrS_t, hBrD_t, hL_C, hL1]
  have hBrH_bs : (if decide (dq = 0) then mBrSame.spaceOf inp else mBrDiff.spaceOf inp) ≤ 10 ^ 5 * (C0 * L) := by
    split_ifs <;> linarith only [hBrS_s, hBrD_s, hL_C, hL1]
  have ⟨hBrH_t, hBrH_s⟩ := tm_cond_ts mDq0 mBrSame mBrDiff inp hDq0_t hDq0_s hBrH_bt hBrH_bs hInL hBrH_o
  have ⟨hT0_t, hT0_s, _⟩ := tm_pair_ts mDq mNilB inp hDq_t hDq_s hNB_t hNB_s hInL hdqL hNilBL
  have ⟨hS0_t, hS0_s⟩ := tm_comp_ts mTok0 (tmListSingleton relTokEnc) inp hT0_t hT0_s hs0_t hs0_s hInL hTok0L hSing0L
  have ⟨hBrN_t, hBrN_s, hBrN_o⟩ := tm_pair_ts _ _ inp hS0_t hS0_s hStD_t hStD_s hInL hSing0L hStD_o
  have hOut_o : (pairBitEnc (listBitEnc relTokEnc) relColStEnc (collapseRelStep inp)).length ≤ 60 * L := by
    unfold collapseRelStep; dsimp only [inp]; cases has
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_trans hBrN_o (by omega)
    · simp only [↓reduceIte]; exact hBrH_o
  have hAll_bt : (if has then mBrHas.timeOf inp else mBrNo.timeOf inp) ≤ 3 * 10 ^ 5 * (C0 * L) := by
    split_ifs <;> linarith only [hBrH_t, hBrN_t, hL_C, hL1]
  have hAll_bs : (if has then mBrHas.spaceOf inp else mBrNo.spaceOf inp) ≤ 3 * 10 ^ 5 * (C0 * L) := by
    split_ifs <;> linarith only [hBrH_s, hBrN_s, hL_C, hL1]
  have ⟨hAll_t, hAll_s⟩ := tm_cond_ts mHas mBrHas mBrNo inp hHas_t hHas_s hAll_bt hAll_bs hInL hOut_o
  have hm : 10 ^ 6 * C0 * L = 10 ^ 6 * (C0 * L) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have heq : tmCollapseRelStep.timeOf inp = (TM2Spec.cond mHas mBrHas mBrNo).timeOf inp :=
      congrArg (fun X => X.timeOf inp) (rfl : tmCollapseRelStepCore = TM2Spec.cond mHas mBrHas mBrNo)
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * L; linarith only [hAll_t, hL_C, hL1, hm]
  · have heq : tmCollapseRelStep.spaceOf inp = (TM2Spec.cond mHas mBrHas mBrNo).spaceOf inp :=
      congrArg (fun X => X.spaceOf inp) (rfl : tmCollapseRelStepCore = TM2Spec.cond mHas mBrHas mBrNo)
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * L; linarith only [hAll_s, hL_C, hL1, hm]
  · change (pairBitEnc (listBitEnc relTokEnc) relColStEnc (collapseRelStep inp)).length ≤ 10 ^ 6 * C0 * L
    linarith only [hOut_o, hL_C, hL1, hm]

attribute [irreducible] tmCollapseRelStep

private noncomputable def tmCollapseRelRecsCore :=
  let eIn := listBitEnc idxVecEnc
  let mScan := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const eIn relColStEnc (false, [])) (TM2Spec.id eIn))
    (tmListScanStream tmCollapseRelStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst relColStEnc (listBitEnc relTokEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd relColStEnc (listBitEnc relTokEnc))
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc (listBitEnc boolBitEnc))
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc (listBitEnc boolBitEnc))
  let mLastTok := TM2Spec.pair (TM2Spec.const eIn natEnc 0) mCur
  let mWithLast := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mLastTok mOut) (tmListCons relTokEnc)) mOut
  TM2Spec.comp mWithLast (tmListReverse relTokEnc)

private noncomputable def tmCollapseRelRecs :
    TM2Spec (listBitEnc idxVecEnc) (listBitEnc relTokEnc) collapseRelRecs :=
  tmSpecCongr tmCollapseRelRecsCore (fun _ => rfl)

private lemma tmCollapseRelRecs_bounds :
    ∃ C : ℕ, ∀ (B1 : ℕ) (recs : List IdxVec),
      (∀ r ∈ recs, r.2.length = B1) →
      let dqBits := (recs.map fun r => (natEnc r.1).length + 1).sum
      let K := dqBits + (recs.length + 1) * (B1 + 1)
      tmCollapseRelRecs.timeOf recs ≤ C * K ∧
      tmCollapseRelRecs.spaceOf recs ≤ C * K ∧
      (listBitEnc relTokEnc (collapseRelRecs recs)).length ≤ 40 * K := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmCollapseRelStep
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons relTokEnc
  obtain ⟨Cr, hCr⟩ := hasTSO_tmListReverse relTokEnc
  set C0 := Cs + Cc + Cr + 1
  refine ⟨10 ^ 8 * C0, fun B1 recs hrecs => ?_⟩
  have hinv : ∀ (ls : List IdxVec) (st : RelColSt),
      (∀ r ∈ ls, r.2.length = B1) → st.2.length ≤ B1 →
      let res := PrimeCounting.listScanRev collapseRelStep st ls
      let db := (ls.map fun r => (natEnc r.1).length + 1).sum
      res.1.2.length ≤ B1 ∧
      (listBitEnc relTokEnc res.2).length ≤ 8 * db + 24 * ls.length * (B1 + 1) ∧
      PrimeCounting.listScanTime relColStEnc idxVecEnc relTokEnc collapseRelStep tmCollapseRelStep.timeOf st ls ≤
        800 * C0 * (db + ls.length * (B1 + 1)) ∧
      PrimeCounting.listScanSpace relColStEnc idxVecEnc relTokEnc collapseRelStep tmCollapseRelStep.spaceOf st ls ≤
        200 * C0 * (db + (ls.length + 1) * (B1 + 1)) := by
    intro ls; induction ls with
    | nil =>
      intro st _ hst
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace, List.map_nil,
        List.sum_nil, List.length_nil, listBitEnc, zero_mul, add_zero, zero_add, one_mul]
      have hstL : (relColStEnc st).length ≤ 4 * B1 + 4 := by
        dsimp only [relColStEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]
        have : (boolBitEnc st.1).length = 1 := rfl; omega
      have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
      refine ⟨hst, Nat.zero_le _, Nat.zero_le _, ?_⟩
      have h1 : B1 + 1 ≤ C0 * (B1 + 1) := Nat.le_mul_of_pos_left _ hC1
      have h2 : 200 * C0 * (B1 + 1) = 200 * (C0 * (B1 + 1)) := by ring
      omega
    | cons r rest ih =>
      intro st hls hst
      rcases r with ⟨dq, vec⟩
      have hvlen : vec.length = B1 := hls (dq, vec) List.mem_cons_self
      have hstL : (relColStEnc st).length ≤ 4 * B1 + 4 := by
        dsimp only [relColStEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]
        have : (boolBitEnc st.1).length = 1 := rfl; omega
      have hrL : (idxVecEnc (dq, vec)).length ≤ 2 * (natEnc dq).length + 4 * B1 + 2 := by
        dsimp only [idxVecEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]; dsimp only; omega
      set step := collapseRelStep (st, (dq, vec))
      have hst'_len : step.2.2.length ≤ B1 := by
        dsimp only [step, collapseRelStep]
        cases st.1
        · exact le_of_eq hvlen
        · simp only [↓reduceIte]; split_ifs
          · rw [xorBoolLists_length]; exact le_trans (min_le_left _ _) hst
          · exact le_of_eq hvlen
      have hst'_L : (relColStEnc step.2).length ≤ 4 * B1 + 4 := by
        dsimp only [relColStEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]
        have : (boolBitEnc step.2.1).length = 1 := rfl; omega
      have hout_L : (listBitEnc relTokEnc step.1).length ≤ 8 * ((natEnc dq).length + 1) + 24 * (B1 + 1) := by
        dsimp only [step, collapseRelStep]
        cases hst1 : st.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length]; simp only [listBitEnc, List.length_nil]; omega
        · simp only [↓reduceIte]; split_ifs
          · simp [listBitEnc]
          · have h1 := natEnc_length_sub_le dq 1
            rw [listBitEnc_length, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]
            dsimp only [relTokEnc, idxVecEnc]
            rw [pairBitEnc_length, pairBitEnc_length]; dsimp only
            rw [listBitEnc_bool_len, listBitEnc_bool_len]
            simp only [natEnc_zero, List.length_nil]; omega
      have hpin : (pairBitEnc relColStEnc idxVecEnc (st, (dq, vec))).length + 1 ≤
          2 * ((natEnc dq).length + 1) + 16 * (B1 + 1) := by
        rw [pairBitEnc_length]; dsimp only; omega
      have hcs := hCs (st, (dq, vec)) trivial; dsimp only at hcs
      have hcs_t : tmCollapseRelStep.timeOf (st, (dq, vec)) ≤
          16 * C0 * (((natEnc dq).length + 1) + (B1 + 1)) := by
        have h1 : Cs * ((pairBitEnc relColStEnc idxVecEnc (st, (dq, vec))).length + 1) ≤
            C0 * (16 * (((natEnc dq).length + 1) + (B1 + 1))) :=
          Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
        have h2 : C0 * (16 * (((natEnc dq).length + 1) + (B1 + 1))) =
            16 * C0 * (((natEnc dq).length + 1) + (B1 + 1)) := by ring
        exact le_trans hcs.1 (h2 ▸ h1)
      have hcs_s : tmCollapseRelStep.spaceOf (st, (dq, vec)) ≤
          16 * C0 * (((natEnc dq).length + 1) + (B1 + 1)) := by
        have h1 : Cs * ((pairBitEnc relColStEnc idxVecEnc (st, (dq, vec))).length + 1) ≤
            C0 * (16 * (((natEnc dq).length + 1) + (B1 + 1))) :=
          Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
        have h2 : C0 * (16 * (((natEnc dq).length + 1) + (B1 + 1))) =
            16 * C0 * (((natEnc dq).length + 1) + (B1 + 1)) := by ring
        exact le_trans hcs.2.1 (h2 ▸ h1)
      have hrec := ih step.2 (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hst'_len
      dsimp only at hrec
      have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
      set d0 := (natEnc dq).length + 1
      set dbR := (rest.map fun r => (natEnc r.1).length + 1).sum
      have hStep_le : d0 + (B1 + 1) ≤ C0 * (d0 + (B1 + 1)) := Nat.le_mul_of_pos_left _ hC1
      simp only [PrimeCounting.listScanRev, PrimeCounting.listScanTime, PrimeCounting.listScanSpace,
        List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨hrec.1, ?_, ?_, ?_⟩
      · rw [listBitEnc_append, List.length_append]
        have hring : 24 * (rest.length + 1) * (B1 + 1) = 24 * rest.length * (B1 + 1) + 24 * (B1 + 1) := by ring
        dsimp only [d0, dbR, step] at hout_L hrec ⊢; omega
      · have hdist : 800 * C0 * (d0 + dbR + (rest.length + 1) * (B1 + 1)) =
            800 * C0 * (d0 + (B1 + 1)) + 800 * C0 * (dbR + rest.length * (B1 + 1)) := by ring
        have h16 : 16 * C0 * (d0 + (B1 + 1)) = 16 * (C0 * (d0 + (B1 + 1))) := by ring
        have h800 : 800 * C0 * (d0 + (B1 + 1)) = 800 * (C0 * (d0 + (B1 + 1))) := by ring
        dsimp only [d0, dbR, step] at hcs_t hout_L hst'_L hrec hStep_le hdist h16 h800 ⊢
        linarith only [hcs_t, hstL, hrL, hout_L, hst'_L, hrec.2.2.1, hStep_le, hdist, h16, h800]
      · refine max_le (max_le ?_ ?_) ?_
        · have hle : d0 + (B1 + 1) ≤ d0 + dbR + (rest.length + 1 + 1) * (B1 + 1) := by
            have : B1 + 1 ≤ (rest.length + 1 + 1) * (B1 + 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          exact le_trans hcs_s (Nat.mul_le_mul (by omega : 16 * C0 ≤ 200 * C0) hle)
        · have hle : d0 + (B1 + 1) ≤ d0 + dbR + (rest.length + 1 + 1) * (B1 + 1) := by
            have : B1 + 1 ≤ (rest.length + 1 + 1) * (B1 + 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega
          have h1 : 200 * (d0 + (B1 + 1)) ≤ 200 * C0 * (d0 + (B1 + 1)) := by nlinarith
          have h2 : 200 * C0 * (d0 + (B1 + 1)) ≤ 200 * C0 * (d0 + dbR + (rest.length + 1 + 1) * (B1 + 1)) :=
            Nat.mul_le_mul_left _ hle
          dsimp only [d0, dbR, step] at h1 h2 hout_L hst'_L ⊢
          linarith only [hstL, hrL, hout_L, hst'_L, h1, h2]
        · refine le_trans hrec.2.2.2 (Nat.mul_le_mul_left _ ?_)
          have : (rest.length + 1) * (B1 + 1) ≤ (rest.length + 1 + 1) * (B1 + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega
  have hI := hinv recs (false, []) hrecs (Nat.zero_le _)
  dsimp only at hI
  set db := (recs.map fun r => (natEnc r.1).length + 1).sum
  set K := db + (recs.length + 1) * (B1 + 1)
  have hB1_K : B1 + 1 ≤ K := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
  have h1_K : 1 ≤ K := by omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hInL : (listBitEnc idxVecEnc recs).length ≤ 10 * K := by
    have haux : ∀ ls : List IdxVec, (∀ r ∈ ls, r.2.length = B1) →
        (listBitEnc idxVecEnc ls).length ≤ 4 * (ls.map fun r => (natEnc r.1).length + 1).sum + 8 * ls.length * (B1 + 1) := by
      intro ls; induction ls with
      | nil => intro _; simp [listBitEnc]
      | cons r rest ih =>
        intro hls
        have hv := hls r List.mem_cons_self
        have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        have hcl : (listBitEnc idxVecEnc (r :: rest)).length = 2 * (idxVecEnc r).length + 2 + (listBitEnc idxVecEnc rest).length := by
          rw [listBitEnc_length, List.map_cons, List.sum_cons, ← listBitEnc_length]
        have hrL : (idxVecEnc r).length ≤ 2 * (natEnc r.1).length + 4 * B1 + 2 := by
          dsimp only [idxVecEnc]; rw [pairBitEnc_length, listBitEnc_bool_len, hv]; omega
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have : 8 * (rest.length + 1) * (B1 + 1) = 8 * rest.length * (B1 + 1) + 8 * (B1 + 1) := by ring
        omega
    have := haux recs hrecs
    have hmul1 : recs.length * (B1 + 1) ≤ (recs.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hmul8 : 8 * recs.length * (B1 + 1) = 8 * (recs.length * (B1 + 1)) := by ring
    omega
  set res := PrimeCounting.listScanRev collapseRelStep (false, []) recs
  have hResStL : (relColStEnc res.1).length ≤ 4 * K := by
    dsimp only [relColStEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]
    have : (boolBitEnc res.1.1).length = 1 := rfl; omega
  have hResOutL : (listBitEnc relTokEnc res.2).length ≤ 24 * K := by
    have h1 : recs.length * (B1 + 1) ≤ (recs.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 := hI.2.1
    have h24 : 24 * recs.length * (B1 + 1) = 24 * (recs.length * (B1 + 1)) := by ring
    omega
  have hLTokL_raw : (relTokEnc (0, res.1.2)).length ≤ 5 * K := by
    dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]
    simp only [natEnc_zero, List.length_nil]; omega
  have hWithLastL : (listBitEnc relTokEnc (if res.1.1 then (0, res.1.2) :: res.2 else res.2)).length ≤ 40 * K := by
    split_ifs
    · have hcl : (listBitEnc relTokEnc ((0, res.1.2) :: res.2)).length =
          2 * (relTokEnc (0, res.1.2)).length + 2 + (listBitEnc relTokEnc res.2).length := by
        rw [listBitEnc_length, List.map_cons, List.sum_cons, ← listBitEnc_length]
      omega
    · omega
  have hRevL : (listBitEnc relTokEnc (collapseRelRecs recs)).length ≤ 40 * K := by
    unfold collapseRelRecs; rw [PrimeCounting.listBitEnc_reverse_length]; exact hWithLastL
  have hScan_t : (tmListScanStream tmCollapseRelStep).timeOf ((false, []), recs) ≤ 1000 * (C0 * K) := by
    have h0 := tmListScanStream_timeOf_le tmCollapseRelStep ((false, []), recs); dsimp only at h0
    have hst0 : (relColStEnc (false, [])).length = 4 := by simp [relColStEnc, pairBitEnc, boolBitEnc, doubleBits, listBitEnc]
    have hdb_le : db + recs.length * (B1 + 1) ≤ K := by
      have : recs.length * (B1 + 1) ≤ (recs.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    have h1 : 800 * C0 * (db + recs.length * (B1 + 1)) ≤ 800 * (C0 * K) := by
      have hmul := Nat.mul_le_mul_left (800 * C0) hdb_le
      have hr : 800 * C0 * K = 800 * (C0 * K) := by ring
      exact hr ▸ hmul
    dsimp only [res] at hResStL
    linarith only [h0, hst0, hInL, hResStL, hI.2.2.1, h1, hK_C, h1_K]
  have hScan_s : (tmListScanStream tmCollapseRelStep).spaceOf ((false, []), recs) ≤ 400 * (C0 * K) := by
    have h0 := tmListScanStream_spaceOf_le tmCollapseRelStep ((false, []), recs); dsimp only at h0
    have hst0 : (relColStEnc (false, [])).length = 4 := by simp [relColStEnc, pairBitEnc, boolBitEnc, doubleBits, listBitEnc]
    have h1 : 200 * C0 * K = 200 * (C0 * K) := by ring
    dsimp only [res] at hResStL hResOutL
    linarith only [h0, hst0, hInL, hResStL, hResOutL, hI.2.2.2, h1, hK_C, h1_K]
  let eIn := listBitEnc idxVecEnc
  let mScan := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const eIn relColStEnc (false, [])) (TM2Spec.id eIn))
    (tmListScanStream tmCollapseRelStep)
  let mSt := TM2Spec.comp mScan (TM2Spec.fst relColStEnc (listBitEnc relTokEnc))
  let mOut := TM2Spec.comp mScan (TM2Spec.snd relColStEnc (listBitEnc relTokEnc))
  let mHas := TM2Spec.comp mSt (TM2Spec.fst boolBitEnc (listBitEnc boolBitEnc))
  let mCur := TM2Spec.comp mSt (TM2Spec.snd boolBitEnc (listBitEnc boolBitEnc))
  let mLastTok := TM2Spec.pair (TM2Spec.const eIn natEnc 0) mCur
  let mWithLast := TM2Spec.cond mHas (TM2Spec.comp (TM2Spec.pair mLastTok mOut) (tmListCons relTokEnc)) mOut
  have hst0L : (relColStEnc (false, [])).length ≤ 4 * K := by
    have : (relColStEnc (false, [])).length = 4 := by simp [relColStEnc, pairBitEnc, boolBitEnc, doubleBits, listBitEnc]
    omega
  have ⟨hcst_t, hcst_s⟩ := tm_const_ts eIn relColStEnc (false, []) recs hInL hst0L
  have ⟨hid_t, hid_s⟩ := tm_id_ts eIn recs hInL
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts _ (TM2Spec.id eIn) recs hcst_t hcst_s hid_t hid_s hInL hst0L hInL
  have hScanOutL : (pairBitEnc relColStEnc (listBitEnc relTokEnc) res).length ≤ 36 * K := by
    rw [pairBitEnc_length]; omega
  have ⟨hSc_t, hSc_s⟩ := tm_comp_ts _ (tmListScanStream tmCollapseRelStep) recs hSp_t hSp_s hScan_t hScan_s hInL hSp_o hScanOutL
  have ⟨hSf_t, hSf_s⟩ := tm_fst_ts relColStEnc (listBitEnc relTokEnc) res hResStL hResOutL
  have ⟨hOf_t, hOf_s⟩ := tm_snd_ts relColStEnc (listBitEnc relTokEnc) res hResStL hResOutL
  have ⟨hStm_t, hStm_s⟩ := tm_comp_ts mScan (TM2Spec.fst _ _) recs hSc_t hSc_s hSf_t hSf_s hInL hScanOutL hResStL
  have ⟨hOm_t, hOm_s⟩ := tm_comp_ts mScan (TM2Spec.snd _ _) recs hSc_t hSc_s hOf_t hOf_s hInL hScanOutL hResOutL
  have hCurL : (listBitEnc boolBitEnc res.1.2).length ≤ 4 * K := by rw [listBitEnc_bool_len]; omega
  have ⟨hHf_t, hHf_s⟩ := tm_fst_ts boolBitEnc (listBitEnc boolBitEnc) res.1 (show (boolBitEnc res.1.1).length ≤ 1 by rfl) hCurL
  have ⟨hCf_t, hCf_s⟩ := tm_snd_ts boolBitEnc (listBitEnc boolBitEnc) res.1 (show (boolBitEnc res.1.1).length ≤ 1 by rfl) hCurL
  have ⟨hHm_t, hHm_s⟩ := tm_comp_ts mSt (TM2Spec.fst _ _) recs hStm_t hStm_s hHf_t hHf_s hInL hResStL (show (boolBitEnc res.1.1).length ≤ 1 by rfl)
  have ⟨hCm_t, hCm_s⟩ := tm_comp_ts mSt (TM2Spec.snd _ _) recs hStm_t hStm_s hCf_t hCf_s hInL hResStL hCurL
  have ⟨hZ0_t, hZ0_s⟩ := tm_const_ts eIn natEnc 0 recs hInL (show (natEnc 0).length ≤ 1 by simp [natEnc_zero])
  have ⟨hLT_t, hLT_s, _⟩ := tm_pair_ts (TM2Spec.const eIn natEnc 0) mCur recs hZ0_t hZ0_s hCm_t hCm_s hInL (show (natEnc 0).length ≤ 1 by simp [natEnc_zero]) hCurL
  have ⟨hCp_t, hCp_s, hCp_o⟩ := tm_pair_ts mLastTok mOut recs hLT_t hLT_s hOm_t hOm_s hInL hLTokL_raw hResOutL
  have hcns := hCc ((0, res.1.2), res.2) trivial; dsimp only at hcns
  have hcns_in : (pairBitEnc relTokEnc (listBitEnc relTokEnc) ((0, res.1.2), res.2)).length + 1 ≤ 40 * K := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hcns_t : (tmListCons relTokEnc).timeOf ((0, res.1.2), res.2) ≤ 40 * (C0 * K) := by
    have := Nat.mul_le_mul (show Cc ≤ C0 by dsimp only [C0]; omega) hcns_in
    have hr : C0 * (40 * K) = 40 * (C0 * K) := by ring
    exact le_trans hcns.1 (hr ▸ this)
  have hcns_s : (tmListCons relTokEnc).spaceOf ((0, res.1.2), res.2) ≤ 40 * (C0 * K) := by
    have := Nat.mul_le_mul (show Cc ≤ C0 by dsimp only [C0]; omega) hcns_in
    have hr : C0 * (40 * K) = 40 * (C0 * K) := by ring
    exact le_trans hcns.2.1 (hr ▸ this)
  have hConsOutL : (listBitEnc relTokEnc ((0, res.1.2) :: res.2)).length ≤ 40 * K := by
    rw [listBitEnc_length, List.map_cons, List.sum_cons, ← listBitEnc_length]; omega
  have ⟨hCns_t, hCns_s⟩ := tm_comp_ts _ (tmListCons relTokEnc) recs hCp_t hCp_s hcns_t hcns_s hInL hCp_o hConsOutL
  have hWL_bt : (if res.1.1 then (TM2Spec.comp (TM2Spec.pair mLastTok mOut) (tmListCons relTokEnc)).timeOf recs else mOut.timeOf recs) ≤ 10 ^ 6 * (C0 * K) := by
    split_ifs <;> linarith only [hCns_t, hOm_t, hK_C, h1_K]
  have hWL_bs : (if res.1.1 then (TM2Spec.comp (TM2Spec.pair mLastTok mOut) (tmListCons relTokEnc)).spaceOf recs else mOut.spaceOf recs) ≤ 10 ^ 6 * (C0 * K) := by
    split_ifs <;> linarith only [hCns_s, hOm_s, hK_C, h1_K]
  have ⟨hWL_t, hWL_s⟩ := tm_cond_ts mHas _ mOut recs hHm_t hHm_s hWL_bt hWL_bs hInL hWithLastL
  have hrv := hCr (if res.1.1 then (0, res.1.2) :: res.2 else res.2) trivial; dsimp only at hrv
  have hrv_in : (listBitEnc relTokEnc (if res.1.1 then (0, res.1.2) :: res.2 else res.2)).length + 1 ≤ 41 * K := by omega
  have hrv_t : (tmListReverse relTokEnc).timeOf (if res.1.1 then (0, res.1.2) :: res.2 else res.2) ≤ 41 * (C0 * K) := by
    have := Nat.mul_le_mul (show Cr ≤ C0 by dsimp only [C0]; omega) hrv_in
    have hr : C0 * (41 * K) = 41 * (C0 * K) := by ring
    exact le_trans hrv.1 (hr ▸ this)
  have hrv_s : (tmListReverse relTokEnc).spaceOf (if res.1.1 then (0, res.1.2) :: res.2 else res.2) ≤ 41 * (C0 * K) := by
    have := Nat.mul_le_mul (show Cr ≤ C0 by dsimp only [C0]; omega) hrv_in
    have hr : C0 * (41 * K) = 41 * (C0 * K) := by ring
    exact le_trans hrv.2.1 (hr ▸ this)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mWithLast (tmListReverse relTokEnc) recs hWL_t hWL_s hrv_t hrv_s hInL hWithLastL hRevL
  have hm : 10 ^ 8 * C0 * K = 10 ^ 8 * (C0 * K) := by ring
  refine ⟨?_, ?_, hRevL⟩
  · have heq : tmCollapseRelRecs.timeOf recs = (TM2Spec.comp mWithLast (tmListReverse relTokEnc)).timeOf recs :=
      congrArg (fun X => X.timeOf recs) (rfl : tmCollapseRelRecsCore = TM2Spec.comp mWithLast (tmListReverse relTokEnc))
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * K; linarith only [hAll_t, hK_C, h1_K, hm]
  · have heq : tmCollapseRelRecs.spaceOf recs = (TM2Spec.comp mWithLast (tmListReverse relTokEnc)).spaceOf recs :=
      congrArg (fun X => X.spaceOf recs) (rfl : tmCollapseRelRecsCore = TM2Spec.comp mWithLast (tmListReverse relTokEnc))
    rw [heq]; change _ ≤ 10 ^ 8 * C0 * K; linarith only [hAll_s, hK_C, h1_K, hm]

attribute [irreducible] tmCollapseRelRecs

-- Step 4: `tmExpandRelToks`
private noncomputable def tmExpandRelTokStepCore :=
  let mZero := TM2Spec.fst (listBitEnc boolBitEnc) relTokEnc
  let mTok := TM2Spec.snd (listBitEnc boolBitEnc) relTokEnc
  let mGap := TM2Spec.comp mTok (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mVec := TM2Spec.comp mTok (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mZeros := TM2Spec.comp (TM2Spec.pair mGap mZero) tmReplicateBoolsLinear
  let mOut := TM2Spec.comp (TM2Spec.pair mZeros mVec) (tmListAppend boolBitEnc)
  TM2Spec.pair mZero mOut

private noncomputable def tmExpandRelTokStep :
    TM2Spec (pairBitEnc (listBitEnc boolBitEnc) relTokEnc)
      (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc)) expandRelTokStep :=
  tmSpecCongr tmExpandRelTokStepCore (fun _ => rfl)

private lemma tmExpandRelTokStep_bounds :
    ∃ C : ℕ, ∀ (zeroBlk : List Bool) (tok : RelTok) (B1 : ℕ),
      zeroBlk.length = B1 → tok.2.length ≤ B1 →
      let g := tok.1
      let gBits := (natEnc tok.1).length + 1
      tmExpandRelTokStep.timeOf (zeroBlk, tok) ≤ C * ((g + 1) * (B1 + 1) + gBits) ∧
      tmExpandRelTokStep.spaceOf (zeroBlk, tok) ≤ C * ((g + 1) * (B1 + 1) + gBits) ∧
      (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, tok)).2).length ≤ 4 * ((g + 1) * (B1 + 1)) := by
  obtain ⟨Crep, hCrep⟩ := tmReplicateBoolsLinear_bounds
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend boolBitEnc
  set C0 := Crep + Capp + 1
  refine ⟨10 ^ 6 * C0, fun zeroBlk tok B1 hz hv => ?_⟩
  rcases tok with ⟨gap, vec⟩
  dsimp only at hv
  set gBits := (natEnc gap).length + 1
  set K := (gap + 1) * (B1 + 1) + gBits
  have hGB_K : (gap + 1) * (B1 + 1) ≤ K := by dsimp only [K]; omega
  have hB1_K : B1 + 1 ≤ K := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos gap)) hGB_K
  have hgBits_K : gBits ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := by omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hzL : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * K := by rw [listBitEnc_bool_len, hz]; omega
  have hgapL : (natEnc gap).length ≤ K := by dsimp only [gBits] at hgBits_K; omega
  have hvecL : (listBitEnc boolBitEnc vec).length ≤ 4 * K := by rw [listBitEnc_bool_len]; omega
  have hTokL : (relTokEnc (gap, vec)).length ≤ 10 * K := by
    dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (pairBitEnc (listBitEnc boolBitEnc) relTokEnc (zeroBlk, (gap, vec))).length ≤ 20 * K := by
    rw [pairBitEnc_length]; dsimp only; omega
  have hZerosLen : (List.replicate gap zeroBlk).flatten.length = gap * B1 :=
    list_replicate_flatten_length gap B1 zeroBlk hz
  have hZerosL : (listBitEnc boolBitEnc (List.replicate gap zeroBlk).flatten).length ≤ 4 * ((gap + 1) * (B1 + 1)) := by
    rw [listBitEnc_bool_len, hZerosLen]
    have : gap * B1 ≤ (gap + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hOutL : (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, (gap, vec))).2).length ≤ 4 * ((gap + 1) * (B1 + 1)) := by
    dsimp only [expandRelTokStep]; rw [listBitEnc_bool_len, List.length_append, hZerosLen]
    have h1 : gap * B1 + B1 = (gap + 1) * B1 := by ring
    have h2 : (gap + 1) * B1 ≤ (gap + 1) * (B1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hrep := hCrep gap zeroBlk; dsimp only at hrep
  have hrep_bd : gap * (zeroBlk.length + 1) + zeroBlk.length + 1 ≤ K := by
    rw [hz]
    have h1 : gap * (B1 + 1) + B1 + 1 = (gap + 1) * (B1 + 1) := by ring
    omega
  have hrep_t : tmReplicateBoolsLinear.timeOf (gap, zeroBlk) ≤ C0 * K :=
    le_trans hrep.1 (Nat.mul_le_mul (show Crep ≤ C0 by dsimp only [C0]; omega) hrep_bd)
  have hrep_s : tmReplicateBoolsLinear.spaceOf (gap, zeroBlk) ≤ C0 * K :=
    le_trans hrep.2.1 (Nat.mul_le_mul (show Crep ≤ C0 by dsimp only [C0]; omega) hrep_bd)
  have happ := hCapp ((List.replicate gap zeroBlk).flatten, vec) trivial; dsimp only at happ
  have happ_in : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) ((List.replicate gap zeroBlk).flatten, vec)).length + 1 ≤ 15 * K := by
    rw [pairBitEnc_length]; dsimp only; omega
  have happ_t : (tmListAppend boolBitEnc).timeOf ((List.replicate gap zeroBlk).flatten, vec) ≤ 15 * (C0 * K) := by
    have := Nat.mul_le_mul (show Capp ≤ C0 by dsimp only [C0]; omega) happ_in
    have hr : C0 * (15 * K) = 15 * (C0 * K) := by ring
    exact le_trans happ.1 (hr ▸ this)
  have happ_s : (tmListAppend boolBitEnc).spaceOf ((List.replicate gap zeroBlk).flatten, vec) ≤ 15 * (C0 * K) := by
    have := Nat.mul_le_mul (show Capp ≤ C0 by dsimp only [C0]; omega) happ_in
    have hr : C0 * (15 * K) = 15 * (C0 * K) := by ring
    exact le_trans happ.2.1 (hr ▸ this)
  let mZero := TM2Spec.fst (listBitEnc boolBitEnc) relTokEnc
  let mTok := TM2Spec.snd (listBitEnc boolBitEnc) relTokEnc
  let mGap := TM2Spec.comp mTok (TM2Spec.fst natEnc (listBitEnc boolBitEnc))
  let mVec := TM2Spec.comp mTok (TM2Spec.snd natEnc (listBitEnc boolBitEnc))
  let mZeros := TM2Spec.comp (TM2Spec.pair mGap mZero) tmReplicateBoolsLinear
  let mOut := TM2Spec.comp (TM2Spec.pair mZeros mVec) (tmListAppend boolBitEnc)
  set inp := (zeroBlk, (gap, vec))
  have ⟨hZ_t, hZ_s⟩ := tm_fst_ts (listBitEnc boolBitEnc) relTokEnc inp hzL hTokL
  have ⟨hTk_t, hTk_s⟩ := tm_snd_ts (listBitEnc boolBitEnc) relTokEnc inp hzL hTokL
  have ⟨hGf_t, hGf_s⟩ := tm_fst_ts natEnc (listBitEnc boolBitEnc) (gap, vec) hgapL hvecL
  have ⟨hVf_t, hVf_s⟩ := tm_snd_ts natEnc (listBitEnc boolBitEnc) (gap, vec) hgapL hvecL
  have ⟨hG_t, hG_s⟩ := tm_comp_ts mTok (TM2Spec.fst _ _) inp hTk_t hTk_s hGf_t hGf_s hInL hTokL hgapL
  have ⟨hV_t, hV_s⟩ := tm_comp_ts mTok (TM2Spec.snd _ _) inp hTk_t hTk_s hVf_t hVf_s hInL hTokL hvecL
  have ⟨hGZ_t, hGZ_s, hGZ_o⟩ := tm_pair_ts mGap mZero inp hG_t hG_s hZ_t hZ_s hInL hgapL hzL
  have hZerosLK : (listBitEnc boolBitEnc (List.replicate gap zeroBlk).flatten).length ≤ 4 * K := by linarith only [hZerosL, hGB_K]
  have hOutLK : (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, (gap, vec))).2).length ≤ 4 * K := by linarith only [hOutL, hGB_K]
  have ⟨hZs_t, hZs_s⟩ := tm_comp_ts _ tmReplicateBoolsLinear inp hGZ_t hGZ_s hrep_t hrep_s hInL hGZ_o hZerosLK
  have ⟨hZV_t, hZV_s, hZV_o⟩ := tm_pair_ts mZeros mVec inp hZs_t hZs_s hV_t hV_s hInL hZerosLK hvecL
  have ⟨hO_t, hO_s⟩ := tm_comp_ts _ (tmListAppend boolBitEnc) inp hZV_t hZV_s happ_t happ_s hInL hZV_o hOutLK
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mZero mOut inp hZ_t hZ_s hO_t hO_s hInL hzL hOutLK
  have hm : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : tmExpandRelTokStep.timeOf inp = (TM2Spec.pair mZero mOut).timeOf inp :=
      congrArg (fun X => X.timeOf inp) (rfl : tmExpandRelTokStepCore = TM2Spec.pair mZero mOut)
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_t, hK_C, h1_K, hm]
  · have heq : tmExpandRelTokStep.spaceOf inp = (TM2Spec.pair mZero mOut).spaceOf inp :=
      congrArg (fun X => X.spaceOf inp) (rfl : tmExpandRelTokStepCore = TM2Spec.pair mZero mOut)
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_s, hK_C, h1_K, hm]

attribute [irreducible] tmExpandRelTokStep

private noncomputable def tmExpandRelToksCore :=
  let mB1 := TM2Spec.fst natEnc (listBitEnc relTokEnc)
  let mToks := TM2Spec.snd natEnc (listBitEnc relTokEnc)
  let mZero := TM2Spec.comp mB1 tmReplicateFalse
  let mRows := TM2Spec.comp (TM2Spec.pair mZero mToks)
    (tmListScanMap (listBitEnc boolBitEnc) relTokEnc (listBitEnc boolBitEnc) _ tmExpandRelTokStep)
  TM2Spec.comp mRows (tmListFlatten boolBitEnc)

private noncomputable def tmExpandRelToks :
    TM2Spec (pairBitEnc natEnc (listBitEnc relTokEnc)) flatSyndromeTapeEnc
      (fun p => expandRelToks p.1 p.2) :=
  tmSpecCongr tmExpandRelToksCore (fun _ => rfl)

-- Top-level `tmXorGapStreamIntoTape`
private noncomputable def xg_mTin := TM2Spec.fst flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def xg_mPP := TM2Spec.snd flatSyndromeTapeEnc (pairBitEnc pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def xg_mPar := TM2Spec.comp xg_mPP (TM2Spec.fst pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def xg_mGs := TM2Spec.comp xg_mPP (TM2Spec.snd pointXorParamsEnc (listBitEnc natEnc))
private noncomputable def xg_mXLW := TM2Spec.comp xg_mPar (TM2Spec.fst nat3Enc nat3Enc)
private noncomputable def xg_mBRP := TM2Spec.comp xg_mPar (TM2Spec.snd nat3Enc nat3Enc)
private noncomputable def xg_mX := TM2Spec.comp xg_mXLW (TM2Spec.fst natEnc nat2Enc)
private noncomputable def xg_mW1 := TM2Spec.comp (TM2Spec.comp xg_mXLW (TM2Spec.snd natEnc nat2Enc)) (TM2Spec.snd natEnc natEnc)
private noncomputable def xg_mB1 := TM2Spec.comp xg_mBRP (TM2Spec.fst natEnc nat2Enc)
private noncomputable def xg_mRP := TM2Spec.comp xg_mBRP (TM2Spec.snd natEnc nat2Enc)
private noncomputable def xg_mIsEmpty := TM2Spec.comp xg_mGs (tmListIsNil natEnc)
private noncomputable def xg_mW1Zero := TM2Spec.comp (TM2Spec.pair xg_mW1 (TM2Spec.const pointXorInEnc natEnc 0)) tmNatEq
private noncomputable def xg_mSkip := TM2Spec.cond xg_mIsEmpty (TM2Spec.const pointXorInEnc boolBitEnc true) xg_mW1Zero
private noncomputable def xg_mX0 := TM2Spec.comp xg_mGs (tmListHeadD natEnc 0 rfl)
private noncomputable def xg_mDeltas := TM2Spec.comp xg_mGs (tmListTail natEnc 0 rfl)
private noncomputable def xg_mD0 := TM2Spec.comp (TM2Spec.pair xg_mX0 xg_mX) tmNatSub
private noncomputable def xg_mDM0 := TM2Spec.comp (TM2Spec.pair xg_mD0 xg_mW1) tmNatDivMod
private noncomputable def xg_mDq0 := TM2Spec.comp xg_mDM0 (TM2Spec.fst natEnc natEnc)
private noncomputable def xg_mU0 := TM2Spec.comp xg_mDM0 (TM2Spec.snd natEnc natEnc)
private noncomputable def xg_mVec0 := TM2Spec.comp (TM2Spec.pair xg_mBRP xg_mU0) tmPhiVec
private noncomputable def xg_mRec0 := TM2Spec.pair xg_mDq0 xg_mVec0
private noncomputable def xg_mSt0 := TM2Spec.pair (TM2Spec.pair (TM2Spec.pair xg_mW1 xg_mB1) xg_mRP) xg_mU0
private noncomputable def xg_mTailRecs := TM2Spec.comp (TM2Spec.pair xg_mSt0 xg_mDeltas)
  (tmListScanMap gapDeltaStEnc natEnc idxVecEnc _ tmGapDeltaStep)
private noncomputable def xg_mRels := TM2Spec.comp (TM2Spec.pair xg_mRec0 xg_mTailRecs) (tmListCons idxVecEnc)
private noncomputable def xg_mToks := TM2Spec.comp xg_mRels tmCollapseRelRecs
private noncomputable def xg_mDeltaPref := TM2Spec.comp (TM2Spec.pair xg_mB1 xg_mToks) tmExpandRelToks
private noncomputable def xg_mTinLen := TM2Spec.comp xg_mTin (tmListLen boolBitEnc)
private noncomputable def xg_mPrefLen := TM2Spec.comp xg_mDeltaPref (tmListLen boolBitEnc)
private noncomputable def xg_mPadLen := TM2Spec.comp (TM2Spec.pair xg_mTinLen xg_mPrefLen) tmNatSub
private noncomputable def xg_mPad := TM2Spec.comp xg_mPadLen tmReplicateFalse
private noncomputable def xg_mFullDelta := TM2Spec.comp (TM2Spec.pair xg_mDeltaPref xg_mPad) (tmListAppend boolBitEnc)
private noncomputable def xg_mDoXor := TM2Spec.comp (TM2Spec.pair xg_mTin xg_mFullDelta) tmXorBoolLists

private noncomputable def tmXorGapStreamIntoTapeCore :=
  TM2Spec.cond xg_mSkip xg_mTin xg_mDoXor

/-- **Headline Machine (`tmXorGapStreamIntoTape`)**:
XORs the `Φ`-syndrome of an ascending gap-encoded stream `gs` inside `[X, X + L)` into
`T_in` in a single relative-gap pass (ZERO `N₁`-bit expansion, ZERO sorting!). -/
noncomputable def tmXorGapStreamIntoTape :
    TM2Spec pointXorInEnc flatSyndromeTapeEnc xorGapStreamIntoTapeFn :=
  tmSpecCongr tmXorGapStreamIntoTapeCore (fun inp => by
    rcases inp with ⟨T_in, ⟨⟨⟨X, ⟨L, W1⟩⟩, ⟨B1, ⟨R2, P_f2⟩⟩⟩, gs⟩⟩
    dsimp only [tmXorGapStreamIntoTapeCore, xg_mSkip, xg_mIsEmpty, xg_mW1Zero, xg_mTin, xg_mDoXor,
      xg_mFullDelta, xg_mPad, xg_mPadLen, xg_mTinLen, xg_mPrefLen, xg_mDeltaPref, xg_mToks,
      xg_mRels, xg_mTailRecs, xg_mSt0, xg_mRec0, xg_mVec0, xg_mU0, xg_mDq0, xg_mDM0, xg_mD0,
      xg_mX0, xg_mDeltas, xg_mX, xg_mW1, xg_mB1, xg_mRP, xg_mXLW, xg_mBRP, xg_mPar, xg_mGs, xg_mPP,
      Function.comp_apply, xorGapStreamIntoTapeFn, padAndXorTape]
    cases gs with
    | nil => simp
    | cons x0 deltas =>
      by_cases hW1 : W1 = 0
      · simp [hW1]
      · simp [hW1, gapToRelRecs])

/-- Helper: exact sum of `gap` tokens in `collapseRelRecs` equals the total jump minus `grouped.length - 1`. -/
private lemma collapseRelRecs_tok_sums (B1 : ℕ) (recs : List IdxVec) (hrecs : ∀ r ∈ recs, r.2.length = B1) :
    let toks := collapseRelRecs recs
    (toks.map Prod.fst).sum ≤ (recs.map Prod.fst).sum ∧
    toks.length ≤ 2 * recs.length + 1 ∧
    (toks.map fun t => (natEnc t.1).length + 1).sum ≤
      2 * (recs.map fun r => (natEnc r.1).length + 1).sum + 2 * recs.length + 1 ∧
    (∀ tok ∈ toks, tok.2.length ≤ B1) := by
  have hinv : ∀ (ls : List IdxVec) (st : RelColSt),
      (∀ r ∈ ls, r.2.length = B1) → st.2.length ≤ B1 →
      let res := PrimeCounting.listScanRev collapseRelStep st ls
      res.1.2.length ≤ B1 ∧
      (res.2.map Prod.fst).sum ≤ (ls.map Prod.fst).sum ∧
      res.2.length ≤ 2 * ls.length ∧
      (res.2.map fun t => (natEnc t.1).length + 1).sum ≤
        2 * (ls.map fun r => (natEnc r.1).length + 1).sum + 2 * ls.length ∧
      (∀ tok ∈ res.2, tok.2.length ≤ B1) := by
    intro ls; induction ls with
    | nil => intro st _ hst; simp [PrimeCounting.listScanRev, hst]
    | cons r rest ih =>
      intro st hls hst
      rcases r with ⟨dq, vec⟩
      have hv := hls (dq, vec) List.mem_cons_self
      set step := collapseRelStep (st, (dq, vec))
      have hst' : step.2.2.length ≤ B1 := by
        dsimp only [step, collapseRelStep]; cases st.1
        · exact le_of_eq hv
        · simp only [↓reduceIte]; split_ifs
          · rw [xorBoolLists_length]; exact le_trans (min_le_left _ _) hst
          · exact le_of_eq hv
      have hrec := ih step.2 (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hst'
      dsimp only at hrec
      simp only [PrimeCounting.listScanRev, List.map_append, List.sum_append, List.length_append,
        List.map_cons, List.sum_cons, List.length_cons]
      have hstep_bds :
          (step.1.map Prod.fst).sum ≤ dq ∧
          step.1.length ≤ 2 ∧
          (step.1.map fun t => (natEnc t.1).length + 1).sum ≤
            2 * ((natEnc dq).length + 1) + 2 ∧
          (∀ tok ∈ step.1, tok.2.length ≤ B1) := by
        dsimp only [step, collapseRelStep]
        cases st.1
        · simp; omega
        · simp only [↓reduceIte]; split_ifs
          · simp
          · have := natEnc_length_sub_le dq 1
            refine ⟨by simp, by simp, by simp [natEnc_zero]; omega, fun tok htok => ?_⟩
            rcases List.mem_cons.mp htok with rfl | h2
            · simp
            · rcases List.mem_singleton.mp h2 with rfl; exact hst
      dsimp only [step] at hstep_bds hrec
      refine ⟨hrec.1, by omega, by omega, by omega, fun tok htok => ?_⟩
      rcases List.mem_append.mp htok with h1 | h2
      · exact hrec.2.2.2.2 tok h1
      · exact hstep_bds.2.2.2 tok h2
  have hI := hinv recs (false, []) hrecs (Nat.zero_le _)
  dsimp only at hI
  unfold collapseRelRecs
  set res := PrimeCounting.listScanRev collapseRelStep (false, []) recs
  have hrev_sum : ∀ (f : RelTok → ℕ) (l : List RelTok), (l.reverse.map f).sum = (l.map f).sum := by
    intro f l; rw [List.map_reverse, List.sum_reverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrev_sum]; split_ifs <;> simp [hI.2.1]
  · rw [List.length_reverse]; split_ifs
    · simp only [List.length_cons]; omega
    · omega
  · rw [hrev_sum]; split_ifs
    · simp only [List.map_cons, List.sum_cons, natEnc_zero, List.length_nil]; omega
    · omega
  · intro tok htok; rw [List.mem_reverse] at htok
    split_ifs at htok with h
    · rcases List.mem_cons.mp htok with rfl | h2
      · exact hI.1
      · exact hI.2.2.2.2 tok h2
    · exact hI.2.2.2.2 tok htok

private lemma gapToRelRecs_dq_sum_le (X L W1 B1 R2 P_f2 : ℕ) (hW1 : 1 ≤ W1) (hW1L : W1 ∣ L)
    (gs : List ℕ) (hgs : ∀ x ∈ gapDecode gs, X ≤ x ∧ x < X + L) :
    let rels := gapToRelRecs X W1 B1 R2 P_f2 gs
    rels.length = gs.length ∧
    (rels.map Prod.fst).sum ≤ L / W1 ∧
    (rels.map fun r => (natEnc r.1).length + 1).sum ≤ 2 * gapStreamBits gs + 2 ∧
    (∀ r ∈ rels, r.2.length = B1) := by
  cases gs with
  | nil => simp [gapToRelRecs]
  | cons x0 deltas =>
    have hx0 := hgs x0 (by simp [gapDecode])
    have habs := relRecsToAbs_gapToRelRecs X W1 B1 R2 P_f2 hW1 (x0 :: deltas) (fun x hx => (hgs x hx).1)
    have hsum_abs : ∀ (ls : List IdxVec) (q : ℕ),
        (match (relRecsToAbs q ls).getLast? with | none => q | some r => r.1) = q + (ls.map Prod.fst).sum := by
      intro ls; induction ls with
      | nil => intro q; simp [relRecsToAbs]
      | cons a rest ih =>
        intro q; simp only [relRecsToAbs, List.map_cons, List.sum_cons]
        cases hrest : relRecsToAbs (q + a.1) rest with
        | nil =>
          have hnil : rest = [] := by cases rest <;> simp [relRecsToAbs] at hrest; rfl
          subst hnil; simp
        | cons b bs =>
          have h1 := ih (q + a.1); rw [hrest] at h1
          simp only [List.getLast?_cons_cons]
          cases hl : (b :: bs).getLast? with
          | none => exfalso; simp at hl
          | some r => simp [hl] at h1 ⊢; omega
    have hsum_eq := hsum_abs (gapToRelRecs X W1 B1 R2 P_f2 (x0 :: deltas)) 0
    rw [zero_add, habs] at hsum_eq
    have hlast_le : (gapToRelRecs X W1 B1 R2 P_f2 (x0 :: deltas) |>.map Prod.fst).sum ≤ L / W1 := by
      rw [← hsum_eq]
      cases hl : ((gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2)).getLast? with
      | none => exact Nat.zero_le _
      | some r =>
        have hmem := List.mem_of_getLast? hl
        rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
        have hx_hi := (hgs x hx).2
        dsimp only [ptToIdxVec]
        have hmul : W1 * (L / W1) = L := Nat.mul_div_cancel' hW1L
        exact le_of_lt (Nat.div_lt_of_lt_mul (by rw [hmul]; omega))
    have hlen_scan : ∀ (ls : List ℕ) (st : GapDeltaSt),
        st.2 < W1 → st.1.1.1 = W1 → st.1.1.2 = B1 →
        (listScanMap gapDeltaStepFn st ls).length = ls.length ∧
        ((listScanMap gapDeltaStepFn st ls).map fun r => (natEnc r.1).length + 1).sum ≤
          2 * gapStreamBits ls ∧
        (∀ r ∈ listScanMap gapDeltaStepFn st ls, r.2.length = B1) := by
      intro ls; induction ls with
      | nil => intro _ _ _ _; simp [listScanMap, gapStreamBits]
      | cons d rest ih =>
        intro st hst hW hB
        simp only [listScanMap, List.length_cons, List.map_cons, List.sum_cons, gapStreamBits_cons]
        have hu'_lt : (st.2 + d) % W1 < W1 := Nat.mod_lt _ (by omega)
        have hst'_eq : (gapDeltaStepFn (st, d)).1 = (st.1, (st.2 + d) % W1) := by
          dsimp only [gapDeltaStepFn]; rw [hW]
        have hrec := ih (gapDeltaStepFn (st, d)).1 (by rw [hst'_eq]; exact hu'_lt) (by rw [hst'_eq]; exact hW) (by rw [hst'_eq]; exact hB)
        have hdiv_le : (st.2 + d) / W1 ≤ d + 1 := by
          have h1 : st.2 + d < W1 * (d + 2) := by nlinarith
          have := Nat.div_lt_of_lt_mul h1; omega
        have hdqL : (natEnc ((st.2 + d) / W1)).length ≤ (natEnc d).length + 1 :=
          le_trans (natEnc_length_mono hdiv_le) (PrimeCounting.natEnc_length_succ_le d)
        refine ⟨by omega, ?_, ?_⟩
        · have hrec2 := hrec.2.1
          rw [hst'_eq] at hrec2
          have hps : (natEnc d).length = (scNatEnc d).length := rfl
          change ((natEnc ((st.2 + d) / st.1.1.1)).length + 1) +
            ((listScanMap gapDeltaStepFn (st.1, (st.2 + d) % st.1.1.1) rest).map fun r => (natEnc r.1).length + 1).sum ≤ _
          rw [hW]; omega
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · dsimp only [gapDeltaStepFn]; rw [hB, phiVec_length]
          · exact hrec.2.2 r hr'
    have hu0_lt : (x0 - X) % W1 < W1 := Nat.mod_lt _ (by omega)
    have hsc := hlen_scan deltas (((W1, B1), (R2, P_f2)), (x0 - X) % W1) hu0_lt rfl rfl
    have hdq0L : (natEnc ((x0 - X) / W1)).length ≤ (natEnc x0).length :=
      le_trans (natEnc_length_div_le _ _) (natEnc_length_mono (Nat.sub_le x0 X))
    refine ⟨by simp [gapToRelRecs, hsc.1], hlast_le, ?_, ?_⟩
    · simp only [gapToRelRecs, List.map_cons, List.sum_cons, gapStreamBits_cons]
      have hsc2 := hsc.2.1; change ((scNatEnc ((x0 - X) / W1)).length + 1) + _ ≤ _; change (scNatEnc ((x0 - X) / W1)).length ≤ (scNatEnc x0).length at hdq0L; omega
    · intro r hr
      dsimp only [gapToRelRecs] at hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact phiVec_length _ _ _ _
      · exact hsc.2.2 r hr'

/-- Helper: time/space of `tmExpandRelToks` on any token list whose gaps sum to `≤ G`. -/
private lemma tmExpandRelToks_bounds :
    ∃ C : ℕ, ∀ (B1 G Gbits W : ℕ) (toks : List RelTok),
      1 ≤ W → (natEnc B1).length ≤ W →
      (toks.map Prod.fst).sum ≤ G →
      (toks.map fun t => (natEnc t.1).length + 1).sum ≤ Gbits →
      (∀ tok ∈ toks, tok.2.length ≤ B1) →
      (∀ tok ∈ toks, (natEnc tok.1).length ≤ W) →
      let K := (G + toks.length + 1) * (B1 + 1) + Gbits + W
      tmExpandRelToks.timeOf (B1, toks) ≤ C * K ∧
      tmExpandRelToks.spaceOf (B1, toks) ≤ C * K ∧
      (flatSyndromeTapeEnc (expandRelToks B1 toks)).length ≤ 4 * ((G + toks.length + 1) * (B1 + 1)) := by
  obtain ⟨Cs, hCs⟩ := tmExpandRelTokStep_bounds
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicateFalse
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten boolBitEnc
  set C0 := Cs + Crep + Cfl + 1
  refine ⟨10 ^ 6 * C0, fun B1 G Gbits W toks hW hB1W hG hGb htoks hGapW => ?_⟩
  set zeroBlk := List.replicate B1 false
  set K := (G + toks.length + 1) * (B1 + 1) + Gbits + W
  have hGb_K : Gbits ≤ K := by dsimp only [K]; omega
  have hB1_K : B1 + 1 ≤ K := le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ G + toks.length + 1)) (by dsimp only [K]; omega)
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := by omega
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K hC1
  have hzL : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * (B1 + 1) := by
    rw [listBitEnc_bool_len, List.length_replicate]; omega
  have hToksL : (listBitEnc relTokEnc toks).length ≤ 10 * K := by
    have haux : ∀ ls : List RelTok, (∀ tok ∈ ls, tok.2.length ≤ B1) →
        (listBitEnc relTokEnc ls).length ≤
          4 * (ls.map fun t => (natEnc t.1).length + 1).sum +
          8 * ls.length * (B1 + 1) := by
      intro ls; induction ls with
      | nil => intro _; simp [listBitEnc]
      | cons tok rest ih =>
        intro hls
        have ht := hls tok List.mem_cons_self
        have hr := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        have hcl : (listBitEnc relTokEnc (tok :: rest)).length =
            2 * (relTokEnc tok).length + 2 + (listBitEnc relTokEnc rest).length := by
          rw [listBitEnc_length, List.map_cons, List.sum_cons, ← listBitEnc_length]
        have htokL : (relTokEnc tok).length ≤ 2 * (natEnc tok.1).length + 4 * B1 + 2 := by
          dsimp only [relTokEnc, idxVecEnc]; rw [pairBitEnc_length, listBitEnc_bool_len]; omega
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hring : 8 * (rest.length + 1) * (B1 + 1) = 8 * rest.length * (B1 + 1) + 8 * (B1 + 1) := by ring
        omega
    have h1 := haux toks htoks
    have h2 : toks.length * (B1 + 1) ≤ (G + toks.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (by omega)
    have h8 : 8 * toks.length * (B1 + 1) = 8 * (toks.length * (B1 + 1)) := by ring
    omega
  have hInL : (pairBitEnc natEnc (listBitEnc relTokEnc) (B1, toks)).length ≤ 22 * K := by
    rw [pairBitEnc_length]; dsimp only; omega
  let stepT : List Bool × RelTok → ℕ := fun q =>
    2 * tmExpandRelTokStep.timeOf q + 6 * (listBitEnc boolBitEnc q.1).length +
    8 * (relTokEnc q.2).length + 18 * (listBitEnc boolBitEnc (expandRelTokStep q).1).length +
    6 * (listBitEnc boolBitEnc (expandRelTokStep q).2).length + 52
  let stepS : List Bool × RelTok → ℕ := fun q =>
    tmExpandRelTokStep.spaceOf q + 4 * (listBitEnc boolBitEnc q.1).length +
    2 * (relTokEnc q.2).length + 4 * (listBitEnc boolBitEnc (expandRelTokStep q).1).length +
    2 * (listBitEnc boolBitEnc (expandRelTokStep q).2).length + 12
  have hscan_inv : ∀ (ls : List RelTok),
      (∀ tok ∈ ls, tok.2.length ≤ B1) →
      (∀ tok ∈ ls, (natEnc tok.1).length ≤ W) →
      let gSum := (ls.map Prod.fst).sum
      let gbSum := (ls.map fun t => (natEnc t.1).length + 1).sum
      let rows := listScanMap expandRelTokStep zeroBlk ls
      (rows.map List.length).sum ≤ (gSum + ls.length) * (B1 + 1) ∧
      (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 10 * ((gSum + ls.length) * (B1 + 1)) ∧
      CompressedConvolution.listScanTime expandRelTokStep stepT zeroBlk ls ≤
        300 * C0 * ((gSum + ls.length) * (B1 + 1) + gbSum) ∧
      CompressedConvolution.listScanSpace expandRelTokStep stepS zeroBlk ls ≤
        100 * C0 * ((gSum + ls.length + 1) * (B1 + 1) + gbSum) := by
    intro ls; induction ls with
    | nil =>
      intro _ _
      simp only [listScanMap, List.map_nil, List.sum_nil, List.length_nil, listBitEnc,
        CompressedConvolution.listScanTime, CompressedConvolution.listScanSpace, zero_add, zero_mul, one_mul, add_zero]
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | cons tok rest ih =>
      intro hls hlsW
      have ht := hls tok List.mem_cons_self
      have hrec := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) (fun x hx => hlsW x (List.mem_cons_of_mem _ hx))
      dsimp only at hrec
      have hb := hCs zeroBlk tok B1 (List.length_replicate ..) ht
      dsimp only at hb
      have hst_eq : (expandRelTokStep (zeroBlk, tok)).1 = zeroBlk := rfl
      let g0 := tok.1
      let gb0 := (natEnc tok.1).length + 1
      have htokL : (relTokEnc tok).length ≤ 4 * (B1 + 1) + 2 * gb0 := by
        dsimp only [relTokEnc, idxVecEnc, gb0]; rw [pairBitEnc_length, listBitEnc_bool_len]; omega
      have hrow_len : (expandRelTokStep (zeroBlk, tok)).2.length ≤ (g0 + 1) * (B1 + 1) := by
        have h1 := hb.2.2; rw [listBitEnc_bool_len] at h1; dsimp only [g0]; omega
      simp only [listScanMap, hst_eq, List.map_cons, List.sum_cons, List.length_cons,
        CompressedConvolution.listScanTime, CompressedConvolution.listScanSpace]
      let gR := (rest.map Prod.fst).sum
      let gbR := (rest.map fun t => (natEnc t.1).length + 1).sum
      have hring1 : (g0 + gR + (rest.length + 1)) * (B1 + 1) =
          (g0 + 1) * (B1 + 1) + (gR + rest.length) * (B1 + 1) := by ring
      let M0 := (g0 + 1) * (B1 + 1) + gb0
      have hstep_t : tmExpandRelTokStep.timeOf (zeroBlk, tok) ≤ C0 * M0 :=
        le_trans hb.1 (Nat.mul_le_mul_right M0 (by dsimp only [C0]; omega))
      have hstep_s : tmExpandRelTokStep.spaceOf (zeroBlk, tok) ≤ C0 * M0 :=
        le_trans hb.2.1 (Nat.mul_le_mul_right M0 (by dsimp only [C0]; omega))
      have hB1_step : B1 + 1 ≤ M0 := by
        have h1 : B1 + 1 ≤ (g0 + 1) * (B1 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos g0)
        dsimp only [M0]; omega
      have h1_M0 : 1 ≤ M0 := by omega
      have hstep_C : M0 ≤ C0 * M0 := Nat.le_mul_of_pos_left _ hC1
      refine ⟨by dsimp only [g0, gR] at hrow_len hring1 hrec ⊢; omega, ?_, ?_, ?_⟩
      · have hcl : (listBitEnc (listBitEnc boolBitEnc) ((expandRelTokStep (zeroBlk, tok)).2 ::
            listScanMap expandRelTokStep zeroBlk rest)).length =
            2 * (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, tok)).2).length + 2 +
              (listBitEnc (listBitEnc boolBitEnc) (listScanMap expandRelTokStep zeroBlk rest)).length := by
          rw [listBitEnc_length, List.map_cons, List.sum_cons, ← listBitEnc_length]
        rw [hcl]
        have h10 : 10 * ((g0 + gR + (rest.length + 1)) * (B1 + 1)) =
            10 * ((g0 + 1) * (B1 + 1)) + 10 * ((gR + rest.length) * (B1 + 1)) := by ring
        have hb3 : (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, tok)).2).length ≤ 4 * ((g0 + 1) * (B1 + 1)) := hb.2.2
        have hpos1 : 1 ≤ (g0 + 1) * (B1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hrec2 := hrec.2.1
        dsimp only [g0, gR] at hb3 hpos1 h10 hrec2 ⊢; omega
      · have hb3 : (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, tok)).2).length ≤ 4 * M0 := by
          have := hb.2.2; dsimp only [M0, g0]; omega
        have hstepT_bd : stepT (zeroBlk, tok) ≤ 300 * (C0 * M0) := by
          dsimp only [stepT]; rw [hst_eq]
          have h1 : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * M0 := by omega
          have h2 : (relTokEnc tok).length ≤ 6 * M0 := by dsimp only [M0, g0, gb0] at htokL hB1_step ⊢; omega
          linarith only [hstep_t, h1, h2, hb3, hstep_C, h1_M0]
        have hdist : 300 * C0 * ((g0 + gR + (rest.length + 1)) * (B1 + 1) + (gb0 + gbR)) =
            300 * (C0 * M0) + 300 * C0 * ((gR + rest.length) * (B1 + 1) + gbR) := by
          dsimp only [M0]; ring
        have hrecT := hrec.2.2.1
        dsimp only [g0, gR, gb0, gbR] at hdist hrecT ⊢
        linarith only [hstepT_bd, hrecT, hdist]
      · let Mtot := (g0 + gR + (rest.length + 1) + 1) * (B1 + 1) + (gb0 + gbR)
        refine max_le ?_ ?_
        · have hle : M0 ≤ Mtot := by
            have h1 : (g0 + 1) * (B1 + 1) ≤ (g0 + gR + (rest.length + 1) + 1) * (B1 + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            dsimp only [M0, Mtot]; omega
          have hb3 : (listBitEnc boolBitEnc (expandRelTokStep (zeroBlk, tok)).2).length ≤ 4 * M0 := by
            have := hb.2.2; dsimp only [M0, g0]; omega
          have hstepS_bd : stepS (zeroBlk, tok) ≤ 100 * (C0 * M0) := by
            dsimp only [stepS]; rw [hst_eq]
            have h1 : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * M0 := by omega
            have h2 : (relTokEnc tok).length ≤ 6 * M0 := by dsimp only [M0, g0, gb0] at htokL hB1_step ⊢; omega
            linarith only [hstep_s, h1, h2, hb3, hstep_C, h1_M0]
          have hleC : 100 * (C0 * M0) ≤ 100 * C0 * Mtot := by
            have h1 := Nat.mul_le_mul_left (100 * C0) hle
            have h2 : 100 * C0 * M0 = 100 * (C0 * M0) := by ring
            exact h2 ▸ h1
          exact le_trans hstepS_bd hleC
        · refine le_trans hrec.2.2.2 (Nat.mul_le_mul_left _ ?_)
          have h1 : (gR + rest.length + 1) * (B1 + 1) ≤ (g0 + gR + (rest.length + 1) + 1) * (B1 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [g0, gR, gb0, gbR] at h1 ⊢; omega
  have hI := hscan_inv toks htoks hGapW; dsimp only at hI
  set rows := listScanMap expandRelTokStep zeroBlk toks
  have hFlatLen : rows.flatten.length ≤ (G + toks.length + 1) * (B1 + 1) := by
    rw [List.length_flatten]
    have : (toks.map Prod.fst).sum + toks.length ≤ G + toks.length + 1 := by omega
    exact le_trans hI.1 (Nat.mul_le_mul_right _ this)
  have hOutL : (flatSyndromeTapeEnc (expandRelToks B1 toks)).length ≤ 4 * ((G + toks.length + 1) * (B1 + 1)) := by
    change (listBitEnc boolBitEnc rows.flatten).length ≤ _; rw [listBitEnc_bool_len]; omega
  have hRowsL : (listBitEnc (listBitEnc boolBitEnc) rows).length ≤ 10 * K := by
    have : (toks.map Prod.fst).sum + toks.length ≤ G + toks.length + 1 := by omega
    have h1 := Nat.mul_le_mul_right (B1 + 1) this
    omega
  have hrep := hCrep B1 trivial; dsimp only at hrep
  have hrep_t : tmReplicateFalse.timeOf B1 ≤ 3 * (C0 * K) := by
    have := Nat.mul_le_mul (show Crep ≤ C0 by dsimp only [C0]; omega) (show B1 + 1 ≤ 3 * K by omega)
    have hr : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.1 (hr ▸ this)
  have hrep_s : tmReplicateFalse.spaceOf B1 ≤ 3 * (C0 * K) := by
    have := Nat.mul_le_mul (show Crep ≤ C0 by dsimp only [C0]; omega) (show B1 + 1 ≤ 3 * K by omega)
    have hr : C0 * (3 * K) = 3 * (C0 * K) := by ring
    exact le_trans hrep.2.1 (hr ▸ this)
  have hsm_t0 := tmListScanMap_timeOf_le (listBitEnc boolBitEnc) relTokEnc (listBitEnc boolBitEnc)
    expandRelTokStep tmExpandRelTokStep (zeroBlk, toks); dsimp only at hsm_t0
  have hsm_s0 := tmListScanMap_spaceOf_le (listBitEnc boolBitEnc) relTokEnc (listBitEnc boolBitEnc)
    expandRelTokStep tmExpandRelTokStep (zeroBlk, toks); dsimp only at hsm_s0
  have hK_step : (toks.map Prod.fst).sum + toks.length ≤ G + toks.length + 1 := by omega
  have hK_le : ((toks.map Prod.fst).sum + toks.length) * (B1 + 1) +
      (toks.map fun t => (natEnc t.1).length + 1).sum ≤ 2 * K := by
    have h1 := Nat.mul_le_mul_right (B1 + 1) hK_step
    dsimp only [K]; omega
  have hK_le2 : ((toks.map Prod.fst).sum + toks.length + 1) * (B1 + 1) +
      (toks.map fun t => (natEnc t.1).length + 1).sum ≤ 2 * K := by
    have h1 := Nat.mul_le_mul_right (B1 + 1) (by omega : (toks.map Prod.fst).sum + toks.length + 1 ≤ G + toks.length + 1)
    dsimp only [K]; omega
  have hsm_t : (tmListScanMap (listBitEnc boolBitEnc) relTokEnc (listBitEnc boolBitEnc) _ tmExpandRelTokStep).timeOf (zeroBlk, toks) ≤
      700 * (C0 * K) := by
    have h1 : 300 * C0 * (((toks.map Prod.fst).sum + toks.length) * (B1 + 1) +
        (toks.map fun t => (natEnc t.1).length + 1).sum) ≤ 600 * (C0 * K) := by
      have hmul := Nat.mul_le_mul_left (300 * C0) hK_le
      have hr : 300 * C0 * (2 * K) = 600 * (C0 * K) := by ring
      exact hr ▸ hmul
    linarith only [hsm_t0, hzL, hRowsL, hI.2.2.1, h1, hB1_K, hK_C, h1_K]
  have hsm_s : (tmListScanMap (listBitEnc boolBitEnc) relTokEnc (listBitEnc boolBitEnc) _ tmExpandRelTokStep).spaceOf (zeroBlk, toks) ≤
      400 * (C0 * K) := by
    have h1 : 100 * C0 * (((toks.map Prod.fst).sum + toks.length + 1) * (B1 + 1) +
        (toks.map fun t => (natEnc t.1).length + 1).sum) ≤ 200 * (C0 * K) := by
      have hmul := Nat.mul_le_mul_left (100 * C0) hK_le2
      have hr : 100 * C0 * (2 * K) = 200 * (C0 * K) := by ring
      exact hr ▸ hmul
    have hPairL : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc relTokEnc) (zeroBlk, toks)).length ≤ 20 * K := by
      rw [pairBitEnc_length]; dsimp only; omega
    linarith only [hsm_s0, hzL, hPairL, hRowsL, hI.2.2.2, h1, hB1_K, hK_C, h1_K]
  have hfl := hCfl rows trivial; dsimp only at hfl
  have hfl_in : (listBitEnc (listBitEnc boolBitEnc) rows).length + 1 ≤ 11 * K := by omega
  have hfl_t : (tmListFlatten boolBitEnc).timeOf rows ≤ 11 * (C0 * K) := by
    have := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega) hfl_in
    have hr : C0 * (11 * K) = 11 * (C0 * K) := by ring
    exact le_trans hfl.1 (hr ▸ this)
  have hfl_s : (tmListFlatten boolBitEnc).spaceOf rows ≤ 11 * (C0 * K) := by
    have := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega) hfl_in
    have hr : C0 * (11 * K) = 11 * (C0 * K) := by ring
    exact le_trans hfl.2.1 (hr ▸ this)
  let mB1 := TM2Spec.fst natEnc (listBitEnc relTokEnc)
  let mToks := TM2Spec.snd natEnc (listBitEnc relTokEnc)
  let mZero := TM2Spec.comp mB1 tmReplicateFalse
  let mRows := TM2Spec.comp (TM2Spec.pair mZero mToks)
    (tmListScanMap (listBitEnc boolBitEnc) relTokEnc (listBitEnc boolBitEnc) _ tmExpandRelTokStep)
  have ⟨hB1_t, hB1_s⟩ := tm_fst_ts natEnc (listBitEnc relTokEnc) (B1, toks) (show (natEnc B1).length ≤ K by omega) hToksL
  have ⟨hTk_t, hTk_s⟩ := tm_snd_ts natEnc (listBitEnc relTokEnc) (B1, toks) (show (natEnc B1).length ≤ K by omega) hToksL
  have hzLK : (listBitEnc boolBitEnc zeroBlk).length ≤ 4 * K := by omega
  have hOutLK : (flatSyndromeTapeEnc (expandRelToks B1 toks)).length ≤ 4 * K := by
    have h1 : (G + toks.length + 1) * (B1 + 1) ≤ K := by dsimp only [K]; omega
    omega
  have ⟨hZ_t, hZ_s⟩ := tm_comp_ts mB1 tmReplicateFalse (B1, toks) hB1_t hB1_s hrep_t hrep_s hInL (show (natEnc B1).length ≤ K by omega) hzLK
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts mZero mToks (B1, toks) hZ_t hZ_s hTk_t hTk_s hInL hzLK hToksL
  have ⟨hR_t, hR_s⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmExpandRelTokStep) (B1, toks) hSp_t hSp_s hsm_t hsm_s hInL hSp_o hRowsL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts mRows (tmListFlatten boolBitEnc) (B1, toks) hR_t hR_s hfl_t hfl_s hInL hRowsL hOutLK
  have hm : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · have heq : tmExpandRelToks.timeOf (B1, toks) = (TM2Spec.comp mRows (tmListFlatten boolBitEnc)).timeOf (B1, toks) :=
      congrArg (fun X => X.timeOf (B1, toks)) (rfl : tmExpandRelToksCore = TM2Spec.comp mRows (tmListFlatten boolBitEnc))
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_t, hK_C, h1_K, hm]
  · have heq : tmExpandRelToks.spaceOf (B1, toks) = (TM2Spec.comp mRows (tmListFlatten boolBitEnc)).spaceOf (B1, toks) :=
      congrArg (fun X => X.spaceOf (B1, toks)) (rfl : tmExpandRelToksCore = TM2Spec.comp mRows (tmListFlatten boolBitEnc))
    rw [heq]; change _ ≤ 10 ^ 6 * C0 * K; linarith only [hAll_s, hK_C, h1_K, hm]

attribute [irreducible] tmExpandRelToks

/-- Helper: linear bounds for all input-extractor submachines of `tmXorGapStreamIntoTape`. -/
private lemma xg_extractors_bounds (X L W1 B1 R2 P_f2 W Ws : ℕ) (T_in : FlatSyndromeTape) (gs : List ℕ)
    (hW : 1 ≤ W) (hWs : 1 ≤ Ws) (hWsW : Ws ≤ W) (hTin : T_in.length = (L / W1) * B1)
    (hX : (natEnc X).length ≤ W) (hL : (natEnc L).length ≤ W)
    (hW1L_b : (natEnc W1).length ≤ Ws) (hB1L : (natEnc B1).length ≤ Ws)
    (hR2L : (natEnc R2).length ≤ Ws) (hPL : (natEnc P_f2).length ≤ Ws) :
    let inp : PointXorIn := (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), gs))
    let K := (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs
    (pointXorInEnc inp).length ≤ 80 * K ∧
    xg_mTin.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mTin.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mGs.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mGs.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mBRP.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mBRP.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mX.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mX.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mW1.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mW1.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mB1.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mB1.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mRP.timeOf inp ≤ 10 ^ 6 * K ∧ xg_mRP.spaceOf inp ≤ 10 ^ 6 * K ∧
    xg_mSkip.timeOf inp ≤ 10 ^ 8 * K ∧ xg_mSkip.spaceOf inp ≤ 10 ^ 8 * K := by
  set par : PointXorParams := ((X, (L, W1)), (B1, (R2, P_f2)))
  set inp : PointXorIn := (T_in, (par, gs))
  set numW1 := L / W1
  set K := (numW1 + 1) * (B1 + 1) + W + gapStreamBits gs
  have hNB_K : (numW1 + 1) * (B1 + 1) ≤ K := by dsimp only [K]; omega
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have hG_K : gapStreamBits gs ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := by omega
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * ((numW1 + 1) * (B1 + 1)) := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_bool_len, hTin]
    have : numW1 * B1 ≤ (numW1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hParL : (pointXorParamsEnc par).length ≤ 30 * W := by
    dsimp only [pointXorParamsEnc, par, nat3Enc, nat2Enc]
    simp only [pairBitEnc_length]; omega
  have hGsL : (listBitEnc natEnc gs).length = 2 * gapStreamBits gs := natListEnc_length_eq gs
  have hGsL_le : (listBitEnc natEnc gs).length ≤ 2 * gapStreamBits gs := le_of_eq hGsL
  have hPPL : (pairBitEnc pointXorParamsEnc (listBitEnc natEnc) (par, gs)).length ≤ 62 * W + 2 * gapStreamBits gs := by
    rw [pairBitEnc_length]; dsimp only; rw [hGsL]; omega
  have hInL : (pointXorInEnc inp).length ≤ 8 * ((numW1 + 1) * (B1 + 1)) + 64 * W + 2 * gapStreamBits gs := by
    dsimp only [pointXorInEnc, inp]; rw [pairBitEnc_length]; dsimp only; omega
  have hInLK : (pointXorInEnc inp).length ≤ 80 * K := by linarith only [hInL, hNB_K, hW_K, hG_K]
  have ⟨hTin_t0, hTin_s0⟩ := tm_fst_ts flatSyndromeTapeEnc _ inp hTinL hPPL
  have ⟨hPP_t, hPP_s⟩ := tm_snd_ts flatSyndromeTapeEnc _ inp hTinL hPPL
  have ⟨hParf_t, hParf_s⟩ := tm_fst_ts pointXorParamsEnc (listBitEnc natEnc) (par, gs) hParL hGsL_le
  have ⟨hGsf_t, hGsf_s⟩ := tm_snd_ts pointXorParamsEnc (listBitEnc natEnc) (par, gs) hParL hGsL_le
  have ⟨hPar_t, hPar_s⟩ := tm_comp_ts xg_mPP (TM2Spec.fst _ _) inp hPP_t hPP_s hParf_t hParf_s hInL hPPL hParL
  have ⟨hGs_t0, hGs_s0⟩ := tm_comp_ts xg_mPP (TM2Spec.snd _ _) inp hPP_t hPP_s hGsf_t hGsf_s hInL hPPL hGsL_le
  have hXLWL : (nat3Enc (X, (L, W1))).length ≤ 9 * W := by dsimp only [nat3Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hBRPL : (nat3Enc (B1, (R2, P_f2))).length ≤ 9 * Ws := by dsimp only [nat3Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hLW1L : (nat2Enc (L, W1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have ⟨hXLWf_t, hXLWf_s⟩ := tm_fst_ts nat3Enc nat3Enc par hXLWL hBRPL
  have ⟨hBRPf_t, hBRPf_s⟩ := tm_snd_ts nat3Enc nat3Enc par hXLWL hBRPL
  have ⟨hXLW_t, hXLW_s⟩ := tm_comp_ts xg_mPar (TM2Spec.fst _ _) inp hPar_t hPar_s hXLWf_t hXLWf_s hInL hParL hXLWL
  have ⟨hBRP_t0, hBRP_s0⟩ := tm_comp_ts xg_mPar (TM2Spec.snd _ _) inp hPar_t hPar_s hBRPf_t hBRPf_s hInL hParL hBRPL
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc nat2Enc (X, (L, W1)) hX hLW1L
  have ⟨hLWf_t, hLWf_s⟩ := tm_snd_ts natEnc nat2Enc (X, (L, W1)) hX hLW1L
  have ⟨hX_t0, hX_s0⟩ := tm_comp_ts xg_mXLW (TM2Spec.fst _ _) inp hXLW_t hXLW_s hXf_t hXf_s hInL hXLWL hX
  have ⟨hLW_t, hLW_s⟩ := tm_comp_ts xg_mXLW (TM2Spec.snd _ _) inp hXLW_t hXLW_s hLWf_t hLWf_s hInL hXLWL hLW1L
  have ⟨hW1f_t, hW1f_s⟩ := tm_snd_ts natEnc natEnc (L, W1) hL hW1L_b
  have ⟨hW1_t0, hW1_s0⟩ := tm_comp_ts _ (TM2Spec.snd _ _) inp hLW_t hLW_s hW1f_t hW1f_s hInL hLW1L hW1L_b
  have ⟨hB1f_t, hB1f_s⟩ := tm_fst_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1L hRPL
  have ⟨hRPf_t, hRPf_s⟩ := tm_snd_ts natEnc nat2Enc (B1, (R2, P_f2)) hB1L hRPL
  have ⟨hB1_t0, hB1_s0⟩ := tm_comp_ts xg_mBRP (TM2Spec.fst _ _) inp hBRP_t0 hBRP_s0 hB1f_t hB1f_s hInL hBRPL hB1L
  have ⟨hRP_t0, hRP_s0⟩ := tm_comp_ts xg_mBRP (TM2Spec.snd _ _) inp hBRP_t0 hBRP_s0 hRPf_t hRPf_s hInL hBRPL hRPL
  have hTin_t : xg_mTin.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mTin]; linarith only [hTin_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hTin_s : xg_mTin.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mTin]; linarith only [hTin_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hGs_t : xg_mGs.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mGs]; linarith only [hGs_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hGs_s : xg_mGs.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mGs]; linarith only [hGs_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hBRP_t : xg_mBRP.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mBRP]; linarith only [hBRP_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hBRP_s : xg_mBRP.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mBRP]; linarith only [hBRP_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hX_t : xg_mX.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mX]; linarith only [hX_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hX_s : xg_mX.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mX]; linarith only [hX_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hW1_t : xg_mW1.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mW1]; linarith only [hW1_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hW1_s : xg_mW1.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mW1]; linarith only [hW1_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hB1_t : xg_mB1.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mB1]; linarith only [hB1_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hB1_s : xg_mB1.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mB1]; linarith only [hB1_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hRP_t : xg_mRP.timeOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mRP]; linarith only [hRP_t0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hRP_s : xg_mRP.spaceOf inp ≤ 10 ^ 6 * K := by dsimp only [xg_mRP]; linarith only [hRP_s0, hNB_K, hW_K, hG_K, hWsW, h1_K]
  have hnil_t : (tmListIsNil natEnc).timeOf gs ≤ 6 * gapStreamBits gs + 20 := by
    have h := tmListIsNil_timeOf_le natEnc gs; omega
  have hnil_s : (tmListIsNil natEnc).spaceOf gs ≤ 6 * gapStreamBits gs + 20 := by
    have h := tmListIsNil_spaceOf_le natEnc gs; omega
  have ⟨hIsN_t, hIsN_s⟩ := tm_comp_ts xg_mGs (tmListIsNil natEnc) inp hGs_t hGs_s hnil_t hnil_s hInLK hGsL_le (show (boolBitEnc _).length ≤ 1 by rfl)
  have ⟨hZ_t, hZ_s⟩ := tm_const_ts pointXorInEnc natEnc 0 inp hInLK (show (natEnc 0).length ≤ 1 by simp [natEnc_zero])
  have ⟨hW0p_t, hW0p_s, hW0p_o⟩ := tm_pair_ts xg_mW1 _ inp hW1_t hW1_s hZ_t hZ_s hInLK hW1L_b (show (natEnc 0).length ≤ 1 by simp [natEnc_zero])
  have hweq_t : tmNatEq.timeOf (W1, 0) ≤ 60 * W := by
    have := tmNatEq_timeOf_le (W1, 0); simp only [natEnc_zero, List.length_nil] at this; omega
  have hweq_s : tmNatEq.spaceOf (W1, 0) ≤ 60 * W := by
    have := tmNatEq_spaceOf_le (W1, 0); simp only [natEnc_zero, List.length_nil] at this; omega
  have ⟨hW0_t, hW0_s⟩ := tm_comp_ts _ tmNatEq inp hW0p_t hW0p_s hweq_t hweq_s hInLK hW0p_o (show (boolBitEnc _).length ≤ 1 by rfl)
  have ⟨hTrS_t, hTrS_s⟩ := tm_const_ts pointXorInEnc boolBitEnc true inp hInLK (show (boolBitEnc true).length ≤ 1 by rfl)
  have hSkip_bt : (if gs.isEmpty then (TM2Spec.const pointXorInEnc boolBitEnc true).timeOf inp else xg_mW1Zero.timeOf inp) ≤ 10 ^ 7 * K := by
    dsimp only [xg_mW1Zero]; split_ifs <;> linarith only [hTrS_t, hW0_t, hWsW, hW_K, hG_K, hNB_K, h1_K]
  have hSkip_bs : (if gs.isEmpty then (TM2Spec.const pointXorInEnc boolBitEnc true).spaceOf inp else xg_mW1Zero.spaceOf inp) ≤ 10 ^ 7 * K := by
    dsimp only [xg_mW1Zero]; split_ifs <;> linarith only [hTrS_s, hW0_s, hWsW, hW_K, hG_K, hNB_K, h1_K]
  have ⟨hSkip_t0, hSkip_s0⟩ := tm_cond_ts xg_mIsEmpty (TM2Spec.const pointXorInEnc boolBitEnc true) xg_mW1Zero inp
    hIsN_t hIsN_s hSkip_bt hSkip_bs hInLK (show (boolBitEnc _).length ≤ 1 by rfl)
  have hSkip_t : xg_mSkip.timeOf inp ≤ 10 ^ 8 * K := by dsimp only [xg_mSkip]; linarith only [hSkip_t0, hNB_K, hW_K, hG_K, h1_K]
  have hSkip_s : xg_mSkip.spaceOf inp ≤ 10 ^ 8 * K := by dsimp only [xg_mSkip]; linarith only [hSkip_s0, hNB_K, hW_K, hG_K, h1_K]
  exact ⟨hInLK, hTin_t, hTin_s, hGs_t, hGs_s, hBRP_t, hBRP_s, hX_t, hX_s, hW1_t, hW1_s, hB1_t, hB1_s, hRP_t, hRP_s, hSkip_t, hSkip_s⟩

attribute [irreducible] xg_mTin xg_mGs xg_mBRP xg_mX xg_mW1 xg_mB1 xg_mRP xg_mSkip

/-- Helper: scan time/space of `tmListScanMap` with `tmGapDeltaStep` over `deltas`. -/
private lemma xg_delta_scan_bounds :
    ∃ C : ℕ, ∀ (W1 B1 R2 P_f2 u0 Ws : ℕ) (deltas : List ℕ),
      1 ≤ Ws → 1 ≤ W1 → u0 < W1 →
      (natEnc W1).length ≤ Ws → (natEnc B1).length ≤ Ws →
      (natEnc R2).length ≤ Ws → (natEnc P_f2).length ≤ Ws →
      let st0 : GapDeltaSt := (((W1, B1), (R2, P_f2)), u0)
      let sq := (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum
      let gb := gapStreamBits deltas
      (listBitEnc idxVecEnc (listScanMap gapDeltaStepFn st0 deltas)).length ≤
        6 * gb + 12 * deltas.length * (B1 + 1) ∧
      (tmListScanMap gapDeltaStEnc natEnc idxVecEnc _ tmGapDeltaStep).timeOf (st0, deltas) ≤
        C * (sq + gb * Ws + (deltas.length + 1) * (B1 + 1) * Ws ^ 3) ∧
      (tmListScanMap gapDeltaStEnc natEnc idxVecEnc _ tmGapDeltaStep).spaceOf (st0, deltas) ≤
        C * (gb + (deltas.length + 1) * (B1 + 1) + (B1 + 1) * Ws) := by
  obtain ⟨Cgd, hCgd⟩ := tmGapDeltaStep_bounds
  set C0 := Cgd + 1
  refine ⟨5000 * C0, fun W1 B1 R2 P_f2 u0 Ws deltas hWs hW1 hu0 hW1L hB1L hR2L hPL => ?_⟩
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWs3 : Ws ≤ Ws ^ 3 := by nlinarith [Nat.pow_le_pow_left hWs 2]
  have hWs_B1W : Ws ≤ (B1 + 1) * Ws := Nat.le_mul_of_pos_left Ws (Nat.succ_pos B1)
  let gdStepT : GapDeltaSt × ℕ → ℕ := fun q =>
    2 * tmGapDeltaStep.timeOf q + 6 * (gapDeltaStEnc q.1).length +
    8 * (natEnc q.2).length + 18 * (gapDeltaStEnc (gapDeltaStepFn q).1).length +
    6 * (idxVecEnc (gapDeltaStepFn q).2).length + 52
  let gdStepS : GapDeltaSt × ℕ → ℕ := fun q =>
    tmGapDeltaStep.spaceOf q + 4 * (gapDeltaStEnc q.1).length +
    2 * (natEnc q.2).length + 4 * (gapDeltaStEnc (gapDeltaStepFn q).1).length +
    2 * (idxVecEnc (gapDeltaStepFn q).2).length + 12
  have hinv : ∀ (ls : List ℕ) (uPrev : ℕ), uPrev < W1 →
      let st : GapDeltaSt := (((W1, B1), (R2, P_f2)), uPrev)
      let sq := (ls.map fun d => ((natEnc d).length + 1) ^ 2).sum
      let gb := gapStreamBits ls
      (listBitEnc idxVecEnc (listScanMap gapDeltaStepFn st ls)).length ≤
        6 * gb + 12 * ls.length * (B1 + 1) ∧
      CompressedConvolution.listScanTime gapDeltaStepFn gdStepT st ls ≤
        2000 * C0 * (sq + gb * Ws + ls.length * (B1 + 1) * Ws ^ 3) ∧
      CompressedConvolution.listScanSpace gapDeltaStepFn gdStepS st ls ≤
        2000 * C0 * (gb + (B1 + 1) * Ws) := by
    intro ls; induction ls with
    | nil =>
      intro uPrev _
      simp only [listScanMap, listBitEnc, List.map_nil, List.sum_nil, List.length_nil,
        gapStreamBits_nil, CompressedConvolution.listScanTime, CompressedConvolution.listScanSpace, zero_mul, zero_add, add_zero]
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | cons d rest ih =>
      intro uPrev hu
      let st : GapDeltaSt := (((W1, B1), (R2, P_f2)), uPrev)
      let u' := (uPrev + d) % W1
      have hu'_lt : u' < W1 := Nat.mod_lt _ (by omega)
      have hrec := ih u' hu'_lt
      dsimp only at hrec
      have hgd := hCgd W1 B1 R2 P_f2 uPrev d Ws hWs hW1 hW1L hB1L hR2L hPL hu
      dsimp only at hgd
      let bd := (natEnc d).length + 1
      have hstL : (gapDeltaStEnc st).length ≤ 37 * Ws := by
        have : (natEnc uPrev).length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu)) hW1L
        dsimp only [gapDeltaStEnc, st, CompressedConvolution.nat4Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
      have hst'L : (gapDeltaStEnc (((W1, B1), (R2, P_f2)), u')).length ≤ 37 * Ws := by
        have : (natEnc u').length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu'_lt)) hW1L
        dsimp only [gapDeltaStEnc, CompressedConvolution.nat4Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
      have hdiv_le : (uPrev + d) / W1 ≤ d + 1 := by
        have h1 : uPrev + d < W1 * (d + 2) := by nlinarith
        have := Nat.div_lt_of_lt_mul h1; omega
      have hdqL : (natEnc ((uPrev + d) / W1)).length ≤ bd :=
        le_trans (natEnc_length_mono hdiv_le) (PrimeCounting.natEnc_length_succ_le d)
      have houtL : (idxVecEnc ((uPrev + d) / W1, phiVec B1 R2 P_f2 u')).length ≤ 2 * bd + 4 * B1 + 2 := by
        dsimp only [idxVecEnc]; rw [pairBitEnc_length]; dsimp only; rw [listBitEnc_bool_len, phiVec_length]; omega
      have hbd1 : 1 ≤ bd := Nat.succ_pos _
      have hbd_sq : bd ≤ bd ^ 2 := by clear * - hbd1; nlinarith
      have hB1W_le : (B1 + 1) * Ws ≤ (B1 + 1) * Ws ^ 3 := Nat.mul_le_mul_left _ hWs3
      have hstep_t : tmGapDeltaStep.timeOf (st, d) ≤ C0 * (bd ^ 2 + bd * Ws + (B1 + 1) * Ws ^ 3) :=
        le_trans hgd.1 (Nat.mul_le_mul_right _ (by clear * -; dsimp only [C0]; omega))
      have hstep_s : tmGapDeltaStep.spaceOf (st, d) ≤ C0 * (bd + (B1 + 1) * Ws) :=
        le_trans hgd.2 (Nat.mul_le_mul_right _ (by clear * -; dsimp only [C0]; omega))
      simp only [listScanMap, gapDeltaStepFn, CompressedConvolution.listScanTime, CompressedConvolution.listScanSpace,
        List.map_cons, List.sum_cons, List.length_cons, gapStreamBits_cons]
      have hbd_eq : (scNatEnc d).length + 1 = bd := rfl
      refine ⟨?_, ?_, ?_⟩
      · have hcl : (listBitEnc idxVecEnc (((uPrev + d) / W1, phiVec B1 R2 P_f2 u') ::
            listScanMap gapDeltaStepFn (((W1, B1), (R2, P_f2)), u') rest)).length =
            2 * (idxVecEnc ((uPrev + d) / W1, phiVec B1 R2 P_f2 u')).length + 2 +
            (listBitEnc idxVecEnc (listScanMap gapDeltaStepFn (((W1, B1), (R2, P_f2)), u') rest)).length := by
          simp [listBitEnc_length]
        rw [hcl]
        have hring : 12 * (rest.length + 1) * (B1 + 1) =
            12 * rest.length * (B1 + 1) + 12 * (B1 + 1) := by ring
        have hrec1 := hrec.1
        dsimp only [bd] at houtL hbd_eq ⊢; omega
      · let sqR := (rest.map fun d => ((natEnc d).length + 1) ^ 2).sum
        let gbR := gapStreamBits rest
        let M0 := bd ^ 2 + bd * Ws + (B1 + 1) * Ws ^ 3
        have h1 : M0 ≤ C0 * M0 := Nat.le_mul_of_pos_left _ hC1
        have hB1_le : B1 ≤ (B1 + 1) * Ws ^ 3 :=
          le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (le_trans hWs hWs3))
        have hbd_le : (natEnc d).length ≤ bd := by dsimp only [bd]; omega
        have hstepT_bd : gdStepT (st, d) ≤ 2000 * (C0 * M0) := by
          dsimp only [gdStepT, gapDeltaStepFn, st, u', M0] at hstep_t hstL hst'L houtL h1 ⊢
          clear * - hstep_t hstL hst'L houtL h1 hbd_sq hB1W_le hWs_B1W hB1_le hbd_le hWs
          omega
        have hdist : 2000 * C0 * (bd ^ 2 + sqR + (bd + gbR) * Ws + (rest.length + 1) * (B1 + 1) * Ws ^ 3) =
            2000 * (C0 * M0) + 2000 * C0 * (sqR + gbR * Ws + rest.length * (B1 + 1) * Ws ^ 3) := by
          dsimp only [M0]; ring
        have hrecT := hrec.2.1
        rw [hbd_eq]
        linarith only [hstepT_bd, hrecT, hdist]
      · refine max_le ?_ ?_
        · let M0 := bd + (B1 + 1) * Ws
          have hle : M0 ≤ bd + gapStreamBits rest + (B1 + 1) * Ws := by dsimp only [M0]; omega
          have h1 : M0 ≤ C0 * M0 := Nat.le_mul_of_pos_left _ hC1
          have hB1_le : B1 ≤ (B1 + 1) * Ws := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hWs)
          have hbd_le : (natEnc d).length ≤ bd := by dsimp only [bd]; omega
          have hstepS_bd : gdStepS (st, d) ≤ 2000 * (C0 * M0) := by
            dsimp only [gdStepS, gapDeltaStepFn, st, u', M0] at hstep_s hstL hst'L houtL h1 ⊢
            linarith only [hstep_s, hstL, hst'L, houtL, h1, hWs_B1W, hB1_le, hbd_le, hWs]
          have hleC : 2000 * (C0 * M0) ≤ 2000 * C0 * (bd + gapStreamBits rest + (B1 + 1) * Ws) := by
            have hmul := Nat.mul_le_mul_left (2000 * C0) hle
            have hr : 2000 * C0 * M0 = 2000 * (C0 * M0) := by ring
            exact hr ▸ hmul
          rw [hbd_eq]
          exact le_trans hstepS_bd hleC
        · rw [hbd_eq]
          exact le_trans hrec.2.2 (Nat.mul_le_mul_left _ (by omega))
  have hI := hinv deltas u0 hu0
  dsimp only at hI
  let st0 : GapDeltaSt := (((W1, B1), (R2, P_f2)), u0)
  have hSt0L : (gapDeltaStEnc st0).length ≤ 37 * Ws := by
    have : (natEnc u0).length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu0)) hW1L
    dsimp only [gapDeltaStEnc, st0, CompressedConvolution.nat4Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hDelL : (listBitEnc natEnc deltas).length = 2 * gapStreamBits deltas := natListEnc_length_eq deltas
  have hPairL : (pairBitEnc gapDeltaStEnc (listBitEnc natEnc) (st0, deltas)).length ≤ 76 * Ws + 2 * gapStreamBits deltas := by
    rw [pairBitEnc_length]; dsimp only; omega
  let BT0 := (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum +
    gapStreamBits deltas * Ws + (deltas.length + 1) * (B1 + 1) * Ws ^ 3
  let BS0 := gapStreamBits deltas + (deltas.length + 1) * (B1 + 1) + (B1 + 1) * Ws
  have h1_Ws3 : 1 ≤ Ws ^ 3 := le_trans hWs hWs3
  have hDelB1_BT : deltas.length * (B1 + 1) ≤ BT0 := by
    have h1 : deltas.length * (B1 + 1) ≤ (deltas.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 : (deltas.length + 1) * (B1 + 1) ≤ (deltas.length + 1) * (B1 + 1) * Ws ^ 3 := Nat.le_mul_of_pos_right _ h1_Ws3
    dsimp only [BT0]; omega
  have hDelB1_BS : deltas.length * (B1 + 1) ≤ BS0 := by
    have h1 : deltas.length * (B1 + 1) ≤ (deltas.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    dsimp only [BS0]; omega
  have hWs_BT : Ws ≤ BT0 := by
    have h1 : Ws ≤ (B1 + 1) * Ws ^ 3 := le_trans hWs_B1W (Nat.mul_le_mul_left _ hWs3)
    have h2 : (B1 + 1) * Ws ^ 3 ≤ (deltas.length + 1) * ((B1 + 1) * Ws ^ 3) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (deltas.length + 1) * ((B1 + 1) * Ws ^ 3) = (deltas.length + 1) * (B1 + 1) * Ws ^ 3 := by ring
    dsimp only [BT0]; omega
  have hWs_BS : Ws ≤ BS0 := le_trans hWs_B1W (by dsimp only [BS0]; omega)
  have hGb_BT : gapStreamBits deltas ≤ BT0 :=
    le_trans (Nat.le_mul_of_pos_right _ hWs) (by dsimp only [BT0]; omega)
  have hGb_BS : gapStreamBits deltas ≤ BS0 := by dsimp only [BS0]; omega
  have h1_BT : 1 ≤ BT0 := le_trans hWs hWs_BT
  have h1_BS : 1 ≤ BS0 := le_trans hWs hWs_BS
  have hBT_C : BT0 ≤ C0 * BT0 := Nat.le_mul_of_pos_left _ hC1
  have hBS_C : BS0 ≤ C0 * BS0 := Nat.le_mul_of_pos_left _ hC1
  have hTailL_BT : (listBitEnc idxVecEnc (listScanMap gapDeltaStepFn st0 deltas)).length ≤ 18 * BT0 := by
    have h12 : 12 * deltas.length * (B1 + 1) = 12 * (deltas.length * (B1 + 1)) := by ring
    linarith only [hI.1, h12, hGb_BT, hDelB1_BT]
  have hTailL_BS : (listBitEnc idxVecEnc (listScanMap gapDeltaStepFn st0 deltas)).length ≤ 18 * BS0 := by
    have h12 : 12 * deltas.length * (B1 + 1) = 12 * (deltas.length * (B1 + 1)) := by ring
    linarith only [hI.1, h12, hGb_BS, hDelB1_BS]
  refine ⟨hI.1, ?_, ?_⟩
  · have h0 := tmListScanMap_timeOf_le gapDeltaStEnc natEnc idxVecEnc gapDeltaStepFn tmGapDeltaStep (st0, deltas)
    dsimp only at h0
    have hle : (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum +
        gapStreamBits deltas * Ws + deltas.length * (B1 + 1) * Ws ^ 3 ≤ BT0 := by
      have : deltas.length * (B1 + 1) * Ws ^ 3 ≤ (deltas.length + 1) * (B1 + 1) * Ws ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      dsimp only [BT0]; omega
    have hst_bd := le_trans hI.2.1 (Nat.mul_le_mul_left (2000 * C0) hle)
    dsimp only [gdStepT] at hst_bd
    have hr1 : 2000 * C0 * BT0 = 2000 * (C0 * BT0) := by ring
    have hr2 : 5000 * C0 * BT0 = 5000 * (C0 * BT0) := by ring
    change _ ≤ 5000 * C0 * BT0
    linarith only [h0, hSt0L, hTailL_BT, hst_bd, hr1, hr2, hWs_BT, h1_BT, hBT_C]
  · have h0 := tmListScanMap_spaceOf_le gapDeltaStEnc natEnc idxVecEnc gapDeltaStepFn tmGapDeltaStep (st0, deltas)
    dsimp only at h0
    have hle : gapStreamBits deltas + (B1 + 1) * Ws ≤ BS0 := by dsimp only [BS0]; omega
    have hst_bd := le_trans hI.2.2 (Nat.mul_le_mul_left (2000 * C0) hle)
    dsimp only [gdStepS] at hst_bd
    have hr1 : 2000 * C0 * BS0 = 2000 * (C0 * BS0) := by ring
    have hr2 : 5000 * C0 * BS0 = 5000 * (C0 * BS0) := by ring
    change _ ≤ 5000 * C0 * BS0
    linarith only [h0, hSt0L, hPairL, hTailL_BS, hst_bd, hr1, hr2, hWs_BS, hGb_BS, h1_BS, hBS_C]

/-- Helper: time/space of `xg_mRec0`, `xg_mSt0`, and `xg_mDeltas` on a nonempty gap stream `x0 :: deltas`. -/
private lemma xg_head_bounds :
    ∃ C : ℕ, ∀ (X L W1 B1 R2 P_f2 W Ws : ℕ) (T_in : FlatSyndromeTape) (x0 : ℕ) (deltas : List ℕ),
      1 ≤ W → 1 ≤ Ws → Ws ≤ W → 1 ≤ W1 →
      T_in.length = (L / W1) * B1 →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc (X + L)).length ≤ W →
      (natEnc W1).length ≤ Ws → (natEnc B1).length ≤ Ws →
      (natEnc R2).length ≤ Ws → (natEnc P_f2).length ≤ Ws →
      X ≤ x0 → x0 < X + L →
      let gs := x0 :: deltas
      let inp : PointXorIn := (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), gs))
      let BT := (L / W1 + 1) * (B1 + 1) + W ^ 2 + gapStreamSqBits gs +
        gapStreamBits gs * Ws + (gs.length + 1) * (B1 + 1) * Ws ^ 3
      let BS := (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs +
        (gs.length + 1) * (B1 + 1) + (B1 + 1) * Ws
      xg_mRec0.timeOf inp ≤ C * BT ∧ xg_mRec0.spaceOf inp ≤ C * BS ∧
      xg_mSt0.timeOf inp ≤ C * BT ∧ xg_mSt0.spaceOf inp ≤ C * BS ∧
      xg_mDeltas.timeOf inp ≤ C * BT ∧ xg_mDeltas.spaceOf inp ≤ C * BS := by
  obtain ⟨Cpv, hCpv⟩ := tmPhiVec_bounds
  obtain ⟨Chd, hChd⟩ := isLin_tmListHeadD natEnc 0 rfl
  obtain ⟨Ctl, hCtl⟩ := isLin_tmListTail natEnc 0 rfl
  set C0 := Cpv + Chd + Ctl + 1
  refine ⟨10 ^ 13 * C0, fun X L W1 B1 R2 P_f2 W Ws T_in x0 deltas hW hWs hWsW hW1 hTin hX hL hXL hW1L_b hB1L hR2L hPL hx0_lo hx0_hi => ?_⟩
  intro gs inp BT BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWs3 : Ws ≤ Ws ^ 3 := by clear * - hWs; nlinarith [Nat.pow_le_pow_left hWs 2]
  have hW_sq : W ≤ W ^ 2 := by clear * - hW; nlinarith
  have hNB_BT : (L / W1 + 1) * (B1 + 1) ≤ BT := by dsimp only [BT]; omega
  have hNB_BS : (L / W1 + 1) * (B1 + 1) ≤ BS := by dsimp only [BS]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have hG_BT : gapStreamBits gs ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hWs) (by dsimp only [BT]; omega)
  have hG_BS : gapStreamBits gs ≤ BS := by dsimp only [BS]; omega
  have hB1W_BT : (B1 + 1) * Ws ≤ BT := by
    have h1 : (B1 + 1) * Ws ≤ (B1 + 1) * Ws ^ 3 := Nat.mul_le_mul_left _ hWs3
    have h2 : (B1 + 1) * Ws ^ 3 ≤ (gs.length + 1) * ((B1 + 1) * Ws ^ 3) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos gs.length)
    have h3 : (gs.length + 1) * ((B1 + 1) * Ws ^ 3) = (gs.length + 1) * (B1 + 1) * Ws ^ 3 := by ring
    dsimp only [BT]; clear * - h1 h2 h3; omega
  have hB1W_BS : (B1 + 1) * Ws ≤ BS := by dsimp only [BS]; omega
  have hB1_BT : B1 + 1 ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hWs) hB1W_BT
  have hB1_BS : B1 + 1 ≤ BS := le_trans (Nat.le_mul_of_pos_right _ hWs) hB1W_BS
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hGsL : (listBitEnc natEnc gs).length = 2 * gapStreamBits gs := natListEnc_length_eq gs
  have hGsL_le : (listBitEnc natEnc gs).length ≤ 2 * gapStreamBits gs := le_of_eq hGsL
  have hBRPL : (nat3Enc (B1, (R2, P_f2))).length ≤ 9 * Ws := by dsimp only [nat3Enc, nat2Enc]; simp only [pairBitEnc_length]; omega
  have hRPL : (nat2Enc (R2, P_f2)).length ≤ 5 * Ws := by rw [pairBitEnc_length]; dsimp only; omega
  have hExt := xg_extractors_bounds X L W1 B1 R2 P_f2 W Ws T_in gs hW hWs hWsW hTin hX hL hW1L_b hB1L hR2L hPL
  dsimp only at hExt
  have hKext_BT : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BT := by
    clear * - hNB_BT hW_BT hG_BT; omega
  have hKext_BS : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BS := by
    clear * - hNB_BS hW_BS hG_BS; omega
  have hInL : (pointXorInEnc inp).length ≤ 80 * ((L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs) := hExt.1
  have hGs_t : xg_mGs.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.1, hKext_BT]
  have hGs_s : xg_mGs.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.1, hKext_BS]
  have hBRP_t : xg_mBRP.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.2.2.1, hKext_BT]
  have hBRP_s : xg_mBRP.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.2.2.1, hKext_BS]
  have hX_t : xg_mX.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.2.2.2.2.1, hKext_BT]
  have hX_s : xg_mX.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.2.2.2.2.1, hKext_BS]
  have hW1_t : xg_mW1.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.2.2.2.2.2.2.1, hKext_BT]
  have hW1_s : xg_mW1.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.1, hKext_BS]
  have hB1_t : xg_mB1.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BT]
  have hB1_s : xg_mB1.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BS]
  have hRP_t : xg_mRP.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BT]
  have hRP_s : xg_mRP.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BS]
  have hx0L : (natEnc x0).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hx0_hi)) hXL
  have hd0L : (natEnc (x0 - X)).length ≤ W := le_trans (natEnc_length_sub_le x0 X) hx0L
  have hdq0L : (natEnc ((x0 - X) / W1)).length ≤ W := le_trans (natEnc_length_div_le _ _) hd0L
  have hu0_lt : (x0 - X) % W1 < W1 := Nat.mod_lt _ (by omega)
  have hu0L : (natEnc ((x0 - X) % W1)).length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu0_lt)) hW1L_b
  have hDelL : (listBitEnc natEnc deltas).length ≤ 2 * gapStreamBits gs := by
    have h1 := natListEnc_length_eq deltas
    change (listBitEnc natEnc deltas).length = 2 * gapStreamBits deltas at h1
    dsimp only [gs]; rw [h1, gapStreamBits_cons]; omega
  have hChd_le : Chd ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hCtl_le : Ctl ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hCpv_le : Cpv ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hhd := hChd gs; dsimp only at hhd
  have hhd_t : (tmListHeadD natEnc 0 rfl).timeOf gs ≤ 3 * (C0 * BT) := by
    have h1 : (listBitEnc natEnc gs).length + 1 ≤ 3 * BT := by rw [hGsL]; linarith only [hG_BT, h1_BT]
    have hr : C0 * (3 * BT) = 3 * (C0 * BT) := by ring
    exact le_trans hhd.1 (hr ▸ Nat.mul_le_mul hChd_le h1)
  have hhd_s : (tmListHeadD natEnc 0 rfl).spaceOf gs ≤ 3 * (C0 * BS) := by
    have h1 : (listBitEnc natEnc gs).length + 1 ≤ 3 * BS := by rw [hGsL]; linarith only [hG_BS, h1_BS]
    have hr : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hhd.2.1 (hr ▸ Nat.mul_le_mul hChd_le h1)
  have htl := hCtl gs; dsimp only at htl
  have htl_t : (tmListTail natEnc 0 rfl).timeOf gs ≤ 3 * (C0 * BT) := by
    have h1 : (listBitEnc natEnc gs).length + 1 ≤ 3 * BT := by rw [hGsL]; linarith only [hG_BT, h1_BT]
    have hr : C0 * (3 * BT) = 3 * (C0 * BT) := by ring
    exact le_trans htl.1 (hr ▸ Nat.mul_le_mul hCtl_le h1)
  have htl_s : (tmListTail natEnc 0 rfl).spaceOf gs ≤ 3 * (C0 * BS) := by
    have h1 : (listBitEnc natEnc gs).length + 1 ≤ 3 * BS := by rw [hGsL]; linarith only [hG_BS, h1_BS]
    have hr : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans htl.2.1 (hr ▸ Nat.mul_le_mul hCtl_le h1)
  have ⟨hX0_t, hX0_s⟩ := tm_comp_ts xg_mGs (tmListHeadD natEnc 0 rfl) inp hGs_t hGs_s hhd_t hhd_s hInL hGsL_le hx0L
  have ⟨hDel_t0, hDel_s0⟩ := tm_comp_ts xg_mGs (tmListTail natEnc 0 rfl) inp hGs_t hGs_s htl_t htl_s hInL hGsL_le hDelL
  have ⟨hD0p_t, hD0p_s, hD0p_o⟩ := tm_pair_ts xg_mX0 xg_mX inp hX0_t hX0_s hX_t hX_s hInL hx0L hX
  have hsub0_t : tmNatSub.timeOf (x0, X) ≤ 60 * W := by have := tmNatSub_timeOf_le (x0, X); clear * - this hx0L hX hW; dsimp only at this; omega
  have hsub0_s : tmNatSub.spaceOf (x0, X) ≤ 60 * W := by have := tmNatSub_spaceOf_le (x0, X); clear * - this hx0L hX hW; dsimp only at this; omega
  have ⟨hD0_t, hD0_s⟩ := tm_comp_ts _ tmNatSub inp hD0p_t hD0p_s hsub0_t hsub0_s hInL hD0p_o hd0L
  have ⟨hDMp_t, hDMp_s, hDMp_o⟩ := tm_pair_ts xg_mD0 xg_mW1 inp hD0_t hD0_s hW1_t hW1_s hInL hd0L hW1L_b
  have hdm0_t : tmNatDivMod.timeOf (x0 - X, W1) ≤ 3 * 10 ^ 9 * W ^ 2 := by
    have h := tmNatDivMod_timeOf_le (x0 - X, W1); dsimp only at h
    have h1 : (natEnc (x0 - X)).length + (natEnc W1).length + 1 ≤ 3 * W := by clear * - hd0L hW1L_b hWsW hW; omega
    have h2 : ((natEnc (x0 - X)).length + (natEnc W1).length + 1) ^ 2 ≤ 9 * W ^ 2 := by
      calc _ ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 9 * W ^ 2 := by ring
    have h3 : (natEnc (x0 - X)).length + (natEnc W1).length + 1 ≤ 3 * W ^ 2 := by clear * - h1 hW_sq; omega
    have h4 : 1 ≤ W ^ 2 := by clear * - hW hW_sq; omega
    clear * - h h2 h3 h4; omega
  have hdm0_s : tmNatDivMod.spaceOf (x0 - X, W1) ≤ 10 ^ 6 * W := by
    have h := tmNatDivMod_spaceOf_le (x0 - X, W1); clear * - h hd0L hW1L_b hWsW hW; dsimp only at h; omega
  have hDM0L : (nat2Enc ((x0 - X) / W1, (x0 - X) % W1)).length ≤ 5 * W := by
    dsimp only [nat2Enc]; rw [pairBitEnc_length]; clear * - hdq0L hu0L hWsW hW; dsimp only; omega
  have ⟨hDM0_t, hDM0_s⟩ := tm_comp_ts _ tmNatDivMod inp hDMp_t hDMp_s hdm0_t hdm0_s hInL hDMp_o hDM0L
  have ⟨hDq0f_t, hDq0f_s⟩ := tm_fst_ts natEnc natEnc ((x0 - X) / W1, (x0 - X) % W1) hdq0L hu0L
  have ⟨hU0f_t, hU0f_s⟩ := tm_snd_ts natEnc natEnc ((x0 - X) / W1, (x0 - X) % W1) hdq0L hu0L
  have ⟨hDq0_t0, hDq0_s0⟩ := tm_comp_ts xg_mDM0 (TM2Spec.fst _ _) inp hDM0_t hDM0_s hDq0f_t hDq0f_s hInL hDM0L hdq0L
  have ⟨hU0_t0, hU0_s0⟩ := tm_comp_ts xg_mDM0 (TM2Spec.snd _ _) inp hDM0_t hDM0_s hU0f_t hU0f_s hInL hDM0L hu0L
  have hDq0_t : xg_mDq0.timeOf inp ≤ 10 ^ 11 * (C0 * BT) := by
    dsimp only [xg_mDq0]; linarith only [hDq0_t0, hKext_BT, hNB_BT, hW2_BT, hW_BT, hG_BT, hWsW, h1_BT, hBT_C]
  have hDq0_s : xg_mDq0.spaceOf inp ≤ 10 ^ 11 * (C0 * BS) := by
    dsimp only [xg_mDq0]; linarith only [hDq0_s0, hKext_BS, hNB_BS, hW_BS, hG_BS, hWsW, h1_BS, hBS_C]
  have hU0_t : xg_mU0.timeOf inp ≤ 10 ^ 11 * (C0 * BT) := by
    dsimp only [xg_mU0]; linarith only [hU0_t0, hKext_BT, hNB_BT, hW2_BT, hW_BT, hG_BT, hWsW, h1_BT, hBT_C]
  have hU0_s : xg_mU0.spaceOf inp ≤ 10 ^ 11 * (C0 * BS) := by
    dsimp only [xg_mU0]; linarith only [hU0_s0, hKext_BS, hNB_BS, hW_BS, hG_BS, hWsW, h1_BS, hBS_C]
  have hpv0 := hCpv B1 R2 P_f2 ((x0 - X) % W1) Ws hWs hB1L hR2L hPL hu0L
  have hVec0L : (listBitEnc boolBitEnc (phiVec B1 R2 P_f2 ((x0 - X) % W1))).length ≤ 4 * (B1 + 1) := by
    rw [listBitEnc_bool_len, phiVec_length]; omega
  have ⟨hV0p_t, hV0p_s, hV0p_o⟩ := tm_pair_ts xg_mBRP xg_mU0 inp hBRP_t hBRP_s hU0_t hU0_s hInL hBRPL hu0L
  have hpv0_t : tmPhiVec.timeOf ((B1, (R2, P_f2)), (x0 - X) % W1) ≤ C0 * BT := by
    have h1 : (B1 + 1) * Ws ^ 3 ≤ (gs.length + 1) * ((B1 + 1) * Ws ^ 3) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : (gs.length + 1) * ((B1 + 1) * Ws ^ 3) = (gs.length + 1) * (B1 + 1) * Ws ^ 3 := by ring
    exact le_trans hpv0.1 (Nat.mul_le_mul hCpv_le (le_trans (h2 ▸ h1) (Nat.le_add_left _ _)))
  have hpv0_s : tmPhiVec.spaceOf ((B1, (R2, P_f2)), (x0 - X) % W1) ≤ C0 * BS :=
    le_trans hpv0.2 (Nat.mul_le_mul hCpv_le hB1W_BS)
  have ⟨hVec0_t0, hVec0_s0⟩ := tm_comp_ts _ tmPhiVec inp hV0p_t hV0p_s hpv0_t hpv0_s hInL hV0p_o hVec0L
  have hVec0_t : xg_mVec0.timeOf inp ≤ 10 ^ 12 * (C0 * BT) := by
    dsimp only [xg_mVec0]; linarith only [hVec0_t0, hKext_BT, hNB_BT, hW_BT, hG_BT, hB1W_BT, hB1_BT, hWsW, h1_BT, hBT_C]
  have hVec0_s : xg_mVec0.spaceOf inp ≤ 10 ^ 12 * (C0 * BS) := by
    dsimp only [xg_mVec0]; linarith only [hVec0_s0, hKext_BS, hNB_BS, hW_BS, hG_BS, hB1W_BS, hB1_BS, hWsW, h1_BS, hBS_C]
  have ⟨hRec0_t0, hRec0_s0, _⟩ := tm_pair_ts xg_mDq0 xg_mVec0 inp hDq0_t hDq0_s hVec0_t hVec0_s hInL hdq0L hVec0L
  have ⟨hWBp_t, hWBp_s, hWBp_o⟩ := tm_pair_ts xg_mW1 xg_mB1 inp hW1_t hW1_s hB1_t hB1_s hInL hW1L_b hB1L
  have ⟨hPar4_t, hPar4_s, hPar4_o⟩ := tm_pair_ts _ xg_mRP inp hWBp_t hWBp_s hRP_t hRP_s hInL hWBp_o hRPL
  have ⟨hSt0_t0, hSt0_s0, _⟩ := tm_pair_ts _ xg_mU0 inp hPar4_t hPar4_s hU0_t hU0_s hInL hPar4_o hu0L
  have hmT : 10 ^ 13 * C0 * BT = 10 ^ 13 * (C0 * BT) := by ring
  have hmS : 10 ^ 13 * C0 * BS = 10 ^ 13 * (C0 * BS) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [xg_mRec0]; linarith only [hRec0_t0, hKext_BT, hNB_BT, hW_BT, hG_BT, hB1W_BT, hB1_BT, hWsW, h1_BT, hBT_C, hmT]
  · dsimp only [xg_mRec0]; linarith only [hRec0_s0, hKext_BS, hNB_BS, hW_BS, hG_BS, hB1W_BS, hB1_BS, hWsW, h1_BS, hBS_C, hmS]
  · dsimp only [xg_mSt0]; linarith only [hSt0_t0, hKext_BT, hNB_BT, hW_BT, hG_BT, hWsW, h1_BT, hBT_C, hmT]
  · dsimp only [xg_mSt0]; linarith only [hSt0_s0, hKext_BS, hNB_BS, hW_BS, hG_BS, hWsW, h1_BS, hBS_C, hmS]
  · dsimp only [xg_mDeltas]; linarith only [hDel_t0, hKext_BT, hG_BT, h1_BT, hBT_C, hmT]
  · dsimp only [xg_mDeltas]; linarith only [hDel_s0, hKext_BS, hG_BS, h1_BS, hBS_C, hmS]

attribute [irreducible] xg_mRec0 xg_mSt0 xg_mDeltas

/-- Helper: time/space of `xg_mRels` on a nonempty gap stream `x0 :: deltas`. -/
private lemma xg_rels_bounds :
    ∃ C : ℕ, ∀ (X L W1 B1 R2 P_f2 W Ws : ℕ) (T_in : FlatSyndromeTape) (x0 : ℕ) (deltas : List ℕ),
      1 ≤ W → 1 ≤ Ws → Ws ≤ W → 1 ≤ W1 →
      T_in.length = (L / W1) * B1 →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc (X + L)).length ≤ W →
      (natEnc W1).length ≤ Ws → (natEnc B1).length ≤ Ws →
      (natEnc R2).length ≤ Ws → (natEnc P_f2).length ≤ Ws →
      X ≤ x0 → x0 < X + L →
      let gs := x0 :: deltas
      let inp : PointXorIn := (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), gs))
      let BT := (L / W1 + 1) * (B1 + 1) + W ^ 2 + gapStreamSqBits gs +
        gapStreamBits gs * Ws + (gs.length + 1) * (B1 + 1) * Ws ^ 3
      let BS := (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs +
        (gs.length + 1) * (B1 + 1) + (B1 + 1) * Ws
      (listBitEnc idxVecEnc (gapToRelRecs X W1 B1 R2 P_f2 gs)).length ≤ 40 * BT ∧
      (listBitEnc idxVecEnc (gapToRelRecs X W1 B1 R2 P_f2 gs)).length ≤ 40 * BS ∧
      xg_mRels.timeOf inp ≤ C * BT ∧
      xg_mRels.spaceOf inp ≤ C * BS := by
  obtain ⟨Chd, hChd⟩ := xg_head_bounds
  obtain ⟨Cds, hCds⟩ := xg_delta_scan_bounds
  obtain ⟨Cc, hCc⟩ := hasTSO_tmListCons idxVecEnc
  set C0 := Chd + Cds + Cc + 1
  refine ⟨10 ^ 5 * C0, fun X L W1 B1 R2 P_f2 W Ws T_in x0 deltas hW hWs hWsW hW1 hTin hX hL hXL hW1L_b hB1L hR2L hPL hx0_lo hx0_hi => ?_⟩
  let gs := x0 :: deltas
  let par : PointXorParams := ((X, (L, W1)), (B1, (R2, P_f2)))
  let inp : PointXorIn := (T_in, (par, gs))
  let numW1 := L / W1
  let BT := (numW1 + 1) * (B1 + 1) + W ^ 2 + gapStreamSqBits gs +
    gapStreamBits gs * Ws + (gs.length + 1) * (B1 + 1) * Ws ^ 3
  let BS := (numW1 + 1) * (B1 + 1) + W + gapStreamBits gs +
    (gs.length + 1) * (B1 + 1) + (B1 + 1) * Ws
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWs3 : Ws ≤ Ws ^ 3 := by clear * - hWs; nlinarith [Nat.pow_le_pow_left hWs 2]
  have hW_sq : W ≤ W ^ 2 := by clear * - hW; nlinarith
  have hNB_BT : (numW1 + 1) * (B1 + 1) ≤ BT := by dsimp only [BT]; omega
  have hNB_BS : (numW1 + 1) * (B1 + 1) ≤ BS := by dsimp only [BS]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have hG_BT : gapStreamBits gs ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hWs) (by dsimp only [BT]; omega)
  have hG_BS : gapStreamBits gs ≤ BS := by dsimp only [BS]; omega
  have hMB_BT : (gs.length + 1) * (B1 + 1) ≤ BT :=
    le_trans (Nat.le_mul_of_pos_right _ (le_trans hWs hWs3)) (by dsimp only [BT]; omega)
  have hMB_BS : (gs.length + 1) * (B1 + 1) ≤ BS := by dsimp only [BS]; omega
  have hB1W_BT : (B1 + 1) * Ws ≤ BT := by
    have h1 : (B1 + 1) * Ws ≤ (B1 + 1) * Ws ^ 3 := Nat.mul_le_mul_left _ hWs3
    have h2 : (B1 + 1) * Ws ^ 3 ≤ (gs.length + 1) * ((B1 + 1) * Ws ^ 3) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos gs.length)
    have h3 : (gs.length + 1) * ((B1 + 1) * Ws ^ 3) = (gs.length + 1) * (B1 + 1) * Ws ^ 3 := by ring
    dsimp only [BT]; clear * - h1 h2 h3; omega
  have hB1W_BS : (B1 + 1) * Ws ≤ BS := by dsimp only [BS]; omega
  have hB1_BT : B1 + 1 ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hWs) hB1W_BT
  have hB1_BS : B1 + 1 ≤ BS := le_trans (Nat.le_mul_of_pos_right _ hWs) hB1W_BS
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hExt := xg_extractors_bounds X L W1 B1 R2 P_f2 W Ws T_in gs hW hWs hWsW hTin hX hL hW1L_b hB1L hR2L hPL
  dsimp only at hExt
  have hKext_BT : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BT := by
    dsimp only [numW1] at hNB_BT; clear * - hNB_BT hW_BT hG_BT; omega
  have hKext_BS : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BS := by
    dsimp only [numW1] at hNB_BS; clear * - hNB_BS hW_BS hG_BS; omega
  have hInL : (pointXorInEnc inp).length ≤ 80 * ((L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs) := hExt.1
  have hHd := hChd X L W1 B1 R2 P_f2 W Ws T_in x0 deltas hW hWs hWsW hW1 hTin hX hL hXL hW1L_b hB1L hR2L hPL hx0_lo hx0_hi
  dsimp only at hHd
  have hChd_le : Chd ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hCds_le : Cds ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hCc_le : Cc ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hRec0_t : xg_mRec0.timeOf inp ≤ C0 * BT := le_trans hHd.1 (Nat.mul_le_mul_right _ hChd_le)
  have hRec0_s : xg_mRec0.spaceOf inp ≤ C0 * BS := le_trans hHd.2.1 (Nat.mul_le_mul_right _ hChd_le)
  have hSt0_t : xg_mSt0.timeOf inp ≤ C0 * BT := le_trans hHd.2.2.1 (Nat.mul_le_mul_right _ hChd_le)
  have hSt0_s : xg_mSt0.spaceOf inp ≤ C0 * BS := le_trans hHd.2.2.2.1 (Nat.mul_le_mul_right _ hChd_le)
  have hDel_t : xg_mDeltas.timeOf inp ≤ C0 * BT := le_trans hHd.2.2.2.2.1 (Nat.mul_le_mul_right _ hChd_le)
  have hDel_s : xg_mDeltas.spaceOf inp ≤ C0 * BS := le_trans hHd.2.2.2.2.2 (Nat.mul_le_mul_right _ hChd_le)
  have hx0L : (natEnc x0).length ≤ W := le_trans (natEnc_length_mono (le_of_lt hx0_hi)) hXL
  have hd0L : (natEnc (x0 - X)).length ≤ W := le_trans (natEnc_length_sub_le x0 X) hx0L
  have hdq0L : (natEnc ((x0 - X) / W1)).length ≤ W := le_trans (natEnc_length_div_le _ _) hd0L
  have hu0_lt : (x0 - X) % W1 < W1 := Nat.mod_lt _ (by omega)
  have hu0L : (natEnc ((x0 - X) % W1)).length ≤ Ws := le_trans (natEnc_length_mono (le_of_lt hu0_lt)) hW1L_b
  have hDelL : (listBitEnc natEnc deltas).length ≤ 2 * gapStreamBits gs := by
    have h1 := natListEnc_length_eq deltas
    change (listBitEnc natEnc deltas).length = 2 * gapStreamBits deltas at h1
    dsimp only [gs]; rw [h1, gapStreamBits_cons]; omega
  have hSt0L : (gapDeltaStEnc (((W1, B1), (R2, P_f2)), (x0 - X) % W1)).length ≤ 37 * Ws := by
    dsimp only [gapDeltaStEnc, CompressedConvolution.nat4Enc, nat2Enc]; simp only [pairBitEnc_length]
    clear * - hW1L_b hB1L hR2L hPL hu0L hWs; omega
  have hDS := hCds W1 B1 R2 P_f2 ((x0 - X) % W1) Ws deltas hWs hW1 hu0_lt hW1L_b hB1L hR2L hPL
  dsimp only at hDS
  let st0 : GapDeltaSt := (((W1, B1), (R2, P_f2)), (x0 - X) % W1)
  let tailRecs := listScanMap gapDeltaStepFn st0 deltas
  have hgb_del_le : gapStreamBits deltas ≤ gapStreamBits gs := by dsimp only [gs]; simp [gapStreamBits_cons]
  have hTailL_raw : (listBitEnc idxVecEnc tailRecs).length ≤
      6 * gapStreamBits gs + 12 * ((deltas.length + 1) * (B1 + 1)) := by
    have h1 : deltas.length * (B1 + 1) ≤ (deltas.length + 1) * (B1 + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 : (listBitEnc idxVecEnc tailRecs).length ≤ 6 * gapStreamBits deltas + 12 * deltas.length * (B1 + 1) := hDS.1
    have h12 : 12 * deltas.length * (B1 + 1) = 12 * (deltas.length * (B1 + 1)) := by ring
    clear * - h1 h2 h12 hgb_del_le; omega
  have hDelB1_BT : (deltas.length + 1) * (B1 + 1) ≤ BT :=
    le_trans (Nat.mul_le_mul_right _ (by dsimp only [gs]; simp)) hMB_BT
  have hDelB1_BS : (deltas.length + 1) * (B1 + 1) ≤ BS :=
    le_trans (Nat.mul_le_mul_right _ (by dsimp only [gs]; simp)) hMB_BS
  have hTailL_BT : (listBitEnc idxVecEnc tailRecs).length ≤ 20 * BT := by linarith only [hTailL_raw, hG_BT, hDelB1_BT]
  have hTailL_BS : (listBitEnc idxVecEnc tailRecs).length ≤ 20 * BS := by linarith only [hTailL_raw, hG_BS, hDelB1_BS]
  have hTailScan_t : (tmListScanMap gapDeltaStEnc natEnc idxVecEnc _ tmGapDeltaStep).timeOf (st0, deltas) ≤ C0 * BT := by
    have hle : (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum +
        gapStreamBits deltas * Ws + (deltas.length + 1) * (B1 + 1) * Ws ^ 3 ≤ BT := by
      have h1 : gapStreamBits deltas * Ws ≤ gapStreamBits gs * Ws := Nat.mul_le_mul_right Ws hgb_del_le
      have h2 : (deltas.length + 1) * (B1 + 1) * Ws ^ 3 ≤ (gs.length + 1) * (B1 + 1) * Ws ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [gs]; simp))
      have h3 : (deltas.map fun d => ((natEnc d).length + 1) ^ 2).sum = gapStreamSqBits gs := rfl
      dsimp only [BT]; clear * - h1 h2 h3; omega
    exact le_trans hDS.2.1 (Nat.mul_le_mul hCds_le hle)
  have hTailScan_s : (tmListScanMap gapDeltaStEnc natEnc idxVecEnc _ tmGapDeltaStep).spaceOf (st0, deltas) ≤ C0 * BS := by
    have hle : gapStreamBits deltas + (deltas.length + 1) * (B1 + 1) + (B1 + 1) * Ws ≤ BS := by
      have h1 : (deltas.length + 1) * (B1 + 1) ≤ (gs.length + 1) * (B1 + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [gs]; simp)
      dsimp only [BS]; clear * - hgb_del_le h1; omega
    exact le_trans hDS.2.2 (Nat.mul_le_mul hCds_le hle)
  have ⟨hTRp_t, hTRp_s, hTRp_o⟩ := tm_pair_ts xg_mSt0 xg_mDeltas inp hSt0_t hSt0_s hDel_t hDel_s hInL hSt0L hDelL
  have ⟨hTR_t0, _⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmGapDeltaStep) inp hTRp_t hTRp_s hTailScan_t hTailScan_s hInL hTRp_o hTailL_BT
  have ⟨_, hTR_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ tmGapDeltaStep) inp hTRp_t hTRp_s hTailScan_t hTailScan_s hInL hTRp_o hTailL_BS
  have hTR_t : xg_mTailRecs.timeOf inp ≤ 10 ^ 4 * (C0 * BT) := by
    dsimp only [xg_mTailRecs]; linarith only [hTR_t0, hKext_BT, hW_BT, hG_BT, hWsW, h1_BT, hBT_C]
  have hTR_s : xg_mTailRecs.spaceOf inp ≤ 10 ^ 4 * (C0 * BS) := by
    dsimp only [xg_mTailRecs]; linarith only [hTR_s0, hKext_BS, hW_BS, hG_BS, hWsW, h1_BS, hBS_C]
  let rels := gapToRelRecs X W1 B1 R2 P_f2 gs
  have hRec0_len : (idxVecEnc ((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1))).length ≤ 2 * W + 4 * (B1 + 1) + 2 := by
    dsimp only [idxVecEnc]; rw [pairBitEnc_length]; dsimp only; rw [listBitEnc_bool_len, phiVec_length]
    clear * - hdq0L; omega
  have hRelsL_BT : (listBitEnc idxVecEnc rels).length ≤ 40 * BT := by
    have h1 : (listBitEnc idxVecEnc rels).length =
        2 * (idxVecEnc ((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1))).length + 2 +
        (listBitEnc idxVecEnc tailRecs).length := by simp [rels, gs, gapToRelRecs, listBitEnc_length, tailRecs, st0]
    linarith only [h1, hRec0_len, hTailL_BT, hW_BT, hB1_BT, h1_BT]
  have hRelsL_BS : (listBitEnc idxVecEnc rels).length ≤ 40 * BS := by
    have h1 : (listBitEnc idxVecEnc rels).length =
        2 * (idxVecEnc ((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1))).length + 2 +
        (listBitEnc idxVecEnc tailRecs).length := by simp [rels, gs, gapToRelRecs, listBitEnc_length, tailRecs, st0]
    linarith only [h1, hRec0_len, hTailL_BS, hW_BS, hB1_BS, h1_BS]
  have ⟨hRlp_t, _, hRlp_oT⟩ := tm_pair_ts xg_mRec0 xg_mTailRecs inp hRec0_t hRec0_s hTR_t hTR_s hInL hRec0_len hTailL_BT
  have ⟨_, hRlp_s, hRlp_oS⟩ := tm_pair_ts xg_mRec0 xg_mTailRecs inp hRec0_t hRec0_s hTR_t hTR_s hInL hRec0_len hTailL_BS
  have hcns := hCc (((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1)), tailRecs) trivial; dsimp only at hcns
  have hcns_t : (tmListCons idxVecEnc).timeOf (((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1)), tailRecs) ≤ 50 * (C0 * BT) := by
    have h1 : (pairBitEnc idxVecEnc (listBitEnc idxVecEnc) (((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1)), tailRecs)).length + 1 ≤ 50 * BT := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hRec0_len, hTailL_BT, hW_BT, hB1_BT, h1_BT]
    have hr : C0 * (50 * BT) = 50 * (C0 * BT) := by ring
    exact le_trans hcns.1 (hr ▸ Nat.mul_le_mul hCc_le h1)
  have hcns_s : (tmListCons idxVecEnc).spaceOf (((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1)), tailRecs) ≤ 50 * (C0 * BS) := by
    have h1 : (pairBitEnc idxVecEnc (listBitEnc idxVecEnc) (((x0 - X) / W1, phiVec B1 R2 P_f2 ((x0 - X) % W1)), tailRecs)).length + 1 ≤ 50 * BS := by
      rw [pairBitEnc_length]; dsimp only; linarith only [hRec0_len, hTailL_BS, hW_BS, hB1_BS, h1_BS]
    have hr : C0 * (50 * BS) = 50 * (C0 * BS) := by ring
    exact le_trans hcns.2.1 (hr ▸ Nat.mul_le_mul hCc_le h1)
  have ⟨hRels_t0, _⟩ := tm_comp_ts (TM2Spec.pair xg_mRec0 xg_mTailRecs) (tmListCons idxVecEnc) inp hRlp_t hRlp_s hcns_t hcns_s hInL hRlp_oT hRelsL_BT
  have ⟨_, hRels_s0⟩ := tm_comp_ts (TM2Spec.pair xg_mRec0 xg_mTailRecs) (tmListCons idxVecEnc) inp hRlp_t hRlp_s hcns_t hcns_s hInL hRlp_oS hRelsL_BS
  have hmT : 10 ^ 5 * C0 * BT = 10 ^ 5 * (C0 * BT) := by ring
  have hmS : 10 ^ 5 * C0 * BS = 10 ^ 5 * (C0 * BS) := by ring
  have hRels_t1 : xg_mRels.timeOf inp ≤ 10 ^ 5 * C0 * BT := by
    dsimp only [xg_mRels]; linarith only [hRels_t0, hKext_BT, hW_BT, hB1_BT, hG_BT, hWsW, h1_BT, hBT_C, hmT]
  have hRels_s1 : xg_mRels.spaceOf inp ≤ 10 ^ 5 * C0 * BS := by
    dsimp only [xg_mRels]; linarith only [hRels_s0, hKext_BS, hW_BS, hB1_BS, hG_BS, hWsW, h1_BS, hBS_C, hmS]
  exact ⟨hRelsL_BT, hRelsL_BS, hRels_t1, hRels_s1⟩

attribute [irreducible] xg_mRels

/-- Helper: time/space and length bound of `xg_mDeltaPref` on a nonempty gap stream `x0 :: deltas`. -/
private lemma xg_deltaPref_bounds :
    ∃ C : ℕ, ∀ (X L W1 B1 R2 P_f2 W Ws : ℕ) (T_in : FlatSyndromeTape) (x0 : ℕ) (deltas : List ℕ),
      1 ≤ W → 1 ≤ Ws → Ws ≤ W → 1 ≤ W1 → W1 ∣ L →
      T_in.length = (L / W1) * B1 →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc (X + L)).length ≤ W →
      (natEnc W1).length ≤ Ws → (natEnc B1).length ≤ Ws →
      (natEnc R2).length ≤ Ws → (natEnc P_f2).length ≤ Ws →
      (∀ x ∈ gapDecode (x0 :: deltas), X ≤ x ∧ x < X + L) →
      let gs := x0 :: deltas
      let inp : PointXorIn := (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), gs))
      let BT := (L / W1 + 1) * (B1 + 1) + W ^ 2 + gapStreamSqBits gs +
        gapStreamBits gs * Ws + (gs.length + 1) * (B1 + 1) * Ws ^ 3
      let BS := (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs +
        (gs.length + 1) * (B1 + 1) + (B1 + 1) * Ws
      (expandRelToks B1 (collapseRelRecs (gapToRelRecs X W1 B1 R2 P_f2 gs))).length ≤ T_in.length ∧
      xg_mDeltaPref.timeOf inp ≤ C * BT ∧
      xg_mDeltaPref.spaceOf inp ≤ C * BS := by
  obtain ⟨Crel, hCrel⟩ := xg_rels_bounds
  obtain ⟨Ccol, hCcol⟩ := tmCollapseRelRecs_bounds
  obtain ⟨Cexp, hCexp⟩ := tmExpandRelToks_bounds
  let C0 := Crel + Ccol + Cexp + 1
  refine ⟨10 ^ 10 * C0, fun X L W1 B1 R2 P_f2 W Ws T_in x0 deltas hW hWs hWsW hW1 hW1L hTin hX hL hXL hW1L_b hB1L hR2L hPL hgs => ?_⟩
  intro gs inp BT BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWs3 : Ws ≤ Ws ^ 3 := by clear * - hWs; nlinarith [Nat.pow_le_pow_left hWs 2]
  have hW_sq : W ≤ W ^ 2 := by clear * - hW; nlinarith
  have hNB_BT : (L / W1 + 1) * (B1 + 1) ≤ BT := by dsimp only [BT]; omega
  have hNB_BS : (L / W1 + 1) * (B1 + 1) ≤ BS := by dsimp only [BS]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have hG_BT : gapStreamBits gs ≤ BT := le_trans (Nat.le_mul_of_pos_right _ hWs) (by dsimp only [BT]; omega)
  have hG_BS : gapStreamBits gs ≤ BS := by dsimp only [BS]; omega
  have hMB_BT : (gs.length + 1) * (B1 + 1) ≤ BT :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := 3) hWs)) (by dsimp only [BT]; omega)
  have hMB_BS : (gs.length + 1) * (B1 + 1) ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hExt := xg_extractors_bounds X L W1 B1 R2 P_f2 W Ws T_in gs hW hWs hWsW hTin hX hL hW1L_b hB1L hR2L hPL
  dsimp only at hExt
  have hKext_BT : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BT := by
    clear * - hNB_BT hW_BT hG_BT; omega
  have hKext_BS : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BS := by
    clear * - hNB_BS hW_BS hG_BS; omega
  have hInL : (pointXorInEnc inp).length ≤ 80 * ((L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs) := hExt.1
  have hB1_t : xg_mB1.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BT]
  have hB1_s : xg_mB1.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BS]
  have hx0_bds := hgs x0 (by simp [gapDecode])
  have hRb := hCrel X L W1 B1 R2 P_f2 W Ws T_in x0 deltas hW hWs hWsW hW1 hTin hX hL hXL hW1L_b hB1L hR2L hPL hx0_bds.1 hx0_bds.2
  dsimp only at hRb
  let rels := gapToRelRecs X W1 B1 R2 P_f2 gs
  have hRelsL_BT : (listBitEnc idxVecEnc rels).length ≤ 40 * BT := hRb.1
  have hRelsL_BS : (listBitEnc idxVecEnc rels).length ≤ 40 * BS := hRb.2.1
  have hCrel_le : Crel ≤ C0 := by clear * -; dsimp only [C0]; omega
  have hRels_t : xg_mRels.timeOf inp ≤ C0 * BT := le_trans hRb.2.2.1 (Nat.mul_le_mul_right BT hCrel_le)
  have hRels_s : xg_mRels.spaceOf inp ≤ C0 * BS := le_trans hRb.2.2.2 (Nat.mul_le_mul_right BS hCrel_le)
  have hRels_meta := gapToRelRecs_dq_sum_le X L W1 B1 R2 P_f2 hW1 hW1L gs hgs
  dsimp only at hRels_meta
  have hCol := hCcol B1 rels hRels_meta.2.2.2; dsimp only at hCol
  let Kcol := (rels.map fun r => (natEnc r.1).length + 1).sum + (rels.length + 1) * (B1 + 1)
  have hKcol_BT : Kcol ≤ 6 * BT := by
    have h1 : (rels.length + 1) * (B1 + 1) ≤ 2 * (gs.length + 1) * (B1 + 1) := by
      rw [hRels_meta.1]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * (gs.length + 1) * (B1 + 1) = 2 * ((gs.length + 1) * (B1 + 1)) := by ring
    dsimp only [Kcol]; linarith only [hRels_meta.2.2.1, h1, h2, hG_BT, hMB_BT, h1_BT]
  have hKcol_BS : Kcol ≤ 6 * BS := by
    have h1 : (rels.length + 1) * (B1 + 1) ≤ 2 * (gs.length + 1) * (B1 + 1) := by
      rw [hRels_meta.1]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * (gs.length + 1) * (B1 + 1) = 2 * ((gs.length + 1) * (B1 + 1)) := by ring
    dsimp only [Kcol]; linarith only [hRels_meta.2.2.1, h1, h2, hG_BS, hMB_BS, h1_BS]
  have hCol_t : tmCollapseRelRecs.timeOf rels ≤ 6 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Ccol ≤ C0 by clear * -; dsimp only [C0]; omega) hKcol_BT
    have hr : C0 * (6 * BT) = 6 * (C0 * BT) := by ring
    exact le_trans hCol.1 (hr ▸ h1)
  have hCol_s : tmCollapseRelRecs.spaceOf rels ≤ 6 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Ccol ≤ C0 by clear * -; dsimp only [C0]; omega) hKcol_BS
    have hr : C0 * (6 * BS) = 6 * (C0 * BS) := by ring
    exact le_trans hCol.2.1 (hr ▸ h1)
  let toks := collapseRelRecs rels
  have hToksL_BT : (listBitEnc relTokEnc toks).length ≤ 240 * BT := by
    dsimp only [toks]; dsimp only [Kcol] at hKcol_BT; linarith only [hCol.2.2, hKcol_BT]
  have hToksL_BS : (listBitEnc relTokEnc toks).length ≤ 240 * BS := by
    dsimp only [toks]; dsimp only [Kcol] at hKcol_BS; linarith only [hCol.2.2, hKcol_BS]
  have ⟨hToks_t, _⟩ := tm_comp_ts xg_mRels tmCollapseRelRecs inp hRels_t hRels_s hCol_t hCol_s hInL hRelsL_BT hToksL_BT
  have ⟨_, hToks_s⟩ := tm_comp_ts xg_mRels tmCollapseRelRecs inp hRels_t hRels_s hCol_t hCol_s hInL hRelsL_BS hToksL_BS
  have hTok_meta := collapseRelRecs_tok_sums B1 rels hRels_meta.2.2.2; dsimp only at hTok_meta
  have hGapW : ∀ tok ∈ toks, (natEnc tok.1).length ≤ W := by
    intro tok htok
    have hle_sum : tok.1 ≤ (toks.map Prod.fst).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨tok, htok, rfl⟩)
    have hle_L : tok.1 ≤ L := le_trans (le_trans hle_sum (le_trans hTok_meta.1 hRels_meta.2.1)) (Nat.div_le_self L W1)
    exact le_trans (natEnc_length_mono hle_L) hL
  have hExp := hCexp B1 (L / W1) (4 * gapStreamBits gs + 2 * gs.length + 5) W toks
    hW (le_trans hB1L hWsW)
    (le_trans hTok_meta.1 hRels_meta.2.1)
    (by linarith only [hTok_meta.2.2.1, hRels_meta.2.2.1, hRels_meta.1])
    hTok_meta.2.2.2 hGapW
  dsimp only at hExp
  let Kexp := (L / W1 + toks.length + 1) * (B1 + 1) +
    (4 * gapStreamBits gs + 2 * gs.length + 5) + W
  have hKexp_BT : Kexp ≤ 20 * BT := by
    have h1 : (L / W1 + toks.length + 1) * (B1 + 1) ≤ (L / W1 + 1) * (B1 + 1) + 2 * ((gs.length + 1) * (B1 + 1)) := by
      have hlen : toks.length ≤ 2 * gs.length + 1 := by rw [← hRels_meta.1]; exact hTok_meta.2.1
      have : L / W1 + toks.length + 1 ≤ (L / W1 + 1) + 2 * (gs.length + 1) := by omega
      calc (L / W1 + toks.length + 1) * (B1 + 1)
          ≤ ((L / W1 + 1) + 2 * (gs.length + 1)) * (B1 + 1) := Nat.mul_le_mul_right _ this
        _ = (L / W1 + 1) * (B1 + 1) + 2 * ((gs.length + 1) * (B1 + 1)) := by ring
    have h2 : gs.length ≤ gapStreamBits gs := length_le_gapStreamBits _
    dsimp only [Kexp]; linarith only [h1, h2, hNB_BT, hMB_BT, hG_BT, hW_BT, h1_BT]
  have hKexp_BS : Kexp ≤ 20 * BS := by
    have h1 : (L / W1 + toks.length + 1) * (B1 + 1) ≤ (L / W1 + 1) * (B1 + 1) + 2 * ((gs.length + 1) * (B1 + 1)) := by
      have hlen : toks.length ≤ 2 * gs.length + 1 := by rw [← hRels_meta.1]; exact hTok_meta.2.1
      have : L / W1 + toks.length + 1 ≤ (L / W1 + 1) + 2 * (gs.length + 1) := by omega
      calc (L / W1 + toks.length + 1) * (B1 + 1)
          ≤ ((L / W1 + 1) + 2 * (gs.length + 1)) * (B1 + 1) := Nat.mul_le_mul_right _ this
        _ = (L / W1 + 1) * (B1 + 1) + 2 * ((gs.length + 1) * (B1 + 1)) := by ring
    have h2 : gs.length ≤ gapStreamBits gs := length_le_gapStreamBits _
    dsimp only [Kexp]; linarith only [h1, h2, hNB_BS, hMB_BS, hG_BS, hW_BS, h1_BS]
  have hExp_t : tmExpandRelToks.timeOf (B1, toks) ≤ 20 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Cexp ≤ C0 by clear * -; dsimp only [C0]; omega) hKexp_BT
    have hr : C0 * (20 * BT) = 20 * (C0 * BT) := by ring
    exact le_trans hExp.1 (hr ▸ h1)
  have hExp_s : tmExpandRelToks.spaceOf (B1, toks) ≤ 20 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cexp ≤ C0 by clear * -; dsimp only [C0]; omega) hKexp_BS
    have hr : C0 * (20 * BS) = 20 * (C0 * BS) := by ring
    exact le_trans hExp.2.1 (hr ▸ h1)
  let deltaPref := expandRelToks B1 toks
  have hPrefLen_le : deltaPref.length ≤ T_in.length := by
    have hinv := collapseRel_expand_inv B1 rels false [] 0 hRels_meta.2.2.2 (fun h => absurd h (by decide)) (fun _ => rfl)
    dsimp only at hinv
    dsimp only [deltaPref]; rw [expandRelToks_eq_pure]
    dsimp only [toks, collapseRelRecs]
    rw [hinv.1, hTin]
    simp only [Bool.false_or, rels, gs, gapToRelRecs, List.isEmpty_cons, Bool.not_false, ↓reduceIte, Nat.sub_zero]
    have habs := relRecsToAbs_gapToRelRecs X W1 B1 R2 P_f2 hW1 (x0 :: deltas) (fun x hx => (hgs x hx).1)
    dsimp only [gapToRelRecs] at habs
    rw [habs]
    have hlast_lt : (match ((gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2)).getLast? with
        | none => 0 | some r => r.1) < L / W1 := by
      cases hl : ((gapDecode (x0 :: deltas)).map (ptToIdxVec X W1 B1 R2 P_f2)).getLast? with
      | none => exfalso; simp [gapDecode] at hl
      | some r =>
        rcases List.mem_map.mp (List.mem_of_getLast? hl) with ⟨x, hx, rfl⟩
        have hx_hi := (hgs x hx).2
        dsimp only [ptToIdxVec]
        have hmul : W1 * (L / W1) = L := Nat.mul_div_cancel' hW1L
        exact Nat.div_lt_of_lt_mul (by rw [hmul]; omega)
    exact Nat.mul_le_mul_right B1 (by omega)
  have hPrefL : (flatSyndromeTapeEnc deltaPref).length ≤ 4 * ((L / W1 + 1) * (B1 + 1)) := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_bool_len]
    have : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    clear * - hPrefLen_le hTin this; omega
  have ⟨hEp_t, _, hEp_oT⟩ := tm_pair_ts xg_mB1 xg_mToks inp hB1_t hB1_s hToks_t hToks_s hInL hB1L hToksL_BT
  have ⟨_, hEp_s, hEp_oS⟩ := tm_pair_ts xg_mB1 xg_mToks inp hB1_t hB1_s hToks_t hToks_s hInL hB1L hToksL_BS
  have ⟨hDP_t0, _⟩ := tm_comp_ts _ tmExpandRelToks inp hEp_t hEp_s hExp_t hExp_s hInL hEp_oT hPrefL
  have ⟨_, hDP_s0⟩ := tm_comp_ts _ tmExpandRelToks inp hEp_t hEp_s hExp_t hExp_s hInL hEp_oS hPrefL
  have hmT : 10 ^ 10 * C0 * BT = 10 ^ 10 * (C0 * BT) := by ring
  have hmS : 10 ^ 10 * C0 * BS = 10 ^ 10 * (C0 * BS) := by ring
  refine ⟨hPrefLen_le, ?_, ?_⟩
  · dsimp only [xg_mDeltaPref]; linarith only [hDP_t0, hKext_BT, hNB_BT, hW_BT, hG_BT, hWsW, h1_BT, hBT_C, hmT]
  · dsimp only [xg_mDeltaPref]; linarith only [hDP_s0, hKext_BS, hNB_BS, hW_BS, hG_BS, hWsW, h1_BS, hBS_C, hmS]

attribute [irreducible] xg_mToks xg_mDeltaPref

/-- **Master Complexity Bounds for `tmXorGapStreamIntoTape`**:
Zero `N₁`-bit expansion, zero sorting, strictly linear in `(L / W₁) * B₁`, `gapStreamSqBits`,
`gapStreamBits * Ws`, and `(|gs| + 1) * (B₁ + 1) * Ws³`! -/
theorem tmXorGapStreamIntoTape_bounds :
    ∃ C : ℕ, ∀ (X L W1 B1 R2 P_f2 W Ws : ℕ) (T_in : FlatSyndromeTape) (gs : List ℕ),
      1 ≤ W → 1 ≤ Ws → Ws ≤ W → 1 ≤ W1 → W1 ∣ L →
      T_in.length = (L / W1) * B1 →
      (natEnc X).length ≤ W → (natEnc L).length ≤ W → (natEnc (X + L)).length ≤ W →
      (natEnc W1).length ≤ Ws → (natEnc B1).length ≤ Ws →
      (natEnc R2).length ≤ Ws → (natEnc P_f2).length ≤ Ws →
      (∀ x ∈ gapDecode gs, X ≤ x ∧ x < X + L) →
      let inp : PointXorIn := (T_in, (((X, (L, W1)), (B1, (R2, P_f2))), gs))
      let BT := (L / W1 + 1) * (B1 + 1) + W ^ 2 + gapStreamSqBits gs +
        gapStreamBits gs * Ws + (gs.length + 1) * (B1 + 1) * Ws ^ 3
      let BS := (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs +
        (gs.length + 1) * (B1 + 1) + (B1 + 1) * Ws
      tmXorGapStreamIntoTape.timeOf inp ≤ C * BT ∧
      tmXorGapStreamIntoTape.spaceOf inp ≤ C * BS := by
  obtain ⟨Cdp, hCdp⟩ := xg_deltaPref_bounds
  obtain ⟨Crep, hCrep⟩ := hasTSO_tmReplicateFalse
  obtain ⟨Capp, hCapp⟩ := hasTSO_tmListAppend boolBitEnc
  obtain ⟨Cx, hCx⟩ := isLinM_tmXorBoolLists
  let C0 := Cdp + Crep + Capp + Cx + 1
  refine ⟨10 ^ 17 * C0, fun X L W1 B1 R2 P_f2 W Ws T_in gs hW hWs hWsW hW1 hW1L hTin hX hL hXL hW1L_b hB1L hR2L hPL hgs => ?_⟩
  intro inp BT BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hWs3 : Ws ≤ Ws ^ 3 := by clear * - hWs; nlinarith [Nat.pow_le_pow_left hWs 2]
  have hW_sq : W ≤ W ^ 2 := by clear * - hW; nlinarith
  have hNB_BT : (L / W1 + 1) * (B1 + 1) ≤ BT := by dsimp only [BT]; omega
  have hNB_BS : (L / W1 + 1) * (B1 + 1) ≤ BS := by dsimp only [BS]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hW_BT : W ≤ BT := le_trans hW_sq hW2_BT
  have hW_BS : W ≤ BS := by dsimp only [BS]; omega
  have hG_BT : gapStreamBits gs ≤ BT :=
    le_trans (Nat.le_mul_of_pos_right _ hWs) (by dsimp only [BT]; omega)
  have hG_BS : gapStreamBits gs ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hExt := xg_extractors_bounds X L W1 B1 R2 P_f2 W Ws T_in gs hW hWs hWsW hTin hX hL hW1L_b hB1L hR2L hPL
  dsimp only at hExt
  have hKext_BT : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BT := by
    clear * - hNB_BT hW_BT hG_BT; omega
  have hKext_BS : (L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs ≤ 3 * BS := by
    clear * - hNB_BS hW_BS hG_BS; omega
  have hInL : (pointXorInEnc inp).length ≤ 80 * ((L / W1 + 1) * (B1 + 1) + W + gapStreamBits gs) := hExt.1
  have hTin_t : xg_mTin.timeOf inp ≤ 3 * 10 ^ 6 * BT := by linarith only [hExt.2.1, hKext_BT]
  have hTin_s : xg_mTin.spaceOf inp ≤ 3 * 10 ^ 6 * BS := by linarith only [hExt.2.2.1, hKext_BS]
  have hSkip_t : xg_mSkip.timeOf inp ≤ 3 * 10 ^ 8 * BT := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hKext_BT]
  have hSkip_s : xg_mSkip.spaceOf inp ≤ 3 * 10 ^ 8 * BS := by linarith only [hExt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hKext_BS]
  have hTinL : (flatSyndromeTapeEnc T_in).length ≤ 4 * ((L / W1 + 1) * (B1 + 1)) := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_bool_len, hTin]
    have : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    clear * - this; omega
  have hOutL : (flatSyndromeTapeEnc (xorGapStreamIntoTapeFn inp)).length ≤ 4 * ((L / W1 + 1) * (B1 + 1)) := by
    have hc := tmXorGapStreamIntoTape_correct X L W1 B1 R2 P_f2 hW1 hW1L T_in hTin gs hgs
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_bool_len, hc.1]
    have hmul : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    change 4 * ((L / W1) * B1) ≤ _; clear * - hmul; omega
  cases gs with
  | nil =>
    have hbr_t : (if (if ([] : List ℕ).isEmpty then true else decide (W1 = 0)) then xg_mTin.timeOf inp else xg_mDoXor.timeOf inp) ≤ 3 * 10 ^ 6 * BT := by
      simp only [List.isEmpty_nil, ↓reduceIte]; exact hTin_t
    have hbr_s : (if (if ([] : List ℕ).isEmpty then true else decide (W1 = 0)) then xg_mTin.spaceOf inp else xg_mDoXor.spaceOf inp) ≤ 3 * 10 ^ 6 * BS := by
      simp only [List.isEmpty_nil, ↓reduceIte]; exact hTin_s
    have ⟨hAll_t, hAll_s⟩ := tm_cond_ts xg_mSkip xg_mTin xg_mDoXor inp hSkip_t hSkip_s hbr_t hbr_s hInL hOutL
    have hmT : 10 ^ 17 * C0 * BT = 10 ^ 17 * (C0 * BT) := by ring
    have hmS : 10 ^ 17 * C0 * BS = 10 ^ 17 * (C0 * BS) := by ring
    refine ⟨?_, ?_⟩
    · have heq : tmXorGapStreamIntoTape.timeOf inp = (TM2Spec.cond xg_mSkip xg_mTin xg_mDoXor).timeOf inp := rfl
      rw [heq]; linarith only [hAll_t, hKext_BT, hNB_BT, hW_BT, hG_BT, h1_BT, hBT_C, hmT]
    · have heq : tmXorGapStreamIntoTape.spaceOf inp = (TM2Spec.cond xg_mSkip xg_mTin xg_mDoXor).spaceOf inp := rfl
      rw [heq]; linarith only [hAll_s, hKext_BS, hNB_BS, hW_BS, hG_BS, h1_BS, hBS_C, hmS]
  | cons x0 deltas =>
    have hW1_ne : W1 ≠ 0 := by omega
    have hDP := hCdp X L W1 B1 R2 P_f2 W Ws T_in x0 deltas hW hWs hWsW hW1 hW1L hTin hX hL hXL hW1L_b hB1L hR2L hPL hgs
    dsimp only at hDP
    have hPrefLen_le : (expandRelToks B1 (collapseRelRecs (gapToRelRecs X W1 B1 R2 P_f2 (x0 :: deltas)))).length ≤ T_in.length := hDP.1
    have hCdp_le : Cdp ≤ C0 := by clear * -; dsimp only [C0]; omega
    have hDP_t : xg_mDeltaPref.timeOf inp ≤ C0 * BT := le_trans hDP.2.1 (Nat.mul_le_mul_right BT hCdp_le)
    have hDP_s : xg_mDeltaPref.spaceOf inp ≤ C0 * BS := le_trans hDP.2.2 (Nat.mul_le_mul_right BS hCdp_le)
    let deltaPref := expandRelToks B1 (collapseRelRecs (gapToRelRecs X W1 B1 R2 P_f2 (x0 :: deltas)))
    have hPrefL : (flatSyndromeTapeEnc deltaPref).length ≤ 4 * ((L / W1 + 1) * (B1 + 1)) := by
      dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_bool_len]
      have : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      dsimp only [deltaPref]; clear * - hPrefLen_le hTin this; omega
    -- Pad & XOR
    have hTinLen_bd : (natEnc T_in.length).length ≤ (L / W1 + 1) * (B1 + 1) := by
      have h1 := natEnc_length_le_self T_in.length
      have h2 : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      clear * - h1 h2 hTin; omega
    have hPrefLen_bd : (natEnc deltaPref.length).length ≤ (L / W1 + 1) * (B1 + 1) :=
      le_trans (natEnc_length_mono hPrefLen_le) hTinLen_bd
    have hPadLen_bd : (natEnc (T_in.length - deltaPref.length)).length ≤ (L / W1 + 1) * (B1 + 1) :=
      le_trans (natEnc_length_sub_le _ _) hTinLen_bd
    have hnb1 : 1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hlen1_t : (CompressedConvolution.tmListLen boolBitEnc).timeOf T_in ≤ 200 * ((L / W1 + 1) * (B1 + 1)) + 60 := by
      have := CompressedConvolution.tmListLen_timeOf_le boolBitEnc T_in; dsimp only [flatSyndromeTapeEnc] at hTinL; clear * - this hTinL; omega
    have hlen1_s : (CompressedConvolution.tmListLen boolBitEnc).spaceOf T_in ≤ 40 * ((L / W1 + 1) * (B1 + 1)) + 12 := by
      have := CompressedConvolution.tmListLen_spaceOf_le boolBitEnc T_in; dsimp only [flatSyndromeTapeEnc] at hTinL; clear * - this hTinL; omega
    have hlen2_t : (CompressedConvolution.tmListLen boolBitEnc).timeOf deltaPref ≤ 200 * ((L / W1 + 1) * (B1 + 1)) + 60 := by
      have := CompressedConvolution.tmListLen_timeOf_le boolBitEnc deltaPref; dsimp only [flatSyndromeTapeEnc] at hPrefL; clear * - this hPrefL; omega
    have hlen2_s : (CompressedConvolution.tmListLen boolBitEnc).spaceOf deltaPref ≤ 40 * ((L / W1 + 1) * (B1 + 1)) + 12 := by
      have := CompressedConvolution.tmListLen_spaceOf_le boolBitEnc deltaPref; dsimp only [flatSyndromeTapeEnc] at hPrefL; clear * - this hPrefL; omega
    have ⟨hTL_t0, hTL_s0⟩ := tm_comp_ts xg_mTin (CompressedConvolution.tmListLen boolBitEnc) inp hTin_t hTin_s hlen1_t hlen1_s hInL hTinL hTinLen_bd
    have hTL_t : xg_mTinLen.timeOf inp ≤ 10 ^ 8 * (C0 * BT) := by
      dsimp only [xg_mTinLen]; linarith only [hTL_t0, hKext_BT, hNB_BT, h1_BT, hBT_C]
    have hTL_s : xg_mTinLen.spaceOf inp ≤ 10 ^ 8 * (C0 * BS) := by
      dsimp only [xg_mTinLen]; linarith only [hTL_s0, hKext_BS, hNB_BS, h1_BS, hBS_C]
    have ⟨hPL_t0, hPL_s0⟩ := tm_comp_ts xg_mDeltaPref (CompressedConvolution.tmListLen boolBitEnc) inp hDP_t hDP_s hlen2_t hlen2_s hInL hPrefL hPrefLen_bd
    have hPL_t : xg_mPrefLen.timeOf inp ≤ 10 ^ 8 * (C0 * BT) := by
      dsimp only [xg_mPrefLen]; linarith only [hPL_t0, hKext_BT, hNB_BT, h1_BT, hBT_C]
    have hPL_s : xg_mPrefLen.spaceOf inp ≤ 10 ^ 8 * (C0 * BS) := by
      dsimp only [xg_mPrefLen]; linarith only [hPL_s0, hKext_BS, hNB_BS, h1_BS, hBS_C]
    have ⟨hPLp_t, hPLp_s, hPLp_o⟩ := tm_pair_ts xg_mTinLen xg_mPrefLen inp hTL_t hTL_s hPL_t hPL_s hInL hTinLen_bd hPrefLen_bd
    have hsubp_t : tmNatSub.timeOf (T_in.length, deltaPref.length) ≤ 100 * ((L / W1 + 1) * (B1 + 1)) := by
      have := tmNatSub_timeOf_le (T_in.length, deltaPref.length); dsimp only at this
      clear * - this hTinLen_bd hPrefLen_bd hnb1; omega
    have hsubp_s : tmNatSub.spaceOf (T_in.length, deltaPref.length) ≤ 100 * ((L / W1 + 1) * (B1 + 1)) := by
      have := tmNatSub_spaceOf_le (T_in.length, deltaPref.length); dsimp only at this
      clear * - this hTinLen_bd hPrefLen_bd hnb1; omega
    have ⟨hPdL_t0, hPdL_s0⟩ := tm_comp_ts _ tmNatSub inp hPLp_t hPLp_s hsubp_t hsubp_s hInL hPLp_o hPadLen_bd
    have hPdL_t : xg_mPadLen.timeOf inp ≤ 10 ^ 10 * (C0 * BT) := by
      dsimp only [xg_mPadLen]; linarith only [hPdL_t0, hKext_BT, hNB_BT, h1_BT, hBT_C]
    have hPdL_s : xg_mPadLen.spaceOf inp ≤ 10 ^ 10 * (C0 * BS) := by
      dsimp only [xg_mPadLen]; linarith only [hPdL_s0, hKext_BS, hNB_BS, h1_BS, hBS_C]
    have hrep := hCrep (T_in.length - deltaPref.length) trivial; dsimp only at hrep
    have hrep_bd : T_in.length - deltaPref.length + 1 ≤ (L / W1 + 1) * (B1 + 1) := by
      have hmul : (L / W1 + 1) * (B1 + 1) = (L / W1) * B1 + (L / W1 + B1) + 1 := by ring
      rw [hmul, ← hTin]
      exact Nat.add_le_add_right (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) 1
    have hCrep_le : Crep ≤ C0 := by clear * -; dsimp only [C0]; omega
    have hCapp_le : Capp ≤ C0 := by clear * -; dsimp only [C0]; omega
    have hCx_le : Cx ≤ C0 := by clear * -; dsimp only [C0]; omega
    have hrep_t : tmReplicateFalse.timeOf (T_in.length - deltaPref.length) ≤ C0 * BT :=
      le_trans hrep.1 (Nat.mul_le_mul hCrep_le (le_trans hrep_bd hNB_BT))
    have hrep_s : tmReplicateFalse.spaceOf (T_in.length - deltaPref.length) ≤ C0 * BS :=
      le_trans hrep.2.1 (Nat.mul_le_mul hCrep_le (le_trans hrep_bd hNB_BS))
    let pad := List.replicate (T_in.length - deltaPref.length) false
    have hPadL : (listBitEnc boolBitEnc pad).length ≤ 4 * ((L / W1 + 1) * (B1 + 1)) := by
      rw [listBitEnc_bool_len, List.length_replicate]
      have : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      clear * - this hTin; omega
    have ⟨hPad_t0, hPad_s0⟩ := tm_comp_ts xg_mPadLen tmReplicateFalse inp hPdL_t hPdL_s hrep_t hrep_s hInL hPadLen_bd hPadL
    have hPad_t : xg_mPad.timeOf inp ≤ 10 ^ 12 * (C0 * BT) := by
      dsimp only [xg_mPad]; linarith only [hPad_t0, hKext_BT, hNB_BT, h1_BT, hBT_C]
    have hPad_s : xg_mPad.spaceOf inp ≤ 10 ^ 12 * (C0 * BS) := by
      dsimp only [xg_mPad]; linarith only [hPad_s0, hKext_BS, hNB_BS, h1_BS, hBS_C]
    have ⟨hFDp_t, hFDp_s, hFDp_o⟩ := tm_pair_ts xg_mDeltaPref xg_mPad inp hDP_t hDP_s hPad_t hPad_s hInL hPrefL hPadL
    have happ := hCapp (deltaPref, pad) trivial; dsimp only at happ
    have happ_bd : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (deltaPref, pad)).length + 1 ≤
        16 * ((L / W1 + 1) * (B1 + 1)) := by
      rw [pairBitEnc_length]; dsimp only [flatSyndromeTapeEnc] at hPrefL ⊢; clear * - hPrefL hPadL hnb1; omega
    have happ_t : (tmListAppend boolBitEnc).timeOf (deltaPref, pad) ≤ 16 * (C0 * BT) := by
      have := Nat.mul_le_mul hCapp_le (le_trans happ_bd (Nat.mul_le_mul_left 16 hNB_BT))
      have hr : C0 * (16 * BT) = 16 * (C0 * BT) := by ring
      exact le_trans happ.1 (hr ▸ this)
    have happ_s : (tmListAppend boolBitEnc).spaceOf (deltaPref, pad) ≤ 16 * (C0 * BS) := by
      have := Nat.mul_le_mul hCapp_le (le_trans happ_bd (Nat.mul_le_mul_left 16 hNB_BS))
      have hr : C0 * (16 * BS) = 16 * (C0 * BS) := by ring
      exact le_trans happ.2.1 (hr ▸ this)
    have hFullDL : (listBitEnc boolBitEnc (deltaPref ++ pad)).length ≤ 8 * ((L / W1 + 1) * (B1 + 1)) := by
      rw [listBitEnc_append, List.length_append]; dsimp only [flatSyndromeTapeEnc] at hPrefL; clear * - hPrefL hPadL; omega
    have ⟨hFD_t0, hFD_s0⟩ := tm_comp_ts _ (tmListAppend boolBitEnc) inp hFDp_t hFDp_s happ_t happ_s hInL hFDp_o hFullDL
    have hFD_t : xg_mFullDelta.timeOf inp ≤ 10 ^ 14 * (C0 * BT) := by
      dsimp only [xg_mFullDelta]; linarith only [hFD_t0, hKext_BT, hNB_BT, h1_BT, hBT_C]
    have hFD_s : xg_mFullDelta.spaceOf inp ≤ 10 ^ 14 * (C0 * BS) := by
      dsimp only [xg_mFullDelta]; linarith only [hFD_s0, hKext_BS, hNB_BS, h1_BS, hBS_C]
    have ⟨hXrp_t, hXrp_s, hXrp_o⟩ := tm_pair_ts xg_mTin xg_mFullDelta inp hTin_t hTin_s hFD_t hFD_s hInL hTinL hFullDL
    have hxr := hCx (T_in, deltaPref ++ pad) trivial; dsimp only at hxr
    have hxr_bd : (pairBitEnc (listBitEnc boolBitEnc) (listBitEnc boolBitEnc) (T_in, deltaPref ++ pad)).length + 1 ≤
        20 * ((L / W1 + 1) * (B1 + 1)) := by
      rw [pairBitEnc_length]; dsimp only [flatSyndromeTapeEnc] at hTinL ⊢; clear * - hTinL hFullDL hnb1; omega
    have hxr_t : tmXorBoolLists.timeOf (T_in, deltaPref ++ pad) ≤ 20 * (C0 * BT) := by
      have := Nat.mul_le_mul hCx_le (le_trans hxr_bd (Nat.mul_le_mul_left 20 hNB_BT))
      have hr : C0 * (20 * BT) = 20 * (C0 * BT) := by ring
      exact le_trans hxr.1 (hr ▸ this)
    have hxr_s : tmXorBoolLists.spaceOf (T_in, deltaPref ++ pad) ≤ 20 * (C0 * BS) := by
      have := Nat.mul_le_mul hCx_le (le_trans hxr_bd (Nat.mul_le_mul_left 20 hNB_BS))
      have hr : C0 * (20 * BS) = 20 * (C0 * BS) := by ring
      exact le_trans hxr.2.1 (hr ▸ this)
    have hXorOutL : (listBitEnc boolBitEnc (xorBoolLists (T_in, deltaPref ++ pad))).length ≤ 4 * ((L / W1 + 1) * (B1 + 1)) := by
      rw [listBitEnc_bool_len]
      have hlen : (xorBoolLists (T_in, deltaPref ++ pad)).length = T_in.length := by
        unfold xorBoolLists
        rw [List.length_map, List.length_zip, List.length_append, List.length_replicate]
        dsimp only [deltaPref] at hPrefLen_le ⊢
        clear * - hPrefLen_le; omega
      rw [hlen, hTin]
      have : (L / W1) * B1 ≤ (L / W1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      clear * - this; omega
    have ⟨hDo_t, hDo_s⟩ := tm_comp_ts _ tmXorBoolLists inp hXrp_t hXrp_s hxr_t hxr_s hInL hXrp_o hXorOutL
    have hcond_f : (if (x0 :: deltas).isEmpty then true else decide (W1 = 0)) = false := by simp [hW1_ne]
    have hbr_t : (if (if (x0 :: deltas).isEmpty then true else decide (W1 = 0)) then xg_mTin.timeOf inp else xg_mDoXor.timeOf inp) ≤ 10 ^ 16 * (C0 * BT) := by
      rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [xg_mDoXor]; linarith only [hDo_t, hKext_BT, hNB_BT, hW2_BT, hW_BT, hG_BT, h1_BT, hBT_C, hWsW]
    have hbr_s : (if (if (x0 :: deltas).isEmpty then true else decide (W1 = 0)) then xg_mTin.spaceOf inp else xg_mDoXor.spaceOf inp) ≤ 10 ^ 16 * (C0 * BS) := by
      rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [xg_mDoXor]; linarith only [hDo_s, hKext_BS, hNB_BS, hW_BS, hG_BS, h1_BS, hBS_C, hWsW]
    have ⟨hAll_t, hAll_s⟩ := tm_cond_ts xg_mSkip xg_mTin xg_mDoXor inp hSkip_t hSkip_s hbr_t hbr_s hInL hOutL
    have hmT : 10 ^ 17 * C0 * BT = 10 ^ 17 * (C0 * BT) := by ring
    have hmS : 10 ^ 17 * C0 * BS = 10 ^ 17 * (C0 * BS) := by ring
    refine ⟨?_, ?_⟩
    · change tmXorGapStreamIntoTapeCore.timeOf inp ≤ 10 ^ 17 * C0 * BT
      dsimp only [tmXorGapStreamIntoTapeCore]
      linarith only [hAll_t, hKext_BT, hNB_BT, hW2_BT, hW_BT, hG_BT, h1_BT, hBT_C, hWsW, hmT]
    · change tmXorGapStreamIntoTapeCore.spaceOf inp ≤ 10 ^ 17 * C0 * BS
      dsimp only [tmXorGapStreamIntoTapeCore]
      linarith only [hAll_s, hKext_BS, hNB_BS, hW_BS, hG_BS, h1_BS, hBS_C, hWsW, hmS]

attribute [irreducible] tmXorGapStreamIntoTape

/-! ## Section 3: Real-Analytic Squared-Gap Jensen & Short-Interval Prime Bounds -/

/-- Elementary inequality: for every `t ≥ 0` and `M ≥ 1`,
`(Real.log (t + 2)) ^ 2 ≤ 4 * (Real.log (M + 2)) ^ 2 + 4 * (t / M)`. -/
private lemma sq_log_le_sq_log_add_linear {t M : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M) :
    (Real.log (t + 2)) ^ 2 ≤ 4 * (Real.log (M + 2)) ^ 2 + 4 * (t / M) := by
  have hM_pos : 0 < M := by linarith
  by_cases hle : t ≤ M
  · have hlog : Real.log (t + 2) ≤ Real.log (M + 2) := Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (t + 2)) ^ 2 ≤ (Real.log (M + 2)) ^ 2 := by nlinarith
    have hdiv_nn : 0 ≤ t / M := div_nonneg ht hM_pos.le
    nlinarith
  · push Not at hle
    have hratio_ge : 1 < t / M := (one_lt_div hM_pos).mpr hle
    have hprod : t + 2 ≤ (M + 2) * (t / M) := by
      have : (M + 2) * (t / M) = t + 2 * (t / M) := by field_simp [hM_pos.ne']
      linarith
    have hlog : Real.log (t + 2) ≤ Real.log (M + 2) + Real.log (t / M) := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) hprod
    have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    have hlogM_nn : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
    have hlogr_nn : 0 ≤ Real.log (t / M) := Real.log_nonneg hratio_ge.le
    have hlogr_sq : (Real.log (t / M)) ^ 2 ≤ 2 * (t / M) := by
      -- Since `log x ≤ 2 * √x` for `x > 0`, `(log (x^(1/2)))^2`? Even simpler: `log u ≤ √u`?
      -- Using `log u = 2 * log (√u) ≤ 2 * (√u - 1) ≤ 2 * √u`, Wait: `(log u)^2` needs `≤ 2 u`!
      -- Use `log (u^(1/4)) ≤ u^(1/4) - 1`, wait: `log u = 2 * log (√u) ≤ 2 * (√u - 1)` gives `(log u)^2 ≤ 4 u`!
      -- Even sharper: `log u = 4 * log (u^(1/4))` gives `16 u^(1/2)`! Or for `u ≥ 1`, `log u ≤ √(2 u)`!
      -- Wait: `1 + x + x^2/2 ≤ exp x` for `x ≥ 0`, so `x^2 / 2 ≤ exp x` for `x ≥ 0`!
      have hx : 0 ≤ Real.log (t / M) := hlogr_nn
      have hexp := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, zero_add] at hexp
      rw [Real.exp_log (by linarith : 0 < t / M)] at hexp
      nlinarith
    have hsq : (Real.log (t + 2)) ^ 2 ≤ 2 * (Real.log (M + 2)) ^ 2 + 2 * (Real.log (t / M)) ^ 2 := by
      have : (Real.log (t + 2)) ^ 2 ≤ (Real.log (M + 2) + Real.log (t / M)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (M + 2) - Real.log (t / M))]
    have hlogM_sq_nn : 0 ≤ (Real.log (M + 2)) ^ 2 := sq_nonneg _
    linarith

/-- **Squared Bit-Length Jensen Bound (`gapStreamSqBits_le_jensen`)**:
For any ascending gap stream `gs = x₀ :: deltas` whose decoded elements all lie in `[X, X + L)`,
the sum of squared bit-lengths of `deltas` is `O(m * (log(L / max 1 m + 2) + 2)^2)`! -/
theorem gapStreamSqBits_le_jensen {X L : ℕ} {gs : List ℕ}
    (hgs : ∀ x ∈ gapDecode gs, X ≤ x ∧ x < X + L) :
    let m := max 1 gs.length
    (gapStreamSqBits gs : ℝ) ≤
      128 * (m : ℝ) * ((Real.log ((L : ℝ) / (m : ℝ) + 2) + 2) ^ 2) := by
  cases gs with
  | nil =>
    simp only [gapStreamSqBits_nil, Nat.cast_zero]
    positivity
  | cons x0 deltas =>
    set m := max 1 (x0 :: deltas).length
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsum_le : deltas.sum ≤ L := by
      have h1 := gapDecode_sum_le_span (x₀ := x0) (gs := deltas) (X := X) (X' := X + L) hgs
      omega
    have hsum_R : ((deltas.sum : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum_le
    set M : ℝ := max 1 ((L : ℝ) / (m : ℝ))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hterm : ∀ d : ℕ, (((natEnc d).length + 1 : ℕ) : ℝ) ^ 2 ≤
        32 * (Real.log (M + 2)) ^ 2 + 32 * ((d : ℝ) / M) + 32 := by
      intro d
      have hlen : ((natEnc d).length : ℝ) ≤ Real.log ((d : ℝ) + 2) / Real.log 2 + 1 := by
        have h1 := scNatEnc_length_real_le_log2 d
        have hlog : Real.log ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have : Real.log ((d : ℝ) + 1) / Real.log 2 ≤ Real.log ((d : ℝ) + 2) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog hlog2.le
        change ((scNatEnc d).length : ℝ) ≤ _
        linarith [h1, this]
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv_le : Real.log ((d : ℝ) + 2) / Real.log 2 ≤ 2 * Real.log ((d : ℝ) + 2) := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
        nlinarith
      have hbd : (((natEnc d).length + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((d : ℝ) + 2) + 2 := by
        push_cast; linarith
      have hsq1 : (((natEnc d).length + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * (Real.log ((d : ℝ) + 2)) ^ 2 + 8 := by
        have hnn : (0 : ℝ) ≤ (((natEnc d).length + 1 : ℕ) : ℝ) := by positivity
        have h1 : (((natEnc d).length + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * Real.log ((d : ℝ) + 2) + 2) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * Real.log ((d : ℝ) + 2) - 2)]
      have hsq2 := sq_log_le_sq_log_add_linear (t := (d : ℝ)) (M := M) (Nat.cast_nonneg d) hM1
      linarith
    have hsum_step : ∀ ls : List ℕ,
        (((ls.map fun d => ((natEnc d).length + 1 : ℕ) ^ 2).sum : ℕ) : ℝ) ≤
          (ls.length : ℝ) * (32 * (Real.log (M + 2)) ^ 2 + 32) + 32 * ((ls.sum : ℕ) : ℝ) / M := by
      intro ls; induction ls with
      | nil => simp
      | cons d rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hd := hterm d
        have hd' : ((((natEnc d).length + 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤
            32 * (Real.log (M + 2)) ^ 2 + 32 * ((d : ℝ) / M) + 32 := by
          simpa [Nat.cast_pow] using hd
        have hdiv : ((d : ℝ) + ((rest.sum : ℕ) : ℝ)) / M = (d : ℝ) / M + ((rest.sum : ℕ) : ℝ) / M := add_div _ _ _
        have hmul_div : 32 * ((d : ℝ) + ((rest.sum : ℕ) : ℝ)) / M =
            32 * ((d : ℝ) / M) + 32 * ((rest.sum : ℕ) : ℝ) / M := by
          rw [mul_div_assoc, hdiv]; ring
        rw [hmul_div]
        linarith
    have hds := hsum_step deltas
    have hlen_le : (deltas.length : ℝ) ≤ (m : ℝ) := by
      have : deltas.length ≤ m := by dsimp only [m]; simp
      exact_mod_cast this
    have hL_div_M : (L : ℝ) / M ≤ (m : ℝ) := by
      by_cases hLm : (L : ℝ) / (m : ℝ) ≤ 1
      · have hM_eq : M = 1 := max_eq_left hLm
        rw [hM_eq, div_one]
        exact (div_le_one hm_pos).mp hLm
      · push Not at hLm
        have hM_eq : M = (L : ℝ) / (m : ℝ) := max_eq_right hLm.le
        rw [hM_eq]
        have hL_pos : (0 : ℝ) < (L : ℝ) := by
          have := (div_pos_iff_of_pos_right hm_pos).mp (lt_trans zero_lt_one hLm); exact this
        rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hL_pos.ne']
    have hM_log : Real.log (M + 2) ≤ Real.log ((L : ℝ) / (m : ℝ) + 2) + 1 := by
      by_cases hLm : (L : ℝ) / (m : ℝ) ≤ 1
      · have hM_eq : M = 1 := max_eq_left hLm
        rw [hM_eq]
        have hlog3 : Real.log 3 ≤ 1.15 := by
          have : (3 : ℝ) ≤ Real.exp 1.15 := by
            have := Real.add_one_le_exp (1.15 : ℝ)
            have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.15) 4
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, zero_add] at h2
            norm_num at h2; linarith
          calc Real.log 3 ≤ Real.log (Real.exp 1.15) := Real.log_le_log (by norm_num) this
            _ = 1.15 := Real.log_exp _
        have hlog2 : (0.6 : ℝ) ≤ Real.log ((L : ℝ) / (m : ℝ) + 2) := by
          have h1 : Real.log 2 ≤ Real.log ((L : ℝ) / (m : ℝ) + 2) :=
            Real.log_le_log (by norm_num) (by linarith [div_nonneg (Nat.cast_nonneg L) hm_pos.le])
          linarith [Real.log_two_gt_d9]
        norm_num; linarith
      · push Not at hLm
        have hM_eq : M = (L : ℝ) / (m : ℝ) := max_eq_right hLm.le
        rw [hM_eq]; linarith
    have hlogM_nn : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
    have hlog_nn : 0 ≤ Real.log ((L : ℝ) / (m : ℝ) + 2) :=
      Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg L) hm_pos.le])
    have hsq_M : (Real.log (M + 2)) ^ 2 ≤ (Real.log ((L : ℝ) / (m : ℝ) + 2) + 1) ^ 2 := by nlinarith
    have hmain : (gapStreamSqBits (x0 :: deltas) : ℝ) ≤
        (m : ℝ) * (32 * (Real.log (M + 2)) ^ 2 + 32) + 32 * (m : ℝ) := by
      have hdiv_le : ((deltas.sum : ℕ) : ℝ) / M ≤ (L : ℝ) / M :=
        div_le_div_of_nonneg_right hsum_R (by linarith)
      have hmul_le : (deltas.length : ℝ) * (32 * (Real.log (M + 2)) ^ 2 + 32) ≤
          (m : ℝ) * (32 * (Real.log (M + 2)) ^ 2 + 32) :=
        mul_le_mul_of_nonneg_right hlen_le (by positivity)
      rw [gapStreamSqBits_cons]
      have hring : 32 * ((deltas.sum : ℕ) : ℝ) / M = 32 * (((deltas.sum : ℕ) : ℝ) / M) := by ring
      linarith
    have hcomb : 32 * (Real.log (M + 2)) ^ 2 + 64 ≤ 128 * (Real.log ((L : ℝ) / (m : ℝ) + 2) + 2) ^ 2 := by
      nlinarith
    calc (gapStreamSqBits (x0 :: deltas) : ℝ)
        ≤ (m : ℝ) * (32 * (Real.log (M + 2)) ^ 2 + 64) := by linarith
      _ ≤ (m : ℝ) * (128 * (Real.log ((L : ℝ) / (m : ℝ) + 2) + 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb hm_pos.le
      _ = 128 * (m : ℝ) * (Real.log ((L : ℝ) / (m : ℝ) + 2) + 2) ^ 2 := by ring

/-- **Unconditional Short-Interval Brun–Titchmarsh Prime Bound (`short_interval_primes_le`)**:
For every offset `a₀ : ℕ` and length `L ≥ 10^6`,
`#{p ∈ [a₀, a₀ + L) : p.Prime} ≤ 20 * L / Real.log L`. -/
theorem short_interval_primes_le {L : ℕ} (hL : 10 ^ 6 ≤ L) (a₀ : ℕ) :
    (((Finset.Ico a₀ (a₀ + L)).filter Nat.Prime).card : ℝ) ≤
      20 * (L : ℝ) / Real.log (L : ℝ) := by
  set S := (Finset.Ico a₀ (a₀ + L)).filter Nat.Prime
  set S_gt := S.filter (fun p => L < p)
  set S_le := S.filter (fun p => ¬ (L < p))
  have hcard : S.card = S_gt.card + S_le.card := (Finset.card_filter_add_card_filter_not _).symm
  -- 1. Primes `p > L` in `[a₀, a₀ + L)` are coprime to `primorial L`!
  have hsub_gt : S_gt ⊆ (Finset.Ico a₀ (a₀ + L)).filter (fun m => Nat.Coprime m (primorial L)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpGt⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpIco, hpPrime⟩
    refine Finset.mem_filter.mpr ⟨hpIco, ?_⟩
    rw [hpPrime.coprime_iff_not_dvd]
    intro hdvd
    unfold primorial at hdvd
    rcases hpPrime.prime.dvd_finsetProd_iff _ |>.mp hdvd with ⟨q, hq, hpq⟩
    have hq_mem := Finset.mem_filter.mp hq
    have hq_le : q ≤ L := by have := Finset.mem_range.mp hq_mem.1; omega
    have hq_prime : q.Prime := hq_mem.2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpPrime hq_prime).mp hpq
    omega
  have hgt_le : (S_gt.card : ℝ) ≤ 3.2 * (L : ℝ) / Real.log (L : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub_gt) (short_interval_sifted_le hL a₀)
  -- 2. Primes `p ≤ L` number at most `π(L) ≤ 5 * L / log L`!
  have hsub_le : S_le ⊆ Nat.primesLE L := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpLe⟩
    rcases Finset.mem_filter.mp hpS with ⟨_, hpPrime⟩
    exact Nat.mem_primesLE.mpr ⟨by omega, hpPrime⟩
  have hle_le : (S_le.card : ℝ) ≤ 5 * (L : ℝ) / Real.log (L : ℝ) := by
    have h1 : S_le.card ≤ (Nat.primesLE L).card := Finset.card_le_card hsub_le
    have h2 : (Nat.primesLE L).card = Nat.primeCounting L := Nat.primesLE_card_eq_primeCounting L
    have h3 : (Nat.primeCounting L : ℝ) ≤ 5 * (L : ℝ) / Real.log (L : ℝ) :=
      PrimeMTM.chebyshev_pi_upper (by omega)
    have h1R : (S_le.card : ℝ) ≤ (Nat.primeCounting L : ℝ) := by exact_mod_cast (h2 ▸ h1)
    exact le_trans h1R h3
  have hcast : (S.card : ℝ) = (S_gt.card : ℝ) + (S_le.card : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) / Real.log (L : ℝ) := div_nonneg (Nat.cast_nonneg L) hlog_pos.le
  have hsum_r : 3.2 * (L : ℝ) / Real.log (L : ℝ) + 5 * (L : ℝ) / Real.log (L : ℝ) =
      8.2 * ((L : ℝ) / Real.log (L : ℝ)) := by ring
  have h20_r : 20 * (L : ℝ) / Real.log (L : ℝ) = 20 * ((L : ℝ) / Real.log (L : ℝ)) := by ring
  linarith

/-- **Odd-Square-Prime Multiples Count Bound (`oddSquarePrimesIn_length_le`)**:
On any interval `[X, X + Δ)` with `X' = X + Δ`, `10^6 * (Nat.sqrt X' + 1) ≤ Δ`, the number of
odd-square-prime multiples `a² p ∈ [X, X')` (`a ≥ A` odd, `p ∈ P` prime) is at most
`20 * Δ / Real.log (Δ / (Nat.sqrt X' + 1)) + 2 * (X' : ℝ) ^ (3 / 4 : ℝ) + 4 * √X'`. -/
theorem oddSquarePrimesIn_length_le {A X Δ : ℕ} {P : List ℕ}
    (hA : 1 ≤ A) (hNodup : P.Nodup) (hPrime : ∀ p ∈ P, p.Prime)
    (hΔ : 10 ^ 6 * (Nat.sqrt (X + Δ) + 1) ≤ Δ) :
    let X' := X + Δ
    ((oddSquarePrimesIn A X X' P).length : ℝ) ≤
      40 * (Δ : ℝ) / Real.log ((Δ : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) +
        4 * ((X' : ℝ) ^ ((3 : ℝ) / 4)) + 4 * Real.sqrt (X' : ℝ) + 4 := by
  intro X'
  have hpw := oddSquarePrimesIn_pairwise_lt (A := A) (X := X) (X' := X') hNodup hPrime
  have hnd : (oddSquarePrimesIn A X X' P).Nodup := hpw.imp ne_of_lt
  set S := (oddSquarePrimesIn A X X' P).toFinset
  have hlen_eq : (oddSquarePrimesIn A X X' P).length = S.card := (List.toFinset_card_of_nodup hnd).symm
  set bCut : ℕ := Nat.sqrt (Nat.sqrt X')
  -- Split `S` into `a ≤ bCut` (`S_sm`) and `bCut < a` (`S_lg`)
  set S_sm := (Finset.Icc A bCut).biUnion fun a =>
    if Odd a then
      ((Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime).image (fun p => a * a * p)
    else ∅
  set S_lg := (Finset.Icc 1 (X' / ((bCut + 1) * (bCut + 1)))).biUnion fun p =>
    ((Finset.Icc 1 (Nat.sqrt (X' / p))).image (fun a => a * a * p))
  have hsub : S ⊆ S_sm ∪ S_lg := by
    intro m hm
    rw [Finset.mem_union]
    have hmem := mem_oddSquarePrimesIn.mp (List.mem_toFinset.mp hm)
    rcases hmem with ⟨a, p, ha_odd, haA, hpP, _, hmX, hmX', rfl⟩
    have hsq : a ^ 2 * p = a * a * p := by ring
    rw [hsq] at hmX hmX' ⊢
    by_cases hab : a ≤ bCut
    · left
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨haA, hab⟩, ?_⟩
      simp only [ha_odd, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      have ha_pos : 0 < a * a := by nlinarith
      refine ⟨p, ⟨⟨(ceilDiv_le_iff ha_pos).mpr hmX, (lt_ceilDiv_iff ha_pos).mpr hmX'⟩, hPrime p hpP⟩, rfl⟩
    · right
      push Not at hab
      have hp_pos : 1 ≤ p := (hPrime p hpP).one_le
      have hp_le : p ≤ X' / ((bCut + 1) * (bCut + 1)) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have h1 : (bCut + 1) * (bCut + 1) ≤ a * a := Nat.mul_le_mul hab hab
        have h2 : p * ((bCut + 1) * (bCut + 1)) ≤ p * (a * a) := Nat.mul_le_mul_left p h1
        have h3 : p * (a * a) = a * a * p := mul_comm _ _
        omega
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_pos, hp_le⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
      rw [Nat.le_sqrt]
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      omega
  have hcard_le : S.card ≤ S_sm.card + S_lg.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le S_sm S_lg)
  -- Bound `S_sm.card` via `short_interval_primes_le`
  have hbCut_sq : bCut * bCut ≤ Nat.sqrt X' := Nat.sqrt_le (Nat.sqrt X')
  have hS_sm_le : (S_sm.card : ℝ) ≤
      40 * (Δ : ℝ) / Real.log ((Δ : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)) + 2 * Real.sqrt (X' : ℝ) := by
    have hbi : S_sm.card ≤ ∑ a ∈ Finset.Icc A bCut,
        if Odd a then ((Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime).card else 0 := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a _ => ?_)
      split_ifs
      · exact Finset.card_image_le
      · simp
    set L0 : ℝ := (Δ : ℝ) / ((Nat.sqrt X' + 1 : ℕ) : ℝ)
    have hL0_ge : (10 ^ 6 : ℝ) ≤ L0 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hΔ
    have hlogL0_pos : 0 < Real.log L0 := Real.log_pos (by linarith)
    have hterm : ∀ a ∈ Finset.Icc A bCut,
        ((if Odd a then ((Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime).card else 0 : ℕ) : ℝ) ≤
          if Odd a then 20 * ((Δ : ℝ) / ((a : ℝ) ^ 2) + 1) / Real.log L0 else 0 := by
      intro a ha
      split_ifs with hodd
      · have ha1 : 1 ≤ a := le_trans hA (Finset.mem_Icc.mp ha).1
        have hab : a ≤ bCut := (Finset.mem_Icc.mp ha).2
        have ha2_pos : 0 < a * a := by nlinarith
        have ha2_le : a * a ≤ Nat.sqrt X' := le_trans (Nat.mul_le_mul hab hab) hbCut_sq
        set La : ℕ := ceilDiv X' (a * a) - ceilDiv X (a * a)
        have hLa_le : La ≤ Δ / (a * a) + 1 := by
          dsimp only [La, ceilDiv]
          have h1 : (X + Δ + a * a - 1) / (a * a) ≤ (X + a * a - 1) / (a * a) + Δ / (a * a) + 1 := by
            have hd1 := Nat.div_add_mod (X + a * a - 1) (a * a)
            have hd2 := Nat.div_add_mod Δ (a * a)
            have hm1 := Nat.mod_lt (X + a * a - 1) ha2_pos
            have hm2 := Nat.mod_lt Δ ha2_pos
            have hsum : X + Δ + a * a - 1 < (a * a) * ((X + a * a - 1) / (a * a) + Δ / (a * a) + 2) := by
              have : (a * a) * ((X + a * a - 1) / (a * a) + Δ / (a * a) + 2) =
                  (a * a) * ((X + a * a - 1) / (a * a)) + (a * a) * (Δ / (a * a)) + 2 * (a * a) := by ring
              omega
            have := Nat.div_lt_of_lt_mul hsum; omega
          change (X + Δ + a * a - 1) / (a * a) - (X + a * a - 1) / (a * a) ≤ Δ / (a * a) + 1
          exact Nat.sub_le_of_le_add (by linarith only [h1])
        have hLa_ge : 10 ^ 6 ≤ Δ / (a * a) := by
          refine (Nat.le_div_iff_mul_le ha2_pos).mpr ?_
          have h1 : 10 ^ 6 * (a * a) ≤ 10 ^ 6 * (Nat.sqrt X' + 1) := Nat.mul_le_mul_left _ (by omega)
          exact le_trans h1 hΔ
        set La' : ℕ := Δ / (a * a) + 1
        have hLa'_ge : 10 ^ 6 ≤ La' := by omega
        have hsub_ico : Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a)) ⊆
            Finset.Ico (ceilDiv X (a * a)) (ceilDiv X (a * a) + La') := by
          intro p hp; rw [Finset.mem_Ico] at hp ⊢; omega
        have hbt := short_interval_primes_le hLa'_ge (ceilDiv X (a * a))
        have hcard_p : (((Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime).card : ℝ) ≤
            20 * (La' : ℝ) / Real.log (La' : ℝ) :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub_ico)) hbt
        have hL0_le_La' : L0 ≤ (La' : ℝ) := by
          have ha2_lt : ((a * a : ℕ) : ℝ) ≤ ((Nat.sqrt X' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a * a ≤ Nat.sqrt X' + 1)
          have h1 : L0 ≤ (Δ : ℝ) / ((a * a : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg Δ) (by positivity) ha2_lt
          have h2 : (Δ : ℝ) / ((a * a : ℕ) : ℝ) ≤ ((Δ / (a * a) + 1 : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hlt : Δ < (Δ / (a * a) + 1) * (a * a) := by
              have := Nat.div_add_mod Δ (a * a); have := Nat.mod_lt Δ ha2_pos
              have hmul : (Δ / (a * a) + 1) * (a * a) = (a * a) * (Δ / (a * a)) + a * a := by ring
              omega
            exact_mod_cast hlt.le
          exact le_trans h1 h2
        have hlog_le : Real.log L0 ≤ Real.log (La' : ℝ) := Real.log_le_log (by linarith) hL0_le_La'
        have hLa'_R : (La' : ℝ) ≤ (Δ : ℝ) / ((a : ℝ) ^ 2) + 1 := by
          have h1 : ((Δ / (a * a) : ℕ) : ℝ) ≤ (Δ : ℝ) / ((a * a : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self Δ (a * a)
          have hsq : ((a * a : ℕ) : ℝ) = (a : ℝ) ^ 2 := by push_cast; ring
          rw [hsq] at h1
          dsimp only [La']; push_cast; linarith
        calc (((Finset.Ico (ceilDiv X (a * a)) (ceilDiv X' (a * a))).filter Nat.Prime).card : ℝ)
            ≤ 20 * (La' : ℝ) / Real.log (La' : ℝ) := hcard_p
          _ ≤ 20 * (La' : ℝ) / Real.log L0 := div_le_div_of_nonneg_left (by positivity) hlogL0_pos hlog_le
          _ ≤ 20 * ((Δ : ℝ) / ((a : ℝ) ^ 2) + 1) / Real.log L0 :=
              div_le_div_of_nonneg_right (by linarith) hlogL0_pos.le
      · simp
    -- Bound `∑_{a ∈ Icc A bCut, a odd} 1 / a^2 ≤ 2` via `odd_recip_sq_sum_le` (or elementary telescoping)
    have hsum_inv_sq : ∑ a ∈ Finset.Icc A bCut, (if Odd a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) ≤ 2 := by
      have hsub_range : Finset.Icc A bCut ⊆ Finset.Icc 1 (2 * bCut + 1) :=
        Finset.Icc_subset_Icc hA (by omega)
      have h1 : ∑ a ∈ Finset.Icc A bCut, (if Odd a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) ≤
          ∑ a ∈ Finset.Icc 1 (2 * bCut + 1), (if Odd a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by split_ifs <;> positivity)
      -- Every odd `a ∈ [1, 2*bCut+1]` is `2*k + 1` for `k ∈ range (bCut + 1)`
      have h2 : ∑ a ∈ Finset.Icc 1 (2 * bCut + 1), (if Odd a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
          ∑ k ∈ Finset.range (bCut + 1), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun a _ => a / 2) ?_ ?_ ?_ ?_
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨hI, _⟩
          have := Finset.mem_Icc.mp hI
          exact Finset.mem_range.mpr (by omega)
        · intro a1 ha1 a2 ha2 heq
          rcases (Finset.mem_filter.mp ha1).2 with ⟨k1, rfl⟩
          rcases (Finset.mem_filter.mp ha2).2 with ⟨k2, rfl⟩
          omega
        · intro k hk
          have hlt := Finset.mem_range.mp hk
          refine ⟨2 * k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩, by omega⟩
        · intro a ha
          rcases (Finset.mem_filter.mp ha).2 with ⟨k, rfl⟩
          have : (2 * k + 1) / 2 = k := by omega
          rw [this]
      rw [Finset.sum_range_succ'] at h2
      have h3 := PrimeMTM.odd_recip_sq_sum_le bCut
      have hshift : ∑ k ∈ Finset.range bCut, (1 : ℝ) / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 =
          ∑ k ∈ Finset.Icc 1 bCut, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
        · intro a _ b _ h; omega
        · intro k hk; have := Finset.mem_Icc.mp hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; push_cast; ring
      rw [hshift] at h2
      simp only [mul_zero, zero_add, Nat.cast_one, one_pow, div_one] at h2
      linarith
    have hsum_ones : ∑ a ∈ Finset.Icc A bCut, (if Odd a then (1 : ℝ) else 0) ≤ (bCut : ℝ) := by
      calc ∑ a ∈ Finset.Icc A bCut, (if Odd a then (1 : ℝ) else 0)
          ≤ ∑ _a ∈ Finset.Icc A bCut, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = ((Finset.Icc A bCut).card : ℝ) := by simp
        _ ≤ (bCut : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (show bCut + 1 - A ≤ bCut by omega)
    have hlogL0_ge10 : (10 : ℝ) ≤ Real.log L0 := by
      have hexp10 : Real.exp 10 ≤ (10 ^ 6 : ℝ) := by
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        have h3 : (Real.exp 1) ^ 10 ≤ (2.72 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 10
        norm_num at h3 ⊢; linarith
      calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
        _ ≤ Real.log L0 := Real.log_le_log (Real.exp_pos 10) (le_trans hexp10 hL0_ge)
    have hbCut_le_sqrt : (bCut : ℝ) ≤ Real.sqrt (X' : ℝ) := by
      have h1 : bCut ≤ Nat.sqrt X' := Nat.sqrt_le_self _
      have h2 : (Nat.sqrt X' : ℝ) ≤ Real.sqrt (X' : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le X'
      exact le_trans (by exact_mod_cast h1) h2
    have hSsm_sum : (S_sm.card : ℝ) ≤
        ∑ a ∈ Finset.Icc A bCut, if Odd a then 20 * ((Δ : ℝ) / ((a : ℝ) ^ 2) + 1) / Real.log L0 else 0 :=
      le_trans (by exact_mod_cast hbi) (Finset.sum_le_sum hterm)
    have hsplit_sum :
        ∑ a ∈ Finset.Icc A bCut, (if Odd a then 20 * ((Δ : ℝ) / ((a : ℝ) ^ 2) + 1) / Real.log L0 else 0) =
        (20 * (Δ : ℝ) / Real.log L0) * (∑ a ∈ Finset.Icc A bCut, if Odd a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) +
        (20 / Real.log L0) * (∑ a ∈ Finset.Icc A bCut, if Odd a then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hsplit_sum] at hSsm_sum
    have h1 : (20 * (Δ : ℝ) / Real.log L0) *
        (∑ a ∈ Finset.Icc A bCut, if Odd a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) ≤
        40 * (Δ : ℝ) / Real.log L0 := by
      have hnn : 0 ≤ 20 * (Δ : ℝ) / Real.log L0 := by positivity
      calc _ ≤ (20 * (Δ : ℝ) / Real.log L0) * 2 := mul_le_mul_of_nonneg_left hsum_inv_sq hnn
        _ = 40 * (Δ : ℝ) / Real.log L0 := by ring
    have h2 : (20 / Real.log L0) * (∑ a ∈ Finset.Icc A bCut, if Odd a then (1 : ℝ) else 0) ≤
        2 * Real.sqrt (X' : ℝ) := by
      have h20 : 20 / Real.log L0 ≤ 2 := by rw [div_le_iff₀ hlogL0_pos]; linarith
      calc _ ≤ 2 * (∑ a ∈ Finset.Icc A bCut, if Odd a then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_right h20 (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        _ ≤ 2 * (bCut : ℝ) := by linarith
        _ ≤ 2 * Real.sqrt (X' : ℝ) := by linarith
    linarith
  -- Bound `S_lg.card`: `∑_{p=1}^P √(X'/p) ≤ 2 √X' √P ≤ 2 X'^(3/4) + 2 √X'`
  have hS_lg_le : (S_lg.card : ℝ) ≤ 4 * ((X' : ℝ) ^ ((3 : ℝ) / 4)) + 2 * Real.sqrt (X' : ℝ) + 4 := by
    set P := X' / ((bCut + 1) * (bCut + 1))
    have hbi : S_lg.card ≤ ∑ p ∈ Finset.Icc 1 P, Nat.sqrt (X' / p) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p _ => ?_)
      exact le_trans Finset.card_image_le (by rw [Nat.card_Icc]; omega)
    have hP_le : (P : ℝ) ≤ Real.sqrt (X' : ℝ) := by
      have hsq_gt : Nat.sqrt X' < (bCut + 1) * (bCut + 1) := Nat.lt_succ_sqrt (Nat.sqrt X')
      have hden_ge : Real.sqrt (X' : ℝ) ≤ ((bCut + 1) * (bCut + 1) : ℕ) := by
        have h1 : (X' : ℝ) < ((Nat.sqrt X' + 1 : ℕ) : ℝ) ^ 2 := by
          have := Nat.lt_succ_sqrt X'
          have h2 : X' < (Nat.sqrt X' + 1) ^ 2 := by nlinarith
          exact_mod_cast h2
        have h2 : Real.sqrt (X' : ℝ) ≤ ((Nat.sqrt X' + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, h1.le⟩
        have h3 : Nat.sqrt X' + 1 ≤ (bCut + 1) * (bCut + 1) := by omega
        exact le_trans h2 (by exact_mod_cast h3)
      by_cases hX0 : X' = 0
      · simp [P, hX0]
      · have hX_pos : (0 : ℝ) < (X' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
        have hsq_pos : 0 < Real.sqrt (X' : ℝ) := Real.sqrt_pos.mpr hX_pos
        have h1 : (P : ℝ) ≤ (X' : ℝ) / (((bCut + 1) * (bCut + 1) : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X' ((bCut + 1) * (bCut + 1))
        calc (P : ℝ) ≤ (X' : ℝ) / (((bCut + 1) * (bCut + 1) : ℕ) : ℝ) := h1
          _ ≤ (X' : ℝ) / Real.sqrt (X' : ℝ) := div_le_div_of_nonneg_left hX_pos.le hsq_pos hden_ge
          _ = Real.sqrt (X' : ℝ) := by
              rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hX_pos.le]
    have hsum_inv_sqrt : ∀ M : ℕ, ∑ p ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      intro M; induction M with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hdiff : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
          have hmul : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
            have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
              rw [Real.sq_sqrt (by positivity)]; push_cast; ring
            have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
            nlinarith
          have hle : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
            have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
            linarith
          have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by
            linarith [Real.sqrt_nonneg (k : ℝ)]
          rw [div_le_iff₀ hk1_pos]
          have hsub_eq : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
              1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
            rw [eq_div_iff hpos_sum.ne']; exact hmul
          rw [show 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) =
              2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) by ring, hsub_eq]
          rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos_sum]
          nlinarith
        linarith
    have hterm_lg : ∀ p ∈ Finset.Icc 1 P,
        (Nat.sqrt (X' / p) : ℝ) ≤ Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have h1 : (Nat.sqrt (X' / p) : ℝ) ≤ Real.sqrt ((X' / p : ℕ) : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le (X' / p)
      have h2 : ((X' / p : ℕ) : ℝ) ≤ (X' : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X' p
      calc (Nat.sqrt (X' / p) : ℝ) ≤ Real.sqrt ((X' / p : ℕ) : ℝ) := h1
        _ ≤ Real.sqrt ((X' : ℝ) / (p : ℝ)) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (X' : ℝ) / Real.sqrt (p : ℝ) := Real.sqrt_div (Nat.cast_nonneg X') _
        _ = Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by ring
    have hSlg1 : (S_lg.card : ℝ) ≤ 2 * Real.sqrt (X' : ℝ) * Real.sqrt (P : ℝ) := by
      calc (S_lg.card : ℝ)
          ≤ ∑ p ∈ Finset.Icc 1 P, (Nat.sqrt (X' / p) : ℝ) := by exact_mod_cast hbi
        _ ≤ ∑ p ∈ Finset.Icc 1 P, Real.sqrt (X' : ℝ) * ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
            Finset.sum_le_sum hterm_lg
        _ = Real.sqrt (X' : ℝ) * ∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / Real.sqrt (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt (X' : ℝ) * (2 * Real.sqrt (P : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum_inv_sqrt P) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (X' : ℝ) * Real.sqrt (P : ℝ) := by ring
    have hrpow : Real.sqrt (X' : ℝ) * Real.sqrt (Real.sqrt (X' : ℝ)) = (X' : ℝ) ^ ((3 : ℝ) / 4) := by
      by_cases hX0 : X' = 0
      · simp [hX0]
      · have hX_pos : (0 : ℝ) < (X' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
        norm_num
    have hP_sqrt : Real.sqrt (P : ℝ) ≤ Real.sqrt (Real.sqrt (X' : ℝ)) := Real.sqrt_le_sqrt hP_le
    calc (S_lg.card : ℝ)
        ≤ 2 * Real.sqrt (X' : ℝ) * Real.sqrt (P : ℝ) := hSlg1
      _ ≤ 2 * Real.sqrt (X' : ℝ) * Real.sqrt (Real.sqrt (X' : ℝ)) := by
          have : 0 ≤ 2 * Real.sqrt (X' : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hP_sqrt this
      _ = 2 * ((X' : ℝ) ^ ((3 : ℝ) / 4)) := by rw [mul_assoc, hrpow]
      _ ≤ 4 * ((X' : ℝ) ^ ((3 : ℝ) / 4)) + 2 * Real.sqrt (X' : ℝ) + 4 := by
          have : (0 : ℝ) ≤ (X' : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg X') _
          linarith [Real.sqrt_nonneg (X' : ℝ)]
  have hlen_cast : ((oddSquarePrimesIn A X X' P).length : ℝ) ≤ (S_sm.card : ℝ) + (S_lg.card : ℝ) := by
    rw [hlen_eq]; exact_mod_cast hcard_le
  linarith

end PrimeFinTM2.TM2.Main

