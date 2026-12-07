import Mathlib.Data.Nat.Log
import PrimeFinTM2.StackMachine.PairAndConditional

/-!
# Verified Tape Merge Sort on `FinTM2`

Implements and verifies a genuine bottom-up $O(L \log k)$-time, $O(L)$-space tape merge sort on
Mathlib's `Turing.FinTM2` via `StackProg` and `TM2Spec.loop`:
1. Pure bottom-up merge sort `mergeSortRec : List (ℕ × List Bool) → List (ℕ × List Bool)` and
   `mergeSortNat : List ℕ → List ℕ`, with permutation, sortedness, and $O(\log k)$ pass bounds.
2. Exact linear-scan LSB-first binary comparison `bitsLeAux` on `Computability.encodingNatBool`.
3. Reusable Bool-stack scanning combinators (`copyDoubleBlockProg`, `decodeDoubleBlockProg`,
   `doublePushRevProg`).
4. Single-pass `tmMergePairsStep` merging adjacent runs in linear space and $O(L + k W)$ time,
   iterated via `TM2Spec.loop` into `tmMergeSortLoop`.
5. Top-level `tmMergeSortRec` (over `listBitEnc (pairBitEnc encodingNatBool.encode id)`) and
   `tmMergeSortNat` (over `listBitEnc encodingNatBool.encode`), with clean time and space bounds.
-/

open Turing Computability StateTransition PrimeFinTM2.Model

namespace PrimeFinTM2.TM2.TapeSubroutines

open PrimeFinTM2.TM2 StackProg

/-! ## Section 1: Pure Merge Sort Specification & Correctness -/

/-- A key-value record sorted by its natural-number key `.1`. -/
abbrev Record := ℕ × List Bool

/-- Merge two lists of records in ascending order of `.1` (`≤`). -/
def mergeTwo : List Record → List Record → List Record
  | [], r2 => r2
  | r1, [] => r1
  | x :: xs, y :: ys =>
      if x.1 ≤ y.1 then x :: mergeTwo xs (y :: ys)
      else y :: mergeTwo (x :: xs) ys
termination_by r1 r2 => r1.length + r2.length

theorem mergeTwo_perm : ∀ r1 r2 : List Record, (mergeTwo r1 r2).Perm (r1 ++ r2)
  | [], r2 => by simp [mergeTwo]
  | x :: xs, [] => by simp [mergeTwo]
  | x :: xs, y :: ys => by
    unfold mergeTwo
    split_ifs with hxy
    · exact (mergeTwo_perm xs (y :: ys)).cons x
    · have ih := mergeTwo_perm (x :: xs) ys
      have h1 : (y :: mergeTwo (x :: xs) ys).Perm (y :: (x :: xs ++ ys)) := ih.cons y
      have h2 : (y :: (x :: xs ++ ys)).Perm (x :: xs ++ y :: ys) := by
        simpa using (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm
      exact h1.trans h2
termination_by r1 r2 => r1.length + r2.length

theorem mergeTwo_length (r1 r2 : List Record) :
    (mergeTwo r1 r2).length = r1.length + r2.length := by
  have h := (mergeTwo_perm r1 r2).length_eq
  simpa using h

theorem mergeTwo_sorted : ∀ {r1 r2 : List Record},
    r1.Pairwise (fun a b => a.1 ≤ b.1) →
    r2.Pairwise (fun a b => a.1 ≤ b.1) →
    (mergeTwo r1 r2).Pairwise (fun a b => a.1 ≤ b.1)
  | [], r2, _, h2 => by simpa [mergeTwo] using h2
  | x :: xs, [], h1, _ => by simpa [mergeTwo] using h1
  | x :: xs, y :: ys, h1, h2 => by
    rcases List.pairwise_cons.mp h1 with ⟨hx, hxs⟩
    rcases List.pairwise_cons.mp h2 with ⟨hy, hys⟩
    unfold mergeTwo
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, mergeTwo_sorted hxs (List.pairwise_cons.mpr ⟨hy, hys⟩)⟩
      intro z hz
      have hmem : z ∈ xs ++ y :: ys := (mergeTwo_perm xs (y :: ys)).mem_iff.mp hz
      rcases List.mem_append.mp hmem with hzx | hzy
      · exact hx z hzx
      · rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact hxy
        · exact le_trans hxy (hy z hzy')
    · have hyx : y.1 ≤ x.1 := by omega
      refine List.pairwise_cons.mpr ⟨?_, mergeTwo_sorted (List.pairwise_cons.mpr ⟨hx, hxs⟩) hys⟩
      intro z hz
      have hmem : z ∈ (x :: xs) ++ ys := (mergeTwo_perm (x :: xs) ys).mem_iff.mp hz
      rcases List.mem_append.mp hmem with hzx | hzy
      · rcases List.mem_cons.mp hzx with rfl | hzx'
        · exact hyx
        · exact le_trans hyx (hx z hzx')
      · exact hy z hzy
termination_by r1 r2 => r1.length + r2.length

/-- Merge adjacent pairs of sorted runs. -/
def mergePairs : List (List Record) → List (List Record)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rs => mergeTwo r1 r2 :: mergePairs rs

theorem mergePairs_length : ∀ rs : List (List Record),
    (mergePairs rs).length = (rs.length + 1) / 2
  | [] => rfl
  | [_] => by simp [mergePairs]
  | _ :: _ :: rs => by
    simp only [mergePairs, List.length_cons, mergePairs_length rs]
    omega

theorem mergePairs_flatten_perm : ∀ rs : List (List Record),
    (mergePairs rs).flatten.Perm rs.flatten
  | [] => List.Perm.refl []
  | [r] => List.Perm.refl (r ++ [])
  | r1 :: r2 :: rs => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mergeTwo_perm r1 r2).append (mergePairs_flatten_perm rs)

theorem mergePairs_sorted : ∀ {rs : List (List Record)},
    (∀ r ∈ rs, r.Pairwise (fun a b => a.1 ≤ b.1)) →
    ∀ r ∈ mergePairs rs, r.Pairwise (fun a b => a.1 ≤ b.1)
  | [], _, r, hr => by simp [mergePairs] at hr
  | [r0], h, r, hr => by
    simp [mergePairs] at hr; subst hr
    exact h r (by simp)
  | r1 :: r2 :: rs, h, r, hr => by
    simp only [mergePairs, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact mergeTwo_sorted (h r1 (by simp)) (h r2 (by simp))
    · exact mergePairs_sorted (fun u hu => h u (by simp [hu])) r hr'

/-- Single iteration step for `TM2Spec.loop`: stops when `rs.length ≤ 1`, otherwise calls `mergePairs`. -/
def mergeSortRunsStep : List (List Record) → List (List Record) ⊕ List (List Record)
  | [] => .inr []
  | [r] => .inr [r]
  | r1 :: r2 :: rest => .inl (mergePairs (r1 :: r2 :: rest))

/-- Iterate `mergePairs` until at most one run remains. -/
def mergeSortRuns : List (List Record) → List (List Record)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => mergeSortRuns (mergePairs (r1 :: r2 :: rest))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

/-- Number of `mergeSortRunsStep` evaluations until termination (always `≥ 1`). -/
def mergeSortPasses : List (List Record) → ℕ
  | [] => 1
  | [_] => 1
  | r1 :: r2 :: rest => 1 + mergeSortPasses (mergePairs (r1 :: r2 :: rest))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

theorem mergeSortPasses_eq : ∀ rs : List (List Record),
    mergeSortPasses rs = Nat.clog 2 (max 1 rs.length) + 1
  | [] => by simp [mergeSortPasses]
  | [r] => by simp [mergeSortPasses]
  | r1 :: r2 :: rest => by
    have ih := mergeSortPasses_eq (mergePairs (r1 :: r2 :: rest))
    rw [mergeSortPasses, ih, mergePairs_length]
    simp only [List.length_cons]
    have hmax1 : max 1 (rest.length + 1 + 1) = rest.length + 2 := by omega
    have hmax2 : max 1 ((rest.length + 1 + 1 + 1) / 2) = (rest.length + 3) / 2 := by omega
    rw [hmax1, hmax2]
    have hclog := Nat.clog_of_one_lt (b := 2) (n := rest.length + 2) (by omega) (by omega)
    have hdiv : (rest.length + 2 + 2 - 1) / 2 = (rest.length + 3) / 2 := by omega
    rw [hdiv] at hclog
    omega
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

theorem mergeSortPasses_le_log (rs : List (List Record)) :
    mergeSortPasses rs ≤ Nat.log 2 (rs.length + 1) + 2 := by
  rw [mergeSortPasses_eq]
  have h1 : Nat.clog 2 (max 1 rs.length) ≤ Nat.log 2 (max 1 rs.length) + 1 := by
    by_cases h0 : rs.length ≤ 1
    · have : max 1 rs.length = 1 := by omega
      rw [this]; simp
    · have hle : max 1 rs.length ≤ 2 ^ (Nat.log 2 (max 1 rs.length) + 1) :=
        le_of_lt (Nat.lt_pow_succ_log_self (by omega) _)
      exact Nat.clog_le_of_le_pow hle
  have h2 : Nat.log 2 (max 1 rs.length) ≤ Nat.log 2 (rs.length + 1) :=
    Nat.log_mono_right (by omega)
  omega

theorem mergeSortRuns_length_le_one : ∀ rs : List (List Record),
    (mergeSortRuns rs).length ≤ 1
  | [] => by simp [mergeSortRuns]
  | [r] => by simp [mergeSortRuns]
  | r1 :: r2 :: rest => by
    rw [mergeSortRuns]
    exact mergeSortRuns_length_le_one (mergePairs (r1 :: r2 :: rest))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

theorem mergeSortRuns_flatten_perm : ∀ rs : List (List Record),
    (mergeSortRuns rs).flatten.Perm rs.flatten
  | [] => by simp [mergeSortRuns]
  | [r] => by simp [mergeSortRuns]
  | r1 :: r2 :: rest => by
    rw [mergeSortRuns]
    exact (mergeSortRuns_flatten_perm (mergePairs (r1 :: r2 :: rest))).trans
      (mergePairs_flatten_perm (r1 :: r2 :: rest))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

theorem mergeSortRuns_sorted : ∀ (rs : List (List Record)),
    (∀ r ∈ rs, r.Pairwise (fun a b => a.1 ≤ b.1)) →
    ∀ r ∈ mergeSortRuns rs, r.Pairwise (fun a b => a.1 ≤ b.1)
  | [], _, r, hr => by simp [mergeSortRuns] at hr
  | [r0], h, r, hr => by
    simp [mergeSortRuns] at hr; subst hr
    exact h r (by simp)
  | r1 :: r2 :: rest, h, r, hr => by
    rw [mergeSortRuns] at hr
    exact mergeSortRuns_sorted (mergePairs (r1 :: r2 :: rest)) (mergePairs_sorted h) r hr
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

/-- Wrap each record as a singleton run. -/
def initRuns (xs : List Record) : List (List Record) :=
  xs.map (fun x => [x])

/-- Extract the single run produced by `mergeSortRuns` (or `[]` if empty). -/
def extractHeadRun (rs : List (List Record)) : List Record :=
  rs.headD []

lemma extractHeadRun_eq_flatten_of_length_le_one {rs : List (List Record)} (h : rs.length ≤ 1) :
    extractHeadRun rs = rs.flatten := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    cases rest with
    | nil => simp [extractHeadRun]
    | cons _ _ => simp at h

/-- Pure bottom-up merge sort on key-value records `Record := ℕ × List Bool`. -/
def mergeSortRec (xs : List Record) : List Record :=
  extractHeadRun (mergeSortRuns (initRuns xs))

theorem mergeSortRec_perm (xs : List Record) : (mergeSortRec xs).Perm xs := by
  unfold mergeSortRec
  rw [extractHeadRun_eq_flatten_of_length_le_one (mergeSortRuns_length_le_one _)]
  have h2 : (initRuns xs).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [initRuns, List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
      exact congrArg (x :: ·) ih
  have h1 := mergeSortRuns_flatten_perm (initRuns xs)
  rwa [h2] at h1

theorem mergeSortRec_sorted (xs : List Record) :
    (mergeSortRec xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold mergeSortRec
  have hinit : ∀ r ∈ initRuns xs, r.Pairwise (fun a b => a.1 ≤ b.1) := by
    intro r hr
    simp only [initRuns, List.mem_map] at hr
    rcases hr with ⟨x, _, rfl⟩
    simp
  have hruns := mergeSortRuns_sorted (initRuns xs) hinit
  cases hres : mergeSortRuns (initRuns xs) with
  | nil => simp [extractHeadRun]
  | cons r rest =>
    simp only [extractHeadRun, List.headD_cons]
    exact hruns r (by rw [hres]; simp)

/-- Pure bottom-up merge sort on `List ℕ`. -/
def mergeSortNat (xs : List ℕ) : List ℕ :=
  (mergeSortRec (xs.map (fun n => (n, [])))).map Prod.fst

theorem mergeSortNat_perm (xs : List ℕ) : (mergeSortNat xs).Perm xs := by
  unfold mergeSortNat
  have h := (mergeSortRec_perm (xs.map (fun n => (n, [])))).map Prod.fst
  simpa [List.map_map, Function.comp_def] using h

theorem mergeSortNat_sorted (xs : List ℕ) : (mergeSortNat xs).Pairwise (· ≤ ·) := by
  unfold mergeSortNat
  exact List.pairwise_map.mpr (mergeSortRec_sorted (xs.map (fun n => (n, []))))

/-! ## Section 2: LSB-First Stripped Binary Comparison on `encodingNatBool` -/

/-- Value of an LSB-first bit list in `ℕ`. -/
def valBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valBits bs

/-- A bit list is stripped if it has no trailing `false` bits (equivalently `[]` or ends in `true`). -/
def IsStripped : List Bool → Prop
  | [] => True
  | [b] => b = true
  | _ :: b2 :: bs => IsStripped (b2 :: bs)

lemma isStripped_tail {b : Bool} {bs : List Bool} (h : IsStripped (b :: bs)) : IsStripped bs := by
  cases bs with
  | nil => trivial
  | cons b2 bs' => exact h

lemma valBits_pos_of_isStripped_cons {b : Bool} {bs : List Bool}
    (h : IsStripped (b :: bs)) : 0 < valBits (b :: bs) := by
  induction bs generalizing b with
  | nil =>
    have hb : b = true := h
    subst hb; simp [valBits]
  | cons b2 bs' ih =>
    have hpos := ih (b := b2) h
    rw [valBits]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega

lemma valBits_encodePosNum (p : PosNum) : valBits (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    have hcast : ((PosNum.bit0 p : PosNum) : ℕ) = (p : ℕ) + (p : ℕ) := by
      simp [PosNum.cast_bit0]
    rw [encodePosNum, valBits, ih, hcast]
    simp; omega
  | bit1 p ih =>
    have hcast : ((PosNum.bit1 p : PosNum) : ℕ) = (p : ℕ) + (p : ℕ) + 1 := by
      simp [PosNum.cast_bit1]
    rw [encodePosNum, valBits, ih, hcast]
    simp; omega

lemma valBits_encodeNat (n : ℕ) : valBits (encodingNatBool.encode n) = n := by
  change valBits (encodeNum (n : Num)) = n
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hcast
    simp [encodeNum, valBits, ← hcast]
  | pos p =>
    rw [h] at hcast
    have hp : (p : ℕ) = n := by
      simpa [Num.cast_pos] using hcast
    rw [encodeNum, valBits_encodePosNum p, hp]

lemma isStripped_encodePosNum (p : PosNum) : IsStripped (encodePosNum p) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    cases h : encodePosNum p with
    | nil => exact absurd h (encodePosNum_nonempty p)
    | cons b bs =>
      rw [h] at ih
      simpa [encodePosNum, h, IsStripped] using ih
  | bit1 p ih =>
    cases h : encodePosNum p with
    | nil => exact absurd h (encodePosNum_nonempty p)
    | cons b bs =>
      rw [h] at ih
      simpa [encodePosNum, h, IsStripped] using ih

lemma isStripped_encodeNat (n : ℕ) : IsStripped (encodingNatBool.encode n) := by
  change IsStripped (encodeNum (n : Num))
  cases h : (n : Num) with
  | zero => trivial
  | pos p => exact isStripped_encodePosNum p

/-- Single-pass LSB-first comparison with tie-breaker accumulator `acc`. -/
def bitsLeAux : List Bool → List Bool → Bool → Bool
  | [], [], acc => acc
  | [], _ :: _, _ => true
  | _ :: _, [], _ => false
  | b1 :: t1, b2 :: t2, acc =>
      bitsLeAux t1 t2 (if b1 == b2 then acc else b2)

theorem bitsLeAux_spec : ∀ (l1 l2 : List Bool) (acc : Bool),
    IsStripped l1 → IsStripped l2 →
    bitsLeAux l1 l2 acc = decide (valBits l1 < valBits l2 ∨ (valBits l1 = valBits l2 ∧ acc = true))
  | [], [], acc, _, _ => by cases acc <;> simp [bitsLeAux, valBits]
  | [], b2 :: t2, acc, _, h2 => by
    have hpos := valBits_pos_of_isStripped_cons h2
    simp only [bitsLeAux]
    have h0 : valBits [] = 0 := rfl
    rw [h0]
    exact (decide_eq_true (Or.inl hpos)).symm
  | b1 :: t1, [], acc, h1, _ => by
    have hpos := valBits_pos_of_isStripped_cons h1
    simp only [bitsLeAux]
    have h0 : valBits [] = 0 := rfl
    rw [h0]
    have hne : ¬ (valBits (b1 :: t1) < 0 ∨ valBits (b1 :: t1) = 0 ∧ acc = true) := by omega
    exact (decide_eq_false hne).symm
  | b1 :: t1, b2 :: t2, acc, h1, h2 => by
    simp only [bitsLeAux]
    rw [bitsLeAux_spec t1 t2 (if b1 == b2 then acc else b2) (isStripped_tail h1) (isStripped_tail h2)]
    congr 1
    apply propext
    simp only [valBits]
    cases b1 <;> cases b2 <;> cases acc <;> simp <;> omega

theorem bitsLeAux_encodeNat (n1 n2 : ℕ) :
    bitsLeAux (encodingNatBool.encode n1) (encodingNatBool.encode n2) true = decide (n1 ≤ n2) := by
  rw [bitsLeAux_spec _ _ true (isStripped_encodeNat n1) (isStripped_encodeNat n2),
    valBits_encodeNat, valBits_encodeNat]
  congr 1
  apply propext
  simp only [and_true]
  omega

/-! ## Section 3: Self-Delimiting Record, Run, and Run-List Encodings -/

/-- Canonical record encoding: `pairBitEnc encodingNatBool.encode id`. -/
def recEnc : Record → List Bool := pairBitEnc encodingNatBool.encode _root_.id

/-- Canonical list-of-records encoding: `listBitEnc recEnc`. -/
def recListEnc : List Record → List Bool := listBitEnc recEnc

/-- Canonical list-of-nats encoding: `listBitEnc encodingNatBool.encode`. -/
def natListEnc : List ℕ → List Bool := listBitEnc encodingNatBool.encode

lemma doubleBits_append (u v : List Bool) :
    doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]

/-- Flat 1-level record encoding used internally on merge-sort runs:
`doubleBits (natEnc k) ++ [true, false] ++ doubleBits v ++ [true, false]`. -/
def recFlatEnc (x : Record) : List Bool :=
  doubleBits (encodingNatBool.encode x.1) ++ [true, false] ++ doubleBits x.2 ++ [true, false]

lemma recFlatEnc_length (x : Record) :
    (recFlatEnc x).length = 2 * (encodingNatBool.encode x.1).length + 2 * x.2.length + 4 := by
  simp [recFlatEnc, doubleBits_length]; omega

/-- Untagged concatenation of records on an isolated run stack (`kRun1`, `kRun2`). -/
def runBodyEnc : List Record → List Bool
  | [] => []
  | x :: xs => recFlatEnc x ++ runBodyEnc xs

lemma runBodyEnc_length (r : List Record) :
    (runBodyEnc r).length = (r.map (fun x => (recFlatEnc x).length)).sum := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [runBodyEnc, ih]

/-- Record-tagged prefix of a run (each record preceded by `false`, without the final `true`). -/
def runRecordsEnc : List Record → List Bool
  | [] => []
  | x :: xs => false :: recFlatEnc x ++ runRecordsEnc xs

lemma runRecordsEnc_append (r1 r2 : List Record) :
    runRecordsEnc (r1 ++ r2) = runRecordsEnc r1 ++ runRecordsEnc r2 := by
  induction r1 with
  | nil => rfl
  | cons x xs ih => simp [runRecordsEnc, ih, List.append_assoc]

lemma runRecordsEnc_length (r : List Record) :
    (runRecordsEnc r).length = (runBodyEnc r).length + r.length := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [runRecordsEnc, runBodyEnc, ih]; omega

/-- Self-delimiting encoding of a single run: each record tagged `false`, terminated by `true`. -/
def runFlatEnc : List Record → List Bool
  | [] => [true]
  | x :: xs => false :: recFlatEnc x ++ runFlatEnc xs

lemma runFlatEnc_eq (r : List Record) : runFlatEnc r = runRecordsEnc r ++ [true] := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [runFlatEnc, runRecordsEnc, ih, List.append_assoc]

lemma runFlatEnc_length (r : List Record) :
    (runFlatEnc r).length = (runBodyEnc r).length + r.length + 1 := by
  rw [runFlatEnc_eq, List.length_append, runRecordsEnc_length]; simp

lemma runBodyEnc_length_perm {r1 r2 : List Record} (h : r1.Perm r2) :
    (runBodyEnc r1).length = (runBodyEnc r2).length := by
  rw [runBodyEnc_length, runBodyEnc_length]
  exact (h.map (fun x => (recFlatEnc x).length)).sum_eq

lemma runFlatEnc_mergeTwo_length (r1 r2 : List Record) :
    (runFlatEnc (mergeTwo r1 r2)).length + 1 = (runFlatEnc r1).length + (runFlatEnc r2).length := by
  rw [runFlatEnc_length, runFlatEnc_length, runFlatEnc_length,
    runBodyEnc_length_perm (mergeTwo_perm r1 r2), mergeTwo_length]
  have happ : (runBodyEnc (r1 ++ r2)).length = (runBodyEnc r1).length + (runBodyEnc r2).length := by
    simp [runBodyEnc_length]
  omega

/-- Self-delimiting encoding of a list of runs over `Bool`. -/
def runsFlatEnc : List (List Record) → List Bool
  | [] => []
  | r :: rs => runFlatEnc r ++ runsFlatEnc rs

theorem runsFlatEnc_mergePairs_length_le : ∀ rs : List (List Record),
    (runsFlatEnc (mergePairs rs)).length ≤ (runsFlatEnc rs).length
  | [] => le_rfl
  | [_] => le_rfl
  | r1 :: r2 :: rs => by
    simp only [mergePairs, runsFlatEnc, List.length_append]
    have h1 := runFlatEnc_mergeTwo_length r1 r2
    have h2 := runsFlatEnc_mergePairs_length_le rs
    omega

theorem runsFlatEnc_initRuns_length_le (xs : List Record) :
    (runsFlatEnc (initRuns xs)).length ≤ (recListEnc xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 : (runsFlatEnc (initRuns (x :: xs))).length =
        (runFlatEnc [x]).length + (runsFlatEnc (initRuns xs)).length := by
      simp [initRuns, runsFlatEnc]
    have h2 : (recListEnc (x :: xs)).length =
        2 * (recEnc x).length + 2 + (recListEnc xs).length := by
      simp [recListEnc, listBitEnc, doubleBits_length]; omega
    have h3 : (recEnc x).length = 2 * (encodingNatBool.encode x.1).length + 2 + x.2.length := by
      simpa [recEnc] using pairBitEnc_length encodingNatBool.encode _root_.id x
    have hx : (runFlatEnc [x]).length = 2 * (encodingNatBool.encode x.1).length + 2 * x.2.length + 6 := by
      simp [runFlatEnc_length, runBodyEnc_length, recFlatEnc_length]
    omega

theorem runsFlatEnc_initRunsNat_length_le (xs : List ℕ) :
    (runsFlatEnc (initRuns (xs.map (fun n => (n, []))))).length ≤ 3 * (natListEnc xs).length := by
  induction xs with
  | nil => simp [initRuns, runsFlatEnc, natListEnc, listBitEnc]
  | cons n ns ih =>
    have h1 : (runsFlatEnc (initRuns ((n :: ns).map (fun m => (m, []))))).length =
        (runFlatEnc [(n, [])]).length + (runsFlatEnc (initRuns (ns.map (fun m => (m, []))))).length := by
      simp [initRuns, runsFlatEnc]
    have h2 : (natListEnc (n :: ns)).length =
        2 * (encodingNatBool.encode n).length + 2 + (natListEnc ns).length := by
      simp [natListEnc, listBitEnc, doubleBits_length]; omega
    have hn : (runFlatEnc [(n, [])]).length = 2 * (encodingNatBool.encode n).length + 6 := by
      simp [runFlatEnc_length, runBodyEnc_length, recFlatEnc_length]
    omega

/-- Maximum encoded key bit-length across a list of records. -/
def maxKeyBitsRec (xs : List Record) : ℕ :=
  xs.foldl (fun acc x => max acc (encodingNatBool.encode x.1).length) 0

lemma le_foldl_max {α : Type} (f : α → ℕ) (xs : List α) (a : ℕ) :
    a ≤ xs.foldl (fun acc x => max acc (f x)) a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left a (f x)) (ih (max a (f x)))

lemma mem_le_foldl_max {α : Type} (f : α → ℕ) {xs : List α} {x : α} (hx : x ∈ xs) (a : ℕ) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact le_trans (le_max_right a (f x)) (le_foldl_max f ys (max a (f x)))
    · exact ih hys (max a (f y))

lemma foldl_max_le {α : Type} (f : α → ℕ) {xs : List α} {a B : ℕ}
    (ha : a ≤ B) (hxs : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc y => max acc (f y)) a ≤ B := by
  induction xs generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    exact ih (max_le ha (hxs y (by simp))) (fun z hz => hxs z (by simp [hz]))

lemma key_len_le_maxKeyBitsRec {xs : List Record} {x : Record} (hx : x ∈ xs) :
    (encodingNatBool.encode x.1).length ≤ maxKeyBitsRec xs :=
  mem_le_foldl_max (fun r => (encodingNatBool.encode r.1).length) hx 0

lemma maxKeyBitsRec_perm {xs ys : List Record} (h : xs.Perm ys) :
    maxKeyBitsRec xs = maxKeyBitsRec ys := by
  apply le_antisymm
  · exact foldl_max_le _ (Nat.zero_le _) (fun x hx => key_len_le_maxKeyBitsRec (h.mem_iff.mp hx))
  · exact foldl_max_le _ (Nat.zero_le _) (fun x hx => key_len_le_maxKeyBitsRec (h.symm.mem_iff.mp hx))

/-- Maximum encoded bit-length across a list of natural numbers. -/
def maxKeyBitsNat (xs : List ℕ) : ℕ :=
  maxKeyBitsRec (xs.map (fun n => (n, [])))

lemma recListEnc_extract_le_runsFlatEnc (rs : List (List Record)) :
    (recListEnc (extractHeadRun rs)).length ≤ 2 * (runsFlatEnc rs).length := by
  cases rs with
  | nil => simp [extractHeadRun, recListEnc, listBitEnc]
  | cons r rest =>
    simp only [extractHeadRun, List.headD_cons, runsFlatEnc, List.length_append]
    have hr : (recListEnc r).length ≤ 2 * (runFlatEnc r).length := by
      induction r with
      | nil => simp [recListEnc, listBitEnc, runFlatEnc]
      | cons x xs ih =>
        have h1 : (recListEnc (x :: xs)).length =
            2 * (recEnc x).length + 2 + (recListEnc xs).length := by
          simp [recListEnc, listBitEnc, doubleBits_length]; omega
        have h2 : (recEnc x).length = 2 * (encodingNatBool.encode x.1).length + 2 + x.2.length := by
          simpa [recEnc] using pairBitEnc_length encodingNatBool.encode _root_.id x
        have h3 : (runFlatEnc (x :: xs)).length =
            (recFlatEnc x).length + 1 + (runFlatEnc xs).length := by
          simp [runFlatEnc]; omega
        have h4 := recFlatEnc_length x
        omega
    omega

/-! ## Section 4: Reusable Bool-Stack Scanning Combinators -/

section BoolStackCombinators

variable {K σ P : Type} [DecidableEq K] [Fintype K]
variable {k₀ k₁ : K} {body : P → Prog P (fun _ : K => Bool) σ}

/-- Lens into a `(opt : Option Bool, flag : Bool, tag : Bool)` scratch triple inside register `σ`. -/
structure ScanLens (σ : Type) where
  getOpt : σ → Option Bool
  getFlag : σ → Bool
  getTag : σ → Bool
  setAll : σ → Option Bool → Bool → Bool → σ
  getOpt_set : ∀ v o f t, getOpt (setAll v o f t) = o
  getFlag_set : ∀ v o f t, getFlag (setAll v o f t) = f
  getTag_set : ∀ v o f t, getTag (setAll v o f t) = t
  set_set : ∀ v o1 f1 t1 o2 f2 t2, setAll (setAll v o1 f1 t1) o2 f2 t2 = setAll v o2 f2 t2

/-- Extract a `Slot σ Bool` from a `ScanLens σ` (fixing `flag = false, tag = false` on set). -/
def ScanLens.toSlot (L : ScanLens σ) : Slot σ Bool where
  get := L.getOpt
  set v o := L.setAll v o false false
  get_set v o := L.getOpt_set v o false false
  set_set v _ o := L.set_set v _ false false o false false

/-- Copy `doubleBits l ++ [true, false]` raw (in reverse) from `src` onto `dst`.
Leaves `src = rest`, `dst = (doubleBits l ++ [true, false]).reverse ++ dst₀`, and scratch triple
`(none, false, false)`. -/
def copyDoubleBlockProg (src dst : K) (L : ScanLens σ) : Prog P (fun _ : K => Bool) σ :=
  let stepAct : Action (fun _ : K => Bool) σ :=
    .pop src (fun v o => L.setAll v (L.getOpt v) (L.getFlag v) (o.getD true))
      (.pop src (fun v o => L.setAll v o (!L.getTag v) (L.getTag v))
        (.push dst L.getTag
          (.push dst (fun v => (L.getOpt v).getD false)
            (.load (fun v => L.setAll v none (L.getFlag v) false) .done))))
  .seq (.act (.load (fun v => L.setAll v none true false) .done))
       (.loop L.getFlag (.act stepAct))

omit [DecidableEq K] [Fintype K] in
lemma copyDoubleBlockProg_noPush (src dst k : K) (hne : dst ≠ k) (L : ScanLens σ) :
    (copyDoubleBlockProg (P := P) src dst L).noPush k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma copyDoubleBlockProg_noPop (src dst k : K) (hne : src ≠ k) (L : ScanLens σ) :
    (copyDoubleBlockProg (P := P) src dst L).noPop k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

theorem copyDoubleBlockProg_spec (src dst : K) (hne : src ≠ dst) (L : ScanLens σ)
    (s : Store (fun _ : K => Bool) σ) (l rest : List Bool)
    (hsrc : s.stk src = doubleBits l ++ [true, false] ++ rest) :
    RunsWithin k₀ k₁ body (copyDoubleBlockProg src dst L) s
      (2 * l.length + 4) 0
      (storeWorkSpace k₀ k₁ s +
        if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else 2 * l.length + 2)
      ⟨L.setAll s.var none false false,
        Function.update (Function.update s.stk src rest) dst
          ((doubleBits l ++ [true, false]).reverse ++ s.stk dst)⟩ := by
  set extra : ℕ := if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else 2 * l.length + 2
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bd : ∀ (v : σ) (rem moved : List Bool),
      rem.length + moved.length = 2 * l.length + 2 →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src (rem ++ rest)) dst (moved ++ s.stk dst)⟩ ≤ S := by
    intro v rem moved hsum
    have hsrclen : (s.stk src).length = 2 * l.length + 2 + rest.length := by
      rw [hsrc]; simp [doubleBits_length]; omega
    let s1 : Store (fun _ : K => Bool) σ := ⟨v, Function.update s.stk src (rem ++ rest)⟩
    have hs1_dst : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hw2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ =
          storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 v _
        · exact storeWorkSpace_update_k1 s1 v _
      have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
        storeWorkSpace_update_of_le s v src (rem ++ rest) (by simp [hsrclen]; omega)
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ ≤ S
      rw [hw2]; omega
    · push Not at hdst_io
      have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2
        (moved ++ s.stk dst)
      rw [hs1_dst, List.length_append] at hw2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hw1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2 (rem ++ rest)
        simp only [List.length_append, hsrclen] at hw1
        dsimp only [s1] at hw1 hw2
        omega
      · have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
          storeWorkSpace_update_of_le s v src (rem ++ rest) (by simp [hsrclen]; omega)
        have hex : extra = 2 * l.length + 2 := by
          dsimp only [extra]
          have hc : ¬ ((src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁) := fun h => by
            rcases h with h | h | h
            · exact hsrc_w h
            · exact hdst_io.1 h
            · exact hdst_io.2 h
          simp [hc]
        dsimp only [s1] at hw1 hw2
        omega
  let stepAct : Action (fun _ : K => Bool) σ :=
    .pop src (fun v o => L.setAll v (L.getOpt v) (L.getFlag v) (o.getD true))
      (.pop src (fun v o => L.setAll v o (!L.getTag v) (L.getTag v))
        (.push dst L.getTag
          (.push dst (fun v => (L.getOpt v).getD false)
            (.load (fun v => L.setAll v none (L.getFlag v) false) .done))))
  let s1 : Store (fun _ : K => Bool) σ := ⟨L.setAll s.var none true false, s.stk⟩
  have r0 : RunsWithin k₀ k₁ body (.act (.load (fun v => L.setAll v none true false) .done)) s 1 0 S s1 :=
    RunsWithin.act_le _ s (by omega) (by change storeWorkSpace k₀ k₁ s1 ≤ S; rw [storeWorkSpace_withVar]; omega)
  have hloop : ∀ (xs acc : List Bool),
      (doubleBits xs ++ [true, false]).length + acc.length = 2 * l.length + 2 →
      RunsWithin k₀ k₁ body (.loop L.getFlag (.act stepAct))
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src (doubleBits xs ++ [true, false] ++ rest)) dst (acc ++ s.stk dst)⟩
        (2 * xs.length + 3) 0 S
        ⟨L.setAll s.var none false false,
          Function.update (Function.update s.stk src rest) dst ((doubleBits xs ++ [true, false]).reverse ++ acc ++ s.stk dst)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hsum
      let stIn : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src ([true, false] ++ rest)) dst (acc ++ s.stk dst)⟩
      let stOut : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none false false,
          Function.update (Function.update s.stk src rest) dst ((false :: true :: acc) ++ s.stk dst)⟩
      have hrun : stepAct.run stIn = stOut := by
        dsimp only [stepAct, Action.run, stIn]
        rw [Function.update_of_ne hne, Function.update_self]
        simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          L.getOpt_set, L.getFlag_set, L.getTag_set, L.set_set, Bool.not_true]
        rw [Function.update_self]
        simp only [List.head?_cons, List.tail_cons, Option.getD_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hwIn : storeWorkSpace k₀ k₁ stIn ≤ S := hws_bd _ [true, false] acc (by simpa [doubleBits] using hsum)
      have hwOut : storeWorkSpace k₀ k₁ stOut ≤ S := by
        have h := hws_bd (L.setAll s.var none false false) [] (false :: true :: acc) (by
          simp only [doubleBits, List.nil_append, List.length_cons, List.length_nil] at hsum ⊢
          omega)
        simpa [stOut] using h
      have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stOut := by
        rw [← hrun]; exact RunsWithin.act_le stepAct stIn hwIn (by rw [hrun]; exact hwOut)
      have r2 : RunsWithin k₀ k₁ body (.loop L.getFlag (.act stepAct)) stOut 1 0 S stOut :=
        (RunsWithin.loop_false (by simp [stOut, L.getFlag_set])).mono le_rfl le_rfl hwOut
      have hflag : L.getFlag stIn.var = true := L.getFlag_set _ _ _ _
      simpa [doubleBits, stIn, stOut, List.append_assoc] using
        (RunsWithin.loop_true hflag r1 r2).mono (by simp) (by simp) (by simp)
    | cons b bs ih =>
      intro acc hsum
      let stIn : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src (false :: b :: (doubleBits bs ++ [true, false] ++ rest)))
            dst (acc ++ s.stk dst)⟩
      let stNext : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src (doubleBits bs ++ [true, false] ++ rest))
            dst ((b :: false :: acc) ++ s.stk dst)⟩
      have hrun : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        rw [Function.update_of_ne hne, Function.update_self]
        simp only [List.head?_cons, List.tail_cons, Option.getD_some,
          L.getOpt_set, L.getFlag_set, L.getTag_set, L.set_set, Bool.not_false]
        rw [Function.update_self]
        simp only [List.head?_cons, List.tail_cons, Option.getD_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hwIn : storeWorkSpace k₀ k₁ stIn ≤ S := by
        have h := hws_bd (L.setAll s.var none true false) (doubleBits (b :: bs) ++ [true, false]) acc hsum
        simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using h
      have hsum' : (doubleBits bs ++ [true, false]).length + (b :: false :: acc).length = 2 * l.length + 2 := by
        simp [doubleBits, doubleBits_length] at hsum ⊢; omega
      have hwNext : storeWorkSpace k₀ k₁ stNext ≤ S :=
        hws_bd _ (doubleBits bs ++ [true, false]) (b :: false :: acc) hsum'
      have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stNext := by
        rw [← hrun]; exact RunsWithin.act_le stepAct stIn hwIn (by rw [hrun]; exact hwNext)
      have rRest := ih (b :: false :: acc) hsum'
      have happ : (doubleBits bs ++ [true, false]).reverse ++ (b :: false :: acc) =
          (doubleBits (b :: bs) ++ [true, false]).reverse ++ acc := by
        simp [doubleBits, List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      have hflag : L.getFlag stIn.var = true := L.getFlag_set _ _ _ _
      simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using
        (RunsWithin.loop_true hflag r1 rRest).mono (by simp; omega) (by simp) (by simp)
  have hs1_eq : s1 = ⟨L.setAll s.var none true false,
      Function.update (Function.update s.stk src (doubleBits l ++ [true, false] ++ rest)) dst ([] ++ s.stk dst)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst j; simp [Function.update]
    · by_cases hjs : j = src
      · subst j; simp [hsrc, Function.update, hne]
      · simp [Function.update, hjd, hjs]
  have rL := hloop l [] (by simp [doubleBits_length])
  rw [← hs1_eq] at rL
  have rAll := r0.seq rL
  refine runsWithin_congr_end (rAll.mono (by omega) (by simp) (by simp)) ?_
  simp

/-- Decode `doubleBits l ++ [true, false]` from `src`: if `save = true`, pushes `l.reverse` onto
`dst`; if `save = false`, discards the bits without touching `dst`. -/
def decodeDoubleBlockProg (src dst : K) (save : Bool) (L : ScanLens σ) :
    Prog P (fun _ : K => Bool) σ :=
  let stepAct : Action (fun _ : K => Bool) σ :=
    .pop src (fun v o => L.setAll v (L.getOpt v) (L.getFlag v) (o.getD true))
      (.pop src (fun v o => L.setAll v o (!L.getTag v) (L.getTag v))
        (.branch (fun v => L.getFlag v && save)
          (.push dst (fun v => (L.getOpt v).getD false)
            (.load (fun v => L.setAll v none (L.getFlag v) false) .done))
          (.load (fun v => L.setAll v none (L.getFlag v) false) .done)))
  .seq (.act (.load (fun v => L.setAll v none true false) .done))
       (.loop L.getFlag (.act stepAct))

omit [DecidableEq K] [Fintype K] in
lemma decodeDoubleBlockProg_noPush (src dst k : K) (save : Bool) (hne : dst ≠ k) (L : ScanLens σ) :
    (decodeDoubleBlockProg (P := P) src dst save L).noPush k :=
  ⟨trivial, ⟨⟨hne, trivial⟩, trivial⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma decodeDoubleBlockProg_noPop (src dst k : K) (save : Bool) (hne : src ≠ k) (L : ScanLens σ) :
    (decodeDoubleBlockProg (P := P) src dst save L).noPop k :=
  ⟨trivial, ⟨hne, ⟨hne, ⟨trivial, trivial⟩⟩⟩⟩

theorem decodeDoubleBlockProg_spec (src dst : K) (save : Bool) (hne : src ≠ dst) (L : ScanLens σ)
    (s : Store (fun _ : K => Bool) σ) (l rest : List Bool)
    (hsrc : s.stk src = doubleBits l ++ [true, false] ++ rest) :
    RunsWithin k₀ k₁ body (decodeDoubleBlockProg src dst save L) s
      (2 * l.length + 4) 0
      (storeWorkSpace k₀ k₁ s +
        if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ ∨ !save then 0 else l.length)
      ⟨L.setAll s.var none false false,
        Function.update (Function.update s.stk src rest) dst
          ((if save then l.reverse else []) ++ s.stk dst)⟩ := by
  set extra : ℕ := if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ ∨ !save then 0 else l.length
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bd : ∀ (v : σ) (rem moved : List Bool),
      rem.length + 2 * moved.length ≤ 2 * l.length + 2 →
      moved.length ≤ l.length →
      (save = false → moved = []) →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src (rem ++ rest)) dst (moved ++ s.stk dst)⟩ ≤ S := by
    intro v rem moved hsum hmoved_le hnsave
    have hsrclen : (s.stk src).length = 2 * l.length + 2 + rest.length := by
      rw [hsrc]; simp [doubleBits_length]; omega
    let s1 : Store (fun _ : K => Bool) σ := ⟨v, Function.update s.stk src (rem ++ rest)⟩
    have hs1_dst : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
      storeWorkSpace_update_of_le s v src (rem ++ rest) (by simp [hsrclen]; omega)
    cases hsave : save with
    | false =>
      have hmnil : moved = [] := hnsave hsave
      subst hmnil
      have hupd : Function.update s1.stk dst ([] ++ s.stk dst) = s1.stk := by
        funext j; by_cases hj : j = dst
        · subst j; simp [Function.update, hs1_dst]
        · simp [Function.update, hj]
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst ([] ++ s.stk dst)⟩ ≤ S
      rw [hupd]
      exact le_trans hw1 (Nat.le_add_right _ _)
    | true =>
      by_cases hdst_io : dst = k₀ ∨ dst = k₁
      · have hw2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ =
            storeWorkSpace k₀ k₁ s1 := by
          rcases hdst_io with rfl | rfl
          · exact storeWorkSpace_update_k0 s1 v _
          · exact storeWorkSpace_update_k1 s1 v _
        change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (moved ++ s.stk dst)⟩ ≤ S
        rw [hw2]
        exact le_trans hw1 (Nat.le_add_right _ _)
      · push Not at hdst_io
        have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2
          (moved ++ s.stk dst)
        rw [hs1_dst, List.length_append] at hw2
        by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
        · have hw1' := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2 (rem ++ rest)
          simp only [List.length_append, hsrclen] at hw1'
          dsimp only [s1, S] at hw1' hw2 ⊢
          omega
        · have hex : extra = l.length := by
            dsimp only [extra]
            have hc : ¬ ((src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ ∨ !save) := fun h => by
              rcases h with h | h | h | h
              · exact hsrc_w h
              · exact hdst_io.1 h
              · exact hdst_io.2 h
              · simp [hsave] at h
            simp only [hc, ↓reduceIte]
          have hS_eq : S = storeWorkSpace k₀ k₁ s + l.length := by dsimp only [S]; rw [hex]
          dsimp only [s1] at hw1 hw2
          omega
  let stepAct : Action (fun _ : K => Bool) σ :=
    .pop src (fun v o => L.setAll v (L.getOpt v) (L.getFlag v) (o.getD true))
      (.pop src (fun v o => L.setAll v o (!L.getTag v) (L.getTag v))
        (.branch (fun v => L.getFlag v && save)
          (.push dst (fun v => (L.getOpt v).getD false)
            (.load (fun v => L.setAll v none (L.getFlag v) false) .done))
          (.load (fun v => L.setAll v none (L.getFlag v) false) .done)))
  let s1 : Store (fun _ : K => Bool) σ := ⟨L.setAll s.var none true false, s.stk⟩
  have r0 : RunsWithin k₀ k₁ body (.act (.load (fun v => L.setAll v none true false) .done)) s 1 0 S s1 :=
    RunsWithin.act_le _ s (by omega) (by change storeWorkSpace k₀ k₁ s1 ≤ S; rw [storeWorkSpace_withVar]; omega)
  have hloop : ∀ (xs acc : List Bool),
      xs.length + acc.length ≤ l.length →
      (save = false → acc = []) →
      RunsWithin k₀ k₁ body (.loop L.getFlag (.act stepAct))
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src (doubleBits xs ++ [true, false] ++ rest)) dst (acc ++ s.stk dst)⟩
        (2 * xs.length + 3) 0 S
        ⟨L.setAll s.var none false false,
          Function.update (Function.update s.stk src rest) dst ((if save then xs.reverse else []) ++ acc ++ s.stk dst)⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hsum hnsave
      let stIn : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src ([true, false] ++ rest)) dst (acc ++ s.stk dst)⟩
      let stOut : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none false false,
          Function.update (Function.update s.stk src rest) dst (acc ++ s.stk dst)⟩
      have hrun : stepAct.run stIn = stOut := by
        dsimp only [stepAct, Action.run, stIn]
        simp only [Function.update_of_ne hne, Function.update_self,
          List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          L.getOpt_set, L.getFlag_set, L.getTag_set, L.set_set, Bool.not_true,
          Bool.false_and]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hwIn : storeWorkSpace k₀ k₁ stIn ≤ S :=
        hws_bd _ [true, false] acc (by simp at hsum ⊢; omega) (by simp at hsum; omega) hnsave
      have hwOut : storeWorkSpace k₀ k₁ stOut ≤ S := by
        have h := hws_bd (L.setAll s.var none false false) [] acc
          (by simp at hsum ⊢; omega) (by simp at hsum; omega) hnsave
        simpa [stOut] using h
      have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stOut := by
        rw [← hrun]; exact RunsWithin.act_le stepAct stIn hwIn (by rw [hrun]; exact hwOut)
      have r2 : RunsWithin k₀ k₁ body (.loop L.getFlag (.act stepAct)) stOut 1 0 S stOut :=
        (RunsWithin.loop_false (by simp [stOut, L.getFlag_set])).mono le_rfl le_rfl hwOut
      have hflag : L.getFlag stIn.var = true := L.getFlag_set _ _ _ _
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true hflag r1 r2).mono (by simp) (by simp) (by simp)
    | cons b bs ih =>
      intro acc hsum hnsave
      let acc' : List Bool := if save then b :: acc else acc
      let stIn : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src (false :: b :: (doubleBits bs ++ [true, false] ++ rest)))
            dst (acc ++ s.stk dst)⟩
      let stNext : Store (fun _ : K => Bool) σ :=
        ⟨L.setAll s.var none true false,
          Function.update (Function.update s.stk src (doubleBits bs ++ [true, false] ++ rest))
            dst (acc' ++ s.stk dst)⟩
      have hrun : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        cases save with
        | false =>
          simp only [Function.update_of_ne hne, Function.update_self,
            List.head?_cons, List.tail_cons, Option.getD_some,
            L.getOpt_set, L.getFlag_set, L.getTag_set, L.set_set, Bool.not_false,
            Bool.and_false]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjd : j = dst
          · subst j; simp [acc', Function.update, Ne.symm hne]
          · by_cases hjs : j = src
            · subst j; simp [Function.update, hne]
            · simp [Function.update, hjd, hjs]
        | true =>
          simp only [Function.update_of_ne hne, Function.update_self,
            List.head?_cons, List.tail_cons, Option.getD_some,
            L.getOpt_set, L.getFlag_set, L.getTag_set, L.set_set, Bool.not_false,
            Bool.and_true]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjd : j = dst
          · subst j; simp [acc', Function.update, Ne.symm hne]
          · by_cases hjs : j = src
            · subst j; simp [Function.update, hne]
            · simp [Function.update, hjd, hjs]
      have hwIn : storeWorkSpace k₀ k₁ stIn ≤ S := by
        have h := hws_bd (L.setAll s.var none true false) (doubleBits (b :: bs) ++ [true, false]) acc
          (by simp [doubleBits_length] at hsum ⊢; omega) (by simp at hsum; omega) hnsave
        simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using h
      have hsum' : bs.length + acc'.length ≤ l.length := by
        cases save <;> simp [acc'] at hsum ⊢ <;> omega
      have hnsave' : save = false → acc' = [] := by
        intro hs; simp [acc', hs, hnsave hs]
      have hwNext : storeWorkSpace k₀ k₁ stNext ≤ S :=
        hws_bd _ (doubleBits bs ++ [true, false]) acc'
          (by simp [doubleBits_length]; omega) (by omega) hnsave'
      have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stNext := by
        rw [← hrun]; exact RunsWithin.act_le stepAct stIn hwIn (by rw [hrun]; exact hwNext)
      have rRest := ih acc' hsum' hnsave'
      have happ : (if save then bs.reverse else []) ++ acc' = (if save then (b :: bs).reverse else []) ++ acc := by
        cases save <;> simp [acc', List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      have hflag : L.getFlag stIn.var = true := L.getFlag_set _ _ _ _
      simpa [doubleBits, List.cons_append, List.append_assoc, stIn] using
        (RunsWithin.loop_true hflag r1 rRest).mono (by simp; omega) (by simp) (by simp)
  have hs1_eq : s1 = ⟨L.setAll s.var none true false,
      Function.update (Function.update s.stk src (doubleBits l ++ [true, false] ++ rest)) dst ([] ++ s.stk dst)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst j; simp [Function.update]
    · by_cases hjs : j = src
      · subst j; simp [hsrc, Function.update, hne]
      · simp [Function.update, hjd, hjs]
  have rL := hloop l [] (by simp) (fun _ => rfl)
  rw [← hs1_eq] at rL
  have rAll := r0.seq rL
  refine runsWithin_congr_end (rAll.mono (by omega) (by simp) (by simp)) ?_
  simp

/-- Pop forward list `l` from `src`, pushing `(doubleBits l).reverse` onto `dst`.
Leaves `src = []` and `dst = (doubleBits l).reverse ++ dst₀`. -/
def doublePushRevProg (src dst : K) (sl : Slot σ Bool) : Prog P (fun _ : K => Bool) σ :=
  let stepAct : Action (fun _ : K => Bool) σ :=
    .push dst (fun _ => false)
      (.push dst (fun v => (sl.get v).getD false)
        (.pop src sl.set .done))
  .seq (.act (.pop src sl.set .done))
       (.loop (fun v => (sl.get v).isSome) (.act stepAct))

omit [DecidableEq K] [Fintype K] in
lemma doublePushRevProg_noPush (src dst k : K) (hne : dst ≠ k) (sl : Slot σ Bool) :
    (doublePushRevProg (P := P) src dst sl).noPush k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma doublePushRevProg_noPop (src dst k : K) (hne : src ≠ k) (sl : Slot σ Bool) :
    (doublePushRevProg (P := P) src dst sl).noPop k :=
  ⟨⟨hne, trivial⟩, ⟨hne, trivial⟩⟩

theorem doublePushRevProg_spec (src dst : K) (hne : src ≠ dst) (sl : Slot σ Bool)
    (s : Store (fun _ : K => Bool) σ) :
    RunsWithin k₀ k₁ body (doublePushRevProg src dst sl) s
      (2 * (s.stk src).length + 2) 0
      (storeWorkSpace k₀ k₁ s +
        if dst = k₀ ∨ dst = k₁ then 0
        else if src ≠ k₀ ∧ src ≠ k₁ then (s.stk src).length else 2 * (s.stk src).length)
      ⟨sl.set s.var none,
        Function.update (Function.update s.stk src []) dst
          ((doubleBits (s.stk src)).reverse ++ s.stk dst)⟩ := by
  set l : List Bool := s.stk src
  set extra : ℕ :=
    if dst = k₀ ∨ dst = k₁ then 0
    else if src ≠ k₀ ∧ src ≠ k₁ then l.length else 2 * l.length
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bd : ∀ (v : σ) (rem moved : List Bool),
      rem.length ≤ l.length → moved.length + 2 * rem.length ≤ 2 * l.length →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src rem) dst (moved ++ s.stk dst)⟩ ≤ S := by
    intro v rem moved hrem hsum
    let s1 : Store (fun _ : K => Bool) σ := ⟨v, Function.update s.stk src rem⟩
    have hs1_dst : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
      storeWorkSpace_update_of_le s v src rem hrem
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
      have hnd : ¬ (dst = k₀ ∨ dst = k₁) := fun h => h.elim hdst_io.1 hdst_io.2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hw1' := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2 rem
        have hex : extra = l.length := by simp [extra, hnd, hsrc_w]
        dsimp only [s1] at hw1' hw2
        change storeWorkSpace k₀ k₁ ⟨v, Function.update s.stk src rem⟩ + l.length =
          storeWorkSpace k₀ k₁ s + rem.length at hw1'
        omega
      · have hex : extra = 2 * l.length := by simp [extra, hnd, hsrc_w]
        dsimp only [s1] at hw1 hw2
        omega
  let stepAct : Action (fun _ : K => Bool) σ :=
    .push dst (fun _ => false)
      (.push dst (fun v => (sl.get v).getD false)
        (.pop src sl.set .done))
  let s1 : Store (fun _ : K => Bool) σ := (Action.pop src sl.set .done).run s
  have r0 : RunsWithin k₀ k₁ body (.act (.pop src sl.set .done)) s 1 0 S s1 :=
    RunsWithin.act_le _ s (by omega) (le_trans (storeWorkSpace_pop_le s _ src) (by omega))
  have hloop : ∀ (rem acc : List Bool) (held : Option Bool),
      (match held with
        | none => rem = [] ∧ acc = (doubleBits l).reverse
        | some b => (doubleBits rem).reverse ++ (b :: false :: acc) = (doubleBits l).reverse) →
      RunsWithin k₀ k₁ body (.loop (fun v => (sl.get v).isSome) (.act stepAct))
        ⟨sl.set s.var held,
          Function.update (Function.update s.stk src rem) dst (acc ++ s.stk dst)⟩
        (2 * (rem.length + if held.isSome then 1 else 0) + 1) 0 S
        ⟨sl.set s.var none,
          Function.update (Function.update s.stk src []) dst ((doubleBits l).reverse ++ s.stk dst)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc held hrel
      cases held with
      | none =>
        rcases hrel with ⟨_, rfl⟩
        have hw := hws_bd (sl.set s.var none) [] (doubleBits l).reverse (by simp) (by simp [doubleBits_length])
        exact (RunsWithin.loop_false (by simp [sl.get_set])).mono (by simp) le_rfl hw
      | some b =>
        simp only [doubleBits, List.reverse_nil, List.nil_append] at hrel
        let stIn : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var (some b), Function.update (Function.update s.stk src []) dst (acc ++ s.stk dst)⟩
        let stOut : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var none, Function.update (Function.update s.stk src []) dst ((doubleBits l).reverse ++ s.stk dst)⟩
        have hrun : stepAct.run stIn = stOut := by
          dsimp only [stepAct, Action.run, stIn]
          rw [sl.get_set, Option.getD_some, Function.update_of_ne hne, Function.update_of_ne hne,
            Function.update_of_ne hne, Function.update_self, Function.update_self, Function.update_self]
          simp only [List.head?_nil, List.tail_nil, sl.set_set]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjd : j = dst
          · subst j; simp [Function.update, Ne.symm hne, ← hrel]
          · by_cases hjs : j = src
            · subst j; simp [Function.update, hne]
            · simp [Function.update, hjd, hjs]
        have hacc_len : acc.length ≤ 2 * l.length := by
          have := congrArg List.length hrel; simp [doubleBits_length] at this; omega
        have hwIn := hws_bd (sl.set s.var (some b)) [] acc (by simp) (by simp; omega)
        have hwOut := hws_bd (sl.set s.var none) [] (doubleBits l).reverse (by simp) (by simp [doubleBits_length])
        have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stOut := by
          rw [← hrun]; exact RunsWithin.act_le stepAct stIn hwIn (by rw [hrun]; exact hwOut)
        have r2 : RunsWithin k₀ k₁ body (.loop (fun v => (sl.get v).isSome) (.act stepAct)) stOut 1 0 S stOut :=
          (RunsWithin.loop_false (by simp [stOut, sl.get_set])).mono le_rfl le_rfl hwOut
        exact (RunsWithin.loop_true (by simp [stIn, sl.get_set]) r1 r2).mono (by simp) (by simp) (by simp)
    | cons b' bs ih =>
      intro acc held hrel
      cases held with
      | none => cases hrel.1
      | some b =>
        let stIn : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var (some b), Function.update (Function.update s.stk src (b' :: bs)) dst (acc ++ s.stk dst)⟩
        let stNext : Store (fun _ : K => Bool) σ :=
          ⟨sl.set s.var (some b'), Function.update (Function.update s.stk src bs) dst ((b :: false :: acc) ++ s.stk dst)⟩
        have hrun : stepAct.run stIn = stNext := by
          dsimp only [stepAct, Action.run, stIn]
          rw [sl.get_set, Option.getD_some, Function.update_of_ne hne, Function.update_of_ne hne,
            Function.update_of_ne hne, Function.update_self, Function.update_self, Function.update_self]
          simp only [List.head?_cons, List.tail_cons, sl.set_set]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjd : j = dst
          · subst j; simp [Function.update, Ne.symm hne]
          · by_cases hjs : j = src
            · subst j; simp [Function.update, hne]
            · simp [Function.update, hjd, hjs]
        have hlen := congrArg List.length hrel
        simp only [List.length_append, List.length_reverse, doubleBits_length, List.length_cons] at hlen
        have hwIn := hws_bd (sl.set s.var (some b)) (b' :: bs) acc (by simp; omega) (by simp; omega)
        have hwNext := hws_bd (sl.set s.var (some b')) bs (b :: false :: acc) (by omega) (by simp; omega)
        have r1 : RunsWithin k₀ k₁ body (.act stepAct) stIn 1 0 S stNext := by
          rw [← hrun]; exact RunsWithin.act_le stepAct stIn hwIn (by rw [hrun]; exact hwNext)
        have hrel' : (doubleBits bs).reverse ++ (b' :: false :: b :: false :: acc) = (doubleBits l).reverse := by
          simpa [doubleBits, List.reverse_cons, List.append_assoc] using hrel
        have rRest := ih (b :: false :: acc) (some b') hrel'
        exact (RunsWithin.loop_true (by simp [stIn, sl.get_set]) r1 rRest).mono (by simp; omega) (by simp) (by simp)
  cases hl : l with
  | nil =>
    have hs1_eq : s1 = ⟨sl.set s.var none, Function.update (Function.update s.stk src []) dst ([] ++ s.stk dst)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨by simp [l, hl], ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst j; simp [Function.update, Ne.symm hne]
      · by_cases hjs : j = src
        · subst j; simp [l, hl, Function.update, hne]
        · simp [Function.update, hjd, hjs]
    have rL := hloop [] [] none ⟨rfl, by simp [hl, doubleBits]⟩
    rw [← hs1_eq, hl] at rL
    exact (r0.seq rL).mono (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | cons b bs =>
    have hs1_eq : s1 = ⟨sl.set s.var (some b), Function.update (Function.update s.stk src bs) dst ([] ++ s.stk dst)⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨by simp [l, hl], ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst j; simp [Function.update, Ne.symm hne]
      · by_cases hjs : j = src
        · subst j; simp [l, hl, Function.update, hne]
        · simp [Function.update, hjd, hjs]
    have hrel0 : (doubleBits bs).reverse ++ (b :: false :: []) = (doubleBits l).reverse := by
      simp [hl, doubleBits, List.reverse_cons, List.append_assoc]
    have rL := hloop bs [] (some b) hrel0
    rw [← hs1_eq, hl] at rL
    exact (r0.seq rL).mono (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

end BoolStackCombinators

/-! ## Section 5: Single-Pass `tmMergePairsStep` & Iterated `tmMergeSortLoop` -/

private inductive MPK | kIn | kTmp | kRun1 | kRun2 | kK1 | kK2 | kOutRev | kOut
  deriving DecidableEq

private instance : Fintype MPK where
  elems := {.kIn, .kTmp, .kRun1, .kRun2, .kK1, .kK2, .kOutRev, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def mpΓ : MPK → Type := fun _ => Bool

private structure MPσ where
  opt : Option Bool := none
  sFlag : Bool := false
  sTag : Bool := false
  mFlag : Bool := false
  rFlag : Bool := false
  isDone : Bool := false
  cmpAcc : Bool := false
  d1 : Bool := false
  d2 : Bool := false
  b1 : Bool := false
  b2 : Bool := false
  deriving DecidableEq

private def mpσEquiv :
    MPσ ≃ Option Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool where
  toFun v := (v.opt, v.sFlag, v.sTag, v.mFlag, v.rFlag, v.isDone, v.cmpAcc, v.d1, v.d2, v.b1, v.b2)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl

private instance : Fintype MPσ := Fintype.ofEquiv _ mpσEquiv.symm

private def mpInit : MPσ := {}

private def mpScanLens : ScanLens MPσ where
  getOpt v := v.opt
  getFlag v := v.sFlag
  getTag v := v.sTag
  setAll v o f t := { v with opt := o, sFlag := f, sTag := t }
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private def mpSlot : Slot MPσ Bool := mpScanLens.toSlot

private def mkMPStk (sIn sTmp sR1 sR2 sK1 sK2 sOutR sOut : List Bool) : ∀ k : MPK, List (mpΓ k)
  | .kIn => sIn
  | .kTmp => sTmp
  | .kRun1 => sR1
  | .kRun2 => sR2
  | .kK1 => sK1
  | .kK2 => sK2
  | .kOutRev => sOutR
  | .kOut => sOut

private lemma storeWorkSpace_mkMPStk (v : MPσ) (sIn sTmp sR1 sR2 sK1 sK2 sOutR sOut : List Bool) :
    storeWorkSpace MPK.kIn MPK.kOut
      (⟨v, mkMPStk sIn sTmp sR1 sR2 sK1 sK2 sOutR sOut⟩ : Store mpΓ MPσ) =
      sTmp.length + sR1.length + sR2.length + sK1.length + sK2.length + sOutR.length := by
  have hfilt : (Finset.univ.filter (fun k : MPK => k ≠ MPK.kIn ∧ k ≠ MPK.kOut)) =
      {.kTmp, .kRun1, .kRun2, .kK1, .kK2, .kOutRev} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [mkMPStk]; omega

/-! ### 5.1 Extract one run from `kIn` into `kRun` (`kRun1` or `kRun2`) -/

private def mpPopRunTagAct : Action mpΓ MPσ :=
  .pop .kIn (fun v o => { v with opt := none, sFlag := false, sTag := false, rFlag := (o == some false) }) .done

private def extractRunProg (kRun : MPK) : Prog Unit mpΓ MPσ :=
  .seq (.act mpPopRunTagAct)
  (.seq (.loop (fun v => v.rFlag)
    (.seq (copyDoubleBlockProg MPK.kIn MPK.kTmp mpScanLens)
    (.seq (copyDoubleBlockProg MPK.kIn MPK.kTmp mpScanLens)
          (.act mpPopRunTagAct))))
    (transferMapStackProg MPK.kTmp kRun _root_.id mpSlot))

private lemma extractRunProg_noPush (kRun : MPK) (hk : kRun ≠ MPK.kIn) :
    (extractRunProg kRun).noPush MPK.kIn :=
  ⟨trivial, ⟨⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
    ⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _, trivial⟩⟩,
    transferMapStackProg_noPush _ _ _ hk _ _⟩⟩

private lemma extractRunProg_noPop (kRun : MPK) :
    (extractRunProg kRun).noPop MPK.kOut :=
  ⟨⟨by decide, trivial⟩, ⟨⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _,
    ⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _, ⟨by decide, trivial⟩⟩⟩,
    transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩

private def runTailIn : List Record → List Bool → List Bool
  | [], rest => rest
  | x :: xs, rest => recFlatEnc x ++ runFlatEnc xs ++ rest

private lemma extractRunProg_spec (body : Unit → Prog Unit mpΓ MPσ)
    (kRun : MPK) (hkIn : kRun ≠ .kIn) (hkTmp : kRun ≠ .kTmp) (_hkOut : kRun ≠ .kOut)
    (s : Store mpΓ MPσ) (r : List Record) (rest : List Bool) (B : ℕ)
    (hIn : s.stk .kIn = runFlatEnc r ++ rest)
    (hTmp : s.stk .kTmp = [])
    (hRun : s.stk kRun = [])
    (hB : storeWorkSpace MPK.kIn MPK.kOut s + (runBodyEnc r).length ≤ B) :
    RunsWithin MPK.kIn MPK.kOut body (extractRunProg kRun) s
      (5 * (runFlatEnc r).length + 4) 0 B
      ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
        Function.update (Function.update s.stk .kIn rest) kRun (runBodyEnc r)⟩ := by
  have hws_upd : ∀ (v : MPσ) (lIn lTmp : List Bool),
      storeWorkSpace MPK.kIn MPK.kOut
        ⟨v, Function.update (Function.update s.stk .kIn lIn) .kTmp lTmp⟩ =
        storeWorkSpace MPK.kIn MPK.kOut s + lTmp.length := by
    intro v lIn lTmp
    let s1 : Store mpΓ MPσ := ⟨v, Function.update s.stk .kIn lIn⟩
    have hw1 : storeWorkSpace MPK.kIn MPK.kOut s1 = storeWorkSpace MPK.kIn MPK.kOut s :=
      storeWorkSpace_update_k0 s v lIn
    have hw2 := storeWorkSpace_update_work (k₀ := MPK.kIn) (k₁ := MPK.kOut) s1 v
      (k := MPK.kTmp) (by decide) (by decide) lTmp
    have hs1_tmp : s1.stk .kTmp = [] := by
      change Function.update s.stk .kIn lIn .kTmp = []
      rw [Function.update_of_ne (by decide), hTmp]
    rw [hs1_tmp, List.length_nil, add_zero, hw1] at hw2
    exact hw2
  let loopBody : Prog Unit mpΓ MPσ :=
    .seq (copyDoubleBlockProg MPK.kIn MPK.kTmp mpScanLens)
    (.seq (copyDoubleBlockProg MPK.kIn MPK.kTmp mpScanLens)
          (.act mpPopRunTagAct))
  have hloop : ∀ (rem : List Record) (acc : List Bool),
      (runBodyEnc rem).length + acc.length ≤ (runBodyEnc r).length →
      RunsWithin MPK.kIn MPK.kOut body (.loop (fun v => v.rFlag) loopBody)
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := !rem.isEmpty },
          Function.update (Function.update s.stk .kIn (runTailIn rem rest)) .kTmp acc⟩
        (3 * (runBodyEnc rem).length + 1) 0 B
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
          Function.update (Function.update s.stk .kIn rest) .kTmp ((runBodyEnc rem).reverse ++ acc)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc hacc
      have hws : storeWorkSpace MPK.kIn MPK.kOut
          ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
            Function.update (Function.update s.stk .kIn rest) .kTmp acc⟩ ≤ B := by
        rw [hws_upd]; simp only [runBodyEnc, List.length_nil, zero_add] at hacc; omega
      simpa [runBodyEnc, runTailIn] using
        (RunsWithin.loop_false (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
          (f := fun v => v.rFlag) (p := loopBody) rfl).mono le_rfl le_rfl hws
    | cons x xs ih =>
      intro acc hacc
      set k1 := encodingNatBool.encode x.1
      set v1 := x.2
      let st0 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk .kIn (recFlatEnc x ++ runFlatEnc xs ++ rest)) .kTmp acc⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk .kIn (doubleBits v1 ++ [true, false] ++ (runFlatEnc xs ++ rest)))
            .kTmp ((doubleBits k1 ++ [true, false]).reverse ++ acc)⟩
      let st2 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk .kIn (runFlatEnc xs ++ rest))
            .kTmp ((recFlatEnc x).reverse ++ acc)⟩
      let st3 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := !xs.isEmpty },
          Function.update (Function.update s.stk .kIn (runTailIn xs rest))
            .kTmp ((recFlatEnc x).reverse ++ acc)⟩
      have hrec_len : (recFlatEnc x).length = 2 * k1.length + 2 * v1.length + 4 := recFlatEnc_length x
      have hbody_eq : (runBodyEnc (x :: xs)).length = (recFlatEnc x).length + (runBodyEnc xs).length := by
        simp [runBodyEnc]
      have r1 : RunsWithin MPK.kIn MPK.kOut body (copyDoubleBlockProg MPK.kIn MPK.kTmp mpScanLens)
          st0 (2 * k1.length + 4) 0 B st1 := by
        have hr := copyDoubleBlockProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
          MPK.kIn MPK.kTmp (by decide) mpScanLens st0 k1 (doubleBits v1 ++ [true, false] ++ (runFlatEnc xs ++ rest))
          (by simp [st0, Function.update, recFlatEnc, k1, v1, List.append_assoc])
        have hws0 : storeWorkSpace MPK.kIn MPK.kOut st0 = storeWorkSpace MPK.kIn MPK.kOut s + acc.length :=
          hws_upd _ _ _
        have hcond : ¬ ((MPK.kIn ≠ MPK.kIn ∧ MPK.kIn ≠ MPK.kOut) ∨ MPK.kTmp = MPK.kIn ∨ MPK.kTmp = MPK.kOut) := by decide
        simp only [hcond, ↓reduceIte, hws0] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st0, Function.update]
      have r2 : RunsWithin MPK.kIn MPK.kOut body (copyDoubleBlockProg MPK.kIn MPK.kTmp mpScanLens)
          st1 (2 * v1.length + 4) 0 B st2 := by
        have hr := copyDoubleBlockProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
          MPK.kIn MPK.kTmp (by decide) mpScanLens st1 v1 (runFlatEnc xs ++ rest)
          (by simp [st1, Function.update])
        have hws1 : storeWorkSpace MPK.kIn MPK.kOut st1 =
            storeWorkSpace MPK.kIn MPK.kOut s + ((doubleBits k1 ++ [true, false]).reverse ++ acc).length :=
          hws_upd _ _ _
        have hcond : ¬ ((MPK.kIn ≠ MPK.kIn ∧ MPK.kIn ≠ MPK.kOut) ∨ MPK.kTmp = MPK.kIn ∨ MPK.kTmp = MPK.kOut) := by decide
        simp only [hcond, ↓reduceIte, hws1, List.length_append, List.length_reverse, doubleBits_length,
          List.length_cons, List.length_nil] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st1, Function.update, recFlatEnc, k1, v1, List.append_assoc]
      have r3 : RunsWithin MPK.kIn MPK.kOut body (.act mpPopRunTagAct) st2 1 0 B st3 := by
        have hrun : mpPopRunTagAct.run st2 = st3 := by
          dsimp only [mpPopRunTagAct, Action.run, st2]
          cases xs with
          | nil =>
            simp only [runFlatEnc, List.cons_append, List.nil_append,
              Function.update_of_ne (by decide : MPK.kIn ≠ MPK.kTmp),
              Function.update_self, List.head?_cons, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j; cases j <;> simp [runTailIn, Function.update]
          | cons y ys =>
            simp only [runFlatEnc, List.cons_append,
              Function.update_of_ne (by decide : MPK.kIn ≠ MPK.kTmp),
              Function.update_self, List.head?_cons, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j; cases j <;> simp [runTailIn, Function.update]
        rw [← hrun]
        refine RunsWithin.act_le mpPopRunTagAct st2 r2.end_le_space ?_
        rw [hrun, hws_upd]; simp only [List.length_append, List.length_reverse]; omega
      have rRest := ih ((recFlatEnc x).reverse ++ acc) (by simp; omega)
      have happ : (runBodyEnc xs).reverse ++ ((recFlatEnc x).reverse ++ acc) =
          (runBodyEnc (x :: xs)).reverse ++ acc := by
        simp [runBodyEnc, List.append_assoc]
      rw [happ] at rRest
      have rLoop := RunsWithin.loop_true (f := fun v => v.rFlag) (p := loopBody) rfl
        (r1.seq (r2.seq r3)) rRest
      refine rLoop.mono ?_ (by simp) (by simp)
      omega
  -- Step 1: pop initial run tag from kIn
  let s1 : Store mpΓ MPσ :=
    ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := !r.isEmpty },
      Function.update (Function.update s.stk .kIn (runTailIn r rest)) .kTmp []⟩
  have rInit : RunsWithin MPK.kIn MPK.kOut body (.act mpPopRunTagAct) s 1 0 B s1 := by
    have hrun : mpPopRunTagAct.run s = s1 := by
      dsimp only [mpPopRunTagAct, Action.run]
      cases r with
      | nil =>
        simp only [hIn, runFlatEnc, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; by_cases hj1 : j = .kTmp
        · subst j; simp [hTmp, Function.update]
        · by_cases hj2 : j = .kIn
          · subst j; simp [runTailIn, Function.update]
          · simp [Function.update, hj1, hj2]
      | cons x xs =>
        simp only [hIn, runFlatEnc, List.cons_append, List.head?_cons, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; by_cases hj1 : j = .kTmp
        · subst j; simp [hTmp, Function.update]
        · by_cases hj2 : j = .kIn
          · subst j; simp [runTailIn, Function.update]
          · simp [Function.update, hj1, hj2]
    rw [← hrun]
    refine RunsWithin.act_le mpPopRunTagAct s (by omega) ?_
    rw [hrun, hws_upd]; simp; omega
  -- Step 2: loop over records in r
  have rLoop := hloop r [] (by simp)
  -- Step 3: transfer kTmp -> kRun
  let s2 : Store mpΓ MPσ :=
    ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
      Function.update (Function.update s.stk .kIn rest) .kTmp ((runBodyEnc r).reverse ++ [])⟩
  have rTrans : RunsWithin MPK.kIn MPK.kOut body (transferMapStackProg MPK.kTmp kRun _root_.id mpSlot)
      s2 (2 * (runBodyEnc r).length + 2) 0 B
      ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
        Function.update (Function.update s.stk .kIn rest) kRun (runBodyEnc r)⟩ := by
    have hr := transferMapStackProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kTmp kRun (Ne.symm hkTmp) _root_.id mpSlot s2
    have hcond : (MPK.kTmp ≠ MPK.kIn ∧ MPK.kTmp ≠ MPK.kOut) ∨ kRun = MPK.kIn ∨ kRun = MPK.kOut :=
      .inl ⟨by decide, by decide⟩
    have hlen : (s2.stk .kTmp).length = (runBodyEnc r).length := by simp [s2, Function.update]
    have hws2 : storeWorkSpace MPK.kIn MPK.kOut s2 ≤ B := rLoop.end_le_space
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j
    by_cases hjr : j = kRun
    · subst j
      simp [s2, Function.update, hkIn, hkTmp, hRun]
    · by_cases hjt : j = .kTmp
      · subst j; simp [Function.update, hjr, hTmp]
      · by_cases hji : j = .kIn
        · subst j; simp [s2, Function.update, hjr, hjt]
        · simp [s2, Function.update, hjr, hjt, hji]
  have hfl := runFlatEnc_length r
  refine (rInit.seq (rLoop.seq rTrans)).mono ?_ (by simp) (by simp)
  omega

/-! ### 5.2 Drain remaining records of `kRun` (`kRun1` or `kRun2`) onto `kOutRev` -/

private def drainRunProg (kRun : MPK) : Prog Unit mpΓ MPσ :=
  let peekAct : Action mpΓ MPσ :=
    .peek kRun (fun v o => { v with opt := none, sFlag := false, sTag := false, rFlag := o.isSome }) .done
  .seq (.act peekAct)
    (.loop (fun v => v.rFlag)
      (.seq (.act (.push .kOutRev (fun _ => false) .done))
      (.seq (copyDoubleBlockProg kRun MPK.kOutRev mpScanLens)
      (.seq (copyDoubleBlockProg kRun MPK.kOutRev mpScanLens)
            (.act peekAct)))))

private lemma drainRunProg_noPush (kRun : MPK) : (drainRunProg kRun).noPush MPK.kIn :=
  ⟨trivial, ⟨⟨by decide, trivial⟩, ⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
    ⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _, trivial⟩⟩⟩⟩

private lemma drainRunProg_noPop (kRun : MPK) (hkOut : kRun ≠ MPK.kOut) :
    (drainRunProg kRun).noPop MPK.kOut :=
  ⟨trivial, ⟨trivial, ⟨copyDoubleBlockProg_noPop _ _ _ hkOut _,
    ⟨copyDoubleBlockProg_noPop _ _ _ hkOut _, trivial⟩⟩⟩⟩

private lemma drainRunProg_spec (body : Unit → Prog Unit mpΓ MPσ)
    (kRun : MPK) (hkIn : kRun ≠ .kIn) (hkOut : kRun ≠ .kOut) (hkOutR : kRun ≠ .kOutRev)
    (s : Store mpΓ MPσ) (r : List Record) (B : ℕ)
    (hRun : s.stk kRun = runBodyEnc r)
    (hB : storeWorkSpace MPK.kIn MPK.kOut s + r.length ≤ B) :
    RunsWithin MPK.kIn MPK.kOut body (drainRunProg kRun) s
      (3 * (runBodyEnc r).length + 2) 0 B
      ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
        Function.update (Function.update s.stk kRun []) .kOutRev
          ((runRecordsEnc r).reverse ++ s.stk .kOutRev)⟩ := by
  have hws_upd : ∀ (v : MPσ) (lRun lOutR : List Bool),
      storeWorkSpace MPK.kIn MPK.kOut
        ⟨v, Function.update (Function.update s.stk kRun lRun) .kOutRev (lOutR ++ s.stk .kOutRev)⟩ +
        (runBodyEnc r).length =
        storeWorkSpace MPK.kIn MPK.kOut s + lRun.length + lOutR.length := by
    intro v lRun lOutR
    let s1 : Store mpΓ MPσ := ⟨v, Function.update s.stk kRun lRun⟩
    have hw1 := storeWorkSpace_update_work (k₀ := MPK.kIn) (k₁ := MPK.kOut) s v hkIn hkOut lRun
    rw [hRun] at hw1
    have hw2 := storeWorkSpace_update_work (k₀ := MPK.kIn) (k₁ := MPK.kOut) s1 v
      (k := MPK.kOutRev) (by decide) (by decide) (lOutR ++ s.stk .kOutRev)
    have hs1_out : s1.stk .kOutRev = s.stk .kOutRev :=
      Function.update_of_ne (Ne.symm hkOutR) lRun s.stk
    rw [hs1_out, List.length_append] at hw2
    dsimp only [s1] at hw1 hw2
    omega
  let peekAct : Action mpΓ MPσ :=
    .peek kRun (fun v o => { v with opt := none, sFlag := false, sTag := false, rFlag := o.isSome }) .done
  let loopBody : Prog Unit mpΓ MPσ :=
    .seq (.act (.push .kOutRev (fun _ => false) .done))
    (.seq (copyDoubleBlockProg kRun MPK.kOutRev mpScanLens)
    (.seq (copyDoubleBlockProg kRun MPK.kOutRev mpScanLens)
          (.act peekAct)))
  have hloop : ∀ (rem : List Record) (acc : List Bool),
      (runBodyEnc rem).length + acc.length + rem.length ≤ (runBodyEnc r).length + r.length →
      RunsWithin MPK.kIn MPK.kOut body (.loop (fun v => v.rFlag) loopBody)
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := !rem.isEmpty },
          Function.update (Function.update s.stk kRun (runBodyEnc rem)) .kOutRev (acc ++ s.stk .kOutRev)⟩
        (3 * (runBodyEnc rem).length + 1) 0 B
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
          Function.update (Function.update s.stk kRun []) .kOutRev
            ((runRecordsEnc rem).reverse ++ acc ++ s.stk .kOutRev)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc hacc
      have hws : storeWorkSpace MPK.kIn MPK.kOut
          ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
            Function.update (Function.update s.stk kRun []) .kOutRev (acc ++ s.stk .kOutRev)⟩ ≤ B := by
        have h := hws_upd { s.var with opt := none, sFlag := false, sTag := false, rFlag := false } [] acc
        have heq : storeWorkSpace MPK.kIn MPK.kOut
            ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := false },
              Function.update (Function.update s.stk kRun []) .kOutRev (acc ++ s.stk .kOutRev)⟩ =
            storeWorkSpace MPK.kIn MPK.kOut
              ⟨mpInit, Function.update (Function.update s.stk kRun []) .kOutRev (acc ++ s.stk .kOutRev)⟩ := rfl
        have h' : storeWorkSpace MPK.kIn MPK.kOut
            ⟨mpInit, Function.update (Function.update s.stk kRun []) .kOutRev (acc ++ s.stk .kOutRev)⟩ +
            (runBodyEnc r).length = storeWorkSpace MPK.kIn MPK.kOut s + [].length + acc.length := h
        rw [heq]
        simp only [List.length_nil, add_zero] at h'
        simp only [runBodyEnc, List.length_nil, zero_add, add_zero] at hacc
        omega
      simpa [runBodyEnc, runRecordsEnc] using
        (RunsWithin.loop_false (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
          (f := fun v => v.rFlag) (p := loopBody) rfl).mono le_rfl le_rfl hws
    | cons x xs ih =>
      intro acc hacc
      set k1 := encodingNatBool.encode x.1
      set v1 := x.2
      have hrec_len : (recFlatEnc x).length = 2 * k1.length + 2 * v1.length + 4 := recFlatEnc_length x
      have hbody_eq : (runBodyEnc (x :: xs)).length = (recFlatEnc x).length + (runBodyEnc xs).length := by
        simp [runBodyEnc]
      let st0 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk kRun (runBodyEnc (x :: xs))) .kOutRev (acc ++ s.stk .kOutRev)⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk kRun (runBodyEnc (x :: xs))) .kOutRev ((false :: acc) ++ s.stk .kOutRev)⟩
      let st2 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk kRun (doubleBits v1 ++ [true, false] ++ runBodyEnc xs))
            .kOutRev (((doubleBits k1 ++ [true, false]).reverse ++ (false :: acc)) ++ s.stk .kOutRev)⟩
      let st3 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := true },
          Function.update (Function.update s.stk kRun (runBodyEnc xs))
            .kOutRev (((recFlatEnc x).reverse ++ (false :: acc)) ++ s.stk .kOutRev)⟩
      let st4 : Store mpΓ MPσ :=
        ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := !xs.isEmpty },
          Function.update (Function.update s.stk kRun (runBodyEnc xs))
            .kOutRev (((recFlatEnc x).reverse ++ (false :: acc)) ++ s.stk .kOutRev)⟩
      have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
        have h := hws_upd st0.var (runBodyEnc (x :: xs)) acc
        change storeWorkSpace MPK.kIn MPK.kOut st0 + (runBodyEnc r).length = _ at h
        omega
      have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by
        have h := hws_upd st1.var (runBodyEnc (x :: xs)) (false :: acc)
        change storeWorkSpace MPK.kIn MPK.kOut st1 + (runBodyEnc r).length = _ at h
        simp only [List.length_cons] at h hacc; omega
      have r1 : RunsWithin MPK.kIn MPK.kOut body (.act (.push .kOutRev (fun _ => false) .done)) st0 1 0 B st1 := by
        have hrun : (Action.push .kOutRev (fun _ => false) .done).run st0 = st1 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; by_cases hj : j = .kOutRev
          · subst j; simp [st0, Function.update]
          · simp [st0, Function.update, hj]
        rw [← hrun]; exact RunsWithin.act_le _ st0 hw0 (by rw [hrun]; exact hw1)
      have r2 : RunsWithin MPK.kIn MPK.kOut body (copyDoubleBlockProg kRun MPK.kOutRev mpScanLens)
          st1 (2 * k1.length + 4) 0 B st2 := by
        have hr := copyDoubleBlockProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
          kRun MPK.kOutRev hkOutR mpScanLens st1 k1 (doubleBits v1 ++ [true, false] ++ runBodyEnc xs)
          (by simp [st1, Function.update, hkOutR, runBodyEnc, recFlatEnc, k1, v1, List.append_assoc])
        have hcond : (kRun ≠ MPK.kIn ∧ kRun ≠ MPK.kOut) ∨ MPK.kOutRev = MPK.kIn ∨ MPK.kOutRev = MPK.kOut :=
          .inl ⟨hkIn, hkOut⟩
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hw1) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; by_cases hj1 : j = .kOutRev
        · subst j; simp [st1, Function.update, List.append_assoc]
        · by_cases hj2 : j = kRun
          · subst j; simp [Function.update, hkOutR]
          · simp [st1, Function.update, hj1, hj2]
      have r3 : RunsWithin MPK.kIn MPK.kOut body (copyDoubleBlockProg kRun MPK.kOutRev mpScanLens)
          st2 (2 * v1.length + 4) 0 B st3 := by
        have hr := copyDoubleBlockProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
          kRun MPK.kOutRev hkOutR mpScanLens st2 v1 (runBodyEnc xs)
          (by simp [st2, Function.update, hkOutR])
        have hcond : (kRun ≠ MPK.kIn ∧ kRun ≠ MPK.kOut) ∨ MPK.kOutRev = MPK.kIn ∨ MPK.kOutRev = MPK.kOut :=
          .inl ⟨hkIn, hkOut⟩
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; by_cases hj1 : j = .kOutRev
        · subst j; simp [st2, Function.update, recFlatEnc, k1, v1, List.append_assoc]
        · by_cases hj2 : j = kRun
          · subst j; simp [Function.update, hkOutR]
          · simp [st2, Function.update, hj1, hj2]
      have r4 : RunsWithin MPK.kIn MPK.kOut body (.act peekAct) st3 1 0 B st4 := by
        have hrun : peekAct.run st3 = st4 := by
          dsimp only [peekAct, Action.run, st3]
          rw [Function.update_of_ne hkOutR, Function.update_self]
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hne : (runBodyEnc (y :: ys)).head?.isSome = true := by
              simp only [runBodyEnc, recFlatEnc]
              cases h : doubleBits (encodingNatBool.encode y.1) <;> simp
            simp only [hne, st4, List.isEmpty_cons, Bool.not_false]
        rw [← hrun]
        refine RunsWithin.act_le peekAct st3 r3.end_le_space ?_
        rw [hrun]; exact r3.end_le_space
      have rRest := ih ((recFlatEnc x).reverse ++ (false :: acc)) (by simp at hacc ⊢; omega)
      have happ : (runRecordsEnc xs).reverse ++ ((recFlatEnc x).reverse ++ (false :: acc)) =
          (runRecordsEnc (x :: xs)).reverse ++ acc := by
        simp [runRecordsEnc, List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      have rLoop := RunsWithin.loop_true (f := fun v => v.rFlag) (p := loopBody) rfl
        (r1.seq (r2.seq (r3.seq r4))) rRest
      refine rLoop.mono ?_ (by simp) (by simp)
      omega
  -- Init peek
  let s1 : Store mpΓ MPσ :=
    ⟨{ s.var with opt := none, sFlag := false, sTag := false, rFlag := !r.isEmpty },
      Function.update (Function.update s.stk kRun (runBodyEnc r)) .kOutRev ([] ++ s.stk .kOutRev)⟩
  have rInit : RunsWithin MPK.kIn MPK.kOut body (.act peekAct) s 1 0 B s1 := by
    have hrun : peekAct.run s = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
      · dsimp only [peekAct, Action.run, s1]
        rw [hRun]
        cases r with
        | nil => rfl
        | cons x xs =>
          have hne : (runBodyEnc (x :: xs)).head?.isSome = true := by
            simp only [runBodyEnc, recFlatEnc]
            cases h : doubleBits (encodingNatBool.encode x.1) <;> simp
          simp only [hne, List.isEmpty_cons, Bool.not_false]
      · funext j; by_cases hj1 : j = .kOutRev
        · subst j; simp [Function.update]
        · by_cases hj2 : j = kRun
          · subst j; simp [hRun, Function.update, hkOutR]
          · simp [Function.update, hj1, hj2]
    rw [← hrun]
    refine RunsWithin.act_le peekAct s (by omega) ?_
    change storeWorkSpace MPK.kIn MPK.kOut ⟨_, s.stk⟩ ≤ B
    rw [storeWorkSpace_withVar]; omega
  have rLoop := hloop r [] (by simp)
  refine runsWithin_congr_end ((rInit.seq rLoop).mono (by omega) (by simp) (by simp)) ?_
  simp

/-! ### 5.3 Simultaneous LSB-First Key Comparison (`compareKeysProg`) -/

private def compareKeysStep : Action mpΓ MPσ :=
  let updateCmp : Action mpΓ MPσ :=
    .load (fun v =>
      { v with
        cmpAcc :=
          if !v.d1 && !v.d2 then (if v.b1 == v.b2 then v.cmpAcc else v.b2)
          else if v.d1 && !v.d2 then true
          else if !v.d1 && v.d2 then false
          else v.cmpAcc,
        b1 := false, b2 := false }) .done
  let step2 : Action mpΓ MPσ :=
    .branch (fun v => !v.d2)
      (.pop .kRun2 (fun v o => { v with d2 := o.getD true })
        (.pop .kRun2 (fun v o => { v with b2 := o.getD false })
          (.branch (fun v => !v.d2) (.push .kK2 (fun v => v.b2) updateCmp) updateCmp)))
      updateCmp
  .branch (fun v => !v.d1)
    (.pop .kRun1 (fun v o => { v with d1 := o.getD true })
      (.pop .kRun1 (fun v o => { v with b1 := o.getD false })
        (.branch (fun v => !v.d1) (.push .kK1 (fun v => v.b1) step2) step2)))
    step2

private def compareKeysProg : Prog Unit mpΓ MPσ :=
  .seq (.act (.load (fun v => { v with cmpAcc := true, d1 := false, d2 := false, b1 := false, b2 := false }) .done))
       (.loop (fun v => !v.d1 || !v.d2) (.act compareKeysStep))

private lemma compareKeysProg_noPush : compareKeysProg.noPush MPK.kIn := by
  simp [compareKeysProg, compareKeysStep, Prog.noPush, Action.noPush]

private lemma compareKeysProg_noPop : compareKeysProg.noPop MPK.kOut := by
  simp [compareKeysProg, compareKeysStep, Prog.noPop, Action.noPop]

private lemma compareKeysProg_spec (body : Unit → Prog Unit mpΓ MPσ)
    (v : MPσ) (sIn sTmp rest1 rest2 sOutR sOut k1 k2 : List Bool) (B : ℕ)
    (hB : sTmp.length + (doubleBits k1 ++ [true, false] ++ rest1).length +
      (doubleBits k2 ++ [true, false] ++ rest2).length + sOutR.length ≤ B) :
    RunsWithin MPK.kIn MPK.kOut body compareKeysProg
      ⟨v, mkMPStk sIn sTmp (doubleBits k1 ++ [true, false] ++ rest1)
        (doubleBits k2 ++ [true, false] ++ rest2) [] [] sOutR sOut⟩
      (2 * max k1.length k2.length + 4) 0 B
      ⟨{ v with cmpAcc := bitsLeAux k1 k2 true, d1 := true, d2 := true, b1 := false, b2 := false },
        mkMPStk sIn sTmp rest1 rest2 k1.reverse k2.reverse sOutR sOut⟩ := by
  -- Helper 1: d1 = true, d2 = false (drain k2 into kK2 keeping cmpAcc = true)
  have hLoopD1 : ∀ (l2 a1 a2 : List Bool),
      sTmp.length + rest1.length + (doubleBits l2 ++ [true, false] ++ rest2).length +
        a1.length + a2.length + sOutR.length ≤ B →
      RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => !u.d1 || !u.d2) (.act compareKeysStep))
        ⟨{ v with cmpAcc := true, d1 := true, d2 := false, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 (doubleBits l2 ++ [true, false] ++ rest2) a1 a2 sOutR sOut⟩
        (2 * l2.length + 3) 0 B
        ⟨{ v with cmpAcc := true, d1 := true, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 rest2 a1 (l2.reverse ++ a2) sOutR sOut⟩ := by
    intro l2
    induction l2 with
    | nil =>
      intro a1 a2 hbd
      let st0 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := true, d1 := true, d2 := false, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 ([true, false] ++ rest2) a1 a2 sOutR sOut⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := true, d1 := true, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 rest2 a1 a2 sOutR sOut⟩
      have hrun : compareKeysStep.run st0 = st1 := by
        dsimp only [compareKeysStep, Action.run, st0]
        simp only [Bool.not_true, Bool.not_false, ↓reduceIte, mkMPStk, List.cons_append,
          List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
          Bool.and_false, Bool.false_and]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMPStk, Function.update]
      have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simpa [doubleBits] using hbd
      have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simp [doubleBits] at hbd; omega
      have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
        rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
      have r2 : RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => !u.d1 || !u.d2) (.act compareKeysStep))
          st1 1 0 B st1 := (RunsWithin.loop_false rfl).mono le_rfl le_rfl hw1
      simpa [doubleBits, st0, st1] using
        (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 r2).mono (by simp) (by simp) (by simp)
    | cons x2 xs2 ih =>
      intro a1 a2 hbd
      let st0 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := true, d1 := true, d2 := false, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 (false :: x2 :: (doubleBits xs2 ++ [true, false] ++ rest2)) a1 a2 sOutR sOut⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := true, d1 := true, d2 := false, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 (doubleBits xs2 ++ [true, false] ++ rest2) a1 (x2 :: a2) sOutR sOut⟩
      have hrun : compareKeysStep.run st0 = st1 := by
        dsimp only [compareKeysStep, Action.run, st0]
        simp only [Bool.not_true, Bool.not_false, ↓reduceIte, mkMPStk,
          List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
          Bool.and_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMPStk, Function.update]
      have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simpa [doubleBits, List.cons_append, List.append_assoc] using hbd
      have hbd' : sTmp.length + rest1.length + (doubleBits xs2 ++ [true, false] ++ rest2).length +
          a1.length + (x2 :: a2).length + sOutR.length ≤ B := by
        simp [doubleBits, doubleBits_length] at hbd ⊢; omega
      have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by rw [storeWorkSpace_mkMPStk]; exact hbd'
      have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
        rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
      have rRest := ih a1 (x2 :: a2) hbd'
      have happ : xs2.reverse ++ (x2 :: a2) = (x2 :: xs2).reverse ++ a2 := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, List.append_assoc, st0] using
        (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
  -- Helper 2: d1 = false, d2 = true (drain k1 into kK1 keeping cmpAcc = false)
  have hLoopD2 : ∀ (l1 a1 a2 : List Bool),
      sTmp.length + (doubleBits l1 ++ [true, false] ++ rest1).length + rest2.length +
        a1.length + a2.length + sOutR.length ≤ B →
      RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => !u.d1 || !u.d2) (.act compareKeysStep))
        ⟨{ v with cmpAcc := false, d1 := false, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp (doubleBits l1 ++ [true, false] ++ rest1) rest2 a1 a2 sOutR sOut⟩
        (2 * l1.length + 3) 0 B
        ⟨{ v with cmpAcc := false, d1 := true, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 rest2 (l1.reverse ++ a1) a2 sOutR sOut⟩ := by
    intro l1
    induction l1 with
    | nil =>
      intro a1 a2 hbd
      let st0 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := false, d1 := false, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp ([true, false] ++ rest1) rest2 a1 a2 sOutR sOut⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := false, d1 := true, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 rest2 a1 a2 sOutR sOut⟩
      have hrun : compareKeysStep.run st0 = st1 := by
        dsimp only [compareKeysStep, Action.run, st0]
        simp only [Bool.not_true, Bool.not_false, ↓reduceIte, mkMPStk, List.cons_append,
          List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
          Bool.and_false, Bool.false_and]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMPStk, Function.update]
      have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simpa [doubleBits] using hbd
      have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simp [doubleBits] at hbd; omega
      have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
        rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
      have r2 : RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => !u.d1 || !u.d2) (.act compareKeysStep))
          st1 1 0 B st1 := (RunsWithin.loop_false rfl).mono le_rfl le_rfl hw1
      simpa [doubleBits, st0, st1] using
        (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 r2).mono (by simp) (by simp) (by simp)
    | cons x1 xs1 ih =>
      intro a1 a2 hbd
      let st0 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := false, d1 := false, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp (false :: x1 :: (doubleBits xs1 ++ [true, false] ++ rest1)) rest2 a1 a2 sOutR sOut⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ v with cmpAcc := false, d1 := false, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp (doubleBits xs1 ++ [true, false] ++ rest1) rest2 (x1 :: a1) a2 sOutR sOut⟩
      have hrun : compareKeysStep.run st0 = st1 := by
        dsimp only [compareKeysStep, Action.run, st0]
        simp only [Bool.not_true, Bool.not_false, ↓reduceIte, mkMPStk,
          List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
          Bool.and_true, Bool.and_false, Bool.false_and]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMPStk, Function.update]
      have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simpa [doubleBits, List.cons_append, List.append_assoc] using hbd
      have hbd' : sTmp.length + (doubleBits xs1 ++ [true, false] ++ rest1).length + rest2.length +
          (x1 :: a1).length + a2.length + sOutR.length ≤ B := by
        simp [doubleBits, doubleBits_length] at hbd ⊢; omega
      have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by rw [storeWorkSpace_mkMPStk]; exact hbd'
      have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
        rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
      have rRest := ih (x1 :: a1) a2 hbd'
      have happ : xs1.reverse ++ (x1 :: a1) = (x1 :: xs1).reverse ++ a1 := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, List.append_assoc, st0] using
        (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
  -- Helper 3: main simultaneous loop (d1 = false, d2 = false)
  have hLoopBoth : ∀ (l1 l2 a1 a2 : List Bool) (acc : Bool),
      sTmp.length + (doubleBits l1 ++ [true, false] ++ rest1).length +
        (doubleBits l2 ++ [true, false] ++ rest2).length + a1.length + a2.length + sOutR.length ≤ B →
      RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => !u.d1 || !u.d2) (.act compareKeysStep))
        ⟨{ v with cmpAcc := acc, d1 := false, d2 := false, b1 := false, b2 := false },
          mkMPStk sIn sTmp (doubleBits l1 ++ [true, false] ++ rest1)
            (doubleBits l2 ++ [true, false] ++ rest2) a1 a2 sOutR sOut⟩
        (2 * max l1.length l2.length + 3) 0 B
        ⟨{ v with cmpAcc := bitsLeAux l1 l2 acc, d1 := true, d2 := true, b1 := false, b2 := false },
          mkMPStk sIn sTmp rest1 rest2 (l1.reverse ++ a1) (l2.reverse ++ a2) sOutR sOut⟩ := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 a1 a2 acc hbd
      cases l2 with
      | nil =>
        let st0 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := acc, d1 := false, d2 := false, b1 := false, b2 := false },
            mkMPStk sIn sTmp ([true, false] ++ rest1) ([true, false] ++ rest2) a1 a2 sOutR sOut⟩
        let st1 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := acc, d1 := true, d2 := true, b1 := false, b2 := false },
            mkMPStk sIn sTmp rest1 rest2 a1 a2 sOutR sOut⟩
        have hrun : compareKeysStep.run st0 = st1 := by
          dsimp only [compareKeysStep, Action.run, st0]
          simp only [Bool.not_false, Bool.not_true, ↓reduceIte, mkMPStk, List.cons_append,
            List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
            Function.update_of_ne (by decide : MPK.kRun2 ≠ MPK.kRun1),
            Bool.and_false, Bool.false_and]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkMPStk, Function.update]
        have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
          rw [storeWorkSpace_mkMPStk]; simpa [doubleBits] using hbd
        have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by
          rw [storeWorkSpace_mkMPStk]; simp [doubleBits] at hbd; omega
        have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
        have r2 : RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => !u.d1 || !u.d2) (.act compareKeysStep))
            st1 1 0 B st1 := (RunsWithin.loop_false rfl).mono le_rfl le_rfl hw1
        simpa [doubleBits, bitsLeAux, st0, st1] using
          (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons x2 xs2 =>
        let st0 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := acc, d1 := false, d2 := false, b1 := false, b2 := false },
            mkMPStk sIn sTmp ([true, false] ++ rest1)
              (false :: x2 :: (doubleBits xs2 ++ [true, false] ++ rest2)) a1 a2 sOutR sOut⟩
        let st1 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := true, d1 := true, d2 := false, b1 := false, b2 := false },
            mkMPStk sIn sTmp rest1 (doubleBits xs2 ++ [true, false] ++ rest2) a1 (x2 :: a2) sOutR sOut⟩
        have hrun : compareKeysStep.run st0 = st1 := by
          dsimp only [compareKeysStep, Action.run, st0]
          simp only [Bool.not_false, Bool.not_true, ↓reduceIte, mkMPStk, List.cons_append,
            List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
            Function.update_of_ne (by decide : MPK.kRun2 ≠ MPK.kRun1),
            Bool.and_true, Bool.false_and]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkMPStk, Function.update]
        have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
          rw [storeWorkSpace_mkMPStk]; simpa [doubleBits, List.cons_append, List.append_assoc] using hbd
        have hbd' : sTmp.length + rest1.length + (doubleBits xs2 ++ [true, false] ++ rest2).length +
            a1.length + (x2 :: a2).length + sOutR.length ≤ B := by
          simp [doubleBits, doubleBits_length] at hbd ⊢; omega
        have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by rw [storeWorkSpace_mkMPStk]; exact hbd'
        have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
        have rRest := hLoopD1 xs2 a1 (x2 :: a2) hbd'
        have happ : xs2.reverse ++ (x2 :: a2) = (x2 :: xs2).reverse ++ a2 := by
          simp [List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [doubleBits, bitsLeAux, List.cons_append, List.append_assoc, st0] using
          (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
    | cons x1 xs1 ih =>
      intro l2 a1 a2 acc hbd
      cases l2 with
      | nil =>
        let st0 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := acc, d1 := false, d2 := false, b1 := false, b2 := false },
            mkMPStk sIn sTmp (false :: x1 :: (doubleBits xs1 ++ [true, false] ++ rest1))
              ([true, false] ++ rest2) a1 a2 sOutR sOut⟩
        let st1 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := false, d1 := false, d2 := true, b1 := false, b2 := false },
            mkMPStk sIn sTmp (doubleBits xs1 ++ [true, false] ++ rest1) rest2 (x1 :: a1) a2 sOutR sOut⟩
        have hrun : compareKeysStep.run st0 = st1 := by
          dsimp only [compareKeysStep, Action.run, st0]
          simp only [Bool.not_false, Bool.not_true, ↓reduceIte, mkMPStk, List.cons_append,
            List.head?_cons, List.tail_cons, Option.getD_some, Function.update_self,
            Function.update_of_ne (by decide : MPK.kRun2 ≠ MPK.kRun1),
            Function.update_of_ne (by decide : MPK.kRun2 ≠ MPK.kK1),
            Bool.and_true, Bool.and_false]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkMPStk, Function.update]
        have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
          rw [storeWorkSpace_mkMPStk]; simpa [doubleBits, List.cons_append, List.append_assoc] using hbd
        have hbd' : sTmp.length + (doubleBits xs1 ++ [true, false] ++ rest1).length + rest2.length +
            (x1 :: a1).length + a2.length + sOutR.length ≤ B := by
          simp [doubleBits, doubleBits_length] at hbd ⊢; omega
        have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by rw [storeWorkSpace_mkMPStk]; exact hbd'
        have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
        have rRest := hLoopD2 xs1 (x1 :: a1) a2 hbd'
        have happ : xs1.reverse ++ (x1 :: a1) = (x1 :: xs1).reverse ++ a1 := by
          simp [List.reverse_cons, List.append_assoc]
        rw [happ] at rRest
        simpa [doubleBits, bitsLeAux, List.cons_append, List.append_assoc, st0] using
          (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
      | cons x2 xs2 =>
        let acc' : Bool := if x1 == x2 then acc else x2
        let st0 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := acc, d1 := false, d2 := false, b1 := false, b2 := false },
            mkMPStk sIn sTmp (false :: x1 :: (doubleBits xs1 ++ [true, false] ++ rest1))
              (false :: x2 :: (doubleBits xs2 ++ [true, false] ++ rest2)) a1 a2 sOutR sOut⟩
        let st1 : Store mpΓ MPσ :=
          ⟨{ v with cmpAcc := acc', d1 := false, d2 := false, b1 := false, b2 := false },
            mkMPStk sIn sTmp (doubleBits xs1 ++ [true, false] ++ rest1)
              (doubleBits xs2 ++ [true, false] ++ rest2) (x1 :: a1) (x2 :: a2) sOutR sOut⟩
        have hrun : compareKeysStep.run st0 = st1 := by
          dsimp only [compareKeysStep, Action.run, st0]
          simp only [Bool.not_false, ↓reduceIte, mkMPStk, List.head?_cons, List.tail_cons,
            Option.getD_some, Function.update_self,
            Function.update_of_ne (by decide : MPK.kRun2 ≠ MPK.kRun1),
            Function.update_of_ne (by decide : MPK.kRun2 ≠ MPK.kK1),
            Bool.and_true]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkMPStk, Function.update]
        have hw0 : storeWorkSpace MPK.kIn MPK.kOut st0 ≤ B := by
          rw [storeWorkSpace_mkMPStk]; simpa [doubleBits, List.cons_append, List.append_assoc] using hbd
        have hbd' : sTmp.length + (doubleBits xs1 ++ [true, false] ++ rest1).length +
            (doubleBits xs2 ++ [true, false] ++ rest2).length +
            (x1 :: a1).length + (x2 :: a2).length + sOutR.length ≤ B := by
          simp [doubleBits, doubleBits_length] at hbd ⊢; omega
        have hw1 : storeWorkSpace MPK.kIn MPK.kOut st1 ≤ B := by rw [storeWorkSpace_mkMPStk]; exact hbd'
        have r1 : RunsWithin MPK.kIn MPK.kOut body (.act compareKeysStep) st0 1 0 B st1 := by
          rw [← hrun]; exact RunsWithin.act_le compareKeysStep st0 hw0 (by rw [hrun]; exact hw1)
        have rRest := ih xs2 (x1 :: a1) (x2 :: a2) acc' hbd'
        have happ1 : xs1.reverse ++ (x1 :: a1) = (x1 :: xs1).reverse ++ a1 := by
          simp [List.reverse_cons, List.append_assoc]
        have happ2 : xs2.reverse ++ (x2 :: a2) = (x2 :: xs2).reverse ++ a2 := by
          simp [List.reverse_cons, List.append_assoc]
        rw [happ1, happ2] at rRest
        simpa [doubleBits, bitsLeAux, acc', List.cons_append, List.append_assoc, st0] using
          (RunsWithin.loop_true (f := fun u => !u.d1 || !u.d2) rfl r1 rRest).mono
            (by simp; omega) (by simp) (by simp)
  -- Init + loop
  let s0 : Store mpΓ MPσ :=
    ⟨v, mkMPStk sIn sTmp (doubleBits k1 ++ [true, false] ++ rest1)
      (doubleBits k2 ++ [true, false] ++ rest2) [] [] sOutR sOut⟩
  let s1 : Store mpΓ MPσ :=
    ⟨{ v with cmpAcc := true, d1 := false, d2 := false, b1 := false, b2 := false },
      mkMPStk sIn sTmp (doubleBits k1 ++ [true, false] ++ rest1)
        (doubleBits k2 ++ [true, false] ++ rest2) [] [] sOutR sOut⟩
  have hw0 : storeWorkSpace MPK.kIn MPK.kOut s0 ≤ B := by
    rw [storeWorkSpace_mkMPStk]; simpa using hB
  have r0 : RunsWithin MPK.kIn MPK.kOut body
      (.act (.load (fun u => { u with cmpAcc := true, d1 := false, d2 := false, b1 := false, b2 := false }) .done))
      s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 hw0 (by
      change storeWorkSpace MPK.kIn MPK.kOut s1 ≤ B
      rw [storeWorkSpace_mkMPStk]; simpa using hB)
  have rL := hLoopBoth k1 k2 [] [] true (by simpa using hB)
  have hseq := (r0.seq rL).mono (T' := 2 * max k1.length k2.length + 4) (D' := 0) (S' := B)
    (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  simpa [compareKeysProg, s0] using hseq

/-! ### 5.4 Merge Two Runs (`mergeTwoRunsProg`) -/

private def mpPeekBothAct : Action mpΓ MPσ :=
  .peek .kRun1 (fun v o => { v with d1 := o.isSome })
    (.peek .kRun2 (fun v o => { v with rFlag := v.d1 && o.isSome, d1 := false }) .done)

private def mpResetMerge (v : MPσ) : MPσ :=
  { v with opt := none, sFlag := false, sTag := false, rFlag := false, cmpAcc := false, d1 := false, d2 := false, b1 := false, b2 := false }

private def mpFinishRunAct : Action mpΓ MPσ :=
  .push .kOutRev (fun _ => true) (.load mpResetMerge .done)

private def emitWinnerProg (kWin kLose kKWin kKLose : MPK) : Prog Unit mpΓ MPσ :=
  .seq (.act (.push kLose (fun _ => false) (.push kLose (fun _ => true) .done)))
  (.seq (doublePrependProg kKLose kLose rfl rfl mpSlot)
  (.seq (.act (.push .kOutRev (fun _ => false) .done))
  (.seq (transferMapStackProg kKWin .kTmp _root_.id mpSlot)
  (.seq (doublePushRevProg .kTmp .kOutRev mpSlot)
  (.seq (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done)))
        (copyDoubleBlockProg kWin .kOutRev mpScanLens))))))

private lemma emitWinnerProg_noPush (kWin kLose kKWin kKLose : MPK)
    (hLose : kLose ≠ MPK.kIn) :
    (emitWinnerProg kWin kLose kKWin kKLose).noPush MPK.kIn :=
  ⟨⟨hLose, ⟨hLose, trivial⟩⟩,
  ⟨doublePrependProg_noPush _ _ _ hLose rfl rfl _,
  ⟨⟨by decide, trivial⟩,
  ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
  ⟨doublePushRevProg_noPush _ _ _ (by decide) _,
  ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
   copyDoubleBlockProg_noPush _ _ _ (by decide) _⟩⟩⟩⟩⟩⟩

private lemma emitWinnerProg_noPop (kWin kLose kKWin kKLose : MPK)
    (hWin : kWin ≠ MPK.kOut) (hKWin : kKWin ≠ MPK.kOut) (hKLose : kKLose ≠ MPK.kOut) :
    (emitWinnerProg kWin kLose kKWin kKLose).noPop MPK.kOut :=
  ⟨trivial,
  ⟨doublePrependProg_noPop _ _ _ hKLose rfl rfl _,
  ⟨trivial,
  ⟨transferMapStackProg_noPop _ _ _ hKWin _ _,
  ⟨doublePushRevProg_noPop _ _ _ (by decide) _,
  ⟨trivial,
   copyDoubleBlockProg_noPop _ _ _ hWin _⟩⟩⟩⟩⟩⟩

private def mergeTwoRunsProg : Prog Unit mpΓ MPσ :=
  .seq (.act mpPeekBothAct)
  (.seq (.loop (fun v => v.rFlag)
    (.seq compareKeysProg
    (.seq (.cond (fun v => v.cmpAcc)
            (emitWinnerProg .kRun1 .kRun2 .kK1 .kK2)
            (emitWinnerProg .kRun2 .kRun1 .kK2 .kK1))
          (.act mpPeekBothAct))))
  (.seq (drainRunProg .kRun1)
  (.seq (drainRunProg .kRun2)
        (.act mpFinishRunAct))))

private lemma mergeTwoRunsProg_noPush : mergeTwoRunsProg.noPush MPK.kIn :=
  ⟨trivial, ⟨⟨compareKeysProg_noPush,
    ⟨⟨emitWinnerProg_noPush _ _ _ _ (by decide), emitWinnerProg_noPush _ _ _ _ (by decide)⟩, trivial⟩⟩,
    ⟨drainRunProg_noPush _, ⟨drainRunProg_noPush _, ⟨by decide, trivial⟩⟩⟩⟩⟩

private lemma mergeTwoRunsProg_noPop : mergeTwoRunsProg.noPop MPK.kOut :=
  ⟨trivial, ⟨⟨compareKeysProg_noPop,
    ⟨⟨emitWinnerProg_noPop _ _ _ _ (by decide) (by decide) (by decide),
      emitWinnerProg_noPop _ _ _ _ (by decide) (by decide) (by decide)⟩, trivial⟩⟩,
    ⟨drainRunProg_noPop _ (by decide), ⟨drainRunProg_noPop _ (by decide), trivial⟩⟩⟩⟩

private lemma runBodyEnc_head_isSome_iff (r : List Record) :
    (runBodyEnc r).head?.isSome = !r.isEmpty := by
  cases r with
  | nil => rfl
  | cons x xs =>
    simp only [runBodyEnc, recFlatEnc, List.isEmpty_cons, Bool.not_false]
    cases h : doubleBits (encodingNatBool.encode x.1) <;> simp

private lemma emitWinner1_spec (body : Unit → Prog Unit mpΓ MPσ)
    (v : MPσ) (sIn sOutR : List Bool) (x y : Record) (xs ys : List Record) (B L0 : ℕ)
    (hL : sOutR.length + (runBodyEnc (x :: xs)).length + (runBodyEnc (y :: ys)).length + 2 ≤ L0)
    (hB : 2 * L0 + 4 ≤ B) :
    RunsWithin MPK.kIn MPK.kOut body (emitWinnerProg .kRun1 .kRun2 .kK1 .kK2)
      ⟨v, mkMPStk sIn []
        (doubleBits x.2 ++ [true, false] ++ runBodyEnc xs)
        (doubleBits y.2 ++ [true, false] ++ runBodyEnc ys)
        (encodingNatBool.encode x.1).reverse
        (encodingNatBool.encode y.1).reverse sOutR []⟩
      (4 * (encodingNatBool.encode x.1).length + 2 * (encodingNatBool.encode y.1).length +
        2 * x.2.length + 13) 0 B
      ⟨{ v with opt := none, sFlag := false, sTag := false },
        mkMPStk sIn [] (runBodyEnc xs) (runBodyEnc (y :: ys)) [] []
          ((recFlatEnc x).reverse ++ (false :: sOutR)) []⟩ := by
  set kx := encodingNatBool.encode x.1
  set vx := x.2
  set ky := encodingNatBool.encode y.1
  set vy := y.2
  have hrecX : (recFlatEnc x).length = 2 * kx.length + 2 * vx.length + 4 := recFlatEnc_length x
  have hrecY : (recFlatEnc y).length = 2 * ky.length + 2 * vy.length + 4 := recFlatEnc_length y
  have hbodyX : (runBodyEnc (x :: xs)).length = (recFlatEnc x).length + (runBodyEnc xs).length := by
    simp [runBodyEnc]
  have hbodyY : (runBodyEnc (y :: ys)).length = (recFlatEnc y).length + (runBodyEnc ys).length := by
    simp [runBodyEnc]
  have hcast : (cast (Eq.symm (rfl : mpΓ MPK.kK2 = Bool))) = _root_.id := funext fun _ => rfl
  have hcast2 : (cast (Eq.symm (rfl : mpΓ MPK.kRun2 = Bool))) = _root_.id := funext fun _ => rfl
  let s0 : Store mpΓ MPσ :=
    ⟨v, mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
      (doubleBits vy ++ [true, false] ++ runBodyEnc ys) kx.reverse ky.reverse sOutR []⟩
  let s1 : Store mpΓ MPσ :=
    ⟨v, mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
      (true :: false :: (doubleBits vy ++ [true, false] ++ runBodyEnc ys)) kx.reverse ky.reverse sOutR []⟩
  let s2 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
        (runBodyEnc (y :: ys)) kx.reverse [] sOutR []⟩
  let s3 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
        (runBodyEnc (y :: ys)) kx.reverse [] (false :: sOutR) []⟩
  let s4 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn kx (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
        (runBodyEnc (y :: ys)) [] [] (false :: sOutR) []⟩
  let s5 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
        (runBodyEnc (y :: ys)) [] [] ((doubleBits kx).reverse ++ (false :: sOutR)) []⟩
  let s6 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
        (runBodyEnc (y :: ys)) [] [] (false :: true :: ((doubleBits kx).reverse ++ (false :: sOutR))) []⟩
  let s7 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (runBodyEnc xs) (runBodyEnc (y :: ys)) [] []
        ((recFlatEnc x).reverse ++ (false :: sOutR)) []⟩
  have hw0 : storeWorkSpace MPK.kIn MPK.kOut s0 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have hw1 : storeWorkSpace MPK.kIn MPK.kOut s1 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  -- 1. push [true, false] onto kRun2
  have r1 : RunsWithin MPK.kIn MPK.kOut body
      (.act (.push .kRun2 (fun _ => false) (.push .kRun2 (fun _ => true) .done))) s0 1 0 B s1 := by
    have hrun : (Action.push .kRun2 (fun _ => false) (.push .kRun2 (fun _ => true) .done)).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, mkMPStk, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s0 (by omega) (by rw [hrun]; omega)
  -- 2. doublePrependProg kK2 -> kRun2
  have r2 : RunsWithin MPK.kIn MPK.kOut body (doublePrependProg .kK2 .kRun2 rfl rfl mpSlot)
      s1 (2 * ky.length + 2) 0 B s2 := by
    have hr := doublePrependProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kK2 MPK.kRun2 (by decide) rfl rfl mpSlot s1 ky (by simp [s1, mkMPStk, hcast])
    have hcond : ¬ (MPK.kRun2 = MPK.kIn ∨ MPK.kRun2 = MPK.kOut) := by decide
    simp only [hcond, ↓reduceIte] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkMPStk, Function.update, hcast2, runBodyEnc, recFlatEnc, ky, vy,
      List.append_assoc]
  have hw2 : storeWorkSpace MPK.kIn MPK.kOut s2 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have hw3 : storeWorkSpace MPK.kIn MPK.kOut s3 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  -- 3. push false onto kOutRev
  have r3 : RunsWithin MPK.kIn MPK.kOut body (.act (.push .kOutRev (fun _ => false) .done)) s2 1 0 B s3 := by
    have hrun : (Action.push .kOutRev (fun _ => false) .done).run s2 = s3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s2, mkMPStk, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s2 (by omega) (by rw [hrun]; omega)
  -- 4. transfer kK1 -> kTmp
  have r4 : RunsWithin MPK.kIn MPK.kOut body (transferMapStackProg .kK1 .kTmp _root_.id mpSlot)
      s3 (2 * kx.length + 2) 0 B s4 := by
    have hr := transferMapStackProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kK1 MPK.kTmp (by decide) _root_.id mpSlot s3
    have hcond : (MPK.kK1 ≠ MPK.kIn ∧ MPK.kK1 ≠ MPK.kOut) ∨ MPK.kTmp = MPK.kIn ∨ MPK.kTmp = MPK.kOut :=
      .inl ⟨by decide, by decide⟩
    have hlen : (s3.stk .kK1).length = kx.length := by simp [s3, mkMPStk]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, mkMPStk, Function.update]
  have hw4 : storeWorkSpace MPK.kIn MPK.kOut s4 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  -- 5. doublePushRev kTmp -> kOutRev
  have r5 : RunsWithin MPK.kIn MPK.kOut body (doublePushRevProg .kTmp .kOutRev mpSlot)
      s4 (2 * kx.length + 2) 0 B s5 := by
    have hr := doublePushRevProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kTmp MPK.kOutRev (by decide) mpSlot s4
    have hnd : ¬ (MPK.kOutRev = MPK.kIn ∨ MPK.kOutRev = MPK.kOut) := by decide
    have hlen : (s4.stk .kTmp).length = kx.length := rfl
    simp only [hnd, ↓reduceIte, hlen] at hr
    have hsp5 : storeWorkSpace MPK.kIn MPK.kOut s4 + kx.length ≤ B := by omega
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hsp5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, mkMPStk, Function.update]
  have hw5 : storeWorkSpace MPK.kIn MPK.kOut s5 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have hw6 : storeWorkSpace MPK.kIn MPK.kOut s6 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  -- 6. push true, false onto kOutRev
  have r6 : RunsWithin MPK.kIn MPK.kOut body
      (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done))) s5 1 0 B s6 := by
    have hrun : (Action.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done)).run s5 = s6 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s5, mkMPStk, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s5 (by omega) (by rw [hrun]; omega)
  -- 7. copyDoubleBlock kRun1 -> kOutRev
  have r7 : RunsWithin MPK.kIn MPK.kOut body (copyDoubleBlockProg .kRun1 .kOutRev mpScanLens)
      s6 (2 * vx.length + 4) 0 B s7 := by
    have hr := copyDoubleBlockProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kRun1 MPK.kOutRev (by decide) mpScanLens s6 vx (runBodyEnc xs) (by simp [s6, mkMPStk])
    have hcond : (MPK.kRun1 ≠ MPK.kIn ∧ MPK.kRun1 ≠ MPK.kOut) ∨ MPK.kOutRev = MPK.kIn ∨ MPK.kOutRev = MPK.kOut :=
      .inl ⟨by decide, by decide⟩
    simp only [hcond, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, mkMPStk, Function.update, recFlatEnc, kx, vx, List.append_assoc]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))).mono (by omega) (by simp) (by simp)

private lemma emitWinner2_spec (body : Unit → Prog Unit mpΓ MPσ)
    (v : MPσ) (sIn sOutR : List Bool) (x y : Record) (xs ys : List Record) (B L0 : ℕ)
    (hL : sOutR.length + (runBodyEnc (x :: xs)).length + (runBodyEnc (y :: ys)).length + 2 ≤ L0)
    (hB : 2 * L0 + 4 ≤ B) :
    RunsWithin MPK.kIn MPK.kOut body (emitWinnerProg .kRun2 .kRun1 .kK2 .kK1)
      ⟨v, mkMPStk sIn []
        (doubleBits x.2 ++ [true, false] ++ runBodyEnc xs)
        (doubleBits y.2 ++ [true, false] ++ runBodyEnc ys)
        (encodingNatBool.encode x.1).reverse
        (encodingNatBool.encode y.1).reverse sOutR []⟩
      (4 * (encodingNatBool.encode y.1).length + 2 * (encodingNatBool.encode x.1).length +
        2 * y.2.length + 13) 0 B
      ⟨{ v with opt := none, sFlag := false, sTag := false },
        mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc ys) [] []
          ((recFlatEnc y).reverse ++ (false :: sOutR)) []⟩ := by
  set kx := encodingNatBool.encode x.1
  set vx := x.2
  set ky := encodingNatBool.encode y.1
  set vy := y.2
  have hrecX : (recFlatEnc x).length = 2 * kx.length + 2 * vx.length + 4 := recFlatEnc_length x
  have hrecY : (recFlatEnc y).length = 2 * ky.length + 2 * vy.length + 4 := recFlatEnc_length y
  have hbodyX : (runBodyEnc (x :: xs)).length = (recFlatEnc x).length + (runBodyEnc xs).length := by
    simp [runBodyEnc]
  have hbodyY : (runBodyEnc (y :: ys)).length = (recFlatEnc y).length + (runBodyEnc ys).length := by
    simp [runBodyEnc]
  have hcast : (cast (Eq.symm (rfl : mpΓ MPK.kK1 = Bool))) = _root_.id := funext fun _ => rfl
  have hcast2 : (cast (Eq.symm (rfl : mpΓ MPK.kRun1 = Bool))) = _root_.id := funext fun _ => rfl
  let s0 : Store mpΓ MPσ :=
    ⟨v, mkMPStk sIn [] (doubleBits vx ++ [true, false] ++ runBodyEnc xs)
      (doubleBits vy ++ [true, false] ++ runBodyEnc ys) kx.reverse ky.reverse sOutR []⟩
  let s1 : Store mpΓ MPσ :=
    ⟨v, mkMPStk sIn [] (true :: false :: (doubleBits vx ++ [true, false] ++ runBodyEnc xs))
      (doubleBits vy ++ [true, false] ++ runBodyEnc ys) kx.reverse ky.reverse sOutR []⟩
  let s2 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (runBodyEnc (x :: xs))
        (doubleBits vy ++ [true, false] ++ runBodyEnc ys) [] ky.reverse sOutR []⟩
  let s3 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (runBodyEnc (x :: xs))
        (doubleBits vy ++ [true, false] ++ runBodyEnc ys) [] ky.reverse (false :: sOutR) []⟩
  let s4 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn ky (runBodyEnc (x :: xs))
        (doubleBits vy ++ [true, false] ++ runBodyEnc ys) [] [] (false :: sOutR) []⟩
  let s5 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (runBodyEnc (x :: xs))
        (doubleBits vy ++ [true, false] ++ runBodyEnc ys) [] [] ((doubleBits ky).reverse ++ (false :: sOutR)) []⟩
  let s6 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (runBodyEnc (x :: xs))
        (doubleBits vy ++ [true, false] ++ runBodyEnc ys) [] []
        (false :: true :: ((doubleBits ky).reverse ++ (false :: sOutR))) []⟩
  let s7 : Store mpΓ MPσ :=
    ⟨{ v with opt := none, sFlag := false, sTag := false },
      mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc ys) [] []
        ((recFlatEnc y).reverse ++ (false :: sOutR)) []⟩
  have hw0 : storeWorkSpace MPK.kIn MPK.kOut s0 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have hw1 : storeWorkSpace MPK.kIn MPK.kOut s1 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have r1 : RunsWithin MPK.kIn MPK.kOut body
      (.act (.push .kRun1 (fun _ => false) (.push .kRun1 (fun _ => true) .done))) s0 1 0 B s1 := by
    have hrun : (Action.push .kRun1 (fun _ => false) (.push .kRun1 (fun _ => true) .done)).run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s0, mkMPStk, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s0 (by omega) (by rw [hrun]; omega)
  have r2 : RunsWithin MPK.kIn MPK.kOut body (doublePrependProg .kK1 .kRun1 rfl rfl mpSlot)
      s1 (2 * kx.length + 2) 0 B s2 := by
    have hr := doublePrependProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kK1 MPK.kRun1 (by decide) rfl rfl mpSlot s1 kx (by simp [s1, mkMPStk, hcast])
    have hcond : ¬ (MPK.kRun1 = MPK.kIn ∨ MPK.kRun1 = MPK.kOut) := by decide
    simp only [hcond, ↓reduceIte] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkMPStk, Function.update, hcast2, runBodyEnc, recFlatEnc, kx, vx,
      List.append_assoc]
  have hw2 : storeWorkSpace MPK.kIn MPK.kOut s2 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have hw3 : storeWorkSpace MPK.kIn MPK.kOut s3 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have r3 : RunsWithin MPK.kIn MPK.kOut body (.act (.push .kOutRev (fun _ => false) .done)) s2 1 0 B s3 := by
    have hrun : (Action.push .kOutRev (fun _ => false) .done).run s2 = s3 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s2, mkMPStk, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s2 (by omega) (by rw [hrun]; omega)
  have r4 : RunsWithin MPK.kIn MPK.kOut body (transferMapStackProg .kK2 .kTmp _root_.id mpSlot)
      s3 (2 * ky.length + 2) 0 B s4 := by
    have hr := transferMapStackProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kK2 MPK.kTmp (by decide) _root_.id mpSlot s3
    have hcond : (MPK.kK2 ≠ MPK.kIn ∧ MPK.kK2 ≠ MPK.kOut) ∨ MPK.kTmp = MPK.kIn ∨ MPK.kTmp = MPK.kOut :=
      .inl ⟨by decide, by decide⟩
    have hlen : (s3.stk .kK2).length = ky.length := by simp [s3, mkMPStk]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, mkMPStk, Function.update]
  have hw4 : storeWorkSpace MPK.kIn MPK.kOut s4 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have r5 : RunsWithin MPK.kIn MPK.kOut body (doublePushRevProg .kTmp .kOutRev mpSlot)
      s4 (2 * ky.length + 2) 0 B s5 := by
    have hr := doublePushRevProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kTmp MPK.kOutRev (by decide) mpSlot s4
    have hnd : ¬ (MPK.kOutRev = MPK.kIn ∨ MPK.kOutRev = MPK.kOut) := by decide
    have hlen : (s4.stk .kTmp).length = ky.length := rfl
    simp only [hnd, ↓reduceIte, hlen] at hr
    have hsp5 : storeWorkSpace MPK.kIn MPK.kOut s4 + ky.length ≤ B := by omega
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hsp5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, mkMPStk, Function.update]
  have hw5 : storeWorkSpace MPK.kIn MPK.kOut s5 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have hw6 : storeWorkSpace MPK.kIn MPK.kOut s6 ≤ L0 := by
    rw [storeWorkSpace_mkMPStk]; simp [doubleBits_length]; omega
  have r6 : RunsWithin MPK.kIn MPK.kOut body
      (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done))) s5 1 0 B s6 := by
    have hrun : (Action.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done)).run s5 = s6 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s5, mkMPStk, Function.update]
    rw [← hrun]; exact RunsWithin.act_le _ s5 (by omega) (by rw [hrun]; omega)
  have r7 : RunsWithin MPK.kIn MPK.kOut body (copyDoubleBlockProg .kRun2 .kOutRev mpScanLens)
      s6 (2 * vy.length + 4) 0 B s7 := by
    have hr := copyDoubleBlockProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
      MPK.kRun2 MPK.kOutRev (by decide) mpScanLens s6 vy (runBodyEnc ys) (by simp [s6, mkMPStk])
    have hcond : (MPK.kRun2 ≠ MPK.kIn ∧ MPK.kRun2 ≠ MPK.kOut) ∨ MPK.kOutRev = MPK.kIn ∨ MPK.kOutRev = MPK.kOut :=
      .inl ⟨by decide, by decide⟩
    simp only [hcond, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, mkMPStk, Function.update, recFlatEnc, ky, vy, List.append_assoc]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))).mono (by omega) (by simp) (by simp)

private lemma mergeTwoRunsProg_spec (body : Unit → Prog Unit mpΓ MPσ)
    (v : MPσ) (sIn sOutR : List Bool) (r1 r2 : List Record) (W L0 B : ℕ)
    (hW : ∀ x ∈ r1 ++ r2, (encodingNatBool.encode x.1).length ≤ W)
    (hL : sOutR.length + (runFlatEnc r1).length + (runFlatEnc r2).length ≤ L0)
    (hB : 2 * L0 + 4 ≤ B) :
    RunsWithin MPK.kIn MPK.kOut body mergeTwoRunsProg
      ⟨v, mkMPStk sIn [] (runBodyEnc r1) (runBodyEnc r2) [] [] sOutR []⟩
      (3 * ((runFlatEnc r1).length + (runFlatEnc r2).length) +
        (r1.length + r2.length) * (8 * W + 25) + 12) 0 B
      ⟨mpResetMerge v,
        mkMPStk sIn [] [] [] [] [] ((runFlatEnc (mergeTwo r1 r2)).reverse ++ sOutR) []⟩ := by
  let mergeLoopBody : Prog Unit mpΓ MPσ :=
    .seq compareKeysProg
    (.seq (.cond (fun u => u.cmpAcc)
            (emitWinnerProg .kRun1 .kRun2 .kK1 .kK2)
            (emitWinnerProg .kRun2 .kRun1 .kK2 .kK1))
          (.act mpPeekBothAct))
  have hLoop : ∀ (n : ℕ) (a b : List Record) (acc : List Bool) (vCur : MPσ),
      a.length + b.length = n →
      (∀ z ∈ a ++ b, (encodingNatBool.encode z.1).length ≤ W) →
      acc.length + (runFlatEnc a).length + (runFlatEnc b).length ≤ L0 →
      vCur.rFlag = (!a.isEmpty && !b.isEmpty) →
      vCur.mFlag = v.mFlag → vCur.isDone = v.isDone →
      ∃ (a' b' em : List Record) (vEnd : MPσ),
        mergeTwo a b = em ++ a' ++ b' ∧
        vEnd.mFlag = v.mFlag ∧ vEnd.isDone = v.isDone ∧
        RunsWithin MPK.kIn MPK.kOut body (.loop (fun u => u.rFlag) mergeLoopBody)
          ⟨vCur, mkMPStk sIn [] (runBodyEnc a) (runBodyEnc b) [] [] acc []⟩
          ((runBodyEnc em).length + em.length * (8 * W + 25) + 1) 0 B
          ⟨vEnd, mkMPStk sIn [] (runBodyEnc a') (runBodyEnc b') [] []
            ((runRecordsEnc em).reverse ++ acc) []⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b acc vCur hlen hWab hLab hrFlag hmF hiD
      cases a with
      | nil =>
        have hrf : vCur.rFlag = false := by simpa using hrFlag
        have hflB := runFlatEnc_length b
        have hw0 : storeWorkSpace MPK.kIn MPK.kOut
            ⟨vCur, mkMPStk sIn [] (runBodyEnc []) (runBodyEnc b) [] [] acc []⟩ ≤ B := by
          rw [storeWorkSpace_mkMPStk]; simp only [runBodyEnc, List.length_nil, zero_add, add_zero]; omega
        refine ⟨[], b, [], vCur, by simp [mergeTwo], hmF, hiD, ?_⟩
        simpa [runBodyEnc, runRecordsEnc] using
          (RunsWithin.loop_false (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
            (f := fun u => u.rFlag) (p := mergeLoopBody) hrf).mono le_rfl le_rfl hw0
      | cons x xs =>
        cases b with
        | nil =>
          have hrf : vCur.rFlag = false := by simpa using hrFlag
          have hflA := runFlatEnc_length (x :: xs)
          have hw0 : storeWorkSpace MPK.kIn MPK.kOut
              ⟨vCur, mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc []) [] [] acc []⟩ ≤ B := by
            have hnil : (runBodyEnc []).length = 0 := rfl
            rw [storeWorkSpace_mkMPStk, hnil]; simp only [List.length_nil, zero_add, add_zero]; omega
          refine ⟨x :: xs, [], [], vCur, by simp [mergeTwo], hmF, hiD, ?_⟩
          simpa [runBodyEnc, runRecordsEnc] using
            (RunsWithin.loop_false (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := body)
              (f := fun u => u.rFlag) (p := mergeLoopBody) hrf).mono le_rfl le_rfl hw0
        | cons y ys =>
          have hrf : vCur.rFlag = true := by simpa using hrFlag
          set kx := encodingNatBool.encode x.1
          set ky := encodingNatBool.encode y.1
          have hkx : kx.length ≤ W := hWab x (by simp)
          have hky : ky.length ≤ W := hWab y (by simp)
          have hflA := runFlatEnc_length (x :: xs)
          have hflB := runFlatEnc_length (y :: ys)
          have hLxy : acc.length + (runBodyEnc (x :: xs)).length + (runBodyEnc (y :: ys)).length + 2 ≤ L0 := by
            simp only [List.length_cons] at hflA hflB; omega
          let vCmp : MPσ :=
            { vCur with cmpAcc := bitsLeAux kx ky true, d1 := true, d2 := true, b1 := false, b2 := false }
          have rCmp : RunsWithin MPK.kIn MPK.kOut body compareKeysProg
              ⟨vCur, mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc (y :: ys)) [] [] acc []⟩
              (2 * max kx.length ky.length + 4) 0 B
              ⟨vCmp, mkMPStk sIn [] (doubleBits x.2 ++ [true, false] ++ runBodyEnc xs)
                (doubleBits y.2 ++ [true, false] ++ runBodyEnc ys) kx.reverse ky.reverse acc []⟩ := by
            have hr := compareKeysProg_spec body vCur sIn []
              (doubleBits x.2 ++ [true, false] ++ runBodyEnc xs)
              (doubleBits y.2 ++ [true, false] ++ runBodyEnc ys) acc [] kx ky B (by
                have h1 : (doubleBits kx ++ [true, false] ++ (doubleBits x.2 ++ [true, false] ++ runBodyEnc xs)).length =
                    (runBodyEnc (x :: xs)).length := by
                  simp [runBodyEnc, recFlatEnc, kx, List.append_assoc]
                have h2 : (doubleBits ky ++ [true, false] ++ (doubleBits y.2 ++ [true, false] ++ runBodyEnc ys)).length =
                    (runBodyEnc (y :: ys)).length := by
                  simp [runBodyEnc, recFlatEnc, ky, List.append_assoc]
                rw [h1, h2]; simp; omega)
            simpa [runBodyEnc, recFlatEnc, kx, ky, List.append_assoc] using hr
          have hcmp_eq : vCmp.cmpAcc = decide (x.1 ≤ y.1) := by
            change bitsLeAux (encodingNatBool.encode x.1) (encodingNatBool.encode y.1) true = _
            exact bitsLeAux_encodeNat x.1 y.1
          by_cases hxy : x.1 ≤ y.1
          · have hcmpT : vCmp.cmpAcc = true := by rw [hcmp_eq, decide_eq_true hxy]
            have rEmit := emitWinner1_spec body vCmp sIn acc x y xs ys B L0 hLxy hB
            have rCond := RunsWithin.cond_true (f := fun u => u.cmpAcc)
              (q := emitWinnerProg .kRun2 .kRun1 .kK2 .kK1) hcmpT rEmit
            let vAfterEmit : MPσ := { vCmp with opt := none, sFlag := false, sTag := false }
            let vNext : MPσ := { vAfterEmit with rFlag := !xs.isEmpty && !(y :: ys).isEmpty, d1 := false }
            let accNext : List Bool := (recFlatEnc x).reverse ++ (false :: acc)
            have rPeek : RunsWithin MPK.kIn MPK.kOut body (.act mpPeekBothAct)
                ⟨vAfterEmit, mkMPStk sIn [] (runBodyEnc xs) (runBodyEnc (y :: ys)) [] [] accNext []⟩
                1 0 B
                ⟨vNext, mkMPStk sIn [] (runBodyEnc xs) (runBodyEnc (y :: ys)) [] [] accNext []⟩ := by
              have hrun : mpPeekBothAct.run
                  ⟨vAfterEmit, mkMPStk sIn [] (runBodyEnc xs) (runBodyEnc (y :: ys)) [] [] accNext []⟩ =
                  ⟨vNext, mkMPStk sIn [] (runBodyEnc xs) (runBodyEnc (y :: ys)) [] [] accNext []⟩ := by
                dsimp only [mpPeekBothAct, Action.run, mkMPStk]
                rw [runBodyEnc_head_isSome_iff xs, runBodyEnc_head_isSome_iff (y :: ys)]
              rw [← hrun]
              exact RunsWithin.act_le mpPeekBothAct _ rCond.end_le_space (by rw [hrun]; exact rCond.end_le_space)
            have hLnext : accNext.length + (runFlatEnc xs).length + (runFlatEnc (y :: ys)).length ≤ L0 := by
              have hflXs := runFlatEnc_length xs
              have hbodyX : (runBodyEnc (x :: xs)).length = (recFlatEnc x).length + (runBodyEnc xs).length := by
                simp [runBodyEnc]
              simp only [accNext, List.length_append, List.length_reverse, List.length_cons] at hflA ⊢
              omega
            rcases ih (xs.length + (y :: ys).length) (by simp at hlen ⊢; omega)
                xs (y :: ys) accNext vNext rfl
                (fun z hz => hWab z (by simp at hz ⊢; tauto)) hLnext rfl hmF hiD with
              ⟨a', b', em', vEnd, hmerge', hmE, hiE, rRest⟩
            have happ : (runRecordsEnc em').reverse ++ accNext = (runRecordsEnc (x :: em')).reverse ++ acc := by
              simp [accNext, runRecordsEnc, List.reverse_cons, List.append_assoc]
            rw [happ] at rRest
            refine ⟨a', b', x :: em', vEnd, ?_, hmE, hiE, ?_⟩
            · rw [mergeTwo]; simp [hxy, hmerge']
            · have rAll := RunsWithin.loop_true hrf (rCmp.seq (rCond.seq rPeek)) rRest
              have hrecX := recFlatEnc_length x
              refine rAll.mono ?_ (by simp) (by simp)
              simp only [runBodyEnc, List.length_append, List.length_cons]
              have hmul : (em'.length + 1) * (8 * W + 25) = em'.length * (8 * W + 25) + (8 * W + 25) := by ring
              have hmax : max kx.length ky.length ≤ W := max_le hkx hky
              have hkx' : (encodingNatBool.encode x.1).length ≤ W := hkx
              have hky' : (encodingNatBool.encode y.1).length ≤ W := hky
              omega
          · have hcmpF : vCmp.cmpAcc = false := by rw [hcmp_eq, decide_eq_false hxy]
            have rEmit := emitWinner2_spec body vCmp sIn acc x y xs ys B L0 hLxy hB
            have rCond := RunsWithin.cond_false (f := fun u => u.cmpAcc)
              (p := emitWinnerProg .kRun1 .kRun2 .kK1 .kK2) hcmpF rEmit
            let vAfterEmit : MPσ := { vCmp with opt := none, sFlag := false, sTag := false }
            let vNext : MPσ := { vAfterEmit with rFlag := !(x :: xs).isEmpty && !ys.isEmpty, d1 := false }
            let accNext : List Bool := (recFlatEnc y).reverse ++ (false :: acc)
            have rPeek : RunsWithin MPK.kIn MPK.kOut body (.act mpPeekBothAct)
                ⟨vAfterEmit, mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc ys) [] [] accNext []⟩
                1 0 B
                ⟨vNext, mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc ys) [] [] accNext []⟩ := by
              have hrun : mpPeekBothAct.run
                  ⟨vAfterEmit, mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc ys) [] [] accNext []⟩ =
                  ⟨vNext, mkMPStk sIn [] (runBodyEnc (x :: xs)) (runBodyEnc ys) [] [] accNext []⟩ := by
                dsimp only [mpPeekBothAct, Action.run, mkMPStk]
                rw [runBodyEnc_head_isSome_iff (x :: xs), runBodyEnc_head_isSome_iff ys]
              rw [← hrun]
              exact RunsWithin.act_le mpPeekBothAct _ rCond.end_le_space (by rw [hrun]; exact rCond.end_le_space)
            have hLnext : accNext.length + (runFlatEnc (x :: xs)).length + (runFlatEnc ys).length ≤ L0 := by
              have hflYs := runFlatEnc_length ys
              have hbodyY : (runBodyEnc (y :: ys)).length = (recFlatEnc y).length + (runBodyEnc ys).length := by
                simp [runBodyEnc]
              simp only [accNext, List.length_append, List.length_reverse, List.length_cons] at hflB ⊢
              omega
            rcases ih ((x :: xs).length + ys.length) (by simp at hlen ⊢; omega)
                (x :: xs) ys accNext vNext rfl
                (fun z hz => hWab z (by simp at hz ⊢; tauto)) hLnext rfl hmF hiD with
              ⟨a', b', em', vEnd, hmerge', hmE, hiE, rRest⟩
            have happ : (runRecordsEnc em').reverse ++ accNext = (runRecordsEnc (y :: em')).reverse ++ acc := by
              simp [accNext, runRecordsEnc, List.reverse_cons, List.append_assoc]
            rw [happ] at rRest
            refine ⟨a', b', y :: em', vEnd, ?_, hmE, hiE, ?_⟩
            · rw [mergeTwo]; simp [hxy, hmerge']
            · have rAll := RunsWithin.loop_true hrf (rCmp.seq (rCond.seq rPeek)) rRest
              have hrecY := recFlatEnc_length y
              refine rAll.mono ?_ (by simp) (by simp)
              simp only [runBodyEnc, List.length_append, List.length_cons]
              have hmul : (em'.length + 1) * (8 * W + 25) = em'.length * (8 * W + 25) + (8 * W + 25) := by ring
              have hmax : max kx.length ky.length ≤ W := max_le hkx hky
              have hkx' : (encodingNatBool.encode x.1).length ≤ W := hkx
              have hky' : (encodingNatBool.encode y.1).length ≤ W := hky
              omega
  -- Assemble: peekBoth -> loop -> drain1 -> drain2 -> finishRun
  have hfl1 := runFlatEnc_length r1
  have hfl2 := runFlatEnc_length r2
  let v1 : MPσ := { v with rFlag := !r1.isEmpty && !r2.isEmpty, d1 := false }
  have hwInit : storeWorkSpace MPK.kIn MPK.kOut
      ⟨v, mkMPStk sIn [] (runBodyEnc r1) (runBodyEnc r2) [] [] sOutR []⟩ ≤ B := by
    rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; omega
  have rInit : RunsWithin MPK.kIn MPK.kOut body (.act mpPeekBothAct)
      ⟨v, mkMPStk sIn [] (runBodyEnc r1) (runBodyEnc r2) [] [] sOutR []⟩ 1 0 B
      ⟨v1, mkMPStk sIn [] (runBodyEnc r1) (runBodyEnc r2) [] [] sOutR []⟩ := by
    have hrun : mpPeekBothAct.run ⟨v, mkMPStk sIn [] (runBodyEnc r1) (runBodyEnc r2) [] [] sOutR []⟩ =
        ⟨v1, mkMPStk sIn [] (runBodyEnc r1) (runBodyEnc r2) [] [] sOutR []⟩ := by
      dsimp only [mpPeekBothAct, Action.run, mkMPStk]
      rw [runBodyEnc_head_isSome_iff r1, runBodyEnc_head_isSome_iff r2]
    rw [← hrun]; exact RunsWithin.act_le mpPeekBothAct _ hwInit (by rw [hrun]; exact hwInit)
  rcases hLoop (r1.length + r2.length) r1 r2 sOutR v1 rfl hW hL rfl rfl rfl with
    ⟨a', b', em, vEnd, hmerge, hmE, hiE, rLoop⟩
  -- Permutation length identities for `em ++ a' ++ b' = mergeTwo r1 r2`
  have hperm : (em ++ a' ++ b').Perm (r1 ++ r2) := hmerge ▸ mergeTwo_perm r1 r2
  have hlen_sum : em.length + a'.length + b'.length = r1.length + r2.length := by
    have h := hperm.length_eq; simp at h; omega
  have hbody_sum : (runBodyEnc em).length + (runBodyEnc a').length + (runBodyEnc b').length =
      (runBodyEnc r1).length + (runBodyEnc r2).length := by
    have h := runBodyEnc_length_perm hperm
    simp [runBodyEnc_length] at h ⊢; omega
  have hrec_em := runRecordsEnc_length em
  have hrec_a := runRecordsEnc_length a'
  have hrec_b := runRecordsEnc_length b'
  -- drain1
  let vD1 : MPσ := { vEnd with opt := none, sFlag := false, sTag := false, rFlag := false }
  let acc1 : List Bool := (runRecordsEnc a').reverse ++ ((runRecordsEnc em).reverse ++ sOutR)
  have rD1 : RunsWithin MPK.kIn MPK.kOut body (drainRunProg .kRun1)
      ⟨vEnd, mkMPStk sIn [] (runBodyEnc a') (runBodyEnc b') [] [] ((runRecordsEnc em).reverse ++ sOutR) []⟩
      (3 * (runBodyEnc a').length + 2) 0 B
      ⟨vD1, mkMPStk sIn [] [] (runBodyEnc b') [] [] acc1 []⟩ := by
    have hr := drainRunProg_spec body .kRun1 (by decide) (by decide) (by decide)
      ⟨vEnd, mkMPStk sIn [] (runBodyEnc a') (runBodyEnc b') [] [] ((runRecordsEnc em).reverse ++ sOutR) []⟩
      a' B rfl (by
        rw [storeWorkSpace_mkMPStk]
        simp only [List.length_nil, List.length_append, List.length_reverse, zero_add, add_zero]
        omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [mkMPStk, acc1, Function.update]
  -- drain2
  let vD2 : MPσ := { vD1 with opt := none, sFlag := false, sTag := false, rFlag := false }
  let acc2 : List Bool := (runRecordsEnc (mergeTwo r1 r2)).reverse ++ sOutR
  have hacc2_eq : (runRecordsEnc b').reverse ++ acc1 = acc2 := by
    simp only [acc1, acc2, hmerge, runRecordsEnc_append, List.reverse_append, List.append_assoc]
  have rD2 : RunsWithin MPK.kIn MPK.kOut body (drainRunProg .kRun2)
      ⟨vD1, mkMPStk sIn [] [] (runBodyEnc b') [] [] acc1 []⟩
      (3 * (runBodyEnc b').length + 2) 0 B
      ⟨vD2, mkMPStk sIn [] [] [] [] [] acc2 []⟩ := by
    have hr := drainRunProg_spec body .kRun2 (by decide) (by decide) (by decide)
      ⟨vD1, mkMPStk sIn [] [] (runBodyEnc b') [] [] acc1 []⟩ b' B rfl (by
        rw [storeWorkSpace_mkMPStk]
        simp only [acc1, List.length_nil, List.length_append, List.length_reverse, zero_add, add_zero]
        omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [mkMPStk, Function.update, hacc2_eq]
  -- finishRun (push true onto kOutRev & normalize register)
  have rFin : RunsWithin MPK.kIn MPK.kOut body (.act mpFinishRunAct)
      ⟨vD2, mkMPStk sIn [] [] [] [] [] acc2 []⟩ 1 0 B
      ⟨mpResetMerge v,
        mkMPStk sIn [] [] [] [] [] ((runFlatEnc (mergeTwo r1 r2)).reverse ++ sOutR) []⟩ := by
    have hrun : mpFinishRunAct.run ⟨vD2, mkMPStk sIn [] [] [] [] [] acc2 []⟩ =
        ⟨mpResetMerge v,
          mkMPStk sIn [] [] [] [] [] ((runFlatEnc (mergeTwo r1 r2)).reverse ++ sOutR) []⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
      · dsimp only [mpFinishRunAct, mpResetMerge, Action.run, vD2, vD1]
        cases v; cases vEnd; simp only [MPσ.mk.injEq] at hmE hiE ⊢
        simp [hmE, hiE]
      · funext k; cases k <;> simp [mkMPStk, acc2, runFlatEnc_eq, Function.update]
    rw [← hrun]
    refine RunsWithin.act_le mpFinishRunAct _ rD2.end_le_space ?_
    rw [hrun, storeWorkSpace_mkMPStk]
    have hflM := runFlatEnc_mergeTwo_length r1 r2
    simp only [List.length_nil, List.length_append, List.length_reverse, zero_add, add_zero]
    omega
  have rAll := rInit.seq (rLoop.seq (rD1.seq (rD2.seq rFin)))
  refine rAll.mono ?_ (by simp) (by simp)
  have hmul : em.length * (8 * W + 25) ≤ (r1.length + r2.length) * (8 * W + 25) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### 5.5 Single-Pass `tmMergePairsStep` -/

private def mpPeekInToMFlag : Action mpΓ MPσ :=
  .peek .kIn (fun v o => { v with opt := none, sFlag := false, sTag := false, mFlag := o.isSome }) .done

private def mpPeekInToRFlag : Action mpΓ MPσ :=
  .peek .kIn (fun v o => { v with opt := none, sFlag := false, sTag := false, rFlag := o.isSome }) .done

private def mpMainProg : Prog Unit mpΓ MPσ :=
  .seq (.act mpPeekInToMFlag)
  (.cond (fun v => v.mFlag)
    (.seq (extractRunProg .kRun1)
    (.seq (.act mpPeekInToRFlag)
    (.seq (.cond (fun v => v.rFlag)
            (.seq (.act (.load (fun v => { v with isDone := false }) .done))
            (.seq (extractRunProg .kRun2)
            (.seq mergeTwoRunsProg
            (.seq (.act mpPeekInToMFlag)
                  (.loop (fun v => v.mFlag)
                    (.seq (extractRunProg .kRun1)
                    (.seq (.act mpPeekInToRFlag)
                    (.seq (.cond (fun v => v.rFlag)
                            (.seq (extractRunProg .kRun2) mergeTwoRunsProg)
                            (.seq (drainRunProg .kRun1) (.act mpFinishRunAct)))
                          (.act mpPeekInToMFlag)))))))))
            (.seq (.act (.load (fun v => { v with isDone := true }) .done))
            (.seq (drainRunProg .kRun1)
                  (.act mpFinishRunAct))))
    (.seq (transferMapStackProg .kOutRev .kOut _root_.id mpSlot)
          (.act (.push .kOut (fun v => v.isDone) (.load (fun _ => mpInit) .done)))))))
    (.act (.push .kOut (fun _ => true) (.load (fun _ => mpInit) .done))))

private lemma mpMainProg_noPush : mpMainProg.noPush MPK.kIn :=
  ⟨trivial, ⟨⟨extractRunProg_noPush _ (by decide), ⟨trivial,
    ⟨⟨⟨trivial, ⟨extractRunProg_noPush _ (by decide), ⟨mergeTwoRunsProg_noPush, ⟨trivial,
      ⟨extractRunProg_noPush _ (by decide), ⟨trivial,
        ⟨⟨⟨extractRunProg_noPush _ (by decide), mergeTwoRunsProg_noPush⟩,
          ⟨drainRunProg_noPush _, ⟨by decide, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩,
      ⟨trivial, ⟨drainRunProg_noPush _, ⟨by decide, trivial⟩⟩⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩⟩⟩,
    ⟨by decide, trivial⟩⟩⟩

private lemma mpMainProg_noPop : mpMainProg.noPop MPK.kOut :=
  ⟨trivial, ⟨⟨extractRunProg_noPop _, ⟨trivial,
    ⟨⟨⟨trivial, ⟨extractRunProg_noPop _, ⟨mergeTwoRunsProg_noPop, ⟨trivial,
      ⟨extractRunProg_noPop _, ⟨trivial,
        ⟨⟨⟨extractRunProg_noPop _, mergeTwoRunsProg_noPop⟩,
          ⟨drainRunProg_noPop _ (by decide), trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩,
      ⟨trivial, ⟨drainRunProg_noPop _ (by decide), trivial⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩, trivial⟩⟩

private lemma runsFlatEnc_head_isSome_iff (rs : List (List Record)) :
    (runsFlatEnc rs).head?.isSome = !rs.isEmpty := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    simp only [runsFlatEnc, List.isEmpty_cons, Bool.not_false]
    cases r <;> simp [runFlatEnc]

/-- **Single-Pass Merge-Pairs Machine (`tmMergePairsStep`):**
Computes `mergeSortRunsStep : List (List Record) → List (List Record) ⊕ List (List Record)` in
`O(L + k * (W + 1))` steps and `O(L)` total space! -/
noncomputable def tmMergePairsStep :
    TM2Spec runsFlatEnc (sumBitEnc runsFlatEnc runsFlatEnc) mergeSortRunsStep := by
  refine TM2Spec.of_stackProg (K := MPK) (Γ := mpΓ) (σ := MPσ) (P := Unit)
    runsFlatEnc (sumBitEnc runsFlatEnc runsFlatEnc) mergeSortRunsStep
    .kIn .kOut mpInit (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => mpMainProg) ()
    (fun _ => mpMainProg_noPush) (fun _ => mpMainProg_noPop)
    (fun rs => 30 * (runsFlatEnc rs).length +
      rs.flatten.length * (8 * maxKeyBitsRec rs.flatten + 25) + 20)
    0
    (fun rs => 2 * (runsFlatEnc rs).length + 4)
    (fun rs => ?_)
  set L0 : ℕ := (runsFlatEnc rs).length
  set B : ℕ := 2 * L0 + 4
  set W : ℕ := maxKeyBitsRec rs.flatten
  have hW_all : ∀ x ∈ rs.flatten, (encodingNatBool.encode x.1).length ≤ W :=
    fun x hx => key_len_le_maxKeyBitsRec hx
  -- Helper: remaining-pairs loop invariant on `rem`
  let pairLoopBody : Prog Unit mpΓ MPσ :=
    .seq (extractRunProg .kRun1)
    (.seq (.act mpPeekInToRFlag)
    (.seq (.cond (fun v => v.rFlag)
            (.seq (extractRunProg .kRun2) mergeTwoRunsProg)
            (.seq (drainRunProg .kRun1) (.act mpFinishRunAct)))
          (.act mpPeekInToMFlag)))
  have hPairLoop : ∀ (rem : List (List Record)) (acc : List Bool),
      (∀ x ∈ rem.flatten, (encodingNatBool.encode x.1).length ≤ W) →
      acc.length + (runsFlatEnc rem).length ≤ L0 →
      RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.loop (fun v => v.mFlag) pairLoopBody)
        ⟨{ mpInit with mFlag := !rem.isEmpty }, mkMPStk (runsFlatEnc rem) [] [] [] [] [] acc []⟩
        (25 * (runsFlatEnc rem).length + rem.flatten.length * (8 * W + 25) + 1) 0 B
        ⟨mpInit, mkMPStk [] [] [] [] [] [] ((runsFlatEnc (mergePairs rem)).reverse ++ acc) []⟩ := by
    intro rem
    induction rem using List.twoStepInduction with
    | nil =>
      intro acc _ hacc
      have hw0 : storeWorkSpace MPK.kIn MPK.kOut
          ⟨mpInit, mkMPStk [] [] [] [] [] [] acc []⟩ ≤ B := by
        rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; omega
      simpa [runsFlatEnc, mergePairs, mpInit] using
        (RunsWithin.loop_false (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := fun _ => mpMainProg)
          (f := fun v => v.mFlag) (p := pairLoopBody) rfl).mono le_rfl le_rfl hw0
    | singleton r0 =>
      intro acc _ hacc
      have hfl0 := runFlatEnc_length r0
      let st0 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk (runFlatEnc r0) [] [] [] [] [] acc []⟩
      let st1 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk [] [] (runBodyEnc r0) [] [] [] acc []⟩
      let st2 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk [] [] [] [] [] [] ((runRecordsEnc r0).reverse ++ acc) []⟩
      let st3 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk [] [] [] [] [] [] ((runFlatEnc r0).reverse ++ acc) []⟩
      let st4 : Store mpΓ MPσ := ⟨mpInit, mkMPStk [] [] [] [] [] [] ((runFlatEnc r0).reverse ++ acc) []⟩
      have r1 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (extractRunProg .kRun1)
          st0 (5 * (runFlatEnc r0).length + 4) 0 B st1 := by
        have hr := extractRunProg_spec (fun _ => mpMainProg) .kRun1 (by decide) (by decide) (by decide)
          st0 r0 [] B (by simp [st0, mkMPStk]) rfl rfl (by
            rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; simp [runsFlatEnc] at hacc; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st0, mkMPStk, Function.update]
      have r2 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToRFlag) st1 1 0 B st1 :=
        RunsWithin.act_le mpPeekInToRFlag st1 r1.end_le_space r1.end_le_space
      have rD : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (drainRunProg .kRun1)
          st1 (3 * (runBodyEnc r0).length + 2) 0 B st2 := by
        have hr := drainRunProg_spec (fun _ => mpMainProg) .kRun1 (by decide) (by decide) (by decide)
          st1 r0 B rfl (by
            rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; simp [runsFlatEnc] at hacc; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkMPStk, Function.update]
      have rF : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpFinishRunAct) st2 1 0 B st3 := by
        have hrun : mpFinishRunAct.run st2 = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st2, mkMPStk, runFlatEnc_eq, Function.update]
        rw [← hrun]; refine RunsWithin.act_le mpFinishRunAct st2 rD.end_le_space ?_
        rw [hrun, storeWorkSpace_mkMPStk]; simp only [List.length_nil, List.length_append, List.length_reverse, zero_add, add_zero]
        simp [runsFlatEnc] at hacc; omega
      have rCond := RunsWithin.cond_false (f := fun v => v.rFlag)
        (p := .seq (extractRunProg .kRun2) mergeTwoRunsProg) rfl (rD.seq rF)
      have rP2 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToMFlag) st3 1 0 B st4 :=
        RunsWithin.act_le mpPeekInToMFlag st3 rF.end_le_space rF.end_le_space
      have rExit : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.loop (fun v => v.mFlag) pairLoopBody)
          st4 1 0 B st4 := (RunsWithin.loop_false rfl).mono le_rfl le_rfl rP2.end_le_space
      have rAll := RunsWithin.loop_true (f := fun v => v.mFlag) (p := pairLoopBody) rfl
        (r1.seq (r2.seq (rCond.seq rP2))) rExit
      have rAll' := rAll.mono (T' := 25 * (runsFlatEnc [r0]).length + [r0].flatten.length * (8 * W + 25) + 1)
        (D' := 0) (S' := B) (by simp [runsFlatEnc]; omega) (by simp) (by simp)
      simpa [runsFlatEnc, mergePairs, st0, st4] using rAll'
    | cons_cons ra rb rest ih =>
      intro acc hWrem hacc
      have hfla := runFlatEnc_length ra
      have hflb := runFlatEnc_length rb
      have hlen_rem : (runsFlatEnc (ra :: rb :: rest)).length =
          (runFlatEnc ra).length + (runFlatEnc rb).length + (runsFlatEnc rest).length := by
        simp [runsFlatEnc]; omega
      let st0 : Store mpΓ MPσ :=
        ⟨{ mpInit with mFlag := true }, mkMPStk (runFlatEnc ra ++ runFlatEnc rb ++ runsFlatEnc rest) [] [] [] [] [] acc []⟩
      let st1 : Store mpΓ MPσ :=
        ⟨{ mpInit with mFlag := true }, mkMPStk (runFlatEnc rb ++ runsFlatEnc rest) [] (runBodyEnc ra) [] [] [] acc []⟩
      let st2 : Store mpΓ MPσ :=
        ⟨{ mpInit with mFlag := true, rFlag := true }, mkMPStk (runFlatEnc rb ++ runsFlatEnc rest) [] (runBodyEnc ra) [] [] [] acc []⟩
      let st3 : Store mpΓ MPσ :=
        ⟨{ mpInit with mFlag := true }, mkMPStk (runsFlatEnc rest) [] (runBodyEnc ra) (runBodyEnc rb) [] [] acc []⟩
      let st4 : Store mpΓ MPσ :=
        ⟨{ mpInit with mFlag := true }, mkMPStk (runsFlatEnc rest) [] [] [] [] [] ((runFlatEnc (mergeTwo ra rb)).reverse ++ acc) []⟩
      let st5 : Store mpΓ MPσ :=
        ⟨{ mpInit with mFlag := !rest.isEmpty }, mkMPStk (runsFlatEnc rest) [] [] [] [] [] ((runFlatEnc (mergeTwo ra rb)).reverse ++ acc) []⟩
      have r1 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (extractRunProg .kRun1)
          st0 (5 * (runFlatEnc ra).length + 4) 0 B st1 := by
        have hr := extractRunProg_spec (fun _ => mpMainProg) .kRun1 (by decide) (by decide) (by decide)
          st0 ra (runFlatEnc rb ++ runsFlatEnc rest) B (by simp [st0, mkMPStk, List.append_assoc]) rfl rfl (by
            rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st0, mkMPStk, Function.update]
      have r2 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToRFlag) st1 1 0 B st2 := by
        have hrun : mpPeekInToRFlag.run st1 = st2 := by
          refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
          dsimp only [mpPeekInToRFlag, Action.run, st1, st2, mkMPStk]
          have hne : (runFlatEnc rb ++ runsFlatEnc rest).head?.isSome = true := by
            cases rb <;> simp [runFlatEnc]
          rw [hne]; simp [mpInit]
        rw [← hrun]; exact RunsWithin.act_le mpPeekInToRFlag st1 r1.end_le_space (by rw [hrun]; exact r1.end_le_space)
      have r3 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (extractRunProg .kRun2)
          st2 (5 * (runFlatEnc rb).length + 4) 0 B st3 := by
        have hr := extractRunProg_spec (fun _ => mpMainProg) .kRun2 (by decide) (by decide) (by decide)
          st2 rb (runsFlatEnc rest) B (by simp [st2, mkMPStk]) rfl rfl (by
            rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st2, mkMPStk, Function.update]
      have r4 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) mergeTwoRunsProg
          st3 (3 * ((runFlatEnc ra).length + (runFlatEnc rb).length) +
            (ra.length + rb.length) * (8 * W + 25) + 12) 0 B st4 :=
        mergeTwoRunsProg_spec (fun _ => mpMainProg) { mpInit with mFlag := true } (runsFlatEnc rest) acc ra rb W L0 B
          (fun x hx => hWrem x (by simp at hx ⊢; tauto)) (by omega) le_rfl
      have rCond := RunsWithin.cond_true (f := fun v => v.rFlag)
        (q := .seq (drainRunProg .kRun1) (.act mpFinishRunAct)) rfl (r3.seq r4)
      have r5 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToMFlag) st4 1 0 B st5 := by
        have hrun : mpPeekInToMFlag.run st4 = st5 := by
          refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
          dsimp only [mpPeekInToMFlag, Action.run, st4, st5, mkMPStk]
          simp [mpInit, runsFlatEnc_head_isSome_iff]
        rw [← hrun]; exact RunsWithin.act_le mpPeekInToMFlag st4 r4.end_le_space (by rw [hrun]; exact r4.end_le_space)
      have hflM := runFlatEnc_mergeTwo_length ra rb
      have rRest := ih ((runFlatEnc (mergeTwo ra rb)).reverse ++ acc)
        (fun x hx => hWrem x (by simp [hx])) (by simp; omega)
      have happ : (runsFlatEnc (mergePairs rest)).reverse ++ ((runFlatEnc (mergeTwo ra rb)).reverse ++ acc) =
          (runsFlatEnc (mergePairs (ra :: rb :: rest))).reverse ++ acc := by
        simp [mergePairs, runsFlatEnc, List.append_assoc]
      rw [happ] at rRest
      have rAll := RunsWithin.loop_true (f := fun v => v.mFlag) (p := pairLoopBody) rfl
        (r1.seq (r2.seq (rCond.seq r5))) rRest
      have hflat : (ra :: rb :: rest).flatten.length = ra.length + rb.length + rest.flatten.length := by
        simp; omega
      have hmul : (ra :: rb :: rest).flatten.length * (8 * W + 25) =
          (ra.length + rb.length) * (8 * W + 25) + rest.flatten.length * (8 * W + 25) := by
        rw [hflat, Nat.add_mul]
      have rAll' := rAll.mono
        (T' := 25 * (runsFlatEnc (ra :: rb :: rest)).length + (ra :: rb :: rest).flatten.length * (8 * W + 25) + 1)
        (D' := 0) (S' := B) (by omega) (by simp) (by simp)
      simpa [runsFlatEnc, List.append_assoc, st0] using rAll'
  -- Top-level dispatch on `rs`: `[]`, `[r1]`, or `r1 :: r2 :: rest`
  let s0 : Store mpΓ MPσ :=
    initStore MPK.kIn mpInit ((runsFlatEnc rs).map (Equiv.refl Bool))
  have hs0 : s0 = ⟨mpInit, mkMPStk (runsFlatEnc rs) [] [] [] [] [] [] []⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkMPStk]
  have hsOut : ∀ (l : List Bool),
      ⟨mpInit, mkMPStk [] [] [] [] [] [] [] l⟩ =
        haltStore MPK.kOut mpInit (l.map (Equiv.refl Bool)) := by
    intro l; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkMPStk]
  change RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) mpMainProg s0 _ _ _ _
  rw [hs0]
  cases rs with
  | nil =>
    have hw0 : storeWorkSpace MPK.kIn MPK.kOut ⟨mpInit, mkMPStk [] [] [] [] [] [] [] []⟩ ≤ B := by
      rw [storeWorkSpace_mkMPStk]; simp
    have hw1 : storeWorkSpace MPK.kIn MPK.kOut ⟨mpInit, mkMPStk [] [] [] [] [] [] [] [true]⟩ ≤ B := by
      rw [storeWorkSpace_mkMPStk]; simp
    have rP : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToMFlag)
        ⟨mpInit, mkMPStk [] [] [] [] [] [] [] []⟩ 1 0 B
        ⟨mpInit, mkMPStk [] [] [] [] [] [] [] []⟩ :=
      RunsWithin.act_le mpPeekInToMFlag _ hw0 hw0
    have rF : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
        (.act (.push .kOut (fun _ => true) (.load (fun _ => mpInit) .done)))
        ⟨mpInit, mkMPStk [] [] [] [] [] [] [] []⟩ 1 0 B
        ⟨mpInit, mkMPStk [] [] [] [] [] [] [] [true]⟩ := by
      have hrun : (Action.push .kOut (fun _ => true) (.load (fun _ => mpInit) .done)).run
          ⟨mpInit, mkMPStk [] [] [] [] [] [] [] []⟩ = ⟨mpInit, mkMPStk [] [] [] [] [] [] [] [true]⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkMPStk, Function.update]
      rw [← hrun]; exact RunsWithin.act_le _ _ hw0 (by rw [hrun]; exact hw1)
    rw [← hsOut]
    have rAll := rP.seq (RunsWithin.cond_false (f := fun v => v.mFlag)
      (p := .seq (extractRunProg .kRun1)
        (.seq (.act mpPeekInToRFlag)
        (.seq (.cond (fun v => v.rFlag)
                (.seq (.act (.load (fun v => { v with isDone := false }) .done))
                (.seq (extractRunProg .kRun2)
                (.seq mergeTwoRunsProg
                (.seq (.act mpPeekInToMFlag)
                      (.loop (fun v => v.mFlag) pairLoopBody)))))
                (.seq (.act (.load (fun v => { v with isDone := true }) .done))
                (.seq (drainRunProg .kRun1)
                      (.act mpFinishRunAct))))
        (.seq (transferMapStackProg .kOutRev .kOut _root_.id mpSlot)
              (.act (.push .kOut (fun v => v.isDone) (.load (fun _ => mpInit) .done))))))) rfl rF)
    have rAll' := rAll.mono (T' := 30 * L0 + ([] : List (List Record)).flatten.length * (8 * W + 25) + 20)
      (D' := 0) (S' := B) (by omega) (by simp) (by simp)
    simpa [mpMainProg, runsFlatEnc, mergeSortRunsStep, sumBitEnc] using rAll'
  | cons r1 rest1 =>
    have hne1 : (runsFlatEnc (r1 :: rest1)).head?.isSome = true := by
      rw [runsFlatEnc_head_isSome_iff]; rfl
    let stM : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk (runsFlatEnc (r1 :: rest1)) [] [] [] [] [] [] []⟩
    have rP0 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToMFlag)
        ⟨mpInit, mkMPStk (runsFlatEnc (r1 :: rest1)) [] [] [] [] [] [] []⟩ 1 0 B stM := by
      have hrun : mpPeekInToMFlag.run ⟨mpInit, mkMPStk (runsFlatEnc (r1 :: rest1)) [] [] [] [] [] [] []⟩ = stM := by
        refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
        dsimp only [mpPeekInToMFlag, Action.run, stM, mkMPStk]
        rw [hne1]; simp [mpInit]
      rw [← hrun]; exact RunsWithin.act_le mpPeekInToMFlag _
        (by rw [storeWorkSpace_mkMPStk]; simp)
        (by rw [hrun, storeWorkSpace_mkMPStk]; simp)
    let stEx1 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk (runsFlatEnc rest1) [] (runBodyEnc r1) [] [] [] [] []⟩
    have hfl1 := runFlatEnc_length r1
    have rEx1 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (extractRunProg .kRun1)
        stM (5 * (runFlatEnc r1).length + 4) 0 B stEx1 := by
      have hr := extractRunProg_spec (fun _ => mpMainProg) .kRun1 (by decide) (by decide) (by decide)
        stM r1 (runsFlatEnc rest1) B rfl rfl rfl (by
          rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]
          have : (runFlatEnc r1).length ≤ L0 := by simp [L0, runsFlatEnc]
          omega)
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [stM, mkMPStk, Function.update]
    cases rest1 with
    | nil =>
      -- Single run `[r1]`: isDone = true
      have rP1 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToRFlag) stEx1 1 0 B stEx1 :=
        RunsWithin.act_le mpPeekInToRFlag stEx1 rEx1.end_le_space rEx1.end_le_space
      let stSet : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true, isDone := true }, mkMPStk [] [] (runBodyEnc r1) [] [] [] [] []⟩
      have rSet : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
          (.act (.load (fun v => { v with isDone := true }) .done)) stEx1 1 0 B stSet :=
        RunsWithin.act_le _ stEx1 rEx1.end_le_space rEx1.end_le_space
      let stDr : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true, isDone := true }, mkMPStk [] [] [] [] [] [] (runRecordsEnc r1).reverse []⟩
      have rDr : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (drainRunProg .kRun1)
          stSet (3 * (runBodyEnc r1).length + 2) 0 B stDr := by
        have hr := drainRunProg_spec (fun _ => mpMainProg) .kRun1 (by decide) (by decide) (by decide)
          stSet r1 B rfl (by
            rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]
            have : (runFlatEnc r1).length = L0 := by simp [L0, runsFlatEnc]
            omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stSet, mkMPStk, Function.update]
      let stFin : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true, isDone := true }, mkMPStk [] [] [] [] [] [] (runFlatEnc r1).reverse []⟩
      have rFin : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpFinishRunAct) stDr 1 0 B stFin := by
        have hrun : mpFinishRunAct.run stDr = stFin := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stDr, mkMPStk, runFlatEnc_eq, Function.update]
        rw [← hrun]; refine RunsWithin.act_le mpFinishRunAct stDr rDr.end_le_space ?_
        rw [hrun, storeWorkSpace_mkMPStk]; simp only [List.length_nil, List.length_reverse, zero_add, add_zero]
        have : (runFlatEnc r1).length = L0 := by simp [L0, runsFlatEnc]
        omega
      have rInnerCond := RunsWithin.cond_false (f := fun v => v.rFlag)
        (p := .seq (.act (.load (fun v => { v with isDone := false }) .done))
          (.seq (extractRunProg .kRun2) (.seq mergeTwoRunsProg (.seq (.act mpPeekInToMFlag) (.loop (fun v => v.mFlag) pairLoopBody)))))
        rfl (rSet.seq (rDr.seq rFin))
      let stTr : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true, isDone := true }, mkMPStk [] [] [] [] [] [] [] (runFlatEnc r1)⟩
      have rTr : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
          (transferMapStackProg .kOutRev .kOut _root_.id mpSlot) stFin (2 * (runFlatEnc r1).length + 2) 0 B stTr := by
        have hr := transferMapStackProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := fun _ => mpMainProg)
          MPK.kOutRev MPK.kOut (by decide) _root_.id mpSlot stFin
        have hlen : (stFin.stk .kOutRev).length = (runFlatEnc r1).length := by simp [stFin, mkMPStk]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rFin.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stFin, mkMPStk, Function.update]
      have rTag : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
          (.act (.push .kOut (fun v => v.isDone) (.load (fun _ => mpInit) .done)))
          stTr 1 0 B ⟨mpInit, mkMPStk [] [] [] [] [] [] [] (true :: runFlatEnc r1)⟩ := by
        have hrun : (Action.push .kOut (fun v => v.isDone) (.load (fun _ => mpInit) .done)).run stTr =
            ⟨mpInit, mkMPStk [] [] [] [] [] [] [] (true :: runFlatEnc r1)⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stTr, mkMPStk, Function.update]
        rw [← hrun]; exact RunsWithin.act_le _ stTr rTr.end_le_space (by rw [hrun, storeWorkSpace_mkMPStk]; simp)
      have rAll := rP0.seq (RunsWithin.cond_true (f := fun v => v.mFlag)
        (q := .act (.push .kOut (fun _ => true) (.load (fun _ => mpInit) .done)))
        rfl (rEx1.seq (rP1.seq (rInnerCond.seq (rTr.seq rTag)))))
      rw [← hsOut]
      have hL0 : L0 = (runFlatEnc r1).length := by simp [L0, runsFlatEnc]
      have rAll' := rAll.mono (T' := 30 * L0 + [r1].flatten.length * (8 * W + 25) + 20)
        (D' := 0) (S' := B) (by omega) (by simp) (by simp)
      simpa [mpMainProg, mergeSortRunsStep, sumBitEnc, runsFlatEnc] using rAll'
    | cons r2 rest2 =>
      -- At least 2 runs: `r1 :: r2 :: rest2`
      have hfl2 := runFlatEnc_length r2
      have hL0 : L0 = (runFlatEnc r1).length + (runFlatEnc r2).length + (runsFlatEnc rest2).length := by
        simp [L0, runsFlatEnc]; omega
      let stP1 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true, rFlag := true }, mkMPStk (runsFlatEnc (r2 :: rest2)) [] (runBodyEnc r1) [] [] [] [] []⟩
      have rP1 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToRFlag) stEx1 1 0 B stP1 := by
        have hrun : mpPeekInToRFlag.run stEx1 = stP1 := by
          refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
          dsimp only [mpPeekInToRFlag, Action.run, stEx1, stP1, mkMPStk]
          rw [runsFlatEnc_head_isSome_iff (r2 :: rest2)]; simp [mpInit]
        rw [← hrun]; exact RunsWithin.act_le mpPeekInToRFlag stEx1 rEx1.end_le_space (by rw [hrun]; exact rEx1.end_le_space)
      have rSet : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
          (.act (.load (fun v => { v with isDone := false }) .done)) stP1 1 0 B stP1 :=
        RunsWithin.act_le _ stP1 rP1.end_le_space rP1.end_le_space
      let stEx2 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk (runsFlatEnc rest2) [] (runBodyEnc r1) (runBodyEnc r2) [] [] [] []⟩
      have rEx2 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (extractRunProg .kRun2)
          stP1 (5 * (runFlatEnc r2).length + 4) 0 B stEx2 := by
        have hr := extractRunProg_spec (fun _ => mpMainProg) .kRun2 (by decide) (by decide) (by decide)
          stP1 r2 (runsFlatEnc rest2) B rfl rfl rfl (by
            rw [storeWorkSpace_mkMPStk]; simp only [List.length_nil, zero_add, add_zero]; omega)
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stP1, mkMPStk, Function.update]
      let stM1 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := true }, mkMPStk (runsFlatEnc rest2) [] [] [] [] [] (runFlatEnc (mergeTwo r1 r2)).reverse []⟩
      have rM1 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) mergeTwoRunsProg
          stEx2 (3 * ((runFlatEnc r1).length + (runFlatEnc r2).length) +
            (r1.length + r2.length) * (8 * W + 25) + 12) 0 B stM1 := by
        have hr := mergeTwoRunsProg_spec (fun _ => mpMainProg) { mpInit with mFlag := true }
          (runsFlatEnc rest2) [] r1 r2 W L0 B
          (fun x hx => hW_all x (by simp at hx ⊢; tauto)) (by simp; omega) le_rfl
        simpa [stEx2, stM1, mpResetMerge, mpInit] using hr
      let stP2 : Store mpΓ MPσ := ⟨{ mpInit with mFlag := !rest2.isEmpty }, mkMPStk (runsFlatEnc rest2) [] [] [] [] [] (runFlatEnc (mergeTwo r1 r2)).reverse []⟩
      have rP2 : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg) (.act mpPeekInToMFlag) stM1 1 0 B stP2 := by
        have hrun : mpPeekInToMFlag.run stM1 = stP2 := by
          refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
          dsimp only [mpPeekInToMFlag, Action.run, stM1, stP2, mkMPStk]
          simp [mpInit, runsFlatEnc_head_isSome_iff]
        rw [← hrun]; exact RunsWithin.act_le mpPeekInToMFlag stM1 rM1.end_le_space (by rw [hrun]; exact rM1.end_le_space)
      have hflM := runFlatEnc_mergeTwo_length r1 r2
      have rLoop := hPairLoop rest2 (runFlatEnc (mergeTwo r1 r2)).reverse
        (fun x hx => hW_all x (by simp [hx])) (by simp; omega)
      have happ_all : (runsFlatEnc (mergePairs rest2)).reverse ++ (runFlatEnc (mergeTwo r1 r2)).reverse =
          (runsFlatEnc (mergePairs (r1 :: r2 :: rest2))).reverse := by
        simp [mergePairs, runsFlatEnc]
      rw [happ_all] at rLoop
      have rInnerCond := RunsWithin.cond_true (f := fun v => v.rFlag)
        (q := .seq (.act (.load (fun v => { v with isDone := true }) .done))
          (.seq (drainRunProg .kRun1) (.act mpFinishRunAct)))
        rfl (rSet.seq (rEx2.seq (rM1.seq (rP2.seq rLoop))))
      let stPreTr : Store mpΓ MPσ :=
        ⟨mpInit, mkMPStk [] [] [] [] [] [] (runsFlatEnc (mergePairs (r1 :: r2 :: rest2))).reverse []⟩
      let stTr : Store mpΓ MPσ :=
        ⟨mpInit, mkMPStk [] [] [] [] [] [] [] (runsFlatEnc (mergePairs (r1 :: r2 :: rest2)))⟩
      have rTr : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
          (transferMapStackProg .kOutRev .kOut _root_.id mpSlot)
          stPreTr (2 * (runsFlatEnc (mergePairs (r1 :: r2 :: rest2))).length + 2) 0 B stTr := by
        have hr := transferMapStackProg_spec (k₀ := MPK.kIn) (k₁ := MPK.kOut) (body := fun _ => mpMainProg)
          MPK.kOutRev MPK.kOut (by decide) _root_.id mpSlot stPreTr
        have hlen : (stPreTr.stk .kOutRev).length = (runsFlatEnc (mergePairs (r1 :: r2 :: rest2))).length := by
          simp [stPreTr, mkMPStk]
        simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rLoop.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stPreTr, mkMPStk, Function.update]
      have rTag : RunsWithin MPK.kIn MPK.kOut (fun _ => mpMainProg)
          (.act (.push .kOut (fun v => v.isDone) (.load (fun _ => mpInit) .done)))
          stTr 1 0 B ⟨mpInit, mkMPStk [] [] [] [] [] [] [] (false :: runsFlatEnc (mergePairs (r1 :: r2 :: rest2)))⟩ := by
        have hrun : (Action.push .kOut (fun v => v.isDone) (.load (fun _ => mpInit) .done)).run stTr =
            ⟨mpInit, mkMPStk [] [] [] [] [] [] [] (false :: runsFlatEnc (mergePairs (r1 :: r2 :: rest2)))⟩ := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stTr, mkMPStk, mpInit, Function.update]
        rw [← hrun]; exact RunsWithin.act_le _ stTr rTr.end_le_space (by rw [hrun, storeWorkSpace_mkMPStk]; simp)
      have rAll := rP0.seq (RunsWithin.cond_true (f := fun v => v.mFlag)
        (q := .act (.push .kOut (fun _ => true) (.load (fun _ => mpInit) .done)))
        rfl (rEx1.seq (rP1.seq (rInnerCond.seq (rTr.seq rTag)))))
      rw [← hsOut]
      have hmp_le := runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest2)
      have hflat : (r1 :: r2 :: rest2).flatten.length = r1.length + r2.length + rest2.flatten.length := by
        simp; omega
      have hmul : (r1 :: r2 :: rest2).flatten.length * (8 * W + 25) =
          (r1.length + r2.length) * (8 * W + 25) + rest2.flatten.length * (8 * W + 25) := by
        rw [hflat, Nat.add_mul]
      have rAll' := rAll.mono
        (T' := 30 * L0 + (r1 :: r2 :: rest2).flatten.length * (8 * W + 25) + 20)
        (D' := 0) (S' := B) (by omega) (by simp) (by simp)
      simpa [mpMainProg, mergeSortRunsStep, sumBitEnc] using rAll'

/-! ### 5.6 Iterated Bottom-Up Merge-Sort Loop (`tmMergeSortLoop`) -/

private noncomputable abbrev loopStepTime (rs : List (List Record)) : ℕ :=
  2 * tmMergePairsStep.timeOf rs + 4 * (runsFlatEnc rs).length +
    4 * (match mergeSortRunsStep rs with | .inl x' => (runsFlatEnc x').length | .inr b => (runsFlatEnc b).length) + 12

private noncomputable abbrev loopStepSpace (rs : List (List Record)) : ℕ :=
  max (tmMergePairsStep.spaceOf rs)
    (max (runsFlatEnc rs).length
      (match mergeSortRunsStep rs with | .inl x' => (runsFlatEnc x').length | .inr b => (runsFlatEnc b).length))

private noncomputable def loopTotalT : List (List Record) → ℕ
  | [] => loopStepTime []
  | [r] => loopStepTime [r]
  | r1 :: r2 :: rest => loopStepTime (r1 :: r2 :: rest) + loopTotalT (mergePairs (r1 :: r2 :: rest))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

private noncomputable def loopPeakS : List (List Record) → ℕ
  | [] => loopStepSpace []
  | [r] => loopStepSpace [r]
  | r1 :: r2 :: rest => max (loopStepSpace (r1 :: r2 :: rest)) (loopPeakS (mergePairs (r1 :: r2 :: rest)))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

private lemma loopTrace_mergeSortRuns : ∀ rs : List (List Record),
    LoopTrace mergeSortRunsStep
      (fun x => 2 * tmMergePairsStep.timeOf x + 4 * (runsFlatEnc x).length +
        4 * (match mergeSortRunsStep x with | .inl x' => (runsFlatEnc x').length | .inr b => (runsFlatEnc b).length) + 12)
      (fun x => max (tmMergePairsStep.spaceOf x)
        (max (runsFlatEnc x).length
          (match mergeSortRunsStep x with | .inl x' => (runsFlatEnc x').length | .inr b => (runsFlatEnc b).length)))
      rs (mergeSortRuns rs) (loopTotalT rs) (loopPeakS rs)
  | [] => by
    rw [mergeSortRuns, loopTotalT, loopPeakS]
    exact LoopTrace.done rfl
  | [r] => by
    rw [mergeSortRuns, loopTotalT, loopPeakS]
    exact LoopTrace.done rfl
  | r1 :: r2 :: rest => by
    rw [mergeSortRuns, loopTotalT, loopPeakS]
    exact LoopTrace.more rfl (loopTrace_mergeSortRuns (mergePairs (r1 :: r2 :: rest)))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

/-- **Iterated Merge-Sort Loop Machine (`tmMergeSortLoop`):**
Iterates `tmMergePairsStep` via `TM2Spec.loop` until at most one run remains. -/
noncomputable def tmMergeSortLoop :
    TM2Spec runsFlatEnc runsFlatEnc mergeSortRuns :=
  TM2Spec.loop mergeSortRuns tmMergePairsStep loopTotalT loopPeakS (fun rs => by
    convert loopTrace_mergeSortRuns rs using 1 <;> (funext x; cases mergeSortRunsStep x <;> rfl))

private lemma loopStepTime_le (rs : List (List Record)) :
    loopStepTime rs ≤ 68 * (runsFlatEnc rs).length +
      rs.flatten.length * (16 * maxKeyBitsRec rs.flatten + 50) + 56 := by
  unfold loopStepTime
  have ht : tmMergePairsStep.timeOf rs =
      30 * (runsFlatEnc rs).length + rs.flatten.length * (8 * maxKeyBitsRec rs.flatten + 25) + 22 := rfl
  have hnext : (match mergeSortRunsStep rs with | .inl x' => (runsFlatEnc x').length | .inr b => (runsFlatEnc b).length) ≤
      (runsFlatEnc rs).length := by
    cases rs with
    | nil => simp [mergeSortRunsStep]
    | cons r1 rest1 =>
      cases rest1 with
      | nil => simp [mergeSortRunsStep]
      | cons r2 rest2 => exact runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest2)
  have hmul : 2 * (rs.flatten.length * (8 * maxKeyBitsRec rs.flatten + 25)) =
      rs.flatten.length * (16 * maxKeyBitsRec rs.flatten + 50) := by ring
  omega

private lemma loopStepSpace_le (rs : List (List Record)) :
    loopStepSpace rs ≤ 4 * (runsFlatEnc rs).length + 6 := by
  unfold loopStepSpace
  have hsp : tmMergePairsStep.spaceOf rs =
      (2 * (runsFlatEnc rs).length + 4) + 0 + 1 + (runsFlatEnc rs).length +
        (sumBitEnc runsFlatEnc runsFlatEnc (mergeSortRunsStep rs)).length := rfl
  have hsum_le : (sumBitEnc runsFlatEnc runsFlatEnc (mergeSortRunsStep rs)).length ≤ (runsFlatEnc rs).length + 1 := by
    cases rs with
    | nil => simp [mergeSortRunsStep, sumBitEnc, runsFlatEnc]
    | cons r1 rest1 =>
      cases rest1 with
      | nil => simp [mergeSortRunsStep, sumBitEnc, runsFlatEnc]
      | cons r2 rest2 =>
        have h := runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest2)
        simp only [mergeSortRunsStep, sumBitEnc, List.length_cons]
        omega
  have hnext : (match mergeSortRunsStep rs with | .inl x' => (runsFlatEnc x').length | .inr b => (runsFlatEnc b).length) ≤
      (runsFlatEnc rs).length := by
    cases rs with
    | nil => simp [mergeSortRunsStep]
    | cons r1 rest1 =>
      cases rest1 with
      | nil => simp [mergeSortRunsStep]
      | cons r2 rest2 => exact runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest2)
  omega

private lemma loopTotalT_le : ∀ rs : List (List Record),
    loopTotalT rs ≤ mergeSortPasses rs *
      (68 * (runsFlatEnc rs).length + rs.flatten.length * (16 * maxKeyBitsRec rs.flatten + 50) + 56)
  | [] => by rw [loopTotalT, mergeSortPasses]; simpa using loopStepTime_le []
  | [r] => by rw [loopTotalT, mergeSortPasses]; simpa using loopStepTime_le [r]
  | r1 :: r2 :: rest => by
    rw [loopTotalT, mergeSortPasses]
    have hstep := loopStepTime_le (r1 :: r2 :: rest)
    have ih := loopTotalT_le (mergePairs (r1 :: r2 :: rest))
    have hL := runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest)
    have hP := mergePairs_flatten_perm (r1 :: r2 :: rest)
    have hN : (mergePairs (r1 :: r2 :: rest)).flatten.length = (r1 :: r2 :: rest).flatten.length := hP.length_eq
    have hW : maxKeyBitsRec (mergePairs (r1 :: r2 :: rest)).flatten = maxKeyBitsRec (r1 :: r2 :: rest).flatten :=
      maxKeyBitsRec_perm hP
    rw [hN, hW] at ih
    set C := 68 * (runsFlatEnc (r1 :: r2 :: rest)).length +
      (r1 :: r2 :: rest).flatten.length * (16 * maxKeyBitsRec (r1 :: r2 :: rest).flatten + 50) + 56
    have ih' : loopTotalT (mergePairs (r1 :: r2 :: rest)) ≤
        mergeSortPasses (mergePairs (r1 :: r2 :: rest)) * C :=
      le_trans ih (Nat.mul_le_mul_left _ (by omega))
    have hmul : (1 + mergeSortPasses (mergePairs (r1 :: r2 :: rest))) * C =
        C + mergeSortPasses (mergePairs (r1 :: r2 :: rest)) * C := by ring
    omega
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

private lemma loopPeakS_le : ∀ rs : List (List Record),
    loopPeakS rs ≤ 4 * (runsFlatEnc rs).length + 6
  | [] => by rw [loopPeakS]; exact loopStepSpace_le []
  | [r] => by rw [loopPeakS]; exact loopStepSpace_le [r]
  | r1 :: r2 :: rest => by
    rw [loopPeakS]
    have h1 := loopStepSpace_le (r1 :: r2 :: rest)
    have h2 := loopPeakS_le (mergePairs (r1 :: r2 :: rest))
    have hL := runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest)
    exact max_le h1 (by omega)
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

private lemma runsFlatEnc_mergeSortRuns_length_le : ∀ rs : List (List Record),
    (runsFlatEnc (mergeSortRuns rs)).length ≤ (runsFlatEnc rs).length
  | [] => by simp [mergeSortRuns]
  | [_] => by simp [mergeSortRuns]
  | r1 :: r2 :: rest => by
    rw [mergeSortRuns]
    exact le_trans (runsFlatEnc_mergeSortRuns_length_le (mergePairs (r1 :: r2 :: rest)))
      (runsFlatEnc_mergePairs_length_le (r1 :: r2 :: rest))
termination_by rs => rs.length
decreasing_by rw [mergePairs_length]; simp; omega

theorem tmMergeSortLoop_timeOf_le (rs : List (List Record)) :
    tmMergeSortLoop.timeOf rs ≤
      mergeSortPasses rs *
        (68 * (runsFlatEnc rs).length + rs.flatten.length * (16 * maxKeyBitsRec rs.flatten + 50) + 56) +
      8 * (runsFlatEnc rs).length + 14 := by
  have ht : tmMergeSortLoop.timeOf rs =
      4 * (runsFlatEnc rs).length + loopTotalT rs + 4 * (runsFlatEnc (mergeSortRuns rs)).length + 14 := rfl
  have h1 := loopTotalT_le rs
  have h2 := runsFlatEnc_mergeSortRuns_length_le rs
  omega

theorem tmMergeSortLoop_spaceOf_le (rs : List (List Record)) :
    tmMergeSortLoop.spaceOf rs ≤ 6 * (runsFlatEnc rs).length + 7 := by
  have hsp : tmMergeSortLoop.spaceOf rs =
      max (loopPeakS rs) (max (runsFlatEnc rs).length (runsFlatEnc (mergeSortRuns rs)).length) +
        0 + 1 + (runsFlatEnc rs).length + (runsFlatEnc (mergeSortRuns rs)).length := rfl
  have h1 := loopPeakS_le rs
  have h2 := runsFlatEnc_mergeSortRuns_length_le rs
  omega

/-! ## Section 6: Linear-Pass Encoding Adapters (`tmInitRuns`, `tmExtractSingleRun`, `Nat` Versions) -/

private inductive AdK | kIn | kTmp1 | kTmp2 | kOutRev | kOut deriving DecidableEq

private instance : Fintype AdK where
  elems := {.kIn, .kTmp1, .kTmp2, .kOutRev, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def adΓ : AdK → Type := fun _ => Bool

private structure Adσ where
  opt : Option Bool := none
  sFlag : Bool := false
  sTag : Bool := false
  oFlag : Bool := false
  deriving DecidableEq

private def adσEquiv : Adσ ≃ Option Bool × Bool × Bool × Bool where
  toFun v := (v.opt, v.sFlag, v.sTag, v.oFlag)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv v := by cases v; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

private instance : Fintype Adσ := Fintype.ofEquiv _ adσEquiv.symm

private def adInit : Adσ := {}

private def adScanLens : ScanLens Adσ where
  getOpt v := v.opt
  getFlag v := v.sFlag
  getTag v := v.sTag
  setAll v o f t := { v with opt := o, sFlag := f, sTag := t }
  getOpt_set _ _ _ _ := rfl
  getFlag_set _ _ _ _ := rfl
  getTag_set _ _ _ _ := rfl
  set_set _ _ _ _ _ _ _ := rfl

private def adSlot : Slot Adσ Bool := adScanLens.toSlot

private def mkAdStk (sIn s1 s2 sOutR sOut : List Bool) : ∀ k : AdK, List (adΓ k)
  | .kIn => sIn
  | .kTmp1 => s1
  | .kTmp2 => s2
  | .kOutRev => sOutR
  | .kOut => sOut

private lemma storeWorkSpace_mkAdStk (v : Adσ) (sIn s1 s2 sOutR sOut : List Bool) :
    storeWorkSpace AdK.kIn AdK.kOut
      (⟨v, mkAdStk sIn s1 s2 sOutR sOut⟩ : Store adΓ Adσ) =
      s1.length + s2.length + sOutR.length := by
  have hfilt : (Finset.univ.filter (fun k : AdK => k ≠ AdK.kIn ∧ k ≠ AdK.kOut)) =
      {.kTmp1, .kTmp2, .kOutRev} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [mkAdStk]; omega

private def adPeekInAct : Action adΓ Adσ :=
  .peek .kIn (fun v o => { v with opt := none, sFlag := false, sTag := false, oFlag := o.isSome }) .done

private def adPopRunTagAct : Action adΓ Adσ :=
  .pop .kIn (fun v o => { v with opt := none, sFlag := false, sTag := false, oFlag := (o == some false) }) .done

private lemma listBitEnc_head_isSome_iff {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs).head?.isSome = !xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [listBitEnc, List.isEmpty_cons, Bool.not_false]
    cases h : doubleBits (ea x) <;> simp

/-! ### 6.1 `tmInitRuns : recListEnc → runsFlatEnc` -/

private def initRunsProg : Prog Unit adΓ Adσ :=
  .seq (.act adPeekInAct)
  (.seq (.loop (fun v => v.oFlag)
    (.seq (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 true adScanLens)
    (.seq (transferMapStackProg AdK.kTmp1 AdK.kTmp2 _root_.id adSlot)
    (.seq (.act (.push .kOutRev (fun _ => false) .done))
    (.seq (copyDoubleBlockProg AdK.kTmp2 AdK.kOutRev adScanLens)
    (.seq (doublePushRevProg AdK.kTmp2 AdK.kOutRev adSlot)
    (.seq (.act (.push .kOutRev (fun _ => true)
            (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))))
          (.act adPeekInAct))))))))
    (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot))

/-- Linear-pass adapter converting `recListEnc xs` into singleton runs `runsFlatEnc (initRuns xs)`. -/
noncomputable def tmInitRuns : TM2Spec recListEnc runsFlatEnc initRuns := by
  refine TM2Spec.of_stackProg (K := AdK) (Γ := adΓ) (σ := Adσ) (P := Unit)
    recListEnc runsFlatEnc initRuns .kIn .kOut adInit (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => initRunsProg) ()
    (fun _ => ⟨trivial, ⟨⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨by decide, trivial⟩,
      ⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
      ⟨doublePushRevProg_noPush _ _ _ (by decide) _,
      ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _,
      ⟨doublePushRevProg_noPop _ _ _ (by decide) _, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun xs => 6 * (recListEnc xs).length + 6) 0 (fun xs => 2 * (recListEnc xs).length + 4)
    (fun xs => ?_)
  set L : ℕ := (recListEnc xs).length
  set B : ℕ := 2 * L + 4
  let loopBody : Prog Unit adΓ Adσ :=
    .seq (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 true adScanLens)
    (.seq (transferMapStackProg AdK.kTmp1 AdK.kTmp2 _root_.id adSlot)
    (.seq (.act (.push .kOutRev (fun _ => false) .done))
    (.seq (copyDoubleBlockProg AdK.kTmp2 AdK.kOutRev adScanLens)
    (.seq (doublePushRevProg AdK.kTmp2 AdK.kOutRev adSlot)
    (.seq (.act (.push .kOutRev (fun _ => true)
            (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))))
          (.act adPeekInAct))))))
  have hloop : ∀ (rem : List Record) (acc : List Bool),
      acc.length + (recListEnc rem).length ≤ L →
      RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg) (.loop (fun v => v.oFlag) loopBody)
        ⟨{ adInit with oFlag := !rem.isEmpty }, mkAdStk (recListEnc rem) [] [] acc []⟩
        (4 * (recListEnc rem).length + 1) 0 B
        ⟨adInit, mkAdStk [] [] [] ((runsFlatEnc (initRuns rem)).reverse ++ acc) []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc hacc
      have hw : storeWorkSpace AdK.kIn AdK.kOut ⟨adInit, mkAdStk [] [] [] acc []⟩ ≤ B := by
        rw [storeWorkSpace_mkAdStk]; simp; omega
      simpa [recListEnc, listBitEnc, initRuns, runsFlatEnc, adInit] using
        (RunsWithin.loop_false (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsProg)
          (f := fun v => v.oFlag) (p := loopBody) rfl).mono le_rfl le_rfl hw
    | cons x rest ih =>
      intro acc hacc
      set kx := encodingNatBool.encode x.1
      set vx := x.2
      have hrec : (recEnc x).length = 2 * kx.length + 2 + vx.length := by
        simpa [recEnc, kx, vx] using pairBitEnc_length encodingNatBool.encode _root_.id x
      have hlist : (recListEnc (x :: rest)).length = 2 * (recEnc x).length + 2 + (recListEnc rest).length := by
        simp [recListEnc, listBitEnc, doubleBits_length]; omega
      let st0 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc (x :: rest)) [] [] acc []⟩
      let st1 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc rest) (recEnc x).reverse [] acc []⟩
      let st2 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc rest) [] (recEnc x) acc []⟩
      let st3 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc rest) [] (recEnc x) (false :: acc) []⟩
      let st4 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc rest) [] vx ((doubleBits kx ++ [true, false]).reverse ++ (false :: acc)) []⟩
      let st5 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc rest) [] [] ((doubleBits vx).reverse ++ ((doubleBits kx ++ [true, false]).reverse ++ (false :: acc))) []⟩
      let st6 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recListEnc rest) [] [] ((runFlatEnc [x]).reverse ++ acc) []⟩
      let st7 : Store adΓ Adσ := ⟨{ adInit with oFlag := !rest.isEmpty }, mkAdStk (recListEnc rest) [] [] ((runFlatEnc [x]).reverse ++ acc) []⟩
      have r1 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
          (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 true adScanLens) st0 (2 * (recEnc x).length + 4) 0 B st1 := by
        have hr := decodeDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsProg)
          AdK.kIn AdK.kTmp1 true (by decide) adScanLens st0 (recEnc x) (recListEnc rest) rfl
        have hws0 : storeWorkSpace AdK.kIn AdK.kOut st0 = acc.length := by rw [storeWorkSpace_mkAdStk]; simp
        have hc : ¬ ((AdK.kIn ≠ AdK.kIn ∧ AdK.kIn ≠ AdK.kOut) ∨ AdK.kTmp1 = AdK.kIn ∨ AdK.kTmp1 = AdK.kOut ∨ !true) := by decide
        simp only [hc, ↓reduceIte, hws0] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st0, mkAdStk, Function.update]
      have r2 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
          (transferMapStackProg AdK.kTmp1 AdK.kTmp2 _root_.id adSlot) st1 (2 * (recEnc x).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsProg)
          AdK.kTmp1 AdK.kTmp2 (by decide) _root_.id adSlot st1
        have hc : (AdK.kTmp1 ≠ AdK.kIn ∧ AdK.kTmp1 ≠ AdK.kOut) ∨ AdK.kTmp2 = AdK.kIn ∨ AdK.kTmp2 = AdK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen : (st1.stk .kTmp1).length = (recEnc x).length := by simp [st1, mkAdStk]
        simp only [hc, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkAdStk, Function.update]
      have hw3 : storeWorkSpace AdK.kIn AdK.kOut st3 ≤ B := by
        rw [storeWorkSpace_mkAdStk]; simp; omega
      have r3 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
          (.act (.push .kOutRev (fun _ => false) .done)) st2 1 0 B st3 := by
        have hrun : (Action.push .kOutRev (fun _ => false) .done).run st2 = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st2, mkAdStk, Function.update]
        rw [← hrun]; exact RunsWithin.act_le _ st2 r2.end_le_space (by rw [hrun]; exact hw3)
      have r4 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
          (copyDoubleBlockProg AdK.kTmp2 AdK.kOutRev adScanLens) st3 (2 * kx.length + 4) 0 B st4 := by
        have hr := copyDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsProg)
          AdK.kTmp2 AdK.kOutRev (by decide) adScanLens st3 kx vx rfl
        have hc : (AdK.kTmp2 ≠ AdK.kIn ∧ AdK.kTmp2 ≠ AdK.kOut) ∨ AdK.kOutRev = AdK.kIn ∨ AdK.kOutRev = AdK.kOut :=
          .inl ⟨by decide, by decide⟩
        simp only [hc, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hw3) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st3, mkAdStk, Function.update]
      have r5 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
          (doublePushRevProg AdK.kTmp2 AdK.kOutRev adSlot) st4 (2 * vx.length + 2) 0 B st5 := by
        have hr := doublePushRevProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsProg)
          AdK.kTmp2 AdK.kOutRev (by decide) adSlot st4
        have hnd : ¬ (AdK.kOutRev = AdK.kIn ∨ AdK.kOutRev = AdK.kOut) := by decide
        have hlen : (st4.stk .kTmp2).length = vx.length := rfl
        have hws4 : storeWorkSpace AdK.kIn AdK.kOut st4 = vx.length + (2 * kx.length + 2 + (acc.length + 1)) := by
          rw [storeWorkSpace_mkAdStk]; simp [doubleBits_length]; omega
        simp only [hnd, ↓reduceIte, hlen, hws4] at hr
        have hsp5 : vx.length + (2 * kx.length + 2 + (acc.length + 1)) + vx.length ≤ B := by omega
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hsp5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st4, mkAdStk, Function.update]
      have r6 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
          (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))))
          st5 1 0 B st6 := by
        have hrun : (Action.push .kOutRev (fun _ => true)
            (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))).run st5 = st6 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st5, mkAdStk, Function.update, runFlatEnc, recFlatEnc, kx, vx, List.append_assoc]
        rw [← hrun]; refine RunsWithin.act_le _ st5 r5.end_le_space ?_
        rw [hrun, storeWorkSpace_mkAdStk]
        have hfl : (runFlatEnc [x]).length = 2 * kx.length + 2 * vx.length + 6 := by
          simp [runFlatEnc_length, runBodyEnc_length, recFlatEnc_length, kx, vx]
        simp only [List.length_nil, List.length_append, List.length_reverse, zero_add]; omega
      have r7 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg) (.act adPeekInAct) st6 1 0 B st7 := by
        have hrun : adPeekInAct.run st6 = st7 := by
          refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
          dsimp only [adPeekInAct, Action.run, st6, st7, mkAdStk]
          simp [adInit, recListEnc, listBitEnc_head_isSome_iff]
        rw [← hrun]; exact RunsWithin.act_le adPeekInAct st6 r6.end_le_space (by rw [hrun]; exact r6.end_le_space)
      have hfl : (runFlatEnc [x]).length = 2 * kx.length + 2 * vx.length + 6 := by
        simp [runFlatEnc_length, runBodyEnc_length, recFlatEnc_length, kx, vx]
      have rRest := ih ((runFlatEnc [x]).reverse ++ acc) (by simp; omega)
      have happ : (runsFlatEnc (initRuns rest)).reverse ++ ((runFlatEnc [x]).reverse ++ acc) =
          (runsFlatEnc (initRuns (x :: rest))).reverse ++ acc := by
        simp [initRuns, runsFlatEnc, List.append_assoc]
      rw [happ] at rRest
      have rAll := RunsWithin.loop_true (f := fun v => v.oFlag) (p := loopBody) rfl
        (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))) rRest
      exact rAll.mono (by omega) (by simp) (by simp)
  -- Prologue + loop + epilogue
  let s0 : Store adΓ Adσ := ⟨adInit, mkAdStk (recListEnc xs) [] [] [] []⟩
  let s1 : Store adΓ Adσ := ⟨{ adInit with oFlag := !xs.isEmpty }, mkAdStk (recListEnc xs) [] [] [] []⟩
  let s2 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] (runsFlatEnc (initRuns xs)).reverse []⟩
  let s3 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] [] (runsFlatEnc (initRuns xs))⟩
  have hs0 : initStore AdK.kIn adInit ((recListEnc xs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  have hs3 : s3 = haltStore AdK.kOut adInit ((runsFlatEnc (initRuns xs)).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  have r0 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg) (.act adPeekInAct) s0 1 0 B s1 := by
    have hrun : adPeekInAct.run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
      dsimp only [adPeekInAct, Action.run, s0, s1, mkAdStk]
      simp [adInit, recListEnc, listBitEnc_head_isSome_iff]
    rw [← hrun]; exact RunsWithin.act_le adPeekInAct s0
      (by rw [storeWorkSpace_mkAdStk]; simp) (by rw [hrun, storeWorkSpace_mkAdStk]; simp)
  have rL : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg) (.loop (fun v => v.oFlag) loopBody)
      s1 (4 * L + 1) 0 B s2 := by simpa [s1, s2] using hloop xs [] (by simp [L])
  have rTr : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsProg)
      (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)
      s2 (2 * (runsFlatEnc (initRuns xs)).length + 2) 0 B s3 := by
    have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsProg)
      AdK.kOutRev AdK.kOut (by decide) _root_.id adSlot s2
    have hlen : (s2.stk .kOutRev).length = (runsFlatEnc (initRuns xs)).length := by simp [s2, mkAdStk]
    simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rL.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkAdStk, Function.update]
  rw [hs0, ← hs3]
  have hle := runsFlatEnc_initRuns_length_le xs
  exact (r0.seq (rL.seq rTr)).mono (by omega) (by simp) (by simp)

/-! ### 6.2 `tmExtractSingleRun : runsFlatEnc → recListEnc` -/

private def extractSingleRunProg : Prog Unit adΓ Adσ :=
  .seq (.act adPopRunTagAct)
  (.seq (.loop (fun v => v.oFlag)
    (.seq (copyDoubleBlockProg AdK.kIn AdK.kTmp1 adScanLens)
    (.seq (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 true adScanLens)
    (.seq (transferMapStackProg AdK.kTmp1 AdK.kTmp2 _root_.id adSlot)
    (.seq (doublePushRevProg AdK.kTmp2 AdK.kOutRev adSlot)
    (.seq (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done)))
          (.act adPopRunTagAct)))))))
  (.seq (clearStackProg AdK.kIn adSlot)
        (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)))

/-- Linear-pass adapter converting `runsFlatEnc rs` into `recListEnc (extractHeadRun rs)`. -/
noncomputable def tmExtractSingleRun : TM2Spec runsFlatEnc recListEnc extractHeadRun := by
  refine TM2Spec.of_stackProg (K := AdK) (Γ := adΓ) (σ := Adσ) (P := Unit)
    runsFlatEnc recListEnc extractHeadRun .kIn .kOut adInit (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => extractSingleRunProg) ()
    (fun _ => ⟨trivial, ⟨⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
      ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨doublePushRevProg_noPush _ _ _ (by decide) _,
      ⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPush _ _ _, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _,
      ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨doublePushRevProg_noPop _ _ _ (by decide) _, ⟨trivial, ⟨by decide, trivial⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPop _ _ (by decide) _, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun rs => 12 * (runsFlatEnc rs).length + 8) 0 (fun rs => 3 * (runsFlatEnc rs).length + 4)
    (fun rs => ?_)
  set L : ℕ := (runsFlatEnc rs).length
  set B : ℕ := 3 * L + 4
  let loopBody : Prog Unit adΓ Adσ :=
    .seq (copyDoubleBlockProg AdK.kIn AdK.kTmp1 adScanLens)
    (.seq (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 true adScanLens)
    (.seq (transferMapStackProg AdK.kTmp1 AdK.kTmp2 _root_.id adSlot)
    (.seq (doublePushRevProg AdK.kTmp2 AdK.kOutRev adSlot)
    (.seq (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done)))
          (.act adPopRunTagAct)))))
  have hloop : ∀ (rem : List Record) (tailIn acc : List Bool),
      acc.length + 2 * (runFlatEnc rem).length ≤ 2 * L →
      RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (.loop (fun v => v.oFlag) loopBody)
        ⟨{ adInit with oFlag := !rem.isEmpty }, mkAdStk (runTailIn rem tailIn) [] [] acc []⟩
        (5 * (runFlatEnc rem).length + 1) 0 B
        ⟨adInit, mkAdStk tailIn [] [] ((recListEnc rem).reverse ++ acc) []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro tailIn acc hacc
      have hw : storeWorkSpace AdK.kIn AdK.kOut ⟨adInit, mkAdStk tailIn [] [] acc []⟩ ≤ B := by
        rw [storeWorkSpace_mkAdStk]; simp; omega
      simpa [runTailIn, recListEnc, listBitEnc, adInit] using
        (RunsWithin.loop_false (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
          (f := fun v => v.oFlag) (p := loopBody) rfl).mono (by omega) le_rfl hw
    | cons x xs ih =>
      intro tailIn acc hacc
      set kx := encodingNatBool.encode x.1
      set vx := x.2
      have hrec : (recEnc x).length = 2 * kx.length + 2 + vx.length := by
        simpa [recEnc, kx, vx] using pairBitEnc_length encodingNatBool.encode _root_.id x
      have hfl : (runFlatEnc (x :: xs)).length = 2 * kx.length + 2 * vx.length + 5 + (runFlatEnc xs).length := by
        simp [runFlatEnc, recFlatEnc_length, kx, vx]; omega
      let st0 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recFlatEnc x ++ runFlatEnc xs ++ tailIn) [] [] acc []⟩
      let st1 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (doubleBits vx ++ [true, false] ++ (runFlatEnc xs ++ tailIn)) (doubleBits kx ++ [true, false]).reverse [] acc []⟩
      let st2 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (runFlatEnc xs ++ tailIn) (recEnc x).reverse [] acc []⟩
      let st3 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (runFlatEnc xs ++ tailIn) [] (recEnc x) acc []⟩
      let st4 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (runFlatEnc xs ++ tailIn) [] [] ((doubleBits (recEnc x)).reverse ++ acc) []⟩
      let st5 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (runFlatEnc xs ++ tailIn) [] [] ((doubleBits (recEnc x) ++ [true, false]).reverse ++ acc) []⟩
      let st6 : Store adΓ Adσ := ⟨{ adInit with oFlag := !xs.isEmpty }, mkAdStk (runTailIn xs tailIn) [] [] ((doubleBits (recEnc x) ++ [true, false]).reverse ++ acc) []⟩
      have r1 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
          (copyDoubleBlockProg AdK.kIn AdK.kTmp1 adScanLens) st0 (2 * kx.length + 4) 0 B st1 := by
        have hr := copyDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
          AdK.kIn AdK.kTmp1 (by decide) adScanLens st0 kx (doubleBits vx ++ [true, false] ++ (runFlatEnc xs ++ tailIn))
          (by simp [st0, mkAdStk, recFlatEnc, kx, vx, List.append_assoc])
        have hws0 : storeWorkSpace AdK.kIn AdK.kOut st0 = acc.length := by rw [storeWorkSpace_mkAdStk]; simp
        have hc : ¬ ((AdK.kIn ≠ AdK.kIn ∧ AdK.kIn ≠ AdK.kOut) ∨ AdK.kTmp1 = AdK.kIn ∨ AdK.kTmp1 = AdK.kOut) := by decide
        simp only [hc, ↓reduceIte, hws0] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st0, mkAdStk, Function.update]
      have r2 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
          (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 true adScanLens) st1 (2 * vx.length + 4) 0 B st2 := by
        have hr := decodeDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
          AdK.kIn AdK.kTmp1 true (by decide) adScanLens st1 vx (runFlatEnc xs ++ tailIn) rfl
        have hws1 : storeWorkSpace AdK.kIn AdK.kOut st1 = 2 * kx.length + 2 + acc.length := by
          rw [storeWorkSpace_mkAdStk]; simp [doubleBits_length]
        have hc : ¬ ((AdK.kIn ≠ AdK.kIn ∧ AdK.kIn ≠ AdK.kOut) ∨ AdK.kTmp1 = AdK.kIn ∨ AdK.kTmp1 = AdK.kOut ∨ !true) := by decide
        simp only [hc, ↓reduceIte, hws1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkAdStk, Function.update, recEnc, pairBitEnc, kx, vx, List.append_assoc]
      have r3 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
          (transferMapStackProg AdK.kTmp1 AdK.kTmp2 _root_.id adSlot) st2 (2 * (recEnc x).length + 2) 0 B st3 := by
        have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
          AdK.kTmp1 AdK.kTmp2 (by decide) _root_.id adSlot st2
        have hc : (AdK.kTmp1 ≠ AdK.kIn ∧ AdK.kTmp1 ≠ AdK.kOut) ∨ AdK.kTmp2 = AdK.kIn ∨ AdK.kTmp2 = AdK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen : (st2.stk .kTmp1).length = (recEnc x).length := by simp [st2, mkAdStk]
        simp only [hc, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st2, mkAdStk, Function.update]
      have r4 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
          (doublePushRevProg AdK.kTmp2 AdK.kOutRev adSlot) st3 (2 * (recEnc x).length + 2) 0 B st4 := by
        have hr := doublePushRevProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
          AdK.kTmp2 AdK.kOutRev (by decide) adSlot st3
        have hnd : ¬ (AdK.kOutRev = AdK.kIn ∨ AdK.kOutRev = AdK.kOut) := by decide
        have hlen : (st3.stk .kTmp2).length = (recEnc x).length := rfl
        have hws3 : storeWorkSpace AdK.kIn AdK.kOut st3 = (recEnc x).length + acc.length := by
          rw [storeWorkSpace_mkAdStk]; simp
        simp only [hnd, ↓reduceIte, hlen, hws3] at hr
        have hsp4 : (recEnc x).length + acc.length + (recEnc x).length ≤ B := by omega
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hsp4) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st3, mkAdStk, Function.update]
      have r5 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
          (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done))) st4 1 0 B st5 := by
        have hrun : (Action.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) .done)).run st4 = st5 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st4, mkAdStk, Function.update]
        rw [← hrun]; refine RunsWithin.act_le _ st4 r4.end_le_space ?_
        rw [hrun, storeWorkSpace_mkAdStk]; simp [doubleBits_length]; omega
      have r6 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (.act adPopRunTagAct) st5 1 0 B st6 := by
        have hrun : adPopRunTagAct.run st5 = st6 := by
          dsimp only [adPopRunTagAct, Action.run, st5]
          cases xs with
          | nil =>
            simp only [runFlatEnc, List.cons_append, List.nil_append, mkAdStk, List.head?_cons, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
          | cons y ys =>
            simp only [runFlatEnc, List.cons_append, mkAdStk, List.head?_cons, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
        rw [← hrun]; exact RunsWithin.act_le adPopRunTagAct st5 r5.end_le_space (by rw [hrun]; exact r5.end_le_space)
      have rRest := ih tailIn ((doubleBits (recEnc x) ++ [true, false]).reverse ++ acc)
        (by simp [doubleBits_length]; omega)
      have happ : (recListEnc xs).reverse ++ ((doubleBits (recEnc x) ++ [true, false]).reverse ++ acc) =
          (recListEnc (x :: xs)).reverse ++ acc := by
        simp [recListEnc, listBitEnc, List.append_assoc]
      rw [happ] at rRest
      have rAll := RunsWithin.loop_true (f := fun v => v.oFlag) (p := loopBody) rfl
        (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))) rRest
      simpa [runTailIn, st0] using rAll.mono (by omega) (by simp) (by simp)
  -- Dispatch on `rs`: `[]` vs `r :: rest`
  let s0 : Store adΓ Adσ := ⟨adInit, mkAdStk (runsFlatEnc rs) [] [] [] []⟩
  have hs0 : initStore AdK.kIn adInit ((runsFlatEnc rs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  have hsOut : ∀ (l : List Bool),
      ⟨adInit, mkAdStk [] [] [] [] l⟩ = haltStore AdK.kOut adInit (l.map (Equiv.refl Bool)) := by
    intro l; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  rw [hs0, ← hsOut]
  cases rs with
  | nil =>
    have hw : storeWorkSpace AdK.kIn AdK.kOut ⟨adInit, mkAdStk [] [] [] [] []⟩ ≤ B := by
      rw [storeWorkSpace_mkAdStk]; simp
    have r0 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (.act adPopRunTagAct)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 1 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
      have hrun : adPopRunTagAct.run ⟨adInit, mkAdStk [] [] [] [] []⟩ = ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkAdStk, Function.update]
      exact runsWithin_congr_end (RunsWithin.act_le adPopRunTagAct _ hw (by rw [hrun]; exact hw)) hrun
    have rL : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (.loop (fun v => v.oFlag) loopBody)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 1 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hw
    have rC : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (clearStackProg AdK.kIn adSlot)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 2 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
      have hr := clearStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
        AdK.kIn adSlot ⟨adInit, mkAdStk [] [] [] [] []⟩
      refine runsWithin_congr_end (hr.mono (by simp [mkAdStk]) le_rfl hw) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [mkAdStk, Function.update]
    have rTr : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
        (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 2 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
      have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
        AdK.kOutRev AdK.kOut (by decide) _root_.id adSlot ⟨adInit, mkAdStk [] [] [] [] []⟩
      simp only [or_true, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [mkAdStk]) le_rfl hw) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [mkAdStk, Function.update]
    have rAll := (r0.seq (rL.seq (rC.seq rTr))).mono (T' := 12 * L + 8) (D' := 0) (S' := B)
      (by omega) (by simp) (by simp)
    simpa [extractSingleRunProg, s0, runsFlatEnc, extractHeadRun, recListEnc, listBitEnc] using rAll
  | cons r rest =>
    have hL : (runFlatEnc r).length + (runsFlatEnc rest).length = L := by simp [L, runsFlatEnc]
    let st1 : Store adΓ Adσ := ⟨{ adInit with oFlag := !r.isEmpty }, mkAdStk (runTailIn r (runsFlatEnc rest)) [] [] [] []⟩
    let st2 : Store adΓ Adσ := ⟨adInit, mkAdStk (runsFlatEnc rest) [] [] (recListEnc r).reverse []⟩
    let st3 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] (recListEnc r).reverse []⟩
    let st4 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] [] (recListEnc r)⟩
    have r0 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (.act adPopRunTagAct) s0 1 0 B st1 := by
      have hrun : adPopRunTagAct.run s0 = st1 := by
        dsimp only [adPopRunTagAct, Action.run, s0]
        cases r with
        | nil =>
          simp only [runsFlatEnc, runFlatEnc, List.cons_append, List.nil_append, mkAdStk, List.head?_cons, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
        | cons x xs =>
          simp only [runsFlatEnc, runFlatEnc, List.cons_append, mkAdStk, List.head?_cons, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
      rw [← hrun]; exact RunsWithin.act_le adPopRunTagAct s0
        (by rw [storeWorkSpace_mkAdStk]; simp) (by rw [hrun, storeWorkSpace_mkAdStk]; simp)
    have rL : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (.loop (fun v => v.oFlag) loopBody)
        st1 (5 * (runFlatEnc r).length + 1) 0 B st2 := by
      simpa [st1, st2] using hloop r (runsFlatEnc rest) [] (by simp; omega)
    have rC : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg) (clearStackProg AdK.kIn adSlot)
        st2 (2 * (runsFlatEnc rest).length + 2) 0 B st3 := by
      have hr := clearStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
        AdK.kIn adSlot st2
      have hlen : (st2.stk .kIn).length = (runsFlatEnc rest).length := rfl
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rL.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st2, mkAdStk, Function.update]
    have rTr : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunProg)
        (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)
        st3 (2 * (recListEnc r).length + 2) 0 B st4 := by
      have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunProg)
        AdK.kOutRev AdK.kOut (by decide) _root_.id adSlot st3
      have hlen : (st3.stk .kOutRev).length = (recListEnc r).length := by simp [st3, mkAdStk]
      simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rC.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st3, mkAdStk, Function.update]
    have hrec_le := recListEnc_extract_le_runsFlatEnc (r :: rest)
    simp only [extractHeadRun, List.headD_cons] at hrec_le ⊢
    exact (r0.seq (rL.seq (rC.seq rTr))).mono (by omega) (by simp) (by simp)

/-! ### 6.3 `tmInitRunsNat : natListEnc → runsFlatEnc` -/

private def initRunsNatProg : Prog Unit adΓ Adσ :=
  .seq (.act adPeekInAct)
  (.seq (.loop (fun v => v.oFlag)
    (.seq (.act (.push .kOutRev (fun _ => false) .done))
    (.seq (copyDoubleBlockProg AdK.kIn AdK.kOutRev adScanLens)
    (.seq (.act (.push .kOutRev (fun _ => true)
            (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))))
          (.act adPeekInAct)))))
    (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot))

/-- Linear-pass adapter converting `natListEnc xs` into singleton runs
`runsFlatEnc (initRuns (xs.map (fun n => (n, []))))`. -/
noncomputable def tmInitRunsNat :
    TM2Spec natListEnc runsFlatEnc (fun xs => initRuns (xs.map (fun n => (n, [])))) := by
  refine TM2Spec.of_stackProg (K := AdK) (Γ := adΓ) (σ := Adσ) (P := Unit)
    natListEnc runsFlatEnc (fun xs => initRuns (xs.map (fun n => (n, []))))
    .kIn .kOut adInit (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => initRunsNatProg) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩,
      ⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
      ⟨⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩, trivial⟩⟩⟩,
      transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨trivial, ⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _, ⟨trivial, trivial⟩⟩⟩,
      transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩)
    (fun xs => 10 * (natListEnc xs).length + 6) 0 (fun xs => 3 * (natListEnc xs).length + 4)
    (fun xs => ?_)
  set L : ℕ := (natListEnc xs).length
  set B : ℕ := 3 * L + 4
  let loopBody : Prog Unit adΓ Adσ :=
    .seq (.act (.push .kOutRev (fun _ => false) .done))
    (.seq (copyDoubleBlockProg AdK.kIn AdK.kOutRev adScanLens)
    (.seq (.act (.push .kOutRev (fun _ => true)
            (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))))
          (.act adPeekInAct)))
  have hloop : ∀ (rem : List ℕ) (acc : List Bool),
      acc.length + 3 * (natListEnc rem).length ≤ 3 * L →
      RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg) (.loop (fun v => v.oFlag) loopBody)
        ⟨{ adInit with oFlag := !rem.isEmpty }, mkAdStk (natListEnc rem) [] [] acc []⟩
        (4 * (natListEnc rem).length + 1) 0 B
        ⟨adInit, mkAdStk [] [] [] ((runsFlatEnc (initRuns (rem.map (fun n => (n, []))))).reverse ++ acc) []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc hacc
      have hw : storeWorkSpace AdK.kIn AdK.kOut ⟨adInit, mkAdStk [] [] [] acc []⟩ ≤ B := by
        rw [storeWorkSpace_mkAdStk]; simp; omega
      simpa [natListEnc, listBitEnc, initRuns, runsFlatEnc, adInit] using
        (RunsWithin.loop_false (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsNatProg)
          (f := fun v => v.oFlag) (p := loopBody) rfl).mono le_rfl le_rfl hw
    | cons n rest ih =>
      intro acc hacc
      set kn := encodingNatBool.encode n
      have hlist : (natListEnc (n :: rest)).length = 2 * kn.length + 2 + (natListEnc rest).length := by
        simp [natListEnc, listBitEnc, doubleBits_length, kn]; omega
      let st0 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (natListEnc (n :: rest)) [] [] acc []⟩
      let st1 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (natListEnc (n :: rest)) [] [] (false :: acc) []⟩
      let st2 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (natListEnc rest) [] [] ((doubleBits kn ++ [true, false]).reverse ++ (false :: acc)) []⟩
      let st3 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (natListEnc rest) [] [] ((runFlatEnc [(n, [])]).reverse ++ acc) []⟩
      let st4 : Store adΓ Adσ := ⟨{ adInit with oFlag := !rest.isEmpty }, mkAdStk (natListEnc rest) [] [] ((runFlatEnc [(n, [])]).reverse ++ acc) []⟩
      have hw0 : storeWorkSpace AdK.kIn AdK.kOut st0 ≤ B := by rw [storeWorkSpace_mkAdStk]; simp; omega
      have hw1 : storeWorkSpace AdK.kIn AdK.kOut st1 ≤ B := by rw [storeWorkSpace_mkAdStk]; simp; omega
      have r1 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg)
          (.act (.push .kOutRev (fun _ => false) .done)) st0 1 0 B st1 := by
        have hrun : (Action.push .kOutRev (fun _ => false) .done).run st0 = st1 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st0, mkAdStk, Function.update]
        rw [← hrun]; exact RunsWithin.act_le _ st0 hw0 (by rw [hrun]; exact hw1)
      have r2 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg)
          (copyDoubleBlockProg AdK.kIn AdK.kOutRev adScanLens) st1 (2 * kn.length + 4) 0 B st2 := by
        have hr := copyDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsNatProg)
          AdK.kIn AdK.kOutRev (by decide) adScanLens st1 kn (natListEnc rest) rfl
        have hws1 : storeWorkSpace AdK.kIn AdK.kOut st1 = acc.length + 1 := by rw [storeWorkSpace_mkAdStk]; simp
        have hc : ¬ ((AdK.kIn ≠ AdK.kIn ∧ AdK.kIn ≠ AdK.kOut) ∨ AdK.kOutRev = AdK.kIn ∨ AdK.kOutRev = AdK.kOut) := by decide
        simp only [hc, ↓reduceIte, hws1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkAdStk, Function.update]
      have r3 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg)
          (.act (.push .kOutRev (fun _ => true) (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))))
          st2 1 0 B st3 := by
        have hrun : (Action.push .kOutRev (fun _ => true)
            (.push .kOutRev (fun _ => false) (.push .kOutRev (fun _ => true) .done))).run st2 = st3 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [st2, mkAdStk, Function.update, runFlatEnc, recFlatEnc, doubleBits, kn, List.append_assoc]
        rw [← hrun]; refine RunsWithin.act_le _ st2 r2.end_le_space ?_
        rw [hrun, storeWorkSpace_mkAdStk]
        have hfl : (runFlatEnc [(n, [])]).length = 2 * kn.length + 6 := by
          simp [runFlatEnc_length, runBodyEnc_length, recFlatEnc_length, kn]
        simp only [List.length_nil, List.length_append, List.length_reverse, zero_add]; omega
      have r4 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg) (.act adPeekInAct) st3 1 0 B st4 := by
        have hrun : adPeekInAct.run st3 = st4 := by
          refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
          dsimp only [adPeekInAct, Action.run, st3, st4, mkAdStk]
          simp [adInit, natListEnc, listBitEnc_head_isSome_iff]
        rw [← hrun]; exact RunsWithin.act_le adPeekInAct st3 r3.end_le_space (by rw [hrun]; exact r3.end_le_space)
      have hfl : (runFlatEnc [(n, [])]).length = 2 * kn.length + 6 := by
        simp [runFlatEnc_length, runBodyEnc_length, recFlatEnc_length, kn]
      have rRest := ih ((runFlatEnc [(n, [])]).reverse ++ acc) (by simp; omega)
      have happ : (runsFlatEnc (initRuns (rest.map (fun m => (m, []))))).reverse ++ ((runFlatEnc [(n, [])]).reverse ++ acc) =
          (runsFlatEnc (initRuns ((n :: rest).map (fun m => (m, []))))).reverse ++ acc := by
        simp [initRuns, runsFlatEnc, List.append_assoc]
      rw [happ] at rRest
      have rAll := RunsWithin.loop_true (f := fun v => v.oFlag) (p := loopBody) rfl
        (r1.seq (r2.seq (r3.seq r4))) rRest
      exact rAll.mono (by omega) (by simp) (by simp)
  let s0 : Store adΓ Adσ := ⟨adInit, mkAdStk (natListEnc xs) [] [] [] []⟩
  let s1 : Store adΓ Adσ := ⟨{ adInit with oFlag := !xs.isEmpty }, mkAdStk (natListEnc xs) [] [] [] []⟩
  let s2 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] (runsFlatEnc (initRuns (xs.map (fun n => (n, []))))).reverse []⟩
  let s3 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] [] (runsFlatEnc (initRuns (xs.map (fun n => (n, [])))))⟩
  have hs0 : initStore AdK.kIn adInit ((natListEnc xs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  have hs3 : s3 = haltStore AdK.kOut adInit ((runsFlatEnc (initRuns (xs.map (fun n => (n, []))))).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  have r0 : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg) (.act adPeekInAct) s0 1 0 B s1 := by
    have hrun : adPeekInAct.run s0 = s1 := by
      refine (Store.mk.injEq ..).mpr ⟨?_, rfl⟩
      dsimp only [adPeekInAct, Action.run, s0, s1, mkAdStk]
      simp [adInit, natListEnc, listBitEnc_head_isSome_iff]
    rw [← hrun]; exact RunsWithin.act_le adPeekInAct s0
      (by rw [storeWorkSpace_mkAdStk]; simp) (by rw [hrun, storeWorkSpace_mkAdStk]; simp)
  have rL : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg) (.loop (fun v => v.oFlag) loopBody)
      s1 (4 * L + 1) 0 B s2 := by simpa [s1, s2] using hloop xs [] (by simp [L])
  have rTr : RunsWithin AdK.kIn AdK.kOut (fun _ => initRunsNatProg)
      (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)
      s2 (2 * (runsFlatEnc (initRuns (xs.map (fun n => (n, []))))).length + 2) 0 B s3 := by
    have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => initRunsNatProg)
      AdK.kOutRev AdK.kOut (by decide) _root_.id adSlot s2
    have hlen : (s2.stk .kOutRev).length = (runsFlatEnc (initRuns (xs.map (fun n => (n, []))))).length := by
      simp [s2, mkAdStk]
    simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rL.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkAdStk, Function.update]
  rw [hs0, ← hs3]
  have hle := runsFlatEnc_initRunsNat_length_le xs
  exact (r0.seq (rL.seq rTr)).mono (by omega) (by simp) (by simp)

/-! ### 6.4 `tmExtractSingleRunNat : runsFlatEnc → natListEnc` -/

private def extractSingleRunNatProg : Prog Unit adΓ Adσ :=
  .seq (.act adPopRunTagAct)
  (.seq (.loop (fun v => v.oFlag)
    (.seq (copyDoubleBlockProg AdK.kIn AdK.kOutRev adScanLens)
    (.seq (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 false adScanLens)
          (.act adPopRunTagAct))))
  (.seq (clearStackProg AdK.kIn adSlot)
        (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)))

lemma natListEnc_extract_le_runsFlatEnc (rs : List (List Record)) :
    (natListEnc ((extractHeadRun rs).map Prod.fst)).length ≤ (runsFlatEnc rs).length := by
  cases rs with
  | nil => simp [extractHeadRun, natListEnc, listBitEnc]
  | cons r rest =>
    simp only [extractHeadRun, List.headD_cons, runsFlatEnc, List.length_append]
    have hr : (natListEnc (r.map Prod.fst)).length ≤ (runFlatEnc r).length := by
      induction r with
      | nil => simp [natListEnc, listBitEnc, runFlatEnc]
      | cons x xs ih =>
        have h1 : (natListEnc ((x :: xs).map Prod.fst)).length =
            2 * (encodingNatBool.encode x.1).length + 2 + (natListEnc (xs.map Prod.fst)).length := by
          simp [natListEnc, listBitEnc, doubleBits_length]; omega
        have h2 : (runFlatEnc (x :: xs)).length =
            2 * (encodingNatBool.encode x.1).length + 2 * x.2.length + 5 + (runFlatEnc xs).length := by
          simp [runFlatEnc, recFlatEnc_length]; omega
        omega
    omega

/-- Linear-pass adapter converting `runsFlatEnc rs` into `natListEnc ((extractHeadRun rs).map Prod.fst)`. -/
noncomputable def tmExtractSingleRunNat :
    TM2Spec runsFlatEnc natListEnc (fun rs => (extractHeadRun rs).map Prod.fst) := by
  refine TM2Spec.of_stackProg (K := AdK) (Γ := adΓ) (σ := Adσ) (P := Unit)
    runsFlatEnc natListEnc (fun rs => (extractHeadRun rs).map Prod.fst)
    .kIn .kOut adInit (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => extractSingleRunNatProg) ()
    (fun _ => ⟨trivial, ⟨⟨copyDoubleBlockProg_noPush _ _ _ (by decide) _,
      ⟨decodeDoubleBlockProg_noPush _ _ _ _ (by decide) _, trivial⟩⟩,
      ⟨clearStackProg_noPush _ _ _, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ => ⟨⟨by decide, trivial⟩, ⟨⟨copyDoubleBlockProg_noPop _ _ _ (by decide) _,
      ⟨decodeDoubleBlockProg_noPop _ _ _ _ (by decide) _, ⟨by decide, trivial⟩⟩⟩,
      ⟨clearStackProg_noPop _ _ (by decide) _, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun rs => 6 * (runsFlatEnc rs).length + 8) 0 (fun rs => (runsFlatEnc rs).length + 2)
    (fun rs => ?_)
  set L : ℕ := (runsFlatEnc rs).length
  set B : ℕ := L + 2
  let loopBody : Prog Unit adΓ Adσ :=
    .seq (copyDoubleBlockProg AdK.kIn AdK.kOutRev adScanLens)
    (.seq (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 false adScanLens)
          (.act adPopRunTagAct))
  have hloop : ∀ (rem : List Record) (tailIn acc : List Bool),
      acc.length + (runFlatEnc rem).length ≤ L →
      RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (.loop (fun v => v.oFlag) loopBody)
        ⟨{ adInit with oFlag := !rem.isEmpty }, mkAdStk (runTailIn rem tailIn) [] [] acc []⟩
        (2 * (runFlatEnc rem).length + 1) 0 B
        ⟨adInit, mkAdStk tailIn [] [] ((natListEnc (rem.map Prod.fst)).reverse ++ acc) []⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro tailIn acc hacc
      have hw : storeWorkSpace AdK.kIn AdK.kOut ⟨adInit, mkAdStk tailIn [] [] acc []⟩ ≤ B := by
        rw [storeWorkSpace_mkAdStk]; simp; omega
      simpa [runTailIn, natListEnc, listBitEnc, adInit] using
        (RunsWithin.loop_false (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
          (f := fun v => v.oFlag) (p := loopBody) rfl).mono (by omega) le_rfl hw
    | cons x xs ih =>
      intro tailIn acc hacc
      set kx := encodingNatBool.encode x.1
      set vx := x.2
      have hfl : (runFlatEnc (x :: xs)).length = 2 * kx.length + 2 * vx.length + 5 + (runFlatEnc xs).length := by
        simp [runFlatEnc, recFlatEnc_length, kx, vx]; omega
      let st0 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (recFlatEnc x ++ runFlatEnc xs ++ tailIn) [] [] acc []⟩
      let st1 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (doubleBits vx ++ [true, false] ++ (runFlatEnc xs ++ tailIn)) [] [] ((doubleBits kx ++ [true, false]).reverse ++ acc) []⟩
      let st2 : Store adΓ Adσ := ⟨{ adInit with oFlag := true }, mkAdStk (runFlatEnc xs ++ tailIn) [] [] ((doubleBits kx ++ [true, false]).reverse ++ acc) []⟩
      let st3 : Store adΓ Adσ := ⟨{ adInit with oFlag := !xs.isEmpty }, mkAdStk (runTailIn xs tailIn) [] [] ((doubleBits kx ++ [true, false]).reverse ++ acc) []⟩
      have r1 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg)
          (copyDoubleBlockProg AdK.kIn AdK.kOutRev adScanLens) st0 (2 * kx.length + 4) 0 B st1 := by
        have hr := copyDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
          AdK.kIn AdK.kOutRev (by decide) adScanLens st0 kx (doubleBits vx ++ [true, false] ++ (runFlatEnc xs ++ tailIn))
          (by simp [st0, mkAdStk, recFlatEnc, kx, vx, List.append_assoc])
        have hws0 : storeWorkSpace AdK.kIn AdK.kOut st0 = acc.length := by rw [storeWorkSpace_mkAdStk]; simp
        have hc : ¬ ((AdK.kIn ≠ AdK.kIn ∧ AdK.kIn ≠ AdK.kOut) ∨ AdK.kOutRev = AdK.kIn ∨ AdK.kOutRev = AdK.kOut) := by decide
        simp only [hc, ↓reduceIte, hws0] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st0, mkAdStk, Function.update]
      have r2 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg)
          (decodeDoubleBlockProg AdK.kIn AdK.kTmp1 false adScanLens) st1 (2 * vx.length + 4) 0 B st2 := by
        have hr := decodeDoubleBlockProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
          AdK.kIn AdK.kTmp1 false (by decide) adScanLens st1 vx (runFlatEnc xs ++ tailIn) rfl
        simp only [Bool.not_false, or_true, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl r1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkAdStk, Function.update]
      have r3 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (.act adPopRunTagAct) st2 1 0 B st3 := by
        have hrun : adPopRunTagAct.run st2 = st3 := by
          dsimp only [adPopRunTagAct, Action.run, st2]
          cases xs with
          | nil =>
            simp only [runFlatEnc, List.cons_append, List.nil_append, mkAdStk, List.head?_cons, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
          | cons y ys =>
            simp only [runFlatEnc, List.cons_append, mkAdStk, List.head?_cons, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
        rw [← hrun]; exact RunsWithin.act_le adPopRunTagAct st2 r2.end_le_space (by rw [hrun]; exact r2.end_le_space)
      have rRest := ih tailIn ((doubleBits kx ++ [true, false]).reverse ++ acc)
        (by simp [doubleBits_length]; omega)
      have happ : (natListEnc (xs.map Prod.fst)).reverse ++ ((doubleBits kx ++ [true, false]).reverse ++ acc) =
          (natListEnc ((x :: xs).map Prod.fst)).reverse ++ acc := by
        simp [natListEnc, listBitEnc, kx, List.append_assoc]
      rw [happ] at rRest
      have rAll := RunsWithin.loop_true (f := fun v => v.oFlag) (p := loopBody) rfl
        (r1.seq (r2.seq r3)) rRest
      simpa [runTailIn, st0] using rAll.mono (by omega) (by simp) (by simp)
  let s0 : Store adΓ Adσ := ⟨adInit, mkAdStk (runsFlatEnc rs) [] [] [] []⟩
  have hs0 : initStore AdK.kIn adInit ((runsFlatEnc rs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  have hsOut : ∀ (l : List Bool),
      ⟨adInit, mkAdStk [] [] [] [] l⟩ = haltStore AdK.kOut adInit (l.map (Equiv.refl Bool)) := by
    intro l; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkAdStk]
  rw [hs0, ← hsOut]
  cases rs with
  | nil =>
    have hw : storeWorkSpace AdK.kIn AdK.kOut ⟨adInit, mkAdStk [] [] [] [] []⟩ ≤ B := by
      rw [storeWorkSpace_mkAdStk]; simp
    have r0 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (.act adPopRunTagAct)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 1 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
      have hrun : adPopRunTagAct.run ⟨adInit, mkAdStk [] [] [] [] []⟩ = ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkAdStk, Function.update]
      exact runsWithin_congr_end (RunsWithin.act_le adPopRunTagAct _ hw (by rw [hrun]; exact hw)) hrun
    have rL : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (.loop (fun v => v.oFlag) loopBody)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 1 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hw
    have rC : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (clearStackProg AdK.kIn adSlot)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 2 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
      have hr := clearStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
        AdK.kIn adSlot ⟨adInit, mkAdStk [] [] [] [] []⟩
      refine runsWithin_congr_end (hr.mono (by simp [mkAdStk]) le_rfl hw) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [mkAdStk, Function.update]
    have rTr : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg)
        (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)
        ⟨adInit, mkAdStk [] [] [] [] []⟩ 2 0 B ⟨adInit, mkAdStk [] [] [] [] []⟩ := by
      have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
        AdK.kOutRev AdK.kOut (by decide) _root_.id adSlot ⟨adInit, mkAdStk [] [] [] [] []⟩
      simp only [or_true, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [mkAdStk]) le_rfl hw) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [mkAdStk, Function.update]
    have rAll := (r0.seq (rL.seq (rC.seq rTr))).mono (T' := 6 * L + 8) (D' := 0) (S' := B)
      (by omega) (by simp) (by simp)
    simpa [extractSingleRunNatProg, s0, runsFlatEnc, extractHeadRun, natListEnc, listBitEnc] using rAll
  | cons r rest =>
    have hL : (runFlatEnc r).length + (runsFlatEnc rest).length = L := by simp [L, runsFlatEnc]
    let st1 : Store adΓ Adσ := ⟨{ adInit with oFlag := !r.isEmpty }, mkAdStk (runTailIn r (runsFlatEnc rest)) [] [] [] []⟩
    let st2 : Store adΓ Adσ := ⟨adInit, mkAdStk (runsFlatEnc rest) [] [] (natListEnc (r.map Prod.fst)).reverse []⟩
    let st3 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] (natListEnc (r.map Prod.fst)).reverse []⟩
    let st4 : Store adΓ Adσ := ⟨adInit, mkAdStk [] [] [] [] (natListEnc (r.map Prod.fst))⟩
    have r0 : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (.act adPopRunTagAct) s0 1 0 B st1 := by
      have hrun : adPopRunTagAct.run s0 = st1 := by
        dsimp only [adPopRunTagAct, Action.run, s0]
        cases r with
        | nil =>
          simp only [runsFlatEnc, runFlatEnc, List.cons_append, List.nil_append, mkAdStk, List.head?_cons, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
        | cons x xs =>
          simp only [runsFlatEnc, runFlatEnc, List.cons_append, mkAdStk, List.head?_cons, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [runTailIn, mkAdStk, Function.update]
      rw [← hrun]; exact RunsWithin.act_le adPopRunTagAct s0
        (by rw [storeWorkSpace_mkAdStk]; simp) (by rw [hrun, storeWorkSpace_mkAdStk]; simp)
    have rL : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (.loop (fun v => v.oFlag) loopBody)
        st1 (2 * (runFlatEnc r).length + 1) 0 B st2 := by
      simpa [st1, st2] using hloop r (runsFlatEnc rest) [] (by simp; omega)
    have rC : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg) (clearStackProg AdK.kIn adSlot)
        st2 (2 * (runsFlatEnc rest).length + 2) 0 B st3 := by
      have hr := clearStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
        AdK.kIn adSlot st2
      have hlen : (st2.stk .kIn).length = (runsFlatEnc rest).length := rfl
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rL.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st2, mkAdStk, Function.update]
    have rTr : RunsWithin AdK.kIn AdK.kOut (fun _ => extractSingleRunNatProg)
        (transferMapStackProg AdK.kOutRev AdK.kOut _root_.id adSlot)
        st3 (2 * (natListEnc (r.map Prod.fst)).length + 2) 0 B st4 := by
      have hr := transferMapStackProg_spec (k₀ := AdK.kIn) (k₁ := AdK.kOut) (body := fun _ => extractSingleRunNatProg)
        AdK.kOutRev AdK.kOut (by decide) _root_.id adSlot st3
      have hlen : (st3.stk .kOutRev).length = (natListEnc (r.map Prod.fst)).length := by simp [st3, mkAdStk]
      simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rC.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st3, mkAdStk, Function.update]
    have hnat_le := natListEnc_extract_le_runsFlatEnc (r :: rest)
    simp only [extractHeadRun, List.headD_cons] at hnat_le ⊢
    exact (r0.seq (rL.seq (rC.seq rTr))).mono (by omega) (by simp) (by simp)

/-! ## Section 7: Top-Level Verified Tape Merge Sort (`tmMergeSortRec` & `tmMergeSortNat`) -/

/-- **Verified $O(L \log k)$-time, $O(L)$-space Tape Merge Sort on Key-Value Records (`Record := ℕ × List Bool`):**
Sorts any list of records in ascending order of key `.1`, encoded via
`listBitEnc (pairBitEnc encodingNatBool.encode id)`. -/
noncomputable def tmMergeSortRec :
    TM2Spec (listBitEnc (pairBitEnc encodingNatBool.encode _root_.id))
      (listBitEnc (pairBitEnc encodingNatBool.encode _root_.id)) mergeSortRec :=
  (tmInitRuns.comp tmMergeSortLoop).comp tmExtractSingleRun

private lemma initRuns_flatten (xs : List Record) : (initRuns xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [initRuns, List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
    exact congrArg (x :: ·) ih

private lemma recListEnc_perm_length {xs ys : List Record} (h : xs.Perm ys) :
    (recListEnc xs).length = (recListEnc ys).length := by
  simp only [recListEnc, listBitEnc_length]
  exact (h.map (fun x => 2 * (recEnc x).length + 2)).sum_eq

private lemma natListEnc_perm_length {xs ys : List ℕ} (h : xs.Perm ys) :
    (natListEnc xs).length = (natListEnc ys).length := by
  simp only [natListEnc, listBitEnc_length]
  exact (h.map (fun x => 2 * (encodingNatBool.encode x).length + 2)).sum_eq

/-- Time bound for `tmMergeSortRec`: $O(\log(k + 1) \cdot (L + k(W + 1)))$. -/
theorem tmMergeSortRec_timeOf_le (xs : List Record) :
    tmMergeSortRec.timeOf xs ≤
      400 * (Nat.log 2 (xs.length + 1) + 2) *
        ((recListEnc xs).length + xs.length * (maxKeyBitsRec xs + 1) + 1) := by
  have ht : tmMergeSortRec.timeOf xs =
      2 * (2 * tmInitRuns.timeOf xs + 2 * tmMergeSortLoop.timeOf (initRuns xs) +
        4 * (recListEnc xs).length + 4 * (runsFlatEnc (initRuns xs)).length +
        4 * (runsFlatEnc (mergeSortRuns (initRuns xs))).length + 18) +
      2 * tmExtractSingleRun.timeOf (mergeSortRuns (initRuns xs)) +
      4 * (recListEnc xs).length + 4 * (runsFlatEnc (mergeSortRuns (initRuns xs))).length +
      4 * (recListEnc (mergeSortRec xs)).length + 18 := rfl
  have htInit : tmInitRuns.timeOf xs = 6 * (recListEnc xs).length + 8 := rfl
  have htExt : tmExtractSingleRun.timeOf (mergeSortRuns (initRuns xs)) =
      12 * (runsFlatEnc (mergeSortRuns (initRuns xs))).length + 10 := rfl
  have htLoop := tmMergeSortLoop_timeOf_le (initRuns xs)
  rw [initRuns_flatten] at htLoop
  have hL1 := runsFlatEnc_initRuns_length_le xs
  have hL2 := runsFlatEnc_mergeSortRuns_length_le (initRuns xs)
  have hLout : (recListEnc (mergeSortRec xs)).length = (recListEnc xs).length :=
    recListEnc_perm_length (mergeSortRec_perm xs)
  have hP := mergeSortPasses_le_log (initRuns xs)
  have hP_len : (initRuns xs).length = xs.length := by simp [initRuns]
  rw [hP_len] at hP
  set L := (recListEnc xs).length
  set k := xs.length
  set W := maxKeyBitsRec xs
  set G := Nat.log 2 (k + 1) + 2
  have hG_ge : 2 ≤ G := by omega
  have hLoop_bd : tmMergeSortLoop.timeOf (initRuns xs) ≤
      G * (68 * L + k * (16 * W + 50) + 56) + 8 * L + 14 := by
    have hm : mergeSortPasses (initRuns xs) * (68 * (runsFlatEnc (initRuns xs)).length +
        k * (16 * W + 50) + 56) ≤ G * (68 * L + k * (16 * W + 50) + 56) :=
      Nat.mul_le_mul hP (by omega)
    omega
  have hG_lin : 116 * L + 162 ≤ 100 * G * (L + k * (W + 1) + 1) := by
    have h1 : 116 * L + 162 ≤ 200 * (L + k * (W + 1) + 1) := by omega
    have h2 : 200 * (L + k * (W + 1) + 1) ≤ 100 * G * (L + k * (W + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 h2
  have hG_loop : 4 * (G * (68 * L + k * (16 * W + 50) + 56)) ≤
      300 * G * (L + k * (W + 1) + 1) := by
    have h1 : 4 * (68 * L + k * (16 * W + 50) + 56) ≤ 300 * (L + k * (W + 1) + 1) := by
      have hk : 4 * (k * (16 * W + 50)) ≤ 300 * (k * (W + 1)) := by
        have : 4 * (16 * W + 50) ≤ 300 * (W + 1) := by omega
        calc 4 * (k * (16 * W + 50)) = k * (4 * (16 * W + 50)) := by ring
          _ ≤ k * (300 * (W + 1)) := Nat.mul_le_mul_left k this
          _ = 300 * (k * (W + 1)) := by ring
      omega
    calc 4 * (G * (68 * L + k * (16 * W + 50) + 56))
        = G * (4 * (68 * L + k * (16 * W + 50) + 56)) := by ring
      _ ≤ G * (300 * (L + k * (W + 1) + 1)) := Nat.mul_le_mul_left G h1
      _ = 300 * G * (L + k * (W + 1) + 1) := by ring
  have htot_eq : 400 * G * (L + k * (W + 1) + 1) =
      300 * G * (L + k * (W + 1) + 1) + 100 * G * (L + k * (W + 1) + 1) := by ring
  omega

/-- Space bound for `tmMergeSortRec`: $O(L)$ peak total stack space! -/
theorem tmMergeSortRec_spaceOf_le (xs : List Record) :
    tmMergeSortRec.spaceOf xs ≤ 12 * (recListEnc xs).length + 25 := by
  have hsp : tmMergeSortRec.spaceOf xs =
      max ((tmInitRuns.comp tmMergeSortLoop).spaceOf xs)
        (max (tmExtractSingleRun.spaceOf (mergeSortRuns (initRuns xs)))
          (max (recListEnc xs).length
            (max (runsFlatEnc (mergeSortRuns (initRuns xs))).length (recListEnc (mergeSortRec xs)).length))) +
        0 + 1 + (recListEnc xs).length + (recListEnc (mergeSortRec xs)).length := rfl
  have hsp12 : (tmInitRuns.comp tmMergeSortLoop).spaceOf xs =
      max (tmInitRuns.spaceOf xs)
        (max (tmMergeSortLoop.spaceOf (initRuns xs))
          (max (recListEnc xs).length
            (max (runsFlatEnc (initRuns xs)).length (runsFlatEnc (mergeSortRuns (initRuns xs))).length))) +
        0 + 1 + (recListEnc xs).length + (runsFlatEnc (mergeSortRuns (initRuns xs))).length := rfl
  have hspInit : tmInitRuns.spaceOf xs =
      (2 * (recListEnc xs).length + 4) + 0 + 1 + (recListEnc xs).length + (runsFlatEnc (initRuns xs)).length := rfl
  have hspExt : tmExtractSingleRun.spaceOf (mergeSortRuns (initRuns xs)) =
      (3 * (runsFlatEnc (mergeSortRuns (initRuns xs))).length + 4) + 0 + 1 +
        (runsFlatEnc (mergeSortRuns (initRuns xs))).length + (recListEnc (mergeSortRec xs)).length := rfl
  have hspLoop := tmMergeSortLoop_spaceOf_le (initRuns xs)
  have hL1 := runsFlatEnc_initRuns_length_le xs
  have hL2 := runsFlatEnc_mergeSortRuns_length_le (initRuns xs)
  have hLout : (recListEnc (mergeSortRec xs)).length = (recListEnc xs).length :=
    recListEnc_perm_length (mergeSortRec_perm xs)
  omega

/-- **Verified $O(L \log k)$-time, $O(L)$-space Tape Merge Sort on `List ℕ`:**
Sorts any list of natural numbers in ascending order, encoded via `listBitEnc encodingNatBool.encode`. -/
noncomputable def tmMergeSortNat :
    TM2Spec (listBitEnc encodingNatBool.encode) (listBitEnc encodingNatBool.encode) mergeSortNat :=
  (tmInitRunsNat.comp tmMergeSortLoop).comp tmExtractSingleRunNat

/-- Time bound for `tmMergeSortNat`: $O(\log(k + 1) \cdot (L + k(W + 1)))$. -/
theorem tmMergeSortNat_timeOf_le (xs : List ℕ) :
    tmMergeSortNat.timeOf xs ≤
      1200 * (Nat.log 2 (xs.length + 1) + 2) *
        ((natListEnc xs).length + xs.length * (maxKeyBitsNat xs + 1) + 1) := by
  set recs : List Record := xs.map (fun n => (n, []))
  have ht : tmMergeSortNat.timeOf xs =
      2 * (2 * tmInitRunsNat.timeOf xs + 2 * tmMergeSortLoop.timeOf (initRuns recs) +
        4 * (natListEnc xs).length + 4 * (runsFlatEnc (initRuns recs)).length +
        4 * (runsFlatEnc (mergeSortRuns (initRuns recs))).length + 18) +
      2 * tmExtractSingleRunNat.timeOf (mergeSortRuns (initRuns recs)) +
      4 * (natListEnc xs).length + 4 * (runsFlatEnc (mergeSortRuns (initRuns recs))).length +
      4 * (natListEnc (mergeSortNat xs)).length + 18 := rfl
  have htInit : tmInitRunsNat.timeOf xs = 10 * (natListEnc xs).length + 8 := rfl
  have htExt : tmExtractSingleRunNat.timeOf (mergeSortRuns (initRuns recs)) =
      6 * (runsFlatEnc (mergeSortRuns (initRuns recs))).length + 10 := rfl
  have htLoop := tmMergeSortLoop_timeOf_le (initRuns recs)
  rw [initRuns_flatten] at htLoop
  have hL1 : (runsFlatEnc (initRuns recs)).length ≤ 3 * (natListEnc xs).length :=
    runsFlatEnc_initRunsNat_length_le xs
  have hL2 := runsFlatEnc_mergeSortRuns_length_le (initRuns recs)
  have hLout : (natListEnc (mergeSortNat xs)).length = (natListEnc xs).length :=
    natListEnc_perm_length (mergeSortNat_perm xs)
  have hP := mergeSortPasses_le_log (initRuns recs)
  have hP_len : (initRuns recs).length = xs.length := by simp [initRuns, recs]
  have hrecs_len : recs.length = xs.length := by simp [recs]
  rw [hP_len] at hP
  rw [hrecs_len] at htLoop
  set L := (natListEnc xs).length
  set k := xs.length
  set W := maxKeyBitsNat xs
  have hW_eq : maxKeyBitsRec recs = W := rfl
  rw [hW_eq] at htLoop
  set G := Nat.log 2 (k + 1) + 2
  have hG_ge : 2 ≤ G := by omega
  have hLoop_bd : tmMergeSortLoop.timeOf (initRuns recs) ≤
      G * (204 * L + k * (16 * W + 50) + 56) + 24 * L + 14 := by
    have hm : mergeSortPasses (initRuns recs) * (68 * (runsFlatEnc (initRuns recs)).length +
        k * (16 * W + 50) + 56) ≤ G * (204 * L + k * (16 * W + 50) + 56) :=
      Nat.mul_le_mul hP (by omega)
    omega
  have hG_lin : 268 * L + 162 ≤ 300 * G * (L + k * (W + 1) + 1) := by
    have h1 : 268 * L + 162 ≤ 600 * (L + k * (W + 1) + 1) := by omega
    have h2 : 600 * (L + k * (W + 1) + 1) ≤ 300 * G * (L + k * (W + 1) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 h2
  have hG_loop : 4 * (G * (204 * L + k * (16 * W + 50) + 56)) ≤
      900 * G * (L + k * (W + 1) + 1) := by
    have h1 : 4 * (204 * L + k * (16 * W + 50) + 56) ≤ 900 * (L + k * (W + 1) + 1) := by
      have hk : 4 * (k * (16 * W + 50)) ≤ 900 * (k * (W + 1)) := by
        have : 4 * (16 * W + 50) ≤ 900 * (W + 1) := by omega
        calc 4 * (k * (16 * W + 50)) = k * (4 * (16 * W + 50)) := by ring
          _ ≤ k * (900 * (W + 1)) := Nat.mul_le_mul_left k this
          _ = 900 * (k * (W + 1)) := by ring
      omega
    calc 4 * (G * (204 * L + k * (16 * W + 50) + 56))
        = G * (4 * (204 * L + k * (16 * W + 50) + 56)) := by ring
      _ ≤ G * (900 * (L + k * (W + 1) + 1)) := Nat.mul_le_mul_left G h1
      _ = 900 * G * (L + k * (W + 1) + 1) := by ring
  have htot_eq : 1200 * G * (L + k * (W + 1) + 1) =
      900 * G * (L + k * (W + 1) + 1) + 300 * G * (L + k * (W + 1) + 1) := by ring
  omega

/-- Space bound for `tmMergeSortNat`: $O(L)$ peak total stack space! -/
theorem tmMergeSortNat_spaceOf_le (xs : List ℕ) :
    tmMergeSortNat.spaceOf xs ≤ 30 * (natListEnc xs).length + 25 := by
  set recs : List Record := xs.map (fun n => (n, []))
  have hsp : tmMergeSortNat.spaceOf xs =
      max ((tmInitRunsNat.comp tmMergeSortLoop).spaceOf xs)
        (max (tmExtractSingleRunNat.spaceOf (mergeSortRuns (initRuns recs)))
          (max (natListEnc xs).length
            (max (runsFlatEnc (mergeSortRuns (initRuns recs))).length (natListEnc (mergeSortNat xs)).length))) +
        0 + 1 + (natListEnc xs).length + (natListEnc (mergeSortNat xs)).length := rfl
  have hsp12 : (tmInitRunsNat.comp tmMergeSortLoop).spaceOf xs =
      max (tmInitRunsNat.spaceOf xs)
        (max (tmMergeSortLoop.spaceOf (initRuns recs))
          (max (natListEnc xs).length
            (max (runsFlatEnc (initRuns recs)).length (runsFlatEnc (mergeSortRuns (initRuns recs))).length))) +
        0 + 1 + (natListEnc xs).length + (runsFlatEnc (mergeSortRuns (initRuns recs))).length := rfl
  have hspInit : tmInitRunsNat.spaceOf xs =
      (3 * (natListEnc xs).length + 4) + 0 + 1 + (natListEnc xs).length + (runsFlatEnc (initRuns recs)).length := rfl
  have hspExt : tmExtractSingleRunNat.spaceOf (mergeSortRuns (initRuns recs)) =
      ((runsFlatEnc (mergeSortRuns (initRuns recs))).length + 2) + 0 + 1 +
        (runsFlatEnc (mergeSortRuns (initRuns recs))).length + (natListEnc (mergeSortNat xs)).length := rfl
  have hspLoop := tmMergeSortLoop_spaceOf_le (initRuns recs)
  have hL1 : (runsFlatEnc (initRuns recs)).length ≤ 3 * (natListEnc xs).length :=
    runsFlatEnc_initRunsNat_length_le xs
  have hL2 := runsFlatEnc_mergeSortRuns_length_le (initRuns recs)
  have hLout : (natListEnc (mergeSortNat xs)).length = (natListEnc xs).length :=
    natListEnc_perm_length (mergeSortNat_perm xs)
  omega

end PrimeFinTM2.TM2.TapeSubroutines

