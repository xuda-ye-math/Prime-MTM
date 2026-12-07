import Mathlib.Data.Nat.Log
import PrimeFinTM2.StackMachine.PairAndConditional

/-!
# Floyd's Tape Matrix Transposition on `Turing.FinTM2`

Formalizes Floyd's radix-2 tape matrix transposition algorithm (`tmFloydTranspose`) as a genuine,
verified `TM2Spec` over `Turing.FinTM2` transposing any `r × c` row-major matrix of bit-string
records (`List (List Bool)`) in:
- **Time**: `O((L + r * c + 1) * (min (Nat.log 2 r) (Nat.log 2 c) + 2))`,
- **Working space**: `O(L + r * c + 1)`,
where `L = (listBitEnc id xs).length` is the total encoded bit length of the matrix.

## Architecture
1. **Pure specification**: `matTranspose`, perfect `unshuffle` and `shuffle`, power-of-2
   `pow2Transpose` (using `b` unshuffles if `b ≤ a`, or `a` shuffles if `a < b`), and general
   `r × c` pad / pow2-transpose / unpad (`floydPipeline_eq_matTranspose`).
2. **Polymorphic `StackProg` record & unary primitives**: `popPairProg`, `copyOneRecRevProg`,
   `skipOneRecProg`, `popRevRecProg`, `pairRevProg`, `pairRevCountHalfProg`, `unshufflePassProg`,
   `shufflePassProg`, `binToUnaryClogProg`, `pow2UnaryProg`, `subUnaryProg`.
3. **Verified `TM2Spec` machines**: `tmUnshuffle`, `tmShuffle`, `tmPow2TransposeUnary`,
   `tmPow2Transpose`, `tmFloydPad`, `tmFloydUnpadCore`, and the composed `tmFloydTranspose`.
-/

open Turing Computability StateTransition PrimeFinTM2.Model

namespace PrimeFinTM2.TM2.TapeSubroutines

open PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg

/-! ## Section 1: Pure Matrix Transposition, Unshuffle/Shuffle, Pad/Unpad, and Encodings -/

section PureSpec

/-- Pure `r × c` row-major matrix transposition: output entry `(j, i)` at index `j * r + i` is
input entry `(i, j)` at index `i * c + j` (padded with `default` if `xs` is shorter). -/
def matTranspose {α : Type} [Inhabited α] (r c : ℕ) (xs : List α) : List α :=
  (List.range c).flatMap fun j => (List.range r).map fun i => xs.getD (i * c + j) default

lemma matTranspose_length {α : Type} [Inhabited α] (r c : ℕ) (xs : List α) :
    (matTranspose r c xs).length = c * r := by
  unfold matTranspose
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

lemma matTranspose_length' {α : Type} [Inhabited α] (r c : ℕ) (xs : List α) :
    (matTranspose r c xs).length = r * c := by
  rw [matTranspose_length, Nat.mul_comm]

private lemma flatMap_range_getElem? {α : Type} (c r : ℕ) (f : ℕ → ℕ → α)
    {j i : ℕ} (hj : j < c) (hi : i < r) :
    ((List.range c).flatMap fun j' => (List.range r).map fun i' => f j' i')[j * r + i]? =
      some (f j i) := by
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range c).flatMap fun j' => (List.range r).map fun i' => f j' i').length =
        c * r := by
      rw [List.length_flatMap]
      simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    by_cases hlt : j < c
    · have hidx : j * r + i < c * r := by
        calc j * r + i < j * r + r := by omega
        _ = (j + 1) * r := by ring
        _ ≤ c * r := Nat.mul_le_mul_right r hlt
      rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · have hjeq : j = c := by omega
      subst j
      rw [List.getElem?_append_right (by omega)]
      have hsub : c * r + i - c * r = i := by omega
      rw [hlen, hsub, List.getElem?_map, List.getElem?_range hi]
      rfl

/-- Exact indexing theorem for `matTranspose` (unconditional `getD` form). -/
theorem matTranspose_getElem?_getD {α : Type} [Inhabited α] (r c : ℕ) (xs : List α)
    {i j : ℕ} (hi : i < r) (hj : j < c) :
    (matTranspose r c xs)[j * r + i]? = some (xs.getD (i * c + j) default) :=
  flatMap_range_getElem? c r (fun j' i' => xs.getD (i' * c + j') default) hj hi

/-- Exact indexing theorem for `matTranspose` when `xs.length = r * c`. -/
theorem matTranspose_getElem? {α : Type} [Inhabited α] {r c : ℕ} {xs : List α}
    (hxs : xs.length = r * c) {i j : ℕ} (hi : i < r) (hj : j < c) :
    (matTranspose r c xs)[j * r + i]? = xs[i * c + j]? := by
  rw [matTranspose_getElem?_getD r c xs hi hj]
  have hlt : i * c + j < xs.length := by
    rw [hxs]
    calc i * c + j < i * c + c := by omega
    _ = (i + 1) * c := by ring
    _ ≤ r * c := Nat.mul_le_mul_right c hi
  rw [List.getElem?_eq_getElem hlt]
  simp [List.getD_eq_getElem?_getD, hlt]

theorem matTranspose_involutive {α : Type} [Inhabited α] {r c : ℕ} {xs : List α}
    (hxs : xs.length = r * c) :
    matTranspose c r (matTranspose r c xs) = xs := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < r * c
  · by_cases hc : c = 0
    · subst hc; simp at hk
    · have hi : k / c < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj : k % c < c := Nat.mod_lt k (Nat.pos_of_ne_zero hc)
      have hkeq : (k / c) * c + (k % c) = k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod k c
      have hmt := matTranspose_getElem? (r := c) (c := r) (xs := matTranspose r c xs)
        (matTranspose_length r c xs) hj hi
      have hmt2 := matTranspose_getElem? hxs hi hj
      rw [← hkeq, hmt, hmt2]
  · rw [List.getElem?_eq_none (by rw [matTranspose_length]; omega),
        List.getElem?_eq_none (by omega)]

lemma matTranspose_zero_left {α : Type} [Inhabited α] (c : ℕ) (xs : List α) :
    matTranspose 0 c xs = [] := by
  unfold matTranspose; simp

lemma matTranspose_zero_right {α : Type} [Inhabited α] (r : ℕ) (xs : List α) :
    matTranspose r 0 xs = [] := by
  unfold matTranspose; simp

/-! ### Perfect Unshuffle & Perfect Shuffle -/

/-- Extract even-indexed elements `[x₀, x₂, x₄, ...]`. -/
def evenElems {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evenElems xs

/-- Extract odd-indexed elements `[x₁, x₃, x₅, ...]`. -/
def oddElems {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: oddElems xs

/-- One pass of perfect unshuffle: `[x₀, x₂, ...] ++ [x₁, x₃, ...]`. -/
def unshuffle {α : Type} (xs : List α) : List α :=
  evenElems xs ++ oddElems xs

lemma evenElems_oddElems_cons {α : Type} (xs : List α) :
    (∀ x, evenElems (x :: xs) = x :: oddElems xs) ∧
    (∀ x, oddElems (x :: xs) = evenElems xs) := by
  induction xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons y ys ih =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [evenElems, ih.2 y]
    · simp only [oddElems, ih.1 y]

lemma evenElems_cons {α : Type} (x : α) (xs : List α) :
    evenElems (x :: xs) = x :: oddElems xs :=
  (evenElems_oddElems_cons xs).1 x

lemma oddElems_cons {α : Type} (x : α) (xs : List α) :
    oddElems (x :: xs) = evenElems xs :=
  (evenElems_oddElems_cons xs).2 x

lemma evenElems_oddElems_length {α : Type} (xs : List α) :
    (evenElems xs).length = (xs.length + 1) / 2 ∧ (oddElems xs).length = xs.length / 2 := by
  induction xs with
  | nil => simp [evenElems, oddElems]
  | cons x xs ih =>
    rw [evenElems_cons, oddElems_cons]
    simp only [List.length_cons, ih.1, ih.2]
    exact ⟨by omega, trivial⟩

lemma evenElems_length {α : Type} (xs : List α) :
    (evenElems xs).length = (xs.length + 1) / 2 :=
  (evenElems_oddElems_length xs).1

lemma oddElems_length {α : Type} (xs : List α) :
    (oddElems xs).length = xs.length / 2 :=
  (evenElems_oddElems_length xs).2

lemma unshuffle_length {α : Type} (xs : List α) : (unshuffle xs).length = xs.length := by
  simp only [unshuffle, List.length_append, evenElems_length, oddElems_length]
  omega

lemma evenElems_oddElems_getElem? {α : Type} (xs : List α) :
    (∀ q, (evenElems xs)[q]? = xs[2 * q]?) ∧
    (∀ q, (oddElems xs)[q]? = xs[2 * q + 1]?) := by
  induction xs with
  | nil => simp [evenElems, oddElems]
  | cons x xs ih =>
    rw [evenElems_cons, oddElems_cons]
    refine ⟨fun q => ?_, fun q => ?_⟩
    · cases q with
      | zero => rfl
      | succ q' =>
        have h : 2 * (q' + 1) = (2 * q' + 1) + 1 := by omega
        rw [h, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact ih.2 q'
    · have h : 2 * q + 1 = (2 * q) + 1 := by omega
      rw [h, List.getElem?_cons_succ]
      exact ih.1 q

/-- Exact index rotation of one `unshuffle` pass on an even-length list `xs.length = 2 * m`. -/
lemma unshuffle_getElem? {α : Type} {xs : List α} {m : ℕ} (hxs : xs.length = 2 * m)
    {bit q : ℕ} (hbit : bit < 2) (hq : q < m) :
    (unshuffle xs)[bit * m + q]? = xs[2 * q + bit]? := by
  unfold unshuffle
  have heven : (evenElems xs).length = m := by rw [evenElems_length, hxs]; omega
  have hbit' : bit = 0 ∨ bit = 1 := by omega
  rcases hbit' with rfl | rfl
  · simp only [zero_mul, zero_add, add_zero]
    rw [List.getElem?_append_left (by omega)]
    exact (evenElems_oddElems_getElem? xs).1 q
  · simp only [one_mul]
    rw [List.getElem?_append_right (by omega), heven, Nat.add_sub_cancel_left]
    exact (evenElems_oddElems_getElem? xs).2 q

lemma unshuffle_iter_length {α : Type} (k : ℕ) (xs : List α) :
    (unshuffle^[k] xs).length = xs.length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, unshuffle_length]

/-- Exact `(a+b)`-bit cyclic right rotation of `k` passes of `unshuffle` on a list of length `2^n`. -/
theorem unshuffle_iter_getElem? {α : Type} {n : ℕ} {xs : List α} (hxs : xs.length = 2 ^ n)
    {k : ℕ} (hk : k ≤ n) {i j : ℕ} (hi : i < 2 ^ (n - k)) (hj : j < 2 ^ k) :
    (unshuffle^[k] xs)[j * 2 ^ (n - k) + i]? = xs[i * 2 ^ k + j]? := by
  induction k generalizing i j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ']
    have hpow_nk : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    have hpow_n1 : 2 ^ (n - 1) = 2 ^ k * 2 ^ (n - (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    let top := j / 2 ^ k
    let rem := j % 2 ^ k
    have htop : top < 2 := by
      dsimp [top]
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity))]
      simpa [pow_succ'] using hj
    have hrem : rem < 2 ^ k := Nat.mod_lt j (Nat.pos_of_ne_zero (by positivity))
    have hjeq : j = top * 2 ^ k + rem := by
      dsimp [top, rem]; rw [Nat.mul_comm]; exact (Nat.div_add_mod j (2 ^ k)).symm
    let q := rem * 2 ^ (n - (k + 1)) + i
    have hq : q < 2 ^ (n - 1) := by
      dsimp [q]
      rw [hpow_n1]
      calc rem * 2 ^ (n - (k + 1)) + i
          < rem * 2 ^ (n - (k + 1)) + 2 ^ (n - (k + 1)) := by omega
        _ = (rem + 1) * 2 ^ (n - (k + 1)) := by ring
        _ ≤ 2 ^ k * 2 ^ (n - (k + 1)) := Nat.mul_le_mul_right _ hrem
    have hidx1 : j * 2 ^ (n - (k + 1)) + i = top * 2 ^ (n - 1) + q := by
      dsimp [q]; rw [hjeq, hpow_n1]; ring
    have hidx2 : 2 * q + top = rem * 2 ^ (n - k) + (2 * i + top) := by
      dsimp [q]; rw [hpow_nk]; ring
    have hi' : 2 * i + top < 2 ^ (n - k) := by rw [hpow_nk]; omega
    have hlen_k : (unshuffle^[k] xs).length = 2 * 2 ^ (n - 1) := by
      rw [unshuffle_iter_length, hxs, hpow_n]
    rw [Function.iterate_succ_apply', hidx1, unshuffle_getElem? hlen_k htop hq, hidx2,
      ih hkn hi' hrem]
    congr 1
    rw [hjeq, pow_succ']
    ring

/-- `b` passes of `unshuffle` exactly transpose a `2^a × 2^b` matrix! -/
theorem unshuffle_pow2_eq_matTranspose {α : Type} [Inhabited α] {a b : ℕ} {xs : List α}
    (hxs : xs.length = 2 ^ (a + b)) :
    unshuffle^[b] xs = matTranspose (2 ^ a) (2 ^ b) xs := by
  have hxs' : xs.length = 2 ^ a * 2 ^ b := by rw [hxs, pow_add]
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < 2 ^ a * 2 ^ b
  · have hpos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
    have hj : k / 2 ^ a < 2 ^ b := Nat.div_lt_of_lt_mul hk
    have hi : k % 2 ^ a < 2 ^ a := Nat.mod_lt k hpos
    have hkeq : (k / 2 ^ a) * 2 ^ a + k % 2 ^ a = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k (2 ^ a)
    have hsub : a + b - b = a := by omega
    rw [← hkeq, matTranspose_getElem? hxs' hi hj]
    have hrot := unshuffle_iter_getElem? (n := a + b) hxs (k := b) (by omega)
      (by rwa [hsub]) hj
    simpa [hsub] using hrot
  · rw [List.getElem?_eq_none (by rw [unshuffle_iter_length, hxs']; omega),
        List.getElem?_eq_none (by rw [matTranspose_length']; omega)]

/-- Interleave two lists element-by-element. -/
def interleave {α : Type} : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => x :: y :: interleave xs ys

/-- One pass of perfect shuffle: split at `xs.length / 2` and interleave the two halves. -/
def shuffle {α : Type} (xs : List α) : List α :=
  let m := xs.length / 2
  interleave (xs.take m) (xs.drop m)

lemma interleave_length {α : Type} (xs ys : List α) :
    (interleave xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [interleave]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys => simp [interleave, ih]; omega

lemma shuffle_length {α : Type} (xs : List α) : (shuffle xs).length = xs.length := by
  unfold shuffle
  rw [interleave_length, List.length_take, List.length_drop]
  omega

lemma shuffle_iter_length {α : Type} (k : ℕ) (xs : List α) :
    (shuffle^[k] xs).length = xs.length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, shuffle_length]

lemma interleave_even_odd {α : Type} (xs : List α) :
    interleave (evenElems xs) (oddElems xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change x :: y :: interleave (evenElems ys) (oddElems ys) = x :: y :: ys
      have ih' : interleave (evenElems ys) (oddElems ys) = ys := by
        -- derive from `ih`? Better: strong induction on length!
        clear ih
        revert ys
        intro ys
        induction hn : ys.length using Nat.strong_induction_on generalizing ys with
        | h n ihl =>
          cases ys with
          | nil => rfl
          | cons a as =>
            cases as with
            | nil => rfl
            | cons b bs =>
              simp only [evenElems, oddElems, interleave]
              congr 2
              exact ihl bs.length (by simp [← hn]) bs rfl
      rw [ih']

/-- `shuffle` is the exact left inverse of `unshuffle` on even-length lists! -/
lemma shuffle_unshuffle {α : Type} {xs : List α} {m : ℕ} (hxs : xs.length = 2 * m) :
    shuffle (unshuffle xs) = xs := by
  unfold shuffle unshuffle
  dsimp only
  have he : (evenElems xs).length = m := by rw [evenElems_length, hxs]; omega
  have ho : (oddElems xs).length = m := by rw [oddElems_length, hxs]; omega
  have hlen : (evenElems xs ++ oddElems xs).length / 2 = m := by
    rw [List.length_append, he, ho]; omega
  rw [hlen, List.take_left' he, List.drop_left' he]
  exact interleave_even_odd xs

lemma shuffle_iter_unshuffle_iter {α : Type} (k : ℕ) {xs : List α} {m : ℕ}
    (hxs : xs.length = 2 * m) :
    shuffle^[k] (unshuffle^[k] xs) = xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hlen : (unshuffle^[k] xs).length = 2 * m := by rw [unshuffle_iter_length, hxs]
    rw [shuffle_unshuffle hlen, ih hxs]

/-- `a` passes of `shuffle` ALSO exactly transpose a `2^a × 2^b` matrix! -/
theorem shuffle_pow2_eq_matTranspose {α : Type} [Inhabited α] {a b : ℕ} {xs : List α}
    (hxs : xs.length = 2 ^ (a + b)) :
    shuffle^[a] xs = matTranspose (2 ^ a) (2 ^ b) xs := by
  cases a with
  | zero =>
    have hxs' : xs.length = 2 ^ (0 + b) := hxs
    have h0 := unshuffle_pow2_eq_matTranspose (a := 0) (b := b) hxs'
    -- When `a = 0`, `2^0 = 1`: `matTranspose 1 (2^b) xs = xs`
    have h1 : matTranspose 1 (2 ^ b) xs = xs := by
      refine List.ext_getElem? fun k => ?_
      by_cases hk : k < 2 ^ b
      · have hmt := matTranspose_getElem? (r := 1) (c := 2 ^ b) (xs := xs)
          (by simpa using hxs) (i := 0) (j := k) (by omega) hk
        simpa using hmt
      · rw [List.getElem?_eq_none (by rw [matTranspose_length]; omega),
            List.getElem?_eq_none (by rw [hxs]; simpa using hk)]
    simpa using h1.symm
  | succ a' =>
    let ys := matTranspose (2 ^ (a' + 1)) (2 ^ b) xs
    have hys_len : ys.length = 2 ^ (b + (a' + 1)) := by
      dsimp [ys]; rw [matTranspose_length, ← pow_add]
    have hinv : unshuffle^[a' + 1] ys = xs := by
      rw [unshuffle_pow2_eq_matTranspose (a := b) (b := a' + 1) hys_len]
      exact matTranspose_involutive (by rw [hxs, pow_add])
    have heven : ys.length = 2 * 2 ^ (a' + b) := by
      rw [hys_len]
      have : b + (a' + 1) = (a' + b) + 1 := by omega
      rw [this, pow_succ']
    calc shuffle^[a' + 1] xs
        = shuffle^[a' + 1] (unshuffle^[a' + 1] ys) := by rw [hinv]
      _ = ys := shuffle_iter_unshuffle_iter (a' + 1) heven

/-- Power-of-2 Floyd transposition using only `min a b` passes! -/
def pow2Transpose {α : Type} (a b : ℕ) (xs : List α) : List α :=
  if b ≤ a then unshuffle^[b] xs else shuffle^[a] xs

theorem pow2Transpose_eq_matTranspose {α : Type} [Inhabited α] {a b : ℕ} {xs : List α}
    (hxs : xs.length = 2 ^ (a + b)) :
    pow2Transpose a b xs = matTranspose (2 ^ a) (2 ^ b) xs := by
  unfold pow2Transpose
  split_ifs
  · exact unshuffle_pow2_eq_matTranspose hxs
  · exact shuffle_pow2_eq_matTranspose hxs

lemma pow2Transpose_length {α : Type} (a b : ℕ) (xs : List α) :
    (pow2Transpose a b xs).length = xs.length := by
  unfold pow2Transpose
  split_ifs
  · exact unshuffle_iter_length b xs
  · exact shuffle_iter_length a xs

/-! ### Total Padding, Unpadding, and General `r × c` Floyd Pipeline -/

/-- Take exactly `k` records from `xs`, padding with `fill` if `xs` runs out early. -/
def takePad {α : Type} (fill : α) : ℕ → List α → List α
  | 0, _ => []
  | k + 1, [] => fill :: takePad fill k []
  | k + 1, x :: xs => x :: takePad fill k xs

lemma takePad_length {α : Type} (fill : α) (k : ℕ) (xs : List α) :
    (takePad fill k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => cases xs <;> simp [takePad, ih]

lemma takePad_getElem? {α : Type} (fill : α) (k : ℕ) (xs : List α) {i : ℕ} (hi : i < k) :
    (takePad fill k xs)[i]? = some (xs.getD i fill) := by
  induction k generalizing xs i with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil =>
      cases i with
      | zero => simp [takePad]
      | succ i' =>
        simp only [takePad, List.getElem?_cons_succ]
        rw [ih [] (by omega)]
        simp
    | cons x xs =>
      cases i with
      | zero => simp [takePad]
      | succ i' =>
        simp only [takePad, List.getElem?_cons_succ]
        rw [ih xs (by omega)]
        simp

/-- Pad `r` rows of width `c` to width `c + padCols`, reading `c` records (or `fill` at EOF) per row. -/
def padRowsTotal {α : Type} (padCols c : ℕ) (fill : α) : ℕ → List α → List α
  | 0, _ => []
  | r + 1, xs => takePad fill c xs ++ List.replicate padCols fill ++ padRowsTotal padCols c fill r (xs.drop c)

lemma padRowsTotal_length {α : Type} (padCols c : ℕ) (fill : α) (r : ℕ) (xs : List α) :
    (padRowsTotal padCols c fill r xs).length = r * (c + padCols) := by
  induction r generalizing xs with
  | zero => simp [padRowsTotal]
  | succ r ih =>
    simp only [padRowsTotal, List.length_append, takePad_length, List.length_replicate, ih]
    ring

lemma padRowsTotal_getElem? {α : Type} (padCols c : ℕ) (fill : α) (r : ℕ) (xs : List α)
    {i j : ℕ} (hi : i < r) (hj : j < c + padCols) :
    (padRowsTotal padCols c fill r xs)[i * (c + padCols) + j]? =
      some (if j < c then xs.getD (i * c + j) fill else fill) := by
  induction r generalizing xs i with
  | zero => omega
  | succ r ih =>
    simp only [padRowsTotal, List.append_assoc]
    cases i with
    | zero =>
      simp only [zero_mul, zero_add]
      by_cases hjc : j < c
      · rw [List.getElem?_append_left (by rw [takePad_length]; exact hjc),
            takePad_getElem? fill c xs hjc]
        simp [hjc]
      · rw [List.getElem?_append_right (by rw [takePad_length]; omega), takePad_length,
            List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [hjc, (by omega : j - c < padCols)]
    | succ i' =>
      have hlen1 : (takePad fill c xs ++ List.replicate padCols fill).length = c + padCols := by
        simp [takePad_length]
      have hge : c + padCols ≤ (i' + 1) * (c + padCols) + j := by
        have : (i' + 1) * (c + padCols) = i' * (c + padCols) + (c + padCols) := by ring
        omega
      rw [← List.append_assoc, List.getElem?_append_right (by omega), hlen1]
      have hsub : (i' + 1) * (c + padCols) + j - (c + padCols) = i' * (c + padCols) + j := by
        have : (i' + 1) * (c + padCols) = i' * (c + padCols) + (c + padCols) := by ring
        omega
      rw [hsub, ih (xs.drop c) (by omega)]
      congr 1
      split_ifs with hjc
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; ring
      · rfl

/-- Total padding of an `r × c` matrix into an `R × C` matrix (for `r ≤ R`, `c ≤ C`). -/
def padMatTotal {α : Type} (r c R C : ℕ) (fill : α) (xs : List α) : List α :=
  padRowsTotal (C - c) c fill r xs ++ List.replicate ((R - r) * C) fill

lemma padMatTotal_length {α : Type} {r c R C : ℕ} (hr : r ≤ R) (hc : c ≤ C) (fill : α) (xs : List α) :
    (padMatTotal r c R C fill xs).length = R * C := by
  unfold padMatTotal
  rw [List.length_append, padRowsTotal_length, List.length_replicate,
      Nat.add_sub_of_le hc, ← Nat.add_mul, Nat.add_sub_of_le hr]

lemma padMatTotal_getElem? {α : Type} {r c R C : ℕ} (hc : c ≤ C)
    (fill : α) (xs : List α) {i j : ℕ} (hi : i < r) (hj : j < c) :
    (padMatTotal r c R C fill xs)[i * C + j]? = some (xs.getD (i * c + j) fill) := by
  unfold padMatTotal
  have hC : c + (C - c) = C := Nat.add_sub_of_le hc
  have hlt : i * C + j < r * C := by
    calc i * C + j < i * C + C := by omega
      _ = (i + 1) * C := by ring
      _ ≤ r * C := Nat.mul_le_mul_right C hi
  rw [List.getElem?_append_left (by rw [padRowsTotal_length, hC]; exact hlt)]
  have h := padRowsTotal_getElem? (C - c) c fill r xs hi (by omega : j < c + (C - c))
  rw [hC] at h
  simpa [hj] using h

/-- Unpad `c` rows of width `r + dropCols` by keeping the first `r` entries of each row. -/
def unpadRows {α : Type} (dropCols r : ℕ) : ℕ → List α → List α
  | 0, _ => []
  | c + 1, xs => xs.take r ++ unpadRows dropCols r c (xs.drop (r + dropCols))

/-- Unpad a `C × R` transposed matrix back to `c × r` (`r ≤ R`, `c ≤ C`). -/
def unpadMat {α : Type} (r c R : ℕ) (xs : List α) : List α :=
  unpadRows (R - r) r c xs

lemma unpadRows_length {α : Type} (dropCols r c : ℕ) (xs : List α)
    (hxs : c * (r + dropCols) ≤ xs.length) :
    (unpadRows dropCols r c xs).length = c * r := by
  induction c generalizing xs with
  | zero => simp [unpadRows]
  | succ c ih =>
    have hstep : r + dropCols ≤ xs.length := by
      have : (c + 1) * (r + dropCols) = c * (r + dropCols) + (r + dropCols) := by ring
      omega
    have hdrop : c * (r + dropCols) ≤ (xs.drop (r + dropCols)).length := by
      rw [List.length_drop]
      have : (c + 1) * (r + dropCols) = c * (r + dropCols) + (r + dropCols) := by ring
      omega
    simp only [unpadRows, List.length_append, List.length_take, ih (xs.drop (r + dropCols)) hdrop]
    have hmin : min r xs.length = r := Nat.min_eq_left (by omega)
    rw [hmin]
    ring

lemma unpadRows_getElem? {α : Type} (dropCols r c : ℕ) (xs : List α)
    (hxs : c * (r + dropCols) ≤ xs.length) {j i : ℕ} (hj : j < c) (hi : i < r) :
    (unpadRows dropCols r c xs)[j * r + i]? = xs[j * (r + dropCols) + i]? := by
  induction c generalizing xs j with
  | zero => omega
  | succ c ih =>
    have hstep : r + dropCols ≤ xs.length := by
      have : (c + 1) * (r + dropCols) = c * (r + dropCols) + (r + dropCols) := by ring
      omega
    have hdrop : c * (r + dropCols) ≤ (xs.drop (r + dropCols)).length := by
      rw [List.length_drop]
      have : (c + 1) * (r + dropCols) = c * (r + dropCols) + (r + dropCols) := by ring
      omega
    have htake_len : (xs.take r).length = r := by rw [List.length_take]; omega
    simp only [unpadRows]
    cases j with
    | zero =>
      simp only [zero_mul, zero_add]
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
    | succ j' =>
      have hle : (xs.take r).length ≤ (j' + 1) * r + i := by
        rw [htake_len]
        have : (j' + 1) * r = j' * r + r := by ring
        omega
      rw [List.getElem?_append_right hle, htake_len]
      have hsub : (j' + 1) * r + i - r = j' * r + i := by
        have : (j' + 1) * r = j' * r + r := by ring
        omega
      rw [hsub, ih (xs.drop (r + dropCols)) hdrop (by omega), List.getElem?_drop]
      congr 1; ring

/-- Complete pure Floyd transposition pipeline (total for ALL `r, c : ℕ` and `xs : List (List Bool)`). -/
def floydPadOut (p : ℕ × (ℕ × List (List Bool))) :
    (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × List (List Bool))) :=
  let r := p.1
  let c := p.2.1
  let xs := p.2.2
  if r = 0 ∨ c = 0 then
    ((0, (0, 0)), (0, (0, [])))
  else
    let a := Nat.clog 2 r
    let b := Nat.clog 2 c
    ((r, (c, a)), (a, (b, padMatTotal r c (2 ^ a) (2 ^ b) [] xs)))

def floydPipeline (p : (ℕ × ℕ) × List (List Bool)) : List (List Bool) :=
  let st1 := floydPadOut (p.1.1, (p.1.2, p.2))
  let st2 := (st1.1, pow2Transpose st1.2.1 st1.2.2.1 st1.2.2.2)
  unpadMat st2.1.1 st2.1.2.1 (2 ^ st2.1.2.2) st2.2

/-- **Main Pure Correctness Theorem:** the pad → pow2-Floyd-transpose → unpad pipeline computes
`matTranspose r c xs` EXACTLY on EVERY input `((r, c), xs)`! -/
theorem floydPipeline_eq_matTranspose (p : (ℕ × ℕ) × List (List Bool)) :
    floydPipeline p = matTranspose p.1.1 p.1.2 p.2 := by
  rcases p with ⟨⟨r, c⟩, xs⟩
  unfold floydPipeline floydPadOut
  dsimp only
  by_cases h0 : r = 0 ∨ c = 0
  · simp only [h0, ↓reduceIte, pow_zero, unpadMat, unpadRows]
    rcases h0 with rfl | rfl
    · exact (matTranspose_zero_left c xs).symm
    · exact (matTranspose_zero_right r xs).symm
  · simp only [h0, ↓reduceIte]
    push Not at h0
    set a := Nat.clog 2 r
    set b := Nat.clog 2 c
    have hr : r ≤ 2 ^ a := Nat.le_pow_clog (by decide) r
    have hc : c ≤ 2 ^ b := Nat.le_pow_clog (by decide) c
    set padded := padMatTotal r c (2 ^ a) (2 ^ b) ([] : List Bool) xs
    have hpad_len : padded.length = 2 ^ (a + b) := by
      rw [padMatTotal_length hr hc, pow_add]
    have htrans : pow2Transpose a b padded = matTranspose (2 ^ a) (2 ^ b) padded :=
      pow2Transpose_eq_matTranspose hpad_len
    rw [htrans]
    set tr := matTranspose (2 ^ a) (2 ^ b) padded
    have htr_len : tr.length = 2 ^ b * 2 ^ a := matTranspose_length (2 ^ a) (2 ^ b) padded
    have hbound : c * (r + (2 ^ a - r)) ≤ tr.length := by
      rw [htr_len, Nat.add_sub_of_le hr]
      exact Nat.mul_le_mul_right (2 ^ a) hc
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < c * r
    · have hrpos : 0 < r := Nat.pos_of_ne_zero h0.1
      have hj : k / r < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hi : k % r < r := Nat.mod_lt k hrpos
      have hkeq : (k / r) * r + k % r = k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod k r
      rw [← hkeq]
      unfold unpadMat
      rw [unpadRows_getElem? (2 ^ a - r) r c tr hbound hj hi, Nat.add_sub_of_le hr]
      have hmt := matTranspose_getElem? (r := 2 ^ a) (c := 2 ^ b) (xs := padded)
        (by rw [hpad_len, pow_add]) (lt_of_lt_of_le hi hr) (lt_of_lt_of_le hj hc)
      rw [hmt, padMatTotal_getElem? hc [] xs hi hj, matTranspose_getElem?_getD r c xs hi hj]
      rfl
    · rw [List.getElem?_eq_none (by unfold unpadMat; rw [unpadRows_length _ _ _ _ hbound]; omega),
          List.getElem?_eq_none (by rw [matTranspose_length]; omega)]

/-! ### Encoding & Bit-Length Lemmas -/

/-- Unary encoding of a natural number as `List.replicate n true`. -/
def unaryEnc (n : ℕ) : List Bool := List.replicate n true

lemma unaryEnc_length (n : ℕ) : (unaryEnc n).length = n := List.length_replicate

lemma unaryEnc_reverse (n : ℕ) : (unaryEnc n).reverse = unaryEnc n := List.reverse_replicate

/-- Single bit-string record encoding inside `listBitEnc id`. -/
def floydRecEnc (x : List Bool) : List Bool := doubleBits x ++ [true, false]

lemma recEnc_length (x : List Bool) : (floydRecEnc x).length = 2 * x.length + 2 := by
  simp [floydRecEnc, doubleBits_length]

lemma listBitEnc_id_nil : listBitEnc _root_.id ([] : List (List Bool)) = [] := rfl

lemma listBitEnc_id_cons (x : List Bool) (xs : List (List Bool)) :
    listBitEnc _root_.id (x :: xs) = floydRecEnc x ++ listBitEnc _root_.id xs := by
  simp [listBitEnc, floydRecEnc, List.append_assoc]

lemma listBitEnc_id_append (xs ys : List (List Bool)) :
    listBitEnc _root_.id (xs ++ ys) = listBitEnc _root_.id xs ++ listBitEnc _root_.id ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listBitEnc_id_cons, ih, List.append_assoc]

lemma listBitEnc_id_replicate_nil (k : ℕ) :
    (listBitEnc _root_.id (List.replicate k ([] : List Bool))).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, listBitEnc_id_cons, List.length_append, recEnc_length,
      List.length_nil, ih]
    omega

lemma listBitEnc_id_even_odd_length (xs : List (List Bool)) :
    (listBitEnc _root_.id (evenElems xs)).length + (listBitEnc _root_.id (oddElems xs)).length =
      (listBitEnc _root_.id xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [evenElems_cons, oddElems_cons, listBitEnc_id_cons, listBitEnc_id_cons,
      List.length_append, List.length_append]
    omega

lemma listBitEnc_id_unshuffle_length (xs : List (List Bool)) :
    (listBitEnc _root_.id (unshuffle xs)).length = (listBitEnc _root_.id xs).length := by
  rw [unshuffle, listBitEnc_id_append, List.length_append, listBitEnc_id_even_odd_length]

lemma listBitEnc_id_interleave_length (xs ys : List (List Bool)) :
    (listBitEnc _root_.id (interleave xs ys)).length =
      (listBitEnc _root_.id xs).length + (listBitEnc _root_.id ys).length := by
  induction xs generalizing ys with
  | nil => simp [interleave, listBitEnc_id_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interleave, listBitEnc_id_nil]
    | cons y ys =>
      simp only [interleave, listBitEnc_id_cons, List.length_append, ih]
      omega

lemma listBitEnc_id_shuffle_length (xs : List (List Bool)) :
    (listBitEnc _root_.id (shuffle xs)).length = (listBitEnc _root_.id xs).length := by
  unfold shuffle
  rw [listBitEnc_id_interleave_length, ← List.length_append, ← listBitEnc_id_append,
      List.take_append_drop]

lemma listBitEnc_id_unshuffle_iter_length (k : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (unshuffle^[k] xs)).length = (listBitEnc _root_.id xs).length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, listBitEnc_id_unshuffle_length]

lemma listBitEnc_id_shuffle_iter_length (k : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (shuffle^[k] xs)).length = (listBitEnc _root_.id xs).length := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, listBitEnc_id_shuffle_length]

lemma listBitEnc_id_pow2Transpose_length (a b : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (pow2Transpose a b xs)).length = (listBitEnc _root_.id xs).length := by
  unfold pow2Transpose
  split_ifs
  · exact listBitEnc_id_unshuffle_iter_length b xs
  · exact listBitEnc_id_shuffle_iter_length a xs

lemma two_mul_length_le_listBitEnc (xs : List (List Bool)) :
    2 * xs.length ≤ (listBitEnc _root_.id xs).length := by
  induction xs with
  | nil => simp [listBitEnc_id_nil]
  | cons x xs ih =>
    rw [listBitEnc_id_cons, List.length_append, recEnc_length, List.length_cons]
    omega

lemma listBitEnc_id_takePad_le (k : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (takePad ([] : List Bool) k xs)).length +
      (listBitEnc _root_.id (xs.drop k)).length ≤
      (listBitEnc _root_.id xs).length + 2 * k := by
  induction k generalizing xs with
  | zero => simp [takePad, listBitEnc_id_nil]
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [takePad, List.drop_nil, listBitEnc_id_cons, recEnc_length, List.length_nil,
        List.length_append]
      have h := ih []
      simp only [List.drop_nil, listBitEnc_id_nil, List.length_nil] at h
      omega
    | cons x xs =>
      simp only [takePad, List.drop_succ_cons, listBitEnc_id_cons, List.length_append]
      have h := ih xs
      omega

lemma listBitEnc_id_padRowsTotal_le (padCols c r : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (padRowsTotal padCols c ([] : List Bool) r xs)).length ≤
      (listBitEnc _root_.id xs).length + 2 * (r * (c + padCols)) := by
  induction r generalizing xs with
  | zero => simp [padRowsTotal, listBitEnc_id_nil]
  | succ r ih =>
    simp only [padRowsTotal, listBitEnc_id_append, List.length_append,
      listBitEnc_id_replicate_nil]
    have h1 := listBitEnc_id_takePad_le c xs
    have h2 := ih (xs.drop c)
    have hmul : (r + 1) * (c + padCols) = r * (c + padCols) + c + padCols := by ring
    omega

lemma listBitEnc_id_padMatTotal_le {r c R C : ℕ} (hr : r ≤ R) (hc : c ≤ C) (xs : List (List Bool)) :
    (listBitEnc _root_.id (padMatTotal r c R C ([] : List Bool) xs)).length ≤
      (listBitEnc _root_.id xs).length + 2 * (R * C) := by
  unfold padMatTotal
  rw [listBitEnc_id_append, List.length_append, listBitEnc_id_replicate_nil]
  have h1 := listBitEnc_id_padRowsTotal_le (C - c) c r xs
  rw [Nat.add_sub_of_le hc] at h1
  have hmul : r * C + (R - r) * C = R * C := by rw [← Nat.add_mul, Nat.add_sub_of_le hr]
  omega

lemma listBitEnc_id_take_le (k : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (xs.take k)).length + (listBitEnc _root_.id (xs.drop k)).length =
      (listBitEnc _root_.id xs).length := by
  rw [← List.length_append, ← listBitEnc_id_append, List.take_append_drop]

lemma listBitEnc_id_unpadRows_le (dropCols r c : ℕ) (xs : List (List Bool)) :
    (listBitEnc _root_.id (unpadRows dropCols r c xs)).length ≤ (listBitEnc _root_.id xs).length := by
  induction c generalizing xs with
  | zero => simp [unpadRows, listBitEnc_id_nil]
  | succ c ih =>
    simp only [unpadRows, listBitEnc_id_append, List.length_append]
    have h1 := listBitEnc_id_take_le r xs
    have h2 : (listBitEnc _root_.id (xs.drop (r + dropCols))).length ≤
        (listBitEnc _root_.id (xs.drop r)).length := by
      have hdrop : xs.drop (r + dropCols) = (xs.drop r).drop dropCols := by
        rw [List.drop_drop]
      rw [hdrop]
      have := listBitEnc_id_take_le dropCols (xs.drop r)
      omega
    have h3 := ih (xs.drop (r + dropCols))
    omega

/-- Pair-reversed list-of-bit-strings encoding: each record sits as `[true, false] ++ doubleBits x.reverse`
in reverse record order (`x_{n-1}` at top, `x_0` at bottom). -/
def revListBitEnc : List (List Bool) → List Bool
  | [] => []
  | x :: xs => revListBitEnc xs ++ ([true, false] ++ doubleBits x.reverse)

lemma revListBitEnc_append (xs ys : List (List Bool)) :
    revListBitEnc (xs ++ ys) = revListBitEnc ys ++ revListBitEnc xs := by
  induction xs with
  | nil => simp [revListBitEnc]
  | cons x xs ih => simp [revListBitEnc, ih, List.append_assoc]

lemma revListBitEnc_length (xs : List (List Bool)) :
    (revListBitEnc xs).length = (listBitEnc _root_.id xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [revListBitEnc, listBitEnc_id_cons, recEnc_length, List.length_append,
      List.length_cons, List.length_nil, doubleBits_length, List.length_reverse, ih]
    omega

lemma revListBitEnc_head_ne_false (xs : List (List Bool)) :
    (revListBitEnc xs).head? ≠ some false := by
  induction xs with
  | nil => simp [revListBitEnc]
  | cons x xs ih =>
    simp only [revListBitEnc]
    cases h : revListBitEnc xs with
    | nil => simp
    | cons b bs =>
      rw [h] at ih
      simpa using ih

/-! ### Binary MSB Evaluation & `Nat.clog 2` Characterization for `encodingNatBool` -/

/-- MSB-first binary evaluation of a bit list starting from accumulator `acc`. -/
def evalMSB (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => evalMSB (2 * acc + if b then 1 else 0) bs

lemma evalMSB_append (acc : ℕ) (u v : List Bool) :
    evalMSB acc (u ++ v) = evalMSB (evalMSB acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih _

lemma evalMSB_eq_shift (acc : ℕ) (bs : List Bool) :
    evalMSB acc bs = acc * 2 ^ bs.length + evalMSB 0 bs := by
  induction bs generalizing acc with
  | nil => simp [evalMSB]
  | cons b bs ih =>
    simp only [evalMSB, List.length_cons]
    rw [ih (2 * acc + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
    rw [pow_succ']
    ring

lemma evalMSB_zero_lt_pow (bs : List Bool) : evalMSB 0 bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalMSB]
  | cons b bs ih =>
    simp only [evalMSB, List.length_cons]
    rw [evalMSB_eq_shift, pow_succ']
    cases b <;> simp <;> omega

lemma evalMSB_zero_eq_zero_iff (bs : List Bool) :
    evalMSB 0 bs = 0 ↔ bs.any _root_.id = false := by
  induction bs with
  | nil => simp [evalMSB]
  | cons b bs ih =>
    simp only [evalMSB, List.any_cons, Bool.or_eq_false_iff, _root_.id]
    rw [evalMSB_eq_shift]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add, true_and]
      exact ih
    | true =>
      have hpos : 0 < 2 ^ bs.length := Nat.pos_of_ne_zero (by positivity)
      simp only [↓reduceIte, mul_zero, zero_add, one_mul, Bool.true_eq_false, false_and, iff_false]
      omega

private lemma encodePosNum_spec (p : PosNum) :
    ∃ rest : List Bool,
      (Computability.encodePosNum p).reverse = true :: rest ∧
      evalMSB 1 rest = (p : ℕ) := by
  induction p with
  | one =>
    refine ⟨[], rfl, rfl⟩
  | bit0 p ih =>
    rcases ih with ⟨rest, hrev, heval⟩
    refine ⟨rest ++ [false], ?_, ?_⟩
    · change (false :: Computability.encodePosNum p).reverse = _
      rw [List.reverse_cons, hrev]; rfl
    · rw [evalMSB_append, heval]
      change 2 * (p : ℕ) + 0 = (PosNum.bit0 p : ℕ)
      simp [PosNum.cast_bit0]; omega
  | bit1 p ih =>
    rcases ih with ⟨rest, hrev, heval⟩
    refine ⟨rest ++ [true], ?_, ?_⟩
    · change (true :: Computability.encodePosNum p).reverse = _
      rw [List.reverse_cons, hrev]; rfl
    · rw [evalMSB_append, heval]
      change 2 * (p : ℕ) + 1 = (PosNum.bit1 p : ℕ)
      simp [PosNum.cast_bit1]; omega

/-- For every `n ≥ 1`, `(encodingNatBool.encode n).reverse` begins with `true` followed by `rest`,
with `evalMSB 1 rest = n` and `Nat.clog 2 n = rest.length + if rest.any id then 1 else 0`! -/
theorem encodeNat_reverse_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ rest : List Bool,
      (encodingNatBool.encode n).reverse = true :: rest ∧
      evalMSB 1 rest = n ∧
      Nat.clog 2 n = rest.length + if rest.any _root_.id then 1 else 0 := by
  have hnum : (n : Num) ≠ Num.zero := by
    intro h
    have h0 : ((n : Num) : ℕ) = 0 := by rw [h]; rfl
    simp at h0; omega
  cases hcast : (n : Num) with
  | zero => exact absurd hcast hnum
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) hcast
      simpa using this.symm
    rcases encodePosNum_spec p with ⟨rest, hrev, heval⟩
    have henc : encodingNatBool.encode n = Computability.encodePosNum p := by
      change Computability.encodeNum (n : Num) = _
      rw [hcast]; rfl
    refine ⟨rest, by rw [henc, hrev], by rw [heval, hp], ?_⟩
    have hn_eq : n = 2 ^ rest.length + evalMSB 0 rest := by
      rw [← hp, ← heval, evalMSB_eq_shift, one_mul]
    have hlt := evalMSB_zero_lt_pow rest
    cases hany : rest.any _root_.id with
    | false =>
      have h0 : evalMSB 0 rest = 0 := (evalMSB_zero_eq_zero_iff rest).mpr hany
      have hpow : n = 2 ^ rest.length := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hpow, Nat.clog_pow 2 rest.length (by decide)]
    | true =>
      have hne0 : evalMSB 0 rest ≠ 0 := by
        intro h0
        have := (evalMSB_zero_eq_zero_iff rest).mp h0
        rw [hany] at this; cases this
      simp only [↓reduceIte]
      apply le_antisymm
      · rw [Nat.clog_le_iff_le_pow (by decide)]
        rw [pow_succ']; omega
      · by_contra hlt_c
        push Not at hlt_c
        have hle : Nat.clog 2 n ≤ rest.length := by omega
        have hle2 : n ≤ 2 ^ rest.length := (Nat.clog_le_iff_le_pow (by decide)).mp hle
        omega

lemma encodeNat_zero : encodingNatBool.encode 0 = [] := rfl

lemma encodeNat_length_le (n : ℕ) : (encodingNatBool.encode n).length ≤ n := by
  cases n with
  | zero => simp [encodeNat_zero]
  | succ n =>
    rcases encodeNat_reverse_spec (n := n + 1) (by omega) with ⟨rest, hrev, heval, _⟩
    have hlen : (encodingNatBool.encode (n + 1)).length = rest.length + 1 := by
      have := congrArg List.length hrev
      simpa using this
    have hn_eq : n + 1 = 2 ^ rest.length + evalMSB 0 rest := by
      rw [← heval, evalMSB_eq_shift, one_mul]
    have hpow : rest.length + 1 ≤ 2 ^ rest.length := Nat.lt_two_pow_self
    omega

lemma pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · decide
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt
    have hcpos : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hc0 : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (b := 2) (by decide) n
      rw [hc0] at hle; omega
    have hsucc : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 := by
      rw [Nat.pred_eq_sub_one]; omega
    rw [hsucc, pow_succ']
    omega

lemma clog_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide) (n + 1))

lemma clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  cases n with
  | zero => simp
  | succ n =>
    have := Nat.lt_two_pow_self (n := n + 1)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt this)

end PureSpec

/-! ## Section 2: Polymorphic `StackProg` Record & Unary Primitives -/

section StackPrimitives

/-- Shared 48-state register for all Floyd stack programs:
`(slot, looping, flag1, flag2, flag3)`. -/
abbrev Passσ := Option Bool × Bool × Bool × Bool × Bool

def passInit : Passσ := (none, false, false, false, false)

def passSl : Slot Passσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

variable {K P : Type} [DecidableEq K] [Fintype K]
variable {k₀ k₁ : K} {body : P → Prog P (fun _ : K => Bool) Passσ}

/-- Uniform `storeWorkSpace` helper: updating two distinct working stacks preserving their total
length preserves `storeWorkSpace`. -/
lemma storeWorkSpace_update_two_le (s : Store (fun _ : K => Bool) Passσ) (v : Passσ)
    {kA kB : K} (hne : kA ≠ kB) (lA lB : List Bool)
    (hA0 : kA ≠ k₀) (hA1 : kA ≠ k₁) (hB0 : kB ≠ k₀) (hB1 : kB ≠ k₁)
    (hsum : lA.length + lB.length ≤ (s.stk kA).length + (s.stk kB).length) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update (Function.update s.stk kA lA) kB lB⟩ ≤
      storeWorkSpace k₀ k₁ s := by
  have h1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hA0 hA1 lA
  let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kA lA⟩
  have h2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hB0 hB1 lB
  have hs1B : s1.stk kB = s.stk kB := Function.update_of_ne (Ne.symm hne) lA s.stk
  rw [hs1B] at h2
  dsimp only [s1] at h1 h2
  omega

/-! ### Primitive 1: `popPairProg` -/

/-- Pop `doubleBits l ++ [true, false]` from `src`, pushing `l` (reversed) onto `dst`. -/
def popPairAct (src dst : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v o => (v.1, v.2.1, v.2.2.1, o.getD true, v.2.2.2.2))
    (.pop src (fun v o => (o, !v.2.2.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2))
      (.branch (fun v => v.2.1)
        (.push dst (fun v => v.1.getD false)
          (.load (fun _ => (none, true, false, false, false)) .done))
        (.load (fun _ => passInit) .done)))

def popPairProg (src dst : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.load (fun _ => (none, true, false, false, false)) .done))
       (.loop (fun v => v.2.1) (.act (popPairAct src dst)))

omit [DecidableEq K] [Fintype K] in
lemma popPairProg_noPush (src dst k : K) (hne : dst ≠ k) :
    (popPairProg (P := P) src dst).noPush k :=
  ⟨trivial, ⟨⟨hne, trivial⟩, trivial⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma popPairProg_noPop (src dst k : K) (hne : src ≠ k) :
    (popPairProg (P := P) src dst).noPop k :=
  ⟨trivial, ⟨hne, ⟨hne, ⟨trivial, trivial⟩⟩⟩⟩

theorem popPairProg_spec (src dst : K) (hne : src ≠ dst)
    (s : Store (fun _ : K => Bool) Passσ)
    (l rest : List Bool) (hsrc : s.stk src = doubleBits l ++ [true, false] ++ rest) :
    RunsWithin k₀ k₁ body (popPairProg src dst) s
      (2 * l.length + 4) 0
      (storeWorkSpace k₀ k₁ s + if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else l.length)
      ⟨passInit, Function.update (Function.update s.stk src rest) dst (l.reverse ++ s.stk dst)⟩ := by
  set extra : ℕ := if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else l.length
  set S : ℕ := storeWorkSpace k₀ k₁ s + extra
  have hws_bd : ∀ (v : Passσ) (rem acc : List Bool),
      2 * rem.length + 2 + rest.length ≤ (s.stk src).length →
      rem.length + acc.length ≤ l.length →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src (doubleBits rem ++ [true, false] ++ rest))
          dst (acc ++ s.stk dst)⟩ ≤ S := by
    intro v rem acc hrem hacc
    let s1 : Store (fun _ : K => Bool) Passσ :=
      ⟨v, Function.update s.stk src (doubleBits rem ++ [true, false] ++ rest)⟩
    have hlen1 : (doubleBits rem ++ [true, false] ++ rest).length = 2 * rem.length + 2 + rest.length := by
      simp [doubleBits_length]; omega
    have hs1d : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hw2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (acc ++ s.stk dst)⟩ =
          storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 v _
        · exact storeWorkSpace_update_k1 s1 v _
      have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
        storeWorkSpace_update_of_le s v src _ (by omega)
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (acc ++ s.stk dst)⟩ ≤ S
      rw [hw2]; omega
    · push Not at hdst_io
      have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2 (acc ++ s.stk dst)
      rw [hs1d, List.length_append] at hw2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hw1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2
          (doubleBits rem ++ [true, false] ++ rest)
        have hsrclen : (s.stk src).length = 2 * l.length + 2 + rest.length := by
          rw [hsrc]; simp [doubleBits_length]; omega
        dsimp only [s1] at hw1 hw2
        omega
      · have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
          storeWorkSpace_update_of_le s v src _ (by omega)
        have hex : extra = l.length := by
          dsimp [extra]
          have hcond : ¬ ((src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁) := fun h => by
            rcases h with h | h | h
            · exact hsrc_w h
            · exact hdst_io.1 h
            · exact hdst_io.2 h
          simp [hcond]
        dsimp only [s1, S] at hw1 hw2 ⊢
        omega
  have hws_end : storeWorkSpace k₀ k₁
      ⟨passInit, Function.update (Function.update s.stk src rest) dst (l.reverse ++ s.stk dst)⟩ ≤ S := by
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨passInit, Function.update s.stk src rest⟩
    have hs1d : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    have hsrclen : (s.stk src).length = 2 * l.length + 2 + rest.length := by
      rw [hsrc]; simp [doubleBits_length]; omega
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hw2 : storeWorkSpace k₀ k₁ ⟨passInit, Function.update s1.stk dst (l.reverse ++ s.stk dst)⟩ =
          storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 passInit _
        · exact storeWorkSpace_update_k1 s1 passInit _
      have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
        storeWorkSpace_update_of_le s passInit src rest (by omega)
      change storeWorkSpace k₀ k₁ ⟨passInit, Function.update s1.stk dst (l.reverse ++ s.stk dst)⟩ ≤ S
      rw [hw2]; omega
    · push Not at hdst_io
      have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 passInit hdst_io.1 hdst_io.2 (l.reverse ++ s.stk dst)
      rw [hs1d, List.length_append, List.length_reverse] at hw2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hw1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s passInit hsrc_w.1 hsrc_w.2 rest
        dsimp only [s1] at hw1 hw2; omega
      · have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
          storeWorkSpace_update_of_le s passInit src rest (by omega)
        have hex : extra = l.length := by
          dsimp [extra]
          have hcond : ¬ ((src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁) := fun h => by
            rcases h with h | h | h
            · exact hsrc_w h
            · exact hdst_io.1 h
            · exact hdst_io.2 h
          simp [hcond]
        dsimp only [s1, S] at hw1 hw2 ⊢; omega
  have hloop : ∀ (rem acc : List Bool), rem.length + acc.length ≤ l.length →
      rem.reverse ++ acc = l.reverse →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (popPairAct src dst)))
        ⟨(none, true, false, false, false),
          Function.update (Function.update s.stk src (doubleBits rem ++ [true, false] ++ rest))
            dst (acc ++ s.stk dst)⟩
        (2 * rem.length + 3) 0 S
        ⟨passInit, Function.update (Function.update s.stk src rest) dst (l.reverse ++ s.stk dst)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc hlen happ
      simp only [List.reverse_nil, List.nil_append] at happ
      subst happ
      let stIn : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, false, false, false),
          Function.update (Function.update s.stk src ([true, false] ++ rest)) dst (l.reverse ++ s.stk dst)⟩
      let stOut : Store (fun _ : K => Bool) Passσ :=
        ⟨passInit, Function.update (Function.update s.stk src rest) dst (l.reverse ++ s.stk dst)⟩
      have hrun : (popPairAct src dst).run stIn = stOut := by
        simp only [popPairAct, Action.run, stIn, Function.update_of_ne hne, Function.update_self,
          List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjs : j = src
        · subst j; simp [Function.update, hne]
        · by_cases hjd : j = dst
          · subst j; simp [Function.update, Ne.symm hne]
          · simp [Function.update, hjs, hjd]
      have hwsIn : storeWorkSpace k₀ k₁ stIn ≤ S := by
        have hsrclen : (s.stk src).length = 2 * l.length + 2 + rest.length := by
          rw [hsrc]; simp [doubleBits_length]; omega
        simpa [stIn, doubleBits] using hws_bd (none, true, false, false, false) [] l.reverse (by omega) (by simp)
      have r1 : RunsWithin k₀ k₁ body (.act (popPairAct src dst)) stIn 1 0 S stOut := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hrun]; exact hws_end)
      have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (popPairAct src dst))) stOut 1 0 S stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws_end
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hlen happ
      let stIn : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, false, false, false),
          Function.update (Function.update s.stk src (false :: b :: (doubleBits bs ++ [true, false] ++ rest)))
            dst (acc ++ s.stk dst)⟩
      let stNext : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, false, false, false),
          Function.update (Function.update s.stk src (doubleBits bs ++ [true, false] ++ rest))
            dst ((b :: acc) ++ s.stk dst)⟩
      have hrun : (popPairAct src dst).run stIn = stNext := by
        simp only [popPairAct, Action.run, stIn, Function.update_of_ne hne, Function.update_self,
          List.head?_cons, Option.getD_some, List.tail_cons, Bool.not_false, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hsrclen : (s.stk src).length = 2 * l.length + 2 + rest.length := by
        rw [hsrc]; simp [doubleBits_length]; omega
      have hwsIn : storeWorkSpace k₀ k₁ stIn ≤ S := by
        simpa [stIn, doubleBits, List.cons_append] using
          hws_bd (none, true, false, false, false) (b :: bs) acc (by simp at hlen ⊢; omega) hlen
      have hwsNext : storeWorkSpace k₀ k₁ stNext ≤ S :=
        hws_bd (none, true, false, false, false) bs (b :: acc) (by simp at hlen ⊢; omega) (by simp at hlen ⊢; omega)
      have r1 : RunsWithin k₀ k₁ body (.act (popPairAct src dst)) stIn 1 0 S stNext := by
        rw [← hrun]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hrun]; exact hwsNext)
      have rRest := ih (b :: acc) (by simp at hlen ⊢; omega) (by simpa [List.reverse_cons, List.append_assoc] using happ)
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s1 : Store (fun _ : K => Bool) Passσ := ⟨(none, true, false, false, false), s.stk⟩
  have r0 : RunsWithin k₀ k₁ body (.act (.load (fun _ => (none, true, false, false, false)) .done))
      s 1 0 S s1 :=
    RunsWithin.act_le _ s (by omega) (by change storeWorkSpace k₀ k₁ s1 ≤ S; rw [storeWorkSpace_withVar]; omega)
  have hs1_eq : s1 = ⟨(none, true, false, false, false),
      Function.update (Function.update s.stk src (doubleBits l ++ [true, false] ++ rest))
        dst ([] ++ s.stk dst)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst j; simp [Function.update]
    · by_cases hjs : j = src
      · subst j; simp [Function.update, hsrc, hne]
      · simp [Function.update, hjd, hjs]
  have rL := hloop l [] (by simp) (by simp)
  rw [← hs1_eq] at rL
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

/-! ### Primitive 2: `unshufflePassProg` -/

/-- One 2-bit step of unshuffle split: pops `(b0, b1)` from `kCur` and pushes `b0, b1` onto
`kEven` (`parity = false`) or `kOdd` (`parity = true`), flipping `parity` when `b0 = true`. -/
def unshSplitAct (kCur kEven kOdd : K) : Action (fun _ : K => Bool) Passσ :=
  .pop kCur (fun v o => match o with
      | none => (none, false, v.2.2.1, false, false)
      | some b0 => (none, true, v.2.2.1, b0, false))
    (.branch (fun v => v.2.1)
      (.pop kCur (fun v o => (o, true, v.2.2.1, v.2.2.2.1, false))
        (.branch (fun v => v.2.2.1)
          (.push kOdd (fun v => v.2.2.2.1)
            (.push kOdd (fun v => v.1.getD false)
              (.load (fun v => (none, true, xor v.2.2.1 v.2.2.2.1, false, false)) .done)))
          (.push kEven (fun v => v.2.2.2.1)
            (.push kEven (fun v => v.1.getD false)
              (.load (fun v => (none, true, xor v.2.2.1 v.2.2.2.1, false, false)) .done)))))
      .done)

/-- Complete in-place perfect unshuffle pass on working stack `kCur` using clean scratch stacks
`kEven, kOdd` (all three pairwise distinct working stacks). -/
def unshufflePassProg (kCur kEven kOdd : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.load (fun _ => (none, true, false, false, false)) .done))
  (.seq (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
  (.seq (.act (.load (fun _ => passInit) .done))
  (.seq (transferMapStackProg kOdd kCur _root_.id passSl)
        (transferMapStackProg kEven kCur _root_.id passSl))))

omit [DecidableEq K] [Fintype K] in
lemma unshufflePassProg_noPush (kCur kEven kOdd k : K)
    (h1 : kCur ≠ k) (h2 : kEven ≠ k) (h3 : kOdd ≠ k) :
    (unshufflePassProg (P := P) kCur kEven kOdd).noPush k :=
  ⟨trivial, ⟨⟨⟨⟨h3, ⟨h3, trivial⟩⟩, ⟨h2, ⟨h2, trivial⟩⟩⟩, trivial⟩,
    ⟨trivial, ⟨transferMapStackProg_noPush _ _ _ h1 _ _,
      transferMapStackProg_noPush _ _ _ h1 _ _⟩⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma unshufflePassProg_noPop (kCur kEven kOdd k : K)
    (h1 : kCur ≠ k) (h2 : kEven ≠ k) (h3 : kOdd ≠ k) :
    (unshufflePassProg (P := P) kCur kEven kOdd).noPop k :=
  ⟨trivial, ⟨⟨h1, ⟨⟨h1, ⟨trivial, trivial⟩⟩, trivial⟩⟩,
    ⟨trivial, ⟨transferMapStackProg_noPop _ _ _ h3 _ _,
      transferMapStackProg_noPop _ _ _ h2 _ _⟩⟩⟩⟩

private lemma storeWorkSpace_update3_eq (s : Store (fun _ : K => Bool) Passσ) (v : Passσ)
    {k1 k2 k3 : K} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (h10 : k1 ≠ k₀) (h11 : k1 ≠ k₁) (h20 : k2 ≠ k₀) (h21 : k2 ≠ k₁) (h30 : k3 ≠ k₀) (h31 : k3 ≠ k₁)
    (l1 l2 l3 : List Bool)
    (hsum : l1.length + l2.length + l3.length = (s.stk k1).length + (s.stk k2).length + (s.stk k3).length) :
    storeWorkSpace k₀ k₁ ⟨v, Function.update (Function.update (Function.update s.stk k1 l1) k2 l2) k3 l3⟩ =
      storeWorkSpace k₀ k₁ s := by
  have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v h10 h11 l1
  let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk k1 l1⟩
  have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v h20 h21 l2
  let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk k2 l2⟩
  have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 v h30 h31 l3
  have e2 : s1.stk k2 = s.stk k2 := Function.update_of_ne (Ne.symm h12) l1 s.stk
  have e3 : s2.stk k3 = s.stk k3 := by
    simp [s2, s1, Function.update_of_ne (Ne.symm h23), Function.update_of_ne (Ne.symm h13)]
  rw [e2] at w2; rw [e3] at w3
  dsimp only [s1, s2] at w1 w2 w3
  omega

theorem unshufflePassProg_spec (kCur kEven kOdd : K)
    (hCE : kCur ≠ kEven) (hCO : kCur ≠ kOdd) (hEO : kEven ≠ kOdd)
    (hC0 : kCur ≠ k₀) (hC1 : kCur ≠ k₁) (hE0 : kEven ≠ k₀) (hE1 : kEven ≠ k₁)
    (hO0 : kOdd ≠ k₀) (hO1 : kOdd ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ)
    (xs : List (List Bool))
    (hCur : s.stk kCur = listBitEnc _root_.id xs) (hEven : s.stk kEven = []) (hOdd : s.stk kOdd = []) :
    RunsWithin k₀ k₁ body (unshufflePassProg kCur kEven kOdd) s
      (4 * (listBitEnc _root_.id xs).length + 13) 0 (storeWorkSpace k₀ k₁ s)
      ⟨passInit, Function.update s.stk kCur (listBitEnc _root_.id (unshuffle xs))⟩ := by
  set L := (listBitEnc _root_.id xs).length
  set S := storeWorkSpace k₀ k₁ s
  let mkS : Passσ → List Bool → List Bool → List Bool → Store (fun _ : K => Bool) Passσ :=
    fun v lC lE lO => ⟨v, Function.update (Function.update (Function.update s.stk kCur lC) kEven lE) kOdd lO⟩
  have hws_mkS : ∀ v lC lE lO, lC.length + lE.length + lO.length = L →
      storeWorkSpace k₀ k₁ (mkS v lC lE lO) = S := by
    intro v lC lE lO hlen
    exact storeWorkSpace_update3_eq s v hCE hCO hEO hC0 hC1 hE0 hE1 hO0 hO1 lC lE lO
      (by rw [hCur, hEven, hOdd]; simpa [L] using hlen)
  -- Helper: executing `unshSplitAct` across one record `floydRecEnc x` pushes `(floydRecEnc x).reverse`
  -- onto `kEven` (if `par = false`) or `kOdd` (if `par = true`) and flips `par`!
  have hrec : ∀ (par : Bool) (x : List Bool) (rest lE lO : List Bool),
      (floydRecEnc x ++ rest).length + lE.length + lO.length = L →
      ∀ (u : Store (fun _ : K => Bool) Passσ) (T' : ℕ),
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
          (mkS (none, true, !par, false, false) rest
            (if par then lE else (floydRecEnc x).reverse ++ lE)
            (if par then (floydRecEnc x).reverse ++ lO else lO))
          T' 0 S u →
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
          (mkS (none, true, par, false, false) (floydRecEnc x ++ rest) lE lO)
          (2 * x.length + 2 + T') 0 S u := by
    intro par x rest
    -- Generalize prefix `doubleBits y ++ [true, false]` by induction on `y`:
    have hgen : ∀ (y : List Bool) (lE lO : List Bool),
        (doubleBits y ++ [true, false] ++ rest).length + lE.length + lO.length = L →
        ∀ (u : Store (fun _ : K => Bool) Passσ) (T' : ℕ),
          RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
            (mkS (none, true, !par, false, false) rest
              (if par then lE else (doubleBits y ++ [true, false]).reverse ++ lE)
              (if par then (doubleBits y ++ [true, false]).reverse ++ lO else lO))
            T' 0 S u →
          RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
            (mkS (none, true, par, false, false) (doubleBits y ++ [true, false] ++ rest) lE lO)
            (2 * y.length + 2 + T') 0 S u := by
      intro y
      induction y with
      | nil =>
        intro lE lO hlen u T' hcont
        let stIn := mkS (none, true, par, false, false) ([true, false] ++ rest) lE lO
        let stOut := mkS (none, true, !par, false, false) rest
          (if par then lE else [false, true] ++ lE)
          (if par then [false, true] ++ lO else lO)
        have hstep : (unshSplitAct kCur kEven kOdd).run stIn = stOut := by
          simp only [unshSplitAct, Action.run, stIn, mkS, Function.update_of_ne hCO,
            Function.update_of_ne hCE, Function.update_self, List.cons_append, List.head?_cons,
            List.tail_cons, Option.getD_some, Bool.xor_true, ↓reduceIte]
          cases par with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j
            by_cases hjO : j = kOdd
            · subst j; simp [Function.update, Ne.symm hCO, Ne.symm hEO]
            · by_cases hjE : j = kEven
              · subst j; simp [Function.update, Ne.symm hCE, hEO]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, hCE, hCO]
                · simp [Function.update, hjO, hjE, hjC]
          | true =>
            simp only [↓reduceIte, Bool.not_true]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j
            by_cases hjO : j = kOdd
            · subst j; simp [Function.update, Ne.symm hCO]
            · by_cases hjE : j = kEven
              · subst j; simp [Function.update, Ne.symm hCE, hEO]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, hCE, hCO]
                · simp [Function.update, hjO, hjE, hjC]
        have hwsIn : storeWorkSpace k₀ k₁ stIn = S := hws_mkS _ _ _ _ (by simpa [doubleBits] using hlen)
        have hwsOut : storeWorkSpace k₀ k₁ stOut = S := by
          apply hws_mkS
          cases par <;> (simp [doubleBits] at hlen ⊢; omega)
        have r1 : RunsWithin k₀ k₁ body (.act (unshSplitAct kCur kEven kOdd)) stIn 1 0 S stOut := by
          rw [← hstep]; exact RunsWithin.act_le _ stIn (le_of_eq hwsIn) (by rw [hstep]; exact le_of_eq hwsOut)
        have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 (by simpa [doubleBits, stOut] using hcont)
        simpa [doubleBits, stIn] using rAll.mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      | cons b bs ih =>
        intro lE lO hlen u T' hcont
        let stIn := mkS (none, true, par, false, false) (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) lE lO
        let lE' := if par then lE else b :: false :: lE
        let lO' := if par then b :: false :: lO else lO
        let stNext := mkS (none, true, par, false, false) (doubleBits bs ++ [true, false] ++ rest) lE' lO'
        have hstep : (unshSplitAct kCur kEven kOdd).run stIn = stNext := by
          simp only [unshSplitAct, Action.run, stIn, mkS, Function.update_of_ne hCO,
            Function.update_of_ne hCE, Function.update_self, List.head?_cons, List.tail_cons,
            Option.getD_some, Bool.xor_false, ↓reduceIte]
          cases par with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j
            by_cases hjO : j = kOdd
            · subst j; simp [lO', Function.update, Ne.symm hCO, Ne.symm hEO]
            · by_cases hjE : j = kEven
              · subst j; simp [lE', Function.update, Ne.symm hCE, hEO]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, hCE, hCO]
                · simp [Function.update, hjO, hjE, hjC]
          | true =>
            simp only [↓reduceIte]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j
            by_cases hjO : j = kOdd
            · subst j; simp [lO', Function.update, Ne.symm hCO]
            · by_cases hjE : j = kEven
              · subst j; simp [lE', Function.update, Ne.symm hCE, hEO]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, hCE, hCO]
                · simp [Function.update, hjO, hjE, hjC]
        have hwsIn : storeWorkSpace k₀ k₁ stIn = S := hws_mkS _ _ _ _ (by simpa [doubleBits, List.cons_append] using hlen)
        have hlenNext : (doubleBits bs ++ [true, false] ++ rest).length + lE'.length + lO'.length = L := by
          cases par <;> (simp [lE', lO', doubleBits] at hlen ⊢; omega)
        have hwsNext : storeWorkSpace k₀ k₁ stNext = S := hws_mkS _ _ _ _ hlenNext
        have r1 : RunsWithin k₀ k₁ body (.act (unshSplitAct kCur kEven kOdd)) stIn 1 0 S stNext := by
          rw [← hstep]; exact RunsWithin.act_le _ stIn (le_of_eq hwsIn) (by rw [hstep]; exact le_of_eq hwsNext)
        have hcont' : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
            (mkS (none, true, !par, false, false) rest
              (if par then lE' else (doubleBits bs ++ [true, false]).reverse ++ lE')
              (if par then (doubleBits bs ++ [true, false]).reverse ++ lO' else lO'))
            T' 0 S u := by
          cases par with
          | false =>
            simpa [lE', lO', doubleBits, List.reverse_cons, List.append_assoc] using hcont
          | true =>
            simpa [lE', lO', doubleBits, List.reverse_cons, List.append_assoc] using hcont
        have rRest := ih lE' lO' hlenNext u T' hcont'
        have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest
        simpa [doubleBits, List.cons_append, stIn] using rAll.mono (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    intro lE lO hlen u T' hcont
    simpa [floydRecEnc, List.append_assoc] using hgen x lE lO (by simpa [floydRecEnc, List.append_assoc] using hlen) u T' hcont
  -- Now induct over `ys : List (List Bool)` with generalized `par : Bool`!
  have hsplit : ∀ (ys : List (List Bool)) (par : Bool) (lE lO : List Bool),
      (listBitEnc _root_.id ys).length + lE.length + lO.length = L →
      ∃ parEnd : Bool,
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
          (mkS (none, true, par, false, false) (listBitEnc _root_.id ys) lE lO)
          ((listBitEnc _root_.id ys).length + 3) 0 S
          (mkS (none, false, parEnd, false, false) []
            ((listBitEnc _root_.id (if par then oddElems ys else evenElems ys)).reverse ++ lE)
            ((listBitEnc _root_.id (if par then evenElems ys else oddElems ys)).reverse ++ lO)) := by
    intro ys
    induction ys with
    | nil =>
      intro par lE lO hlen
      refine ⟨par, ?_⟩
      let stIn := mkS (none, true, par, false, false) [] lE lO
      let stOut := mkS (none, false, par, false, false) [] lE lO
      have hstep : (unshSplitAct kCur kEven kOdd).run stIn = stOut := by
        simp only [unshSplitAct, Action.run, stIn, mkS, Function.update_of_ne hCO,
          Function.update_of_ne hCE, Function.update_self, List.head?_nil, List.tail_nil,
          Bool.false_eq_true, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjO : j = kOdd
        · subst j; simp [Function.update, Ne.symm hCO]
        · by_cases hjE : j = kEven
          · subst j; simp [Function.update, Ne.symm hCE, hEO]
          · by_cases hjC : j = kCur
            · subst j; simp [Function.update, hCE, hCO]
            · simp [Function.update, hjO, hjE, hjC]
      have hwsIn : storeWorkSpace k₀ k₁ stIn = S := hws_mkS _ _ _ _ (by simpa [listBitEnc_id_nil] using hlen)
      have hwsOut : storeWorkSpace k₀ k₁ stOut = S := hws_mkS _ _ _ _ (by simpa [listBitEnc_id_nil] using hlen)
      have r1 : RunsWithin k₀ k₁ body (.act (unshSplitAct kCur kEven kOdd)) stIn 1 0 S stOut := by
        rw [← hstep]; exact RunsWithin.act_le _ stIn (le_of_eq hwsIn) (by rw [hstep]; exact le_of_eq hwsOut)
      have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd))) stOut 1 0 S stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (le_of_eq hwsOut)
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2
      cases par <;> simpa [listBitEnc_id_nil, evenElems, oddElems, stIn, stOut, List.reverse_nil,
        List.nil_append] using rAll.mono (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons x ys ih =>
      intro par lE lO hlen
      let lE' := if par then lE else (floydRecEnc x).reverse ++ lE
      let lO' := if par then (floydRecEnc x).reverse ++ lO else lO
      have hlen' : (listBitEnc _root_.id ys).length + lE'.length + lO'.length = L := by
        rw [listBitEnc_id_cons, List.length_append] at hlen
        cases par <;> (simp [lE', lO']; omega)
      rcases ih (!par) lE' lO' hlen' with ⟨parEnd, hrest⟩
      refine ⟨parEnd, ?_⟩
      have hrun := hrec par x (listBitEnc _root_.id ys) lE lO (by simpa [listBitEnc_id_cons] using hlen) _ _ hrest
      have htime : 2 * x.length + 2 + ((listBitEnc _root_.id ys).length + 3) =
          (listBitEnc _root_.id (x :: ys)).length + 3 := by
        rw [listBitEnc_id_cons, List.length_append, recEnc_length]; omega
      rw [htime] at hrun
      cases par with
      | false =>
        simpa [lE', lO', evenElems_cons, oddElems_cons, listBitEnc_id_cons, List.reverse_append,
          List.append_assoc] using hrun
      | true =>
        simpa [lE', lO', evenElems_cons, oddElems_cons, listBitEnc_id_cons, List.reverse_append,
          List.append_assoc] using hrun
  -- Assemble all 5 stages of `unshufflePassProg`!
  let s1 := mkS (none, true, false, false, false) (listBitEnc _root_.id xs) [] []
  have hs1_eq : s1 = ⟨(none, true, false, false, false), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjO : j = kOdd
    · subst j; simp [hOdd, Function.update]
    · by_cases hjE : j = kEven
      · subst j; simp [hEven, Function.update, hjO]
      · by_cases hjC : j = kCur
        · subst j; simp [hCur, Function.update, hjO, hjE]
        · simp [Function.update, hjO, hjE, hjC]
  have r0 : RunsWithin k₀ k₁ body (.act (.load (fun _ => (none, true, false, false, false)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s le_rfl (by
      change storeWorkSpace k₀ k₁ ⟨(none, true, false, false, false), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar])
  rcases hsplit xs false [] [] (by simp [L]) with ⟨parEnd, r1⟩
  let s2 := mkS (none, false, parEnd, false, false) []
    (listBitEnc _root_.id (evenElems xs)).reverse (listBitEnc _root_.id (oddElems xs)).reverse
  have r1' : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (unshSplitAct kCur kEven kOdd)))
      s1 (L + 3) 0 S s2 := by simpa [s1, s2, L] using r1
  let s3 := mkS passInit []
    (listBitEnc _root_.id (evenElems xs)).reverse (listBitEnc _root_.id (oddElems xs)).reverse
  have hws2 : storeWorkSpace k₀ k₁ s2 = S := by
    apply hws_mkS; simp [listBitEnc_id_even_odd_length, L]
  have hws3 : storeWorkSpace k₀ k₁ s3 = S := by
    apply hws_mkS; simp [listBitEnc_id_even_odd_length, L]
  have r2 : RunsWithin k₀ k₁ body (.act (.load (fun _ => passInit) .done)) s2 1 0 S s3 :=
    RunsWithin.act_le _ s2 (le_of_eq hws2) (le_of_eq hws3)
  let s4 := mkS passInit (listBitEnc _root_.id (oddElems xs))
    (listBitEnc _root_.id (evenElems xs)).reverse []
  have r3 : RunsWithin k₀ k₁ body (transferMapStackProg kOdd kCur _root_.id passSl)
      s3 (2 * (listBitEnc _root_.id (oddElems xs)).length + 2) 0 S s4 := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kOdd kCur (Ne.symm hCO) _root_.id passSl s3
    have hcond : (kOdd ≠ k₀ ∧ kOdd ≠ k₁) ∨ kCur = k₀ ∨ kCur = k₁ := .inl ⟨hO0, hO1⟩
    have hlen : (s3.stk kOdd).length = (listBitEnc _root_.id (oddElems xs)).length := by
      simp [s3, mkS]
    simp only [hcond, ↓reduceIte, add_zero, hws3, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s3, s4, mkS]
    funext j
    by_cases hjO : j = kOdd
    · subst j; simp [Function.update, Ne.symm hCO]
    · by_cases hjE : j = kEven
      · subst j; simp [Function.update, Ne.symm hCE, hjO]
      · by_cases hjC : j = kCur
        · subst j; simp [Function.update, hCE, hCO]
        · simp [Function.update, hjO, hjE, hjC]
  have hws4 : storeWorkSpace k₀ k₁ s4 = S := by
    apply hws_mkS; simp [listBitEnc_id_even_odd_length, L, Nat.add_comm]
  let s5 : Store (fun _ : K => Bool) Passσ :=
    ⟨passInit, Function.update s.stk kCur (listBitEnc _root_.id (unshuffle xs))⟩
  have r4 : RunsWithin k₀ k₁ body (transferMapStackProg kEven kCur _root_.id passSl)
      s4 (2 * (listBitEnc _root_.id (evenElems xs)).length + 2) 0 S s5 := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kEven kCur (Ne.symm hCE) _root_.id passSl s4
    have hcond : (kEven ≠ k₀ ∧ kEven ≠ k₁) ∨ kCur = k₀ ∨ kCur = k₁ := .inl ⟨hE0, hE1⟩
    have hlen : (s4.stk kEven).length = (listBitEnc _root_.id (evenElems xs)).length := by
      simp [s4, mkS, hEO]
    simp only [hcond, ↓reduceIte, add_zero, hws4, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s4, s5, mkS]
    funext j
    by_cases hjO : j = kOdd
    · subst j; simp [hOdd, Function.update, Ne.symm hCO, Ne.symm hEO]
    · by_cases hjE : j = kEven
      · subst j; simp [hEven, Function.update, Ne.symm hCE]
      · by_cases hjC : j = kCur
        · subst j; simp [unshuffle, listBitEnc_id_append, Function.update, hCE, hCO, hEO]
        · simp [Function.update, hjO, hjE, hjC]
  have hlen_eo := listBitEnc_id_even_odd_length xs
  exact (r0.seq (r1'.seq (r2.seq (r3.seq r4)))).mono (by omega) (by simp) (by simp)

/-! ### Primitive 3: `popRevRecProg` -/

/-- Pop one pair-reversed record `[true, false] ++ doubleBits x.reverse` from `src` and prepend
`floydRecEnc x` onto `dst`, preserving `v.2.2`. -/
def popRevRecHeadAct (src dst : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v _ => v)
    (.pop src (fun v _ => v)
      (.push dst (fun _ => false)
        (.push dst (fun _ => true)
          (.peek src (fun v o => (none, o == some false, v.2.2)) .done))))

def popRevRecBodyAct (src dst : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v _ => v)
    (.pop src (fun v o => (o, v.2.1, v.2.2))
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun _ => false)
          (.peek src (fun v o => (none, o == some false, v.2.2)) .done))))

def popRevRecProg (src dst : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (popRevRecHeadAct src dst))
       (.loop (fun v => v.2.1) (.act (popRevRecBodyAct src dst)))

omit [DecidableEq K] [Fintype K] in
lemma popRevRecProg_noPush (src dst k : K) (hne : dst ≠ k) :
    (popRevRecProg (P := P) src dst).noPush k :=
  ⟨⟨hne, ⟨hne, trivial⟩⟩, ⟨hne, ⟨hne, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma popRevRecProg_noPop (src dst k : K) (hne : src ≠ k) :
    (popRevRecProg (P := P) src dst).noPop k :=
  ⟨⟨hne, ⟨hne, trivial⟩⟩, ⟨hne, ⟨hne, trivial⟩⟩⟩

private lemma doubleBits_append (u v : List Bool) :
    doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]

theorem popRevRecProg_spec (src dst : K) (hne : src ≠ dst)
    (hS0 : src ≠ k₀) (hS1 : src ≠ k₁) (hD0 : dst ≠ k₀) (hD1 : dst ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ)
    (x tail : List Bool) (htail : tail.head? ≠ some false)
    (hsrc : s.stk src = [true, false] ++ doubleBits x.reverse ++ tail) :
    RunsWithin k₀ k₁ body (popRevRecProg src dst) s
      (2 * x.length + 2) 0 (storeWorkSpace k₀ k₁ s)
      ⟨(none, false, s.var.2.2),
        Function.update (Function.update s.stk src tail) dst (floydRecEnc x ++ s.stk dst)⟩ := by
  set S := storeWorkSpace k₀ k₁ s
  let f22 := s.var.2.2
  have hws_pair : ∀ (v : Passσ) (rem acc : List Bool),
      rem.length + acc.length = (s.stk src).length + (s.stk dst).length →
      storeWorkSpace k₀ k₁ ⟨v, Function.update (Function.update s.stk src rem) dst acc⟩ = S := by
    intro v rem acc hlen
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hS0 hS1 rem
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk src rem⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hD0 hD1 acc
    have e : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) rem s.stk
    rw [e] at w2; dsimp only [s1] at w1 w2; omega
  have hloop : ∀ (rem acc : List Bool),
      doubleBits rem.reverse ++ acc = floydRecEnc x →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (popRevRecBodyAct src dst)))
        ⟨(none, (doubleBits rem ++ tail).head? == some false, f22),
          Function.update (Function.update s.stk src (doubleBits rem ++ tail)) dst (acc ++ s.stk dst)⟩
        (2 * rem.length + 1) 0 S
        ⟨(none, false, f22),
          Function.update (Function.update s.stk src tail) dst (floydRecEnc x ++ s.stk dst)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc happ
      simp only [List.reverse_nil, doubleBits, List.nil_append] at happ
      subst happ
      have hhead : (tail.head? == some false) = false := by
        cases h : tail.head? with
        | none => rfl
        | some b =>
          cases b with
          | true => rfl
          | false => exact absurd h htail
      have hws : storeWorkSpace k₀ k₁
          (⟨(none, false, f22),
            Function.update (Function.update s.stk src tail) dst (floydRecEnc x ++ s.stk dst)⟩ :
            Store (fun _ : K => Bool) Passσ) = S := by
        apply hws_pair
        rw [hsrc]; simp [floydRecEnc, doubleBits_length]; omega
      simpa [doubleBits, hhead] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
          (f := fun v => v.2.1) (p := .act (popRevRecBodyAct src dst)) rfl).mono
          le_rfl le_rfl (le_of_eq hws)
    | cons b bs ih =>
      intro acc happ
      let stIn : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f22),
          Function.update (Function.update s.stk src (false :: b :: (doubleBits bs ++ tail)))
            dst (acc ++ s.stk dst)⟩
      let stNext : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, (doubleBits bs ++ tail).head? == some false, f22),
          Function.update (Function.update s.stk src (doubleBits bs ++ tail))
            dst ((false :: b :: acc) ++ s.stk dst)⟩
      have hstep : (popRevRecBodyAct src dst).run stIn = stNext := by
        simp only [popRevRecBodyAct, Action.run, stIn, Function.update_of_ne hne, Function.update_self,
          List.head?_cons, List.tail_cons, Option.getD_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hlen_acc : 2 * (bs.length + 1) + acc.length = (floydRecEnc x).length := by
        have := congrArg List.length happ
        simp [doubleBits_length] at this; omega
      have hwsIn : storeWorkSpace k₀ k₁ stIn = S := by
        apply hws_pair
        rw [hsrc]; simp [floydRecEnc, doubleBits_length] at hlen_acc ⊢; omega
      have hwsNext : storeWorkSpace k₀ k₁ stNext = S := by
        apply hws_pair
        rw [hsrc]; simp [floydRecEnc, doubleBits_length] at hlen_acc ⊢; omega
      have r1 : RunsWithin k₀ k₁ body (.act (popRevRecBodyAct src dst)) stIn 1 0 S stNext := by
        rw [← hstep]; exact RunsWithin.act_le _ stIn (le_of_eq hwsIn) (by rw [hstep]; exact le_of_eq hwsNext)
      have happ' : doubleBits bs.reverse ++ (false :: b :: acc) = floydRecEnc x := by
        rw [List.reverse_cons, doubleBits_append] at happ
        simpa [doubleBits, List.append_assoc] using happ
      have rRest := ih (false :: b :: acc) happ'
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s1 : Store (fun _ : K => Bool) Passσ :=
    ⟨(none, (doubleBits x.reverse ++ tail).head? == some false, f22),
      Function.update (Function.update s.stk src (doubleBits x.reverse ++ tail))
        dst ([true, false] ++ s.stk dst)⟩
  have hhead_step : (popRevRecHeadAct src dst).run s = s1 := by
    simp only [popRevRecHeadAct, Action.run, hsrc, List.cons_append, List.tail_cons,
      Function.update_of_ne hne, Function.update_self]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst j; simp [Function.update, Ne.symm hne]
    · by_cases hjs : j = src
      · subst j; simp [Function.update, hne]
      · simp [Function.update, hjd, hjs]
  have hws1 : storeWorkSpace k₀ k₁ s1 = S := by
    apply hws_pair
    rw [hsrc]; simp; omega
  have r0 : RunsWithin k₀ k₁ body (.act (popRevRecHeadAct src dst)) s 1 0 S s1 := by
    rw [← hhead_step]; exact RunsWithin.act_le _ s le_rfl (by rw [hhead_step]; exact le_of_eq hws1)
  have rL := hloop x.reverse [true, false] (by simp [floydRecEnc])
  have hlen_rev : x.reverse.length = x.length := List.length_reverse
  rw [hlen_rev] at rL
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

/-! ### Primitive 4: `pairRevProg` (`listBitEnc id xs` → `revListBitEnc xs`, preserving `flag1`) -/

def pairRevAct (src dst : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v o => (none, true, v.2.2.1, o.getD false, false))
    (.pop src (fun v o => (o, true, v.2.2.1, v.2.2.2.1, false))
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun v => v.2.2.2.1)
          (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, false)) .done))))

def pairRevProg (src dst : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, false)) .done))
       (.loop (fun v => v.2.1) (.act (pairRevAct src dst)))

omit [DecidableEq K] [Fintype K] in
lemma pairRevProg_noPush (src dst k : K) (hne : dst ≠ k) :
    (pairRevProg (P := P) src dst).noPush k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma pairRevProg_noPop (src dst k : K) (hne : src ≠ k) :
    (pairRevProg (P := P) src dst).noPop k :=
  ⟨trivial, ⟨hne, ⟨hne, trivial⟩⟩⟩

theorem pairRevProg_spec (src dst : K) (hne : src ≠ dst)
    (hS0 : src ≠ k₀) (hS1 : src ≠ k₁) (hD0 : dst ≠ k₀) (hD1 : dst ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (xs : List (List Bool))
    (hsrc : s.stk src = listBitEnc _root_.id xs) :
    RunsWithin k₀ k₁ body (pairRevProg src dst) s
      ((listBitEnc _root_.id xs).length + 2) 0 (storeWorkSpace k₀ k₁ s)
      ⟨(none, false, s.var.2.2.1, false, false),
        Function.update (Function.update s.stk src []) dst (revListBitEnc xs ++ s.stk dst)⟩ := by
  set S := storeWorkSpace k₀ k₁ s
  let fl := s.var.2.2.1
  have hws_pair : ∀ (v : Passσ) (rem acc : List Bool),
      rem.length + acc.length = (s.stk src).length + (s.stk dst).length →
      storeWorkSpace k₀ k₁ ⟨v, Function.update (Function.update s.stk src rem) dst acc⟩ = S := by
    intro v rem acc hlen
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hS0 hS1 rem
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk src rem⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hD0 hD1 acc
    have e : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) rem s.stk
    rw [e] at w2; dsimp only [s1] at w1 w2; omega
  -- Helper: scanning `doubleBits y ++ [true, false] ++ rest` pushes `[true, false] ++ doubleBits y.reverse`.
  have hrec : ∀ (y rest acc : List Bool),
      (doubleBits y ++ [true, false] ++ rest).length + acc.length = (s.stk src).length + (s.stk dst).length →
      ∀ (u : Store (fun _ : K => Bool) Passσ) (T' : ℕ),
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevAct src dst)))
          ⟨(none, rest.isEmpty.not, fl, false, false),
            Function.update (Function.update s.stk src rest) dst (([true, false] ++ doubleBits y.reverse) ++ acc)⟩
          T' 0 S u →
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevAct src dst)))
          ⟨(none, true, fl, false, false),
            Function.update (Function.update s.stk src (doubleBits y ++ [true, false] ++ rest)) dst acc⟩
          (2 * y.length + 2 + T') 0 S u := by
    intro y rest
    induction y with
    | nil =>
      intro acc hlen u T' hcont
      let stIn : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, fl, false, false),
          Function.update (Function.update s.stk src ([true, false] ++ rest)) dst acc⟩
      let stOut : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, rest.isEmpty.not, fl, false, false),
          Function.update (Function.update s.stk src rest) dst ([true, false] ++ acc)⟩
      have hflag : rest.head?.isSome = rest.isEmpty.not := by cases rest <;> rfl
      have hstep : (pairRevAct src dst).run stIn = stOut := by
        simp only [pairRevAct, Action.run, stIn, Function.update_of_ne hne, Function.update_self,
          List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, List.nil_append, hflag]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hwsIn : storeWorkSpace k₀ k₁ stIn = S := hws_pair _ _ _ (by simpa [doubleBits] using hlen)
      have hwsOut : storeWorkSpace k₀ k₁ stOut = S := hws_pair _ _ _ (by simp [doubleBits] at hlen ⊢; omega)
      have r1 : RunsWithin k₀ k₁ body (.act (pairRevAct src dst)) stIn 1 0 S stOut := by
        rw [← hstep]; exact RunsWithin.act_le _ stIn (le_of_eq hwsIn) (by rw [hstep]; exact le_of_eq hwsOut)
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 (by simpa [doubleBits, stOut] using hcont)
      simpa [doubleBits, stIn] using rAll.mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hlen u T' hcont
      let stIn : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, fl, false, false),
          Function.update (Function.update s.stk src (false :: b :: (doubleBits bs ++ [true, false] ++ rest))) dst acc⟩
      let stNext : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, fl, false, false),
          Function.update (Function.update s.stk src (doubleBits bs ++ [true, false] ++ rest)) dst (false :: b :: acc)⟩
      have hnonempty : (doubleBits bs ++ [true, false] ++ rest).head?.isSome = true := by
        cases bs <;> simp [doubleBits]
      have hstep : (pairRevAct src dst).run stIn = stNext := by
        simp only [pairRevAct, Action.run, stIn, Function.update_of_ne hne, Function.update_self,
          List.head?_cons, List.tail_cons, Option.getD_some, hnonempty]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hwsIn : storeWorkSpace k₀ k₁ stIn = S := hws_pair _ _ _ (by simpa [doubleBits, List.cons_append] using hlen)
      have hlenNext : (doubleBits bs ++ [true, false] ++ rest).length + (false :: b :: acc).length =
          (s.stk src).length + (s.stk dst).length := by
        simp [doubleBits] at hlen ⊢; omega
      have hwsNext : storeWorkSpace k₀ k₁ stNext = S := hws_pair _ _ _ hlenNext
      have r1 : RunsWithin k₀ k₁ body (.act (pairRevAct src dst)) stIn 1 0 S stNext := by
        rw [← hstep]; exact RunsWithin.act_le _ stIn (le_of_eq hwsIn) (by rw [hstep]; exact le_of_eq hwsNext)
      have hcont' : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevAct src dst)))
          ⟨(none, rest.isEmpty.not, fl, false, false),
            Function.update (Function.update s.stk src rest) dst
              (([true, false] ++ doubleBits bs.reverse) ++ (false :: b :: acc))⟩
          T' 0 S u := by
        simpa [List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc] using hcont
      have rRest := ih (false :: b :: acc) hlenNext u T' hcont'
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest
      simpa [doubleBits, List.cons_append, stIn] using rAll.mono (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  -- Induct over `ys : List (List Bool)`
  have hloop : ∀ (ys : List (List Bool)) (acc : List Bool),
      (listBitEnc _root_.id ys).length + acc.length = (s.stk src).length + (s.stk dst).length →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevAct src dst)))
        ⟨(none, (listBitEnc _root_.id ys).isEmpty.not, fl, false, false),
          Function.update (Function.update s.stk src (listBitEnc _root_.id ys)) dst acc⟩
        ((listBitEnc _root_.id ys).length + 1) 0 S
        ⟨(none, false, fl, false, false),
          Function.update (Function.update s.stk src []) dst (revListBitEnc ys ++ acc)⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro acc hlen
      have hws : storeWorkSpace k₀ k₁
          ⟨(none, false, fl, false, false),
            Function.update (Function.update s.stk src []) dst acc⟩ = S :=
        hws_pair _ _ _ (by simpa [listBitEnc_id_nil] using hlen)
      simpa [listBitEnc_id_nil, revListBitEnc] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
          (f := fun v => v.2.1) (p := .act (pairRevAct src dst)) rfl).mono
          le_rfl le_rfl (le_of_eq hws)
    | cons x ys ih =>
      intro acc hlen
      have hnonempty : (listBitEnc _root_.id (x :: ys)).isEmpty.not = true := by
        rw [listBitEnc_id_cons, floydRecEnc]; cases x <;> simp [doubleBits]
      have hlen' : (listBitEnc _root_.id ys).length + (([true, false] ++ doubleBits x.reverse) ++ acc).length =
          (s.stk src).length + (s.stk dst).length := by
        rw [listBitEnc_id_cons, List.length_append, recEnc_length] at hlen
        simp [doubleBits_length]; omega
      have hrest := ih (([true, false] ++ doubleBits x.reverse) ++ acc) hlen'
      have hrun := hrec x (listBitEnc _root_.id ys) acc (by simpa [listBitEnc_id_cons, floydRecEnc, List.append_assoc] using hlen) _ _ hrest
      have htime : 2 * x.length + 2 + ((listBitEnc _root_.id ys).length + 1) =
          (listBitEnc _root_.id (x :: ys)).length + 1 := by
        rw [listBitEnc_id_cons, List.length_append, recEnc_length]; omega
      rw [htime] at hrun
      rw [hnonempty]
      have hsrc_eq : doubleBits x ++ [true, false] ++ listBitEnc _root_.id ys = listBitEnc _root_.id (x :: ys) := by
        rw [listBitEnc_id_cons, floydRecEnc, List.append_assoc]
      have hdst_eq : revListBitEnc ys ++ (([true, false] ++ doubleBits x.reverse) ++ acc) =
          revListBitEnc (x :: ys) ++ acc := by
        simp [revListBitEnc, List.append_assoc]
      rw [hsrc_eq, hdst_eq] at hrun
      exact hrun
  let s1 : Store (fun _ : K => Bool) Passσ :=
    ⟨(none, (listBitEnc _root_.id xs).isEmpty.not, fl, false, false),
      Function.update (Function.update s.stk src (listBitEnc _root_.id xs)) dst (s.stk dst)⟩
  have hs1_eq : s1 = ⟨(none, (s.stk src).head?.isSome, fl, false, false), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
    · rw [hsrc]; cases listBitEnc _root_.id xs <;> rfl
    · funext j
      by_cases hjd : j = dst
      · subst j; simp [Function.update]
      · by_cases hjs : j = src
        · subst j; simp [Function.update, hsrc, hne]
        · simp [Function.update, hjd, hjs]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, false)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s le_rfl (by
      change storeWorkSpace k₀ k₁ ⟨(none, (s.stk src).head?.isSome, fl, false, false), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar])
  have rL := hloop xs (s.stk dst) (by rw [hsrc])
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

/-! ### Primitive 5: `pairRevCountHalfProg` (`kCur → kRev` + count `n - n/2` onto `kHalf`) -/

def pairRevCountHalfAct (src dst kHalf : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v o => (none, true, v.2.2.1, o.getD false, false))
    (.pop src (fun v o => (o, true, v.2.2.1, v.2.2.2.1, false))
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun v => v.2.2.2.1)
          (.branch (fun v => v.2.2.2.1 && v.2.2.1)
            (.push kHalf (fun _ => true)
              (.peek src (fun _ o => (none, o.isSome, false, false, false)) .done))
            (.peek src (fun v o => (none, o.isSome, xor v.2.2.1 v.2.2.2.1, false, false)) .done)))))

def pairRevCountHalfProg (src dst kHalf : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek src (fun _ o => (none, o.isSome, false, false, false)) .done))
  (.seq (.loop (fun v => v.2.1) (.act (pairRevCountHalfAct src dst kHalf)))
        (.cond (fun v => v.2.2.1) (.act (.push kHalf (fun _ => true) .done)) (.act .done)))

omit [DecidableEq K] [Fintype K] in
lemma pairRevCountHalfProg_noPush (src dst kHalf k : K) (hD : dst ≠ k) (hH : kHalf ≠ k) :
    (pairRevCountHalfProg (P := P) src dst kHalf).noPush k :=
  ⟨trivial, ⟨⟨hD, ⟨hD, ⟨⟨hH, trivial⟩, trivial⟩⟩⟩, ⟨⟨hH, trivial⟩, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma pairRevCountHalfProg_noPop (src dst kHalf k : K) (hS : src ≠ k) :
    (pairRevCountHalfProg (P := P) src dst kHalf).noPop k :=
  ⟨trivial, ⟨⟨hS, ⟨hS, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, trivial⟩⟩⟩

theorem pairRevCountHalfProg_spec (src dst kHalf : K)
    (hSD : src ≠ dst) (hSH : src ≠ kHalf) (hDH : dst ≠ kHalf)
    (hS0 : src ≠ k₀) (hS1 : src ≠ k₁) (hD0 : dst ≠ k₀) (hD1 : dst ≠ k₁)
    (hH0 : kHalf ≠ k₀) (hH1 : kHalf ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (xs : List (List Bool))
    (hsrc : s.stk src = listBitEnc _root_.id xs) (hdst : s.stk dst = []) (hhalf : s.stk kHalf = []) :
    RunsWithin k₀ k₁ body (pairRevCountHalfProg src dst kHalf) s
      ((listBitEnc _root_.id xs).length + 4) 0 (storeWorkSpace k₀ k₁ s + (xs.length - xs.length / 2))
      ⟨(none, false, xs.length % 2 == 1, false, false),
        Function.update (Function.update (Function.update s.stk src []) dst (revListBitEnc xs))
          kHalf (unaryEnc (xs.length - xs.length / 2))⟩ := by
  set L := (listBitEnc _root_.id xs).length
  set M := xs.length - xs.length / 2
  set S := storeWorkSpace k₀ k₁ s + M
  let mkS : Passσ → List Bool → List Bool → List Bool → Store (fun _ : K => Bool) Passσ :=
    fun v lS lD lH => ⟨v, Function.update (Function.update (Function.update s.stk src lS) dst lD) kHalf lH⟩
  have hws_mkS : ∀ v lS lD lH, lS.length + lD.length = L → lH.length ≤ M →
      storeWorkSpace k₀ k₁ (mkS v lS lD lH) ≤ S := by
    intro v lS lD lH hlen hH
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hS0 hS1 lS
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk src lS⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hD0 hD1 lD
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk dst lD⟩
    have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 v hH0 hH1 lH
    have e2 : s1.stk dst = [] := by dsimp [s1]; rw [Function.update_of_ne (Ne.symm hSD), hdst]
    have e3 : s2.stk kHalf = [] := by
      simp [s2, s1, Function.update_of_ne (Ne.symm hDH), Function.update_of_ne (Ne.symm hSH), hhalf]
    have hLdef : (listBitEnc _root_.id xs).length = L := rfl
    rw [e2] at w2; rw [e3] at w3
    rw [hsrc, hLdef] at w1
    simp only [List.length_nil] at w2 w3
    dsimp only [s1, s2, mkS, S] at w1 w2 w3 ⊢
    omega
  -- Scanning one record `doubleBits y ++ [true, false] ++ rest`:
  have hrec : ∀ (par : Bool) (y rest lD : List Bool) (hcnt : ℕ),
      (doubleBits y ++ [true, false] ++ rest).length + lD.length = L →
      hcnt + (if par then 1 else 0) ≤ M →
      ∀ (u : Store (fun _ : K => Bool) Passσ) (T' : ℕ),
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevCountHalfAct src dst kHalf)))
          (mkS (none, rest.isEmpty.not, !par, false, false) rest
            (([true, false] ++ doubleBits y.reverse) ++ lD)
            (unaryEnc (hcnt + if par then 1 else 0)))
          T' 0 S u →
        RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevCountHalfAct src dst kHalf)))
          (mkS (none, true, par, false, false) (doubleBits y ++ [true, false] ++ rest) lD (unaryEnc hcnt))
          (2 * y.length + 2 + T') 0 S u := by
    intro par y rest
    induction y with
    | nil =>
      intro lD hcnt hlen hh u T' hcont
      let stIn := mkS (none, true, par, false, false) ([true, false] ++ rest) lD (unaryEnc hcnt)
      let stOut := mkS (none, rest.isEmpty.not, !par, false, false) rest
        ([true, false] ++ lD) (unaryEnc (hcnt + if par then 1 else 0))
      have hflag : rest.head?.isSome = rest.isEmpty.not := by cases rest <;> rfl
      have hstep : (pairRevCountHalfAct src dst kHalf).run stIn = stOut := by
        simp only [pairRevCountHalfAct, Action.run, stIn, mkS, Function.update_of_ne hSH,
          Function.update_of_ne hSD, Function.update_self, List.cons_append, List.head?_cons,
          List.tail_cons, Option.getD_some, List.nil_append, Bool.true_and, Bool.xor_true, hflag]
        cases par with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjH : j = kHalf
          · subst j; simp [Function.update, Ne.symm hSH, Ne.symm hDH]
          · by_cases hjD : j = dst
            · subst j; simp [Function.update, Ne.symm hSD, hDH]
            · by_cases hjS : j = src
              · subst j; simp [Function.update, hSD, hSH]
              · simp [Function.update, hjH, hjD, hjS]
        | true =>
          simp only [↓reduceIte]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjH : j = kHalf
          · subst j; simp [Function.update, unaryEnc, List.replicate_succ, Ne.symm hSH, Ne.symm hDH]
          · by_cases hjD : j = dst
            · subst j; simp [Function.update, Ne.symm hSD, hDH]
            · by_cases hjS : j = src
              · subst j; simp [Function.update, hSD, hSH]
              · simp [Function.update, hjH, hjD, hjS]
      have hwsIn : storeWorkSpace k₀ k₁ stIn ≤ S :=
        hws_mkS _ _ _ _ (by simpa [doubleBits] using hlen) (by rw [unaryEnc_length]; omega)
      have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ S :=
        hws_mkS _ _ _ _ (by simp [doubleBits] at hlen ⊢; omega) (by rw [unaryEnc_length]; exact hh)
      have r1 : RunsWithin k₀ k₁ body (.act (pairRevCountHalfAct src dst kHalf)) stIn 1 0 S stOut := by
        rw [← hstep]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hstep]; exact hwsOut)
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 (by simpa [doubleBits, stOut] using hcont)
      simpa [doubleBits, stIn] using rAll.mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro lD hcnt hlen hh u T' hcont
      let stIn := mkS (none, true, par, false, false) (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) lD (unaryEnc hcnt)
      let stNext := mkS (none, true, par, false, false) (doubleBits bs ++ [true, false] ++ rest) (false :: b :: lD) (unaryEnc hcnt)
      have hnonempty : (doubleBits bs ++ [true, false] ++ rest).head?.isSome = true := by
        cases bs <;> simp [doubleBits]
      have hstep : (pairRevCountHalfAct src dst kHalf).run stIn = stNext := by
        simp only [pairRevCountHalfAct, Action.run, stIn, mkS, Function.update_of_ne hSH,
          Function.update_of_ne hSD, Function.update_self, List.head?_cons, List.tail_cons,
          Option.getD_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, hnonempty]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjH : j = kHalf
        · subst j; simp [Function.update, Ne.symm hSH, Ne.symm hDH]
        · by_cases hjD : j = dst
          · subst j; simp [Function.update, Ne.symm hSD, hDH]
          · by_cases hjS : j = src
            · subst j; simp [Function.update, hSD, hSH]
            · simp [Function.update, hjH, hjD, hjS]
      have hwsIn : storeWorkSpace k₀ k₁ stIn ≤ S :=
        hws_mkS _ _ _ _ (by simpa [doubleBits, List.cons_append] using hlen) (by rw [unaryEnc_length]; omega)
      have hlenNext : (doubleBits bs ++ [true, false] ++ rest).length + (false :: b :: lD).length = L := by
        simp [doubleBits] at hlen ⊢; omega
      have hwsNext : storeWorkSpace k₀ k₁ stNext ≤ S :=
        hws_mkS _ _ _ _ hlenNext (by rw [unaryEnc_length]; omega)
      have r1 : RunsWithin k₀ k₁ body (.act (pairRevCountHalfAct src dst kHalf)) stIn 1 0 S stNext := by
        rw [← hstep]; exact RunsWithin.act_le _ stIn hwsIn (by rw [hstep]; exact hwsNext)
      have hcont' : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevCountHalfAct src dst kHalf)))
          (mkS (none, rest.isEmpty.not, !par, false, false) rest
            (([true, false] ++ doubleBits bs.reverse) ++ (false :: b :: lD))
            (unaryEnc (hcnt + if par then 1 else 0)))
          T' 0 S u := by
        simpa [List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc] using hcont
      have rRest := ih (false :: b :: lD) hcnt hlenNext hh u T' hcont'
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest
      simpa [doubleBits, List.cons_append, stIn] using rAll.mono (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  -- Induct over `ys`
  have hloop : ∀ (ys : List (List Bool)) (par : Bool) (lD : List Bool) (hcnt : ℕ),
      (listBitEnc _root_.id ys).length + lD.length = L →
      hcnt + (if par then (ys.length + 1) / 2 else ys.length / 2) ≤ M →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevCountHalfAct src dst kHalf)))
        (mkS (none, (listBitEnc _root_.id ys).isEmpty.not, par, false, false)
          (listBitEnc _root_.id ys) lD (unaryEnc hcnt))
        ((listBitEnc _root_.id ys).length + 1) 0 S
        (mkS (none, false, xor par (ys.length % 2 == 1), false, false) []
          (revListBitEnc ys ++ lD)
          (unaryEnc (hcnt + if par then (ys.length + 1) / 2 else ys.length / 2))) := by
    intro ys
    induction ys with
    | nil =>
      intro par lD hcnt hlen hh
      have hws : storeWorkSpace k₀ k₁
          (mkS (none, false, par, false, false) [] lD (unaryEnc hcnt)) ≤ S :=
        hws_mkS _ _ _ _ (by simpa [listBitEnc_id_nil] using hlen) (by rw [unaryEnc_length]; cases par <;> simp at hh ⊢ <;> omega)
      cases par <;> simpa [listBitEnc_id_nil, revListBitEnc] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body)
          (f := fun v => v.2.1) (p := .act (pairRevCountHalfAct src dst kHalf)) rfl).mono
          le_rfl le_rfl hws
    | cons x ys ih =>
      intro par lD hcnt hlen hh
      have hnonempty : (listBitEnc _root_.id (x :: ys)).isEmpty.not = true := by
        rw [listBitEnc_id_cons, floydRecEnc]; cases x <;> simp [doubleBits]
      have hlen' : (listBitEnc _root_.id ys).length + (([true, false] ++ doubleBits x.reverse) ++ lD).length = L := by
        rw [listBitEnc_id_cons, List.length_append, recEnc_length] at hlen
        simp [doubleBits_length]; omega
      let hcnt' := hcnt + if par then 1 else 0
      have hsum_eq : hcnt' + (if !par then (ys.length + 1) / 2 else ys.length / 2) =
          hcnt + (if par then ((x :: ys).length + 1) / 2 else (x :: ys).length / 2) := by
        cases par <;> (simp only [hcnt', List.length_cons, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]; omega)
      have hh' : hcnt' + (if !par then (ys.length + 1) / 2 else ys.length / 2) ≤ M := by
        rw [hsum_eq]; exact hh
      have hrest := ih (!par) (([true, false] ++ doubleBits x.reverse) ++ lD) hcnt' hlen' hh'
      have hrun := hrec par x (listBitEnc _root_.id ys) lD hcnt
        (by simpa [listBitEnc_id_cons, floydRecEnc, List.append_assoc] using hlen) (by omega) _ _ hrest
      have htime : 2 * x.length + 2 + ((listBitEnc _root_.id ys).length + 1) =
          (listBitEnc _root_.id (x :: ys)).length + 1 := by
        rw [listBitEnc_id_cons, List.length_append, recEnc_length]; omega
      have hpar_eq : xor (!par) (ys.length % 2 == 1) = xor par ((x :: ys).length % 2 == 1) := by
        simp only [List.length_cons]
        cases par <;> rcases Nat.mod_two_eq_zero_or_one ys.length with h | h <;>
          simp [Nat.add_mod, h]
      rw [htime, hsum_eq, hpar_eq] at hrun
      rw [hnonempty]
      have hsrc_eq : doubleBits x ++ [true, false] ++ listBitEnc _root_.id ys = listBitEnc _root_.id (x :: ys) := by
        rw [listBitEnc_id_cons, floydRecEnc, List.append_assoc]
      have hdst_eq : revListBitEnc ys ++ (([true, false] ++ doubleBits x.reverse) ++ lD) =
          revListBitEnc (x :: ys) ++ lD := by
        simp [revListBitEnc, List.append_assoc]
      rw [hsrc_eq, hdst_eq] at hrun
      exact hrun
  -- Assemble all 3 stages
  let s1 := mkS (none, (listBitEnc _root_.id xs).isEmpty.not, false, false, false) (listBitEnc _root_.id xs) [] []
  have hs1_eq : s1 = ⟨(none, (s.stk src).head?.isSome, false, false, false), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨?_, ?_⟩
    · rw [hsrc]; cases listBitEnc _root_.id xs <;> rfl
    · funext j
      by_cases hjH : j = kHalf
      · subst j; simp [hhalf, Function.update]
      · by_cases hjD : j = dst
        · subst j; simp [hdst, Function.update, hjH]
        · by_cases hjS : j = src
          · subst j; simp [hsrc, Function.update, hjH, hjD]
          · simp [Function.update, hjH, hjD, hjS]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek src (fun _ o => (none, o.isSome, false, false, false)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s (by omega) (by
      change storeWorkSpace k₀ k₁ ⟨(none, (s.stk src).head?.isSome, false, false, false), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar]; omega)
  have r1 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (pairRevCountHalfAct src dst kHalf)))
      s1 (L + 1) 0 S (mkS (none, false, xs.length % 2 == 1, false, false) [] (revListBitEnc xs) (unaryEnc (xs.length / 2))) := by
    have hr := hloop xs false [] 0 (by simp [L]) (by simp [M]; omega)
    simpa [s1, unaryEnc, L] using hr
  let s2 := mkS (none, false, xs.length % 2 == 1, false, false) [] (revListBitEnc xs) (unaryEnc (xs.length / 2))
  let s3 := mkS (none, false, xs.length % 2 == 1, false, false) [] (revListBitEnc xs) (unaryEnc M)
  have hws2 : storeWorkSpace k₀ k₁ s2 ≤ S :=
    hws_mkS _ _ _ _ (by simp [revListBitEnc_length, L]) (by rw [unaryEnc_length]; omega)
  have hws3 : storeWorkSpace k₀ k₁ s3 ≤ S :=
    hws_mkS _ _ _ _ (by simp [revListBitEnc_length, L]) (by rw [unaryEnc_length])
  have r2 : RunsWithin k₀ k₁ body
      (.cond (fun v => v.2.2.1) (.act (.push kHalf (fun _ => true) .done)) (.act .done))
      s2 2 0 S s3 := by
    cases hodd : (xs.length % 2 == 1) with
    | false =>
      have hMeq : xs.length / 2 = M := by
        simp only [beq_eq_false_iff_ne] at hodd; dsimp [M]; omega
      have hs23 : s2 = s3 := by simp [s2, s3, hMeq]
      rw [← hs23]
      exact RunsWithin.cond_false (by change (xs.length % 2 == 1) = false; exact hodd)
        (RunsWithin.act_le .done s2 hws2 hws2)
    | true =>
      have hMeq : xs.length / 2 + 1 = M := by
        simp only [beq_iff_eq] at hodd; dsimp [M]; omega
      have hpush : (Action.push kHalf (fun _ : Passσ => true) .done).run s2 = s3 := by
        simp only [Action.run, s2, s3, mkS, Function.update_self]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjH : j = kHalf
        · subst j; simp [Function.update, ← hMeq, unaryEnc, List.replicate_succ]
        · simp [Function.update, hjH]
      have rpush : RunsWithin k₀ k₁ body (.act (.push kHalf (fun _ => true) .done)) s2 1 0 S s3 := by
        rw [← hpush]; exact RunsWithin.act_le _ s2 hws2 (by rw [hpush]; exact hws3)
      exact RunsWithin.cond_true (by change (xs.length % 2 == 1) = true; exact hodd) rpush
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

/-! ### Primitive 6: `shufflePassProg` -/

/-- Complete in-place perfect shuffle pass on working stack `kCur` using 4 clean scratch working
stacks `kRev, kHalf, kTmp, kSec` (all 5 pairwise distinct working stacks). -/
def shufflePassProg (kCur kRev kHalf kTmp kSec : K) : Prog P (fun _ : K => Bool) Passσ :=
  -- Phase 1: reverse `kCur` into `kRev` while counting `n - n/2` onto `kHalf` and setting `flag1 = (n % 2 == 1)`
  .seq (pairRevCountHalfProg kCur kRev kHalf)
  -- Phase 2: pop `n - n/2` records from `kRev` onto `kTmp`
  (.seq (.act (.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done))
  (.seq (.loop (fun v => v.2.2.2.1)
          (.seq (.act (.pop kHalf (fun v _ => v) .done))
          (.seq (popRevRecProg kRev kTmp)
                (.act (.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done)))))
  -- Phase 3: pair-reverse `kTmp` (`xs.drop m`) into `kSec` (`revListBitEnc (xs.drop m)`)
  (.seq (pairRevProg kTmp kSec)
  -- Phase 4: if `oddFlag`, pop 1 record from `kSec` to `kCur`; then interleave `kSec` and `kRev` onto `kCur`!
  (.seq (.cond (fun v => v.2.2.1) (popRevRecProg kSec kCur) (.act .done))
  (.seq (.act (.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done))
  (.seq (.loop (fun v => v.2.2.2.1)
          (.seq (popRevRecProg kSec kCur)
          (.seq (popRevRecProg kRev kCur)
                (.act (.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done)))))
        (.act (.load (fun _ => passInit) .done))))))))

omit [DecidableEq K] [Fintype K] in
lemma shufflePassProg_noPush (kCur kRev kHalf kTmp kSec k : K)
    (h1 : kCur ≠ k) (h2 : kRev ≠ k) (h3 : kHalf ≠ k) (h4 : kTmp ≠ k) (h5 : kSec ≠ k) :
    (shufflePassProg (P := P) kCur kRev kHalf kTmp kSec).noPush k :=
  ⟨pairRevCountHalfProg_noPush _ _ _ _ h2 h3,
   ⟨trivial,
   ⟨⟨trivial, ⟨popRevRecProg_noPush _ _ _ h4, trivial⟩⟩,
   ⟨pairRevProg_noPush _ _ _ h5,
   ⟨⟨popRevRecProg_noPush _ _ _ h1, trivial⟩,
   ⟨trivial,
   ⟨⟨popRevRecProg_noPush _ _ _ h1, ⟨popRevRecProg_noPush _ _ _ h1, trivial⟩⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma shufflePassProg_noPop (kCur kRev kHalf kTmp kSec k : K)
    (h1 : kCur ≠ k) (h2 : kRev ≠ k) (h3 : kHalf ≠ k) (h4 : kTmp ≠ k) (h5 : kSec ≠ k) :
    (shufflePassProg (P := P) kCur kRev kHalf kTmp kSec).noPop k :=
  ⟨pairRevCountHalfProg_noPop _ _ _ _ h1,
   ⟨trivial,
   ⟨⟨⟨h3, trivial⟩, ⟨popRevRecProg_noPop _ _ _ h2, trivial⟩⟩,
   ⟨pairRevProg_noPop _ _ _ h4,
   ⟨⟨popRevRecProg_noPop _ _ _ h5, trivial⟩,
   ⟨trivial,
   ⟨⟨popRevRecProg_noPop _ _ _ h5, ⟨popRevRecProg_noPop _ _ _ h2, trivial⟩⟩,
    trivial⟩⟩⟩⟩⟩⟩⟩

private lemma interleave_append_right {α : Type} {u v : List α} (h : u.length = v.length) (tail : List α) :
    interleave u (v ++ tail) = interleave u v ++ tail := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleave]
    | cons _ _ => simp at h
  | cons a us ih =>
    cases v with
    | nil => simp at h
    | cons b vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [interleave, ih h]

private lemma interleave_append_snoc {α : Type} {u v : List α} (h : u.length = v.length) (a b : α) :
    interleave (u ++ [a]) (v ++ [b]) = interleave u v ++ [a, b] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x us ih =>
    cases v with
    | nil => simp at h
    | cons y vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [interleave, ih h]

theorem shufflePassProg_spec (kCur kRev kHalf kTmp kSec : K)
    (hCR : kCur ≠ kRev) (hCH : kCur ≠ kHalf) (hCT : kCur ≠ kTmp) (hCS : kCur ≠ kSec)
    (hRH : kRev ≠ kHalf) (hRT : kRev ≠ kTmp) (hRS : kRev ≠ kSec)
    (hHT : kHalf ≠ kTmp) (hHS : kHalf ≠ kSec) (hTS : kTmp ≠ kSec)
    (hC0 : kCur ≠ k₀) (hC1 : kCur ≠ k₁) (hR0 : kRev ≠ k₀) (hR1 : kRev ≠ k₁)
    (hH0 : kHalf ≠ k₀) (hH1 : kHalf ≠ k₁) (hT0 : kTmp ≠ k₀) (hT1 : kTmp ≠ k₁)
    (hS0 : kSec ≠ k₀) (hS1 : kSec ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (xs : List (List Bool))
    (hCur : s.stk kCur = listBitEnc _root_.id xs)
    (hRev : s.stk kRev = []) (hHalf : s.stk kHalf = [])
    (hTmp : s.stk kTmp = []) (hSec : s.stk kSec = []) :
    RunsWithin k₀ k₁ body (shufflePassProg kCur kRev kHalf kTmp kSec) s
      (10 * (listBitEnc _root_.id xs).length + 30) 0
      (storeWorkSpace k₀ k₁ s + (listBitEnc _root_.id xs).length)
      ⟨passInit, Function.update s.stk kCur (listBitEnc _root_.id (shuffle xs))⟩ := by
  set L := (listBitEnc _root_.id xs).length
  set m := xs.length / 2
  set u := xs.take m
  set v := xs.drop m
  set M := xs.length - m
  set S := storeWorkSpace k₀ k₁ s + L
  have hM_le_L : M ≤ L := by
    have := two_mul_length_le_listBitEnc xs; dsimp [M, L]; omega
  have hv_len : v.length = M := by simp [v, M]
  have hu_len : u.length = m := by simp [u, m]; omega
  have huv_eq : u ++ v = xs := List.take_append_drop m xs
  have hL_uv : (listBitEnc _root_.id u).length + (listBitEnc _root_.id v).length = L := by
    rw [← List.length_append, ← listBitEnc_id_append, huv_eq]
  let mk5 : Passσ → List Bool → List Bool → List Bool → List Bool → List Bool →
      Store (fun _ : K => Bool) Passσ := fun reg lC lR lH lT lS =>
    ⟨reg, Function.update (Function.update (Function.update (Function.update (Function.update s.stk
      kCur lC) kRev lR) kHalf lH) kTmp lT) kSec lS⟩
  have hws5 : ∀ reg lC lR lH lT lS,
      lC.length + lR.length + lH.length + lT.length + lS.length ≤ 2 * L →
      storeWorkSpace k₀ k₁ (mk5 reg lC lR lH lT lS) ≤ S := by
    intro reg lC lR lH lT lS hsum
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s reg hC0 hC1 lC
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨reg, Function.update s.stk kCur lC⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 reg hR0 hR1 lR
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨reg, Function.update s1.stk kRev lR⟩
    have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 reg hH0 hH1 lH
    let s3 : Store (fun _ : K => Bool) Passσ := ⟨reg, Function.update s2.stk kHalf lH⟩
    have w4 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s3 reg hT0 hT1 lT
    let s4 : Store (fun _ : K => Bool) Passσ := ⟨reg, Function.update s3.stk kTmp lT⟩
    have w5 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s4 reg hS0 hS1 lS
    have eR : s1.stk kRev = [] := by simp [s1, Function.update_of_ne (Ne.symm hCR), hRev]
    have eH : s2.stk kHalf = [] := by simp [s2, s1, Function.update_of_ne (Ne.symm hRH), Function.update_of_ne (Ne.symm hCH), hHalf]
    have eT : s3.stk kTmp = [] := by simp [s3, s2, s1, Function.update_of_ne (Ne.symm hHT), Function.update_of_ne (Ne.symm hRT), Function.update_of_ne (Ne.symm hCT), hTmp]
    have eS : s4.stk kSec = [] := by simp [s4, s3, s2, s1, Function.update_of_ne (Ne.symm hTS), Function.update_of_ne (Ne.symm hHS), Function.update_of_ne (Ne.symm hRS), Function.update_of_ne (Ne.symm hCS), hSec]
    have hLdef : (listBitEnc _root_.id xs).length = L := rfl
    rw [eR] at w2; rw [eH] at w3; rw [eT] at w4; rw [eS] at w5; rw [hCur, hLdef] at w1
    simp only [List.length_nil] at w2 w3 w4 w5
    dsimp only [s1, s2, s3, s4, mk5, S] at w1 w2 w3 w4 w5 ⊢
    omega
  -- Phase 1: `pairRevCountHalfProg kCur kRev kHalf`
  let oddF : Bool := xs.length % 2 == 1
  let s1 := mk5 (none, false, oddF, false, false) [] (revListBitEnc xs) (unaryEnc M) [] []
  have r1 : RunsWithin k₀ k₁ body (pairRevCountHalfProg kCur kRev kHalf) s (L + 4) 0 S s1 := by
    have hr := pairRevCountHalfProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kCur kRev kHalf hCR hCH hRH hC0 hC1 hR0 hR1 hH0 hH1 s xs hCur hRev hHalf
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [M, S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j
    by_cases hjS : j = kSec
    · subst j; simp [hSec, Function.update, Ne.symm hCS, Ne.symm hRS, Ne.symm hHS]
    · by_cases hjT : j = kTmp
      · subst j; simp [hTmp, Function.update, Ne.symm hCT, Ne.symm hRT, Ne.symm hHT]
      · simp [Function.update, hjS, hjT, M, m]
  -- Phase 2: pop `M` records from `kRev` onto `kTmp`
  let s1b := mk5 (none, false, oddF, (unaryEnc M).head?.isSome, false) [] (revListBitEnc xs) (unaryEnc M) [] []
  have hws_s1 : storeWorkSpace k₀ k₁ s1 ≤ S := hws5 _ _ _ _ _ _ (by simp [revListBitEnc_length, unaryEnc_length, L]; omega)
  have hws_s1b : storeWorkSpace k₀ k₁ s1b ≤ S := hws5 _ _ _ _ _ _ (by simp [revListBitEnc_length, unaryEnc_length, L]; omega)
  have r2a : RunsWithin k₀ k₁ body
      (.act (.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done)) s1 1 0 S s1b := by
    have hrun : (Action.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done).run s1 = s1b := by
      simp only [Action.run, s1, s1b, mk5, Function.update_of_ne hHS, Function.update_of_ne hHT, Function.update_self]
    rw [← hrun]; exact RunsWithin.act_le _ s1 hws_s1 (by rw [hrun]; exact hws_s1b)
  have hphase2_loop : ∀ (ys acc : List (List Bool)),
      (listBitEnc _root_.id ys).length + (listBitEnc _root_.id acc).length + (listBitEnc _root_.id u).length = L →
      ys.length ≤ M →
      RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.2.1)
          (.seq (.act (.pop kHalf (fun v _ => v) .done))
          (.seq (popRevRecProg kRev kTmp)
                (.act (.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done)))))
        (mk5 (none, false, oddF, (unaryEnc ys.length).head?.isSome, false)
          [] (revListBitEnc ys ++ revListBitEnc u) (unaryEnc ys.length) (listBitEnc _root_.id acc) [])
        ((listBitEnc _root_.id ys).length + 4 * ys.length + 1) 0 S
        (mk5 (none, false, oddF, false, false)
          [] (revListBitEnc u) [] (listBitEnc _root_.id (ys ++ acc)) []) := by
    intro ys
    refine List.reverseRecOn ys ?_ ?_
    · intro acc hlen _
      have hws : storeWorkSpace k₀ k₁
          (mk5 (none, false, oddF, false, false) [] (revListBitEnc u) [] (listBitEnc _root_.id acc) []) ≤ S :=
        hws5 _ _ _ _ _ _ (by simp [revListBitEnc_length, listBitEnc_id_nil] at hlen ⊢; omega)
      simpa [unaryEnc, revListBitEnc, listBitEnc_id_nil] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.2.1) rfl).mono
          le_rfl le_rfl hws
    · intro ys' y ih acc hlen hylen
      have hlen_cons : (ys' ++ [y]).length = ys'.length + 1 := by simp
      let st0 := mk5 (none, false, oddF, true, false)
        [] (([true, false] ++ doubleBits y.reverse) ++ (revListBitEnc ys' ++ revListBitEnc u))
        (true :: unaryEnc ys'.length) (listBitEnc _root_.id acc) []
      let st1 := mk5 (none, false, oddF, true, false)
        [] (([true, false] ++ doubleBits y.reverse) ++ (revListBitEnc ys' ++ revListBitEnc u))
        (unaryEnc ys'.length) (listBitEnc _root_.id acc) []
      let st2 := mk5 (none, false, oddF, true, false)
        [] (revListBitEnc ys' ++ revListBitEnc u)
        (unaryEnc ys'.length) (listBitEnc _root_.id (y :: acc)) []
      let st3 := mk5 (none, false, oddF, (unaryEnc ys'.length).head?.isSome, false)
        [] (revListBitEnc ys' ++ revListBitEnc u)
        (unaryEnc ys'.length) (listBitEnc _root_.id (y :: acc)) []
      have hL_y : (listBitEnc _root_.id ys').length + (floydRecEnc y).length + (listBitEnc _root_.id acc).length +
          (listBitEnc _root_.id u).length = L := by
        rw [listBitEnc_id_append, listBitEnc_id_cons, listBitEnc_id_nil, List.append_nil, List.length_append] at hlen
        omega
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, unaryEnc_length, doubleBits_length, recEnc_length] at hL_y ⊢; omega)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, unaryEnc_length, doubleBits_length, recEnc_length] at hL_y ⊢; omega)
      have hws2 : storeWorkSpace k₀ k₁ st2 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, unaryEnc_length, listBitEnc_id_cons] at hL_y ⊢; omega)
      have hws3 : storeWorkSpace k₀ k₁ st3 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, unaryEnc_length, listBitEnc_id_cons] at hL_y ⊢; omega)
      have p1 : RunsWithin k₀ k₁ body (.act (.pop kHalf (fun v _ => v) .done)) st0 1 0 S st1 := by
        have hrun : (Action.pop kHalf (fun v _ => v) .done).run st0 = st1 := by
          simp only [Action.run, st0, st1, mk5, Function.update_of_ne hHS, Function.update_of_ne hHT,
            Function.update_self, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjS : j = kSec
          · subst j; simp [Function.update, Ne.symm hHS]
          · by_cases hjT : j = kTmp
            · subst j; simp [Function.update, Ne.symm hHT]
            · by_cases hjH : j = kHalf
              · subst j; simp [Function.update, hHT, hHS]
              · simp [Function.update, hjS, hjT, hjH]
        rw [← hrun]; exact RunsWithin.act_le _ st0 hws0 (by rw [hrun]; exact hws1)
      have htail_ne : (revListBitEnc ys' ++ revListBitEnc u).head? ≠ some false := by
        rw [← revListBitEnc_append]; exact revListBitEnc_head_ne_false _
      have p2 : RunsWithin k₀ k₁ body (popRevRecProg kRev kTmp) st1 (2 * y.length + 2) 0 S st2 := by
        have hr := popRevRecProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kRev kTmp hRT hR0 hR1 hT0 hT1
          st1 y (revListBitEnc ys' ++ revListBitEnc u) htail_ne
          (by simp [st1, mk5, Function.update_of_ne hRS, Function.update_of_ne hRT, Function.update_of_ne hRH])
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        dsimp only [st1, st2, mk5]
        funext j
        by_cases hjS : j = kSec
        · subst j; simp [Function.update, Ne.symm hRS, Ne.symm hTS]
        · by_cases hjT : j = kTmp
          · subst j; simp [Function.update, listBitEnc_id_cons, hTS]
          · by_cases hjH : j = kHalf
            · subst j; simp [Function.update, Ne.symm hRH, hHT]
            · by_cases hjR : j = kRev
              · subst j; simp [Function.update, hRT, hRH, hRS]
              · simp [Function.update, hjS, hjT, hjH, hjR]
      have p3 : RunsWithin k₀ k₁ body
          (.act (.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done)) st2 1 0 S st3 := by
        have hrun : (Action.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done).run st2 = st3 := by
          simp only [Action.run, st2, st3, mk5, Function.update_of_ne hHS, Function.update_of_ne hHT, Function.update_self]
        rw [← hrun]; exact RunsWithin.act_le _ st2 hws2 (by rw [hrun]; exact hws3)
      have rRest := ih (y :: acc)
        (by rw [listBitEnc_id_cons, List.length_append]; omega) (by simp at hylen; omega)
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.1) rfl (p1.seq (p2.seq p3)) rRest
      have htime : 1 + (2 * y.length + 2 + 1) + ((listBitEnc _root_.id ys').length + 4 * ys'.length + 1) + 1 ≤
          (listBitEnc _root_.id (ys' ++ [y])).length + 4 * (ys' ++ [y]).length + 1 := by
        rw [listBitEnc_id_append, listBitEnc_id_cons, listBitEnc_id_nil, List.append_nil,
          List.length_append, recEnc_length, List.length_append, List.length_singleton]
        omega
      have hrev_app : revListBitEnc (ys' ++ [y]) ++ revListBitEnc u =
          ([true, false] ++ doubleBits y.reverse) ++ (revListBitEnc ys' ++ revListBitEnc u) := by
        rw [revListBitEnc_append]; simp [revListBitEnc, List.append_assoc]
      have happ_end : ys' ++ y :: acc = (ys' ++ [y]) ++ acc := by simp [List.append_assoc]
      rw [happ_end] at rAll
      simpa [st0, hlen_cons, unaryEnc, List.replicate_succ, hrev_app] using rAll.mono htime (by simp) (by simp)
  let s2 := mk5 (none, false, oddF, false, false) [] (revListBitEnc u) [] (listBitEnc _root_.id v) []
  have r2b : RunsWithin k₀ k₁ body
      (.loop (fun v => v.2.2.2.1)
        (.seq (.act (.pop kHalf (fun v _ => v) .done))
        (.seq (popRevRecProg kRev kTmp)
              (.act (.peek kHalf (fun v o => (none, false, v.2.2.1, o.isSome, false)) .done)))))
      s1b ((listBitEnc _root_.id v).length + 4 * M + 1) 0 S s2 := by
    have hr := hphase2_loop v [] (by simp [listBitEnc_id_nil]; omega) (by omega)
    have hrev_eq : revListBitEnc v ++ revListBitEnc u = revListBitEnc xs := by
      rw [← revListBitEnc_append, huv_eq]
    simpa [s1b, s2, hv_len, hrev_eq, listBitEnc_id_nil] using hr
  -- Phase 3: `pairRevProg kTmp kSec`
  let s3 := mk5 (none, false, oddF, false, false) [] (revListBitEnc u) [] [] (revListBitEnc v)
  have hws_s2 : storeWorkSpace k₀ k₁ s2 ≤ S := hws5 _ _ _ _ _ _ (by simp [revListBitEnc_length]; omega)
  have r3 : RunsWithin k₀ k₁ body (pairRevProg kTmp kSec) s2 ((listBitEnc _root_.id v).length + 2) 0 S s3 := by
    have hr := pairRevProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kTmp kSec hTS hT0 hT1 hS0 hS1 s2 v
      (by simp [s2, mk5, Function.update_of_ne hTS])
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws_s2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2, s3, mk5]
    funext j
    by_cases hjS : j = kSec
    · subst j; simp [Function.update]
    · by_cases hjT : j = kTmp
      · subst j; simp [Function.update, hjS]
      · simp [Function.update, hjS, hjT]
  -- Phase 4a: conditional odd-tail pop from `kSec` onto `kCur`
  let vCore := v.take m
  let tailRec : List (List Bool) := v.drop m
  have hv_split : vCore ++ tailRec = v := List.take_append_drop m v
  have hvCore_len : vCore.length = m := by dsimp [vCore]; rw [List.length_take, hv_len]; omega
  have htail_cases : (oddF = false → tailRec = []) ∧
      (oddF = true → ∃ lastRec, tailRec = [lastRec]) := by
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · simp only [oddF, beq_eq_false_iff_ne] at hf
      have hlen0 : tailRec.length = 0 := by dsimp [tailRec]; rw [List.length_drop, hv_len]; dsimp [M, m]; omega
      exact List.eq_nil_of_length_eq_zero hlen0
    · simp only [oddF, beq_iff_eq] at ht
      have hlen1 : tailRec.length = 1 := by dsimp [tailRec]; rw [List.length_drop, hv_len]; dsimp [M, m]; omega
      cases htr : tailRec with
      | nil => simp [htr] at hlen1
      | cons a as =>
        cases as with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp [htr] at hlen1
  let s4 := mk5 (none, false, oddF, false, false) (listBitEnc _root_.id tailRec) (revListBitEnc u) [] [] (revListBitEnc vCore)
  have hws_s3 : storeWorkSpace k₀ k₁ s3 ≤ S := hws5 _ _ _ _ _ _ (by simp [revListBitEnc_length]; omega)
  have hws_s4 : storeWorkSpace k₀ k₁ s4 ≤ S := hws5 _ _ _ _ _ _ (by
    have hv_len_bits : (listBitEnc _root_.id vCore).length + (listBitEnc _root_.id tailRec).length =
        (listBitEnc _root_.id v).length := by rw [← List.length_append, ← listBitEnc_id_append, hv_split]
    simp [revListBitEnc_length]; omega)
  have r4a : RunsWithin k₀ k₁ body (.cond (fun v => v.2.2.1) (popRevRecProg kSec kCur) (.act .done))
      s3 ((listBitEnc _root_.id tailRec).length + 3) 0 S s4 := by
    cases hodd : oddF with
    | false =>
      have ht0 : tailRec = [] := htail_cases.1 hodd
      have hvc : vCore = v := by simpa [ht0] using hv_split
      have hs34 : s3 = s4 := by simp [s3, s4, ht0, hvc, listBitEnc_id_nil]
      rw [← hs34]
      exact (RunsWithin.cond_false (by change oddF = false; exact hodd)
        (RunsWithin.act_le .done s3 hws_s3 hws_s3)).mono (by omega) le_rfl le_rfl
    | true =>
      rcases htail_cases.2 hodd with ⟨lastRec, hlast⟩
      have hv_rev : revListBitEnc v = ([true, false] ++ doubleBits lastRec.reverse) ++ revListBitEnc vCore := by
        rw [← hv_split, revListBitEnc_append, hlast]; simp [revListBitEnc]
      have hr := popRevRecProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kSec kCur (Ne.symm hCS) hS0 hS1 hC0 hC1
        s3 lastRec (revListBitEnc vCore) (revListBitEnc_head_ne_false vCore)
        (by simp [s3, mk5, hv_rev])
      have hr' : RunsWithin k₀ k₁ body (popRevRecProg kSec kCur) s3 (2 * lastRec.length + 2) 0 S s4 := by
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws_s3) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        dsimp only [s3, s4, mk5]
        funext j
        by_cases hjS : j = kSec
        · subst j; simp [Function.update, Ne.symm hCS]
        · by_cases hjT : j = kTmp
          · subst j; simp [Function.update, hjS, Ne.symm hCT]
          · by_cases hjH : j = kHalf
            · subst j; simp [Function.update, hjS, hjT, Ne.symm hCH]
            · by_cases hjR : j = kRev
              · subst j; simp [Function.update, hjS, hjT, hjH, Ne.symm hCR]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, hlast, listBitEnc_id_cons, listBitEnc_id_nil, hCR, hCH, hCT, hCS]
                · simp [Function.update, hjS, hjT, hjH, hjR, hjC]
      have hlen_t : (listBitEnc _root_.id tailRec).length = 2 * lastRec.length + 2 := by
        rw [hlast, listBitEnc_id_cons, listBitEnc_id_nil, List.append_nil, recEnc_length]
      exact (RunsWithin.cond_true (by change oddF = true; exact hodd) hr').mono (by omega) le_rfl le_rfl
  -- Phase 4b: interleave `vCore` (on `kSec`) and `u` (on `kRev`) onto `kCur`
  let s4b := mk5 (none, false, false, (revListBitEnc u).head?.isSome, false)
    (listBitEnc _root_.id tailRec) (revListBitEnc u) [] [] (revListBitEnc vCore)
  have hws_s4b : storeWorkSpace k₀ k₁ s4b ≤ S := by
    have : storeWorkSpace k₀ k₁ s4b = storeWorkSpace k₀ k₁ s4 := rfl
    rw [this]; exact hws_s4
  have r4b : RunsWithin k₀ k₁ body
      (.act (.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done)) s4 1 0 S s4b := by
    have hrun : (Action.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done).run s4 = s4b := by
      simp only [Action.run, s4, s4b, mk5, Function.update_of_ne hRS, Function.update_of_ne hRT,
        Function.update_of_ne hRH, Function.update_self]
    rw [← hrun]; exact RunsWithin.act_le _ s4 hws_s4 (by rw [hrun]; exact hws_s4b)
  have hphase4_loop : ∀ (k : ℕ) (us vs acc : List (List Bool)),
      us.length = k → vs.length = k →
      (listBitEnc _root_.id us).length + (listBitEnc _root_.id vs).length + (listBitEnc _root_.id acc).length = L →
      RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.2.1)
          (.seq (popRevRecProg kSec kCur)
          (.seq (popRevRecProg kRev kCur)
                (.act (.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done)))))
        (mk5 (none, false, false, (revListBitEnc us).head?.isSome, false)
          (listBitEnc _root_.id acc) (revListBitEnc us) [] [] (revListBitEnc vs))
        ((listBitEnc _root_.id us).length + (listBitEnc _root_.id vs).length + 2 * k + 1) 0 S
        (mk5 (none, false, false, false, false)
          (listBitEnc _root_.id (interleave us vs ++ acc)) [] [] [] []) := by
    intro k
    induction k with
    | zero =>
      intro us vs acc hu0 hv0 hlen
      have hus : us = [] := List.eq_nil_of_length_eq_zero hu0
      have hvs : vs = [] := List.eq_nil_of_length_eq_zero hv0
      subst hus; subst hvs
      have hws : storeWorkSpace k₀ k₁
          (mk5 (none, false, false, false, false) (listBitEnc _root_.id acc) [] [] [] []) ≤ S :=
        hws5 _ _ _ _ _ _ (by simp [listBitEnc_id_nil] at hlen ⊢; omega)
      simpa [revListBitEnc, listBitEnc_id_nil, interleave] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.2.1) rfl).mono
          le_rfl le_rfl hws
    | succ k ih =>
      intro us vs acc huk hvk hlen
      have hu_ne : us ≠ [] := fun h => by simp [h] at huk
      have hv_ne : vs ≠ [] := fun h => by simp [h] at hvk
      set us' := us.dropLast; set a := us.getLast hu_ne
      set vs' := vs.dropLast; set b := vs.getLast hv_ne
      have hus_eq : us = us' ++ [a] := (List.dropLast_append_getLast hu_ne).symm
      have hvs_eq : vs = vs' ++ [b] := (List.dropLast_append_getLast hv_ne).symm
      rw [hus_eq] at huk hlen ⊢
      rw [hvs_eq] at hvk hlen ⊢
      have hu' : us'.length = k := by simp at huk; omega
      have hv' : vs'.length = k := by simp at hvk; omega
      have hrev_u : revListBitEnc (us' ++ [a]) = ([true, false] ++ doubleBits a.reverse) ++ revListBitEnc us' := by
        rw [revListBitEnc_append]; simp [revListBitEnc]
      have hrev_v : revListBitEnc (vs' ++ [b]) = ([true, false] ++ doubleBits b.reverse) ++ revListBitEnc vs' := by
        rw [revListBitEnc_append]; simp [revListBitEnc]
      have hhead_u : (revListBitEnc (us' ++ [a])).head?.isSome = true := by rw [hrev_u]; rfl
      let st0 := mk5 (none, false, false, true, false)
        (listBitEnc _root_.id acc) (revListBitEnc (us' ++ [a])) [] [] (revListBitEnc (vs' ++ [b]))
      let st1 := mk5 (none, false, false, true, false)
        (listBitEnc _root_.id (b :: acc)) (revListBitEnc (us' ++ [a])) [] [] (revListBitEnc vs')
      let st2 := mk5 (none, false, false, true, false)
        (listBitEnc _root_.id (a :: b :: acc)) (revListBitEnc us') [] [] (revListBitEnc vs')
      let st3 := mk5 (none, false, false, (revListBitEnc us').head?.isSome, false)
        (listBitEnc _root_.id (a :: b :: acc)) (revListBitEnc us') [] [] (revListBitEnc vs')
      have hL_split : (listBitEnc _root_.id us').length + (floydRecEnc a).length +
          (listBitEnc _root_.id vs').length + (floydRecEnc b).length + (listBitEnc _root_.id acc).length = L := by
        rw [listBitEnc_id_append, listBitEnc_id_append, listBitEnc_id_cons, listBitEnc_id_cons,
          listBitEnc_id_nil, List.append_nil, List.append_nil, List.length_append, List.length_append] at hlen
        omega
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := hws5 _ _ _ _ _ _ (by simp [revListBitEnc_length]; omega)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, listBitEnc_id_cons] at hL_split ⊢; rw [listBitEnc_id_append, listBitEnc_id_cons, listBitEnc_id_nil, List.append_nil, List.length_append]; omega)
      have hws2 : storeWorkSpace k₀ k₁ st2 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, listBitEnc_id_cons] at hL_split ⊢; omega)
      have hws3 : storeWorkSpace k₀ k₁ st3 ≤ S := hws5 _ _ _ _ _ _ (by
        simp [revListBitEnc_length, listBitEnc_id_cons] at hL_split ⊢; omega)
      have p1 : RunsWithin k₀ k₁ body (popRevRecProg kSec kCur) st0 (2 * b.length + 2) 0 S st1 := by
        have hr := popRevRecProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kSec kCur (Ne.symm hCS) hS0 hS1 hC0 hC1
          st0 b (revListBitEnc vs') (revListBitEnc_head_ne_false vs') (by simp [st0, mk5, hrev_v])
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws0) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        dsimp only [st0, st1, mk5]
        funext j
        by_cases hjS : j = kSec
        · subst j; simp [Function.update, Ne.symm hCS]
        · by_cases hjT : j = kTmp
          · subst j; simp [Function.update, hjS, Ne.symm hCT]
          · by_cases hjH : j = kHalf
            · subst j; simp [Function.update, hjS, hjT, Ne.symm hCH]
            · by_cases hjR : j = kRev
              · subst j; simp [Function.update, hjS, hjT, hjH, Ne.symm hCR]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, listBitEnc_id_cons, hCS, hCT, hCH, hCR]
                · simp [Function.update, hjS, hjT, hjH, hjR, hjC]
      have p2 : RunsWithin k₀ k₁ body (popRevRecProg kRev kCur) st1 (2 * a.length + 2) 0 S st2 := by
        have hr := popRevRecProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kRev kCur (Ne.symm hCR) hR0 hR1 hC0 hC1
          st1 a (revListBitEnc us') (revListBitEnc_head_ne_false us')
          (by simp [st1, mk5, Function.update_of_ne hRS, Function.update_of_ne hRT, Function.update_of_ne hRH, hrev_u])
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        dsimp only [st1, st2, mk5]
        funext j
        by_cases hjS : j = kSec
        · subst j; simp [Function.update, Ne.symm hRS, Ne.symm hCS]
        · by_cases hjT : j = kTmp
          · subst j; simp [Function.update, Ne.symm hRT, Ne.symm hCT, hjS]
          · by_cases hjH : j = kHalf
            · subst j; simp [Function.update, Ne.symm hRH, Ne.symm hCH, hjS, hjT]
            · by_cases hjR : j = kRev
              · subst j; simp [Function.update, Ne.symm hCR, hjS, hjT, hjH]
              · by_cases hjC : j = kCur
                · subst j; simp [Function.update, listBitEnc_id_cons, hCS, hCT, hCH, hCR]
                · simp [Function.update, hjS, hjT, hjH, hjR, hjC]
      have p3 : RunsWithin k₀ k₁ body
          (.act (.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done)) st2 1 0 S st3 := by
        have hrun : (Action.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done).run st2 = st3 := by
          simp only [Action.run, st2, st3, mk5, Function.update_of_ne hRS, Function.update_of_ne hRT,
            Function.update_of_ne hRH, Function.update_self]
        rw [← hrun]; exact RunsWithin.act_le _ st2 hws2 (by rw [hrun]; exact hws3)
      have rRest := ih us' vs' (a :: b :: acc) hu' hv'
        (by simp [listBitEnc_id_cons]; omega)
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.1) rfl (p1.seq (p2.seq p3)) rRest
      have htime : (2 * b.length + 2) + ((2 * a.length + 2) + 1) +
          ((listBitEnc _root_.id us').length + (listBitEnc _root_.id vs').length + 2 * k + 1) + 1 =
          (listBitEnc _root_.id (us' ++ [a])).length + (listBitEnc _root_.id (vs' ++ [b])).length + 2 * (k + 1) + 1 := by
        rw [listBitEnc_id_append, listBitEnc_id_append, listBitEnc_id_cons, listBitEnc_id_cons,
          listBitEnc_id_nil, List.append_nil, List.append_nil, List.length_append, List.length_append,
          recEnc_length, recEnc_length]
        omega
      have hinter : interleave us' vs' ++ a :: b :: acc = interleave (us' ++ [a]) (vs' ++ [b]) ++ acc := by
        rw [interleave_append_snoc (by omega : us'.length = vs'.length), List.append_assoc]; rfl
      rw [htime, hinter] at rAll
      simpa [st0, hhead_u] using rAll.mono le_rfl (by simp) (by simp)
  let s5 := mk5 (none, false, false, false, false)
    (listBitEnc _root_.id (interleave u vCore ++ tailRec)) [] [] [] []
  have hshuf_eq : interleave u vCore ++ tailRec = shuffle xs := by
    unfold shuffle
    dsimp only
    rw [← interleave_append_right (by omega : u.length = vCore.length) tailRec, hv_split]
  have r4c : RunsWithin k₀ k₁ body
      (.loop (fun v => v.2.2.2.1)
        (.seq (popRevRecProg kSec kCur)
        (.seq (popRevRecProg kRev kCur)
              (.act (.peek kRev (fun _ o => (none, false, false, o.isSome, false)) .done)))))
      s4b ((listBitEnc _root_.id u).length + (listBitEnc _root_.id vCore).length + 2 * m + 1) 0 S s5 := by
    have hv_len_bits : (listBitEnc _root_.id vCore).length + (listBitEnc _root_.id tailRec).length =
        (listBitEnc _root_.id v).length := by rw [← List.length_append, ← listBitEnc_id_append, hv_split]
    exact hphase4_loop m u vCore tailRec hu_len hvCore_len (by omega)
  let sEnd : Store (fun _ : K => Bool) Passσ :=
    ⟨passInit, Function.update s.stk kCur (listBitEnc _root_.id (shuffle xs))⟩
  have hs5_eq : s5 = sEnd := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjS : j = kSec
    · subst j; simp [hSec, Function.update, Ne.symm hCS]
    · by_cases hjT : j = kTmp
      · subst j; simp [hTmp, Function.update, Ne.symm hCT, hjS]
      · by_cases hjH : j = kHalf
        · subst j; simp [hHalf, Function.update, Ne.symm hCH, hjS, hjT]
        · by_cases hjR : j = kRev
          · subst j; simp [hRev, Function.update, Ne.symm hCR, hjS, hjT, hjH]
          · by_cases hjC : j = kCur
            · subst j; simp [hshuf_eq, Function.update, hjS, hjT, hjH, hjR]
            · simp [Function.update, hjS, hjT, hjH, hjR, hjC]
  have hws5_end : storeWorkSpace k₀ k₁ s5 ≤ S := hws5 _ _ _ _ _ _ (by
    simp only [hshuf_eq, listBitEnc_id_shuffle_length, List.length_nil]; dsimp [L]; omega)
  have r5 : RunsWithin k₀ k₁ body (.act (.load (fun _ => passInit) .done)) s5 1 0 S sEnd := by
    rw [hs5_eq] at hws5_end ⊢
    exact RunsWithin.act_le _ sEnd hws5_end hws5_end
  have h2len : 2 * xs.length ≤ L := two_mul_length_le_listBitEnc xs
  have hv_len_bits : (listBitEnc _root_.id vCore).length + (listBitEnc _root_.id tailRec).length =
      (listBitEnc _root_.id v).length := by rw [← List.length_append, ← listBitEnc_id_append, hv_split]
  have rAll := r1.seq (r2a.seq (r2b.seq (r3.seq (r4a.seq (r4b.seq (r4c.seq r5))))))
  exact rAll.mono (by dsimp [M, m] at *; omega) (by simp) (by simp)

/-! ### Primitive 7: `doubleUnaryProg` -/

def doubleUnaryAct (kUn kTmp : K) : Action (fun _ : K => Bool) Passσ :=
  .pop kUn (fun v _ => v)
    (.push kTmp (fun _ => true)
      (.push kTmp (fun _ => true)
        (.peek kUn (fun v o => (none, o.isSome, v.2.2)) .done)))

/-- Doubles a unary stack `kUn` (`unaryEnc n ↦ unaryEnc (2 * n)`) using empty scratch `kTmp`,
preserving `v.2.2`. -/
def doubleUnaryProg (kUn kTmp : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek kUn (fun v o => (none, o.isSome, v.2.2)) .done))
  (.seq (.loop (fun v => v.2.1) (.act (doubleUnaryAct kUn kTmp)))
        (transferMapStackProg kTmp kUn _root_.id passSl))

omit [DecidableEq K] [Fintype K] in
lemma doubleUnaryProg_noPush (kUn kTmp k : K) (h1 : kUn ≠ k) (h2 : kTmp ≠ k) :
    (doubleUnaryProg (P := P) kUn kTmp).noPush k :=
  ⟨trivial, ⟨⟨h2, ⟨h2, trivial⟩⟩, transferMapStackProg_noPush _ _ _ h1 _ _⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma doubleUnaryProg_noPop (kUn kTmp k : K) (h1 : kUn ≠ k) (h2 : kTmp ≠ k) :
    (doubleUnaryProg (P := P) kUn kTmp).noPop k :=
  ⟨trivial, ⟨⟨h1, trivial⟩, transferMapStackProg_noPop _ _ _ h2 _ _⟩⟩

theorem doubleUnaryProg_spec (kUn kTmp : K) (hne : kUn ≠ kTmp)
    (hU0 : kUn ≠ k₀) (hU1 : kUn ≠ k₁) (hT0 : kTmp ≠ k₀) (hT1 : kTmp ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (n : ℕ)
    (hUn : s.stk kUn = unaryEnc n) (hTmp : s.stk kTmp = []) :
    RunsWithin k₀ k₁ body (doubleUnaryProg kUn kTmp) s
      (6 * n + 4) 0 (storeWorkSpace k₀ k₁ s + n)
      ⟨(none, false, s.var.2.2), Function.update s.stk kUn (unaryEnc (2 * n))⟩ := by
  set S := storeWorkSpace k₀ k₁ s + n
  let f22 := s.var.2.2
  have hws_pair : ∀ (v : Passσ) (rem acc : ℕ), rem + acc ≤ 2 * n →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk kUn (unaryEnc rem)) kTmp (unaryEnc acc)⟩ ≤ S := by
    intro v rem acc hle
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hU0 hU1 (unaryEnc rem)
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kUn (unaryEnc rem)⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hT0 hT1 (unaryEnc acc)
    have e2 : s1.stk kTmp = [] := by simp [s1, Function.update_of_ne (Ne.symm hne), hTmp]
    rw [e2, List.length_nil] at w2; rw [hUn] at w1
    simp only [unaryEnc_length] at w1 w2
    dsimp only [s1, S] at w1 w2 ⊢; omega
  have hloop : ∀ (rem acc : ℕ), rem * 2 + acc = 2 * n →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (doubleUnaryAct kUn kTmp)))
        ⟨(none, (unaryEnc rem).head?.isSome, f22),
          Function.update (Function.update s.stk kUn (unaryEnc rem)) kTmp (unaryEnc acc)⟩
        (2 * rem + 1) 0 S
        ⟨(none, false, f22),
          Function.update (Function.update s.stk kUn []) kTmp (unaryEnc (2 * n))⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro acc heq
      have hacc : acc = 2 * n := by omega
      subst hacc
      have hws := hws_pair (none, false, f22) 0 (2 * n) (by omega)
      simpa [unaryEnc] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.1) rfl).mono
          le_rfl le_rfl hws
    | succ rem ih =>
      intro acc heq
      let st0 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f22), Function.update (Function.update s.stk kUn (true :: unaryEnc rem)) kTmp (unaryEnc acc)⟩
      let st1 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, (unaryEnc rem).head?.isSome, f22),
          Function.update (Function.update s.stk kUn (unaryEnc rem)) kTmp (unaryEnc (acc + 2))⟩
      have hstep : (doubleUnaryAct kUn kTmp).run st0 = st1 := by
        simp only [doubleUnaryAct, Action.run, st0, st1, Function.update_of_ne hne, Function.update_self,
          List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjT : j = kTmp
        · subst j; simp [Function.update, Ne.symm hne, unaryEnc, List.replicate_succ]
        · by_cases hjU : j = kUn
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjT, hjU]
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := by
        simpa [st0, unaryEnc, List.replicate_succ] using hws_pair (none, true, f22) (rem + 1) acc (by omega)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S := hws_pair _ rem (acc + 2) (by omega)
      have r1 : RunsWithin k₀ k₁ body (.act (doubleUnaryAct kUn kTmp)) st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have rRest := ih (acc + 2) (by omega)
      simpa [st0, unaryEnc, List.replicate_succ] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by omega) (by simp) (by simp)
  let s1 : Store (fun _ : K => Bool) Passσ :=
    ⟨(none, (unaryEnc n).head?.isSome, f22),
      Function.update (Function.update s.stk kUn (unaryEnc n)) kTmp (unaryEnc 0)⟩
  have hs1_eq : s1 = ⟨(none, (s.stk kUn).head?.isSome, f22), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨by rw [hUn], ?_⟩
    funext j
    by_cases hjT : j = kTmp
    · subst j; simp [hTmp, unaryEnc, Function.update]
    · by_cases hjU : j = kUn
      · subst j; simp [hUn, Function.update, hjT]
      · simp [Function.update, hjT, hjU]
  have r0 : RunsWithin k₀ k₁ body (.act (.peek kUn (fun v o => (none, o.isSome, v.2.2)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s (by omega) (by
      change storeWorkSpace k₀ k₁ ⟨(none, (s.stk kUn).head?.isSome, f22), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar]; omega)
  have r1 := hloop n 0 (by omega)
  let s2 : Store (fun _ : K => Bool) Passσ :=
    ⟨(none, false, f22), Function.update (Function.update s.stk kUn []) kTmp (unaryEnc (2 * n))⟩
  have hws2 : storeWorkSpace k₀ k₁ s2 ≤ S := by
    simpa [s2, unaryEnc] using hws_pair (none, false, f22) 0 (2 * n) (by omega)
  have r2 : RunsWithin k₀ k₁ body (transferMapStackProg kTmp kUn _root_.id passSl) s2 (4 * n + 2) 0 S
      ⟨(none, false, f22), Function.update s.stk kUn (unaryEnc (2 * n))⟩ := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kTmp kUn (Ne.symm hne) _root_.id passSl s2
    have hcond : (kTmp ≠ k₀ ∧ kTmp ≠ k₁) ∨ kUn = k₀ ∨ kUn = k₁ := .inl ⟨hT0, hT1⟩
    have hlen : (s2.stk kTmp).length = 2 * n := by simp [s2, unaryEnc_length]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono (by omega) le_rfl hws2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2]
    funext j
    by_cases hjT : j = kTmp
    · subst j; simp [hTmp, Function.update, Ne.symm hne]
    · by_cases hjU : j = kUn
      · subst j; simp [Function.update, unaryEnc_reverse, hjT]
      · simp [Function.update, hjT, hjU]
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

/-! ### Primitive 8: `binToUnaryClogProg` -/

def binStepAct (kBin kUn kClog : K) : Action (fun _ : K => Bool) Passσ :=
  .pop kBin (fun v o => (o, false, v.2.2.1, v.2.2.2.1, true))
    (.branch (fun v => v.1.getD false)
      (.push kUn (fun _ => true)
        (.branch (fun v => v.2.2.1)
          (.push kClog (fun _ => true)
            (.peek kBin (fun _ o => (none, false, true, true, o.isSome)) .done))
          (.peek kBin (fun _ o => (none, false, true, false, o.isSome)) .done)))
      (.branch (fun v => v.2.2.1)
        (.push kClog (fun _ => true)
          (.peek kBin (fun v o => (none, false, true, v.2.2.2.1, o.isSome)) .done))
        (.peek kBin (fun v o => (none, false, false, v.2.2.2.1, o.isSome)) .done)))

/-- Converts MSB-first binary `(encodingNatBool.encode n).reverse` on `kBin` into BOTH unary
`unaryEnc n` on `kUn` AND unary `unaryEnc (Nat.clog 2 n)` on `kClog`, clearing `kBin` and `kTmp`. -/
def binToUnaryClogProg (kBin kUn kClog kTmp : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek kBin (fun _ o => (none, false, false, false, o.isSome)) .done))
  (.seq (.loop (fun v => v.2.2.2.2)
          (.seq (doubleUnaryProg kUn kTmp)
                (.act (binStepAct kBin kUn kClog))))
        (.cond (fun v => v.2.2.2.1)
          (.act (.push kClog (fun _ => true) (.load (fun _ => passInit) .done)))
          (.act (.load (fun _ => passInit) .done))))

omit [DecidableEq K] [Fintype K] in
lemma binToUnaryClogProg_noPush (kBin kUn kClog kTmp k : K)
    (hU : kUn ≠ k) (hC : kClog ≠ k) (hT : kTmp ≠ k) :
    (binToUnaryClogProg (P := P) kBin kUn kClog kTmp).noPush k :=
  ⟨trivial, ⟨⟨doubleUnaryProg_noPush _ _ _ hU hT,
    ⟨⟨hU, ⟨⟨hC, trivial⟩, trivial⟩⟩, ⟨⟨hC, trivial⟩, trivial⟩⟩⟩,
    ⟨⟨hC, trivial⟩, trivial⟩⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma binToUnaryClogProg_noPop (kBin kUn kClog kTmp k : K)
    (hB : kBin ≠ k) (hU : kUn ≠ k) (hT : kTmp ≠ k) :
    (binToUnaryClogProg (P := P) kBin kUn kClog kTmp).noPop k :=
  ⟨trivial, ⟨⟨doubleUnaryProg_noPop _ _ _ hU hT, ⟨hB, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨trivial, trivial⟩⟩⟩

theorem binToUnaryClogProg_spec (kBin kUn kClog kTmp : K)
    (hBU : kBin ≠ kUn) (hBC : kBin ≠ kClog) (hBT : kBin ≠ kTmp)
    (hUC : kUn ≠ kClog) (hUT : kUn ≠ kTmp) (hCT : kClog ≠ kTmp)
    (hB0 : kBin ≠ k₀) (hB1 : kBin ≠ k₁) (hU0 : kUn ≠ k₀) (hU1 : kUn ≠ k₁)
    (hC0 : kClog ≠ k₀) (hC1 : kClog ≠ k₁) (hT0 : kTmp ≠ k₀) (hT1 : kTmp ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (n : ℕ)
    (hBin : s.stk kBin = (encodingNatBool.encode n).reverse)
    (hUn : s.stk kUn = []) (hClog : s.stk kClog = []) (hTmp : s.stk kTmp = []) :
    RunsWithin k₀ k₁ body (binToUnaryClogProg kBin kUn kClog kTmp) s
      (20 * n + 10) 0 (storeWorkSpace k₀ k₁ s + 3 * n)
      ⟨passInit,
        Function.update (Function.update (Function.update s.stk kBin [])
          kUn (unaryEnc n)) kClog (unaryEnc (Nat.clog 2 n))⟩ := by
  set S := storeWorkSpace k₀ k₁ s + 3 * n
  let mk4 : Passσ → List Bool → ℕ → ℕ → List Bool → Store (fun _ : K => Bool) Passσ :=
    fun v lB u c lT =>
      ⟨v, Function.update (Function.update (Function.update (Function.update s.stk kBin lB)
        kUn (unaryEnc u)) kClog (unaryEnc c)) kTmp lT⟩
  have hws4 : ∀ v lB u c lT, lB.length ≤ (encodingNatBool.encode n).length →
      u + c + lT.length ≤ 3 * n →
      storeWorkSpace k₀ k₁ (mk4 v lB u c lT) ≤ S := by
    intro v lB u c lT hB hsum
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hB0 hB1 lB
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kBin lB⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hU0 hU1 (unaryEnc u)
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk kUn (unaryEnc u)⟩
    have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 v hC0 hC1 (unaryEnc c)
    let s3 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s2.stk kClog (unaryEnc c)⟩
    have w4 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s3 v hT0 hT1 lT
    have eU : s1.stk kUn = [] := by simp [s1, Function.update_of_ne (Ne.symm hBU), hUn]
    have eC : s2.stk kClog = [] := by simp [s2, s1, Function.update_of_ne (Ne.symm hUC), Function.update_of_ne (Ne.symm hBC), hClog]
    have eT : s3.stk kTmp = [] := by simp [s3, s2, s1, Function.update_of_ne (Ne.symm hCT), Function.update_of_ne (Ne.symm hUT), Function.update_of_ne (Ne.symm hBT), hTmp]
    rw [eU, List.length_nil] at w2; rw [eC, List.length_nil] at w3; rw [eT, List.length_nil] at w4
    rw [hBin, List.length_reverse] at w1
    simp only [unaryEnc_length] at w2 w3
    dsimp only [s1, s2, s3, mk4, S] at w1 w2 w3 w4 ⊢
    omega
  -- Case `n = 0`:
  cases n with
  | zero =>
    have hBin0 : s.stk kBin = [] := by simpa [encodeNat_zero] using hBin
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨(none, false, false, false, false), s.stk⟩
    have r0 : RunsWithin k₀ k₁ body (.act (.peek kBin (fun _ o => (none, false, false, false, o.isSome)) .done))
        s 1 0 S s1 := by
      have hrun : (Action.peek kBin (fun _ o => (none, false, false, false, o.isSome)) .done).run s = s1 := by
        simp [Action.run, hBin0, s1]
      rw [← hrun]; exact RunsWithin.act_le _ s (by omega) (by rw [hrun, storeWorkSpace_withVar]; omega)
    have r1 : RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.2.2) (.seq (doubleUnaryProg kUn kTmp) (.act (binStepAct kBin kUn kClog))))
        s1 1 0 S s1 :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by change storeWorkSpace k₀ k₁ s1 ≤ S; rw [storeWorkSpace_withVar]; omega)
    have hs1_end : s1 = ⟨passInit, Function.update (Function.update (Function.update s.stk kBin [])
        kUn (unaryEnc 0)) kClog (unaryEnc (Nat.clog 2 0))⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j
      by_cases hjC : j = kClog
      · subst j; simp [hClog, unaryEnc, Function.update]
      · by_cases hjU : j = kUn
        · subst j; simp [hUn, unaryEnc, Function.update, hjC]
        · by_cases hjB : j = kBin
          · subst j; simp [hBin0, Function.update, hjC, hjU]
          · simp [Function.update, hjC, hjU, hjB]
    have r2 : RunsWithin k₀ k₁ body
        (.cond (fun v => v.2.2.2.1)
          (.act (.push kClog (fun _ => true) (.load (fun _ => passInit) .done)))
          (.act (.load (fun _ => passInit) .done))) s1 2 0 S s1 :=
      RunsWithin.cond_false rfl (RunsWithin.act_le _ s1 (by rw [storeWorkSpace_withVar]; omega)
        (by dsimp only [Action.run, s1]; rw [storeWorkSpace_withVar]; omega))
    rw [← hs1_end]
    exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)
  | succ m =>
    set n := m + 1
    rcases encodeNat_reverse_spec (n := n) (by omega) with ⟨rest, hrev, heval, hclog⟩
    have hBin_eq : s.stk kBin = true :: rest := by rw [hBin, hrev]
    have hrest_len : rest.length + 1 = (encodingNatBool.encode n).length := by
      have := congrArg List.length hrev; simpa using this.symm
    have hrest_le_n : rest.length ≤ n := by have := encodeNat_length_le n; omega
    -- Inner loop induction starting from `seen1 = true`, `bs` remaining, `kUn = acc`, `kClog = cAcc`, `seen2`
    have hloop_rest : ∀ (bs : List Bool) (acc cAcc : ℕ) (seen2 : Bool),
        bs.length ≤ rest.length →
        evalMSB acc bs = n →
        cAcc + bs.length + (if seen2 || bs.any _root_.id then 1 else 0) = Nat.clog 2 n →
        RunsWithin k₀ k₁ body
          (.loop (fun v => v.2.2.2.2) (.seq (doubleUnaryProg kUn kTmp) (.act (binStepAct kBin kUn kClog))))
          (mk4 (none, false, true, seen2, bs.head?.isSome) bs acc cAcc [])
          (6 * (n - acc) + 7 * bs.length + 1) 0 S
          (mk4 (none, false, true, seen2 || bs.any _root_.id, false) [] n (cAcc + bs.length) []) := by
      intro bs
      induction bs with
      | nil =>
        intro acc cAcc seen2 _ hev hc
        have hacc : acc = n := by simpa [evalMSB] using hev
        subst hacc
        have hclog_le : Nat.clog 2 n ≤ n := clog_le_self n
        have hws : storeWorkSpace k₀ k₁ (mk4 (none, false, true, seen2, false) [] n cAcc []) ≤ S :=
          hws4 _ [] n cAcc [] (by simp) (by simp; omega)
        simpa using (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.2.2) rfl).mono
          (by omega) le_rfl hws
      | cons b bs' ih =>
        intro acc cAcc seen2 hblen hev hc
        set acc' := 2 * acc + if b then 1 else 0
        have hev' : evalMSB acc' bs' = n := by simpa [evalMSB, acc'] using hev
        have hacc'_le : acc' ≤ n := by
          rw [← hev', evalMSB_eq_shift]
          have hpos : 1 ≤ 2 ^ bs'.length := Nat.one_le_pow _ _ (by decide)
          calc acc' = acc' * 1 := (mul_one _).symm
            _ ≤ acc' * 2 ^ bs'.length := Nat.mul_le_mul_left _ hpos
            _ ≤ acc' * 2 ^ bs'.length + evalMSB 0 bs' := Nat.le_add_right _ _
        have hclog_le : Nat.clog 2 n ≤ n := clog_le_self n
        let st0 := mk4 (none, false, true, seen2, true) (b :: bs') acc cAcc []
        let st1 := mk4 (none, false, true, seen2, true) (b :: bs') (2 * acc) cAcc []
        let st2 := mk4 (none, false, true, seen2 || b, bs'.head?.isSome) bs' acc' (cAcc + 1) []
        have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S :=
          hws4 _ (b :: bs') acc cAcc [] (by omega) (by simp; omega)
        have hws1_add : storeWorkSpace k₀ k₁ st0 + acc ≤ S := by
          have h := hws4 (none, false, true, seen2, true) (b :: bs') (2 * acc) cAcc [] (by omega) (by simp; omega)
          -- Bound `storeWorkSpace st0 + acc` directly:
          have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s (none, false, true, seen2, true) hB0 hB1 (b :: bs')
          let t1 : Store (fun _ : K => Bool) Passσ := ⟨(none, false, true, seen2, true), Function.update s.stk kBin (b :: bs')⟩
          have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) t1 (none, false, true, seen2, true) hU0 hU1 (unaryEnc acc)
          let t2 : Store (fun _ : K => Bool) Passσ := ⟨(none, false, true, seen2, true), Function.update t1.stk kUn (unaryEnc acc)⟩
          have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) t2 (none, false, true, seen2, true) hC0 hC1 (unaryEnc cAcc)
          let t3 : Store (fun _ : K => Bool) Passσ := ⟨(none, false, true, seen2, true), Function.update t2.stk kClog (unaryEnc cAcc)⟩
          have w4 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) t3 (none, false, true, seen2, true) hT0 hT1 []
          have eU : t1.stk kUn = [] := by simp [t1, Function.update_of_ne (Ne.symm hBU), hUn]
          have eC : t2.stk kClog = [] := by simp [t2, t1, Function.update_of_ne (Ne.symm hUC), Function.update_of_ne (Ne.symm hBC), hClog]
          have eT : t3.stk kTmp = [] := by simp [t3, t2, t1, Function.update_of_ne (Ne.symm hCT), Function.update_of_ne (Ne.symm hUT), Function.update_of_ne (Ne.symm hBT), hTmp]
          rw [eU, List.length_nil] at w2; rw [eC, List.length_nil] at w3; rw [eT, List.length_nil] at w4
          rw [hBin, List.length_reverse] at w1
          simp only [unaryEnc_length] at w2 w3
          dsimp only [st0, t1, t2, t3, mk4, S] at w1 w2 w3 w4 ⊢
          omega
        have p1 : RunsWithin k₀ k₁ body (doubleUnaryProg kUn kTmp) st0 (6 * acc + 4) 0 S st1 := by
          have hr := doubleUnaryProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kUn kTmp hUT hU0 hU1 hT0 hT1 st0 acc
            (by simp [st0, mk4, Function.update_of_ne hUT, Function.update_of_ne hUC])
            (by simp [st0, mk4])
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1_add) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          dsimp only [st0, st1, mk4]
          funext j
          by_cases hjT : j = kTmp
          · subst j; simp [Function.update, Ne.symm hUT]
          · by_cases hjC : j = kClog
            · subst j; simp [Function.update, Ne.symm hUC, hjT]
            · by_cases hjU : j = kUn
              · subst j; simp [Function.update, hjT, hjC]
              · simp [Function.update, hjT, hjC, hjU]
        have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S := p1.end_le_space
        have hws2 : storeWorkSpace k₀ k₁ st2 ≤ S :=
          hws4 _ bs' acc' (cAcc + 1) [] (by simp at hblen; omega) (by simp; omega)
        have p2 : RunsWithin k₀ k₁ body (.act (binStepAct kBin kUn kClog)) st1 1 0 S st2 := by
          have hstep : (binStepAct kBin kUn kClog).run st1 = st2 := by
            cases b with
            | false =>
              simp only [binStepAct, Action.run, st1, st2, mk4, Function.update_of_ne hBT,
                Function.update_of_ne hBC, Function.update_of_ne hBU, Function.update_self,
                List.head?_cons, List.tail_cons, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
                Bool.or_false]
              refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
              funext j
              by_cases hjT : j = kTmp
              · subst j; simp [Function.update, Ne.symm hBT, Ne.symm hCT]
              · by_cases hjC : j = kClog
                · subst j; simp [Function.update, Ne.symm hBC, unaryEnc, List.replicate_succ, hCT]
                · by_cases hjU : j = kUn
                  · subst j; simp [Function.update, Ne.symm hBU, hUC, hUT, acc']
                  · by_cases hjB : j = kBin
                    · subst j; simp [Function.update, hBC, hBU, hBT]
                    · simp [Function.update, hjT, hjC, hjU, hjB]
            | true =>
              simp only [binStepAct, Action.run, st1, st2, mk4, Function.update_of_ne hBT,
                Function.update_of_ne hBC, Function.update_of_ne hBU, Function.update_self,
                List.head?_cons, List.tail_cons, Option.getD_some, ↓reduceIte, Bool.or_true]
              refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
              funext j
              by_cases hjT : j = kTmp
              · subst j; simp [Function.update, Ne.symm hBT, Ne.symm hUT, Ne.symm hCT]
              · by_cases hjC : j = kClog
                · subst j; simp [Function.update, Ne.symm hBC, Ne.symm hUC, unaryEnc, List.replicate_succ, hCT]
                · by_cases hjU : j = kUn
                  · subst j; simp [Function.update, Ne.symm hBU, hUC, hUT, unaryEnc, List.replicate_succ, acc']
                  · by_cases hjB : j = kBin
                    · subst j; simp [Function.update, hBC, hBU, hBT]
                    · simp [Function.update, hjT, hjC, hjU, hjB]
          rw [← hstep]; exact RunsWithin.act_le _ st1 hws1 (by rw [hstep]; exact hws2)
        have hc' : (cAcc + 1) + bs'.length + (if (seen2 || b) || bs'.any _root_.id then 1 else 0) = Nat.clog 2 n := by
          simpa [List.any_cons, Bool.or_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
        have rRest := ih acc' (cAcc + 1) (seen2 || b) (by simp at hblen; omega) hev' hc'
        have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq p2) rRest
        have htime : (6 * acc + 4) + 1 + (6 * (n - acc') + 7 * bs'.length + 1) + 1 ≤
            6 * (n - acc) + 7 * (b :: bs').length + 1 := by
          simp only [List.length_cons]; dsimp [acc'] at *; omega
        have hend : mk4 (none, false, true, (seen2 || b) || bs'.any _root_.id, false) [] n (cAcc + 1 + bs'.length) [] =
            mk4 (none, false, true, seen2 || (b :: bs').any _root_.id, false) [] n (cAcc + (b :: bs').length) [] := by
          have hnum : cAcc + 1 + bs'.length = cAcc + (b :: bs').length := by simp; omega
          rw [hnum]; simp [List.any_cons, Bool.or_assoc]
        rw [hend] at rAll
        simpa [st0] using rAll.mono htime (by simp) (by simp)
    -- Assemble: initial peek -> first bit (`true`) -> `hloop_rest` -> final `cond`!
    let s1 := mk4 (none, false, false, false, true) (true :: rest) 0 0 []
    have hs1_eq : s1 = ⟨(none, false, false, false, (s.stk kBin).head?.isSome), s.stk⟩ := by
      refine (Store.mk.injEq ..).mpr ⟨by rw [hBin_eq]; rfl, ?_⟩
      funext j
      by_cases hjT : j = kTmp
      · subst j; simp [hTmp, Function.update]
      · by_cases hjC : j = kClog
        · subst j; simp [hClog, unaryEnc, Function.update, hjT]
        · by_cases hjU : j = kUn
          · subst j; simp [hUn, unaryEnc, Function.update, hjT, hjC]
          · by_cases hjB : j = kBin
            · subst j; simp [hBin_eq, Function.update, hjT, hjC, hjU]
            · simp [Function.update, hjT, hjC, hjU, hjB]
    have r0 : RunsWithin k₀ k₁ body (.act (.peek kBin (fun _ o => (none, false, false, false, o.isSome)) .done))
        s 1 0 S s1 := by
      rw [hs1_eq]
      exact RunsWithin.act_le _ s (by omega) (by
        change storeWorkSpace k₀ k₁ ⟨(none, false, false, false, (s.stk kBin).head?.isSome), s.stk⟩ ≤ S
        rw [storeWorkSpace_withVar]; omega)
    -- First iteration of outer loop (`true :: rest`, `acc = 0`, `seen1 = false`)
    have hws_s1 : storeWorkSpace k₀ k₁ s1 ≤ S := hws4 _ (true :: rest) 0 0 [] (by simp; omega) (by simp)
    have r1_dbl : RunsWithin k₀ k₁ body (doubleUnaryProg kUn kTmp) s1 4 0 S s1 := by
      have hr := doubleUnaryProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kUn kTmp hUT hU0 hU1 hT0 hT1 s1 0
        (by simp [s1, mk4, Function.update_of_ne hUT, Function.update_of_ne hUC])
        (by simp [s1, mk4])
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      dsimp only [s1, mk4]
      funext j
      by_cases hjT : j = kTmp
      · subst j; simp [Function.update, Ne.symm hUT]
      · by_cases hjC : j = kClog
        · subst j; simp [Function.update, Ne.symm hUC, hjT]
        · by_cases hjU : j = kUn
          · subst j; simp [Function.update, hjT, hjC]
          · simp [Function.update, hjT, hjC, hjU]
    let s2 := mk4 (none, false, true, false, rest.head?.isSome) rest 1 0 []
    have hws_s2 : storeWorkSpace k₀ k₁ s2 ≤ S := hws4 _ rest 1 0 [] (by omega) (by simp; omega)
    have r1_step : RunsWithin k₀ k₁ body (.act (binStepAct kBin kUn kClog)) s1 1 0 S s2 := by
      have hstep : (binStepAct kBin kUn kClog).run s1 = s2 := by
        simp only [binStepAct, Action.run, s1, s2, mk4, Function.update_of_ne hBT,
          Function.update_of_ne hBC, Function.update_of_ne hBU, Function.update_self,
          List.head?_cons, List.tail_cons, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjT : j = kTmp
        · subst j; simp [Function.update, Ne.symm hBT, Ne.symm hUT]
        · by_cases hjC : j = kClog
          · subst j; simp [Function.update, Ne.symm hBC, Ne.symm hUC, hCT]
          · by_cases hjU : j = kUn
            · subst j; simp [Function.update, Ne.symm hBU, hUC, hUT, unaryEnc]
            · by_cases hjB : j = kBin
              · subst j; simp [Function.update, hBC, hBU, hBT]
              · simp [Function.update, hjT, hjC, hjU, hjB]
      rw [← hstep]; exact RunsWithin.act_le _ s1 hws_s1 (by rw [hstep]; exact hws_s2)
    have r1_rest := hloop_rest rest 1 0 false le_rfl heval (by simpa using hclog.symm)
    have rLoop := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (r1_dbl.seq r1_step) r1_rest
    let s3 := mk4 (none, false, true, rest.any _root_.id, false) [] n rest.length []
    let sEnd : Store (fun _ : K => Bool) Passσ :=
      ⟨passInit, Function.update (Function.update (Function.update s.stk kBin [])
        kUn (unaryEnc n)) kClog (unaryEnc (Nat.clog 2 n))⟩
    have hws_s3 : storeWorkSpace k₀ k₁ s3 ≤ S := hws4 _ [] n rest.length [] (by simp) (by simp; omega)
    have hws_sEnd : storeWorkSpace k₀ k₁ sEnd ≤ S := by
      have h := hws4 passInit [] n (Nat.clog 2 n) [] (by simp) (by have := clog_le_self n; simp; omega)
      have heq : mk4 passInit [] n (Nat.clog 2 n) [] = sEnd := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjT : j = kTmp
        · subst j; simp [hTmp, Function.update, Ne.symm hBT, Ne.symm hUT, Ne.symm hCT]
        · simp [Function.update, hjT]
      rwa [heq] at h
    have rCond : RunsWithin k₀ k₁ body
        (.cond (fun v => v.2.2.2.1)
          (.act (.push kClog (fun _ => true) (.load (fun _ => passInit) .done)))
          (.act (.load (fun _ => passInit) .done))) s3 2 0 S sEnd := by
      cases hany : rest.any _root_.id with
      | false =>
        have hclog_eq : rest.length = Nat.clog 2 n := by simpa [hany] using hclog.symm
        have hrun : (Action.load (fun _ : Passσ => passInit) .done).run s3 = sEnd := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          dsimp only [Action.run, s3, sEnd, mk4]
          funext j
          by_cases hjT : j = kTmp
          · subst j; simp [hTmp, Function.update, Ne.symm hBT, Ne.symm hUT, Ne.symm hCT]
          · simp [Function.update, hjT, hclog_eq]
        have rA : RunsWithin k₀ k₁ body (.act (.load (fun _ => passInit) .done)) s3 1 0 S sEnd := by
          rw [← hrun]; exact RunsWithin.act_le _ s3 hws_s3 (by rw [hrun]; exact hws_sEnd)
        exact RunsWithin.cond_false (by change rest.any _root_.id = false; exact hany) rA
      | true =>
        have hclog_eq : rest.length + 1 = Nat.clog 2 n := by simpa [hany] using hclog.symm
        have hrun : (Action.push kClog (fun _ : Passσ => true) (.load (fun _ => passInit) .done)).run s3 = sEnd := by
          simp only [Action.run, s3, sEnd, mk4, Function.update_of_ne hCT, Function.update_self]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjT : j = kTmp
          · subst j; simp [hTmp, Function.update, Ne.symm hBT, Ne.symm hUT, Ne.symm hCT]
          · by_cases hjC : j = kClog
            · subst j; simp [Function.update, ← hclog_eq, unaryEnc, List.replicate_succ]
            · simp [Function.update, hjT, hjC]
        have rA : RunsWithin k₀ k₁ body (.act (.push kClog (fun _ => true) (.load (fun _ => passInit) .done))) s3 1 0 S sEnd := by
          rw [← hrun]; exact RunsWithin.act_le _ s3 hws_s3 (by rw [hrun]; exact hws_sEnd)
        exact RunsWithin.cond_true (by change rest.any _root_.id = true; exact hany) rA
    have rLoop' : RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.2.2) (.seq (doubleUnaryProg kUn kTmp) (.act (binStepAct kBin kUn kClog))))
        s1 (4 + 1 + (6 * (n - 1) + 7 * rest.length + 1) + 1) 0 S s3 := by
      simpa [s3] using rLoop
    exact (r0.seq (rLoop'.seq rCond)).mono (by omega) (by simp) (by simp)

/-! ### Primitive 9: `pow2UnaryProg` -/

/-- Computes `unaryEnc (2 ^ a)` on `kPow` from `kA = unaryEnc a`, preserving `kA` and using
empty scratch stacks `kASave, kTmp`. -/
def pow2UnaryProg (kA kASave kPow kTmp : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.push kPow (fun _ => true)
         (.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done)))
  (.seq (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop kA (fun v _ => v) (.push kASave (fun _ => true) .done)))
          (.seq (doubleUnaryProg kPow kTmp)
                (.act (.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done)))))
        (transferMapStackProg kASave kA _root_.id passSl))

omit [DecidableEq K] [Fintype K] in
lemma pow2UnaryProg_noPush (kA kASave kPow kTmp k : K)
    (hA : kA ≠ k) (hAS : kASave ≠ k) (hP : kPow ≠ k) (hT : kTmp ≠ k) :
    (pow2UnaryProg (P := P) kA kASave kPow kTmp).noPush k :=
  ⟨⟨hP, trivial⟩, ⟨⟨⟨hAS, trivial⟩, ⟨doubleUnaryProg_noPush _ _ _ hP hT, trivial⟩⟩,
    transferMapStackProg_noPush _ _ _ hA _ _⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma pow2UnaryProg_noPop (kA kASave kPow kTmp k : K)
    (hA : kA ≠ k) (hAS : kASave ≠ k) (hP : kPow ≠ k) (hT : kTmp ≠ k) :
    (pow2UnaryProg (P := P) kA kASave kPow kTmp).noPop k :=
  ⟨trivial, ⟨⟨⟨hA, trivial⟩, ⟨doubleUnaryProg_noPop _ _ _ hP hT, trivial⟩⟩,
    transferMapStackProg_noPop _ _ _ hAS _ _⟩⟩

theorem pow2UnaryProg_spec (kA kASave kPow kTmp : K)
    (hAA : kA ≠ kASave) (hAP : kA ≠ kPow) (hAT : kA ≠ kTmp)
    (hSP : kASave ≠ kPow) (hST : kASave ≠ kTmp) (hPT : kPow ≠ kTmp)
    (hA0 : kA ≠ k₀) (hA1 : kA ≠ k₁) (hS0 : kASave ≠ k₀) (hS1 : kASave ≠ k₁)
    (hP0 : kPow ≠ k₀) (hP1 : kPow ≠ k₁) (hT0 : kTmp ≠ k₀) (hT1 : kTmp ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (a : ℕ)
    (hA : s.stk kA = unaryEnc a) (hAS : s.stk kASave = [])
    (hPow : s.stk kPow = []) (hTmp : s.stk kTmp = []) :
    RunsWithin k₀ k₁ body (pow2UnaryProg kA kASave kPow kTmp) s
      (16 * 2 ^ a + 6) 0 (storeWorkSpace k₀ k₁ s + 2 * 2 ^ a)
      ⟨passInit, Function.update s.stk kPow (unaryEnc (2 ^ a))⟩ := by
  set S := storeWorkSpace k₀ k₁ s + 2 * 2 ^ a
  let mk4 : Passσ → ℕ → ℕ → ℕ → List Bool → Store (fun _ : K => Bool) Passσ :=
    fun v nA nS nP lT =>
      ⟨v, Function.update (Function.update (Function.update (Function.update s.stk kA (unaryEnc nA))
        kASave (unaryEnc nS)) kPow (unaryEnc nP)) kTmp lT⟩
  have hws4_add : ∀ v nA nS nP extra, nA + nS = a → nP + extra ≤ 2 * 2 ^ a →
      storeWorkSpace k₀ k₁ (mk4 v nA nS nP []) + extra ≤ S := by
    intro v nA nS nP extra hsum hP
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hA0 hA1 (unaryEnc nA)
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kA (unaryEnc nA)⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hS0 hS1 (unaryEnc nS)
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk kASave (unaryEnc nS)⟩
    have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 v hP0 hP1 (unaryEnc nP)
    let s3 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s2.stk kPow (unaryEnc nP)⟩
    have w4 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s3 v hT0 hT1 []
    have eS : s1.stk kASave = [] := by simp [s1, Function.update_of_ne (Ne.symm hAA), hAS]
    have eP : s2.stk kPow = [] := by simp [s2, s1, Function.update_of_ne (Ne.symm hSP), Function.update_of_ne (Ne.symm hAP), hPow]
    have eT : s3.stk kTmp = [] := by simp [s3, s2, s1, Function.update_of_ne (Ne.symm hPT), Function.update_of_ne (Ne.symm hST), Function.update_of_ne (Ne.symm hAT), hTmp]
    rw [eS, List.length_nil] at w2; rw [eP, List.length_nil] at w3; rw [eT, List.length_nil] at w4
    rw [hA] at w1
    simp only [unaryEnc_length] at w1 w2 w3
    dsimp only [s1, s2, s3, mk4, S] at w1 w2 w3 w4 ⊢
    omega
  have hloop : ∀ (rem sv cur : ℕ), rem + sv = a → cur * 2 ^ rem = 2 ^ a →
      RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop kA (fun v _ => v) (.push kASave (fun _ => true) .done)))
          (.seq (doubleUnaryProg kPow kTmp)
                (.act (.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done)))))
        (mk4 (none, false, false, false, (unaryEnc rem).head?.isSome) rem sv cur [])
        (6 * (2 ^ a - cur) + 7 * rem + 1) 0 S
        (mk4 (none, false, false, false, false) 0 a (2 ^ a) []) := by
    intro rem
    induction rem with
    | zero =>
      intro sv cur hsum hpow
      have hsv : sv = a := by omega
      have hcur : cur = 2 ^ a := by simpa using hpow
      subst sv; subst cur
      have hws : storeWorkSpace k₀ k₁ (mk4 (none, false, false, false, false) 0 a (2 ^ a) []) ≤ S := by
        have := hws4_add (none, false, false, false, false) 0 a (2 ^ a) 0 (by omega) (by omega)
        omega
      simpa [unaryEnc] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.2.2) rfl).mono
          (by omega) le_rfl hws
    | succ rem ih =>
      intro sv cur hsum hpow
      have hcur2_eq : (2 * cur) * 2 ^ rem = 2 ^ a := by
        rw [pow_succ'] at hpow; linarith
      have hcur2_le : 2 * cur ≤ 2 ^ a := by
        rw [← hcur2_eq]
        have hpos : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by decide)
        calc 2 * cur = (2 * cur) * 1 := (mul_one _).symm
          _ ≤ (2 * cur) * 2 ^ rem := Nat.mul_le_mul_left _ hpos
      let st0 := mk4 (none, false, false, false, true) (rem + 1) sv cur []
      let st1 := mk4 (none, false, false, false, true) rem (sv + 1) cur []
      let st2 := mk4 (none, false, false, false, true) rem (sv + 1) (2 * cur) []
      let st3 := mk4 (none, false, false, false, (unaryEnc rem).head?.isSome) rem (sv + 1) (2 * cur) []
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := by
        have := hws4_add (none, false, false, false, true) (rem + 1) sv cur 0 (by omega) (by omega); omega
      have hws1_add : storeWorkSpace k₀ k₁ st1 + cur ≤ S :=
        hws4_add (none, false, false, false, true) rem (sv + 1) cur cur (by omega) (by omega)
      have hws2 : storeWorkSpace k₀ k₁ st2 ≤ S := by
        have := hws4_add (none, false, false, false, true) rem (sv + 1) (2 * cur) 0 (by omega) (by omega); omega
      have hws3 : storeWorkSpace k₀ k₁ st3 ≤ S := by
        have := hws4_add (none, false, false, false, (unaryEnc rem).head?.isSome) rem (sv + 1) (2 * cur) 0 (by omega) (by omega); omega
      have p1 : RunsWithin k₀ k₁ body (.act (.pop kA (fun v _ => v) (.push kASave (fun _ => true) .done))) st0 1 0 S st1 := by
        have hstep : (Action.pop kA (fun v _ => v) (.push kASave (fun _ => true) .done)).run st0 = st1 := by
          simp only [Action.run, st0, st1, mk4, Function.update_of_ne hAT, Function.update_of_ne hAP,
            Function.update_of_ne hAA, Function.update_self, unaryEnc, List.replicate_succ, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjT : j = kTmp
          · subst j; simp [Function.update, Ne.symm hAT, Ne.symm hST]
          · by_cases hjP : j = kPow
            · subst j; simp [Function.update, Ne.symm hAP, Ne.symm hSP, hjT]
            · by_cases hjS : j = kASave
              · subst j; simp [Function.update, Ne.symm hAA, hSP, hST]
              · by_cases hjA : j = kA
                · subst j; simp [Function.update, hAA, hAP, hAT]
                · simp [Function.update, hjT, hjP, hjS, hjA]
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; omega)
      have p2 : RunsWithin k₀ k₁ body (doubleUnaryProg kPow kTmp) st1 (6 * cur + 4) 0 S st2 := by
        have hr := doubleUnaryProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kPow kTmp hPT hP0 hP1 hT0 hT1 st1 cur
          (by simp [st1, mk4, Function.update_of_ne hPT])
          (by simp [st1, mk4])
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1_add) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        dsimp only [st1, st2, mk4]
        funext j
        by_cases hjT : j = kTmp
        · subst j; simp [Function.update, Ne.symm hPT]
        · by_cases hjP : j = kPow
          · subst j; simp [Function.update, hjT]
          · simp [Function.update, hjT, hjP]
      have p3 : RunsWithin k₀ k₁ body
          (.act (.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done)) st2 1 0 S st3 := by
        have hstep : (Action.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done).run st2 = st3 := by
          simp only [Action.run, st2, st3, mk4, Function.update_of_ne hAT, Function.update_of_ne hAP,
            Function.update_of_ne hAA, Function.update_self]
        rw [← hstep]; exact RunsWithin.act_le _ st2 hws2 (by rw [hstep]; exact hws3)
      have rRest := ih (sv + 1) (2 * cur) (by omega) hcur2_eq
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq (p2.seq p3)) rRest
      have htime : 1 + (6 * cur + 4 + 1) + (6 * (2 ^ a - 2 * cur) + 7 * rem + 1) + 1 ≤
          6 * (2 ^ a - cur) + 7 * (rem + 1) + 1 := by omega
      simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono htime (by simp) (by simp)
  -- Assemble prologue + loop + restore
  let s1 := mk4 (none, false, false, false, (unaryEnc a).head?.isSome) a 0 1 []
  have hws_s1 : storeWorkSpace k₀ k₁ s1 ≤ S := by
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have := hws4_add (none, false, false, false, (unaryEnc a).head?.isSome) a 0 1 0 (by omega) (by omega)
    omega
  have r0 : RunsWithin k₀ k₁ body
      (.act (.push kPow (fun _ => true) (.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done)))
      s 1 0 S s1 := by
    have hstep : (Action.push kPow (fun _ : Passσ => true)
        (.peek kA (fun _ o => (none, false, false, false, o.isSome)) .done)).run s = s1 := by
      simp only [Action.run, s1, mk4, Function.update_of_ne hAP, hA]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j
      by_cases hjT : j = kTmp
      · subst j; simp [hTmp, Function.update, Ne.symm hPT]
      · by_cases hjP : j = kPow
        · subst j; simp [hPow, unaryEnc, Function.update, hjT]
        · by_cases hjS : j = kASave
          · subst j; simp [hAS, unaryEnc, Function.update, hjT, hjP]
          · by_cases hjA : j = kA
            · subst j; simp [hA, Function.update, hjT, hjP, hjS]
            · simp [Function.update, hjT, hjP, hjS, hjA]
    rw [← hstep]; exact RunsWithin.act_le _ s (by omega) (by rw [hstep]; exact hws_s1)
  have r1 := hloop a 0 1 (by omega) (by simp)
  let s2 := mk4 (none, false, false, false, false) 0 a (2 ^ a) []
  have hws_s2 : storeWorkSpace k₀ k₁ s2 ≤ S := by
    have := hws4_add (none, false, false, false, false) 0 a (2 ^ a) 0 (by omega) (by omega); omega
  have r2 : RunsWithin k₀ k₁ body (transferMapStackProg kASave kA _root_.id passSl) s2 (2 * a + 2) 0 S
      ⟨passInit, Function.update s.stk kPow (unaryEnc (2 ^ a))⟩ := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kASave kA (Ne.symm hAA) _root_.id passSl s2
    have hcond : (kASave ≠ k₀ ∧ kASave ≠ k₁) ∨ kA = k₀ ∨ kA = k₁ := .inl ⟨hS0, hS1⟩
    have hlen : (s2.stk kASave).length = a := by
      simp [s2, mk4, Function.update_of_ne hST, Function.update_of_ne hSP, unaryEnc_length]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws_s2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2, mk4]
    funext j
    by_cases hjT : j = kTmp
    · subst j; simp [hTmp, Function.update, Ne.symm hAT, Ne.symm hST, Ne.symm hPT]
    · by_cases hjP : j = kPow
      · subst j; simp [Function.update, Ne.symm hAP, Ne.symm hSP, hjT]
      · by_cases hjS : j = kASave
        · subst j; simp [hAS, Function.update, Ne.symm hAA, hjP]
        · by_cases hjA : j = kA
          · subst j; simp [hA, unaryEnc, Function.update, hjT, hjP, hjS, hSP, hST]
          · simp [Function.update, hjT, hjP, hjS, hjA]
  have ha_le : a ≤ 2 ^ a := le_of_lt Nat.lt_two_pow_self
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

/-! ### Primitive 10: `subUnaryProg` -/

def subUnaryAct (kVal kSub kTmp : K) : Action (fun _ : K => Bool) Passσ :=
  .pop kSub (fun v _ => v)
    (.push kTmp (fun _ => true)
      (.pop kVal (fun v _ => v)
        (.peek kSub (fun _ o => (none, o.isSome, false, false, false)) .done)))

/-- Subtracts unary `kSub` (`u`) from unary `kVal` (`v`), leaving `kVal = unaryEnc (v - u)`,
preserving `kSub`, and keeping `kTmp = []`, with ZERO extra working space! -/
def subUnaryProg (kVal kSub kTmp : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek kSub (fun _ o => (none, o.isSome, false, false, false)) .done))
  (.seq (.loop (fun v => v.2.1) (.act (subUnaryAct kVal kSub kTmp)))
        (transferMapStackProg kTmp kSub _root_.id passSl))

omit [DecidableEq K] [Fintype K] in
lemma subUnaryProg_noPush (kVal kSub kTmp k : K) (hS : kSub ≠ k) (hT : kTmp ≠ k) :
    (subUnaryProg (P := P) kVal kSub kTmp).noPush k :=
  ⟨trivial, ⟨⟨hT, trivial⟩, transferMapStackProg_noPush _ _ _ hS _ _⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma subUnaryProg_noPop (kVal kSub kTmp k : K) (hV : kVal ≠ k) (hS : kSub ≠ k) (hT : kTmp ≠ k) :
    (subUnaryProg (P := P) kVal kSub kTmp).noPop k :=
  ⟨trivial, ⟨⟨hS, ⟨hV, trivial⟩⟩, transferMapStackProg_noPop _ _ _ hT _ _⟩⟩

theorem subUnaryProg_spec (kVal kSub kTmp : K)
    (hVS : kVal ≠ kSub) (hVT : kVal ≠ kTmp) (hST : kSub ≠ kTmp)
    (hV0 : kVal ≠ k₀) (hV1 : kVal ≠ k₁) (hS0 : kSub ≠ k₀) (hS1 : kSub ≠ k₁)
    (hT0 : kTmp ≠ k₀) (hT1 : kTmp ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (v u : ℕ)
    (hVal : s.stk kVal = unaryEnc v) (hSub : s.stk kSub = unaryEnc u) (hTmp : s.stk kTmp = []) :
    RunsWithin k₀ k₁ body (subUnaryProg kVal kSub kTmp) s
      (4 * u + 4) 0 (storeWorkSpace k₀ k₁ s)
      ⟨passInit, Function.update s.stk kVal (unaryEnc (v - u))⟩ := by
  set S := storeWorkSpace k₀ k₁ s
  let mk3 : Passσ → ℕ → ℕ → ℕ → Store (fun _ : K => Bool) Passσ := fun reg nV nS nT =>
    ⟨reg, Function.update (Function.update (Function.update s.stk kVal (unaryEnc nV))
      kSub (unaryEnc nS)) kTmp (unaryEnc nT)⟩
  have hws3 : ∀ reg nV nS nT, nV ≤ v → nS + nT = u → storeWorkSpace k₀ k₁ (mk3 reg nV nS nT) ≤ S := by
    intro reg nV nS nT hV hST_eq
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s reg hV0 hV1 (unaryEnc nV)
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨reg, Function.update s.stk kVal (unaryEnc nV)⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 reg hS0 hS1 (unaryEnc nS)
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨reg, Function.update s1.stk kSub (unaryEnc nS)⟩
    have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 reg hT0 hT1 (unaryEnc nT)
    have eS : s1.stk kSub = unaryEnc u := by simp [s1, Function.update_of_ne (Ne.symm hVS), hSub]
    have eT : s2.stk kTmp = [] := by simp [s2, s1, Function.update_of_ne (Ne.symm hST), Function.update_of_ne (Ne.symm hVT), hTmp]
    rw [eS] at w2; rw [eT, List.length_nil] at w3; rw [hVal] at w1
    simp only [unaryEnc_length] at w1 w2 w3
    dsimp only [s1, s2, mk3, S] at w1 w2 w3 ⊢; omega
  have hloop : ∀ (rem mv curV : ℕ), rem + mv = u → curV ≤ v →
      RunsWithin k₀ k₁ body (.loop (fun w => w.2.1) (.act (subUnaryAct kVal kSub kTmp)))
        (mk3 (none, (unaryEnc rem).head?.isSome, false, false, false) curV rem mv)
        (2 * rem + 1) 0 S
        (mk3 passInit (curV - rem) 0 u) := by
    intro rem
    induction rem with
    | zero =>
      intro mv curV hsum hcur
      have hmv : mv = u := by omega
      subst mv
      have hws := hws3 passInit curV 0 u hcur (by omega)
      simpa [unaryEnc, passInit] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun w => w.2.1) rfl).mono
          le_rfl le_rfl hws
    | succ rem ih =>
      intro mv curV hsum hcur
      let st0 := mk3 (none, true, false, false, false) curV (rem + 1) mv
      let st1 := mk3 (none, (unaryEnc rem).head?.isSome, false, false, false) (curV - 1) rem (mv + 1)
      have hws0 := hws3 (none, true, false, false, false) curV (rem + 1) mv hcur (by omega)
      have hws1 := hws3 (none, (unaryEnc rem).head?.isSome, false, false, false) (curV - 1) rem (mv + 1) (by omega) (by omega)
      have hstep : (subUnaryAct kVal kSub kTmp).run st0 = st1 := by
        simp only [subUnaryAct, Action.run, st0, st1, mk3, Function.update_of_ne hST,
          Function.update_of_ne hVT, Function.update_of_ne hVS, Function.update_of_ne (Ne.symm hVS),
          Function.update_self, unaryEnc, List.replicate_succ, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjT : j = kTmp
        · subst j; simp [Function.update, Ne.symm hVT, Ne.symm hST]
        · by_cases hjS : j = kSub
          · subst j; simp [Function.update, Ne.symm hVS, hST]
          · by_cases hjV : j = kVal
            · subst j
              cases curV <;> simp [Function.update, hVS, hVT, List.replicate_succ]
            · simp [Function.update, hjT, hjS, hjV]
      have r1 : RunsWithin k₀ k₁ body (.act (subUnaryAct kVal kSub kTmp)) st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have rRest := ih (mv + 1) (curV - 1) (by omega) (by omega)
      have hsub : curV - 1 - rem = curV - (rem + 1) := by omega
      rw [hsub] at rRest
      simpa [st0, unaryEnc, List.replicate_succ] using
        (RunsWithin.loop_true (f := fun w => w.2.1) rfl r1 rRest).mono (by omega) (by simp) (by simp)
  let s1 := mk3 (none, (unaryEnc u).head?.isSome, false, false, false) v u 0
  have hs1_eq : s1 = ⟨(none, (s.stk kSub).head?.isSome, false, false, false), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨by rw [hSub], ?_⟩
    funext j
    by_cases hjT : j = kTmp
    · subst j; simp [hTmp, unaryEnc, Function.update]
    · by_cases hjS : j = kSub
      · subst j; simp [hSub, Function.update, hjT]
      · by_cases hjV : j = kVal
        · subst j; simp [hVal, Function.update, hjT, hjS]
        · simp [Function.update, hjT, hjS, hjV]
  have r0 : RunsWithin k₀ k₁ body (.act (.peek kSub (fun _ o => (none, o.isSome, false, false, false)) .done))
      s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s le_rfl (by
      change storeWorkSpace k₀ k₁ ⟨(none, (s.stk kSub).head?.isSome, false, false, false), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar])
  have r1 := hloop u 0 v (by omega) le_rfl
  let s2 := mk3 passInit (v - u) 0 u
  have hws2 : storeWorkSpace k₀ k₁ s2 ≤ S := hws3 passInit (v - u) 0 u (by omega) (by omega)
  have r2 : RunsWithin k₀ k₁ body (transferMapStackProg kTmp kSub _root_.id passSl) s2 (2 * u + 2) 0 S
      ⟨passInit, Function.update s.stk kVal (unaryEnc (v - u))⟩ := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kTmp kSub (Ne.symm hST) _root_.id passSl s2
    have hcond : (kTmp ≠ k₀ ∧ kTmp ≠ k₁) ∨ kSub = k₀ ∨ kSub = k₁ := .inl ⟨hT0, hT1⟩
    have hlen : (s2.stk kTmp).length = u := by simp [s2, mk3, unaryEnc_length]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2, mk3]
    funext j
    by_cases hjT : j = kTmp
    · subst j; simp [hTmp, Function.update, Ne.symm hVT, Ne.symm hST]
    · by_cases hjS : j = kSub
      · subst j; simp [hSub, unaryEnc, Function.update, Ne.symm hVS, hjT]
      · by_cases hjV : j = kVal
        · subst j; simp [Function.update, hjT, hjS]
        · simp [Function.update, hjT, hjS, hjV]
  exact (r0.seq (r1.seq r2)).mono (by omega) (by simp) (by simp)

/-! ### Primitives 11 & 12: `copyOneRecRevProg`, `skipOneRecProg`, `pushConstAct` -/

/-- Pop one pair `(b0, b1)` from `src` and push `b0` then `b1` onto `dst`; stop when `b0 = true`. -/
def copyOneRecStepAct (src dst : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v o => (none, v.2.1, v.2.2.1, o.getD true, v.2.2.2.2))
    (.pop src (fun v o => (o, !v.2.2.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2))
      (.push dst (fun v => v.2.2.2.1)
        (.push dst (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2.1, false, v.2.2.2.2)) .done))))

/-- Pop one record `floydRecEnc x` from `src` and push `(floydRecEnc x).reverse` onto `dst`.
If `src = []`: pushes `[false, true]` (`(floydRecEnc []).reverse`) if `padEmpty = true`, else no-op.
Preserves `flag1` and `flag3`. -/
def copyOneRecRevProg (src dst : K) (padEmpty : Bool) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done))
       (.cond (fun v => v.2.1)
         (.loop (fun v => v.2.1) (.act (copyOneRecStepAct src dst)))
         (if padEmpty then
           .act (.push dst (fun _ => true) (.push dst (fun _ => false) .done))
          else .act .done))

omit [DecidableEq K] [Fintype K] in
lemma copyOneRecRevProg_noPush (src dst k : K) (padEmpty : Bool) (hD : dst ≠ k) :
    (copyOneRecRevProg (P := P) src dst padEmpty).noPush k := by
  cases padEmpty <;> exact ⟨trivial, ⟨⟨hD, ⟨hD, trivial⟩⟩, by simp [Prog.noPush, Action.noPush, hD]⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma copyOneRecRevProg_noPop (src dst k : K) (padEmpty : Bool) (hS : src ≠ k) :
    (copyOneRecRevProg (P := P) src dst padEmpty).noPop k := by
  cases padEmpty <;> exact ⟨trivial, ⟨⟨hS, ⟨hS, trivial⟩⟩, by simp [Prog.noPop, Action.noPop]⟩⟩

theorem copyOneRecRevProg_cons_spec (src dst : K) (hne : src ≠ dst) (padEmpty : Bool)
    (s : Store (fun _ : K => Bool) Passσ) (x rest : List Bool)
    (hsrc : s.stk src = floydRecEnc x ++ rest) :
    RunsWithin k₀ k₁ body (copyOneRecRevProg src dst padEmpty) s
      ((floydRecEnc x).length + 3) 0
      (storeWorkSpace k₀ k₁ s + if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else (floydRecEnc x).length)
      ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2),
        Function.update (Function.update s.stk src rest) dst ((floydRecEnc x).reverse ++ s.stk dst)⟩ := by
  set extra : ℕ := if (src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁ then 0 else (floydRecEnc x).length
  set S := storeWorkSpace k₀ k₁ s + extra
  let f1 := s.var.2.2.1; let f3 := s.var.2.2.2.2
  have hws_pair : ∀ (v : Passσ) (rem acc : List Bool),
      rem.length + acc.length = (floydRecEnc x).length →
      storeWorkSpace k₀ k₁
        ⟨v, Function.update (Function.update s.stk src (rem ++ rest)) dst (acc ++ s.stk dst)⟩ ≤ S := by
    intro v rem acc hlen
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk src (rem ++ rest)⟩
    have hs1d : s1.stk dst = s.stk dst := Function.update_of_ne (Ne.symm hne) _ s.stk
    have hsrclen : (s.stk src).length = (floydRecEnc x).length + rest.length := by rw [hsrc, List.length_append]
    by_cases hdst_io : dst = k₀ ∨ dst = k₁
    · have hw2 : storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (acc ++ s.stk dst)⟩ = storeWorkSpace k₀ k₁ s1 := by
        rcases hdst_io with rfl | rfl
        · exact storeWorkSpace_update_k0 s1 v _
        · exact storeWorkSpace_update_k1 s1 v _
      have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
        storeWorkSpace_update_of_le s v src _ (by simp; omega)
      change storeWorkSpace k₀ k₁ ⟨v, Function.update s1.stk dst (acc ++ s.stk dst)⟩ ≤ S
      rw [hw2]; omega
    · push Not at hdst_io
      have hw2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hdst_io.1 hdst_io.2 (acc ++ s.stk dst)
      rw [hs1d, List.length_append] at hw2
      by_cases hsrc_w : src ≠ k₀ ∧ src ≠ k₁
      · have hw1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hsrc_w.1 hsrc_w.2 (rem ++ rest)
        rw [List.length_append] at hw1
        dsimp only [s1, S] at hw1 hw2 ⊢; omega
      · have hw1 : storeWorkSpace k₀ k₁ s1 ≤ storeWorkSpace k₀ k₁ s :=
          storeWorkSpace_update_of_le s v src _ (by simp; omega)
        have hex : extra = (floydRecEnc x).length := by
          dsimp [extra]
          have hcond : ¬ ((src ≠ k₀ ∧ src ≠ k₁) ∨ dst = k₀ ∨ dst = k₁) := fun h => by
            rcases h with h | h | h
            · exact hsrc_w h
            · exact hdst_io.1 h
            · exact hdst_io.2 h
          simp [hcond]
        dsimp only [s1, S] at hw1 hw2 ⊢; omega
  have hloop : ∀ (y acc : List Bool),
      (doubleBits y ++ [true, false]).reverse ++ acc = (floydRecEnc x).reverse →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (copyOneRecStepAct src dst)))
        ⟨(none, true, f1, false, f3),
          Function.update (Function.update s.stk src ((doubleBits y ++ [true, false]) ++ rest)) dst (acc ++ s.stk dst)⟩
        (2 * y.length + 3) 0 S
        ⟨(none, false, f1, false, f3),
          Function.update (Function.update s.stk src rest) dst ((floydRecEnc x).reverse ++ s.stk dst)⟩ := by
    intro y
    induction y with
    | nil =>
      intro acc happ
      let st0 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f1, false, f3),
          Function.update (Function.update s.stk src ([true, false] ++ rest)) dst (acc ++ s.stk dst)⟩
      let st1 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, false, f1, false, f3),
          Function.update (Function.update s.stk src rest) dst ((floydRecEnc x).reverse ++ s.stk dst)⟩
      have hlen_acc : 2 + acc.length = (floydRecEnc x).length := by
        have := congrArg List.length happ; simp [doubleBits] at this; omega
      have happ' : false :: true :: acc = (floydRecEnc x).reverse := by simpa [doubleBits] using happ
      have hstep : (copyOneRecStepAct src dst).run st0 = st1 := by
        simp only [copyOneRecStepAct, Action.run, st0, st1, Function.update_of_ne hne,
          Function.update_self, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne, ← happ']
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := hws_pair _ [true, false] acc (by simp; omega)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S := by
        simpa [st1] using hws_pair (none, false, f1, false, f3) [] (floydRecEnc x).reverse (by simp)
      have r1 : RunsWithin k₀ k₁ body (.act (copyOneRecStepAct src dst)) st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (copyOneRecStepAct src dst))) st1 1 0 S st1 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
      simpa [doubleBits, st0] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by omega) (by simp) (by simp)
    | cons b bs ih =>
      intro acc happ
      let st0 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f1, false, f3),
          Function.update (Function.update s.stk src (false :: b :: ((doubleBits bs ++ [true, false]) ++ rest)))
            dst (acc ++ s.stk dst)⟩
      let st1 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f1, false, f3),
          Function.update (Function.update s.stk src ((doubleBits bs ++ [true, false]) ++ rest))
            dst ((b :: false :: acc) ++ s.stk dst)⟩
      have hstep : (copyOneRecStepAct src dst).run st0 = st1 := by
        simp only [copyOneRecStepAct, Action.run, st0, st1, Function.update_of_ne hne,
          Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjd : j = dst
        · subst j; simp [Function.update, Ne.symm hne]
        · by_cases hjs : j = src
          · subst j; simp [Function.update, hne]
          · simp [Function.update, hjd, hjs]
      have hlen_rel := congrArg List.length happ
      simp only [List.length_append, List.length_reverse, doubleBits_length, List.length_cons, List.length_nil] at hlen_rel
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := by
        simpa [st0, doubleBits, List.cons_append] using
          hws_pair (none, true, f1, false, f3) (doubleBits (b :: bs) ++ [true, false]) acc
            (by simp [doubleBits_length]; omega)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S :=
        hws_pair _ (doubleBits bs ++ [true, false]) (b :: false :: acc) (by simp [doubleBits_length]; omega)
      have r1 : RunsWithin k₀ k₁ body (.act (copyOneRecStepAct src dst)) st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have happ' : (doubleBits bs ++ [true, false]).reverse ++ (b :: false :: acc) = (floydRecEnc x).reverse := by
        simpa [doubleBits, List.reverse_cons, List.append_assoc] using happ
      have rRest := ih (b :: false :: acc) happ'
      simpa [doubleBits, List.cons_append, st0] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by omega) (by simp) (by simp)
  have hnonempty : (s.stk src).head?.isSome = true := by
    rw [hsrc, floydRecEnc]; cases x <;> simp [doubleBits]
  let s1 : Store (fun _ : K => Bool) Passσ :=
    ⟨(none, true, f1, false, f3),
      Function.update (Function.update s.stk src (floydRecEnc x ++ rest)) dst ([] ++ s.stk dst)⟩
  have hs1_eq : s1 = ⟨(none, true, f1, false, f3), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst j; simp [Function.update]
    · by_cases hjs : j = src
      · subst j; simp [hsrc, Function.update, hne]
      · simp [Function.update, hjd, hjs]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done)) s 1 0 S s1 := by
    have hrun : (Action.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done).run s = s1 := by
      rw [hs1_eq]; simp [Action.run, hnonempty, f1, f3]
    rw [← hrun]; exact RunsWithin.act_le _ s (by omega) (by rw [hrun, hs1_eq, storeWorkSpace_withVar]; omega)
  have rL := hloop x [] (by simp [floydRecEnc])
  have rCond := RunsWithin.cond_true (f := fun v : Passσ => v.2.1)
    (q := if padEmpty then .act (.push dst (fun _ => true) (.push dst (fun _ => false) .done)) else .act .done)
    rfl rL
  exact (r0.seq rCond).mono (by rw [recEnc_length]; omega) (by simp) (by simp)

theorem copyOneRecRevProg_nil_spec (src dst : K) (padEmpty : Bool)
    (s : Store (fun _ : K => Bool) Passσ) (hsrc : s.stk src = []) :
    RunsWithin k₀ k₁ body (copyOneRecRevProg src dst padEmpty) s
      3 0 (storeWorkSpace k₀ k₁ s + if padEmpty then 2 else 0)
      ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2),
        if padEmpty then Function.update s.stk dst ([false, true] ++ s.stk dst) else s.stk⟩ := by
  set S := storeWorkSpace k₀ k₁ s + if padEmpty then 2 else 0
  let s1 : Store (fun _ : K => Bool) Passσ := ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2), s.stk⟩
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done)) s 1 0 S s1 := by
    have hrun : (Action.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done).run s = s1 := by
      simp [Action.run, hsrc, s1]
    rw [← hrun]; exact RunsWithin.act_le _ s (by omega) (by rw [hrun]; change storeWorkSpace k₀ k₁ s1 ≤ S; rw [storeWorkSpace_withVar]; omega)
  cases padEmpty with
  | false =>
    have r1 : RunsWithin k₀ k₁ body
        (.cond (fun v => v.2.1) (.loop (fun v => v.2.1) (.act (copyOneRecStepAct src dst))) (.act .done))
        s1 2 0 S s1 :=
      RunsWithin.cond_false rfl (RunsWithin.act_le .done s1 (by rw [storeWorkSpace_withVar]; omega)
        (by dsimp only [Action.run, s1]; rw [storeWorkSpace_withVar]; omega))
    simpa [copyOneRecRevProg, s1] using (r0.seq r1).mono (by omega) (by simp) (by simp)
  | true =>
    let s2 : Store (fun _ : K => Bool) Passσ :=
      ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2), Function.update s.stk dst ([false, true] ++ s.stk dst)⟩
    have hrun : (Action.push dst (fun _ : Passσ => true) (.push dst (fun _ => false) .done)).run s1 = s2 := by
      simp only [Action.run, s1, s2, Function.update_self]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases h : j = dst <;> simp [Function.update, h]
    have hws2 : storeWorkSpace k₀ k₁ s2 ≤ S := by
      have h1 := storeWorkSpace_push_le (k₀ := k₀) (k₁ := k₁) s1 s1.var dst true
      let s1a : Store (fun _ : K => Bool) Passσ := ⟨s1.var, Function.update s1.stk dst (true :: s1.stk dst)⟩
      have h2 := storeWorkSpace_push_le (k₀ := k₀) (k₁ := k₁) s1a s1.var dst false
      have heq : (⟨s1.var, Function.update s1a.stk dst (false :: s1a.stk dst)⟩ : Store (fun _ : K => Bool) Passσ) = s2 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; by_cases h : j = dst <;> simp [s1a, s1, Function.update, h]
      rw [heq] at h2
      have hw1 : storeWorkSpace k₀ k₁ s1 = storeWorkSpace k₀ k₁ s := rfl
      dsimp only [s1a, S] at h1 h2 ⊢
      simp only [↓reduceIte]
      omega
    have r1 : RunsWithin k₀ k₁ body
        (.cond (fun v => v.2.1) (.loop (fun v => v.2.1) (.act (copyOneRecStepAct src dst)))
          (.act (.push dst (fun _ => true) (.push dst (fun _ => false) .done))))
        s1 2 0 S s2 := by
      have rA : RunsWithin k₀ k₁ body (.act (.push dst (fun _ => true) (.push dst (fun _ => false) .done))) s1 1 0 S s2 := by
        rw [← hrun]; exact RunsWithin.act_le _ s1 (by rw [storeWorkSpace_withVar]; omega) (by rw [hrun]; exact hws2)
      exact RunsWithin.cond_false rfl rA
    simpa [copyOneRecRevProg, s2] using (r0.seq r1).mono (by omega) (by simp) (by simp)

/-- Pop one record `floydRecEnc x` from `src` and discard it (no-op if `src = []`). Preserves `flag1, flag3`. -/
def skipOneRecStepAct (src : K) : Action (fun _ : K => Bool) Passσ :=
  .pop src (fun v o => (none, !o.getD true, v.2.2.1, false, v.2.2.2.2))
    (.pop src (fun v _ => v) .done)

def skipOneRecProg (src : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done))
       (.loop (fun v => v.2.1) (.act (skipOneRecStepAct src)))

omit [DecidableEq K] [Fintype K] in
lemma skipOneRecProg_noPush (src k : K) : (skipOneRecProg (P := P) src).noPush k :=
  ⟨trivial, trivial⟩

omit [DecidableEq K] [Fintype K] in
lemma skipOneRecProg_noPop (src k : K) (hS : src ≠ k) : (skipOneRecProg (P := P) src).noPop k :=
  ⟨trivial, ⟨hS, ⟨hS, trivial⟩⟩⟩

theorem skipOneRecProg_cons_spec (src : K) (s : Store (fun _ : K => Bool) Passσ)
    (x rest : List Bool) (hsrc : s.stk src = floydRecEnc x ++ rest) :
    RunsWithin k₀ k₁ body (skipOneRecProg src) s
      ((floydRecEnc x).length + 2) 0 (storeWorkSpace k₀ k₁ s)
      ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2), Function.update s.stk src rest⟩ := by
  set S := storeWorkSpace k₀ k₁ s
  let f1 := s.var.2.2.1; let f3 := s.var.2.2.2.2
  have hloop : ∀ (y : List Bool), (doubleBits y ++ [true, false] ++ rest).length ≤ (s.stk src).length →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (skipOneRecStepAct src)))
        ⟨(none, true, f1, false, f3), Function.update s.stk src (doubleBits y ++ [true, false] ++ rest)⟩
        (2 * y.length + 3) 0 S
        ⟨(none, false, f1, false, f3), Function.update s.stk src rest⟩ := by
    intro y
    induction y with
    | nil =>
      intro hlen
      let st0 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f1, false, f3), Function.update s.stk src ([true, false] ++ rest)⟩
      let st1 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, false, f1, false, f3), Function.update s.stk src rest⟩
      have hstep : (skipOneRecStepAct src).run st0 = st1 := by
        simp only [skipOneRecStepAct, Action.run, st0, st1, Function.update_self, List.cons_append,
          List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; by_cases h : j = src <;> simp [Function.update, h]
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S := storeWorkSpace_update_of_le s _ src _ (by simpa [doubleBits] using hlen)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S := storeWorkSpace_update_of_le s _ src _ (by simp [doubleBits] at hlen; omega)
      have r1 : RunsWithin k₀ k₁ body (.act (skipOneRecStepAct src)) st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (skipOneRecStepAct src))) st1 1 0 S st1 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
      simpa [doubleBits, st0] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono (by omega) (by simp) (by simp)
    | cons b bs ih =>
      intro hlen
      let st0 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f1, false, f3), Function.update s.stk src (false :: b :: (doubleBits bs ++ [true, false] ++ rest))⟩
      let st1 : Store (fun _ : K => Bool) Passσ :=
        ⟨(none, true, f1, false, f3), Function.update s.stk src (doubleBits bs ++ [true, false] ++ rest)⟩
      have hstep : (skipOneRecStepAct src).run st0 = st1 := by
        simp only [skipOneRecStepAct, Action.run, st0, st1, Function.update_self, List.head?_cons,
          List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; by_cases h : j = src <;> simp [Function.update, h]
      have hws0 : storeWorkSpace k₀ k₁ st0 ≤ S :=
        storeWorkSpace_update_of_le s _ src _ (by simpa [doubleBits, List.cons_append] using hlen)
      have hws1 : storeWorkSpace k₀ k₁ st1 ≤ S :=
        storeWorkSpace_update_of_le s _ src _ (by simp [doubleBits] at hlen ⊢; omega)
      have r1 : RunsWithin k₀ k₁ body (.act (skipOneRecStepAct src)) st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have rRest := ih (by simp [doubleBits] at hlen ⊢; omega)
      simpa [doubleBits, List.cons_append, st0] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono (by omega) (by simp) (by simp)
  have hnonempty : (s.stk src).head?.isSome = true := by
    rw [hsrc, floydRecEnc]; cases x <;> simp [doubleBits]
  let s1 : Store (fun _ : K => Bool) Passσ :=
    ⟨(none, true, f1, false, f3), Function.update s.stk src (doubleBits x ++ [true, false] ++ rest)⟩
  have hs1_eq : s1 = ⟨(none, true, f1, false, f3), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases h : j = src <;> simp [hsrc, floydRecEnc, List.append_assoc, Function.update, h]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done)) s 1 0 S s1 := by
    have hrun : (Action.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done).run s = s1 := by
      rw [hs1_eq]; simp [Action.run, hnonempty, f1, f3]
    rw [← hrun]; exact RunsWithin.act_le _ s le_rfl (by rw [hrun, hs1_eq, storeWorkSpace_withVar])
  have rL := hloop x (by rw [hsrc, floydRecEnc, List.append_assoc])
  exact (r0.seq rL).mono (by rw [recEnc_length]; omega) (by simp) (by simp)

theorem skipOneRecProg_nil_spec (src : K) (s : Store (fun _ : K => Bool) Passσ) (hsrc : s.stk src = []) :
    RunsWithin k₀ k₁ body (skipOneRecProg src) s 2 0 (storeWorkSpace k₀ k₁ s)
      ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2), s.stk⟩ := by
  let s1 : Store (fun _ : K => Bool) Passσ := ⟨(none, false, s.var.2.2.1, false, s.var.2.2.2.2), s.stk⟩
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done)) s 1 0 (storeWorkSpace k₀ k₁ s) s1 := by
    have hrun : (Action.peek src (fun v o => (none, o.isSome, v.2.2.1, false, v.2.2.2.2)) .done).run s = s1 := by
      simp [Action.run, hsrc, s1]
    rw [← hrun]; exact RunsWithin.act_le _ s le_rfl (by rw [hrun]; change storeWorkSpace k₀ k₁ s1 ≤ _; rw [storeWorkSpace_withVar])
  have r1 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.1) (.act (skipOneRecStepAct src))) s1 1 0 (storeWorkSpace k₀ k₁ s) s1 :=
    (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by change storeWorkSpace k₀ k₁ s1 ≤ _; rw [storeWorkSpace_withVar])
  exact (r0.seq r1).mono (by omega) (by simp) (by simp)

/-- Push a constant list of bits `l` (so `l.reverse` is prepended) onto stack `dst` in 1 step. -/
def pushConstAct (dst : K) : List Bool → Action (fun _ : K => Bool) Passσ
  | [] => .done
  | b :: bs => .push dst (fun _ => b) (pushConstAct dst bs)

omit [DecidableEq K] [Fintype K] in
lemma pushConstAct_noPush (dst k : K) (hne : dst ≠ k) (l : List Bool) :
    (pushConstAct dst l).noPush k := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ⟨hne, ih⟩

omit [DecidableEq K] [Fintype K] in
lemma pushConstAct_noPop (dst k : K) (l : List Bool) : (pushConstAct dst l).noPop k := by
  induction l with
  | nil => trivial
  | cons _ _ ih => exact ih

omit [Fintype K] in
lemma pushConstAct_run (dst : K) (l : List Bool) (s : Store (fun _ : K => Bool) Passσ) :
    (pushConstAct dst l).run s = ⟨s.var, Function.update s.stk dst (l.reverse ++ s.stk dst)⟩ := by
  induction l generalizing s with
  | nil =>
    cases s with | mk v stk =>
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j
      by_cases h : j = dst
      · subst h; simp [Function.update]
      · simp [Function.update, h]
  | cons b bs ih =>
    simp only [pushConstAct, Action.run]
    rw [ih]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases h : j = dst <;> simp [Function.update, h, List.reverse_cons, List.append_assoc]

end StackPrimitives

/-! ## Section 3: Verified `TM2Spec` Machines -/

section TM2Machines

/-! ### Machine 1: `tmUnshuffle` -/

private inductive UnshK | kIn | kCur | kEven | kOdd | kOut deriving DecidableEq
private instance : Fintype UnshK where
  elems := {.kIn, .kCur, .kEven, .kOdd, .kOut}
  complete x := by cases x <;> simp

/-- Verified `FinTM2` computing one perfect unshuffle pass in linear time and space! -/
noncomputable def tmUnshuffle :
    TM2Spec (listBitEnc _root_.id) (listBitEnc _root_.id) unshuffle := by
  let prog : Prog Unit (fun _ : UnshK => Bool) Passσ :=
    .seq (transferMapStackProg UnshK.kIn UnshK.kEven _root_.id passSl)
    (.seq (transferMapStackProg UnshK.kEven UnshK.kCur _root_.id passSl)
    (.seq (unshufflePassProg UnshK.kCur UnshK.kEven UnshK.kOdd)
    (.seq (transferMapStackProg UnshK.kCur UnshK.kEven _root_.id passSl)
          (transferMapStackProg UnshK.kEven UnshK.kOut _root_.id passSl))))
  refine TM2Spec.of_stackProg (K := UnshK) (Γ := fun _ => Bool) (σ := Passσ) (P := Unit)
    (listBitEnc _root_.id) (listBitEnc _root_.id) unshuffle .kIn .kOut passInit
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨unshufflePassProg_noPush _ _ _ _ (by decide) (by decide) (by decide),
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩)
    (fun _ =>
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨unshufflePassProg_noPop _ _ _ _ (by decide) (by decide) (by decide),
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩)
    (fun xs => 12 * (listBitEnc _root_.id xs).length + 21) 0
    (fun xs => (listBitEnc _root_.id xs).length)
    (fun xs => ?_)
  set l := listBitEnc _root_.id xs
  set l' := listBitEnc _root_.id (unshuffle xs)
  have hl' : l'.length = l.length := listBitEnc_id_unshuffle_length xs
  have hfilt : (Finset.univ.filter (fun k : UnshK => k ≠ UnshK.kIn ∧ k ≠ UnshK.kOut)) =
      {.kCur, .kEven, .kOdd} := by ext k; cases k <;> simp
  let mkU : List Bool → List Bool → List Bool → List Bool → List Bool →
      Store (fun _ : UnshK => Bool) Passσ := fun sI sC sE sO sOut =>
    ⟨passInit, fun k => match k with | .kIn => sI | .kCur => sC | .kEven => sE | .kOdd => sO | .kOut => sOut⟩
  have hws : ∀ sI sC sE sO sOut,
      storeWorkSpace UnshK.kIn UnshK.kOut (mkU sI sC sE sO sOut) = sC.length + sE.length + sO.length := by
    intro sI sC sE sO sOut; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [mkU]; omega
  let s0 := mkU l [] [] [] []
  let s1 := mkU [] [] l.reverse [] []
  let s2 := mkU [] l [] [] []
  let s3 := mkU [] l' [] [] []
  let s4 := mkU [] [] l'.reverse [] []
  let s5 := mkU [] [] [] [] l'
  have hs0 : initStore UnshK.kIn passInit (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hs5 : s5 = haltStore UnshK.kOut passInit (l'.map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r1 : RunsWithin UnshK.kIn UnshK.kOut (fun _ => prog)
      (transferMapStackProg UnshK.kIn UnshK.kEven _root_.id passSl) s0 (2 * l.length + 2) 0 l.length s1 := by
    have hr := transferMapStackProg_spec (k₀ := UnshK.kIn) (k₁ := UnshK.kOut) (body := fun _ => prog)
      UnshK.kIn UnshK.kEven (by decide) _root_.id passSl s0
    have hcond : ¬ ((UnshK.kIn ≠ UnshK.kIn ∧ UnshK.kIn ≠ UnshK.kOut) ∨ UnshK.kEven = UnshK.kIn ∨ UnshK.kEven = UnshK.kOut) := by decide
    have hws0 : storeWorkSpace UnshK.kIn UnshK.kOut s0 = 0 := by rw [hws]; rfl
    have hlen : (s0.stk UnshK.kIn).length = l.length := rfl
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkU, Function.update]
  have r2 : RunsWithin UnshK.kIn UnshK.kOut (fun _ => prog)
      (transferMapStackProg UnshK.kEven UnshK.kCur _root_.id passSl) s1 (2 * l.length + 2) 0 l.length s2 := by
    have hr := transferMapStackProg_spec (k₀ := UnshK.kIn) (k₁ := UnshK.kOut) (body := fun _ => prog)
      UnshK.kEven UnshK.kCur (by decide) _root_.id passSl s1
    have hcond : (UnshK.kEven ≠ UnshK.kIn ∧ UnshK.kEven ≠ UnshK.kOut) ∨ UnshK.kCur = UnshK.kIn ∨ UnshK.kCur = UnshK.kOut := by decide
    have hws1 : storeWorkSpace UnshK.kIn UnshK.kOut s1 = l.length := by rw [hws]; simp
    have hlen : (s1.stk UnshK.kEven).length = l.length := by simp [s1, mkU]
    simp only [hcond, ↓reduceIte, add_zero, hws1, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkU, Function.update]
  have r3 : RunsWithin UnshK.kIn UnshK.kOut (fun _ => prog)
      (unshufflePassProg UnshK.kCur UnshK.kEven UnshK.kOdd) s2 (4 * l.length + 13) 0 l.length s3 := by
    have hr := unshufflePassProg_spec (k₀ := UnshK.kIn) (k₁ := UnshK.kOut) (body := fun _ => prog)
      UnshK.kCur UnshK.kEven UnshK.kOdd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2 xs rfl rfl rfl
    have hws2 : storeWorkSpace UnshK.kIn UnshK.kOut s2 = l.length := by rw [hws]; simp
    rw [hws2] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkU, Function.update, l']
  have r4 : RunsWithin UnshK.kIn UnshK.kOut (fun _ => prog)
      (transferMapStackProg UnshK.kCur UnshK.kEven _root_.id passSl) s3 (2 * l.length + 2) 0 l.length s4 := by
    have hr := transferMapStackProg_spec (k₀ := UnshK.kIn) (k₁ := UnshK.kOut) (body := fun _ => prog)
      UnshK.kCur UnshK.kEven (by decide) _root_.id passSl s3
    have hcond : (UnshK.kCur ≠ UnshK.kIn ∧ UnshK.kCur ≠ UnshK.kOut) ∨ UnshK.kEven = UnshK.kIn ∨ UnshK.kEven = UnshK.kOut := by decide
    have hws3 : storeWorkSpace UnshK.kIn UnshK.kOut s3 = l.length := by rw [hws]; simp [hl']
    have hlen : (s3.stk UnshK.kCur).length = l.length := by simp [s3, mkU, hl']
    simp only [hcond, ↓reduceIte, add_zero, hws3, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, mkU, Function.update]
  have r5 : RunsWithin UnshK.kIn UnshK.kOut (fun _ => prog)
      (transferMapStackProg UnshK.kEven UnshK.kOut _root_.id passSl) s4 (2 * l.length + 2) 0 l.length s5 := by
    have hr := transferMapStackProg_spec (k₀ := UnshK.kIn) (k₁ := UnshK.kOut) (body := fun _ => prog)
      UnshK.kEven UnshK.kOut (by decide) _root_.id passSl s4
    have hws4 : storeWorkSpace UnshK.kIn UnshK.kOut s4 = l.length := by rw [hws]; simp [hl']
    have hlen : (s4.stk UnshK.kEven).length = l.length := by simp [s4, mkU, hl']
    simp only [or_true, ↓reduceIte, add_zero, hws4, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, mkU, Function.update]
  rw [hs0, ← hs5]
  exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)

/-! ### Machine 2: `tmShuffle` -/

private inductive ShufK | kIn | kCur | kRev | kHalf | kTmp | kSec | kOut deriving DecidableEq
private instance : Fintype ShufK where
  elems := {.kIn, .kCur, .kRev, .kHalf, .kTmp, .kSec, .kOut}
  complete x := by cases x <;> simp

/-- Verified `FinTM2` computing one perfect shuffle pass in linear time and space! -/
noncomputable def tmShuffle :
    TM2Spec (listBitEnc _root_.id) (listBitEnc _root_.id) shuffle := by
  let prog : Prog Unit (fun _ : ShufK => Bool) Passσ :=
    .seq (transferMapStackProg ShufK.kIn ShufK.kTmp _root_.id passSl)
    (.seq (transferMapStackProg ShufK.kTmp ShufK.kCur _root_.id passSl)
    (.seq (shufflePassProg ShufK.kCur ShufK.kRev ShufK.kHalf ShufK.kTmp ShufK.kSec)
    (.seq (transferMapStackProg ShufK.kCur ShufK.kTmp _root_.id passSl)
          (transferMapStackProg ShufK.kTmp ShufK.kOut _root_.id passSl))))
  refine TM2Spec.of_stackProg (K := ShufK) (Γ := fun _ => Bool) (σ := Passσ) (P := Unit)
    (listBitEnc _root_.id) (listBitEnc _root_.id) shuffle .kIn .kOut passInit
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨shufflePassProg_noPush _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩)
    (fun _ =>
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨shufflePassProg_noPop _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩)
    (fun xs => 18 * (listBitEnc _root_.id xs).length + 38) 0
    (fun xs => 2 * (listBitEnc _root_.id xs).length)
    (fun xs => ?_)
  set l := listBitEnc _root_.id xs
  set l' := listBitEnc _root_.id (shuffle xs)
  have hl' : l'.length = l.length := listBitEnc_id_shuffle_length xs
  have hfilt : (Finset.univ.filter (fun k : ShufK => k ≠ ShufK.kIn ∧ k ≠ ShufK.kOut)) =
      {.kCur, .kRev, .kHalf, .kTmp, .kSec} := by ext k; cases k <;> simp
  let mkSh : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      Store (fun _ : ShufK => Bool) Passσ := fun sI sC sR sH sT sS sOut =>
    ⟨passInit, fun k => match k with
      | .kIn => sI | .kCur => sC | .kRev => sR | .kHalf => sH | .kTmp => sT | .kSec => sS | .kOut => sOut⟩
  have hws : ∀ sI sC sR sH sT sS sOut,
      storeWorkSpace ShufK.kIn ShufK.kOut (mkSh sI sC sR sH sT sS sOut) =
        sC.length + sR.length + sH.length + sT.length + sS.length := by
    intro sI sC sR sH sT sS sOut; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [mkSh]; omega
  let s0 := mkSh l [] [] [] [] [] []
  let s1 := mkSh [] [] [] [] l.reverse [] []
  let s2 := mkSh [] l [] [] [] [] []
  let s3 := mkSh [] l' [] [] [] [] []
  let s4 := mkSh [] [] [] [] l'.reverse [] []
  let s5 := mkSh [] [] [] [] [] [] l'
  have hs0 : initStore ShufK.kIn passInit (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hs5 : s5 = haltStore ShufK.kOut passInit (l'.map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r1 : RunsWithin ShufK.kIn ShufK.kOut (fun _ => prog)
      (transferMapStackProg ShufK.kIn ShufK.kTmp _root_.id passSl) s0 (2 * l.length + 2) 0 (2 * l.length) s1 := by
    have hr := transferMapStackProg_spec (k₀ := ShufK.kIn) (k₁ := ShufK.kOut) (body := fun _ => prog)
      ShufK.kIn ShufK.kTmp (by decide) _root_.id passSl s0
    have hcond : ¬ ((ShufK.kIn ≠ ShufK.kIn ∧ ShufK.kIn ≠ ShufK.kOut) ∨ ShufK.kTmp = ShufK.kIn ∨ ShufK.kTmp = ShufK.kOut) := by decide
    have hws0 : storeWorkSpace ShufK.kIn ShufK.kOut s0 = 0 := by rw [hws]; rfl
    have hlen : (s0.stk ShufK.kIn).length = l.length := rfl
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkSh, Function.update]
  have r2 : RunsWithin ShufK.kIn ShufK.kOut (fun _ => prog)
      (transferMapStackProg ShufK.kTmp ShufK.kCur _root_.id passSl) s1 (2 * l.length + 2) 0 (2 * l.length) s2 := by
    have hr := transferMapStackProg_spec (k₀ := ShufK.kIn) (k₁ := ShufK.kOut) (body := fun _ => prog)
      ShufK.kTmp ShufK.kCur (by decide) _root_.id passSl s1
    have hcond : (ShufK.kTmp ≠ ShufK.kIn ∧ ShufK.kTmp ≠ ShufK.kOut) ∨ ShufK.kCur = ShufK.kIn ∨ ShufK.kCur = ShufK.kOut := by decide
    have hws1 : storeWorkSpace ShufK.kIn ShufK.kOut s1 = l.length := by rw [hws]; simp
    have hlen : (s1.stk ShufK.kTmp).length = l.length := by simp [s1, mkSh]
    simp only [hcond, ↓reduceIte, add_zero, hws1, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkSh, Function.update]
  have r3 : RunsWithin ShufK.kIn ShufK.kOut (fun _ => prog)
      (shufflePassProg ShufK.kCur ShufK.kRev ShufK.kHalf ShufK.kTmp ShufK.kSec) s2 (10 * l.length + 30) 0 (2 * l.length) s3 := by
    have hr := shufflePassProg_spec (k₀ := ShufK.kIn) (k₁ := ShufK.kOut) (body := fun _ => prog)
      ShufK.kCur ShufK.kRev ShufK.kHalf ShufK.kTmp ShufK.kSec
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s2 xs rfl rfl rfl rfl rfl
    have hws2 : storeWorkSpace ShufK.kIn ShufK.kOut s2 = l.length := by rw [hws]; simp
    have hldef : (listBitEnc _root_.id xs).length = l.length := rfl
    rw [hws2, hldef] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkSh, Function.update, l']
  have r4 : RunsWithin ShufK.kIn ShufK.kOut (fun _ => prog)
      (transferMapStackProg ShufK.kCur ShufK.kTmp _root_.id passSl) s3 (2 * l.length + 2) 0 (2 * l.length) s4 := by
    have hr := transferMapStackProg_spec (k₀ := ShufK.kIn) (k₁ := ShufK.kOut) (body := fun _ => prog)
      ShufK.kCur ShufK.kTmp (by decide) _root_.id passSl s3
    have hcond : (ShufK.kCur ≠ ShufK.kIn ∧ ShufK.kCur ≠ ShufK.kOut) ∨ ShufK.kTmp = ShufK.kIn ∨ ShufK.kTmp = ShufK.kOut := by decide
    have hws3 : storeWorkSpace ShufK.kIn ShufK.kOut s3 = l.length := by rw [hws]; simp [hl']
    have hlen : (s3.stk ShufK.kCur).length = l.length := by simp [s3, mkSh, hl']
    simp only [hcond, ↓reduceIte, add_zero, hws3, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, mkSh, Function.update]
  have r5 : RunsWithin ShufK.kIn ShufK.kOut (fun _ => prog)
      (transferMapStackProg ShufK.kTmp ShufK.kOut _root_.id passSl) s4 (2 * l.length + 2) 0 (2 * l.length) s5 := by
    have hr := transferMapStackProg_spec (k₀ := ShufK.kIn) (k₁ := ShufK.kOut) (body := fun _ => prog)
      ShufK.kTmp ShufK.kOut (by decide) _root_.id passSl s4
    have hws4 : storeWorkSpace ShufK.kIn ShufK.kOut s4 = l.length := by rw [hws]; simp [hl']
    have hlen : (s4.stk ShufK.kTmp).length = l.length := by simp [s4, mkSh, hl']
    simp only [or_true, ↓reduceIte, add_zero, hws4, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, mkSh, Function.update]
  rw [hs0, ← hs5]
  exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega) (by simp) (by simp)

/-! ### Machine 3: `tmBinToUnary` & Pair-Reassociation Adapters -/

private inductive B2UK | kIn | kBin | kUn | kClog | kTmp | kOut deriving DecidableEq
private instance : Fintype B2UK where
  elems := {.kIn, .kBin, .kUn, .kClog, .kTmp, .kOut}
  complete x := by cases x <;> simp

/-- Verified `FinTM2` converting binary `encodingNatBool.encode n` to unary `unaryEnc n` in
`O(n)` time and `O(n)` space! -/
noncomputable def tmBinToUnary : TM2Spec encodingNatBool.encode unaryEnc _root_.id := by
  let prog : Prog Unit (fun _ : B2UK => Bool) Passσ :=
    .seq (transferMapStackProg B2UK.kIn B2UK.kBin _root_.id passSl)
    (.seq (binToUnaryClogProg B2UK.kBin B2UK.kUn B2UK.kClog B2UK.kTmp)
    (.seq (clearStackProg B2UK.kClog passSl)
          (transferMapStackProg B2UK.kUn B2UK.kOut _root_.id passSl)))
  refine TM2Spec.of_stackProg (K := B2UK) (Γ := fun _ => Bool) (σ := Passσ) (P := Unit)
    encodingNatBool.encode unaryEnc _root_.id .kIn .kOut passInit
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨binToUnaryClogProg_noPush _ _ _ _ _ (by decide) (by decide) (by decide),
      ⟨clearStackProg_noPush _ _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩)
    (fun _ =>
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨binToUnaryClogProg_noPop _ _ _ _ _ (by decide) (by decide) (by decide),
      ⟨clearStackProg_noPop _ _ (by decide) _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩)
    (fun n => 26 * n + 16) 0 (fun n => 4 * n)
    (fun n => ?_)
  set lb := encodingNatBool.encode n
  have hlb : lb.length ≤ n := encodeNat_length_le n
  have hcl : Nat.clog 2 n ≤ n := clog_le_self n
  have hfilt : (Finset.univ.filter (fun k : B2UK => k ≠ B2UK.kIn ∧ k ≠ B2UK.kOut)) =
      {.kBin, .kUn, .kClog, .kTmp} := by ext k; cases k <;> simp
  let mkB : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      Store (fun _ : B2UK => Bool) Passσ := fun sI sB sU sC sT sO =>
    ⟨passInit, fun k => match k with
      | .kIn => sI | .kBin => sB | .kUn => sU | .kClog => sC | .kTmp => sT | .kOut => sO⟩
  have hws : ∀ sI sB sU sC sT sO,
      storeWorkSpace B2UK.kIn B2UK.kOut (mkB sI sB sU sC sT sO) =
        sB.length + sU.length + sC.length + sT.length := by
    intro sI sB sU sC sT sO; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [mkB]; omega
  let s0 := mkB lb [] [] [] [] []
  let s1 := mkB [] lb.reverse [] [] [] []
  let s2 := mkB [] [] (unaryEnc n) (unaryEnc (Nat.clog 2 n)) [] []
  let s3 := mkB [] [] (unaryEnc n) [] [] []
  let s4 := mkB [] [] [] [] [] (unaryEnc n)
  have hs0 : initStore B2UK.kIn passInit (lb.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hs4 : s4 = haltStore B2UK.kOut passInit ((unaryEnc n).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r1 : RunsWithin B2UK.kIn B2UK.kOut (fun _ => prog)
      (transferMapStackProg B2UK.kIn B2UK.kBin _root_.id passSl) s0 (2 * lb.length + 2) 0 (4 * n) s1 := by
    have hr := transferMapStackProg_spec (k₀ := B2UK.kIn) (k₁ := B2UK.kOut) (body := fun _ => prog)
      B2UK.kIn B2UK.kBin (by decide) _root_.id passSl s0
    have hcond : ¬ ((B2UK.kIn ≠ B2UK.kIn ∧ B2UK.kIn ≠ B2UK.kOut) ∨ B2UK.kBin = B2UK.kIn ∨ B2UK.kBin = B2UK.kOut) := by decide
    have hws0 : storeWorkSpace B2UK.kIn B2UK.kOut s0 = 0 := by rw [hws]; rfl
    have hlen : (s0.stk B2UK.kIn).length = lb.length := rfl
    simp only [hcond, ↓reduceIte, hws0, zero_add, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkB, Function.update]
  have r2 : RunsWithin B2UK.kIn B2UK.kOut (fun _ => prog)
      (binToUnaryClogProg B2UK.kBin B2UK.kUn B2UK.kClog B2UK.kTmp) s1 (20 * n + 10) 0 (4 * n) s2 := by
    have hr := binToUnaryClogProg_spec (k₀ := B2UK.kIn) (k₁ := B2UK.kOut) (body := fun _ => prog)
      B2UK.kBin B2UK.kUn B2UK.kClog B2UK.kTmp
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s1 n rfl rfl rfl rfl
    have hws1 : storeWorkSpace B2UK.kIn B2UK.kOut s1 = lb.length := by rw [hws]; simp
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws1]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkB, Function.update]
  have r3 : RunsWithin B2UK.kIn B2UK.kOut (fun _ => prog)
      (clearStackProg B2UK.kClog passSl) s2 (2 * Nat.clog 2 n + 2) 0 (4 * n) s3 := by
    have hr := clearStackProg_spec (k₀ := B2UK.kIn) (k₁ := B2UK.kOut) (body := fun _ => prog)
      B2UK.kClog passSl s2
    have hws2 : storeWorkSpace B2UK.kIn B2UK.kOut s2 = n + Nat.clog 2 n := by rw [hws]; simp [unaryEnc_length]
    have hlen : (s2.stk B2UK.kClog).length = Nat.clog 2 n := by simp [s2, mkB, unaryEnc_length]
    rw [hws2, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkB, Function.update]
  have r4 : RunsWithin B2UK.kIn B2UK.kOut (fun _ => prog)
      (transferMapStackProg B2UK.kUn B2UK.kOut _root_.id passSl) s3 (2 * n + 2) 0 (4 * n) s4 := by
    have hr := transferMapStackProg_spec (k₀ := B2UK.kIn) (k₁ := B2UK.kOut) (body := fun _ => prog)
      B2UK.kUn B2UK.kOut (by decide) _root_.id passSl s3
    have hws3 : storeWorkSpace B2UK.kIn B2UK.kOut s3 = n := by rw [hws]; simp [unaryEnc_length]
    have hlen : (s3.stk B2UK.kUn).length = n := by simp [s3, mkB, unaryEnc_length]
    simp only [or_true, ↓reduceIte, add_zero, hws3, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, mkB, Function.update, unaryEnc_reverse]
  dsimp only [_root_.id]
  rw [hs0, ← hs4]
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega) (by simp) (by simp)

/-- Linear-time pair reassociation adapter `((a, b), c) ↦ (a, (b, c))`. -/
noncomputable def tmReassoc {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) :
    TM2Spec (pairBitEnc (pairBitEnc ea eb) ec) (pairBitEnc ea (pairBitEnc eb ec))
      (fun p => (p.1.1, (p.1.2, p.2))) :=
  TM2Spec.pair
    (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.fst ea eb))
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb))
      (TM2Spec.snd (pairBitEnc ea eb) ec))

/-- Linear-time metadata flattening adapter `((r, (c, a)), zs) ↦ (r, (c, (a, zs)))`. -/
noncomputable def tmFlattenMeta {α β γ δ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (ed : δ → List Bool) :
    TM2Spec (pairBitEnc (pairBitEnc ea (pairBitEnc eb ec)) ed)
      (pairBitEnc ea (pairBitEnc eb (pairBitEnc ec ed)))
      (fun p => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) :=
  TM2Spec.pair
    (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea (pairBitEnc eb ec)) ed) (TM2Spec.fst ea (pairBitEnc eb ec)))
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea (pairBitEnc eb ec)) ed)
        (TM2Spec.snd ea (pairBitEnc eb ec))) (TM2Spec.fst eb ec))
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc ea (pairBitEnc eb ec)) ed)
          (TM2Spec.snd ea (pairBitEnc eb ec))) (TM2Spec.snd eb ec))
        (TM2Spec.snd (pairBitEnc ea (pairBitEnc eb ec)) ed)))

/-! ### Machine 4: `tmPow2TransposeUnary` & `tmPow2Transpose` -/

private inductive Pow2K
  | kIn | kA | kB | kMin | kCur | kRev | kHalf | kTmp | kSec | kOut
  deriving DecidableEq

private instance : Fintype Pow2K where
  elems := {.kIn, .kA, .kB, .kMin, .kCur, .kRev, .kHalf, .kTmp, .kSec, .kOut}
  complete x := by cases x <;> simp

/-- Step of simultaneous unary comparison of `kA` and `kB`, pushing `min a b` onto `kMin` and
setting `flag1 = true` iff `b ≤ a` (i.e. `kB` empties first or simultaneously). -/
private def cmpMinStepAct : Action (fun _ : Pow2K => Bool) Passσ :=
  .peek .kB (fun v o => (none, o.isSome, true, false, v.2.2.2.2))
    (.branch (fun v => v.2.1)
      (.peek .kA (fun v o => (none, o.isSome, !o.isSome, false, v.2.2.2.2))
        (.branch (fun v => v.2.1)
          (.pop .kA (fun v _ => v)
            (.pop .kB (fun v _ => v)
              (.push .kMin (fun _ => true)
                (.load (fun _ => (none, true, true, false, false)) .done))))
          (.load (fun _ => (none, false, false, false, false)) .done)))
      (.load (fun _ => (none, false, true, false, false)) .done))

/-- Verified `FinTM2` computing `pow2Transpose a b xs` from unary `(a, (b, xs))` in
`O((L + 1) * (min a b + 1) + a + b)` time and `O(L + a + b)` space! -/
noncomputable def tmPow2TransposeUnary :
    TM2Spec (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))) (listBitEnc _root_.id)
      (fun p : ℕ × (ℕ × List (List Bool)) => pow2Transpose p.1 p.2.1 p.2.2) := by
  let prog : Prog Unit (fun _ : Pow2K => Bool) Passσ :=
    -- 1. Unpack `a → kA`, `b → kB`, `xs → kTmp → kCur`
    .seq (popPairProg Pow2K.kIn Pow2K.kA)
    (.seq (popPairProg Pow2K.kIn Pow2K.kB)
    (.seq (transferMapStackProg Pow2K.kIn Pow2K.kTmp _root_.id passSl)
    (.seq (transferMapStackProg Pow2K.kTmp Pow2K.kCur _root_.id passSl)
    -- 2. Compare `b ≤ a` and build `kMin = unaryEnc (min a b)`; `flag1 = (b ≤ a)`
    (.seq (.act (.load (fun _ => (none, true, true, false, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act cmpMinStepAct))
    -- Clear remaining `kA`, `kB` (preserving `flag1`!)
    (.seq (clearStackProg Pow2K.kA passSl)
    (.seq (clearStackProg Pow2K.kB passSl)
    -- 3. Branch on `flag1 = (b ≤ a)`: run `kMin` passes of `unshuffle` or `shuffle`!
    (.seq (.cond (fun v => v.2.2.1)
            (.seq (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done))
                  (.loop (fun v => v.2.2.2.2)
                    (.seq (.act (.pop Pow2K.kMin (fun v _ => v) .done))
                    (.seq (unshufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kSec)
                          (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done))))))
            (.seq (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done))
                  (.loop (fun v => v.2.2.2.2)
                    (.seq (.act (.pop Pow2K.kMin (fun v _ => v) .done))
                    (.seq (shufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kHalf Pow2K.kTmp Pow2K.kSec)
                          (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)))))))
    -- 4. Move `kCur → kTmp → kOut` and reset var
    (.seq (.act (.load (fun _ => passInit) .done))
    (.seq (transferMapStackProg Pow2K.kCur Pow2K.kTmp _root_.id passSl)
          (transferMapStackProg Pow2K.kTmp Pow2K.kOut _root_.id passSl)))))))))))
  refine TM2Spec.of_stackProg (K := Pow2K) (Γ := fun _ => Bool) (σ := Passσ) (P := Unit)
    (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))) (listBitEnc _root_.id)
    (fun p => pow2Transpose p.1 p.2.1 p.2.2) .kIn .kOut passInit
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨⟨⟨by decide, trivial⟩, trivial⟩, trivial⟩,
      ⟨clearStackProg_noPush _ _ _,
      ⟨clearStackProg_noPush _ _ _,
      ⟨⟨⟨trivial, ⟨trivial, ⟨unshufflePassProg_noPush _ _ _ _ (by decide) (by decide) (by decide), trivial⟩⟩⟩,
        ⟨trivial, ⟨trivial, ⟨shufflePassProg_noPush _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide), trivial⟩⟩⟩⟩,
      ⟨trivial,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨trivial,
      ⟨⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩, trivial⟩,
      ⟨clearStackProg_noPop _ _ (by decide) _,
      ⟨clearStackProg_noPop _ _ (by decide) _,
      ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, ⟨unshufflePassProg_noPop _ _ _ _ (by decide) (by decide) (by decide), trivial⟩⟩⟩,
        ⟨trivial, ⟨⟨by decide, trivial⟩, ⟨shufflePassProg_noPop _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide), trivial⟩⟩⟩⟩,
      ⟨trivial,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p => (10 * (listBitEnc _root_.id p.2.2).length + 34) * min p.1 p.2.1 +
      8 * (listBitEnc _root_.id p.2.2).length + 6 * p.1 + 6 * p.2.1 + 32)
    0
    (fun p => 2 * (listBitEnc _root_.id p.2.2).length + p.1 + p.2.1)
    (fun p => ?_)
  rcases p with ⟨a, ⟨b, xs⟩⟩
  set L := (listBitEnc _root_.id xs).length
  set S := 2 * L + a + b
  have hfilt : (Finset.univ.filter (fun k : Pow2K => k ≠ Pow2K.kIn ∧ k ≠ Pow2K.kOut)) =
      {.kA, .kB, .kMin, .kCur, .kRev, .kHalf, .kTmp, .kSec} := by ext k; cases k <;> simp
  let mkP : Passσ → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → List Bool → List Bool → List Bool → List Bool →
      Store (fun _ : Pow2K => Bool) Passσ := fun v sI sA sB sM sC sR sH sT sS sO =>
    ⟨v, fun k => match k with
      | .kIn => sI | .kA => sA | .kB => sB | .kMin => sM | .kCur => sC
      | .kRev => sR | .kHalf => sH | .kTmp => sT | .kSec => sS | .kOut => sO⟩
  have hws : ∀ v sI sA sB sM sC sR sH sT sS sO,
      storeWorkSpace Pow2K.kIn Pow2K.kOut (mkP v sI sA sB sM sC sR sH sT sS sO) =
        sA.length + sB.length + sM.length + sC.length + sR.length + sH.length + sT.length + sS.length := by
    intro v sI sA sB sM sC sR sH sT sS sO; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [mkP]; omega
  set encBxs := pairBitEnc unaryEnc (listBitEnc _root_.id) (b, xs)
  set encIn := pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id)) (a, (b, xs))
  let s0 := mkP passInit encIn [] [] [] [] [] [] [] [] []
  let s1 := mkP passInit encBxs (unaryEnc a) [] [] [] [] [] [] [] []
  let s2 := mkP passInit (listBitEnc _root_.id xs) (unaryEnc a) (unaryEnc b) [] [] [] [] [] [] []
  let s3 := mkP passInit [] (unaryEnc a) (unaryEnc b) [] [] [] [] (listBitEnc _root_.id xs).reverse [] []
  let s4 := mkP passInit [] (unaryEnc a) (unaryEnc b) [] (listBitEnc _root_.id xs) [] [] [] [] []
  let s5 := mkP (none, true, true, false, false) [] (unaryEnc a) (unaryEnc b) [] (listBitEnc _root_.id xs) [] [] [] [] []
  have hs0 : initStore Pow2K.kIn passInit (encIn.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  -- Stage 1: unpack `a, b, xs`
  have r1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (popPairProg Pow2K.kIn Pow2K.kA)
      s0 (2 * a + 4) 0 S s1 := by
    have hr := popPairProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kIn Pow2K.kA (by decide) s0 (unaryEnc a) encBxs rfl
    have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut s0 = 0 := by rw [hws]; rfl
    have hcond : ¬ ((Pow2K.kIn ≠ Pow2K.kIn ∧ Pow2K.kIn ≠ Pow2K.kOut) ∨ Pow2K.kA = Pow2K.kIn ∨ Pow2K.kA = Pow2K.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkP, Function.update, unaryEnc_reverse]
  have r2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (popPairProg Pow2K.kIn Pow2K.kB)
      s1 (2 * b + 4) 0 S s2 := by
    have hr := popPairProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kIn Pow2K.kB (by decide) s1 (unaryEnc b) (listBitEnc _root_.id xs) rfl
    have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut s1 = a := by rw [hws]; simp [unaryEnc_length]
    have hcond : ¬ ((Pow2K.kIn ≠ Pow2K.kIn ∧ Pow2K.kIn ≠ Pow2K.kOut) ∨ Pow2K.kB = Pow2K.kIn ∨ Pow2K.kB = Pow2K.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws1, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkP, Function.update, unaryEnc_reverse]
  have r3 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (transferMapStackProg Pow2K.kIn Pow2K.kTmp _root_.id passSl) s2 (2 * L + 2) 0 S s3 := by
    have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kIn Pow2K.kTmp (by decide) _root_.id passSl s2
    have hws2 : storeWorkSpace Pow2K.kIn Pow2K.kOut s2 = a + b := by rw [hws]; simp [unaryEnc_length]
    have hcond : ¬ ((Pow2K.kIn ≠ Pow2K.kIn ∧ Pow2K.kIn ≠ Pow2K.kOut) ∨ Pow2K.kTmp = Pow2K.kIn ∨ Pow2K.kTmp = Pow2K.kOut) := by decide
    have hlen : (s2.stk Pow2K.kIn).length = L := rfl
    simp only [hcond, ↓reduceIte, hws2, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkP, Function.update]
  have r4 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (transferMapStackProg Pow2K.kTmp Pow2K.kCur _root_.id passSl) s3 (2 * L + 2) 0 S s4 := by
    have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kTmp Pow2K.kCur (by decide) _root_.id passSl s3
    have hws3 : storeWorkSpace Pow2K.kIn Pow2K.kOut s3 = a + b + L := by rw [hws]; simp [unaryEnc_length, L]
    have hcond : (Pow2K.kTmp ≠ Pow2K.kIn ∧ Pow2K.kTmp ≠ Pow2K.kOut) ∨ Pow2K.kCur = Pow2K.kIn ∨ Pow2K.kCur = Pow2K.kOut := by decide
    have hlen : (s3.stk Pow2K.kTmp).length = L := by simp [s3, mkP, L]
    simp only [hcond, ↓reduceIte, add_zero, hws3, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, mkP, Function.update]
  have hws4 : storeWorkSpace Pow2K.kIn Pow2K.kOut s4 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
  have r5 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, true, true, false, false)) .done)) s4 1 0 S s5 :=
    RunsWithin.act_le _ s4 hws4 (by change storeWorkSpace Pow2K.kIn Pow2K.kOut s5 ≤ S; rw [hws]; simp [unaryEnc_length, L, S]; omega)
  -- Stage 2: compare `b ≤ a` and populate `kMin`
  have hcmp : ∀ (ra rb mc : ℕ), ra + rb + mc ≤ a + b →
      RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act cmpMinStepAct))
        (mkP (none, true, true, false, false) [] (unaryEnc ra) (unaryEnc rb) (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] [])
        (2 * min ra rb + 3) 0 S
        (mkP (none, false, decide (rb ≤ ra), false, false) []
          (unaryEnc (ra - min ra rb)) (unaryEnc (rb - min ra rb)) (unaryEnc (mc + min ra rb))
          (listBitEnc _root_.id xs) [] [] [] [] []) := by
    intro ra
    induction ra with
    | zero =>
      intro rb mc hsum
      cases rb with
      | zero =>
        let st0 := mkP (none, true, true, false, false) [] [] [] (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        let st1 := mkP (none, false, true, false, false) [] [] [] (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        have hstep : cmpMinStepAct.run st0 = st1 := by simp [cmpMinStepAct, Action.run, st0, st1, mkP]
        have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut st0 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut st1 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have p1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act cmpMinStepAct) st0 1 0 S st1 := by
          rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
        have p2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act cmpMinStepAct)) st1 1 0 S st1 :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
        simpa [unaryEnc, st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl p1 p2).mono (by omega) (by simp) (by simp)
      | succ rb' =>
        let st0 := mkP (none, true, true, false, false) [] [] (unaryEnc (rb' + 1)) (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        let st1 := mkP (none, false, false, false, false) [] [] (unaryEnc (rb' + 1)) (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        have hstep : cmpMinStepAct.run st0 = st1 := by
          simp [cmpMinStepAct, Action.run, st0, st1, mkP, unaryEnc, List.replicate_succ]
        have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut st0 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut st1 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have p1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act cmpMinStepAct) st0 1 0 S st1 := by
          rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
        have p2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act cmpMinStepAct)) st1 1 0 S st1 :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
        simpa [unaryEnc, st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl p1 p2).mono (by omega) (by simp) (by simp)
    | succ ra' ih =>
      intro rb mc hsum
      cases rb with
      | zero =>
        let st0 := mkP (none, true, true, false, false) [] (unaryEnc (ra' + 1)) [] (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        let st1 := mkP (none, false, true, false, false) [] (unaryEnc (ra' + 1)) [] (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        have hstep : cmpMinStepAct.run st0 = st1 := by simp [cmpMinStepAct, Action.run, st0, st1, mkP]
        have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut st0 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut st1 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have p1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act cmpMinStepAct) st0 1 0 S st1 := by
          rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
        have p2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act cmpMinStepAct)) st1 1 0 S st1 :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws1
        simpa [unaryEnc, st0, st1] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl p1 p2).mono (by omega) (by simp) (by simp)
      | succ rb' =>
        let st0 := mkP (none, true, true, false, false) [] (unaryEnc (ra' + 1)) (unaryEnc (rb' + 1)) (unaryEnc mc) (listBitEnc _root_.id xs) [] [] [] [] []
        let st1 := mkP (none, true, true, false, false) [] (unaryEnc ra') (unaryEnc rb') (unaryEnc (mc + 1)) (listBitEnc _root_.id xs) [] [] [] [] []
        have hstep : cmpMinStepAct.run st0 = st1 := by
          simp only [cmpMinStepAct, Action.run, st0, st1, mkP, unaryEnc, List.replicate_succ,
            List.head?_cons, List.tail_cons, Option.isSome_some, ↓reduceIte]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut st0 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut st1 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
        have p1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act cmpMinStepAct) st0 1 0 S st1 := by
          rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
        have rRest := ih rb' (mc + 1) (by omega)
        have hmin_eq : min (ra' + 1) (rb' + 1) = min ra' rb' + 1 := Nat.succ_min_succ ra' rb'
        have hdec : decide (rb' + 1 ≤ ra' + 1) = decide (rb' ≤ ra') := by simp
        have hs1 : ra' + 1 - min (ra' + 1) (rb' + 1) = ra' - min ra' rb' := by omega
        have hs2 : rb' + 1 - min (ra' + 1) (rb' + 1) = rb' - min ra' rb' := by omega
        have hs3 : mc + min (ra' + 1) (rb' + 1) = mc + 1 + min ra' rb' := by omega
        rw [hs1, hs2, hs3, hdec, hmin_eq]
        have hlt := RunsWithin.loop_true (f := fun v => v.2.1) rfl p1 rRest
        exact hlt.mono (by omega) (by simp) (by simp)
  let bLeA : Bool := decide (b ≤ a)
  let s6 := mkP (none, false, bLeA, false, false) []
    (unaryEnc (a - min a b)) (unaryEnc (b - min a b)) (unaryEnc (min a b)) (listBitEnc _root_.id xs) [] [] [] [] []
  have r6 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.loop (fun v => v.2.1) (.act cmpMinStepAct))
      s5 (2 * min a b + 3) 0 S s6 := by simpa [s5, s6, unaryEnc] using hcmp a b 0 (by omega)
  let s7 := mkP (none, false, bLeA, false, false) [] [] (unaryEnc (b - min a b)) (unaryEnc (min a b)) (listBitEnc _root_.id xs) [] [] [] [] []
  let s8 := mkP (none, false, bLeA, false, false) [] [] [] (unaryEnc (min a b)) (listBitEnc _root_.id xs) [] [] [] [] []
  have r7 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (clearStackProg Pow2K.kA passSl)
      s6 (2 * (a - min a b) + 2) 0 S s7 := by
    have hr := clearStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog) Pow2K.kA passSl s6
    have hws6 : storeWorkSpace Pow2K.kIn Pow2K.kOut s6 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
    have hlen : (s6.stk Pow2K.kA).length = a - min a b := by simp [s6, mkP, unaryEnc_length]
    rw [hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws6) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, mkP, Function.update]
  have r8 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (clearStackProg Pow2K.kB passSl)
      s7 (2 * (b - min a b) + 2) 0 S s8 := by
    have hr := clearStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog) Pow2K.kB passSl s7
    have hws7 : storeWorkSpace Pow2K.kIn Pow2K.kOut s7 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
    have hlen : (s7.stk Pow2K.kB).length = b - min a b := by simp [s7, mkP, unaryEnc_length]
    rw [hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws7) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s7, mkP, Function.update]
  -- Stage 3: iterate `unshuffle` (if `b ≤ a`) or `shuffle` (if `a < b`) `min a b` times!
  have hunsh_loop : ∀ (k : ℕ) (cur : List (List Bool)), k ≤ min a b → (listBitEnc _root_.id cur).length = L →
      RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
        (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop Pow2K.kMin (fun v _ => v) .done))
          (.seq (unshufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kSec)
                (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)))))
        (mkP (none, false, false, false, (unaryEnc k).head?.isSome) [] [] [] (unaryEnc k) (listBitEnc _root_.id cur) [] [] [] [] [])
        (k * (4 * L + 16) + 1) 0 S
        (mkP (none, false, false, false, false) [] [] [] [] (listBitEnc _root_.id (unshuffle^[k] cur)) [] [] [] [] []) := by
    intro k
    induction k with
    | zero =>
      intro cur _ hlen
      have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut
          (mkP (none, false, false, false, false) [] [] [] [] (listBitEnc _root_.id cur) [] [] [] [] []) ≤ S := by
        rw [hws]; simp [hlen, S]; omega
      simpa [unaryEnc] using
        (RunsWithin.loop_false (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
          (f := fun v => v.2.2.2.2) rfl).mono le_rfl le_rfl hws0
    | succ k ih =>
      intro cur hkle hlen
      let st0 := mkP (none, false, false, false, true) [] [] [] (unaryEnc (k + 1)) (listBitEnc _root_.id cur) [] [] [] [] []
      let st1 := mkP (none, false, false, false, true) [] [] [] (unaryEnc k) (listBitEnc _root_.id cur) [] [] [] [] []
      let st2 := mkP passInit [] [] [] (unaryEnc k) (listBitEnc _root_.id (unshuffle cur)) [] [] [] [] []
      let st3 := mkP (none, false, false, false, (unaryEnc k).head?.isSome) [] [] [] (unaryEnc k) (listBitEnc _root_.id (unshuffle cur)) [] [] [] [] []
      have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut st0 ≤ S := by rw [hws]; simp [unaryEnc_length, hlen, S]; omega
      have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut st1 ≤ S := by rw [hws]; simp [unaryEnc_length, hlen, S]; omega
      have hws2 : storeWorkSpace Pow2K.kIn Pow2K.kOut st2 ≤ S := by rw [hws]; simp [unaryEnc_length, listBitEnc_id_unshuffle_length, hlen, S]; omega
      have hws3 : storeWorkSpace Pow2K.kIn Pow2K.kOut st3 ≤ S := by rw [hws]; simp [unaryEnc_length, listBitEnc_id_unshuffle_length, hlen, S]; omega
      have p1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act (.pop Pow2K.kMin (fun v _ => v) .done)) st0 1 0 S st1 := by
        have hstep : (Action.pop Pow2K.kMin (fun v _ => v) .done).run st0 = st1 := by
          simp only [Action.run, st0, st1, mkP, unaryEnc, List.replicate_succ, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; cases j <;> simp [Function.update]
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have p2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (unshufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kSec) st1 (4 * L + 13) 0 S st2 := by
        have hr := unshufflePassProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
          Pow2K.kCur Pow2K.kRev Pow2K.kSec (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st1 cur rfl rfl rfl
        rw [hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st1, mkP, Function.update]
      have p3 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)) st2 1 0 S st3 := by
        have hstep : (Action.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done).run st2 = st3 := by
          simp [Action.run, st2, st3, mkP]
        rw [← hstep]; exact RunsWithin.act_le _ st2 hws2 (by rw [hstep]; exact hws3)
      have rRest := ih (unshuffle cur) (by omega) (by rw [listBitEnc_id_unshuffle_length, hlen])
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq (p2.seq p3)) rRest
      have htime : 1 + (4 * L + 13 + 1) + (k * (4 * L + 16) + 1) + 1 = (k + 1) * (4 * L + 16) + 1 := by ring
      simpa [st0, unaryEnc, List.replicate_succ, Function.iterate_succ_apply, htime] using
        rAll.mono le_rfl (by simp) (by simp)
  have hshuf_loop : ∀ (k : ℕ) (cur : List (List Bool)), k ≤ min a b → (listBitEnc _root_.id cur).length = L →
      RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
        (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop Pow2K.kMin (fun v _ => v) .done))
          (.seq (shufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kHalf Pow2K.kTmp Pow2K.kSec)
                (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)))))
        (mkP (none, false, false, false, (unaryEnc k).head?.isSome) [] [] [] (unaryEnc k) (listBitEnc _root_.id cur) [] [] [] [] [])
        (k * (10 * L + 33) + 1) 0 S
        (mkP (none, false, false, false, false) [] [] [] [] (listBitEnc _root_.id (shuffle^[k] cur)) [] [] [] [] []) := by
    intro k
    induction k with
    | zero =>
      intro cur _ hlen
      have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut
          (mkP (none, false, false, false, false) [] [] [] [] (listBitEnc _root_.id cur) [] [] [] [] []) ≤ S := by
        rw [hws]; simp [hlen, S]; omega
      simpa [unaryEnc] using
        (RunsWithin.loop_false (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
          (f := fun v => v.2.2.2.2) rfl).mono le_rfl le_rfl hws0
    | succ k ih =>
      intro cur hkle hlen
      let st0 := mkP (none, false, false, false, true) [] [] [] (unaryEnc (k + 1)) (listBitEnc _root_.id cur) [] [] [] [] []
      let st1 := mkP (none, false, false, false, true) [] [] [] (unaryEnc k) (listBitEnc _root_.id cur) [] [] [] [] []
      let st2 := mkP passInit [] [] [] (unaryEnc k) (listBitEnc _root_.id (shuffle cur)) [] [] [] [] []
      let st3 := mkP (none, false, false, false, (unaryEnc k).head?.isSome) [] [] [] (unaryEnc k) (listBitEnc _root_.id (shuffle cur)) [] [] [] [] []
      have hws0 : storeWorkSpace Pow2K.kIn Pow2K.kOut st0 ≤ S := by rw [hws]; simp [unaryEnc_length, hlen, S]; omega
      have hws1 : storeWorkSpace Pow2K.kIn Pow2K.kOut st1 = k + L := by rw [hws]; simp [unaryEnc_length, hlen]
      have hws2 : storeWorkSpace Pow2K.kIn Pow2K.kOut st2 ≤ S := by rw [hws]; simp [unaryEnc_length, listBitEnc_id_shuffle_length, hlen, S]; omega
      have hws3 : storeWorkSpace Pow2K.kIn Pow2K.kOut st3 ≤ S := by rw [hws]; simp [unaryEnc_length, listBitEnc_id_shuffle_length, hlen, S]; omega
      have p1 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act (.pop Pow2K.kMin (fun v _ => v) .done)) st0 1 0 S st1 := by
        have hstep : (Action.pop Pow2K.kMin (fun v _ => v) .done).run st0 = st1 := by
          simp only [Action.run, st0, st1, mkP, unaryEnc, List.replicate_succ, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; cases j <;> simp [Function.update]
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep, hws1]; dsimp [S]; omega)
      have p2 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (shufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kHalf Pow2K.kTmp Pow2K.kSec) st1 (10 * L + 30) 0 S st2 := by
        have hr := shufflePassProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
          Pow2K.kCur Pow2K.kRev Pow2K.kHalf Pow2K.kTmp Pow2K.kSec
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          st1 cur rfl rfl rfl rfl rfl
        rw [hlen, hws1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st1, mkP, Function.update]
      have p3 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
          (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)) st2 1 0 S st3 := by
        have hstep : (Action.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done).run st2 = st3 := by
          simp [Action.run, st2, st3, mkP]
        rw [← hstep]; exact RunsWithin.act_le _ st2 hws2 (by rw [hstep]; exact hws3)
      have rRest := ih (shuffle cur) (by omega) (by rw [listBitEnc_id_shuffle_length, hlen])
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq (p2.seq p3)) rRest
      have htime : 1 + (10 * L + 30 + 1) + (k * (10 * L + 33) + 1) + 1 = (k + 1) * (10 * L + 33) + 1 := by ring
      simpa [st0, unaryEnc, List.replicate_succ, Function.iterate_succ_apply, htime] using
        rAll.mono le_rfl (by simp) (by simp)
  set outList := listBitEnc _root_.id (pow2Transpose a b xs)
  have houtLen : outList.length = L := listBitEnc_id_pow2Transpose_length a b xs
  let s9 := mkP (none, false, false, false, false) [] [] [] [] outList [] [] [] [] []
  let s8p := mkP (none, false, false, false, (unaryEnc (min a b)).head?.isSome) [] [] [] (unaryEnc (min a b)) (listBitEnc _root_.id xs) [] [] [] [] []
  have hws8 : storeWorkSpace Pow2K.kIn Pow2K.kOut s8 ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
  have hws8p : storeWorkSpace Pow2K.kIn Pow2K.kOut s8p ≤ S := by rw [hws]; simp [unaryEnc_length, L, S]; omega
  have r8p : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)) s8 1 0 S s8p := by
    have hstep : (Action.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done).run s8 = s8p := by
      simp [Action.run, s8, s8p, mkP]
    rw [← hstep]; exact RunsWithin.act_le _ s8 hws8 (by rw [hstep]; exact hws8p)
  have r9 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (.cond (fun v => v.2.2.1)
        (.seq (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done))
              (.loop (fun v => v.2.2.2.2)
                (.seq (.act (.pop Pow2K.kMin (fun v _ => v) .done))
                (.seq (unshufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kSec)
                      (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done))))))
        (.seq (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done))
              (.loop (fun v => v.2.2.2.2)
                (.seq (.act (.pop Pow2K.kMin (fun v _ => v) .done))
                (.seq (shufflePassProg Pow2K.kCur Pow2K.kRev Pow2K.kHalf Pow2K.kTmp Pow2K.kSec)
                      (.act (.peek Pow2K.kMin (fun _ o => (none, false, false, false, o.isSome)) .done)))))))
      s8 ((10 * L + 33) * min a b + 3) 0 S s9 := by
    by_cases hba : b ≤ a
    · have hbLe : bLeA = true := by simp [bLeA, hba]
      have hmin : min a b = b := Nat.min_eq_right hba
      have hout : outList = listBitEnc _root_.id (unshuffle^[min a b] xs) := by
        simp [outList, pow2Transpose, hba]
      have rL := hunsh_loop (min a b) xs le_rfl rfl
      rw [← hout] at rL
      have hbd : 1 + (min a b * (4 * L + 16) + 1) + 1 ≤ (10 * L + 33) * min a b + 3 := by
        have : min a b * (4 * L + 16) ≤ (10 * L + 33) * min a b := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      exact (RunsWithin.cond_true (by change bLeA = true; exact hbLe) (r8p.seq rL)).mono hbd (by simp) (by simp)
    · have hbLe : bLeA = false := by simp [bLeA, hba]
      have hmin : min a b = a := Nat.min_eq_left (by omega)
      have hout : outList = listBitEnc _root_.id (shuffle^[min a b] xs) := by
        simp [outList, pow2Transpose, hba, hmin]
      have rL := hshuf_loop (min a b) xs le_rfl rfl
      rw [← hout] at rL
      have hbd : 1 + (min a b * (10 * L + 33) + 1) + 1 ≤ (10 * L + 33) * min a b + 3 := by
        rw [Nat.mul_comm (min a b)]; omega
      exact (RunsWithin.cond_false (by change bLeA = false; exact hbLe) (r8p.seq rL)).mono hbd (by simp) (by simp)
  -- Stage 4: output `kCur → kTmp → kOut`
  let s10 := mkP passInit [] [] [] [] [] [] [] outList.reverse [] []
  let s11 := mkP passInit [] [] [] [] [] [] [] [] [] outList
  have hs11 : s11 = haltStore Pow2K.kOut passInit (outList.map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hws9 : storeWorkSpace Pow2K.kIn Pow2K.kOut s9 = L := by rw [hws]; simp [houtLen]
  have r10a : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog) (.act (.load (fun _ => passInit) .done)) s9 1 0 S s9 :=
    RunsWithin.act_le _ s9 (by rw [hws9]; dsimp [S]; omega)
      (by have : storeWorkSpace Pow2K.kIn Pow2K.kOut ((Action.load (fun _ : Passσ => passInit) .done).run s9) = L := hws9; dsimp [S]; omega)
  have r10 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (transferMapStackProg Pow2K.kCur Pow2K.kTmp _root_.id passSl) s9 (2 * L + 2) 0 S s10 := by
    have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kCur Pow2K.kTmp (by decide) _root_.id passSl s9
    have hcond : (Pow2K.kCur ≠ Pow2K.kIn ∧ Pow2K.kCur ≠ Pow2K.kOut) ∨ Pow2K.kTmp = Pow2K.kIn ∨ Pow2K.kTmp = Pow2K.kOut := by decide
    have hlen : (s9.stk Pow2K.kCur).length = L := houtLen
    simp only [hcond, ↓reduceIte, add_zero, hws9, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s9, mkP, Function.update]
  have r11 : RunsWithin Pow2K.kIn Pow2K.kOut (fun _ => prog)
      (transferMapStackProg Pow2K.kTmp Pow2K.kOut _root_.id passSl) s10 (2 * L + 2) 0 S s11 := by
    have hr := transferMapStackProg_spec (k₀ := Pow2K.kIn) (k₁ := Pow2K.kOut) (body := fun _ => prog)
      Pow2K.kTmp Pow2K.kOut (by decide) _root_.id passSl s10
    have hws10 : storeWorkSpace Pow2K.kIn Pow2K.kOut s10 = L := by rw [hws]; simp [houtLen]
    have hlen : (s10.stk Pow2K.kTmp).length = L := by simp [s10, mkP, houtLen]
    simp only [or_true, ↓reduceIte, add_zero, hws10, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s10, mkP, Function.update]
  rw [hs0, ← hs11]
  have rAll := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10a.seq (r10.seq r11))))))))))
  have hmul_le : (10 * L + 33) * min a b + 2 * min a b ≤ (10 * L + 34) * min a b + min a b := by
    have : (10 * L + 34) * min a b = (10 * L + 33) * min a b + min a b := by ring
    omega
  have hLdef : (listBitEnc _root_.id xs).length = L := rfl
  have htime_all :
      2 * a + 4 + (2 * b + 4 + (2 * L + 2 + (2 * L + 2 + (1 + (2 * min a b + 3 +
        (2 * (a - min a b) + 2 + (2 * (b - min a b) + 2 + ((10 * L + 33) * min a b + 3 +
        (1 + (2 * L + 2 + (2 * L + 2))))))))))) ≤
      (10 * L + 34) * min a b + 8 * L + 6 * a + 6 * b + 32 := by omega
  have hSdef : S = 2 * L + a + b := rfl
  exact rAll.mono (by simpa [hLdef] using htime_all) (by simp) (by simp [hSdef])

/-- Verified `FinTM2` computing `pow2Transpose a b xs` from standard binary-encoded `((a, b), xs)`! -/
noncomputable def tmPow2Transpose :
    TM2Spec (pairBitEnc (pairBitEnc encodingNatBool.encode encodingNatBool.encode) (listBitEnc _root_.id))
      (listBitEnc _root_.id)
      (fun p : (ℕ × ℕ) × List (List Bool) => pow2Transpose p.1.1 p.1.2 p.2) :=
  let conv :=
    TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc encodingNatBool.encode encodingNatBool.encode) (listBitEnc _root_.id))
        (TM2Spec.fst encodingNatBool.encode encodingNatBool.encode)) tmBinToUnary)
      (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst (pairBitEnc encodingNatBool.encode encodingNatBool.encode) (listBitEnc _root_.id))
          (TM2Spec.snd encodingNatBool.encode encodingNatBool.encode)) tmBinToUnary)
        (TM2Spec.snd (pairBitEnc encodingNatBool.encode encodingNatBool.encode) (listBitEnc _root_.id)))
  TM2Spec.comp conv tmPow2TransposeUnary

/-! ### Row-Loop Helpers for `tmFloydPad` & `tmFloydUnpadCore` -/

section RowHelpers

variable {K P : Type} [DecidableEq K] [Fintype K]
variable {k₀ k₁ : K} {body : P → Prog P (fun _ : K => Bool) Passσ}

/-- Copy `kCnt.length` records from `kSrc` reversed onto `kDst` (padding with `[]` if `padEmpty`),
preserving `kCnt` (via empty `kSave`) and `flag3`. -/
def copyKRecsRevProg (kCnt kSave kSrc kDst : K) (padEmpty : Bool) :
    Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done))
  (.seq (.loop (fun v => v.2.2.1)
          (.seq (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
          (.seq (copyOneRecRevProg kSrc kDst padEmpty)
                (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))
        (transferMapStackProg kSave kCnt _root_.id passSl))

omit [DecidableEq K] [Fintype K] in
lemma copyKRecsRevProg_noPush (kCnt kSave kSrc kDst k : K) (padEmpty : Bool)
    (hC : kCnt ≠ k) (hSv : kSave ≠ k) (hD : kDst ≠ k) :
    (copyKRecsRevProg (P := P) kCnt kSave kSrc kDst padEmpty).noPush k :=
  ⟨trivial, ⟨⟨⟨hSv, trivial⟩, ⟨copyOneRecRevProg_noPush _ _ _ _ hD, trivial⟩⟩,
    transferMapStackProg_noPush _ _ _ hC _ _⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma copyKRecsRevProg_noPop (kCnt kSave kSrc kDst k : K) (padEmpty : Bool)
    (hC : kCnt ≠ k) (hSv : kSave ≠ k) (hS : kSrc ≠ k) :
    (copyKRecsRevProg (P := P) kCnt kSave kSrc kDst padEmpty).noPop k :=
  ⟨trivial, ⟨⟨⟨hC, trivial⟩, ⟨copyOneRecRevProg_noPop _ _ _ _ hS, trivial⟩⟩,
    transferMapStackProg_noPop _ _ _ hSv _ _⟩⟩

/-- Spec of `copyKRecsRevProg` when `kSrc = k₀` (input stack) and `kCnt, kSave, kDst` are distinct
working stacks! -/
theorem copyKRecsRevProg_spec (kCnt kSave kDst : K) (padEmpty : Bool)
    (hCSv : kCnt ≠ kSave) (hCD : kCnt ≠ kDst) (hSvD : kSave ≠ kDst)
    (hC0 : kCnt ≠ k₀) (hC1 : kCnt ≠ k₁) (hSv0 : kSave ≠ k₀) (hSv1 : kSave ≠ k₁)
    (hD0 : kDst ≠ k₀) (hD1 : kDst ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (k : ℕ) (xs : List (List Bool))
    (hCnt : s.stk kCnt = unaryEnc k) (hSave : s.stk kSave = [])
    (hSrc : s.stk k₀ = listBitEnc _root_.id xs) :
    let taken := if padEmpty then takePad ([] : List Bool) k xs else xs.take k
    RunsWithin k₀ k₁ body (copyKRecsRevProg kCnt kSave k₀ kDst padEmpty) s
      ((listBitEnc _root_.id taken).length + 8 * k + 4) 0
      (storeWorkSpace k₀ k₁ s + (listBitEnc _root_.id taken).length)
      ⟨(none, false, false, false, s.var.2.2.2.2),
        Function.update (Function.update s.stk k₀ (listBitEnc _root_.id (xs.drop k)))
          kDst ((listBitEnc _root_.id taken).reverse ++ s.stk kDst)⟩ := by
  intro taken
  set f3 := s.var.2.2.2.2
  set extra := (listBitEnc _root_.id taken).length
  set S := storeWorkSpace k₀ k₁ s + extra
  let mk4 : Passσ → ℕ → ℕ → List Bool → List Bool → Store (fun _ : K => Bool) Passσ :=
    fun v nC nSv lSrc lDst =>
      ⟨v, Function.update (Function.update (Function.update (Function.update s.stk
        kCnt (unaryEnc nC)) kSave (unaryEnc nSv)) k₀ lSrc) kDst lDst⟩
  have hws_eq : ∀ v nC nSv lSrc acc, nC + nSv = k →
      storeWorkSpace k₀ k₁ (mk4 v nC nSv lSrc (acc ++ s.stk kDst)) =
        storeWorkSpace k₀ k₁ s + acc.length := by
    intro v nC nSv lSrc acc hsum
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hC0 hC1 (unaryEnc nC)
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kCnt (unaryEnc nC)⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hSv0 hSv1 (unaryEnc nSv)
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk kSave (unaryEnc nSv)⟩
    have w3 := storeWorkSpace_update_k0 (k₀ := k₀) (k₁ := k₁) s2 v lSrc
    let s3 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s2.stk k₀ lSrc⟩
    have w4 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s3 v hD0 hD1 (acc ++ s.stk kDst)
    have eSv : s1.stk kSave = [] := by simp [s1, Function.update_of_ne (Ne.symm hCSv), hSave]
    have eD : s3.stk kDst = s.stk kDst := by
      simp [s3, s2, s1, Function.update_of_ne hD0, Function.update_of_ne (Ne.symm hSvD), Function.update_of_ne (Ne.symm hCD)]
    rw [eSv, List.length_nil] at w2; rw [eD, List.length_append] at w4; rw [hCnt] at w1
    simp only [unaryEnc_length] at w1 w2
    dsimp only [s1, s2, s3, mk4] at w1 w2 w3 w4 ⊢
    omega
  have hloop : ∀ (rem sv : ℕ) (cur : List (List Bool)) (acc : List Bool),
      rem + sv = k →
      let curTaken := if padEmpty then takePad ([] : List Bool) rem cur else cur.take rem
      (listBitEnc _root_.id curTaken).length + acc.length = extra →
      RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.1)
          (.seq (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
          (.seq (copyOneRecRevProg k₀ kDst padEmpty)
                (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))
        (mk4 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem sv (listBitEnc _root_.id cur) (acc ++ s.stk kDst))
        ((listBitEnc _root_.id curTaken).length + 6 * rem + 1) 0 S
        (mk4 (none, false, false, false, f3) 0 k (listBitEnc _root_.id (cur.drop rem))
          ((listBitEnc _root_.id curTaken).reverse ++ (acc ++ s.stk kDst))) := by
    intro rem
    induction rem with
    | zero =>
      intro sv cur acc hsum curTaken hlen
      have hsv : sv = k := by omega
      subst sv
      have hct : curTaken = [] := by dsimp [curTaken]; cases padEmpty <;> simp [takePad]
      have hws0 : storeWorkSpace k₀ k₁ (mk4 (none, false, false, false, f3) 0 k (listBitEnc _root_.id cur) (acc ++ s.stk kDst)) ≤ S := by
        rw [hws_eq _ _ _ _ _ (by omega)]; dsimp [S]; omega
      simpa [hct, unaryEnc, listBitEnc_id_nil] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.1) rfl).mono
          (by omega) le_rfl hws0
    | succ rem ih =>
      intro sv cur acc hsum curTaken hlen
      let st0 := mk4 (none, false, true, false, f3) (rem + 1) sv (listBitEnc _root_.id cur) (acc ++ s.stk kDst)
      let st1 := mk4 (none, false, true, false, f3) rem (sv + 1) (listBitEnc _root_.id cur) (acc ++ s.stk kDst)
      have hws0 : storeWorkSpace k₀ k₁ st0 = storeWorkSpace k₀ k₁ s + acc.length := hws_eq _ _ _ _ _ (by omega)
      have hws1 : storeWorkSpace k₀ k₁ st1 = storeWorkSpace k₀ k₁ s + acc.length := hws_eq _ _ _ _ _ (by omega)
      have p1 : RunsWithin k₀ k₁ body (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
          st0 1 0 S st1 := by
        have hstep : (Action.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)).run st0 = st1 := by
          simp only [Action.run, st0, st1, mk4, Function.update_of_ne hCD, Function.update_of_ne hC0,
            Function.update_of_ne hCSv, Function.update_self, unaryEnc, List.replicate_succ, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hjD : j = kDst
          · subst j; simp [Function.update, Ne.symm hCD, Ne.symm hSvD]
          · by_cases hj0 : j = k₀
            · subst j; simp [Function.update, Ne.symm hC0, Ne.symm hSv0, hjD]
            · by_cases hjSv : j = kSave
              · subst j; simp [Function.update, Ne.symm hCSv, hSv0, hSvD]
              · by_cases hjC : j = kCnt
                · subst j; simp [Function.update, hCSv, hC0, hCD]
                · simp [Function.update, hjD, hj0, hjSv, hjC]
        rw [← hstep]; exact RunsWithin.act_le _ st0 (by rw [hws0]; dsimp [S]; omega) (by rw [hstep, hws1]; dsimp [S]; omega)
      cases cur with
      | nil =>
        let addBits : List Bool := if padEmpty then [false, true] else []
        let st2 := mk4 (none, false, true, false, f3) rem (sv + 1) [] ((addBits ++ acc) ++ s.stk kDst)
        let st3 := mk4 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) [] ((addBits ++ acc) ++ s.stk kDst)
        have hct_split : curTaken = (if padEmpty then [([] : List Bool)] else []) ++
            (if padEmpty then takePad ([] : List Bool) rem [] else ([] : List (List Bool)).take rem) := by
          dsimp [curTaken]; cases padEmpty <;> simp [takePad]
        have hadd_len : addBits.length +
            (listBitEnc _root_.id (if padEmpty then takePad ([] : List Bool) rem [] else ([] : List (List Bool)).take rem)).length =
            (listBitEnc _root_.id curTaken).length := by
          rw [hct_split]; cases padEmpty <;> simp [addBits, listBitEnc_id_cons, listBitEnc_id_nil, recEnc_length]
        have hws2 : storeWorkSpace k₀ k₁ st2 ≤ S := by
          rw [hws_eq _ _ _ _ _ (by omega)]; simp [List.length_append]; dsimp [S]; omega
        have hws3 : storeWorkSpace k₀ k₁ st3 ≤ S := by
          rw [hws_eq _ _ _ _ _ (by omega)]; simp [List.length_append]; dsimp [S]; omega
        have p2 : RunsWithin k₀ k₁ body (copyOneRecRevProg k₀ kDst padEmpty) st1 3 0 S st2 := by
          have hr := copyOneRecRevProg_nil_spec (k₀ := k₀) (k₁ := k₁) (body := body) k₀ kDst padEmpty st1
            (by simp [st1, mk4, Function.update_of_ne (Ne.symm hD0), listBitEnc_id_nil])
          have hsp : storeWorkSpace k₀ k₁ st1 + (if padEmpty then 2 else 0) ≤ S := by
            rw [hws1]; cases padEmpty <;> simp [addBits] at hadd_len ⊢ <;> dsimp [S] <;> omega
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hsp) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          dsimp only [st1, st2, mk4, addBits]
          cases padEmpty with
          | false => simp [listBitEnc_id_nil]
          | true =>
            funext j
            by_cases hjD : j = kDst
            · subst j; simp [Function.update]
            · simp [Function.update, hjD, listBitEnc_id_nil]
        have p3 : RunsWithin k₀ k₁ body
            (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) st2 1 0 S st3 := by
          have hstep : (Action.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done).run st2 = st3 := by
            simp only [Action.run, st2, st3, mk4, Function.update_of_ne hCD, Function.update_of_ne hC0,
              Function.update_of_ne hCSv, Function.update_self]
          rw [← hstep]; exact RunsWithin.act_le _ st2 hws2 (by rw [hstep]; exact hws3)
        have rRest := ih (sv + 1) [] (addBits ++ acc) (by omega) (by simp only [List.length_append]; omega)
        have rAll := RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (p1.seq (p2.seq p3)) rRest
        have hrev_eq : (listBitEnc _root_.id (if padEmpty then takePad [] rem [] else ([] : List (List Bool)).take rem)).reverse ++
            (addBits ++ acc ++ s.stk kDst) = (listBitEnc _root_.id curTaken).reverse ++ (acc ++ s.stk kDst) := by
          rw [hct_split]; cases padEmpty <;> simp [addBits, listBitEnc_id_cons, listBitEnc_id_nil, floydRecEnc, doubleBits, List.append_assoc]
        rw [hrev_eq] at rAll
        simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono (by omega) (by simp) (by simp)
      | cons x xs' =>
        let st2 := mk4 (none, false, true, false, f3) rem (sv + 1) (listBitEnc _root_.id xs')
          (((floydRecEnc x).reverse ++ acc) ++ s.stk kDst)
        let st3 := mk4 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) (listBitEnc _root_.id xs')
          (((floydRecEnc x).reverse ++ acc) ++ s.stk kDst)
        have hct_split : curTaken = x :: (if padEmpty then takePad ([] : List Bool) rem xs' else xs'.take rem) := by
          dsimp [curTaken]; cases padEmpty <;> rfl
        have hlen_split : (listBitEnc _root_.id curTaken).length =
            (floydRecEnc x).length + (listBitEnc _root_.id (if padEmpty then takePad [] rem xs' else xs'.take rem)).length := by
          rw [hct_split, listBitEnc_id_cons, List.length_append]
        have hws2 : storeWorkSpace k₀ k₁ st2 ≤ S := by
          rw [hws_eq _ _ _ _ _ (by omega)]; simp [List.length_append]; dsimp [S]; omega
        have hws3 : storeWorkSpace k₀ k₁ st3 ≤ S := by
          rw [hws_eq _ _ _ _ _ (by omega)]; simp [List.length_append]; dsimp [S]; omega
        have p2 : RunsWithin k₀ k₁ body (copyOneRecRevProg k₀ kDst padEmpty) st1 ((floydRecEnc x).length + 3) 0 S st2 := by
          have hr := copyOneRecRevProg_cons_spec (k₀ := k₀) (k₁ := k₁) (body := body) k₀ kDst (Ne.symm hD0) padEmpty st1
            x (listBitEnc _root_.id xs')
            (by simp [st1, mk4, Function.update_of_ne (Ne.symm hD0), listBitEnc_id_cons])
          have hsp : storeWorkSpace k₀ k₁ st1 + (if (k₀ ≠ k₀ ∧ k₀ ≠ k₁) ∨ kDst = k₀ ∨ kDst = k₁ then 0 else (floydRecEnc x).length) ≤ S := by
            rw [hws1]; split_ifs <;> (dsimp [S]; omega)
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hsp) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          dsimp only [st1, st2, mk4]
          funext j
          by_cases hjD : j = kDst
          · subst j; simp [Function.update, List.append_assoc]
          · by_cases hj0 : j = k₀
            · subst j; simp [Function.update, hjD]
            · simp [Function.update, hjD, hj0]
        have p3 : RunsWithin k₀ k₁ body
            (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) st2 1 0 S st3 := by
          have hstep : (Action.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done).run st2 = st3 := by
            simp only [Action.run, st2, st3, mk4, Function.update_of_ne hCD, Function.update_of_ne hC0,
              Function.update_of_ne hCSv, Function.update_self]
          rw [← hstep]; exact RunsWithin.act_le _ st2 hws2 (by rw [hstep]; exact hws3)
        have rRest := ih (sv + 1) xs' ((floydRecEnc x).reverse ++ acc) (by omega)
          (by simp only [List.length_append, List.length_reverse]; omega)
        have rAll := RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (p1.seq (p2.seq p3)) rRest
        have hrev_eq : (listBitEnc _root_.id (if padEmpty then takePad [] rem xs' else xs'.take rem)).reverse ++
            ((floydRecEnc x).reverse ++ acc ++ s.stk kDst) = (listBitEnc _root_.id curTaken).reverse ++ (acc ++ s.stk kDst) := by
          rw [hct_split, listBitEnc_id_cons, List.reverse_append, List.append_assoc, List.append_assoc]
        rw [hrev_eq] at rAll
        simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono (by omega) (by simp) (by simp)
  -- Assemble prologue + loop + restore
  let s1 := mk4 (none, false, (unaryEnc k).head?.isSome, false, f3) k 0 (listBitEnc _root_.id xs) ([] ++ s.stk kDst)
  have hs1_eq : s1 = ⟨(none, false, (s.stk kCnt).head?.isSome, false, f3), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨by rw [hCnt], ?_⟩
    funext j
    by_cases hjD : j = kDst
    · subst j; simp [Function.update]
    · by_cases hj0 : j = k₀
      · subst j; simp [hSrc, Function.update, hjD]
      · by_cases hjSv : j = kSave
        · subst j; simp [hSave, unaryEnc, Function.update, hjD, hj0]
        · by_cases hjC : j = kCnt
          · subst j; simp [hCnt, Function.update, hjD, hj0, hjSv]
          · simp [Function.update, hjD, hj0, hjSv, hjC]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s (by omega) (by
      change storeWorkSpace k₀ k₁ ⟨(none, false, (s.stk kCnt).head?.isSome, false, f3), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar]; omega)
  have r1 := hloop k 0 xs [] (by omega) (by simp [extra, taken])
  let s2 := mk4 (none, false, false, false, f3) 0 k (listBitEnc _root_.id (xs.drop k))
    ((listBitEnc _root_.id taken).reverse ++ s.stk kDst)
  have hws2 : storeWorkSpace k₀ k₁ s2 = S := by
    rw [hws_eq _ _ _ _ _ (by omega)]; simp [extra, S]
  have r2 : RunsWithin k₀ k₁ body (transferMapStackProg kSave kCnt _root_.id passSl) s2 (2 * k + 2) 0 S
      ⟨(none, false, false, false, f3),
        Function.update (Function.update s.stk k₀ (listBitEnc _root_.id (xs.drop k)))
          kDst ((listBitEnc _root_.id taken).reverse ++ s.stk kDst)⟩ := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kSave kCnt (Ne.symm hCSv) _root_.id passSl s2
    have hcond : (kSave ≠ k₀ ∧ kSave ≠ k₁) ∨ kCnt = k₀ ∨ kCnt = k₁ := .inl ⟨hSv0, hSv1⟩
    have hlen : (s2.stk kSave).length = k := by
      simp [s2, mk4, Function.update_of_ne hSvD, Function.update_of_ne hSv0, unaryEnc_length]
    simp only [hcond, ↓reduceIte, add_zero, hws2, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2, mk4]
    funext j
    by_cases hjD : j = kDst
    · subst j; simp [Function.update, Ne.symm hCD, Ne.symm hSvD]
    · by_cases hj0 : j = k₀
      · subst j; simp [Function.update, Ne.symm hC0, Ne.symm hSv0, hjD]
      · by_cases hjSv : j = kSave
        · subst j; simp [hSave, Function.update, Ne.symm hCSv, hjD, hj0]
        · by_cases hjC : j = kCnt
          · subst j; simp [hCnt, unaryEnc, Function.update, hjD, hj0, hjSv, hSvD, hSv0]
          · simp [Function.update, hjD, hj0, hjSv, hjC]
  have r1' : RunsWithin k₀ k₁ body
      (.loop (fun v => v.2.2.1)
        (.seq (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
        (.seq (copyOneRecRevProg k₀ kDst padEmpty)
              (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))
      s1 ((listBitEnc _root_.id taken).length + 6 * k + 1) 0 S s2 := by simpa [s1, s2, taken] using r1
  exact (r0.seq (r1'.seq r2)).mono (by omega) (by simp) (by simp)

/-- Push `kCnt.length` reversed empty records `[false, true]` onto `kDst`, preserving `kCnt`
(via empty `kSave`) and `flag3`. -/
def emitKEmptyRecsProg (kCnt kSave kDst : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done))
  (.seq (.loop (fun v => v.2.2.1)
          (.act (.pop kCnt (fun v _ => v)
            (.push kSave (fun _ => true)
              (.push kDst (fun _ => true)
                (.push kDst (fun _ => false)
                  (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))))
        (transferMapStackProg kSave kCnt _root_.id passSl))

omit [DecidableEq K] [Fintype K] in
lemma emitKEmptyRecsProg_noPush (kCnt kSave kDst k : K) (hC : kCnt ≠ k) (hSv : kSave ≠ k) (hD : kDst ≠ k) :
    (emitKEmptyRecsProg (P := P) kCnt kSave kDst).noPush k :=
  ⟨trivial, ⟨⟨hSv, ⟨hD, ⟨hD, trivial⟩⟩⟩, transferMapStackProg_noPush _ _ _ hC _ _⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma emitKEmptyRecsProg_noPop (kCnt kSave kDst k : K) (hC : kCnt ≠ k) (hSv : kSave ≠ k) :
    (emitKEmptyRecsProg (P := P) kCnt kSave kDst).noPop k :=
  ⟨trivial, ⟨⟨hC, trivial⟩, transferMapStackProg_noPop _ _ _ hSv _ _⟩⟩

theorem emitKEmptyRecsProg_spec (kCnt kSave kDst : K)
    (hCSv : kCnt ≠ kSave) (hCD : kCnt ≠ kDst) (hSvD : kSave ≠ kDst)
    (hC0 : kCnt ≠ k₀) (hC1 : kCnt ≠ k₁) (hSv0 : kSave ≠ k₀) (hSv1 : kSave ≠ k₁)
    (hD0 : kDst ≠ k₀) (hD1 : kDst ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (k : ℕ)
    (hCnt : s.stk kCnt = unaryEnc k) (hSave : s.stk kSave = []) :
    RunsWithin k₀ k₁ body (emitKEmptyRecsProg kCnt kSave kDst) s
      (4 * k + 4) 0 (storeWorkSpace k₀ k₁ s + 2 * k)
      ⟨(none, false, false, false, s.var.2.2.2.2),
        Function.update s.stk kDst ((listBitEnc _root_.id (List.replicate k [])).reverse ++ s.stk kDst)⟩ := by
  set f3 := s.var.2.2.2.2
  set S := storeWorkSpace k₀ k₁ s + 2 * k
  let mk3 : Passσ → ℕ → ℕ → List Bool → Store (fun _ : K => Bool) Passσ := fun v nC nSv acc =>
    ⟨v, Function.update (Function.update (Function.update s.stk kCnt (unaryEnc nC))
      kSave (unaryEnc nSv)) kDst (acc ++ s.stk kDst)⟩
  have hws3 : ∀ v nC nSv acc, nC + nSv = k → acc.length ≤ 2 * k →
      storeWorkSpace k₀ k₁ (mk3 v nC nSv acc) ≤ S := by
    intro v nC nSv acc hsum hacc
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hC0 hC1 (unaryEnc nC)
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kCnt (unaryEnc nC)⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hSv0 hSv1 (unaryEnc nSv)
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk kSave (unaryEnc nSv)⟩
    have w3 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s2 v hD0 hD1 (acc ++ s.stk kDst)
    have eSv : s1.stk kSave = [] := by simp [s1, Function.update_of_ne (Ne.symm hCSv), hSave]
    have eD : s2.stk kDst = s.stk kDst := by
      simp [s2, s1, Function.update_of_ne (Ne.symm hSvD), Function.update_of_ne (Ne.symm hCD)]
    rw [eSv, List.length_nil] at w2; rw [eD, List.length_append] at w3; rw [hCnt] at w1
    simp only [unaryEnc_length] at w1 w2
    dsimp only [s1, s2, mk3, S] at w1 w2 w3 ⊢; omega
  have hloop : ∀ (rem sv : ℕ) (acc : List Bool), rem + sv = k → acc.length = 2 * sv →
      RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.1)
          (.act (.pop kCnt (fun v _ => v)
            (.push kSave (fun _ => true)
              (.push kDst (fun _ => true)
                (.push kDst (fun _ => false)
                  (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))))
        (mk3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem sv acc)
        (2 * rem + 1) 0 S
        (mk3 (none, false, false, false, f3) 0 k ((listBitEnc _root_.id (List.replicate rem [])).reverse ++ acc)) := by
    intro rem
    induction rem with
    | zero =>
      intro sv acc hsum hacc
      have hsv : sv = k := by omega
      subst sv
      have hws0 := hws3 (none, false, false, false, f3) 0 k acc (by omega) (by omega)
      simpa [unaryEnc, listBitEnc_id_nil] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.1) rfl).mono
          le_rfl le_rfl hws0
    | succ rem ih =>
      intro sv acc hsum hacc
      let st0 := mk3 (none, false, true, false, f3) (rem + 1) sv acc
      let st1 := mk3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) ([false, true] ++ acc)
      have hws0 := hws3 (none, false, true, false, f3) (rem + 1) sv acc (by omega) (by omega)
      have hws1 := hws3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) ([false, true] ++ acc) (by omega) (by simp; omega)
      have hstep : (Action.pop kCnt (fun v _ => v)
          (.push kSave (fun _ => true) (.push kDst (fun _ => true) (.push kDst (fun _ => false)
            (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done))))).run st0 = st1 := by
        simp only [Action.run, st0, st1, mk3, Function.update_of_ne hCD, Function.update_of_ne hCSv,
          Function.update_self, unaryEnc, List.replicate_succ, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j
        by_cases hjD : j = kDst
        · subst j; simp [Function.update, Ne.symm hCD, Ne.symm hSvD]
        · by_cases hjSv : j = kSave
          · subst j; simp [Function.update, Ne.symm hCSv, hSvD]
          · by_cases hjC : j = kCnt
            · subst j; simp [Function.update, hCSv, hCD]
            · simp [Function.update, hjD, hjSv, hjC]
      have p1 : RunsWithin k₀ k₁ body
          (.act (.pop kCnt (fun v _ => v)
            (.push kSave (fun _ => true)
              (.push kDst (fun _ => true)
                (.push kDst (fun _ => false)
                  (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done))))))
          st0 1 0 S st1 := by
        rw [← hstep]; exact RunsWithin.act_le _ st0 hws0 (by rw [hstep]; exact hws1)
      have rRest := ih (sv + 1) ([false, true] ++ acc) (by omega) (by simp; omega)
      have hrev : (listBitEnc _root_.id (List.replicate rem [])).reverse ++ ([false, true] ++ acc) =
          (listBitEnc _root_.id (List.replicate (rem + 1) [])).reverse ++ acc := by
        simp [List.replicate_succ, listBitEnc_id_cons, floydRecEnc, doubleBits, List.append_assoc]
      rw [hrev] at rRest
      simpa [st0, unaryEnc, List.replicate_succ] using
        (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl p1 rRest).mono (by omega) (by simp) (by simp)
  let s1 := mk3 (none, false, (unaryEnc k).head?.isSome, false, f3) k 0 []
  have hs1_eq : s1 = ⟨(none, false, (s.stk kCnt).head?.isSome, false, f3), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨by rw [hCnt], ?_⟩
    funext j
    by_cases hjD : j = kDst
    · subst j; simp [Function.update]
    · by_cases hjSv : j = kSave
      · subst j; simp [hSave, unaryEnc, Function.update, hjD]
      · by_cases hjC : j = kCnt
        · subst j; simp [hCnt, Function.update, hjD, hjSv]
        · simp [Function.update, hjD, hjSv, hjC]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s (by omega) (by
      change storeWorkSpace k₀ k₁ ⟨(none, false, (s.stk kCnt).head?.isSome, false, f3), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar]; omega)
  have r1 := hloop k 0 [] (by omega) rfl
  let s2 := mk3 (none, false, false, false, f3) 0 k (listBitEnc _root_.id (List.replicate k [])).reverse
  have hws2 : storeWorkSpace k₀ k₁ s2 ≤ S :=
    hws3 _ 0 k _ (by omega) (by rw [List.length_reverse, listBitEnc_id_replicate_nil])
  have r2 : RunsWithin k₀ k₁ body (transferMapStackProg kSave kCnt _root_.id passSl) s2 (2 * k + 2) 0 S
      ⟨(none, false, false, false, f3),
        Function.update s.stk kDst ((listBitEnc _root_.id (List.replicate k [])).reverse ++ s.stk kDst)⟩ := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kSave kCnt (Ne.symm hCSv) _root_.id passSl s2
    have hcond : (kSave ≠ k₀ ∧ kSave ≠ k₁) ∨ kCnt = k₀ ∨ kCnt = k₁ := .inl ⟨hSv0, hSv1⟩
    have hlen : (s2.stk kSave).length = k := by simp [s2, mk3, Function.update_of_ne hSvD, unaryEnc_length]
    simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2, mk3]
    funext j
    by_cases hjD : j = kDst
    · subst j; simp [Function.update, Ne.symm hCD, Ne.symm hSvD]
    · by_cases hjSv : j = kSave
      · subst j; simp [hSave, Function.update, Ne.symm hCSv, hjD]
      · by_cases hjC : j = kCnt
        · subst j; simp [hCnt, unaryEnc, Function.update, hjD, hjSv, hSvD]
        · simp [Function.update, hjD, hjSv, hjC]
  have r1' : RunsWithin k₀ k₁ body
      (.loop (fun v => v.2.2.1)
        (.act (.pop kCnt (fun v _ => v)
          (.push kSave (fun _ => true)
            (.push kDst (fun _ => true)
              (.push kDst (fun _ => false)
                (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))))
      s1 (2 * k + 1) 0 S s2 := by simpa [s1, s2] using r1
  exact (r0.seq (r1'.seq r2)).mono (by omega) (by simp) (by simp)

/-- Skip `kCnt.length` records from `kSrc`, preserving `kCnt` (via empty `kSave`) and `flag3`,
with ZERO extra working space! -/
def skipKRecsProg (kCnt kSave kSrc : K) : Prog P (fun _ : K => Bool) Passσ :=
  .seq (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done))
  (.seq (.loop (fun v => v.2.2.1)
          (.seq (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
          (.seq (skipOneRecProg kSrc)
                (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))
        (transferMapStackProg kSave kCnt _root_.id passSl))

omit [DecidableEq K] [Fintype K] in
lemma skipKRecsProg_noPush (kCnt kSave kSrc k : K) (hC : kCnt ≠ k) (hSv : kSave ≠ k) :
    (skipKRecsProg (P := P) kCnt kSave kSrc).noPush k :=
  ⟨trivial, ⟨⟨⟨hSv, trivial⟩, ⟨skipOneRecProg_noPush _ _, trivial⟩⟩,
    transferMapStackProg_noPush _ _ _ hC _ _⟩⟩

omit [DecidableEq K] [Fintype K] in
lemma skipKRecsProg_noPop (kCnt kSave kSrc k : K) (hC : kCnt ≠ k) (hSv : kSave ≠ k) (hS : kSrc ≠ k) :
    (skipKRecsProg (P := P) kCnt kSave kSrc).noPop k :=
  ⟨trivial, ⟨⟨⟨hC, trivial⟩, ⟨skipOneRecProg_noPop _ _ hS, trivial⟩⟩,
    transferMapStackProg_noPop _ _ _ hSv _ _⟩⟩

theorem skipKRecsProg_spec (kCnt kSave : K) (hCSv : kCnt ≠ kSave)
    (hC0 : kCnt ≠ k₀) (hC1 : kCnt ≠ k₁) (hSv0 : kSave ≠ k₀) (hSv1 : kSave ≠ k₁)
    (s : Store (fun _ : K => Bool) Passσ) (k : ℕ) (xs : List (List Bool))
    (hCnt : s.stk kCnt = unaryEnc k) (hSave : s.stk kSave = [])
    (hSrc : s.stk k₀ = listBitEnc _root_.id xs) :
    RunsWithin k₀ k₁ body (skipKRecsProg kCnt kSave k₀) s
      ((listBitEnc _root_.id (xs.take k)).length + 8 * k + 4) 0 (storeWorkSpace k₀ k₁ s)
      ⟨(none, false, false, false, s.var.2.2.2.2),
        Function.update s.stk k₀ (listBitEnc _root_.id (xs.drop k))⟩ := by
  set f3 := s.var.2.2.2.2
  set S := storeWorkSpace k₀ k₁ s
  let mk3 : Passσ → ℕ → ℕ → List Bool → Store (fun _ : K => Bool) Passσ := fun v nC nSv lSrc =>
    ⟨v, Function.update (Function.update (Function.update s.stk kCnt (unaryEnc nC))
      kSave (unaryEnc nSv)) k₀ lSrc⟩
  have hws3 : ∀ v nC nSv lSrc, nC + nSv = k → storeWorkSpace k₀ k₁ (mk3 v nC nSv lSrc) = S := by
    intro v nC nSv lSrc hsum
    have w1 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s v hC0 hC1 (unaryEnc nC)
    let s1 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s.stk kCnt (unaryEnc nC)⟩
    have w2 := storeWorkSpace_update_work (k₀ := k₀) (k₁ := k₁) s1 v hSv0 hSv1 (unaryEnc nSv)
    let s2 : Store (fun _ : K => Bool) Passσ := ⟨v, Function.update s1.stk kSave (unaryEnc nSv)⟩
    have w3 := storeWorkSpace_update_k0 (k₀ := k₀) (k₁ := k₁) s2 v lSrc
    have eSv : s1.stk kSave = [] := by simp [s1, Function.update_of_ne (Ne.symm hCSv), hSave]
    rw [eSv, List.length_nil] at w2; rw [hCnt] at w1
    simp only [unaryEnc_length] at w1 w2
    dsimp only [s1, s2, mk3, S] at w1 w2 w3 ⊢; omega
  have hloop : ∀ (rem sv : ℕ) (cur : List (List Bool)), rem + sv = k →
      RunsWithin k₀ k₁ body
        (.loop (fun v => v.2.2.1)
          (.seq (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
          (.seq (skipOneRecProg k₀)
                (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))
        (mk3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem sv (listBitEnc _root_.id cur))
        ((listBitEnc _root_.id (cur.take rem)).length + 6 * rem + 1) 0 S
        (mk3 (none, false, false, false, f3) 0 k (listBitEnc _root_.id (cur.drop rem))) := by
    intro rem
    induction rem with
    | zero =>
      intro sv cur hsum
      have hsv : sv = k := by omega
      subst sv
      have hws0 := hws3 (none, false, false, false, f3) 0 k (listBitEnc _root_.id cur) (by omega)
      simpa [unaryEnc, listBitEnc_id_nil] using
        (RunsWithin.loop_false (k₀ := k₀) (k₁ := k₁) (body := body) (f := fun v => v.2.2.1) rfl).mono
          le_rfl le_rfl (le_of_eq hws0)
    | succ rem ih =>
      intro sv cur hsum
      let st0 := mk3 (none, false, true, false, f3) (rem + 1) sv (listBitEnc _root_.id cur)
      let st1 := mk3 (none, false, true, false, f3) rem (sv + 1) (listBitEnc _root_.id cur)
      have hws0 := hws3 (none, false, true, false, f3) (rem + 1) sv (listBitEnc _root_.id cur) (by omega)
      have hws1 := hws3 (none, false, true, false, f3) rem (sv + 1) (listBitEnc _root_.id cur) (by omega)
      have p1 : RunsWithin k₀ k₁ body (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
          st0 1 0 S st1 := by
        have hstep : (Action.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)).run st0 = st1 := by
          simp only [Action.run, st0, st1, mk3, Function.update_of_ne hC0, Function.update_of_ne hCSv,
            Function.update_self, unaryEnc, List.replicate_succ, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j
          by_cases hj0 : j = k₀
          · subst j; simp [Function.update, Ne.symm hC0, Ne.symm hSv0]
          · by_cases hjSv : j = kSave
            · subst j; simp [Function.update, Ne.symm hCSv, hSv0]
            · by_cases hjC : j = kCnt
              · subst j; simp [Function.update, hCSv, hC0]
              · simp [Function.update, hj0, hjSv, hjC]
        rw [← hstep]; exact RunsWithin.act_le _ st0 (le_of_eq hws0) (by rw [hstep]; exact le_of_eq hws1)
      cases cur with
      | nil =>
        let st2 := mk3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) []
        have hws2 := hws3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) [] (by omega)
        have p2 : RunsWithin k₀ k₁ body (skipOneRecProg k₀) st1 2 0 S st1 := by
          have hr := skipOneRecProg_nil_spec (k₀ := k₀) (k₁ := k₁) (body := body) k₀ st1
            (by simp [st1, mk3, listBitEnc_id_nil])
          exact hr.mono le_rfl le_rfl (le_of_eq hws1)
        have p3 : RunsWithin k₀ k₁ body
            (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) st1 1 0 S st2 := by
          have hstep : (Action.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done).run st1 = st2 := by
            simp only [Action.run, st1, st2, mk3, Function.update_of_ne hC0, Function.update_of_ne hCSv,
              Function.update_self, listBitEnc_id_nil]
          rw [← hstep]; exact RunsWithin.act_le _ st1 (le_of_eq hws1) (by rw [hstep]; exact le_of_eq hws2)
        have rRest := ih (sv + 1) [] (by omega)
        have rAll := RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (p1.seq (p2.seq p3)) rRest
        have htime : 1 + (2 + 1) + ((listBitEnc _root_.id (([] : List (List Bool)).take rem)).length + 6 * rem + 1) + 1 ≤
            (listBitEnc _root_.id (([] : List (List Bool)).take (rem + 1))).length + 6 * (rem + 1) + 1 := by
          simp [listBitEnc_id_nil]; omega
        simpa [st0, unaryEnc, List.replicate_succ, listBitEnc_id_nil] using rAll.mono htime (by simp) (by simp)
      | cons x xs' =>
        let st2 := mk3 (none, false, true, false, f3) rem (sv + 1) (listBitEnc _root_.id xs')
        let st3 := mk3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) (listBitEnc _root_.id xs')
        have hws2 := hws3 (none, false, true, false, f3) rem (sv + 1) (listBitEnc _root_.id xs') (by omega)
        have hws3' := hws3 (none, false, (unaryEnc rem).head?.isSome, false, f3) rem (sv + 1) (listBitEnc _root_.id xs') (by omega)
        have p2 : RunsWithin k₀ k₁ body (skipOneRecProg k₀) st1 ((floydRecEnc x).length + 2) 0 S st2 := by
          have hr := skipOneRecProg_cons_spec (k₀ := k₀) (k₁ := k₁) (body := body) k₀ st1 x (listBitEnc _root_.id xs')
            (by simp [st1, mk3, listBitEnc_id_cons])
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl (le_of_eq hws1)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          dsimp only [st1, st2, mk3]
          funext j; by_cases hj0 : j = k₀ <;> simp [Function.update, hj0]
        have p3 : RunsWithin k₀ k₁ body
            (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) st2 1 0 S st3 := by
          have hstep : (Action.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done).run st2 = st3 := by
            simp only [Action.run, st2, st3, mk3, Function.update_of_ne hC0, Function.update_of_ne hCSv,
              Function.update_self]
          rw [← hstep]; exact RunsWithin.act_le _ st2 (le_of_eq hws2) (by rw [hstep]; exact le_of_eq hws3')
        have rRest := ih (sv + 1) xs' (by omega)
        have rAll := RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (p1.seq (p2.seq p3)) rRest
        have htime : 1 + ((floydRecEnc x).length + 2 + 1) + ((listBitEnc _root_.id (xs'.take rem)).length + 6 * rem + 1) + 1 ≤
            (listBitEnc _root_.id ((x :: xs').take (rem + 1))).length + 6 * (rem + 1) + 1 := by
          simp [listBitEnc_id_cons]; omega
        simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono htime (by simp) (by simp)
  let s1 := mk3 (none, false, (unaryEnc k).head?.isSome, false, f3) k 0 (listBitEnc _root_.id xs)
  have hs1_eq : s1 = ⟨(none, false, (s.stk kCnt).head?.isSome, false, f3), s.stk⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨by rw [hCnt], ?_⟩
    funext j
    by_cases hj0 : j = k₀
    · subst j; simp [hSrc, Function.update]
    · by_cases hjSv : j = kSave
      · subst j; simp [hSave, unaryEnc, Function.update, hj0]
      · by_cases hjC : j = kCnt
        · subst j; simp [hCnt, Function.update, hj0, hjSv]
        · simp [Function.update, hj0, hjSv, hjC]
  have r0 : RunsWithin k₀ k₁ body
      (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)) s 1 0 S s1 := by
    rw [hs1_eq]
    exact RunsWithin.act_le _ s le_rfl (by
      change storeWorkSpace k₀ k₁ ⟨(none, false, (s.stk kCnt).head?.isSome, false, f3), s.stk⟩ ≤ S
      rw [storeWorkSpace_withVar])
  have r1 := hloop k 0 xs (by omega)
  let s2 := mk3 (none, false, false, false, f3) 0 k (listBitEnc _root_.id (xs.drop k))
  have hws2 : storeWorkSpace k₀ k₁ s2 = S := hws3 _ 0 k _ (by omega)
  have r2 : RunsWithin k₀ k₁ body (transferMapStackProg kSave kCnt _root_.id passSl) s2 (2 * k + 2) 0 S
      ⟨(none, false, false, false, f3), Function.update s.stk k₀ (listBitEnc _root_.id (xs.drop k))⟩ := by
    have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body)
      kSave kCnt (Ne.symm hCSv) _root_.id passSl s2
    have hcond : (kSave ≠ k₀ ∧ kSave ≠ k₁) ∨ kCnt = k₀ ∨ kCnt = k₁ := .inl ⟨hSv0, hSv1⟩
    have hlen : (s2.stk kSave).length = k := by simp [s2, mk3, Function.update_of_ne hSv0, unaryEnc_length]
    simp only [hcond, ↓reduceIte, add_zero, hws2, hlen] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    dsimp only [s2, mk3]
    funext j
    by_cases hj0 : j = k₀
    · subst j; simp [Function.update, Ne.symm hC0, Ne.symm hSv0]
    · by_cases hjSv : j = kSave
      · subst j; simp [hSave, Function.update, Ne.symm hCSv, hj0]
      · by_cases hjC : j = kCnt
        · subst j; simp [hCnt, unaryEnc, Function.update, hj0, hjSv, hSv0]
        · simp [Function.update, hj0, hjSv, hjC]
  have r1' : RunsWithin k₀ k₁ body
      (.loop (fun v => v.2.2.1)
        (.seq (.act (.pop kCnt (fun v _ => v) (.push kSave (fun _ => true) .done)))
        (.seq (skipOneRecProg k₀)
              (.act (.peek kCnt (fun v o => (none, false, o.isSome, false, v.2.2.2.2)) .done)))))
      s1 ((listBitEnc _root_.id (xs.take k)).length + 6 * k + 1) 0 S s2 := by simpa [s1, s2] using r1
  exact (r0.seq (r1'.seq r2)).mono (by omega) (by simp) (by simp)

end RowHelpers

/-! ### Machine 5: `tmFloydPad` -/

/-- Encoding for the intermediate Floyd pipeline state `((r', (c', a)), (a, (b, ys)))`. -/
abbrev floydMidEnc : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × List (List Bool))) → List Bool :=
  pairBitEnc
    (pairBitEnc unaryEnc (pairBitEnc unaryEnc unaryEnc))
    (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id)))

private inductive PadK
  | kIn | kRBin | kCBin | kR | kC | kA | kB | kPadR | kPadC | kTmp1 | kTmp2 | kYsRev | kOut
  deriving DecidableEq

private instance : Fintype PadK where
  elems := {.kIn, .kRBin, .kCBin, .kR, .kC, .kA, .kB, .kPadR, .kPadC, .kTmp1, .kTmp2, .kYsRev, .kOut}
  complete x := by cases x <;> simp

private def padMkPd (v : Passσ) (sI sRB sCB sR sC sA sB sPR sPC sT1 sT2 sY sO : List Bool) :
    Store (fun _ : PadK => Bool) Passσ :=
  ⟨v, fun k => match k with
    | .kIn => sI | .kRBin => sRB | .kCBin => sCB | .kR => sR | .kC => sC
    | .kA => sA | .kB => sB | .kPadR => sPR | .kPadC => sPC
    | .kTmp1 => sT1 | .kTmp2 => sT2 | .kYsRev => sY | .kOut => sO⟩

private lemma padHws (v : Passσ) (sI sRB sCB sR sC sA sB sPR sPC sT1 sT2 sY sO : List Bool) :
    storeWorkSpace PadK.kIn PadK.kOut (padMkPd v sI sRB sCB sR sC sA sB sPR sPC sT1 sT2 sY sO) =
      sRB.length + sCB.length + sR.length + sC.length + sA.length + sB.length +
      sPR.length + sPC.length + sT1.length + sT2.length + sY.length := by
  have hfilt : (Finset.univ.filter (fun k : PadK => k ≠ PadK.kIn ∧ k ≠ PadK.kOut)) =
      {.kRBin, .kCBin, .kR, .kC, .kA, .kB, .kPadR, .kPadC, .kTmp1, .kTmp2, .kYsRev} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [padMkPd]; omega

private lemma padRowLoop_spec {P : Type} (body : P → Prog P (fun _ : PadK => Bool) Passσ)
    {r c a b R C L : ℕ}
    (hr_le : r ≤ R) (hc_le : c ≤ C) (ha_le : a ≤ R) (hb_le : b ≤ C)
    (rem sv : ℕ) (cur : List (List Bool)) (acc : List Bool)
    (hsum : rem + sv = r)
    (hacc : (listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) rem cur)).length + acc.length ≤
      L + 2 * (R * C)) :
    RunsWithin PadK.kIn PadK.kOut body
      (.loop (fun v => v.2.2.2.2)
        (.seq (.act (.pop PadK.kR (fun v _ => v) (.push PadK.kRBin (fun _ => true) .done)))
        (.seq (copyKRecsRevProg PadK.kC PadK.kCBin PadK.kIn PadK.kYsRev true)
        (.seq (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev)
              (.act (.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done))))))
      (padMkPd (none, false, false, false, (unaryEnc rem).head?.isSome)
        (listBitEnc _root_.id cur) (unaryEnc sv) [] (unaryEnc rem) (unaryEnc c) (unaryEnc a) (unaryEnc b)
        (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] acc [])
      ((listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) rem cur)).length + rem * (8 * C + 11) + 1)
      0 (L + 2 * (R * C) + 12 * R + 12 * C + 20)
      (padMkPd (none, false, false, false, false)
        (listBitEnc _root_.id (cur.drop (rem * c))) (unaryEnc r) [] [] (unaryEnc c) (unaryEnc a) (unaryEnc b)
        (unaryEnc (R - r)) (unaryEnc (C - c)) [] []
        ((listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) rem cur)).reverse ++ acc) []) := by
  set S := L + 2 * (R * C) + 12 * R + 12 * C + 20
  induction rem generalizing sv cur acc with
  | zero =>
    have hsv : sv = r := by omega
    subst sv
    have hws0 : storeWorkSpace PadK.kIn PadK.kOut
        (padMkPd (none, false, false, false, false) (listBitEnc _root_.id cur) (unaryEnc r) [] []
          (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] acc []) ≤ S := by
      rw [padHws]; simp [unaryEnc_length, S]; omega
    simpa [padRowsTotal, unaryEnc, listBitEnc_id_nil] using
      (RunsWithin.loop_false (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
        (f := fun v => v.2.2.2.2) rfl).mono (by omega) le_rfl hws0
  | succ rem ih =>
    set row1 := takePad ([] : List Bool) c cur
    set row2 := List.replicate (C - c) ([] : List Bool)
    set restRows := padRowsTotal (C - c) c ([] : List Bool) rem (cur.drop c)
    have hrow_eq : padRowsTotal (C - c) c ([] : List Bool) (rem + 1) cur = row1 ++ row2 ++ restRows := rfl
    have hlen_split : (listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) (rem + 1) cur)).length =
        (listBitEnc _root_.id row1).length + (listBitEnc _root_.id row2).length + (listBitEnc _root_.id restRows).length := by
      rw [hrow_eq, listBitEnc_id_append, listBitEnc_id_append, List.length_append, List.length_append]
    have hrow2_len : (listBitEnc _root_.id row2).length = 2 * (C - c) := listBitEnc_id_replicate_nil (C - c)
    let st0 := padMkPd (none, false, false, false, true) (listBitEnc _root_.id cur) (unaryEnc sv) []
      (unaryEnc (rem + 1)) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] acc []
    let st1 := padMkPd (none, false, false, false, true) (listBitEnc _root_.id cur) (unaryEnc (sv + 1)) []
      (unaryEnc rem) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] acc []
    let st2 := padMkPd (none, false, false, false, true) (listBitEnc _root_.id (cur.drop c)) (unaryEnc (sv + 1)) []
      (unaryEnc rem) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] []
      ((listBitEnc _root_.id row1).reverse ++ acc) []
    let st3 := padMkPd (none, false, false, false, true) (listBitEnc _root_.id (cur.drop c)) (unaryEnc (sv + 1)) []
      (unaryEnc rem) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] []
      ((listBitEnc _root_.id row2).reverse ++ ((listBitEnc _root_.id row1).reverse ++ acc)) []
    let st4 := padMkPd (none, false, false, false, (unaryEnc rem).head?.isSome) (listBitEnc _root_.id (cur.drop c)) (unaryEnc (sv + 1)) []
      (unaryEnc rem) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] []
      ((listBitEnc _root_.id row2).reverse ++ ((listBitEnc _root_.id row1).reverse ++ acc)) []
    have hws0 : storeWorkSpace PadK.kIn PadK.kOut st0 = sv + (rem + 1) + c + a + b + (R - r) + (C - c) + acc.length := by
      rw [padHws]; simp [unaryEnc_length]
    have hws1 : storeWorkSpace PadK.kIn PadK.kOut st1 = (sv + 1) + rem + c + a + b + (R - r) + (C - c) + acc.length := by
      rw [padHws]; simp [unaryEnc_length]
    have hws2 : storeWorkSpace PadK.kIn PadK.kOut st2 = (sv + 1) + rem + c + a + b + (R - r) + (C - c) + ((listBitEnc _root_.id row1).length + acc.length) := by
      rw [padHws]; simp [unaryEnc_length]
    have hws3 : storeWorkSpace PadK.kIn PadK.kOut st3 = (sv + 1) + rem + c + a + b + (R - r) + (C - c) + (2 * (C - c) + (listBitEnc _root_.id row1).length + acc.length) := by
      rw [padHws]; simp [unaryEnc_length, hrow2_len]; omega
    have p1 : RunsWithin PadK.kIn PadK.kOut body
        (.act (.pop PadK.kR (fun v _ => v) (.push PadK.kRBin (fun _ => true) .done))) st0 1 0 S st1 := by
      have hstep : (Action.pop PadK.kR (fun v _ => v) (.push PadK.kRBin (fun _ => true) .done)).run st0 = st1 := by
        simp only [Action.run, st0, st1, padMkPd, unaryEnc, List.replicate_succ, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      rw [← hstep]; exact RunsWithin.act_le _ st0 (by rw [hws0]; dsimp only [S]; omega) (by rw [hstep, hws1]; dsimp only [S]; omega)
    have p2 : RunsWithin PadK.kIn PadK.kOut body
        (copyKRecsRevProg PadK.kC PadK.kCBin PadK.kIn PadK.kYsRev true)
        st1 ((listBitEnc _root_.id row1).length + 8 * c + 4) 0 S st2 := by
      have hr := copyKRecsRevProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
        PadK.kC PadK.kCBin PadK.kYsRev true (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        st1 c cur rfl rfl rfl
      simp only [↓reduceIte] at hr
      have hr1 : (listBitEnc _root_.id (takePad ([] : List Bool) c cur)).length = (listBitEnc _root_.id row1).length := rfl
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hr1, hws1]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st1, padMkPd, Function.update, row1]
    have p3 : RunsWithin PadK.kIn PadK.kOut body
        (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev) st2 (4 * (C - c) + 4) 0 S st3 := by
      have hr := emitKEmptyRecsProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
        PadK.kPadC PadK.kCBin PadK.kYsRev (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        st2 (C - c) rfl rfl
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws2]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st2, padMkPd, Function.update, row2]
    have p4 : RunsWithin PadK.kIn PadK.kOut body
        (.act (.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done)) st3 1 0 S st4 := by
      have hstep : (Action.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done).run st3 = st4 := by
        simp [Action.run, st3, st4, padMkPd]
      rw [← hstep]; exact RunsWithin.act_le _ st3 (by rw [hws3]; dsimp only [S]; omega)
        (by rw [hstep]; have : storeWorkSpace PadK.kIn PadK.kOut st4 = storeWorkSpace PadK.kIn PadK.kOut st3 := rfl; rw [this, hws3]; dsimp only [S]; omega)
    have hrest_acc : (listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) rem (cur.drop c))).length +
        ((listBitEnc _root_.id row2).reverse ++ ((listBitEnc _root_.id row1).reverse ++ acc)).length ≤ L + 2 * (R * C) := by
      have hrest : (listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) rem (cur.drop c))).length =
          (listBitEnc _root_.id restRows).length := rfl
      rw [hrest]; simp only [List.length_append, List.length_reverse]; omega
    have rRest := ih (sv + 1) (cur.drop c) ((listBitEnc _root_.id row2).reverse ++ ((listBitEnc _root_.id row1).reverse ++ acc))
      (by omega) hrest_acc
    have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq (p2.seq (p3.seq p4))) rRest
    have hdrop_eq : (cur.drop c).drop (rem * c) = cur.drop ((rem + 1) * c) := by
      rw [List.drop_drop]; congr 1; ring
    have hrev_eq : (listBitEnc _root_.id restRows).reverse ++
        ((listBitEnc _root_.id row2).reverse ++ ((listBitEnc _root_.id row1).reverse ++ acc)) =
        (listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) (rem + 1) cur)).reverse ++ acc := by
      rw [hrow_eq, listBitEnc_id_append, listBitEnc_id_append, List.reverse_append, List.reverse_append]
      simp [List.append_assoc]
    have htime : 1 + ((listBitEnc _root_.id row1).length + 8 * c + 4 + (4 * (C - c) + 4 + 1)) +
        ((listBitEnc _root_.id restRows).length + rem * (8 * C + 11) + 1) + 1 ≤
        (listBitEnc _root_.id (padRowsTotal (C - c) c ([] : List Bool) (rem + 1) cur)).length +
          (rem + 1) * (8 * C + 11) + 1 := by
      have hmul : (rem + 1) * (8 * C + 11) = rem * (8 * C + 11) + 8 * C + 11 := by ring
      omega
    rw [hdrop_eq, hrev_eq] at rAll
    simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono htime (by simp) (by simp)

private lemma padEmptyLoop_spec {P : Type} (body : P → Prog P (fun _ : PadK => Bool) Passσ)
    {r c a b R C L : ℕ}
    (hr_le : r ≤ R) (hc_le : c ≤ C) (ha_le : a ≤ R) (hb_le : b ≤ C)
    (rem : ℕ) (acc : List Bool)
    (hrem : rem ≤ R - r) (hacc : 2 * (rem * C) + acc.length ≤ L + 2 * (R * C)) :
    RunsWithin PadK.kIn PadK.kOut body
      (.loop (fun v => v.2.2.2.2)
        (.seq (.act (.pop PadK.kPadR (fun v _ => v) .done))
        (.seq (emitKEmptyRecsProg PadK.kC PadK.kCBin PadK.kYsRev)
        (.seq (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev)
              (.act (.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done))))))
      (padMkPd (none, false, false, false, (unaryEnc rem).head?.isSome) [] [] []
        (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc rem) (unaryEnc (C - c)) [] [] acc [])
      (rem * (4 * C + 11) + 1) 0 (L + 2 * (R * C) + 12 * R + 12 * C + 20)
      (padMkPd (none, false, false, false, false) [] [] []
        (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) [] (unaryEnc (C - c)) [] []
        ((listBitEnc _root_.id (List.replicate (rem * C) [])).reverse ++ acc) []) := by
  set S := L + 2 * (R * C) + 12 * R + 12 * C + 20
  induction rem generalizing acc with
  | zero =>
    have hws0 : storeWorkSpace PadK.kIn PadK.kOut
        (padMkPd (none, false, false, false, false) [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a)
          (unaryEnc b) [] (unaryEnc (C - c)) [] [] acc []) ≤ S := by
      rw [padHws]; simp [unaryEnc_length, S]; omega
    simpa [unaryEnc, listBitEnc_id_nil] using
      (RunsWithin.loop_false (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
        (f := fun v => v.2.2.2.2) rfl).mono le_rfl le_rfl hws0
  | succ rem ih =>
    have hmul_C : (rem + 1) * C = rem * C + C := by ring
    let st0 := padMkPd (none, false, false, false, true) [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc (rem + 1)) (unaryEnc (C - c)) [] [] acc []
    let st1 := padMkPd (none, false, false, false, true) [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc rem) (unaryEnc (C - c)) [] [] acc []
    let st2 := padMkPd (none, false, false, false, true) [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc rem) (unaryEnc (C - c)) [] [] ((listBitEnc _root_.id (List.replicate c [])).reverse ++ acc) []
    let st3 := padMkPd (none, false, false, false, true) [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc rem) (unaryEnc (C - c)) [] []
      ((listBitEnc _root_.id (List.replicate (C - c) [])).reverse ++ ((listBitEnc _root_.id (List.replicate c [])).reverse ++ acc)) []
    let st4 := padMkPd (none, false, false, false, (unaryEnc rem).head?.isSome) [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc rem) (unaryEnc (C - c)) [] []
      ((listBitEnc _root_.id (List.replicate (C - c) [])).reverse ++ ((listBitEnc _root_.id (List.replicate c [])).reverse ++ acc)) []
    have hws0 : storeWorkSpace PadK.kIn PadK.kOut st0 = r + c + a + b + (rem + 1) + (C - c) + acc.length := by
      rw [padHws]; simp [unaryEnc_length]
    have hws1 : storeWorkSpace PadK.kIn PadK.kOut st1 = r + c + a + b + rem + (C - c) + acc.length := by
      rw [padHws]; simp [unaryEnc_length]
    have hws2 : storeWorkSpace PadK.kIn PadK.kOut st2 = r + c + a + b + rem + (C - c) + (2 * c + acc.length) := by
      rw [padHws]; simp [unaryEnc_length, listBitEnc_id_replicate_nil]
    have hws3 : storeWorkSpace PadK.kIn PadK.kOut st3 = r + c + a + b + rem + (C - c) + (2 * (C - c) + 2 * c + acc.length) := by
      rw [padHws]; simp [unaryEnc_length, listBitEnc_id_replicate_nil]; omega
    have p1 : RunsWithin PadK.kIn PadK.kOut body (.act (.pop PadK.kPadR (fun v _ => v) .done)) st0 1 0 S st1 := by
      have hstep : (Action.pop PadK.kPadR (fun v _ => v) .done).run st0 = st1 := by
        simp only [Action.run, st0, st1, padMkPd, unaryEnc, List.replicate_succ, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      rw [← hstep]; exact RunsWithin.act_le _ st0 (by rw [hws0]; dsimp only [S]; omega) (by rw [hstep, hws1]; dsimp only [S]; omega)
    have p2 : RunsWithin PadK.kIn PadK.kOut body
        (emitKEmptyRecsProg PadK.kC PadK.kCBin PadK.kYsRev) st1 (4 * c + 4) 0 S st2 := by
      have hr := emitKEmptyRecsProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
        PadK.kC PadK.kCBin PadK.kYsRev (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st1 c rfl rfl
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws1]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st1, padMkPd, Function.update]
    have p3 : RunsWithin PadK.kIn PadK.kOut body
        (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev) st2 (4 * (C - c) + 4) 0 S st3 := by
      have hr := emitKEmptyRecsProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
        PadK.kPadC PadK.kCBin PadK.kYsRev (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st2 (C - c) rfl rfl
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws2]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [st2, padMkPd, Function.update]
    have p4 : RunsWithin PadK.kIn PadK.kOut body
        (.act (.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done)) st3 1 0 S st4 := by
      have hstep : (Action.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done).run st3 = st4 := by
        simp [Action.run, st3, st4, padMkPd]
      rw [← hstep]; exact RunsWithin.act_le _ st3 (by rw [hws3]; dsimp only [S]; omega)
        (by rw [hstep]; have : storeWorkSpace PadK.kIn PadK.kOut st4 = storeWorkSpace PadK.kIn PadK.kOut st3 := rfl; rw [this, hws3]; dsimp only [S]; omega)
    have rRest := ih ((listBitEnc _root_.id (List.replicate (C - c) [])).reverse ++ ((listBitEnc _root_.id (List.replicate c [])).reverse ++ acc))
      (by omega) (by simp only [List.length_append, List.length_reverse, listBitEnc_id_replicate_nil]; omega)
    have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq (p2.seq (p3.seq p4))) rRest
    have hrep_eq : (listBitEnc _root_.id (List.replicate (rem * C) [])).reverse ++
        ((listBitEnc _root_.id (List.replicate (C - c) [])).reverse ++ ((listBitEnc _root_.id (List.replicate c [])).reverse ++ acc)) =
        (listBitEnc _root_.id (List.replicate ((rem + 1) * C) [])).reverse ++ acc := by
      have hadd : (rem + 1) * C = c + (C - c) + rem * C := by omega
      rw [hadd, List.replicate_add, List.replicate_add, listBitEnc_id_append, listBitEnc_id_append,
          List.reverse_append, List.reverse_append]
      simp [List.append_assoc]
    have htime : 1 + (4 * c + 4 + (4 * (C - c) + 4 + 1)) + (rem * (4 * C + 11) + 1) + 1 ≤
        (rem + 1) * (4 * C + 11) + 1 := by
      have : (rem + 1) * (4 * C + 11) = rem * (4 * C + 11) + 4 * C + 11 := by ring
      omega
    rw [hrep_eq] at rAll
    simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono htime (by simp) (by simp)

private lemma padAssemble_spec {P : Type} (body : P → Prog P (fun _ : PadK => Bool) Passσ)
    {r c a b R C L : ℕ} (ys : List (List Bool))
    (hr_le : r ≤ R) (hc_le : c ≤ C) (ha_le : a ≤ R) (hb_le : b ≤ C)
    (hys_len : (listBitEnc _root_.id ys).length ≤ L + 2 * (R * C)) :
    RunsWithin PadK.kIn PadK.kOut body
      (.seq (transferMapStackProg PadK.kYsRev PadK.kOut _root_.id passSl)
      (.seq (.act (pushConstAct PadK.kOut [false, true]))
      (.seq (doublePrependProg PadK.kB PadK.kOut rfl rfl passSl)
      (.seq (.act (pushConstAct PadK.kOut [false, true]))
      (.seq (dupMapStackProg PadK.kA PadK.kTmp1 PadK.kTmp2 _root_.id _root_.id passSl)
      (.seq (doublePrependProg PadK.kTmp1 PadK.kOut rfl rfl passSl)
      (.seq (.act (pushConstAct PadK.kOut [false, true]))
      (.seq (.act (pushConstAct PadK.kTmp2 [false, true]))
      (.seq (doublePrependProg PadK.kC PadK.kTmp2 rfl rfl passSl)
      (.seq (.act (pushConstAct PadK.kTmp2 [false, true]))
      (.seq (doublePrependProg PadK.kR PadK.kTmp2 rfl rfl passSl)
      (.seq (transferMapStackProg PadK.kTmp2 PadK.kTmp1 _root_.id passSl)
      (.seq (doublePrependProg PadK.kTmp1 PadK.kOut rfl rfl passSl)
            (.act (.load (fun _ => passInit) .done)))))))))))))))
      (padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
        [] [] [] [] (listBitEnc _root_.id ys).reverse [])
      (2 * (listBitEnc _root_.id ys).length + 10 * r + 10 * c + 8 * a + 2 * b + 39)
      0 (L + 2 * (R * C) + 12 * R + 12 * C + 20)
      (padMkPd passInit [] [] [] [] [] [] [] [] [] [] [] [] (floydMidEnc ((r, (c, a)), (a, (b, ys))))) := by
  set S := L + 2 * (R * C) + 12 * R + 12 * C + 20
  set o1 := listBitEnc _root_.id ys
  set o2 := [true, false] ++ o1
  set o3 := pairBitEnc unaryEnc (listBitEnc _root_.id) (b, ys)
  set o4 := [true, false] ++ o3
  set o5 := pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id)) (a, (b, ys))
  set o6 := [true, false] ++ o5
  set m1 := [true, false] ++ unaryEnc a
  set m2 := pairBitEnc unaryEnc unaryEnc (c, a)
  set m3 := [true, false] ++ m2
  set m4 := pairBitEnc unaryEnc (pairBitEnc unaryEnc unaryEnc) (r, (c, a))
  set oFinal := floydMidEnc ((r, (c, a)), (a, (b, ys)))
  have hm4_len : m4.length = 2 * r + 2 * c + a + 4 := by
    simp [m4, pairBitEnc_length, unaryEnc_length]; omega
  let t11 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) [] [] [] [] o1.reverse []
  let e1 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) [] [] [] [] [] o1
  let e2 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) [] [] [] [] [] o2
  let e3 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) [] [] [] [] [] [] o3
  let e4 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) [] [] [] [] [] [] o4
  let e5 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) [] [] [] [] (unaryEnc a) (unaryEnc a) [] o4
  let e6 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) [] [] [] [] [] (unaryEnc a) [] o5
  let e7 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) [] [] [] [] [] (unaryEnc a) [] o6
  let e8 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) [] [] [] [] [] m1 [] o6
  let e9 := padMkPd passInit [] [] [] (unaryEnc r) [] [] [] [] [] [] m2 [] o6
  let e10 := padMkPd passInit [] [] [] (unaryEnc r) [] [] [] [] [] [] m3 [] o6
  let e11 := padMkPd passInit [] [] [] [] [] [] [] [] [] [] m4 [] o6
  let e12 := padMkPd passInit [] [] [] [] [] [] [] [] [] m4.reverse [] [] o6
  let e13 := padMkPd passInit [] [] [] [] [] [] [] [] [] [] [] [] oFinal
  have a1 : RunsWithin PadK.kIn PadK.kOut body
      (transferMapStackProg PadK.kYsRev PadK.kOut _root_.id passSl) t11 (2 * o1.length + 2) 0 S e1 := by
    have hr := transferMapStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kYsRev PadK.kOut (by decide) _root_.id passSl t11
    have hwst11 : storeWorkSpace PadK.kIn PadK.kOut t11 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
    have hlen : (t11.stk PadK.kYsRev).length = o1.length := by simp [t11, padMkPd, o1]
    simp only [or_true, ↓reduceIte, add_zero, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwst11) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [t11, padMkPd, Function.update, o1]
  have a2 : RunsWithin PadK.kIn PadK.kOut body (.act (pushConstAct PadK.kOut [false, true])) e1 1 0 S e2 := by
    have hstep : (pushConstAct PadK.kOut [false, true]).run e1 = e2 := by
      rw [pushConstAct_run]; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [e1, padMkPd, Function.update, o2]
    rw [← hstep]; exact RunsWithin.act_le _ e1 (by rw [padHws]; simp [unaryEnc_length, S]; omega) (by rw [hstep, padHws]; simp [unaryEnc_length, S]; omega)
  have hcast_map : ∀ (h : Bool = Bool) (l : List Bool), l.map (cast h) = l := by
    intro h l; cases h; induction l with | nil => rfl | cons x xs ih => exact congrArg (x :: ·) ih
  have a3 : RunsWithin PadK.kIn PadK.kOut body
      (doublePrependProg PadK.kB PadK.kOut rfl rfl passSl) e2 (2 * b + 2) 0 S e3 := by
    have hr := doublePrependProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kB PadK.kOut (by decide) rfl rfl passSl e2 (unaryEnc b) (by simp [e2, padMkPd, unaryEnc_reverse, hcast_map])
    have hwse2 : storeWorkSpace PadK.kIn PadK.kOut e2 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
    simp only [or_true, ↓reduceIte, add_zero, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwse2) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e2, padMkPd, Function.update, o3, o2, o1, pairBitEnc, List.append_assoc, hcast_map]
  have a4 : RunsWithin PadK.kIn PadK.kOut body (.act (pushConstAct PadK.kOut [false, true])) e3 1 0 S e4 := by
    have hstep : (pushConstAct PadK.kOut [false, true]).run e3 = e4 := by
      rw [pushConstAct_run]; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [e3, padMkPd, Function.update, o4]
    rw [← hstep]; exact RunsWithin.act_le _ e3 (by rw [padHws]; simp [unaryEnc_length, S]; omega) (by rw [hstep, padHws]; simp [unaryEnc_length, S]; omega)
  have a5 : RunsWithin PadK.kIn PadK.kOut body
      (dupMapStackProg PadK.kA PadK.kTmp1 PadK.kTmp2 _root_.id _root_.id passSl) e4 (2 * a + 2) 0 S e5 := by
    have hr := dupMapStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kA PadK.kTmp1 PadK.kTmp2 (by decide) (by decide) (by decide) _root_.id _root_.id passSl e4
    have hwse4 : storeWorkSpace PadK.kIn PadK.kOut e4 = r + c + a := by rw [padHws]; simp [unaryEnc_length]
    have hlen : (e4.stk PadK.kA).length = a := by simp [e4, padMkPd, unaryEnc_length]
    rw [hwse4, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e4, padMkPd, Function.update, unaryEnc_reverse]
  have a6 : RunsWithin PadK.kIn PadK.kOut body
      (doublePrependProg PadK.kTmp1 PadK.kOut rfl rfl passSl) e5 (2 * a + 2) 0 S e6 := by
    have hr := doublePrependProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kTmp1 PadK.kOut (by decide) rfl rfl passSl e5 (unaryEnc a) (by simp [e5, padMkPd, unaryEnc_reverse, hcast_map])
    have hwse5 : storeWorkSpace PadK.kIn PadK.kOut e5 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
    simp only [or_true, ↓reduceIte, add_zero, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwse5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e5, padMkPd, Function.update, o5, o4, o3, pairBitEnc, List.append_assoc, hcast_map]
  have a7 : RunsWithin PadK.kIn PadK.kOut body (.act (pushConstAct PadK.kOut [false, true])) e6 1 0 S e7 := by
    have hstep : (pushConstAct PadK.kOut [false, true]).run e6 = e7 := by
      rw [pushConstAct_run]; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [e6, padMkPd, Function.update, o6]
    rw [← hstep]; exact RunsWithin.act_le _ e6 (by rw [padHws]; simp [unaryEnc_length, S]; omega) (by rw [hstep, padHws]; simp [unaryEnc_length, S]; omega)
  have a8 : RunsWithin PadK.kIn PadK.kOut body (.act (pushConstAct PadK.kTmp2 [false, true])) e7 1 0 S e8 := by
    have hstep : (pushConstAct PadK.kTmp2 [false, true]).run e7 = e8 := by
      rw [pushConstAct_run]; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [e7, padMkPd, Function.update, m1]
    rw [← hstep]; exact RunsWithin.act_le _ e7 (by rw [padHws]; simp [unaryEnc_length, S]; omega) (by rw [hstep, padHws]; simp [unaryEnc_length, m1, S]; omega)
  have a9 : RunsWithin PadK.kIn PadK.kOut body
      (doublePrependProg PadK.kC PadK.kTmp2 rfl rfl passSl) e8 (2 * c + 2) 0 S e9 := by
    have hr := doublePrependProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kC PadK.kTmp2 (by decide) rfl rfl passSl e8 (unaryEnc c) (by simp [e8, padMkPd, unaryEnc_reverse, hcast_map])
    have hwse8 : storeWorkSpace PadK.kIn PadK.kOut e8 = r + c + (a + 2) := by rw [padHws]; simp [unaryEnc_length, m1]
    have hcond : ¬ (PadK.kTmp2 = PadK.kIn ∨ PadK.kTmp2 = PadK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hwse8, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e8, padMkPd, Function.update, m2, m1, pairBitEnc, List.append_assoc, hcast_map]
  have a10 : RunsWithin PadK.kIn PadK.kOut body (.act (pushConstAct PadK.kTmp2 [false, true])) e9 1 0 S e10 := by
    have hstep : (pushConstAct PadK.kTmp2 [false, true]).run e9 = e10 := by
      rw [pushConstAct_run]; refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [e9, padMkPd, Function.update, m3]
    rw [← hstep]; exact RunsWithin.act_le _ e9 (by rw [padHws]; simp [unaryEnc_length, m2, pairBitEnc_length, S]; omega)
      (by rw [hstep, padHws]; simp [unaryEnc_length, m3, m2, pairBitEnc_length, S]; omega)
  have a11 : RunsWithin PadK.kIn PadK.kOut body
      (doublePrependProg PadK.kR PadK.kTmp2 rfl rfl passSl) e10 (2 * r + 2) 0 S e11 := by
    have hr := doublePrependProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kR PadK.kTmp2 (by decide) rfl rfl passSl e10 (unaryEnc r) (by simp [e10, padMkPd, unaryEnc_reverse, hcast_map])
    have hwse10 : storeWorkSpace PadK.kIn PadK.kOut e10 = r + (2 * c + a + 4) := by
      rw [padHws]; simp [unaryEnc_length, m3, m2, pairBitEnc_length]; omega
    have hcond : ¬ (PadK.kTmp2 = PadK.kIn ∨ PadK.kTmp2 = PadK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hwse10, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e10, padMkPd, Function.update, m4, m3, m2, pairBitEnc, List.append_assoc, hcast_map]
  have a12 : RunsWithin PadK.kIn PadK.kOut body
      (transferMapStackProg PadK.kTmp2 PadK.kTmp1 _root_.id passSl) e11 (2 * m4.length + 2) 0 S e12 := by
    have hr := transferMapStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kTmp2 PadK.kTmp1 (by decide) _root_.id passSl e11
    have hcond : (PadK.kTmp2 ≠ PadK.kIn ∧ PadK.kTmp2 ≠ PadK.kOut) ∨ PadK.kTmp1 = PadK.kIn ∨ PadK.kTmp1 = PadK.kOut := by decide
    have hwse11 : storeWorkSpace PadK.kIn PadK.kOut e11 = m4.length := by rw [padHws]; simp
    have hlen : (e11.stk PadK.kTmp2).length = m4.length := rfl
    simp only [hcond, ↓reduceIte, add_zero, hwse11, hlen] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hm4_len]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e11, padMkPd, Function.update]
  have a13 : RunsWithin PadK.kIn PadK.kOut body
      (doublePrependProg PadK.kTmp1 PadK.kOut rfl rfl passSl) e12 (2 * m4.length + 2) 0 S e13 := by
    have hr := doublePrependProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := body)
      PadK.kTmp1 PadK.kOut (by decide) rfl rfl passSl e12 m4 (by simp [e12, padMkPd, hcast_map])
    have hwse12 : storeWorkSpace PadK.kIn PadK.kOut e12 = m4.length := by rw [padHws]; simp
    simp only [or_true, ↓reduceIte, add_zero, hwse12] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hm4_len]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [e12, padMkPd, Function.update, oFinal, o6, o5, m4, pairBitEnc, List.append_assoc, hcast_map]
  have a14 : RunsWithin PadK.kIn PadK.kOut body (.act (.load (fun _ => passInit) .done)) e13 1 0 S e13 :=
    RunsWithin.act_le _ e13 (by rw [padHws]; simp) (by change storeWorkSpace PadK.kIn PadK.kOut e13 ≤ S; rw [padHws]; simp)
  have rAll := a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8.seq (a9.seq (a10.seq (a11.seq (a12.seq (a13.seq a14))))))))))))
  exact rAll.mono (by omega) (by simp) (by simp)

/-- Verified `FinTM2` implementing the padding stage of Floyd's matrix transposition! -/
noncomputable def tmFloydPad :
    TM2Spec (pairBitEnc encodingNatBool.encode (pairBitEnc encodingNatBool.encode (listBitEnc _root_.id)))
      floydMidEnc floydPadOut := by
  let zeroOut : List Bool := floydMidEnc ((0, (0, 0)), (0, (0, [])))
  let prog : Prog Unit (fun _ : PadK => Bool) Passσ :=
    -- 1. Unpack `encode r → kRBin`, `encode c → kCBin` (MSB-first); `xs` stays on `kIn`
    .seq (popPairProg PadK.kIn PadK.kRBin)
    (.seq (popPairProg PadK.kIn PadK.kCBin)
    -- 2. Test `r ≠ 0 ∧ c ≠ 0` into `flag1`
    (.seq (.act (.peek PadK.kRBin (fun _ o => (none, false, o.isSome, false, false))
            (.peek PadK.kCBin (fun v o => (none, false, v.2.2.1 && o.isSome, false, false)) .done)))
    (.cond (fun v => v.2.2.1)
      -- True branch: `r ≥ 1 ∧ c ≥ 1`
      (.seq (binToUnaryClogProg PadK.kRBin PadK.kR PadK.kA PadK.kTmp1)
      (.seq (binToUnaryClogProg PadK.kCBin PadK.kC PadK.kB PadK.kTmp1)
      (.seq (pow2UnaryProg PadK.kA PadK.kTmp1 PadK.kPadR PadK.kTmp2)
      (.seq (subUnaryProg PadK.kPadR PadK.kR PadK.kTmp1)
      (.seq (pow2UnaryProg PadK.kB PadK.kTmp1 PadK.kPadC PadK.kTmp2)
      (.seq (subUnaryProg PadK.kPadC PadK.kC PadK.kTmp1)
      -- Emit `r` rows of width `C = c + (C - c)` onto `kYsRev`
      (.seq (.act (.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done))
      (.seq (.loop (fun v => v.2.2.2.2)
              (.seq (.act (.pop PadK.kR (fun v _ => v) (.push PadK.kRBin (fun _ => true) .done)))
              (.seq (copyKRecsRevProg PadK.kC PadK.kCBin PadK.kIn PadK.kYsRev true)
              (.seq (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev)
                    (.act (.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done))))))
      (.seq (transferMapStackProg PadK.kRBin PadK.kR _root_.id passSl)
      (.seq (clearStackProg PadK.kIn passSl)
      -- Emit `R - r` empty rows of width `C` onto `kYsRev`
      (.seq (.act (.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done))
      (.seq (.loop (fun v => v.2.2.2.2)
              (.seq (.act (.pop PadK.kPadR (fun v _ => v) .done))
              (.seq (emitKEmptyRecsProg PadK.kC PadK.kCBin PadK.kYsRev)
              (.seq (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev)
                    (.act (.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done))))))
      (.seq (clearStackProg PadK.kPadC passSl)
      -- Assemble `floydMidEnc ((r, (c, a)), (a, (b, ys)))` onto `kOut` from right to left!
      (.seq (transferMapStackProg PadK.kYsRev PadK.kOut _root_.id passSl)
      (.seq (.act (pushConstAct PadK.kOut [false, true]))
      (.seq (doublePrependProg PadK.kB PadK.kOut rfl rfl passSl)
      (.seq (.act (pushConstAct PadK.kOut [false, true]))
      (.seq (dupMapStackProg PadK.kA PadK.kTmp1 PadK.kTmp2 _root_.id _root_.id passSl)
      (.seq (doublePrependProg PadK.kTmp1 PadK.kOut rfl rfl passSl)
      (.seq (.act (pushConstAct PadK.kOut [false, true]))
      (.seq (.act (pushConstAct PadK.kTmp2 [false, true]))
      (.seq (doublePrependProg PadK.kC PadK.kTmp2 rfl rfl passSl)
      (.seq (.act (pushConstAct PadK.kTmp2 [false, true]))
      (.seq (doublePrependProg PadK.kR PadK.kTmp2 rfl rfl passSl)
      (.seq (transferMapStackProg PadK.kTmp2 PadK.kTmp1 _root_.id passSl)
      (.seq (doublePrependProg PadK.kTmp1 PadK.kOut rfl rfl passSl)
            (.act (.load (fun _ => passInit) .done))))))))))))))))))))))))))))
      -- False branch: `r = 0 ∨ c = 0`
      (.seq (clearStackProg PadK.kRBin passSl)
      (.seq (clearStackProg PadK.kCBin passSl)
      (.seq (clearStackProg PadK.kIn passSl)
      (.seq (.act (pushConstAct PadK.kOut zeroOut.reverse))
            (.act (.load (fun _ => passInit) .done)))))))))
  refine TM2Spec.of_stackProg (K := PadK) (Γ := fun _ => Bool) (σ := Passσ) (P := Unit)
    (pairBitEnc encodingNatBool.encode (pairBitEnc encodingNatBool.encode (listBitEnc _root_.id)))
    floydMidEnc floydPadOut .kIn .kOut passInit
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨trivial,
      ⟨⟨binToUnaryClogProg_noPush _ _ _ _ _ (by decide) (by decide) (by decide),
       ⟨binToUnaryClogProg_noPush _ _ _ _ _ (by decide) (by decide) (by decide),
       ⟨pow2UnaryProg_noPush _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
       ⟨subUnaryProg_noPush _ _ _ _ (by decide) (by decide),
       ⟨pow2UnaryProg_noPush _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
       ⟨subUnaryProg_noPush _ _ _ _ (by decide) (by decide),
       ⟨trivial,
       ⟨⟨⟨by decide, trivial⟩,
         ⟨copyKRecsRevProg_noPush _ _ _ _ _ _ (by decide) (by decide) (by decide),
         ⟨emitKEmptyRecsProg_noPush _ _ _ _ (by decide) (by decide) (by decide), trivial⟩⟩⟩,
       ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       ⟨clearStackProg_noPush _ _ _,
       ⟨trivial,
       ⟨⟨trivial,
         ⟨emitKEmptyRecsProg_noPush _ _ _ _ (by decide) (by decide) (by decide),
         ⟨emitKEmptyRecsProg_noPush _ _ _ _ (by decide) (by decide) (by decide), trivial⟩⟩⟩,
       ⟨clearStackProg_noPush _ _ _,
       ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       ⟨pushConstAct_noPush _ _ (by decide) _,
       ⟨doublePrependProg_noPush _ _ _ (by decide) rfl rfl _,
       ⟨pushConstAct_noPush _ _ (by decide) _,
       ⟨dupMapStackProg_noPush _ _ _ _ (by decide) (by decide) _ _ _,
       ⟨doublePrependProg_noPush _ _ _ (by decide) rfl rfl _,
       ⟨pushConstAct_noPush _ _ (by decide) _,
       ⟨pushConstAct_noPush _ _ (by decide) _,
       ⟨doublePrependProg_noPush _ _ _ (by decide) rfl rfl _,
       ⟨pushConstAct_noPush _ _ (by decide) _,
       ⟨doublePrependProg_noPush _ _ _ (by decide) rfl rfl _,
       ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
       ⟨doublePrependProg_noPush _ _ _ (by decide) rfl rfl _,
        trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       ⟨clearStackProg_noPush _ _ _,
       ⟨clearStackProg_noPush _ _ _,
       ⟨clearStackProg_noPush _ _ _,
       ⟨pushConstAct_noPush _ _ (by decide) _,
        trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨trivial,
      ⟨⟨binToUnaryClogProg_noPop _ _ _ _ _ (by decide) (by decide) (by decide),
       ⟨binToUnaryClogProg_noPop _ _ _ _ _ (by decide) (by decide) (by decide),
       ⟨pow2UnaryProg_noPop _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
       ⟨subUnaryProg_noPop _ _ _ _ (by decide) (by decide) (by decide),
       ⟨pow2UnaryProg_noPop _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
       ⟨subUnaryProg_noPop _ _ _ _ (by decide) (by decide) (by decide),
       ⟨trivial,
       ⟨⟨⟨by decide, trivial⟩,
         ⟨copyKRecsRevProg_noPop _ _ _ _ _ _ (by decide) (by decide) (by decide),
         ⟨emitKEmptyRecsProg_noPop _ _ _ _ (by decide) (by decide), trivial⟩⟩⟩,
       ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨trivial,
       ⟨⟨⟨by decide, trivial⟩,
         ⟨emitKEmptyRecsProg_noPop _ _ _ _ (by decide) (by decide),
         ⟨emitKEmptyRecsProg_noPop _ _ _ _ (by decide) (by decide), trivial⟩⟩⟩,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       ⟨pushConstAct_noPop _ _ _,
       ⟨doublePrependProg_noPop _ _ _ (by decide) rfl rfl _,
       ⟨pushConstAct_noPop _ _ _,
       ⟨dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _,
       ⟨doublePrependProg_noPop _ _ _ (by decide) rfl rfl _,
       ⟨pushConstAct_noPop _ _ _,
       ⟨pushConstAct_noPop _ _ _,
       ⟨doublePrependProg_noPop _ _ _ (by decide) rfl rfl _,
       ⟨pushConstAct_noPop _ _ _,
       ⟨doublePrependProg_noPop _ _ _ (by decide) rfl rfl _,
       ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
       ⟨doublePrependProg_noPop _ _ _ (by decide) rfl rfl _,
        trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨pushConstAct_noPop _ _ _,
        trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p =>
      let r := p.1; let c := p.2.1; let L := (listBitEnc _root_.id p.2.2).length
      if r = 0 ∨ c = 0 then
        4 * (encodingNatBool.encode r).length + 4 * (encodingNatBool.encode c).length + 2 * L + 20
      else
        let R := 2 ^ Nat.clog 2 r; let C := 2 ^ Nat.clog 2 c
        6 * L + 24 * (R * C) + 90 * R + 60 * C + 160)
    0
    (fun p =>
      let r := p.1; let c := p.2.1; let L := (listBitEnc _root_.id p.2.2).length
      if r = 0 ∨ c = 0 then
        (encodingNatBool.encode r).length + (encodingNatBool.encode c).length
      else
        let R := 2 ^ Nat.clog 2 r; let C := 2 ^ Nat.clog 2 c
        L + 2 * (R * C) + 12 * R + 12 * C + 20)
    (fun p => ?_)
  rcases p with ⟨r, ⟨c, xs⟩⟩
  set L := (listBitEnc _root_.id xs).length
  set lr := encodingNatBool.encode r
  set lc := encodingNatBool.encode c
  set encCxs := pairBitEnc encodingNatBool.encode (listBitEnc _root_.id) (c, xs)
  set encIn := pairBitEnc encodingNatBool.encode (pairBitEnc encodingNatBool.encode (listBitEnc _root_.id)) (r, (c, xs))
  let s0 := padMkPd passInit encIn [] [] [] [] [] [] [] [] [] [] [] []
  let s1 := padMkPd passInit encCxs lr.reverse [] [] [] [] [] [] [] [] [] [] []
  let s2 := padMkPd passInit (listBitEnc _root_.id xs) lr.reverse lc.reverse [] [] [] [] [] [] [] [] [] []
  have hs0 : initStore PadK.kIn passInit (encIn.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have hlr_ne : lr.reverse.head?.isSome = decide (r ≠ 0) := by
    cases r with
    | zero => simp [lr, encodeNat_zero]
    | succ m =>
      rcases encodeNat_reverse_spec (n := m + 1) (by omega) with ⟨rest, hrev, _, _⟩
      simp [lr, hrev]
  have hlc_ne : lc.reverse.head?.isSome = decide (c ≠ 0) := by
    cases c with
    | zero => simp [lc, encodeNat_zero]
    | succ m =>
      rcases encodeNat_reverse_spec (n := m + 1) (by omega) with ⟨rest, hrev, _, _⟩
      simp [lc, hrev]
  let nonZero : Bool := decide (r ≠ 0) && decide (c ≠ 0)
  let s3 := padMkPd (none, false, nonZero, false, false) (listBitEnc _root_.id xs) lr.reverse lc.reverse [] [] [] [] [] [] [] [] [] []
  by_cases h0 : r = 0 ∨ c = 0
  · simp only [h0, ↓reduceIte]
    set S := lr.length + lc.length
    have r1 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (popPairProg PadK.kIn PadK.kRBin)
        s0 (2 * lr.length + 4) 0 S s1 := by
      have hr := popPairProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kIn PadK.kRBin (by decide) s0 lr encCxs rfl
      have hws0 : storeWorkSpace PadK.kIn PadK.kOut s0 = 0 := by rw [padHws]; rfl
      have hcond : ¬ ((PadK.kIn ≠ PadK.kIn ∧ PadK.kIn ≠ PadK.kOut) ∨ PadK.kRBin = PadK.kIn ∨ PadK.kRBin = PadK.kOut) := by decide
      simp only [hcond, ↓reduceIte, hws0, zero_add] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s0, padMkPd, Function.update]
    have r2 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (popPairProg PadK.kIn PadK.kCBin)
        s1 (2 * lc.length + 4) 0 S s2 := by
      have hr := popPairProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kIn PadK.kCBin (by decide) s1 lc (listBitEnc _root_.id xs) rfl
      have hws1 : storeWorkSpace PadK.kIn PadK.kOut s1 = lr.length := by rw [padHws]; simp
      have hcond : ¬ ((PadK.kIn ≠ PadK.kIn ∧ PadK.kIn ≠ PadK.kOut) ∨ PadK.kCBin = PadK.kIn ∨ PadK.kCBin = PadK.kOut) := by decide
      simp only [hcond, ↓reduceIte, hws1] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s1, padMkPd, Function.update]
    have hws2 : storeWorkSpace PadK.kIn PadK.kOut s2 = S := by rw [padHws]; simp [S]
    have r3 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (.act (.peek PadK.kRBin (fun _ o => (none, false, o.isSome, false, false))
          (.peek PadK.kCBin (fun v o => (none, false, v.2.2.1 && o.isSome, false, false)) .done)))
        s2 1 0 S s3 := by
      have hstep : (Action.peek PadK.kRBin (fun _ o => (none, false, o.isSome, false, false))
          (.peek PadK.kCBin (fun v o => (none, false, v.2.2.1 && o.isSome, false, false)) .done)).run s2 = s3 := by
        simp only [Action.run, s2, s3, padMkPd]; rw [hlr_ne, hlc_ne]
      rw [← hstep]; exact RunsWithin.act_le _ s2 (le_of_eq hws2) (by rw [hstep, padHws]; simp [S])
    have hnz : nonZero = false := by rcases h0 with rfl | rfl <;> simp [nonZero]
    let f1 := padMkPd (none, false, false, false, false) (listBitEnc _root_.id xs) [] lc.reverse [] [] [] [] [] [] [] [] [] []
    let f2 := padMkPd (none, false, false, false, false) (listBitEnc _root_.id xs) [] [] [] [] [] [] [] [] [] [] [] []
    let f3 := padMkPd (none, false, false, false, false) [] [] [] [] [] [] [] [] [] [] [] [] []
    let f4 := padMkPd (none, false, false, false, false) [] [] [] [] [] [] [] [] [] [] [] [] zeroOut
    have c1 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (clearStackProg PadK.kRBin passSl) s3 (2 * lr.length + 2) 0 S f1 := by
      have hr := clearStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog) PadK.kRBin passSl s3
      have hws3 : storeWorkSpace PadK.kIn PadK.kOut s3 = S := by rw [padHws]; simp [S]
      have hlen : (s3.stk PadK.kRBin).length = lr.length := by simp [s3, padMkPd]
      rw [hws3, hlen] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨by simp [s3, padMkPd, passSl, hnz], ?_⟩)
      funext k; cases k <;> simp [s3, padMkPd, Function.update]
    have c2 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (clearStackProg PadK.kCBin passSl) f1 (2 * lc.length + 2) 0 S f2 := by
      have hr := clearStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog) PadK.kCBin passSl f1
      have hwsf1 : storeWorkSpace PadK.kIn PadK.kOut f1 ≤ S := by rw [padHws]; simp [S]
      have hlen : (f1.stk PadK.kCBin).length = lc.length := by simp [f1, padMkPd]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwsf1) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [f1, padMkPd, Function.update]
    have c3 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (clearStackProg PadK.kIn passSl) f2 (2 * L + 2) 0 S f3 := by
      have hr := clearStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog) PadK.kIn passSl f2
      have hwsf2 : storeWorkSpace PadK.kIn PadK.kOut f2 = 0 := by rw [padHws]; rfl
      have hlen : (f2.stk PadK.kIn).length = L := rfl
      rw [hwsf2, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (Nat.zero_le _)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [f2, padMkPd, Function.update]
    have c4 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (.act (pushConstAct PadK.kOut zeroOut.reverse)) f3 1 0 S f4 := by
      have hstep : (pushConstAct PadK.kOut zeroOut.reverse).run f3 = f4 := by
        rw [pushConstAct_run]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [f3, padMkPd, Function.update]
      rw [← hstep]
      exact RunsWithin.act_le _ f3 (by rw [padHws]; simp) (by rw [hstep, padHws]; simp)
    have c5 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (.act (.load (fun _ => passInit) .done)) f4 1 0 S f4 :=
      RunsWithin.act_le _ f4 (by rw [padHws]; simp) (by change storeWorkSpace PadK.kIn PadK.kOut f4 ≤ S; rw [padHws]; simp)
    have hf4_eq : f4 = haltStore PadK.kOut passInit ((floydMidEnc (floydPadOut (r, (c, xs)))).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [floydPadOut, h0, zeroOut]
    rw [hs0, ← hf4_eq]
    have hlrdef : (encodingNatBool.encode r).length = lr.length := rfl
    have hlcdef : (encodingNatBool.encode c).length = lc.length := rfl
    refine (r1.seq (r2.seq (r3.seq (RunsWithin.cond_false (f := fun v => v.2.2.1) (by change nonZero = false; exact hnz) (c1.seq (c2.seq (c3.seq (c4.seq c5)))))))).mono ?_ ?_ ?_
    · rw [hlrdef, hlcdef]; omega
    · simp
    · simp [S]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    set a := Nat.clog 2 r; set b := Nat.clog 2 c
    set R := 2 ^ a; set C := 2 ^ b
    have hr_le : r ≤ R := Nat.le_pow_clog (by decide) r
    have hc_le : c ≤ C := Nat.le_pow_clog (by decide) c
    have ha_le : a ≤ R := le_of_lt Nat.lt_two_pow_self
    have hb_le : b ≤ C := le_of_lt Nat.lt_two_pow_self
    have hlr_le : lr.length ≤ r := encodeNat_length_le r
    have hlc_le : lc.length ≤ c := encodeNat_length_le c
    set S := L + 2 * (R * C) + 12 * R + 12 * C + 20
    have hnz : nonZero = true := by simp [nonZero, h0.1, h0.2]
    have r1 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (popPairProg PadK.kIn PadK.kRBin)
        s0 (2 * lr.length + 4) 0 S s1 := by
      have hr := popPairProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kIn PadK.kRBin (by decide) s0 lr encCxs rfl
      have hws0 : storeWorkSpace PadK.kIn PadK.kOut s0 = 0 := by rw [padHws]; rfl
      have hcond : ¬ ((PadK.kIn ≠ PadK.kIn ∧ PadK.kIn ≠ PadK.kOut) ∨ PadK.kRBin = PadK.kIn ∨ PadK.kRBin = PadK.kOut) := by decide
      simp only [hcond, ↓reduceIte, hws0, zero_add] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s0, padMkPd, Function.update]
    have r2 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (popPairProg PadK.kIn PadK.kCBin)
        s1 (2 * lc.length + 4) 0 S s2 := by
      have hr := popPairProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kIn PadK.kCBin (by decide) s1 lc (listBitEnc _root_.id xs) rfl
      have hws1 : storeWorkSpace PadK.kIn PadK.kOut s1 = lr.length := by rw [padHws]; simp
      have hcond : ¬ ((PadK.kIn ≠ PadK.kIn ∧ PadK.kIn ≠ PadK.kOut) ∨ PadK.kCBin = PadK.kIn ∨ PadK.kCBin = PadK.kOut) := by decide
      simp only [hcond, ↓reduceIte, hws1] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s1, padMkPd, Function.update]
    have hws2 : storeWorkSpace PadK.kIn PadK.kOut s2 = lr.length + lc.length := by rw [padHws]; simp
    have r3 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (.act (.peek PadK.kRBin (fun _ o => (none, false, o.isSome, false, false))
          (.peek PadK.kCBin (fun v o => (none, false, v.2.2.1 && o.isSome, false, false)) .done)))
        s2 1 0 S s3 := by
      have hstep : (Action.peek PadK.kRBin (fun _ o => (none, false, o.isSome, false, false))
          (.peek PadK.kCBin (fun v o => (none, false, v.2.2.1 && o.isSome, false, false)) .done)).run s2 = s3 := by
        simp only [Action.run, s2, s3, padMkPd]; rw [hlr_ne, hlc_ne]
      rw [← hstep]; exact RunsWithin.act_le _ s2 (by rw [hws2]; dsimp only [S]; omega)
        (by rw [hstep]; have : storeWorkSpace PadK.kIn PadK.kOut s3 = lr.length + lc.length := by rw [padHws]; simp
            dsimp only [S]; omega)
    let t1 := padMkPd passInit (listBitEnc _root_.id xs) [] lc.reverse (unaryEnc r) [] (unaryEnc a) [] [] [] [] [] [] []
    let t2 := padMkPd passInit (listBitEnc _root_.id xs) [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) [] [] [] [] [] []
    let t3 := padMkPd passInit (listBitEnc _root_.id xs) [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc R) [] [] [] [] []
    let t4 := padMkPd passInit (listBitEnc _root_.id xs) [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) [] [] [] [] []
    let t5 := padMkPd passInit (listBitEnc _root_.id xs) [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc C) [] [] [] []
    let t6 := padMkPd passInit (listBitEnc _root_.id xs) [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] [] []
    have b1 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (binToUnaryClogProg PadK.kRBin PadK.kR PadK.kA PadK.kTmp1) s3 (20 * r + 10) 0 S t1 := by
      have hr := binToUnaryClogProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kRBin PadK.kR PadK.kA PadK.kTmp1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s3 r rfl rfl rfl rfl
      have hws3 : storeWorkSpace PadK.kIn PadK.kOut s3 = lr.length + lc.length := by rw [padHws]; simp
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws3]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s3, padMkPd, Function.update, a]
    have b2 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (binToUnaryClogProg PadK.kCBin PadK.kC PadK.kB PadK.kTmp1) t1 (20 * c + 10) 0 S t2 := by
      have hr := binToUnaryClogProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kCBin PadK.kC PadK.kB PadK.kTmp1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t1 c rfl rfl rfl rfl
      have hwst1 : storeWorkSpace PadK.kIn PadK.kOut t1 = lc.length + r + a := by rw [padHws]; simp [unaryEnc_length]
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hwst1]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t1, padMkPd, Function.update, b]
    have b3 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (pow2UnaryProg PadK.kA PadK.kTmp1 PadK.kPadR PadK.kTmp2) t2 (16 * R + 6) 0 S t3 := by
      have hr := pow2UnaryProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kA PadK.kTmp1 PadK.kPadR PadK.kTmp2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t2 a rfl rfl rfl rfl
      have hwst2 : storeWorkSpace PadK.kIn PadK.kOut t2 = r + c + a + b := by rw [padHws]; simp [unaryEnc_length]
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hwst2]; dsimp only [S, R]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t2, padMkPd, Function.update, R]
    have b4 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (subUnaryProg PadK.kPadR PadK.kR PadK.kTmp1) t3 (4 * r + 4) 0 S t4 := by
      have hr := subUnaryProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kPadR PadK.kR PadK.kTmp1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t3 R r rfl rfl rfl
      have hwst3 : storeWorkSpace PadK.kIn PadK.kOut t3 = r + c + a + b + R := by rw [padHws]; simp [unaryEnc_length]
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hwst3]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t3, padMkPd, Function.update]
    have b5 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (pow2UnaryProg PadK.kB PadK.kTmp1 PadK.kPadC PadK.kTmp2) t4 (16 * C + 6) 0 S t5 := by
      have hr := pow2UnaryProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kB PadK.kTmp1 PadK.kPadC PadK.kTmp2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t4 b rfl rfl rfl rfl
      have hwst4 : storeWorkSpace PadK.kIn PadK.kOut t4 = r + c + a + b + (R - r) := by rw [padHws]; simp [unaryEnc_length]
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hwst4]; dsimp only [S, C]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t4, padMkPd, Function.update, C]
    have b6 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (subUnaryProg PadK.kPadC PadK.kC PadK.kTmp1) t5 (4 * c + 4) 0 S t6 := by
      have hr := subUnaryProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kPadC PadK.kC PadK.kTmp1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t5 C c rfl rfl rfl
      have hwst5 : storeWorkSpace PadK.kIn PadK.kOut t5 = r + c + a + b + (R - r) + C := by rw [padHws]; simp [unaryEnc_length]
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hwst5]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t5, padMkPd, Function.update]
    set rows1 := padRowsTotal (C - c) c ([] : List Bool) r xs
    set ys := padMatTotal r c R C ([] : List Bool) xs
    have hrC_le : r * C ≤ R * C := Nat.mul_le_mul_right C hr_le
    have hrows1_len : (listBitEnc _root_.id rows1).length ≤ L + 2 * (r * C) := by
      have h := listBitEnc_id_padRowsTotal_le (C - c) c r xs
      rw [Nat.add_sub_of_le hc_le] at h; exact h
    have hys_len : (listBitEnc _root_.id ys).length ≤ L + 2 * (R * C) :=
      listBitEnc_id_padMatTotal_le hr_le hc_le xs
    let t6p := padMkPd (none, false, false, false, (unaryEnc r).head?.isSome)
      (listBitEnc _root_.id xs) [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] [] []
    have hwst6 : storeWorkSpace PadK.kIn PadK.kOut t6 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
    have b7a : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (.act (.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done)) t6 1 0 S t6p := by
      have hstep : (Action.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done).run t6 = t6p := by
        simp [Action.run, t6, t6p, padMkPd]
      rw [← hstep]; exact RunsWithin.act_le _ t6 hwst6 (by rw [hstep]; exact hwst6)
    let t7 := padMkPd (none, false, false, false, false)
      (listBitEnc _root_.id (xs.drop (r * c))) (unaryEnc r) [] [] (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] (listBitEnc _root_.id rows1).reverse []
    have b7b : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop PadK.kR (fun v _ => v) (.push PadK.kRBin (fun _ => true) .done)))
          (.seq (copyKRecsRevProg PadK.kC PadK.kCBin PadK.kIn PadK.kYsRev true)
          (.seq (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev)
                (.act (.peek PadK.kR (fun _ o => (none, false, false, false, o.isSome)) .done))))))
        t6p ((listBitEnc _root_.id rows1).length + r * (8 * C + 11) + 1) 0 S t7 := by
      have hbd : (listBitEnc _root_.id rows1).length + ([] : List Bool).length ≤ L + 2 * (R * C) := by
        simp; omega
      simpa [t6p, t7, unaryEnc] using padRowLoop_spec (fun _ => prog) hr_le hc_le ha_le hb_le r 0 xs [] (by omega) hbd
    let t8 := padMkPd passInit (listBitEnc _root_.id (xs.drop (r * c))) [] [] (unaryEnc r) (unaryEnc c)
      (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] (listBitEnc _root_.id rows1).reverse []
    have b8 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (transferMapStackProg PadK.kRBin PadK.kR _root_.id passSl) t7 (2 * r + 2) 0 S t8 := by
      have hr := transferMapStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog)
        PadK.kRBin PadK.kR (by decide) _root_.id passSl t7
      have hcond : (PadK.kRBin ≠ PadK.kIn ∧ PadK.kRBin ≠ PadK.kOut) ∨ PadK.kR = PadK.kIn ∨ PadK.kR = PadK.kOut := by decide
      have hwst7 : storeWorkSpace PadK.kIn PadK.kOut t7 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
      have hlen : (t7.stk PadK.kRBin).length = r := by simp [t7, padMkPd, unaryEnc_length]
      simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwst7) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t7, padMkPd, Function.update, unaryEnc_reverse]
    let t9 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      (unaryEnc (R - r)) (unaryEnc (C - c)) [] [] (listBitEnc _root_.id rows1).reverse []
    have hdrop_len : (listBitEnc _root_.id (xs.drop (r * c))).length ≤ L := by
      have := listBitEnc_id_take_le (r * c) xs; dsimp only [L]; omega
    have b9 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (clearStackProg PadK.kIn passSl) t8 (2 * L + 2) 0 S t9 := by
      have hr := clearStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog) PadK.kIn passSl t8
      have hwst8 : storeWorkSpace PadK.kIn PadK.kOut t8 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
      have hlen : (t8.stk PadK.kIn).length ≤ L := hdrop_len
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl hwst8) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t8, padMkPd, Function.update]
    let t9p := padMkPd (none, false, false, false, (unaryEnc (R - r)).head?.isSome) [] [] []
      (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b) (unaryEnc (R - r)) (unaryEnc (C - c)) [] []
      (listBitEnc _root_.id rows1).reverse []
    have hwst9 : storeWorkSpace PadK.kIn PadK.kOut t9 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
    have b10a : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (.act (.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done)) t9 1 0 S t9p := by
      have hstep : (Action.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done).run t9 = t9p := by
        simp [Action.run, t9, t9p, padMkPd]
      rw [← hstep]; exact RunsWithin.act_le _ t9 hwst9 (by rw [hstep]; exact hwst9)
    let t10 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      [] (unaryEnc (C - c)) [] [] (listBitEnc _root_.id ys).reverse []
    have b10b : RunsWithin PadK.kIn PadK.kOut (fun _ => prog)
        (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop PadK.kPadR (fun v _ => v) .done))
          (.seq (emitKEmptyRecsProg PadK.kC PadK.kCBin PadK.kYsRev)
          (.seq (emitKEmptyRecsProg PadK.kPadC PadK.kCBin PadK.kYsRev)
                (.act (.peek PadK.kPadR (fun _ o => (none, false, false, false, o.isSome)) .done))))))
        t9p ((R - r) * (4 * C + 11) + 1) 0 S t10 := by
      have hbd : 2 * ((R - r) * C) + (listBitEnc _root_.id rows1).reverse.length ≤ L + 2 * (R * C) := by
        rw [List.length_reverse]
        have hsum : (R - r) * C + r * C = R * C := by rw [← Nat.add_mul, Nat.sub_add_cancel hr_le]
        omega
      have hr := padEmptyLoop_spec (fun _ => prog) hr_le hc_le ha_le hb_le (R - r) (listBitEnc _root_.id rows1).reverse le_rfl hbd
      have hys_rev : (listBitEnc _root_.id (List.replicate ((R - r) * C) [])).reverse ++ (listBitEnc _root_.id rows1).reverse =
          (listBitEnc _root_.id ys).reverse := by
        rw [← List.reverse_append, ← listBitEnc_id_append]; rfl
      simpa [t9p, t10, hys_rev, passInit] using hr
    let t11 := padMkPd passInit [] [] [] (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc b)
      [] [] [] [] (listBitEnc _root_.id ys).reverse []
    have b11 : RunsWithin PadK.kIn PadK.kOut (fun _ => prog) (clearStackProg PadK.kPadC passSl) t10 (2 * (C - c) + 2) 0 S t11 := by
      have hr := clearStackProg_spec (k₀ := PadK.kIn) (k₁ := PadK.kOut) (body := fun _ => prog) PadK.kPadC passSl t10
      have hwst10 : storeWorkSpace PadK.kIn PadK.kOut t10 ≤ S := by rw [padHws]; simp [unaryEnc_length, S]; omega
      have hlen : (t10.stk PadK.kPadC).length = C - c := by simp [t10, padMkPd, unaryEnc_length]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwst10) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t10, padMkPd, Function.update]
    have bAsm := padAssemble_spec (fun _ => prog) ys hr_le hc_le ha_le hb_le hys_len
    let e13 := padMkPd passInit [] [] [] [] [] [] [] [] [] [] [] [] (floydMidEnc ((r, (c, a)), (a, (b, ys))))
    have he13_eq : e13 = haltStore PadK.kOut passInit ((floydMidEnc (floydPadOut (r, (c, xs)))).map (Equiv.refl Bool)) := by
      have hnot0 : ¬ (r = 0 ∨ c = 0) := fun h => h.elim h0.1 h0.2
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [floydPadOut, hnot0, a, b, R, C, ys]
    have rTrue := b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (b7a.seq (b7b.seq (b8.seq (b9.seq
      (b10a.seq (b10b.seq (b11.seq bAsm))))))))))))
    rw [hs0, ← he13_eq]
    have hmul_r : r * (8 * C + 11) ≤ R * (8 * C + 11) := Nat.mul_le_mul_right _ hr_le
    have hmul_R : R * (8 * C + 11) = 8 * (R * C) + 11 * R := by ring
    have hmul_Rr : (R - r) * (4 * C + 11) ≤ R * (4 * C + 11) := Nat.mul_le_mul_right _ (Nat.sub_le R r)
    have hmul_R2 : R * (4 * C + 11) = 4 * (R * C) + 11 * R := by ring
    refine (r1.seq (r2.seq (r3.seq (RunsWithin.cond_true (f := fun v => v.2.2.1) (by change nonZero = true; exact hnz) rTrue)))).mono ?_ ?_ ?_
    · omega
    · simp
    · simp [S]

/-! ### Machine 6: `tmFloydUnpadCore` -/

private inductive UnpadK
  | kIn | kR | kC | kA | kDrop | kTmp1 | kTmp2 | kOutRev | kOut
  deriving DecidableEq

private instance : Fintype UnpadK where
  elems := {.kIn, .kR, .kC, .kA, .kDrop, .kTmp1, .kTmp2, .kOutRev, .kOut}
  complete x := by cases x <;> simp

/-- Verified `FinTM2` implementing the unpadding stage of Floyd's matrix transposition! -/
noncomputable def tmFloydUnpadCore :
    TM2Spec (pairBitEnc unaryEnc (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))))
      (listBitEnc _root_.id)
      (fun p : ℕ × (ℕ × (ℕ × List (List Bool))) => unpadMat p.1 p.2.1 (2 ^ p.2.2.1) p.2.2.2) := by
  let prog : Prog Unit (fun _ : UnpadK => Bool) Passσ :=
    .seq (popPairProg UnpadK.kIn UnpadK.kR)
    (.seq (popPairProg UnpadK.kIn UnpadK.kC)
    (.seq (popPairProg UnpadK.kIn UnpadK.kA)
    (.seq (.act (.peek UnpadK.kC (fun _ o => (none, false, o.isSome, false, false)) .done))
    (.cond (fun v => v.2.2.1)
      -- `c ≥ 1`
      (.seq (pow2UnaryProg UnpadK.kA UnpadK.kTmp1 UnpadK.kDrop UnpadK.kTmp2)
      (.seq (clearStackProg UnpadK.kA passSl)
      (.seq (subUnaryProg UnpadK.kDrop UnpadK.kR UnpadK.kTmp1)
      (.seq (.act (.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done))
      (.seq (.loop (fun v => v.2.2.2.2)
              (.seq (.act (.pop UnpadK.kC (fun v _ => v) .done))
              (.seq (copyKRecsRevProg UnpadK.kR UnpadK.kTmp1 UnpadK.kIn UnpadK.kOutRev false)
              (.seq (skipKRecsProg UnpadK.kDrop UnpadK.kTmp1 UnpadK.kIn)
                    (.act (.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done))))))
      (.seq (clearStackProg UnpadK.kR passSl)
      (.seq (clearStackProg UnpadK.kDrop passSl)
      (.seq (clearStackProg UnpadK.kIn passSl)
      (.seq (.act (.load (fun _ => passInit) .done))
            (transferMapStackProg UnpadK.kOutRev UnpadK.kOut _root_.id passSl))))))))))
      -- `c = 0`
      (.seq (clearStackProg UnpadK.kR passSl)
      (.seq (clearStackProg UnpadK.kA passSl)
      (.seq (clearStackProg UnpadK.kIn passSl)
            (.act (.load (fun _ => passInit) .done)))))))))
  refine TM2Spec.of_stackProg (K := UnpadK) (Γ := fun _ => Bool) (σ := Passσ) (P := Unit)
    (pairBitEnc unaryEnc (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))))
    (listBitEnc _root_.id)
    (fun p => unpadMat p.1 p.2.1 (2 ^ p.2.2.1) p.2.2.2) .kIn .kOut passInit
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨popPairProg_noPush _ _ _ (by decide),
      ⟨trivial,
      ⟨⟨pow2UnaryProg_noPush _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
       ⟨clearStackProg_noPush _ _ _,
       ⟨subUnaryProg_noPush _ _ _ _ (by decide) (by decide),
       ⟨trivial,
       ⟨⟨trivial,
         ⟨copyKRecsRevProg_noPush _ _ _ _ _ _ (by decide) (by decide) (by decide),
         ⟨skipKRecsProg_noPush _ _ _ _ (by decide) (by decide), trivial⟩⟩⟩,
       ⟨clearStackProg_noPush _ _ _,
       ⟨clearStackProg_noPush _ _ _,
       ⟨clearStackProg_noPush _ _ _,
       ⟨trivial,
        transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       ⟨clearStackProg_noPush _ _ _,
       ⟨clearStackProg_noPush _ _ _,
       ⟨clearStackProg_noPush _ _ _,
        trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ =>
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨popPairProg_noPop _ _ _ (by decide),
      ⟨trivial,
      ⟨⟨pow2UnaryProg_noPop _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨subUnaryProg_noPop _ _ _ _ (by decide) (by decide) (by decide),
       ⟨trivial,
       ⟨⟨⟨by decide, trivial⟩,
         ⟨copyKRecsRevProg_noPop _ _ _ _ _ _ (by decide) (by decide) (by decide),
         ⟨skipKRecsProg_noPop _ _ _ _ (by decide) (by decide) (by decide), trivial⟩⟩⟩,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨trivial,
        transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
       ⟨clearStackProg_noPop _ _ (by decide) _,
        trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p =>
      let r := p.1; let c := p.2.1; let a := p.2.2.1; let L := (listBitEnc _root_.id p.2.2.2).length
      let R := 2 ^ a
      6 * L + c * (8 * r + 8 * R + 11) + 20 * R + 10 * r + 4 * c + 6 * a + 40)
    0
    (fun p =>
      let r := p.1; let c := p.2.1; let a := p.2.2.1; let L := (listBitEnc _root_.id p.2.2.2).length
      L + 2 * 2 ^ a + r + c + a)
    (fun p => ?_)
  rcases p with ⟨r, ⟨c, ⟨a, zs⟩⟩⟩
  set L := (listBitEnc _root_.id zs).length
  set R := 2 ^ a
  set S := L + 2 * R + r + c + a
  have hfilt : (Finset.univ.filter (fun k : UnpadK => k ≠ UnpadK.kIn ∧ k ≠ UnpadK.kOut)) =
      {.kR, .kC, .kA, .kDrop, .kTmp1, .kTmp2, .kOutRev} := by ext k; cases k <;> simp
  let mkUp : Passσ → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → List Bool → List Bool → List Bool → Store (fun _ : UnpadK => Bool) Passσ :=
    fun v sI sR sC sA sD sT1 sT2 sOR sO =>
      ⟨v, fun k => match k with
        | .kIn => sI | .kR => sR | .kC => sC | .kA => sA | .kDrop => sD
        | .kTmp1 => sT1 | .kTmp2 => sT2 | .kOutRev => sOR | .kOut => sO⟩
  have hws : ∀ v sI sR sC sA sD sT1 sT2 sOR sO,
      storeWorkSpace UnpadK.kIn UnpadK.kOut (mkUp v sI sR sC sA sD sT1 sT2 sOR sO) =
        sR.length + sC.length + sA.length + sD.length + sT1.length + sT2.length + sOR.length := by
    intro v sI sR sC sA sD sT1 sT2 sOR sO; unfold storeWorkSpace
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [mkUp]; omega
  set encAzs := pairBitEnc unaryEnc (listBitEnc _root_.id) (a, zs)
  set encCazs := pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id)) (c, (a, zs))
  set encIn := pairBitEnc unaryEnc (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))) (r, (c, (a, zs)))
  let s0 := mkUp passInit encIn [] [] [] [] [] [] [] []
  let s1 := mkUp passInit encCazs (unaryEnc r) [] [] [] [] [] [] []
  let s2 := mkUp passInit encAzs (unaryEnc r) (unaryEnc c) [] [] [] [] [] []
  let s3 := mkUp passInit (listBitEnc _root_.id zs) (unaryEnc r) (unaryEnc c) (unaryEnc a) [] [] [] [] []
  let s4 := mkUp (none, false, (unaryEnc c).head?.isSome, false, false)
    (listBitEnc _root_.id zs) (unaryEnc r) (unaryEnc c) (unaryEnc a) [] [] [] [] []
  have hs0 : initStore UnpadK.kIn passInit (encIn.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp
  have r1 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (popPairProg UnpadK.kIn UnpadK.kR)
      s0 (2 * r + 4) 0 S s1 := by
    have hr := popPairProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
      UnpadK.kIn UnpadK.kR (by decide) s0 (unaryEnc r) encCazs rfl
    have hws0 : storeWorkSpace UnpadK.kIn UnpadK.kOut s0 = 0 := by rw [hws]; rfl
    have hcond : ¬ ((UnpadK.kIn ≠ UnpadK.kIn ∧ UnpadK.kIn ≠ UnpadK.kOut) ∨ UnpadK.kR = UnpadK.kIn ∨ UnpadK.kR = UnpadK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws0, zero_add, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkUp, Function.update, unaryEnc_reverse]
  have r2 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (popPairProg UnpadK.kIn UnpadK.kC)
      s1 (2 * c + 4) 0 S s2 := by
    have hr := popPairProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
      UnpadK.kIn UnpadK.kC (by decide) s1 (unaryEnc c) encAzs rfl
    have hws1 : storeWorkSpace UnpadK.kIn UnpadK.kOut s1 = r := by rw [hws]; simp [unaryEnc_length]
    have hcond : ¬ ((UnpadK.kIn ≠ UnpadK.kIn ∧ UnpadK.kIn ≠ UnpadK.kOut) ∨ UnpadK.kC = UnpadK.kIn ∨ UnpadK.kC = UnpadK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws1, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkUp, Function.update, unaryEnc_reverse]
  have r3 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (popPairProg UnpadK.kIn UnpadK.kA)
      s2 (2 * a + 4) 0 S s3 := by
    have hr := popPairProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
      UnpadK.kIn UnpadK.kA (by decide) s2 (unaryEnc a) (listBitEnc _root_.id zs) rfl
    have hws2 : storeWorkSpace UnpadK.kIn UnpadK.kOut s2 = r + c := by rw [hws]; simp [unaryEnc_length]
    have hcond : ¬ ((UnpadK.kIn ≠ UnpadK.kIn ∧ UnpadK.kIn ≠ UnpadK.kOut) ∨ UnpadK.kA = UnpadK.kIn ∨ UnpadK.kA = UnpadK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws2, unaryEnc_length] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkUp, Function.update, unaryEnc_reverse]
  have hws3 : storeWorkSpace UnpadK.kIn UnpadK.kOut s3 = r + c + a := by rw [hws]; simp [unaryEnc_length]
  have r4 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
      (.act (.peek UnpadK.kC (fun _ o => (none, false, o.isSome, false, false)) .done)) s3 1 0 S s4 := by
    have hstep : (Action.peek UnpadK.kC (fun _ o => (none, false, o.isSome, false, false)) .done).run s3 = s4 := by
      simp [Action.run, s3, s4, mkUp]
    rw [← hstep]; exact RunsWithin.act_le _ s3 (by rw [hws3]; dsimp [S]; omega)
      (by rw [hstep]; have : storeWorkSpace UnpadK.kIn UnpadK.kOut s4 = r + c + a := hws3; dsimp [S]; omega)
  cases c with
  | zero =>
    let f1 := mkUp passInit (listBitEnc _root_.id zs) [] [] (unaryEnc a) [] [] [] [] []
    let f2 := mkUp passInit (listBitEnc _root_.id zs) [] [] [] [] [] [] [] []
    let f3 := mkUp passInit [] [] [] [] [] [] [] [] []
    have c1 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kR passSl) s4 (2 * r + 2) 0 S f1 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kR passSl s4
      have hws4 : storeWorkSpace UnpadK.kIn UnpadK.kOut s4 = r + 0 + a := hws3
      have hlen : (s4.stk UnpadK.kR).length = r := by simp [s4, mkUp, unaryEnc_length]
      rw [hws4, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s4, mkUp, unaryEnc, Function.update]
    have c2 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kA passSl) f1 (2 * a + 2) 0 S f2 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kA passSl f1
      have hwsf1 : storeWorkSpace UnpadK.kIn UnpadK.kOut f1 = a := by rw [hws]; simp [unaryEnc_length]
      have hlen : (f1.stk UnpadK.kA).length = a := by simp [f1, mkUp, unaryEnc_length]
      rw [hwsf1, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [f1, mkUp, Function.update]
    have c3 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kIn passSl) f2 (2 * L + 2) 0 S f3 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kIn passSl f2
      have hwsf2 : storeWorkSpace UnpadK.kIn UnpadK.kOut f2 = 0 := by rw [hws]; rfl
      have hlen : (f2.stk UnpadK.kIn).length = L := rfl
      rw [hwsf2, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (Nat.zero_le _)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [f2, mkUp, Function.update]
    have c4 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (.act (.load (fun _ => passInit) .done)) f3 1 0 S f3 :=
      RunsWithin.act_le _ f3 (by rw [hws]; simp) (by change storeWorkSpace UnpadK.kIn UnpadK.kOut f3 ≤ S; rw [hws]; simp)
    have hf3 : f3 = haltStore UnpadK.kOut passInit ((listBitEnc _root_.id (unpadMat r 0 R zs)).map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [unpadMat, unpadRows, listBitEnc_id_nil]
    rw [hs0, ← hf3]
    have hRdef : 2 ^ a = R := rfl
    refine (r1.seq (r2.seq (r3.seq (r4.seq (RunsWithin.cond_false (f := fun v => v.2.2.1) (by simp [s4, mkUp, unaryEnc]) (c1.seq (c2.seq (c3.seq c4)))))))).mono ?_ ?_ ?_
    · dsimp only; rw [hRdef]; omega
    · simp
    · simp
  | succ c' =>
    set c := c' + 1
    let t1 := mkUp passInit (listBitEnc _root_.id zs) (unaryEnc r) (unaryEnc c) (unaryEnc a) (unaryEnc R) [] [] [] []
    let t2 := mkUp passInit (listBitEnc _root_.id zs) (unaryEnc r) (unaryEnc c) [] (unaryEnc R) [] [] [] []
    let t3 := mkUp passInit (listBitEnc _root_.id zs) (unaryEnc r) (unaryEnc c) [] (unaryEnc (R - r)) [] [] [] []
    let t3p := mkUp (none, false, false, false, true) (listBitEnc _root_.id zs) (unaryEnc r) (unaryEnc c) [] (unaryEnc (R - r)) [] [] [] []
    have u1 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
        (pow2UnaryProg UnpadK.kA UnpadK.kTmp1 UnpadK.kDrop UnpadK.kTmp2) s4 (16 * R + 6) 0 S t1 := by
      have hr := pow2UnaryProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
        UnpadK.kA UnpadK.kTmp1 UnpadK.kDrop UnpadK.kTmp2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s4 a rfl rfl rfl rfl
      have hws4 : storeWorkSpace UnpadK.kIn UnpadK.kOut s4 = r + c + a := hws3
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws4]; dsimp [S, R]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s4, mkUp, Function.update, R, c]
    have u2 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kA passSl) t1 (2 * a + 2) 0 S t2 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kA passSl t1
      have hwst1 : storeWorkSpace UnpadK.kIn UnpadK.kOut t1 = r + c + a + R := by rw [hws]; simp [unaryEnc_length]
      have hlen : (t1.stk UnpadK.kA).length = a := by simp [t1, mkUp, unaryEnc_length]
      rw [hwst1, hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t1, mkUp, Function.update]
    have u3 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
        (subUnaryProg UnpadK.kDrop UnpadK.kR UnpadK.kTmp1) t2 (4 * r + 4) 0 S t3 := by
      have hr := subUnaryProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
        UnpadK.kDrop UnpadK.kR UnpadK.kTmp1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t2 R r rfl rfl rfl
      have hwst2 : storeWorkSpace UnpadK.kIn UnpadK.kOut t2 = r + c + R := by rw [hws]; simp [unaryEnc_length]
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hwst2]; dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t2, mkUp, Function.update]
    have hwst3 : storeWorkSpace UnpadK.kIn UnpadK.kOut t3 ≤ S := by rw [hws]; simp [unaryEnc_length, S]; omega
    have u4a : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
        (.act (.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done)) t3 1 0 S t3p := by
      have hstep : (Action.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done).run t3 = t3p := by
        simp [Action.run, t3, t3p, mkUp, c, unaryEnc, List.replicate_succ]
      rw [← hstep]; exact RunsWithin.act_le _ t3 hwst3 (by rw [hstep]; exact hwst3)
    have hunpad_loop : ∀ (rem : ℕ) (cur : List (List Bool)) (acc : List Bool),
        rem ≤ c → (listBitEnc _root_.id cur).length + acc.length ≤ L →
        RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.2.2)
            (.seq (.act (.pop UnpadK.kC (fun v _ => v) .done))
            (.seq (copyKRecsRevProg UnpadK.kR UnpadK.kTmp1 UnpadK.kIn UnpadK.kOutRev false)
            (.seq (skipKRecsProg UnpadK.kDrop UnpadK.kTmp1 UnpadK.kIn)
                  (.act (.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done))))))
          (mkUp (none, false, false, false, (unaryEnc rem).head?.isSome)
            (listBitEnc _root_.id cur) (unaryEnc r) (unaryEnc rem) [] (unaryEnc (R - r)) [] [] acc [])
          ((listBitEnc _root_.id cur).length + rem * (8 * r + 8 * R + 11) + 1) 0 S
          (mkUp (none, false, false, false, false)
            (listBitEnc _root_.id (cur.drop (rem * (r + (R - r))))) (unaryEnc r) [] [] (unaryEnc (R - r)) [] []
            ((listBitEnc _root_.id (unpadRows (R - r) r rem cur)).reverse ++ acc) []) := by
      intro rem
      induction rem with
      | zero =>
        intro cur acc hrem hlen
        have hws0 : storeWorkSpace UnpadK.kIn UnpadK.kOut
            (mkUp (none, false, false, false, false) (listBitEnc _root_.id cur) (unaryEnc r) [] []
              (unaryEnc (R - r)) [] [] acc []) ≤ S := by
          rw [hws]; simp [unaryEnc_length, S]; omega
        simpa [unpadRows, unaryEnc, listBitEnc_id_nil] using
          (RunsWithin.loop_false (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
            (f := fun v => v.2.2.2.2) rfl).mono (by omega) le_rfl hws0
      | succ rem ih =>
        intro cur acc hrem hlen
        set tRow := cur.take r
        set cur1 := cur.drop r
        set dRow := cur1.take (R - r)
        set cur2 := cur1.drop (R - r)
        have hlen1 : (listBitEnc _root_.id tRow).length + (listBitEnc _root_.id cur1).length = (listBitEnc _root_.id cur).length :=
          listBitEnc_id_take_le r cur
        have hlen2 : (listBitEnc _root_.id dRow).length + (listBitEnc _root_.id cur2).length = (listBitEnc _root_.id cur1).length :=
          listBitEnc_id_take_le (R - r) cur1
        have hcur2_eq : cur2 = cur.drop (r + (R - r)) := by dsimp [cur2, cur1]; rw [List.drop_drop]
        let st0 := mkUp (none, false, false, false, true) (listBitEnc _root_.id cur) (unaryEnc r) (unaryEnc (rem + 1)) [] (unaryEnc (R - r)) [] [] acc []
        let st1 := mkUp (none, false, false, false, true) (listBitEnc _root_.id cur) (unaryEnc r) (unaryEnc rem) [] (unaryEnc (R - r)) [] [] acc []
        let st2 := mkUp (none, false, false, false, true) (listBitEnc _root_.id cur1) (unaryEnc r) (unaryEnc rem) [] (unaryEnc (R - r)) [] []
          ((listBitEnc _root_.id tRow).reverse ++ acc) []
        let st3 := mkUp (none, false, false, false, true) (listBitEnc _root_.id cur2) (unaryEnc r) (unaryEnc rem) [] (unaryEnc (R - r)) [] []
          ((listBitEnc _root_.id tRow).reverse ++ acc) []
        let st4 := mkUp (none, false, false, false, (unaryEnc rem).head?.isSome) (listBitEnc _root_.id cur2) (unaryEnc r) (unaryEnc rem) [] (unaryEnc (R - r)) [] []
          ((listBitEnc _root_.id tRow).reverse ++ acc) []
        have hws0 : storeWorkSpace UnpadK.kIn UnpadK.kOut st0 = r + (rem + 1) + (R - r) + acc.length := by rw [hws]; simp [unaryEnc_length]
        have hws1 : storeWorkSpace UnpadK.kIn UnpadK.kOut st1 = r + rem + (R - r) + acc.length := by rw [hws]; simp [unaryEnc_length]
        have hws2 : storeWorkSpace UnpadK.kIn UnpadK.kOut st2 = r + rem + (R - r) + ((listBitEnc _root_.id tRow).length + acc.length) := by rw [hws]; simp [unaryEnc_length]
        have p1 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (.act (.pop UnpadK.kC (fun v _ => v) .done)) st0 1 0 S st1 := by
          have hstep : (Action.pop UnpadK.kC (fun v _ => v) .done).run st0 = st1 := by
            simp only [Action.run, st0, st1, mkUp, unaryEnc, List.replicate_succ, List.tail_cons]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [Function.update]
          rw [← hstep]; exact RunsWithin.act_le _ st0 (by rw [hws0]; dsimp [S]; omega) (by rw [hstep, hws1]; dsimp [S]; omega)
        have p2 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
            (copyKRecsRevProg UnpadK.kR UnpadK.kTmp1 UnpadK.kIn UnpadK.kOutRev false)
            st1 ((listBitEnc _root_.id tRow).length + 8 * r + 4) 0 S st2 := by
          have hr := copyKRecsRevProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
            UnpadK.kR UnpadK.kTmp1 UnpadK.kOutRev false (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st1 r cur rfl rfl rfl
          simp only [Bool.false_eq_true, ↓reduceIte] at hr
          have ht : (listBitEnc _root_.id (cur.take r)).length = (listBitEnc _root_.id tRow).length := rfl
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [ht, hws1]; dsimp only [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st1, mkUp, Function.update, tRow, cur1]
        have p3 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
            (skipKRecsProg UnpadK.kDrop UnpadK.kTmp1 UnpadK.kIn)
            st2 ((listBitEnc _root_.id dRow).length + 8 * (R - r) + 4) 0 S st3 := by
          have hr := skipKRecsProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
            UnpadK.kDrop UnpadK.kTmp1 (by decide) (by decide) (by decide) (by decide) (by decide)
            st2 (R - r) cur1 rfl rfl rfl
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by rw [hws2]; dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st2, mkUp, Function.update, cur2]
        have p4 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
            (.act (.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done)) st3 1 0 S st4 := by
          have hstep : (Action.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done).run st3 = st4 := by
            simp [Action.run, st3, st4, mkUp]
          have hws3' : storeWorkSpace UnpadK.kIn UnpadK.kOut st3 = storeWorkSpace UnpadK.kIn UnpadK.kOut st2 := rfl
          rw [← hstep]; exact RunsWithin.act_le _ st3 (by rw [hws3', hws2]; dsimp [S]; omega)
            (by rw [hstep]; have : storeWorkSpace UnpadK.kIn UnpadK.kOut st4 = storeWorkSpace UnpadK.kIn UnpadK.kOut st2 := rfl; rw [this, hws2]; dsimp [S]; omega)
        have rRest := ih cur2 ((listBitEnc _root_.id tRow).reverse ++ acc) (by omega)
          (by simp only [List.length_append, List.length_reverse]; omega)
        have rAll := RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl (p1.seq (p2.seq (p3.seq p4))) rRest
        have hdrop_eq : cur2.drop (rem * (r + (R - r))) = cur.drop ((rem + 1) * (r + (R - r))) := by
          rw [hcur2_eq, List.drop_drop]; congr 1; ring
        have hrev_eq : (listBitEnc _root_.id (unpadRows (R - r) r rem cur2)).reverse ++ ((listBitEnc _root_.id tRow).reverse ++ acc) =
            (listBitEnc _root_.id (unpadRows (R - r) r (rem + 1) cur)).reverse ++ acc := by
          rw [unpadRows, ← hcur2_eq, listBitEnc_id_append, List.reverse_append, List.append_assoc]
        have htime : 1 + ((listBitEnc _root_.id tRow).length + 8 * r + 4 + ((listBitEnc _root_.id dRow).length + 8 * (R - r) + 4 + 1)) +
            ((listBitEnc _root_.id cur2).length + rem * (8 * r + 8 * R + 11) + 1) + 1 ≤
            (listBitEnc _root_.id cur).length + (rem + 1) * (8 * r + 8 * R + 11) + 1 := by
          have : (rem + 1) * (8 * r + 8 * R + 11) = rem * (8 * r + 8 * R + 11) + 8 * r + 8 * R + 11 := by ring
          omega
        rw [hdrop_eq, hrev_eq] at rAll
        simpa [st0, unaryEnc, List.replicate_succ] using rAll.mono htime (by simp) (by simp)
    set outList := listBitEnc _root_.id (unpadMat r c R zs)
    have hout_len : outList.length ≤ L := listBitEnc_id_unpadRows_le (R - r) r c zs
    let t4 := mkUp passInit (listBitEnc _root_.id (zs.drop (c * (r + (R - r)))))
      (unaryEnc r) [] [] (unaryEnc (R - r)) [] [] outList.reverse []
    let t5 := mkUp passInit (listBitEnc _root_.id (zs.drop (c * (r + (R - r)))))
      [] [] [] (unaryEnc (R - r)) [] [] outList.reverse []
    let t6 := mkUp passInit (listBitEnc _root_.id (zs.drop (c * (r + (R - r)))))
      [] [] [] [] [] [] outList.reverse []
    let t7 := mkUp passInit [] [] [] [] [] [] [] outList.reverse []
    let t8 := mkUp passInit [] [] [] [] [] [] [] [] outList
    have u4b : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
        (.loop (fun v => v.2.2.2.2)
          (.seq (.act (.pop UnpadK.kC (fun v _ => v) .done))
          (.seq (copyKRecsRevProg UnpadK.kR UnpadK.kTmp1 UnpadK.kIn UnpadK.kOutRev false)
          (.seq (skipKRecsProg UnpadK.kDrop UnpadK.kTmp1 UnpadK.kIn)
                (.act (.peek UnpadK.kC (fun _ o => (none, false, false, false, o.isSome)) .done))))))
        t3p (L + c * (8 * r + 8 * R + 11) + 1) 0 S t4 := by
      have hr := hunpad_loop c zs [] le_rfl (by simp [L])
      simpa [t3p, t4, c, unaryEnc, List.replicate_succ, outList, unpadMat, passInit] using hr
    have u5 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kR passSl) t4 (2 * r + 2) 0 S t5 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kR passSl t4
      have hwst4 : storeWorkSpace UnpadK.kIn UnpadK.kOut t4 ≤ S := by rw [hws]; simp [unaryEnc_length, S]; omega
      have hlen : (t4.stk UnpadK.kR).length = r := by simp [t4, mkUp, unaryEnc_length]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwst4) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t4, mkUp, Function.update]
    have u6 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kDrop passSl) t5 (2 * (R - r) + 2) 0 S t6 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kDrop passSl t5
      have hwst5 : storeWorkSpace UnpadK.kIn UnpadK.kOut t5 ≤ S := by rw [hws]; simp [unaryEnc_length, S]; omega
      have hlen : (t5.stk UnpadK.kDrop).length = R - r := by simp [t5, mkUp, unaryEnc_length]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hwst5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t5, mkUp, Function.update]
    have u7 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (clearStackProg UnpadK.kIn passSl) t6 (2 * L + 2) 0 S t7 := by
      have hr := clearStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog) UnpadK.kIn passSl t6
      have hwst6 : storeWorkSpace UnpadK.kIn UnpadK.kOut t6 ≤ S := by rw [hws]; simp [S]; omega
      have hlen : (t6.stk UnpadK.kIn).length ≤ L := by
        have := listBitEnc_id_take_le (c * (r + (R - r))) zs; dsimp [t6, mkUp, L]; omega
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl hwst6) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t6, mkUp, Function.update]
    have u8 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog) (.act (.load (fun _ => passInit) .done)) t7 1 0 S t7 :=
      RunsWithin.act_le _ t7 (by rw [hws]; simp [S]; omega)
        (by change storeWorkSpace UnpadK.kIn UnpadK.kOut t7 ≤ S; rw [hws]; simp [S]; omega)
    have u9 : RunsWithin UnpadK.kIn UnpadK.kOut (fun _ => prog)
        (transferMapStackProg UnpadK.kOutRev UnpadK.kOut _root_.id passSl) t7 (2 * L + 2) 0 S t8 := by
      have hr := transferMapStackProg_spec (k₀ := UnpadK.kIn) (k₁ := UnpadK.kOut) (body := fun _ => prog)
        UnpadK.kOutRev UnpadK.kOut (by decide) _root_.id passSl t7
      have hwst7 : storeWorkSpace UnpadK.kIn UnpadK.kOut t7 = outList.length := by rw [hws]; simp
      have hlen : (t7.stk UnpadK.kOutRev).length = outList.length := by simp [t7, mkUp]
      simp only [or_true, ↓reduceIte, add_zero, hwst7, hlen] at hr
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl (by dsimp [S]; omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [t7, mkUp, Function.update]
    have ht8 : t8 = haltStore UnpadK.kOut passInit (outList.map (Equiv.refl Bool)) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp
    rw [hs0, ← ht8]
    have hRdef : 2 ^ a = R := rfl
    refine (r1.seq (r2.seq (r3.seq (r4.seq (RunsWithin.cond_true (f := fun v => v.2.2.1) (by simp [s4, mkUp, unaryEnc, List.replicate_succ])
      (u1.seq (u2.seq (u3.seq (u4a.seq (u4b.seq (u5.seq (u6.seq (u7.seq (u8.seq u9)))))))))))))).mono ?_ ?_ ?_
    · dsimp only; rw [hRdef]; omega
    · simp
    · simp

/-! ### Machine 7: Full General `r × c` Floyd Matrix Transposition (`tmFloydTranspose`) -/

private noncomputable def tmFloydMid :
    TM2Spec floydMidEnc
      (pairBitEnc (pairBitEnc unaryEnc (pairBitEnc unaryEnc unaryEnc)) (listBitEnc _root_.id))
      (fun p => (p.1, pow2Transpose p.2.1 p.2.2.1 p.2.2.2)) :=
  TM2Spec.pair
    (TM2Spec.fst (pairBitEnc unaryEnc (pairBitEnc unaryEnc unaryEnc))
      (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))))
    (TM2Spec.comp
      (TM2Spec.snd (pairBitEnc unaryEnc (pairBitEnc unaryEnc unaryEnc))
        (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))))
      tmPow2TransposeUnary)

private noncomputable def tmFloydTransposeRaw :=
  TM2Spec.comp
    (TM2Spec.comp
      (tmReassoc encodingNatBool.encode encodingNatBool.encode (listBitEnc _root_.id))
      tmFloydPad)
    (TM2Spec.comp
      (TM2Spec.comp tmFloydMid (tmFlattenMeta unaryEnc unaryEnc unaryEnc (listBitEnc _root_.id)))
      tmFloydUnpadCore)

/-- **Main Primitive (`tmFloydTranspose`):**
A verified deterministic `Turing.FinTM2` machine transposing ANY `r × c` row-major matrix of
bit-string records (`List (List Bool)`) into `matTranspose r c xs` in
`O((L + r * c + 1) * (min (Nat.log 2 r) (Nat.log 2 c) + 2))` time and
`O(L + r * c + 1)` total space! -/
noncomputable def tmFloydTranspose :
    TM2Spec
      (pairBitEnc (pairBitEnc encodingNatBool.encode encodingNatBool.encode) (listBitEnc _root_.id))
      (listBitEnc _root_.id)
      (fun p : (ℕ × ℕ) × List (List Bool) => matTranspose p.1.1 p.1.2 p.2) :=
  tmFloydTransposeRaw.weaken (fun p => floydPipeline_eq_matTranspose p)
    tmFloydTransposeRaw.timeOf tmFloydTransposeRaw.spaceOf
    (fun _ => le_rfl) (fun _ => le_rfl)

end TM2Machines

/-! ## Section 4: Explicit Time & Working-Space Complexity Bounds -/

section Bounds

private lemma comp_timeOf {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) :
    (M₁.comp M₂).timeOf a =
      2 * M₁.timeOf a + 2 * M₂.timeOf (f a) +
      4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 16 + 2 := rfl

private lemma comp_spaceOf {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) :
    (M₁.comp M₂).spaceOf a =
      max (M₁.spaceOf a)
        (max (M₂.spaceOf (f a)) (max (ea a).length (max (eb (f a)).length (ec (g (f a))).length))) +
        0 + 1 + (ea a).length + (ec (g (f a))).length := rfl

private lemma pair_timeOf {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) :
    (M₁.pair M₂).timeOf a =
      2 * M₁.timeOf a + 2 * M₂.timeOf a +
      6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 20 + 2 := rfl

private lemma pair_spaceOf {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) :
    (M₁.pair M₂).spaceOf a =
      max (M₂.spaceOf a + (ea a).length)
        (max (M₁.spaceOf a) (max (2 * (ea a).length) (max (eb (f a)).length (ec (g a)).length + (ea a).length))) +
        0 + 1 + (ea a).length + (pairBitEnc eb ec (f a, g a)).length := rfl

private lemma comp_spaceOf_le {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) :
    (M₁.comp M₂).spaceOf a ≤
      M₁.spaceOf a + M₂.spaceOf (f a) +
      2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 := by
  rw [comp_spaceOf]; omega

private lemma pair_spaceOf_le {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) :
    (M₁.pair M₂).spaceOf a ≤
      M₁.spaceOf a + M₂.spaceOf a +
      5 * (ea a).length + (eb (f a)).length + (ec (g a)).length +
      (pairBitEnc eb ec (f a, g a)).length + 1 := by
  rw [pair_spaceOf]; omega

private lemma fst_timeOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.fst ea eb).timeOf p = 4 * (ea p.1).length + 2 * (eb p.2).length + 8 + 2 := rfl

private lemma fst_spaceOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.fst ea eb).spaceOf p =
      (ea p.1).length + 0 + 1 + (pairBitEnc ea eb p).length + (ea p.1).length := rfl

private lemma snd_timeOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.snd ea eb).timeOf p = 2 * (ea p.1).length + 4 * (eb p.2).length + 8 + 2 := rfl

private lemma snd_spaceOf {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : α × β) :
    (TM2Spec.snd ea eb).spaceOf p =
      (eb p.2).length + 0 + 1 + (pairBitEnc ea eb p).length + (eb p.2).length := rfl

private lemma tmBinToUnary_timeOf (n : ℕ) :
    tmBinToUnary.timeOf n = 26 * n + 16 + 2 := rfl

private lemma tmBinToUnary_spaceOf (n : ℕ) :
    tmBinToUnary.spaceOf n = 4 * n + 0 + 1 + (encodingNatBool.encode n).length + (unaryEnc n).length := rfl

private lemma tmFloydPad_timeOf (p : ℕ × (ℕ × List (List Bool))) :
    tmFloydPad.timeOf p =
      (let r := p.1; let c := p.2.1; let L := (listBitEnc _root_.id p.2.2).length
       if r = 0 ∨ c = 0 then
         4 * (encodingNatBool.encode r).length + 4 * (encodingNatBool.encode c).length + 2 * L + 20
       else
         let R := 2 ^ Nat.clog 2 r; let C := 2 ^ Nat.clog 2 c
         6 * L + 24 * (R * C) + 90 * R + 60 * C + 160) + 2 := rfl

private lemma tmFloydPad_spaceOf (p : ℕ × (ℕ × List (List Bool))) :
    tmFloydPad.spaceOf p =
      (let r := p.1; let c := p.2.1; let L := (listBitEnc _root_.id p.2.2).length
       if r = 0 ∨ c = 0 then
         (encodingNatBool.encode r).length + (encodingNatBool.encode c).length
       else
         let R := 2 ^ Nat.clog 2 r; let C := 2 ^ Nat.clog 2 c
         L + 2 * (R * C) + 12 * R + 12 * C + 20) +
      0 + 1 +
      (pairBitEnc encodingNatBool.encode (pairBitEnc encodingNatBool.encode (listBitEnc _root_.id)) p).length +
      (floydMidEnc (floydPadOut p)).length := rfl

private lemma tmFloydUnpadCore_timeOf (p : ℕ × (ℕ × (ℕ × List (List Bool)))) :
    tmFloydUnpadCore.timeOf p =
      (let r := p.1; let c := p.2.1; let a := p.2.2.1; let L := (listBitEnc _root_.id p.2.2.2).length
       let R := 2 ^ a
       6 * L + c * (8 * r + 8 * R + 11) + 20 * R + 10 * r + 4 * c + 6 * a + 40) + 2 := rfl

private lemma tmFloydUnpadCore_spaceOf (p : ℕ × (ℕ × (ℕ × List (List Bool)))) :
    tmFloydUnpadCore.spaceOf p =
      (let r := p.1; let c := p.2.1; let a := p.2.2.1; let L := (listBitEnc _root_.id p.2.2.2).length
       L + 2 * 2 ^ a + r + c + a) +
      0 + 1 +
      (pairBitEnc unaryEnc (pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))) p).length +
      (listBitEnc _root_.id (unpadMat p.1 p.2.1 (2 ^ p.2.2.1) p.2.2.2)).length := rfl

/-- `tmUnshuffle` runs in `O(L)` time. -/
theorem tmUnshuffle_timeOf_le (xs : List (List Bool)) :
    tmUnshuffle.timeOf xs ≤ 12 * (listBitEnc _root_.id xs).length + 23 := by
  simp [tmUnshuffle, TM2Spec.of_stackProg]

/-- `tmUnshuffle` uses `O(L)` total space. -/
theorem tmUnshuffle_spaceOf_le (xs : List (List Bool)) :
    tmUnshuffle.spaceOf xs ≤ 3 * (listBitEnc _root_.id xs).length + 1 := by
  simp [tmUnshuffle, TM2Spec.of_stackProg, listBitEnc_id_unshuffle_length]
  omega

/-- `tmShuffle` runs in `O(L)` time. -/
theorem tmShuffle_timeOf_le (xs : List (List Bool)) :
    tmShuffle.timeOf xs ≤ 18 * (listBitEnc _root_.id xs).length + 40 := by
  simp [tmShuffle, TM2Spec.of_stackProg]

/-- `tmShuffle` uses `O(L)` total space. -/
theorem tmShuffle_spaceOf_le (xs : List (List Bool)) :
    tmShuffle.spaceOf xs ≤ 4 * (listBitEnc _root_.id xs).length + 1 := by
  simp [tmShuffle, TM2Spec.of_stackProg, listBitEnc_id_shuffle_length]
  omega

/-- `tmPow2TransposeUnary` runs in `O((L + 1) * (min a b + 1) + a + b)` time. -/
theorem tmPow2TransposeUnary_timeOf_le (a b : ℕ) (xs : List (List Bool)) :
    tmPow2TransposeUnary.timeOf (a, (b, xs)) ≤
      (10 * (listBitEnc _root_.id xs).length + 34) * min a b +
      8 * (listBitEnc _root_.id xs).length + 6 * a + 6 * b + 34 := by
  simp [tmPow2TransposeUnary, TM2Spec.of_stackProg]

/-- `tmPow2TransposeUnary` uses `O(L + a + b)` total space. -/
theorem tmPow2TransposeUnary_spaceOf_le (a b : ℕ) (xs : List (List Bool)) :
    tmPow2TransposeUnary.spaceOf (a, (b, xs)) ≤
      4 * (listBitEnc _root_.id xs).length + 3 * a + 3 * b + 5 := by
  simp [tmPow2TransposeUnary, TM2Spec.of_stackProg, pairBitEnc_length, unaryEnc_length,
    listBitEnc_id_pow2Transpose_length]
  omega

/-- `tmPow2Transpose` (binary-encoded exponents `a, b`) runs in `O((L + 1) * (min a b + 1) + a + b)` time. -/
theorem tmPow2Transpose_timeOf_le (a b : ℕ) (xs : List (List Bool)) :
    tmPow2Transpose.timeOf ((a, b), xs) ≤
      500 * ((listBitEnc _root_.id xs).length + 1) * (min a b + 1) + 2500 * (a + b) + 5000 := by
  set L := (listBitEnc _root_.id xs).length
  have ha : (encodingNatBool.encode a).length ≤ a := encodeNat_length_le a
  have hb : (encodingNatBool.encode b).length ≤ b := encodeNat_length_le b
  have hL : (listBitEnc _root_.id xs).length = L := rfl
  have hpow : tmPow2TransposeUnary.timeOf (a, (b, xs)) ≤
      (10 * L + 34) * min a b + 8 * L + 6 * a + 6 * b + 34 := tmPow2TransposeUnary_timeOf_le a b xs
  have hmul : (10 * L + 34) * min a b ≤ 34 * ((L + 1) * (min a b + 1)) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
  have hL_le : L ≤ (L + 1) * (min a b + 1) := by
    have : 1 ≤ min a b + 1 := by omega
    calc L ≤ L + 1 := Nat.le_succ L
      _ = (L + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (L + 1) * (min a b + 1) := Nat.mul_le_mul_left _ this
  dsimp only [tmPow2Transpose]
  simp only [comp_timeOf, pair_timeOf, fst_timeOf, snd_timeOf, tmBinToUnary_timeOf,
    pairBitEnc_length, unaryEnc_length, listBitEnc_id_pow2Transpose_length, id_eq, hL]
  rw [Nat.mul_assoc 500]
  omega

/-- `tmPow2Transpose` (binary-encoded exponents `a, b`) uses `O(L + a + b + 1)` total space. -/
theorem tmPow2Transpose_spaceOf_le (a b : ℕ) (xs : List (List Bool)) :
    tmPow2Transpose.spaceOf ((a, b), xs) ≤
      200 * (listBitEnc _root_.id xs).length + 400 * (a + b) + 400 := by
  set L := (listBitEnc _root_.id xs).length
  have ha : (encodingNatBool.encode a).length ≤ a := encodeNat_length_le a
  have hb : (encodingNatBool.encode b).length ≤ b := encodeNat_length_le b
  have hL : (listBitEnc _root_.id xs).length = L := rfl
  have hpow : tmPow2TransposeUnary.spaceOf (a, (b, xs)) ≤ 4 * L + 3 * a + 3 * b + 5 :=
    tmPow2TransposeUnary_spaceOf_le a b xs
  let eNat := encodingNatBool.encode
  let ePair := pairBitEnc eNat eNat
  let eList := listBitEnc _root_.id
  let mA1 := TM2Spec.comp (TM2Spec.fst ePair eList) (TM2Spec.fst eNat eNat)
  let mA2 := TM2Spec.comp mA1 tmBinToUnary
  let mB1 := TM2Spec.comp (TM2Spec.fst ePair eList) (TM2Spec.snd eNat eNat)
  let mB2 := TM2Spec.comp mB1 tmBinToUnary
  let mP2 := TM2Spec.pair mB2 (TM2Spec.snd ePair eList)
  let mP1 := TM2Spec.pair mA2 mP2
  have hA1 : mA1.spaceOf ((a, b), xs) ≤ _ := comp_spaceOf_le (TM2Spec.fst ePair eList) (TM2Spec.fst eNat eNat) ((a, b), xs)
  have hA2 : mA2.spaceOf ((a, b), xs) ≤ _ := comp_spaceOf_le mA1 tmBinToUnary ((a, b), xs)
  have hB1 : mB1.spaceOf ((a, b), xs) ≤ _ := comp_spaceOf_le (TM2Spec.fst ePair eList) (TM2Spec.snd eNat eNat) ((a, b), xs)
  have hB2 : mB2.spaceOf ((a, b), xs) ≤ _ := comp_spaceOf_le mB1 tmBinToUnary ((a, b), xs)
  have hP2 : mP2.spaceOf ((a, b), xs) ≤ _ := pair_spaceOf_le mB2 (TM2Spec.snd ePair eList) ((a, b), xs)
  have hP1 : mP1.spaceOf ((a, b), xs) ≤ _ := pair_spaceOf_le mA2 mP2 ((a, b), xs)
  have hAll := comp_spaceOf_le mP1 tmPow2TransposeUnary ((a, b), xs)
  simp only [fst_spaceOf, snd_spaceOf, tmBinToUnary_spaceOf, ePair, eList, eNat,
    pairBitEnc_length, unaryEnc_length, listBitEnc_id_pow2Transpose_length, id_eq, hL] at hA1 hA2 hB1 hB2 hP2 hP1 hAll
  exact le_trans hAll (by omega)

private lemma tmReassoc_timeOf_le {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (p : (α × β) × γ) :
    (tmReassoc ea eb ec).timeOf p ≤
      400 * (ea p.1.1).length + 300 * (eb p.1.2).length + 100 * (ec p.2).length + 900 := by
  dsimp only [tmReassoc]
  simp only [pair_timeOf, comp_timeOf, fst_timeOf, snd_timeOf, pairBitEnc_length]
  omega

private lemma tmReassoc_spaceOf_le {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (p : (α × β) × γ) :
    (tmReassoc ea eb ec).spaceOf p ≤
      120 * (ea p.1.1).length + 100 * (eb p.1.2).length + 50 * (ec p.2).length + 200 := by
  let m1 := TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.fst ea eb)
  let m2 := TM2Spec.comp (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb)
  let m3 := TM2Spec.pair m2 (TM2Spec.snd (pairBitEnc ea eb) ec)
  have h1 : m1.spaceOf p ≤ _ := comp_spaceOf_le (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.fst ea eb) p
  have h2 : m2.spaceOf p ≤ _ := comp_spaceOf_le (TM2Spec.fst (pairBitEnc ea eb) ec) (TM2Spec.snd ea eb) p
  have h3 : m3.spaceOf p ≤ _ := pair_spaceOf_le m2 (TM2Spec.snd (pairBitEnc ea eb) ec) p
  have h4 := pair_spaceOf_le m1 m3 p
  simp only [fst_spaceOf, snd_spaceOf, pairBitEnc_length] at h1 h2 h3 h4
  exact le_trans h4 (by omega)

private lemma tmFlattenMeta_timeOf_le {α β γ δ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (ed : δ → List Bool)
    (p : (α × (β × γ)) × δ) :
    (tmFlattenMeta ea eb ec ed).timeOf p ≤
      8000 * (ea p.1.1).length + 8000 * (eb p.1.2.1).length + 5000 * (ec p.1.2.2).length +
        2000 * (ed p.2).length + 15000 := by
  dsimp only [tmFlattenMeta]
  simp only [pair_timeOf, comp_timeOf, fst_timeOf, snd_timeOf, pairBitEnc_length]
  omega

private lemma tmFlattenMeta_spaceOf_le {α β γ δ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool) (ed : δ → List Bool)
    (p : (α × (β × γ)) × δ) :
    (tmFlattenMeta ea eb ec ed).spaceOf p ≤
      400 * (ea p.1.1).length + 400 * (eb p.1.2.1).length + 200 * (ec p.1.2.2).length +
        100 * (ed p.2).length + 600 := by
  let eBC := pairBitEnc eb ec
  let eABC := pairBitEnc ea eBC
  let m1 := TM2Spec.comp (TM2Spec.fst eABC ed) (TM2Spec.fst ea eBC)
  let m2a := TM2Spec.comp (TM2Spec.fst eABC ed) (TM2Spec.snd ea eBC)
  let m2 := TM2Spec.comp m2a (TM2Spec.fst eb ec)
  let m3 := TM2Spec.comp m2a (TM2Spec.snd eb ec)
  let mP3 := TM2Spec.pair m3 (TM2Spec.snd eABC ed)
  let mP2 := TM2Spec.pair m2 mP3
  have h1 : m1.spaceOf p ≤ _ := comp_spaceOf_le (TM2Spec.fst eABC ed) (TM2Spec.fst ea eBC) p
  have h2a : m2a.spaceOf p ≤ _ := comp_spaceOf_le (TM2Spec.fst eABC ed) (TM2Spec.snd ea eBC) p
  have h2 : m2.spaceOf p ≤ _ := comp_spaceOf_le m2a (TM2Spec.fst eb ec) p
  have h3 : m3.spaceOf p ≤ _ := comp_spaceOf_le m2a (TM2Spec.snd eb ec) p
  have hP3 : mP3.spaceOf p ≤ _ := pair_spaceOf_le m3 (TM2Spec.snd eABC ed) p
  have hP2 : mP2.spaceOf p ≤ _ := pair_spaceOf_le m2 mP3 p
  have hP1 := pair_spaceOf_le m1 mP2 p
  simp only [fst_spaceOf, snd_spaceOf, eABC, eBC, pairBitEnc_length] at h1 h2a h2 h3 hP3 hP2 hP1
  exact le_trans hP1 (by omega)

/-- **Main Time Bound (`tmFloydTranspose_timeOf_le`):**
For any `r ≥ 1, c ≥ 1` and any list of bit-string records `xs`, `tmFloydTranspose` runs in time
`≤ 200000 * (L + r * c + 1) * (min (Nat.log 2 r) (Nat.log 2 c) + 2)`! -/
theorem tmFloydTranspose_timeOf_le {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) (xs : List (List Bool)) :
    tmFloydTranspose.timeOf ((r, c), xs) ≤
      200000 * ((listBitEnc _root_.id xs).length + r * c + 1) *
        (min (Nat.log 2 r) (Nat.log 2 c) + 2) := by
  set L := (listBitEnc _root_.id xs).length
  set a := Nat.clog 2 r; set b := Nat.clog 2 c
  set R := 2 ^ a; set C := 2 ^ b
  have hnot0 : ¬ (r = 0 ∨ c = 0) := by omega
  have hr_le : r ≤ R := Nat.le_pow_clog (by decide) r
  have hc_le : c ≤ C := Nat.le_pow_clog (by decide) c
  have hR_le : R ≤ 2 * r := pow_clog_le_two_mul hr
  have hC_le : C ≤ 2 * c := pow_clog_le_two_mul hc
  have hRC_le : R * C ≤ 4 * (r * c) := by
    calc R * C ≤ (2 * r) * (2 * c) := Nat.mul_le_mul hR_le hC_le
      _ = 4 * (r * c) := by ring
  have hr_rc : r ≤ r * c := Nat.le_mul_of_pos_right r (by omega)
  have hc_rc : c ≤ r * c := Nat.le_mul_of_pos_left c (by omega)
  have ha_le : a ≤ r := clog_le_self r
  have hb_le : b ≤ c := clog_le_self c
  have hlr : (encodingNatBool.encode r).length ≤ r := encodeNat_length_le r
  have hlc : (encodingNatBool.encode c).length ≤ c := encodeNat_length_le c
  have hmin_le : min a b ≤ min (Nat.log 2 r) (Nat.log 2 c) + 1 := by
    have h1 := clog_le_log_add_one r
    have h2 := clog_le_log_add_one c
    omega
  set ys := padMatTotal r c R C ([] : List Bool) xs
  have hys_le : (listBitEnc _root_.id ys).length ≤ L + 2 * (R * C) :=
    listBitEnc_id_padMatTotal_le hr_le hc_le xs
  set zs := pow2Transpose a b ys
  have hzs_len : (listBitEnc _root_.id zs).length = (listBitEnc _root_.id ys).length :=
    listBitEnc_id_pow2Transpose_length a b ys
  have hout_le : (listBitEnc _root_.id (unpadMat r c R zs)).length ≤ (listBitEnc _root_.id zs).length :=
    listBitEnc_id_unpadRows_le (R - r) r c zs
  set M := min (Nat.log 2 r) (Nat.log 2 c) + 2
  have hM_pos : 2 ≤ M := by dsimp [M]; omega
  have hL : (listBitEnc _root_.id xs).length = L := rfl
  have hRc_le : c * (8 * r + 8 * R + 11) ≤ 35 * (r * c) := by
    have : 8 * r + 8 * R + 11 ≤ 24 * r + 11 := by omega
    have h1 : c * (8 * r + 8 * R + 11) ≤ c * (24 * r + 11) := Nat.mul_le_mul_left c this
    have h2 : c * (24 * r + 11) = 24 * (r * c) + 11 * c := by ring
    omega
  have hpow2_mul : (10 * (listBitEnc _root_.id ys).length + 34) * min a b ≤
      80 * ((L + r * c + 1) * M) := by
    rw [← Nat.mul_assoc]
    have h1 : 10 * (listBitEnc _root_.id ys).length + 34 ≤ 80 * (L + r * c + 1) := by omega
    have h2 : min a b ≤ M := by omega
    exact Nat.mul_le_mul h1 h2
  have hlin_mul : 2 * (L + r * c + 1) ≤ (L + r * c + 1) * M := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hM_pos
  have hreassoc := tmReassoc_timeOf_le encodingNatBool.encode encodingNatBool.encode (listBitEnc _root_.id) ((r, c), xs)
  dsimp only at hreassoc; rw [hL] at hreassoc
  have hR_eq : 2 ^ Nat.clog 2 r = R := rfl
  have hC_eq : 2 ^ Nat.clog 2 c = C := rfl
  have hpad : tmFloydPad.timeOf (r, (c, xs)) ≤ 6 * L + 24 * (R * C) + 90 * R + 60 * C + 162 := by
    rw [tmFloydPad_timeOf]; simp only [hnot0, ↓reduceIte, hL, hR_eq, hC_eq]; omega
  have hpow := tmPow2TransposeUnary_timeOf_le a b ys
  have hmid : tmFloydMid.timeOf ((r, (c, a)), (a, (b, ys))) ≤
      4 * ((10 * (listBitEnc _root_.id ys).length + 34) * min a b) +
        100 * (listBitEnc _root_.id ys).length + 400 * (r + c + a + b) + 500 := by
    dsimp only [tmFloydMid]
    simp only [pair_timeOf, comp_timeOf, fst_timeOf, snd_timeOf, floydMidEnc,
      pairBitEnc_length, unaryEnc_length, listBitEnc_id_pow2Transpose_length]
    omega
  have hflat := tmFlattenMeta_timeOf_le unaryEnc unaryEnc unaryEnc (listBitEnc _root_.id) ((r, (c, a)), zs)
  simp only [unaryEnc_length] at hflat
  have hunpad : tmFloydUnpadCore.timeOf (r, (c, (a, zs))) ≤
      6 * (listBitEnc _root_.id zs).length + c * (8 * r + 8 * R + 11) +
        20 * R + 10 * r + 4 * c + 6 * a + 42 := by
    rw [tmFloydUnpadCore_timeOf]
  have hpad_out : floydPadOut (r, (c, xs)) = ((r, (c, a)), (a, (b, ys))) := by
    unfold floydPadOut; simp only [hnot0, ↓reduceIte]; rfl
  change tmFloydTransposeRaw.timeOf ((r, c), xs) ≤ 200000 * (L + r * c + 1) * M
  rw [Nat.mul_assoc 200000]
  dsimp only [tmFloydTransposeRaw]
  simp only [comp_timeOf, hpad_out]
  simp only [floydMidEnc, pairBitEnc_length, unaryEnc_length, hL]
  have hzs_eq : pow2Transpose a b ys = zs := rfl
  have hR_eq' : 2 ^ a = R := rfl
  rw [hzs_eq, hR_eq']
  omega

/-- **Main Space Bound (`tmFloydTranspose_spaceOf_le`):**
For any `r ≥ 1, c ≥ 1` and any list of bit-string records `xs`, `tmFloydTranspose` uses total space
`≤ 4000 * (L + r * c + 1)`! -/
theorem tmFloydTranspose_spaceOf_le {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) (xs : List (List Bool)) :
    tmFloydTranspose.spaceOf ((r, c), xs) ≤
      4000 * ((listBitEnc _root_.id xs).length + r * c + 1) := by
  set L := (listBitEnc _root_.id xs).length
  set a := Nat.clog 2 r; set b := Nat.clog 2 c
  set R := 2 ^ a; set C := 2 ^ b
  have hnot0 : ¬ (r = 0 ∨ c = 0) := by omega
  have hr_le : r ≤ R := Nat.le_pow_clog (by decide) r
  have hc_le : c ≤ C := Nat.le_pow_clog (by decide) c
  have hR_le : R ≤ 2 * r := pow_clog_le_two_mul hr
  have hC_le : C ≤ 2 * c := pow_clog_le_two_mul hc
  have hRC_le : R * C ≤ 4 * (r * c) := by
    calc R * C ≤ (2 * r) * (2 * c) := Nat.mul_le_mul hR_le hC_le
      _ = 4 * (r * c) := by ring
  have hr_rc : r ≤ r * c := Nat.le_mul_of_pos_right r (by omega)
  have hc_rc : c ≤ r * c := Nat.le_mul_of_pos_left c (by omega)
  have ha_le : a ≤ r := clog_le_self r
  have hb_le : b ≤ c := clog_le_self c
  have hlr : (encodingNatBool.encode r).length ≤ r := encodeNat_length_le r
  have hlc : (encodingNatBool.encode c).length ≤ c := encodeNat_length_le c
  set ys := padMatTotal r c R C ([] : List Bool) xs
  have hys_le : (listBitEnc _root_.id ys).length ≤ L + 2 * (R * C) :=
    listBitEnc_id_padMatTotal_le hr_le hc_le xs
  set zs := pow2Transpose a b ys
  have hzs_len : (listBitEnc _root_.id zs).length = (listBitEnc _root_.id ys).length :=
    listBitEnc_id_pow2Transpose_length a b ys
  have hout_le : (listBitEnc _root_.id (unpadMat r c R zs)).length ≤ (listBitEnc _root_.id zs).length :=
    listBitEnc_id_unpadRows_le (R - r) r c zs
  have hL : (listBitEnc _root_.id xs).length = L := rfl
  have hR_eq : 2 ^ Nat.clog 2 r = R := rfl
  have hC_eq : 2 ^ Nat.clog 2 c = C := rfl
  have hpad_out : floydPadOut (r, (c, xs)) = ((r, (c, a)), (a, (b, ys))) := by
    unfold floydPadOut; simp only [hnot0, ↓reduceIte]; rfl
  have hreassoc := tmReassoc_spaceOf_le encodingNatBool.encode encodingNatBool.encode (listBitEnc _root_.id) ((r, c), xs)
  dsimp only at hreassoc; rw [hL] at hreassoc
  have hpad : tmFloydPad.spaceOf (r, (c, xs)) ≤
      2 * L + (listBitEnc _root_.id ys).length + 2 * (R * C) + 40 * (r + c + R + C) + 60 := by
    rw [tmFloydPad_spaceOf, hpad_out]
    simp only [hnot0, ↓reduceIte, floydMidEnc, pairBitEnc_length, unaryEnc_length, hL, hR_eq, hC_eq]
    omega
  have hpow := tmPow2TransposeUnary_spaceOf_le a b ys
  have hmid : tmFloydMid.spaceOf ((r, (c, a)), (a, (b, ys))) ≤
      40 * (listBitEnc _root_.id ys).length + 200 * (r + c + a + b) + 200 := by
    let eM := pairBitEnc unaryEnc (pairBitEnc unaryEnc unaryEnc)
    let eP := pairBitEnc unaryEnc (pairBitEnc unaryEnc (listBitEnc _root_.id))
    let mS := TM2Spec.comp (TM2Spec.snd eM eP) tmPow2TransposeUnary
    have hS : mS.spaceOf ((r, (c, a)), (a, (b, ys))) ≤ _ := comp_spaceOf_le (TM2Spec.snd eM eP) tmPow2TransposeUnary ((r, (c, a)), (a, (b, ys)))
    have hP := pair_spaceOf_le (TM2Spec.fst eM eP) mS ((r, (c, a)), (a, (b, ys)))
    simp only [fst_spaceOf, snd_spaceOf, eM, eP, pairBitEnc_length, unaryEnc_length,
      listBitEnc_id_pow2Transpose_length] at hS hP
    exact le_trans hP (by omega)
  have hflat := tmFlattenMeta_spaceOf_le unaryEnc unaryEnc unaryEnc (listBitEnc _root_.id) ((r, (c, a)), zs)
  simp only [unaryEnc_length] at hflat
  have hunpad : tmFloydUnpadCore.spaceOf (r, (c, (a, zs))) ≤
      3 * (listBitEnc _root_.id zs).length + 2 * R + 20 * (r + c + a) + 20 := by
    rw [tmFloydUnpadCore_spaceOf]; dsimp only
    simp only [pairBitEnc_length, unaryEnc_length]
    have hR_eq' : 2 ^ a = R := rfl
    rw [hR_eq']; omega
  let mL := TM2Spec.comp (tmReassoc encodingNatBool.encode encodingNatBool.encode (listBitEnc _root_.id)) tmFloydPad
  let mR1 := TM2Spec.comp tmFloydMid (tmFlattenMeta unaryEnc unaryEnc unaryEnc (listBitEnc _root_.id))
  let mR := TM2Spec.comp mR1 tmFloydUnpadCore
  have hL_sp : mL.spaceOf ((r, c), xs) ≤ _ := comp_spaceOf_le (tmReassoc encodingNatBool.encode encodingNatBool.encode (listBitEnc _root_.id)) tmFloydPad ((r, c), xs)
  have hR1_sp : mR1.spaceOf ((r, (c, a)), (a, (b, ys))) ≤ _ := comp_spaceOf_le tmFloydMid (tmFlattenMeta unaryEnc unaryEnc unaryEnc (listBitEnc _root_.id)) ((r, (c, a)), (a, (b, ys)))
  have hR_sp : mR.spaceOf ((r, (c, a)), (a, (b, ys))) ≤ _ := comp_spaceOf_le mR1 tmFloydUnpadCore ((r, (c, a)), (a, (b, ys)))
  have hAll := comp_spaceOf_le mL mR ((r, c), xs)
  have hzs_eq : pow2Transpose a b ys = zs := rfl
  have hR_eq' : 2 ^ a = R := rfl
  simp only [hpad_out, hzs_eq, hR_eq', floydMidEnc, pairBitEnc_length, unaryEnc_length, hL] at hL_sp hR1_sp hR_sp hAll
  exact le_trans hAll (by omega)

end Bounds

end PrimeFinTM2.TM2.TapeSubroutines

