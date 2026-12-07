import PrimeMTM.AmortizedElimination
import PrimeFinTM2.StackMachine.PairAndConditional
import PrimeFinTM2.Model.PrimeListEncoding

/-!
# Amortized Stripped Binary Counters on `Turing.FinTM2`

Formalizes the two amortized $O(1)$-per-bit stripped LSB-first binary counter machines required by
Section 6.2 (Lemma 11) and Section 6.3 (Eq. (6.7), Theorems 1–2) of `Paper/main.tex`:

1. **Amortized Borrow-Counter Sequence (`tmBorrowCounterSeq`, Lemma 11):**
   Maintains a stripped LSB-first binary counter `D` on stack `kD` (LSB at top) and processes a
   stream of gaps `ds = [δ₁, …, δₘ]`, computing at each step the comparison bit
   `bᵢ = decide (δᵢ ≤ Dᵢ₋₁)` and updating `Dᵢ = |Dᵢ₋₁ - δᵢ|` in-place while touching only the
   lowest `|δᵢ|` bits plus the borrow chain `t` and stripped MSB zeros `u`.
   Invokes `PrimeMTM.amortized_borrow_case1_bound` and `PrimeMTM.amortized_borrow_case2_bound`
   with potential `Ψ(D) = C₁ * (zeroCount (scNatEnc D) + (scNatEnc D).length)` to certify an actual
   `FinTM2` step count
   `tmBorrowCounterSeq.timeOf (D_init, ds) ≤ C * (|D_init| + ∑ (|δᵢ| + 1) + 1)`
   (with NO `ds.length * |D_init|` factor!).

2. **Amortized Carry-Counter Sequence (`tmCarryCounterSeq`) & Gap Decoder
   (`tmGapDecodeRev`, `tmGapDecode`, Section 6.3):**
   Maintains a stripped LSB-first binary counter `p` updated by `p ↦ p + gᵢ` using potential
   `Φ(p) = C₁ * oneCount (scNatEnc p)`, giving:
   - `tmCarryCounterSeq`: amortized `O(|p₀| + ∑ (|gᵢ| + 1))` steps and `O(max_i |pᵢ| + 1)`
     working space (`storeWorkSpace`);
   - `tmGapDecodeRev`: streams `(encodeNatList (gapDecode L)).reverse` directly onto `kOut` in
     total time `O(∑ (|pᵢ| + 1))` and `FinTM2` working space `O(max_i |pᵢ| + 1)` (completely
     independent of `L.length`);
   - `tmGapDecode`: forward-order `TM2Spec encodeNatList encodeNatList gapDecode` in total time
     `O(∑ (|pᵢ| + 1))`.
-/

open Turing Computability StateTransition PrimeFinTM2.Model

namespace PrimeFinTM2.TM2.TapeSubroutines

open PrimeFinTM2.TM2 StackProg

/-! ## Section 1: Pure Stripped LSB-First Binary Arithmetic & Potential Bounds -/

/-- Shorthand for Mathlib's stripped LSB-first binary encoding of `ℕ`. -/
abbrev scNatEnc (n : ℕ) : List Bool := encodingNatBool.encode n

/-- Evaluate an LSB-first bit list as a natural number. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- Strip leading `false` bits from an MSB-first (reversed) bit list. -/
def stripRev : List Bool → List Bool
  | [] => []
  | false :: xs => stripRev xs
  | true :: xs => true :: xs

/-- Number of `0`-bits (`false`) in a bit list. -/
def zeroCount (bs : List Bool) : ℕ := bs.count false

/-- Number of `1`-bits (`true`) in a bit list. -/
def oneCount (bs : List Bool) : ℕ := bs.count true

/-- Predicate asserting a bit list is canonically stripped (does not end in `false`). -/
def isStripped (bs : List Bool) : Prop := bs.getLast? ≠ some false

lemma bitsVal_append (u v : List Bool) :
    bitsVal (u ++ v) = bitsVal u + 2 ^ u.length * bitsVal v := by
  induction u with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [List.cons_append, bitsVal, List.length_cons, pow_succ, ih]
    ring

lemma bitsVal_lt_two_pow (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsVal, ih]

lemma bitsVal_replicate_true (k : ℕ) : bitsVal (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, bitsVal, ↓reduceIte, pow_succ]
    omega

lemma bitsVal_stripRev (xs : List Bool) : bitsVal (stripRev xs).reverse = bitsVal xs.reverse := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [stripRev, List.reverse_cons, bitsVal_append, bitsVal, Bool.false_eq_true,
        ↓reduceIte, mul_zero, add_zero]
      exact ih
    | true => rfl

lemma isStripped_stripRev (xs : List Bool) : isStripped (stripRev xs).reverse := by
  induction xs with
  | nil => simp [stripRev, isStripped]
  | cons b bs ih =>
    cases b with
    | false => simpa [stripRev] using ih
    | true => simp [stripRev, isStripped]

lemma isStripped_append_of_ne_nil (u v : List Bool) (hv : v ≠ []) (hs : isStripped v) :
    isStripped (u ++ v) := by
  unfold isStripped at *
  rw [List.getLast?_append_of_ne_nil u hv]
  exact hs

lemma isStripped_tail_of_ne_nil {b : Bool} {bs : List Bool} (hs : isStripped (b :: bs)) :
    isStripped bs := by
  unfold isStripped at *
  cases bs with
  | nil => simp
  | cons c cs => simpa using hs

lemma isStripped_drop (bs : List Bool) (k : ℕ) (hs : isStripped bs) :
    isStripped (bs.drop k) := by
  induction k generalizing bs with
  | zero => simpa using hs
  | succ k ih =>
    cases bs with
    | nil => simp [isStripped]
    | cons b bs => exact ih bs (isStripped_tail_of_ne_nil hs)

lemma ge_two_pow_of_isStripped {bs : List Bool} (hs : isStripped bs) (hne : bs ≠ []) :
    2 ^ (bs.length - 1) ≤ bitsVal bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b with
      | false => exfalso; exact hs rfl
      | true => simp [bitsVal]
    | cons c cs =>
      have hsub := ih (isStripped_tail_of_ne_nil hs) (by simp)
      simp only [bitsVal, List.length_cons, Nat.add_sub_cancel] at hsub ⊢
      have hpow : 2 ^ (cs.length + 1) = 2 * 2 ^ cs.length := by ring
      rw [hpow]
      cases b <;> omega

lemma bitsVal_pos_of_isStripped {bs : List Bool} (hs : isStripped bs) (hne : bs ≠ []) :
    0 < bitsVal bs := by
  have h := ge_two_pow_of_isStripped hs hne
  have hp : 0 < 2 ^ (bs.length - 1) := Nat.two_pow_pos _
  omega

private lemma bitsVal_encodePosNum (p : PosNum) :
    bitsVal (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    change bitsVal (false :: Computability.encodePosNum p) = _
    simp only [bitsVal, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
    rw [PosNum.cast_bit0]; ring
  | bit1 p ih =>
    change bitsVal (true :: Computability.encodePosNum p) = _
    simp only [bitsVal, ↓reduceIte, ih]
    rw [PosNum.cast_bit1]; ring

private lemma isStripped_encodePosNum (p : PosNum) :
    isStripped (Computability.encodePosNum p) := by
  induction p with
  | one => simp [Computability.encodePosNum, isStripped]
  | bit0 p ih =>
    change isStripped (false :: Computability.encodePosNum p)
    have hne : Computability.encodePosNum p ≠ [] := by
      cases p <;> simp [Computability.encodePosNum]
    exact isStripped_append_of_ne_nil [false] _ hne ih
  | bit1 p ih =>
    change isStripped (true :: Computability.encodePosNum p)
    have hne : Computability.encodePosNum p ≠ [] := by
      cases p <;> simp [Computability.encodePosNum]
    exact isStripped_append_of_ne_nil [true] _ hne ih

lemma bitsVal_natEnc (n : ℕ) : bitsVal (scNatEnc n) = n := by
  change bitsVal (Computability.encodeNum (n : Num)) = n
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    subst hn; rfl
  | pos p =>
    have hn : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this.symm
    simpa [Computability.encodeNum, hn] using bitsVal_encodePosNum p

lemma isStripped_natEnc (n : ℕ) : isStripped (scNatEnc n) := by
  change isStripped (Computability.encodeNum (n : Num))
  cases h : (n : Num) with
  | zero => simp [Computability.encodeNum, isStripped]
  | pos p => exact isStripped_encodePosNum p

lemma eq_of_isStripped_bitsVal {u v : List Bool}
    (hu : isStripped u) (hv : isStripped v) (heq : bitsVal u = bitsVal v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      have hpos := bitsVal_pos_of_isStripped hv (by simp)
      change 0 = bitsVal (b :: bs) at heq; omega
  | cons a as ih =>
    cases v with
    | nil =>
      have hpos := bitsVal_pos_of_isStripped hu (by simp)
      change bitsVal (a :: as) = 0 at heq; omega
    | cons b bs =>
      simp only [bitsVal] at heq
      have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
      subst hab
      have htail : bitsVal as = bitsVal bs := by cases a <;> simp at heq <;> omega
      congr 1
      exact ih (isStripped_tail_of_ne_nil hu) (isStripped_tail_of_ne_nil hv) htail

lemma eq_natEnc_of_isStripped {bs : List Bool} {n : ℕ}
    (hs : isStripped bs) (hv : bitsVal bs = n) : bs = scNatEnc n :=
  eq_of_isStripped_bitsVal hs (isStripped_natEnc n) (hv.trans (bitsVal_natEnc n).symm)

lemma stripRev_reverse_eq_natEnc (xs : List Bool) :
    (stripRev xs).reverse = scNatEnc (bitsVal xs.reverse) :=
  eq_natEnc_of_isStripped (isStripped_stripRev xs) (bitsVal_stripRev xs)

lemma scNatEnc_length_mono {a b : ℕ} (hle : a ≤ b) : (scNatEnc a).length ≤ (scNatEnc b).length := by
  by_contra hlt
  push Not at hlt
  have hne : scNatEnc a ≠ [] := by intro h; rw [h] at hlt; simp at hlt
  have ha := ge_two_pow_of_isStripped (isStripped_natEnc a) hne
  have hb := bitsVal_lt_two_pow (scNatEnc b)
  rw [bitsVal_natEnc] at ha hb
  have hpow : 2 ^ (scNatEnc b).length ≤ 2 ^ ((scNatEnc a).length - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma zeroCount_le_length (bs : List Bool) : zeroCount bs ≤ bs.length :=
  List.count_le_length

lemma oneCount_le_length (bs : List Bool) : oneCount bs ≤ bs.length :=
  List.count_le_length

lemma zeroCount_append (u v : List Bool) : zeroCount (u ++ v) = zeroCount u + zeroCount v :=
  List.count_append

lemma oneCount_append (u v : List Bool) : oneCount (u ++ v) = oneCount u + oneCount v :=
  List.count_append

lemma zeroCount_reverse (bs : List Bool) : zeroCount bs.reverse = zeroCount bs :=
  List.count_reverse

lemma oneCount_reverse (bs : List Bool) : oneCount bs.reverse = oneCount bs :=
  List.count_reverse

lemma stripRev_length_add (xs : List Bool) :
    ∃ u : ℕ, xs = List.replicate u false ++ stripRev xs := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      rcases ih with ⟨u, hu⟩
      refine ⟨u + 1, ?_⟩
      rw [List.replicate_succ, List.cons_append]
      exact congrArg (false :: ·) hu
    | true =>
      exact ⟨0, rfl⟩

lemma exists_first_true_of_isStripped {bs : List Bool} (hs : isStripped bs) (hne : bs ≠ []) :
    ∃ (k : ℕ) (tail : List Bool), bs = List.replicate k false ++ (true :: tail) := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases b with
    | true => exact ⟨0, bs, rfl⟩
    | false =>
      have hne' : bs ≠ [] := by
        intro h; subst h; exact hs rfl
      rcases ih (isStripped_tail_of_ne_nil hs) hne' with ⟨k, tail, htail⟩
      exact ⟨k + 1, tail, by simp [List.replicate_succ, htail]⟩

lemma exists_first_false_or_nil (bs : List Bool) :
    (∃ (t : ℕ) (tail : List Bool), bs = List.replicate t true ++ (false :: tail)) ∨
    (∃ t : ℕ, bs = List.replicate t true) := by
  induction bs with
  | nil => exact .inr ⟨0, rfl⟩
  | cons b bs ih =>
    cases b with
    | false => exact .inl ⟨0, bs, rfl⟩
    | true =>
      rcases ih with ⟨t, tail, htail⟩ | ⟨t, htail⟩
      · exact .inl ⟨t + 1, tail, by simp [List.replicate_succ, htail]⟩
      · exact .inr ⟨t + 1, by simp [List.replicate_succ, htail]⟩

/-! ### Full Subtractor & Full Adder Bit Operations -/

/-- Difference bit of full subtractor `(a - b - borrow)`. -/
def subDiff (a b borrow : Bool) : Bool := xor (xor a b) borrow

/-- Next borrow of full subtractor `(a - b - borrow)`. -/
def subBorrow (a b borrow : Bool) : Bool := (!a && b) || (borrow && (!a || b))

lemma sub_bit_exact (a b borrow : Bool) :
    (if a then 1 else 0) + 2 * (if subBorrow a b borrow then 1 else 0) =
      (if b then 1 else 0) + (if borrow then 1 else 0) + (if subDiff a b borrow then 1 else 0) := by
  cases a <;> cases b <;> cases borrow <;> decide

/-- Sum bit of full adder `(a + b + carry)`. -/
def addSum (a b carry : Bool) : Bool := xor (xor a b) carry

/-- Next carry of full adder `(a + b + carry)`. -/
def addCarry (a b carry : Bool) : Bool := (a && b) || (carry && (a || b))

lemma add_bit_exact (a b carry : Bool) :
    (if a then 1 else 0) + (if b then 1 else 0) + (if carry then 1 else 0) =
      (if addSum a b carry then 1 else 0) + 2 * (if addCarry a b carry then 1 else 0) := by
  cases a <;> cases b <;> cases carry <;> decide

/-! ### Pure Target Functions & Amortized Potential Bounds -/

/-- Single borrow-counter merge step (Lemma 11): compare `δ ≤ D`, update `D' = |D - δ|`. -/
def borrowStep (D δ : ℕ) : Bool × ℕ :=
  if δ ≤ D then (true, D - δ) else (false, δ - D)

/-- Fold `borrowStep` over a stream of gaps `ds`, returning `(D_final, comparison_bits)`. -/
def counterFoldAux : ℕ → List ℕ → ℕ × List Bool
  | D, [] => (D, [])
  | D, δ :: ds =>
    let r := borrowStep D δ
    let rest := counterFoldAux r.2 ds
    (rest.1, r.1 :: rest.2)

/-- Top-level pure specification of `tmBorrowCounterSeq`. -/
def counterFold (p : ℕ × List ℕ) : ℕ × List Bool :=
  counterFoldAux p.1 p.2

/-- Potential function `Ψ(D) = C₁ * (zeroCount (scNatEnc D) + (scNatEnc D).length)` from Lemma 11. -/
def borrowPot (C₁ D : ℕ) : ℕ :=
  C₁ * (zeroCount (scNatEnc D) + (scNatEnc D).length)

lemma borrowPot_le (C₁ D : ℕ) : borrowPot C₁ D ≤ 2 * C₁ * (scNatEnc D).length := by
  unfold borrowPot
  have hz : zeroCount (scNatEnc D) ≤ (scNatEnc D).length := zeroCount_le_length _
  calc C₁ * (zeroCount (scNatEnc D) + (scNatEnc D).length)
      ≤ C₁ * ((scNatEnc D).length + (scNatEnc D).length) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * C₁ * (scNatEnc D).length := by ring

/-- Wrapper invoking `PrimeMTM.amortized_borrow_case1_bound` over `ℕ`. -/
theorem borrow_case1_nat {C₁ b_δ t u D D' steps : ℕ}
    (hC : 1 ≤ C₁)
    (hsteps : steps ≤ C₁ * (b_δ + t + u))
    (hz' : zeroCount (scNatEnc D') + t ≤ zeroCount (scNatEnc D) + b_δ + 2)
    (hL' : (scNatEnc D').length + u ≤ (scNatEnc D).length) :
    steps + borrowPot C₁ D' ≤ borrowPot C₁ D + C₁ * (2 * b_δ + 2) := by
  have h := PrimeMTM.amortized_borrow_case1_bound
    (C₁ := (C₁ : ℤ)) (b_δ := (b_δ : ℤ)) (t := (t : ℤ)) (u := (u : ℤ))
    (z := (zeroCount (scNatEnc D) : ℤ)) (z' := (zeroCount (scNatEnc D') : ℤ))
    (L := ((scNatEnc D).length : ℤ)) (L' := ((scNatEnc D').length : ℤ))
    (steps := (steps : ℤ))
    (by omega) (by exact_mod_cast hsteps) (by omega) (by omega)
  unfold borrowPot
  zify
  linarith

/-- Wrapper invoking `PrimeMTM.amortized_borrow_case2_bound` over `ℕ`. -/
theorem borrow_case2_nat {C₁ b_δ D D' steps : ℕ}
    (hC : 1 ≤ C₁)
    (hsteps : steps ≤ C₁ * b_δ)
    (hL' : (scNatEnc D').length ≤ b_δ) :
    steps + borrowPot C₁ D' ≤ borrowPot C₁ D + 3 * C₁ * b_δ := by
  have hz' : zeroCount (scNatEnc D') ≤ b_δ := le_trans (zeroCount_le_length _) hL'
  have h := PrimeMTM.amortized_borrow_case2_bound
    (C₁ := (C₁ : ℤ)) (b_δ := (b_δ : ℤ))
    (z := (zeroCount (scNatEnc D) : ℤ)) (z' := (zeroCount (scNatEnc D') : ℤ))
    (L := ((scNatEnc D).length : ℤ)) (L' := ((scNatEnc D').length : ℤ))
    (steps := (steps : ℤ))
    (by omega) (by omega) (by omega) (by exact_mod_cast hsteps)
    (by exact_mod_cast hz') (by exact_mod_cast hL')
  unfold borrowPot
  zify
  linarith

/-- Maximum bit-length of `D_init` and all gaps in `ds`. -/
def maxBitLen (D : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun m d => max m (scNatEnc d).length) (scNatEnc D).length

lemma le_maxBitLen_init (D : ℕ) (ds : List ℕ) : (scNatEnc D).length ≤ maxBitLen D ds := by
  unfold maxBitLen
  have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl (fun m d => max m (scNatEnc d).length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact le_rfl
    | cons x xs ih =>
      intro acc
      exact le_trans (le_max_left _ _) (ih _)
  exact hgen ds (scNatEnc D).length

lemma maxBitLen_cons_mono (D D' δ : ℕ) (ds : List ℕ)
    (hD' : (scNatEnc D').length ≤ max (scNatEnc D).length (scNatEnc δ).length) :
    maxBitLen D' ds ≤ maxBitLen D (δ :: ds) := by
  unfold maxBitLen
  simp only [List.foldl_cons]
  have hmono : ∀ (l : List ℕ) {a b : ℕ}, a ≤ b →
      l.foldl (fun m d => max m (scNatEnc d).length) a ≤
      l.foldl (fun m d => max m (scNatEnc d).length) b := by
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons x xs ih =>
      intro a b hab
      exact ih (max_le_max hab le_rfl)
  exact hmono ds hD'

lemma borrowStep_len_le (D δ : ℕ) :
    (scNatEnc (borrowStep D δ).2).length ≤ max (scNatEnc D).length (scNatEnc δ).length := by
  unfold borrowStep
  split_ifs with h
  · exact le_trans (scNatEnc_length_mono (Nat.sub_le D δ)) (le_max_left _ _)
  · exact le_trans (scNatEnc_length_mono (Nat.sub_le δ D)) (le_max_right _ _)

lemma counterFoldAux_final_len_le (D : ℕ) (ds : List ℕ) :
    (scNatEnc (counterFoldAux D ds).1).length ≤ maxBitLen D ds := by
  induction ds generalizing D with
  | nil => exact le_maxBitLen_init D []
  | cons δ ds ih =>
    simp only [counterFoldAux]
    exact le_trans (ih (borrowStep D δ).2) (maxBitLen_cons_mono D _ δ ds (borrowStep_len_le D δ))

lemma counterFoldAux_bits_length (D : ℕ) (ds : List ℕ) :
    (counterFoldAux D ds).2.length = ds.length := by
  induction ds generalizing D with
  | nil => rfl
  | cons δ ds ih => simp [counterFoldAux, ih]

lemma maxBitLen_le_sum (D : ℕ) (ds : List ℕ) :
    maxBitLen D ds ≤ (scNatEnc D).length + (ds.map (fun d => (scNatEnc d).length + 1)).sum := by
  unfold maxBitLen
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun m d => max m (scNatEnc d).length) acc ≤
        acc + (l.map (fun d => (scNatEnc d).length + 1)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := ih (max acc (scNatEnc x).length)
      omega
  exact hgen ds (scNatEnc D).length

/-- Top-level pure specification of `tmCarryCounterSeq`. -/
def carryFold (p : ℕ × List ℕ) : ℕ :=
  p.2.foldl (· + ·) p.1

/-- Carry-counter potential `Φ(p) = C₁ * oneCount (scNatEnc p)`. -/
def carryPot (C₁ p : ℕ) : ℕ :=
  C₁ * oneCount (scNatEnc p)

lemma carryPot_le (C₁ p : ℕ) : carryPot C₁ p ≤ C₁ * (scNatEnc p).length :=
  Nat.mul_le_mul_left C₁ (oneCount_le_length _)

/-- Amortized carry-counter one-step potential bound (`Φ(p) = C₁ * oneCount (scNatEnc p)`). -/
theorem amortized_carry_bound {C₁ b_g t p p' steps : ℕ}
    (hsteps : steps ≤ C₁ * (b_g + t))
    (ho' : oneCount (scNatEnc p') + t ≤ oneCount (scNatEnc p) + b_g + 1) :
    steps + carryPot C₁ p' ≤ carryPot C₁ p + C₁ * (2 * b_g + 1) := by
  unfold carryPot
  have h1 : C₁ * (oneCount (scNatEnc p') + t) ≤ C₁ * (oneCount (scNatEnc p) + b_g + 1) :=
    Nat.mul_le_mul_left C₁ ho'
  have h2 : C₁ * (b_g + t) = C₁ * b_g + C₁ * t := by ring
  have h3 : C₁ * (oneCount (scNatEnc p') + t) = C₁ * oneCount (scNatEnc p') + C₁ * t := by ring
  have h4 : C₁ * (oneCount (scNatEnc p) + b_g + 1) = C₁ * oneCount (scNatEnc p) + C₁ * b_g + C₁ := by ring
  have h5 : C₁ * (2 * b_g + 1) = 2 * (C₁ * b_g) + C₁ := by ring
  omega

/-! ## Section 2: Amortized Borrow-Counter Sequence (`tmBorrowCounterSeq`, Lemma 11) -/

private inductive BorrowK
  | kIn | kD | kRev | kDelta | kDSave | kDeltaSave | kBits | kOut
  deriving DecidableEq

private instance : Fintype BorrowK where
  elems := {.kIn, .kD, .kRev, .kDelta, .kDSave, .kDeltaSave, .kBits, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def borrowΓ : BorrowK → Type := fun _ => Bool

/-- Finite register for the borrow-counter machine: `(slot, flag, borrow, underflow, aux)`. -/
private abbrev Borrowσ := Option Bool × Bool × Bool × Bool × Bool

private def bInitσ : Borrowσ := (none, false, false, false, false)

private def bSl : Slot Borrowσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def mkBStk (sIn sD sRev sDelta sDSave sDeltaSave sBits sOut : List Bool) :
    ∀ k : BorrowK, List (borrowΓ k)
  | .kIn => sIn
  | .kD => sD
  | .kRev => sRev
  | .kDelta => sDelta
  | .kDSave => sDSave
  | .kDeltaSave => sDeltaSave
  | .kBits => sBits
  | .kOut => sOut

private lemma bWorkSpace (v : Borrowσ) (sIn sD sRev sDelta sDSave sDeltaSave sBits sOut : List Bool) :
    storeWorkSpace BorrowK.kIn BorrowK.kOut
      (⟨v, mkBStk sIn sD sRev sDelta sDSave sDeltaSave sBits sOut⟩ : Store borrowΓ Borrowσ) =
      sD.length + sRev.length + sDelta.length + sDSave.length + sDeltaSave.length + sBits.length := by
  have hfilt : (Finset.univ.filter (fun k : BorrowK => k ≠ BorrowK.kIn ∧ k ≠ BorrowK.kOut)) =
      {.kD, .kRev, .kDelta, .kDSave, .kDeltaSave, .kBits} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mkBStk]
  omega

/-- Pop one doubled-bit pair from `kIn`: if tag = `false`, push payload onto `kRev` and keep
`flag = true`; if tag = `true`, set `flag = false`. -/
private def bPopPairAct : Action borrowΓ Borrowσ :=
  .pop .kIn (fun v o => (v.1, v.2.1, false, false, o.getD true))
    (.pop .kIn (fun v o => (o, !v.2.2.2.2, false, false, v.2.2.2.2))
      (.branch (fun v => v.2.1)
        (.push .kRev (fun v => v.1.getD false)
          (.load (fun _ => (none, true, false, false, false)) .done))
        (.load (fun _ => bInitσ) .done)))

private def bReadDoubledProg : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.load (fun _ => (none, true, false, false, false)) .done))
       (.loop (fun v => v.2.1) (.act bPopPairAct))

/-- One step of Phase 1 (trial subtraction of `kDelta` from `kD`, backing up popped bits). -/
private def bTrialStepAct : Action borrowΓ Borrowσ :=
  .pop .kDelta (fun v o => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o.getD false))
    (.push .kDeltaSave (fun v => v.2.2.2.2)
      (.pop .kD (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2))
        (.branch (fun v => v.1.isSome)
          (.push .kDSave (fun v => v.1.getD false)
            (.push .kRev (fun v => subDiff (v.1.getD false) v.2.2.2.2 v.2.2.1)
              (.load (fun v => (none, true, subBorrow (v.1.getD false) v.2.2.2.2 v.2.2.1, false, false))
                (.peek .kDelta (fun v o => (none, o.isSome, v.2.2.1, false, false)) .done))))
          (.load (fun _ => (none, false, false, true, false)) .done))))

/-- Phase 1: trial subtraction of `|δ|` bits, setting `underflow = true` iff `D < δ`. -/
private def bTrialProg : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.peek .kDelta (fun _ o => (none, o.isSome, false, false, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act bTrialStepAct))
      (.act (.peek .kD (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false)) .done)))

/-- One step of Phase 2 (borrow propagation along `kD` into `kRev`). -/
private def bBorrowPropAct : Action borrowΓ Borrowσ :=
  .pop .kD (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2))
    (.push .kRev (fun v => !(v.1.getD true))
      (.load (fun v => (none, false, !(v.1.getD true), false, false)) .done))

/-- Strip leading `false` bits from `kRev`. -/
private def bStripRevProg : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.peek .kRev (fun _ o => (none, o == some false, false, false, false)) .done))
    (.loop (fun v => v.2.1)
      (.act (.pop .kRev (fun v _ => v)
        (.peek .kRev (fun _ o => (none, o == some false, false, false, false)) .done))))

/-- One step of Case 2 subtraction `δ - D` (guaranteed `|D| ≤ |δ|`). -/
private def bRevSubAct : Action borrowΓ Borrowσ :=
  .pop .kDelta (fun v o => (v.1, v.2.1, v.2.2.1, v.2.2.2.1, o.getD false))
    (.pop .kD (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2))
      (.push .kRev (fun v => subDiff v.2.2.2.2 (v.1.getD false) v.2.2.1)
        (.load (fun v => (none, true, subBorrow v.2.2.2.2 (v.1.getD false) v.2.2.1, false, false))
          (.peek .kDelta (fun v o => (none, o.isSome, v.2.2.1, false, false)) .done))))

private def bRevSubProg : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.peek .kDelta (fun _ o => (none, o.isSome, false, false, false)) .done))
    (.loop (fun v => v.2.1) (.act bRevSubAct))

/-- Case 1 branch (`δ ≤ D`): emit `true` to `kBits`, clear backups, propagate borrow, conditionally
strip MSB zeros if `kD = []`, and rewind `kRev` back onto `kD`. -/
private def bCase1Prog : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.push .kBits (fun _ => true) .done))
    (.seq (clearStackProg BorrowK.kDSave bSl)
      (.seq (clearStackProg BorrowK.kDeltaSave bSl)
        (.seq (.loop (fun v => v.2.2.1) (.act bBorrowPropAct))
          (.seq (.act (.peek .kD (fun _ o => (none, o.isNone, false, false, false)) .done))
            (.seq (.cond (fun v => v.2.1) bStripRevProg (.act .done))
              (.seq (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl)
                (.act (.load (fun _ => bInitσ) .done))))))))

/-- Case 2 branch (`δ > D`): emit `false` to `kBits`, clear `kRev`, restore `D` and `δ`, compute
`δ - D`, strip MSB zeros, and rewind `kRev` onto `kD`. -/
private def bCase2Prog : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.push .kBits (fun _ => false) (.load (fun _ => bInitσ) .done)))
    (.seq (clearStackProg BorrowK.kRev bSl)
      (.seq (transferMapStackProg BorrowK.kDSave BorrowK.kD _root_.id bSl)
        (.seq (transferMapStackProg BorrowK.kDeltaSave BorrowK.kDelta _root_.id bSl)
          (.seq bRevSubProg
            (.seq bStripRevProg
              (.seq (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl)
                (.act (.load (fun _ => bInitσ) .done))))))))

/-- Complete single borrow-counter step on `(kD, kDelta)`. -/
private def bOneStepProg : Prog Unit borrowΓ Borrowσ :=
  .seq bTrialProg (.cond (fun v => v.2.2.2.1) bCase2Prog bCase1Prog)

/-- Emit reversed comparison bits `kBits` onto `kOut` as `listBitEnc boolBitEnc bs`. -/
private def bEmitBitsProg : Prog Unit borrowΓ Borrowσ :=
  .seq (.act (.pop .kBits bSl.set .done))
    (.loop (fun v => v.1.isSome)
      (.act (.push .kOut (fun _ => false)
        (.push .kOut (fun _ => true)
          (.push .kOut (fun v => v.1.getD false)
            (.push .kOut (fun _ => false)
              (.pop .kBits bSl.set .done)))))))

/-- Full `StackProg` for `tmBorrowCounterSeq`. -/
private def borrowSeqProg : Prog Unit borrowΓ Borrowσ :=
  -- 1. Load `D_init` from `kIn` into `kD`
  .seq bReadDoubledProg
    (.seq (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl)
      -- 2. Stream gaps `ds` from `kIn`, updating `kD` in-place
      (.seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false)) .done))
        (.seq (.loop (fun v => v.2.1)
          (.seq bReadDoubledProg
            (.seq (transferMapStackProg BorrowK.kRev BorrowK.kDelta _root_.id bSl)
              (.seq bOneStepProg
                (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false)) .done))))))
          -- 3. Emit `kBits`, separator `[true, false]`, and doubled `kD` onto `kOut`
          (.seq bEmitBitsProg
            (.seq (.act (.push .kOut (fun _ => false) (.push .kOut (fun _ => true) .done)))
              (.seq (transferMapStackProg BorrowK.kD BorrowK.kRev _root_.id bSl)
                (doublePrependProg BorrowK.kRev BorrowK.kOut rfl rfl bSl)))))))

private lemma borrowSeqProg_noPush : borrowSeqProg.noPush .kIn := by
  refine ⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨⟨⟨trivial, ⟨⟨by decide, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩,
        ⟨⟨⟨by decide, trivial⟩,
          ⟨clearStackProg_noPush _ _ _,
          ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
          ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
          ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
          ⟨⟨trivial, trivial⟩,
          ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩,
         ⟨⟨by decide, trivial⟩,
          ⟨clearStackProg_noPush _ _ _,
          ⟨clearStackProg_noPush _ _ _,
          ⟨⟨by decide, trivial⟩,
          ⟨trivial,
          ⟨⟨⟨trivial, trivial⟩, trivial⟩,
          ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       trivial⟩⟩⟩,
    ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial⟩⟩⟩⟩⟩,
    ⟨⟨by decide, ⟨by decide, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
     doublePrependProg_noPush _ _ _ (by decide) _ _ _⟩⟩⟩⟩⟩⟩⟩

private lemma borrowSeqProg_noPop : borrowSeqProg.noPop .kOut := by
  refine ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨⟨⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩,
        ⟨⟨trivial,
          ⟨clearStackProg_noPop _ _ (by decide) _,
          ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
          ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
          ⟨⟨trivial, ⟨by decide, ⟨by decide, trivial⟩⟩⟩,
          ⟨⟨trivial, ⟨by decide, trivial⟩⟩,
          ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩,
         ⟨trivial,
          ⟨clearStackProg_noPop _ _ (by decide) _,
          ⟨clearStackProg_noPop _ _ (by decide) _,
          ⟨⟨by decide, trivial⟩,
          ⟨trivial,
          ⟨⟨⟨trivial, ⟨by decide, trivial⟩⟩, trivial⟩,
          ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       trivial⟩⟩⟩,
    ⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
    ⟨trivial,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
     doublePrependProg_noPop _ _ _ (by decide) _ _ _⟩⟩⟩⟩⟩⟩⟩

/-! ### Phase Specifications for `borrowSeqProg` -/

private lemma bReadDoubled_spec (body : Unit → Prog Unit borrowΓ Borrowσ)
    (v0 : Borrowσ) (l rest sD sDelta sDSave sDeltaSave sBits sOut : List Bool) (B : ℕ)
    (hB : sD.length + l.length + sDelta.length + sDSave.length + sDeltaSave.length + sBits.length ≤ B) :
    RunsWithin BorrowK.kIn BorrowK.kOut body bReadDoubledProg
      ⟨v0, mkBStk (doubleBits l ++ [true, false] ++ rest) sD [] sDelta sDSave sDeltaSave sBits sOut⟩
      (2 * l.length + 4) 0 B
      ⟨bInitσ, mkBStk rest sD l.reverse sDelta sDSave sDeltaSave sBits sOut⟩ := by
  have hloop : ∀ (xs acc : List Bool),
      sD.length + (xs.length + acc.length) + sDelta.length + sDSave.length + sDeltaSave.length + sBits.length ≤ B →
      RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bPopPairAct))
        ⟨(none, true, false, false, false),
          mkBStk (doubleBits xs ++ [true, false] ++ rest) sD acc sDelta sDSave sDeltaSave sBits sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨bInitσ, mkBStk rest sD (xs.reverse ++ acc) sDelta sDSave sDeltaSave sBits sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let stIn : Store borrowΓ Borrowσ := ⟨(none, true, false, false, false),
        mkBStk ([true, false] ++ rest) sD acc sDelta sDSave sDeltaSave sBits sOut⟩
      let stOut : Store borrowΓ Borrowσ := ⟨bInitσ,
        mkBStk rest sD acc sDelta sDSave sDeltaSave sBits sOut⟩
      have hstep : bPopPairAct.run stIn = stOut := by
        dsimp only [bPopPairAct, Action.run, stIn]
        simp only [mkBStk, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkBStk, Function.update]
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bPopPairAct) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [bWorkSpace]; simp at hB'; omega)
          (by rw [hstep, bWorkSpace]; simp at hB'; omega)
      have r2 : RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bPopPairAct))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bWorkSpace]; simp at hB'; omega)
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hB'
      let stIn : Store borrowΓ Borrowσ := ⟨(none, true, false, false, false),
        mkBStk (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sD acc sDelta sDSave sDeltaSave sBits sOut⟩
      let stNext : Store borrowΓ Borrowσ := ⟨(none, true, false, false, false),
        mkBStk (doubleBits bs ++ [true, false] ++ rest) sD (b :: acc) sDelta sDSave sDeltaSave sBits sOut⟩
      have hstep : bPopPairAct.run stIn = stNext := by
        dsimp only [bPopPairAct, Action.run, stIn]
        simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkBStk, Function.update]
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bPopPairAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [bWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, bWorkSpace]; simp at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store borrowΓ Borrowσ :=
    ⟨v0, mkBStk (doubleBits l ++ [true, false] ++ rest) sD [] sDelta sDSave sDeltaSave sBits sOut⟩
  let s1 : Store borrowΓ Borrowσ :=
    ⟨(none, true, false, false, false),
      mkBStk (doubleBits l ++ [true, false] ++ rest) sD [] sDelta sDSave sDeltaSave sBits sOut⟩
  have r0 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act (.load (fun _ => (none, true, false, false, false)) .done))
      s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [bWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [bWorkSpace]; simp; omega)
  have rL : RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bPopPairAct))
      s1 (2 * l.length + 3) 0 B
      ⟨bInitσ, mkBStk rest sD l.reverse sDelta sDSave sDeltaSave sBits sOut⟩ := by
    simpa [s1] using hloop l [] (by simp; omega)
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma bStripRev_spec (body : Unit → Prog Unit borrowΓ Borrowσ)
    (v0 : Borrowσ) (sIn sD sDelta sDSave sDeltaSave sBits sOut : List Bool)
    (u : ℕ) (rest : List Bool) (hrest : rest.head? ≠ some false)
    (B : ℕ) (hB : sD.length + (u + rest.length) + sDelta.length + sDSave.length + sDeltaSave.length + sBits.length ≤ B) :
    RunsWithin BorrowK.kIn BorrowK.kOut body bStripRevProg
      ⟨v0, mkBStk sIn sD (List.replicate u false ++ rest) sDelta sDSave sDeltaSave sBits sOut⟩
      (2 * u + 2) 0 B
      ⟨bInitσ, mkBStk sIn sD rest sDelta sDSave sDeltaSave sBits sOut⟩ := by
  have hrest_beq : (rest.head? == some false) = false := by
    cases h : rest.head? with
    | none => rfl
    | some b =>
      cases b with
      | false => exact absurd h hrest
      | true => rfl
  let stepAct : Action borrowΓ Borrowσ :=
    .pop .kRev (fun v _ => v) (.peek .kRev (fun _ o => (none, o == some false, false, false, false)) .done)
  have hloop : ∀ k : ℕ, k ≤ u →
      RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act stepAct))
        ⟨(none, ((List.replicate k false ++ rest).head? == some false), false, false, false),
          mkBStk sIn sD (List.replicate k false ++ rest) sDelta sDSave sDeltaSave sBits sOut⟩
        (2 * k + 1) 0 B
        ⟨bInitσ, mkBStk sIn sD rest sDelta sDSave sDeltaSave sBits sOut⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.replicate_zero, List.nil_append, hrest_beq]
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [bWorkSpace]; omega)
    | succ k ih =>
      intro hk
      have hhead : ((List.replicate (k + 1) false ++ rest).head? == some false) = true := by
        simp [List.replicate_succ]
      let stIn : Store borrowΓ Borrowσ :=
        ⟨(none, true, false, false, false),
          mkBStk sIn sD (false :: (List.replicate k false ++ rest)) sDelta sDSave sDeltaSave sBits sOut⟩
      let stNext : Store borrowΓ Borrowσ :=
        ⟨(none, ((List.replicate k false ++ rest).head? == some false), false, false, false),
          mkBStk sIn sD (List.replicate k false ++ rest) sDelta sDSave sDeltaSave sBits sOut⟩
      have hstep : stepAct.run stIn = stNext := by
        dsimp only [stepAct, Action.run, stIn]
        simp only [mkBStk, Function.update_self, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [mkBStk, Function.update]
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act stepAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn
          (by rw [bWorkSpace]; simp; omega)
          (by rw [hstep, bWorkSpace]; simp; omega)
      have rRest := ih (by omega)
      have hcomb := RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest
      simpa [List.replicate_succ, hhead, stIn] using hcomb.mono (by omega) (by simp) (by simp)
  let s0 : Store borrowΓ Borrowσ :=
    ⟨v0, mkBStk sIn sD (List.replicate u false ++ rest) sDelta sDSave sDeltaSave sBits sOut⟩
  let s1 : Store borrowΓ Borrowσ :=
    ⟨(none, ((List.replicate u false ++ rest).head? == some false), false, false, false),
      mkBStk sIn sD (List.replicate u false ++ rest) sDelta sDSave sDeltaSave sBits sOut⟩
  have r0 : RunsWithin BorrowK.kIn BorrowK.kOut body
      (.act (.peek .kRev (fun _ o => (none, o == some false, false, false, false)) .done))
      s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [bWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [bWorkSpace]; simp; omega)
  exact (r0.seq (hloop u le_rfl)).mono (by omega) (by simp) (by simp)

private lemma bBorrowPropLoop_spec (body : Unit → Prog Unit borrowΓ Borrowσ)
    (sIn sRev sDelta sDSave sDeltaSave sBits sOut : List Bool)
    (k : ℕ) (tail : List Bool) (B : ℕ)
    (hB : (k + 1 + tail.length) + sRev.length + sDelta.length + sDSave.length + sDeltaSave.length + sBits.length ≤ B) :
    RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.2.1) (.act bBorrowPropAct))
      ⟨(none, false, true, false, false),
        mkBStk sIn (List.replicate k false ++ (true :: tail)) sRev sDelta sDSave sDeltaSave sBits sOut⟩
      (2 * (k + 1) + 1) 0 B
      ⟨bInitσ, mkBStk sIn tail (false :: List.replicate k true ++ sRev) sDelta sDSave sDeltaSave sBits sOut⟩ := by
  induction k generalizing sRev with
  | zero =>
    let stIn : Store borrowΓ Borrowσ :=
      ⟨(none, false, true, false, false), mkBStk sIn (true :: tail) sRev sDelta sDSave sDeltaSave sBits sOut⟩
    let stOut : Store borrowΓ Borrowσ :=
      ⟨bInitσ, mkBStk sIn tail (false :: sRev) sDelta sDSave sDeltaSave sBits sOut⟩
    have hstep : bBorrowPropAct.run stIn = stOut := by
      dsimp only [bBorrowPropAct, Action.run, stIn]
      simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [mkBStk, Function.update]
    have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bBorrowPropAct) stIn 1 0 B stOut := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [bWorkSpace]; simp; omega)
        (by rw [hstep, bWorkSpace]; simp; omega)
    have r2 : RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.2.1) (.act bBorrowPropAct))
        stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bWorkSpace]; simp; omega)
    simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | succ k ih =>
    let stIn : Store borrowΓ Borrowσ :=
      ⟨(none, false, true, false, false),
        mkBStk sIn (false :: (List.replicate k false ++ (true :: tail))) sRev sDelta sDSave sDeltaSave sBits sOut⟩
    let stNext : Store borrowΓ Borrowσ :=
      ⟨(none, false, true, false, false),
        mkBStk sIn (List.replicate k false ++ (true :: tail)) (true :: sRev) sDelta sDSave sDeltaSave sBits sOut⟩
    have hstep : bBorrowPropAct.run stIn = stNext := by
      dsimp only [bBorrowPropAct, Action.run, stIn]
      simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [mkBStk, Function.update]
    have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bBorrowPropAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [bWorkSpace]; simp; omega)
        (by rw [hstep, bWorkSpace]; simp; omega)
    have rRest := ih (true :: sRev) (by simp; omega)
    have hrep : false :: List.replicate k true ++ (true :: sRev) =
        false :: List.replicate (k + 1) true ++ sRev := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep] at rRest
    simpa [List.replicate_succ, List.cons_append, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma bTrialLoop_ge (body : Unit → Prog Unit borrowΓ Borrowσ)
    (sIn sBits sOut : List Bool)
    (δ D_lo D_hi accRev accDSave accDeltaSave : List Bool) (b : Bool)
    (hlen : D_lo.length = δ.length) (B : ℕ)
    (hB : (D_lo.length + D_hi.length) + accRev.length + δ.length +
      accDSave.length + accDeltaSave.length + sBits.length + δ.length ≤ B) :
    ∃ (diff : List Bool) (b' : Bool),
      diff.length = δ.length ∧
      bitsVal D_lo + 2 ^ δ.length * (if b' then 1 else 0) =
        bitsVal δ + (if b then 1 else 0) + bitsVal diff ∧
      RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bTrialStepAct))
        ⟨(none, δ.head?.isSome, b, false, false),
          mkBStk sIn (D_lo ++ D_hi) accRev δ accDSave accDeltaSave sBits sOut⟩
        (2 * δ.length + 1) 0 B
        ⟨(none, false, b', false, false),
          mkBStk sIn D_hi (diff.reverse ++ accRev) [] (D_lo.reverse ++ accDSave)
            (δ.reverse ++ accDeltaSave) sBits sOut⟩ := by
  induction δ generalizing D_lo accRev accDSave accDeltaSave b with
  | nil =>
    cases D_lo with
    | nil =>
      refine ⟨[], b, rfl, by simp [bitsVal], ?_⟩
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
        (by rw [bWorkSpace]; simp at hB ⊢; omega)
    | cons _ _ => simp at hlen
  | cons bδ bs ih =>
    cases D_lo with
    | nil => simp at hlen
    | cons bd ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let db := subDiff bd bδ b
      let b1 := subBorrow bd bδ b
      let stIn : Store borrowΓ Borrowσ :=
        ⟨(none, true, b, false, false),
          mkBStk sIn (bd :: (ds ++ D_hi)) accRev (bδ :: bs) accDSave accDeltaSave sBits sOut⟩
      let stNext : Store borrowΓ Borrowσ :=
        ⟨(none, bs.head?.isSome, b1, false, false),
          mkBStk sIn (ds ++ D_hi) (db :: accRev) bs (bd :: accDSave) (bδ :: accDeltaSave) sBits sOut⟩
      have hstep : bTrialStepAct.run stIn = stNext := by
        dsimp only [bTrialStepAct, Action.run, stIn]
        simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some,
          Function.update_self, Function.update_of_ne (by decide : BorrowK.kDeltaSave ≠ BorrowK.kDelta),
          Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDeltaSave),
          Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDelta),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kRev),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kDSave),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kD),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kDeltaSave),
          Option.isSome_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkBStk, Function.update, db]
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bTrialStepAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn
          (by rw [bWorkSpace]; simp at hB ⊢; omega)
          (by rw [hstep, bWorkSpace]; simp at hB ⊢; omega)
      rcases ih ds (db :: accRev) (bd :: accDSave) (bδ :: accDeltaSave) b1 hlen
          (by simp at hB ⊢; omega) with ⟨diff', b', hdiff_len, hval, rRest⟩
      refine ⟨db :: diff', b', by simp [hdiff_len], ?_, ?_⟩
      · have hbit := sub_bit_exact bd bδ b
        simp only [bitsVal, List.length_cons, pow_succ]
        dsimp only [db, b1] at hbit hval ⊢
        linarith
      · have hr1 : diff'.reverse ++ (db :: accRev) = (db :: diff').reverse ++ accRev := by
          simp [List.reverse_cons, List.append_assoc]
        have hr2 : ds.reverse ++ (bd :: accDSave) = (bd :: ds).reverse ++ accDSave := by
          simp [List.reverse_cons, List.append_assoc]
        have hr3 : bs.reverse ++ (bδ :: accDeltaSave) = (bδ :: bs).reverse ++ accDeltaSave := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hr1, hr2, hr3] at rRest
        simpa [List.cons_append, stIn] using
          (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
            (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma bTrialLoop_lt (body : Unit → Prog Unit borrowΓ Borrowσ)
    (sIn sBits sOut : List Bool)
    (D δ_lo : List Bool) (bδ : Bool) (δ_hi accRev accDSave accDeltaSave : List Bool) (b : Bool)
    (hlen : δ_lo.length = D.length) (B : ℕ)
    (hB : D.length + accRev.length + (δ_lo.length + 1 + δ_hi.length) +
      accDSave.length + accDeltaSave.length + sBits.length + D.length ≤ B) :
    ∃ (diff : List Bool),
      diff.length = D.length ∧
      RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bTrialStepAct))
        ⟨(none, true, b, false, false),
          mkBStk sIn D accRev (δ_lo ++ (bδ :: δ_hi)) accDSave accDeltaSave sBits sOut⟩
        (2 * D.length + 3) 0 B
        ⟨(none, false, false, true, false),
          mkBStk sIn [] (diff.reverse ++ accRev) δ_hi (D.reverse ++ accDSave)
            ((δ_lo ++ [bδ]).reverse ++ accDeltaSave) sBits sOut⟩ := by
  induction D generalizing δ_lo accRev accDSave accDeltaSave b with
  | nil =>
    cases δ_lo with
    | nil =>
      let stIn : Store borrowΓ Borrowσ :=
        ⟨(none, true, b, false, false),
          mkBStk sIn [] accRev (bδ :: δ_hi) accDSave accDeltaSave sBits sOut⟩
      let stOut : Store borrowΓ Borrowσ :=
        ⟨(none, false, false, true, false),
          mkBStk sIn [] accRev δ_hi accDSave (bδ :: accDeltaSave) sBits sOut⟩
      have hstep : bTrialStepAct.run stIn = stOut := by
        dsimp only [bTrialStepAct, Action.run, stIn]
        simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some,
          Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDeltaSave),
          Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDelta),
          List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkBStk, Function.update]
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bTrialStepAct) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn
          (by rw [bWorkSpace]; simp at hB ⊢; omega)
          (by rw [hstep, bWorkSpace]; simp at hB ⊢; omega)
      have r2 : RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bTrialStepAct))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bWorkSpace]; simp at hB ⊢; omega)
      refine ⟨[], rfl, ?_⟩
      simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons _ _ => simp at hlen
  | cons bd ds ih =>
    cases δ_lo with
    | nil => simp at hlen
    | cons bδ0 bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let db := subDiff bd bδ0 b
      let b1 := subBorrow bd bδ0 b
      let stIn : Store borrowΓ Borrowσ :=
        ⟨(none, true, b, false, false),
          mkBStk sIn (bd :: ds) accRev (bδ0 :: (bs ++ (bδ :: δ_hi))) accDSave accDeltaSave sBits sOut⟩
      let stNext : Store borrowΓ Borrowσ :=
        ⟨(none, true, b1, false, false),
          mkBStk sIn ds (db :: accRev) (bs ++ (bδ :: δ_hi)) (bd :: accDSave) (bδ0 :: accDeltaSave) sBits sOut⟩
      have hhead_ne : (bs ++ (bδ :: δ_hi)).head?.isSome = true := by cases bs <;> simp
      have hstep : bTrialStepAct.run stIn = stNext := by
        dsimp only [bTrialStepAct, Action.run, stIn]
        simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some,
          Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDeltaSave),
          Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDelta),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kRev),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kDSave),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kD),
          Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kDeltaSave),
          Function.update_self, Option.isSome_some, hhead_ne]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkBStk, Function.update, db]
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bTrialStepAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn
          (by rw [bWorkSpace]; simp at hB ⊢; omega)
          (by rw [hstep, bWorkSpace]; simp at hB ⊢; omega)
      rcases ih bs (db :: accRev) (bd :: accDSave) (bδ0 :: accDeltaSave) b1 hlen
          (by simp at hB ⊢; omega) with ⟨diff', hdiff_len, rRest⟩
      refine ⟨db :: diff', by simp [hdiff_len], ?_⟩
      have hr1 : diff'.reverse ++ (db :: accRev) = (db :: diff').reverse ++ accRev := by
        simp [List.reverse_cons, List.append_assoc]
      have hr2 : ds.reverse ++ (bd :: accDSave) = (bd :: ds).reverse ++ accDSave := by
        simp [List.reverse_cons, List.append_assoc]
      have hr3 : (bs ++ [bδ]).reverse ++ (bδ0 :: accDeltaSave) =
          (bδ0 :: bs ++ [bδ]).reverse ++ accDeltaSave := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hr1, hr2, hr3] at rRest
      simpa [List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma bRevSubLoop_spec (body : Unit → Prog Unit borrowΓ Borrowσ)
    (sIn sBits sOut : List Bool)
    (δ D accRev : List Bool) (b : Bool) (hlen : D.length ≤ δ.length) (B : ℕ)
    (hB : D.length + accRev.length + δ.length + sBits.length ≤ B) :
    ∃ (diff : List Bool) (b' : Bool),
      diff.length = δ.length ∧
      bitsVal δ + 2 ^ δ.length * (if b' then 1 else 0) =
        bitsVal D + (if b then 1 else 0) + bitsVal diff ∧
      RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.2.1) (.act bRevSubAct))
        ⟨(none, δ.head?.isSome, b, false, false),
          mkBStk sIn D accRev δ [] [] sBits sOut⟩
        (2 * δ.length + 1) 0 B
        ⟨(none, false, b', false, false),
          mkBStk sIn [] (diff.reverse ++ accRev) [] [] [] sBits sOut⟩ := by
  induction δ generalizing D accRev b with
  | nil =>
    cases D with
    | nil =>
      refine ⟨[], b, rfl, by simp [bitsVal], ?_⟩
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl
        (by rw [bWorkSpace]; simp at hB ⊢; omega)
    | cons _ _ => simp at hlen
  | cons bδ bs ih =>
    let bd := D.head?.getD false
    let dtail := D.tail
    let db := subDiff bδ bd b
    let b1 := subBorrow bδ bd b
    let stIn : Store borrowΓ Borrowσ :=
      ⟨(none, true, b, false, false), mkBStk sIn D accRev (bδ :: bs) [] [] sBits sOut⟩
    let stNext : Store borrowΓ Borrowσ :=
      ⟨(none, bs.head?.isSome, b1, false, false),
        mkBStk sIn dtail (db :: accRev) bs [] [] sBits sOut⟩
    have hstep : bRevSubAct.run stIn = stNext := by
      dsimp only [bRevSubAct, Action.run, stIn]
      simp only [mkBStk, List.head?_cons, List.tail_cons, Option.getD_some,
        Function.update_of_ne (by decide : BorrowK.kD ≠ BorrowK.kDelta),
        Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kRev),
        Function.update_of_ne (by decide : BorrowK.kDelta ≠ BorrowK.kD),
        Function.update_self]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkBStk, Function.update, bd, dtail, db]
    have hdtail_len : dtail.length ≤ bs.length := by
      cases D with
      | nil => simp [dtail]
      | cons _ _ => simp [dtail] at hlen ⊢; omega
    have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act bRevSubAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn
        (by rw [bWorkSpace]; simp at hB ⊢; omega)
        (by rw [hstep, bWorkSpace]; simp at hB ⊢; cases D <;> simp [dtail] at hB ⊢ <;> omega)
    rcases ih dtail (db :: accRev) b1 hdtail_len
        (by cases D <;> simp [dtail] at hB ⊢ <;> omega) with ⟨diff', b', hdiff_len, hval, rRest⟩
    refine ⟨db :: diff', b', by simp [hdiff_len], ?_, ?_⟩
    · have hbit := sub_bit_exact bδ bd b
      have hDval : bitsVal D = (if bd then 1 else 0) + 2 * bitsVal dtail := by
        cases hD : D with
        | nil => simp [bd, dtail, hD, bitsVal]
        | cons x xs => simp [bd, dtail, hD, bitsVal]
      simp only [bitsVal, List.length_cons, pow_succ]
      rw [hDval]
      dsimp only [db, b1] at hbit hval ⊢
      linarith
    · have hr1 : diff'.reverse ++ (db :: accRev) = (db :: diff').reverse ++ accRev := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hr1] at rRest
      simpa [stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-! ### Amortized Single-Step Specification (`bOneStep_amortized`) -/

/-- One borrow-counter step on `(D, δ)` executes `bOneStepProg` in amortized time
`stepT + Ψ(D') ≤ Ψ(D) + 104 * (|δ| + 1)` (with `C₁ = 26`) via
`PrimeMTM.amortized_borrow_case1_bound` and `PrimeMTM.amortized_borrow_case2_bound`! -/
private lemma bOneStep_amortized (body : Unit → Prog Unit borrowΓ Borrowσ)
    (sIn sBits sOut : List Bool) (D δ : ℕ) (B : ℕ)
    (hB : 3 * max (scNatEnc D).length (scNatEnc δ).length + (sBits.length + 1) ≤ B) :
    ∃ stepT : ℕ,
      stepT + (4 * (scNatEnc δ).length + 8) + borrowPot 28 (borrowStep D δ).2 ≤
        borrowPot 28 D + 112 * ((scNatEnc δ).length + 1) ∧
      RunsWithin BorrowK.kIn BorrowK.kOut body bOneStepProg
        ⟨bInitσ, mkBStk sIn (scNatEnc D) [] (scNatEnc δ) [] [] sBits sOut⟩
        stepT 0 B
        ⟨bInitσ, mkBStk sIn (scNatEnc (borrowStep D δ).2) [] [] [] []
          ((borrowStep D δ).1 :: sBits) sOut⟩ := by
  set lD := scNatEnc D
  set lδ := scNatEnc δ
  have hD_str : isStripped lD := isStripped_natEnc D
  have hδ_str : isStripped lδ := isStripped_natEnc δ
  have hD_val : bitsVal lD = D := bitsVal_natEnc D
  have hδ_val : bitsVal lδ = δ := bitsVal_natEnc δ
  -- Helper to rewrite `clearStackProg` and `transferMapStackProg` cleanly on `mkBStk`
  by_cases hlen : lδ.length ≤ lD.length
  · -- Split `lD = D_lo ++ D_hi` with `D_lo.length = lδ.length`
    set D_lo := lD.take lδ.length
    set D_hi := lD.drop lδ.length
    have hD_split : lD = D_lo ++ D_hi := (List.take_append_drop lδ.length lD).symm
    have hDlo_len : D_lo.length = lδ.length := by simp [D_lo, hlen]
    have hDhi_len : D_lo.length + D_hi.length = lD.length := by
      have := congrArg List.length hD_split; rw [List.length_append] at this; omega
    -- Phase 1: `bTrialProg`
    let s0 : Store borrowΓ Borrowσ := ⟨bInitσ, mkBStk sIn lD [] lδ [] [] sBits sOut⟩
    let s1 : Store borrowΓ Borrowσ :=
      ⟨(none, lδ.head?.isSome, false, false, false), mkBStk sIn (D_lo ++ D_hi) [] lδ [] [] sBits sOut⟩
    have rP1a : RunsWithin BorrowK.kIn BorrowK.kOut body
        (.act (.peek .kDelta (fun _ o => (none, o.isSome, false, false, false)) .done))
        s0 1 0 B s1 := by
      have hrun : (Action.peek BorrowK.kDelta (fun _ o => (none, o.isSome, false, false, false)) .done).run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [s0, mkBStk, hD_split]
      rw [← hrun]
      exact RunsWithin.act_le _ s0 (by rw [bWorkSpace]; simp; omega)
        (by rw [hrun, bWorkSpace]; simp; omega)
    rcases bTrialLoop_ge body sIn sBits sOut lδ D_lo D_hi [] [] [] false hDlo_len B
        (by simp; omega) with ⟨diff, b1, hdiff_len, hdiff_val, rP1b⟩
    simp only [List.append_nil] at rP1b
    let uf : Bool := b1 && D_hi.head?.isNone
    let s2 : Store borrowΓ Borrowσ :=
      ⟨(none, false, b1, false, false),
        mkBStk sIn D_hi diff.reverse [] D_lo.reverse lδ.reverse sBits sOut⟩
    let s3 : Store borrowΓ Borrowσ :=
      ⟨(none, false, b1, uf, false),
        mkBStk sIn D_hi diff.reverse [] D_lo.reverse lδ.reverse sBits sOut⟩
    have rP1c : RunsWithin BorrowK.kIn BorrowK.kOut body
        (.act (.peek .kD (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false)) .done))
        s2 1 0 B s3 := by
      have hrun : (Action.peek BorrowK.kD
          (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false)) .done).run s2 = s3 := by
        simp [Action.run, s2, s3, mkBStk, uf]
      rw [← hrun]
      exact RunsWithin.act_le _ s2 (by rw [bWorkSpace]; simp [hdiff_len]; omega)
        (by rw [hrun, bWorkSpace]; simp [hdiff_len]; omega)
    have rTrial : RunsWithin BorrowK.kIn BorrowK.kOut body bTrialProg s0 (2 * lδ.length + 3) 0 B s3 :=
      (rP1a.seq (rP1b.seq rP1c)).mono (by omega) (by simp) (by simp)
    -- Split on `uf`!
    cases huf : uf with
    | false =>
      -- CASE 1: `δ ≤ D`!
      have hδleD : δ ≤ D := by
        have hDval_split : D = bitsVal D_lo + 2 ^ lδ.length * bitsVal D_hi := by
          rw [← hD_val, hD_split, bitsVal_append, hDlo_len]
        cases hb1 : b1 with
        | false =>
          simp only [hb1, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hdiff_val
          omega
        | true =>
          have hDhi_ne : D_hi ≠ [] := by
            intro hnil
            simp [uf, hb1, hnil] at huf
          have hDhi_pos : 0 < bitsVal D_hi :=
            bitsVal_pos_of_isStripped (isStripped_drop lD lδ.length hD_str) hDhi_ne
          have hδlt : δ < 2 ^ lδ.length := by rw [← hδ_val]; exact bitsVal_lt_two_pow lδ
          have : 2 ^ lδ.length ≤ 2 ^ lδ.length * bitsVal D_hi := Nat.le_mul_of_pos_right _ hDhi_pos
          omega
      have hstep_eq : borrowStep D δ = (true, D - δ) := by simp [borrowStep, hδleD]
      -- Push `true` onto `kBits`
      let s4 : Store borrowΓ Borrowσ :=
        ⟨(none, false, b1, false, false),
          mkBStk sIn D_hi diff.reverse [] D_lo.reverse lδ.reverse (true :: sBits) sOut⟩
      have rc1 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.push .kBits (fun _ => true) .done)) s3 1 0 B s4 := by
        have hrun : (Action.push BorrowK.kBits (fun _ => true) .done).run s3 = s4 := by
          refine (Store.mk.injEq ..).mpr ⟨by simp [s3, huf], ?_⟩
          funext k; cases k <;> simp [s3, mkBStk, Function.update]
        rw [← hrun]
        exact RunsWithin.act_le _ s3
          (by rw [bWorkSpace]; simp [hdiff_len]; omega)
          (by rw [hrun, bWorkSpace]; simp [hdiff_len]; omega)
      -- Clear `kDSave`
      let s5 : Store borrowΓ Borrowσ :=
        ⟨(none, false, b1, false, false),
          mkBStk sIn D_hi diff.reverse [] [] lδ.reverse (true :: sBits) sOut⟩
      have rc2 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (clearStackProg BorrowK.kDSave bSl) s4 (2 * lδ.length + 2) 0 B s5 := by
        have hr := clearStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kDSave bSl s4
        have hl : (s4.stk BorrowK.kDSave).length = lδ.length := by simp [s4, mkBStk, hDlo_len]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s4 ≤ B := by
          rw [bWorkSpace]; simp [hdiff_len]; omega
        rw [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s4, mkBStk, Function.update]
      -- Clear `kDeltaSave`
      let s6 : Store borrowΓ Borrowσ :=
        ⟨(none, false, b1, false, false),
          mkBStk sIn D_hi diff.reverse [] [] [] (true :: sBits) sOut⟩
      have rc3 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (clearStackProg BorrowK.kDeltaSave bSl) s5 (2 * lδ.length + 2) 0 B s6 := by
        have hr := clearStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kDeltaSave bSl s5
        have hl : (s5.stk BorrowK.kDeltaSave).length = lδ.length := by simp [s5, mkBStk]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s5 ≤ B := by
          rw [bWorkSpace]; simp [hdiff_len]; omega
        rw [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5, mkBStk, Function.update]
      -- Borrow propagation + conditional strip + rewind
      have hRest : ∃ (t u : ℕ),
          zeroCount (scNatEnc (D - δ)) + t ≤ zeroCount lD + (lδ.length + 1) + 2 ∧
          (scNatEnc (D - δ)).length + u ≤ lD.length ∧
          RunsWithin BorrowK.kIn BorrowK.kOut body
            (.seq (.loop (fun v => v.2.2.1) (.act bBorrowPropAct))
              (.seq (.act (.peek .kD (fun _ o => (none, o.isNone, false, false, false)) .done))
                (.seq (.cond (fun v => v.2.1) bStripRevProg (.act .done))
                  (.seq (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl)
                    (.act (.load (fun _ => bInitσ) .done))))))
            s6 (2 * lδ.length + 4 * t + 2 * u + 10) 0 B
            ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩ := by
        cases hb1 : b1 with
        | false =>
          -- `t = 0`: no borrow propagation!
          have hdiff_val' : bitsVal D_lo = δ + bitsVal diff := by
            simp only [hb1, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hdiff_val
            omega
          let s7 : Store borrowΓ Borrowσ :=
            ⟨bInitσ, mkBStk sIn D_hi diff.reverse [] [] [] (true :: sBits) sOut⟩
          have rbp : RunsWithin BorrowK.kIn BorrowK.kOut body
              (.loop (fun v => v.2.2.1) (.act bBorrowPropAct)) s6 1 0 B s7 := by
            have hs6 : s6 = s7 := by simp [s6, s7, hb1, bInitσ]
            rw [hs6]
            exact (RunsWithin.loop_false rfl).mono le_rfl le_rfl
              (by rw [bWorkSpace]; simp [hdiff_len]; omega)
          let s8 : Store borrowΓ Borrowσ :=
            ⟨(none, D_hi.head?.isNone, false, false, false),
              mkBStk sIn D_hi diff.reverse [] [] [] (true :: sBits) sOut⟩
          have rpk : RunsWithin BorrowK.kIn BorrowK.kOut body
              (.act (.peek .kD (fun _ o => (none, o.isNone, false, false, false)) .done)) s7 1 0 B s8 :=
            RunsWithin.act_le _ s7 (by rw [bWorkSpace]; simp [hdiff_len]; omega)
              (by dsimp only [Action.run, s7]; rw [bWorkSpace]; simp [hdiff_len]; omega)
          cases hDhi : D_hi with
          | nil =>
            -- `kD = []`: strip `u` leading `false`s from `diff.reverse`!
            rcases stripRev_length_add diff.reverse with ⟨u, hu_eq⟩
            have hstripped_eq : (stripRev diff.reverse).reverse = scNatEnc (D - δ) := by
              rw [stripRev_reverse_eq_natEnc, List.reverse_reverse]
              have hD_eq : D = bitsVal D_lo := by rw [← hD_val, hD_split, hDhi]; simp
              congr 1; omega
            have hlen_u : u + (stripRev diff.reverse).length = lδ.length := by
              have := congrArg List.length hu_eq; simp [hdiff_len] at this; omega
            have hD_len_eq : lD.length = lδ.length := by rw [← hDhi_len, hDhi]; simp [hDlo_len]
            have hhead_ne : (stripRev diff.reverse).head? ≠ some false := by
              intro hh
              have hlast : (stripRev diff.reverse).reverse.getLast? = some false := by
                rw [List.getLast?_reverse]; exact hh
              exact isStripped_stripRev diff.reverse hlast
            let s9 : Store borrowΓ Borrowσ :=
              ⟨bInitσ, mkBStk sIn [] (stripRev diff.reverse) [] [] [] (true :: sBits) sOut⟩
            have rstr : RunsWithin BorrowK.kIn BorrowK.kOut body bStripRevProg s8 (2 * u + 2) 0 B s9 := by
              have hr := bStripRev_spec body (none, true, false, false, false)
                sIn [] [] [] [] (true :: sBits) sOut u (stripRev diff.reverse) hhead_ne B
                (by simp [hlen_u]; omega)
              simpa [s8, s9, hDhi, ← hu_eq] using hr
            have rcond : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.cond (fun v => v.2.1) bStripRevProg (.act .done)) s8 (2 * u + 3) 0 B s9 :=
              RunsWithin.cond_true (by simp [s8, hDhi]) rstr
            let s10 : Store borrowΓ Borrowσ :=
              ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩
            have rrw : RunsWithin BorrowK.kIn BorrowK.kOut body
                (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s9
                (2 * (stripRev diff.reverse).length + 2) 0 B s10 := by
              have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
                BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s9
              have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
                  BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
              have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s9 ≤ B := by
                rw [bWorkSpace]; simp; omega
              simp only [hcond, ↓reduceIte, add_zero] at hr
              refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
              funext k; cases k <;> simp [s9, mkBStk, Function.update, hstripped_eq]
            have rrst : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.act (.load (fun _ => bInitσ) .done)) s10 1 0 B s10 :=
              RunsWithin.act_le _ s10
                (by rw [bWorkSpace]; simp [← hstripped_eq]; omega)
                (by dsimp only [Action.run, s10]; rw [bWorkSpace]; simp [← hstripped_eq]; omega)
            refine ⟨0, u, ?_, ?_, ?_⟩
            · rw [← hstripped_eq, zeroCount_reverse]
              have hz := zeroCount_le_length (stripRev diff.reverse)
              omega
            · rw [← hstripped_eq, List.length_reverse]; omega
            · exact (rbp.seq (rpk.seq (rcond.seq (rrw.seq rrst)))).mono (by omega) (by simp) (by simp)
          | cons hd hds =>
            -- `kD ≠ []`: `u = 0`, no stripping!
            have hDhi_str : isStripped (hd :: hds) := by
              rw [← hDhi]; exact isStripped_drop lD lδ.length hD_str
            have hres_eq : diff ++ (hd :: hds) = scNatEnc (D - δ) := by
              refine eq_natEnc_of_isStripped (isStripped_append_of_ne_nil diff _ (by simp) hDhi_str) ?_
              rw [bitsVal_append, hdiff_len]
              have hD_eq : D = bitsVal D_lo + 2 ^ lδ.length * bitsVal (hd :: hds) := by
                rw [← hD_val, hD_split, hDhi, bitsVal_append, hDlo_len]
              omega
            let s9 : Store borrowΓ Borrowσ :=
              ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩
            have rcond : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.cond (fun v => v.2.1) bStripRevProg (.act .done)) s8 2 0 B s8 :=
              RunsWithin.cond_false (by simp [s8, hDhi])
                (RunsWithin.act_le .done s8 (by rw [bWorkSpace]; simp [hdiff_len]; omega)
                  (by dsimp only [Action.run, s8]; rw [bWorkSpace]; simp [hdiff_len]; omega))
            have rrw : RunsWithin BorrowK.kIn BorrowK.kOut body
                (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s8
                (2 * lδ.length + 2) 0 B s9 := by
              have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
                BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s8
              have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
                  BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
              have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s8 ≤ B := by
                rw [bWorkSpace]; simp [hdiff_len]; omega
              have hl : (s8.stk BorrowK.kRev).length = lδ.length := by simp [s8, mkBStk, hdiff_len]
              simp only [hcond, ↓reduceIte, add_zero, hl] at hr
              refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws)
                ((Store.mk.injEq ..).mpr ⟨by simp [s8, hDhi, bSl, bInitσ], ?_⟩)
              funext k; cases k <;> simp [s8, mkBStk, Function.update, hDhi, hres_eq]
            have hDhi_cons_len : hds.length + 1 = D_hi.length := by
              have := congrArg List.length hDhi; simp at this; omega
            have rrst : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.act (.load (fun _ => bInitσ) .done)) s9 1 0 B s9 :=
              RunsWithin.act_le _ s9
                (by rw [bWorkSpace]; simp [← hres_eq, hdiff_len]; omega)
                (by dsimp only [Action.run, s9]; rw [bWorkSpace]; simp [← hres_eq, hdiff_len]; omega)
            refine ⟨0, 0, ?_, ?_, ?_⟩
            · rw [← hres_eq, zeroCount_append, hD_split, hDhi, zeroCount_append]
              have hz := zeroCount_le_length diff
              omega
            · rw [← hres_eq, List.length_append, hdiff_len, ← hDhi]; omega
            · exact (rbp.seq (rpk.seq (rcond.seq (rrw.seq rrst)))).mono (by omega) (by simp) (by simp)
        | true =>
          -- `b1 = true`, so `D_hi ≠ []` (since `uf = false`), hence `D_hi = replicate k false ++ (true :: tail)`!
          have hDhi_ne : D_hi ≠ [] := by intro hnil; simp [uf, hb1, hnil] at huf
          rcases exists_first_true_of_isStripped (isStripped_drop lD lδ.length hD_str) hDhi_ne with
            ⟨k, tail, hDhi_eq⟩
          change D_hi = List.replicate k false ++ (true :: tail) at hDhi_eq
          have hDhi_len' : k + 1 + tail.length = D_hi.length := by
            have := congrArg List.length hDhi_eq; simp at this; omega
          have hdiff_val' : bitsVal D_lo + 2 ^ lδ.length = δ + bitsVal diff := by
            simp only [hb1, ↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at hdiff_val; omega
          have hDhi_val : bitsVal D_hi = 2 ^ k + 2 ^ (k + 1) * bitsVal tail := by
            rw [hDhi_eq, bitsVal_append]
            simp [bitsVal_replicate_false, bitsVal, pow_succ]
            ring
          have hmid_val : bitsVal (diff ++ List.replicate k true ++ [false]) +
              2 ^ (lδ.length + k + 1) * bitsVal tail = D - δ := by
            have hD_eq : D = bitsVal D_lo + 2 ^ lδ.length * (2 ^ k + 2 ^ (k + 1) * bitsVal tail) := by
              rw [← hD_val, hD_split, bitsVal_append, hDlo_len, hDhi_val]
            rw [bitsVal_append, bitsVal_append, hdiff_len, List.length_append, hdiff_len,
              List.length_replicate]
            have hrt := bitsVal_replicate_true k
            simp only [bitsVal, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
            have hpow : 2 ^ lδ.length * 2 ^ (k + 1) = 2 ^ (lδ.length + k + 1) := by
              rw [← pow_add, Nat.add_assoc]
            have hmul : 2 ^ lδ.length * (bitsVal (List.replicate k true) + 1) = 2 ^ lδ.length * 2 ^ k := by
              rw [hrt]
            have hdist : 2 ^ lδ.length * (bitsVal (List.replicate k true) + 1) =
                2 ^ lδ.length * bitsVal (List.replicate k true) + 2 ^ lδ.length := by ring
            have hdist2 : 2 ^ lδ.length * (2 ^ k + 2 ^ (k + 1) * bitsVal tail) =
                2 ^ lδ.length * 2 ^ k + 2 ^ (lδ.length + k + 1) * bitsVal tail := by
              rw [mul_add, ← mul_assoc, hpow]
            omega
          let revMid : List Bool := false :: List.replicate k true ++ diff.reverse
          have hrevMid_rev : revMid.reverse = diff ++ List.replicate k true ++ [false] := by
            simp [revMid, List.reverse_cons, List.append_assoc]
          have hrevMid_len : revMid.length = lδ.length + (k + 1) := by
            simp [revMid, hdiff_len]; omega
          let s7 : Store borrowΓ Borrowσ :=
            ⟨bInitσ, mkBStk sIn tail revMid [] [] [] (true :: sBits) sOut⟩
          have rbp : RunsWithin BorrowK.kIn BorrowK.kOut body
              (.loop (fun v => v.2.2.1) (.act bBorrowPropAct)) s6 (2 * (k + 1) + 1) 0 B s7 := by
            have hr := bBorrowPropLoop_spec body sIn diff.reverse [] [] [] (true :: sBits) sOut k tail B
              (by simp [hdiff_len]; omega)
            simpa [s6, s7, hb1, hDhi_eq, revMid, List.cons_append] using hr
          let s8 : Store borrowΓ Borrowσ :=
            ⟨(none, tail.head?.isNone, false, false, false),
              mkBStk sIn tail revMid [] [] [] (true :: sBits) sOut⟩
          have rpk : RunsWithin BorrowK.kIn BorrowK.kOut body
              (.act (.peek .kD (fun _ o => (none, o.isNone, false, false, false)) .done)) s7 1 0 B s8 :=
            RunsWithin.act_le _ s7 (by rw [bWorkSpace]; simp [hrevMid_len]; omega)
              (by dsimp only [Action.run, s7]; rw [bWorkSpace]; simp [hrevMid_len]; omega)
          -- Zero count of `lD` includes `k` zeros from `D_hi`!
          have hz_lD : zeroCount lD = zeroCount D_lo + k + zeroCount tail := by
            rw [hD_split, hDhi_eq, zeroCount_append, zeroCount_append]
            simp [zeroCount]
            omega
          cases htail : tail with
          | nil =>
            -- `tail = []`: strip `u` leading `false`s from `revMid`!
            rcases stripRev_length_add revMid with ⟨u, hu_eq⟩
            have hstripped_eq : (stripRev revMid).reverse = scNatEnc (D - δ) := by
              rw [stripRev_reverse_eq_natEnc, hrevMid_rev]
              rw [htail] at hmid_val
              simp only [bitsVal, mul_zero, add_zero] at hmid_val
              rw [hmid_val]
            have hlen_u : u + (stripRev revMid).length = lδ.length + (k + 1) := by
              have := congrArg List.length hu_eq; simp [hrevMid_len] at this; omega
            have hD_len_eq : lD.length = lδ.length + (k + 1) := by
              rw [← hDhi_len, ← hDhi_len', htail]; simp [hDlo_len]
            have hhead_ne : (stripRev revMid).head? ≠ some false := by
              intro hh
              have hlast : (stripRev revMid).reverse.getLast? = some false := by
                rw [List.getLast?_reverse]; exact hh
              exact isStripped_stripRev revMid hlast
            let s9 : Store borrowΓ Borrowσ :=
              ⟨bInitσ, mkBStk sIn [] (stripRev revMid) [] [] [] (true :: sBits) sOut⟩
            have rstr : RunsWithin BorrowK.kIn BorrowK.kOut body bStripRevProg s8 (2 * u + 2) 0 B s9 := by
              have hr := bStripRev_spec body (none, true, false, false, false)
                sIn [] [] [] [] (true :: sBits) sOut u (stripRev revMid) hhead_ne B
                (by simp [hlen_u]; omega)
              simpa [s8, s9, htail, ← hu_eq] using hr
            have rcond : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.cond (fun v => v.2.1) bStripRevProg (.act .done)) s8 (2 * u + 3) 0 B s9 :=
              RunsWithin.cond_true (by simp [s8, htail]) rstr
            let s10 : Store borrowΓ Borrowσ :=
              ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩
            have rrw : RunsWithin BorrowK.kIn BorrowK.kOut body
                (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s9
                (2 * (stripRev revMid).length + 2) 0 B s10 := by
              have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
                BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s9
              have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
                  BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
              have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s9 ≤ B := by
                rw [bWorkSpace]; simp; omega
              simp only [hcond, ↓reduceIte, add_zero] at hr
              refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
              funext j; cases j <;> simp [s9, mkBStk, Function.update, hstripped_eq]
            have rrst : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.act (.load (fun _ => bInitσ) .done)) s10 1 0 B s10 :=
              RunsWithin.act_le _ s10
                (by rw [bWorkSpace]; simp [← hstripped_eq]; omega)
                (by dsimp only [Action.run, s10]; rw [bWorkSpace]; simp [← hstripped_eq]; omega)
            refine ⟨k + 1, u, ?_, ?_, ?_⟩
            · have hz_sub : zeroCount (stripRev revMid) ≤ zeroCount revMid := by
                have h := congrArg zeroCount hu_eq
                rw [zeroCount_append (List.replicate u false)] at h; omega
              have hz_mid : zeroCount revMid = zeroCount diff + 1 := by
                simp only [revMid, List.cons_append, zeroCount, List.count_cons_self,
                  List.count_append, List.count_reverse]
                have hrt : (List.replicate k true).count false = 0 := by simp [List.count_replicate]
                rw [hrt]; omega
              have hz_diff : zeroCount diff ≤ lδ.length := by rw [← hdiff_len]; exact zeroCount_le_length _
              rw [← hstripped_eq, zeroCount_reverse]
              omega
            · rw [← hstripped_eq, List.length_reverse]; omega
            · exact (rbp.seq (rpk.seq (rcond.seq (rrw.seq rrst)))).mono (by omega) (by simp) (by simp)
          | cons ht hts =>
            -- `tail ≠ []`: `u = 0`, no stripping!
            have htail_str : isStripped (ht :: hts) := by
              have h1 : isStripped (List.replicate k false ++ (true :: tail)) := by
                rw [← hDhi_eq]; exact isStripped_drop lD lδ.length hD_str
              have h2 : isStripped (true :: tail) := by
                simpa [List.drop_append] using isStripped_drop _ k h1
              rw [← htail]
              exact isStripped_tail_of_ne_nil h2
            have hres_eq : revMid.reverse ++ (ht :: hts) = scNatEnc (D - δ) := by
              refine eq_natEnc_of_isStripped (isStripped_append_of_ne_nil _ _ (by simp) htail_str) ?_
              rw [bitsVal_append, hrevMid_rev, List.length_append, List.length_append, hdiff_len,
                List.length_replicate, List.length_singleton]
              rw [htail] at hmid_val
              exact hmid_val
            let s9 : Store borrowΓ Borrowσ :=
              ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩
            have rcond : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.cond (fun v => v.2.1) bStripRevProg (.act .done)) s8 2 0 B s8 :=
              RunsWithin.cond_false (by simp [s8, htail])
                (RunsWithin.act_le .done s8 (by rw [bWorkSpace]; simp [hrevMid_len]; omega)
                  (by dsimp only [Action.run, s8]; rw [bWorkSpace]; simp [hrevMid_len]; omega))
            have rrw : RunsWithin BorrowK.kIn BorrowK.kOut body
                (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s8
                (2 * (lδ.length + (k + 1)) + 2) 0 B s9 := by
              have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
                BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s8
              have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
                  BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
              have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s8 ≤ B := by
                rw [bWorkSpace]; simp [hrevMid_len]; omega
              have hl : (s8.stk BorrowK.kRev).length = lδ.length + (k + 1) := by
                simp [s8, mkBStk, hrevMid_len]
              simp only [hcond, ↓reduceIte, add_zero, hl] at hr
              refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws)
                ((Store.mk.injEq ..).mpr ⟨by simp [s8, htail, bSl, bInitσ], ?_⟩)
              funext j; cases j <;> simp [s8, mkBStk, Function.update, htail, hres_eq]
            have htail_cons_len : hts.length + 1 = tail.length := by
              have := congrArg List.length htail; simp at this; omega
            have rrst : RunsWithin BorrowK.kIn BorrowK.kOut body
                (.act (.load (fun _ => bInitσ) .done)) s9 1 0 B s9 :=
              RunsWithin.act_le _ s9
                (by rw [bWorkSpace]; simp [← hres_eq, hrevMid_len]; omega)
                (by dsimp only [Action.run, s9]; rw [bWorkSpace]; simp [← hres_eq, hrevMid_len]; omega)
            refine ⟨k + 1, 0, ?_, ?_, ?_⟩
            · rw [← hres_eq, zeroCount_append, zeroCount_reverse, ← htail]
              have hz_mid : zeroCount revMid = zeroCount diff + 1 := by
                simp only [revMid, List.cons_append, zeroCount, List.count_cons_self,
                  List.count_append, List.count_reverse]
                have hrt : (List.replicate k true).count false = 0 := by simp [List.count_replicate]
                rw [hrt]; omega
              have hz_diff : zeroCount diff ≤ lδ.length := by rw [← hdiff_len]; exact zeroCount_le_length _
              omega
            · rw [← hres_eq, List.length_append, List.length_reverse, hrevMid_len, ← htail]
              omega
            · exact (rbp.seq (rpk.seq (rcond.seq (rrw.seq rrst)))).mono (by omega) (by simp) (by simp)
      rcases hRest with ⟨t, u, hz', hL', rRest⟩
      have rCase1 : RunsWithin BorrowK.kIn BorrowK.kOut body bCase1Prog s3
          (6 * lδ.length + 4 * t + 2 * u + 15) 0 B
          ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩ :=
        (rc1.seq (rc2.seq (rc3.seq rRest))).mono (by omega) (by simp) (by simp)
      have rCond := RunsWithin.cond_false (f := fun v => v.2.2.2.1) (p := bCase2Prog)
        (by simp [s3, huf]) rCase1
      have rAll : RunsWithin BorrowK.kIn BorrowK.kOut body bOneStepProg s0
          (8 * lδ.length + 4 * t + 2 * u + 19) 0 B
          ⟨bInitσ, mkBStk sIn (scNatEnc (D - δ)) [] [] [] [] (true :: sBits) sOut⟩ :=
        (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
      refine ⟨8 * lδ.length + 4 * t + 2 * u + 19, ?_, by simpa [hstep_eq] using rAll⟩
      have ham := borrow_case1_nat (C₁ := 28) (b_δ := lδ.length + 1) (t := t) (u := u)
        (D := D) (D' := D - δ)
        (steps := (8 * lδ.length + 4 * t + 2 * u + 19) + (4 * lδ.length + 8))
        (by omega) (by omega) hz' hL'
      rw [hstep_eq]
      dsimp only
      omega
    | true =>
      -- CASE 2a (`|D| = |δ|` and `b1 = true`, so `D < δ`!)
      have hb1 : b1 = true := by
        cases hb : b1 with
        | false => simp [uf, hb] at huf
        | true => rfl
      have hDhi_nil : D_hi = [] := by
        cases hD : D_hi with
        | nil => rfl
        | cons _ _ => simp [uf, hb1, hD] at huf
      have hD_eq_Dlo : lD = D_lo := by rw [hD_split, hDhi_nil, List.append_nil]
      have hDltδ : D < δ := by
        rw [← hD_val, hD_eq_Dlo, ← hδ_val]
        simp only [hb1, ↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at hdiff_val
        have hlt : bitsVal diff < 2 ^ lδ.length := by rw [← hdiff_len]; exact bitsVal_lt_two_pow diff
        omega
      have hstep_eq : borrowStep D δ = (false, δ - D) := by
        simp [borrowStep, Nat.not_le.mpr hDltδ]
      -- Push `false` onto `kBits` and reset var
      let s4 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn [] diff.reverse [] lD.reverse lδ.reverse (false :: sBits) sOut⟩
      have rc1 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.push .kBits (fun _ => false) (.load (fun _ => bInitσ) .done))) s3 1 0 B s4 := by
        have hrun : (Action.push BorrowK.kBits (fun _ => false) (.load (fun _ => bInitσ) .done)).run s3 = s4 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [s3, mkBStk, Function.update, hDhi_nil, hD_eq_Dlo]
        rw [← hrun]
        exact RunsWithin.act_le _ s3
          (by rw [bWorkSpace]; simp [hdiff_len]; omega)
          (by rw [hrun, bWorkSpace]; simp [hdiff_len, hD_eq_Dlo, hDlo_len]; omega)
      -- Clear `kRev`
      let s5 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn [] [] [] lD.reverse lδ.reverse (false :: sBits) sOut⟩
      have rc2 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (clearStackProg BorrowK.kRev bSl) s4 (2 * lδ.length + 2) 0 B s5 := by
        have hr := clearStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kRev bSl s4
        have hl : (s4.stk BorrowK.kRev).length = lδ.length := by simp [s4, mkBStk, hdiff_len]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s4 ≤ B := by
          rw [bWorkSpace]; simp [hdiff_len, hD_eq_Dlo, hDlo_len]; omega
        rw [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s4, mkBStk, Function.update]
      -- Restore `kDSave -> kD`
      let s6 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn lD [] [] [] lδ.reverse (false :: sBits) sOut⟩
      have rc3 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (transferMapStackProg BorrowK.kDSave BorrowK.kD _root_.id bSl) s5 (2 * lδ.length + 2) 0 B s6 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kDSave BorrowK.kD (by decide) _root_.id bSl s5
        have hcond : (BorrowK.kDSave ≠ BorrowK.kIn ∧ BorrowK.kDSave ≠ BorrowK.kOut) ∨
            BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
        have hl : (s5.stk BorrowK.kDSave).length = lδ.length := by
          simp [s5, mkBStk, hD_eq_Dlo, hDlo_len]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s5 ≤ B := by
          rw [bWorkSpace]; simp [hD_eq_Dlo, hDlo_len]; omega
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5, mkBStk, Function.update]
      -- Restore `kDeltaSave -> kDelta`
      let s7 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn lD [] lδ [] [] (false :: sBits) sOut⟩
      have rc4 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (transferMapStackProg BorrowK.kDeltaSave BorrowK.kDelta _root_.id bSl) s6 (2 * lδ.length + 2) 0 B s7 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kDeltaSave BorrowK.kDelta (by decide) _root_.id bSl s6
        have hcond : (BorrowK.kDeltaSave ≠ BorrowK.kIn ∧ BorrowK.kDeltaSave ≠ BorrowK.kOut) ∨
            BorrowK.kDelta = BorrowK.kIn ∨ BorrowK.kDelta = BorrowK.kOut := .inl (by decide)
        have hl : (s6.stk BorrowK.kDeltaSave).length = lδ.length := by simp [s6, mkBStk]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s6 ≤ B := by
          rw [bWorkSpace]; simp [hD_eq_Dlo, hDlo_len]; omega
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s6, mkBStk, Function.update]
      -- Compute `δ - D` via `bRevSubProg`
      let s7a : Store borrowΓ Borrowσ :=
        ⟨(none, lδ.head?.isSome, false, false, false), mkBStk sIn lD [] lδ [] [] (false :: sBits) sOut⟩
      have rc5a : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.peek .kDelta (fun _ o => (none, o.isSome, false, false, false)) .done)) s7 1 0 B s7a :=
        RunsWithin.act_le _ s7 (by rw [bWorkSpace]; simp [hD_eq_Dlo, hDlo_len]; omega)
          (by dsimp only [Action.run, s7]; rw [bWorkSpace]; simp [hD_eq_Dlo, hDlo_len]; omega)
      rcases bRevSubLoop_spec body sIn (false :: sBits) sOut lδ lD [] false
          (by rw [hD_eq_Dlo, hDlo_len]) B (by simp [hD_eq_Dlo, hDlo_len]; omega) with
        ⟨diff2, b2, hdiff2_len, hdiff2_val, rc5b⟩
      simp only [List.append_nil] at rc5b
      have hb2_false : b2 = false := by
        cases b2 with
        | false => rfl
        | true =>
          simp only [↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at hdiff2_val
          have hlt : bitsVal diff2 < 2 ^ lδ.length := by rw [← hdiff2_len]; exact bitsVal_lt_two_pow _
          omega
      have hdiff2_eq : bitsVal diff2 = δ - D := by
        simp only [hb2_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hdiff2_val
        omega
      -- Strip `u` leading `false`s from `diff2.reverse`
      rcases stripRev_length_add diff2.reverse with ⟨u, hu_eq⟩
      have hstripped_eq : (stripRev diff2.reverse).reverse = scNatEnc (δ - D) := by
        rw [stripRev_reverse_eq_natEnc, List.reverse_reverse, hdiff2_eq]
      have hlen_u : u + (stripRev diff2.reverse).length = lδ.length := by
        have := congrArg List.length hu_eq; simp [hdiff2_len] at this; omega
      have hhead_ne : (stripRev diff2.reverse).head? ≠ some false := by
        intro hh
        have hlast : (stripRev diff2.reverse).reverse.getLast? = some false := by
          rw [List.getLast?_reverse]; exact hh
        exact isStripped_stripRev diff2.reverse hlast
      let s8 : Store borrowΓ Borrowσ :=
        ⟨(none, false, b2, false, false), mkBStk sIn [] diff2.reverse [] [] [] (false :: sBits) sOut⟩
      let s9 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn [] (stripRev diff2.reverse) [] [] [] (false :: sBits) sOut⟩
      have rc6 : RunsWithin BorrowK.kIn BorrowK.kOut body bStripRevProg s8 (2 * u + 2) 0 B s9 := by
        have hr := bStripRev_spec body (none, false, b2, false, false)
          sIn [] [] [] [] (false :: sBits) sOut u (stripRev diff2.reverse) hhead_ne B
          (by simp [hlen_u]; omega)
        simpa [s8, s9, ← hu_eq] using hr
      -- Rewind `kRev -> kD`
      let s10 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn (scNatEnc (δ - D)) [] [] [] [] (false :: sBits) sOut⟩
      have rc7 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s9
          (2 * (stripRev diff2.reverse).length + 2) 0 B s10 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s9
        have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
            BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s9 ≤ B := by
          rw [bWorkSpace]; simp; omega
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s9, mkBStk, Function.update, hstripped_eq]
      have rc8 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.load (fun _ => bInitσ) .done)) s10 1 0 B s10 :=
        RunsWithin.act_le _ s10
          (by rw [bWorkSpace]; simp [← hstripped_eq]; omega)
          (by dsimp only [Action.run, s10]; rw [bWorkSpace]; simp [← hstripped_eq]; omega)
      have rCase2 : RunsWithin BorrowK.kIn BorrowK.kOut body bCase2Prog s3
          (10 * lδ.length + 14) 0 B s10 :=
        (rc1.seq (rc2.seq (rc3.seq (rc4.seq ((rc5a.seq rc5b).seq (rc6.seq (rc7.seq rc8))))))).mono
          (by omega) (by simp) (by simp)
      have rCond := RunsWithin.cond_true (f := fun v => v.2.2.2.1) (q := bCase1Prog)
        (by simp [s3, huf]) rCase2
      have rAll : RunsWithin BorrowK.kIn BorrowK.kOut body bOneStepProg s0
          (12 * lδ.length + 18) 0 B s10 :=
        (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
      refine ⟨12 * lδ.length + 18, ?_, by simpa [hstep_eq, s10] using rAll⟩
      have hL' : (scNatEnc (δ - D)).length ≤ lδ.length + 1 := by
        have h := scNatEnc_length_mono (Nat.sub_le δ D)
        change (scNatEnc (δ - D)).length ≤ lδ.length at h; omega
      have ham := borrow_case2_nat (C₁ := 28) (b_δ := lδ.length + 1) (D := D) (D' := δ - D)
        (steps := (12 * lδ.length + 18) + (4 * lδ.length + 8)) (by omega) (by omega) hL'
      rw [hstep_eq]
      dsimp only
      omega
  · -- CASE 2b (`|D| < |δ|`, so `D < δ`!)
    push Not at hlen
    have hDltδ : D < δ := by
      have hne : lδ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hδge := ge_two_pow_of_isStripped hδ_str hne
      have hDlt := bitsVal_lt_two_pow lD
      have hpow : 2 ^ lD.length ≤ 2 ^ (lδ.length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hstep_eq : borrowStep D δ = (false, δ - D) := by
      simp [borrowStep, Nat.not_le.mpr hDltδ]
    -- Split `lδ = δ_lo ++ (bδ :: δ_hi)` with `δ_lo.length = lD.length`
    set δ_lo := lδ.take lD.length
    have hδlo_len : δ_lo.length = lD.length := by simp [δ_lo]; omega
    have hdrop_ne : lδ.drop lD.length ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    cases hdrop : lδ.drop lD.length with
    | nil => exact absurd hdrop hdrop_ne
    | cons bδ δ_hi =>
      have hδ_split : lδ = δ_lo ++ (bδ :: δ_hi) := by
        rw [← hdrop]; exact (List.take_append_drop lD.length lδ).symm
      have hδ_len_eq : δ_lo.length + 1 + δ_hi.length = lδ.length := by
        have := congrArg List.length hδ_split; simp at this; omega
      have hδ_head : lδ.head?.isSome = true := by rw [hδ_split]; cases δ_lo <;> simp
      let s0 : Store borrowΓ Borrowσ := ⟨bInitσ, mkBStk sIn lD [] lδ [] [] sBits sOut⟩
      let s1 : Store borrowΓ Borrowσ :=
        ⟨(none, true, false, false, false), mkBStk sIn lD [] (δ_lo ++ (bδ :: δ_hi)) [] [] sBits sOut⟩
      have rP1a : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.peek .kDelta (fun _ o => (none, o.isSome, false, false, false)) .done))
          s0 1 0 B s1 := by
        have hrun : (Action.peek BorrowK.kDelta (fun _ o => (none, o.isSome, false, false, false)) .done).run s0 = s1 := by
          refine (Store.mk.injEq ..).mpr ⟨by simp [s0, mkBStk, hδ_head], ?_⟩
          funext k; cases k <;> simp [s0, mkBStk, hδ_split]
        rw [← hrun]
        exact RunsWithin.act_le _ s0 (by rw [bWorkSpace]; simp; omega)
          (by rw [hrun, bWorkSpace]; simp; omega)
      rcases bTrialLoop_lt body sIn sBits sOut lD δ_lo bδ δ_hi [] [] [] false hδlo_len B
          (by simp; omega) with ⟨diff, hdiff_len, rP1b⟩
      simp only [List.append_nil] at rP1b
      let s2 : Store borrowΓ Borrowσ :=
        ⟨(none, false, false, true, false),
          mkBStk sIn [] diff.reverse δ_hi lD.reverse (δ_lo ++ [bδ]).reverse sBits sOut⟩
      have rP1c : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.peek .kD (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false)) .done))
          s2 1 0 B s2 := by
        have hrun : (Action.peek BorrowK.kD
            (fun v o => (none, false, v.2.2.1, v.2.2.2.1 || (v.2.2.1 && o.isNone), false)) .done).run s2 = s2 := by
          simp [Action.run, s2, mkBStk]
        rw [← hrun]
        exact RunsWithin.act_le _ s2
          (by rw [bWorkSpace]; simp [hdiff_len]; omega)
          (by rw [hrun, bWorkSpace]; simp [hdiff_len]; omega)
      have rTrial : RunsWithin BorrowK.kIn BorrowK.kOut body bTrialProg s0 (2 * lδ.length + 3) 0 B s2 :=
        (rP1a.seq (rP1b.seq rP1c)).mono (by omega) (by simp) (by simp)
      -- Case 2 branch: push `false`, clear `kRev`, restore `kD`, restore `kDelta`, compute `δ - D`, strip, rewind
      let s4 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn [] diff.reverse δ_hi lD.reverse (δ_lo ++ [bδ]).reverse (false :: sBits) sOut⟩
      have rc1 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.push .kBits (fun _ => false) (.load (fun _ => bInitσ) .done))) s2 1 0 B s4 := by
        have hrun : (Action.push BorrowK.kBits (fun _ => false) (.load (fun _ => bInitσ) .done)).run s2 = s4 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [s2, mkBStk, Function.update]
        rw [← hrun]
        exact RunsWithin.act_le _ s2
          (by rw [bWorkSpace]; simp [hdiff_len]; omega)
          (by rw [hrun, bWorkSpace]; simp [hdiff_len]; omega)
      let s5 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn [] [] δ_hi lD.reverse (δ_lo ++ [bδ]).reverse (false :: sBits) sOut⟩
      have rc2 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (clearStackProg BorrowK.kRev bSl) s4 (2 * lD.length + 2) 0 B s5 := by
        have hr := clearStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kRev bSl s4
        have hl : (s4.stk BorrowK.kRev).length = lD.length := by simp [s4, mkBStk, hdiff_len]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s4 ≤ B := by
          rw [bWorkSpace]; simp [hdiff_len]; omega
        rw [hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s4, mkBStk, Function.update]
      let s6 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn lD [] δ_hi [] (δ_lo ++ [bδ]).reverse (false :: sBits) sOut⟩
      have rc3 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (transferMapStackProg BorrowK.kDSave BorrowK.kD _root_.id bSl) s5 (2 * lD.length + 2) 0 B s6 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kDSave BorrowK.kD (by decide) _root_.id bSl s5
        have hcond : (BorrowK.kDSave ≠ BorrowK.kIn ∧ BorrowK.kDSave ≠ BorrowK.kOut) ∨
            BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
        have hl : (s5.stk BorrowK.kDSave).length = lD.length := by simp [s5, mkBStk]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s5 ≤ B := by
          rw [bWorkSpace]; simp; omega
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s5, mkBStk, Function.update]
      let s7 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn lD [] lδ [] [] (false :: sBits) sOut⟩
      have rc4 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (transferMapStackProg BorrowK.kDeltaSave BorrowK.kDelta _root_.id bSl) s6
          (2 * (lD.length + 1) + 2) 0 B s7 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kDeltaSave BorrowK.kDelta (by decide) _root_.id bSl s6
        have hcond : (BorrowK.kDeltaSave ≠ BorrowK.kIn ∧ BorrowK.kDeltaSave ≠ BorrowK.kOut) ∨
            BorrowK.kDelta = BorrowK.kIn ∨ BorrowK.kDelta = BorrowK.kOut := .inl (by decide)
        have hl : (s6.stk BorrowK.kDeltaSave).length = lD.length + 1 := by simp [s6, mkBStk, hδlo_len]
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s6 ≤ B := by
          rw [bWorkSpace]; simp; omega
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s6, mkBStk, Function.update, hδ_split, List.append_assoc]
      let s7a : Store borrowΓ Borrowσ :=
        ⟨(none, lδ.head?.isSome, false, false, false), mkBStk sIn lD [] lδ [] [] (false :: sBits) sOut⟩
      have rc5a : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.peek .kDelta (fun _ o => (none, o.isSome, false, false, false)) .done)) s7 1 0 B s7a :=
        RunsWithin.act_le _ s7 (by rw [bWorkSpace]; simp; omega)
          (by dsimp only [Action.run, s7]; rw [bWorkSpace]; simp; omega)
      rcases bRevSubLoop_spec body sIn (false :: sBits) sOut lδ lD [] false
          (by omega) B (by simp; omega) with
        ⟨diff2, b2, hdiff2_len, hdiff2_val, rc5b⟩
      simp only [List.append_nil] at rc5b
      have hb2_false : b2 = false := by
        cases b2 with
        | false => rfl
        | true =>
          simp only [↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at hdiff2_val
          have hlt : bitsVal diff2 < 2 ^ lδ.length := by rw [← hdiff2_len]; exact bitsVal_lt_two_pow _
          omega
      have hdiff2_eq : bitsVal diff2 = δ - D := by
        simp only [hb2_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hdiff2_val
        omega
      rcases stripRev_length_add diff2.reverse with ⟨u, hu_eq⟩
      have hstripped_eq : (stripRev diff2.reverse).reverse = scNatEnc (δ - D) := by
        rw [stripRev_reverse_eq_natEnc, List.reverse_reverse, hdiff2_eq]
      have hlen_u : u + (stripRev diff2.reverse).length = lδ.length := by
        have := congrArg List.length hu_eq; simp [hdiff2_len] at this; omega
      have hhead_ne : (stripRev diff2.reverse).head? ≠ some false := by
        intro hh
        have hlast : (stripRev diff2.reverse).reverse.getLast? = some false := by
          rw [List.getLast?_reverse]; exact hh
        exact isStripped_stripRev diff2.reverse hlast
      let s8 : Store borrowΓ Borrowσ :=
        ⟨(none, false, b2, false, false), mkBStk sIn [] diff2.reverse [] [] [] (false :: sBits) sOut⟩
      let s9 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn [] (stripRev diff2.reverse) [] [] [] (false :: sBits) sOut⟩
      have rc6 : RunsWithin BorrowK.kIn BorrowK.kOut body bStripRevProg s8 (2 * u + 2) 0 B s9 := by
        have hr := bStripRev_spec body (none, false, b2, false, false)
          sIn [] [] [] [] (false :: sBits) sOut u (stripRev diff2.reverse) hhead_ne B
          (by simp [hlen_u]; omega)
        simpa [s8, s9, ← hu_eq] using hr
      let s10 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk sIn (scNatEnc (δ - D)) [] [] [] [] (false :: sBits) sOut⟩
      have rc7 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s9
          (2 * (stripRev diff2.reverse).length + 2) 0 B s10 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut) (body := body)
          BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s9
        have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
            BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s9 ≤ B := by
          rw [bWorkSpace]; simp; omega
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s9, mkBStk, Function.update, hstripped_eq]
      have rc8 : RunsWithin BorrowK.kIn BorrowK.kOut body
          (.act (.load (fun _ => bInitσ) .done)) s10 1 0 B s10 :=
        RunsWithin.act_le _ s10
          (by rw [bWorkSpace]; simp [← hstripped_eq]; omega)
          (by dsimp only [Action.run, s10]; rw [bWorkSpace]; simp [← hstripped_eq]; omega)
      have rCase2 : RunsWithin BorrowK.kIn BorrowK.kOut body bCase2Prog s2
          (10 * lδ.length + 14) 0 B s10 :=
        (rc1.seq (rc2.seq (rc3.seq (rc4.seq ((rc5a.seq rc5b).seq (rc6.seq (rc7.seq rc8))))))).mono
          (by omega) (by simp) (by simp)
      have rCond := RunsWithin.cond_true (f := fun v => v.2.2.2.1) (q := bCase1Prog)
        (by simp [s2]) rCase2
      have rAll : RunsWithin BorrowK.kIn BorrowK.kOut body bOneStepProg s0
          (12 * lδ.length + 18) 0 B s10 :=
        (rTrial.seq rCond).mono (by omega) (by simp) (by simp)
      refine ⟨12 * lδ.length + 18, ?_, by simpa [hstep_eq, s10] using rAll⟩
      have hL' : (scNatEnc (δ - D)).length ≤ lδ.length + 1 := by
        have h := scNatEnc_length_mono (Nat.sub_le δ D)
        change (scNatEnc (δ - D)).length ≤ lδ.length at h; omega
      have ham := borrow_case2_nat (C₁ := 28) (b_δ := lδ.length + 1) (D := D) (D' := δ - D)
        (steps := (12 * lδ.length + 18) + (4 * lδ.length + 8)) (by omega) (by omega) hL'
      rw [hstep_eq]
      dsimp only
      omega

private lemma bEmitBits_spec (body : Unit → Prog Unit borrowΓ Borrowσ)
    (sD : List Bool) (bs : List Bool) (B : ℕ) (hB : sD.length + bs.length ≤ B) :
    RunsWithin BorrowK.kIn BorrowK.kOut body bEmitBitsProg
      ⟨bInitσ, mkBStk [] sD [] [] [] [] bs.reverse []⟩
      (2 * bs.length + 2) 0 B
      ⟨bInitσ, mkBStk [] sD [] [] [] [] [] (listBitEnc boolBitEnc bs)⟩ := by
  let stepAct : Action borrowΓ Borrowσ :=
    .push .kOut (fun _ => false)
      (.push .kOut (fun _ => true)
        (.push .kOut (fun v => v.1.getD false)
          (.push .kOut (fun _ => false) (.pop .kBits bSl.set .done))))
  have hloop : ∀ (rem acc : List Bool) (held : Option Bool),
      (match held with
        | none => rem = [] ∧ acc = listBitEnc boolBitEnc bs
        | some b => listBitEnc boolBitEnc rem.reverse ++ ([false, b, true, false] ++ acc) =
            listBitEnc boolBitEnc bs) →
      sD.length + rem.length ≤ B →
      RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
        ⟨(held, false, false, false, false), mkBStk [] sD [] [] [] [] rem acc⟩
        (2 * (rem.length + if held.isSome then 1 else 0) + 1) 0 B
        ⟨bInitσ, mkBStk [] sD [] [] [] [] [] (listBitEnc boolBitEnc bs)⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc held hrel hB'
      cases held with
      | none =>
        rcases hrel with ⟨_, rfl⟩
        exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [bWorkSpace]; simp; omega)
      | some b =>
        simp only [List.reverse_nil, listBitEnc, List.nil_append] at hrel
        let stIn : Store borrowΓ Borrowσ :=
          ⟨(some b, false, false, false, false), mkBStk [] sD [] [] [] [] [] acc⟩
        let stOut : Store borrowΓ Borrowσ :=
          ⟨bInitσ, mkBStk [] sD [] [] [] [] [] (listBitEnc boolBitEnc bs)⟩
        have hstep : stepAct.run stIn = stOut := by
          dsimp only [stepAct, Action.run, stIn]
          simp only [mkBStk, Option.getD_some,
            Function.update_of_ne (by decide : BorrowK.kBits ≠ BorrowK.kOut),
            Function.update_self, List.head?_nil, List.tail_nil]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkBStk, Function.update, ← hrel]
        have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act stepAct) stIn 1 0 B stOut := by
          rw [← hstep]
          exact RunsWithin.act_le _ stIn (by rw [bWorkSpace]; simp; omega)
            (by rw [hstep, bWorkSpace]; simp; omega)
        have r2 : RunsWithin BorrowK.kIn BorrowK.kOut body (.loop (fun v => v.1.isSome) (.act stepAct))
            stOut 1 0 B stOut :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [bWorkSpace]; simp; omega)
        exact (RunsWithin.loop_true rfl r1 r2).mono (by simp) (by simp) (by simp)
    | cons b' rs ih =>
      intro acc held hrel hB'
      cases held with
      | none => rcases hrel with ⟨hn, _⟩; cases hn
      | some b =>
        let stIn : Store borrowΓ Borrowσ :=
          ⟨(some b, false, false, false, false), mkBStk [] sD [] [] [] [] (b' :: rs) acc⟩
        let stNext : Store borrowΓ Borrowσ :=
          ⟨(some b', false, false, false, false),
            mkBStk [] sD [] [] [] [] rs (false :: b :: true :: false :: acc)⟩
        have hstep : stepAct.run stIn = stNext := by
          dsimp only [stepAct, Action.run, stIn]
          simp only [mkBStk, Option.getD_some,
            Function.update_of_ne (by decide : BorrowK.kBits ≠ BorrowK.kOut),
            Function.update_self, List.head?_cons, List.tail_cons]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [mkBStk, Function.update]
        have r1 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act stepAct) stIn 1 0 B stNext := by
          rw [← hstep]
          exact RunsWithin.act_le _ stIn (by rw [bWorkSpace]; simp at hB' ⊢; omega)
            (by rw [hstep, bWorkSpace]; simp at hB' ⊢; omega)
        have hlist_app : ∀ u v : List Bool,
            listBitEnc boolBitEnc (u ++ v) = listBitEnc boolBitEnc u ++ listBitEnc boolBitEnc v := by
          intro u v; induction u with
          | nil => rfl
          | cons x xs ihu => simp [listBitEnc, ihu, List.append_assoc]
        have hrel' : listBitEnc boolBitEnc rs.reverse ++
            ([false, b', true, false] ++ (false :: b :: true :: false :: acc)) =
            listBitEnc boolBitEnc bs := by
          rw [List.reverse_cons, hlist_app] at hrel
          simpa [listBitEnc, doubleBits, boolBitEnc, List.append_assoc] using hrel
        have rRest := ih (false :: b :: true :: false :: acc) (some b') hrel' (by simp at hB' ⊢; omega)
        exact (RunsWithin.loop_true rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)
  let s0 : Store borrowΓ Borrowσ := ⟨bInitσ, mkBStk [] sD [] [] [] [] bs.reverse []⟩
  cases hrev : bs.reverse with
  | nil =>
    have hbs : bs = [] := List.reverse_eq_nil_iff.mp hrev
    subst hbs
    let s1 : Store borrowΓ Borrowσ := ⟨bInitσ, mkBStk [] sD [] [] [] [] [] []⟩
    have r0 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act (.pop .kBits bSl.set .done)) s0 1 0 B s1 := by
      have hrun : (Action.pop BorrowK.kBits bSl.set .done).run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [s0, mkBStk, Function.update]
      rw [← hrun]
      exact RunsWithin.act_le _ s0 (by rw [bWorkSpace]; simp; omega)
        (by rw [hrun, bWorkSpace]; simp; omega)
    have rL := hloop [] [] none ⟨rfl, rfl⟩ (by simp; omega)
    exact (r0.seq rL).mono (by simp) (by simp) (by simp)
  | cons b rs =>
    let s1 : Store borrowΓ Borrowσ := ⟨(some b, false, false, false, false), mkBStk [] sD [] [] [] [] rs []⟩
    have r0 : RunsWithin BorrowK.kIn BorrowK.kOut body (.act (.pop .kBits bSl.set .done)) s0 1 0 B s1 := by
      have hrun : (Action.pop BorrowK.kBits bSl.set .done).run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [s0, bInitσ, mkBStk, bSl, hrev], ?_⟩
        funext k; cases k <;> simp [s0, mkBStk, Function.update, hrev]
      rw [← hrun]
      exact RunsWithin.act_le _ s0 (by rw [bWorkSpace]; simp; omega)
        (by rw [hrun, bWorkSpace]; simp; have := congrArg List.length hrev; simp at this; omega)
    have hlist_app : ∀ u v : List Bool,
        listBitEnc boolBitEnc (u ++ v) = listBitEnc boolBitEnc u ++ listBitEnc boolBitEnc v := by
      intro u v; induction u with
      | nil => rfl
      | cons x xs ihu => simp [listBitEnc, ihu, List.append_assoc]
    have hrel0 : listBitEnc boolBitEnc rs.reverse ++ ([false, b, true, false] ++ []) =
        listBitEnc boolBitEnc bs := by
      have hbs : bs = rs.reverse ++ [b] := by
        have := congrArg List.reverse hrev; simpa [List.reverse_cons] using this
      rw [hbs, hlist_app]; rfl
    have hlen_rs : rs.length + 1 = bs.length := by
      have := congrArg List.length hrev; simp at this; omega
    have rL := hloop rs [] (some b) hrel0 (by omega)
    have rSeq : RunsWithin BorrowK.kIn BorrowK.kOut body bEmitBitsProg s0 (2 * bs.length + 2) 0 B
        ⟨bInitσ, mkBStk [] sD [] [] [] [] [] (listBitEnc boolBitEnc bs)⟩ :=
      (r0.seq rL).mono (by simp; omega) (by simp) (by simp)
    simpa [s0, hrev] using rSeq

/-- **Telescoping `RunsWithin` bound for `borrowSeqProg` (Lemma 11):**
Executes the entire sequence `(D_init, ds)` in:
- Steps `≤ 110 * ((scNatEnc D_init).length + (ds.map (fun d => (scNatEnc d).length + 1)).sum + 1)`
  (NO `ds.length * (scNatEnc D_init).length` factor!),
- Depth `0`,
- Peak working space `≤ 3 * maxBitLen D_init ds + ds.length`! -/
theorem borrowSeqProg_runsWithin (D_init : ℕ) (ds : List ℕ) :
    RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg) borrowSeqProg
      (initStore BorrowK.kIn bInitσ
        ((pairBitEnc scNatEnc (listBitEnc scNatEnc) (D_init, ds)).map (Equiv.refl Bool)))
      (64 * (scNatEnc D_init).length + 118 * (ds.map (fun d => (scNatEnc d).length + 1)).sum + 20)
      0
      (3 * maxBitLen D_init ds + ds.length)
      (haltStore BorrowK.kOut bInitσ
        ((pairBitEnc scNatEnc (listBitEnc boolBitEnc) (counterFold (D_init, ds))).map (Equiv.refl Bool))) := by
  set B : ℕ := 3 * maxBitLen D_init ds + ds.length
  -- Main loop induction: telescopes `borrowPot 28` across `ds`!
  let bodyProg : Prog Unit borrowΓ Borrowσ :=
    .seq bReadDoubledProg
      (.seq (transferMapStackProg BorrowK.kRev BorrowK.kDelta _root_.id bSl)
        (.seq bOneStepProg
          (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false)) .done))))
  have hmain : ∀ (ds' : List ℕ) (D : ℕ) (accBits : List Bool),
      maxBitLen D ds' ≤ maxBitLen D_init ds →
      accBits.length + ds'.length ≤ ds.length →
      RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
        (.loop (fun v => v.2.1) bodyProg)
        ⟨(none, (listBitEnc scNatEnc ds').head?.isSome, false, false, false),
          mkBStk (listBitEnc scNatEnc ds') (scNatEnc D) [] [] [] [] accBits []⟩
        (borrowPot 28 D + 112 * (ds'.map (fun d => (scNatEnc d).length + 1)).sum + 1)
        0 B
        ⟨bInitσ, mkBStk [] (scNatEnc (counterFoldAux D ds').1) [] [] [] []
          ((counterFoldAux D ds').2.reverse ++ accBits) []⟩ := by
    intro ds'
    induction ds' with
    | nil =>
      intro D accBits hM hlen
      have hDle : (scNatEnc D).length ≤ maxBitLen D_init ds :=
        le_trans (le_maxBitLen_init D []) hM
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [bWorkSpace]; simp; omega)
    | cons δ rest ih =>
      intro D accBits hM hlen
      have hhead : (listBitEnc scNatEnc (δ :: rest)).head?.isSome = true := by
        simp only [listBitEnc]
        cases scNatEnc δ <;> simp [doubleBits]
      have hD_le : (scNatEnc D).length ≤ maxBitLen D_init ds :=
        le_trans (le_maxBitLen_init D (δ :: rest)) hM
      have hδ_le : (scNatEnc δ).length ≤ maxBitLen D_init ds := by
        have h1 : max (scNatEnc D).length (scNatEnc δ).length ≤ maxBitLen D (δ :: rest) := by
          unfold maxBitLen; simp only [List.foldl_cons]
          have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl (fun m d => max m (scNatEnc d).length) acc := by
            intro l; induction l with
            | nil => intro acc; exact le_rfl
            | cons x xs ihx => intro acc; exact le_trans (le_max_left _ _) (ihx _)
          exact hgen rest _
        omega
      let st0 : Store borrowΓ Borrowσ :=
        ⟨(none, true, false, false, false),
          mkBStk (doubleBits (scNatEnc δ) ++ [true, false] ++ listBitEnc scNatEnc rest)
            (scNatEnc D) [] [] [] [] accBits []⟩
      let st1 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk (listBitEnc scNatEnc rest) (scNatEnc D) (scNatEnc δ).reverse [] [] [] accBits []⟩
      have r1 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
          bReadDoubledProg st0 (2 * (scNatEnc δ).length + 4) 0 B st1 :=
        bReadDoubled_spec (fun _ => borrowSeqProg) (none, true, false, false, false)
          (scNatEnc δ) (listBitEnc scNatEnc rest) (scNatEnc D) [] [] [] accBits [] B
          (by simp; omega)
      let st2 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk (listBitEnc scNatEnc rest) (scNatEnc D) [] (scNatEnc δ) [] [] accBits []⟩
      have r2 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
          (transferMapStackProg BorrowK.kRev BorrowK.kDelta _root_.id bSl) st1
          (2 * (scNatEnc δ).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut)
          (body := fun _ => borrowSeqProg) BorrowK.kRev BorrowK.kDelta (by decide) _root_.id bSl st1
        have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
            BorrowK.kDelta = BorrowK.kIn ∨ BorrowK.kDelta = BorrowK.kOut := .inl (by decide)
        have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut st1 ≤ B := by
          rw [bWorkSpace]; simp; omega
        have hl : (st1.stk BorrowK.kRev).length = (scNatEnc δ).length := by simp [st1, mkBStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkBStk, Function.update]
      rcases bOneStep_amortized (fun _ => borrowSeqProg) (listBitEnc scNatEnc rest) accBits [] D δ B
          (by simp at hlen ⊢; omega) with ⟨stepT, ham, r3⟩
      let D' := (borrowStep D δ).2
      let b_cmp := (borrowStep D δ).1
      let st3 : Store borrowΓ Borrowσ :=
        ⟨bInitσ, mkBStk (listBitEnc scNatEnc rest) (scNatEnc D') [] [] [] [] (b_cmp :: accBits) []⟩
      let st4 : Store borrowΓ Borrowσ :=
        ⟨(none, (listBitEnc scNatEnc rest).head?.isSome, false, false, false),
          mkBStk (listBitEnc scNatEnc rest) (scNatEnc D') [] [] [] [] (b_cmp :: accBits) []⟩
      have r4 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
          (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false)) .done)) st3 1 0 B st4 :=
        RunsWithin.act_le _ st3 r3.end_le_space
          (by change storeWorkSpace BorrowK.kIn BorrowK.kOut st3 ≤ B; exact r3.end_le_space)
      have hM' : maxBitLen D' rest ≤ maxBitLen D_init ds :=
        le_trans (maxBitLen_cons_mono D D' δ rest (borrowStep_len_le D δ)) hM
      have rRest := ih D' (b_cmp :: accBits) hM' (by simp at hlen ⊢; omega)
      have rBody := r1.seq (r2.seq (r3.seq r4))
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
      have hrev_bits : (counterFoldAux D' rest).2.reverse ++ (b_cmp :: accBits) =
          (counterFoldAux D (δ :: rest)).2.reverse ++ accBits := by
        simp [counterFoldAux, b_cmp, D', List.reverse_cons, List.append_assoc]
      have hfin_eq : (counterFoldAux D' rest).1 = (counterFoldAux D (δ :: rest)).1 := rfl
      rw [hrev_bits, hfin_eq] at rAll
      have htime :
          (2 * (scNatEnc δ).length + 4) + ((2 * (scNatEnc δ).length + 2) + (stepT + 1)) +
            (borrowPot 28 D' + 112 * (rest.map (fun d => (scNatEnc d).length + 1)).sum + 1) + 1 ≤
          borrowPot 28 D + 112 * ((δ :: rest).map (fun d => (scNatEnc d).length + 1)).sum + 1 := by
        simp only [List.map_cons, List.sum_cons]
        dsimp only [D'] at ham ⊢
        omega
      simpa [listBitEnc, hhead, st0] using rAll.mono htime (by simp) (by simp)
  -- Assemble prologue + main loop + epilogue!
  let s0 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk (doubleBits (scNatEnc D_init) ++ [true, false] ++ listBitEnc scNatEnc ds)
      [] [] [] [] [] [] []⟩
  have hs0 : initStore BorrowK.kIn bInitσ
      ((pairBitEnc scNatEnc (listBitEnc scNatEnc) (D_init, ds)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, mkBStk]
  have hDinit_le : (scNatEnc D_init).length ≤ maxBitLen D_init ds := le_maxBitLen_init D_init ds
  let s1 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk (listBitEnc scNatEnc ds) [] (scNatEnc D_init).reverse [] [] [] [] []⟩
  have rP1 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      bReadDoubledProg s0 (2 * (scNatEnc D_init).length + 4) 0 B s1 :=
    bReadDoubled_spec (fun _ => borrowSeqProg) bInitσ (scNatEnc D_init) (listBitEnc scNatEnc ds)
      [] [] [] [] [] [] B (by simp; omega)
  let s2 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk (listBitEnc scNatEnc ds) (scNatEnc D_init) [] [] [] [] [] []⟩
  have rP2 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      (transferMapStackProg BorrowK.kRev BorrowK.kD _root_.id bSl) s1
      (2 * (scNatEnc D_init).length + 2) 0 B s2 := by
    have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut)
      (body := fun _ => borrowSeqProg) BorrowK.kRev BorrowK.kD (by decide) _root_.id bSl s1
    have hcond : (BorrowK.kRev ≠ BorrowK.kIn ∧ BorrowK.kRev ≠ BorrowK.kOut) ∨
        BorrowK.kD = BorrowK.kIn ∨ BorrowK.kD = BorrowK.kOut := .inl (by decide)
    have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s1 ≤ B := by
      rw [bWorkSpace]; simp; omega
    have hl : (s1.stk BorrowK.kRev).length = (scNatEnc D_init).length := by simp [s1, mkBStk]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkBStk, Function.update]
  let s3 : Store borrowΓ Borrowσ :=
    ⟨(none, (listBitEnc scNatEnc ds).head?.isSome, false, false, false),
      mkBStk (listBitEnc scNatEnc ds) (scNatEnc D_init) [] [] [] [] [] []⟩
  have rP3 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false, false)) .done)) s2 1 0 B s3 :=
    RunsWithin.act_le _ s2 (by rw [bWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s2]; rw [bWorkSpace]; simp; omega)
  set Dfin := (counterFoldAux D_init ds).1
  set bsFin := (counterFoldAux D_init ds).2
  have hDfin_le : (scNatEnc Dfin).length ≤ maxBitLen D_init ds :=
    counterFoldAux_final_len_le D_init ds
  have hbsFin_len : bsFin.length = ds.length := counterFoldAux_bits_length D_init ds
  let s4 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk [] (scNatEnc Dfin) [] [] [] [] bsFin.reverse []⟩
  have rLoop : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      (.loop (fun v => v.2.1) bodyProg) s3
      (borrowPot 28 D_init + 112 * (ds.map (fun d => (scNatEnc d).length + 1)).sum + 1) 0 B s4 := by
    simpa [s3, s4, Dfin, bsFin] using hmain ds D_init [] le_rfl (by simp)
  -- Epilogue
  let s5 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk [] (scNatEnc Dfin) [] [] [] [] [] (listBitEnc boolBitEnc bsFin)⟩
  have rE1 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      bEmitBitsProg s4 (2 * ds.length + 2) 0 B s5 := by
    simpa [hbsFin_len] using bEmitBits_spec (fun _ => borrowSeqProg) (scNatEnc Dfin) bsFin B (by omega)
  let s6 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk [] (scNatEnc Dfin) [] [] [] [] [] ([true, false] ++ listBitEnc boolBitEnc bsFin)⟩
  have rE2 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      (.act (.push .kOut (fun _ => false) (.push .kOut (fun _ => true) .done))) s5 1 0 B s6 := by
    have hrun : (Action.push BorrowK.kOut (fun _ => false)
        (.push BorrowK.kOut (fun _ => true) .done)).run s5 = s6 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s5, mkBStk, Function.update]
    rw [← hrun]
    exact RunsWithin.act_le _ s5 (by rw [bWorkSpace]; simp; omega)
      (by rw [hrun, bWorkSpace]; simp; omega)
  let s7 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk [] [] (scNatEnc Dfin).reverse [] [] [] [] ([true, false] ++ listBitEnc boolBitEnc bsFin)⟩
  have rE3 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      (transferMapStackProg BorrowK.kD BorrowK.kRev _root_.id bSl) s6
      (2 * (scNatEnc Dfin).length + 2) 0 B s7 := by
    have hr := transferMapStackProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut)
      (body := fun _ => borrowSeqProg) BorrowK.kD BorrowK.kRev (by decide) _root_.id bSl s6
    have hcond : (BorrowK.kD ≠ BorrowK.kIn ∧ BorrowK.kD ≠ BorrowK.kOut) ∨
        BorrowK.kRev = BorrowK.kIn ∨ BorrowK.kRev = BorrowK.kOut := .inl (by decide)
    have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s6 ≤ B := by rw [bWorkSpace]; simp; omega
    have hl : (s6.stk BorrowK.kD).length = (scNatEnc Dfin).length := rfl
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, mkBStk, Function.update]
  let s8 : Store borrowΓ Borrowσ :=
    ⟨bInitσ, mkBStk [] [] [] [] [] [] []
      (doubleBits (scNatEnc Dfin) ++ ([true, false] ++ listBitEnc boolBitEnc bsFin))⟩
  have rE4 : RunsWithin BorrowK.kIn BorrowK.kOut (fun _ => borrowSeqProg)
      (doublePrependProg BorrowK.kRev BorrowK.kOut rfl rfl bSl) s7
      (2 * (scNatEnc Dfin).length + 2) 0 B s8 := by
    have hmap_cast : ∀ (l : List Bool), l.map (cast (rfl : Bool = Bool)) = l := fun l => by
      induction l with | nil => rfl | cons x xs ih => simp [ih]
    have hr := doublePrependProg_spec (k₀ := BorrowK.kIn) (k₁ := BorrowK.kOut)
      (body := fun _ => borrowSeqProg) BorrowK.kRev BorrowK.kOut (by decide) rfl rfl bSl s7
      (scNatEnc Dfin) (by simpa [s7, mkBStk] using (hmap_cast (scNatEnc Dfin).reverse).symm)
    have hws : storeWorkSpace BorrowK.kIn BorrowK.kOut s7 ≤ B := by rw [bWorkSpace]; simp; omega
    simp only [or_true, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s7, mkBStk, Function.update, hmap_cast]
  have hs8 : s8 = haltStore BorrowK.kOut bInitσ
      ((pairBitEnc scNatEnc (listBitEnc boolBitEnc) (counterFold (D_init, ds))).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkBStk, pairBitEnc, counterFold, Dfin, bsFin, List.append_assoc]
  rw [hs0, ← hs8]
  have hpot : borrowPot 28 D_init ≤ 56 * (scNatEnc D_init).length := borrowPot_le 28 D_init
  have hDfin_sum : (scNatEnc Dfin).length ≤
      (scNatEnc D_init).length + (ds.map (fun d => (scNatEnc d).length + 1)).sum :=
    le_trans hDfin_le (maxBitLen_le_sum D_init ds)
  have hds_sum : ds.length ≤ (ds.map (fun d => (scNatEnc d).length + 1)).sum := by
    induction ds with
    | nil => simp
    | cons x xs ihx => simp; omega
  have rAll := rP1.seq (rP2.seq (rP3.seq (rLoop.seq (rE1.seq (rE2.seq (rE3.seq rE4))))))
  exact rAll.mono (by omega) (by simp) (by simp)

/-- **Main Lemma 11 Machine (`tmBorrowCounterSeq`):**
Amortized stripped LSB-first borrow-counter sequence on `Turing.FinTM2`! -/
noncomputable def tmBorrowCounterSeq :
    TM2Spec (pairBitEnc scNatEnc (listBitEnc scNatEnc))
      (pairBitEnc scNatEnc (listBitEnc boolBitEnc)) counterFold :=
  TM2Spec.of_stackProg
    (K := BorrowK) (Γ := borrowΓ) (σ := Borrowσ) (P := Unit)
    (pairBitEnc scNatEnc (listBitEnc scNatEnc))
    (pairBitEnc scNatEnc (listBitEnc boolBitEnc))
    counterFold .kIn .kOut bInitσ (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => borrowSeqProg) ()
    (fun _ => borrowSeqProg_noPush)
    (fun _ => borrowSeqProg_noPop)
    (fun p => 64 * (scNatEnc p.1).length + 118 * (p.2.map (fun d => (scNatEnc d).length + 1)).sum + 20)
    0
    (fun p => 3 * maxBitLen p.1 p.2 + p.2.length)
    (fun p => borrowSeqProg_runsWithin p.1 p.2)

/-- **Lemma 11 Amortized Time Bound on `FinTM2`:**
Total steps are `O(|D_init| + ∑ (|δᵢ| + 1) + 1)` — NO `ds.length * |D_init|` factor! -/
theorem tmBorrowCounterSeq_time_le (D_init : ℕ) (ds : List ℕ) :
    tmBorrowCounterSeq.timeOf (D_init, ds) ≤
      120 * ((scNatEnc D_init).length + (ds.map (fun d => (scNatEnc d).length + 1)).sum + 1) := by
  change 64 * (scNatEnc D_init).length + 118 * (ds.map (fun d => (scNatEnc d).length + 1)).sum + 20 + 2 ≤ _
  omega

/-- Total space bound of `tmBorrowCounterSeq`. -/
theorem tmBorrowCounterSeq_space_le (D_init : ℕ) (ds : List ℕ) :
    tmBorrowCounterSeq.spaceOf (D_init, ds) ≤
      12 * ((scNatEnc D_init).length + (ds.map (fun d => (scNatEnc d).length + 1)).sum + 1) := by
  change 3 * maxBitLen D_init ds + ds.length + 0 + 1 +
    (pairBitEnc scNatEnc (listBitEnc scNatEnc) (D_init, ds)).length +
    (pairBitEnc scNatEnc (listBitEnc boolBitEnc) (counterFold (D_init, ds))).length ≤ _
  rw [pairBitEnc_length, pairBitEnc_length, listBitEnc_length, listBitEnc_length]
  have h1 := maxBitLen_le_sum D_init ds
  have h2 := le_trans (counterFoldAux_final_len_le D_init ds) h1
  have h3 : (counterFold (D_init, ds)).2.length = ds.length := counterFoldAux_bits_length D_init ds
  have hds_sum : ds.length ≤ (ds.map (fun d => (scNatEnc d).length + 1)).sum := by
    induction ds with
    | nil => simp
    | cons x xs ihx => simp; omega
  have hsum_in_all : ∀ l : List ℕ,
      (l.map (fun x => 2 * (scNatEnc x).length + 2)).sum =
      2 * (l.map (fun x => (scNatEnc x).length + 1)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ihx =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihx]
      omega
  have hsum_in := hsum_in_all ds
  have hsum_out : ((counterFold (D_init, ds)).2.map (fun x => 2 * (boolBitEnc x).length + 2)).sum =
      4 * ds.length := by
    have hmap : ∀ l : List Bool, (l.map (fun x => 2 * (boolBitEnc x).length + 2)).sum = 4 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons b bs ihb =>
        rw [List.map_cons, List.sum_cons, List.length_cons, ihb]
        dsimp [boolBitEnc]; omega
    rw [hmap, h3]
  change 3 * maxBitLen D_init ds + ds.length + 0 + 1 +
    (2 * (scNatEnc D_init).length + 2 + (ds.map (fun x => 2 * (scNatEnc x).length + 2)).sum) +
    (2 * (scNatEnc (counterFoldAux D_init ds).1).length + 2 +
      ((counterFold (D_init, ds)).2.map (fun x => 2 * (boolBitEnc x).length + 2)).sum) ≤ _
  rw [hsum_in, hsum_out]
  omega

/-! ## Section 3: Shared Amortized Carry-Counter Core & `tmCarryCounterSeq` -/

private inductive CarryK | kIn | kP | kRev | kG | kOut deriving DecidableEq

private instance : Fintype CarryK where
  elems := {.kIn, .kP, .kRev, .kG, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def carryΓ (inΓ outΓ : Type) : CarryK → Type
  | .kIn => inΓ
  | .kP => Bool
  | .kRev => Bool
  | .kG => Bool
  | .kOut => outΓ

/-- Finite register for carry-counter machines: `(slot, flag, carry, aux)`. -/
private abbrev Carryσ := Option Bool × Bool × Bool × Bool

private def cInitσ : Carryσ := (none, false, false, false)

private def cSl : Slot Carryσ Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private def mkCStk {inΓ outΓ : Type} (sIn : List inΓ) (sP sRev sG : List Bool) (sOut : List outΓ) :
    ∀ k : CarryK, List (carryΓ inΓ outΓ k)
  | .kIn => sIn
  | .kP => sP
  | .kRev => sRev
  | .kG => sG
  | .kOut => sOut

private lemma cWorkSpace {inΓ outΓ : Type} (v : Carryσ)
    (sIn : List inΓ) (sP sRev sG : List Bool) (sOut : List outΓ) :
    storeWorkSpace CarryK.kIn CarryK.kOut
      (⟨v, mkCStk sIn sP sRev sG sOut⟩ : Store (carryΓ inΓ outΓ) Carryσ) =
      sP.length + sRev.length + sG.length := by
  have hfilt : (Finset.univ.filter (fun k : CarryK => k ≠ CarryK.kIn ∧ k ≠ CarryK.kOut)) =
      {.kP, .kRev, .kG} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [mkCStk]
  omega

/-- One step of Phase 1 (full-adder on `kP` and `kG`, pushing sum bit onto `kRev`). -/
private def cAddBitsAct {inΓ outΓ : Type} : Action (carryΓ inΓ outΓ) Carryσ :=
  .pop .kG (fun v o => (v.1, v.2.1, v.2.2.1, o.getD false))
    (.pop .kP (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2))
      (.push .kRev (fun v => addSum (v.1.getD false) v.2.2.2 v.2.2.1)
        (.load (fun v => (none, true, addCarry (v.1.getD false) v.2.2.2 v.2.2.1, false))
          (.peek .kG (fun v o => (none, o.isSome, v.2.2.1, false)) .done))))

/-- One step of Phase 2 (carry propagation along `kP` into `kRev`). -/
private def cCarryPropAct {inΓ outΓ : Type} : Action (carryΓ inΓ outΓ) Carryσ :=
  .pop .kP (fun v o => (o, v.2.1, v.2.2.1, v.2.2.2))
    (.branch (fun v => v.1 == some true)
      (.push .kRev (fun _ => false) (.load (fun _ => (none, false, true, false)) .done))
      (.push .kRev (fun _ => true) (.load (fun _ => cInitσ) .done)))

/-- Complete amortized in-place addition `kP := kP + kG`, clearing `kG` and `kRev`. -/
private def cAddStepProg {inΓ outΓ : Type} : Prog Unit (carryΓ inΓ outΓ) Carryσ :=
  .seq (.act (.peek .kG (fun _ o => (none, o.isSome, false, false)) .done))
    (.seq (.loop (fun v => v.2.1) (.act cAddBitsAct))
      (.seq (.loop (fun v => v.2.2.1) (.act cCarryPropAct))
        (.seq (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl)
          (.act (.load (fun _ => cInitσ) .done)))))

private lemma cAddStepProg_noPush {inΓ outΓ : Type} :
    (cAddStepProg (inΓ := inΓ) (outΓ := outΓ)).noPush .kIn :=
  ⟨trivial, ⟨⟨by decide, trivial⟩, ⟨⟨⟨by decide, trivial⟩, ⟨by decide, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩

private lemma cAddStepProg_noPop {inΓ outΓ : Type} :
    (cAddStepProg (inΓ := inΓ) (outΓ := outΓ)).noPop .kOut :=
  ⟨trivial, ⟨⟨by decide, ⟨by decide, trivial⟩⟩, ⟨⟨by decide, ⟨trivial, trivial⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _, trivial⟩⟩⟩⟩

private lemma bitsVal_take_drop (p : List Bool) (k : ℕ) :
    bitsVal p = bitsVal (p.take k) + 2 ^ k * bitsVal (p.drop k) := by
  by_cases h : k ≤ p.length
  · have hsp : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
    have hl : (p.take k).length = k := by simp [h]
    conv_lhs => rw [hsp]
    rw [bitsVal_append, hl]
  · push Not at h
    rw [List.take_of_length_le h.le, List.drop_of_length_le h.le]
    simp [bitsVal]

private lemma isStripped_of_ge_two_pow {bs : List Bool}
    (hge : 2 ^ (bs.length - 1) ≤ bitsVal bs) : isStripped bs := by
  unfold isStripped
  intro hlast
  have hrev : bs.reverse.head? = some false := by simpa [List.getLast?_reverse] using hlast
  cases h : bs.reverse with
  | nil => rw [h] at hrev; simp at hrev
  | cons b rs =>
    rw [h] at hrev
    simp only [List.head?_cons, Option.some.injEq] at hrev
    subst hrev
    have hbs : bs = rs.reverse ++ [false] := by
      have := congrArg List.reverse h; simpa [List.reverse_cons] using this
    have hval : bitsVal bs = bitsVal rs.reverse := by
      rw [hbs, bitsVal_append]; simp [bitsVal]
    have hlt := bitsVal_lt_two_pow rs.reverse
    have hlen : bs.length = rs.length + 1 := by rw [hbs]; simp
    rw [List.length_reverse] at hlt
    rw [hlen, Nat.add_sub_cancel, hval] at hge
    omega

private lemma cAddBitsLoop_spec {inΓ outΓ : Type} (body : Unit → Prog Unit (carryΓ inΓ outΓ) Carryσ)
    (sIn : List inΓ) (sOut : List outΓ) (g p accRev : List Bool) (c : Bool) (B : ℕ)
    (hB : p.length + accRev.length + g.length ≤ B) :
    ∃ (sumBits : List Bool) (c' : Bool),
      sumBits.length = g.length ∧
      bitsVal (p.take g.length) + bitsVal g + (if c then 1 else 0) =
        bitsVal sumBits + 2 ^ g.length * (if c' then 1 else 0) ∧
      RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act cAddBitsAct))
        ⟨(none, g.head?.isSome, c, false), mkCStk sIn p accRev g sOut⟩
        (2 * g.length + 1) 0 B
        ⟨(none, false, c', false), mkCStk sIn (p.drop g.length) (sumBits.reverse ++ accRev) [] sOut⟩ := by
  induction g generalizing p accRev c with
  | nil =>
    refine ⟨[], c, rfl, by simp [bitsVal], ?_⟩
    exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [cWorkSpace]; simp at hB ⊢; omega)
  | cons bg gs ih =>
    let bp := p.head?.getD false
    let ptail := p.tail
    let sb := addSum bp bg c
    let c1 := addCarry bp bg c
    let stIn : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, true, c, false), mkCStk sIn p accRev (bg :: gs) sOut⟩
    let stNext : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, gs.head?.isSome, c1, false), mkCStk sIn ptail (sb :: accRev) gs sOut⟩
    have hstep : cAddBitsAct.run stIn = stNext := by
      dsimp only [cAddBitsAct, Action.run, stIn]
      simp only [mkCStk, List.head?_cons, List.tail_cons, Option.getD_some,
        Function.update_of_ne (by decide : CarryK.kP ≠ CarryK.kG),
        Function.update_of_ne (by decide : CarryK.kG ≠ CarryK.kRev),
        Function.update_of_ne (by decide : CarryK.kG ≠ CarryK.kP),
        Function.update_self]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk, Function.update, bp, ptail, sb]
    have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cAddBitsAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn
        (by rw [cWorkSpace]; simp at hB ⊢; omega)
        (by rw [hstep, cWorkSpace]; cases p <;> simp [ptail] at hB ⊢ <;> omega)
    rcases ih ptail (sb :: accRev) c1 (by cases p <;> simp [ptail] at hB ⊢ <;> omega) with
      ⟨sum', c', hsum_len, hval, rRest⟩
    refine ⟨sb :: sum', c', by simp [hsum_len], ?_, ?_⟩
    · have hbit := add_bit_exact bp bg c
      have htake : bitsVal (p.take (gs.length + 1)) =
          (if bp then 1 else 0) + 2 * bitsVal (ptail.take gs.length) := by
        cases hp : p with
        | nil => simp [bp, ptail, hp, bitsVal]
        | cons x xs => simp [bp, ptail, hp, bitsVal]
      simp only [List.length_cons, bitsVal, pow_succ]
      rw [htake]
      dsimp only [sb, c1] at hbit hval ⊢
      linarith
    · have hdrop : ptail.drop gs.length = p.drop (bg :: gs).length := by
        cases p <;> simp [ptail]
      have hr : sum'.reverse ++ (sb :: accRev) = (sb :: sum').reverse ++ accRev := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hdrop, hr] at rRest
      simpa [stIn] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
        (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma cCarryProp_cons {inΓ outΓ : Type} (body : Unit → Prog Unit (carryΓ inΓ outΓ) Carryσ)
    (sIn : List inΓ) (sOut : List outΓ) (t : ℕ) (tail sRev : List Bool) (B : ℕ)
    (hB : (t + 1 + tail.length) + sRev.length ≤ B) :
    RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.2.1) (.act cCarryPropAct))
      ⟨(none, false, true, false), mkCStk sIn (List.replicate t true ++ (false :: tail)) sRev [] sOut⟩
      (2 * t + 3) 0 B
      ⟨cInitσ, mkCStk sIn tail (true :: (List.replicate t false ++ sRev)) [] sOut⟩ := by
  induction t generalizing sRev with
  | zero =>
    let stIn : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, false, true, false), mkCStk sIn (false :: tail) sRev [] sOut⟩
    let stOut : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨cInitσ, mkCStk sIn tail (true :: sRev) [] sOut⟩
    have hstep : cCarryPropAct.run stIn = stOut := by
      dsimp only [cCarryPropAct, Action.run, stIn]
      simp only [mkCStk, List.head?_cons, List.tail_cons]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk, Function.update]
    have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cCarryPropAct) stIn 1 0 B stOut := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp; omega)
        (by rw [hstep, cWorkSpace]; simp; omega)
    have r2 : RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.2.1) (.act cCarryPropAct))
        stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cWorkSpace]; simp; omega)
    simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | succ t ih =>
    let stIn : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, false, true, false),
        mkCStk sIn (true :: (List.replicate t true ++ (false :: tail))) sRev [] sOut⟩
    let stNext : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, false, true, false),
        mkCStk sIn (List.replicate t true ++ (false :: tail)) (false :: sRev) [] sOut⟩
    have hstep : cCarryPropAct.run stIn = stNext := by
      dsimp only [cCarryPropAct, Action.run, stIn]
      simp only [mkCStk, List.head?_cons, List.tail_cons, beq_self_eq_true, ↓reduceIte]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk, Function.update]
    have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cCarryPropAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp; omega)
        (by rw [hstep, cWorkSpace]; simp; omega)
    have rRest := ih (false :: sRev) (by simp; omega)
    have hrep : List.replicate t false ++ (false :: sRev) = List.replicate (t + 1) false ++ sRev := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep] at rRest
    simpa [List.replicate_succ, List.cons_append, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private lemma cCarryProp_nil {inΓ outΓ : Type} (body : Unit → Prog Unit (carryΓ inΓ outΓ) Carryσ)
    (sIn : List inΓ) (sOut : List outΓ) (t : ℕ) (sRev : List Bool) (B : ℕ)
    (hB : t + sRev.length + 1 ≤ B) :
    RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.2.1) (.act cCarryPropAct))
      ⟨(none, false, true, false), mkCStk sIn (List.replicate t true) sRev [] sOut⟩
      (2 * t + 3) 0 B
      ⟨cInitσ, mkCStk sIn [] (true :: (List.replicate t false ++ sRev)) [] sOut⟩ := by
  induction t generalizing sRev with
  | zero =>
    let stIn : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, false, true, false), mkCStk sIn [] sRev [] sOut⟩
    let stOut : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨cInitσ, mkCStk sIn [] (true :: sRev) [] sOut⟩
    have hstep : cCarryPropAct.run stIn = stOut := by
      dsimp only [cCarryPropAct, Action.run, stIn]
      simp only [mkCStk, List.head?_nil, List.tail_nil]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk, Function.update]
    have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cCarryPropAct) stIn 1 0 B stOut := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp; omega)
        (by rw [hstep, cWorkSpace]; simp; omega)
    have r2 : RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.2.1) (.act cCarryPropAct))
        stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cWorkSpace]; simp; omega)
    simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono
      (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  | succ t ih =>
    let stIn : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, false, true, false), mkCStk sIn (true :: List.replicate t true) sRev [] sOut⟩
    let stNext : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨(none, false, true, false), mkCStk sIn (List.replicate t true) (false :: sRev) [] sOut⟩
    have hstep : cCarryPropAct.run stIn = stNext := by
      dsimp only [cCarryPropAct, Action.run, stIn]
      simp only [mkCStk, List.head?_cons, List.tail_cons, beq_self_eq_true, ↓reduceIte]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk, Function.update]
    have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cCarryPropAct) stIn 1 0 B stNext := by
      rw [← hstep]
      exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp; omega)
        (by rw [hstep, cWorkSpace]; simp; omega)
    have rRest := ih (false :: sRev) (by simp; omega)
    have hrep : List.replicate t false ++ (false :: sRev) = List.replicate (t + 1) false ++ sRev := by
      simp [List.replicate_succ', List.append_assoc]
    rw [hrep] at rRest
    simpa [List.replicate_succ, stIn] using
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

/-- **Shared Amortized Carry-Counter Addition Theorem (`cAddStep_amortized`):**
Executes `cAddStepProg` updating `kP : scNatEnc p ↦ scNatEnc (p + g)` in `stepT` steps with
`stepT + (4 * |g| + 8) + Φ(p + g) ≤ Φ(p) + 48 * (|g| + 1)` (potential `Φ(p) = 16 * oneCount (scNatEnc p)`)
and peak working space `≤ 2 * (scNatEnc (p + g)).length`! -/
private lemma cAddStep_amortized {inΓ outΓ : Type} (body : Unit → Prog Unit (carryΓ inΓ outΓ) Carryσ)
    (sIn : List inΓ) (sOut : List outΓ) (p g : ℕ) (B : ℕ)
    (hB : 2 * (scNatEnc (p + g)).length ≤ B) :
    ∃ stepT : ℕ,
      stepT + (4 * (scNatEnc g).length + 8) + carryPot 18 (p + g) ≤
        carryPot 18 p + 54 * ((scNatEnc g).length + 1) ∧
      RunsWithin CarryK.kIn CarryK.kOut body cAddStepProg
        ⟨cInitσ, mkCStk sIn (scNatEnc p) [] (scNatEnc g) sOut⟩
        stepT 0 B
        ⟨cInitσ, mkCStk sIn (scNatEnc (p + g)) [] [] sOut⟩ := by
  set lp := scNatEnc p
  set lg := scNatEnc g
  have hp_str : isStripped lp := isStripped_natEnc p
  have hg_str : isStripped lg := isStripped_natEnc g
  have hp_val : bitsVal lp = p := bitsVal_natEnc p
  have hg_val : bitsVal lg = g := bitsVal_natEnc g
  have hp_le : lp.length ≤ (scNatEnc (p + g)).length := scNatEnc_length_mono (Nat.le_add_right p g)
  have hg_le : lg.length ≤ (scNatEnc (p + g)).length := scNatEnc_length_mono (Nat.le_add_left g p)
  let s0 : Store (carryΓ inΓ outΓ) Carryσ := ⟨cInitσ, mkCStk sIn lp [] lg sOut⟩
  let s1 : Store (carryΓ inΓ outΓ) Carryσ :=
    ⟨(none, lg.head?.isSome, false, false), mkCStk sIn lp [] lg sOut⟩
  have r0 : RunsWithin CarryK.kIn CarryK.kOut body
      (.act (.peek .kG (fun _ o => (none, o.isSome, false, false)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [cWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [cWorkSpace]; simp; omega)
  rcases cAddBitsLoop_spec body sIn sOut lg lp [] false B (by simp; omega) with
    ⟨sumBits, c1, hsum_len, hsum_val, r1⟩
  simp only [List.append_nil] at r1
  have hp_decomp := bitsVal_take_drop lp lg.length
  cases hc1 : c1 with
  | false =>
    -- No carry propagation (`t = 0`)!
    have hsum_val' : bitsVal (lp.take lg.length) + g = bitsVal sumBits := by
      simp only [hc1, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hsum_val
      omega
    have hres_val : bitsVal (sumBits ++ lp.drop lg.length) = p + g := by
      rw [bitsVal_append, hsum_len]; omega
    have hres_str : isStripped (sumBits ++ lp.drop lg.length) := by
      cases hdrop : lp.drop lg.length with
      | nil =>
        rw [List.append_nil]
        cases hlg : lg with
        | nil =>
          have hsn : sumBits = [] := List.eq_nil_of_length_eq_zero (by rw [hsum_len, hlg]; rfl)
          rw [hsn]; simp [isStripped]
        | cons _ _ =>
          have hge : 2 ^ (sumBits.length - 1) ≤ bitsVal sumBits := by
            have hg_ge := ge_two_pow_of_isStripped hg_str (by rw [hlg]; simp)
            rw [hsum_len]; omega
          exact isStripped_of_ge_two_pow hge
      | cons hd hds =>
        refine isStripped_append_of_ne_nil sumBits (hd :: hds) (by simp) ?_
        rw [← hdrop]; exact isStripped_drop lp lg.length hp_str
    have hres_eq : sumBits ++ lp.drop lg.length = scNatEnc (p + g) :=
      eq_natEnc_of_isStripped hres_str hres_val
    let s2 : Store (carryΓ inΓ outΓ) Carryσ :=
      ⟨cInitσ, mkCStk sIn (lp.drop lg.length) sumBits.reverse [] sOut⟩
    have r2 : RunsWithin CarryK.kIn CarryK.kOut body
        (.loop (fun v => v.2.2.1) (.act cCarryPropAct)) s2 1 0 B s2 :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl
        (by rw [cWorkSpace]; simp [hsum_len]; omega)
    let s3 : Store (carryΓ inΓ outΓ) Carryσ := ⟨cInitσ, mkCStk sIn (scNatEnc (p + g)) [] [] sOut⟩
    have r3 : RunsWithin CarryK.kIn CarryK.kOut body
        (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl) s2 (2 * lg.length + 2) 0 B s3 := by
      have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut) (body := body)
        CarryK.kRev CarryK.kP (by decide) _root_.id cSl s2
      have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
          CarryK.kP = CarryK.kIn ∨ CarryK.kP = CarryK.kOut := .inl (by decide)
      have hws : storeWorkSpace CarryK.kIn CarryK.kOut s2 ≤ B := by
        rw [cWorkSpace]; simp [hsum_len]; omega
      have hl : (s2.stk CarryK.kRev).length = lg.length := by simp [s2, mkCStk, hsum_len]
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, mkCStk, Function.update, hres_eq]
    have r4 : RunsWithin CarryK.kIn CarryK.kOut body
        (.act (.load (fun _ => cInitσ) .done)) s3 1 0 B s3 :=
      RunsWithin.act_le _ s3 (by rw [cWorkSpace]; simp; omega)
        (by dsimp only [Action.run, s3]; rw [cWorkSpace]; simp; omega)
    have r1' : RunsWithin CarryK.kIn CarryK.kOut body
        (.loop (fun v => v.2.1) (.act cAddBitsAct)) s1 (2 * lg.length + 1) 0 B s2 := by
      simpa [hc1, s1, s2, cInitσ] using r1
    have rAll : RunsWithin CarryK.kIn CarryK.kOut body cAddStepProg s0 (4 * lg.length + 6) 0 B s3 :=
      (r0.seq (r1'.seq (r2.seq (r3.seq r4)))).mono (by omega) (by simp) (by simp)
    refine ⟨4 * lg.length + 6, ?_, rAll⟩
    have ho' : oneCount (scNatEnc (p + g)) + 0 ≤ oneCount lp + (lg.length + 1) + 1 := by
      have h1 : oneCount lp = oneCount (lp.take lg.length) + oneCount (lp.drop lg.length) := by
        rw [← oneCount_append, List.take_append_drop]
      rw [← hres_eq, oneCount_append]
      have hs := oneCount_le_length sumBits
      omega
    have ham := amortized_carry_bound (C₁ := 18) (b_g := lg.length + 1) (t := 0) (p := p) (p' := p + g)
      (steps := (4 * lg.length + 6) + (4 * lg.length + 8)) (by omega) ho'
    omega
  | true =>
    -- Carry propagation (`c1 = true`)!
    have hsum_val' : bitsVal (lp.take lg.length) + g = bitsVal sumBits + 2 ^ lg.length := by
      simp only [hc1, ↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at hsum_val
      omega
    rcases exists_first_false_or_nil (lp.drop lg.length) with ⟨t, tail, hdrop_eq⟩ | ⟨t, hdrop_eq⟩
    · -- Subcase A: `lp.drop lg.length = replicate t true ++ (false :: tail)`
      have hres_val : bitsVal (sumBits ++ List.replicate t false ++ (true :: tail)) = p + g := by
        have hdrop_val : bitsVal (lp.drop lg.length) =
            bitsVal (List.replicate t true) + 2 ^ t * (2 * bitsVal tail) := by
          rw [hdrop_eq, bitsVal_append, List.length_replicate]
          simp [bitsVal]
        rw [hdrop_val] at hp_decomp
        have hrt := bitsVal_replicate_true t
        rw [bitsVal_append, bitsVal_append, hsum_len, List.length_append, hsum_len,
          List.length_replicate, bitsVal_replicate_false, mul_zero, add_zero]
        simp only [bitsVal, ↓reduceIte]
        have hpow : 2 ^ (lg.length + t) = 2 ^ lg.length * 2 ^ t := pow_add 2 lg.length t
        rw [hpow, mul_add]
        have h1 : 2 ^ lg.length * (bitsVal (List.replicate t true) + 1) = 2 ^ lg.length * 2 ^ t := by
          rw [hrt]
        have h2 : 2 ^ lg.length * (bitsVal (List.replicate t true) + 1) =
            2 ^ lg.length * bitsVal (List.replicate t true) + 2 ^ lg.length := by ring
        have h3 : 2 ^ lg.length * 2 ^ t * (2 * bitsVal tail) =
            2 ^ lg.length * (2 ^ t * (2 * bitsVal tail)) := by ring
        have h4 : 2 ^ lg.length * (bitsVal (List.replicate t true) + 2 ^ t * (2 * bitsVal tail)) =
            2 ^ lg.length * bitsVal (List.replicate t true) +
            2 ^ lg.length * (2 ^ t * (2 * bitsVal tail)) := by ring
        linarith
      have hres_str : isStripped (sumBits ++ List.replicate t false ++ (true :: tail)) := by
        cases htl : tail with
        | nil =>
          refine isStripped_append_of_ne_nil _ [true] (by simp) (by simp [isStripped])
        | cons ht hts =>
          have h1 : isStripped (List.replicate t true ++ (false :: tail)) := by
            rw [← hdrop_eq]; exact isStripped_drop lp lg.length hp_str
          have h2 : isStripped (false :: tail) := by
            simpa [List.drop_append] using isStripped_drop _ t h1
          have h3 : isStripped (ht :: hts) := by rw [← htl]; exact isStripped_tail_of_ne_nil h2
          refine isStripped_append_of_ne_nil _ (true :: ht :: hts) (by simp)
            (isStripped_append_of_ne_nil [true] _ (by simp) h3)
      have hres_eq : sumBits ++ List.replicate t false ++ (true :: tail) = scNatEnc (p + g) :=
        eq_natEnc_of_isStripped hres_str hres_val
      have hres_len : lg.length + t + 1 + tail.length = (scNatEnc (p + g)).length := by
        rw [← hres_eq]; simp [hsum_len]; omega
      let s2 : Store (carryΓ inΓ outΓ) Carryσ :=
        ⟨(none, false, true, false), mkCStk sIn (lp.drop lg.length) sumBits.reverse [] sOut⟩
      let revMid : List Bool := true :: (List.replicate t false ++ sumBits.reverse)
      let s3 : Store (carryΓ inΓ outΓ) Carryσ := ⟨cInitσ, mkCStk sIn tail revMid [] sOut⟩
      have r2 : RunsWithin CarryK.kIn CarryK.kOut body
          (.loop (fun v => v.2.2.1) (.act cCarryPropAct)) s2 (2 * t + 3) 0 B s3 := by
        have hr := cCarryProp_cons body sIn sOut t tail sumBits.reverse B
          (by simp [hsum_len]; omega)
        simpa [s2, s3, hdrop_eq, revMid] using hr
      let s4 : Store (carryΓ inΓ outΓ) Carryσ := ⟨cInitσ, mkCStk sIn (scNatEnc (p + g)) [] [] sOut⟩
      have r3 : RunsWithin CarryK.kIn CarryK.kOut body
          (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl) s3
          (2 * (lg.length + t + 1) + 2) 0 B s4 := by
        have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut) (body := body)
          CarryK.kRev CarryK.kP (by decide) _root_.id cSl s3
        have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
            CarryK.kP = CarryK.kIn ∨ CarryK.kP = CarryK.kOut := .inl (by decide)
        have hws : storeWorkSpace CarryK.kIn CarryK.kOut s3 ≤ B := by
          rw [cWorkSpace]; simp [revMid, hsum_len]; omega
        have hl : (s3.stk CarryK.kRev).length = lg.length + t + 1 := by
          simp [s3, mkCStk, revMid, hsum_len]; omega
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s3, mkCStk, revMid, Function.update, ← hres_eq, List.append_assoc]
      have r4 : RunsWithin CarryK.kIn CarryK.kOut body
          (.act (.load (fun _ => cInitσ) .done)) s4 1 0 B s4 :=
        RunsWithin.act_le _ s4 (by rw [cWorkSpace]; simp; omega)
          (by dsimp only [Action.run, s4]; rw [cWorkSpace]; simp; omega)
      have r1' : RunsWithin CarryK.kIn CarryK.kOut body
          (.loop (fun v => v.2.1) (.act cAddBitsAct)) s1 (2 * lg.length + 1) 0 B s2 := by
        simpa [hc1, s1, s2] using r1
      have rAll : RunsWithin CarryK.kIn CarryK.kOut body cAddStepProg s0
          (4 * lg.length + 4 * t + 10) 0 B s4 :=
        (r0.seq (r1'.seq (r2.seq (r3.seq r4)))).mono (by omega) (by simp) (by simp)
      refine ⟨4 * lg.length + 4 * t + 10, ?_, rAll⟩
      have ho' : oneCount (scNatEnc (p + g)) + t ≤ oneCount lp + (lg.length + 1) + 1 := by
        have h1 : oneCount lp = oneCount (lp.take lg.length) + t + oneCount tail := by
          have ha : oneCount lp = oneCount (lp.take lg.length) + oneCount (lp.drop lg.length) := by
            rw [← oneCount_append, List.take_append_drop]
          rw [ha, hdrop_eq, oneCount_append]
          simp [oneCount]
          omega
        have h2 : oneCount (scNatEnc (p + g)) = oneCount sumBits + 1 + oneCount tail := by
          rw [← hres_eq, oneCount_append, oneCount_append]
          have hrep0 : oneCount (List.replicate t false) = 0 := by simp [oneCount, List.count_replicate]
          rw [hrep0]
          simp [oneCount]
          omega
        have hs := oneCount_le_length sumBits
        omega
      have ham := amortized_carry_bound (C₁ := 18) (b_g := lg.length + 1) (t := t) (p := p) (p' := p + g)
        (steps := (4 * lg.length + 4 * t + 10) + (4 * lg.length + 8)) (by omega) ho'
      omega
    · -- Subcase B: `lp.drop lg.length = replicate t true`
      have hres_val : bitsVal (sumBits ++ List.replicate t false ++ [true]) = p + g := by
        have hrt := bitsVal_replicate_true t
        rw [bitsVal_append, bitsVal_append, hsum_len, List.length_append, hsum_len,
          List.length_replicate, bitsVal_replicate_false, mul_zero, add_zero]
        simp only [bitsVal, ↓reduceIte, mul_zero, add_zero]
        have hpow : 2 ^ (lg.length + t) = 2 ^ lg.length * 2 ^ t := pow_add 2 lg.length t
        rw [hdrop_eq] at hp_decomp
        rw [hpow]
        have h1 : 2 ^ lg.length * (bitsVal (List.replicate t true) + 1) = 2 ^ lg.length * 2 ^ t := by
          rw [hrt]
        have h2 : 2 ^ lg.length * (bitsVal (List.replicate t true) + 1) =
            2 ^ lg.length * bitsVal (List.replicate t true) + 2 ^ lg.length := by ring
        linarith
      have hres_str : isStripped (sumBits ++ List.replicate t false ++ [true]) :=
        isStripped_append_of_ne_nil _ [true] (by simp) (by simp [isStripped])
      have hres_eq : sumBits ++ List.replicate t false ++ [true] = scNatEnc (p + g) :=
        eq_natEnc_of_isStripped hres_str hres_val
      have hres_len : lg.length + t + 1 = (scNatEnc (p + g)).length := by
        rw [← hres_eq]; simp [hsum_len]; omega
      let s2 : Store (carryΓ inΓ outΓ) Carryσ :=
        ⟨(none, false, true, false), mkCStk sIn (lp.drop lg.length) sumBits.reverse [] sOut⟩
      let revMid : List Bool := true :: (List.replicate t false ++ sumBits.reverse)
      let s3 : Store (carryΓ inΓ outΓ) Carryσ := ⟨cInitσ, mkCStk sIn [] revMid [] sOut⟩
      have r2 : RunsWithin CarryK.kIn CarryK.kOut body
          (.loop (fun v => v.2.2.1) (.act cCarryPropAct)) s2 (2 * t + 3) 0 B s3 := by
        have hr := cCarryProp_nil body sIn sOut t sumBits.reverse B
          (by simp [hsum_len]; omega)
        simpa [s2, s3, hdrop_eq, revMid] using hr
      let s4 : Store (carryΓ inΓ outΓ) Carryσ := ⟨cInitσ, mkCStk sIn (scNatEnc (p + g)) [] [] sOut⟩
      have r3 : RunsWithin CarryK.kIn CarryK.kOut body
          (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl) s3
          (2 * (lg.length + t + 1) + 2) 0 B s4 := by
        have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut) (body := body)
          CarryK.kRev CarryK.kP (by decide) _root_.id cSl s3
        have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
            CarryK.kP = CarryK.kIn ∨ CarryK.kP = CarryK.kOut := .inl (by decide)
        have hws : storeWorkSpace CarryK.kIn CarryK.kOut s3 ≤ B := by
          rw [cWorkSpace]; simp [revMid, hsum_len]; omega
        have hl : (s3.stk CarryK.kRev).length = lg.length + t + 1 := by
          simp [s3, mkCStk, revMid, hsum_len]; omega
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [s3, mkCStk, revMid, Function.update, ← hres_eq, List.append_assoc]
      have r4 : RunsWithin CarryK.kIn CarryK.kOut body
          (.act (.load (fun _ => cInitσ) .done)) s4 1 0 B s4 :=
        RunsWithin.act_le _ s4 (by rw [cWorkSpace]; simp; omega)
          (by dsimp only [Action.run, s4]; rw [cWorkSpace]; simp; omega)
      have r1' : RunsWithin CarryK.kIn CarryK.kOut body
          (.loop (fun v => v.2.1) (.act cAddBitsAct)) s1 (2 * lg.length + 1) 0 B s2 := by
        simpa [hc1, s1, s2] using r1
      have rAll : RunsWithin CarryK.kIn CarryK.kOut body cAddStepProg s0
          (4 * lg.length + 4 * t + 10) 0 B s4 :=
        (r0.seq (r1'.seq (r2.seq (r3.seq r4)))).mono (by omega) (by simp) (by simp)
      refine ⟨4 * lg.length + 4 * t + 10, ?_, rAll⟩
      have ho' : oneCount (scNatEnc (p + g)) + t ≤ oneCount lp + (lg.length + 1) + 1 := by
        have h1 : oneCount lp = oneCount (lp.take lg.length) + t := by
          have ha : oneCount lp = oneCount (lp.take lg.length) + oneCount (lp.drop lg.length) := by
            rw [← oneCount_append, List.take_append_drop]
          rw [ha, hdrop_eq]
          simp [oneCount]
        have h2 : oneCount (scNatEnc (p + g)) = oneCount sumBits + 1 := by
          rw [← hres_eq, oneCount_append, oneCount_append]
          have hrep0 : oneCount (List.replicate t false) = 0 := by simp [oneCount, List.count_replicate]
          rw [hrep0]
          simp [oneCount]
        have hs := oneCount_le_length sumBits
        omega
      have ham := amortized_carry_bound (C₁ := 18) (b_g := lg.length + 1) (t := t) (p := p) (p' := p + g)
        (steps := (4 * lg.length + 4 * t + 10) + (4 * lg.length + 8)) (by omega) ho'
      omega

/-! ### `tmCarryCounterSeq`: Amortized Carry-Counter Sequence (`pairBitEnc scNatEnc (listBitEnc scNatEnc) → scNatEnc`) -/

private def cPopPairAct : Action (carryΓ Bool Bool) Carryσ :=
  .pop .kIn (fun v o => (v.1, v.2.1, false, o.getD true))
    (.pop .kIn (fun v o => (o, !v.2.2.2, false, v.2.2.2))
      (.branch (fun v => v.2.1)
        (.push .kRev (fun v => v.1.getD false) (.load (fun _ => (none, true, false, false)) .done))
        (.load (fun _ => cInitσ) .done)))

private def cReadDoubledProg : Prog Unit (carryΓ Bool Bool) Carryσ :=
  .seq (.act (.load (fun _ => (none, true, false, false)) .done))
       (.loop (fun v => v.2.1) (.act cPopPairAct))

private def carrySeqProg : Prog Unit (carryΓ Bool Bool) Carryσ :=
  .seq cReadDoubledProg
    (.seq (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl)
      (.seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))
        (.seq (.loop (fun v => v.2.1)
          (.seq cReadDoubledProg
            (.seq (transferMapStackProg CarryK.kRev CarryK.kG _root_.id cSl)
              (.seq cAddStepProg
                (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))))))
          (.seq (transferMapStackProg CarryK.kP CarryK.kRev _root_.id cSl)
            (transferMapStackProg CarryK.kRev CarryK.kOut _root_.id cSl)))))

private lemma carrySeqProg_noPush : carrySeqProg.noPush .kIn :=
  ⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨cAddStepProg_noPush, trivial⟩⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
     transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩

private lemma carrySeqProg_noPop : carrySeqProg.noPop .kOut :=
  ⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨cAddStepProg_noPop, trivial⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
     transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩

private lemma cReadDoubled_spec (body : Unit → Prog Unit (carryΓ Bool Bool) Carryσ)
    (v0 : Carryσ) (l rest sP sG sOut : List Bool) (B : ℕ)
    (hB : sP.length + l.length + sG.length ≤ B) :
    RunsWithin CarryK.kIn CarryK.kOut body cReadDoubledProg
      ⟨v0, mkCStk (doubleBits l ++ [true, false] ++ rest) sP [] sG sOut⟩
      (2 * l.length + 4) 0 B
      ⟨cInitσ, mkCStk rest sP l.reverse sG sOut⟩ := by
  have hloop : ∀ (xs acc : List Bool),
      sP.length + (xs.length + acc.length) + sG.length ≤ B →
      RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act cPopPairAct))
        ⟨(none, true, false, false), mkCStk (doubleBits xs ++ [true, false] ++ rest) sP acc sG sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨cInitσ, mkCStk rest sP (xs.reverse ++ acc) sG sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let stIn : Store (carryΓ Bool Bool) Carryσ :=
        ⟨(none, true, false, false), mkCStk ([true, false] ++ rest) sP acc sG sOut⟩
      let stOut : Store (carryΓ Bool Bool) Carryσ := ⟨cInitσ, mkCStk rest sP acc sG sOut⟩
      have hstep : cPopPairAct.run stIn = stOut := by
        dsimp only [cPopPairAct, Action.run, stIn]
        simp only [mkCStk, List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some,
          Bool.not_true]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkCStk, Function.update]
      have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cPopPairAct) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp at hB'; omega)
          (by rw [hstep, cWorkSpace]; simp at hB'; omega)
      have r2 : RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act cPopPairAct))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cWorkSpace]; simp at hB'; omega)
      simpa [doubleBits, stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hB'
      let stIn : Store (carryΓ Bool Bool) Carryσ :=
        ⟨(none, true, false, false),
          mkCStk (false :: b :: (doubleBits bs ++ [true, false] ++ rest)) sP acc sG sOut⟩
      let stNext : Store (carryΓ Bool Bool) Carryσ :=
        ⟨(none, true, false, false),
          mkCStk (doubleBits bs ++ [true, false] ++ rest) sP (b :: acc) sG sOut⟩
      have hstep : cPopPairAct.run stIn = stNext := by
        dsimp only [cPopPairAct, Action.run, stIn]
        simp only [mkCStk, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkCStk, Function.update]
      have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act cPopPairAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, cWorkSpace]; simp at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [doubleBits, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store (carryΓ Bool Bool) Carryσ :=
    ⟨v0, mkCStk (doubleBits l ++ [true, false] ++ rest) sP [] sG sOut⟩
  let s1 : Store (carryΓ Bool Bool) Carryσ :=
    ⟨(none, true, false, false), mkCStk (doubleBits l ++ [true, false] ++ rest) sP [] sG sOut⟩
  have r0 : RunsWithin CarryK.kIn CarryK.kOut body (.act (.load (fun _ => (none, true, false, false)) .done))
      s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [cWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [cWorkSpace]; simp; omega)
  have rL : RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act cPopPairAct))
      s1 (2 * l.length + 3) 0 B ⟨cInitσ, mkCStk rest sP l.reverse sG sOut⟩ := by
    simpa [s1] using hloop l [] (by simp; omega)
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma le_foldl_add (p : ℕ) (gs : List ℕ) : p ≤ gs.foldl (· + ·) p := by
  induction gs generalizing p with
  | nil => exact le_rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_add_right p g) (ih (p + g))

/-- **Amortized `RunsWithin` bound for `carrySeqProg`:**
Updates `p₀` by adding all gaps `gs` in:
- Steps `≤ 24 * |p₀| + 52 * ∑ (|gᵢ| + 1) + 16` (NO `gs.length * |p₀|` factor!),
- Depth `0`,
- Peak working space `≤ 2 * (scNatEnc (carryFold (p₀, gs))).length` (INDEPENDENT of `gs.length`!) -/
theorem carrySeqProg_runsWithin (p₀ : ℕ) (gs : List ℕ) :
    RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg) carrySeqProg
      (initStore CarryK.kIn cInitσ
        ((pairBitEnc scNatEnc (listBitEnc scNatEnc) (p₀, gs)).map (Equiv.refl Bool)))
      (26 * (scNatEnc p₀).length + 58 * (gs.map (fun g => (scNatEnc g).length + 1)).sum + 16)
      0
      (2 * (scNatEnc (carryFold (p₀, gs))).length)
      (haltStore CarryK.kOut cInitσ ((scNatEnc (carryFold (p₀, gs))).map (Equiv.refl Bool))) := by
  set pFin : ℕ := carryFold (p₀, gs)
  set B : ℕ := 2 * (scNatEnc pFin).length
  let bodyProg : Prog Unit (carryΓ Bool Bool) Carryσ :=
    .seq cReadDoubledProg
      (.seq (transferMapStackProg CarryK.kRev CarryK.kG _root_.id cSl)
        (.seq cAddStepProg
          (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))))
  have hmain : ∀ (gs' : List ℕ) (p : ℕ),
      gs'.foldl (· + ·) p = pFin →
      RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
        (.loop (fun v => v.2.1) bodyProg)
        ⟨(none, (listBitEnc scNatEnc gs').head?.isSome, false, false),
          mkCStk (listBitEnc scNatEnc gs') (scNatEnc p) [] [] []⟩
        (carryPot 18 p + 54 * (gs'.map (fun g => (scNatEnc g).length + 1)).sum + 1)
        0 B
        ⟨cInitσ, mkCStk [] (scNatEnc pFin) [] [] []⟩ := by
    intro gs'
    induction gs' with
    | nil =>
      intro p hp
      simp only [List.foldl_nil] at hp
      subst hp
      exact (RunsWithin.loop_false rfl).mono (by simp) le_rfl (by rw [cWorkSpace]; simp; omega)
    | cons g rest ih =>
      intro p hp
      have hp_rest : rest.foldl (· + ·) (p + g) = pFin := by simpa [List.foldl_cons] using hp
      have hpg_le : p + g ≤ pFin := by rw [← hp_rest]; exact le_foldl_add (p + g) rest
      have hpg_len : (scNatEnc (p + g)).length ≤ (scNatEnc pFin).length := scNatEnc_length_mono hpg_le
      have hp_len : (scNatEnc p).length ≤ (scNatEnc pFin).length :=
        scNatEnc_length_mono (le_trans (Nat.le_add_right p g) hpg_le)
      have hg_len : (scNatEnc g).length ≤ (scNatEnc pFin).length :=
        scNatEnc_length_mono (le_trans (Nat.le_add_left g p) hpg_le)
      have hhead : (listBitEnc scNatEnc (g :: rest)).head?.isSome = true := by
        simp only [listBitEnc]; cases scNatEnc g <;> simp [doubleBits]
      let st0 : Store (carryΓ Bool Bool) Carryσ :=
        ⟨(none, true, false, false),
          mkCStk (doubleBits (scNatEnc g) ++ [true, false] ++ listBitEnc scNatEnc rest)
            (scNatEnc p) [] [] []⟩
      let st1 : Store (carryΓ Bool Bool) Carryσ :=
        ⟨cInitσ, mkCStk (listBitEnc scNatEnc rest) (scNatEnc p) (scNatEnc g).reverse [] []⟩
      have r1 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
          cReadDoubledProg st0 (2 * (scNatEnc g).length + 4) 0 B st1 :=
        cReadDoubled_spec (fun _ => carrySeqProg) (none, true, false, false)
          (scNatEnc g) (listBitEnc scNatEnc rest) (scNatEnc p) [] [] B (by simp; omega)
      let st2 : Store (carryΓ Bool Bool) Carryσ :=
        ⟨cInitσ, mkCStk (listBitEnc scNatEnc rest) (scNatEnc p) [] (scNatEnc g) []⟩
      have r2 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
          (transferMapStackProg CarryK.kRev CarryK.kG _root_.id cSl) st1
          (2 * (scNatEnc g).length + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
          (body := fun _ => carrySeqProg) CarryK.kRev CarryK.kG (by decide) _root_.id cSl st1
        have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
            CarryK.kG = CarryK.kIn ∨ CarryK.kG = CarryK.kOut := .inl (by decide)
        have hws : storeWorkSpace CarryK.kIn CarryK.kOut st1 ≤ B := by
          rw [cWorkSpace]; simp; omega
        have hl : (st1.stk CarryK.kRev).length = (scNatEnc g).length := by simp [st1, mkCStk]
        simp only [hcond, ↓reduceIte, add_zero, hl] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [st1, mkCStk, Function.update]
      rcases cAddStep_amortized (fun _ => carrySeqProg) (listBitEnc scNatEnc rest) [] p g B
          (by omega) with ⟨stepT, ham, r3⟩
      let st3 : Store (carryΓ Bool Bool) Carryσ :=
        ⟨cInitσ, mkCStk (listBitEnc scNatEnc rest) (scNatEnc (p + g)) [] [] []⟩
      let st4 : Store (carryΓ Bool Bool) Carryσ :=
        ⟨(none, (listBitEnc scNatEnc rest).head?.isSome, false, false),
          mkCStk (listBitEnc scNatEnc rest) (scNatEnc (p + g)) [] [] []⟩
      have r4 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
          (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) st3 1 0 B st4 :=
        RunsWithin.act_le _ st3 r3.end_le_space
          (by change storeWorkSpace CarryK.kIn CarryK.kOut st3 ≤ B; exact r3.end_le_space)
      have rRest := ih (p + g) hp_rest
      have rBody := r1.seq (r2.seq (r3.seq r4))
      have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
      have htime :
          (2 * (scNatEnc g).length + 4) + ((2 * (scNatEnc g).length + 2) + (stepT + 1)) +
            (carryPot 18 (p + g) + 54 * (rest.map (fun x => (scNatEnc x).length + 1)).sum + 1) + 1 ≤
          carryPot 18 p + 54 * ((g :: rest).map (fun x => (scNatEnc x).length + 1)).sum + 1 := by
        simp only [List.map_cons, List.sum_cons]
        omega
      simpa [listBitEnc, hhead, st0] using rAll.mono htime (by simp) (by simp)
  -- Assemble prologue + main loop + epilogue
  have hp0_len : (scNatEnc p₀).length ≤ (scNatEnc pFin).length :=
    scNatEnc_length_mono (le_foldl_add p₀ gs)
  let s0 : Store (carryΓ Bool Bool) Carryσ :=
    ⟨cInitσ, mkCStk (doubleBits (scNatEnc p₀) ++ [true, false] ++ listBitEnc scNatEnc gs) [] [] [] []⟩
  have hs0 : initStore CarryK.kIn cInitσ
      ((pairBitEnc scNatEnc (listBitEnc scNatEnc) (p₀, gs)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, mkCStk]
  let s1 : Store (carryΓ Bool Bool) Carryσ :=
    ⟨cInitσ, mkCStk (listBitEnc scNatEnc gs) [] (scNatEnc p₀).reverse [] []⟩
  have rP1 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
      cReadDoubledProg s0 (2 * (scNatEnc p₀).length + 4) 0 B s1 :=
    cReadDoubled_spec (fun _ => carrySeqProg) cInitσ (scNatEnc p₀) (listBitEnc scNatEnc gs) [] [] [] B
      (by simp; omega)
  let s2 : Store (carryΓ Bool Bool) Carryσ :=
    ⟨cInitσ, mkCStk (listBitEnc scNatEnc gs) (scNatEnc p₀) [] [] []⟩
  have rP2 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
      (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl) s1 (2 * (scNatEnc p₀).length + 2) 0 B s2 := by
    have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
      (body := fun _ => carrySeqProg) CarryK.kRev CarryK.kP (by decide) _root_.id cSl s1
    have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
        CarryK.kP = CarryK.kIn ∨ CarryK.kP = CarryK.kOut := .inl (by decide)
    have hws : storeWorkSpace CarryK.kIn CarryK.kOut s1 ≤ B := by rw [cWorkSpace]; simp; omega
    have hl : (s1.stk CarryK.kRev).length = (scNatEnc p₀).length := by simp [s1, mkCStk]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s1, mkCStk, Function.update]
  let s3 : Store (carryΓ Bool Bool) Carryσ :=
    ⟨(none, (listBitEnc scNatEnc gs).head?.isSome, false, false),
      mkCStk (listBitEnc scNatEnc gs) (scNatEnc p₀) [] [] []⟩
  have rP3 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
      (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) s2 1 0 B s3 :=
    RunsWithin.act_le _ s2 (by rw [cWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s2]; rw [cWorkSpace]; simp; omega)
  let s4 : Store (carryΓ Bool Bool) Carryσ := ⟨cInitσ, mkCStk [] (scNatEnc pFin) [] [] []⟩
  have rLoop := hmain gs p₀ rfl
  let s5 : Store (carryΓ Bool Bool) Carryσ := ⟨cInitσ, mkCStk [] [] (scNatEnc pFin).reverse [] []⟩
  have rE1 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
      (transferMapStackProg CarryK.kP CarryK.kRev _root_.id cSl) s4 (2 * (scNatEnc pFin).length + 2) 0 B s5 := by
    have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
      (body := fun _ => carrySeqProg) CarryK.kP CarryK.kRev (by decide) _root_.id cSl s4
    have hcond : (CarryK.kP ≠ CarryK.kIn ∧ CarryK.kP ≠ CarryK.kOut) ∨
        CarryK.kRev = CarryK.kIn ∨ CarryK.kRev = CarryK.kOut := .inl (by decide)
    have hws : storeWorkSpace CarryK.kIn CarryK.kOut s4 ≤ B := by rw [cWorkSpace]; simp; omega
    have hl : (s4.stk CarryK.kP).length = (scNatEnc pFin).length := rfl
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, mkCStk, Function.update]
  let s6 : Store (carryΓ Bool Bool) Carryσ := ⟨cInitσ, mkCStk [] [] [] [] (scNatEnc pFin)⟩
  have rE2 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => carrySeqProg)
      (transferMapStackProg CarryK.kRev CarryK.kOut _root_.id cSl) s5 (2 * (scNatEnc pFin).length + 2) 0 B s6 := by
    have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
      (body := fun _ => carrySeqProg) CarryK.kRev CarryK.kOut (by decide) _root_.id cSl s5
    have hws : storeWorkSpace CarryK.kIn CarryK.kOut s5 ≤ B := by rw [cWorkSpace]; simp; omega
    have hl : (s5.stk CarryK.kRev).length = (scNatEnc pFin).length := by simp [s5, mkCStk]
    simp only [or_true, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s5, mkCStk, Function.update]
  have hs6 : s6 = haltStore CarryK.kOut cInitσ ((scNatEnc (carryFold (p₀, gs))).map (Equiv.refl Bool)) := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [mkCStk, pFin]
  -- Bound `(scNatEnc pFin).length ≤ (scNatEnc p₀).length + ∑ (|gᵢ| + 1)`
  have hpFin_len_le : ∀ (l : List ℕ) (p : ℕ),
      (scNatEnc (l.foldl (· + ·) p)).length ≤
        (scNatEnc p).length + (l.map (fun g => (scNatEnc g).length + 1)).sum := by
    intro l
    induction l with
    | nil => intro p; simp
    | cons g rest ih =>
      intro p
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := ih (p + g)
      have hadd_len : (scNatEnc (p + g)).length ≤ max (scNatEnc p).length (scNatEnc g).length + 1 := by
        by_contra hlt
        push Not at hlt
        have hne : scNatEnc (p + g) ≠ [] := by intro h; rw [h] at hlt; simp at hlt
        have hge := ge_two_pow_of_isStripped (isStripped_natEnc (p + g)) hne
        rw [bitsVal_natEnc] at hge
        have hp_lt := bitsVal_lt_two_pow (scNatEnc p)
        have hg_lt := bitsVal_lt_two_pow (scNatEnc g)
        rw [bitsVal_natEnc] at hp_lt hg_lt
        set m := max (scNatEnc p).length (scNatEnc g).length
        have h1' : 2 ^ (scNatEnc p).length ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have h2' : 2 ^ (scNatEnc g).length ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        have h3' : 2 ^ (m + 1) ≤ 2 ^ ((scNatEnc (p + g)).length - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
      omega
  have hpFin_bd : (scNatEnc pFin).length ≤
      (scNatEnc p₀).length + (gs.map (fun g => (scNatEnc g).length + 1)).sum := hpFin_len_le gs p₀
  have hpot := carryPot_le 18 p₀
  rw [hs0, ← hs6]
  exact (rP1.seq (rP2.seq (rP3.seq (rLoop.seq (rE1.seq rE2))))).mono (by omega) (by simp) (by simp)

/-- **Amortized Carry-Counter Machine (`tmCarryCounterSeq`):**
Updates a stripped LSB-first binary counter `p₀` by adding a stream of gaps `gs`. -/
noncomputable def tmCarryCounterSeq :
    TM2Spec (pairBitEnc scNatEnc (listBitEnc scNatEnc)) scNatEnc carryFold :=
  TM2Spec.of_stackProg
    (K := CarryK) (Γ := carryΓ Bool Bool) (σ := Carryσ) (P := Unit)
    (pairBitEnc scNatEnc (listBitEnc scNatEnc)) scNatEnc carryFold
    .kIn .kOut cInitσ (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => carrySeqProg) ()
    (fun _ => carrySeqProg_noPush)
    (fun _ => carrySeqProg_noPop)
    (fun p => 26 * (scNatEnc p.1).length + 58 * (p.2.map (fun g => (scNatEnc g).length + 1)).sum + 16)
    0
    (fun p => 2 * (scNatEnc (carryFold p)).length)
    (fun p => carrySeqProg_runsWithin p.1 p.2)

/-- Amortized time bound of `tmCarryCounterSeq`: `O(|p₀| + ∑ (|gᵢ| + 1) + 1)` — NO `gs.length * |p₀|` factor! -/
theorem tmCarryCounterSeq_time_le (p₀ : ℕ) (gs : List ℕ) :
    tmCarryCounterSeq.timeOf (p₀, gs) ≤
      58 * ((scNatEnc p₀).length + (gs.map (fun g => (scNatEnc g).length + 1)).sum + 1) := by
  change 26 * (scNatEnc p₀).length + 58 * (gs.map (fun g => (scNatEnc g).length + 1)).sum + 16 + 2 ≤ _
  omega

/-! ## Section 4: Streaming Gap Decoder (`tmGapDecodeRev` & `tmGapDecode`, Section 6.3) -/

/-- Read one `encodeNatDelim n` (`(scNatEnc n).map some ++ [none]`) from `kIn : Option Bool`,
pushing `(scNatEnc n).reverse` onto `kRev`. -/
private def gPopDelimAct : Action (carryΓ (Option Bool) (Option Bool)) Carryσ :=
  .pop .kIn (fun _ o =>
      match o with
      | some (some b) => (some b, true, false, false)
      | _ => (none, false, false, false))
    (.branch (fun v => v.2.1)
      (.push .kRev (fun v => v.1.getD false) (.load (fun _ => (none, true, false, false)) .done))
      (.load (fun _ => cInitσ) .done))

private def gReadDelimProg : Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ :=
  .seq (.act (.load (fun _ => (none, true, false, false)) .done))
       (.loop (fun v => v.2.1) (.act gPopDelimAct))

/-- Emit `kP` (`scNatEnc p`) onto `kOut` as `(encodeNatDelim p).reverse` while preserving `kP`
via `kRev` (takes `4 * |p| + 5` steps and ZERO extra working space!). -/
private def gEmitPProg : Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ :=
  .seq (dupMapStackProg CarryK.kP CarryK.kRev CarryK.kOut _root_.id Option.some cSl)
    (.seq (.act (.push .kOut (fun _ => none) .done))
      (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl))

private def gapDecodeNonEmptyProg : Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ :=
  .seq gReadDelimProg
    (.seq (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl)
      (.seq gEmitPProg
        (.seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))
          (.seq (.loop (fun v => v.2.1)
            (.seq gReadDelimProg
              (.seq (transferMapStackProg CarryK.kRev CarryK.kG _root_.id cSl)
                (.seq cAddStepProg
                  (.seq gEmitPProg
                    (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)))))))
            (clearStackProg CarryK.kP cSl)))))

/-- Full `StackProg` for streaming `gapDecode` in reversed order directly onto `kOut` in
`O(max_i |pᵢ| + 1)` working space and `O(∑ (|pᵢ| + 1))` time! -/
private def gapDecodeRevProg : Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ :=
  .seq (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done))
    (.cond (fun v => v.2.1) gapDecodeNonEmptyProg (.act .done))

private lemma gapDecodeRevProg_noPush : gapDecodeRevProg.noPush .kIn :=
  ⟨trivial, ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
    ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
    ⟨⟨dupMapStackProg_noPush _ _ _ _ (by decide) (by decide) _ _ _,
      ⟨⟨by decide, trivial⟩, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
      ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
      ⟨cAddStepProg_noPush,
      ⟨⟨dupMapStackProg_noPush _ _ _ _ (by decide) (by decide) _ _ _,
        ⟨⟨by decide, trivial⟩, transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩,
       trivial⟩⟩⟩⟩,
     clearStackProg_noPush _ _ _⟩⟩⟩⟩⟩, trivial⟩⟩

private lemma gapDecodeRevProg_noPop : gapDecodeRevProg.noPop .kOut :=
  ⟨trivial, ⟨⟨⟨trivial, ⟨by decide, ⟨trivial, trivial⟩⟩⟩,
    ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
    ⟨⟨dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _,
      ⟨trivial, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩,
    ⟨trivial,
    ⟨⟨⟨trivial, ⟨by decide, ⟨trivial, trivial⟩⟩⟩,
      ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
      ⟨cAddStepProg_noPop,
      ⟨⟨dupMapStackProg_noPop _ _ _ _ (by decide) _ _ _,
        ⟨trivial, transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩,
       trivial⟩⟩⟩⟩,
     clearStackProg_noPop _ _ (by decide) _⟩⟩⟩⟩⟩, trivial⟩⟩

private lemma gReadDelim_spec (body : Unit → Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ)
    (v0 : Carryσ) (l : List Bool) (rest sOut : List (Option Bool)) (sP sG : List Bool) (B : ℕ)
    (hB : sP.length + l.length + sG.length ≤ B) :
    RunsWithin CarryK.kIn CarryK.kOut body gReadDelimProg
      ⟨v0, mkCStk (l.map Option.some ++ (none :: rest)) sP [] sG sOut⟩
      (2 * l.length + 4) 0 B
      ⟨cInitσ, mkCStk rest sP l.reverse sG sOut⟩ := by
  have hloop : ∀ (xs acc : List Bool),
      sP.length + (xs.length + acc.length) + sG.length ≤ B →
      RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act gPopDelimAct))
        ⟨(none, true, false, false), mkCStk (xs.map Option.some ++ (none :: rest)) sP acc sG sOut⟩
        (2 * xs.length + 3) 0 B
        ⟨cInitσ, mkCStk rest sP (xs.reverse ++ acc) sG sOut⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc hB'
      let stIn : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
        ⟨(none, true, false, false), mkCStk (none :: rest) sP acc sG sOut⟩
      let stOut : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
        ⟨cInitσ, mkCStk rest sP acc sG sOut⟩
      have hstep : gPopDelimAct.run stIn = stOut := by
        dsimp only [gPopDelimAct, Action.run, stIn]
        simp only [mkCStk, List.head?_cons, List.tail_cons]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkCStk, Function.update]
      have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act gPopDelimAct) stIn 1 0 B stOut := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp at hB'; omega)
          (by rw [hstep, cWorkSpace]; simp at hB'; omega)
      have r2 : RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act gPopDelimAct))
          stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [cWorkSpace]; simp at hB'; omega)
      simpa [stIn, stOut] using (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 r2).mono
        (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    | cons b bs ih =>
      intro acc hB'
      let stIn : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
        ⟨(none, true, false, false),
          mkCStk (some b :: (bs.map Option.some ++ (none :: rest))) sP acc sG sOut⟩
      let stNext : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
        ⟨(none, true, false, false),
          mkCStk (bs.map Option.some ++ (none :: rest)) sP (b :: acc) sG sOut⟩
      have hstep : gPopDelimAct.run stIn = stNext := by
        dsimp only [gPopDelimAct, Action.run, stIn]
        simp only [mkCStk, List.head?_cons, List.tail_cons, Option.getD_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [mkCStk, Function.update]
      have r1 : RunsWithin CarryK.kIn CarryK.kOut body (.act gPopDelimAct) stIn 1 0 B stNext := by
        rw [← hstep]
        exact RunsWithin.act_le _ stIn (by rw [cWorkSpace]; simp at hB' ⊢; omega)
          (by rw [hstep, cWorkSpace]; simp at hB' ⊢; omega)
      have rRest := ih (b :: acc) (by simp at hB' ⊢; omega)
      have happ : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [happ] at rRest
      simpa [List.map_cons, List.cons_append, stIn] using
        (RunsWithin.loop_true (f := fun v => v.2.1) rfl r1 rRest).mono
          (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s0 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
    ⟨v0, mkCStk (l.map Option.some ++ (none :: rest)) sP [] sG sOut⟩
  let s1 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
    ⟨(none, true, false, false), mkCStk (l.map Option.some ++ (none :: rest)) sP [] sG sOut⟩
  have r0 : RunsWithin CarryK.kIn CarryK.kOut body
      (.act (.load (fun _ => (none, true, false, false)) .done)) s0 1 0 B s1 :=
    RunsWithin.act_le _ s0 (by rw [cWorkSpace]; simp; omega)
      (by dsimp only [Action.run, s0]; rw [cWorkSpace]; simp; omega)
  have rL : RunsWithin CarryK.kIn CarryK.kOut body (.loop (fun v => v.2.1) (.act gPopDelimAct))
      s1 (2 * l.length + 3) 0 B ⟨cInitσ, mkCStk rest sP l.reverse sG sOut⟩ := by
    simpa [s1] using hloop l [] (by simp; omega)
  exact (r0.seq rL).mono (by omega) (by simp) (by simp)

private lemma gEmitP_spec (body : Unit → Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ)
    (sIn sOut : List (Option Bool)) (p : ℕ) (B : ℕ) (hB : 3 * (scNatEnc p).length ≤ B) :
    RunsWithin CarryK.kIn CarryK.kOut body gEmitPProg
      ⟨cInitσ, mkCStk sIn (scNatEnc p) [] [] sOut⟩
      (4 * (scNatEnc p).length + 5) 0 B
      ⟨cInitσ, mkCStk sIn (scNatEnc p) [] [] ((encodeNatDelim p).reverse ++ sOut)⟩ := by
  let s0 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
    ⟨cInitσ, mkCStk sIn (scNatEnc p) [] [] sOut⟩
  let s1 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
    ⟨cInitσ, mkCStk sIn [] (scNatEnc p).reverse [] (((scNatEnc p).map Option.some).reverse ++ sOut)⟩
  have r1 : RunsWithin CarryK.kIn CarryK.kOut body
      (dupMapStackProg CarryK.kP CarryK.kRev CarryK.kOut _root_.id Option.some cSl)
      s0 (2 * (scNatEnc p).length + 2) 0 B s1 := by
    have hr := dupMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut) (body := body)
      CarryK.kP CarryK.kRev CarryK.kOut (by decide) (by decide) (by decide)
      _root_.id Option.some cSl s0
    have hws : storeWorkSpace CarryK.kIn CarryK.kOut s0 + 2 * (s0.stk CarryK.kP).length ≤ B := by
      rw [cWorkSpace]; simp [s0, mkCStk]; omega
    have hl : (s0.stk CarryK.kP).length = (scNatEnc p).length := rfl
    rw [hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, mkCStk, Function.update]
  let s2 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
    ⟨cInitσ, mkCStk sIn [] (scNatEnc p).reverse [] ((encodeNatDelim p).reverse ++ sOut)⟩
  have r2 : RunsWithin CarryK.kIn CarryK.kOut body
      (.act (.push .kOut (fun _ => none) .done)) s1 1 0 B s2 := by
    have hrun : (Action.push CarryK.kOut (fun _ => none) .done).run s1 = s2 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [s1, mkCStk, Function.update, encodeNatDelim]
    rw [← hrun]
    exact RunsWithin.act_le _ s1 (by rw [cWorkSpace]; simp; omega)
      (by rw [hrun, cWorkSpace]; simp; omega)
  let s3 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
    ⟨cInitσ, mkCStk sIn (scNatEnc p) [] [] ((encodeNatDelim p).reverse ++ sOut)⟩
  have r3 : RunsWithin CarryK.kIn CarryK.kOut body
      (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl) s2 (2 * (scNatEnc p).length + 2) 0 B s3 := by
    have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut) (body := body)
      CarryK.kRev CarryK.kP (by decide) _root_.id cSl s2
    have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
        CarryK.kP = CarryK.kIn ∨ CarryK.kP = CarryK.kOut := .inl (by decide)
    have hws : storeWorkSpace CarryK.kIn CarryK.kOut s2 ≤ B := by rw [cWorkSpace]; simp; omega
    have hl : (s2.stk CarryK.kRev).length = (scNatEnc p).length := by simp [s2, mkCStk]
    simp only [hcond, ↓reduceIte, add_zero, hl] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, mkCStk, Function.update]
  exact (r1.seq (r2.seq r3)).mono (by omega) (by simp) (by simp)

/-- Maximum stripped bit-length of any element in a list `L : List ℕ`. -/
def maxListBitLen (L : List ℕ) : ℕ :=
  L.foldl (fun m x => max m (scNatEnc x).length) 0

private lemma maxListBitLen_ge (L : List ℕ) (x : ℕ) (hx : x ∈ L) :
    (scNatEnc x).length ≤ maxListBitLen L := by
  unfold maxListBitLen
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      acc ≤ l.foldl (fun m y => max m (scNatEnc y).length) acc ∧
      ∀ y ∈ l, (scNatEnc y).length ≤ l.foldl (fun m z => max m (scNatEnc z).length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (max acc (scNatEnc a).length) with ⟨hacc, hmem⟩
      refine ⟨le_trans (le_max_left _ _) hacc, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_trans (le_max_right _ _) hacc
      · exact hmem y hy'
  exact (hgen L 0).2 x hx

private lemma last_mem_gapDecodeAux (p : ℕ) (gs : List ℕ) :
    gs.foldl (· + ·) p ∈ p :: gapDecodeAux p gs := by
  induction gs generalizing p with
  | nil => simp [gapDecodeAux]
  | cons g rest ih =>
    simp only [List.foldl_cons, gapDecodeAux]
    exact List.mem_cons_of_mem p (ih (p + g))

private lemma gapDecodeAux_sum_ge_gaps (p : ℕ) (gs : List ℕ) :
    (gs.map (fun g => (scNatEnc g).length + 1)).sum ≤
      ((gapDecodeAux p gs).map (fun x => (scNatEnc x).length + 1)).sum := by
  induction gs generalizing p with
  | nil => simp [gapDecodeAux]
  | cons g rest ih =>
    simp only [gapDecodeAux, List.map_cons, List.sum_cons]
    have hg : (scNatEnc g).length ≤ (scNatEnc (p + g)).length := scNatEnc_length_mono (Nat.le_add_left g p)
    have hrest := ih (p + g)
    omega

/-- **Amortized Streaming `RunsWithin` for `gapDecodeRevProg`:**
Decodes `encodeNatList L` directly into `(encodeNatList (gapDecode L)).reverse` on `kOut` in:
- Time `≤ 60 * ((gapDecode L).map (fun p => (scNatEnc p).length + 1) |>.sum) + 20`,
- Depth `0`,
- Peak working space `≤ 3 * maxListBitLen (gapDecode L)` — **COMPLETELY INDEPENDENT OF `L.length`**! -/
theorem gapDecodeRevProg_runsWithin (L : List ℕ) :
    RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg) gapDecodeRevProg
      (initStore CarryK.kIn cInitσ ((encodeNatList L).map (Equiv.refl (Option Bool))))
      (66 * ((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum + 20)
      0
      (3 * maxListBitLen (gapDecode L))
      (haltStore CarryK.kOut cInitσ
        (((encodeNatList (gapDecode L)).reverse).map (Equiv.refl (Option Bool)))) := by
  set B : ℕ := 3 * maxListBitLen (gapDecode L)
  cases L with
  | nil =>
    let s0 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ := ⟨cInitσ, mkCStk [] [] [] [] []⟩
    have hs0 : initStore CarryK.kIn cInitσ ((encodeNatList []).map (Equiv.refl (Option Bool))) = s0 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [encodeNatList, mkCStk]
    have hs1 : s0 = haltStore CarryK.kOut cInitσ
        (((encodeNatList (gapDecode [])).reverse).map (Equiv.refl (Option Bool))) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [encodeNatList, gapDecode, mkCStk]
    have r0 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) s0 1 0 B s0 :=
      RunsWithin.act_le _ s0 (by rw [cWorkSpace]; simp) (by dsimp only [Action.run, s0]; rw [cWorkSpace]; simp)
    have r1 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (.cond (fun v => v.2.1) gapDecodeNonEmptyProg (.act .done)) s0 2 0 B s0 :=
      RunsWithin.cond_false (f := fun v => v.2.1) (p := gapDecodeNonEmptyProg) rfl
        (RunsWithin.act_le .done s0 (by rw [cWorkSpace]; simp)
          (by dsimp only [Action.run, s0]; rw [cWorkSpace]; simp))
    rw [hs0, ← hs1]
    exact (r0.seq r1).mono (by omega) (by simp) (by simp)
  | cons p₀ gs =>
    set pFin : ℕ := gs.foldl (· + ·) p₀
    have hpFin_le_M : (scNatEnc pFin).length ≤ maxListBitLen (gapDecode (p₀ :: gs)) :=
      maxListBitLen_ge (p₀ :: gapDecodeAux p₀ gs) pFin (last_mem_gapDecodeAux p₀ gs)
    let loopBody : Prog Unit (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      .seq gReadDelimProg
        (.seq (transferMapStackProg CarryK.kRev CarryK.kG _root_.id cSl)
          (.seq cAddStepProg
            (.seq gEmitPProg
              (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)))))
    have hmain : ∀ (gs' : List ℕ) (p : ℕ) (outAcc : List (Option Bool)),
        gs'.foldl (· + ·) p = pFin →
        RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
          (.loop (fun v => v.2.1) loopBody)
          ⟨(none, (encodeNatList gs').head?.isSome, false, false),
            mkCStk (encodeNatList gs') (scNatEnc p) [] [] outAcc⟩
          (carryPot 18 p +
            54 * (gs'.map (fun g => (scNatEnc g).length + 1)).sum +
            5 * ((gapDecodeAux p gs').map (fun x => (scNatEnc x).length + 1)).sum + 1)
          0 B
          ⟨cInitσ, mkCStk [] (scNatEnc pFin) [] []
            ((encodeNatList (gapDecodeAux p gs')).reverse ++ outAcc)⟩ := by
      intro gs'
      induction gs' with
      | nil =>
        intro p outAcc hp
        simp only [List.foldl_nil] at hp
        subst hp
        let stDone : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨cInitσ, mkCStk [] (scNatEnc pFin) [] [] outAcc⟩
        have hdone : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
            (.loop (fun v => v.2.1) loopBody) stDone (carryPot 18 pFin + 0 + 0 + 1) 0 B stDone :=
          (RunsWithin.loop_false (f := fun v => v.2.1) (p := loopBody) rfl).mono
            (by omega) le_rfl (by rw [cWorkSpace]; simp; omega)
        simpa [encodeNatList, gapDecodeAux, stDone, cInitσ] using hdone
      | cons g rest ih =>
        intro p outAcc hp
        have hp_rest : rest.foldl (· + ·) (p + g) = pFin := by simpa [List.foldl_cons] using hp
        have hpg_le : p + g ≤ pFin := by rw [← hp_rest]; exact le_foldl_add (p + g) rest
        have hpg_len : (scNatEnc (p + g)).length ≤ (scNatEnc pFin).length := scNatEnc_length_mono hpg_le
        have hp_len : (scNatEnc p).length ≤ (scNatEnc pFin).length :=
          scNatEnc_length_mono (le_trans (Nat.le_add_right p g) hpg_le)
        have hg_len : (scNatEnc g).length ≤ (scNatEnc pFin).length :=
          scNatEnc_length_mono (le_trans (Nat.le_add_left g p) hpg_le)
        have hhead : (encodeNatList (g :: rest)).head?.isSome = true := by
          simp only [encodeNatList, List.flatMap_cons, encodeNatDelim]
          cases scNatEnc g <;> simp
        have hsplit_in : encodeNatList (g :: rest) =
            (scNatEnc g).map Option.some ++ (none :: encodeNatList rest) := by
          simp [encodeNatList, encodeNatDelim, List.append_assoc]
        let st0 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨(none, true, false, false),
            mkCStk ((scNatEnc g).map Option.some ++ (none :: encodeNatList rest))
              (scNatEnc p) [] [] outAcc⟩
        let st1 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨cInitσ, mkCStk (encodeNatList rest) (scNatEnc p) (scNatEnc g).reverse [] outAcc⟩
        have r1 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
            gReadDelimProg st0 (2 * (scNatEnc g).length + 4) 0 B st1 :=
          gReadDelim_spec (fun _ => gapDecodeRevProg) (none, true, false, false)
            (scNatEnc g) (encodeNatList rest) outAcc (scNatEnc p) [] B (by simp; omega)
        let st2 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨cInitσ, mkCStk (encodeNatList rest) (scNatEnc p) [] (scNatEnc g) outAcc⟩
        have r2 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
            (transferMapStackProg CarryK.kRev CarryK.kG _root_.id cSl) st1
            (2 * (scNatEnc g).length + 2) 0 B st2 := by
          have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
            (body := fun _ => gapDecodeRevProg) CarryK.kRev CarryK.kG (by decide) _root_.id cSl st1
          have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
              CarryK.kG = CarryK.kIn ∨ CarryK.kG = CarryK.kOut := .inl (by decide)
          have hws : storeWorkSpace CarryK.kIn CarryK.kOut st1 ≤ B := by
            rw [cWorkSpace]; simp; omega
          have hl : (st1.stk CarryK.kRev).length = (scNatEnc g).length := by simp [st1, mkCStk]
          simp only [hcond, ↓reduceIte, add_zero, hl] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st1, mkCStk, Function.update]
        rcases cAddStep_amortized (fun _ => gapDecodeRevProg) (encodeNatList rest) outAcc p g B
            (by omega) with ⟨stepT, ham, r3⟩
        let st3 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨cInitσ, mkCStk (encodeNatList rest) (scNatEnc (p + g)) [] [] outAcc⟩
        let st4 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨cInitσ, mkCStk (encodeNatList rest) (scNatEnc (p + g)) [] []
            ((encodeNatDelim (p + g)).reverse ++ outAcc)⟩
        have r4 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
            gEmitPProg st3 (4 * (scNatEnc (p + g)).length + 5) 0 B st4 :=
          gEmitP_spec (fun _ => gapDecodeRevProg) (encodeNatList rest) outAcc (p + g) B (by omega)
        let st5 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
          ⟨(none, (encodeNatList rest).head?.isSome, false, false),
            mkCStk (encodeNatList rest) (scNatEnc (p + g)) [] []
              ((encodeNatDelim (p + g)).reverse ++ outAcc)⟩
        have r5 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
            (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) st4 1 0 B st5 :=
          RunsWithin.act_le _ st4 r4.end_le_space
            (by change storeWorkSpace CarryK.kIn CarryK.kOut st4 ≤ B; exact r4.end_le_space)
        have rRest := ih (p + g) ((encodeNatDelim (p + g)).reverse ++ outAcc) hp_rest
        have rBody := r1.seq (r2.seq (r3.seq (r4.seq r5)))
        have rAll := RunsWithin.loop_true (f := fun v => v.2.1) rfl rBody rRest
        have hout_eq :
            (encodeNatList (gapDecodeAux (p + g) rest)).reverse ++
              ((encodeNatDelim (p + g)).reverse ++ outAcc) =
            (encodeNatList (gapDecodeAux p (g :: rest))).reverse ++ outAcc := by
          simp [gapDecodeAux, encodeNatList, List.append_assoc]
        rw [hout_eq] at rAll
        have htime :
            (2 * (scNatEnc g).length + 4) +
              ((2 * (scNatEnc g).length + 2) + (stepT + ((4 * (scNatEnc (p + g)).length + 5) + 1))) +
              (carryPot 18 (p + g) +
                54 * (rest.map (fun x => (scNatEnc x).length + 1)).sum +
                5 * ((gapDecodeAux (p + g) rest).map (fun x => (scNatEnc x).length + 1)).sum + 1) + 1 ≤
            carryPot 18 p +
              54 * ((g :: rest).map (fun x => (scNatEnc x).length + 1)).sum +
              5 * ((gapDecodeAux p (g :: rest)).map (fun x => (scNatEnc x).length + 1)).sum + 1 := by
          simp only [gapDecodeAux, List.map_cons, List.sum_cons]
          omega
        simpa [hsplit_in, hhead, st0] using rAll.mono htime (by simp) (by simp)
    -- Assemble prologue + main loop + epilogue for `p₀ :: gs`
    have hp0_len : (scNatEnc p₀).length ≤ (scNatEnc pFin).length :=
      scNatEnc_length_mono (le_foldl_add p₀ gs)
    have hhead0 : (encodeNatList (p₀ :: gs)).head?.isSome = true := by
      simp only [encodeNatList, List.flatMap_cons, encodeNatDelim]
      cases scNatEnc p₀ <;> simp
    have hsplit0 : encodeNatList (p₀ :: gs) =
        (scNatEnc p₀).map Option.some ++ (none :: encodeNatList gs) := by
      simp [encodeNatList, encodeNatDelim, List.append_assoc]
    let s0 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨cInitσ, mkCStk (encodeNatList (p₀ :: gs)) [] [] [] []⟩
    have hs0 : initStore CarryK.kIn cInitσ
        ((encodeNatList (p₀ :: gs)).map (Equiv.refl (Option Bool))) = s0 := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk]
    let s1 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨(none, true, false, false),
        mkCStk ((scNatEnc p₀).map Option.some ++ (none :: encodeNatList gs)) [] [] [] []⟩
    have rP0 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) s0 1 0 B s1 := by
      have hrun : (Action.peek CarryK.kIn (fun _ o => (none, o.isSome, false, false)) .done).run s0 = s1 := by
        refine (Store.mk.injEq ..).mpr ⟨by simp [s0, mkCStk, hhead0], ?_⟩
        funext k; cases k <;> simp [s0, mkCStk, hsplit0]
      rw [← hrun]
      exact RunsWithin.act_le _ s0 (by rw [cWorkSpace]; simp) (by rw [hrun, cWorkSpace]; simp)
    let s2 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨cInitσ, mkCStk (encodeNatList gs) [] (scNatEnc p₀).reverse [] []⟩
    have rP1 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        gReadDelimProg s1 (2 * (scNatEnc p₀).length + 4) 0 B s2 :=
      gReadDelim_spec (fun _ => gapDecodeRevProg) (none, true, false, false)
        (scNatEnc p₀) (encodeNatList gs) [] [] [] B (by simp; omega)
    let s3 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨cInitσ, mkCStk (encodeNatList gs) (scNatEnc p₀) [] [] []⟩
    have rP2 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (transferMapStackProg CarryK.kRev CarryK.kP _root_.id cSl) s2 (2 * (scNatEnc p₀).length + 2) 0 B s3 := by
      have hr := transferMapStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
        (body := fun _ => gapDecodeRevProg) CarryK.kRev CarryK.kP (by decide) _root_.id cSl s2
      have hcond : (CarryK.kRev ≠ CarryK.kIn ∧ CarryK.kRev ≠ CarryK.kOut) ∨
          CarryK.kP = CarryK.kIn ∨ CarryK.kP = CarryK.kOut := .inl (by decide)
      have hws : storeWorkSpace CarryK.kIn CarryK.kOut s2 ≤ B := by rw [cWorkSpace]; simp; omega
      have hl : (s2.stk CarryK.kRev).length = (scNatEnc p₀).length := by simp [s2, mkCStk]
      simp only [hcond, ↓reduceIte, add_zero, hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, mkCStk, Function.update]
    let s4 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨cInitσ, mkCStk (encodeNatList gs) (scNatEnc p₀) [] [] (encodeNatDelim p₀).reverse⟩
    have rP3 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        gEmitPProg s3 (4 * (scNatEnc p₀).length + 5) 0 B s4 := by
      simpa [s4] using gEmitP_spec (fun _ => gapDecodeRevProg) (encodeNatList gs) [] p₀ B (by omega)
    let s5 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨(none, (encodeNatList gs).head?.isSome, false, false),
        mkCStk (encodeNatList gs) (scNatEnc p₀) [] [] (encodeNatDelim p₀).reverse⟩
    have rP4 : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (.act (.peek .kIn (fun _ o => (none, o.isSome, false, false)) .done)) s4 1 0 B s5 :=
      RunsWithin.act_le _ s4 (by rw [cWorkSpace]; simp; omega)
        (by dsimp only [Action.run, s4]; rw [cWorkSpace]; simp; omega)
    let s6 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨cInitσ, mkCStk [] (scNatEnc pFin) [] [] (encodeNatList (gapDecode (p₀ :: gs))).reverse⟩
    have rLoop : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (.loop (fun v => v.2.1) loopBody) s5
        (carryPot 18 p₀ + 54 * (gs.map (fun g => (scNatEnc g).length + 1)).sum +
          5 * ((gapDecodeAux p₀ gs).map (fun x => (scNatEnc x).length + 1)).sum + 1)
        0 B s6 := by
      have hr := hmain gs p₀ (encodeNatDelim p₀).reverse rfl
      have hout : (encodeNatList (gapDecodeAux p₀ gs)).reverse ++ (encodeNatDelim p₀).reverse =
          (encodeNatList (gapDecode (p₀ :: gs))).reverse := by
        simp [gapDecode, encodeNatList]
      simpa [s5, s6, hout] using hr
    let s7 : Store (carryΓ (Option Bool) (Option Bool)) Carryσ :=
      ⟨cInitσ, mkCStk [] [] [] [] (encodeNatList (gapDecode (p₀ :: gs))).reverse⟩
    have rE : RunsWithin CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg)
        (clearStackProg CarryK.kP cSl) s6 (2 * (scNatEnc pFin).length + 2) 0 B s7 := by
      have hr := clearStackProg_spec (k₀ := CarryK.kIn) (k₁ := CarryK.kOut)
        (body := fun _ => gapDecodeRevProg) CarryK.kP cSl s6
      have hws : storeWorkSpace CarryK.kIn CarryK.kOut s6 ≤ B := by rw [cWorkSpace]; simp; omega
      have hl : (s6.stk CarryK.kP).length = (scNatEnc pFin).length := rfl
      rw [hl] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s6, mkCStk, Function.update]
    have hs7 : s7 = haltStore CarryK.kOut cInitσ
        (((encodeNatList (gapDecode (p₀ :: gs))).reverse).map (Equiv.refl (Option Bool))) := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [mkCStk]
    have rBody := rP1.seq (rP2.seq (rP3.seq (rP4.seq (rLoop.seq rE))))
    have rCond := RunsWithin.cond_true (f := fun v => v.2.1) (q := .act .done) rfl rBody
    have hpot := carryPot_le 18 p₀
    have hgaps := gapDecodeAux_sum_ge_gaps p₀ gs
    have hpFin_sum : (scNatEnc pFin).length ≤
        ((gapDecode (p₀ :: gs)).map (fun x => (scNatEnc x).length + 1)).sum := by
      have hmem : pFin ∈ gapDecode (p₀ :: gs) := last_mem_gapDecodeAux p₀ gs
      have hle : ∀ (l : List ℕ) (x : ℕ), x ∈ l →
          (scNatEnc x).length ≤ (l.map (fun y => (scNatEnc y).length + 1)).sum := by
        intro l x hx
        induction l with
        | nil => simp at hx
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := ih hx'; omega
      exact hle _ _ hmem
    rw [hs0, ← hs7]
    refine (rP0.seq rCond).mono ?_ (by simp) (by simp)
    simp only [gapDecode, List.map_cons, List.sum_cons] at hpFin_sum ⊢
    omega

/-- **Streaming Reversed Gap Decoder (`tmGapDecodeRev`):**
Streams `(encodeNatList (gapDecode L)).reverse` directly onto `kOut` in amortized
`O(∑ (|pᵢ| + 1))` time and `O(max_i |pᵢ| + 1)` working space! -/
noncomputable def tmGapDecodeRev :
    TM2Spec encodeNatList (fun L => (encodeNatList L).reverse) gapDecode :=
  TM2Spec.of_stackProg
    (K := CarryK) (Γ := carryΓ (Option Bool) (Option Bool)) (σ := Carryσ) (P := Unit)
    encodeNatList (fun L => (encodeNatList L).reverse) gapDecode
    .kIn .kOut cInitσ (Equiv.refl (Option Bool)) (Equiv.refl (Option Bool))
    (fun _ => gapDecodeRevProg) ()
    (fun _ => gapDecodeRevProg_noPush)
    (fun _ => gapDecodeRevProg_noPop)
    (fun L => 66 * ((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum + 20)
    0
    (fun L => 3 * maxListBitLen (gapDecode L))
    (fun L => gapDecodeRevProg_runsWithin L)

/-- Direct `FinTM2` time & working-space certificate for `tmGapDecodeRev`:
working space is `≤ 3 * maxListBitLen (gapDecode L) + 1` (COMPLETELY INDEPENDENT of `L.length`!) -/
noncomputable def tmGapDecodeRev_outputsInTimeSpace (L : List ℕ) :
    TM2OutputsInTimeSpace tmGapDecodeRev.tm
      (encodeNatList L) (some (encodeNatList (gapDecode L)).reverse)
      (66 * ((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum + 22)
      (3 * maxListBitLen (gapDecode L) + 1) := by
  have h := @RunsWithin.toTM2OutputsInTimeSpace CarryK (carryΓ (Option Bool) (Option Bool)) Carryσ Unit
    _ _ CarryK.kIn CarryK.kOut (fun _ => gapDecodeRevProg) _ _
    (Fintype.ofEquiv (Option Bool) (Equiv.refl (Option Bool))) cInitσ () _ _ _ _ _
    (gapDecodeRevProg_runsWithin L)
  simpa only [tmGapDecodeRev, TM2Spec.of_stackProg, Equiv.coe_refl, List.map_id] using
    h.mono (by omega) (by omega)

/-! ### Forward-Order Gap Decoder (`tmGapDecode : TM2Spec encodeNatList encodeNatList gapDecode`) -/

private inductive RevK | kIn | kOut deriving DecidableEq

private instance : Fintype RevK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

/-- Linear-time zero-workspace stack reverser `TM2Spec (fun L => (encodeNatList L).reverse) encodeNatList id`. -/
private noncomputable def tmRevNatList :
    TM2Spec (fun L => (encodeNatList L).reverse) encodeNatList _root_.id := by
  let sl : Slot (Option (Option Bool)) (Option Bool) :=
    ⟨fun x => x, fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl⟩
  let prog : Prog Unit (fun _ : RevK => Option Bool) (Option (Option Bool)) :=
    transferMapStackProg RevK.kIn RevK.kOut _root_.id sl
  refine TM2Spec.of_stackProg
    (K := RevK) (Γ := fun _ => Option Bool) (σ := Option (Option Bool)) (P := Unit)
    (fun L => (encodeNatList L).reverse) encodeNatList _root_.id
    .kIn .kOut none (Equiv.refl (Option Bool)) (Equiv.refl (Option Bool))
    (fun _ => prog) ()
    (fun _ => transferMapStackProg_noPush _ _ _ (by decide) _ _)
    (fun _ => transferMapStackProg_noPop _ _ _ (by decide) _ _)
    (fun L => 2 * (encodeNatList L).length + 2) 0 (fun _ => 0) (fun L => ?_)
  let s0 : Store (fun _ : RevK => Option Bool) (Option (Option Bool)) :=
    initStore RevK.kIn none (((encodeNatList L).reverse).map (Equiv.refl (Option Bool)))
  have hws0 : storeWorkSpace RevK.kIn RevK.kOut s0 = 0 := by
    unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : RevK => k ≠ RevK.kIn ∧ k ≠ RevK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_empty]
  have hr := transferMapStackProg_spec (k₀ := RevK.kIn) (k₁ := RevK.kOut) (body := fun _ => prog)
    RevK.kIn RevK.kOut (by decide) _root_.id sl s0
  have hl : (s0.stk RevK.kIn).length = (encodeNatList L).length := by simp [s0, initStore]
  simp only [or_true, ↓reduceIte, add_zero, hws0, hl] at hr
  refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
  funext k; cases k <;> simp [s0, initStore, Function.update]

/-- **Forward-Order Gap Decoder (`tmGapDecode`):**
Decodes `encodeNatList L` into `encodeNatList (gapDecode L)` on `Turing.FinTM2` in total time
`O(∑ (|pᵢ| + 1))`! -/
noncomputable def tmGapDecode : TM2Spec encodeNatList encodeNatList gapDecode :=
  TM2Spec.comp (f := gapDecode) (g := _root_.id) tmGapDecodeRev tmRevNatList

/-- Total time bound of `tmGapDecode`: `O(∑ (|pᵢ| + 1) + 1)`. -/
theorem tmGapDecode_time_le (L : List ℕ) :
    tmGapDecode.timeOf L ≤
      160 * (((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum + 1) := by
  have hlen_in : (encodeNatList L).length ≤
      ((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum := by
    rw [encodeNatList_length]
    cases L with
    | nil => simp [gapDecode]
    | cons p₀ gs =>
      simp only [gapDecode, List.map_cons, List.sum_cons]
      have h := gapDecodeAux_sum_ge_gaps p₀ gs
      change (scNatEnc p₀).length + 1 + (gs.map (fun g => (scNatEnc g).length + 1)).sum ≤ _
      omega
  have hlen_out : (encodeNatList (gapDecode L)).length =
      ((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum := encodeNatList_length (gapDecode L)
  change 2 * (66 * ((gapDecode L).map (fun p => (scNatEnc p).length + 1)).sum + 20 + 2) +
      2 * (2 * (encodeNatList (gapDecode L)).length + 2 + 2) +
      4 * (encodeNatList L).length +
      4 * (encodeNatList (gapDecode L)).reverse.length +
      4 * (encodeNatList (gapDecode L)).length + 16 + 2 ≤ _
  rw [List.length_reverse, hlen_out]
  omega

end PrimeFinTM2.TM2.TapeSubroutines
