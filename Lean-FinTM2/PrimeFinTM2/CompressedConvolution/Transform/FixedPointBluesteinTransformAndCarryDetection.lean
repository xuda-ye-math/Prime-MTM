import PrimeFinTM2.CompressedConvolution.Transform.BluesteinTransformMathematics
import PrimeMTM.CarryDetection
import PrimeMTM.BlockConvolution
import PrimeFinTM2.TapeSubroutines.BinaryArithmetic

/-!
# Fixed-Point Complex Bluestein DFT/IDFT, Kronecker Integer PolyMul & Carry Detection

Formalizes the four verified `FinTM2` building blocks powering Section 4 (Lemmas 6, 7, 8):
1. **Exact Kronecker Packing / Unpacking & Fast Integer Polynomial Multiplication**
   (`tmKronPack`, `tmKronUnpack`, `tmPolyMulInt`, `tmPolyMulIntSigned`):
   linear-scan `StackProg` packer/unpacker with exact convolution recovery and
   `O(M.time (C * len * B3) + len * B3)` time.
2. **Half-Angle Root-of-Unity Generator** (`tmHalfAngleOmega`, `halfAngleFixed_error_le`):
   computes `halfAngleFixed (2^B) s` in `O((s + 1) * (B + 1)^2)` time and `O(B + |s| + 1)` space
   with uniform `≤ 4 / 2^B` cosine error and `≤ 45 / 2^B` sine error.
3. **Fixed-Point Complex Bluestein DFT & IDFT** (`tmChirpScale`, `tmBluesteinDFT`, `tmBluesteinIDFT`,
   `fixedPoint_bluestein_conv_round_exact`):
   streaming chirp scaling + Kronecker complex polynomial multiplication with exact
   nearest-integer linear convolution recovery when `2^B ≥ 2^20 * J^4 * (A + 1)^2`.
4. **Exact Base-`2^{R_4}` Companion-Sum Carry Detector** (`tmCarryDetect`, `tmCarryDetect_spec`):
   single-pass amortized carry-stop ripple-sum machine in `O(L * (R4 + 1) + |I| + |E| + 1)` time
   and `O(L + R4 + |E| + 1)` working space, directly invoking `PrimeMTM.exact_base_carry_detection`.
-/

open Turing Computability StateTransition PrimeFinTM2.Model PrimeFinTM2.TM2
open PrimeFinTM2.TM2.StackProg PrimeFinTM2.TM2.TapeSubroutines
open Finset BigOperators Complex Real

namespace PrimeFinTM2.TM2.CompressedConvolution

/-! ## Section 1: Encodings, Kronecker Packing, and Integer Polynomial Multiplication (Pure Math) -/

/-- Prefix-free signed integer encoding: sign bit `decide (z < 0)` followed by `natEnc z.natAbs`. -/
def intBitEnc (z : ℤ) : List Bool :=
  decide (z < 0) :: natEnc z.natAbs

lemma intBitEnc_length (z : ℤ) : (intBitEnc z).length = (natEnc z.natAbs).length + 1 := rfl

lemma intBitEnc_zero : intBitEnc 0 = [false] := rfl

/-- Fixed-point complex number `ℤ × ℤ` (representing `(re / 2^B) + i * (im / 2^B)`). -/
abbrev FxComplex := ℤ × ℤ

/-- Bit encoding for fixed-point complex numbers. -/
abbrev fxComplexEnc : FxComplex → List Bool := pairBitEnc intBitEnc intBitEnc

lemma fxComplexEnc_length (z : FxComplex) :
    (fxComplexEnc z).length =
      2 * (natEnc z.1.natAbs).length + (natEnc z.2.natAbs).length + 5 := by
  simp only [fxComplexEnc, pairBitEnc_length, intBitEnc_length]; omega

/-- Sign-preserving truncating division by `2^B`: `intDivPow2 B z = ± (|z| / 2^B)`. -/
def intDivPow2 (B : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then -((z.natAbs / 2 ^ B : ℕ) : ℤ) else ((z.natAbs / 2 ^ B : ℕ) : ℤ)

/-- Complex interpretation of `z : FxComplex` at fixed-point scale `2^B`. -/
noncomputable def toComplex (B : ℕ) (z : FxComplex) : ℂ :=
  Complex.ofReal ((z.1 : ℝ) / (2 : ℝ) ^ B) + Complex.ofReal ((z.2 : ℝ) / (2 : ℝ) ^ B) * Complex.I

/-- Fixed-point complex conjugate `(re, im) ↦ (re, -im)`. -/
def fxConj (z : FxComplex) : FxComplex := (z.1, -z.2)

/-- Fixed-point complex multiplication at scale `2^B`. -/
def fxMul (B : ℕ) (z w : FxComplex) : FxComplex :=
  (intDivPow2 B (z.1 * w.1 - z.2 * w.2), intDivPow2 B (z.1 * w.2 + z.2 * w.1))

/-- Exact discrete convolution coefficient `(a * b)[k]` for `a b : List ℕ`. -/
def polyMulNatCoeff (a b : List ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
    if i + j = k then a.getD i 0 * b.getD j 0 else 0

/-- Exact discrete convolution `a * b : List ℕ` of length `a.length + b.length`. -/
def polyMulNat (a b : List ℕ) : List ℕ :=
  (List.range (a.length + b.length)).map (polyMulNatCoeff a b)

lemma polyMulNat_length (a b : List ℕ) : (polyMulNat a b).length = a.length + b.length := by
  simp [polyMulNat]

lemma polyMulNat_getElem? (a b : List ℕ) {k : ℕ} (hk : k < a.length + b.length) :
    (polyMulNat a b)[k]? = some (polyMulNatCoeff a b k) := by
  simp [polyMulNat, hk]

/-- Exact discrete convolution coefficient `(a * b)[k]` for signed integer lists `a b : List ℤ`. -/
def polyMulIntCoeff (a b : List ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
    if i + j = k then a.getD i 0 * b.getD j 0 else 0

/-- Exact discrete convolution `a * b : List ℤ` of length `a.length + b.length`. -/
def polyMulInt (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map (polyMulIntCoeff a b)

lemma polyMulInt_length (a b : List ℤ) : (polyMulInt a b).length = a.length + b.length := by
  simp [polyMulInt]

/-- Exact discrete convolution coefficient for complex integer lists `a b : List FxComplex`. -/
def polyMulFxCoeff (a b : List FxComplex) (k : ℕ) : FxComplex :=
  (polyMulIntCoeff (a.map Prod.fst) (b.map Prod.fst) k -
     polyMulIntCoeff (a.map Prod.snd) (b.map Prod.snd) k,
   polyMulIntCoeff (a.map Prod.fst) (b.map Prod.snd) k +
     polyMulIntCoeff (a.map Prod.snd) (b.map Prod.fst) k)

/-- Fixed-width `B3`-bit Kronecker packing `coeffs ↦ ∑_i (coeffs[i] % 2^B3) * 2^(i * B3)`. -/
def kronPack (B3 : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c % 2 ^ B3 + 2 ^ B3 * kronPack B3 cs

/-- Fixed-width `B3`-bit Kronecker unpacking `N ↦ [ (N / 2^(i * B3)) % 2^B3 | i < len ]`. -/
def kronUnpack (B3 : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, N => (N % 2 ^ B3) :: kronUnpack B3 k (N / 2 ^ B3)

lemma kronUnpack_length (B3 len N : ℕ) : (kronUnpack B3 len N).length = len := by
  induction len generalizing N with
  | zero => rfl
  | succ k ih => simp [kronUnpack, ih]

/-- Pad or truncate an LSB-first bit list to exact width `B3`. -/
def padTruncBits (B3 : ℕ) (bs : List Bool) : List Bool :=
  bs.take B3 ++ List.replicate (B3 - bs.length) false

lemma padTruncBits_length (B3 : ℕ) (bs : List Bool) : (padTruncBits B3 bs).length = B3 := by
  simp only [padTruncBits, List.length_append, List.length_take, List.length_replicate]
  omega

lemma bitsToNat_replicate_false (k : ℕ) : bitsToNat (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

lemma bitsToNat_take (k : ℕ) (bs : List Bool) : bitsToNat (bs.take k) = bitsToNat bs % 2 ^ k := by
  induction k generalizing bs with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.take_succ_cons, bitsToNat_cons, ih, pow_succ']
      have hdm := Nat.div_add_mod (bitsToNat bs) (2 ^ k)
      have hml := Nat.mod_lt (bitsToNat bs) (by positivity : 0 < 2 ^ k)
      set q := bitsToNat bs / 2 ^ k
      set r := bitsToNat bs % 2 ^ k
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have heq : 2 * bitsToNat bs = 2 * r + q * (2 * 2 ^ k) := by
          calc 2 * bitsToNat bs = 2 * (2 ^ k * q + r) := by rw [hdm]
            _ = 2 * r + q * (2 * 2 ^ k) := by ring
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      | true =>
        simp only [↓reduceIte]
        have heq : 1 + 2 * bitsToNat bs = (1 + 2 * r) + q * (2 * 2 ^ k) := by
          calc 1 + 2 * bitsToNat bs = 1 + 2 * (2 ^ k * q + r) := by rw [hdm]
            _ = (1 + 2 * r) + q * (2 * 2 ^ k) := by ring
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

lemma bitsToNat_drop (k : ℕ) (bs : List Bool) : bitsToNat (bs.drop k) = bitsToNat bs / 2 ^ k := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.drop_succ_cons, bitsToNat_cons, ih, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      cases b with
      | false => simp
      | true => simp; omega

lemma bitsToNat_padTruncBits (B3 : ℕ) (bs : List Bool) :
    bitsToNat (padTruncBits B3 bs) = bitsToNat bs % 2 ^ B3 := by
  rw [padTruncBits, bitsToNat_append, bitsToNat_replicate_false, mul_zero, add_zero, bitsToNat_take]

private lemma list_drop_tail {α : Type*} (k : ℕ) (l : List α) :
    l.tail.drop k = l.drop (k + 1) := by
  cases l <;> simp

lemma natEnc_div_two_pow (B n : ℕ) : natEnc (n / 2 ^ B) = (natEnc n).drop B := by
  induction B generalizing n with
  | zero => simp
  | succ B ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih, natEnc_div_two, list_drop_tail]

lemma natEnc_mul_two_pow {B n : ℕ} (hn : n ≠ 0) :
    natEnc (n * 2 ^ B) = List.replicate B false ++ natEnc n := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hmul : n * 2 ^ (B + 1) = 2 * (n * 2 ^ B) := by rw [pow_succ]; ring
    have hne : n * 2 ^ B ≠ 0 := Nat.mul_ne_zero hn (by positivity)
    rw [hmul, natEnc_two_mul hne, ih, List.replicate_succ, List.cons_append]

/-- Bit-stream concatenation corresponding to `kronPack B3`. -/
def kronPackBits (B3 : ℕ) : List ℕ → List Bool
  | [] => []
  | c :: cs => padTruncBits B3 (natEnc c) ++ kronPackBits B3 cs

lemma kronPackBits_length (B3 : ℕ) (cs : List ℕ) :
    (kronPackBits B3 cs).length = cs.length * B3 := by
  induction cs with
  | nil => simp [kronPackBits]
  | cons c cs ih =>
    simp only [kronPackBits, List.length_append, padTruncBits_length, ih, List.length_cons]
    ring

lemma bitsToNat_kronPackBits (B3 : ℕ) (cs : List ℕ) :
    bitsToNat (kronPackBits B3 cs) = kronPack B3 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [kronPackBits, kronPack, bitsToNat_append, padTruncBits_length,
      bitsToNat_padTruncBits, bitsToNat_natEnc, ih]

lemma natEnc_kronPack (B3 : ℕ) (cs : List ℕ) :
    natEnc (kronPack B3 cs) = stripTrailingFalse (kronPackBits B3 cs) := by
  rw [← bitsToNat_kronPackBits, natEnc_bitsToNat]

lemma kronPack_lt_two_pow (B3 : ℕ) (cs : List ℕ) :
    kronPack B3 cs < 2 ^ (cs.length * B3) := by
  rw [← bitsToNat_kronPackBits, ← kronPackBits_length B3 cs]
  exact bitsToNat_lt_two_pow _

lemma kronPack_length_le (B3 : ℕ) (cs : List ℕ) :
    (natEnc (kronPack B3 cs)).length ≤ cs.length * B3 := by
  rw [natEnc_kronPack]
  exact le_trans (stripTrailingFalse_length_le _) (le_of_eq (kronPackBits_length B3 cs))

lemma kronPack_eq_sum {B3 : ℕ} {cs : List ℕ} (hbound : ∀ c ∈ cs, c < 2 ^ B3) :
    kronPack B3 cs = ∑ i ∈ Finset.range cs.length, cs.getD i 0 * (2 ^ B3) ^ i := by
  induction cs with
  | nil => simp [kronPack]
  | cons c cs ih =>
    simp only [kronPack, List.length_cons, Finset.sum_range_succ']
    have hc : c < 2 ^ B3 := hbound c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x < 2 ^ B3 := fun x hx => hbound x (List.mem_cons_of_mem c hx)
    rw [Nat.mod_eq_of_lt hc, ih hcs, Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

lemma kronUnpack_getD (B3 len N i : ℕ) (hi : i < len) :
    (kronUnpack B3 len N).getD i 0 = (N / (2 ^ B3) ^ i) % 2 ^ B3 := by
  induction len generalizing N i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [kronUnpack]
    | succ i =>
      simp only [kronUnpack, List.getD_cons_succ, ih (N / 2 ^ B3) i (by omega),
        Nat.div_div_eq_div_mul, pow_succ']

/-- Polynomial corresponding to a coefficient list `cs : List ℕ`. -/
noncomputable def listToPolyNat (cs : List ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range cs.length, Polynomial.C (cs.getD i 0) * Polynomial.X ^ i

lemma listToPolyNat_coeff (cs : List ℕ) (k : ℕ) :
    (listToPolyNat cs).coeff k = if k < cs.length then cs.getD k 0 else 0 := by
  unfold listToPolyNat
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < cs.length
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < cs.length := Finset.mem_range.mp hi
    have hne : k ≠ i := fun h => hk (h ▸ hi')
    simp [hne]

lemma listToPolyNat_eval (B3 : ℕ) {cs : List ℕ} (hbound : ∀ c ∈ cs, c < 2 ^ B3) :
    Polynomial.eval (2 ^ B3) (listToPolyNat cs) = kronPack B3 cs := by
  rw [kronPack_eq_sum hbound, listToPolyNat, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma listToPolyNat_mul_coeff (a b : List ℕ) (k : ℕ) :
    (listToPolyNat a * listToPolyNat b).coeff k = polyMulNatCoeff a b k := by
  unfold polyMulNatCoeff
  have hL : listToPolyNat a * listToPolyNat b =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        Polynomial.C (a.getD i 0 * b.getD j 0) * Polynomial.X ^ (i + j) := by
    unfold listToPolyNat
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring
  rw [hL, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i + j = k
  · simp [h]
  · have h' : k ≠ i + j := Ne.symm h
    simp [h, h']

lemma kronUnpack_kronPack_eq {B3 : ℕ} {cs : List ℕ} (hbound : ∀ c ∈ cs, c < 2 ^ B3) :
    kronUnpack B3 cs.length (kronPack B3 cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c < 2 ^ B3 := hbound c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x < 2 ^ B3 := fun x hx => hbound x (List.mem_cons_of_mem c hx)
    have hpos : 0 < 2 ^ B3 := by positivity
    simp only [kronPack, kronUnpack, List.length_cons, Nat.mod_eq_of_lt hc]
    have hmod : (c + 2 ^ B3 * kronPack B3 cs) % 2 ^ B3 = c := by
      rw [mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have hdiv : (c + 2 ^ B3 * kronPack B3 cs) / 2 ^ B3 = kronPack B3 cs := by
      rw [mul_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc, zero_add]
    rw [hmod, hdiv, ih hcs]

lemma polyMulNatCoeff_lt {a b : List ℕ} {M B3 : ℕ}
    (ha : ∀ c ∈ a, c < M) (hb : ∀ c ∈ b, c < M)
    (hB3 : a.length * M ^ 2 < 2 ^ B3) (k : ℕ) :
    polyMulNatCoeff a b k < 2 ^ B3 := by
  unfold polyMulNatCoeff
  have hle : (∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
      if i + j = k then a.getD i 0 * b.getD j 0 else 0) ≤ a.length * M ^ 2 := by
    calc _ ≤ ∑ i ∈ Finset.range a.length, M ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_lt : i < a.length := Finset.mem_range.mp hi
          by_cases hle : i ≤ k ∧ k - i < b.length
          · rw [Finset.sum_eq_single (k - i)]
            · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h), sq]
              have hai : a.getD i 0 < M := by
                have hget : a.getD i 0 = a[i] := by simp [List.getD_eq_getElem?_getD, hi_lt]
                rw [hget]; exact ha _ (List.getElem_mem hi_lt)
              have hbj : b.getD (k - i) 0 < M := by
                have hget : b.getD (k - i) 0 = b[k - i]'(hle.2) := by
                  simp [List.getD_eq_getElem?_getD, hle.2]
                rw [hget]; exact hb _ (List.getElem_mem hle.2)
              exact Nat.mul_le_mul (le_of_lt hai) (le_of_lt hbj)
            · intro j _ hne; exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
            · intro hnot; exact absurd (Finset.mem_range.mpr hle.2) hnot
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro j hj
              have hj_lt : j < b.length := Finset.mem_range.mp hj
              exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
      _ = a.length * M ^ 2 := by simp
  exact lt_of_le_of_lt hle hB3

/-- **Exact Kronecker Integer Polynomial Multiplication Theorem:**
Whenever every coefficient of `a, b` is `< M` and `a.length * M^2 < 2^B3` (with `M ≤ 2^B3`),
multiplying the `B3`-bit Kronecker-packed integers and unpacking `a.length + b.length` slices
recovers `polyMulNat a b` identically! -/
theorem kronPack_mul_exact {B3 M : ℕ} {a b : List ℕ}
    (ha : ∀ c ∈ a, c < M) (hb : ∀ c ∈ b, c < M)
    (hM : M ≤ 2 ^ B3) (hB3 : a.length * M ^ 2 < 2 ^ B3) :
    kronUnpack B3 (a.length + b.length) (kronPack B3 a * kronPack B3 b) = polyMulNat a b := by
  have ha' : ∀ c ∈ a, c < 2 ^ B3 := fun c hc => lt_of_lt_of_le (ha c hc) hM
  have hb' : ∀ c ∈ b, c < 2 ^ B3 := fun c hc => lt_of_lt_of_le (hb c hc) hM
  have hprod_bound : ∀ c ∈ polyMulNat a b, c < 2 ^ B3 := by
    intro c hc
    simp only [polyMulNat, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨k, _, rfl⟩
    exact polyMulNatCoeff_lt ha hb hB3 k
  have hprod_eq : kronPack B3 a * kronPack B3 b = kronPack B3 (polyMulNat a b) := by
    rw [← listToPolyNat_eval B3 ha', ← listToPolyNat_eval B3 hb', ← Polynomial.eval_mul,
      ← listToPolyNat_eval B3 hprod_bound]
    congr 1
    ext k
    rw [listToPolyNat_mul_coeff, listToPolyNat_coeff, polyMulNat_length]
    by_cases hk : k < a.length + b.length
    · rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
      have hget : (polyMulNat a b).getD k 0 = polyMulNatCoeff a b k := by
        simp [List.getD_eq_getElem?_getD, polyMulNat_getElem? a b hk]
      rw [hget]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
      unfold polyMulNatCoeff
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hi' : i < a.length := Finset.mem_range.mp hi
      have hj' : j < b.length := Finset.mem_range.mp hj
      exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
  rw [hprod_eq, ← polyMulNat_length a b]
  exact kronUnpack_kronPack_eq hprod_bound

/-- Positive part of a signed integer: `z ↦ if 0 ≤ z then z.natAbs else 0`. -/
def posPart (z : ℤ) : ℕ := if 0 ≤ z then z.natAbs else 0

/-- Negative part of a signed integer: `z ↦ if z < 0 then z.natAbs else 0`. -/
def negPart (z : ℤ) : ℕ := if z < 0 then z.natAbs else 0

lemma posPart_sub_negPart (z : ℤ) : (posPart z : ℤ) - (negPart z : ℤ) = z := by
  unfold posPart negPart
  by_cases hz : 0 ≤ z
  · have hnot : ¬ (z < 0) := by omega
    simp only [hz, ↓reduceIte, hnot, Nat.cast_zero, sub_zero]
    exact Int.natAbs_of_nonneg hz
  · have hlt : z < 0 := by omega
    simp only [hz, ↓reduceIte, hlt, Nat.cast_zero, zero_sub]
    have := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
    omega

/-- Signed convolution decomposition `(a⁺ - a⁻)(b⁺ - b⁻) = (a⁺b⁺ + a⁻b⁻) - (a⁺b⁻ + a⁻b⁺)`. -/
lemma polyMulIntCoeff_eq_split (a b : List ℤ) (k : ℕ) :
    polyMulIntCoeff a b k =
      ((polyMulNatCoeff (a.map posPart) (b.map posPart) k +
        polyMulNatCoeff (a.map negPart) (b.map negPart) k : ℕ) : ℤ) -
      ((polyMulNatCoeff (a.map posPart) (b.map negPart) k +
        polyMulNatCoeff (a.map negPart) (b.map posPart) k : ℕ) : ℤ) := by
  unfold polyMulIntCoeff polyMulNatCoeff
  simp only [List.length_map, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero]
  have hget : ∀ (l : List ℤ) (f : ℤ → ℕ) (i : ℕ), i < l.length →
      (l.map f).getD i 0 = f (l.getD i 0) := by
    intro l f i hi
    simp [List.getD_eq_getElem?_getD, hi]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < a.length := Finset.mem_range.mp hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < b.length := Finset.mem_range.mp hj
  rw [hget a posPart i hi', hget a negPart i hi', hget b posPart j hj', hget b negPart j hj']
  by_cases h : i + j = k
  · simp only [h, ↓reduceIte]
    have ha := posPart_sub_negPart (a.getD i 0)
    have hb := posPart_sub_negPart (b.getD j 0)
    conv_lhs => rw [← ha, ← hb]
    ring
  · simp [h]

/-! ## Section 2: Half-Angle ULP Error Bound, Bluestein Fixed-Point Accuracy & Lemma 8 Spec -/

lemma nat_sqrt_sub_real_sqrt_le (u : ℕ) :
    |(Nat.sqrt u : ℝ) - Real.sqrt (u : ℝ)| ≤ 1 := by
  have h1 : (Nat.sqrt u : ℝ) ^ 2 ≤ (u : ℝ) := by
    have hnat : Nat.sqrt u * Nat.sqrt u ≤ u := Nat.sqrt_le u
    have hreal : (Nat.sqrt u : ℝ) * (Nat.sqrt u : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnat
    nlinarith
  have h2 : (u : ℝ) < ((Nat.sqrt u : ℝ) + 1) ^ 2 := by
    have hnat : u < (Nat.sqrt u + 1) * (Nat.sqrt u + 1) := Nat.lt_succ_sqrt u
    have hreal : (u : ℝ) < ((Nat.sqrt u + 1 : ℕ) : ℝ) * ((Nat.sqrt u + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal; nlinarith
  have hle : (Nat.sqrt u : ℝ) ≤ Real.sqrt (u : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  have hlt : Real.sqrt (u : ℝ) < (Nat.sqrt u : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (Nat.sqrt u : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) h2
  rw [abs_le]
  constructor <;> linarith

/-- **Uniform ULP Accuracy Theorem for `halfAngleFixed`:**
For `B ≥ 4` (`S = 2^B ≥ 16`) and every `k ≥ 2`, the integer half-angle recurrence
`halfAngleFixed (2^B) k = (c_k, s_k)` approximates `(cos(2π/2^k), sin(2π/2^k))` to within
`4 / 2^B` (cosine) and `45 / 2^B` (sine) — independent of `k`! -/
theorem halfAngleFixed_error_le {B : ℕ} (hB : 4 ≤ B) :
    ∀ k : ℕ, 2 ≤ k →
      let p := halfAngleFixed (2 ^ B) k
      let S : ℝ := (2 : ℝ) ^ B
      |(p.1 : ℝ) / S - Real.cos (2 * Real.pi / (2 : ℝ) ^ k)| ≤ 4 / S ∧
      |(p.2 : ℝ) / S - Real.sin (2 * Real.pi / (2 : ℝ) ^ k)| ≤ 45 / S := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hS16_nat : 16 ≤ 2 ^ B := by
    have : 2 ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    simpa using this
  have hSpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  induction m with
  | zero =>
    have harg : 2 * Real.pi / (2 : ℝ) ^ 2 = Real.pi / 2 := by ring
    simp only [halfAngleFixed, harg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Nat.cast_zero, zero_div, sub_zero, abs_zero, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_self (ne_of_gt hSpos), sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  | succ r ih =>
    rcases ih (by omega) with ⟨ihc, ihs⟩
    set SN : ℕ := 2 ^ B
    set S : ℝ := (2 : ℝ) ^ B
    have hSN_cast : (SN : ℝ) = S := by simp [SN, S]
    set prev := halfAngleFixed SN (r + 2)
    set u : ℕ := SN * (SN + prev.1) / 2
    set c' : ℕ := Nat.sqrt u
    set s' : ℕ := (SN * prev.2) / (2 * c')
    have hspec_prev := halfAnglePair_spec (r + 2) (by omega)
    have hspec_next := halfAnglePair_spec (r + 3) (by omega)
    set X := Real.cos (2 * Real.pi / (2 : ℝ) ^ (r + 2))
    set Y := Real.sin (2 * Real.pi / (2 : ℝ) ^ (r + 2))
    set X' := Real.cos (2 * Real.pi / (2 : ℝ) ^ (r + 3))
    set Y' := Real.sin (2 * Real.pi / (2 : ℝ) ^ (r + 3))
    have hX'_eq : X' = Real.sqrt ((1 + X) / 2) := by
      have h1 := hspec_next.1
      dsimp only [halfAnglePair] at h1
      rw [hspec_prev.1] at h1
      exact h1.symm
    have hY'_eq : Y' = Y / (2 * X') := by
      have h2 := hspec_next.2
      dsimp only [halfAnglePair] at h2
      rw [hspec_prev.1, hspec_prev.2] at h2
      rw [← h2, hX'_eq]
    have hθ_pos : 0 < 2 * Real.pi / (2 : ℝ) ^ (r + 2) := by positivity
    have hθ_le : 2 * Real.pi / (2 : ℝ) ^ (r + 2) ≤ Real.pi / 2 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (r + 2) := by
        have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hX_nn : 0 ≤ X := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hθ_pos, Real.pi_pos], hθ_le⟩
    have hY_nn : 0 ≤ Y := Real.sin_nonneg_of_mem_Icc ⟨by linarith only [hθ_pos], by linarith only [hθ_le, Real.pi_pos]⟩
    have hY_le1 : Y ≤ 1 := Real.sin_le_one _
    have hX'_ge_half : (1 / 2 : ℝ) ≤ X' := by
      have harg_le : 2 * Real.pi / (2 : ℝ) ^ (r + 3) ≤ Real.pi / 3 := by
        have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (r + 3) := by
          have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [Real.pi_pos]) harg_le
      simpa [Real.cos_pi_div_three] using hcos_ge
    set x := (prev.1 : ℝ) / S
    set x' := (c' : ℝ) / S
    have hx_nn : 0 ≤ x := by positivity
    have hu_ge : SN ^ 2 / 2 ≤ u := by
      dsimp only [u]
      exact Nat.div_le_div_right (by nlinarith)
    have h8div : 8 ∣ SN := by
      have hpow : 2 ^ 3 ∣ 2 ^ B := Nat.pow_dvd_pow 2 (by omega)
      simpa [SN] using hpow
    rcases h8div with ⟨q, hq⟩
    have hq_pos : 2 ≤ q := by omega
    have hc'_ge_nat : 5 * q ≤ c' := by
      rw [Nat.le_sqrt]
      have hsq : 5 * q * (5 * q) ≤ SN ^ 2 / 2 := by
        have hdiv : SN ^ 2 / 2 = 32 * q ^ 2 := by
          have hmul : SN ^ 2 = 2 * (32 * q ^ 2) := by rw [hq]; ring
          rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
        rw [hdiv]; nlinarith
      exact le_trans hsq hu_ge
    have hc'_ge_real : (5 / 8 : ℝ) * S ≤ (c' : ℝ) := by
      have h1 : ((5 * q : ℕ) : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'_ge_nat
      have hS8 : S = 8 * (q : ℝ) := by rw [← hSN_cast, hq]; push_cast; ring
      push_cast at h1; linarith only [h1, hS8]
    have hx'_ge : (5 / 8 : ℝ) ≤ x' := by
      dsimp only [x']
      rw [le_div_iff₀ hSpos]
      linarith only [hc'_ge_real]
    have hsqrt_u_ge : (5 / 8 : ℝ) * S ≤ Real.sqrt (u : ℝ) := by
      have h1 : (c' : ℝ) ≤ Real.sqrt (u : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg c')]
        have hnat : c' * c' ≤ u := Nat.sqrt_le u
        have hreal : (c' : ℝ) * (c' : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnat
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith only [h1, hc'_ge_real]
    have hreal_rad : ((1 + x) / 2 : ℝ) * S ^ 2 = (SN * (SN + prev.1) : ℝ) / 2 := by
      dsimp only [x]; rw [hSN_cast]; field_simp [ne_of_gt hSpos]
    have hsqrt_scale : Real.sqrt ((1 + x) / 2) * S = Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2) := by
      rw [← Real.sqrt_sq hSpos.le, ← Real.sqrt_mul (by positivity), hreal_rad]
    have hu_diff : (0 : ℝ) ≤ (SN * (SN + prev.1) : ℝ) / 2 - (u : ℝ) ∧
        (SN * (SN + prev.1) : ℝ) / 2 - (u : ℝ) ≤ 1 := by
      have h1 : 2 * u ≤ SN * (SN + prev.1) := Nat.mul_div_le _ 2
      have h2 : SN * (SN + prev.1) < 2 * u + 2 := by
        have := Nat.div_add_mod (SN * (SN + prev.1)) 2
        have := Nat.mod_lt (SN * (SN + prev.1)) (by decide : 0 < 2)
        omega
      have h1r : (2 : ℝ) * (u : ℝ) ≤ ((SN * (SN + prev.1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h2r : ((SN * (SN + prev.1) : ℕ) : ℝ) < 2 * (u : ℝ) + 2 := by exact_mod_cast h2
      push_cast at h1r h2r
      constructor <;> linarith only [h1r, h2r]
    have hsqrt_trunc : |Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2) - Real.sqrt (u : ℝ)| ≤ 1 := by
      set A := Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2)
      set B_ := Real.sqrt (u : ℝ)
      have hS16 : (16 : ℝ) ≤ S := by rw [← hSN_cast]; exact_mod_cast hS16_nat
      have hB_ge_1 : (1 : ℝ) ≤ B_ := by linarith only [hS16, hsqrt_u_ge]
      have hA_ge_B : B_ ≤ A := Real.sqrt_le_sqrt (by linarith only [hu_diff.1])
      have hsqA : A ^ 2 = (SN * (SN + prev.1) : ℝ) / 2 := Real.sq_sqrt (by positivity)
      have hsqB : B_ ^ 2 = (u : ℝ) := Real.sq_sqrt (Nat.cast_nonneg u)
      have hprod : (A - B_) * (A + B_) = (SN * (SN + prev.1) : ℝ) / 2 - (u : ℝ) := by
        nlinarith only [hsqA, hsqB]
      rw [abs_of_nonneg (by linarith only [hA_ge_B])]
      nlinarith only [hB_ge_1, hA_ge_B, hprod, hu_diff.2]
    have hc'_step_err : |x' - Real.sqrt ((1 + x) / 2)| ≤ 2 / S := by
      have h1 := nat_sqrt_sub_real_sqrt_le u
      have htri : |(c' : ℝ) - Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2)| ≤ 2 := by
        have hadd := abs_add_le ((c' : ℝ) - Real.sqrt (u : ℝ))
          (Real.sqrt (u : ℝ) - Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2))
        rw [abs_sub_comm (Real.sqrt (u : ℝ))] at hadd
        have hsub : ((c' : ℝ) - Real.sqrt (u : ℝ)) + (Real.sqrt (u : ℝ) - Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2)) =
            (c' : ℝ) - Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2) := by ring
        rw [hsub] at hadd
        linarith only [hadd, h1, hsqrt_trunc]
      have heq : x' - Real.sqrt ((1 + x) / 2) =
          ((c' : ℝ) - Real.sqrt ((SN * (SN + prev.1) : ℝ) / 2)) / S := by
        dsimp only [x']
        rw [← hsqrt_scale]
        field_simp [ne_of_gt hSpos]
      rw [heq, abs_div, abs_of_pos hSpos]
      exact div_le_div_of_nonneg_right htri hSpos.le
    have hcos_err : |x' - X'| ≤ 4 / S := by
      have hlip := sqrt_half_one_add_lipschitz hx_nn hX_nn
      rw [← hX'_eq] at hlip
      have htri := abs_add_le (x' - Real.sqrt ((1 + x) / 2)) (Real.sqrt ((1 + x) / 2) - X')
      have hsub : (x' - Real.sqrt ((1 + x) / 2)) + (Real.sqrt ((1 + x) / 2) - X') = x' - X' := by ring
      rw [hsub] at htri
      have ihc' : |x - X| ≤ 4 / S := ihc
      have hsum4 : 2 / S + (1 / 2 : ℝ) * (4 / S) = 4 / S := by ring
      linarith only [htri, hc'_step_err, hlip, ihc', hsum4]
    set y := (prev.2 : ℝ) / S
    set y' := (s' : ℝ) / S
    have h2c'_pos : 0 < 2 * c' := by omega
    have hs'_trunc : |y' - y / (2 * x')| ≤ 1 / S := by
      have h1 : s' * (2 * c') ≤ SN * prev.2 := Nat.div_mul_le_self _ _
      have h2 : SN * prev.2 < (s' + 1) * (2 * c') := by
        have hdm := Nat.div_add_mod (SN * prev.2) (2 * c')
        have hml := Nat.mod_lt (SN * prev.2) h2c'_pos
        have hmul : (s' + 1) * (2 * c') = 2 * c' * s' + 2 * c' := by ring
        dsimp only [s'] at hmul ⊢
        omega
      have h1r : (s' : ℝ) * (2 * (c' : ℝ)) ≤ (SN : ℝ) * (prev.2 : ℝ) := by
        have : ((s' * (2 * c') : ℕ) : ℝ) ≤ ((SN * prev.2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith only [this]
      have h2r : (SN : ℝ) * (prev.2 : ℝ) < ((s' : ℝ) + 1) * (2 * (c' : ℝ)) := by
        have : ((SN * prev.2 : ℕ) : ℝ) < (((s' + 1) * (2 * c') : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at this; linarith only [this]
      have h2c'r : (0 : ℝ) < 2 * (c' : ℝ) := by
        have : (0 : ℝ) < ((2 * c' : ℕ) : ℝ) := by exact_mod_cast h2c'_pos
        push_cast at this; exact this
      have hdiv_eq : y / (2 * x') = ((SN : ℝ) * (prev.2 : ℝ) / (2 * (c' : ℝ))) / S := by
        dsimp only [y, x']; rw [hSN_cast]; field_simp [ne_of_gt hSpos, ne_of_gt h2c'r]
      rw [hdiv_eq]
      dsimp only [y']
      rw [← sub_div, abs_div, abs_of_pos hSpos]
      refine div_le_div_of_nonneg_right ?_ hSpos.le
      rw [abs_le]
      have hle1 : (s' : ℝ) ≤ (SN : ℝ) * (prev.2 : ℝ) / (2 * (c' : ℝ)) :=
        (le_div_iff₀ h2c'r).mpr h1r
      have hlt2 : (SN : ℝ) * (prev.2 : ℝ) / (2 * (c' : ℝ)) < (s' : ℝ) + 1 :=
        (div_lt_iff₀ h2c'r).mpr h2r
      constructor <;> linarith only [hle1, hlt2]
    have hsin_err : |y' - Y'| ≤ 45 / S := by
      have hx'_pos : 0 < x' := by linarith only [hx'_ge]
      have hX'_pos : 0 < X' := by linarith only [hX'_ge_half]
      have hdecomp : y / (2 * x') - Y / (2 * X') =
          (y - Y) / (2 * x') + Y * (X' - x') / (2 * x' * X') := by
        field_simp [ne_of_gt hx'_pos, ne_of_gt hX'_pos]; ring
      have hterm1 : |(y - Y) / (2 * x')| ≤ (4 / 5 : ℝ) * |y - Y| := by
        rw [abs_div, abs_of_pos (by linarith only [hx'_pos] : (0 : ℝ) < 2 * x'),
          div_le_iff₀ (by linarith only [hx'_pos])]
        have hnn : 0 ≤ |y - Y| := abs_nonneg _
        nlinarith only [hx'_ge, hnn]
      have hdenom2 : (1 / 2 : ℝ) ≤ 2 * x' * X' := by nlinarith only [hx'_ge, hX'_ge_half]
      have hterm2 : |Y * (X' - x') / (2 * x' * X')| ≤ 2 * |x' - X'| := by
        rw [abs_div, abs_mul, abs_of_nonneg hY_nn, abs_sub_comm X' x',
          abs_of_pos (by linarith only [hdenom2] : (0 : ℝ) < 2 * x' * X'),
          div_le_iff₀ (by linarith only [hdenom2])]
        have hnn : 0 ≤ |x' - X'| := abs_nonneg _
        nlinarith only [hdenom2, hY_le1, hY_nn, hnn]
      have htri1 := abs_add_le (y' - y / (2 * x')) (y / (2 * x') - Y / (2 * X'))
      have htri2 := abs_add_le ((y - Y) / (2 * x')) (Y * (X' - x') / (2 * x' * X'))
      rw [← hdecomp] at htri2
      have hsub : (y' - y / (2 * x')) + (y / (2 * x') - Y / (2 * X')) = y' - Y' := by
        rw [hY'_eq]; ring
      rw [hsub] at htri1
      have ihs' : |y - Y| ≤ 45 / S := ihs
      have hsum45 : 1 / S + (4 / 5 : ℝ) * (45 / S) + 2 * (4 / S) = 45 / S := by ring
      linarith only [htri1, htri2, hs'_trunc, hterm1, hterm2, ihs', hcos_err, hsum45]
    exact ⟨hcos_err, hsin_err⟩

/-- Norm error bound for `toComplex B (halfAngleFixed (2^B) s)` vs `omega (2^s)`. -/
lemma norm_toComplex_halfAngleFixed_sub_omega {B s : ℕ} (hB : 4 ≤ B) (hs : 2 ≤ s) :
    let p := halfAngleFixed (2 ^ B) s
    ‖toComplex B ((p.1 : ℤ), (p.2 : ℤ)) - omega (2 ^ s)‖ ≤ 49 / (2 : ℝ) ^ B := by
  intro p
  rcases halfAngleFixed_error_le hB s hs with ⟨hc, hs'⟩
  have homega := omega_two_pow_eq_halfAngle hs
  rcases halfAnglePair_spec s hs with ⟨hre, him⟩
  rw [hre, him] at homega
  rw [homega, toComplex]
  have hdiff :
      (Complex.ofReal (((p.1 : ℤ) : ℝ) / (2 : ℝ) ^ B) +
        Complex.ofReal (((p.2 : ℤ) : ℝ) / (2 : ℝ) ^ B) * Complex.I) -
        ((Real.cos (2 * Real.pi / (2 : ℝ) ^ s) : ℂ) +
          (Real.sin (2 * Real.pi / (2 : ℝ) ^ s) : ℂ) * Complex.I) =
      Complex.ofReal ((p.1 : ℝ) / (2 : ℝ) ^ B - Real.cos (2 * Real.pi / (2 : ℝ) ^ s)) +
        Complex.ofReal ((p.2 : ℝ) / (2 : ℝ) ^ B - Real.sin (2 * Real.pi / (2 : ℝ) ^ s)) * Complex.I := by
    push_cast; ring
  rw [hdiff]
  calc ‖Complex.ofReal ((p.1 : ℝ) / (2 : ℝ) ^ B - Real.cos (2 * Real.pi / (2 : ℝ) ^ s)) +
        Complex.ofReal ((p.2 : ℝ) / (2 : ℝ) ^ B - Real.sin (2 * Real.pi / (2 : ℝ) ^ s)) * Complex.I‖
      ≤ ‖Complex.ofReal ((p.1 : ℝ) / (2 : ℝ) ^ B - Real.cos (2 * Real.pi / (2 : ℝ) ^ s))‖ +
        ‖Complex.ofReal ((p.2 : ℝ) / (2 : ℝ) ^ B - Real.sin (2 * Real.pi / (2 : ℝ) ^ s)) * Complex.I‖ :=
        norm_add_le _ _
    _ = |(p.1 : ℝ) / (2 : ℝ) ^ B - Real.cos (2 * Real.pi / (2 : ℝ) ^ s)| +
        |(p.2 : ℝ) / (2 : ℝ) ^ B - Real.sin (2 * Real.pi / (2 : ℝ) ^ s)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        simp
    _ ≤ 4 / (2 : ℝ) ^ B + 45 / (2 : ℝ) ^ B := add_le_add hc hs'
    _ = 49 / (2 : ℝ) ^ B := by ring

/-! ### Fixed-Point Complex Arithmetic Error Bounds & Bluestein DFT/IDFT Pure Spec -/

lemma abs_intDivPow2_sub_le (B : ℕ) (z : ℤ) :
    |(intDivPow2 B z : ℝ) - (z : ℝ) / (2 : ℝ) ^ B| ≤ 1 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hnat : ∀ n : ℕ, |((n / 2 ^ B : ℕ) : ℝ) - (n : ℝ) / (2 : ℝ) ^ B| ≤ 1 := by
    intro n
    have h1 : (n / 2 ^ B) * 2 ^ B ≤ n := Nat.div_mul_le_self n (2 ^ B)
    have h2 : n < (n / 2 ^ B + 1) * 2 ^ B := by
      have := Nat.div_add_mod n (2 ^ B)
      have := Nat.mod_lt n (by positivity : 0 < 2 ^ B)
      nlinarith
    have h1r : ((n / 2 ^ B : ℕ) : ℝ) * (2 : ℝ) ^ B ≤ (n : ℝ) := by
      have : (((n / 2 ^ B) * 2 ^ B : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith only [this]
    have h2r : (n : ℝ) < (((n / 2 ^ B : ℕ) : ℝ) + 1) * (2 : ℝ) ^ B := by
      have : (n : ℝ) < (((n / 2 ^ B + 1) * 2 ^ B : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith only [this]
    have hle : ((n / 2 ^ B : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ B := (le_div_iff₀ hpow).mpr h1r
    have hlt : (n : ℝ) / (2 : ℝ) ^ B < ((n / 2 ^ B : ℕ) : ℝ) + 1 := (div_lt_iff₀ hpow).mpr h2r
    rw [abs_le]; constructor <;> linarith only [hle, hlt]
  unfold intDivPow2
  split_ifs with hz
  · have hcast : (z : ℝ) = -(z.natAbs : ℝ) := by
      have hneg : ((z.natAbs : ℕ) : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
      have hreal : (((z.natAbs : ℕ) : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) hneg
      rw [Int.cast_natCast, Int.cast_neg] at hreal
      linarith only [hreal]
    rw [Int.cast_neg, Int.cast_natCast, hcast, neg_div]
    have hsub : -((z.natAbs / 2 ^ B : ℕ) : ℝ) - -((z.natAbs : ℝ) / (2 : ℝ) ^ B) =
        -(((z.natAbs / 2 ^ B : ℕ) : ℝ) - (z.natAbs : ℝ) / (2 : ℝ) ^ B) := by ring
    rw [hsub, abs_neg]
    exact hnat z.natAbs
  · have hcast : (z : ℝ) = (z.natAbs : ℝ) := by
      have hpos : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg (by omega)
      have hreal : (((z.natAbs : ℕ) : ℤ) : ℝ) = (z : ℝ) := congrArg (Int.cast (R := ℝ)) hpos
      rw [Int.cast_natCast] at hreal
      exact hreal.symm
    rw [Int.cast_natCast, hcast]
    exact hnat z.natAbs

lemma toComplex_re (B : ℕ) (z : FxComplex) :
    (toComplex B z).re = (z.1 : ℝ) / (2 : ℝ) ^ B := by
  simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

lemma toComplex_im (B : ℕ) (z : FxComplex) :
    (toComplex B z).im = (z.2 : ℝ) / (2 : ℝ) ^ B := by
  simp only [toComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.ofReal_re, Complex.I_im]
  ring

lemma norm_toComplex_fxMul_sub_le (B : ℕ) (z w : FxComplex) :
    ‖toComplex B (fxMul B z w) - toComplex B z * toComplex B w‖ ≤ 2 / (2 : ℝ) ^ B := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hre : (toComplex B z * toComplex B w).re =
      (((z.1 * w.1 - z.2 * w.2 : ℤ) : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B := by
    rw [Complex.mul_re, toComplex_re, toComplex_re, toComplex_im, toComplex_im]
    push_cast; field_simp [ne_of_gt hpow]
  have him : (toComplex B z * toComplex B w).im =
      (((z.1 * w.2 + z.2 * w.1 : ℤ) : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B := by
    rw [Complex.mul_im, toComplex_re, toComplex_re, toComplex_im, toComplex_im]
    push_cast; field_simp [ne_of_gt hpow]
  have hre_fx : (toComplex B (fxMul B z w)).re =
      (intDivPow2 B (z.1 * w.1 - z.2 * w.2) : ℝ) / (2 : ℝ) ^ B := toComplex_re B _
  have him_fx : (toComplex B (fxMul B z w)).im =
      (intDivPow2 B (z.1 * w.2 + z.2 * w.1) : ℝ) / (2 : ℝ) ^ B := toComplex_im B _
  have hdiff : toComplex B (fxMul B z w) - toComplex B z * toComplex B w =
      (((toComplex B (fxMul B z w) - toComplex B z * toComplex B w).re : ℝ) : ℂ) +
      (((toComplex B (fxMul B z w) - toComplex B z * toComplex B w).im : ℝ) : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  rw [hdiff]
  calc ‖(((toComplex B (fxMul B z w) - toComplex B z * toComplex B w).re : ℝ) : ℂ) +
        (((toComplex B (fxMul B z w) - toComplex B z * toComplex B w).im : ℝ) : ℂ) * Complex.I‖
      ≤ |(toComplex B (fxMul B z w) - toComplex B z * toComplex B w).re| +
        |(toComplex B (fxMul B z w) - toComplex B z * toComplex B w).im| := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        simp
    _ ≤ 1 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B := by
        simp only [Complex.sub_re, Complex.sub_im, hre_fx, hre, him_fx, him, ← sub_div,
          abs_div, abs_of_pos hpow]
        exact add_le_add
          (div_le_div_of_nonneg_right (abs_intDivPow2_sub_le B _) hpow.le)
          (div_le_div_of_nonneg_right (abs_intDivPow2_sub_le B _) hpow.le)
    _ = 2 / (2 : ℝ) ^ B := by ring

lemma toComplex_fxConj (B : ℕ) (z : FxComplex) :
    toComplex B (fxConj z) = starRingEnd ℂ (toComplex B z) := by
  apply Complex.ext
  · simp [toComplex_re, fxConj]
  · simp [toComplex_im, fxConj, neg_div]

lemma omega_inv_eq_conj (J : ℕ) : (omega J)⁻¹ = starRingEnd ℂ (omega J) := by
  have hmul : omega J * starRingEnd ℂ (omega J) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    norm_num
  exact inv_eq_of_mul_eq_one_right hmul

/-- Chirp-power pair recurrence `(p_j, c_j)` approximating `(ω^j, ω^{j choose 2})` at scale `2^B`. -/
def chirpState (B : ℕ) (ω : FxComplex) : ℕ → FxComplex × FxComplex
  | 0 => (((2 ^ B : ℕ), 0), ((2 ^ B : ℕ), 0))
  | j + 1 =>
    let st := chirpState B ω j
    (fxMul B st.1 ω, fxMul B st.2 st.1)

/-- The `j`-th fixed-point chirp `c_j ≈ ω^{j choose 2}`. -/
def chirpFixed (B : ℕ) (ω : FxComplex) (j : ℕ) : FxComplex := (chirpState B ω j).2

lemma chirp_choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Uniform linear/quadratic error bound for `chirpState B ω j` vs `(ω_exact^j, ω_exact^{j choose 2})`. -/
lemma chirpState_error_le {B J : ℕ} {ω_fx : FxComplex} {ω_ex : ℂ}
    (hω_norm : ‖ω_ex‖ = 1)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hω_err : ‖toComplex B ω_fx - ω_ex‖ ≤ ε)
    (hsmall : 2 * (J : ℝ) * (2 * ε + 2 / (2 : ℝ) ^ B) ≤ 1)
    (hsmall2 : 10 * (J : ℝ) ^ 2 * (2 * ε + 2 / (2 : ℝ) ^ B) ≤ 1) :
    ∀ j ≤ 2 * J,
      ‖toComplex B (chirpState B ω_fx j).1 - ω_ex ^ j‖ ≤ (j : ℝ) * (2 * ε + 2 / (2 : ℝ) ^ B) ∧
      ‖toComplex B (chirpState B ω_fx j).2 - ω_ex ^ (j.choose 2)‖ ≤
        5 * (j : ℝ) * (J : ℝ) * (2 * ε + 2 / (2 : ℝ) ^ B) := by
  set δ : ℝ := 2 / (2 : ℝ) ^ B
  have hδ_nn : 0 ≤ δ := by positivity
  intro j hj
  induction j with
  | zero =>
    have h1 : toComplex B (((2 ^ B : ℕ), 0) : FxComplex) = 1 := by
      apply Complex.ext
      · rw [toComplex_re]; push_cast; simp
      · rw [toComplex_im]; simp
    simp only [chirpState, h1, Nat.choose_zero_succ, pow_zero, sub_self, norm_zero,
      Nat.cast_zero, zero_mul, mul_zero, le_rfl, and_self]
  | succ k ih =>
    rcases ih (by omega) with ⟨ihp, ihc⟩
    set pk := (chirpState B ω_fx k).1
    set ck := (chirpState B ω_fx k).2
    have hk_le : (k : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast (show k ≤ 2 * J by omega)
    have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hpk_err_le1 : ‖toComplex B pk - ω_ex ^ k‖ ≤ 1 :=
      le_trans ihp (le_trans (mul_le_mul_of_nonneg_right hk_le (by linarith only [hε_nn, hδ_nn])) hsmall)
    have hpk_norm : ‖toComplex B pk‖ ≤ 2 := by
      have h1 := norm_sub_norm_le (toComplex B pk) (ω_ex ^ k)
      rw [norm_pow, hω_norm, one_pow] at h1
      linarith only [h1, hpk_err_le1]
    have hp_step : ‖toComplex B (fxMul B pk ω_fx) - ω_ex ^ (k + 1)‖ ≤
        ((k + 1 : ℕ) : ℝ) * (2 * ε + δ) := by
      have hdecomp : toComplex B (fxMul B pk ω_fx) - ω_ex ^ (k + 1) =
          (toComplex B (fxMul B pk ω_fx) - toComplex B pk * toComplex B ω_fx) +
          toComplex B pk * (toComplex B ω_fx - ω_ex) +
          (toComplex B pk - ω_ex ^ k) * ω_ex := by
        rw [pow_succ]; ring
      rw [hdecomp]
      have t1 : ‖toComplex B (fxMul B pk ω_fx) - toComplex B pk * toComplex B ω_fx‖ ≤ δ :=
        norm_toComplex_fxMul_sub_le B pk ω_fx
      have t2 : ‖toComplex B pk * (toComplex B ω_fx - ω_ex)‖ ≤ 2 * ε := by
        rw [norm_mul]; exact mul_le_mul hpk_norm hω_err (norm_nonneg _) (by norm_num)
      have t3 : ‖(toComplex B pk - ω_ex ^ k) * ω_ex‖ = ‖toComplex B pk - ω_ex ^ k‖ := by
        rw [norm_mul, hω_norm, mul_one]
      refine le_trans (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
      push_cast; linarith only [t1, t2, t3, ihp]
    have hck_err_le1 : ‖toComplex B ck - ω_ex ^ (k.choose 2)‖ ≤ 1 := by
      have h5 : 5 * (k : ℝ) * (J : ℝ) ≤ 10 * (J : ℝ) ^ 2 := by nlinarith only [hk_le, hJ_nn]
      exact le_trans ihc (le_trans (mul_le_mul_of_nonneg_right h5 (by linarith only [hε_nn, hδ_nn])) hsmall2)
    have hck_norm : ‖toComplex B ck‖ ≤ 2 := by
      have h1 := norm_sub_norm_le (toComplex B ck) (ω_ex ^ (k.choose 2))
      rw [norm_pow, hω_norm, one_pow] at h1
      linarith only [h1, hck_err_le1]
    have hc_step : ‖toComplex B (fxMul B ck pk) - ω_ex ^ ((k + 1).choose 2)‖ ≤
        5 * ((k + 1 : ℕ) : ℝ) * (J : ℝ) * (2 * ε + δ) := by
      have hdecomp : toComplex B (fxMul B ck pk) - ω_ex ^ ((k + 1).choose 2) =
          (toComplex B (fxMul B ck pk) - toComplex B ck * toComplex B pk) +
          toComplex B ck * (toComplex B pk - ω_ex ^ k) +
          (toComplex B ck - ω_ex ^ (k.choose 2)) * ω_ex ^ k := by
        rw [chirp_choose_two_succ, pow_add]; ring
      rw [hdecomp]
      have t1 : ‖toComplex B (fxMul B ck pk) - toComplex B ck * toComplex B pk‖ ≤ δ :=
        norm_toComplex_fxMul_sub_le B ck pk
      have t2 : ‖toComplex B ck * (toComplex B pk - ω_ex ^ k)‖ ≤
          4 * (J : ℝ) * (2 * ε + δ) := by
        rw [norm_mul]
        have hpk2 : ‖toComplex B pk - ω_ex ^ k‖ ≤ 2 * (J : ℝ) * (2 * ε + δ) :=
          le_trans ihp (mul_le_mul_of_nonneg_right hk_le (by linarith only [hε_nn, hδ_nn]))
        calc ‖toComplex B ck‖ * ‖toComplex B pk - ω_ex ^ k‖
            ≤ 2 * (2 * (J : ℝ) * (2 * ε + δ)) := mul_le_mul hck_norm hpk2 (norm_nonneg _) (by norm_num)
          _ = 4 * (J : ℝ) * (2 * ε + δ) := by ring
      have t3 : ‖(toComplex B ck - ω_ex ^ (k.choose 2)) * ω_ex ^ k‖ =
          ‖toComplex B ck - ω_ex ^ (k.choose 2)‖ := by
        rw [norm_mul, norm_pow, hω_norm, one_pow, mul_one]
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by
        have : 1 ≤ J := by omega
        exact_mod_cast this
      have hδ_le : δ ≤ (J : ℝ) * (2 * ε + δ) := by nlinarith only [hJ1, hε_nn, hδ_nn]
      refine le_trans (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
      push_cast; nlinarith only [t1, t2, t3, ihc, hδ_le]
    exact ⟨hp_step, hc_step⟩

/-- Pure fixed-point Bluestein DFT at scale `2^B` using root `ω_fx` on a list `a : List FxComplex`. -/
def bluesteinDFTFixed (B : ℕ) (ω_fx : FxComplex) (a : List FxComplex) : List FxComplex :=
  let J := a.length
  let u : List FxComplex :=
    (List.range J).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))
  let v : List FxComplex :=
    (List.range (2 * J)).map fun r => chirpFixed B ω_fx r
  let prod := (List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)
  let conv := (prod.drop (J - 1)).take J
  (List.range J).map fun k =>
    let raw := conv.getD k (0, 0)
    let scaled : FxComplex := (intDivPow2 B raw.1, intDivPow2 B raw.2)
    fxMul B scaled (fxConj (chirpFixed B ω_fx k))

lemma bluesteinDFTFixed_length (B : ℕ) (ω_fx : FxComplex) (a : List FxComplex) :
    (bluesteinDFTFixed B ω_fx a).length = a.length := by
  simp [bluesteinDFTFixed]

/-- Pure fixed-point Bluestein IDFT at scale `2^B` for `J = 2^s`:
runs `bluesteinDFTFixed B (fxConj ω_fx)` and scales down by `2^s`. -/
def bluesteinIDFTFixed (B s : ℕ) (ω_fx : FxComplex) (b : List FxComplex) : List FxComplex :=
  (bluesteinDFTFixed B (fxConj ω_fx) b).map fun z => (intDivPow2 s z.1, intDivPow2 s z.2)

/-- Helper: correlation coefficient from `polyMulFxCoeff u.reverse v (J - 1 + k)`. -/
lemma polyMulFxCoeff_reverse_eq {J : ℕ} (hJ : 0 < J) (u v : List FxComplex)
    (hu : u.length = J) (hv : v.length = 2 * J) {k : ℕ} (hk : k < J) :
    let p := polyMulFxCoeff u.reverse v (J - 1 + k)
    ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I =
      ∑ j ∈ Finset.range J,
        ((((u.getD j (0, 0)).1 : ℝ) : ℂ) + (((u.getD j (0, 0)).2 : ℝ) : ℂ) * Complex.I) *
        ((((v.getD (j + k) (0, 0)).1 : ℝ) : ℂ) + (((v.getD (j + k) (0, 0)).2 : ℝ) : ℂ) * Complex.I) := by
  intro p
  have hterm : ∀ (f g : List ℤ), f.length = J → g.length = 2 * J →
      polyMulIntCoeff f.reverse g (J - 1 + k) =
        ∑ j ∈ Finset.range J, f.getD j 0 * g.getD (j + k) 0 := by
    intro f g hf hg
    unfold polyMulIntCoeff
    rw [List.length_reverse, hf, hg]
    have hinner : ∀ m ∈ Finset.range J,
        (∑ r ∈ Finset.range (2 * J),
          if m + r = J - 1 + k then f.reverse.getD m 0 * g.getD r 0 else 0) =
        f.getD (J - 1 - m) 0 * g.getD (J - 1 - m + k) 0 := by
      intro m hm
      have hm_lt : m < J := Finset.mem_range.mp hm
      have hr_lt : J - 1 - m + k < 2 * J := by omega
      rw [Finset.sum_eq_single (J - 1 - m + k)]
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
        congr 1
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by omega), hf]
      · intro r _ hne; exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
      · intro hnot; exact absurd (Finset.mem_range.mpr hr_lt) hnot
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_bij (fun m _ => J - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_range] at hm1 hm2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨J - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; rfl
  have h1 := hterm (u.map Prod.fst) (v.map Prod.fst) (by simp [hu]) (by simp [hv])
  have h2 := hterm (u.map Prod.snd) (v.map Prod.snd) (by simp [hu]) (by simp [hv])
  have h3 := hterm (u.map Prod.fst) (v.map Prod.snd) (by simp [hu]) (by simp [hv])
  have h4 := hterm (u.map Prod.snd) (v.map Prod.fst) (by simp [hu]) (by simp [hv])
  have hget_map : ∀ (l : List FxComplex) (proj : FxComplex → ℤ) (i : ℕ), i < l.length →
      (l.map proj).getD i 0 = proj (l.getD i (0, 0)) := by
    intro l proj i hi; simp [List.getD_eq_getElem?_getD, hi]
  dsimp only [p, polyMulFxCoeff]
  rw [List.map_reverse, List.map_reverse, h1, h2, h3, h4]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.re_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < J := Finset.mem_range.mp hj
    rw [hget_map u Prod.fst j (by omega), hget_map u Prod.snd j (by omega),
      hget_map v Prod.fst (j + k) (by omega), hget_map v Prod.snd (j + k) (by omega)]
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.im_sum]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < J := Finset.mem_range.mp hj
    rw [hget_map u Prod.fst j (by omega), hget_map u Prod.snd j (by omega),
      hget_map v Prod.fst (j + k) (by omega), hget_map v Prod.snd (j + k) (by omega)]
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im]
    ring

/-- Perturbation bound for a single `bluesteinDFTFixed` call relative to exact `dft J` (or
conjugate `dft` with `ω_ex = (omega J)⁻¹`). -/
theorem bluesteinDFTFixed_error_le {B J : ℕ} (hJ : 0 < J) {ω_fx : FxComplex} {ω_ex : ℂ}
    (hω_norm : ‖ω_ex‖ = 1) (hω_ne : ω_ex ≠ 0)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hω_err : ‖toComplex B ω_fx - ω_ex‖ ≤ ε)
    (hsmall2 : 10 * (J : ℝ) ^ 2 * (2 * ε + 2 / (2 : ℝ) ^ B) ≤ 1)
    (a : List FxComplex) (ha_len : a.length = J)
    {X : ℝ} (hX_nn : 0 ≤ X) (ha_norm : ∀ j < J, ‖toComplex B (a.getD j (0, 0))‖ ≤ X)
    {k : ℕ} (hk : k < J) :
    let E_ch := 10 * (J : ℝ) ^ 2 * (2 * ε + 2 / (2 : ℝ) ^ B)
    ‖toComplex B ((bluesteinDFTFixed B ω_fx a).getD k (0, 0)) -
        ∑ j ∈ Finset.range J, toComplex B (a.getD j (0, 0)) * ω_ex ^ (j * k)‖ ≤
      10 * (J : ℝ) * (X + 1) * E_ch := by
  intro E_ch
  set δ : ℝ := 2 / (2 : ℝ) ^ B
  have hδ_nn : 0 ≤ δ := by positivity
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsmall1 : 2 * (J : ℝ) * (2 * ε + δ) ≤ 1 := by
    have : 2 * (J : ℝ) ≤ 10 * (J : ℝ) ^ 2 := by nlinarith only [hJ_ge1]
    exact le_trans (mul_le_mul_of_nonneg_right this (by linarith only [hε_nn, hδ_nn])) hsmall2
  have hchirp := chirpState_error_le (J := J) hω_norm hε_nn hω_err hsmall1 hsmall2
  have hch_err : ∀ r ≤ 2 * J, ‖toComplex B (chirpFixed B ω_fx r) - ω_ex ^ (r.choose 2)‖ ≤ E_ch := by
    intro r hr
    have h1 := (hchirp r hr).2
    have h5 : 5 * (r : ℝ) * (J : ℝ) ≤ 10 * (J : ℝ) ^ 2 := by
      have hr' : (r : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hr
      nlinarith only [hr', hJ_ge1]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h5 (by linarith only [hε_nn, hδ_nn]))
  have hch_norm : ∀ r ≤ 2 * J, ‖toComplex B (chirpFixed B ω_fx r)‖ ≤ 2 := by
    intro r hr
    have h1 := norm_sub_norm_le (toComplex B (chirpFixed B ω_fx r)) (ω_ex ^ (r.choose 2))
    rw [norm_pow, hω_norm, one_pow] at h1
    have h2 := hch_err r hr
    linarith only [h1, h2, hsmall2]
  have hconj_inv : ∀ r : ℕ, starRingEnd ℂ (ω_ex ^ r) = (ω_ex ^ r)⁻¹ := by
    intro r
    have hmul : ω_ex ^ r * starRingEnd ℂ (ω_ex ^ r) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hω_norm, one_pow]
      norm_num
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hconj_err : ∀ r ≤ 2 * J,
      ‖toComplex B (fxConj (chirpFixed B ω_fx r)) - (ω_ex ^ (r.choose 2))⁻¹‖ ≤ E_ch := by
    intro r hr
    rw [toComplex_fxConj, ← hconj_inv, ← map_sub, Complex.norm_conj]
    exact hch_err r hr
  have hconj_norm : ∀ r ≤ 2 * J, ‖toComplex B (fxConj (chirpFixed B ω_fx r))‖ ≤ 2 := by
    intro r hr
    rw [toComplex_fxConj, Complex.norm_conj]
    exact hch_norm r hr
  have hδ_le_E : δ ≤ E_ch := by
    have : 1 ≤ 10 * (J : ℝ) ^ 2 := by nlinarith only [hJ_ge1]
    dsimp only [E_ch]; nlinarith only [this, hε_nn, hδ_nn]
  set u : List FxComplex :=
    (List.range J).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))
  set v : List FxComplex := (List.range (2 * J)).map fun r => chirpFixed B ω_fx r
  have hu_len : u.length = J := by simp [u]
  have hv_len : v.length = 2 * J := by simp [v]
  set raw := polyMulFxCoeff u.reverse v (J - 1 + k)
  set scaled : FxComplex := (intDivPow2 B raw.1, intDivPow2 B raw.2)
  have hget_out : (bluesteinDFTFixed B ω_fx a).getD k (0, 0) =
      fxMul B scaled (fxConj (chirpFixed B ω_fx k)) := by
    dsimp only [bluesteinDFTFixed]
    rw [ha_len]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    have hconv : List.getD ((((List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)).drop (J - 1)).take J) k (0, 0) = raw := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop,
        List.getElem?_map, hu_len, hv_len, List.getElem?_range (show J - 1 + k < J + 2 * J by omega),
        Option.map_some, Option.getD_some]
      rfl
    have hconv' : ((((List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)).drop (J - 1)).take J)[k]?.getD (0, 0) = raw := by
      simpa [List.getD_eq_getElem?_getD] using hconv
    change fxMul B
      (intDivPow2 B (((((List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)).drop (J - 1)).take J)[k]?.getD (0, 0)).1,
       intDivPow2 B (((((List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)).drop (J - 1)).take J)[k]?.getD (0, 0)).2)
      (fxConj (chirpFixed B ω_fx k)) = _
    rw [hconv']
  rw [hget_out]
  set uStar : ℕ → ℂ := fun j => toComplex B (a.getD j (0, 0)) * (ω_ex ^ (j.choose 2))⁻¹
  set wStar : ℂ := ∑ j ∈ Finset.range J, uStar j * ω_ex ^ ((j + k).choose 2)
  have hbluestein :
      ∑ j ∈ Finset.range J, toComplex B (a.getD j (0, 0)) * ω_ex ^ (j * k) =
        wStar * (ω_ex ^ (k.choose 2))⁻¹ := by
    dsimp only [wStar, uStar]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PrimeMTM.bluestein_pow_identity hω_ne j k]
    ring
  rw [hbluestein]
  have hu_err : ∀ j < J, ‖toComplex B (u.getD j (0, 0)) - uStar j‖ ≤ (X + 1) * E_ch := by
    intro j hj
    have hu_j : u.getD j (0, 0) = fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j)) := by
      simp [u, List.getD_eq_getElem?_getD, hj]
    rw [hu_j]
    have hdecomp : toComplex B (fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))) - uStar j =
        (toComplex B (fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))) -
          toComplex B (a.getD j (0, 0)) * toComplex B (fxConj (chirpFixed B ω_fx j))) +
        toComplex B (a.getD j (0, 0)) *
          (toComplex B (fxConj (chirpFixed B ω_fx j)) - (ω_ex ^ (j.choose 2))⁻¹) := by
      dsimp only [uStar]; ring
    rw [hdecomp]
    have t1 := norm_toComplex_fxMul_sub_le B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))
    have t2 : ‖toComplex B (a.getD j (0, 0)) *
        (toComplex B (fxConj (chirpFixed B ω_fx j)) - (ω_ex ^ (j.choose 2))⁻¹)‖ ≤ X * E_ch := by
      rw [norm_mul]
      exact mul_le_mul (ha_norm j hj) (hconj_err j (by omega)) (norm_nonneg _) hX_nn
    have htri := norm_add_le
      (toComplex B (fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω_fx j))) -
        toComplex B (a.getD j (0, 0)) * toComplex B (fxConj (chirpFixed B ω_fx j)))
      (toComplex B (a.getD j (0, 0)) *
        (toComplex B (fxConj (chirpFixed B ω_fx j)) - (ω_ex ^ (j.choose 2))⁻¹))
    linarith only [htri, t1, t2, hδ_le_E]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hraw_val :
      ((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) +
      ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I =
      ∑ j ∈ Finset.range J,
        toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0)) := by
    have hpoly := polyMulFxCoeff_reverse_eq hJ u v hu_len hv_len hk
    have hp0 : ((2 : ℝ) ^ B : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpow
    have hdiv :
        ((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) +
        ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I =
        ((((raw.1 : ℝ) : ℂ) + ((raw.2 : ℝ) : ℂ) * Complex.I) / (((2 : ℝ) ^ B : ℂ) ^ 2)) := by
      push_cast; field_simp [hp0]
    rw [hdiv, hpoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold toComplex
    push_cast; field_simp [hp0]
  have hscaled_raw : ‖toComplex B scaled -
      ∑ j ∈ Finset.range J,
        toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0))‖ ≤ δ := by
    rw [← hraw_val]
    set z1 := toComplex B scaled
    set z2 : ℂ := ((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) +
      ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I
    have hdiff : z1 - z2 = (((z1 - z2).re : ℝ) : ℂ) + (((z1 - z2).im : ℝ) : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [hdiff]
    calc ‖(((z1 - z2).re : ℝ) : ℂ) + (((z1 - z2).im : ℝ) : ℂ) * Complex.I‖
        ≤ |(z1 - z2).re| + |(z1 - z2).im| := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]; simp
      _ ≤ 1 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B := by
          have hre_eq : (z1 - z2).re =
              ((intDivPow2 B raw.1 : ℝ) - (raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B := by
            rw [Complex.sub_re, toComplex_re]
            simp only [z2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im, mul_zero, scaled]
            ring
          have him_eq : (z1 - z2).im =
              ((intDivPow2 B raw.2 : ℝ) - (raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B := by
            rw [Complex.sub_im, toComplex_im]
            simp only [z2, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, scaled]
            ring
          rw [hre_eq, him_eq, abs_div, abs_div, abs_of_pos hpow]
          exact add_le_add
            (div_le_div_of_nonneg_right (abs_intDivPow2_sub_le B raw.1) hpow.le)
            (div_le_div_of_nonneg_right (abs_intDivPow2_sub_le B raw.2) hpow.le)
      _ = δ := by dsimp only [δ]; ring
  have hEnn : 0 ≤ E_ch := by dsimp only [E_ch]; positivity
  have hsum_err : ‖(∑ j ∈ Finset.range J,
      toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0))) - wStar‖ ≤
      3 * (J : ℝ) * (X + 1) * E_ch := by
    dsimp only [wStar]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range J,
          (toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0)) -
            uStar j * ω_ex ^ ((j + k).choose 2))‖
        ≤ ∑ j ∈ Finset.range J,
          ‖toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0)) -
            uStar j * ω_ex ^ ((j + k).choose 2)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, (3 * (X + 1) * E_ch) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < J := Finset.mem_range.mp hj
          have hv_jk : v.getD (j + k) (0, 0) = chirpFixed B ω_fx (j + k) := by
            simp [v, List.getD_eq_getElem?_getD, show j + k < 2 * J by omega]
          rw [hv_jk]
          have hdecomp : toComplex B (u.getD j (0, 0)) * toComplex B (chirpFixed B ω_fx (j + k)) -
              uStar j * ω_ex ^ ((j + k).choose 2) =
              (toComplex B (u.getD j (0, 0)) - uStar j) * toComplex B (chirpFixed B ω_fx (j + k)) +
              uStar j * (toComplex B (chirpFixed B ω_fx (j + k)) - ω_ex ^ ((j + k).choose 2)) := by
            ring
          rw [hdecomp]
          have huStar_norm : ‖uStar j‖ ≤ X := by
            dsimp only [uStar]
            rw [norm_mul, norm_inv, norm_pow, hω_norm, one_pow, inv_one, mul_one]
            exact ha_norm j hj_lt
          have t1 : ‖(toComplex B (u.getD j (0, 0)) - uStar j) *
              toComplex B (chirpFixed B ω_fx (j + k))‖ ≤ (X + 1) * E_ch * 2 := by
            rw [norm_mul]
            exact mul_le_mul (hu_err j hj_lt) (hch_norm (j + k) (by omega)) (norm_nonneg _)
              (mul_nonneg (by linarith only [hX_nn]) hEnn)
          have t2 : ‖uStar j * (toComplex B (chirpFixed B ω_fx (j + k)) -
              ω_ex ^ ((j + k).choose 2))‖ ≤ X * E_ch := by
            rw [norm_mul]
            exact mul_le_mul huStar_norm (hch_err (j + k) (by omega)) (norm_nonneg _) hX_nn
          have htri := norm_add_le
            ((toComplex B (u.getD j (0, 0)) - uStar j) * toComplex B (chirpFixed B ω_fx (j + k)))
            (uStar j * (toComplex B (chirpFixed B ω_fx (j + k)) - ω_ex ^ ((j + k).choose 2)))
          linarith only [htri, t1, t2, hEnn]
      _ = 3 * (J : ℝ) * (X + 1) * E_ch := by simp; ring
  have hw_err : ‖toComplex B scaled - wStar‖ ≤ 4 * (J : ℝ) * (X + 1) * E_ch := by
    have htri := norm_add_le
      (toComplex B scaled - ∑ j ∈ Finset.range J,
        toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0)))
      ((∑ j ∈ Finset.range J,
        toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0))) - wStar)
    have hsub : (toComplex B scaled - ∑ j ∈ Finset.range J,
        toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0))) +
        ((∑ j ∈ Finset.range J,
        toComplex B (u.getD j (0, 0)) * toComplex B (v.getD (j + k) (0, 0))) - wStar) =
        toComplex B scaled - wStar := by ring
    rw [hsub] at htri
    have hδ_le' : δ ≤ (J : ℝ) * (X + 1) * E_ch := by
      have hJX1 : 1 ≤ (J : ℝ) * (X + 1) := by nlinarith only [hJ_ge1, hX_nn]
      nlinarith only [hδ_le_E, hJX1, hEnn]
    linarith only [htri, hscaled_raw, hsum_err, hδ_le']
  have hwStar_norm : ‖wStar‖ ≤ (J : ℝ) * X := by
    dsimp only [wStar]
    calc ‖∑ j ∈ Finset.range J, uStar j * ω_ex ^ ((j + k).choose 2)‖
        ≤ ∑ j ∈ Finset.range J, ‖uStar j * ω_ex ^ ((j + k).choose 2)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, X := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp only [uStar]
          rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, hω_norm, one_pow, one_pow,
            inv_one, mul_one, mul_one]
          exact ha_norm j (Finset.mem_range.mp hj)
      _ = (J : ℝ) * X := by simp
  have hfinal_decomp :
      toComplex B (fxMul B scaled (fxConj (chirpFixed B ω_fx k))) - wStar * (ω_ex ^ (k.choose 2))⁻¹ =
      (toComplex B (fxMul B scaled (fxConj (chirpFixed B ω_fx k))) -
        toComplex B scaled * toComplex B (fxConj (chirpFixed B ω_fx k))) +
      (toComplex B scaled - wStar) * toComplex B (fxConj (chirpFixed B ω_fx k)) +
      wStar * (toComplex B (fxConj (chirpFixed B ω_fx k)) - (ω_ex ^ (k.choose 2))⁻¹) := by ring
  rw [hfinal_decomp]
  have ft1 : ‖toComplex B (fxMul B scaled (fxConj (chirpFixed B ω_fx k))) -
      toComplex B scaled * toComplex B (fxConj (chirpFixed B ω_fx k))‖ ≤ δ :=
    norm_toComplex_fxMul_sub_le B scaled (fxConj (chirpFixed B ω_fx k))
  have ft2 : ‖(toComplex B scaled - wStar) * toComplex B (fxConj (chirpFixed B ω_fx k))‖ ≤
      4 * (J : ℝ) * (X + 1) * E_ch * 2 := by
    rw [norm_mul]
    have hnn : 0 ≤ 4 * (J : ℝ) * (X + 1) * E_ch := by
      have : 0 ≤ (J : ℝ) * (X + 1) := mul_nonneg (by linarith only [hJ_ge1]) (by linarith only [hX_nn])
      nlinarith only [this, hEnn]
    exact mul_le_mul hw_err (hconj_norm k (by omega)) (norm_nonneg _) hnn
  have ft3 : ‖wStar * (toComplex B (fxConj (chirpFixed B ω_fx k)) - (ω_ex ^ (k.choose 2))⁻¹)‖ ≤
      (J : ℝ) * X * E_ch := by
    rw [norm_mul]
    exact mul_le_mul hwStar_norm (hconj_err k (by omega)) (norm_nonneg _)
      (mul_nonneg (by linarith only [hJ_ge1]) hX_nn)
  have hδ_le' : δ ≤ (J : ℝ) * (X + 1) * E_ch := by
    have hJX1 : 1 ≤ (J : ℝ) * (X + 1) := by nlinarith only [hJ_ge1, hX_nn]
    nlinarith only [hδ_le_E, hJX1, hEnn]
  have hft3' : (J : ℝ) * X * E_ch ≤ (J : ℝ) * (X + 1) * E_ch := by
    have hJE : 0 ≤ (J : ℝ) * E_ch := mul_nonneg (by linarith only [hJ_ge1]) hEnn
    nlinarith only [hJE]
  refine le_trans (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
  linarith only [ft1, ft2, ft3, hδ_le', hft3']

/-- Embed a nonnegative integer sequence `a : List ℕ` into a length-`J` fixed-point complex list
at scale `2^B`: `j ↦ (a[j] * 2^B, 0)`. -/
def natListToFx (B J : ℕ) (a : List ℕ) : List FxComplex :=
  (List.range J).map fun j => (((a.getD j 0 * 2 ^ B : ℕ) : ℤ), 0)

lemma toComplex_natListToFx (B J : ℕ) (a : List ℕ) {j : ℕ} (hj : j < J) :
    toComplex B ((natListToFx B J a).getD j (0, 0)) = ((a.getD j 0 : ℕ) : ℂ) := by
  have hget : (natListToFx B J a).getD j (0, 0) = (((a.getD j 0 * 2 ^ B : ℕ) : ℤ), 0) := by
    simp [natListToFx, List.getD_eq_getElem?_getD, hj]
  rw [hget]
  have hpow : (2 : ℝ) ^ B ≠ 0 := by positivity
  apply Complex.ext
  · rw [toComplex_re]; push_cast; simp [mul_div_cancel_right₀ _ hpow]
  · rw [toComplex_im]; simp

/-- **Exact Fixed-Point Complex Bluestein Convolution Recovery Theorem:**
For two integer lists `a, b : List ℕ` of lengths `≤ P` with `2 * P ≤ J = 2^s` (`s ≥ 2`) and
entries `≤ A`, whenever `2^B ≥ 2^20 * J^4 * (A + 1)^2` (with `B ≥ 4`), running
`bluesteinDFTFixed` on `a, b`, pointwise `fxMul B`, and `bluesteinIDFTFixed` with the
half-angle root `ω_fixed = halfAngleFixed (2^B) s`, and rounding the real parts recovers
the **EXACT integer linear convolution** `polyMulNatCoeff a b m` for every `m < J`! -/
theorem fixedPoint_bluestein_conv_round_exact
    {B s P A : ℕ} (hB : 4 ≤ B) (hs : 2 ≤ s)
    (h2P : 2 * P ≤ 2 ^ s)
    (hPrec : 2 ^ 20 * (2 ^ s) ^ 4 * (A + 1) ^ 2 ≤ 2 ^ B)
    (a b : List ℕ) (ha_len : a.length ≤ P) (hb_len : b.length ≤ P)
    (ha_val : ∀ j < a.length, a.getD j 0 ≤ A)
    (hb_val : ∀ j < b.length, b.getD j 0 ≤ A) :
    let J := 2 ^ s
    let p := halfAngleFixed (2 ^ B) s
    let ω_fx : FxComplex := ((p.1 : ℤ), (p.2 : ℤ))
    let fa := bluesteinDFTFixed B ω_fx (natListToFx B J a)
    let fb := bluesteinDFTFixed B ω_fx (natListToFx B J b)
    let fprod := (List.range J).map fun k => fxMul B (fa.getD k (0, 0)) (fb.getD k (0, 0))
    let res := bluesteinIDFTFixed B s ω_fx fprod
    ∀ m < J,
      round (toComplex B (res.getD m (0, 0))).re = (polyMulNatCoeff a b m : ℤ) := by
  intro J p ω_fx fa fb fprod res m hm
  have hJ_pos : 0 < J := by positivity
  have hJ_ge4 : (4 : ℝ) ≤ (J : ℝ) := by
    have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    exact_mod_cast this
  set S : ℝ := (2 : ℝ) ^ B
  have hS_pos : 0 < S := by positivity
  have hPrec_r : (1048576 : ℝ) * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
    have hnat : ((2 ^ 20 * (2 ^ s) ^ 4 * (A + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by
      exact_mod_cast hPrec
    push_cast at hnat
    simpa [J, S] using hnat
  set ε : ℝ := 49 / S
  have hε_nn : 0 ≤ ε := by positivity
  have hω_err : ‖toComplex B ω_fx - omega J‖ ≤ ε :=
    norm_toComplex_halfAngleFixed_sub_omega hB hs
  have hω_conj_err : ‖toComplex B (fxConj ω_fx) - (omega J)⁻¹‖ ≤ ε := by
    rw [toComplex_fxConj, omega_inv_eq_conj, ← map_sub, Complex.norm_conj]
    exact hω_err
  set E_ch : ℝ := 10 * (J : ℝ) ^ 2 * (2 * ε + 2 / S)
  have hE_eq : E_ch = 1000 * (J : ℝ) ^ 2 / S := by dsimp only [E_ch, ε]; ring
  have hEnn : 0 ≤ E_ch := by rw [hE_eq]; positivity
  have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hJA_ge4 : (4 : ℝ) ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith only [hA_nn]
    have h2 : (16 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ_ge4]
    nlinarith only [h1, h2]
  have hsmall2 : E_ch ≤ 1 / 1000 := by
    rw [hE_eq, div_le_iff₀ hS_pos]
    have h1 : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
      have hJ2 : (0 : ℝ) ≤ (J : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hJA_ge4, hJ2]
    nlinarith only [hPrec_r, h1]
  have hsmall2_1 : E_ch ≤ 1 := by linarith only [hsmall2]
  have h62 : 64 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch < 1 / 2 := by
    rw [hE_eq]
    have hnum : 64 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * (1000 * (J : ℝ) ^ 2 / S) =
        (64000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) / S := by ring
    rw [hnum, div_lt_iff₀ hS_pos]
    have hpos : (0 : ℝ) < (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by positivity
    nlinarith only [hPrec_r, hpos]
  -- Exact complex sequences `aC, bC : ℕ → ℂ`
  let aC : ℕ → ℂ := fun j => if j < a.length then ((a.getD j 0 : ℕ) : ℂ) else 0
  let bC : ℕ → ℂ := fun j => if j < b.length then ((b.getD j 0 : ℕ) : ℂ) else 0
  have haC_eq : ∀ j < J, toComplex B ((natListToFx B J a).getD j (0, 0)) = aC j := by
    intro j hj
    rw [toComplex_natListToFx B J a hj]
    dsimp only [aC]
    by_cases hja : j < a.length
    · simp [hja]
    · simp only [hja, ↓reduceIte]
      have hnone : a[j]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, hnone]
  have hbC_eq : ∀ j < J, toComplex B ((natListToFx B J b).getD j (0, 0)) = bC j := by
    intro j hj
    rw [toComplex_natListToFx B J b hj]
    dsimp only [bC]
    by_cases hjb : j < b.length
    · simp [hjb]
    · simp only [hjb, ↓reduceIte]
      have hnone : b[j]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, hnone]
  have ha_norm : ∀ j < J, ‖toComplex B ((natListToFx B J a).getD j (0, 0))‖ ≤ (A : ℝ) := by
    intro j hj
    rw [haC_eq j hj]
    dsimp only [aC]
    split_ifs with hja
    · rw [Complex.norm_natCast]; exact_mod_cast ha_val j hja
    · simp [hA_nn]
  have hb_norm : ∀ j < J, ‖toComplex B ((natListToFx B J b).getD j (0, 0))‖ ≤ (A : ℝ) := by
    intro j hj
    rw [hbC_eq j hj]
    dsimp only [bC]
    split_ifs with hjb
    · rw [Complex.norm_natCast]; exact_mod_cast hb_val j hjb
    · simp [hA_nn]
  -- Forward DFT error for `fa` and `fb`
  have hfa_err : ∀ k < J, ‖toComplex B (fa.getD k (0, 0)) - dft J aC k‖ ≤
      10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch := by
    intro k hk
    have h1 := bluesteinDFTFixed_error_le hJ_pos (norm_omega J) (omega_ne_zero J) hε_nn hω_err
      hsmall2_1 (natListToFx B J a) (by simp [natListToFx]) hA_nn ha_norm hk
    have hsum : ∑ j ∈ Finset.range J, toComplex B ((natListToFx B J a).getD j (0, 0)) * (omega J) ^ (j * k) =
        dft J aC k := by
      unfold dft; refine Finset.sum_congr rfl fun j hj => ?_
      rw [haC_eq j (Finset.mem_range.mp hj)]
    rw [hsum] at h1; exact h1
  have hfb_err : ∀ k < J, ‖toComplex B (fb.getD k (0, 0)) - dft J bC k‖ ≤
      10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch := by
    intro k hk
    have h1 := bluesteinDFTFixed_error_le hJ_pos (norm_omega J) (omega_ne_zero J) hε_nn hω_err
      hsmall2_1 (natListToFx B J b) (by simp [natListToFx]) hA_nn hb_norm hk
    have hsum : ∑ j ∈ Finset.range J, toComplex B ((natListToFx B J b).getD j (0, 0)) * (omega J) ^ (j * k) =
        dft J bC k := by
      unfold dft; refine Finset.sum_congr rfl fun j hj => ?_
      rw [hbC_eq j (Finset.mem_range.mp hj)]
    rw [hsum] at h1; exact h1
  have hdft_norm : ∀ (f : ℕ → ℂ), (∀ j < J, ‖f j‖ ≤ (A : ℝ)) → ∀ k, ‖dft J f k‖ ≤ (J : ℝ) * (A : ℝ) := by
    intro f hf k
    unfold dft
    calc ‖∑ j ∈ Finset.range J, f j * (omega J) ^ (j * k)‖
        ≤ ∑ j ∈ Finset.range J, ‖f j * (omega J) ^ (j * k)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, (A : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one]
          exact hf j (Finset.mem_range.mp hj)
      _ = (J : ℝ) * (A : ℝ) := by simp
  have hdft_a_norm : ∀ k, ‖dft J aC k‖ ≤ (J : ℝ) * (A : ℝ) :=
    hdft_norm aC fun j hj => by rw [← haC_eq j hj]; exact ha_norm j hj
  have hdft_b_norm : ∀ k, ‖dft J bC k‖ ≤ (J : ℝ) * (A : ℝ) :=
    hdft_norm bC fun j hj => by rw [← hbC_eq j hj]; exact hb_norm j hj
  -- Pointwise product error for `fprod`
  have hfprod_err : ∀ k < J,
      ‖toComplex B (fprod.getD k (0, 0)) - dft J aC k * dft J bC k‖ ≤
        31 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by
    intro k hk
    have hget : fprod.getD k (0, 0) = fxMul B (fa.getD k (0, 0)) (fb.getD k (0, 0)) := by
      simp [fprod, List.getD_eq_getElem?_getD, hk]
    rw [hget]
    have hfa_norm : ‖toComplex B (fa.getD k (0, 0))‖ ≤ 2 * (J : ℝ) * ((A : ℝ) + 1) := by
      have h1 := norm_sub_norm_le (toComplex B (fa.getD k (0, 0))) (dft J aC k)
      have h2 := hfa_err k hk
      have h3 := hdft_a_norm k
      have h2' : 10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch ≤ (J : ℝ) * ((A : ℝ) + 1) := by
        have hnn : 0 ≤ (J : ℝ) * ((A : ℝ) + 1) := by positivity
        nlinarith only [hsmall2, hnn]
      have h3' : (J : ℝ) * (A : ℝ) ≤ (J : ℝ) * ((A : ℝ) + 1) := by nlinarith only [hJ_ge4]
      linarith only [h1, h2, h2', h3, h3']
    have hdecomp :
        toComplex B (fxMul B (fa.getD k (0, 0)) (fb.getD k (0, 0))) - dft J aC k * dft J bC k =
        (toComplex B (fxMul B (fa.getD k (0, 0)) (fb.getD k (0, 0))) -
          toComplex B (fa.getD k (0, 0)) * toComplex B (fb.getD k (0, 0))) +
        toComplex B (fa.getD k (0, 0)) * (toComplex B (fb.getD k (0, 0)) - dft J bC k) +
        (toComplex B (fa.getD k (0, 0)) - dft J aC k) * dft J bC k := by ring
    rw [hdecomp]
    have t1 : ‖toComplex B (fxMul B (fa.getD k (0, 0)) (fb.getD k (0, 0))) -
        toComplex B (fa.getD k (0, 0)) * toComplex B (fb.getD k (0, 0))‖ ≤ 2 / S :=
      norm_toComplex_fxMul_sub_le B (fa.getD k (0, 0)) (fb.getD k (0, 0))
    have t2 : ‖toComplex B (fa.getD k (0, 0)) * (toComplex B (fb.getD k (0, 0)) - dft J bC k)‖ ≤
        2 * (J : ℝ) * ((A : ℝ) + 1) * (10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch) := by
      rw [norm_mul]
      exact mul_le_mul hfa_norm (hfb_err k hk) (norm_nonneg _) (by positivity)
    have t3 : ‖(toComplex B (fa.getD k (0, 0)) - dft J aC k) * dft J bC k‖ ≤
        (10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch) * ((J : ℝ) * (A : ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul (hfa_err k hk) (hdft_b_norm k) (norm_nonneg _) (by positivity)
    have hδ_le : 2 / S ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by
      rw [hE_eq]
      have h1 : (2 : ℝ) ≤ 1000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have hJ2 : (16 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ_ge4]
        nlinarith only [hJA_ge4, hJ2]
      have h2 : (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * (1000 * (J : ℝ) ^ 2 / S) =
          (1000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) / S := by ring
      rw [h2]; exact div_le_div_of_nonneg_right h1 hS_pos.le
    have hJA_nn : (0 : ℝ) ≤ (J : ℝ) * ((A : ℝ) + 1) := by nlinarith only [hJ_ge4, hA_nn]
    have ht1 : 2 / S ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := hδ_le
    have ht2 : 2 * (J : ℝ) * ((A : ℝ) + 1) * (10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch) =
        20 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by ring
    have ht3 : (10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch) * ((J : ℝ) * (A : ℝ)) ≤
        10 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by
      have hA1 : (J : ℝ) * (A : ℝ) ≤ (J : ℝ) * ((A : ℝ) + 1) := by nlinarith only [hJ_ge4]
      have hfac : 0 ≤ 10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch := by nlinarith only [hJA_nn, hEnn]
      have hmul := mul_le_mul_of_nonneg_left hA1 hfac
      linarith only [hmul]
    refine le_trans (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    linarith only [t1, t2, t3, ht1, ht2, ht3]
  have hfprod_norm : ∀ k < J, ‖toComplex B (fprod.getD k (0, 0))‖ ≤ 2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
    intro k hk
    have h1 := norm_sub_norm_le (toComplex B (fprod.getD k (0, 0))) (dft J aC k * dft J bC k)
    have h2 := hfprod_err k hk
    have h3 : ‖dft J aC k * dft J bC k‖ ≤ (J : ℝ) ^ 2 * (A : ℝ) ^ 2 := by
      rw [norm_mul]
      have ha' := hdft_a_norm k
      have hb' := hdft_b_norm k
      calc ‖dft J aC k‖ * ‖dft J bC k‖ ≤ ((J : ℝ) * (A : ℝ)) * ((J : ℝ) * (A : ℝ)) :=
            mul_le_mul ha' hb' (norm_nonneg _) (by positivity)
        _ = (J : ℝ) ^ 2 * (A : ℝ) ^ 2 := by ring
    have h3' : (J : ℝ) ^ 2 * (A : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
      have hJ2 : (0 : ℝ) ≤ (J : ℝ) ^ 2 := sq_nonneg _
      have hA2 : (A : ℝ) ^ 2 ≤ ((A : ℝ) + 1) ^ 2 := by nlinarith only [hA_nn]
      exact mul_le_mul_of_nonneg_left hA2 hJ2
    have h2' : 31 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by positivity
      nlinarith only [hsmall2, hnn]
    linarith only [h1, h2, h3, h3', h2']
  -- Inverse DFT error: `bluesteinDFTFixed B (fxConj ω_fx) fprod` divided by `J = 2^s`
  set rawInv := bluesteinDFTFixed B (fxConj ω_fx) fprod
  have hrawInv_len : rawInv.length = J := by simp [rawInv, bluesteinDFTFixed_length, fprod]
  have hrawInv_err :
      ‖toComplex B (rawInv.getD m (0, 0)) -
        ∑ k ∈ Finset.range J, toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)‖ ≤
      10 * (J : ℝ) * (2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 + 1) * E_ch :=
    bluesteinDFTFixed_error_le hJ_pos
      (by rw [norm_inv, norm_omega, inv_one]) (inv_ne_zero (omega_ne_zero J))
      hε_nn hω_conj_err hsmall2_1 fprod (by simp [fprod]) (by positivity) hfprod_norm hm
  -- Scaling down by `2^s = J` via `intDivPow2 s`
  have hres_get : res.getD m (0, 0) =
      (intDivPow2 s (rawInv.getD m (0, 0)).1, intDivPow2 s (rawInv.getD m (0, 0)).2) := by
    simp [res, bluesteinIDFTFixed, rawInv, List.getD_eq_getElem?_getD, hrawInv_len, hm]
  have hscale_err :
      ‖toComplex B (res.getD m (0, 0)) - ((J : ℂ)⁻¹) * toComplex B (rawInv.getD m (0, 0))‖ ≤
        2 / S := by
    rw [hres_get]
    set r := rawInv.getD m (0, 0)
    set z1 := toComplex B (intDivPow2 s r.1, intDivPow2 s r.2)
    set z2 := ((J : ℂ)⁻¹) * toComplex B r
    have hJ_r : (J : ℝ) = (2 : ℝ) ^ s := by simp [J]
    have hJ_ne : (J : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hJ_pos
    have hre2 : z2.re = ((r.1 : ℝ) / (2 : ℝ) ^ s) / S := by
      dsimp only [z2]
      have hinv : ((J : ℂ)⁻¹) = (((J : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        toComplex_re, hJ_r]
      ring
    have him2 : z2.im = ((r.2 : ℝ) / (2 : ℝ) ^ s) / S := by
      dsimp only [z2]
      have hinv : ((J : ℂ)⁻¹) = (((J : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        toComplex_im, hJ_r]
      ring
    have hdiff : z1 - z2 = (((z1 - z2).re : ℝ) : ℂ) + (((z1 - z2).im : ℝ) : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [hdiff]
    calc ‖(((z1 - z2).re : ℝ) : ℂ) + (((z1 - z2).im : ℝ) : ℂ) * Complex.I‖
        ≤ |(z1 - z2).re| + |(z1 - z2).im| := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]; simp
      _ ≤ 1 / S + 1 / S := by
          have hre1 : z1.re = (intDivPow2 s r.1 : ℝ) / S := toComplex_re B _
          have him1 : z1.im = (intDivPow2 s r.2 : ℝ) / S := toComplex_im B _
          simp only [Complex.sub_re, Complex.sub_im, hre1, him1, hre2, him2,
            ← sub_div, abs_div, abs_of_pos hS_pos]
          exact add_le_add
            (div_le_div_of_nonneg_right (abs_intDivPow2_sub_le s r.1) hS_pos.le)
            (div_le_div_of_nonneg_right (abs_intDivPow2_sub_le s r.2) hS_pos.le)
      _ = 2 / S := by ring
  -- Combine with exact `idft J (fun k => dft J aC k * dft J bC k) m`
  have hidft_diff :
      ‖((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
        idft J (fun k => dft J aC k * dft J bC k) m‖ ≤
      31 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by
    unfold idft
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hJ_pos_r : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
    calc (J : ℝ)⁻¹ * ‖∑ k ∈ Finset.range J,
          (toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m) -
            dft J aC k * dft J bC k * ((omega J)⁻¹) ^ (m * k))‖
        ≤ (J : ℝ)⁻¹ * ∑ k ∈ Finset.range J,
          ‖toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m) -
            dft J aC k * dft J bC k * ((omega J)⁻¹) ^ (m * k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (J : ℝ)⁻¹ * ∑ _k ∈ Finset.range J, (31 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
          rw [mul_comm m k, ← sub_mul, norm_mul, norm_pow, norm_inv, norm_omega, inv_one, one_pow, mul_one]
          exact hfprod_err k (Finset.mem_range.mp hk)
      _ = 31 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [ne_of_gt hJ_pos_r]
  have hinv_total_err :
      ‖toComplex B (res.getD m (0, 0)) - idft J (fun k => dft J aC k * dft J bC k) m‖ < 1 / 2 := by
    have hJ_pos_r : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
    have hdecomp :
        toComplex B (res.getD m (0, 0)) - idft J (fun k => dft J aC k * dft J bC k) m =
        (toComplex B (res.getD m (0, 0)) - ((J : ℂ)⁻¹) * toComplex B (rawInv.getD m (0, 0))) +
        ((J : ℂ)⁻¹) * (toComplex B (rawInv.getD m (0, 0)) -
          ∑ k ∈ Finset.range J, toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) +
        (((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J, toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
          idft J (fun k => dft J aC k * dft J bC k) m) := by ring
    rw [hdecomp]
    have hmid :
        ‖((J : ℂ)⁻¹) * (toComplex B (rawInv.getD m (0, 0)) -
          ∑ k ∈ Finset.range J, toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))‖ ≤
        10 * (2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 + 1) * E_ch := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (J : ℝ)⁻¹ * ‖toComplex B (rawInv.getD m (0, 0)) -
            ∑ k ∈ Finset.range J, toComplex B (fprod.getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)‖
          ≤ (J : ℝ)⁻¹ * (10 * (J : ℝ) * (2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 + 1) * E_ch) :=
            mul_le_mul_of_nonneg_left hrawInv_err (by positivity)
        _ = 10 * (2 * (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 + 1) * E_ch := by
            field_simp [ne_of_gt hJ_pos_r]
    have hδ_le : 2 / S ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * E_ch := by
      rw [hE_eq]
      have h1 : (2 : ℝ) ≤ 1000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have hJ2 : (16 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ_ge4]
        nlinarith only [hJA_ge4, hJ2]
      have h2 : (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 * (1000 * (J : ℝ) ^ 2 / S) =
          (1000 * (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2) / S := by ring
      rw [h2]; exact div_le_div_of_nonneg_right h1 hS_pos.le
    have h1le : (1 : ℝ) ≤ (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 := by linarith only [hJA_ge4]
    refine lt_of_le_of_lt (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    nlinarith only [hscale_err, hmid, hidft_diff, hδ_le, h1le, hEnn, h62]
  -- Exact IDFT equals `(polyMulNatCoeff a b m : ℤ)` via `idft_dft_mul_eq_conv`
  have hexact : idft J (fun k => dft J aC k * dft J bC k) m = ((polyMulNatCoeff a b m : ℤ) : ℂ) := by
    rw [idft_dft_mul_eq_conv hJ_pos h2P aC bC
      (fun j hj => by dsimp only [aC]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))])
      (fun j hj => by dsimp only [bC]; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]) hm]
    unfold polyMulNatCoeff
    push_cast
    rw [← Finset.sum_subset (Finset.range_mono ha_len) (fun i _ hnot => by
      have hi : a.length ≤ i := by simp only [Finset.mem_range] at hnot; omega
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [aC]; simp [show ¬ (i < a.length) by omega])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < a.length := Finset.mem_range.mp hi
    rw [← Finset.sum_subset (Finset.range_mono hb_len) (fun j _ hnot => by
      have hj : b.length ≤ j := by simp only [Finset.mem_range] at hnot; omega
      dsimp only [bC]; simp [show ¬ (j < b.length) by omega])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < b.length := Finset.mem_range.mp hj
    simp [aC, bC, hi_lt, hj_lt]
  rw [hexact] at hinv_total_err
  exact fixedPoint_round_exact hinv_total_err

/-! ### Exact Base-`2^{R_4}` Companion-Sum Carry Detection Spec (Lemma 8) -/

/-- `j`-th base-`2^R4` digit of `I`. -/
def carryDigit (R4 I j : ℕ) : ℕ := (I / (2 ^ R4) ^ j) % 2 ^ R4

/-- Sum of the first `L` base-`2^R4` digits of `I`. -/
def carryDigitSum (R4 L I : ℕ) : ℕ := ∑ j ∈ Finset.range L, carryDigit R4 I j

/-- Parity bit stream `[d_0 % 2, ..., d_{L-1} % 2]` of the first `L` base-`2^R4` digits of `I`. -/
def carryParities (R4 L I : ℕ) : List Bool :=
  (List.range L).map fun j => decide (carryDigit R4 I j % 2 = 1)

/-- Pure functional specification of Lemma 8 carry detector:
returns `(overflow, parities)` where `overflow = decide (carryDigitSum R4 L I ≠ E)`. -/
def carryDetectFn (p : ℕ × (ℕ × (ℕ × ℕ))) : Bool × List Bool :=
  (decide (carryDigitSum p.1 p.2.1 p.2.2.1 ≠ p.2.2.2), carryParities p.1 p.2.1 p.2.2.1)

/-- Auxiliary carry sequence `γ_0 = 0`, `γ_{j+1} = (C j + γ j) / 2^R4`. -/
private def carrySeq (R4 : ℕ) (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (C j + carrySeq R4 C j) / 2 ^ R4

/-- **Lemma 8 Exactness Theorem (`carryDetectFn_exact`):**
Given `R4 ≥ 1`, `C : ℕ → ℕ`, `I = ∑_{j < L} C j * (2^R4)^j`, and companion sum `E = ∑_{j < L} C j`:
1. `overflow = false ↔ ∀ j < L, C j < 2 ^ R4`;
2. if `overflow = false`, then for every `j < L`, `C j < 2 ^ R4` and the `j`-th emitted parity
   bit equals `decide (C j % 2 = 1)` identically! -/
theorem carryDetectFn_exact {R4 L : ℕ} (hR4 : 1 ≤ R4) (C : ℕ → ℕ) :
    let I := ∑ j ∈ Finset.range L, C j * (2 ^ R4) ^ j
    let E := ∑ j ∈ Finset.range L, C j
    let out := carryDetectFn (R4, (L, (I, E)))
    (out.1 = false ↔ ∀ j < L, C j < 2 ^ R4) ∧
    (out.1 = false → ∀ j < L,
      C j < 2 ^ R4 ∧ out.2[j]? = some (decide (C j % 2 = 1))) := by
  intro I E out
  set base := 2 ^ R4
  have hbase_pos : 0 < base := by positivity
  have hbase_ge2 : 2 ≤ base := by
    have : 2 ^ 1 ≤ 2 ^ R4 := Nat.pow_le_pow_right (by decide) hR4
    simpa [base] using this
  let γ : ℕ → ℕ := carrySeq R4 C
  let d' : ℕ → ℕ := fun j => (C j + γ j) % base
  have hstep : ∀ j < L, C j + γ j = d' j + base * γ (j + 1) := by
    intro j _
    dsimp only [d', γ, carrySeq]
    have := Nat.mod_add_div (C j + carrySeq R4 C j) base
    change C j + carrySeq R4 C j = (C j + carrySeq R4 C j) % base + base * ((C j + carrySeq R4 C j) / base)
    omega
  have hsplit : ∀ k ≤ L,
      I = (∑ j ∈ Finset.range k, d' j * base ^ j) +
        base ^ k * (γ k + ∑ r ∈ Finset.range (L - k), C (k + r) * base ^ r) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul,
        Nat.sub_zero, I, γ, carrySeq, base]
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      have hsub : L - k = (L - (k + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [add_zero, pow_zero, mul_one]
      have hshift : ∑ r ∈ Finset.range (L - (k + 1)), C (k + (r + 1)) * base ^ (r + 1) =
          base * ∑ r ∈ Finset.range (L - (k + 1)), C (k + 1 + r) * base ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hk1 : k + (r + 1) = k + 1 + r := by omega
        rw [hk1, pow_succ']; ring
      rw [hshift]
      have hst := hstep k (by omega)
      have hpow : base ^ (k + 1) = base ^ k * base := pow_succ base k
      rw [hpow]
      have hmid : γ k + (base * ∑ r ∈ Finset.range (L - (k + 1)), C (k + 1 + r) * base ^ r + C k) =
          d' k + base * (γ (k + 1) + ∑ r ∈ Finset.range (L - (k + 1)), C (k + 1 + r) * base ^ r) := by
        linarith only [hst]
      rw [hmid]; ring
  have hdig_eq : ∀ k < L, carryDigit R4 I k = d' k := by
    intro k hk
    have hlow_lt : ∑ j ∈ Finset.range k, d' j * base ^ j < base ^ k := by
      clear hsplit hstep
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hd_lt : d' m < base := Nat.mod_lt _ hbase_pos
        have h1 : d' m + 1 ≤ base := hd_lt
        have h2 : (d' m + 1) * base ^ m ≤ base * base ^ m := Nat.mul_le_mul_right _ h1
        have h3 : base * base ^ m = base ^ m * base := mul_comm _ _
        have hih := ih (by omega)
        linarith only [hih, h2, h3]
    have hI := hsplit k (le_of_lt hk)
    have hdiv : I / base ^ k = γ k + ∑ r ∈ Finset.range (L - k), C (k + r) * base ^ r := by
      rw [hI, mul_comm (base ^ k), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hlow_lt, zero_add]
    have hsub : L - k = (L - (k + 1)) + 1 := by omega
    rw [hsub, Finset.sum_range_succ'] at hdiv
    simp only [add_zero, pow_zero, mul_one] at hdiv
    have hshift : ∑ r ∈ Finset.range (L - (k + 1)), C (k + (r + 1)) * base ^ (r + 1) =
        (∑ r ∈ Finset.range (L - (k + 1)), C (k + 1 + r) * base ^ r) * base := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hk1 : k + (r + 1) = k + 1 + r := by omega
      rw [hk1, pow_succ]; ring
    rw [hshift] at hdiv
    unfold carryDigit
    change (I / base ^ k) % base = d' k
    rw [hdiv]
    have hre : γ k + ((∑ r ∈ Finset.range (L - (k + 1)), C (k + 1 + r) * base ^ r) * base + C k) =
        (C k + γ k) + (∑ r ∈ Finset.range (L - (k + 1)), C (k + 1 + r) * base ^ r) * base := by ring
    rw [hre, Nat.add_mul_mod_self_right]
  have hsum_id : E = carryDigitSum R4 L I + (base - 1) * (∑ j ∈ Finset.range L, γ j) + base * γ L := by
    have hsum_step : ∑ j ∈ Finset.range L, (C j + γ j) =
        ∑ j ∈ Finset.range L, (d' j + base * γ (j + 1)) :=
      Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mp hj)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
    have hd_sum : ∑ j ∈ Finset.range L, d' j = carryDigitSum R4 L I :=
      Finset.sum_congr rfl fun j hj => (hdig_eq j (Finset.mem_range.mp hj)).symm
    rw [hd_sum] at hsum_step
    have hshift : ∑ j ∈ Finset.range L, γ (j + 1) + γ 0 = ∑ j ∈ Finset.range L, γ j + γ L := by
      clear hsum_step hd_sum hdig_eq hsplit hstep
      induction L with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        omega
    have hγ0 : γ 0 = 0 := rfl
    rw [hγ0, add_zero] at hshift
    have hb1 : base = (base - 1) + 1 := by omega
    have hmul : base * ∑ j ∈ Finset.range L, γ (j + 1) =
        base * (∑ j ∈ Finset.range L, γ j + γ L) := by rw [hshift]
    have hexp : base * (∑ j ∈ Finset.range L, γ j + γ L) =
        (base - 1) * ∑ j ∈ Finset.range L, γ j + ∑ j ∈ Finset.range L, γ j + base * γ L := by
      calc base * (∑ j ∈ Finset.range L, γ j + γ L)
          = base * ∑ j ∈ Finset.range L, γ j + base * γ L := by ring
        _ = ((base - 1) + 1) * ∑ j ∈ Finset.range L, γ j + base * γ L := by rw [← hb1]
        _ = (base - 1) * ∑ j ∈ Finset.range L, γ j + ∑ j ∈ Finset.range L, γ j + base * γ L := by ring
    dsimp only [E]; omega
  have h_out1 : out.1 = false ↔ carryDigitSum R4 L I = E := by
    simp [out, carryDetectFn]
  have h_no_ovf : carryDigitSum R4 L I = E → γ L = 0 := by
    intro heq
    have hmul0 : base * γ L = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul0 with h | h
    · omega
    · exact h
  have h_all_lt_imp_γ0 : (∀ j < L, C j < base) → ∀ j ≤ L, γ j = 0 := by
    intro hlt j hj
    induction j with
    | zero => rfl
    | succ k ih =>
      have hk : k < L := by omega
      have ihk : carrySeq R4 C k = 0 := ih (by omega)
      change (C k + carrySeq R4 C k) / base = 0
      rw [ihk, add_zero]
      exact Nat.div_eq_of_lt (hlt k hk)
  have hd_sum_eq : ∑ j ∈ Finset.range L, d' j = carryDigitSum R4 L I :=
    Finset.sum_congr rfl fun j hj => (hdig_eq j (Finset.mem_range.mp hj)).symm
  have hiff : out.1 = false ↔ ∀ j < L, C j < 2 ^ R4 := by
    rw [h_out1]
    constructor
    · intro heq
      have hγL : γ L = 0 := h_no_ovf heq
      have hdet := PrimeMTM.exact_base_carry_detection hR4 C d' γ
        (fun j _ => Nat.mod_lt _ hbase_pos) rfl hγL hstep
      exact hdet.2.1.mp (hd_sum_eq.trans heq)
    · intro hall
      have hγ0_all := h_all_lt_imp_γ0 hall
      have hγL : γ L = 0 := hγ0_all L le_rfl
      have hdet := PrimeMTM.exact_base_carry_detection hR4 C d' γ
        (fun j _ => Nat.mod_lt _ hbase_pos) rfl hγL hstep
      exact hd_sum_eq.symm.trans (hdet.2.1.mpr hall)
  refine ⟨hiff, fun hfalse j hj => ?_⟩
  have heq : carryDigitSum R4 L I = E := h_out1.mp hfalse
  have hγL : γ L = 0 := h_no_ovf heq
  have hdet := PrimeMTM.exact_base_carry_detection hR4 C d' γ
    (fun j _ => Nat.mod_lt _ hbase_pos) rfl hγL hstep
  have hd_eq_E : ∑ j ∈ Finset.range L, d' j = ∑ j ∈ Finset.range L, C j := hd_sum_eq.trans heq
  have hClt := hdet.2.1.mp hd_eq_E j hj
  have hdEq := (hdet.2.2 hd_eq_E j hj).2
  refine ⟨hClt, ?_⟩
  simp only [out, carryDetectFn, carryParities, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, hdig_eq j hj, hdEq]

/-! ## Section 3: Polymorphic `StackProg` Helpers, Bit-Shifts & Linear-Time Kronecker Packing -/

/-- Generic register for `Bool`-stack `StackProg`s: `(slot1, slot2, loopFlag, extra)`. -/
private abbrev Genσ (S : Type) := Option Bool × Option Bool × Bool × S

private def genSl {S : Type} : Slot (Genσ S) Bool where
  get v := v.1
  set v o := (o, v.2)
  get_set _ _ := rfl
  set_set _ _ _ := rfl

private lemma storeWorkSpace_var {K : Type} [DecidableEq K] [Fintype K]
    {Γ : K → Type} {σ : Type} (k₀ k₁ : K) (v₁ v₂ : σ) (stk : ∀ k : K, List (Γ k)) :
    storeWorkSpace k₀ k₁ (⟨v₁, stk⟩ : Store Γ σ) = storeWorkSpace k₀ k₁ (⟨v₂, stk⟩ : Store Γ σ) := rfl

private lemma storeWorkSpace_update_eq {K : Type} [DecidableEq K] [Fintype K]
    {Γ : K → Type} {σ : Type} (k₀ k₁ k : K) (v : σ) (stk : ∀ j : K, List (Γ j)) (l : List (Γ k)) :
    storeWorkSpace k₀ k₁ (⟨v, Function.update stk k l⟩ : Store Γ σ) +
        (if k ≠ k₀ ∧ k ≠ k₁ then (stk k).length else 0) =
      storeWorkSpace k₀ k₁ (⟨v, stk⟩ : Store Γ σ) + (if k ≠ k₀ ∧ k ≠ k₁ then l.length else 0) := by
  unfold storeWorkSpace
  dsimp only
  by_cases hk : k ≠ k₀ ∧ k ≠ k₁
  · have hmem : k ∈ Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁) := by simp [hk]
    have h1 := Finset.add_sum_erase (Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁))
      (fun j => (Function.update stk k l j).length) hmem
    have h2 := Finset.add_sum_erase (Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁))
      (fun j => (stk j).length) hmem
    have heq :
        ∑ j ∈ (Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁)).erase k,
          (Function.update stk k l j).length =
        ∑ j ∈ (Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁)).erase k,
          (stk j).length := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self, heq] at h1
    split_ifs; omega
  · have heq :
        ∑ j ∈ Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁),
          (Function.update stk k l j).length =
        ∑ j ∈ Finset.univ.filter (fun j : K => j ≠ k₀ ∧ j ≠ k₁),
          (stk j).length := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := fun h => hk (h ▸ (Finset.mem_filter.mp hj).2)
      rw [Function.update_of_ne hjk]
    simp only [hk, ↓reduceIte, heq]

/-- Helper: `doubleBits` reverse push onto a stack. -/
private def dblPushStep {K : Type} [DecidableEq K] {S : Type} (src dst : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop src (fun v o => (o, v.2.1, o.isSome, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.push dst (fun _ => false)
        (.push dst (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, true, v.2.2.2)) .done)))
      (.load (fun v => (none, v.2.1, false, v.2.2.2)) .done))

private lemma dblPushLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ src dst : K) (hne : src ≠ dst)
    (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (s2 : Option Bool) (extra : S) (stk : K → List Bool)
    (l acc : List Bool) (hsrc : stk src = l) (hdst : stk dst = acc)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) + 2 * l.length ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (dblPushStep src dst)))
      ⟨(none, s2, true, extra), stk⟩ (2 * l.length + 3) 0 B
      ⟨(none, s2, false, extra),
        Function.update (Function.update stk src []) dst ((doubleBits l).reverse ++ acc)⟩ := by
  induction l generalizing stk acc with
  | nil =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, false, extra), stk⟩
    have hws0 : storeWorkSpace k₀ k₁ stIn ≤ B := by simpa [stIn] using hB
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, s2, true, extra)]; exact hws0
    have hrun : (dblPushStep src dst).run stIn = stOut := by
      dsimp only [dblPushStep, Action.run, stIn]
      simp only [hsrc, List.head?_nil, List.tail_nil, Option.isSome_none]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = src
      · subst hj; simp [Function.update, hsrc]
      · simp [Function.update, hj]
    have r1 : RunsWithin k₀ k₁ body (.act (dblPushStep src dst)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (dblPushStep src dst) stIn hws0 (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (dblPushStep src dst))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [Function.update, hdst, doubleBits]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd, hsrc]
      · simp [Function.update, hjd, hjs]
  | cons b bs ih =>
    let stk' := Function.update (Function.update stk src bs) dst (b :: false :: acc)
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk'⟩
    have hrun : (dblPushStep src dst).run stIn = stNext := by
      dsimp only [dblPushStep, Action.run, stIn]
      simp only [hsrc, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst hjd; simp [stk', Function.update, hne.symm, hdst]
      · by_cases hjs : j = src
        · subst hjs; simp [stk', Function.update, hjd]
        · simp [stk', Function.update, hjd, hjs]
    have hws_next : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn + 2 := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk bs
      have h2 := storeWorkSpace_update_eq k₀ k₁ dst stIn.var (Function.update stk src bs) (b :: false :: acc)
      have hmid_dst : Function.update stk src bs dst = acc := by simp [Function.update, hne.symm, hdst]
      rw [hsrc] at h1; rw [hmid_dst] at h2
      simp only [List.length_cons] at h1 h2
      change storeWorkSpace k₀ k₁ stNext + _ = _ at h2
      change _ = storeWorkSpace k₀ k₁ stIn + _ at h1
      split_ifs at h1 h2 <;> omega
    have hB0 : storeWorkSpace k₀ k₁ stIn + 2 * (bs.length + 1) ≤ B := by simpa [stIn] using hB
    have hB' : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk'⟩ : Store (fun _ => Bool) (Genσ S)) + 2 * bs.length ≤ B := by
      change storeWorkSpace k₀ k₁ stNext + 2 * bs.length ≤ B; omega
    have r1 : RunsWithin k₀ k₁ body (.act (dblPushStep src dst)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (dblPushStep src dst) stIn (by omega) (by rw [hrun]; omega)) hrun
    have rRest := ih stk' (b :: false :: acc) (by simp [stk', Function.update, hne]) (by simp [stk']) hB'
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst hjd
      simp only [Function.update_self, doubleBits, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd]
      · simp [stk', Function.update, hjd, hjs]

/-- Pop a `doubleBits l1 ++ [true, false] ++ l2` delimited prefix from `src` onto `dst` (as `l1.reverse`),
leaving `l2` on `src`. -/
private def popDelimStep {K : Type} [DecidableEq K] {S : Type} (src dst : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop src (fun v o => (v.1, o, v.2.2))
    (.pop src (fun v o => (o, none, !(v.2.1.getD true), v.2.2.2))
      (.branch (fun v => v.2.2.1)
        (.push dst (fun v => v.1.getD false) (.load (fun v => (none, none, true, v.2.2.2)) .done))
        (.load (fun v => (none, none, false, v.2.2.2)) .done)))

private lemma popDelimLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ src dst : K) (hne : src ≠ dst)
    (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (extra : S) (stk : K → List Bool)
    (l1 l2 acc : List Bool)
    (hsrc : stk src = doubleBits l1 ++ [true, false] ++ l2) (hdst : stk dst = acc)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, none, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) + l1.length ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (popDelimStep src dst)))
      ⟨(none, none, true, extra), stk⟩ (2 * l1.length + 3) 0 B
      ⟨(none, none, false, extra),
        Function.update (Function.update stk src l2) dst (l1.reverse ++ acc)⟩ := by
  induction l1 generalizing stk acc with
  | nil =>
    let stk' := Function.update stk src l2
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), stk'⟩
    have hrun : (popDelimStep src dst).run stIn = stOut := by
      dsimp only [popDelimStep, Action.run, stIn]
      simp only [hsrc, doubleBits, List.nil_append, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some, Bool.not_true, Function.update_self, Function.update_idem]
      rfl
    have hws' : storeWorkSpace k₀ k₁ stOut ≤ storeWorkSpace k₀ k₁ stIn := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk l2
      rw [hsrc] at h1
      change storeWorkSpace k₀ k₁ ⟨stOut.var, Function.update stk src l2⟩ ≤ storeWorkSpace k₀ k₁ ⟨stIn.var, stk⟩
      rw [storeWorkSpace_var k₀ k₁ stOut.var stIn.var]
      simp only [doubleBits, List.nil_append, List.cons_append, List.length_cons] at h1
      split_ifs at h1 <;> omega
    have hB0 : storeWorkSpace k₀ k₁ stIn ≤ B := by simpa [stIn] using hB
    have r1 : RunsWithin k₀ k₁ body (.act (popDelimStep src dst)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (popDelimStep src dst) stIn hB0 (by rw [hrun]; omega)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (popDelimStep src dst))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by omega)
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [stk', Function.update, hne.symm, hdst]
    · simp [stk', Function.update, hjd]
  | cons b bs ih =>
    let stk' := Function.update (Function.update stk src (doubleBits bs ++ [true, false] ++ l2)) dst (b :: acc)
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk'⟩
    have hrun : (popDelimStep src dst).run stIn = stNext := by
      dsimp only [popDelimStep, Action.run, stIn]
      simp only [hsrc, doubleBits, List.cons_append, List.head?_cons, List.tail_cons,
        Option.getD_some, Bool.not_false, Function.update_self, Function.update_idem]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst hjd; simp [stk', Function.update, hne.symm, hdst]
      · simp [stk', Function.update, hjd]
    have hws_next : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn + 1 := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk (doubleBits bs ++ [true, false] ++ l2)
      have h2 := storeWorkSpace_update_eq k₀ k₁ dst stIn.var
        (Function.update stk src (doubleBits bs ++ [true, false] ++ l2)) (b :: acc)
      have hmid_dst : Function.update stk src (doubleBits bs ++ [true, false] ++ l2) dst = acc := by
        simp [Function.update, hne.symm, hdst]
      rw [hsrc] at h1; rw [hmid_dst] at h2
      simp only [doubleBits, List.cons_append, List.length_cons] at h1 h2
      change storeWorkSpace k₀ k₁ stNext + _ = _ at h2
      change _ = storeWorkSpace k₀ k₁ stIn + _ at h1
      split_ifs at h1 h2 <;> omega
    have hB0 : storeWorkSpace k₀ k₁ stIn + (bs.length + 1) ≤ B := by simpa [stIn] using hB
    have hB' : storeWorkSpace k₀ k₁ (⟨(none, none, true, extra), stk'⟩ : Store (fun _ => Bool) (Genσ S)) + bs.length ≤ B := by
      change storeWorkSpace k₀ k₁ stNext + bs.length ≤ B; omega
    have r1 : RunsWithin k₀ k₁ body (.act (popDelimStep src dst)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (popDelimStep src dst) stIn (by omega) (by rw [hrun]; omega)) hrun
    have rRest := ih stk' (b :: acc) (by simp [stk', Function.update, hne]) (by simp [stk']) hB'
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [Function.update, List.reverse_cons, List.append_assoc]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd]
      · simp [stk', Function.update, hjd, hjs]

/-- Strip leading `false` bits from `kRes` (preserving all other stacks and `extra`). -/
private def stripLeadStep {K : Type} [DecidableEq K] {S : Type} (kRes : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .peek kRes (fun v o => (o, none, o == some false, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.pop kRes (fun v _ => (none, none, true, v.2.2.2)) .done)
      (.load (fun v => (none, none, false, v.2.2.2)) .done))

private lemma stripLeadLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ kRes : K) (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (extra : S) (stk : K → List Bool) (l : List Bool) (hres : stk kRes = l)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, none, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (stripLeadStep kRes)))
      ⟨(none, none, true, extra), stk⟩ (2 * l.length + 3) 0 B
      ⟨(none, none, false, extra), Function.update stk kRes (stripLeadingFalse l)⟩ := by
  induction l generalizing stk with
  | nil =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), stk⟩
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, none, true, extra)]; exact hB
    have hrun : (stripLeadStep kRes).run stIn = stOut := by
      dsimp only [stripLeadStep, Action.run, stIn]; simp only [hres, List.head?_nil]; rfl
    have r1 : RunsWithin k₀ k₁ body (.act (stripLeadStep kRes)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (stripLeadStep kRes) stIn hB (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (stripLeadStep kRes))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hj : j = kRes
    · subst hj; simp [Function.update, hres, stripLeadingFalse]
    · simp [Function.update, hj]
  | cons b bs ih =>
    cases b with
    | true =>
      let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
      let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), stk⟩
      have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, none, true, extra)]; exact hB
      have hrun : (stripLeadStep kRes).run stIn = stOut := by
        dsimp only [stripLeadStep, Action.run, stIn]; simp only [hres, List.head?_cons]; rfl
      have r1 : RunsWithin k₀ k₁ body (.act (stripLeadStep kRes)) stIn 1 0 B stOut :=
        runsWithin_congr_end (RunsWithin.act_le (stripLeadStep kRes) stIn hB (hrun ▸ hwsOut)) hrun
      have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (stripLeadStep kRes))) stOut 1 0 B stOut :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = kRes
      · subst hj; simp [Function.update, hres, stripLeadingFalse]
      · simp [Function.update, hj]
    | false =>
      let stk' := Function.update stk kRes bs
      let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
      let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk'⟩
      have hrun : (stripLeadStep kRes).run stIn = stNext := by
        dsimp only [stripLeadStep, Action.run, stIn]
        simp only [hres, List.head?_cons, beq_self_eq_true, List.tail_cons]
        rfl
      have hws' : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn := by
        have h1 := storeWorkSpace_update_eq k₀ k₁ kRes stIn.var stk bs
        rw [hres] at h1
        change storeWorkSpace k₀ k₁ stNext + _ = storeWorkSpace k₀ k₁ stIn + _ at h1
        simp only [List.length_cons] at h1
        split_ifs at h1 <;> omega
      have hB' : storeWorkSpace k₀ k₁ stNext ≤ B := le_trans hws' hB
      have r1 : RunsWithin k₀ k₁ body (.act (stripLeadStep kRes)) stIn 1 0 B stNext :=
        runsWithin_congr_end (RunsWithin.act_le (stripLeadStep kRes) stIn hB (hrun ▸ hB')) hrun
      have rRest := ih stk' (by simp [stk']) hB'
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = kRes
      · subst hj; simp [Function.update, stripLeadingFalse]
      · simp [stk', Function.update, hj]

/-- Binary-to-unary converter `StackProg`: converts MSB-first bits on `kBin` into `List.replicate n false`
on `kCnt` (starting with `kCnt = kTmp = []`) in `O(n + |l|)` steps and `+ 2 * n` working space! -/
private def b2uDoubleStep {K : Type} [DecidableEq K] {S : Type} (kCnt kTmp : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop kCnt (fun v o => (o, v.2.1, o.isSome, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.push kTmp (fun _ => false)
        (.push kTmp (fun _ => false)
          (.load (fun v => (none, v.2.1, true, v.2.2.2)) .done)))
      (.load (fun v => (none, v.2.1, false, v.2.2.2)) .done))

private def b2uProg {K : Type} [DecidableEq K] {S : Type} (kBin kCnt kTmp : K) :
    Prog Unit (fun _ : K => Bool) (Genσ S) :=
  let popBin : Action (fun _ : K => Bool) (Genσ S) :=
    .pop kBin (fun v o => (none, o, o.isSome, v.2.2.2)) .done
  let iterBody : Prog Unit (fun _ : K => Bool) (Genσ S) :=
    .seq (.loop (fun v => v.2.2.1) (.act (b2uDoubleStep kCnt kTmp)))
    (.seq (transferMapStackProg kTmp kCnt _root_.id genSl)
    (.seq (.act (.branch (fun v => v.2.1.getD false) (.push kCnt (fun _ => false) .done) .done))
          (.act popBin)))
  .seq (.act popBin)
  (.seq (.loop (fun v => v.2.2.1) iterBody)
        (.act (.load (fun v => (none, none, false, v.2.2.2)) .done)))

private lemma dblPushStep_noPush {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : dst ≠ k) :
    (dblPushStep (S := S) src dst).noPush k :=
  ⟨⟨h, h, trivial⟩, trivial⟩

private lemma dblPushStep_noPop {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : src ≠ k) :
    (dblPushStep (S := S) src dst).noPop k :=
  ⟨h, trivial, trivial⟩

private lemma popDelimStep_noPush {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : dst ≠ k) :
    (popDelimStep (S := S) src dst).noPush k :=
  ⟨⟨h, trivial⟩, trivial⟩

private lemma popDelimStep_noPop {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : src ≠ k) :
    (popDelimStep (S := S) src dst).noPop k :=
  ⟨h, h, trivial, trivial⟩

private lemma stripLeadStep_noPush {K : Type} [DecidableEq K] {S : Type} (src k : K) :
    (stripLeadStep (S := S) src).noPush k :=
  ⟨trivial, trivial⟩

private lemma stripLeadStep_noPop {K : Type} [DecidableEq K] {S : Type} (src k : K) (h : src ≠ k) :
    (stripLeadStep (S := S) src).noPop k :=
  ⟨⟨h, trivial⟩, trivial⟩

private lemma b2uProg_noPush {K : Type} [DecidableEq K] {S : Type} (kBin kCnt kTmp k : K)
    (hCnt : kCnt ≠ k) (hTmp : kTmp ≠ k) :
    (b2uProg (S := S) kBin kCnt kTmp).noPush k :=
  ⟨trivial, ⟨⟨⟨⟨hTmp, hTmp, trivial⟩, trivial⟩,
    ⟨transferMapStackProg_noPush _ _ _ hCnt _ _, ⟨⟨⟨hCnt, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩

private lemma b2uProg_noPop {K : Type} [DecidableEq K] {S : Type} (kBin kCnt kTmp k : K)
    (hBin : kBin ≠ k) (hCnt : kCnt ≠ k) (hTmp : kTmp ≠ k) :
    (b2uProg (S := S) kBin kCnt kTmp).noPop k :=
  ⟨⟨hBin, trivial⟩, ⟨⟨⟨hCnt, trivial, trivial⟩,
    ⟨transferMapStackProg_noPop _ _ _ hTmp _ _, ⟨⟨trivial, trivial⟩, ⟨hBin, trivial⟩⟩⟩⟩, trivial⟩⟩

private lemma b2uDoubleLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ kCnt kTmp : K) (hne : kCnt ≠ kTmp)
    (hCnt0 : kCnt ≠ k₀) (hCnt1 : kCnt ≠ k₁) (hTmp0 : kTmp ≠ k₀) (hTmp1 : kTmp ≠ k₁)
    (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (s2 : Option Bool) (extra : S) (stk : K → List Bool)
    (m a : ℕ) (hcnt : stk kCnt = List.replicate m false) (htmp : stk kTmp = List.replicate a false)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) + m ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (b2uDoubleStep kCnt kTmp)))
      ⟨(none, s2, true, extra), stk⟩ (2 * m + 3) 0 B
      ⟨(none, s2, false, extra),
        Function.update (Function.update stk kCnt []) kTmp (List.replicate (2 * m + a) false)⟩ := by
  induction m generalizing stk a with
  | zero =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, false, extra), stk⟩
    have hws0 : storeWorkSpace k₀ k₁ stIn ≤ B := by simpa [stIn] using hB
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, s2, true, extra)]; exact hws0
    have hrun : (b2uDoubleStep kCnt kTmp).run stIn = stOut := by
      dsimp only [b2uDoubleStep, Action.run, stIn]
      simp only [hcnt, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = kCnt
      · subst hj; simp [Function.update, hcnt]
      · simp [Function.update, hj]
    have r1 : RunsWithin k₀ k₁ body (.act (b2uDoubleStep kCnt kTmp)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (b2uDoubleStep kCnt kTmp) stIn hws0 (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (b2uDoubleStep kCnt kTmp))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hjt : j = kTmp
    · subst hjt; simp [Function.update, htmp]
    · by_cases hjc : j = kCnt
      · subst hjc; simp [Function.update, hjt, hcnt]
      · simp [Function.update, hjt, hjc]
  | succ m ih =>
    let stk' := Function.update (Function.update stk kCnt (List.replicate m false)) kTmp (List.replicate (a + 2) false)
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk'⟩
    have hrun : (b2uDoubleStep kCnt kTmp).run stIn = stNext := by
      dsimp only [b2uDoubleStep, Action.run, stIn]
      simp only [hcnt, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hjt : j = kTmp
      · subst hjt
        simp only [stk', Function.update_self, Function.update_of_ne hne.symm, htmp, List.replicate_succ]
      · by_cases hjc : j = kCnt
        · subst hjc; simp [stk', Function.update, hjt]
        · simp [stk', Function.update, hjt, hjc]
    have hws_next : storeWorkSpace k₀ k₁ stNext = storeWorkSpace k₀ k₁ stIn + 1 := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ kCnt stIn.var stk (List.replicate m false)
      have h2 := storeWorkSpace_update_eq k₀ k₁ kTmp stIn.var
        (Function.update stk kCnt (List.replicate m false)) (List.replicate (a + 2) false)
      have hmid_tmp : Function.update stk kCnt (List.replicate m false) kTmp = List.replicate a false := by
        simp [Function.update, hne.symm, htmp]
      rw [hcnt] at h1; rw [hmid_tmp] at h2
      simp only [List.length_replicate] at h1 h2
      change storeWorkSpace k₀ k₁ stNext + _ = _ at h2
      change _ = storeWorkSpace k₀ k₁ stIn + _ at h1
      split_ifs at h1 h2 with hc1 hc2 <;> [omega; exact absurd ⟨hTmp0, hTmp1⟩ hc2; exact absurd ⟨hCnt0, hCnt1⟩ hc1; exact absurd ⟨hCnt0, hCnt1⟩ hc1]
    have hB0 : storeWorkSpace k₀ k₁ stIn + (m + 1) ≤ B := hB
    have hB' : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk'⟩ : Store (fun _ => Bool) (Genσ S)) + m ≤ B := by
      change storeWorkSpace k₀ k₁ stNext + m ≤ B; omega
    have r1 : RunsWithin k₀ k₁ body (.act (b2uDoubleStep kCnt kTmp)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (b2uDoubleStep kCnt kTmp) stIn (by omega) (by rw [hrun]; omega)) hrun
    have rRest := ih stk' (a + 2) (by simp [stk', Function.update, hne]) (by simp [stk']) hB'
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hjt : j = kTmp
    · subst hjt
      simp only [Function.update_self, show 2 * m + (a + 2) = 2 * (m + 1) + a by omega]
    · by_cases hjc : j = kCnt
      · subst hjc; simp [Function.update, hjt]
      · simp [stk', Function.update, hjt, hjc]

private lemma b2uProg_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ kBin kCnt kTmp : K)
    (hBC : kBin ≠ kCnt) (hBT : kBin ≠ kTmp) (hCT : kCnt ≠ kTmp)
    (hBin0 : kBin ≠ k₀) (hBin1 : kBin ≠ k₁)
    (hCnt0 : kCnt ≠ k₀) (hCnt1 : kCnt ≠ k₁)
    (hTmp0 : kTmp ≠ k₀) (hTmp1 : kTmp ≠ k₁)
    (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (extra : S) (stk : K → List Bool) (l : List Bool)
    (hbin : stk kBin = l) (hcnt : stk kCnt = []) (htmp : stk kTmp = [])
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, none, false, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) +
        2 * bitsToNat l.reverse ≤ B) :
    RunsWithin k₀ k₁ body (b2uProg kBin kCnt kTmp)
      ⟨(none, none, false, extra), stk⟩ (24 * bitsToNat l.reverse + 14 * l.length + 4) 0 B
      ⟨(none, none, false, extra),
        Function.update (Function.update stk kBin []) kCnt (List.replicate (bitsToNat l.reverse) false)⟩ := by
  let popBin : Action (fun _ : K => Bool) (Genσ S) :=
    .pop kBin (fun v o => (none, o, o.isSome, v.2.2.2)) .done
  let iterBody : Prog Unit (fun _ : K => Bool) (Genσ S) :=
    .seq (.loop (fun v => v.2.2.1) (.act (b2uDoubleStep kCnt kTmp)))
    (.seq (transferMapStackProg kTmp kCnt _root_.id genSl)
    (.seq (.act (.branch (fun v => v.2.1.getD false) (.push kCnt (fun _ => false) .done) .done))
          (.act popBin)))
  have hloop : ∀ (bs : List Bool) (b0 : Bool) (m : ℕ) (stkb : K → List Bool),
      stkb kBin = bs → stkb kCnt = List.replicate m false → stkb kTmp = [] →
      let V := (2 * m + if b0 then 1 else 0) * 2 ^ bs.length + bitsToNat bs.reverse
      storeWorkSpace k₀ k₁ (⟨(none, some b0, true, extra), stkb⟩ : Store (fun _ => Bool) (Genσ S)) +
        2 * V ≤ B + m →
      RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) iterBody)
        ⟨(none, some b0, true, extra), stkb⟩ (24 * V - 12 * m + 14 * bs.length + 14) 0 B
        ⟨(none, none, false, extra),
          Function.update (Function.update stkb kBin []) kCnt (List.replicate V false)⟩ := by
    intro bs
    induction bs with
    | nil =>
      intro b0 m stkb hkb hkc hkt V hBb
      have hV_eq : V = 2 * m + if b0 then 1 else 0 := by simp [V]
      have hws0 : storeWorkSpace k₀ k₁ (⟨(none, some b0, true, extra), stkb⟩ : Store (fun _ => Bool) (Genσ S)) + m ≤ B := by
        omega
      let st0 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, true, extra), stkb⟩
      let stk1 := Function.update (Function.update stkb kCnt []) kTmp (List.replicate (2 * m) false)
      let st1 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, false, extra), stk1⟩
      have rDbl : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (b2uDoubleStep kCnt kTmp)))
          st0 (2 * m + 3) 0 B st1 := by
        have h := b2uDoubleLoop_spec k₀ k₁ kCnt kTmp hCT hCnt0 hCnt1 hTmp0 hTmp1 body (some b0) extra stkb m 0 hkc hkt B hws0
        simpa [stk1, st0, st1] using h
      let stk2 := Function.update stkb kCnt (List.replicate (2 * m) false)
      let st2 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, false, extra), stk2⟩
      have rTr : RunsWithin k₀ k₁ body (transferMapStackProg kTmp kCnt _root_.id genSl)
          st1 (4 * m + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kTmp kCnt hCT.symm _root_.id genSl st1
        have hcond : (kTmp ≠ k₀ ∧ kTmp ≠ k₁) ∨ kCnt = k₀ ∨ kCnt = k₁ := .inl ⟨hTmp0, hTmp1⟩
        have hlen : (st1.stk kTmp).length = 2 * m := by simp [st1, stk1]
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl rDbl.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; by_cases hjc : j = kCnt
        · subst hjc; simp [st1, stk1, stk2, Function.update, hCT, List.reverse_replicate]
        · by_cases hjt : j = kTmp
          · subst hjt; simp [stk2, Function.update, hjc, hkt]
          · simp [st1, stk1, stk2, Function.update, hjc, hjt]
      let stk3 := Function.update stkb kCnt (List.replicate V false)
      let st3 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, false, extra), stk3⟩
      have hws2 : storeWorkSpace k₀ k₁ st2 ≤ B := rTr.end_le_space
      have hws3 : storeWorkSpace k₀ k₁ st3 ≤ B := by
        have h1 := storeWorkSpace_update_eq k₀ k₁ kCnt st3.var stkb (List.replicate V false)
        rw [hkc] at h1
        rw [storeWorkSpace_var k₀ k₁ st3.var st0.var] at h1
        change storeWorkSpace k₀ k₁ st3 + _ = storeWorkSpace k₀ k₁ st0 + _ at h1
        simp only [List.length_replicate] at h1
        have h2 : storeWorkSpace k₀ k₁ st0 + 2 * V ≤ B + m := hBb
        split_ifs at h1 with hc
        · omega
        · exact absurd ⟨hCnt0, hCnt1⟩ hc
      have rBit : RunsWithin k₀ k₁ body
          (.act (.branch (fun v => v.2.1.getD false) (.push kCnt (fun _ => false) .done) .done))
          st2 1 0 B st3 := by
        let actBit : Action (fun _ : K => Bool) (Genσ S) :=
          .branch (fun v => v.2.1.getD false) (.push kCnt (fun _ => false) .done) .done
        have hrun : actBit.run st2 = st3 := by
          cases b0 with
          | false =>
            simp only [actBit, Action.run, st2, st3, stk2, stk3, hV_eq, Option.getD_some, Bool.false_eq_true, ↓reduceIte, add_zero]
          | true =>
            simp only [actBit, Action.run, st2, st3, stk2, stk3, hV_eq, Option.getD_some, ↓reduceIte]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j; by_cases hjc : j = kCnt
            · subst hjc; simp [Function.update, List.replicate_succ]
            · simp [Function.update, hjc]
        exact runsWithin_congr_end (RunsWithin.act_le actBit st2 hws2 (hrun ▸ hws3)) hrun
      let st4 : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), stk3⟩
      have hws4 : storeWorkSpace k₀ k₁ st4 ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, some b0, false, extra)]; exact hws3
      have rPop : RunsWithin k₀ k₁ body (.act popBin) st3 1 0 B st4 := by
        have hrun : popBin.run st3 = st4 := by
          dsimp only [popBin, Action.run, st3]
          have h3b : stk3 kBin = [] := by simp [stk3, hBC, hkb]
          simp only [h3b, List.head?_nil, List.tail_nil, Option.isSome_none]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext j; by_cases hjb : j = kBin
          · subst hjb; simp [Function.update, h3b]
          · simp [Function.update, hjb]
        exact runsWithin_congr_end (RunsWithin.act_le popBin st3 hws3 (hrun ▸ hws4)) hrun
      have rExit : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) iterBody) st4 1 0 B st4 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws4
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (rDbl.seq (rTr.seq (rBit.seq rPop))) rExit).mono
          (by omega) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hjc : j = kCnt
      · subst hjc; simp [stk3, Function.update]
      · by_cases hjb : j = kBin
        · subst hjb; simp [stk3, Function.update, hkb, hjc]
        · simp [stk3, Function.update, hjc, hjb]
    | cons b1 bs ih =>
      intro b0 m stkb hkb hkc hkt V hBb
      set m' := 2 * m + if b0 then 1 else 0
      have hV_eq : V = (2 * m' + if b1 then 1 else 0) * 2 ^ bs.length + bitsToNat bs.reverse := by
        simp only [V, m', List.length_cons, List.reverse_cons, bitsToNat_append, bitsToNat_cons,
          bitsToNat_nil, mul_zero, add_zero, List.length_reverse, pow_succ]
        ring
      have h1pow : 1 ≤ 2 ^ (bs.length + 1) := Nat.one_le_two_pow
      have hm'_le_V : m' ≤ V := by
        have h2 : m' * 1 ≤ m' * 2 ^ (bs.length + 1) := Nat.mul_le_mul_left m' h1pow
        have hVdef : V = m' * 2 ^ (bs.length + 1) + bitsToNat (b1 :: bs).reverse := rfl
        omega
      have hV_ge : 2 * m ≤ V := by dsimp only [m'] at hm'_le_V; omega
      have hws0 : storeWorkSpace k₀ k₁ (⟨(none, some b0, true, extra), stkb⟩ : Store (fun _ => Bool) (Genσ S)) + m ≤ B := by
        omega
      let st0 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, true, extra), stkb⟩
      let stk1 := Function.update (Function.update stkb kCnt []) kTmp (List.replicate (2 * m) false)
      let st1 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, false, extra), stk1⟩
      have rDbl : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (b2uDoubleStep kCnt kTmp)))
          st0 (2 * m + 3) 0 B st1 := by
        have h := b2uDoubleLoop_spec k₀ k₁ kCnt kTmp hCT hCnt0 hCnt1 hTmp0 hTmp1 body (some b0) extra stkb m 0 hkc hkt B hws0
        simpa [stk1, st0, st1] using h
      let stk2 := Function.update stkb kCnt (List.replicate (2 * m) false)
      let st2 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, false, extra), stk2⟩
      have rTr : RunsWithin k₀ k₁ body (transferMapStackProg kTmp kCnt _root_.id genSl)
          st1 (4 * m + 2) 0 B st2 := by
        have hr := transferMapStackProg_spec (k₀ := k₀) (k₁ := k₁) (body := body) kTmp kCnt hCT.symm _root_.id genSl st1
        have hcond : (kTmp ≠ k₀ ∧ kTmp ≠ k₁) ∨ kCnt = k₀ ∨ kCnt = k₁ := .inl ⟨hTmp0, hTmp1⟩
        have hlen : (st1.stk kTmp).length = 2 * m := by simp [st1, stk1]
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl rDbl.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; by_cases hjc : j = kCnt
        · subst hjc; simp [st1, stk1, stk2, Function.update, hCT, List.reverse_replicate]
        · by_cases hjt : j = kTmp
          · subst hjt; simp [stk2, Function.update, hjc, hkt]
          · simp [st1, stk1, stk2, Function.update, hjc, hjt]
      let stk3 := Function.update stkb kCnt (List.replicate m' false)
      let st3 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, false, extra), stk3⟩
      have hws3 : storeWorkSpace k₀ k₁ st3 + m = storeWorkSpace k₀ k₁ st0 + m' := by
        have h1 := storeWorkSpace_update_eq k₀ k₁ kCnt st3.var stkb (List.replicate m' false)
        rw [hkc] at h1
        change storeWorkSpace k₀ k₁ st3 + _ = _ at h1
        rw [storeWorkSpace_var k₀ k₁ st3.var st0.var] at h1
        simp only [List.length_replicate] at h1
        split_ifs at h1 with hc
        · exact h1
        · exact absurd ⟨hCnt0, hCnt1⟩ hc
      have hws3_le : storeWorkSpace k₀ k₁ st3 ≤ B := by
        have h1 : storeWorkSpace k₀ k₁ st0 + 2 * V ≤ B + m := hBb
        omega
      have rBit : RunsWithin k₀ k₁ body
          (.act (.branch (fun v => v.2.1.getD false) (.push kCnt (fun _ => false) .done) .done))
          st2 1 0 B st3 := by
        let actBit : Action (fun _ : K => Bool) (Genσ S) :=
          .branch (fun v => v.2.1.getD false) (.push kCnt (fun _ => false) .done) .done
        have hrun : actBit.run st2 = st3 := by
          cases b0 with
          | false =>
            simp only [actBit, Action.run, st2, st3, stk2, stk3, m', Option.getD_some, Bool.false_eq_true, ↓reduceIte, add_zero]
          | true =>
            simp only [actBit, Action.run, st2, st3, stk2, stk3, m', Option.getD_some, ↓reduceIte]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext j; by_cases hjc : j = kCnt
            · subst hjc; simp [Function.update, List.replicate_succ]
            · simp [Function.update, hjc]
        exact runsWithin_congr_end (RunsWithin.act_le actBit st2 rTr.end_le_space (hrun ▸ hws3_le)) hrun
      let stk4 := Function.update stk3 kBin bs
      let st4 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b1, true, extra), stk4⟩
      have hws4 : storeWorkSpace k₀ k₁ st4 + 1 = storeWorkSpace k₀ k₁ st3 := by
        have h1 := storeWorkSpace_update_eq k₀ k₁ kBin st4.var stk3 bs
        have h3b : stk3 kBin = b1 :: bs := by simp [stk3, hBC, hkb]
        rw [h3b] at h1
        rw [storeWorkSpace_var k₀ k₁ st4.var st3.var] at h1
        change storeWorkSpace k₀ k₁ st4 + _ = storeWorkSpace k₀ k₁ st3 + _ at h1
        simp only [List.length_cons] at h1
        split_ifs at h1 with hc
        · omega
        · exact absurd ⟨hBin0, hBin1⟩ hc
      have rPop : RunsWithin k₀ k₁ body (.act popBin) st3 1 0 B st4 := by
        have hrun : popBin.run st3 = st4 := by
          dsimp only [popBin, Action.run, st3]
          have h3b : stk3 kBin = b1 :: bs := by simp [stk3, hBC, hkb]
          simp only [h3b, List.head?_cons, List.tail_cons, Option.isSome_some]
          rfl
        exact runsWithin_congr_end (RunsWithin.act_le popBin st3 hws3_le (by rw [hrun]; omega)) hrun
      have hB4 : storeWorkSpace k₀ k₁ st4 + 2 * ((2 * m' + if b1 then 1 else 0) * 2 ^ bs.length + bitsToNat bs.reverse) ≤ B + m' := by
        rw [← hV_eq]
        have h1 : storeWorkSpace k₀ k₁ st0 + 2 * V ≤ B + m := hBb
        omega
      have rRest := ih b1 m' stk4 (by simp [stk4])
        (by simp [stk4, stk3, hBC.symm])
        (by simp [stk4, stk3, hBT.symm, hCT.symm, hkt]) hB4
      rw [← hV_eq] at rRest
      have hT_bound : (2 * m + 3) + (4 * m + 2) + 1 + 1 + (24 * V - 12 * m' + 14 * bs.length + 14) + 1 ≤
          24 * V - 12 * m + 14 * (b1 :: bs).length + 14 := by
        have hm'2 : 2 * m ≤ m' := by omega
        have h24V : 12 * m' ≤ 24 * V := by omega
        simp only [List.length_cons]
        omega
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (rDbl.seq (rTr.seq (rBit.seq rPop))) rRest).mono
          (by omega) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hjc : j = kCnt
      · subst hjc; simp [Function.update]
      · by_cases hjb : j = kBin
        · subst hjb; simp [Function.update, hjc]
        · simp [stk4, stk3, Function.update, hjc, hjb]
  cases l with
  | nil =>
    let st0 : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), stk⟩
    have hws0 : storeWorkSpace k₀ k₁ st0 ≤ B := by simpa [st0] using hB
    have rPop : RunsWithin k₀ k₁ body (.act popBin) st0 1 0 B st0 := by
      have hrun : popBin.run st0 = st0 := by
        dsimp only [popBin, Action.run, st0]
        simp only [hbin, List.head?_nil, List.tail_nil, Option.isSome_none]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; by_cases hj : j = kBin
        · subst hj; simp [Function.update, hbin]
        · simp [Function.update, hj]
      exact runsWithin_congr_end (RunsWithin.act_le popBin st0 hws0 (by rw [hrun]; exact hws0)) hrun
    have rLoop : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) iterBody) st0 1 0 B st0 :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hws0
    have rClr : RunsWithin k₀ k₁ body (.act (.load (fun v => (none, none, false, v.2.2.2)) .done)) st0 1 0 B st0 :=
      runsWithin_congr_end
        (RunsWithin.act_le (.load (fun v => (none, none, false, v.2.2.2)) .done) st0 hws0 hws0) rfl
    refine runsWithin_congr_end ((rPop.seq (rLoop.seq rClr)).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hjc : j = kCnt
    · subst hjc; simp [Function.update, hcnt]
    · by_cases hjb : j = kBin
      · subst hjb; simp [Function.update, hbin, hjc]
      · simp [Function.update, hjc, hjb]
  | cons b0 bs =>
    let st0 : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), stk⟩
    let stk1 := Function.update stk kBin bs
    let st1 : Store (fun _ => Bool) (Genσ S) := ⟨(none, some b0, true, extra), stk1⟩
    have hws0 : storeWorkSpace k₀ k₁ st0 ≤ B := by
      have : storeWorkSpace k₀ k₁ st0 + 2 * bitsToNat (b0 :: bs).reverse ≤ B := hB
      omega
    have hws1 : storeWorkSpace k₀ k₁ st1 + 1 = storeWorkSpace k₀ k₁ st0 := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ kBin st1.var stk bs
      rw [hbin] at h1
      rw [storeWorkSpace_var k₀ k₁ st1.var st0.var] at h1
      change storeWorkSpace k₀ k₁ st1 + _ = storeWorkSpace k₀ k₁ st0 + _ at h1
      simp only [List.length_cons] at h1
      split_ifs at h1 with hc
      · omega
      · exact absurd ⟨hBin0, hBin1⟩ hc
    have rPop : RunsWithin k₀ k₁ body (.act popBin) st0 1 0 B st1 := by
      have hrun : popBin.run st0 = st1 := by
        dsimp only [popBin, Action.run, st0]
        simp only [hbin, List.head?_cons, List.tail_cons, Option.isSome_some]
        rfl
      exact runsWithin_congr_end (RunsWithin.act_le popBin st0 hws0 (by rw [hrun]; omega)) hrun
    have hV_eq : bitsToNat (b0 :: bs).reverse = (if b0 then 1 else 0) * 2 ^ bs.length + bitsToNat bs.reverse := by
      simp only [List.reverse_cons, bitsToNat_append, bitsToNat_cons, bitsToNat_nil, mul_zero, add_zero,
        List.length_reverse]
      ring
    have hB1 : storeWorkSpace k₀ k₁ st1 + 2 * ((2 * 0 + if b0 then 1 else 0) * 2 ^ bs.length + bitsToNat bs.reverse) ≤ B + 0 := by
      simp only [mul_zero, zero_add]; rw [← hV_eq]
      have : storeWorkSpace k₀ k₁ st0 + 2 * bitsToNat (b0 :: bs).reverse ≤ B := hB
      omega
    have rLoop := hloop bs b0 0 stk1 (by simp [stk1])
      (by simp [stk1, hBC.symm, hcnt])
      (by simp [stk1, hBT.symm, htmp]) hB1
    simp only [mul_zero, zero_add, Nat.sub_zero] at rLoop
    rw [← hV_eq] at rLoop
    let stEnd : Store (fun _ => Bool) (Genσ S) :=
      ⟨(none, none, false, extra),
        Function.update (Function.update stk kBin []) kCnt (List.replicate (bitsToNat (b0 :: bs).reverse) false)⟩
    have hEnd_eq : (⟨(none, none, false, extra),
        Function.update (Function.update stk1 kBin []) kCnt (List.replicate (bitsToNat (b0 :: bs).reverse) false)⟩ :
        Store (fun _ => Bool) (Genσ S)) = stEnd := by
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hjc : j = kCnt
      · subst hjc; simp [Function.update]
      · by_cases hjb : j = kBin
        · subst hjb; simp [Function.update, hjc]
        · simp [stk1, Function.update, hjc, hjb]
    rw [hEnd_eq] at rLoop
    have rClr : RunsWithin k₀ k₁ body (.act (.load (fun v => (none, none, false, v.2.2.2)) .done))
        stEnd 1 0 B stEnd :=
      runsWithin_congr_end
        (RunsWithin.act_le (.load (fun v => (none, none, false, v.2.2.2)) .done) stEnd rLoop.end_le_space rLoop.end_le_space) rfl
    exact (rPop.seq (rLoop.seq rClr)).mono (by simp only [List.length_cons]; omega) (by simp) (by simp)

/-! ### `tmNatShiftL` (`(B, n) ↦ n * 2^B`) and `tmNatShiftR` (`(B, n) ↦ n / 2^B`) -/

private inductive ShK | kIn | kBin | kCnt | kTmp | kOut deriving DecidableEq
private instance : Fintype ShK where
  elems := {.kIn, .kBin, .kCnt, .kTmp, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def shΓ : ShK → Type := fun _ => Bool

private lemma sh_storeWorkSpace (st : Store shΓ (Genσ Unit)) :
    storeWorkSpace ShK.kIn ShK.kOut st =
      (st.stk .kBin).length + (st.stk .kCnt).length + (st.stk .kTmp).length := by
  have hfilt : (Finset.univ.filter (fun k : ShK => k ≠ ShK.kIn ∧ k ≠ ShK.kOut)) =
      {.kBin, .kCnt, .kTmp} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

/-- Linear-time left shift `(B, n) ↦ n * 2^B` in `O(B + |B| + |n| + 1)` time and space. -/
noncomputable def tmNatShiftL : TM2Spec nat2Enc natEnc (fun p => p.2 * 2 ^ p.1) := by
  let prog : Prog Unit shΓ (Genσ Unit) :=
    .seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ShK.kIn ShK.kBin)))
    (.seq (.act (.peek ShK.kIn (fun _ o => (none, none, o.isSome, ())) .done))
    (.cond (fun v => v.2.2.1)
      (.seq (.act (.load (fun _ => (none, none, false, ())) .done))
      (.seq (b2uProg ShK.kBin ShK.kCnt ShK.kTmp)
      (.seq (transferMapStackProg ShK.kIn ShK.kTmp _root_.id genSl)
      (.seq (transferMapStackProg ShK.kTmp ShK.kOut _root_.id genSl)
            (transferMapStackProg ShK.kCnt ShK.kOut _root_.id genSl)))))
      (clearStackProg ShK.kBin genSl))))
  refine TM2Spec.of_stackProg (K := ShK) (Γ := shΓ) (σ := Genσ Unit) (P := Unit)
    nat2Enc natEnc (fun p => p.2 * 2 ^ p.1) .kIn .kOut (none, none, false, ())
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩, ⟨trivial,
      ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
         ⟨⟨⟨by decide, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
         ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
          transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩,
       clearStackProg_noPush _ _ _⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩, ⟨trivial,
      ⟨⟨trivial, ⟨⟨⟨by decide, trivial⟩, ⟨⟨⟨by decide, ⟨trivial, trivial⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
         ⟨⟨trivial, trivial⟩, ⟨by decide, trivial⟩⟩⟩⟩, trivial⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
         ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
          transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩,
       clearStackProg_noPop _ _ (by decide) _⟩⟩⟩⟩)
    (fun p => 28 * p.1 + 20 * (natEnc p.1).length + 4 * (natEnc p.2).length + 24)
    0
    (fun p => 2 * p.1 + (natEnc p.1).length + (natEnc p.2).length + 2)
    (fun p => ?_)
  set lb := natEnc p.1
  set ln := natEnc p.2
  set W := 2 * p.1 + lb.length + ln.length + 2
  let s0 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => doubleBits lb ++ [true, false] ++ ln | _ => []⟩
  have hs0 : initStore ShK.kIn (none, none, false, ()) ((nat2Enc p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [nat2Enc, pairBitEnc, lb, ln]
  rw [hs0]
  let s1 : Store shΓ (Genσ Unit) := ⟨(none, none, true, ()), s0.stk⟩
  have hws0 : storeWorkSpace ShK.kIn ShK.kOut s0 ≤ W := by rw [sh_storeWorkSpace]; simp [s0]
  have rLoad : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s0 1 0 W s1 :=
    RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s0 hws0 hws0
  let s2 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => ln | .kBin => lb.reverse | _ => []⟩
  have rPop : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act (popDelimStep ShK.kIn ShK.kBin))) s1 (2 * lb.length + 3) 0 W s2 := by
    have hr := popDelimLoop_spec ShK.kIn ShK.kOut ShK.kIn ShK.kBin (by decide) (fun _ => prog)
      () s0.stk lb ln [] rfl rfl W (by rw [sh_storeWorkSpace]; simp [s0]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  by_cases hn : p.2 = 0
  · have hln : ln = [] := by simp [ln, hn, natEnc_zero]
    let actPeek : Action shΓ (Genσ Unit) := .peek ShK.kIn (fun _ o => (none, none, o.isSome, ())) .done
    have hrunP : actPeek.run s2 = s2 := by simp [actPeek, Action.run, s2, hln]
    have rPeek : RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.act actPeek) s2 1 0 W s2 :=
      runsWithin_congr_end (RunsWithin.act_le actPeek s2 rPop.end_le_space (hrunP ▸ rPop.end_le_space)) hrunP
    have rClr : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
        (clearStackProg ShK.kBin genSl) s2 (2 * lb.length + 2) 0 W
        (haltStore ShK.kOut (none, none, false, ()) ((natEnc (p.2 * 2 ^ p.1)).map (Equiv.refl Bool))) := by
      have hr := clearStackProg_spec (k₀ := ShK.kIn) (k₁ := ShK.kOut) (body := fun _ => prog) ShK.kBin genSl s2
      have hlen : (s2.stk ShK.kBin).length = lb.length := by simp [s2]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rPop.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, hn, hln, natEnc_zero, Function.update]
    exact (rLoad.seq (rPop.seq (rPeek.seq (RunsWithin.cond_false rfl rClr)))).mono
      (by omega) (by simp) (by simp)
  · have hln_some : ln.head?.isSome = true := by
      cases h : ln with
      | nil => exact absurd (natEnc_eq_nil_iff.mp h) hn
      | cons _ _ => rfl
    let s3 : Store shΓ (Genσ Unit) := ⟨(none, none, true, ()), s2.stk⟩
    let actPeek : Action shΓ (Genσ Unit) := .peek ShK.kIn (fun _ o => (none, none, o.isSome, ())) .done
    have hrunP : actPeek.run s2 = s3 := by simp [actPeek, Action.run, s2, s3, hln_some]
    have rPeek : RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.act actPeek) s2 1 0 W s3 :=
      runsWithin_congr_end (RunsWithin.act_le actPeek s2 rPop.end_le_space (hrunP ▸ rPop.end_le_space)) hrunP
    have rReset : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
        (.act (.load (fun _ => (none, none, false, ())) .done)) s3 1 0 W s2 :=
      RunsWithin.act_le (.load (fun _ => (none, none, false, ())) .done) s3 rPeek.end_le_space rPop.end_le_space
    have hbits : bitsToNat lb.reverse.reverse = p.1 := by rw [List.reverse_reverse]; exact bitsToNat_natEnc p.1
    let s4 : Store shΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kIn => ln | .kCnt => List.replicate p.1 false | _ => []⟩
    have rB2u : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
        (b2uProg ShK.kBin ShK.kCnt ShK.kTmp) s2 (24 * p.1 + 14 * lb.length + 4) 0 W s4 := by
      have hr := b2uProg_spec ShK.kIn ShK.kOut ShK.kBin ShK.kCnt ShK.kTmp
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => prog) () s2.stk lb.reverse rfl rfl rfl W
        (by rw [hbits, sh_storeWorkSpace]; simp [s2]; omega)
      rw [hbits, List.length_reverse] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, Function.update]
    let s5 : Store shΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kCnt => List.replicate p.1 false | .kTmp => ln.reverse | _ => []⟩
    have rTr1 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
        (transferMapStackProg ShK.kIn ShK.kTmp _root_.id genSl) s4 (2 * ln.length + 2) 0 W s5 := by
      have hr := transferMapStackProg_spec (k₀ := ShK.kIn) (k₁ := ShK.kOut) (body := fun _ => prog)
        ShK.kIn ShK.kTmp (by decide) _root_.id genSl s4
      have hws4 : storeWorkSpace ShK.kIn ShK.kOut s4 = p.1 := by rw [sh_storeWorkSpace]; simp [s4]
      have hlen4 : (s4.stk ShK.kIn).length = ln.length := rfl
      have hcond : ¬ ((ShK.kIn ≠ ShK.kIn ∧ ShK.kIn ≠ ShK.kOut) ∨ ShK.kTmp = ShK.kIn ∨ ShK.kTmp = ShK.kOut) := by decide
      simp only [hcond, ↓reduceIte, hws4, hlen4] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s4, Function.update]
    let s6 : Store shΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kCnt => List.replicate p.1 false | .kOut => ln | _ => []⟩
    have rTr2 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
        (transferMapStackProg ShK.kTmp ShK.kOut _root_.id genSl) s5 (2 * ln.length + 2) 0 W s6 := by
      have hr := transferMapStackProg_spec (k₀ := ShK.kIn) (k₁ := ShK.kOut) (body := fun _ => prog)
        ShK.kTmp ShK.kOut (by decide) _root_.id genSl s5
      have hlen5 : (s5.stk ShK.kTmp).length = ln.length := by simp [s5]
      simp only [or_true, ↓reduceIte, add_zero, hlen5] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rTr1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s5, Function.update]
    have rTr3 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
        (transferMapStackProg ShK.kCnt ShK.kOut _root_.id genSl) s6 (2 * p.1 + 2) 0 W
        (haltStore ShK.kOut (none, none, false, ()) ((natEnc (p.2 * 2 ^ p.1)).map (Equiv.refl Bool))) := by
      have hr := transferMapStackProg_spec (k₀ := ShK.kIn) (k₁ := ShK.kOut) (body := fun _ => prog)
        ShK.kCnt ShK.kOut (by decide) _root_.id genSl s6
      have hlen6 : (s6.stk ShK.kCnt).length = p.1 := by simp [s6]
      simp only [or_true, ↓reduceIte, add_zero, hlen6] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rTr2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s6, Function.update, natEnc_mul_two_pow hn, ln, List.reverse_replicate]
    exact (rLoad.seq (rPop.seq (rPeek.seq (RunsWithin.cond_true rfl
      (rReset.seq (rB2u.seq (rTr1.seq (rTr2.seq rTr3)))))))).mono (by omega) (by simp) (by simp)

lemma tmNatShiftL_timeOf_le (p : ℕ × ℕ) :
    tmNatShiftL.timeOf p ≤ 28 * p.1 + 20 * (natEnc p.1).length + 4 * (natEnc p.2).length + 26 := le_rfl

lemma tmNatShiftL_spaceOf_le (p : ℕ × ℕ) :
    tmNatShiftL.spaceOf p ≤ 3 * p.1 + 3 * (natEnc p.1).length + 3 * (natEnc p.2).length + 6 := by
  change (2 * p.1 + (natEnc p.1).length + (natEnc p.2).length + 2) + 0 + 1 +
    (nat2Enc p).length + (natEnc (p.2 * 2 ^ p.1)).length ≤ _
  have hout : (natEnc (p.2 * 2 ^ p.1)).length ≤ p.1 + (natEnc p.2).length := by
    by_cases hn : p.2 = 0
    · simp [hn, natEnc_zero]
    · rw [natEnc_mul_two_pow hn]; simp
  rw [pairBitEnc_length]; omega

/-- Linear-time right shift `(B, n) ↦ n / 2^B` in `O(B + |B| + |n| + 1)` time and space. -/
noncomputable def tmNatShiftR : TM2Spec nat2Enc natEnc (fun p => p.2 / 2 ^ p.1) := by
  let dropStep : Action shΓ (Genσ Unit) :=
    .pop ShK.kCnt (fun v o => (none, none, o.isSome, ()))
      (.branch (fun v => v.2.2.1) (.pop ShK.kIn (fun _ _ => (none, none, true, ())) .done) .done)
  let prog : Prog Unit shΓ (Genσ Unit) :=
    .seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ShK.kIn ShK.kBin)))
    (.seq (b2uProg ShK.kBin ShK.kCnt ShK.kTmp)
    (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act dropStep))
    (.seq (transferMapStackProg ShK.kIn ShK.kTmp _root_.id genSl)
          (transferMapStackProg ShK.kTmp ShK.kOut _root_.id genSl))))))
  refine TM2Spec.of_stackProg (K := ShK) (Γ := shΓ) (σ := Genσ Unit) (P := Unit)
    nat2Enc natEnc (fun p => p.2 / 2 ^ p.1) .kIn .kOut (none, none, false, ())
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩,
      ⟨⟨trivial, ⟨⟨⟨⟨by decide, ⟨by decide, trivial⟩⟩, trivial⟩,
        ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
         ⟨⟨⟨by decide, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩,
      ⟨trivial, ⟨⟨trivial, trivial⟩,
       ⟨transferMapStackProg_noPush _ _ _ (by decide) _ _,
        transferMapStackProg_noPush _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨⟨by decide, ⟨by decide, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨by decide, trivial⟩, ⟨⟨⟨by decide, ⟨trivial, trivial⟩⟩,
        ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
         ⟨⟨trivial, trivial⟩, ⟨by decide, trivial⟩⟩⟩⟩, trivial⟩⟩,
      ⟨trivial, ⟨⟨by decide, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
       ⟨transferMapStackProg_noPop _ _ _ (by decide) _ _,
        transferMapStackProg_noPop _ _ _ (by decide) _ _⟩⟩⟩⟩⟩⟩)
    (fun p => 28 * p.1 + 20 * (natEnc p.1).length + 4 * (natEnc p.2).length + 24)
    0
    (fun p => 2 * p.1 + (natEnc p.1).length + (natEnc p.2).length + 2)
    (fun p => ?_)
  set lb := natEnc p.1
  set ln := natEnc p.2
  set W := 2 * p.1 + lb.length + ln.length + 2
  let s0 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => doubleBits lb ++ [true, false] ++ ln | _ => []⟩
  have hs0 : initStore ShK.kIn (none, none, false, ()) ((nat2Enc p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [nat2Enc, pairBitEnc, lb, ln]
  rw [hs0]
  let s1 : Store shΓ (Genσ Unit) := ⟨(none, none, true, ()), s0.stk⟩
  have hws0 : storeWorkSpace ShK.kIn ShK.kOut s0 ≤ W := by rw [sh_storeWorkSpace]; simp [s0]
  have rLoad : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s0 1 0 W s1 :=
    RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s0 hws0 hws0
  let s2 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => ln | .kBin => lb.reverse | _ => []⟩
  have rPop : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act (popDelimStep ShK.kIn ShK.kBin))) s1 (2 * lb.length + 3) 0 W s2 := by
    have hr := popDelimLoop_spec ShK.kIn ShK.kOut ShK.kIn ShK.kBin (by decide) (fun _ => prog)
      () s0.stk lb ln [] rfl rfl W (by rw [sh_storeWorkSpace]; simp [s0]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  have hbits : bitsToNat lb.reverse.reverse = p.1 := by rw [List.reverse_reverse]; exact bitsToNat_natEnc p.1
  let s3 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => ln | .kCnt => List.replicate p.1 false | _ => []⟩
  have rB2u : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (b2uProg ShK.kBin ShK.kCnt ShK.kTmp) s2 (24 * p.1 + 14 * lb.length + 4) 0 W s3 := by
    have hr := b2uProg_spec ShK.kIn ShK.kOut ShK.kBin ShK.kCnt ShK.kTmp
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => prog) () s2.stk lb.reverse rfl rfl rfl W
      (by rw [hbits, sh_storeWorkSpace]; simp [s2]; omega)
    rw [hbits, List.length_reverse] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  let s4 : Store shΓ (Genσ Unit) := ⟨(none, none, true, ()), s3.stk⟩
  have rSet : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s3 1 0 W s4 :=
    RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s3 rB2u.end_le_space rB2u.end_le_space
  have hdrop : ∀ (m : ℕ) (rem : List Bool), m ≤ p.1 →
      RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act dropStep))
        ⟨(none, none, true, ()), fun k => match k with | .kIn => rem | .kCnt => List.replicate m false | _ => []⟩
        (2 * m + 3) 0 W
        ⟨(none, none, false, ()), fun k => match k with | .kIn => rem.drop m | _ => []⟩ := by
    intro m
    induction m with
    | zero =>
      intro rem _
      let stA : Store shΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with | .kIn => rem | _ => []⟩
      let stB : Store shΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with | .kIn => rem | _ => []⟩
      have hrun : dropStep.run stA = stB := by
        dsimp only [dropStep, Action.run, stA]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have hstA : (⟨(none, none, true, ()), fun k => match k with | .kIn => rem | .kCnt => List.replicate 0 false | _ => []⟩ : Store shΓ (Genσ Unit)) = stA := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
      rw [hstA]
      have hwsA : storeWorkSpace ShK.kIn ShK.kOut stA ≤ W := by rw [sh_storeWorkSpace]; simp [stA]
      have hwsB : storeWorkSpace ShK.kIn ShK.kOut stB ≤ W := by rw [sh_storeWorkSpace]; simp [stB]
      have r1 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.act dropStep) stA 1 0 W stB :=
        runsWithin_congr_end (RunsWithin.act_le dropStep stA hwsA (hrun ▸ hwsB)) hrun
      have r2 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act dropStep)) stB 1 0 W stB :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsB
      simpa [stB] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
    | succ m ih =>
      intro rem hm
      let stA : Store shΓ (Genσ Unit) :=
        ⟨(none, none, true, ()), fun k => match k with | .kIn => rem | .kCnt => List.replicate (m + 1) false | _ => []⟩
      let stN : Store shΓ (Genσ Unit) :=
        ⟨(none, none, true, ()), fun k => match k with | .kIn => rem.tail | .kCnt => List.replicate m false | _ => []⟩
      have hrun : dropStep.run stA = stN := by
        dsimp only [dropStep, Action.run, stA]
        simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have hwsA : storeWorkSpace ShK.kIn ShK.kOut stA ≤ W := by rw [sh_storeWorkSpace]; simp [stA]; omega
      have hwsN : storeWorkSpace ShK.kIn ShK.kOut stN ≤ W := by rw [sh_storeWorkSpace]; simp [stN]; omega
      have r1 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.act dropStep) stA 1 0 W stN :=
        runsWithin_congr_end (RunsWithin.act_le dropStep stA hwsA (hrun ▸ hwsN)) hrun
      have rRest := ih rem.tail (by omega)
      rw [list_drop_tail] at rRest
      have rAll := RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest
      exact rAll.mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  let s5 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => ln.drop p.1 | _ => []⟩
  have rDrop : RunsWithin ShK.kIn ShK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act dropStep))
      s4 (2 * p.1 + 3) 0 W s5 := hdrop p.1 ln le_rfl
  let s6 : Store shΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kTmp => (ln.drop p.1).reverse | _ => []⟩
  have hdrop_len : (ln.drop p.1).length ≤ ln.length := by simp
  have rTr1 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (transferMapStackProg ShK.kIn ShK.kTmp _root_.id genSl) s5 (2 * (ln.drop p.1).length + 2) 0 W s6 := by
    have hr := transferMapStackProg_spec (k₀ := ShK.kIn) (k₁ := ShK.kOut) (body := fun _ => prog)
      ShK.kIn ShK.kTmp (by decide) _root_.id genSl s5
    have hws5 : storeWorkSpace ShK.kIn ShK.kOut s5 = 0 := by rw [sh_storeWorkSpace]; simp [s5]
    have hlen5 : (s5.stk ShK.kIn).length = (ln.drop p.1).length := rfl
    have hcond : ¬ ((ShK.kIn ≠ ShK.kIn ∧ ShK.kIn ≠ ShK.kOut) ∨ ShK.kTmp = ShK.kIn ∨ ShK.kTmp = ShK.kOut) := by decide
    simp only [hcond, ↓reduceIte, hws5, zero_add, hlen5] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl (by omega)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s5, Function.update]
  have rTr2 : RunsWithin ShK.kIn ShK.kOut (fun _ => prog)
      (transferMapStackProg ShK.kTmp ShK.kOut _root_.id genSl) s6 (2 * (ln.drop p.1).length + 2) 0 W
      (haltStore ShK.kOut (none, none, false, ()) ((natEnc (p.2 / 2 ^ p.1)).map (Equiv.refl Bool))) := by
    have hr := transferMapStackProg_spec (k₀ := ShK.kIn) (k₁ := ShK.kOut) (body := fun _ => prog)
      ShK.kTmp ShK.kOut (by decide) _root_.id genSl s6
    have hlen6 : (s6.stk ShK.kTmp).length = (ln.drop p.1).length := by simp [s6]
    simp only [or_true, ↓reduceIte, add_zero, hlen6] at hr
    refine runsWithin_congr_end (hr.mono le_rfl le_rfl rTr1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s6, Function.update, natEnc_div_two_pow, ln]
  exact (rLoad.seq (rPop.seq (rB2u.seq (rSet.seq (rDrop.seq (rTr1.seq rTr2)))))).mono
    (by omega) (by simp) (by simp)

lemma tmNatShiftR_timeOf_le (p : ℕ × ℕ) :
    tmNatShiftR.timeOf p ≤ 28 * p.1 + 20 * (natEnc p.1).length + 4 * (natEnc p.2).length + 26 := le_rfl

lemma tmNatShiftR_spaceOf_le (p : ℕ × ℕ) :
    tmNatShiftR.spaceOf p ≤ 2 * p.1 + 3 * (natEnc p.1).length + 3 * (natEnc p.2).length + 6 := by
  change (2 * p.1 + (natEnc p.1).length + (natEnc p.2).length + 2) + 0 + 1 +
    (nat2Enc p).length + (natEnc (p.2 / 2 ^ p.1)).length ≤ _
  have hout := natEnc_length_div_le p.2 (2 ^ p.1)
  rw [pairBitEnc_length]; omega

/-! ### Linear-Scan `tmKronPack`, `tmKronUnpack`, `tmListLen` & `tmPolyMulInt` -/

private inductive KpK | kIn | kBin | kCnt | kCnt2 | kRes | kOut deriving DecidableEq
private instance : Fintype KpK where
  elems := {.kIn, .kBin, .kCnt, .kCnt2, .kRes, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def kpΓ : KpK → Type := fun _ => Bool

private lemma kp_storeWorkSpace (st : Store kpΓ (Genσ Unit)) :
    storeWorkSpace KpK.kIn KpK.kOut st =
      (st.stk .kBin).length + (st.stk .kCnt).length + (st.stk .kCnt2).length + (st.stk .kRes).length := by
  have hfilt : (Finset.univ.filter (fun k : KpK => k ≠ KpK.kIn ∧ k ≠ KpK.kOut)) =
      {.kBin, .kCnt, .kCnt2, .kRes} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private def kpCopyStep : Action kpΓ (Genσ Unit) :=
  .pop .kIn (fun v o => (v.1, o, v.2.2))
    (.pop .kIn (fun v o => (o, none, !(v.2.1.getD true), ()))
      (.branch (fun v => v.2.2.1)
        (.pop .kCnt (fun v oc => (v.1, oc, true, ()))
          (.branch (fun v => v.2.1.isSome)
            (.push .kCnt2 (fun _ => false)
              (.push .kRes (fun v => v.1.getD false)
                (.load (fun _ => (none, none, true, ())) .done)))
            (.load (fun _ => (none, none, true, ())) .done)))
        (.load (fun _ => (none, none, false, ())) .done)))

private def kpPadStep : Action kpΓ (Genσ Unit) :=
  .pop .kCnt (fun _ o => (none, none, o.isSome, ()))
    (.branch (fun v => v.2.2.1)
      (.push .kCnt2 (fun _ => false)
        (.push .kRes (fun _ => false)
          (.load (fun _ => (none, none, true, ())) .done)))
      .done)

/-- **Linear-Scan `B3`-bit Kronecker Packer (`tmKronPack`)**:
packs `(B3, coeffs) ↦ kronPack B3 coeffs` in `O(coeffs.length * (B3 + 1) + |coeffs| + |B3| + 1)`
time and `O(coeffs.length * B3 + B3 + |coeffs| + |B3| + 1)` space (zero `O(L^2)` blowup!). -/
noncomputable def tmKronPack :
    TM2Spec (pairBitEnc natEnc (listBitEnc natEnc)) natEnc (fun p => kronPack p.1 p.2) := by
  let elemBody : Prog Unit kpΓ (Genσ Unit) :=
    .seq (.loop (fun v => v.2.2.1) (.act kpCopyStep))
    (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act kpPadStep))
    (.seq (transferMapStackProg KpK.kCnt2 KpK.kCnt _root_.id genSl)
          (.act (.peek KpK.kIn (fun _ o => (none, none, o.isSome, ())) .done)))))
  let prog : Prog Unit kpΓ (Genσ Unit) :=
    .seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep KpK.kIn KpK.kBin)))
    (.seq (.act (.peek KpK.kIn (fun _ o => (none, none, o.isSome, ())) .done))
    (.cond (fun v => v.2.2.1)
      (.seq (.act (.load (fun _ => (none, none, false, ())) .done))
      (.seq (b2uProg KpK.kBin KpK.kCnt KpK.kCnt2)
      (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
      (.seq (.loop (fun v => v.2.2.1) elemBody)
      (.seq (clearStackProg KpK.kCnt genSl)
      (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
      (.seq (.loop (fun v => v.2.2.1) (.act (stripLeadStep KpK.kRes)))
            (transferMapStackProg KpK.kRes KpK.kOut _root_.id genSl))))))))
      (clearStackProg KpK.kBin genSl))))
  refine TM2Spec.of_stackProg (K := KpK) (Γ := kpΓ) (σ := Genσ Unit) (P := Unit)
    (pairBitEnc natEnc (listBitEnc natEnc)) natEnc (fun p => kronPack p.1 p.2)
    .kIn .kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨popDelimStep_noPush KpK.kIn KpK.kBin _ (by decide), ⟨trivial,
      ⟨⟨trivial, ⟨b2uProg_noPush KpK.kBin KpK.kCnt KpK.kCnt2 _ (by decide) (by decide),
      ⟨trivial, ⟨⟨⟨⟨⟨by decide, by decide, trivial⟩, trivial⟩, trivial⟩,
        ⟨trivial, ⟨⟨⟨by decide, by decide, trivial⟩, trivial⟩,
          ⟨transferMapStackProg_noPush KpK.kCnt2 KpK.kCnt _ (by decide) _ _, trivial⟩⟩⟩⟩,
      ⟨clearStackProg_noPush KpK.kCnt _ _,
      ⟨trivial, ⟨stripLeadStep_noPush KpK.kRes _,
        transferMapStackProg_noPush KpK.kRes KpK.kOut _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩,
       clearStackProg_noPush KpK.kBin _ _⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨popDelimStep_noPop KpK.kIn KpK.kBin _ (by decide), ⟨trivial,
      ⟨⟨trivial, ⟨b2uProg_noPop KpK.kBin KpK.kCnt KpK.kCnt2 _ (by decide) (by decide) (by decide),
      ⟨trivial, ⟨⟨⟨by decide, by decide, ⟨⟨by decide, trivial, trivial⟩, trivial⟩⟩,
        ⟨trivial, ⟨⟨by decide, trivial, trivial⟩,
          ⟨transferMapStackProg_noPop KpK.kCnt2 KpK.kCnt _ (by decide) _ _, trivial⟩⟩⟩⟩,
      ⟨clearStackProg_noPop KpK.kCnt _ (by decide) _,
      ⟨trivial, ⟨stripLeadStep_noPop KpK.kRes _ (by decide),
        transferMapStackProg_noPop KpK.kRes KpK.kOut _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩,
       clearStackProg_noPop KpK.kBin _ (by decide) _⟩⟩⟩⟩)
    (fun p => 36 * p.2.length * p.1 + 16 * p.2.length + 2 * (listBitEnc natEnc p.2).length +
      20 * (natEnc p.1).length + 32)
    0
    (fun p => p.2.length * p.1 + 2 * p.1 + (natEnc p.1).length + 2)
    (fun p => ?_)
  set B3 := p.1
  set cs := p.2
  set lb := natEnc B3
  set lcs := listBitEnc natEnc cs
  set W := cs.length * B3 + 2 * B3 + lb.length + 2
  let s0 : Store kpΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => doubleBits lb ++ [true, false] ++ lcs | _ => []⟩
  have hs0 : initStore KpK.kIn (none, none, false, ()) ((pairBitEnc natEnc (listBitEnc natEnc) p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [pairBitEnc, lb, lcs, B3, cs]
  rw [hs0]
  let s1 : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), s0.stk⟩
  have hws0 : storeWorkSpace KpK.kIn KpK.kOut s0 ≤ W := by rw [kp_storeWorkSpace]; simp [s0]
  have rLoad : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s0 1 0 W s1 :=
    RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s0 hws0 hws0
  let s2 : Store kpΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with | .kIn => lcs | .kBin => lb.reverse | _ => []⟩
  have rPop : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act (popDelimStep KpK.kIn KpK.kBin))) s1 (2 * lb.length + 3) 0 W s2 := by
    have hr := popDelimLoop_spec KpK.kIn KpK.kOut KpK.kIn KpK.kBin (by decide) (fun _ => prog)
      () s0.stk lb lcs [] rfl rfl W (by rw [kp_storeWorkSpace]; simp [s0]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  cases hcs : cs with
  | nil =>
    have hlcs : lcs = [] := by simp [lcs, hcs, listBitEnc]
    let actPeek : Action kpΓ (Genσ Unit) := .peek KpK.kIn (fun _ o => (none, none, o.isSome, ())) .done
    have hrunP : actPeek.run s2 = s2 := by simp [actPeek, Action.run, s2, hlcs]
    have rPeek : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act actPeek) s2 1 0 W s2 :=
      runsWithin_congr_end (RunsWithin.act_le actPeek s2 rPop.end_le_space (by rw [hrunP]; exact rPop.end_le_space)) hrunP
    have rClr : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (clearStackProg KpK.kBin genSl) s2 (2 * lb.length + 2) 0 W
        (haltStore KpK.kOut (none, none, false, ()) ((natEnc (kronPack B3 cs)).map (Equiv.refl Bool))) := by
      have hr := clearStackProg_spec (k₀ := KpK.kIn) (k₁ := KpK.kOut) (body := fun _ => prog) KpK.kBin genSl s2
      have hlen : (s2.stk KpK.kBin).length = lb.length := by simp [s2]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rPop.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, hcs, hlcs, kronPack, natEnc_zero, Function.update]
    simp only [← hcs]
    have hT : 1 + (2 * lb.length + 3 + (1 + (2 * lb.length + 2 + 1))) ≤
        36 * cs.length * B3 + 16 * cs.length + 2 * lcs.length + 20 * lb.length + 32 := by omega
    exact (rLoad.seq (rPop.seq (rPeek.seq (RunsWithin.cond_false (f := fun v => v.2.2.1) rfl rClr)))).mono
      hT (by simp) (by simp only [max_self]; exact le_rfl)
  | cons c0 cs0 =>
    have hcs_pos : 1 ≤ cs.length := by rw [hcs]; simp
    have hlcs_some : lcs.head?.isSome = true := by
      simp [lcs, hcs, listBitEnc]
    let s3 : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), s2.stk⟩
    let actPeek : Action kpΓ (Genσ Unit) := .peek KpK.kIn (fun _ o => (none, none, o.isSome, ())) .done
    have hrunP : actPeek.run s2 = s3 := by simp [actPeek, Action.run, s2, s3, hlcs_some]
    have rPeek : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act actPeek) s2 1 0 W s3 :=
      runsWithin_congr_end (RunsWithin.act_le actPeek s2 rPop.end_le_space (hrunP ▸ rPop.end_le_space)) hrunP
    have rReset : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (.act (.load (fun _ => (none, none, false, ())) .done)) s3 1 0 W s2 :=
      RunsWithin.act_le (.load (fun _ => (none, none, false, ())) .done) s3 rPeek.end_le_space rPop.end_le_space
    have hbits : bitsToNat lb.reverse.reverse = B3 := by rw [List.reverse_reverse]; exact bitsToNat_natEnc B3
    let s4 : Store kpΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kIn => lcs | .kCnt => List.replicate B3 false | _ => []⟩
    have rB2u : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (b2uProg KpK.kBin KpK.kCnt KpK.kCnt2) s2 (24 * B3 + 14 * lb.length + 4) 0 W s4 := by
      have hr := b2uProg_spec KpK.kIn KpK.kOut KpK.kBin KpK.kCnt KpK.kCnt2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => prog) () s2.stk lb.reverse rfl rfl rfl W
        (by rw [hbits, kp_storeWorkSpace]; simp [s2]; omega)
      rw [hbits, List.length_reverse] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s2, Function.update]
    let s5 : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), s4.stk⟩
    have rSet : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (.act (.load (fun _ => (none, none, true, ())) .done)) s4 1 0 W s5 :=
      RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s4 rB2u.end_le_space rB2u.end_le_space
    -- Inner copy loop spec
    have hcopy : ∀ (l rest acc : List Bool) (remCnt usedCnt : ℕ),
        remCnt + usedCnt = B3 → acc.length + remCnt + usedCnt + min remCnt l.length ≤ W →
        RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act kpCopyStep))
          ⟨(none, none, true, ()), fun k => match k with
            | .kIn => doubleBits l ++ [true, false] ++ rest
            | .kCnt => List.replicate remCnt false
            | .kCnt2 => List.replicate usedCnt false
            | .kRes => acc | _ => []⟩
          (2 * l.length + 3) 0 W
          ⟨(none, none, false, ()), fun k => match k with
            | .kIn => rest
            | .kCnt => List.replicate (remCnt - l.length) false
            | .kCnt2 => List.replicate (usedCnt + min remCnt l.length) false
            | .kRes => (l.take remCnt).reverse ++ acc | _ => []⟩ := by
      intro l
      induction l with
      | nil =>
        intro rest acc remCnt usedCnt hsum hW
        let stA : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
          | .kIn => [true, false] ++ rest | .kCnt => List.replicate remCnt false
          | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
        let stB : Store kpΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with
          | .kIn => rest | .kCnt => List.replicate remCnt false
          | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
        have hrun : kpCopyStep.run stA = stB := by
          dsimp only [kpCopyStep, Action.run, stA]
          simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_true]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have hwsA : storeWorkSpace KpK.kIn KpK.kOut stA ≤ W := by rw [kp_storeWorkSpace]; simp [stA]; omega
        have hwsB : storeWorkSpace KpK.kIn KpK.kOut stB ≤ W := by rw [kp_storeWorkSpace]; simp [stB]; omega
        have r1 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act kpCopyStep) stA 1 0 W stB :=
          runsWithin_congr_end (RunsWithin.act_le kpCopyStep stA hwsA (hrun ▸ hwsB)) hrun
        have r2 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act kpCopyStep)) stB 1 0 W stB :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsB
        simpa [doubleBits, stA, stB] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | cons b bs ih =>
        intro rest acc remCnt usedCnt hsum hW
        cases remCnt with
        | zero =>
          let stA : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ rest)
            | .kCnt => [] | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
          let stN : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => doubleBits bs ++ [true, false] ++ rest
            | .kCnt => [] | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
          have hrun : kpCopyStep.run stA = stN := by
            dsimp only [kpCopyStep, Action.run, stA]
            simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false
              ]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [Function.update]
          have hwsA : storeWorkSpace KpK.kIn KpK.kOut stA ≤ W := by rw [kp_storeWorkSpace]; simp [stA] at hW ⊢; omega
          have hwsN : storeWorkSpace KpK.kIn KpK.kOut stN ≤ W := by rw [kp_storeWorkSpace]; simp [stN] at hW ⊢; omega
          have r1 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act kpCopyStep) stA 1 0 W stN :=
            runsWithin_congr_end (RunsWithin.act_le kpCopyStep stA hwsA (hrun ▸ hwsN)) hrun
          have rRest := ih rest acc 0 usedCnt hsum (by simp at hW ⊢; omega)
          simpa [doubleBits, stA] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
            (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
        | succ rc =>
          let stA : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ rest)
            | .kCnt => List.replicate (rc + 1) false | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
          let stN : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => doubleBits bs ++ [true, false] ++ rest
            | .kCnt => List.replicate rc false | .kCnt2 => List.replicate (usedCnt + 1) false | .kRes => b :: acc | _ => []⟩
          have hrun : kpCopyStep.run stA = stN := by
            dsimp only [kpCopyStep, Action.run, stA]
            simp only [List.head?_cons, List.tail_cons, Option.getD_some, Bool.not_false,
              List.replicate_succ]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [Function.update, List.replicate_succ]
          have hmin1 : 1 ≤ min (rc + 1) (b :: bs).length := by simp
          have hwsA : storeWorkSpace KpK.kIn KpK.kOut stA ≤ W := by rw [kp_storeWorkSpace]; simp [stA]; omega
          have hwsN : storeWorkSpace KpK.kIn KpK.kOut stN ≤ W := by rw [kp_storeWorkSpace]; simp [stN]; omega
          have r1 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act kpCopyStep) stA 1 0 W stN :=
            runsWithin_congr_end (RunsWithin.act_le kpCopyStep stA hwsA (hrun ▸ hwsN)) hrun
          have rRest := ih rest (b :: acc) rc (usedCnt + 1) (by omega)
            (by simp only [List.length_cons, Nat.add_min_add_right] at hW ⊢; omega)
          refine runsWithin_congr_end
            ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
              (by simp; omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | kCnt => simp [show rc + 1 - (bs.length + 1) = rc - bs.length by omega]
          | kCnt2 => simp [show usedCnt + 1 + min rc bs.length = usedCnt + min (rc + 1) (bs.length + 1) by omega]
          | kRes => simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
          | _ => rfl
    -- Inner pad loop spec
    have hpad : ∀ (remCnt usedCnt : ℕ) (rest acc : List Bool),
        remCnt + usedCnt = B3 → acc.length + B3 + remCnt ≤ W →
        RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act kpPadStep))
          ⟨(none, none, true, ()), fun k => match k with
            | .kIn => rest | .kCnt => List.replicate remCnt false
            | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
          (2 * remCnt + 3) 0 W
          ⟨(none, none, false, ()), fun k => match k with
            | .kIn => rest | .kCnt2 => List.replicate B3 false
            | .kRes => List.replicate remCnt false ++ acc | _ => []⟩ := by
      intro remCnt
      induction remCnt with
      | zero =>
        intro usedCnt rest acc hsum hW
        have hu : usedCnt = B3 := by omega
        subst hu
        let stA : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
          | .kIn => rest | .kCnt2 => List.replicate B3 false | .kRes => acc | _ => []⟩
        let stB : Store kpΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with
          | .kIn => rest | .kCnt2 => List.replicate B3 false | .kRes => acc | _ => []⟩
        have hrun : kpPadStep.run stA = stB := by
          dsimp only [kpPadStep, Action.run, stA]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update]
        have hwsA : storeWorkSpace KpK.kIn KpK.kOut stA ≤ W := by rw [kp_storeWorkSpace]; simp [stA]; omega
        have hwsB : storeWorkSpace KpK.kIn KpK.kOut stB ≤ W := by rw [kp_storeWorkSpace]; simp [stB]; omega
        have r1 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act kpPadStep) stA 1 0 W stB :=
          runsWithin_congr_end (RunsWithin.act_le kpPadStep stA hwsA (hrun ▸ hwsB)) hrun
        have r2 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act kpPadStep)) stB 1 0 W stB :=
          (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsB
        have hstA : (⟨(none, none, true, ()), fun k => match k with
          | .kIn => rest | .kCnt => List.replicate 0 false
          | .kCnt2 => List.replicate B3 false | .kRes => acc | _ => []⟩ : Store kpΓ (Genσ Unit)) = stA := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
        rw [hstA]
        simpa [stB] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
      | succ rc ih =>
        intro usedCnt rest acc hsum hW
        let stA : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
          | .kIn => rest | .kCnt => List.replicate (rc + 1) false
          | .kCnt2 => List.replicate usedCnt false | .kRes => acc | _ => []⟩
        let stN : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
          | .kIn => rest | .kCnt => List.replicate rc false
          | .kCnt2 => List.replicate (usedCnt + 1) false | .kRes => false :: acc | _ => []⟩
        have hrun : kpPadStep.run stA = stN := by
          dsimp only [kpPadStep, Action.run, stA]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [Function.update, List.replicate_succ]
        have hwsA : storeWorkSpace KpK.kIn KpK.kOut stA ≤ W := by rw [kp_storeWorkSpace]; simp [stA]; omega
        have hwsN : storeWorkSpace KpK.kIn KpK.kOut stN ≤ W := by rw [kp_storeWorkSpace]; simp [stN]; omega
        have r1 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act kpPadStep) stA 1 0 W stN :=
          runsWithin_congr_end (RunsWithin.act_le kpPadStep stA hwsA (hrun ▸ hwsN)) hrun
        have rRest := ih (usedCnt + 1) rest (false :: acc) (by omega) (by simp; omega)
        refine runsWithin_congr_end
          ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
            (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k with
        | kRes => simp [List.replicate_succ', List.append_assoc]
        | _ => rfl
    -- Outer loop over nonempty remaining coefficient list `xs`
    have houter : ∀ (xs : List ℕ) (acc : List Bool), xs ≠ [] →
        acc.length + xs.length * B3 + B3 ≤ W →
        RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody)
          ⟨(none, none, true, ()), fun k => match k with
            | .kIn => listBitEnc natEnc xs | .kCnt => List.replicate B3 false | .kRes => acc | _ => []⟩
          (xs.length * (4 * B3 + 12) + (listBitEnc natEnc xs).length + 1) 0 W
          ⟨(none, none, false, ()), fun k => match k with
            | .kCnt => List.replicate B3 false | .kRes => (kronPackBits B3 xs).reverse ++ acc | _ => []⟩ := by
      intro xs
      induction xs with
      | nil => intro _ hne; exact absurd rfl hne
      | cons c xs ih =>
        intro acc _ hW
        set lc := natEnc c
        set lxs := listBitEnc natEnc xs
        have hpad_rev : List.replicate (B3 - lc.length) false ++ (lc.take B3).reverse =
            (padTruncBits B3 lc).reverse := by
          simp [padTruncBits, List.reverse_append, List.reverse_replicate]
        let st0 : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
          | .kIn => doubleBits lc ++ [true, false] ++ lxs | .kCnt => List.replicate B3 false | .kRes => acc | _ => []⟩
        let st1 : Store kpΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with
          | .kIn => lxs | .kCnt => List.replicate (B3 - lc.length) false
          | .kCnt2 => List.replicate (min B3 lc.length) false | .kRes => (lc.take B3).reverse ++ acc | _ => []⟩
        have hst0_eq : (⟨(none, none, true, ()), fun k => match k with
          | .kIn => listBitEnc natEnc (c :: xs) | .kCnt => List.replicate B3 false | .kRes => acc | _ => []⟩ : Store kpΓ (Genσ Unit)) = st0 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
        rw [hst0_eq]
        have rCopy : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
            (.loop (fun v => v.2.2.1) (.act kpCopyStep)) st0 (2 * lc.length + 3) 0 W st1 := by
          have h := hcopy lc lxs acc B3 0 (add_zero B3)
            (by simp only [List.length_cons, Nat.succ_mul] at hW; omega)
          have h0 : (⟨(none, none, true, ()), fun k => match k with
            | .kIn => doubleBits lc ++ [true, false] ++ lxs | .kCnt => List.replicate B3 false
            | .kCnt2 => List.replicate 0 false | .kRes => acc | _ => []⟩ : Store kpΓ (Genσ Unit)) = st0 := by
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
          rw [h0] at h
          refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp
        let st1t : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), st1.stk⟩
        have rSet1 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
            (.act (.load (fun _ => (none, none, true, ())) .done)) st1 1 0 W st1t :=
          RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) st1 rCopy.end_le_space rCopy.end_le_space
        let st2 : Store kpΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with
          | .kIn => lxs | .kCnt2 => List.replicate B3 false
          | .kRes => (padTruncBits B3 lc).reverse ++ acc | _ => []⟩
        have rPad : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
            (.loop (fun v => v.2.2.1) (.act kpPadStep)) st1t (2 * (B3 - lc.length) + 3) 0 W st2 := by
          have h := hpad (B3 - lc.length) (min B3 lc.length) lxs ((lc.take B3).reverse ++ acc)
            (by omega) (by simp only [List.length_append, List.length_reverse, List.length_take,
              List.length_cons, Nat.succ_mul] at hW ⊢; omega)
          refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k with
          | kRes => simp [← List.append_assoc, hpad_rev]
          | _ => rfl
        let st3 : Store kpΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with
          | .kIn => lxs | .kCnt => List.replicate B3 false
          | .kRes => (padTruncBits B3 lc).reverse ++ acc | _ => []⟩
        have rTr : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
            (transferMapStackProg KpK.kCnt2 KpK.kCnt _root_.id genSl) st2 (2 * B3 + 2) 0 W st3 := by
          have hr := transferMapStackProg_spec (k₀ := KpK.kIn) (k₁ := KpK.kOut) (body := fun _ => prog)
            KpK.kCnt2 KpK.kCnt (by decide) _root_.id genSl st2
          have hcond : (KpK.kCnt2 ≠ KpK.kIn ∧ KpK.kCnt2 ≠ KpK.kOut) ∨ KpK.kCnt = KpK.kIn ∨ KpK.kCnt = KpK.kOut :=
            .inl ⟨by decide, by decide⟩
          have hlen : (st2.stk KpK.kCnt2).length = B3 := by simp [st2]
          simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
          refine runsWithin_congr_end (hr.mono le_rfl le_rfl rPad.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [st2, Function.update, List.reverse_replicate]
        cases hxs : xs with
        | nil =>
          have hlxs_nil : lxs = [] := by simp [lxs, hxs, listBitEnc]
          let actP : Action kpΓ (Genσ Unit) := .peek KpK.kIn (fun _ o => (none, none, o.isSome, ())) .done
          have hrunP' : actP.run st3 = st3 := by simp [actP, Action.run, st3, hlxs_nil]
          have rP : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act actP) st3 1 0 W st3 :=
            runsWithin_congr_end (RunsWithin.act_le actP st3 rTr.end_le_space (by rw [hrunP']; exact rTr.end_le_space)) hrunP'
          have rExit : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody) st3 1 0 W st3 :=
            (RunsWithin.loop_false rfl).mono le_rfl le_rfl rTr.end_le_space
          have hlen_l : (listBitEnc natEnc [c]).length = 2 * lc.length + 2 := by
            simp [listBitEnc, doubleBits_length, lc]
          refine runsWithin_congr_end
            ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (rCopy.seq (rSet1.seq (rPad.seq (rTr.seq rP)))) rExit).mono
              (by simp [hlen_l]; omega) (by simp) (by simp)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [hlxs_nil, kronPackBits, lc]
        | cons c' xs' =>
          have hlxs_some : lxs.head?.isSome = true := by
            simp [lxs, hxs, listBitEnc]
          let st4 : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), st3.stk⟩
          let actP : Action kpΓ (Genσ Unit) := .peek KpK.kIn (fun _ o => (none, none, o.isSome, ())) .done
          have hrunP' : actP.run st3 = st4 := by simp [actP, Action.run, st3, st4, hlxs_some]
          have rP : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.act actP) st3 1 0 W st4 :=
            runsWithin_congr_end (RunsWithin.act_le actP st3 rTr.end_le_space (hrunP' ▸ rTr.end_le_space)) hrunP'
          have rRest := ih ((padTruncBits B3 lc).reverse ++ acc) (by rw [hxs]; simp)
            (by simp only [List.length_append, List.length_reverse, padTruncBits_length, List.length_cons,
              Nat.succ_mul] at hW ⊢; omega)
          have hlen_cons : (listBitEnc natEnc (c :: c' :: xs')).length = 2 * lc.length + 2 + lxs.length := by
            simp [listBitEnc, doubleBits_length, lc, lxs, hxs]; omega
          refine runsWithin_congr_end
            ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl (rCopy.seq (rSet1.seq (rPad.seq (rTr.seq rP)))) rRest).mono
              (by simp only [hxs, List.length_cons, Nat.succ_mul, hlen_cons]; omega) (by simp) (by simp)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | kRes => simp [hxs, kronPackBits, List.reverse_append, List.append_assoc, lc]
          | _ => rfl
    let s6 : Store kpΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with
        | .kCnt => List.replicate B3 false | .kRes => (kronPackBits B3 cs).reverse | _ => []⟩
    have rOuter : RunsWithin KpK.kIn KpK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody)
        s5 (cs.length * (4 * B3 + 12) + lcs.length + 1) 0 W s6 := by
      have h := houter cs [] (by rw [hcs]; simp) (by simp [W]; omega)
      have hs5_eq : (⟨(none, none, true, ()), fun k => match k with
          | .kIn => listBitEnc natEnc cs | .kCnt => List.replicate B3 false
          | .kRes => [] | _ => []⟩ : Store kpΓ (Genσ Unit)) = s5 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
      rw [hs5_eq] at h
      refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp
    let s7 : Store kpΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kRes => (kronPackBits B3 cs).reverse | _ => []⟩
    have rClrCnt : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (clearStackProg KpK.kCnt genSl) s6 (2 * B3 + 2) 0 W s7 := by
      have hr := clearStackProg_spec (k₀ := KpK.kIn) (k₁ := KpK.kOut) (body := fun _ => prog) KpK.kCnt genSl s6
      have hlen : (s6.stk KpK.kCnt).length = B3 := by simp [s6]
      rw [hlen] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rOuter.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s6, Function.update]
    let s7t : Store kpΓ (Genσ Unit) := ⟨(none, none, true, ()), s7.stk⟩
    have rSet2 : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (.act (.load (fun _ => (none, none, true, ())) .done)) s7 1 0 W s7t :=
      RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s7 rClrCnt.end_le_space rClrCnt.end_le_space
    let s8 : Store kpΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kRes => stripLeadingFalse (kronPackBits B3 cs).reverse | _ => []⟩
    have rStrip : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (.loop (fun v => v.2.2.1) (.act (stripLeadStep KpK.kRes))) s7t (2 * (cs.length * B3) + 3) 0 W s8 := by
      have hr := stripLeadLoop_spec KpK.kIn KpK.kOut KpK.kRes (fun _ => prog) () s7.stk
        (kronPackBits B3 cs).reverse rfl W rSet2.end_le_space
      rw [List.length_reverse, kronPackBits_length] at hr
      refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s7, Function.update]
    have hstrip_len : (stripLeadingFalse (kronPackBits B3 cs).reverse).length ≤ cs.length * B3 := by
      have h1 := stripLeadingFalse_length_le (kronPackBits B3 cs).reverse
      rw [List.length_reverse, kronPackBits_length] at h1; exact h1
    have rOut : RunsWithin KpK.kIn KpK.kOut (fun _ => prog)
        (transferMapStackProg KpK.kRes KpK.kOut _root_.id genSl) s8 (2 * (cs.length * B3) + 2) 0 W
        (haltStore KpK.kOut (none, none, false, ()) ((natEnc (kronPack B3 cs)).map (Equiv.refl Bool))) := by
      have hr := transferMapStackProg_spec (k₀ := KpK.kIn) (k₁ := KpK.kOut) (body := fun _ => prog)
        KpK.kRes KpK.kOut (by decide) _root_.id genSl s8
      have hlen : (s8.stk KpK.kRes).length ≤ cs.length * B3 := hstrip_len
      simp only [or_true, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl rStrip.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [s8, Function.update, stripLeadingFalse_reverse, natEnc_kronPack]
    have hB3_le : B3 ≤ cs.length * B3 := by
      have := Nat.mul_le_mul_right B3 hcs_pos; simpa using this
    have hmul_eq : cs.length * (4 * B3 + 12) = 4 * (cs.length * B3) + 12 * cs.length := by ring
    simp only [← hcs]
    exact (rLoad.seq (rPop.seq (rPeek.seq (RunsWithin.cond_true rfl
      (rReset.seq (rB2u.seq (rSet.seq (rOuter.seq (rClrCnt.seq (rSet2.seq (rStrip.seq rOut))))))))))).mono
      (by have : 36 * cs.length * B3 = 36 * (cs.length * B3) := Nat.mul_assoc _ _ _
          change _ ≤ 36 * cs.length * B3 + 16 * cs.length + 2 * lcs.length + 20 * lb.length + 32; omega)
      (by simp) (by simp)

lemma tmKronPack_timeOf_le (p : ℕ × List ℕ) :
    tmKronPack.timeOf p ≤
      36 * p.2.length * p.1 + 16 * p.2.length + 2 * (listBitEnc natEnc p.2).length +
        20 * (natEnc p.1).length + 34 := le_rfl

lemma tmKronPack_spaceOf_le (p : ℕ × List ℕ) :
    tmKronPack.spaceOf p ≤
      2 * p.2.length * p.1 + 2 * p.1 + 3 * (natEnc p.1).length + (listBitEnc natEnc p.2).length + 5 := by
  change (p.2.length * p.1 + 2 * p.1 + (natEnc p.1).length + 2) + 0 + 1 +
    (pairBitEnc natEnc (listBitEnc natEnc) p).length + (natEnc (kronPack p.1 p.2)).length ≤ _
  have hkl := kronPack_length_le p.1 p.2
  rw [pairBitEnc_length]
  have : 2 * p.2.length * p.1 = 2 * (p.2.length * p.1) := Nat.mul_assoc _ _ _
  omega

/-! ### Linear-Scan `B3`-bit Kronecker Unpacker (`tmKronUnpack`) -/

private inductive KuK | kIn | kBin | kCnt | kCnt2 | kLen | kChunk | kRevOut | kOut deriving DecidableEq
private instance : Fintype KuK where
  elems := {.kIn, .kBin, .kCnt, .kCnt2, .kLen, .kChunk, .kRevOut, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def kuΓ : KuK → Type := fun _ => Bool

private lemma ku_storeWorkSpace (st : Store kuΓ (Genσ Unit)) :
    storeWorkSpace KuK.kIn KuK.kOut st =
      (st.stk .kBin).length + (st.stk .kCnt).length + (st.stk .kCnt2).length +
      (st.stk .kLen).length + (st.stk .kChunk).length + (st.stk .kRevOut).length := by
  have hfilt : (Finset.univ.filter (fun k : KuK => k ≠ KuK.kIn ∧ k ≠ KuK.kOut)) =
      {.kBin, .kCnt, .kCnt2, .kLen, .kChunk, .kRevOut} := by ext k; cases k <;> simp
  unfold storeWorkSpace
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

lemma kronUnpack_bitLen_le (B3 len N : ℕ) :
    (listBitEnc natEnc (kronUnpack B3 len N)).length ≤ 2 * len * B3 + 2 * len := by
  induction len generalizing N with
  | zero => simp [kronUnpack, listBitEnc]
  | succ m ih =>
    simp only [kronUnpack, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    have hd : (natEnc (N % 2 ^ B3)).length ≤ B3 := by
      rw [natEnc_length, Nat.size_le]; exact Nat.mod_lt N (by positivity)
    have hih := ih (N / 2 ^ B3)
    have hmul : 2 * (m + 1) * B3 = 2 * m * B3 + 2 * B3 := by ring
    omega

private def kuSliceStep : Action kuΓ (Genσ Unit) :=
  .pop .kCnt (fun _ o => (none, none, o.isSome, ()))
    (.branch (fun v => v.2.2.1)
      (.push .kCnt2 (fun _ => false)
        (.pop .kIn (fun _ ob => (ob, none, true, ()))
          (.push .kChunk (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true, ())) .done))))
      .done)

/-- **Linear-Scan `B3`-bit Kronecker Unpacker (`tmKronUnpack`)**:
unpacks `(B3, (len, N)) ↦ kronUnpack B3 len N` in `O(len * (B3 + 1) + B3 + |N| + |B3| + |len| + 1)`
time and `O(len * (B3 + 1) + B3 + |N| + |B3| + |len| + 1)` space! -/
noncomputable def tmKronUnpack :
    TM2Spec nat3Enc (listBitEnc natEnc) (fun p => kronUnpack p.1 p.2.1 p.2.2) := by
  let popLen : Action kuΓ (Genσ Unit) := .pop .kLen (fun _ o => (none, none, o.isSome, ())) .done
  let elemBody : Prog Unit kuΓ (Genσ Unit) :=
    .seq (.loop (fun v => v.2.2.1) (.act kuSliceStep))
    (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (stripLeadStep KuK.kChunk)))
    (.seq (transferMapStackProg KuK.kChunk KuK.kBin _root_.id genSl)
    (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (dblPushStep KuK.kBin KuK.kRevOut)))
    (.seq (.act (.push KuK.kRevOut (fun _ => true) (.push KuK.kRevOut (fun _ => false) .done)))
    (.seq (transferMapStackProg KuK.kCnt2 KuK.kCnt _root_.id genSl)
          (.act popLen))))))))
  let prog : Prog Unit kuΓ (Genσ Unit) :=
    .seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep KuK.kIn KuK.kBin)))
    (.seq (b2uProg KuK.kBin KuK.kCnt KuK.kCnt2)
    (.seq (.act (.load (fun _ => (none, none, true, ())) .done))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep KuK.kIn KuK.kBin)))
    (.seq (b2uProg KuK.kBin KuK.kLen KuK.kCnt2)
    (.seq (.act popLen)
    (.seq (.loop (fun v => v.2.2.1) elemBody)
    (.seq (clearStackProg KuK.kIn genSl)
    (.seq (clearStackProg KuK.kCnt genSl)
          (transferMapStackProg KuK.kRevOut KuK.kOut _root_.id genSl))))))))))
  refine TM2Spec.of_stackProg (K := KuK) (Γ := kuΓ) (σ := Genσ Unit) (P := Unit)
    nat3Enc (listBitEnc natEnc) (fun p => kronUnpack p.1 p.2.1 p.2.2)
    .kIn .kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨popDelimStep_noPush KuK.kIn KuK.kBin _ (by decide),
      ⟨b2uProg_noPush KuK.kBin KuK.kCnt KuK.kCnt2 _ (by decide) (by decide),
      ⟨trivial, ⟨popDelimStep_noPush KuK.kIn KuK.kBin _ (by decide),
      ⟨b2uProg_noPush KuK.kBin KuK.kLen KuK.kCnt2 _ (by decide) (by decide),
      ⟨trivial, ⟨⟨⟨⟨by decide, by decide, trivial⟩, trivial⟩,
        ⟨trivial, ⟨stripLeadStep_noPush KuK.kChunk _,
        ⟨transferMapStackProg_noPush KuK.kChunk KuK.kBin _ (by decide) _ _,
        ⟨trivial, ⟨dblPushStep_noPush KuK.kBin KuK.kRevOut _ (by decide),
        ⟨⟨by decide, by decide, trivial⟩,
        ⟨transferMapStackProg_noPush KuK.kCnt2 KuK.kCnt _ (by decide) _ _, trivial⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPush KuK.kIn _ _,
      ⟨clearStackProg_noPush KuK.kCnt _ _,
       transferMapStackProg_noPush KuK.kRevOut KuK.kOut _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ => ⟨trivial, ⟨popDelimStep_noPop KuK.kIn KuK.kBin _ (by decide),
      ⟨b2uProg_noPop KuK.kBin KuK.kCnt KuK.kCnt2 _ (by decide) (by decide) (by decide),
      ⟨trivial, ⟨popDelimStep_noPop KuK.kIn KuK.kBin _ (by decide),
      ⟨b2uProg_noPop KuK.kBin KuK.kLen KuK.kCnt2 _ (by decide) (by decide) (by decide),
      ⟨⟨by decide, trivial⟩, ⟨⟨⟨by decide, ⟨⟨by decide, trivial⟩, trivial⟩⟩,
        ⟨trivial, ⟨stripLeadStep_noPop KuK.kChunk _ (by decide),
        ⟨transferMapStackProg_noPop KuK.kChunk KuK.kBin _ (by decide) _ _,
        ⟨trivial, ⟨dblPushStep_noPop KuK.kBin KuK.kRevOut _ (by decide),
        ⟨trivial,
        ⟨transferMapStackProg_noPop KuK.kCnt2 KuK.kCnt _ (by decide) _ _, ⟨by decide, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨clearStackProg_noPop KuK.kIn _ (by decide) _,
      ⟨clearStackProg_noPop KuK.kCnt _ (by decide) _,
       transferMapStackProg_noPop KuK.kRevOut KuK.kOut _ (by decide) _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun p => 16 * p.2.1 * p.1 + 48 * p.2.1 + 30 * p.1 + 20 * (natEnc p.1).length +
      20 * (natEnc p.2.1).length + 2 * (natEnc p.2.2).length + 40)
    0
    (fun p => 2 * p.2.1 * p.1 + 4 * p.2.1 + 4 * p.1 + (natEnc p.1).length + (natEnc p.2.1).length + 4)
    (fun p => ?_)
  set B3 := p.1
  set len := p.2.1
  set N := p.2.2
  set lb := natEnc B3
  set ll := natEnc len
  set ln := natEnc N
  set W := 2 * len * B3 + 4 * len + 4 * B3 + lb.length + ll.length + 4
  let s0 : Store kuΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with
      | .kIn => doubleBits lb ++ [true, false] ++ (doubleBits ll ++ [true, false] ++ ln) | _ => []⟩
  have hs0 : initStore KuK.kIn (none, none, false, ()) ((nat3Enc p).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [nat3Enc, nat2Enc, pairBitEnc, lb, ll, ln, B3, len, N]
  rw [hs0]
  let s1 : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), s0.stk⟩
  have hws0 : storeWorkSpace KuK.kIn KuK.kOut s0 ≤ W := by rw [ku_storeWorkSpace]; simp [s0]
  have rLoad1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s0 1 0 W s1 :=
    RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s0 hws0 hws0
  let s2 : Store kuΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with
      | .kIn => doubleBits ll ++ [true, false] ++ ln | .kBin => lb.reverse | _ => []⟩
  have rPop1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act (popDelimStep KuK.kIn KuK.kBin))) s1 (2 * lb.length + 3) 0 W s2 := by
    have hr := popDelimLoop_spec KuK.kIn KuK.kOut KuK.kIn KuK.kBin (by decide) (fun _ => prog)
      () s0.stk lb (doubleBits ll ++ [true, false] ++ ln) [] rfl rfl W
      (by rw [ku_storeWorkSpace]; simp [s0]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s0, Function.update]
  have hbitsB : bitsToNat lb.reverse.reverse = B3 := by rw [List.reverse_reverse]; exact bitsToNat_natEnc B3
  let s3 : Store kuΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with
      | .kIn => doubleBits ll ++ [true, false] ++ ln | .kCnt => List.replicate B3 false | _ => []⟩
  have rB2u1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
      (b2uProg KuK.kBin KuK.kCnt KuK.kCnt2) s2 (24 * B3 + 14 * lb.length + 4) 0 W s3 := by
    have hr := b2uProg_spec KuK.kIn KuK.kOut KuK.kBin KuK.kCnt KuK.kCnt2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => prog) () s2.stk lb.reverse rfl rfl rfl W
      (by rw [hbitsB, ku_storeWorkSpace]; simp [s2]; omega)
    rw [hbitsB, List.length_reverse] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s2, Function.update]
  let s3t : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), s3.stk⟩
  have rLoad2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s3 1 0 W s3t :=
    RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) s3 rB2u1.end_le_space rB2u1.end_le_space
  let s4 : Store kuΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with
      | .kIn => ln | .kBin => ll.reverse | .kCnt => List.replicate B3 false | _ => []⟩
  have rPop2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
      (.loop (fun v => v.2.2.1) (.act (popDelimStep KuK.kIn KuK.kBin))) s3t (2 * ll.length + 3) 0 W s4 := by
    have hr := popDelimLoop_spec KuK.kIn KuK.kOut KuK.kIn KuK.kBin (by decide) (fun _ => prog)
      () s3.stk ll ln [] rfl rfl W (by rw [ku_storeWorkSpace]; simp [s3]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s3, Function.update]
  have hbitsL : bitsToNat ll.reverse.reverse = len := by rw [List.reverse_reverse]; exact bitsToNat_natEnc len
  let s5 : Store kuΓ (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => match k with
      | .kIn => ln | .kCnt => List.replicate B3 false | .kLen => List.replicate len false | _ => []⟩
  have rB2u2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
      (b2uProg KuK.kBin KuK.kLen KuK.kCnt2) s4 (24 * len + 14 * ll.length + 4) 0 W s5 := by
    have hr := b2uProg_spec KuK.kIn KuK.kOut KuK.kBin KuK.kLen KuK.kCnt2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => prog) () s4.stk ll.reverse rfl rfl rfl W
      (by rw [hbitsL, ku_storeWorkSpace]; simp [s4]; omega)
    rw [hbitsL, List.length_reverse] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [s4, Function.update]
  -- Slice loop spec: pops `m` bits from `kIn` (default `false`) onto `kChunk`
  have hslice : ∀ (m usedCnt lenRem : ℕ) (rem chunk revOut : List Bool),
      m + usedCnt = B3 → lenRem + B3 + chunk.length + m + revOut.length ≤ W →
      RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act kuSliceStep))
        ⟨(none, none, true, ()), fun k => match k with
          | .kIn => rem | .kCnt => List.replicate m false | .kCnt2 => List.replicate usedCnt false
          | .kLen => List.replicate lenRem false | .kChunk => chunk | .kRevOut => revOut | _ => []⟩
        (2 * m + 3) 0 W
        ⟨(none, none, false, ()), fun k => match k with
          | .kIn => rem.drop m | .kCnt2 => List.replicate B3 false
          | .kLen => List.replicate lenRem false | .kChunk => (padTruncBits m rem).reverse ++ chunk
          | .kRevOut => revOut | _ => []⟩ := by
    intro m
    induction m with
    | zero =>
      intro usedCnt lenRem rem chunk revOut hsum hW
      have hu : usedCnt = B3 := by omega
      subst hu
      let stA : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
        | .kIn => rem | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate lenRem false | .kChunk => chunk | .kRevOut => revOut | _ => []⟩
      let stB : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with
        | .kIn => rem | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate lenRem false | .kChunk => chunk | .kRevOut => revOut | _ => []⟩
      have hrun : kuSliceStep.run stA = stB := by
        dsimp only [kuSliceStep, Action.run, stA]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have hwsA : storeWorkSpace KuK.kIn KuK.kOut stA ≤ W := by rw [ku_storeWorkSpace]; simp [stA]; omega
      have hwsB : storeWorkSpace KuK.kIn KuK.kOut stB ≤ W := by rw [ku_storeWorkSpace]; simp [stB]; omega
      have r1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act kuSliceStep) stA 1 0 W stB :=
        runsWithin_congr_end (RunsWithin.act_le kuSliceStep stA hwsA (hrun ▸ hwsB)) hrun
      have r2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act kuSliceStep)) stB 1 0 W stB :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsB
      have hstA : (⟨(none, none, true, ()), fun k => match k with
        | .kIn => rem | .kCnt => List.replicate 0 false | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate lenRem false | .kChunk => chunk | .kRevOut => revOut | _ => []⟩ : Store kuΓ (Genσ Unit)) = stA := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
      rw [hstA]
      simpa [padTruncBits, stB] using (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
    | succ m ih =>
      intro usedCnt lenRem rem chunk revOut hsum hW
      let b0 := rem.head?.getD false
      let stA : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
        | .kIn => rem | .kCnt => List.replicate (m + 1) false | .kCnt2 => List.replicate usedCnt false
        | .kLen => List.replicate lenRem false | .kChunk => chunk | .kRevOut => revOut | _ => []⟩
      let stN : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
        | .kIn => rem.tail | .kCnt => List.replicate m false | .kCnt2 => List.replicate (usedCnt + 1) false
        | .kLen => List.replicate lenRem false | .kChunk => b0 :: chunk | .kRevOut => revOut | _ => []⟩
      have hrun : kuSliceStep.run stA = stN := by
        dsimp only [kuSliceStep, Action.run, stA]
        simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update, List.replicate_succ, b0]
      have hwsA : storeWorkSpace KuK.kIn KuK.kOut stA ≤ W := by rw [ku_storeWorkSpace]; simp [stA]; omega
      have hwsN : storeWorkSpace KuK.kIn KuK.kOut stN ≤ W := by rw [ku_storeWorkSpace]; simp [stN]; omega
      have r1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act kuSliceStep) stA 1 0 W stN :=
        runsWithin_congr_end (RunsWithin.act_le kuSliceStep stA hwsA (hrun ▸ hwsN)) hrun
      have rRest := ih (usedCnt + 1) lenRem rem.tail (b0 :: chunk) revOut (by omega) (by simp; omega)
      have hpad_step : (padTruncBits m rem.tail).reverse ++ (b0 :: chunk) =
          (padTruncBits (m + 1) rem).reverse ++ chunk := by
        cases rem with
        | nil =>
          simp only [padTruncBits, b0, List.tail_nil, List.head?_nil, Option.getD_none, List.take_nil,
            List.length_nil, Nat.sub_zero, List.nil_append, List.reverse_replicate]
          rw [List.replicate_succ', List.append_assoc]; rfl
        | cons x xs =>
          simp [padTruncBits, b0, List.take_succ_cons, List.reverse_append, List.reverse_cons, List.append_assoc]
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
          (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k with
      | kIn => exact list_drop_tail m rem
      | kChunk => exact hpad_step
      | _ => rfl
  -- Outer loop over remaining `k + 1` elements (after popping 1 token from `kLen`, `k` remain on `kLen`)
  have houter : ∀ (k : ℕ) (rem revOut : List Bool),
      k + 1 ≤ len → revOut.length + (k + 1) * (2 * B3 + 2) + 2 * B3 + len ≤ W →
      RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody)
        ⟨(none, none, true, ()), fun j => match j with
          | .kIn => rem | .kCnt => List.replicate B3 false
          | .kLen => List.replicate k false | .kRevOut => revOut | _ => []⟩
        ((k + 1) * (10 * B3 + 18) + 1) 0 W
        ⟨(none, none, false, ()), fun j => match j with
          | .kIn => rem.drop ((k + 1) * B3) | .kCnt => List.replicate B3 false
          | .kRevOut => (listBitEnc natEnc (kronUnpack B3 (k + 1) (bitsToNat rem))).reverse ++ revOut
          | _ => []⟩ := by
    intro k
    induction k with
    | zero =>
      intro rem revOut hk hW
      set d0 := bitsToNat rem % 2 ^ B3
      have hd0_enc : (stripLeadingFalse (padTruncBits B3 rem).reverse).reverse = natEnc d0 := by
        rw [stripLeadingFalse_reverse, ← natEnc_bitsToNat, bitsToNat_padTruncBits]
      have hd0_len : (natEnc d0).length ≤ B3 := by
        rw [← hd0_enc, List.length_reverse]
        exact le_trans (stripLeadingFalse_length_le _) (by rw [List.length_reverse, padTruncBits_length])
      let st0 : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), fun j => match j with
        | .kIn => rem | .kCnt => List.replicate B3 false | .kRevOut => revOut | _ => []⟩
      have hst0 : (⟨(none, none, true, ()), fun j => match j with
        | .kIn => rem | .kCnt => List.replicate B3 false
        | .kLen => List.replicate 0 false | .kRevOut => revOut | _ => []⟩ : Store kuΓ (Genσ Unit)) = st0 := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> rfl
      rw [hst0]
      let st1 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kChunk => (padTruncBits B3 rem).reverse | .kRevOut => revOut | _ => []⟩
      have rSl : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act kuSliceStep)) st0 (2 * B3 + 3) 0 W st1 := by
        have h := hslice B3 0 0 rem [] revOut (add_zero B3) (by simp at hW ⊢; omega)
        have h0 : (⟨(none, none, true, ()), fun j => match j with
          | .kIn => rem | .kCnt => List.replicate B3 false | .kCnt2 => List.replicate 0 false
          | .kLen => List.replicate 0 false | .kChunk => [] | .kRevOut => revOut | _ => []⟩ : Store kuΓ (Genσ Unit)) = st0 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> rfl
        rw [h0] at h
        refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp
      let st1t : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), st1.stk⟩
      have rS1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.act (.load (fun _ => (none, none, true, ())) .done)) st1 1 0 W st1t :=
        RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) st1 rSl.end_le_space rSl.end_le_space
      let st2 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kChunk => (natEnc d0).reverse | .kRevOut => revOut | _ => []⟩
      have rStr : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act (stripLeadStep KuK.kChunk))) st1t (2 * B3 + 3) 0 W st2 := by
        have hr := stripLeadLoop_spec KuK.kIn KuK.kOut KuK.kChunk (fun _ => prog) () st1.stk
          (padTruncBits B3 rem).reverse rfl W rS1.end_le_space
        rw [List.length_reverse, padTruncBits_length] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st1, Function.update, ← hd0_enc]
      let st3 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kBin => natEnc d0 | .kCnt2 => List.replicate B3 false
        | .kRevOut => revOut | _ => []⟩
      have rTr1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (transferMapStackProg KuK.kChunk KuK.kBin _root_.id genSl) st2 (2 * B3 + 2) 0 W st3 := by
        have hr := transferMapStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog)
          KuK.kChunk KuK.kBin (by decide) _root_.id genSl st2
        have hcond : (KuK.kChunk ≠ KuK.kIn ∧ KuK.kChunk ≠ KuK.kOut) ∨ KuK.kBin = KuK.kIn ∨ KuK.kBin = KuK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen : (st2.stk KuK.kChunk).length ≤ B3 := by simp [st2, hd0_len]
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl rStr.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st2, Function.update]
      let st3t : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), st3.stk⟩
      have rS2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.act (.load (fun _ => (none, none, true, ())) .done)) st3 1 0 W st3t :=
        RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) st3 rTr1.end_le_space rTr1.end_le_space
      let st4 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kRevOut => (doubleBits (natEnc d0)).reverse ++ revOut | _ => []⟩
      have rDbl : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act (dblPushStep KuK.kBin KuK.kRevOut))) st3t (2 * B3 + 3) 0 W st4 := by
        have hr := dblPushLoop_spec KuK.kIn KuK.kOut KuK.kBin KuK.kRevOut (by decide) (fun _ => prog)
          none () st3.stk (natEnc d0) revOut rfl rfl W
          (by rw [ku_storeWorkSpace]; simp [st3] at hW ⊢; omega)
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st3, Function.update]
      let st5 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kRevOut => (doubleBits (natEnc d0) ++ [true, false]).reverse ++ revOut | _ => []⟩
      let actDel : Action kuΓ (Genσ Unit) := .push KuK.kRevOut (fun _ => true) (.push KuK.kRevOut (fun _ => false) .done)
      have hrunDel : actDel.run st4 = st5 := by
        dsimp only [actDel, Action.run, st4]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [Function.update, List.reverse_append]
      have hws5 : storeWorkSpace KuK.kIn KuK.kOut st5 ≤ W := by
        rw [ku_storeWorkSpace]; simp [st5, doubleBits_length]; omega
      have rDel : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act actDel) st4 1 0 W st5 :=
        runsWithin_congr_end (RunsWithin.act_le actDel st4 rDbl.end_le_space (hrunDel ▸ hws5)) hrunDel
      let st6 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt => List.replicate B3 false
        | .kRevOut => (doubleBits (natEnc d0) ++ [true, false]).reverse ++ revOut | _ => []⟩
      have rTr2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (transferMapStackProg KuK.kCnt2 KuK.kCnt _root_.id genSl) st5 (2 * B3 + 2) 0 W st6 := by
        have hr := transferMapStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog)
          KuK.kCnt2 KuK.kCnt (by decide) _root_.id genSl st5
        have hcond : (KuK.kCnt2 ≠ KuK.kIn ∧ KuK.kCnt2 ≠ KuK.kOut) ∨ KuK.kCnt = KuK.kIn ∨ KuK.kCnt = KuK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen : (st5.stk KuK.kCnt2).length = B3 := by simp [st5]
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st5, Function.update, List.reverse_replicate]
      have hrunPop : popLen.run st6 = st6 := by
        dsimp only [popLen, Action.run, st6]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> simp [Function.update]
      have rPop : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act popLen) st6 1 0 W st6 :=
        runsWithin_congr_end (RunsWithin.act_le popLen st6 rTr2.end_le_space (by rw [hrunPop]; exact rTr2.end_le_space)) hrunPop
      have rExit : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody) st6 1 0 W st6 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl rTr2.end_le_space
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl
          (rSl.seq (rS1.seq (rStr.seq (rTr1.seq (rS2.seq (rDbl.seq (rDel.seq (rTr2.seq rPop)))))))) rExit).mono
          (by omega) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [kronUnpack, listBitEnc, d0]
    | succ k ih =>
      intro rem revOut hk hW
      set d0 := bitsToNat rem % 2 ^ B3
      have hd0_enc : (stripLeadingFalse (padTruncBits B3 rem).reverse).reverse = natEnc d0 := by
        rw [stripLeadingFalse_reverse, ← natEnc_bitsToNat, bitsToNat_padTruncBits]
      have hd0_len : (natEnc d0).length ≤ B3 := by
        rw [← hd0_enc, List.length_reverse]
        exact le_trans (stripLeadingFalse_length_le _) (by rw [List.length_reverse, padTruncBits_length])
      let st0 : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), fun j => match j with
        | .kIn => rem | .kCnt => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kRevOut => revOut | _ => []⟩
      let st1 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kChunk => (padTruncBits B3 rem).reverse
        | .kRevOut => revOut | _ => []⟩
      have hW_step : (k + 1) + B3 + 0 + B3 + revOut.length ≤ W := by
        have : (k + 2) * (2 * B3 + 2) = (k + 1) * (2 * B3 + 2) + (2 * B3 + 2) := by ring
        omega
      have rSl : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act kuSliceStep)) st0 (2 * B3 + 3) 0 W st1 := by
        have h := hslice B3 0 (k + 1) rem [] revOut (add_zero B3) hW_step
        have h0 : (⟨(none, none, true, ()), fun j => match j with
          | .kIn => rem | .kCnt => List.replicate B3 false | .kCnt2 => List.replicate 0 false
          | .kLen => List.replicate (k + 1) false | .kChunk => [] | .kRevOut => revOut | _ => []⟩ : Store kuΓ (Genσ Unit)) = st0 := by
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> rfl
        rw [h0] at h
        refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp
      let st1t : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), st1.stk⟩
      have rS1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.act (.load (fun _ => (none, none, true, ())) .done)) st1 1 0 W st1t :=
        RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) st1 rSl.end_le_space rSl.end_le_space
      let st2 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kChunk => (natEnc d0).reverse
        | .kRevOut => revOut | _ => []⟩
      have rStr : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act (stripLeadStep KuK.kChunk))) st1t (2 * B3 + 3) 0 W st2 := by
        have hr := stripLeadLoop_spec KuK.kIn KuK.kOut KuK.kChunk (fun _ => prog) () st1.stk
          (padTruncBits B3 rem).reverse rfl W rS1.end_le_space
        rw [List.length_reverse, padTruncBits_length] at hr
        refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st1, Function.update, ← hd0_enc]
      let st3 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kBin => natEnc d0 | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kRevOut => revOut | _ => []⟩
      have rTr1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (transferMapStackProg KuK.kChunk KuK.kBin _root_.id genSl) st2 (2 * B3 + 2) 0 W st3 := by
        have hr := transferMapStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog)
          KuK.kChunk KuK.kBin (by decide) _root_.id genSl st2
        have hcond : (KuK.kChunk ≠ KuK.kIn ∧ KuK.kChunk ≠ KuK.kOut) ∨ KuK.kBin = KuK.kIn ∨ KuK.kBin = KuK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen : (st2.stk KuK.kChunk).length ≤ B3 := by simp [st2, hd0_len]
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl rStr.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st2, Function.update]
      let st3t : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), st3.stk⟩
      have rS2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.act (.load (fun _ => (none, none, true, ())) .done)) st3 1 0 W st3t :=
        RunsWithin.act_le (.load (fun _ => (none, none, true, ())) .done) st3 rTr1.end_le_space rTr1.end_le_space
      let st4 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kRevOut => (doubleBits (natEnc d0)).reverse ++ revOut | _ => []⟩
      have hW_split : (k + 1 + 1) * (2 * B3 + 2) = (k + 1) * (2 * B3 + 2) + (2 * B3 + 2) := by ring
      have rDbl : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act (dblPushStep KuK.kBin KuK.kRevOut))) st3t (2 * B3 + 3) 0 W st4 := by
        have hr := dblPushLoop_spec KuK.kIn KuK.kOut KuK.kBin KuK.kRevOut (by decide) (fun _ => prog)
          none () st3.stk (natEnc d0) revOut rfl rfl W
          (by rw [ku_storeWorkSpace]; simp [st3]; omega)
        refine runsWithin_congr_end (hr.mono (by omega) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st3, Function.update]
      let newRev := (doubleBits (natEnc d0) ++ [true, false]).reverse ++ revOut
      have hnewRev_len : newRev.length ≤ revOut.length + (2 * B3 + 2) := by
        simp [newRev, doubleBits_length]; omega
      let st5 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt2 => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kRevOut => newRev | _ => []⟩
      let actDel : Action kuΓ (Genσ Unit) := .push KuK.kRevOut (fun _ => true) (.push KuK.kRevOut (fun _ => false) .done)
      have hrunDel : actDel.run st4 = st5 := by
        dsimp only [actDel, Action.run, st4]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [Function.update, newRev, List.reverse_append]
      have hws5 : storeWorkSpace KuK.kIn KuK.kOut st5 ≤ W := by
        rw [ku_storeWorkSpace]; simp [st5]; omega
      have rDel : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act actDel) st4 1 0 W st5 :=
        runsWithin_congr_end (RunsWithin.act_le actDel st4 rDbl.end_le_space (hrunDel ▸ hws5)) hrunDel
      let st6 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt => List.replicate B3 false
        | .kLen => List.replicate (k + 1) false | .kRevOut => newRev | _ => []⟩
      have rTr2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
          (transferMapStackProg KuK.kCnt2 KuK.kCnt _root_.id genSl) st5 (2 * B3 + 2) 0 W st6 := by
        have hr := transferMapStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog)
          KuK.kCnt2 KuK.kCnt (by decide) _root_.id genSl st5
        have hcond : (KuK.kCnt2 ≠ KuK.kIn ∧ KuK.kCnt2 ≠ KuK.kOut) ∨ KuK.kCnt = KuK.kIn ∨ KuK.kCnt = KuK.kOut :=
          .inl ⟨by decide, by decide⟩
        have hlen : (st5.stk KuK.kCnt2).length = B3 := by simp [st5]
        simp only [hcond, ↓reduceIte, add_zero, hlen] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws5) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; cases j <;> simp [st5, Function.update, List.reverse_replicate]
      let st7 : Store kuΓ (Genσ Unit) := ⟨(none, none, true, ()), fun j => match j with
        | .kIn => rem.drop B3 | .kCnt => List.replicate B3 false
        | .kLen => List.replicate k false | .kRevOut => newRev | _ => []⟩
      have hrunPop : popLen.run st6 = st7 := by
        dsimp only [popLen, Action.run, st6]
        simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> simp [Function.update]
      have hws7 : storeWorkSpace KuK.kIn KuK.kOut st7 ≤ W := by
        rw [ku_storeWorkSpace]; simp [st7]; omega
      have rPop : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act popLen) st6 1 0 W st7 :=
        runsWithin_congr_end (RunsWithin.act_le popLen st6 rTr2.end_le_space (hrunPop ▸ hws7)) hrunPop
      have rRest := ih (rem.drop B3) newRev (by omega) (by omega)
      refine runsWithin_congr_end
        ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl
          (rSl.seq (rS1.seq (rStr.seq (rTr1.seq (rS2.seq (rDbl.seq (rDel.seq (rTr2.seq rPop)))))))) rRest).mono
          (by have : (k + 1 + 1) * (10 * B3 + 18) = (k + 1) * (10 * B3 + 18) + (10 * B3 + 18) := by ring
              omega) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j with
      | kIn =>
        simp only [List.drop_drop, show B3 + (k + 1) * B3 = (k + 2) * B3 by ring]
      | kRevOut =>
        simp only [kronUnpack, listBitEnc, List.reverse_append, List.append_assoc, newRev, d0, bitsToNat_drop]
      | _ => rfl
  -- Dispatch on `len = 0` vs `len = k + 1`
  cases hlen_eq : len with
  | zero =>
    have hrunP0 : popLen.run s5 = s5 := by
      dsimp only [popLen, Action.run, s5]
      simp only [hlen_eq, List.replicate_zero, List.head?_nil, List.tail_nil, Option.isSome_none]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> simp [Function.update]
    have rP0 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act popLen) s5 1 0 W s5 :=
      runsWithin_congr_end (RunsWithin.act_le popLen s5 rB2u2.end_le_space (by rw [hrunP0]; exact rB2u2.end_le_space)) hrunP0
    have rLoop0 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody) s5 1 0 W s5 :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl rB2u2.end_le_space
    let s6 : Store kuΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun k => match k with | .kCnt => List.replicate B3 false | _ => []⟩
    have rClr1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (clearStackProg KuK.kIn genSl) s5 (2 * ln.length + 2) 0 W s6 := by
      have hr := clearStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog) KuK.kIn genSl s5
      have hlenI : (s5.stk KuK.kIn).length = ln.length := rfl
      rw [hlenI] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rB2u2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp [s5, Function.update, hlen_eq]
    let s7 : Store kuΓ (Genσ Unit) := ⟨(none, none, false, ()), fun _ => []⟩
    have rClr2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (clearStackProg KuK.kCnt genSl) s6 (2 * B3 + 2) 0 W s7 := by
      have hr := clearStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog) KuK.kCnt genSl s6
      have hlenC : (s6.stk KuK.kCnt).length = B3 := by simp [s6]
      rw [hlenC] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rClr1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp [s6, Function.update]
    have rOut : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
        (transferMapStackProg KuK.kRevOut KuK.kOut _root_.id genSl) s7 2 0 W
        (haltStore KuK.kOut (none, none, false, ()) ((listBitEnc natEnc (kronUnpack B3 len N)).map (Equiv.refl Bool))) := by
      have hr := transferMapStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog)
        KuK.kRevOut KuK.kOut (by decide) _root_.id genSl s7
      simp only [or_true, ↓reduceIte, add_zero] at hr
      refine runsWithin_congr_end (hr.mono (by simp [s7]) le_rfl rClr2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp [s7, Function.update, hlen_eq, kronUnpack, listBitEnc]
    simp only [← hlen_eq]
    exact (rLoad1.seq (rPop1.seq (rB2u1.seq (rLoad2.seq (rPop2.seq (rB2u2.seq
      (rP0.seq (rLoop0.seq (rClr1.seq (rClr2.seq rOut)))))))))).mono
      (by omega)
      (by simp) (by simp only [max_self]; exact le_rfl)
  | succ k =>
    let s5p : Store kuΓ (Genσ Unit) :=
      ⟨(none, none, true, ()), fun j => match j with
        | .kIn => ln | .kCnt => List.replicate B3 false | .kLen => List.replicate k false | _ => []⟩
    have hrunP1 : popLen.run s5 = s5p := by
      dsimp only [popLen, Action.run, s5]
      simp only [hlen_eq, List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> simp [Function.update]
    have hws5p : storeWorkSpace KuK.kIn KuK.kOut s5p ≤ W := by rw [ku_storeWorkSpace]; simp [s5p]; omega
    have rP1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.act popLen) s5 1 0 W s5p :=
      runsWithin_congr_end (RunsWithin.act_le popLen s5 rB2u2.end_le_space (hrunP1 ▸ hws5p)) hrunP1
    let s6 : Store kuΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun j => match j with
        | .kIn => ln.drop (len * B3) | .kCnt => List.replicate B3 false
        | .kRevOut => (listBitEnc natEnc (kronUnpack B3 len N)).reverse | _ => []⟩
    have rLoop : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) elemBody)
        s5p (len * (10 * B3 + 18) + 1) 0 W s6 := by
      have h := houter k ln [] (by omega)
        (by have : (k + 1) * (2 * B3 + 2) = 2 * len * B3 + 2 * len := by rw [hlen_eq]; ring
            simp; omega)
      have hs5p_eq : (⟨(none, none, true, ()), fun j => match j with
          | .kIn => ln | .kCnt => List.replicate B3 false
          | .kLen => List.replicate k false | .kRevOut => [] | _ => []⟩ : Store kuΓ (Genσ Unit)) = s5p := by
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext j; cases j <;> rfl
      rw [hs5p_eq, ← hlen_eq, bitsToNat_natEnc] at h
      refine runsWithin_congr_end h ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp
    let s7 : Store kuΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun j => match j with
        | .kCnt => List.replicate B3 false
        | .kRevOut => (listBitEnc natEnc (kronUnpack B3 len N)).reverse | _ => []⟩
    have rClr1 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (clearStackProg KuK.kIn genSl) s6 (2 * ln.length + 2) 0 W s7 := by
      have hr := clearStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog) KuK.kIn genSl s6
      have hlenI : (s6.stk KuK.kIn).length ≤ ln.length := by simp [s6]
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl rLoop.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp [s6, Function.update]
    let s8 : Store kuΓ (Genσ Unit) :=
      ⟨(none, none, false, ()), fun j => match j with
        | .kRevOut => (listBitEnc natEnc (kronUnpack B3 len N)).reverse | _ => []⟩
    have rClr2 : RunsWithin KuK.kIn KuK.kOut (fun _ => prog) (clearStackProg KuK.kCnt genSl) s7 (2 * B3 + 2) 0 W s8 := by
      have hr := clearStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog) KuK.kCnt genSl s7
      have hlenC : (s7.stk KuK.kCnt).length = B3 := by simp [s7]
      rw [hlenC] at hr
      refine runsWithin_congr_end (hr.mono le_rfl le_rfl rClr1.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp [s7, Function.update]
    have hout_len : (listBitEnc natEnc (kronUnpack B3 len N)).length ≤ 2 * len * B3 + 2 * len :=
      kronUnpack_bitLen_le B3 len N
    have rOut : RunsWithin KuK.kIn KuK.kOut (fun _ => prog)
        (transferMapStackProg KuK.kRevOut KuK.kOut _root_.id genSl) s8 (4 * len * B3 + 4 * len + 2) 0 W
        (haltStore KuK.kOut (none, none, false, ()) ((listBitEnc natEnc (kronUnpack B3 len N)).map (Equiv.refl Bool))) := by
      have hr := transferMapStackProg_spec (k₀ := KuK.kIn) (k₁ := KuK.kOut) (body := fun _ => prog)
        KuK.kRevOut KuK.kOut (by decide) _root_.id genSl s8
      have hlenO : (s8.stk KuK.kRevOut).length ≤ 2 * len * B3 + 2 * len := by simp [s8, hout_len]
      simp only [or_true, ↓reduceIte, add_zero] at hr
      have h4 : 4 * len * B3 = 2 * (2 * len * B3) := by ring
      refine runsWithin_congr_end (hr.mono (by omega) le_rfl rClr2.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext j; cases j <;> simp [s8, Function.update]
    have hmul_eq : len * (10 * B3 + 18) = 10 * (len * B3) + 18 * len := by ring
    have hmul4 : 4 * len * B3 = 4 * (len * B3) := by ring
    have hmul16 : 16 * len * B3 = 16 * (len * B3) := by ring
    simp only [← hlen_eq]
    exact (rLoad1.seq (rPop1.seq (rB2u1.seq (rLoad2.seq (rPop2.seq (rB2u2.seq
      (rP1.seq (rLoop.seq (rClr1.seq (rClr2.seq rOut)))))))))).mono
      (by omega)
      (by simp) (by simp only [max_self]; exact le_rfl)

lemma tmKronUnpack_timeOf_le (p : ℕ × (ℕ × ℕ)) :
    tmKronUnpack.timeOf p ≤
      16 * p.2.1 * p.1 + 48 * p.2.1 + 30 * p.1 + 20 * (natEnc p.1).length +
        20 * (natEnc p.2.1).length + 2 * (natEnc p.2.2).length + 42 := le_rfl

lemma tmKronUnpack_spaceOf_le (p : ℕ × (ℕ × ℕ)) :
    tmKronUnpack.spaceOf p ≤
      4 * p.2.1 * p.1 + 6 * p.2.1 + 4 * p.1 + 3 * (natEnc p.1).length +
        3 * (natEnc p.2.1).length + (natEnc p.2.2).length + 9 := by
  change (2 * p.2.1 * p.1 + 4 * p.2.1 + 4 * p.1 + (natEnc p.1).length + (natEnc p.2.1).length + 4) +
    0 + 1 + (nat3Enc p).length + (listBitEnc natEnc (kronUnpack p.1 p.2.1 p.2.2)).length ≤ _
  have hout := kronUnpack_bitLen_le p.1 p.2.1 p.2.2
  simp only [nat3Enc, nat2Enc, pairBitEnc_length]
  have h4 : 4 * p.2.1 * p.1 = 2 * (2 * p.2.1 * p.1) := by ring
  omega

/-! ### Linear-Time List Length (`tmListLen`) & Fast Integer Polynomial Multiplication (`tmPolyMulInt`) -/

private lemma bitsToNat_replicate_true (m : ℕ) :
    bitsToNat (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, bitsToNat, ih, ite_true]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

private lemma stripTrailingFalse_replicate_true (m : ℕ) :
    stripTrailingFalse (List.replicate m true) = List.replicate m true := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, stripTrailingFalse, ih]
    cases k <;> rfl

private lemma natEnc_two_pow_sub_one (m : ℕ) :
    natEnc (2 ^ m - 1) = List.replicate m true := by
  rw [← bitsToNat_replicate_true m, natEnc_bitsToNat, stripTrailingFalse_replicate_true]

private inductive MaskK | kIn | kOut deriving DecidableEq
private instance : Fintype MaskK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def maskΓ : MaskK → Type := fun _ => Bool

private lemma mask_storeWorkSpace (st : Store maskΓ (Genσ Unit)) :
    storeWorkSpace MaskK.kIn MaskK.kOut st = 0 := by
  unfold storeWorkSpace
  have hfilt : (Finset.univ.filter (fun k : MaskK => k ≠ MaskK.kIn ∧ k ≠ MaskK.kOut)) = ∅ := by
    ext k; cases k <;> simp
  rw [hfilt, Finset.sum_empty]

private def maskLenStep : Action maskΓ (Genσ Unit) :=
  .pop .kIn (fun _ o => (none, o, o.isSome, ()))
    (.branch (fun v => v.2.2.1)
      (.pop .kIn (fun v _ => (none, v.2.1, true, ()))
        (.branch (fun v => v.2.1.getD false)
          (.push .kOut (fun _ => true) (.load (fun _ => (none, none, true, ())) .done))
          (.load (fun _ => (none, none, true, ())) .done)))
      (.load (fun _ => (none, none, false, ())) .done))

private noncomputable def tmListMaskLen {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea) natEnc (fun xs => 2 ^ xs.length - 1) := by
  let prog : Prog Unit maskΓ (Genσ Unit) :=
    .seq (.act (.load (fun _ => (none, none, true, ())) .done))
         (.loop (fun v => v.2.2.1) (.act maskLenStep))
  refine TM2Spec.of_stackProg (K := MaskK) (Γ := maskΓ) (σ := Genσ Unit) (P := Unit)
    (listBitEnc ea) natEnc (fun xs => 2 ^ xs.length - 1)
    .kIn .kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => ⟨trivial, ⟨⟨⟨by decide, trivial⟩, trivial⟩, trivial⟩⟩)
    (fun _ => ⟨trivial, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩⟩)
    (fun xs => (listBitEnc ea xs).length + 4) 0 (fun _ => 0)
    (fun xs => ?_)
  have hloop : ∀ (ys : List α) (acc : List Bool),
      RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act maskLenStep))
        ⟨(none, none, true, ()), fun k => match k with | .kIn => listBitEnc ea ys | .kOut => acc⟩
        ((listBitEnc ea ys).length + 3) 0 0
        ⟨(none, none, false, ()), fun k => match k with | .kIn => [] | .kOut => List.replicate ys.length true ++ acc⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro acc
      let st0 : Store maskΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with | .kIn => [] | .kOut => acc⟩
      let st1 : Store maskΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with | .kIn => [] | .kOut => acc⟩
      have hrun : maskLenStep.run st0 = st1 := by
        dsimp only [maskLenStep, Action.run, st0]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [Function.update]
      have r1 : RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.act maskLenStep) st0 1 0 0 st1 :=
        runsWithin_congr_end (RunsWithin.act_le maskLenStep st0 (by rw [mask_storeWorkSpace]) (by rw [mask_storeWorkSpace])) hrun
      have r2 : RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act maskLenStep)) st1 1 0 0 st1 :=
        (RunsWithin.loop_false rfl).mono le_rfl le_rfl (by rw [mask_storeWorkSpace])
      simpa [listBitEnc, st0, st1] using
        (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)
    | cons x rest ih =>
      intro acc
      have hskip : ∀ (l : List Bool),
          RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act maskLenStep))
            ⟨(none, none, true, ()), fun k => match k with
              | .kIn => doubleBits l ++ [true, false] ++ listBitEnc ea rest | .kOut => acc⟩
            (2 * l.length + 2 + (listBitEnc ea rest).length + 3) 0 0
            ⟨(none, none, false, ()), fun k => match k with
              | .kIn => [] | .kOut => List.replicate (rest.length + 1) true ++ acc⟩ := by
        intro l
        induction l with
        | nil =>
          let st0 : Store maskΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => [true, false] ++ listBitEnc ea rest | .kOut => acc⟩
          let st1 : Store maskΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => listBitEnc ea rest | .kOut => true :: acc⟩
          have hrun : maskLenStep.run st0 = st1 := by
            dsimp only [maskLenStep, Action.run, st0]
            simp only [List.cons_append, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [Function.update]
          have r1 : RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.act maskLenStep) st0 1 0 0 st1 :=
            runsWithin_congr_end (RunsWithin.act_le maskLenStep st0 (by rw [mask_storeWorkSpace]) (by rw [mask_storeWorkSpace])) hrun
          have rRest := ih (true :: acc)
          refine runsWithin_congr_end
            ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | kIn => rfl
          | kOut => rw [List.replicate_succ', List.append_assoc]; rfl
        | cons b bs ihb =>
          let st0 : Store maskΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => false :: b :: (doubleBits bs ++ [true, false] ++ listBitEnc ea rest) | .kOut => acc⟩
          let st1 : Store maskΓ (Genσ Unit) := ⟨(none, none, true, ()), fun k => match k with
            | .kIn => doubleBits bs ++ [true, false] ++ listBitEnc ea rest | .kOut => acc⟩
          have hrun : maskLenStep.run st0 = st1 := by
            dsimp only [maskLenStep, Action.run, st0]
            simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [Function.update]
          have r1 : RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.act maskLenStep) st0 1 0 0 st1 :=
            runsWithin_congr_end (RunsWithin.act_le maskLenStep st0 (by rw [mask_storeWorkSpace]) (by rw [mask_storeWorkSpace])) hrun
          simpa [doubleBits, st0] using
            (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 ihb).mono (by simp; omega) (by simp) (by simp)
      have hlen_c : 2 * (ea x).length + 2 + (listBitEnc ea rest).length + 3 = (listBitEnc ea (x :: rest)).length + 3 := by
        simp [listBitEnc, doubleBits_length]; omega
      simpa [listBitEnc, hlen_c] using (hskip (ea x)).mono (le_of_eq hlen_c) le_rfl le_rfl
  let s0 : Store maskΓ (Genσ Unit) := ⟨(none, none, false, ()), fun k => match k with | .kIn => listBitEnc ea xs | .kOut => []⟩
  let s1 : Store maskΓ (Genσ Unit) := ⟨(none, none, true, ()), s0.stk⟩
  have hs0 : initStore MaskK.kIn (none, none, false, ()) ((listBitEnc ea xs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  have r0 : RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog)
      (.act (.load (fun _ => (none, none, true, ())) .done)) s0 1 0 0 s1 :=
    RunsWithin.act_le _ s0 (by rw [mask_storeWorkSpace]) (by rw [mask_storeWorkSpace])
  have rL := hloop xs []
  have rL' : RunsWithin MaskK.kIn MaskK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) (.act maskLenStep))
      s1 ((listBitEnc ea xs).length + 3) 0 0
      (haltStore MaskK.kOut (none, none, false, ()) ((natEnc (2 ^ xs.length - 1)).map (Equiv.refl Bool))) := by
    refine runsWithin_congr_end rL ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [natEnc_two_pow_sub_one]
  exact (r0.seq rL').mono (by omega) (by simp) (by simp)

lemma list_length_le_listBitEnc {α : Type} (ea : α → List Bool) (xs : List α) :
    xs.length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih => simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]; omega

/-- Linear-time list length `xs ↦ xs.length` in `O((listBitEnc ea xs).length + 1)` time and space. -/
noncomputable def tmListLen {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea) natEnc List.length :=
  (TM2Spec.comp (tmListMaskLen ea) tmNatBitLen).weaken
    (fun xs => by simp [natEnc_two_pow_sub_one])
    (fun xs => 50 * (listBitEnc ea xs).length + 60)
    (fun xs => 10 * (listBitEnc ea xs).length + 12)
    (fun xs => by
      have hlen_xs : xs.length ≤ (listBitEnc ea xs).length := list_length_le_listBitEnc ea xs
      have hm_len : (natEnc (2 ^ xs.length - 1)).length = xs.length := by simp [natEnc_two_pow_sub_one]
      have hcomp := tm2Spec_comp_timeOf (tmListMaskLen ea) tmNatBitLen xs
      have h1 : (tmListMaskLen ea).timeOf xs = (listBitEnc ea xs).length + 6 := rfl
      have h2 := tmNatBitLen_timeOf_le (2 ^ xs.length - 1)
      have hout : (natEnc (natEnc (2 ^ xs.length - 1)).length).length ≤ xs.length := by
        rw [hm_len]; exact natEnc_length_le_self xs.length
      rw [h1] at hcomp; rw [hm_len] at h2
      have hmid : (natEnc (2 ^ xs.length - 1)).length ≤ (listBitEnc ea xs).length := by omega
      omega)
    (fun xs => by
      have hlen_xs : xs.length ≤ (listBitEnc ea xs).length := list_length_le_listBitEnc ea xs
      have hm_len : (natEnc (2 ^ xs.length - 1)).length = xs.length := by simp [natEnc_two_pow_sub_one]
      have hcomp := tm2Spec_comp_spaceOf_le (tmListMaskLen ea) tmNatBitLen xs
      have h1 : (tmListMaskLen ea).spaceOf xs ≤ (listBitEnc ea xs).length + xs.length + 1 := by
        change 0 + 0 + 1 + (listBitEnc ea xs).length + (natEnc (2 ^ xs.length - 1)).length ≤ _
        rw [hm_len]; omega
      have h2 := tmNatBitLen_spaceOf_le (2 ^ xs.length - 1)
      have hout : (natEnc (natEnc (2 ^ xs.length - 1)).length).length ≤ xs.length := by
        rw [hm_len]; exact natEnc_length_le_self xs.length
      rw [hm_len] at h2
      have hmid : (natEnc (2 ^ xs.length - 1)).length ≤ (listBitEnc ea xs).length := by omega
      omega)

lemma tmListLen_timeOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListLen ea).timeOf xs ≤ 50 * (listBitEnc ea xs).length + 60 := le_rfl

lemma tmListLen_spaceOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListLen ea).spaceOf xs ≤ 10 * (listBitEnc ea xs).length + 12 := le_rfl

/-- Encoding of `(B3, (a, b))` for integer polynomial multiplication. -/
def polyMulNatInEnc : ℕ × (List ℕ × List ℕ) → List Bool :=
  pairBitEnc natEnc (pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc))

/-- **Fast Integer Polynomial Multiplication via Kronecker Packing (`tmPolyMulInt M`)**:
maps `(B3, (a, b)) ↦ kronUnpack B3 (a.length + b.length) (kronPack B3 a * kronPack B3 b)`
using linear-scan `tmKronPack`, one call to `tmNatMul M`, and linear-scan `tmKronUnpack`. -/
noncomputable def tmPolyMulInt
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulNatInEnc (listBitEnc natEnc)
      (fun p => kronUnpack p.1 (p.2.1.length + p.2.2.length) (kronPack p.1 p.2.1 * kronPack p.1 p.2.2)) :=
  let eL := listBitEnc natEnc
  let eLL := pairBitEnc eL eL
  let mB3 := TM2Spec.fst natEnc eLL
  let mA := TM2Spec.comp (TM2Spec.snd natEnc eLL) (TM2Spec.fst eL eL)
  let mB := TM2Spec.comp (TM2Spec.snd natEnc eLL) (TM2Spec.snd eL eL)
  let mPackA := TM2Spec.comp (TM2Spec.pair mB3 mA) tmKronPack
  let mPackB := TM2Spec.comp (TM2Spec.pair mB3 mB) tmKronPack
  let mProd := TM2Spec.comp (TM2Spec.pair mPackA mPackB) (tmNatMul M)
  let mLenA := TM2Spec.comp mA (tmListLen natEnc)
  let mLenB := TM2Spec.comp mB (tmListLen natEnc)
  let mLen := TM2Spec.comp (TM2Spec.pair mLenA mLenB) tmNatAdd
  TM2Spec.comp (TM2Spec.pair mB3 (TM2Spec.pair mLen mProd)) tmKronUnpack

/-- **Exactness of `tmPolyMulInt M` (linking directly to `kronPack_mul_exact`)**:
whenever every coefficient of `a, b` is `< 2^(B3 / 2)` and `a.length * (2^(B3 / 2))^2 < 2^B3`,
`tmPolyMulInt M` computes the exact discrete convolution `polyMulNat a b`! -/
theorem tmPolyMulInt_exact
    (B3 : ℕ) (a b : List ℕ)
    (ha : ∀ c ∈ a, c < 2 ^ (B3 / 2)) (hb : ∀ c ∈ b, c < 2 ^ (B3 / 2))
    (hB3 : a.length * (2 ^ (B3 / 2)) ^ 2 < 2 ^ B3) :
    kronUnpack B3 (a.length + b.length) (kronPack B3 a * kronPack B3 b) = polyMulNat a b :=
  kronPack_mul_exact ha hb (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self B3 2)) hB3

lemma listBitEnc_nat_length_le_of_lt (B3 : ℕ) (xs : List ℕ) (h : ∀ c ∈ xs, c < 2 ^ B3) :
    (listBitEnc natEnc xs).length ≤ 2 * xs.length * B3 + 2 * xs.length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    have hx : (natEnc x).length ≤ B3 := by
      rw [natEnc_length, Nat.size_le]; exact h x (by simp)
    have hrest := ih (fun c hc => h c (by simp [hc]))
    have hmul : 2 * (rest.length + 1) * B3 = 2 * rest.length * B3 + 2 * B3 := by ring
    omega

private lemma comp_time_bound {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) {B : ℕ}
    (h : 2 * M₁.timeOf a + 2 * M₂.timeOf (f a) +
      4 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g (f a))).length + 18 ≤ B) :
    (TM2Spec.comp M₁ M₂).timeOf a ≤ B := by
  rw [tm2Spec_comp_timeOf]; exact h

private lemma comp_space_bound {α β γ αΓ βΓ γΓ : Type}
    [Fintype αΓ] [Fintype βΓ] [Fintype γΓ] [Inhabited αΓ] [Inhabited βΓ] [Inhabited γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec eb ec g) (a : α) {B : ℕ}
    (h : M₁.spaceOf a + M₂.spaceOf (f a) +
      2 * (ea a).length + (eb (f a)).length + 2 * (ec (g (f a))).length + 1 ≤ B) :
    (TM2Spec.comp M₁ M₂).spaceOf a ≤ B :=
  le_trans (tm2Spec_comp_spaceOf_le M₁ M₂ a) h

private lemma pair_time_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) {B : ℕ}
    (h : 2 * M₁.timeOf a + 2 * M₂.timeOf a +
      6 * (ea a).length + 4 * (eb (f a)).length + 4 * (ec (g a)).length + 22 ≤ B) :
    (TM2Spec.pair M₁ M₂).timeOf a ≤ B := by
  rw [tm2Spec_pair_timeOf]; exact h

private lemma pair_space_bound {α β γ : Type}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {f : α → β} {g : α → γ}
    (M₁ : TM2Spec ea eb f) (M₂ : TM2Spec ea ec g) (a : α) {B : ℕ}
    (h : M₁.spaceOf a + M₂.spaceOf a +
      3 * (ea a).length + 3 * (eb (f a)).length + 2 * (ec (g a)).length + 3 ≤ B) :
    (TM2Spec.pair M₁ M₂).spaceOf a ≤ B :=
  le_trans (tm2Spec_pair_spaceOf_le M₁ M₂ a) h

private lemma cond_time_bound {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α) {B : ℕ}
    (h : 2 * M_test.timeOf a + 2 * (if p a then M_t.timeOf a else M_f.timeOf a) +
      6 * (ea a).length + 4 * (eb (if p a then f a else g a)).length + 20 ≤ B) :
    (TM2Spec.cond M_test M_t M_f).timeOf a ≤ B := by
  rw [tm2Spec_cond_timeOf]; exact h

private lemma cond_space_bound {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    {p : α → Bool} {f g : α → β}
    (M_test : TM2Spec ea boolBitEnc p) (M_t : TM2Spec ea eb f) (M_f : TM2Spec ea eb g) (a : α) {B : ℕ}
    (h : M_test.spaceOf a + (if p a then M_t.spaceOf a else M_f.spaceOf a) +
      3 * (ea a).length + 2 * (eb (if p a then f a else g a)).length + 1 ≤ B) :
    (TM2Spec.cond M_test M_t M_f).spaceOf a ≤ B :=
  le_trans (tm2Spec_cond_spaceOf_le M_test M_t M_f a) h

/-- Time bound for `tmPolyMulInt M`:
`O(mulTimeBound M ((a.length + b.length) * B3) + (a.length + b.length) * (B3 + 1) + |B3| + |a| + |b| + 1)`. -/
theorem tmPolyMulInt_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (List ℕ × List ℕ)) :
    (tmPolyMulInt M).timeOf p ≤
      32 * mulTimeBound M ((p.2.1.length + p.2.2.length) * p.1) +
        80000 * ((p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) +
          p.1 + (natEnc p.1).length + (listBitEnc natEnc p.2.1).length +
          (listBitEnc natEnc p.2.2).length + 1) + 120000 := by
  rcases p with ⟨B3, a, b⟩
  let L := a.length + b.length
  let S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc natEnc a).length + (listBitEnc natEnc b).length + 1
  have ha_len : a.length ≤ (listBitEnc natEnc a).length := list_length_le_listBitEnc natEnc a
  have hb_len : b.length ≤ (listBitEnc natEnc b).length := list_length_le_listBitEnc natEnc b
  have haB : a.length * B3 ≤ L * B3 := Nat.mul_le_mul_right B3 (by dsimp only [L]; omega)
  have hbB : b.length * B3 ≤ L * B3 := Nat.mul_le_mul_right B3 (by dsimp only [L]; omega)
  have hpA_len : (natEnc (kronPack B3 a)).length ≤ a.length * B3 := kronPack_length_le B3 a
  have hpB_len : (natEnc (kronPack B3 b)).length ≤ b.length * B3 := kronPack_length_le B3 b
  have hprod_len : (natEnc (kronPack B3 a * kronPack B3 b)).length ≤ L * B3 := by
    have h1 := natEnc_length_mul_le (kronPack B3 a) (kronPack B3 b)
    have h2 : a.length * B3 + b.length * B3 = L * B3 := by dsimp only [L]; ring
    omega
  have hmul_le : M.time ((natEnc (kronPack B3 a)).length + (natEnc (kronPack B3 b)).length) ≤
      mulTimeBound M (L * B3) := by
    apply le_mulTimeBound
    have : a.length * B3 + b.length * B3 = L * B3 := by dsimp only [L]; ring
    omega
  have hlenA_enc : (natEnc a.length).length ≤ (listBitEnc natEnc a).length := le_trans (natEnc_length_le_self _) ha_len
  have hlenB_enc : (natEnc b.length).length ≤ (listBitEnc natEnc b).length := le_trans (natEnc_length_le_self _) hb_len
  have hlenL_enc : (natEnc L).length ≤ L := natEnc_length_le_self L
  have hout_len : (listBitEnc natEnc (kronUnpack B3 L (kronPack B3 a * kronPack B3 b))).length ≤ 2 * L * B3 + 2 * L :=
    kronUnpack_bitLen_le B3 L _
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have ha_S : (listBitEnc natEnc a).length ≤ S := by dsimp only [S]; omega
  have hb_S : (listBitEnc natEnc b).length ≤ S := by dsimp only [S]; omega
  have hLB_S : L * B3 ≤ S := by dsimp only [S]; omega
  have hL_S : L ≤ S := by dsimp only [S]; omega
  have hB3v_S : B3 ≤ S := by dsimp only [S]; omega
  have h1_S : 1 ≤ S := by dsimp only [S]; omega
  have hS1 : (natEnc B3).length + (listBitEnc natEnc a).length + (listBitEnc natEnc b).length +
      L * B3 + L + B3 + 1 ≤ S := by
    dsimp only [S]; omega
  let eL := listBitEnc natEnc
  let eLL := pairBitEnc eL eL
  let mB3 := TM2Spec.fst natEnc eLL
  let mA := TM2Spec.comp (TM2Spec.snd natEnc eLL) (TM2Spec.fst eL eL)
  let mB := TM2Spec.comp (TM2Spec.snd natEnc eLL) (TM2Spec.snd eL eL)
  let mPackA := TM2Spec.comp (TM2Spec.pair mB3 mA) tmKronPack
  let mPackB := TM2Spec.comp (TM2Spec.pair mB3 mB) tmKronPack
  let mProd := TM2Spec.comp (TM2Spec.pair mPackA mPackB) (tmNatMul M)
  let mLenA := TM2Spec.comp mA (tmListLen natEnc)
  let mLenB := TM2Spec.comp mB (tmListLen natEnc)
  let mLen := TM2Spec.comp (TM2Spec.pair mLenA mLenB) tmNatAdd
  have htB3 : mB3.timeOf (B3, (a, b)) ≤ 10 * S + 16 := by
    dsimp only [mB3]; rw [tm2Spec_fst_timeOf]; dsimp only
    simp only [eLL, eL, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S]
  have htA : mA.timeOf (B3, (a, b)) ≤ 80 * S + 140 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; dsimp only
    simp only [eLL, eL, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S]
  have htB : mB.timeOf (B3, (a, b)) ≤ 80 * S + 140 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; dsimp only
    simp only [eLL, eL, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S]
  have htPA : (TM2Spec.pair mB3 mA).timeOf (B3, (a, b)) ≤ 220 * S + 360 := by
    apply pair_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [htB3, htA, hB3_S, ha_S, hb_S]
  have htPackA : mPackA.timeOf (B3, (a, b)) ≤ 720 * S + 900 := by
    apply comp_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hkp := tmKronPack_timeOf_le (B3, a)
    have h36 : 36 * a.length * B3 = 36 * (a.length * B3) := Nat.mul_assoc _ _ _
    have haL : a.length ≤ L := by dsimp only [L]; omega
    linarith only [htPA, hkp, h36, haB, haL, hpA_len, hB3_S, ha_S, hb_S, hLB_S, hL_S, hB3v_S]
  have htPB : (TM2Spec.pair mB3 mB).timeOf (B3, (a, b)) ≤ 220 * S + 360 := by
    apply pair_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [htB3, htB, hB3_S, ha_S, hb_S]
  have htPackB : mPackB.timeOf (B3, (a, b)) ≤ 720 * S + 900 := by
    apply comp_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hkp := tmKronPack_timeOf_le (B3, b)
    have h36 : 36 * b.length * B3 = 36 * (b.length * B3) := Nat.mul_assoc _ _ _
    have hbL : b.length ≤ L := by dsimp only [L]; omega
    linarith only [htPB, hkp, h36, hbB, hbL, hpB_len, hB3_S, ha_S, hb_S, hLB_S, hL_S, hB3v_S]
  have htPAB : (TM2Spec.pair mPackA mPackB).timeOf (B3, (a, b)) ≤ 3000 * S + 3700 := by
    apply pair_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [htPackA, htPackB, hpA_len, hpB_len, haB, hbB, hB3_S, ha_S, hb_S, hLB_S]
  have htProd : mProd.timeOf (B3, (a, b)) ≤ 4 * mulTimeBound M (L * B3) + 6200 * S + 7800 := by
    apply comp_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hmul := tmNatMul_timeOf_le M (kronPack B3 a, kronPack B3 b)
    have h2 : a.length * B3 + b.length * B3 = L * B3 := by dsimp only [L]; ring
    linarith only [htPAB, hmul, hmul_le, hpA_len, hpB_len, hprod_len, h2, hB3_S, ha_S, hb_S, hLB_S]
  have htLenA : mLenA.timeOf (B3, (a, b)) ≤ 340 * S + 600 := by
    apply comp_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hl := tmListLen_timeOf_le natEnc a
    linarith only [htA, hl, hlenA_enc, hB3_S, ha_S, hb_S]
  have htLenB : mLenB.timeOf (B3, (a, b)) ≤ 340 * S + 600 := by
    apply comp_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hl := tmListLen_timeOf_le natEnc b
    linarith only [htB, hl, hlenB_enc, hB3_S, ha_S, hb_S]
  have htPLen : (TM2Spec.pair mLenA mLenB).timeOf (B3, (a, b)) ≤ 1450 * S + 2500 := by
    apply pair_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [htLenA, htLenB, hlenA_enc, hlenB_enc, hB3_S, ha_S, hb_S]
  have htLen : mLen.timeOf (B3, (a, b)) ≤ 3000 * S + 5200 := by
    apply comp_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hadd := tmNatAdd_timeOf_le (a.length, b.length)
    linarith only [htPLen, hadd, hlenA_enc, hlenB_enc, hlenL_enc, hB3_S, ha_S, hb_S, hL_S]
  have htInner : (TM2Spec.pair mLen mProd).timeOf (B3, (a, b)) ≤
      8 * mulTimeBound M (L * B3) + 18500 * S + 27000 := by
    apply pair_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [htLen, htProd, hlenL_enc, hprod_len, hB3_S, ha_S, hb_S, hLB_S, hL_S]
  have htOuter : (TM2Spec.pair mB3 (TM2Spec.pair mLen mProd)).timeOf (B3, (a, b)) ≤
      16 * mulTimeBound M (L * B3) + 37200 * S + 54500 := by
    apply pair_time_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [htB3, htInner, hlenL_enc, hprod_len, hB3_S, ha_S, hb_S, hLB_S, hL_S]
  unfold tmPolyMulInt
  refine comp_time_bound (TM2Spec.pair mB3 (TM2Spec.pair mLen mProd)) tmKronUnpack (B3, (a, b)) ?_
  dsimp only
  simp only [eLL, eL, pairBitEnc_length]
  have hku := tmKronUnpack_timeOf_le (B3, (L, kronPack B3 a * kronPack B3 b))
  have h16 : 16 * L * B3 = 16 * (L * B3) := Nat.mul_assoc _ _ _
  have h2L : 2 * L * B3 = 2 * (L * B3) := Nat.mul_assoc _ _ _
  have hS_full : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc natEnc a).length + (listBitEnc natEnc b).length + 1 = S := rfl
  rw [show (a.length + b.length) * B3 + (a.length + b.length) + B3 + (natEnc B3).length +
      (listBitEnc natEnc a).length + (listBitEnc natEnc b).length + 1 = S from rfl]
  linarith only [htOuter, hku, hlenL_enc, hprod_len, hout_len, h16, h2L, hB3_S, ha_S, hb_S, hLB_S, hL_S, hB3v_S, h1_S]

/-- Space bound for `tmPolyMulInt M`:
`O(mulTimeBound M ((a.length + b.length) * B3) * maxPushCount M.tm + (a.length + b.length) * (B3 + 1) + |B3| + |a| + |b| + 1)`. -/
theorem tmPolyMulInt_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (List ℕ × List ℕ)) :
    (tmPolyMulInt M).spaceOf p ≤
      mulTimeBound M ((p.2.1.length + p.2.2.length) * p.1) * maxPushCount M.tm +
        600 * ((p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) +
          p.1 + (natEnc p.1).length + (listBitEnc natEnc p.2.1).length +
          (listBitEnc natEnc p.2.2).length + 1) + 600 := by
  rcases p with ⟨B3, a, b⟩
  let L := a.length + b.length
  let S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc natEnc a).length + (listBitEnc natEnc b).length + 1
  have ha_len : a.length ≤ (listBitEnc natEnc a).length := list_length_le_listBitEnc natEnc a
  have hb_len : b.length ≤ (listBitEnc natEnc b).length := list_length_le_listBitEnc natEnc b
  have haB : a.length * B3 ≤ L * B3 := Nat.mul_le_mul_right B3 (by dsimp only [L]; omega)
  have hbB : b.length * B3 ≤ L * B3 := Nat.mul_le_mul_right B3 (by dsimp only [L]; omega)
  have hpA_len : (natEnc (kronPack B3 a)).length ≤ a.length * B3 := kronPack_length_le B3 a
  have hpB_len : (natEnc (kronPack B3 b)).length ≤ b.length * B3 := kronPack_length_le B3 b
  have hprod_len : (natEnc (kronPack B3 a * kronPack B3 b)).length ≤ L * B3 := by
    have h1 := natEnc_length_mul_le (kronPack B3 a) (kronPack B3 b)
    have h2 : a.length * B3 + b.length * B3 = L * B3 := by dsimp only [L]; ring
    omega
  have hmul_le : M.time ((natEnc (kronPack B3 a)).length + (natEnc (kronPack B3 b)).length) * maxPushCount M.tm ≤
      mulTimeBound M (L * B3) * maxPushCount M.tm := by
    apply Nat.mul_le_mul_right
    apply le_mulTimeBound
    have : a.length * B3 + b.length * B3 = L * B3 := by dsimp only [L]; ring
    omega
  have hlenA_enc : (natEnc a.length).length ≤ (listBitEnc natEnc a).length := le_trans (natEnc_length_le_self _) ha_len
  have hlenB_enc : (natEnc b.length).length ≤ (listBitEnc natEnc b).length := le_trans (natEnc_length_le_self _) hb_len
  have hlenL_enc : (natEnc L).length ≤ L := natEnc_length_le_self L
  have hout_len : (listBitEnc natEnc (kronUnpack B3 L (kronPack B3 a * kronPack B3 b))).length ≤ 2 * L * B3 + 2 * L :=
    kronUnpack_bitLen_le B3 L _
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have ha_S : (listBitEnc natEnc a).length ≤ S := by dsimp only [S]; omega
  have hb_S : (listBitEnc natEnc b).length ≤ S := by dsimp only [S]; omega
  have hLB_S : L * B3 ≤ S := by dsimp only [S]; omega
  have hL_S : L ≤ S := by dsimp only [S]; omega
  have hB3v_S : B3 ≤ S := by dsimp only [S]; omega
  have h1_S : 1 ≤ S := by dsimp only [S]; omega
  let eL := listBitEnc natEnc
  let eLL := pairBitEnc eL eL
  let mB3 := TM2Spec.fst natEnc eLL
  let mA := TM2Spec.comp (TM2Spec.snd natEnc eLL) (TM2Spec.fst eL eL)
  let mB := TM2Spec.comp (TM2Spec.snd natEnc eLL) (TM2Spec.snd eL eL)
  let mPackA := TM2Spec.comp (TM2Spec.pair mB3 mA) tmKronPack
  let mPackB := TM2Spec.comp (TM2Spec.pair mB3 mB) tmKronPack
  let mProd := TM2Spec.comp (TM2Spec.pair mPackA mPackB) (tmNatMul M)
  let mLenA := TM2Spec.comp mA (tmListLen natEnc)
  let mLenB := TM2Spec.comp mB (tmListLen natEnc)
  let mLen := TM2Spec.comp (TM2Spec.pair mLenA mLenB) tmNatAdd
  have hsB3 : mB3.spaceOf (B3, (a, b)) ≤ 8 * S + 6 := by
    dsimp only [mB3]; rw [tm2Spec_fst_spaceOf]; dsimp only
    simp only [eLL, eL, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S]
  have hsA : mA.spaceOf (B3, (a, b)) ≤ 32 * S + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; dsimp only
    simp only [eLL, eL, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S]
  have hsB : mB.spaceOf (B3, (a, b)) ≤ 32 * S + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; dsimp only
    simp only [eLL, eL, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S]
  have hsPA : (TM2Spec.pair mB3 mA).spaceOf (B3, (a, b)) ≤ 62 * S + 55 := by
    apply pair_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [hsB3, hsA, hB3_S, ha_S, hb_S]
  have hsPackA : mPackA.spaceOf (B3, (a, b)) ≤ 100 * S + 80 := by
    apply comp_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hkp := tmKronPack_spaceOf_le (B3, a)
    have h2a : 2 * a.length * B3 = 2 * (a.length * B3) := Nat.mul_assoc _ _ _
    linarith only [hsPA, hkp, h2a, haB, hpA_len, hB3_S, ha_S, hb_S, hLB_S, hB3v_S]
  have hsPB : (TM2Spec.pair mB3 mB).spaceOf (B3, (a, b)) ≤ 62 * S + 55 := by
    apply pair_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [hsB3, hsB, hB3_S, ha_S, hb_S]
  have hsPackB : mPackB.spaceOf (B3, (a, b)) ≤ 100 * S + 80 := by
    apply comp_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hkp := tmKronPack_spaceOf_le (B3, b)
    have h2b : 2 * b.length * B3 = 2 * (b.length * B3) := Nat.mul_assoc _ _ _
    linarith only [hsPB, hkp, h2b, hbB, hpB_len, hB3_S, ha_S, hb_S, hLB_S, hB3v_S]
  have hsPAB : (TM2Spec.pair mPackA mPackB).spaceOf (B3, (a, b)) ≤ 225 * S + 185 := by
    apply pair_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [hsPackA, hsPackB, hpA_len, hpB_len, haB, hbB, hB3_S, ha_S, hb_S, hLB_S]
  have hsProd : mProd.spaceOf (B3, (a, b)) ≤ mulTimeBound M (L * B3) * maxPushCount M.tm + 265 * S + 230 := by
    apply comp_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hmul := tmNatMul_spaceOf_le M (kronPack B3 a, kronPack B3 b)
    have h2 : a.length * B3 + b.length * B3 = L * B3 := by dsimp only [L]; ring
    linarith only [hsPAB, hmul, hmul_le, hpA_len, hpB_len, hprod_len, h2, hB3_S, ha_S, hb_S, hLB_S]
  have hsLenA : mLenA.spaceOf (B3, (a, b)) ≤ 58 * S + 60 := by
    apply comp_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hl := tmListLen_spaceOf_le natEnc a; linarith only [hsA, hl, hlenA_enc, hB3_S, ha_S, hb_S]
  have hsLenB : mLenB.spaceOf (B3, (a, b)) ≤ 58 * S + 60 := by
    apply comp_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hl := tmListLen_spaceOf_le natEnc b; linarith only [hsB, hl, hlenB_enc, hB3_S, ha_S, hb_S]
  have hsPLen : (TM2Spec.pair mLenA mLenB).spaceOf (B3, (a, b)) ≤ 140 * S + 140 := by
    apply pair_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [hsLenA, hsLenB, hlenA_enc, hlenB_enc, hB3_S, ha_S, hb_S]
  have hsLen : mLen.spaceOf (B3, (a, b)) ≤ 170 * S + 180 := by
    apply comp_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    have hadd := tmNatAdd_spaceOf_le (a.length, b.length)
    linarith only [hsPLen, hadd, hlenA_enc, hlenB_enc, hlenL_enc, hB3_S, ha_S, hb_S, hL_S]
  have hsInner : (TM2Spec.pair mLen mProd).spaceOf (B3, (a, b)) ≤
      mulTimeBound M (L * B3) * maxPushCount M.tm + 460 * S + 435 := by
    apply pair_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [hsLen, hsProd, hlenL_enc, hprod_len, hB3_S, ha_S, hb_S, hLB_S, hL_S]
  have hsOuter : (TM2Spec.pair mB3 (TM2Spec.pair mLen mProd)).spaceOf (B3, (a, b)) ≤
      mulTimeBound M (L * B3) * maxPushCount M.tm + 495 * S + 465 := by
    apply pair_space_bound; dsimp only; simp only [eLL, eL, pairBitEnc_length]
    linarith only [hsB3, hsInner, hlenL_enc, hprod_len, hB3_S, ha_S, hb_S, hLB_S, hL_S]
  unfold tmPolyMulInt
  refine comp_space_bound (TM2Spec.pair mB3 (TM2Spec.pair mLen mProd)) tmKronUnpack (B3, (a, b)) ?_
  dsimp only
  simp only [eLL, eL, pairBitEnc_length]
  have hku := tmKronUnpack_spaceOf_le (B3, (L, kronPack B3 a * kronPack B3 b))
  have h4L : 4 * L * B3 = 4 * (L * B3) := Nat.mul_assoc _ _ _
  have h2L : 2 * L * B3 = 2 * (L * B3) := Nat.mul_assoc _ _ _
  rw [show (a.length + b.length) * B3 + (a.length + b.length) + B3 + (natEnc B3).length +
      (listBitEnc natEnc a).length + (listBitEnc natEnc b).length + 1 = S from rfl]
  linarith only [hsOuter, hku, hlenL_enc, hprod_len, hout_len, h4L, h2L, hB3_S, ha_S, hb_S, hLB_S, hL_S, hB3v_S, h1_S]

/-! ### Half-Angle Root-of-Unity Generator (`tmHalfAngleOmega`) -/

/-- Tail-recursive iterator matching `halfAngleFixed`. -/
def halfAngleIter (S : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, cs => cs
  | m + 1, (c, s) =>
      let c' := Nat.sqrt ((S + c) * S / 2)
      let s' := (s * S) / (2 * c')
      halfAngleIter S m (c', s')

lemma halfAngleIter_eq (S r m : ℕ) :
    halfAngleIter S m (halfAngleFixed S (r + 2)) = halfAngleFixed S (r + m + 2) := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [halfAngleIter]
    have hstep :
        (Nat.sqrt ((S + (halfAngleFixed S (r + 2)).1) * S / 2),
         ((halfAngleFixed S (r + 2)).2 * S) / (2 * Nat.sqrt ((S + (halfAngleFixed S (r + 2)).1) * S / 2))) =
        halfAngleFixed S ((r + 1) + 2) := by
      simp only [halfAngleFixed, Nat.mul_comm S]
    rw [hstep, ih (r + 1)]
    congr 1; omega

private lemma halfAngleStep_bounds (B c s : ℕ) (hc : c ≤ 2 ^ B) (hs : s ≤ 2 ^ B) :
    Nat.sqrt ((2 ^ B + c) * 2 ^ B / 2) ≤ 2 ^ B ∧
    (s * 2 ^ B) / (2 * Nat.sqrt ((2 ^ B + c) * 2 ^ B / 2)) ≤ 2 ^ B := by
  set S := 2 ^ B
  set c' := Nat.sqrt ((S + c) * S / 2)
  have hc'_le : c' ≤ S := by
    have hsq : c' * c' ≤ (S + c) * S / 2 := Nat.sqrt_le _
    have h1 : (S + c) * S ≤ 2 * (S * S) := by nlinarith
    have h2 : (S + c) * S / 2 ≤ S * S := by omega
    nlinarith
  refine ⟨hc'_le, ?_⟩
  cases B with
  | zero =>
    have hS : S = 1 := rfl
    have hc1 : c ≤ 1 := hc
    have hdiv : (S + c) * S / 2 ≤ 1 := by omega
    by_cases h0 : c' = 0
    · simp [h0]
    · have hc'1 : c' = 1 := by omega
      rw [hc'1, hS]; omega
  | succ b =>
    have hS_even : S = 2 * 2 ^ b := by simp [S, pow_succ]; ring
    have h2b_sq : (2 ^ b) ^ 2 ≤ (S + c) * S / 2 := by
      have h1 : 2 * (2 ^ b) ^ 2 ≤ (S + c) * S := by rw [hS_even]; nlinarith
      omega
    have hc'_ge : 2 ^ b ≤ c' := by
      have hsq : 2 ^ b * 2 ^ b ≤ (S + c) * S / 2 := by simpa [sq] using h2b_sq
      exact Nat.le_sqrt.mpr hsq
    have h2c'_ge : S ≤ 2 * c' := by omega
    have hS_pos : 0 < S := Nat.two_pow_pos (b + 1)
    calc (s * S) / (2 * c') ≤ (s * S) / S := Nat.div_le_div_left h2c'_ge hS_pos
      _ = s := Nat.mul_div_cancel s hS_pos
      _ ≤ S := hs

/-- Encoding of the half-angle loop state `(B, (rem, (c, s)))`. -/
private abbrev haStateEnc : ℕ × (ℕ × (ℕ × ℕ)) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)

/-- Step function for `tmHalfAngleOmega`'s inner loop. -/
private def haStepFn (st : ℕ × (ℕ × (ℕ × ℕ))) : (ℕ × (ℕ × (ℕ × ℕ))) ⊕ (ℕ × ℕ) :=
  if st.2.1 = 0 then .inr st.2.2
  else
    let B := st.1
    let S := 1 * 2 ^ B
    let c' := Nat.sqrt ((S + st.2.2.1) * 2 ^ B / 2)
    let s' := (st.2.2.2 * 2 ^ B) / (2 * c')
    .inl (B, (st.2.1 - 1, (c', s')))

private noncomputable def haM_B := TM2Spec.fst natEnc (pairBitEnc natEnc nat2Enc)
private noncomputable def haM_Rem :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc nat2Enc)) (TM2Spec.fst natEnc nat2Enc)
private noncomputable def haM_CS :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc nat2Enc)) (TM2Spec.snd natEnc nat2Enc)
private noncomputable def haM_IsZero :=
  TM2Spec.comp (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 0)) tmNatEq
private noncomputable def haM_C' :=
  let mC := TM2Spec.comp haM_CS (TM2Spec.fst natEnc natEnc)
  let mOnePow := TM2Spec.comp (TM2Spec.pair haM_B (TM2Spec.const haStateEnc natEnc 1)) tmNatShiftL
  let mSplusC := TM2Spec.comp (TM2Spec.pair mOnePow mC) tmNatAdd
  let mU2 := TM2Spec.comp (TM2Spec.pair haM_B mSplusC) tmNatShiftL
  let mU := TM2Spec.comp mU2 tmNatShiftR1
  TM2Spec.comp mU tmNatISqrt
private noncomputable def haM_Next :=
  let mS := TM2Spec.comp haM_CS (TM2Spec.snd natEnc natEnc)
  let mNum := TM2Spec.comp (TM2Spec.pair haM_B mS) tmNatShiftL
  let mDen := TM2Spec.comp haM_C' tmNatShiftL1
  let mS' := TM2Spec.comp (TM2Spec.pair mNum mDen) tmNatDiv
  let mRem' := TM2Spec.comp (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 1)) tmNatSub
  TM2Spec.pair haM_B (TM2Spec.pair mRem' (TM2Spec.pair haM_C' mS'))

private noncomputable def haStepTMRaw :=
  TM2Spec.cond haM_IsZero
    (TM2Spec.comp haM_CS (tmInr haStateEnc nat2Enc))
    (TM2Spec.comp haM_Next (tmInl haStateEnc nat2Enc))

/-- Single-step machine for `tmHalfAngleLoop`, split out for fast elaboration. -/
private noncomputable def haStepTM :
    TM2Spec haStateEnc (sumBitEnc haStateEnc nat2Enc) haStepFn :=
  haStepTMRaw.weaken
    (fun st => by
      rcases st with ⟨B, rem, c, s⟩
      dsimp only [haStepFn, haStepTMRaw, haM_IsZero, haM_CS, haM_Next, haM_C', haM_Rem, haM_B]
      by_cases h : rem = 0 <;> simp [h])
    (fun st => haStepTMRaw.timeOf st)
    (fun st => haStepTMRaw.spaceOf st)
    (fun _ => le_rfl) (fun _ => le_rfl)

private lemma haStepTM_timeOf_le (st : ℕ × (ℕ × (ℕ × ℕ))) :
    let L := st.1 + (natEnc st.2.1).length + (natEnc st.2.2.1).length + (natEnc st.2.2.2).length + 4
    haStepTM.timeOf st ≤ 3 * 10 ^ 12 * L ^ 2 + 3 * 10 ^ 12 := by
  rcases st with ⟨B, rem, c, s⟩
  change haStepTMRaw.timeOf (B, (rem, (c, s))) ≤ _
  dsimp only [haStepTMRaw]
  let L := B + (natEnc rem).length + (natEnc c).length + (natEnc s).length + 4
  have hlB : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hL_def : B + (natEnc rem).length + (natEnc c).length + (natEnc s).length + 4 = L := rfl
  have hB_L : B ≤ L := by omega
  have hrem_L : (natEnc rem).length ≤ L := by omega
  have hc_L : (natEnc c).length ≤ L := by omega
  have hs_L : (natEnc s).length ≤ L := by omega
  have hL_ge : 4 ≤ L := by omega
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have hin : (haStateEnc (B, (rem, (c, s)))).length ≤ 10 * L := by
    simp only [haStateEnc, nat2Enc, pairBitEnc_length]; omega
  have hpow_len : (natEnc (2 ^ B)).length ≤ B + 1 := by
    rw [natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlen_S : (natEnc (1 * 2 ^ B)).length ≤ B + 1 := by simpa using hpow_len
  have hlen_Sc : (natEnc (1 * 2 ^ B + c)).length ≤ B + (natEnc c).length + 2 := by
    have := natEnc_length_add_le (1 * 2 ^ B) c; omega
  have hlen_U2 : (natEnc ((1 * 2 ^ B + c) * 2 ^ B)).length ≤ 2 * B + (natEnc c).length + 3 := by
    have := natEnc_length_mul_le (1 * 2 ^ B + c) (2 ^ B); omega
  have hlen_U : (natEnc ((1 * 2 ^ B + c) * 2 ^ B / 2)).length ≤ 2 * L :=
    le_trans (natEnc_length_div_le _ 2) (by omega)
  have hlen_C' : (natEnc (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length ≤ 2 * L :=
    le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) hlen_U
  have hlen_Num : (natEnc (s * 2 ^ B)).length ≤ 2 * L := by
    have := natEnc_length_mul_le s (2 ^ B); omega
  have hlen_Den : (natEnc (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length ≤ 3 * L :=
    le_trans (natEnc_length_two_mul_le _) (by omega)
  have hlen_S' : (natEnc ((s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))).length ≤ 2 * L :=
    le_trans (natEnc_length_div_le _ _) hlen_Num
  have hlen_Rem' : (natEnc (rem - 1)).length ≤ L := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hS_L : (natEnc (1 * 2 ^ B)).length ≤ L := by omega
  have hSc_L : (natEnc (1 * 2 ^ B + c)).length ≤ 2 * L := by omega
  have hU2_L : (natEnc ((1 * 2 ^ B + c) * 2 ^ B)).length ≤ 3 * L := by omega
  have hin_exp : 2 * (natEnc B).length + 2 + (2 * (natEnc rem).length + 2 +
      (2 * (natEnc c).length + 2 + (natEnc s).length)) ≤ 10 * L := by omega
  have htB : haM_B.timeOf (B, (rem, (c, s))) ≤ 40 * L + 20 := by
    dsimp only [haM_B]; rw [tm2Spec_fst_timeOf]; simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have htRem : haM_Rem.timeOf (B, (rem, (c, s))) ≤ 160 * L + 120 := by
    dsimp only [haM_Rem]; apply comp_time_bound; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have htCS : haM_CS.timeOf (B, (rem, (c, s))) ≤ 160 * L + 120 := by
    dsimp only [haM_CS]; apply comp_time_bound; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have htIsZero : haM_IsZero.timeOf (B, (rem, (c, s))) ≤ 1200 * L + 1000 := by
    dsimp only [haM_IsZero]
    have htP_z : (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 0)).timeOf (B, (rem, (c, s))) ≤ 450 * L + 350 := by
      apply pair_time_bound; rw [tm2Spec_const_timeOf]
      simp only [natEnc_length_zero]; linarith only [htRem, hin, hL_def]
    apply comp_time_bound; dsimp only
    simp only [boolBitEnc, List.length_singleton, nat2Enc, pairBitEnc_length, natEnc_length_zero]
    have heq := tmNatEq_timeOf_le (rem, 0); simp only [natEnc_length_zero] at heq
    linarith only [htP_z, heq, hin_exp, hrem_L]
  have htC' : haM_C'.timeOf (B, (rem, (c, s))) ≤ 3 * 10 ^ 9 * L ^ 2 + 5 * 10 ^ 8 := by
    dsimp only [haM_C']
    let mC := TM2Spec.comp haM_CS (TM2Spec.fst natEnc natEnc)
    let mOnePow := TM2Spec.comp (TM2Spec.pair haM_B (TM2Spec.const haStateEnc natEnc 1)) tmNatShiftL
    let mSplusC := TM2Spec.comp (TM2Spec.pair mOnePow mC) tmNatAdd
    let mU2 := TM2Spec.comp (TM2Spec.pair haM_B mSplusC) tmNatShiftL
    let mU := TM2Spec.comp mU2 tmNatShiftR1
    have htC : mC.timeOf (B, (rem, (c, s))) ≤ 450 * L + 320 := by
      apply comp_time_bound; rw [tm2Spec_fst_timeOf]
      simp only [nat2Enc, pairBitEnc_length]; linarith only [htCS, hlB, hL_def]
    have htP_1 : (TM2Spec.pair haM_B (TM2Spec.const haStateEnc natEnc 1)).timeOf (B, (rem, (c, s))) ≤ 200 * L + 150 := by
      apply pair_time_bound; dsimp only; rw [tm2Spec_const_timeOf]
      simp only [natEnc_length_one]; linarith only [htB, hin, hlB, hB_L]
    have htOnePow : mOnePow.timeOf (B, (rem, (c, s))) ≤ 600 * L + 600 := by
      apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]
      have hsh := tmNatShiftL_timeOf_le (B, 1); simp only [natEnc_length_one] at hsh
      linarith only [htP_1, hsh, hin_exp, hlB, hS_L, hB_L]
    have htP_sc : (TM2Spec.pair mOnePow mC).timeOf (B, (rem, (c, s))) ≤ 2250 * L + 2000 := by
      apply pair_time_bound; dsimp only; linarith only [htOnePow, htC, hin, hS_L, hc_L]
    have htSplusC : mSplusC.timeOf (B, (rem, (c, s))) ≤ 5000 * L + 4500 := by
      apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have ha := tmNatAdd_timeOf_le (1 * 2 ^ B, c)
      linarith only [htP_sc, ha, hin_exp, hS_L, hSc_L, hc_L]
    have htP_u2 : (TM2Spec.pair haM_B mSplusC).timeOf (B, (rem, (c, s))) ≤ 10250 * L + 9500 := by
      apply pair_time_bound; dsimp only; linarith only [htB, htSplusC, hin, hlB, hSc_L, hB_L]
    have htU2 : mU2.timeOf (B, (rem, (c, s))) ≤ 25000 * L + 22000 := by
      apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have hsh := tmNatShiftL_timeOf_le (B, 1 * 2 ^ B + c)
      linarith only [htP_u2, hsh, hin_exp, hlB, hSc_L, hU2_L, hB_L]
    have htU : mU.timeOf (B, (rem, (c, s))) ≤ 60000 * L + 50000 := by
      apply comp_time_bound; dsimp only
      have hsr := tmNatShiftR1_timeOf_le ((1 * 2 ^ B + c) * 2 ^ B)
      linarith only [htU2, hsr, hin, hU2_L, hlen_U]
    apply comp_time_bound
    dsimp only
    have hsq := tmNatISqrt_timeOf_le ((1 * 2 ^ B + c) * 2 ^ B / 2)
    have hsq_le : ((natEnc ((1 * 2 ^ B + c) * 2 ^ B / 2)).length + 1) ^ 2 ≤ (3 * L) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h9 : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
    have hsq2 : 150000000 * ((natEnc ((1 * 2 ^ B + c) * 2 ^ B / 2)).length + 1) ^ 2 ≤
        1350000000 * L ^ 2 := by
      have := Nat.mul_le_mul_left 150000000 hsq_le; rw [h9] at this; linarith only [this]
    linarith only [htU, hsq, hsq2, hin, hlen_U, hlen_C', hL_le_sq]
  have hCS'_len : (nat2Enc (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
      (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))).length ≤ 7 * L := by
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlen_C', hlen_S', hL_ge]
  have hRCS'_len : (pairBitEnc natEnc nat2Enc (rem - 1, (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
      (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))))).length ≤ 10 * L := by
    rw [pairBitEnc_length]; linarith only [hlen_Rem', hCS'_len, hL_ge]
  have htNext : haM_Next.timeOf (B, (rem, (c, s))) ≤ 55 * 10 ^ 10 * L ^ 2 + 11 * 10 ^ 10 := by
    dsimp only [haM_Next]
    let mS := TM2Spec.comp haM_CS (TM2Spec.snd natEnc natEnc)
    let mNum := TM2Spec.comp (TM2Spec.pair haM_B mS) tmNatShiftL
    let mDen := TM2Spec.comp haM_C' tmNatShiftL1
    let mS' := TM2Spec.comp (TM2Spec.pair mNum mDen) tmNatDiv
    let mRem' := TM2Spec.comp (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 1)) tmNatSub
    have htS : mS.timeOf (B, (rem, (c, s))) ≤ 450 * L + 320 := by
      apply comp_time_bound; rw [tm2Spec_snd_timeOf]
      simp only [nat2Enc, pairBitEnc_length]; linarith only [htCS, hlB, hL_def]
    have htP_num : (TM2Spec.pair haM_B mS).timeOf (B, (rem, (c, s))) ≤ 1150 * L + 800 := by
      apply pair_time_bound; dsimp only; linarith only [htB, htS, hin, hlB, hB_L, hs_L]
    have htNum : mNum.timeOf (B, (rem, (c, s))) ≤ 3000 * L + 2500 := by
      apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have hsh := tmNatShiftL_timeOf_le (B, s)
      linarith only [htP_num, hsh, hin_exp, hlB, hlen_Num, hB_L, hs_L]
    have htDen : mDen.timeOf (B, (rem, (c, s))) ≤ 7 * 10 ^ 9 * L ^ 2 + 12 * 10 ^ 8 := by
      apply comp_time_bound; dsimp only
      have hsl := tmNatShiftL1_timeOf_le (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))
      linarith only [htC', hsl, hin, hlen_C', hlen_Den, hL_le_sq]
    have htP_s' : (TM2Spec.pair mNum mDen).timeOf (B, (rem, (c, s))) ≤ 15 * 10 ^ 9 * L ^ 2 + 3 * 10 ^ 9 := by
      apply pair_time_bound; dsimp only
      linarith only [htNum, htDen, hin, hlen_Num, hlen_Den, hL_le_sq]
    have htS' : mS'.timeOf (B, (rem, (c, s))) ≤ 6 * 10 ^ 10 * L ^ 2 + 10 ^ 10 := by
      apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have hdiv := tmNatDiv_timeOf_le (s * 2 ^ B, 2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))
      have hdiv_sq : ((natEnc (s * 2 ^ B)).length +
          (natEnc (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length + 1) ^ 2 ≤ (6 * L) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h36 : (6 * L) ^ 2 = 36 * L ^ 2 := by ring
      have hdiv2 : 300000000 * ((natEnc (s * 2 ^ B)).length +
          (natEnc (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length + 1) ^ 2 ≤ 10800000000 * L ^ 2 := by
        have := Nat.mul_le_mul_left 300000000 hdiv_sq; rw [h36] at this; linarith only [this]
      linarith only [htP_s', hdiv, hdiv2, hin_exp, hlen_Num, hlen_Den, hlen_S', hL_le_sq]
    have htP_rem : (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 1)).timeOf (B, (rem, (c, s))) ≤ 450 * L + 350 := by
      apply pair_time_bound; dsimp only; rw [tm2Spec_const_timeOf]
      simp only [natEnc_length_one]; linarith only [htRem, hin, hrem_L]
    have htRem' : mRem'.timeOf (B, (rem, (c, s))) ≤ 1200 * L + 1000 := by
      apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]
      have hsub := tmNatSub_timeOf_le (rem, 1); simp only [natEnc_length_one] at hsub
      linarith only [htP_rem, hsub, hin_exp, hlen_Rem', hrem_L]
    have htP1 : (TM2Spec.pair haM_C' mS').timeOf (B, (rem, (c, s))) ≤ 13 * 10 ^ 10 * L ^ 2 + 25 * 10 ^ 9 := by
      apply pair_time_bound; dsimp only
      linarith only [htC', htS', hin, hlen_C', hlen_S', hL_le_sq]
    have htP2 : (TM2Spec.pair mRem' (TM2Spec.pair haM_C' mS')).timeOf (B, (rem, (c, s))) ≤
        27 * 10 ^ 10 * L ^ 2 + 52 * 10 ^ 9 := by
      apply pair_time_bound; dsimp only
      linarith only [htRem', htP1, hin, hlen_Rem', hCS'_len, hL_le_sq]
    apply pair_time_bound
    dsimp only
    linarith only [htB, htP2, hin, hlB, hRCS'_len, hB_L, hL_le_sq]
  have hNext_len : (haStateEnc (B, (rem - 1, (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
      (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))))).length ≤ 14 * L := by
    dsimp only [haStateEnc]; rw [pairBitEnc_length]; linarith only [hlB, hRCS'_len, hB_L, hL_ge]
  have hCS_len : (nat2Enc (c, s)).length ≤ 4 * L := by
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hc_L, hs_L, hL_ge]
  have htInr : (TM2Spec.comp haM_CS (tmInr haStateEnc nat2Enc)).timeOf (B, (rem, (c, s))) ≤ 1000 * L + 600 := by
    apply comp_time_bound; dsimp only; simp only [sumBitEnc, List.length_cons]
    have hi := tmInr_timeOf_le haStateEnc nat2Enc (c, s)
    linarith only [htCS, hi, hin, hCS_len]
  have htInl : (TM2Spec.comp haM_Next (tmInl haStateEnc nat2Enc)).timeOf (B, (rem, (c, s))) ≤
      12 * 10 ^ 11 * L ^ 2 + 25 * 10 ^ 10 := by
    apply comp_time_bound; dsimp only; simp only [sumBitEnc, List.length_cons]
    have hi := tmInl_timeOf_le haStateEnc nat2Enc
      (B, (rem - 1, (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
        (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))))
    linarith only [htNext, hi, hin, hNext_len, hL_le_sq]
  rw [hL_def]
  refine cond_time_bound haM_IsZero (TM2Spec.comp haM_CS (tmInr haStateEnc nat2Enc))
    (TM2Spec.comp haM_Next (tmInl haStateEnc nat2Enc)) (B, (rem, (c, s))) ?_
  dsimp only
  by_cases hz : rem = 0
  · have hd : decide (rem = 0) = true := decide_eq_true hz
    simp only [hd, ↓reduceIte, sumBitEnc, List.length_cons]
    linarith only [htIsZero, htInr, hin, hCS_len, hL_le_sq]
  · have hd : decide (rem = 0) = false := decide_eq_false hz
    simp only [hd, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
    linarith only [htIsZero, htInl, hin, hNext_len, hL_le_sq]

private lemma haStepTMRaw_spaceOf_le (st : ℕ × (ℕ × (ℕ × ℕ))) :
    let L := st.1 + (natEnc st.2.1).length + (natEnc st.2.2.1).length + (natEnc st.2.2.2).length + 4
    haStepTMRaw.spaceOf st ≤ 400000 * L + 400000 := by
  rcases st with ⟨B, rem, c, s⟩
  dsimp only [haStepTMRaw]
  let L := B + (natEnc rem).length + (natEnc c).length + (natEnc s).length + 4
  have hlB : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hL_def : B + (natEnc rem).length + (natEnc c).length + (natEnc s).length + 4 = L := rfl
  have hB_L : B ≤ L := by omega
  have hrem_L : (natEnc rem).length ≤ L := by omega
  have hc_L : (natEnc c).length ≤ L := by omega
  have hs_L : (natEnc s).length ≤ L := by omega
  have hL_ge : 4 ≤ L := by omega
  have hin : (haStateEnc (B, (rem, (c, s)))).length ≤ 10 * L := by
    simp only [haStateEnc, nat2Enc, pairBitEnc_length]; omega
  have hpow_len : (natEnc (2 ^ B)).length ≤ B + 1 := by
    rw [natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlen_S : (natEnc (1 * 2 ^ B)).length ≤ B + 1 := by simpa using hpow_len
  have hlen_Sc : (natEnc (1 * 2 ^ B + c)).length ≤ B + (natEnc c).length + 2 := by
    have := natEnc_length_add_le (1 * 2 ^ B) c; omega
  have hlen_U2 : (natEnc ((1 * 2 ^ B + c) * 2 ^ B)).length ≤ 2 * B + (natEnc c).length + 3 := by
    have := natEnc_length_mul_le (1 * 2 ^ B + c) (2 ^ B); omega
  have hlen_U : (natEnc ((1 * 2 ^ B + c) * 2 ^ B / 2)).length ≤ 2 * L :=
    le_trans (natEnc_length_div_le _ 2) (by omega)
  have hlen_C' : (natEnc (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length ≤ 2 * L :=
    le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) hlen_U
  have hlen_Num : (natEnc (s * 2 ^ B)).length ≤ 2 * L := by
    have := natEnc_length_mul_le s (2 ^ B); omega
  have hlen_Den : (natEnc (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length ≤ 3 * L :=
    le_trans (natEnc_length_two_mul_le _) (by omega)
  have hlen_S' : (natEnc ((s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))).length ≤ 2 * L :=
    le_trans (natEnc_length_div_le _ _) hlen_Num
  have hlen_Rem' : (natEnc (rem - 1)).length ≤ L := le_trans (natEnc_length_sub_le rem 1) (by omega)
  have hS_L : (natEnc (1 * 2 ^ B)).length ≤ L := by omega
  have hSc_L : (natEnc (1 * 2 ^ B + c)).length ≤ 2 * L := by omega
  have hU2_L : (natEnc ((1 * 2 ^ B + c) * 2 ^ B)).length ≤ 3 * L := by omega
  have hin_exp : 2 * (natEnc B).length + 2 + (2 * (natEnc rem).length + 2 +
      (2 * (natEnc c).length + 2 + (natEnc s).length)) ≤ 10 * L := by omega
  have hsB : haM_B.spaceOf (B, (rem, (c, s))) ≤ 20 * L + 10 := by
    dsimp only [haM_B]; rw [tm2Spec_fst_spaceOf]; simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have hsRem : haM_Rem.spaceOf (B, (rem, (c, s))) ≤ 80 * L + 60 := by
    dsimp only [haM_Rem]; apply comp_space_bound; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have hsCS : haM_CS.spaceOf (B, (rem, (c, s))) ≤ 80 * L + 60 := by
    dsimp only [haM_CS]; apply comp_space_bound; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have hsIsZero : haM_IsZero.spaceOf (B, (rem, (c, s))) ≤ 280 * L + 200 := by
    dsimp only [haM_IsZero]
    have hsP_z : (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 0)).spaceOf (B, (rem, (c, s))) ≤ 140 * L + 100 := by
      apply pair_space_bound; rw [tm2Spec_const_spaceOf]
      simp only [natEnc_length_zero]; linarith only [hsRem, hin, hL_def]
    apply comp_space_bound; dsimp only
    simp only [boolBitEnc, List.length_singleton, nat2Enc, pairBitEnc_length, natEnc_length_zero]
    have heq := tmNatEq_spaceOf_le (rem, 0); simp only [natEnc_length_zero] at heq
    linarith only [hsP_z, heq, hin_exp, hrem_L]
  have hsC' : haM_C'.spaceOf (B, (rem, (c, s))) ≤ 30000 * L + 30000 := by
    dsimp only [haM_C']
    let mC := TM2Spec.comp haM_CS (TM2Spec.fst natEnc natEnc)
    let mOnePow := TM2Spec.comp (TM2Spec.pair haM_B (TM2Spec.const haStateEnc natEnc 1)) tmNatShiftL
    let mSplusC := TM2Spec.comp (TM2Spec.pair mOnePow mC) tmNatAdd
    let mU2 := TM2Spec.comp (TM2Spec.pair haM_B mSplusC) tmNatShiftL
    let mU := TM2Spec.comp mU2 tmNatShiftR1
    have hsC : mC.spaceOf (B, (rem, (c, s))) ≤ 160 * L + 100 := by
      apply comp_space_bound; rw [tm2Spec_fst_spaceOf]
      simp only [nat2Enc, pairBitEnc_length]; linarith only [hsCS, hlB, hL_def]
    have hsP_1 : (TM2Spec.pair haM_B (TM2Spec.const haStateEnc natEnc 1)).spaceOf (B, (rem, (c, s))) ≤ 80 * L + 50 := by
      apply pair_space_bound; dsimp only; rw [tm2Spec_const_spaceOf]
      simp only [natEnc_length_one]; linarith only [hsB, hin, hlB, hB_L]
    have hsOnePow : mOnePow.spaceOf (B, (rem, (c, s))) ≤ 180 * L + 140 := by
      apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]
      have hsh := tmNatShiftL_spaceOf_le (B, 1); simp only [natEnc_length_one] at hsh
      linarith only [hsP_1, hsh, hin_exp, hlB, hS_L, hB_L]
    have hsP_sc : (TM2Spec.pair mOnePow mC).spaceOf (B, (rem, (c, s))) ≤ 400 * L + 280 := by
      apply pair_space_bound; dsimp only; linarith only [hsOnePow, hsC, hin, hS_L, hc_L]
    have hsSplusC : mSplusC.spaceOf (B, (rem, (c, s))) ≤ 550 * L + 400 := by
      apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have ha := tmNatAdd_spaceOf_le (1 * 2 ^ B, c)
      linarith only [hsP_sc, ha, hin_exp, hS_L, hSc_L, hc_L]
    have hsP_u2 : (TM2Spec.pair haM_B mSplusC).spaceOf (B, (rem, (c, s))) ≤ 650 * L + 450 := by
      apply pair_space_bound; dsimp only; linarith only [hsB, hsSplusC, hin, hlB, hSc_L, hB_L]
    have hsU2 : mU2.spaceOf (B, (rem, (c, s))) ≤ 850 * L + 600 := by
      apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have hsh := tmNatShiftL_spaceOf_le (B, 1 * 2 ^ B + c)
      linarith only [hsP_u2, hsh, hin_exp, hlB, hSc_L, hU2_L, hB_L]
    have hsU : mU.spaceOf (B, (rem, (c, s))) ≤ 1000 * L + 700 := by
      apply comp_space_bound; dsimp only
      have hsr := tmNatShiftR1_spaceOf_le ((1 * 2 ^ B + c) * 2 ^ B)
      linarith only [hsU2, hsr, hin, hU2_L, hlen_U]
    apply comp_space_bound
    dsimp only
    have hsq := tmNatISqrt_spaceOf_le ((1 * 2 ^ B + c) * 2 ^ B / 2)
    linarith only [hsU, hsq, hin, hlen_U, hlen_C']
  have hCS'_len : (nat2Enc (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
      (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))).length ≤ 7 * L := by
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlen_C', hlen_S', hL_ge]
  have hRCS'_len : (pairBitEnc natEnc nat2Enc (rem - 1, (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
      (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))))).length ≤ 10 * L := by
    rw [pairBitEnc_length]; linarith only [hlen_Rem', hCS'_len, hL_ge]
  have hsNext : haM_Next.spaceOf (B, (rem, (c, s))) ≤ 250000 * L + 250000 := by
    dsimp only [haM_Next]
    let mS := TM2Spec.comp haM_CS (TM2Spec.snd natEnc natEnc)
    let mNum := TM2Spec.comp (TM2Spec.pair haM_B mS) tmNatShiftL
    let mDen := TM2Spec.comp haM_C' tmNatShiftL1
    let mS' := TM2Spec.comp (TM2Spec.pair mNum mDen) tmNatDiv
    let mRem' := TM2Spec.comp (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 1)) tmNatSub
    have hsS : mS.spaceOf (B, (rem, (c, s))) ≤ 160 * L + 100 := by
      apply comp_space_bound; rw [tm2Spec_snd_spaceOf]
      simp only [nat2Enc, pairBitEnc_length]; linarith only [hsCS, hlB, hL_def]
    have hsP_num : (TM2Spec.pair haM_B mS).spaceOf (B, (rem, (c, s))) ≤ 260 * L + 160 := by
      apply pair_space_bound; dsimp only; linarith only [hsB, hsS, hin, hlB, hB_L, hs_L]
    have hsNum : mNum.spaceOf (B, (rem, (c, s))) ≤ 400 * L + 300 := by
      apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have hsh := tmNatShiftL_spaceOf_le (B, s)
      linarith only [hsP_num, hsh, hin_exp, hlB, hlen_Num, hB_L, hs_L]
    have hsDen : mDen.spaceOf (B, (rem, (c, s))) ≤ 35000 * L + 35000 := by
      apply comp_space_bound; dsimp only
      have hsl := tmNatShiftL1_spaceOf_le (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))
      linarith only [hsC', hsl, hin, hlen_C', hlen_Den]
    have hsP_s' : (TM2Spec.pair mNum mDen).spaceOf (B, (rem, (c, s))) ≤ 36000 * L + 36000 := by
      apply pair_space_bound; dsimp only; linarith only [hsNum, hsDen, hin, hlen_Num, hlen_Den]
    have hsS' : mS'.spaceOf (B, (rem, (c, s))) ≤ 200000 * L + 200000 := by
      apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length]
      have hdiv := tmNatDiv_spaceOf_le (s * 2 ^ B, 2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))
      linarith only [hsP_s', hdiv, hin_exp, hlen_Num, hlen_Den, hlen_S']
    have hsP_rem : (TM2Spec.pair haM_Rem (TM2Spec.const haStateEnc natEnc 1)).spaceOf (B, (rem, (c, s))) ≤ 140 * L + 100 := by
      apply pair_space_bound; dsimp only; rw [tm2Spec_const_spaceOf]
      simp only [natEnc_length_one]; linarith only [hsRem, hin, hrem_L]
    have hsRem' : mRem'.spaceOf (B, (rem, (c, s))) ≤ 280 * L + 200 := by
      apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length, natEnc_length_one]
      have hsub := tmNatSub_spaceOf_le (rem, 1); simp only [natEnc_length_one] at hsub
      linarith only [hsP_rem, hsub, hin_exp, hlen_Rem', hrem_L]
    have hsP1 : (TM2Spec.pair haM_C' mS').spaceOf (B, (rem, (c, s))) ≤ 235000 * L + 235000 := by
      apply pair_space_bound; dsimp only
      linarith only [hsC', hsS', hin, hlen_C', hlen_S']
    have hsP2 : (TM2Spec.pair mRem' (TM2Spec.pair haM_C' mS')).spaceOf (B, (rem, (c, s))) ≤ 240000 * L + 240000 := by
      apply pair_space_bound; dsimp only
      linarith only [hsRem', hsP1, hin, hlen_Rem', hCS'_len]
    apply pair_space_bound
    dsimp only
    linarith only [hsB, hsP2, hin, hlB, hRCS'_len, hB_L]
  have hNext_len : (haStateEnc (B, (rem - 1, (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
      (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))))).length ≤ 14 * L := by
    dsimp only [haStateEnc]; rw [pairBitEnc_length]; linarith only [hlB, hRCS'_len, hB_L, hL_ge]
  have hCS_len : (nat2Enc (c, s)).length ≤ 4 * L := by
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hc_L, hs_L, hL_ge]
  have hsInr : (TM2Spec.comp haM_CS (tmInr haStateEnc nat2Enc)).spaceOf (B, (rem, (c, s))) ≤ 200 * L + 140 := by
    apply comp_space_bound; dsimp only; simp only [sumBitEnc, List.length_cons]
    have hi := tmInr_spaceOf_le haStateEnc nat2Enc (c, s)
    linarith only [hsCS, hi, hin, hCS_len]
  have hsInl : (TM2Spec.comp haM_Next (tmInl haStateEnc nat2Enc)).spaceOf (B, (rem, (c, s))) ≤ 260000 * L + 260000 := by
    apply comp_space_bound; dsimp only; simp only [sumBitEnc, List.length_cons]
    have hi := tmInl_spaceOf_le haStateEnc nat2Enc
      (B, (rem - 1, (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
        (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))))
    linarith only [hsNext, hi, hin, hNext_len]
  rw [hL_def]
  refine cond_space_bound haM_IsZero (TM2Spec.comp haM_CS (tmInr haStateEnc nat2Enc))
    (TM2Spec.comp haM_Next (tmInl haStateEnc nat2Enc)) (B, (rem, (c, s))) ?_
  dsimp only
  by_cases hz : rem = 0
  · have hd : decide (rem = 0) = true := decide_eq_true hz
    simp only [hd, ↓reduceIte, sumBitEnc, List.length_cons]
    linarith only [hsIsZero, hsInr, hin, hCS_len]
  · have hd : decide (rem = 0) = false := decide_eq_false hz
    simp only [hd, Bool.false_eq_true, ↓reduceIte, sumBitEnc, List.length_cons]
    linarith only [hsIsZero, hsInl, hin, hNext_len]

private lemma haStepTM_spaceOf_le (st : ℕ × (ℕ × (ℕ × ℕ))) :
    let L := st.1 + (natEnc st.2.1).length + (natEnc st.2.2.1).length + (natEnc st.2.2.2).length + 4
    haStepTM.spaceOf st ≤ 400000 * L + 400000 :=
  haStepTMRaw_spaceOf_le st

/-- Inner loop machine computing `st ↦ halfAngleIter (2 ^ st.1) st.2.1 st.2.2` in
`O((rem + 1) * (B + |rem| + |c| + |s| + 1)^2)` time and `O(B + |rem| + |c| + |s| + 1)` space! -/
private noncomputable def tmHalfAngleLoop :
    TM2Spec haStateEnc nat2Enc (fun st => halfAngleIter (2 ^ st.1) st.2.1 st.2.2) :=
  tmLoopBounded (fun st => halfAngleIter (2 ^ st.1) st.2.1 st.2.2) haStepTM
    (fun st =>
      let L := 3 * st.1 + (natEnc st.2.1).length + (natEnc st.2.2.1).length + (natEnc st.2.2.2).length + 6
      (st.2.1 + 1) * (7 * 10 ^ 12 * L ^ 2 + 7 * 10 ^ 12))
    (fun st =>
      let L := 3 * st.1 + (natEnc st.2.1).length + (natEnc st.2.2.1).length + (natEnc st.2.2.2).length + 6
      10 ^ 6 * L + 10 ^ 6)
    (fun st0 => by
      rcases st0 with ⟨B0, rem0, c0, s0⟩
      dsimp only
      let L0 := 3 * B0 + (natEnc rem0).length + (natEnc c0).length + (natEnc s0).length + 6
      let I : (ℕ × (ℕ × (ℕ × ℕ))) → Prop := fun st =>
        st.1 = B0 ∧ st.2.1 ≤ rem0 ∧
        (natEnc st.2.2.1).length ≤ max (B0 + 1) (natEnc c0).length ∧
        (natEnc st.2.2.2).length ≤ max (B0 + 1) (natEnc s0).length
      have hI0 : I (B0, (rem0, (c0, s0))) := ⟨rfl, le_rfl, le_max_right _ _, le_max_right _ _⟩
      refine loopTrace_of_measure I (fun st => st.2.1)
        (fun st => halfAngleIter (2 ^ st.1) st.2.1 st.2.2)
        (7 * 10 ^ 12 * L0 ^ 2 + 7 * 10 ^ 12) (10 ^ 6 * L0 + 10 ^ 6)
        (fun st hst => by
          rcases st with ⟨B, rem, c, s⟩
          rcases hst with ⟨hB, hrem, hlc, hls⟩
          subst hB
          let Lst := B + (natEnc rem).length + (natEnc c).length + (natEnc s).length + 4
          have hlr_le : (natEnc rem).length ≤ (natEnc rem0).length := natEnc_length_mono hrem
          have hlc_le : (natEnc c).length ≤ B + 1 + (natEnc c0).length :=
            le_trans hlc (max_le (by omega) (by omega))
          have hls_le : (natEnc s).length ≤ B + 1 + (natEnc s0).length :=
            le_trans hls (max_le (by omega) (by omega))
          have hLst_le : Lst ≤ L0 := by dsimp only [Lst, L0]; omega
          have hLst_sq : Lst ^ 2 ≤ L0 ^ 2 := Nat.pow_le_pow_left hLst_le 2
          have hL0_le_sq : L0 ≤ L0 ^ 2 := by dsimp only [L0]; nlinarith
          have hbdT : haStepTM.timeOf (B, (rem, (c, s))) ≤ 3 * 10 ^ 12 * Lst ^ 2 + 3 * 10 ^ 12 :=
            haStepTM_timeOf_le (B, (rem, (c, s)))
          have hbdS : haStepTM.spaceOf (B, (rem, (c, s))) ≤ 400000 * Lst + 400000 :=
            haStepTM_spaceOf_le (B, (rem, (c, s)))
          have hst_len : (haStateEnc (B, (rem, (c, s)))).length ≤ 10 * L0 := by
            have hlB : (natEnc B).length ≤ B := natEnc_length_le_self B
            simp only [haStateEnc, nat2Enc, pairBitEnc_length]; dsimp only [L0]; omega
          have hmatch_len : (match haStepFn (B, (rem, (c, s))) with
              | .inl x' => (haStateEnc x').length | .inr b => (nat2Enc b).length) ≤ 14 * L0 := by
            dsimp only [haStepFn]
            split_ifs with hz
            · simp only [nat2Enc, pairBitEnc_length]; dsimp only [L0]; omega
            · have hlB : (natEnc B).length ≤ B := natEnc_length_le_self B
              have hlr' : (natEnc (rem - 1)).length ≤ (natEnc rem).length := natEnc_length_sub_le _ 1
              have hpow : (natEnc (2 ^ B)).length ≤ B + 1 := by
                rw [natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
              have h1 : (natEnc (1 * 2 ^ B + c)).length ≤ B + (natEnc c).length + 2 := by
                rw [one_mul]; have := natEnc_length_add_le (2 ^ B) c; omega
              have h2 : (natEnc ((1 * 2 ^ B + c) * 2 ^ B / 2)).length ≤ 2 * B + (natEnc c).length + 3 :=
                le_trans (natEnc_length_div_le _ 2) (by have := natEnc_length_mul_le (1 * 2 ^ B + c) (2 ^ B); omega)
              have hc' : (natEnc (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length ≤ 2 * B + (natEnc c).length + 3 :=
                le_trans (natEnc_length_mono (Nat.sqrt_le_self _)) h2
              have hs' : (natEnc ((s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))).length ≤
                  (natEnc s).length + B + 1 :=
                le_trans (natEnc_length_div_le _ _) (by have := natEnc_length_mul_le s (2 ^ B); omega)
              simp only [haStateEnc, nat2Enc, pairBitEnc_length]; dsimp only [L0]; omega
          refine ⟨?_, ?_, ?_⟩
          · have h1 : 3 * 10 ^ 12 * Lst ^ 2 ≤ 3 * 10 ^ 12 * L0 ^ 2 := Nat.mul_le_mul_left _ hLst_sq
            cases hsx : haStepFn (B, (rem, (c, s))) with
            | inl x' =>
              simp only [hsx] at hmatch_len ⊢
              linarith only [hbdT, h1, hst_len, hmatch_len, hL0_le_sq]
            | inr b =>
              simp only [hsx] at hmatch_len ⊢
              linarith only [hbdT, h1, hst_len, hmatch_len, hL0_le_sq]
          · have h1 : 400000 * Lst ≤ 400000 * L0 := Nat.mul_le_mul_left _ hLst_le
            cases hsx : haStepFn (B, (rem, (c, s))) with
            | inl x' =>
              simp only [hsx] at hmatch_len ⊢
              apply max_le
              · linarith only [hbdS, h1]
              · apply max_le <;> linarith only [hst_len, hmatch_len]
            | inr b =>
              simp only [hsx] at hmatch_len ⊢
              apply max_le
              · linarith only [hbdS, h1]
              · apply max_le <;> linarith only [hst_len, hmatch_len]
          · dsimp only [haStepFn]
            split_ifs with hz
            · simp [hz, halfAngleIter]
            · obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
              have hstep_eq : halfAngleIter (2 ^ B) (rem - 1)
                  (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2),
                   (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))) =
                  halfAngleIter (2 ^ B) rem (c, s) := by
                rw [hk]; simp [halfAngleIter]
              have hc'_le_max : Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2) ≤ max (2 ^ B) c := by
                set M := max (2 ^ B) c
                have hsq := Nat.sqrt_le ((1 * 2 ^ B + c) * 2 ^ B / 2)
                have h1 : 2 ^ B ≤ M := le_max_left _ _
                have h2 : c ≤ M := le_max_right _ _
                have h3 : (1 * 2 ^ B + c) * 2 ^ B ≤ 2 * (M * M) := by
                  calc (1 * 2 ^ B + c) * 2 ^ B = (2 ^ B + c) * 2 ^ B := by rw [one_mul]
                    _ ≤ (M + M) * M := Nat.mul_le_mul (Nat.add_le_add h1 h2) h1
                    _ = 2 * (M * M) := by ring
                have h4 : (1 * 2 ^ B + c) * 2 ^ B / 2 ≤ M * M := by omega
                by_contra h
                push Not at h
                have h5 : (M + 1) * (M + 1) ≤
                    Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2) * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2) :=
                  Nat.mul_le_mul h h
                have h6 : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by ring
                omega
              have hs'_le_max : (s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)) ≤ max (2 ^ B) s := by
                cases hB0 : B with
                | zero =>
                  simp only [pow_zero, mul_one]
                  exact le_trans (Nat.div_le_self _ _) (le_max_right _ _)
                | succ b =>
                  have hS_even : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
                  have h2b_sq : 2 ^ b * 2 ^ b ≤ (1 * 2 ^ (b + 1) + c) * 2 ^ (b + 1) / 2 := by
                    have h4 : (2 * 2 ^ b) * (2 * 2 ^ b) = 4 * (2 ^ b * 2 ^ b) := by ring
                    have : 2 * (2 ^ b * 2 ^ b) ≤ (1 * 2 ^ (b + 1) + c) * 2 ^ (b + 1) := by
                      rw [one_mul, hS_even]
                      calc 2 * (2 ^ b * 2 ^ b) ≤ 4 * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_right _ (by decide)
                        _ = (2 * 2 ^ b) * (2 * 2 ^ b) := h4.symm
                        _ ≤ (2 * 2 ^ b + c) * (2 * 2 ^ b) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
                    omega
                  have hc'_ge : 2 ^ b ≤ Nat.sqrt ((1 * 2 ^ (b + 1) + c) * 2 ^ (b + 1) / 2) :=
                    Nat.le_sqrt.mpr h2b_sq
                  have h2c'_ge : 2 ^ (b + 1) ≤ 2 * Nat.sqrt ((1 * 2 ^ (b + 1) + c) * 2 ^ (b + 1) / 2) := by omega
                  have hS_pos : 0 < 2 ^ (b + 1) := Nat.two_pow_pos (b + 1)
                  calc (s * 2 ^ (b + 1)) / (2 * Nat.sqrt ((1 * 2 ^ (b + 1) + c) * 2 ^ (b + 1) / 2))
                      ≤ (s * 2 ^ (b + 1)) / 2 ^ (b + 1) := Nat.div_le_div_left h2c'_ge hS_pos
                    _ = s := Nat.mul_div_cancel _ hS_pos
                    _ ≤ max (2 ^ (b + 1)) s := le_max_right _ _
              have hlen_pow : (natEnc (2 ^ B)).length ≤ B + 1 := by
                rw [natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
              have hlc' : (natEnc (Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2))).length ≤
                  max (B + 1) (natEnc c0).length := by
                rcases le_total (2 ^ B) c with hle | hle
                · rw [max_eq_right hle] at hc'_le_max
                  exact le_trans (natEnc_length_mono hc'_le_max) hlc
                · rw [max_eq_left hle] at hc'_le_max
                  exact le_trans (natEnc_length_mono hc'_le_max) (le_trans hlen_pow (le_max_left _ _))
              have hls' : (natEnc ((s * 2 ^ B) / (2 * Nat.sqrt ((1 * 2 ^ B + c) * 2 ^ B / 2)))).length ≤
                  max (B + 1) (natEnc s0).length := by
                rcases le_total (2 ^ B) s with hle | hle
                · rw [max_eq_right hle] at hs'_le_max
                  exact le_trans (natEnc_length_mono hs'_le_max) hls
                · rw [max_eq_left hle] at hs'_le_max
                  exact le_trans (natEnc_length_mono hs'_le_max) (le_trans hlen_pow (le_max_left _ _))
              have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hz
              exact ⟨⟨rfl, Nat.le_trans (Nat.sub_le _ 1) hrem, hlc', hls'⟩, hstep_eq,
                Nat.sub_lt hrem_pos Nat.one_pos⟩)
        (B0, (rem0, (c0, s0))) hI0)

private lemma halfAngleFixed_bitLen_le (B r : ℕ) :
    (natEnc (halfAngleFixed (2 ^ B) r).1).length ≤ B + 1 ∧
    (natEnc (halfAngleFixed (2 ^ B) r).2).length ≤ B + 1 := by
  have hpow_sz : (natEnc (2 ^ B)).length ≤ B + 1 := by
    rw [natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbd : (halfAngleFixed (2 ^ B) r).1 ≤ 2 ^ B ∧ (halfAngleFixed (2 ^ B) r).2 ≤ 2 ^ B := by
    induction r with
    | zero => simp [halfAngleFixed]
    | succ r1 ih =>
      cases r1 with
      | zero => simp [halfAngleFixed]
      | succ r2 =>
        cases r2 with
        | zero => simp [halfAngleFixed]
        | succ r3 =>
          have hstep := halfAngleStep_bounds B _ _ ih.1 ih.2
          simpa [halfAngleFixed, Nat.mul_comm (2 ^ B)] using hstep
  exact ⟨le_trans (natEnc_length_mono hbd.1) hpow_sz, le_trans (natEnc_length_mono hbd.2) hpow_sz⟩

private noncomputable def tmHalfAngleOmegaRaw :=
  let mB := TM2Spec.fst natEnc natEnc
  let mK := TM2Spec.snd natEnc natEnc
  let mIs0 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 0)) tmNatEq
  let mIs1 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 1)) tmNatEq
  let mPow := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.const nat2Enc natEnc 1)) tmNatShiftL
  let mOut0 := TM2Spec.pair mPow (TM2Spec.const nat2Enc natEnc 0)
  let mOut1 := TM2Spec.const nat2Enc nat2Enc (0, 0)
  let mRem := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 2)) tmNatSub
  let mInit := TM2Spec.pair mB (TM2Spec.pair mRem (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow))
  let mOutGe2 := TM2Spec.comp mInit tmHalfAngleLoop
  TM2Spec.cond mIs0 mOut0 (TM2Spec.cond mIs1 mOut1 mOutGe2)

private lemma tmHalfAngleOmegaRaw_timeOf_le (p : ℕ × ℕ) :
    tmHalfAngleOmegaRaw.timeOf p ≤
      3 * 10 ^ 15 * (p.2 + 1) * (p.1 + (natEnc p.2).length + 4) ^ 2 + 3 * 10 ^ 15 := by
  rcases p with ⟨B, k⟩
  dsimp only [tmHalfAngleOmegaRaw]
  let mB := TM2Spec.fst natEnc natEnc
  let mK := TM2Spec.snd natEnc natEnc
  let mIs0 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 0)) tmNatEq
  let mIs1 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 1)) tmNatEq
  let mPow := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.const nat2Enc natEnc 1)) tmNatShiftL
  let mOut0 := TM2Spec.pair mPow (TM2Spec.const nat2Enc natEnc 0)
  let mOut1 := TM2Spec.const nat2Enc nat2Enc (0, 0)
  let mRem := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 2)) tmNatSub
  let mInit := TM2Spec.pair mB (TM2Spec.pair mRem (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow))
  let mOutGe2 := TM2Spec.comp mInit tmHalfAngleLoop
  let L := B + (natEnc k).length + 4
  have hL_def : B + (natEnc k).length + 4 = L := rfl
  have hlB : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hL_ge : 4 ≤ L := by omega
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have hL_le_kL : L ≤ (k + 1) * L ^ 2 :=
    le_trans hL_le_sq (Nat.le_mul_of_pos_left _ (by omega))
  have hin : (nat2Enc (B, k)).length ≤ 3 * L := by
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have hpow_len : (natEnc (1 * 2 ^ B)).length ≤ B + 1 := by
    rw [one_mul, natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hrem_len : (natEnc (k - 2)).length ≤ (natEnc k).length := natEnc_length_sub_le k 2
  have htB : mB.timeOf (B, k) ≤ 10 * L + 10 := by
    have h := tm2Spec_fst_timeOf natEnc natEnc (B, k); linarith only [h, hlB, hL_def]
  have htK : mK.timeOf (B, k) ≤ 10 * L + 10 := by
    have h := tm2Spec_snd_timeOf natEnc natEnc (B, k); linarith only [h, hlB, hL_def]
  have htIs0 : mIs0.timeOf (B, k) ≤ 150 * L + 250 := by
    apply comp_time_bound
    have hp : (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 0)).timeOf (B, k) ≤ 60 * L + 60 := by
      apply pair_time_bound
      have hco := tm2Spec_const_timeOf nat2Enc natEnc 0 (B, k)
      simp only [natEnc_length_zero] at hco ⊢; linarith only [htK, hco, hin, hL_def]
    have heq := tmNatEq_timeOf_le (k, 0)
    simp only [boolBitEnc, List.length_singleton, pairBitEnc_length, natEnc_length_zero] at heq ⊢
    linarith only [hp, heq, hin, hlB, hL_def]
  have htIs1 : mIs1.timeOf (B, k) ≤ 150 * L + 250 := by
    apply comp_time_bound
    have hp : (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 1)).timeOf (B, k) ≤ 60 * L + 60 := by
      apply pair_time_bound
      have hco := tm2Spec_const_timeOf nat2Enc natEnc 1 (B, k)
      simp only [natEnc_length_one] at hco ⊢; linarith only [htK, hco, hin, hL_def]
    have heq := tmNatEq_timeOf_le (k, 1)
    simp only [boolBitEnc, List.length_singleton, pairBitEnc_length, natEnc_length_one] at heq ⊢
    linarith only [hp, heq, hin, hlB, hL_def]
  have htPow : mPow.timeOf (B, k) ≤ 250 * L + 400 := by
    apply comp_time_bound
    have hp : (TM2Spec.pair mB (TM2Spec.const nat2Enc natEnc 1)).timeOf (B, k) ≤ 60 * L + 60 := by
      apply pair_time_bound
      have hco := tm2Spec_const_timeOf nat2Enc natEnc 1 (B, k)
      simp only [natEnc_length_one] at hco ⊢; linarith only [htB, hco, hin, hlB, hL_def]
    have hsh := tmNatShiftL_timeOf_le (B, 1)
    simp only [pairBitEnc_length, natEnc_length_one] at hsh ⊢
    linarith only [hp, hsh, hin, hlB, hpow_len, hL_def]
  have htOut0 : mOut0.timeOf (B, k) ≤ 650 * L + 1000 := by
    apply pair_time_bound
    have hco := tm2Spec_const_timeOf nat2Enc natEnc 0 (B, k)
    simp only [natEnc_length_zero] at hco ⊢; linarith only [htPow, hco, hin, hpow_len, hL_def]
  have htOut1 : mOut1.timeOf (B, k) ≤ 10 * L + 10 := by
    dsimp only [mOut1]
    rw [tm2Spec_const_timeOf]
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have htRem : mRem.timeOf (B, k) ≤ 200 * L + 300 := by
    apply comp_time_bound
    have hp : (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 2)).timeOf (B, k) ≤ 60 * L + 60 := by
      apply pair_time_bound
      have hco := tm2Spec_const_timeOf nat2Enc natEnc 2 (B, k)
      have h2 : (natEnc 2).length = 2 := by decide
      simp only [h2] at hco ⊢; linarith only [htK, hco, hin, hL_def]
    have hsub := tmNatSub_timeOf_le (k, 2)
    have h2 : (natEnc 2).length = 2 := by decide
    simp only [pairBitEnc_length, h2] at hsub ⊢
    linarith only [hp, hsub, hin, hlB, hrem_len, hL_def]
  have htInit : mInit.timeOf (B, k) ≤ 4000 * L + 6000 := by
    have hp1 : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow).timeOf (B, k) ≤ 600 * L + 1000 := by
      apply pair_time_bound
      have hco := tm2Spec_const_timeOf nat2Enc natEnc 0 (B, k)
      simp only [natEnc_length_zero] at hco ⊢; linarith only [hco, htPow, hin, hpow_len, hL_def]
    have hp2 : (TM2Spec.pair mRem (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow)).timeOf (B, k) ≤
        1700 * L + 2800 := by
      apply pair_time_bound
      simp only [pairBitEnc_length, natEnc_length_zero]
      linarith only [htRem, hp1, hin, hlB, hrem_len, hpow_len, hL_def]
    apply pair_time_bound
    simp only [pairBitEnc_length, natEnc_length_zero]
    linarith only [htB, hp2, hin, hlB, hrem_len, hpow_len, hL_def]
  have hInit_len : (haStateEnc (B, (k - 2, (0, 1 * 2 ^ B)))).length ≤ 10 * L := by
    simp only [haStateEnc, nat2Enc, pairBitEnc_length, natEnc_length_zero]
    linarith only [hlB, hrem_len, hpow_len, hL_def]
  have hLoop_out_len : (nat2Enc (halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length ≤ 4 * L := by
    have h1 : halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B) = halfAngleFixed (2 ^ B) ((k - 2) + 2) := by
      simpa [halfAngleFixed, one_mul, zero_add] using halfAngleIter_eq (2 ^ B) 0 (k - 2)
    rw [h1]
    have h2 := halfAngleFixed_bitLen_le B ((k - 2) + 2)
    simp only [nat2Enc, pairBitEnc_length]; linarith only [h2.1, h2.2, hL_def]
  have htLoop : tmHalfAngleLoop.timeOf (B, (k - 2, (0, 1 * 2 ^ B))) ≤
      15 * 10 ^ 13 * (k + 1) * L ^ 2 + 15 * 10 ^ 13 := by
    have hlt : tmHalfAngleLoop.timeOf (B, (k - 2, (0, 1 * 2 ^ B))) =
        4 * (haStateEnc (B, (k - 2, (0, 1 * 2 ^ B)))).length +
        ((k - 2) + 1) * (7 * 10 ^ 12 * (3 * B + (natEnc (k - 2)).length +
          (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) ^ 2 + 7 * 10 ^ 12) +
        4 * (nat2Enc (halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length + 14 := rfl
    have hL_in : 3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6 ≤ 4 * L := by
      simp only [natEnc_length_zero]; linarith only [hrem_len, hpow_len, hL_def]
    have hsq : (3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) ^ 2 ≤
        16 * L ^ 2 := by
      have := Nat.pow_le_pow_left hL_in 2
      have h16 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
      rw [h16] at this; exact this
    have hrem_le : (k - 2) + 1 ≤ k + 1 := by omega
    have hprod1 : ((k - 2) + 1) * (7 * 10 ^ 12 * (3 * B + (natEnc (k - 2)).length +
        (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) ^ 2 + 7 * 10 ^ 12) ≤
        (k + 1) * (119 * 10 ^ 12 * L ^ 2) := by
      apply Nat.mul_le_mul hrem_le
      have h1 : 7 * 10 ^ 12 * (3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) ^ 2 ≤
          112 * 10 ^ 12 * L ^ 2 := by
        have := Nat.mul_le_mul_left (7 * 10 ^ 12) hsq; linarith only [this]
      have h2 : 7 * 10 ^ 12 ≤ 7 * 10 ^ 12 * L ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
      linarith only [h1, h2]
    have hprod2 : (k + 1) * (119 * 10 ^ 12 * L ^ 2) = 119 * 10 ^ 12 * (k + 1) * L ^ 2 := by ring
    linarith only [hlt, hprod1, hprod2, hInit_len, hLoop_out_len, hL_le_kL]
  have htOutGe2 : mOutGe2.timeOf (B, k) ≤ 35 * 10 ^ 13 * (k + 1) * L ^ 2 + 35 * 10 ^ 13 := by
    apply comp_time_bound
    linarith only [htInit, htLoop, hin, hInit_len, hLoop_out_len, hL_le_kL]
  have htCond1 : (TM2Spec.cond mIs1 mOut1 mOutGe2).timeOf (B, k) ≤
      8 * 10 ^ 14 * (k + 1) * L ^ 2 + 8 * 10 ^ 14 := by
    apply cond_time_bound
    dsimp only [Function.comp_apply]
    by_cases h1 : k = 1
    · have hd : decide (k = 1) = true := decide_eq_true h1
      have h00 : (nat2Enc (0, 0)).length = 2 := by simp [nat2Enc, pairBitEnc_length, natEnc_length_zero]
      simp only [hd, ↓reduceIte, h00]
      linarith only [htIs1, htOut1, hin, hL_le_kL]
    · have hd : decide (k = 1) = false := decide_eq_false h1
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      linarith only [htIs1, htOutGe2, hin, hLoop_out_len, hL_le_kL]
  rw [hL_def]
  refine cond_time_bound mIs0 mOut0 (TM2Spec.cond mIs1 mOut1 mOutGe2) (B, k) ?_
  dsimp only [Function.comp_apply]
  by_cases h0 : k = 0
  · have hd : decide (k = 0) = true := decide_eq_true h0
    simp only [hd, ↓reduceIte]
    have hout0_len : (nat2Enc (1 * 2 ^ B, 0)).length ≤ 4 * L := by
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero]; linarith only [hpow_len, hL_def]
    linarith only [htIs0, htOut0, hin, hout0_len, hL_le_kL]
  · have hd : decide (k = 0) = false := decide_eq_false h0
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hout_else : (nat2Enc (if decide (k = 1) = true then (0, 0) else
        halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length ≤ 4 * L := by
      by_cases h1 : k = 1
      · simp only [h1, decide_true, ↓reduceIte, nat2Enc, pairBitEnc_length, natEnc_length_zero]; linarith only [hL_ge]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hLoop_out_len
    linarith only [htIs0, htCond1, hin, hout_else, hL_le_kL]

private lemma tmHalfAngleOmegaRaw_spaceOf_le (p : ℕ × ℕ) :
    tmHalfAngleOmegaRaw.spaceOf p ≤
      2 * 10 ^ 7 * (p.1 + (natEnc p.2).length + 4) + 2 * 10 ^ 7 := by
  rcases p with ⟨B, k⟩
  dsimp only [tmHalfAngleOmegaRaw]
  let mB := TM2Spec.fst natEnc natEnc
  let mK := TM2Spec.snd natEnc natEnc
  let mIs0 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 0)) tmNatEq
  let mIs1 := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 1)) tmNatEq
  let mPow := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.const nat2Enc natEnc 1)) tmNatShiftL
  let mOut0 := TM2Spec.pair mPow (TM2Spec.const nat2Enc natEnc 0)
  let mOut1 := TM2Spec.const nat2Enc nat2Enc (0, 0)
  let mRem := TM2Spec.comp (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 2)) tmNatSub
  let mInit := TM2Spec.pair mB (TM2Spec.pair mRem (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow))
  let mOutGe2 := TM2Spec.comp mInit tmHalfAngleLoop
  let L := B + (natEnc k).length + 4
  have hL_def : B + (natEnc k).length + 4 = L := rfl
  have hlB : (natEnc B).length ≤ B := natEnc_length_le_self B
  have hL_ge : 4 ≤ L := by omega
  have hin : (nat2Enc (B, k)).length ≤ 3 * L := by
    simp only [nat2Enc, pairBitEnc_length]; linarith only [hlB, hL_def]
  have hpow_len : (natEnc (1 * 2 ^ B)).length ≤ B + 1 := by
    rw [one_mul, natEnc_length, Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hrem_len : (natEnc (k - 2)).length ≤ (natEnc k).length := natEnc_length_sub_le k 2
  have hsB : mB.spaceOf (B, k) ≤ 10 * L + 10 := by
    have h := tm2Spec_fst_spaceOf natEnc natEnc (B, k); linarith only [h, hlB, hL_def]
  have hsK : mK.spaceOf (B, k) ≤ 10 * L + 10 := by
    have h := tm2Spec_snd_spaceOf natEnc natEnc (B, k); linarith only [h, hlB, hL_def]
  have hsIs0 : mIs0.spaceOf (B, k) ≤ 80 * L + 80 := by
    apply comp_space_bound
    have hp : (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 0)).spaceOf (B, k) ≤ 30 * L + 30 := by
      apply pair_space_bound
      have hco := tm2Spec_const_spaceOf nat2Enc natEnc 0 (B, k)
      simp only [natEnc_length_zero] at hco ⊢; linarith only [hsK, hco, hin, hL_def]
    have heq := tmNatEq_spaceOf_le (k, 0)
    simp only [boolBitEnc, List.length_singleton, pairBitEnc_length, natEnc_length_zero] at heq ⊢
    linarith only [hp, heq, hin, hlB, hL_def]
  have hsIs1 : mIs1.spaceOf (B, k) ≤ 80 * L + 80 := by
    apply comp_space_bound
    have hp : (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 1)).spaceOf (B, k) ≤ 30 * L + 30 := by
      apply pair_space_bound
      have hco := tm2Spec_const_spaceOf nat2Enc natEnc 1 (B, k)
      simp only [natEnc_length_one] at hco ⊢; linarith only [hsK, hco, hin, hL_def]
    have heq := tmNatEq_spaceOf_le (k, 1)
    simp only [boolBitEnc, List.length_singleton, pairBitEnc_length, natEnc_length_one] at heq ⊢
    linarith only [hp, heq, hin, hlB, hL_def]
  have hsPow : mPow.spaceOf (B, k) ≤ 80 * L + 80 := by
    apply comp_space_bound
    have hp : (TM2Spec.pair mB (TM2Spec.const nat2Enc natEnc 1)).spaceOf (B, k) ≤ 30 * L + 30 := by
      apply pair_space_bound
      have hco := tm2Spec_const_spaceOf nat2Enc natEnc 1 (B, k)
      simp only [natEnc_length_one] at hco ⊢; linarith only [hsB, hco, hin, hlB, hL_def]
    have hsh := tmNatShiftL_spaceOf_le (B, 1)
    simp only [pairBitEnc_length, natEnc_length_one] at hsh ⊢
    linarith only [hp, hsh, hin, hlB, hpow_len, hL_def]
  have hsOut0 : mOut0.spaceOf (B, k) ≤ 120 * L + 120 := by
    apply pair_space_bound
    have hco := tm2Spec_const_spaceOf nat2Enc natEnc 0 (B, k)
    simp only [natEnc_length_zero] at hco ⊢; linarith only [hsPow, hco, hin, hpow_len, hL_def]
  have hsOut1 : mOut1.spaceOf (B, k) ≤ 10 * L + 10 := by
    dsimp only [mOut1]
    rw [tm2Spec_const_spaceOf]
    simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero]; linarith only [hlB, hL_def]
  have hsRem : mRem.spaceOf (B, k) ≤ 80 * L + 80 := by
    apply comp_space_bound
    have hp : (TM2Spec.pair mK (TM2Spec.const nat2Enc natEnc 2)).spaceOf (B, k) ≤ 30 * L + 30 := by
      apply pair_space_bound
      have hco := tm2Spec_const_spaceOf nat2Enc natEnc 2 (B, k)
      have h2 : (natEnc 2).length = 2 := by decide
      simp only [h2] at hco ⊢; linarith only [hsK, hco, hin, hL_def]
    have hsub := tmNatSub_spaceOf_le (k, 2)
    have h2 : (natEnc 2).length = 2 := by decide
    simp only [pairBitEnc_length, h2] at hsub ⊢
    linarith only [hp, hsub, hin, hlB, hrem_len, hL_def]
  have hsInit : mInit.spaceOf (B, k) ≤ 350 * L + 350 := by
    have hp1 : (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow).spaceOf (B, k) ≤ 120 * L + 120 := by
      apply pair_space_bound
      have hco := tm2Spec_const_spaceOf nat2Enc natEnc 0 (B, k)
      simp only [natEnc_length_zero] at hco ⊢; linarith only [hco, hsPow, hin, hpow_len, hL_def]
    have hp2 : (TM2Spec.pair mRem (TM2Spec.pair (TM2Spec.const nat2Enc natEnc 0) mPow)).spaceOf (B, k) ≤
        230 * L + 230 := by
      apply pair_space_bound
      simp only [pairBitEnc_length, natEnc_length_zero]
      linarith only [hsRem, hp1, hin, hlB, hrem_len, hpow_len, hL_def]
    apply pair_space_bound
    simp only [pairBitEnc_length, natEnc_length_zero]
    linarith only [hsB, hp2, hin, hlB, hrem_len, hpow_len, hL_def]
  have hInit_len : (haStateEnc (B, (k - 2, (0, 1 * 2 ^ B)))).length ≤ 10 * L := by
    simp only [haStateEnc, nat2Enc, pairBitEnc_length, natEnc_length_zero]
    linarith only [hlB, hrem_len, hpow_len, hL_def]
  have hLoop_out_len : (nat2Enc (halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length ≤ 4 * L := by
    have h1 : halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B) = halfAngleFixed (2 ^ B) ((k - 2) + 2) := by
      simpa [halfAngleFixed, one_mul, zero_add] using halfAngleIter_eq (2 ^ B) 0 (k - 2)
    rw [h1]
    have h2 := halfAngleFixed_bitLen_le B ((k - 2) + 2)
    simp only [nat2Enc, pairBitEnc_length]; linarith only [h2.1, h2.2, hL_def]
  have hsLoop : tmHalfAngleLoop.spaceOf (B, (k - 2, (0, 1 * 2 ^ B))) ≤ 5 * 10 ^ 6 * L + 5 * 10 ^ 6 := by
    have hls : tmHalfAngleLoop.spaceOf (B, (k - 2, (0, 1 * 2 ^ B))) =
        max (10 ^ 6 * (3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) + 10 ^ 6)
          (max (haStateEnc (B, (k - 2, (0, 1 * 2 ^ B)))).length
            (nat2Enc (halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length) + 1 +
          (haStateEnc (B, (k - 2, (0, 1 * 2 ^ B)))).length +
          (nat2Enc (halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length := rfl
    have hL_in : 3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6 ≤ 4 * L := by
      simp only [natEnc_length_zero]; linarith only [hrem_len, hpow_len, hL_def]
    have hS1 : 10 ^ 6 * (3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) + 10 ^ 6 ≤
        4 * 10 ^ 6 * L + 10 ^ 6 := by
      have := Nat.mul_le_mul_left (10 ^ 6) hL_in; linarith only [this]
    have hmax : max (10 ^ 6 * (3 * B + (natEnc (k - 2)).length + (natEnc 0).length + (natEnc (1 * 2 ^ B)).length + 6) + 10 ^ 6)
        (max (haStateEnc (B, (k - 2, (0, 1 * 2 ^ B)))).length
          (nat2Enc (halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length) ≤ 4 * 10 ^ 6 * L + 10 ^ 6 := by
      apply max_le hS1
      apply max_le <;> linarith only [hInit_len, hLoop_out_len]
    linarith only [hls, hmax, hInit_len, hLoop_out_len]
  have hsOutGe2 : mOutGe2.spaceOf (B, k) ≤ 6 * 10 ^ 6 * L + 6 * 10 ^ 6 := by
    apply comp_space_bound
    linarith only [hsInit, hsLoop, hin, hInit_len, hLoop_out_len]
  have hsCond1 : (TM2Spec.cond mIs1 mOut1 mOutGe2).spaceOf (B, k) ≤ 7 * 10 ^ 6 * L + 7 * 10 ^ 6 := by
    apply cond_space_bound
    dsimp only [Function.comp_apply]
    by_cases h1 : k = 1
    · have hd : decide (k = 1) = true := decide_eq_true h1
      have h00 : (nat2Enc (0, 0)).length = 2 := by simp [nat2Enc, pairBitEnc_length, natEnc_length_zero]
      simp only [hd, ↓reduceIte, h00]
      linarith only [hsIs1, hsOut1, hin]
    · have hd : decide (k = 1) = false := decide_eq_false h1
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      linarith only [hsIs1, hsOutGe2, hin, hLoop_out_len]
  rw [hL_def]
  refine cond_space_bound mIs0 mOut0 (TM2Spec.cond mIs1 mOut1 mOutGe2) (B, k) ?_
  dsimp only [Function.comp_apply]
  by_cases h0 : k = 0
  · have hd : decide (k = 0) = true := decide_eq_true h0
    simp only [hd, ↓reduceIte]
    have hout0_len : (nat2Enc (1 * 2 ^ B, 0)).length ≤ 4 * L := by
      simp only [nat2Enc, pairBitEnc_length, natEnc_length_zero]; linarith only [hpow_len, hL_def]
    linarith only [hsIs0, hsOut0, hin, hout0_len]
  · have hd : decide (k = 0) = false := decide_eq_false h0
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hout_else : (nat2Enc (if decide (k = 1) = true then (0, 0) else
        halfAngleIter (2 ^ B) (k - 2) (0, 1 * 2 ^ B))).length ≤ 4 * L := by
      by_cases h1 : k = 1
      · simp only [h1, decide_true, ↓reduceIte, nat2Enc, pairBitEnc_length, natEnc_length_zero]; linarith only [hL_ge]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hLoop_out_len
    linarith only [hsIs0, hsCond1, hin, hout_else]

/-- **Half-Angle Root-of-Unity Generator (`tmHalfAngleOmega`)**:
computes `(B, k) ↦ halfAngleFixed (2 ^ B) k` in `O((k + 1) * (B + |k| + 1)^2)` time
and `O(B + |k| + 1)` space! -/
noncomputable def tmHalfAngleOmega :
    TM2Spec nat2Enc nat2Enc (fun p => halfAngleFixed (2 ^ p.1) p.2) :=
  tmHalfAngleOmegaRaw.weaken
    (fun p => by
      cases hk : p.2 with
      | zero => simp [halfAngleFixed]
      | succ k1 =>
        cases k1 with
        | zero => simp [halfAngleFixed]
        | succ m =>
          have hne0 : ¬ (m + 1 + 1 = 0) := by omega
          have hne1 : ¬ (m + 1 + 1 = 1) := by omega
          simp only [hne0, hne1, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
          have hsub : m + 1 + 1 - 2 = m := by omega
          rw [hsub]
          have heq := halfAngleIter_eq (2 ^ p.1) 0 m
          simpa [halfAngleFixed, zero_add] using heq)
    (fun p => 3 * 10 ^ 15 * (p.2 + 1) * (p.1 + (natEnc p.2).length + 4) ^ 2 + 3 * 10 ^ 15)
    (fun p => 2 * 10 ^ 7 * (p.1 + (natEnc p.2).length + 4) + 2 * 10 ^ 7)
    tmHalfAngleOmegaRaw_timeOf_le
    tmHalfAngleOmegaRaw_spaceOf_le

lemma tmHalfAngleOmega_timeOf_le (p : ℕ × ℕ) :
    tmHalfAngleOmega.timeOf p ≤
      3 * 10 ^ 15 * (p.2 + 1) * (p.1 + (natEnc p.2).length + 4) ^ 2 + 3 * 10 ^ 15 := le_rfl

lemma tmHalfAngleOmega_spaceOf_le (p : ℕ × ℕ) :
    tmHalfAngleOmega.spaceOf p ≤
      2 * 10 ^ 7 * (p.1 + (natEnc p.2).length + 4) + 2 * 10 ^ 7 := le_rfl

/-! ### Streaming List Combinators (`tmListDup`, `tmListRev`, `tmZipList`, `tmListSlice`, `tmListScanMap`, `tmListMap`) -/

private lemma doubleBits_append (u v : List Bool) :
    doubleBits (u ++ v) = doubleBits u ++ doubleBits v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]

private lemma listBitEnc_append {α : Type} (ea : α → List Bool) (xs ys : List α) :
    listBitEnc ea (xs ++ ys) = listBitEnc ea xs ++ listBitEnc ea ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listBitEnc, ih, List.append_assoc]

private lemma listBitEnc_length_cons {α : Type} (ea : α → List Bool) (x : α) (xs : List α) :
    (listBitEnc ea (x :: xs)).length = 2 * (ea x).length + 2 + (listBitEnc ea xs).length := by
  simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]

/-- Pop each bit `b` from `src` and push `b` then `false` onto `dst`, producing `doubleBits l.reverse ++ acc`. -/
private def dblPushFwdStep {K : Type} [DecidableEq K] {S : Type} (src dst : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop src (fun v o => (o, v.2.1, o.isSome, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.push dst (fun v => v.1.getD false)
        (.push dst (fun _ => false)
          (.load (fun v => (none, v.2.1, true, v.2.2.2)) .done)))
      (.load (fun v => (none, v.2.1, false, v.2.2.2)) .done))

private lemma dblPushFwdStep_noPush {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : dst ≠ k) :
    (dblPushFwdStep (S := S) src dst).noPush k :=
  ⟨⟨h, h, trivial⟩, trivial⟩

private lemma dblPushFwdStep_noPop {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : src ≠ k) :
    (dblPushFwdStep (S := S) src dst).noPop k :=
  ⟨h, trivial, trivial⟩

private lemma dblPushFwdLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ src dst : K) (hne : src ≠ dst)
    (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (s2 : Option Bool) (extra : S) (stk : K → List Bool)
    (l acc : List Bool) (hsrc : stk src = l) (hdst : stk dst = acc)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) + 2 * l.length ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (dblPushFwdStep src dst)))
      ⟨(none, s2, true, extra), stk⟩ (2 * l.length + 3) 0 B
      ⟨(none, s2, false, extra),
        Function.update (Function.update stk src []) dst (doubleBits l.reverse ++ acc)⟩ := by
  induction l generalizing stk acc with
  | nil =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, false, extra), stk⟩
    have hws0 : storeWorkSpace k₀ k₁ stIn ≤ B := by simpa [stIn] using hB
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, s2, true, extra)]; exact hws0
    have hrun : (dblPushFwdStep src dst).run stIn = stOut := by
      dsimp only [dblPushFwdStep, Action.run, stIn]
      simp only [hsrc, List.head?_nil, List.tail_nil, Option.isSome_none]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = src
      · subst hj; simp [Function.update, hsrc]
      · simp [Function.update, hj]
    have r1 : RunsWithin k₀ k₁ body (.act (dblPushFwdStep src dst)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (dblPushFwdStep src dst) stIn hws0 (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (dblPushFwdStep src dst))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst hjd; simp [Function.update, hdst, doubleBits]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd, hsrc]
      · simp [Function.update, hjd, hjs]
  | cons b bs ih =>
    let stk' := Function.update (Function.update stk src bs) dst (false :: b :: acc)
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk'⟩
    have hrun : (dblPushFwdStep src dst).run stIn = stNext := by
      dsimp only [dblPushFwdStep, Action.run, stIn]
      simp only [hsrc, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j
      by_cases hjd : j = dst
      · subst hjd; simp [stk', Function.update, hne.symm, hdst]
      · by_cases hjs : j = src
        · subst hjs; simp [stk', Function.update, hjd]
        · simp [stk', Function.update, hjd, hjs]
    have hws_next : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn + 2 := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk bs
      have h2 := storeWorkSpace_update_eq k₀ k₁ dst stIn.var (Function.update stk src bs) (false :: b :: acc)
      have hmid_dst : Function.update stk src bs dst = acc := by simp [Function.update, hne.symm, hdst]
      rw [hsrc] at h1; rw [hmid_dst] at h2
      simp only [List.length_cons] at h1 h2
      change storeWorkSpace k₀ k₁ stNext + _ = _ at h2
      change _ = storeWorkSpace k₀ k₁ stIn + _ at h1
      split_ifs at h1 h2 <;> omega
    have hB0 : storeWorkSpace k₀ k₁ stIn + 2 * (bs.length + 1) ≤ B := by simpa [stIn] using hB
    have hB' : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk'⟩ : Store (fun _ => Bool) (Genσ S)) + 2 * bs.length ≤ B := by
      change storeWorkSpace k₀ k₁ stNext + 2 * bs.length ≤ B; omega
    have r1 : RunsWithin k₀ k₁ body (.act (dblPushFwdStep src dst)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (dblPushFwdStep src dst) stIn (by omega) (by rw [hrun]; omega)) hrun
    have rRest := ih stk' (false :: b :: acc) (by simp [stk', hne]) (by simp [stk']) hB'
    refine runsWithin_congr_end
      ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j
    by_cases hjd : j = dst
    · subst hjd
      simp only [Function.update_self, List.reverse_cons, doubleBits_append, doubleBits, List.append_assoc,
        List.cons_append, List.nil_append]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd]
      · simp [stk', Function.update, hjd, hjs]

/-- Drain a stack to empty. -/
private def drainStep {K : Type} [DecidableEq K] {S : Type} (src : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop src (fun v o => (none, v.2.1, o.isSome, v.2.2.2)) .done

private lemma drainStep_noPush {K : Type} [DecidableEq K] {S : Type} (src k : K) :
    (drainStep (S := S) src).noPush k := trivial

private lemma drainStep_noPop {K : Type} [DecidableEq K] {S : Type} (src k : K) (h : src ≠ k) :
    (drainStep (S := S) src).noPop k := ⟨h, trivial⟩

private lemma drainLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ src : K) (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (s2 : Option Bool) (extra : S) (stk : K → List Bool) (l : List Bool) (hsrc : stk src = l)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (drainStep src)))
      ⟨(none, s2, true, extra), stk⟩ (2 * l.length + 3) 0 B
      ⟨(none, s2, false, extra), Function.update stk src []⟩ := by
  induction l generalizing stk with
  | nil =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, false, extra), stk⟩
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, s2, true, extra)]; exact hB
    have hrun : (drainStep src).run stIn = stOut := by
      dsimp only [drainStep, Action.run, stIn]; simp only [hsrc, List.head?_nil, List.tail_nil, Option.isSome_none]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = src
      · subst hj; simp [Function.update, hsrc]
      · simp [Function.update, hj]
    have r1 : RunsWithin k₀ k₁ body (.act (drainStep src)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (drainStep src) stIn hB (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (drainStep src))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hj : j = src
    · subst hj; simp [Function.update, hsrc]
    · simp [Function.update, hj]
  | cons b bs ih =>
    let stk' := Function.update stk src bs
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk'⟩
    have hrun : (drainStep src).run stIn = stNext := by
      dsimp only [drainStep, Action.run, stIn]; simp only [hsrc, List.head?_cons, List.tail_cons, Option.isSome_some]; rfl
    have hws_next : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk bs
      rw [hsrc] at h1; simp only [List.length_cons] at h1
      change storeWorkSpace k₀ k₁ stNext + _ = storeWorkSpace k₀ k₁ stIn + _ at h1
      split_ifs at h1 <;> omega
    have hB0 : storeWorkSpace k₀ k₁ stIn ≤ B := hB
    have r1 : RunsWithin k₀ k₁ body (.act (drainStep src)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (drainStep src) stIn hB0 (by rw [hrun]; omega)) hrun
    have rRest := ih stk' (by simp [stk']) (by change storeWorkSpace k₀ k₁ stNext ≤ B; omega)
    refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hj : j = src
    · subst hj; simp [Function.update]
    · simp [stk', Function.update, hj]

/-- Pop each bit `b` from `src` and push `false, false, false, b` onto `dst`,
producing `(doubleBits (doubleBits l)).reverse ++ acc`. -/
private def quadPushStep {K : Type} [DecidableEq K] {S : Type} (src dst : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop src (fun v o => (o, v.2.1, o.isSome, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.push dst (fun _ => false)
        (.push dst (fun _ => false)
          (.push dst (fun _ => false)
            (.push dst (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, true, v.2.2.2)) .done)))))
      (.load (fun v => (none, v.2.1, false, v.2.2.2)) .done))

private lemma quadPushStep_noPush {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : dst ≠ k) :
    (quadPushStep (S := S) src dst).noPush k :=
  ⟨⟨h, h, h, h, trivial⟩, trivial⟩

private lemma quadPushStep_noPop {K : Type} [DecidableEq K] {S : Type} (src dst k : K) (h : src ≠ k) :
    (quadPushStep (S := S) src dst).noPop k :=
  ⟨h, trivial, trivial⟩

private lemma quadPushLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ src dst : K) (hne : src ≠ dst)
    (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (s2 : Option Bool) (extra : S) (stk : K → List Bool)
    (l acc : List Bool) (hsrc : stk src = l) (hdst : stk dst = acc)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) + 4 * l.length ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (quadPushStep src dst)))
      ⟨(none, s2, true, extra), stk⟩ (2 * l.length + 3) 0 B
      ⟨(none, s2, false, extra),
        Function.update (Function.update stk src []) dst ((doubleBits (doubleBits l)).reverse ++ acc)⟩ := by
  induction l generalizing stk acc with
  | nil =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, false, extra), stk⟩
    have hws0 : storeWorkSpace k₀ k₁ stIn ≤ B := by simpa [stIn] using hB
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by rw [storeWorkSpace_var k₀ k₁ _ (none, s2, true, extra)]; exact hws0
    have hrun : (quadPushStep src dst).run stIn = stOut := by
      dsimp only [quadPushStep, Action.run, stIn]
      simp only [hsrc, List.head?_nil, List.tail_nil, Option.isSome_none]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hj : j = src
      · subst hj; simp [Function.update, hsrc]
      · simp [Function.update, hj]
    have r1 : RunsWithin k₀ k₁ body (.act (quadPushStep src dst)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (quadPushStep src dst) stIn hws0 (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (quadPushStep src dst))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hjd : j = dst
    · subst hjd; simp [Function.update, hdst, doubleBits]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd, hsrc]
      · simp [Function.update, hjd, hjs]
  | cons b bs ih =>
    let stk' := Function.update (Function.update stk src bs) dst (b :: false :: false :: false :: acc)
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, s2, true, extra), stk'⟩
    have hrun : (quadPushStep src dst).run stIn = stNext := by
      dsimp only [quadPushStep, Action.run, stIn]
      simp only [hsrc, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; by_cases hjd : j = dst
      · subst hjd; simp [stk', Function.update, hne.symm, hdst]
      · by_cases hjs : j = src
        · subst hjs; simp [stk', Function.update, hjd]
        · simp [stk', Function.update, hjd, hjs]
    have hws_next : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn + 4 := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk bs
      have h2 := storeWorkSpace_update_eq k₀ k₁ dst stIn.var (Function.update stk src bs) (b :: false :: false :: false :: acc)
      have hmid_dst : Function.update stk src bs dst = acc := by simp [Function.update, hne.symm, hdst]
      rw [hsrc] at h1; rw [hmid_dst] at h2
      simp only [List.length_cons] at h1 h2
      change storeWorkSpace k₀ k₁ stNext + _ = _ at h2
      change _ = storeWorkSpace k₀ k₁ stIn + _ at h1
      split_ifs at h1 h2 <;> omega
    have hB0 : storeWorkSpace k₀ k₁ stIn + 4 * (bs.length + 1) ≤ B := by simpa [stIn] using hB
    have hB' : storeWorkSpace k₀ k₁ (⟨(none, s2, true, extra), stk'⟩ : Store (fun _ => Bool) (Genσ S)) + 4 * bs.length ≤ B := by
      change storeWorkSpace k₀ k₁ stNext + 4 * bs.length ≤ B; omega
    have r1 : RunsWithin k₀ k₁ body (.act (quadPushStep src dst)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (quadPushStep src dst) stIn (by omega) (by rw [hrun]; omega)) hrun
    have rRest := ih stk' (b :: false :: false :: false :: acc) (by simp [stk', hne]) (by simp [stk']) hB'
    refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by simp; omega) (by simp) (by simp)) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hjd : j = dst
    · subst hjd
      simp only [Function.update_self, doubleBits, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · by_cases hjs : j = src
      · subst hjs; simp [Function.update, hjd]
      · simp [stk', Function.update, hjd, hjs]

/-- `tmListDup ea`: duplicates a list `xs ↦ xs ++ xs` in `O(|xs|)` time and space. -/
private inductive DupLK | kIn | k1 | k2 | kOut deriving DecidableEq
private instance : Fintype DupLK where
  elems := {.kIn, .k1, .k2, .kOut}
  complete x := by cases x <;> simp

private def dupLSl : Slot (Option Bool) Bool where
  get x := x
  set _ y := y
  get_set _ _ := rfl
  set_set _ _ _ := rfl

noncomputable def tmListDup {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) (fun xs => xs ++ xs) := by
  let prog : Prog Unit (fun _ : DupLK => Bool) (Option Bool) :=
    .seq (dupMapStackProg DupLK.kIn DupLK.k1 DupLK.k2 _root_.id _root_.id dupLSl)
    (.seq (transferMapStackProg DupLK.k1 DupLK.kOut _root_.id dupLSl)
          (transferMapStackProg DupLK.k2 DupLK.kOut _root_.id dupLSl))
  refine TM2Spec.of_stackProg (K := DupLK) (Γ := fun _ => Bool) (σ := Option Bool) (P := Unit)
    (listBitEnc ea) (listBitEnc ea) (fun xs => xs ++ xs)
    DupLK.kIn DupLK.kOut none (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, dupMapStackProg, transferMapStackProg, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, dupMapStackProg, transferMapStackProg, Prog.noPop, Action.noPop])
    (fun xs => 6 * (listBitEnc ea xs).length + 6) 0 (fun xs => 2 * (listBitEnc ea xs).length)
    (fun xs => ?_)
  set l := listBitEnc ea xs
  let s0 : Store (fun _ : DupLK => Bool) (Option Bool) :=
    ⟨none, fun k => if k = DupLK.kIn then l else []⟩
  have hs0 : initStore DupLK.kIn (none : Option Bool) (l.map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  have hws0 : storeWorkSpace DupLK.kIn DupLK.kOut s0 = 0 := by
    have hfilt : (Finset.univ.filter (fun k : DupLK => k ≠ DupLK.kIn ∧ k ≠ DupLK.kOut)) = {.k1, .k2} := by
      ext k; cases k <;> simp
    unfold storeWorkSpace; rw [hfilt]; simp [s0]
  have r1 := dupMapStackProg_spec (k₀ := DupLK.kIn) (k₁ := DupLK.kOut) (body := fun _ => prog)
    DupLK.kIn DupLK.k1 DupLK.k2 (by decide) (by decide) (by decide) _root_.id _root_.id dupLSl s0
  simp only [s0, ↓reduceIte, List.map_id, hws0, zero_add] at r1
  set s1 : Store (fun _ : DupLK => Bool) (Option Bool) :=
    ⟨dupLSl.set none none, Function.update (Function.update (Function.update s0.stk DupLK.kIn []) DupLK.k1 l.reverse) DupLK.k2 l.reverse⟩
  have hws1 : storeWorkSpace DupLK.kIn DupLK.kOut s1 = 2 * l.length := by
    have hfilt : (Finset.univ.filter (fun k : DupLK => k ≠ DupLK.kIn ∧ k ≠ DupLK.kOut)) = {.k1, .k2} := by
      ext k; cases k <;> simp
    unfold storeWorkSpace; rw [hfilt]; simp [s1]; omega
  have r2 := transferMapStackProg_spec (k₀ := DupLK.kIn) (k₁ := DupLK.kOut) (body := fun _ => prog)
    DupLK.k1 DupLK.kOut (by decide) _root_.id dupLSl s1
  have h2_k1 : s1.stk DupLK.k1 = l.reverse := by simp [s1, Function.update]
  simp only [h2_k1, or_true, ↓reduceIte, add_zero, hws1, List.map_id, List.reverse_reverse,
    List.length_reverse] at r2
  set s2 : Store (fun _ : DupLK => Bool) (Option Bool) :=
    ⟨none, Function.update (Function.update s1.stk DupLK.k1 []) DupLK.kOut l⟩
  have hws2 : storeWorkSpace DupLK.kIn DupLK.kOut s2 = l.length := by
    have hfilt : (Finset.univ.filter (fun k : DupLK => k ≠ DupLK.kIn ∧ k ≠ DupLK.kOut)) = {.k1, .k2} := by
      ext k; cases k <;> simp
    unfold storeWorkSpace; rw [hfilt]; simp [s2, s1]
  have r3 := transferMapStackProg_spec (k₀ := DupLK.kIn) (k₁ := DupLK.kOut) (body := fun _ => prog)
    DupLK.k2 DupLK.kOut (by decide) _root_.id dupLSl s2
  have h3_k2 : s2.stk DupLK.k2 = l.reverse := by simp [s2, s1, Function.update]
  simp only [h3_k2, or_true, ↓reduceIte, add_zero, hws2, List.map_id, List.reverse_reverse,
    List.length_reverse] at r3
  have r1' : RunsWithin DupLK.kIn DupLK.kOut (fun _ => prog)
      (dupMapStackProg DupLK.kIn DupLK.k1 DupLK.k2 _root_.id _root_.id dupLSl) s0 (2 * l.length + 2) 0 (2 * l.length) s1 := by
    refine runsWithin_congr_end r1 ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s0, Function.update]
  have r2' : RunsWithin DupLK.kIn DupLK.kOut (fun _ => prog)
      (transferMapStackProg DupLK.k1 DupLK.kOut _root_.id dupLSl) s1 (2 * l.length + 2) 0 (2 * l.length) s2 := by
    refine runsWithin_congr_end r2 ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [s1, s0, Function.update]
  have r3' := r3.mono le_rfl le_rfl (show l.length ≤ 2 * l.length by omega)
  have rAll := r1'.seq (r2'.seq r3')
  refine runsWithin_congr_end (rAll.mono (by omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
  funext k; cases k <;> simp [s2, s1, Function.update, l, listBitEnc_append]

lemma tmListDup_timeOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListDup ea).timeOf xs ≤ 6 * (listBitEnc ea xs).length + 8 := le_rfl

lemma tmListDup_spaceOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListDup ea).spaceOf xs ≤ 5 * (listBitEnc ea xs).length + 2 := by
  change 2 * (listBitEnc ea xs).length + 0 + 1 + (listBitEnc ea xs).length +
    (listBitEnc ea (xs ++ xs)).length ≤ _
  rw [listBitEnc_append, List.length_append]; omega

/-- `tmListRev ea`: reverses a list `xs ↦ xs.reverse` in `O(|xs|)` time and space. -/
private inductive RevLK | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype RevLK where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

noncomputable def tmListRev {α : Type} (ea : α → List Bool) :
    TM2Spec (listBitEnc ea) (listBitEnc ea) List.reverse := by
  let checkIn : Action (fun _ : RevLK => Bool) (Genσ Unit) :=
    .peek RevLK.kIn (fun v o => (none, none, o.isSome, v.2.2.2)) .done
  let setT : Action (fun _ : RevLK => Bool) (Genσ Unit) :=
    .load (fun v => (none, none, true, v.2.2.2)) .done
  let pushDelim : Action (fun _ : RevLK => Bool) (Genσ Unit) :=
    .push RevLK.kOut (fun _ => false) (.push RevLK.kOut (fun _ => true)
      (.load (fun v => (none, none, true, v.2.2.2)) .done))
  let bodyStep : Prog Unit (fun _ : RevLK => Bool) (Genσ Unit) :=
    .seq (.loop (fun v => v.2.2.1) (.act (popDelimStep RevLK.kIn RevLK.kTmp)))
    (.seq (.act pushDelim)
    (.seq (.loop (fun v => v.2.2.1) (.act (dblPushFwdStep RevLK.kTmp RevLK.kOut)))
          (.act checkIn)))
  let prog : Prog Unit (fun _ : RevLK => Bool) (Genσ Unit) :=
    .seq (.act checkIn) (.loop (fun v => v.2.2.1) bodyStep)
  refine TM2Spec.of_stackProg (K := RevLK) (Γ := fun _ => Bool) (σ := Genσ Unit) (P := Unit)
    (listBitEnc ea) (listBitEnc ea) List.reverse
    RevLK.kIn RevLK.kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, bodyStep, checkIn, pushDelim, popDelimStep, dblPushFwdStep, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, bodyStep, checkIn, pushDelim, popDelimStep, dblPushFwdStep, Prog.noPop, Action.noPop])
    (fun xs => 6 * (listBitEnc ea xs).length + 4) 0 (fun xs => 2 * (listBitEnc ea xs).length)
    (fun xs => ?_)
  have hfilt : (Finset.univ.filter (fun k : RevLK => k ≠ RevLK.kIn ∧ k ≠ RevLK.kOut)) = {.kTmp} := by
    ext k; cases k <;> simp
  have hws_eq : ∀ (v : Genσ Unit) (stk : RevLK → List Bool),
      storeWorkSpace RevLK.kIn RevLK.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ Unit)) = (stk RevLK.kTmp).length := by
    intro v stk; unfold storeWorkSpace; rw [hfilt, Finset.sum_singleton]
  have hloop : ∀ (rem : List α) (out : List Bool) (B : ℕ),
      2 * (listBitEnc ea rem).length ≤ B →
      RunsWithin RevLK.kIn RevLK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) bodyStep)
        ⟨(none, none, (listBitEnc ea rem).head?.isSome, ()),
          fun k => match k with | .kIn => listBitEnc ea rem | .kTmp => [] | .kOut => out⟩
        (6 * (listBitEnc ea rem).length + 1) 0 B
        ⟨(none, none, false, ()),
          fun k => match k with | .kIn => [] | .kTmp => [] | .kOut => listBitEnc ea rem.reverse ++ out⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro out B _
      have hnil : listBitEnc ea [] = [] := rfl
      refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun v : Genσ Unit => v.2.2.1) rfl).mono
        (by simp [hnil]) le_rfl (by rw [hws_eq]; simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [listBitEnc]
    | cons x rest ih =>
      intro out B hB
      have hhead : (listBitEnc ea (x :: rest)).head?.isSome = true := by
        cases h : ea x <;> simp [listBitEnc, doubleBits, h]
      rw [hhead]
      let stk0 : RevLK → List Bool := fun k => match k with | .kIn => listBitEnc ea (x :: rest) | .kTmp => [] | .kOut => out
      let stk1 : RevLK → List Bool := Function.update (Function.update stk0 RevLK.kIn (listBitEnc ea rest)) RevLK.kTmp (ea x).reverse
      let stk2 : RevLK → List Bool := Function.update stk1 RevLK.kOut (true :: false :: out)
      let stk3 : RevLK → List Bool := fun k => match k with
        | .kIn => listBitEnc ea rest | .kTmp => [] | .kOut => doubleBits (ea x) ++ [true, false] ++ out
      have hlen_x : 3 * (ea x).length ≤ B := by
        have := listBitEnc_length_cons ea x rest; omega
      have r1 := popDelimLoop_spec RevLK.kIn RevLK.kOut RevLK.kIn RevLK.kTmp (by decide) (fun _ => prog) ()
        stk0 (ea x) (listBitEnc ea rest) [] rfl rfl B (by rw [hws_eq]; simp [stk0]; omega)
      simp only [List.append_nil] at r1
      have r2 : RunsWithin RevLK.kIn RevLK.kOut (fun _ => prog) (.act pushDelim)
          ⟨(none, none, false, ()), stk1⟩ 1 0 B ⟨(none, none, true, ()), stk2⟩ := by
        have hrun : pushDelim.run ⟨(none, none, false, ()), stk1⟩ = ⟨(none, none, true, ()), stk2⟩ := by
          dsimp only [pushDelim, Action.run]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stk2, stk1, stk0, Function.update]
        exact runsWithin_congr_end (RunsWithin.act_le pushDelim _ (by rw [hws_eq]; simp [stk1]; omega)
          (by rw [hrun, hws_eq]; simp [stk2, stk1]; omega)) hrun
      have r3 := dblPushFwdLoop_spec RevLK.kIn RevLK.kOut RevLK.kTmp RevLK.kOut (by decide) (fun _ => prog) none ()
        stk2 (ea x).reverse (true :: false :: out) (by simp [stk2, stk1]) (by simp [stk2]) B
        (by rw [hws_eq]; simp [stk2, stk1]; omega)
      have hstk3_eq : Function.update (Function.update stk2 RevLK.kTmp []) RevLK.kOut
          (doubleBits (ea x).reverse.reverse ++ true :: false :: out) = stk3 := by
        funext k; cases k <;> simp [stk3, stk2, stk1, stk0, Function.update, List.append_assoc]
      have r3' : RunsWithin RevLK.kIn RevLK.kOut (fun _ => prog)
          (.loop (fun v => v.2.2.1) (.act (dblPushFwdStep RevLK.kTmp RevLK.kOut)))
          ⟨(none, none, true, ()), stk2⟩ (2 * (ea x).length + 3) 0 B ⟨(none, none, false, ()), stk3⟩ := by
        refine runsWithin_congr_end (r3.mono (by simp) le_rfl le_rfl) ?_
        exact (Store.mk.injEq ..).mpr ⟨rfl, hstk3_eq⟩
      have r4 : RunsWithin RevLK.kIn RevLK.kOut (fun _ => prog) (.act checkIn)
          ⟨(none, none, false, ()), stk3⟩ 1 0 B ⟨(none, none, (listBitEnc ea rest).head?.isSome, ()), stk3⟩ := by
        have hrun : checkIn.run ⟨(none, none, false, ()), stk3⟩ =
            ⟨(none, none, (listBitEnc ea rest).head?.isSome, ()), stk3⟩ := rfl
        exact runsWithin_congr_end (RunsWithin.act_le checkIn _ (by rw [hws_eq]; simp [stk3])
          (by rw [hrun, hws_eq]; simp [stk3])) hrun
      have rRest := ih (doubleBits (ea x) ++ [true, false] ++ out) B (by
        have := listBitEnc_length_cons ea x rest; omega)
      have rStep := r1.seq (r2.seq (r3'.seq r4))
      refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl rStep rRest).mono
        (by have := listBitEnc_length_cons ea x rest; omega) (by simp) (by simp)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [listBitEnc_append, listBitEnc, List.append_assoc]
  let s0 : Store (fun _ : RevLK => Bool) (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => if k = RevLK.kIn then listBitEnc ea xs else []⟩
  have hs0 : initStore RevLK.kIn ((none, none, false, ()) : Genσ Unit)
      ((listBitEnc ea xs).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  have rChk : RunsWithin RevLK.kIn RevLK.kOut (fun _ => prog) (.act checkIn) s0 1 0 (2 * (listBitEnc ea xs).length)
      ⟨(none, none, (listBitEnc ea xs).head?.isSome, ()),
        fun k => match k with | .kIn => listBitEnc ea xs | .kTmp => [] | .kOut => []⟩ := by
    have hrun : checkIn.run s0 = ⟨(none, none, (listBitEnc ea xs).head?.isSome, ()),
        fun k => match k with | .kIn => listBitEnc ea xs | .kTmp => [] | .kOut => []⟩ := by
      dsimp only [checkIn, Action.run, s0]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp
    exact runsWithin_congr_end (RunsWithin.act_le checkIn s0 (by rw [hws_eq]; simp)
      (by rw [hrun, hws_eq]; simp)) hrun
  have rLoop := hloop xs [] (2 * (listBitEnc ea xs).length) le_rfl
  refine runsWithin_congr_end ((rChk.seq rLoop).mono (by omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
  funext k; cases k <;> simp

lemma tmListRev_timeOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListRev ea).timeOf xs ≤ 6 * (listBitEnc ea xs).length + 6 := le_rfl

lemma tmListRev_spaceOf_le {α : Type} (ea : α → List Bool) (xs : List α) :
    (tmListRev ea).spaceOf xs ≤ 4 * (listBitEnc ea xs).length + 2 := by
  have hrev_len : (listBitEnc ea xs.reverse).length = (listBitEnc ea xs).length := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.reverse_cons, listBitEnc_append, List.length_append, 
        listBitEnc, List.length_nil]
      omega
  change 2 * (listBitEnc ea xs).length + 0 + 1 + (listBitEnc ea xs).length + (listBitEnc ea xs.reverse).length ≤ _
  omega

/-- `tmZipList ea eb`: zips two lists `(xs, ys) ↦ xs.zip ys` in `O(|xs| + |ys|)` time and space. -/
private inductive ZipLK | kIn | kX | kTmp | kBuf | kAcc | kOut deriving DecidableEq
private instance : Fintype ZipLK where
  elems := {.kIn, .kX, .kTmp, .kBuf, .kAcc, .kOut}
  complete x := by cases x <;> simp

noncomputable def tmZipList {α β : Type} (ea : α → List Bool) (eb : β → List Bool) :
    TM2Spec (pairBitEnc (listBitEnc ea) (listBitEnc eb)) (listBitEnc (pairBitEnc ea eb))
      (fun p => p.1.zip p.2) := by
  let setT : Action (fun _ : ZipLK => Bool) (Genσ Unit) :=
    .load (fun v => (none, none, true, v.2.2.2)) .done
  let checkBoth : Action (fun _ : ZipLK => Bool) (Genσ Unit) :=
    .peek ZipLK.kX (fun v o => (o, none, o.isSome, v.2.2.2))
      (.branch (fun v => v.2.2.1)
        (.peek ZipLK.kIn (fun v o => (none, none, o.isSome, v.2.2.2)) .done)
        (.load (fun v => (none, none, false, v.2.2.2)) .done))
  let pushSep : Action (fun _ : ZipLK => Bool) (Genσ Unit) :=
    .push ZipLK.kAcc (fun _ => false)
      (.push ZipLK.kAcc (fun _ => true)
        (.push ZipLK.kAcc (fun _ => false)
          (.push ZipLK.kAcc (fun _ => false)
            (.load (fun v => (none, none, true, v.2.2.2)) .done))))
  let pushEnd : Action (fun _ : ZipLK => Bool) (Genσ Unit) :=
    .push ZipLK.kAcc (fun _ => true)
      (.push ZipLK.kAcc (fun _ => false)
        (.load (fun v => (none, none, false, v.2.2.2)) .done))
  let bodyStep : Prog Unit (fun _ : ZipLK => Bool) (Genσ Unit) :=
    .seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ZipLK.kX ZipLK.kTmp)))
    (.seq (transferMapStackProg ZipLK.kTmp ZipLK.kBuf _root_.id genSl)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (quadPushStep ZipLK.kBuf ZipLK.kAcc)))
    (.seq (.act pushSep)
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ZipLK.kIn ZipLK.kTmp)))
    (.seq (transferMapStackProg ZipLK.kTmp ZipLK.kBuf _root_.id genSl)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (dblPushStep ZipLK.kBuf ZipLK.kAcc)))
    (.seq (.act pushEnd)
          (.act checkBoth))))))))))
  let prog : Prog Unit (fun _ : ZipLK => Bool) (Genσ Unit) :=
    .seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ZipLK.kIn ZipLK.kTmp)))
    (.seq (transferMapStackProg ZipLK.kTmp ZipLK.kX _root_.id genSl)
    (.seq (.act checkBoth)
    (.seq (.loop (fun v => v.2.2.1) bodyStep)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep ZipLK.kX)))
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep ZipLK.kIn)))
          (transferMapStackProg ZipLK.kAcc ZipLK.kOut _root_.id genSl)))))))))
  refine TM2Spec.of_stackProg (K := ZipLK) (Γ := fun _ => Bool) (σ := Genσ Unit) (P := Unit)
    (pairBitEnc (listBitEnc ea) (listBitEnc eb)) (listBitEnc (pairBitEnc ea eb)) (fun p => p.1.zip p.2)
    ZipLK.kIn ZipLK.kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, bodyStep, setT, checkBoth, pushSep, pushEnd, popDelimStep,
      quadPushStep, dblPushStep, drainStep, transferMapStackProg, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, bodyStep, setT, checkBoth, pushSep, pushEnd, popDelimStep,
      quadPushStep, dblPushStep, drainStep, transferMapStackProg, Prog.noPop, Action.noPop])
    (fun p => 40 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length) + 40) 0
    (fun p => 8 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length) + 8)
    (fun p => ?_)
  rcases p with ⟨xs, ys⟩
  have hfilt : (Finset.univ.filter (fun k : ZipLK => k ≠ ZipLK.kIn ∧ k ≠ ZipLK.kOut)) =
      {.kX, .kTmp, .kBuf, .kAcc} := by
    ext k; cases k <;> simp
  have hws_eq : ∀ (v : Genσ Unit) (stk : ZipLK → List Bool),
      storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ Unit)) =
        (stk ZipLK.kX).length + (stk ZipLK.kTmp).length + (stk ZipLK.kBuf).length + (stk ZipLK.kAcc).length := by
    intro v stk; unfold storeWorkSpace; rw [hfilt]
    simp [Finset.sum_insert, Finset.sum_singleton]; omega
  set B : ℕ := 8 * ((listBitEnc ea xs).length + (listBitEnc eb ys).length) + 8
  have hzip_len : ∀ (u : List α) (v : List β),
      (listBitEnc (pairBitEnc ea eb) (u.zip v)).length ≤ 4 * (listBitEnc ea u).length + 2 * (listBitEnc eb v).length := by
    intro u
    induction u with
    | nil => intro v; simp [listBitEnc]
    | cons x us ih =>
      intro v; cases v with
      | nil => simp [listBitEnc]
      | cons y vs =>
        have h1 := ih vs
        simp only [List.zip_cons_cons, listBitEnc_length_cons, pairBitEnc_length]
        omega
  have hloop : ∀ (u : List α) (v : List β) (acc : List Bool),
      acc.length + 5 * (listBitEnc ea u).length + 3 * (listBitEnc eb v).length + 6 ≤ B →
      ∃ remX remY : List Bool, remX.length ≤ (listBitEnc ea u).length ∧ remY.length ≤ (listBitEnc eb v).length ∧
      RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.loop (fun s => s.2.2.1) bodyStep)
        ⟨(none, none, ((listBitEnc ea u).head?.isSome && (listBitEnc eb v).head?.isSome), ()),
          fun k => match k with | .kIn => listBitEnc eb v | .kX => listBitEnc ea u | .kAcc => acc | _ => []⟩
        (20 * ((listBitEnc ea u).length + (listBitEnc eb v).length) + 1) 0 B
        ⟨(none, none, false, ()),
          (fun k => match k with
            | .kIn => remY | .kX => remX
            | .kAcc => (listBitEnc (pairBitEnc ea eb) (u.zip v)).reverse ++ acc | _ => [])⟩ := by
    intro u
    induction u with
    | nil =>
      intro v acc hB
      refine ⟨[], listBitEnc eb v, le_rfl, le_rfl, ?_⟩
      refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun s : Genσ Unit => s.2.2.1) (by simp [listBitEnc])).mono
        (by omega) le_rfl (by rw [hws_eq]; simp [listBitEnc]; omega)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [listBitEnc]
    | cons x us ih =>
      intro v acc hB
      cases v with
      | nil =>
        refine ⟨listBitEnc ea (x :: us), [], le_rfl, le_rfl, ?_⟩
        refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun s : Genσ Unit => s.2.2.1) (by simp [listBitEnc])).mono
          (by omega) le_rfl (by rw [hws_eq]; simp only [List.length_nil, add_zero]; omega)) ?_
        refine (Store.mk.injEq ..).mpr ⟨by simp [listBitEnc], ?_⟩
        funext k; cases k <;> simp [listBitEnc]
      | cons y vs =>
        have hhx : (listBitEnc ea (x :: us)).head?.isSome = true := by
          cases h : ea x <;> simp [listBitEnc, doubleBits, h]
        have hhy : (listBitEnc eb (y :: vs)).head?.isSome = true := by
          cases h : eb y <;> simp [listBitEnc, doubleBits, h]
        rw [hhx, hhy, Bool.and_self]
        have hlu := listBitEnc_length_cons ea x us
        have hlv := listBitEnc_length_cons eb y vs
        let stk0 : ZipLK → List Bool := fun k => match k with
          | .kIn => listBitEnc eb (y :: vs) | .kX => listBitEnc ea (x :: us) | .kAcc => acc | _ => []
        let stk1 : ZipLK → List Bool := Function.update (Function.update stk0 ZipLK.kX (listBitEnc ea us)) ZipLK.kTmp (ea x).reverse
        let stk2 : ZipLK → List Bool := Function.update (Function.update stk1 ZipLK.kTmp []) ZipLK.kBuf (ea x)
        let stk3 : ZipLK → List Bool := Function.update (Function.update stk2 ZipLK.kBuf []) ZipLK.kAcc
          ((doubleBits (doubleBits (ea x))).reverse ++ acc)
        let acc1 : List Bool := false :: false :: true :: false :: ((doubleBits (doubleBits (ea x))).reverse ++ acc)
        let stk4 : ZipLK → List Bool := Function.update stk3 ZipLK.kAcc acc1
        let stk5 : ZipLK → List Bool := Function.update (Function.update stk4 ZipLK.kIn (listBitEnc eb vs)) ZipLK.kTmp (eb y).reverse
        let stk6 : ZipLK → List Bool := Function.update (Function.update stk5 ZipLK.kTmp []) ZipLK.kBuf (eb y)
        let stk7 : ZipLK → List Bool := Function.update (Function.update stk6 ZipLK.kBuf []) ZipLK.kAcc
          ((doubleBits (eb y)).reverse ++ acc1)
        let accNext : List Bool := false :: true :: ((doubleBits (eb y)).reverse ++ acc1)
        let stk8 : ZipLK → List Bool := fun k => match k with
          | .kIn => listBitEnc eb vs | .kX => listBitEnc ea us | .kAcc => accNext | _ => []
        have r1 := popDelimLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kX ZipLK.kTmp (by decide) (fun _ => prog) ()
          stk0 (ea x) (listBitEnc ea us) [] (by simp [stk0, listBitEnc, List.append_assoc]) rfl B
          (by rw [hws_eq]; simp [stk0]; omega)
        simp only [List.append_nil] at r1
        have r2 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog)
            (transferMapStackProg ZipLK.kTmp ZipLK.kBuf _root_.id genSl)
            ⟨(none, none, false, ()), stk1⟩ (2 * (ea x).length + 2) 0 B ⟨(none, none, false, ()), stk2⟩ := by
          have hr := transferMapStackProg_spec (k₀ := ZipLK.kIn) (k₁ := ZipLK.kOut) (body := fun _ => prog)
            ZipLK.kTmp ZipLK.kBuf (by decide) _root_.id genSl (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit))
          have hws1 : storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
            rw [hws_eq]; simp [stk1, stk0]; omega
          refine runsWithin_congr_end (hr.mono (by simp [stk1]) le_rfl (by simp [hws1])) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stk2, stk1, stk0, Function.update]
        have r2b : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act setT)
            ⟨(none, none, false, ()), stk2⟩ 1 0 B ⟨(none, none, true, ()), stk2⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_eq]; simp [stk2, stk1, stk0]; omega)
            (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [stk2, stk1, stk0]; omega)
        have r3 := quadPushLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kBuf ZipLK.kAcc (by decide) (fun _ => prog) none ()
          stk2 (ea x) acc (by simp [stk2]) (by simp [stk2, stk1, stk0]) B
          (by rw [hws_eq]; simp [stk2, stk1, stk0]; omega)
        have r4 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act pushSep)
            ⟨(none, none, false, ()), stk3⟩ 1 0 B ⟨(none, none, true, ()), stk4⟩ := by
          have hrun : pushSep.run ⟨(none, none, false, ()), stk3⟩ = ⟨(none, none, true, ()), stk4⟩ := by
            dsimp only [pushSep, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [stk4, stk3, stk2, stk1, stk0, acc1, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le pushSep _
            (by rw [hws_eq]; simp [stk3, stk2, stk1, stk0, doubleBits_length]; omega)
            (by rw [hrun, hws_eq]; simp [stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega)) hrun
        have r5 := popDelimLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kIn ZipLK.kTmp (by decide) (fun _ => prog) ()
          stk4 (eb y) (listBitEnc eb vs) [] (by simp [stk4, stk3, stk2, stk1, stk0, listBitEnc, List.append_assoc])
          (by simp [stk4, stk3, stk2, stk1, stk0]) B
          (by rw [hws_eq]; simp [stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega)
        simp only [List.append_nil] at r5
        have r6 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog)
            (transferMapStackProg ZipLK.kTmp ZipLK.kBuf _root_.id genSl)
            ⟨(none, none, false, ()), stk5⟩ (2 * (eb y).length + 2) 0 B ⟨(none, none, false, ()), stk6⟩ := by
          have hr := transferMapStackProg_spec (k₀ := ZipLK.kIn) (k₁ := ZipLK.kOut) (body := fun _ => prog)
            ZipLK.kTmp ZipLK.kBuf (by decide) _root_.id genSl (⟨(none, none, false, ()), stk5⟩ : Store (fun _ => Bool) (Genσ Unit))
          have hws5 : storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨(none, none, false, ()), stk5⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
            rw [hws_eq]; simp [stk5, stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega
          refine runsWithin_congr_end (hr.mono (by simp [stk5]) le_rfl (by simp [hws5])) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stk6, stk5, stk4, stk3, stk2, stk1, stk0, Function.update]
        have r6b : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act setT)
            ⟨(none, none, false, ()), stk6⟩ 1 0 B ⟨(none, none, true, ()), stk6⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_eq]; simp [stk6, stk5, stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega)
            (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [stk6, stk5, stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega)
        have r7 := dblPushLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kBuf ZipLK.kAcc (by decide) (fun _ => prog) none ()
          stk6 (eb y) acc1 (by simp [stk6]) (by simp [stk6, stk5, stk4]) B
          (by rw [hws_eq]; simp [stk6, stk5, stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega)
        have r8 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act pushEnd)
            ⟨(none, none, false, ()), stk7⟩ 1 0 B ⟨(none, none, false, ()), stk8⟩ := by
          have hrun : pushEnd.run ⟨(none, none, false, ()), stk7⟩ = ⟨(none, none, false, ()), stk8⟩ := by
            dsimp only [pushEnd, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [stk8, stk7, stk6, stk5, stk4, stk3, stk2, stk1, stk0, accNext, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le pushEnd _
            (by rw [hws_eq]; simp [stk7, stk6, stk5, stk4, stk3, stk2, stk1, stk0, acc1, doubleBits_length]; omega)
            (by rw [hrun, hws_eq]; simp [stk8, accNext, acc1, doubleBits_length]; omega)) hrun
        have r9 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act checkBoth)
            ⟨(none, none, false, ()), stk8⟩ 1 0 B
            ⟨(none, none, ((listBitEnc ea us).head?.isSome && (listBitEnc eb vs).head?.isSome), ()), stk8⟩ := by
          have hrun : checkBoth.run ⟨(none, none, false, ()), stk8⟩ =
              ⟨(none, none, ((listBitEnc ea us).head?.isSome && (listBitEnc eb vs).head?.isSome), ()), stk8⟩ := by
            dsimp only [checkBoth, Action.run, stk8]
            cases h1 : (listBitEnc ea us).head? <;> simp
          exact runsWithin_congr_end (RunsWithin.act_le checkBoth _
            (by rw [hws_eq]; simp [stk8, accNext, acc1, doubleBits_length]; omega)
            (by rw [hrun, hws_eq]; simp [stk8, accNext, acc1, doubleBits_length]; omega)) hrun
        have haccNext_len : accNext.length = acc.length + 4 * (ea x).length + 2 * (eb y).length + 6 := by
          simp [accNext, acc1, doubleBits_length]; omega
        obtain ⟨remX, remY, hrX, hrY, rRest⟩ := ih vs accNext (by omega)
        refine ⟨remX, remY, by omega, by omega, ?_⟩
        have rStep := r1.seq (r2.seq (r2b.seq (r3.seq (r4.seq (r5.seq (r6.seq (r6b.seq (r7.seq (r8.seq r9)))))))))
        refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun s => s.2.2.1) rfl rStep rRest).mono
          (by omega) (by simp) (by simp)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [listBitEnc, pairBitEnc, doubleBits_append, accNext, acc1, doubleBits,
          List.reverse_append, List.reverse_cons, List.append_assoc]
  let s0 : Store (fun _ : ZipLK => Bool) (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => if k = ZipLK.kIn then pairBitEnc (listBitEnc ea) (listBitEnc eb) (xs, ys) else []⟩
  have hs0 : initStore ZipLK.kIn ((none, none, false, ()) : Genσ Unit)
      ((pairBitEnc (listBitEnc ea) (listBitEnc eb) (xs, ys)).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  have r0 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act setT) s0 1 0 B ⟨(none, none, true, ()), s0.stk⟩ :=
    RunsWithin.act_le setT s0 (by rw [hws_eq]; simp) (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [s0])
  have r1 := popDelimLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kIn ZipLK.kTmp (by decide) (fun _ => prog) ()
    s0.stk (listBitEnc ea xs) (listBitEnc eb ys) [] (by simp [s0, pairBitEnc, List.append_assoc]) rfl B (by rw [hws_eq]; simp [s0]; omega)
  simp only [List.append_nil] at r1
  let stk1 := Function.update (Function.update s0.stk ZipLK.kIn (listBitEnc eb ys)) ZipLK.kTmp (listBitEnc ea xs).reverse
  let stk2 : ZipLK → List Bool := fun k => match k with | .kIn => listBitEnc eb ys | .kX => listBitEnc ea xs | _ => []
  have r2 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog)
      (transferMapStackProg ZipLK.kTmp ZipLK.kX _root_.id genSl)
      ⟨(none, none, false, ()), stk1⟩ (2 * (listBitEnc ea xs).length + 2) 0 B ⟨(none, none, false, ()), stk2⟩ := by
    have hr := transferMapStackProg_spec (k₀ := ZipLK.kIn) (k₁ := ZipLK.kOut) (body := fun _ => prog)
      ZipLK.kTmp ZipLK.kX (by decide) _root_.id genSl (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit))
    have hws1 : storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
      rw [hws_eq]; simp [stk1, s0]; omega
    refine runsWithin_congr_end (hr.mono (by simp [stk1]) le_rfl (by simp [hws1])) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk2, stk1, s0, Function.update]
  have r3 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act checkBoth)
      ⟨(none, none, false, ()), stk2⟩ 1 0 B
      ⟨(none, none, ((listBitEnc ea xs).head?.isSome && (listBitEnc eb ys).head?.isSome), ()), stk2⟩ := by
    have hrun : checkBoth.run ⟨(none, none, false, ()), stk2⟩ =
        ⟨(none, none, ((listBitEnc ea xs).head?.isSome && (listBitEnc eb ys).head?.isSome), ()), stk2⟩ := by
      dsimp only [checkBoth, Action.run, stk2]
      cases h1 : (listBitEnc ea xs).head? <;> simp
    exact runsWithin_congr_end (RunsWithin.act_le checkBoth _ (by rw [hws_eq]; simp [stk2]; omega)
      (by rw [hrun, hws_eq]; simp [stk2]; omega)) hrun
  obtain ⟨remX, remY, hrX, hrY, rLoop⟩ := hloop xs ys [] (by simp [B]; omega)
  let stk3 : ZipLK → List Bool := fun k => match k with
    | .kIn => remY | .kX => remX | .kAcc => (listBitEnc (pairBitEnc ea eb) (xs.zip ys)).reverse | _ => []
  have hzip_bd := hzip_len xs ys
  have hws3 : storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨(none, none, false, ()), stk3⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk3]; omega
  have r4a : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk3⟩ 1 0 B ⟨(none, none, true, ()), stk3⟩ :=
    RunsWithin.act_le setT _ hws3 hws3
  have r4b := drainLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kX (fun _ => prog) none () stk3 remX rfl B hws3
  let stk4 := Function.update stk3 ZipLK.kX []
  have hws4 : storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨(none, none, false, ()), stk4⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk4, stk3]; omega
  have r5a : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk4⟩ 1 0 B ⟨(none, none, true, ()), stk4⟩ :=
    RunsWithin.act_le setT _ hws4 hws4
  have r5b := drainLoop_spec ZipLK.kIn ZipLK.kOut ZipLK.kIn (fun _ => prog) none () stk4 remY
    (by simp [stk4, stk3]) B hws4
  let stk5 := Function.update stk4 ZipLK.kIn []
  have hws5 : storeWorkSpace ZipLK.kIn ZipLK.kOut (⟨(none, none, false, ()), stk5⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk5, stk4, stk3]; omega
  have r6 : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog)
      (transferMapStackProg ZipLK.kAcc ZipLK.kOut _root_.id genSl)
      ⟨(none, none, false, ()), stk5⟩ (2 * (listBitEnc (pairBitEnc ea eb) (xs.zip ys)).length + 2) 0 B
      ⟨(none, none, false, ()), fun k => if k = ZipLK.kOut then listBitEnc (pairBitEnc ea eb) (xs.zip ys) else []⟩ := by
    have hr := transferMapStackProg_spec (k₀ := ZipLK.kIn) (k₁ := ZipLK.kOut) (body := fun _ => prog)
      ZipLK.kAcc ZipLK.kOut (by decide) _root_.id genSl (⟨(none, none, false, ()), stk5⟩ : Store (fun _ => Bool) (Genσ Unit))
    refine runsWithin_congr_end (hr.mono (by simp [stk5, stk4, stk3]) le_rfl (by simp [hws5])) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk5, stk4, stk3, Function.update]
  have rLoop' : RunsWithin ZipLK.kIn ZipLK.kOut (fun _ => prog) (.loop (fun s => s.2.2.1) bodyStep)
      ⟨(none, none, ((listBitEnc ea xs).head?.isSome && (listBitEnc eb ys).head?.isSome), ()), stk2⟩
      (20 * ((listBitEnc ea xs).length + (listBitEnc eb ys).length) + 1) 0 B
      ⟨(none, none, false, ()), stk3⟩ := by
    have hstk2_eq : (fun k : ZipLK => match k with
        | .kIn => listBitEnc eb ys | .kX => listBitEnc ea xs | .kAcc => ([] : List Bool) | _ => []) = stk2 := by
      funext k; cases k <;> rfl
    rw [hstk2_eq] at rLoop
    refine runsWithin_congr_end rLoop ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk3]
  have rAll := r0.seq (r1.seq (r2.seq (r3.seq (rLoop'.seq (r4a.seq (r4b.seq (r5a.seq (r5b.seq r6))))))))
  refine runsWithin_congr_end (rAll.mono (by dsimp only; omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
  funext k; cases k <;> simp

lemma tmZipList_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : List α × List β) :
    (tmZipList ea eb).timeOf p ≤ 40 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length) + 42 := le_rfl

lemma tmZipList_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (p : List α × List β) :
    (tmZipList ea eb).spaceOf p ≤ 15 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length) + 12 := by
  have hzip_len : ∀ (u : List α) (v : List β),
      (listBitEnc (pairBitEnc ea eb) (u.zip v)).length ≤ 4 * (listBitEnc ea u).length + 2 * (listBitEnc eb v).length := by
    intro u; induction u with
    | nil => intro v; simp [listBitEnc]
    | cons x us ih =>
      intro v; cases v with
      | nil => simp [listBitEnc]
      | cons y vs => have := ih vs; simp only [List.zip_cons_cons, listBitEnc_length_cons, pairBitEnc_length]; omega
  change 8 * ((listBitEnc ea p.1).length + (listBitEnc eb p.2).length) + 8 + 0 + 1 +
    (pairBitEnc (listBitEnc ea) (listBitEnc eb) p).length + (listBitEnc (pairBitEnc ea eb) (p.1.zip p.2)).length ≤ _
  have := hzip_len p.1 p.2
  rw [pairBitEnc_length]; omega

/-- `tmListSlice ea`: computes `(start, (len, xs)) ↦ (xs.drop start).take len` in
`O(start + len + |start| + |len| + |xs|)` time and space. -/
private inductive SlcLK | kIn | kS | kL | kTmp | kBuf | kAcc | kOut deriving DecidableEq
private instance : Fintype SlcLK where
  elems := {.kIn, .kS, .kL, .kTmp, .kBuf, .kAcc, .kOut}
  complete x := by cases x <;> simp

noncomputable def tmListSlice {α : Type} (ea : α → List Bool) :
    TM2Spec (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))) (listBitEnc ea)
      (fun p => (p.2.2.drop p.1).take p.2.1) := by
  let setT : Action (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .load (fun v => (none, none, true, v.2.2.2)) .done
  let chkPair (kCnt : SlcLK) : Action (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .peek kCnt (fun v o => (o, none, o.isSome, v.2.2.2))
      (.branch (fun v => v.2.2.1)
        (.peek SlcLK.kIn (fun v o => (none, none, o.isSome, v.2.2.2)) .done)
        (.load (fun v => (none, none, false, v.2.2.2)) .done))
  let popOne (kCnt : SlcLK) : Action (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .pop kCnt (fun v _ => (none, none, true, v.2.2.2)) .done
  let pushEnd : Action (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .push SlcLK.kAcc (fun _ => true)
      (.push SlcLK.kAcc (fun _ => false)
        (.load (fun v => (none, none, false, v.2.2.2)) .done))
  let dropStep : Prog Unit (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .seq (.act (popOne SlcLK.kS))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep SlcLK.kIn SlcLK.kTmp)))
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kTmp)))
          (.act (chkPair SlcLK.kS)))))
  let takeStep : Prog Unit (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .seq (.act (popOne SlcLK.kL))
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep SlcLK.kIn SlcLK.kTmp)))
    (.seq (transferMapStackProg SlcLK.kTmp SlcLK.kBuf _root_.id genSl)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (dblPushStep SlcLK.kBuf SlcLK.kAcc)))
    (.seq (.act pushEnd)
          (.act (chkPair SlcLK.kL)))))))
  let prog : Prog Unit (fun _ : SlcLK => Bool) (Genσ Unit) :=
    .seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep SlcLK.kIn SlcLK.kTmp)))
    (.seq (b2uProg SlcLK.kTmp SlcLK.kS SlcLK.kBuf)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep SlcLK.kIn SlcLK.kTmp)))
    (.seq (b2uProg SlcLK.kTmp SlcLK.kL SlcLK.kBuf)
    (.seq (.act (chkPair SlcLK.kS))
    (.seq (.loop (fun v => v.2.2.1) dropStep)
    (.seq (.act (chkPair SlcLK.kL))
    (.seq (.loop (fun v => v.2.2.1) takeStep)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kS)))
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kL)))
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kIn)))
          (transferMapStackProg SlcLK.kAcc SlcLK.kOut _root_.id genSl))))))))))))))))
  refine TM2Spec.of_stackProg (K := SlcLK) (Γ := fun _ => Bool) (σ := Genσ Unit) (P := Unit)
    (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea))) (listBitEnc ea) (fun p => (p.2.2.drop p.1).take p.2.1)
    SlcLK.kIn SlcLK.kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, dropStep, takeStep, setT, chkPair, popOne, pushEnd, popDelimStep,
      b2uProg, b2uDoubleStep, dblPushStep, drainStep, transferMapStackProg, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, dropStep, takeStep, setT, chkPair, popOne, pushEnd, popDelimStep,
      b2uProg, b2uDoubleStep, dblPushStep, drainStep, transferMapStackProg, Prog.noPop, Action.noPop])
    (fun p => 40 * (p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length) + 80) 0
    (fun p => 4 * (p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length) + 8)
    (fun p => ?_)
  rcases p with ⟨st, len, xs⟩
  have hfilt : (Finset.univ.filter (fun k : SlcLK => k ≠ SlcLK.kIn ∧ k ≠ SlcLK.kOut)) =
      {.kS, .kL, .kTmp, .kBuf, .kAcc} := by
    ext k; cases k <;> simp
  have hws_eq : ∀ (v : Genσ Unit) (stk : SlcLK → List Bool),
      storeWorkSpace SlcLK.kIn SlcLK.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ Unit)) =
        (stk SlcLK.kS).length + (stk SlcLK.kL).length + (stk SlcLK.kTmp).length +
          (stk SlcLK.kBuf).length + (stk SlcLK.kAcc).length := by
    intro v stk; unfold storeWorkSpace; rw [hfilt]
    simp [Finset.sum_insert, Finset.sum_singleton]; omega
  set B : ℕ := 4 * (st + len + (natEnc st).length + (natEnc len).length + (listBitEnc ea xs).length) + 8
  have hdrop_len : ∀ (m : ℕ) (ys : List α), (listBitEnc ea (ys.drop m)).length ≤ (listBitEnc ea ys).length := by
    intro m; induction m with
    | zero => intro ys; simp
    | succ m ih =>
      intro ys; cases ys with
      | nil => simp
      | cons y rest => simp only [List.drop_succ_cons]; have := ih rest; have := listBitEnc_length_cons ea y rest; omega
  have htake_len : ∀ (m : ℕ) (ys : List α), (listBitEnc ea (ys.take m)).length ≤ (listBitEnc ea ys).length := by
    intro m; induction m with
    | zero => intro ys; simp [listBitEnc]
    | succ m ih =>
      intro ys; cases ys with
      | nil => simp
      | cons y rest => simp only [List.take_succ_cons, listBitEnc_length_cons]; have := ih rest; omega
  have hdropLoop : ∀ (m : ℕ) (ys : List α) (lL : List Bool),
      m + lL.length + (listBitEnc ea ys).length + 4 ≤ B →
      ∃ remS : ℕ, remS ≤ m ∧
      RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) dropStep)
        ⟨(none, none, ((List.replicate m false).head?.isSome && (listBitEnc ea ys).head?.isSome), ()),
          fun k => match k with | .kIn => listBitEnc ea ys | .kS => List.replicate m false | .kL => lL | _ => []⟩
        (10 * (m + (listBitEnc ea ys).length) + 1) 0 B
        ⟨(none, none, false, ()),
          fun k => match k with | .kIn => listBitEnc ea (ys.drop m) | .kS => List.replicate remS false | .kL => lL | _ => []⟩ := by
    intro m
    induction m with
    | zero =>
      intro ys lL hB
      refine ⟨0, le_rfl, ?_⟩
      refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun v : Genσ Unit => v.2.2.1) rfl).mono
        (by omega) le_rfl (by rw [hws_eq]; simp; omega)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
    | succ m ih =>
      intro ys lL hB
      cases ys with
      | nil =>
        refine ⟨m + 1, le_rfl, ?_⟩
        refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun v : Genσ Unit => v.2.2.1) (by simp [listBitEnc])).mono
          (by omega) le_rfl (by rw [hws_eq]; simp; omega)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [listBitEnc]
      | cons y rest =>
        have hhy : (listBitEnc ea (y :: rest)).head?.isSome = true := by
          cases h : ea y <;> simp [listBitEnc, doubleBits, h]
        have hhs : (List.replicate (m + 1) false).head?.isSome = true := by simp [List.replicate_succ]
        rw [hhs, hhy, Bool.and_self]
        have hly := listBitEnc_length_cons ea y rest
        let stk0 : SlcLK → List Bool := fun k => match k with
          | .kIn => listBitEnc ea (y :: rest) | .kS => List.replicate (m + 1) false | .kL => lL | _ => []
        let stk1 : SlcLK → List Bool := Function.update stk0 SlcLK.kS (List.replicate m false)
        let stk2 : SlcLK → List Bool := Function.update (Function.update stk1 SlcLK.kIn (listBitEnc ea rest)) SlcLK.kTmp (ea y).reverse
        let stk3 : SlcLK → List Bool := fun k => match k with
          | .kIn => listBitEnc ea rest | .kS => List.replicate m false | .kL => lL | _ => []
        have r1 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act (popOne SlcLK.kS))
            ⟨(none, none, true, ()), stk0⟩ 1 0 B ⟨(none, none, true, ()), stk1⟩ := by
          have hrun : (popOne SlcLK.kS).run ⟨(none, none, true, ()), stk0⟩ = ⟨(none, none, true, ()), stk1⟩ := by
            dsimp only [popOne, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [stk1, stk0, List.replicate_succ, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le (popOne SlcLK.kS) _
            (by rw [hws_eq]; simp [stk0]; omega) (by rw [hrun, hws_eq]; simp [stk1, stk0]; omega)) hrun
        have r2 := popDelimLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kIn SlcLK.kTmp (by decide) (fun _ => prog) ()
          stk1 (ea y) (listBitEnc ea rest) [] (by simp [stk1, stk0, listBitEnc, List.append_assoc]) (by simp [stk1, stk0]) B
          (by rw [hws_eq]; simp [stk1, stk0]; omega)
        simp only [List.append_nil] at r2
        have r3a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT)
            ⟨(none, none, false, ()), stk2⟩ 1 0 B ⟨(none, none, true, ()), stk2⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_eq]; simp [stk2, stk1, stk0]; omega)
            (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [stk2, stk1, stk0]; omega)
        have r3b := drainLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kTmp (fun _ => prog) none ()
          stk2 (ea y).reverse (by simp [stk2]) B (by rw [hws_eq]; simp [stk2, stk1, stk0]; omega)
        have hstk3_eq : Function.update stk2 SlcLK.kTmp [] = stk3 := by
          funext k; cases k <;> simp [stk3, stk2, stk1, stk0, Function.update]
        have r3b' : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog)
            (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kTmp)))
            ⟨(none, none, true, ()), stk2⟩ (2 * (ea y).length + 3) 0 B ⟨(none, none, false, ()), stk3⟩ :=
          runsWithin_congr_end (r3b.mono (by simp) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, hstk3_eq⟩)
        have r4 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act (chkPair SlcLK.kS))
            ⟨(none, none, false, ()), stk3⟩ 1 0 B
            ⟨(none, none, ((List.replicate m false).head?.isSome && (listBitEnc ea rest).head?.isSome), ()), stk3⟩ := by
          have hrun : (chkPair SlcLK.kS).run ⟨(none, none, false, ()), stk3⟩ =
              ⟨(none, none, ((List.replicate m false).head?.isSome && (listBitEnc ea rest).head?.isSome), ()), stk3⟩ := by
            dsimp only [chkPair, Action.run, stk3]; cases h1 : (List.replicate m false).head? <;> simp
          exact runsWithin_congr_end (RunsWithin.act_le (chkPair SlcLK.kS) _
            (by rw [hws_eq]; simp [stk3]; omega) (by rw [hrun, hws_eq]; simp [stk3]; omega)) hrun
        obtain ⟨remS, hremS, rRest⟩ := ih rest lL (by omega)
        refine ⟨remS, by omega, ?_⟩
        have rStep := r1.seq (r2.seq (r3a.seq (r3b'.seq r4)))
        refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl rStep rRest).mono
          (by omega) (by simp) (by simp)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [List.drop_succ_cons]
  have htakeLoop : ∀ (m : ℕ) (ys : List α) (lS acc : List Bool),
      lS.length + m + acc.length + 3 * (listBitEnc ea ys).length + 4 ≤ B →
      ∃ remL : ℕ, ∃ remIn : List Bool, remL ≤ m ∧ remIn.length ≤ (listBitEnc ea ys).length ∧
      RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) takeStep)
        ⟨(none, none, ((List.replicate m false).head?.isSome && (listBitEnc ea ys).head?.isSome), ()),
          (fun k => match k with | .kIn => listBitEnc ea ys | .kS => lS | .kL => List.replicate m false | .kAcc => acc | _ => [])⟩
        (12 * (m + (listBitEnc ea ys).length) + 1) 0 B
        ⟨(none, none, false, ()),
          (fun k => match k with
            | .kIn => remIn | .kS => lS | .kL => List.replicate remL false
            | .kAcc => (listBitEnc ea (ys.take m)).reverse ++ acc | _ => [])⟩ := by
    intro m
    induction m with
    | zero =>
      intro ys lS acc hB
      refine ⟨0, listBitEnc ea ys, le_rfl, le_rfl, ?_⟩
      refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun v : Genσ Unit => v.2.2.1) rfl).mono
        (by omega) le_rfl (by rw [hws_eq]; simp; omega)) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [listBitEnc]
    | succ m ih =>
      intro ys lS acc hB
      cases ys with
      | nil =>
        refine ⟨m + 1, [], le_rfl, le_rfl, ?_⟩
        refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun v : Genσ Unit => v.2.2.1) (by simp [listBitEnc])).mono
          (by omega) le_rfl (by rw [hws_eq]; simp; omega)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [listBitEnc]
      | cons y rest =>
        have hhy : (listBitEnc ea (y :: rest)).head?.isSome = true := by
          cases h : ea y <;> simp [listBitEnc, doubleBits, h]
        have hhl : (List.replicate (m + 1) false).head?.isSome = true := by simp [List.replicate_succ]
        rw [hhl, hhy, Bool.and_self]
        have hly := listBitEnc_length_cons ea y rest
        let stk0 : SlcLK → List Bool := fun k => match k with
          | .kIn => listBitEnc ea (y :: rest) | .kS => lS | .kL => List.replicate (m + 1) false | .kAcc => acc | _ => []
        let stk1 : SlcLK → List Bool := Function.update stk0 SlcLK.kL (List.replicate m false)
        let stk2 : SlcLK → List Bool := Function.update (Function.update stk1 SlcLK.kIn (listBitEnc ea rest)) SlcLK.kTmp (ea y).reverse
        let stk3 : SlcLK → List Bool := Function.update (Function.update stk2 SlcLK.kTmp []) SlcLK.kBuf (ea y)
        let stk4 : SlcLK → List Bool := Function.update (Function.update stk3 SlcLK.kBuf []) SlcLK.kAcc ((doubleBits (ea y)).reverse ++ acc)
        let accNext : List Bool := false :: true :: ((doubleBits (ea y)).reverse ++ acc)
        let stk5 : SlcLK → List Bool := fun k => match k with
          | .kIn => listBitEnc ea rest | .kS => lS | .kL => List.replicate m false | .kAcc => accNext | _ => []
        have r1 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act (popOne SlcLK.kL))
            ⟨(none, none, true, ()), stk0⟩ 1 0 B ⟨(none, none, true, ()), stk1⟩ := by
          have hrun : (popOne SlcLK.kL).run ⟨(none, none, true, ()), stk0⟩ = ⟨(none, none, true, ()), stk1⟩ := by
            dsimp only [popOne, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [stk1, stk0, List.replicate_succ, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le (popOne SlcLK.kL) _
            (by rw [hws_eq]; simp [stk0]; omega) (by rw [hrun, hws_eq]; simp [stk1, stk0]; omega)) hrun
        have r2 := popDelimLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kIn SlcLK.kTmp (by decide) (fun _ => prog) ()
          stk1 (ea y) (listBitEnc ea rest) [] (by simp [stk1, stk0, listBitEnc, List.append_assoc]) (by simp [stk1, stk0]) B
          (by rw [hws_eq]; simp [stk1, stk0]; omega)
        simp only [List.append_nil] at r2
        have r3 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog)
            (transferMapStackProg SlcLK.kTmp SlcLK.kBuf _root_.id genSl)
            ⟨(none, none, false, ()), stk2⟩ (2 * (ea y).length + 2) 0 B ⟨(none, none, false, ()), stk3⟩ := by
          have hr := transferMapStackProg_spec (k₀ := SlcLK.kIn) (k₁ := SlcLK.kOut) (body := fun _ => prog)
            SlcLK.kTmp SlcLK.kBuf (by decide) _root_.id genSl (⟨(none, none, false, ()), stk2⟩ : Store (fun _ => Bool) (Genσ Unit))
          have hws2 : storeWorkSpace SlcLK.kIn SlcLK.kOut (⟨(none, none, false, ()), stk2⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
            rw [hws_eq]; simp [stk2, stk1, stk0]; omega
          refine runsWithin_congr_end (hr.mono (by simp [stk2]) le_rfl (by simp [hws2])) ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stk3, stk2, stk1, stk0, Function.update]
        have r3b : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT)
            ⟨(none, none, false, ()), stk3⟩ 1 0 B ⟨(none, none, true, ()), stk3⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_eq]; simp [stk3, stk2, stk1, stk0]; omega)
            (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [stk3, stk2, stk1, stk0]; omega)
        have r4 := dblPushLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kBuf SlcLK.kAcc (by decide) (fun _ => prog) none ()
          stk3 (ea y) acc (by simp [stk3]) (by simp [stk3, stk2, stk1, stk0]) B
          (by rw [hws_eq]; simp [stk3, stk2, stk1, stk0]; omega)
        have r5 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act pushEnd)
            ⟨(none, none, false, ()), stk4⟩ 1 0 B ⟨(none, none, false, ()), stk5⟩ := by
          have hrun : pushEnd.run ⟨(none, none, false, ()), stk4⟩ = ⟨(none, none, false, ()), stk5⟩ := by
            dsimp only [pushEnd, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [stk5, stk4, stk3, stk2, stk1, stk0, accNext, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le pushEnd _
            (by rw [hws_eq]; simp [stk4, stk3, stk2, stk1, stk0, doubleBits_length]; omega)
            (by rw [hrun, hws_eq]; simp [stk5, accNext, doubleBits_length]; omega)) hrun
        have r6 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act (chkPair SlcLK.kL))
            ⟨(none, none, false, ()), stk5⟩ 1 0 B
            ⟨(none, none, ((List.replicate m false).head?.isSome && (listBitEnc ea rest).head?.isSome), ()), stk5⟩ := by
          have hrun : (chkPair SlcLK.kL).run ⟨(none, none, false, ()), stk5⟩ =
              ⟨(none, none, ((List.replicate m false).head?.isSome && (listBitEnc ea rest).head?.isSome), ()), stk5⟩ := by
            dsimp only [chkPair, Action.run, stk5]; cases h1 : (List.replicate m false).head? <;> simp
          exact runsWithin_congr_end (RunsWithin.act_le (chkPair SlcLK.kL) _
            (by rw [hws_eq]; simp [stk5, accNext, doubleBits_length]; omega)
            (by rw [hrun, hws_eq]; simp [stk5, accNext, doubleBits_length]; omega)) hrun
        have haccNext_len : accNext.length = acc.length + 2 * (ea y).length + 2 := by
          simp [accNext, doubleBits_length]; omega
        obtain ⟨remL, remIn, hrL, hrIn, rRest⟩ := ih rest lS accNext (by omega)
        refine ⟨remL, remIn, by omega, by omega, ?_⟩
        have rStep := r1.seq (r2.seq (r3.seq (r3b.seq (r4.seq (r5.seq r6)))))
        refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.2.2.1) rfl rStep rRest).mono
          (by omega) (by simp) (by simp)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [List.take_succ_cons, listBitEnc, accNext, List.reverse_append, List.reverse_cons, List.append_assoc]
  -- Assemble full program
  let s0 : Store (fun _ : SlcLK => Bool) (Genσ Unit) :=
    ⟨(none, none, false, ()), fun k => if k = SlcLK.kIn then
      pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea)) (st, (len, xs)) else []⟩
  have hs0 : initStore SlcLK.kIn ((none, none, false, ()) : Genσ Unit)
      ((pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea)) (st, (len, xs))).map (Equiv.refl Bool)) = s0 := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp
  rw [hs0]
  have r0 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT) s0 1 0 B ⟨(none, none, true, ()), s0.stk⟩ :=
    RunsWithin.act_le setT s0 (by rw [hws_eq]; simp) (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [s0])
  have r1 := popDelimLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kIn SlcLK.kTmp (by decide) (fun _ => prog) ()
    s0.stk (natEnc st) (pairBitEnc natEnc (listBitEnc ea) (len, xs)) [] (by simp [s0, pairBitEnc, List.append_assoc]) rfl B (by rw [hws_eq]; simp [s0]; omega)
  simp only [List.append_nil] at r1
  let stk1 := Function.update (Function.update s0.stk SlcLK.kIn (pairBitEnc natEnc (listBitEnc ea) (len, xs))) SlcLK.kTmp (natEnc st).reverse
  have r2 := b2uProg_spec SlcLK.kIn SlcLK.kOut SlcLK.kTmp SlcLK.kS SlcLK.kBuf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => prog) () stk1 (natEnc st).reverse (by simp [stk1]) (by simp [stk1, s0]) (by simp [stk1, s0]) B
    (by rw [hws_eq]; simp [stk1, s0, bitsToNat_natEnc]; omega)
  simp only [List.reverse_reverse, bitsToNat_natEnc, List.length_reverse] at r2
  let stk2 := Function.update (Function.update stk1 SlcLK.kTmp []) SlcLK.kS (List.replicate st false)
  have r3a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk2⟩ 1 0 B ⟨(none, none, true, ()), stk2⟩ :=
    RunsWithin.act_le setT _ (by rw [hws_eq]; simp [stk2, stk1, s0]; omega)
      (by dsimp only [setT, Action.run]; rw [hws_eq]; simp [stk2, stk1, s0]; omega)
  have r3b := popDelimLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kIn SlcLK.kTmp (by decide) (fun _ => prog) ()
    stk2 (natEnc len) (listBitEnc ea xs) [] (by simp [stk2, stk1, pairBitEnc, List.append_assoc]) (by simp [stk2]) B
    (by rw [hws_eq]; simp [stk2, stk1, s0]; omega)
  simp only [List.append_nil] at r3b
  let stk3 := Function.update (Function.update stk2 SlcLK.kIn (listBitEnc ea xs)) SlcLK.kTmp (natEnc len).reverse
  have r4 := b2uProg_spec SlcLK.kIn SlcLK.kOut SlcLK.kTmp SlcLK.kL SlcLK.kBuf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => prog) () stk3 (natEnc len).reverse (by simp [stk3]) (by simp [stk3, stk2, stk1, s0]) (by simp [stk3, stk2, stk1, s0]) B
    (by rw [hws_eq]; simp [stk3, stk2, stk1, s0, bitsToNat_natEnc]; omega)
  simp only [List.reverse_reverse, bitsToNat_natEnc, List.length_reverse] at r4
  let stk4 : SlcLK → List Bool := fun k => match k with
    | .kIn => listBitEnc ea xs | .kS => List.replicate st false | .kL => List.replicate len false | _ => []
  have hstk4_eq : Function.update (Function.update stk3 SlcLK.kTmp []) SlcLK.kL (List.replicate len false) = stk4 := by
    funext k; cases k <;> simp [stk4, stk3, stk2, stk1, s0, Function.update]
  have r4' : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (b2uProg SlcLK.kTmp SlcLK.kL SlcLK.kBuf)
      ⟨(none, none, false, ()), stk3⟩ (24 * len + 14 * (natEnc len).length + 4) 0 B ⟨(none, none, false, ()), stk4⟩ :=
    runsWithin_congr_end r4 ((Store.mk.injEq ..).mpr ⟨rfl, hstk4_eq⟩)
  have r5a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act (chkPair SlcLK.kS))
      ⟨(none, none, false, ()), stk4⟩ 1 0 B
      ⟨(none, none, ((List.replicate st false).head?.isSome && (listBitEnc ea xs).head?.isSome), ()), stk4⟩ := by
    have hrun : (chkPair SlcLK.kS).run ⟨(none, none, false, ()), stk4⟩ =
        ⟨(none, none, ((List.replicate st false).head?.isSome && (listBitEnc ea xs).head?.isSome), ()), stk4⟩ := by
      dsimp only [chkPair, Action.run, stk4]; cases h1 : (List.replicate st false).head? <;> simp
    exact runsWithin_congr_end (RunsWithin.act_le (chkPair SlcLK.kS) _
      (by rw [hws_eq]; simp [stk4]; omega) (by rw [hrun, hws_eq]; simp [stk4]; omega)) hrun
  obtain ⟨remS, hremS, rDrop⟩ := hdropLoop st xs (List.replicate len false) (by simp [B]; omega)
  let stk5 : SlcLK → List Bool := fun k => match k with
    | .kIn => listBitEnc ea (xs.drop st) | .kS => List.replicate remS false | .kL => List.replicate len false | _ => []
  have r6a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act (chkPair SlcLK.kL))
      ⟨(none, none, false, ()), stk5⟩ 1 0 B
      ⟨(none, none, ((List.replicate len false).head?.isSome && (listBitEnc ea (xs.drop st)).head?.isSome), ()), stk5⟩ := by
    have hrun : (chkPair SlcLK.kL).run ⟨(none, none, false, ()), stk5⟩ =
        ⟨(none, none, ((List.replicate len false).head?.isSome && (listBitEnc ea (xs.drop st)).head?.isSome), ()), stk5⟩ := by
      dsimp only [chkPair, Action.run, stk5]; cases h1 : (List.replicate len false).head? <;> simp
    exact runsWithin_congr_end (RunsWithin.act_le (chkPair SlcLK.kL) _
      (by rw [hws_eq]; simp [stk5]; omega) (by rw [hrun, hws_eq]; simp [stk5]; omega)) hrun
  have hdl := hdrop_len st xs
  have htl := htake_len len (xs.drop st)
  obtain ⟨remL, remIn, hremL, hremIn, rTake⟩ := htakeLoop len (xs.drop st) (List.replicate remS false) [] (by simp [B]; omega)
  let stk6 : SlcLK → List Bool := fun k => match k with
    | .kIn => remIn | .kS => List.replicate remS false | .kL => List.replicate remL false
    | .kAcc => (listBitEnc ea ((xs.drop st).take len)).reverse | _ => []
  have rTake' : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.loop (fun v => v.2.2.1) takeStep)
      ⟨(none, none, ((List.replicate len false).head?.isSome && (listBitEnc ea (xs.drop st)).head?.isSome), ()), stk5⟩
      (12 * (len + (listBitEnc ea (xs.drop st)).length) + 1) 0 B ⟨(none, none, false, ()), stk6⟩ := by
    have hstk5_eq : (fun k : SlcLK => match k with
        | .kIn => listBitEnc ea (xs.drop st) | .kS => List.replicate remS false
        | .kL => List.replicate len false | .kAcc => ([] : List Bool) | _ => []) = stk5 := by
      funext k; cases k <;> rfl
    rw [hstk5_eq] at rTake
    refine runsWithin_congr_end rTake ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk6]
  have hws6 : storeWorkSpace SlcLK.kIn SlcLK.kOut (⟨(none, none, false, ()), stk6⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk6]; omega
  have r7a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk6⟩ 1 0 B ⟨(none, none, true, ()), stk6⟩ := RunsWithin.act_le setT _ hws6 hws6
  have r7b := drainLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kS (fun _ => prog) none () stk6 (List.replicate remS false) rfl B hws6
  let stk7 := Function.update stk6 SlcLK.kS []
  have hws7 : storeWorkSpace SlcLK.kIn SlcLK.kOut (⟨(none, none, false, ()), stk7⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk7, stk6]; omega
  have r8a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk7⟩ 1 0 B ⟨(none, none, true, ()), stk7⟩ := RunsWithin.act_le setT _ hws7 hws7
  have r8b := drainLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kL (fun _ => prog) none () stk7 (List.replicate remL false)
    (by simp [stk7, stk6]) B hws7
  let stk8 := Function.update stk7 SlcLK.kL []
  have hws8 : storeWorkSpace SlcLK.kIn SlcLK.kOut (⟨(none, none, false, ()), stk8⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk8, stk7, stk6]; omega
  have r9a : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk8⟩ 1 0 B ⟨(none, none, true, ()), stk8⟩ := RunsWithin.act_le setT _ hws8 hws8
  have r9b := drainLoop_spec SlcLK.kIn SlcLK.kOut SlcLK.kIn (fun _ => prog) none () stk8 remIn
    (by simp [stk8, stk7, stk6]) B hws8
  let stk9 := Function.update stk8 SlcLK.kIn []
  have hws9 : storeWorkSpace SlcLK.kIn SlcLK.kOut (⟨(none, none, false, ()), stk9⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
    rw [hws_eq]; simp [stk9, stk8, stk7, stk6]; omega
  have r10 : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog)
      (transferMapStackProg SlcLK.kAcc SlcLK.kOut _root_.id genSl)
      ⟨(none, none, false, ()), stk9⟩ (2 * (listBitEnc ea ((xs.drop st).take len)).length + 2) 0 B
      ⟨(none, none, false, ()), fun k => if k = SlcLK.kOut then listBitEnc ea ((xs.drop st).take len) else []⟩ := by
    have hr := transferMapStackProg_spec (k₀ := SlcLK.kIn) (k₁ := SlcLK.kOut) (body := fun _ => prog)
      SlcLK.kAcc SlcLK.kOut (by decide) _root_.id genSl (⟨(none, none, false, ()), stk9⟩ : Store (fun _ => Bool) (Genσ Unit))
    refine runsWithin_congr_end (hr.mono (by simp [stk9, stk8, stk7, stk6]) le_rfl (by simp [hws9])) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk9, stk8, stk7, stk6, Function.update]
  have rTail : RunsWithin SlcLK.kIn SlcLK.kOut (fun _ => prog)
      (.seq (.act setT) (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kS)))
        (.seq (.act setT) (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kL)))
          (.seq (.act setT) (.seq (.loop (fun v => v.2.2.1) (.act (drainStep SlcLK.kIn)))
            (transferMapStackProg SlcLK.kAcc SlcLK.kOut _root_.id genSl)))))))
      ⟨(none, none, false, ()), stk6⟩
      (2 * remS + 2 * remL + 2 * remIn.length + 2 * (listBitEnc ea ((xs.drop st).take len)).length + 16) 0 B
      ⟨(none, none, false, ()), fun k => if k = SlcLK.kOut then listBitEnc ea ((xs.drop st).take len) else []⟩ :=
    (r7a.seq (r7b.seq (r8a.seq (r8b.seq (r9a.seq (r9b.seq r10)))))).mono
      (by simp only [List.length_replicate]; omega) (by simp) (by simp)
  have rAll := r0.seq (r1.seq (r2.seq (r3a.seq (r3b.seq (r4'.seq (r5a.seq (rDrop.seq (r6a.seq (rTake'.seq rTail)))))))))
  refine runsWithin_congr_end (rAll.mono (by dsimp only; omega) (by simp only [max_self, le_rfl]) (by simp only [max_self, le_rfl])) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
  funext k; cases k <;> simp

lemma tmListSlice_timeOf_le {α : Type} (ea : α → List Bool) (p : ℕ × (ℕ × List α)) :
    (tmListSlice ea).timeOf p ≤
      40 * (p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length) + 82 := le_rfl

lemma tmListSlice_spaceOf_le {α : Type} (ea : α → List Bool) (p : ℕ × (ℕ × List α)) :
    (tmListSlice ea).spaceOf p ≤
      8 * (p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length) + 16 := by
  have hlen : (listBitEnc ea ((p.2.2.drop p.1).take p.2.1)).length ≤ (listBitEnc ea p.2.2).length := by
    have hdrop : ∀ (m : ℕ) (ys : List α), (listBitEnc ea (ys.drop m)).length ≤ (listBitEnc ea ys).length := by
      intro m; induction m with
      | zero => intro ys; simp
      | succ m ih =>
        intro ys; cases ys with
        | nil => simp
        | cons y rest => simp only [List.drop_succ_cons]; have := ih rest; have := listBitEnc_length_cons ea y rest; omega
    have htake : ∀ (m : ℕ) (ys : List α), (listBitEnc ea (ys.take m)).length ≤ (listBitEnc ea ys).length := by
      intro m; induction m with
      | zero => intro ys; simp [listBitEnc]
      | succ m ih =>
        intro ys; cases ys with
        | nil => simp
        | cons y rest => simp only [List.take_succ_cons, listBitEnc_length_cons]; have := ih rest; omega
    exact le_trans (htake _ _) (hdrop _ _)
  change 4 * (p.1 + p.2.1 + (natEnc p.1).length + (natEnc p.2.1).length + (listBitEnc ea p.2.2).length) + 8 + 0 + 1 +
    (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc ea)) p).length +
    (listBitEnc ea ((p.2.2.drop p.1).take p.2.1)).length ≤ _
  simp only [pairBitEnc_length]; omega

/-! ### Generic Host-to-Family Lifter & Streaming List Scan / Map (`tmListScanMap`, `tmListMap`) -/

private lemma combineFamStk_update_inl {K : Type} [DecidableEq K] {Γ : K → Type}
    {I : Type} [DecidableEq I] (subs : I → FinTM2)
    (h : ∀ k : K, List (Γ k)) (u : ∀ j : I, ∀ k : (subs j).K, List ((subs j).Γ k))
    (k : K) (l : List (Γ k)) :
    letI : ∀ j : I, DecidableEq (subs j).K := fun j => (subs j).kDecidableEq
    Function.update (combineFamStk subs h u) (.inl k) l =
      combineFamStk subs (Function.update h k l) u := by
  let _ : ∀ j : I, DecidableEq (subs j).K := fun j => (subs j).kDecidableEq
  funext j
  rcases j with k' | ⟨i, k'⟩
  · by_cases hk : k' = k
    · subst hk; simp [Function.update, combineFamStk]
    · simp [Function.update, combineFamStk, hk]
  · simp [Function.update, combineFamStk]

private def liftFamAction {K : Type} {Γ : K → Type} {σ I : Type} (subs : I → FinTM2) :
    Action Γ σ → Action (FamΓ Γ subs) (Famσ σ subs)
  | .done => .done
  | .push k f a => .push (.inl k) (fun v => f v.1) (liftFamAction subs a)
  | .peek k f a => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (liftFamAction subs a)
  | .pop k f a => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (liftFamAction subs a)
  | .load f a => .load (fun v => (f v.1, v.2)) (liftFamAction subs a)
  | .branch f a b => .branch (fun v => f v.1) (liftFamAction subs a) (liftFamAction subs b)

private def liftFamProg {K : Type} {Γ : K → Type} {σ P I : Type} (subs : I → FinTM2) :
    Prog P Γ σ → Prog P (FamΓ Γ subs) (Famσ σ subs)
  | .act a => .act (liftFamAction subs a)
  | .seq p q => .seq (liftFamProg subs p) (liftFamProg subs q)
  | .cond f p q => .cond (fun v => f v.1) (liftFamProg subs p) (liftFamProg subs q)
  | .loop f p => .loop (fun v => f v.1) (liftFamProg subs p)
  | .call p => .call p

private lemma liftFamAction_noPush {K : Type} {Γ : K → Type} {σ I : Type} (subs : I → FinTM2)
    (k : K) (a : Action Γ σ) (h : a.noPush k) :
    (liftFamAction subs a).noPush (.inl k) := by
  induction a with
  | done => trivial
  | push k' _ _ ih => exact ⟨fun e => h.1 (Sum.inl.inj e), ih h.2⟩
  | peek _ _ _ ih => exact ih h
  | pop _ _ _ ih => exact ih h
  | load _ _ ih => exact ih h
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

private lemma liftFamAction_noPop {K : Type} {Γ : K → Type} {σ I : Type} (subs : I → FinTM2)
    (k : K) (a : Action Γ σ) (h : a.noPop k) :
    (liftFamAction subs a).noPop (.inl k) := by
  induction a with
  | done => trivial
  | push _ _ _ ih => exact ih h
  | peek _ _ _ ih => exact ih h
  | pop k' _ _ ih => exact ⟨fun e => h.1 (Sum.inl.inj e), ih h.2⟩
  | load _ _ ih => exact ih h
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

private lemma liftFamProg_noPush {K : Type} {Γ : K → Type} {σ P I : Type} (subs : I → FinTM2)
    (k : K) (p : Prog P Γ σ) (h : p.noPush k) :
    (liftFamProg subs p).noPush (.inl k) := by
  induction p with
  | act a => exact liftFamAction_noPush subs k a h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | cond _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih => exact ih h
  | call _ => trivial

private lemma liftFamProg_noPop {K : Type} {Γ : K → Type} {σ P I : Type} (subs : I → FinTM2)
    (k : K) (p : Prog P Γ σ) (h : p.noPop k) :
    (liftFamProg subs p).noPop (.inl k) := by
  induction p with
  | act a => exact liftFamAction_noPop subs k a h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | cond _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih => exact ih h
  | call _ => trivial

private lemma liftFamAction_run {K : Type} [DecidableEq K] {Γ : K → Type} {σ I : Type} [DecidableEq I]
    (subs : I → FinTM2) (a : Action Γ σ) (v : σ)
    (sv : Option (Σ i : I, Option (subs i).Λ × (subs i).σ))
    (h : ∀ k : K, List (Γ k)) (u : ∀ j : I, ∀ k : (subs j).K, List ((subs j).Γ k)) :
    letI : ∀ j : I, DecidableEq (subs j).K := fun j => (subs j).kDecidableEq
    (liftFamAction subs a).run ⟨(v, sv), combineFamStk subs h u⟩ =
      let r := a.run ⟨v, h⟩
      ⟨(r.var, sv), combineFamStk subs r.stk u⟩ := by
  let _ : ∀ j : I, DecidableEq (subs j).K := fun j => (subs j).kDecidableEq
  induction a generalizing v h with
  | done => rfl
  | push k f a ih =>
    simp only [liftFamAction, Action.run, combineFamStk]
    rw [combineFamStk_update_inl]
    exact ih v (Function.update h k (f v :: h k))
  | peek k f a ih => exact ih (f v (h k).head?) h
  | pop k f a ih =>
    simp only [liftFamAction, Action.run, combineFamStk]
    rw [combineFamStk_update_inl]
    exact ih (f v (h k).head?) (Function.update h k (h k).tail)
  | load f a ih => exact ih (f v) h
  | branch f a b iha ihb =>
    simp only [liftFamAction, Action.run]
    cases f v <;> simp [iha, ihb]

private lemma liftFamProg_execTS {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {σ P : Type}
    {I : Type} [DecidableEq I] [Fintype I] (subs : I → FinTM2)
    {k₀ k₁ : K} {body0 : P → Prog P Γ σ} {body : P → Prog P (FamΓ Γ subs) (Famσ σ subs)}
    {p : Prog P Γ σ} {s s' : Store Γ σ} {t d sp : ℕ}
    (hex : ExecTS k₀ k₁ body0 p s t d sp s') (hd : d = 0) :
    ExecTS (.inl k₀) (.inl k₁) body (liftFamProg subs p)
      ⟨(s.var, none), combineFamStk subs s.stk (emptyFamStk subs)⟩ t 0 sp
      ⟨(s'.var, none), combineFamStk subs s'.stk (emptyFamStk subs)⟩ := by
  let _ : ∀ j : I, DecidableEq (subs j).K := fun j => (subs j).kDecidableEq
  have hws : ∀ (u : Store Γ σ),
      storeWorkSpace (.inl k₀) (.inl k₁)
        (⟨(u.var, none), combineFamStk subs u.stk (emptyFamStk subs)⟩ :
          Store (FamΓ Γ subs) (Famσ σ subs)) =
      storeWorkSpace k₀ k₁ u := fun u => by
    rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero]
  induction hex with
  | act a s =>
    have hact := liftFamAction_run subs a s.var none s.stk (emptyFamStk subs)
    have h1 := ExecTS.act (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (liftFamAction subs a) ⟨(s.var, none), combineFamStk subs s.stk (emptyFamStk subs)⟩
    rw [hact, hws s, hws (a.run s)] at h1
    exact h1
  | @seq _ _ _ _ _ _ _ d₁ d₂ _ _ _ _ ih1 ih2 =>
    have hd1 : d₁ = 0 := by omega
    have hd2 : d₂ = 0 := by omega
    exact ExecTS.seq (ih1 hd1) (ih2 hd2)
  | @cond_true f p q s t n d sp hf _ ih =>
    have h := ExecTS.cond_true (f := fun v : Famσ σ subs => f v.1)
      (p := liftFamProg subs p) (q := liftFamProg subs q) hf (ih hd)
    rw [hws] at h; exact h
  | @cond_false f p q s t n d sp hf _ ih =>
    have h := ExecTS.cond_false (f := fun v : Famσ σ subs => f v.1)
      (p := liftFamProg subs p) (q := liftFamProg subs q) hf (ih hd)
    rw [hws] at h; exact h
  | @loop_false f p s hf =>
    have h := ExecTS.loop_false (k₀ := .inl k₀) (k₁ := .inl k₁) (body := body)
      (f := fun v : Famσ σ subs => f v.1) (p := liftFamProg subs p)
      (s := ⟨(s.var, none), combineFamStk subs s.stk (emptyFamStk subs)⟩) hf
    rw [hws] at h; exact h
  | @loop_true f p s t u m n d₁ d₂ sp₁ sp₂ hf _ _ ih1 ih2 =>
    have hd1 : d₁ = 0 := by omega
    have hd2 : d₂ = 0 := by omega
    have h := ExecTS.loop_true (f := fun v : Famσ σ subs => f v.1) hf (ih1 hd1) (ih2 hd2)
    rw [hws s] at h
    exact h
  | call => omega

private lemma liftFamProg_runsWithin {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {σ P I : Type} [DecidableEq I] [Fintype I] (subs : I → FinTM2)
    {k₀ k₁ : K} {body0 : P → Prog P Γ σ} {body : P → Prog P (FamΓ Γ subs) (Famσ σ subs)}
    {p : Prog P Γ σ} {s s' : Store Γ σ} {t sp : ℕ}
    (hrun : RunsWithin k₀ k₁ body0 p s t 0 sp s') :
    RunsWithin (.inl k₀) (.inl k₁) body (liftFamProg subs p)
      ⟨(s.var, none), combineFamStk subs s.stk (emptyFamStk subs)⟩ t 0 sp
      ⟨(s'.var, none), combineFamStk subs s'.stk (emptyFamStk subs)⟩ := by
  rcases hrun with ⟨t', d', sp', ht', hd', hsp', hex⟩
  exact ⟨t', 0, sp', ht', le_rfl, hsp', liftFamProg_execTS subs hex (Nat.eq_zero_of_le_zero hd')⟩

/-- Pure stateful scan-map over a list: threads state `st : S`, emitting one `β` per element. -/
def listScanMap {S α β : Type} (step : S × α → S × β) : S → List α → List β
  | _, [] => []
  | st, x :: xs =>
      let r := step (st, x)
      r.2 :: listScanMap step r.1 xs

/-- Total step cost summed along `listScanMap`. -/
def listScanTime {S α β : Type} (step : S × α → S × β) (t : S × α → ℕ) : S → List α → ℕ
  | _, [] => 0
  | st, x :: xs =>
      let r := step (st, x)
      t (st, x) + listScanTime step t r.1 xs

/-- Peak per-step space along `listScanMap`. -/
def listScanSpace {S α β : Type} (step : S × α → S × β) (s : S × α → ℕ) : S → List α → ℕ
  | _, [] => 0
  | st, x :: xs =>
      let r := step (st, x)
      max (s (st, x)) (listScanSpace step s r.1 xs)

lemma listScanMap_length {S α β : Type} (step : S × α → S × β) (st : S) (xs : List α) :
    (listScanMap step st xs).length = xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [listScanMap, ih]

lemma listScanMap_const {S α β : Type} (f : S → α → β) (st : S) (xs : List α) :
    listScanMap (fun p : S × α => (p.1, f p.1 p.2)) st xs = xs.map (f st) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listScanMap, ih]

lemma listScanTime_le_of_uniform {S α β : Type} (step : S × α → S × β) (t : S × α → ℕ)
    (P : S → Prop) (T : ℕ) (st : S) (xs : List α)
    (hst : P st)
    (hstep : ∀ s x, P s → x ∈ xs → t (s, x) ≤ T ∧ P (step (s, x)).1) :
    listScanTime step t st xs ≤ xs.length * T := by
  induction xs generalizing st with
  | nil => simp [listScanTime]
  | cons x xs ih =>
    have hx := hstep st x hst (by simp)
    have hrest := ih (step (st, x)).1 hx.2 (fun s y hs hy => hstep s y hs (by simp [hy]))
    simp only [listScanTime, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

lemma listScanSpace_le_of_uniform {S α β : Type} (step : S × α → S × β) (sp : S × α → ℕ)
    (P : S → Prop) (B : ℕ) (st : S) (xs : List α)
    (hst : P st)
    (hstep : ∀ s x, P s → x ∈ xs → sp (s, x) ≤ B ∧ P (step (s, x)).1) :
    listScanSpace step sp st xs ≤ B := by
  induction xs generalizing st with
  | nil => simp [listScanSpace]
  | cons x xs ih =>
    have hx := hstep st x hst (by simp)
    have hrest := ih (step (st, x)).1 hx.2 (fun s y hs hy => hstep s y hs (by simp [hy]))
    simp only [listScanSpace]
    exact max_le hx.1 hrest

/-- Stacks for streaming stateful list scan-map (`tmListScanMap`). -/
private inductive ScanK | kIn | kSt | kTmp | kBuf | kAcc | kOut deriving DecidableEq
private instance : Fintype ScanK where
  elems := {.kIn, .kSt, .kTmp, .kBuf, .kAcc, .kOut}
  complete x := by cases x <;> simp

@[reducible] private def scanΓ : ScanK → Type := fun _ => Bool

/-- **`tmListScanMap`:** Streaming stateful map `(st0, xs) ↦ listScanMap step st0 xs` invoking
`M_step` once per element with **exact space preservation** via `runFamilyProg_spec`! -/
noncomputable def tmListScanMap {S α β : Type}
    (es : S → List Bool) (ea : α → List Bool) (eb : β → List Bool)
    (step : S × α → S × β)
    (M_step : TM2Spec (pairBitEnc es ea) (pairBitEnc es eb) step) :
    TM2Spec (pairBitEnc es (listBitEnc ea)) (listBitEnc eb)
      (fun p => listScanMap step p.1 p.2) := by
  let subs : Unit → FinTM2 := fun _ => M_step.tm
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kTmp)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kBuf)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kSt)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inl .kOut)) := ⟨false⟩
  let _ : Inhabited (FamΓ scanΓ subs (.inr ⟨(), M_step.tm.k₀⟩)) := ⟨M_step.inputAlphabet.symm false⟩
  let slHost : Slot (Famσ (Genσ Unit) subs) Bool :=
    { get := fun v => v.1.1
      set := fun v o => ((o, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)
      get_set := fun _ _ => rfl
      set_set := fun _ _ _ => rfl }
  let slSubOut : Slot (Famσ (Genσ Unit) subs) (M_step.tm.Γ M_step.tm.k₁) :=
    { get := fun v => v.1.1.map M_step.outputAlphabet.symm
      set := fun v o => ((o.map M_step.outputAlphabet, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2)
      get_set := fun _ o => by cases o <;> simp
      set_set := fun _ _ _ => rfl }
  -- Pure host actions & subprograms (lifted via `liftFamProg`)
  let setT : Action scanΓ (Genσ Unit) :=
    .load (fun v => (none, none, true, v.2.2.2)) .done
  let chkIn : Action scanΓ (Genσ Unit) :=
    .peek ScanK.kIn (fun v o => (none, none, o.isSome, v.2.2.2)) .done
  let pushDelimTmp : Action scanΓ (Genσ Unit) :=
    .push ScanK.kTmp (fun _ => true)
      (.push ScanK.kTmp (fun _ => false)
        (.load (fun v => (none, none, true, v.2.2.2)) .done))
  let pushEndAcc : Action scanΓ (Genσ Unit) :=
    .push ScanK.kAcc (fun _ => true)
      (.push ScanK.kAcc (fun _ => false)
        (.load (fun v => (none, none, false, v.2.2.2)) .done))
  let popInitSt : Prog Unit scanΓ (Genσ Unit) :=
    .seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ScanK.kIn ScanK.kTmp)))
    (.seq (transferMapStackProg ScanK.kTmp ScanK.kSt _root_.id genSl)
          (.act chkIn)))
  let prepInput : Prog Unit scanΓ (Genσ Unit) :=
    .seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (dblPushStep ScanK.kSt ScanK.kTmp)))
    (.seq (.act pushDelimTmp)
          (.loop (fun v => v.2.2.1) (.act (popDelimStep ScanK.kIn ScanK.kTmp)))))
  let unpackOutput : Prog Unit scanΓ (Genσ Unit) :=
    .seq (transferMapStackProg ScanK.kTmp ScanK.kBuf _root_.id genSl)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep ScanK.kBuf ScanK.kTmp)))
    (.seq (transferMapStackProg ScanK.kTmp ScanK.kSt _root_.id genSl)
    (.seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (dblPushStep ScanK.kBuf ScanK.kAcc)))
    (.seq (.act pushEndAcc)
          (.act chkIn)))))))
  let finishHost : Prog Unit scanΓ (Genσ Unit) :=
    .seq (.act setT)
    (.seq (.loop (fun v => v.2.2.1) (.act (drainStep ScanK.kSt)))
          (transferMapStackProg ScanK.kAcc ScanK.kOut _root_.id genSl))
  let bodyStep : Prog Unit (FamΓ scanΓ subs) (Famσ (Genσ Unit) subs) :=
    .seq (liftFamProg subs prepInput)
    (.seq (transferMapStackProg (.inl ScanK.kTmp) (.inr ⟨(), M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slHost)
    (.seq (runFamilyProg subs ())
    (.seq (transferMapStackProg (.inr ⟨(), M_step.tm.k₁⟩) (.inl ScanK.kTmp) M_step.outputAlphabet slSubOut)
          (liftFamProg subs unpackOutput))))
  let prog : Prog Unit (FamΓ scanΓ subs) (Famσ (Genσ Unit) subs) :=
    .seq (liftFamProg subs popInitSt)
    (.seq (.loop (fun v => v.1.2.2.1) bodyStep)
          (liftFamProg subs finishHost))
  let stepTime0 : S × α → ℕ := fun p =>
    2 * M_step.timeOf p + 6 * (es p.1).length + 8 * (ea p.2).length +
      16 * (es (step p).1).length + 6 * (eb (step p).2).length + 52
  let stepTime : S × α → ℕ := fun p =>
    2 * M_step.timeOf p + 6 * (es p.1).length + 8 * (ea p.2).length +
      18 * (es (step p).1).length + 6 * (eb (step p).2).length + 52
  let stepSpace : S × α → ℕ := fun p =>
    M_step.spaceOf p + 4 * (es p.1).length + 2 * (ea p.2).length +
      4 * (es (step p).1).length + 2 * (eb (step p).2).length + 12
  refine TM2Spec.of_stackProg
    (K := FamK ScanK subs) (Γ := FamΓ scanΓ subs) (σ := Famσ (Genσ Unit) subs) (P := Unit)
    (pairBitEnc es (listBitEnc ea)) (listBitEnc eb)
    (fun p => listScanMap step p.1 p.2)
    (.inl .kIn) (.inl .kOut) ((none, none, false, ()), none)
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ =>
      ⟨liftFamProg_noPush subs .kIn popInitSt (by simp [popInitSt, setT, chkIn, popDelimStep, transferMapStackProg, Prog.noPush, Action.noPush]),
      ⟨⟨liftFamProg_noPush subs .kIn prepInput (by simp [prepInput, setT, pushDelimTmp, dblPushStep, popDelimStep, Prog.noPush, Action.noPush]),
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPush subs () ScanK.kIn,
        ⟨transferMapStackProg_noPush _ _ _ (by simp) _ _,
         liftFamProg_noPush subs .kIn unpackOutput (by simp [unpackOutput, setT, pushEndAcc, chkIn, popDelimStep, dblPushStep, transferMapStackProg, Prog.noPush, Action.noPush])⟩⟩⟩⟩,
       liftFamProg_noPush subs .kIn finishHost (by simp [finishHost, setT, drainStep, transferMapStackProg, Prog.noPush, Action.noPush])⟩⟩)
    (fun _ =>
      ⟨liftFamProg_noPop subs .kOut popInitSt (by simp [popInitSt, setT, chkIn, popDelimStep, transferMapStackProg, Prog.noPop, Action.noPop]),
      ⟨⟨liftFamProg_noPop subs .kOut prepInput (by simp [prepInput, setT, pushDelimTmp, dblPushStep, popDelimStep, Prog.noPop, Action.noPop]),
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
        ⟨runFamilyProg_noPop subs () ScanK.kOut,
        ⟨transferMapStackProg_noPop _ _ _ (by simp) _ _,
         liftFamProg_noPop subs .kOut unpackOutput (by simp [unpackOutput, setT, pushEndAcc, chkIn, popDelimStep, dblPushStep, transferMapStackProg, Prog.noPop, Action.noPop])⟩⟩⟩⟩,
       liftFamProg_noPop subs .kOut finishHost (by simp [finishHost, setT, drainStep, transferMapStackProg, Prog.noPop, Action.noPop])⟩⟩)
    (fun p => 10 * (es p.1).length + listScanTime step stepTime p.1 p.2 +
      2 * (listBitEnc eb (listScanMap step p.1 p.2)).length + 28)
    0
    (fun p => (listBitEnc eb (listScanMap step p.1 p.2)).length +
      max (2 * (es p.1).length + 2) (listScanSpace step stepSpace p.1 p.2) + 2)
    (fun p => ?_)
  rcases p with ⟨st0, xs⟩
  let _ := M_step.tm.kDecidableEq
  let _ := M_step.tm.kFin
  have hfilt : (Finset.univ.filter (fun k : ScanK => k ≠ ScanK.kIn ∧ k ≠ ScanK.kOut)) =
      {.kSt, .kTmp, .kBuf, .kAcc} := by
    ext k; cases k <;> simp
  have hws_host : ∀ (v : Genσ Unit) (stk : ScanK → List Bool),
      storeWorkSpace ScanK.kIn ScanK.kOut (⟨v, stk⟩ : Store scanΓ (Genσ Unit)) =
        (stk ScanK.kSt).length + (stk ScanK.kTmp).length +
          (stk ScanK.kBuf).length + (stk ScanK.kAcc).length := by
    intro v stk; unfold storeWorkSpace; rw [hfilt]
    simp [Finset.sum_insert, Finset.sum_singleton]; omega
  set B : ℕ := (listBitEnc eb (listScanMap step st0 xs)).length +
    max (2 * (es st0).length + 2) (listScanSpace step stepSpace st0 xs) + 2
  -- Main loop induction over remaining list `ys`, returning final state `stEnd`
  have hloop : ∀ (ys : List α) (st : S) (acc : List Bool),
      acc.length + (listBitEnc eb (listScanMap step st ys)).length +
        max (2 * (es st).length + 2) (listScanSpace step stepSpace st ys) + 2 ≤ B →
      ∃ stEnd : S,
        2 * (es stEnd).length ≤ 2 * (es st).length + listScanTime step (fun q => 2 * (es (step q).1).length) st ys ∧
        acc.length + (listBitEnc eb (listScanMap step st ys)).length + (es stEnd).length ≤ B ∧
        RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (.loop (fun v => v.1.2.2.1) bodyStep)
          ⟨((none, none, (listBitEnc ea ys).head?.isSome, ()), none),
            combineFamStk subs
              (fun k => match k with | .kIn => listBitEnc ea ys | .kSt => es st | .kAcc => acc | _ => [])
              (emptyFamStk subs)⟩
          (listScanTime step stepTime0 st ys + 1) 0 B
          ⟨((none, none, false, ()), none),
            combineFamStk subs
              (fun k => match k with | .kSt => es stEnd | .kAcc => (listBitEnc eb (listScanMap step st ys)).reverse ++ acc | _ => [])
              (emptyFamStk subs)⟩ := by
    intro ys
    induction ys with
    | nil =>
      intro st acc hB
      refine ⟨st, by simp [listScanTime], by simp [listScanMap, listBitEnc] at hB ⊢; omega, ?_⟩
      have hws0 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut)
          (⟨((none, none, false, ()), none),
            combineFamStk subs
              (fun k => match k with | .kIn => [] | .kSt => es st | .kAcc => acc | _ => [])
              (emptyFamStk subs)⟩ : Store (FamΓ scanΓ subs) (Famσ (Genσ Unit) subs)) ≤ B := by
        rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_host]
        simp [listScanMap, listBitEnc] at hB ⊢; omega
      refine runsWithin_congr_end ((RunsWithin.loop_false (f := fun v : Famσ (Genσ Unit) subs => v.1.2.2.1)
        (by simp [listBitEnc])).mono le_rfl le_rfl (by simpa [listBitEnc] using hws0)) ?_
      refine (Store.mk.injEq ..).mpr ⟨by simp [listBitEnc], ?_⟩
      funext j; rcases j with k | ⟨⟨⟩, k⟩
      · cases k <;> simp [combineFamStk, listScanMap, listBitEnc]
      · rfl
    | cons x rest ih =>
      intro st acc hB
      have hhx : (listBitEnc ea (x :: rest)).head?.isSome = true := by
        cases h : ea x <;> simp [listBitEnc, doubleBits, h]
      rw [hhx]
      set r := step (st, x)
      set st' := r.1
      set y := r.2
      have hout_len : (listBitEnc eb (listScanMap step st (x :: rest))).length =
          2 * (eb y).length + 2 + (listBitEnc eb (listScanMap step st' rest)).length := by
        simp only [listScanMap, r, st', y, listBitEnc_length_cons]
      have hsp_ge : stepSpace (st, x) ≤ listScanSpace step stepSpace st (x :: rest) := by
        simp only [listScanSpace]; exact le_max_left _ _
      have hsp_rest : listScanSpace step stepSpace st' rest ≤ listScanSpace step stepSpace st (x :: rest) := by
        simp only [listScanSpace, r, st']; exact le_max_right _ _
      have hst'_le : 2 * (es st').length + 2 ≤ stepSpace (st, x) := by
        dsimp only [stepSpace, st', r]; omega
      have hB_sp : acc.length + 2 * (eb y).length + 2 +
          M_step.spaceOf (st, x) + 4 * (es st).length + 2 * (ea x).length +
          4 * (es st').length + 2 * (eb y).length + 12 ≤ B := by
        have hmax : stepSpace (st, x) ≤
            max (2 * (es st).length + 2) (listScanSpace step stepSpace st (x :: rest)) :=
          le_trans hsp_ge (le_max_right _ _)
        have h1 : acc.length + (listBitEnc eb (listScanMap step st (x :: rest))).length +
            stepSpace (st, x) ≤ B := by omega
        have h2 : stepSpace (st, x) = M_step.spaceOf (st, x) + 4 * (es st).length + 2 * (ea x).length +
            4 * (es st').length + 2 * (eb y).length + 12 := rfl
        omega
      -- Step 1: host `prepInput` builds `(pairBitEnc es ea (st, x)).reverse` on `kTmp`
      let h0 : ScanK → List Bool := fun k => match k with
        | .kIn => listBitEnc ea (x :: rest) | .kSt => es st | .kAcc => acc | _ => []
      let h1 : ScanK → List Bool := fun k => match k with
        | .kIn => listBitEnc ea rest | .kTmp => (pairBitEnc es ea (st, x)).reverse | .kAcc => acc | _ => []
      have rPrepHost : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) prepInput
          ⟨(none, none, true, ()), h0⟩ (2 * (es st).length + 6 * (ea x).length + 11) 0 B
          ⟨(none, none, false, ()), h1⟩ := by
        have p0 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act setT)
            ⟨(none, none, true, ()), h0⟩ 1 0 B ⟨(none, none, true, ()), h0⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_host]; simp [h0]; omega)
            (by dsimp only [setT, Action.run]; rw [hws_host]; simp [h0]; omega)
        have p1 := dblPushLoop_spec ScanK.kIn ScanK.kOut ScanK.kSt ScanK.kTmp (by decide)
          (fun _ => popInitSt) none () h0 (es st) [] rfl rfl B
          (by rw [hws_host]; simp [h0]; dsimp only [stepSpace] at hsp_ge; omega)
        simp only [List.append_nil] at p1
        let ha := Function.update (Function.update h0 ScanK.kSt []) ScanK.kTmp (doubleBits (es st)).reverse
        let hb := Function.update ha ScanK.kTmp (false :: true :: (doubleBits (es st)).reverse)
        have p2 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act pushDelimTmp)
            ⟨(none, none, false, ()), ha⟩ 1 0 B ⟨(none, none, true, ()), hb⟩ := by
          have hrun : pushDelimTmp.run ⟨(none, none, false, ()), ha⟩ = ⟨(none, none, true, ()), hb⟩ := by
            dsimp only [pushDelimTmp, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [hb, ha, h0, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le pushDelimTmp _
            (by rw [hws_host]; simp [ha, h0, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)
            (by rw [hrun, hws_host]; simp [hb, ha, h0, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)) hrun
        have p3 := popDelimLoop_spec ScanK.kIn ScanK.kOut ScanK.kIn ScanK.kTmp (by decide)
          (fun _ => popInitSt) () hb (ea x) (listBitEnc ea rest) (false :: true :: (doubleBits (es st)).reverse)
          (by simp [hb, ha, h0, listBitEnc, List.append_assoc]) (by simp [hb]) B
          (by rw [hws_host]; simp [hb, ha, h0, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)
        refine runsWithin_congr_end ((p0.seq (p1.seq (p2.seq p3))).mono (by omega) (by simp) (by simp)) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [h1, hb, ha, h0, pairBitEnc, List.reverse_append, List.reverse_cons,
          List.append_assoc, Function.update]
      have rPrep := liftFamProg_runsWithin subs (body := fun _ => prog) rPrepHost
      -- Step 2: transfer `kTmp -> M_step.tm.k₀`
      set encIn := (pairBitEnc es ea (st, x)).map M_step.inputAlphabet.invFun
      set encOut := (pairBitEnc es eb (st', y)).map M_step.outputAlphabet.invFun
      let hEmpty : ScanK → List Bool := fun k => match k with | .kIn => listBitEnc ea rest | .kAcc => acc | _ => []
      let sSubIn : Store (FamΓ scanΓ subs) (Famσ (Genσ Unit) subs) :=
        ⟨((none, none, false, ()), none), combineFamStk subs hEmpty
          (Function.update (emptyFamStk subs) () (initList M_step.tm encIn).stk)⟩
      have rToSub : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inl ScanK.kTmp) (.inr ⟨(), M_step.tm.k₀⟩) M_step.inputAlphabet.invFun slHost)
          ⟨((none, none, false, ()), none), combineFamStk subs h1 (emptyFamStk subs)⟩
          (2 * (pairBitEnc es ea (st, x)).length + 2) 0 B sSubIn := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut) (body := fun _ => prog)
          (.inl ScanK.kTmp) (.inr ⟨(), M_step.tm.k₀⟩) Sum.inl_ne_inr M_step.inputAlphabet.invFun slHost
          ⟨((none, none, false, ()), none), combineFamStk subs h1 (emptyFamStk subs)⟩
        have hcond : ((Sum.inl ScanK.kTmp : FamK ScanK subs) ≠ .inl ScanK.kIn ∧
            (Sum.inl ScanK.kTmp : FamK ScanK subs) ≠ .inl ScanK.kOut) ∨
            (Sum.inr ⟨(), M_step.tm.k₀⟩ : FamK ScanK subs) = .inl ScanK.kIn ∨
            (Sum.inr ⟨(), M_step.tm.k₀⟩ : FamK ScanK subs) = .inl ScanK.kOut :=
          .inl ⟨fun e => ScanK.noConfusion (Sum.inl.inj e), fun e => ScanK.noConfusion (Sum.inl.inj e)⟩
        have hws1 : storeWorkSpace (.inl ScanK.kIn) (.inl ScanK.kOut)
            (⟨((none, none, false, ()), none), combineFamStk subs h1 (emptyFamStk subs)⟩ :
              Store (FamΓ scanΓ subs) (Famσ (Genσ Unit) subs)) ≤ B := by
          rw [storeWorkSpace_combineFam, totalFamSpace_empty, add_zero, hws_host]
          simp [h1, pairBitEnc_length]; omega
        have hlen1 : ((combineFamStk subs h1 (emptyFamStk subs)) (.inl ScanK.kTmp)).length =
            (pairBitEnc es ea (st, x)).length := by simp [combineFamStk, h1]
        simp only [hcond, ↓reduceIte, add_zero, hlen1] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl hws1) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [combineFamStk, hEmpty, h1, Function.update]
        · by_cases hk : k = M_step.tm.k₀
          · subst k; simp [combineFamStk, emptyFamStk, initList, encIn, h1, Function.update, ← List.map_reverse, List.reverse_reverse]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK ScanK subs) ≠ .inr ⟨(), M_step.tm.k₀⟩ := fun e =>
              hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj e)).2)
            simp [combineFamStk, emptyFamStk, initList, Function.update, hk, hne]
      -- Step 3: run `M_step` via `runFamilyProg_spec`
      let sSubOut : Store (FamΓ scanΓ subs) (Famσ (Genσ Unit) subs) :=
        ⟨((none, none, false, ()), none), combineFamStk subs hEmpty
          (Function.update (emptyFamStk subs) () (haltList M_step.tm encOut).stk)⟩
      rcases M_step.runs (st, x) with ⟨hM, hspM⟩
      have rRunSub : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (runFamilyProg subs ()) sSubIn (2 * M_step.timeOf (st, x) + 2) 0 B sSubOut := by
        have hr := runFamilyProg_spec (K := ScanK) (Γ := scanΓ) (σ := Genσ Unit)
          subs () ScanK.kIn ScanK.kOut (fun _ => prog) (none, none, false, ()) hEmpty hM hspM
        have hwsE : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, none, false, ()), hEmpty⟩ : Store scanΓ (Genσ Unit)) +
            M_step.spaceOf (st, x) ≤ B := by
          rw [hws_host]; simp [hEmpty]; dsimp only [stepSpace] at hsp_ge; omega
        exact hr.mono le_rfl le_rfl hwsE
      -- Step 4: transfer `M_step.tm.k₁ -> kTmp`
      let h2 : ScanK → List Bool := fun k => match k with
        | .kIn => listBitEnc ea rest | .kTmp => (pairBitEnc es eb (st', y)).reverse | .kAcc => acc | _ => []
      have rFromSub : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
          (transferMapStackProg (.inr ⟨(), M_step.tm.k₁⟩) (.inl ScanK.kTmp) M_step.outputAlphabet slSubOut)
          sSubOut (2 * (pairBitEnc es eb (st', y)).length + 2) 0 B
          ⟨((none, none, false, ()), none), combineFamStk subs h2 (emptyFamStk subs)⟩ := by
        have hr := transferMapStackProg_spec (k₀ := .inl ScanK.kIn) (k₁ := .inl ScanK.kOut) (body := fun _ => prog)
          (.inr ⟨(), M_step.tm.k₁⟩) (.inl ScanK.kTmp) Sum.inr_ne_inl M_step.outputAlphabet slSubOut sSubOut
        have hcond : ((Sum.inr ⟨(), M_step.tm.k₁⟩ : FamK ScanK subs) ≠ .inl ScanK.kIn ∧
            (Sum.inr ⟨(), M_step.tm.k₁⟩ : FamK ScanK subs) ≠ .inl ScanK.kOut) ∨
            (Sum.inl ScanK.kTmp : FamK ScanK subs) = .inl ScanK.kIn ∨
            (Sum.inl ScanK.kTmp : FamK ScanK subs) = .inl ScanK.kOut :=
          .inl ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
        have hlen2 : (sSubOut.stk (.inr ⟨(), M_step.tm.k₁⟩)).length = (pairBitEnc es eb (st', y)).length := by
          change ((Function.update (emptyFamStk subs) () (haltList M_step.tm encOut).stk) () M_step.tm.k₁).length = _
          simp [haltList, encOut]
        simp only [hcond, ↓reduceIte, add_zero, hlen2] at hr
        refine runsWithin_congr_end (hr.mono le_rfl le_rfl rRunSub.end_le_space) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [sSubOut, combineFamStk, hEmpty, h2, haltList, encOut, Function.update, Equiv.invFun_as_coe]
        · by_cases hk : k = M_step.tm.k₁
          · subst k; simp [combineFamStk, emptyFamStk, Function.update]
          · have hne : (Sum.inr ⟨(), k⟩ : FamK ScanK subs) ≠ .inr ⟨(), M_step.tm.k₁⟩ := fun e =>
              hk (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj e)).2)
            simp [sSubOut, combineFamStk, emptyFamStk, haltList, Function.update, hk, hne]
      -- Step 5: host `unpackOutput` extracts `es st' -> kSt` and appends `eb y` to `kAcc`
      let accNext : List Bool := false :: true :: ((doubleBits (eb y)).reverse ++ acc)
      let h3 : ScanK → List Bool := fun k => match k with
        | .kIn => listBitEnc ea rest | .kSt => es st' | .kAcc => accNext | _ => []
      have rUnpackHost : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) unpackOutput
          ⟨(none, none, false, ()), h2⟩
          (2 * (pairBitEnc es eb (st', y)).length + 8 * (es st').length + 2 * (eb y).length + 17) 0 B
          ⟨(none, none, (listBitEnc ea rest).head?.isSome, ()), h3⟩ := by
        let ha : ScanK → List Bool := fun k => match k with
          | .kIn => listBitEnc ea rest | .kBuf => pairBitEnc es eb (st', y) | .kAcc => acc | _ => []
        have u1 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt)
            (transferMapStackProg ScanK.kTmp ScanK.kBuf _root_.id genSl)
            ⟨(none, none, false, ()), h2⟩ (2 * (pairBitEnc es eb (st', y)).length + 2) 0 B
            ⟨(none, none, false, ()), ha⟩ := by
          have hr := transferMapStackProg_spec (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) (body := fun _ => popInitSt)
            ScanK.kTmp ScanK.kBuf (by decide) _root_.id genSl (⟨(none, none, false, ()), h2⟩ : Store scanΓ (Genσ Unit))
          have hws2 : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, none, false, ()), h2⟩ : Store scanΓ (Genσ Unit)) ≤ B := by
            rw [hws_host]; simp [h2, pairBitEnc_length]; dsimp only [stepSpace] at hsp_ge; omega
          refine runsWithin_congr_end (hr.mono (by simp [h2]) le_rfl (by simp [hws2])) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [ha, h2, Function.update]
        have u2a : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act setT)
            ⟨(none, none, false, ()), ha⟩ 1 0 B ⟨(none, none, true, ()), ha⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_host]; simp [ha, pairBitEnc_length]; dsimp only [stepSpace] at hsp_ge; omega)
            (by dsimp only [setT, Action.run]; rw [hws_host]; simp [ha, pairBitEnc_length]; dsimp only [stepSpace] at hsp_ge; omega)
        have u2b := popDelimLoop_spec ScanK.kIn ScanK.kOut ScanK.kBuf ScanK.kTmp (by decide)
          (fun _ => popInitSt) () ha (es st') (eb y) []
          (by simp [ha, pairBitEnc, List.append_assoc]) rfl B
          (by rw [hws_host]; simp [ha, pairBitEnc_length]; dsimp only [stepSpace] at hsp_ge; omega)
        simp only [List.append_nil] at u2b
        let hb := Function.update (Function.update ha ScanK.kBuf (eb y)) ScanK.kTmp (es st').reverse
        let hc : ScanK → List Bool := fun k => match k with
          | .kIn => listBitEnc ea rest | .kSt => es st' | .kBuf => eb y | .kAcc => acc | _ => []
        have u3 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt)
            (transferMapStackProg ScanK.kTmp ScanK.kSt _root_.id genSl)
            ⟨(none, none, false, ()), hb⟩ (2 * (es st').length + 2) 0 B ⟨(none, none, false, ()), hc⟩ := by
          have hr := transferMapStackProg_spec (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) (body := fun _ => popInitSt)
            ScanK.kTmp ScanK.kSt (by decide) _root_.id genSl (⟨(none, none, false, ()), hb⟩ : Store scanΓ (Genσ Unit))
          have hwsb : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, none, false, ()), hb⟩ : Store scanΓ (Genσ Unit)) ≤ B := by
            rw [hws_host]; simp [hb, ha]; dsimp only [stepSpace] at hsp_ge; omega
          refine runsWithin_congr_end (hr.mono (by simp [hb]) le_rfl (by simp [hwsb])) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
          funext k; cases k <;> simp [hc, hb, ha, Function.update]
        have u4a : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act setT)
            ⟨(none, none, false, ()), hc⟩ 1 0 B ⟨(none, none, true, ()), hc⟩ :=
          RunsWithin.act_le setT _ (by rw [hws_host]; simp [hc]; dsimp only [stepSpace] at hsp_ge; omega)
            (by dsimp only [setT, Action.run]; rw [hws_host]; simp [hc]; dsimp only [stepSpace] at hsp_ge; omega)
        have u4b := dblPushLoop_spec ScanK.kIn ScanK.kOut ScanK.kBuf ScanK.kAcc (by decide)
          (fun _ => popInitSt) none () hc (eb y) acc rfl rfl B
          (by rw [hws_host]; simp [hc]; dsimp only [stepSpace] at hsp_ge; omega)
        let hd := Function.update (Function.update hc ScanK.kBuf []) ScanK.kAcc ((doubleBits (eb y)).reverse ++ acc)
        have u5 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act pushEndAcc)
            ⟨(none, none, false, ()), hd⟩ 1 0 B ⟨(none, none, false, ()), h3⟩ := by
          have hrun : pushEndAcc.run ⟨(none, none, false, ()), hd⟩ = ⟨(none, none, false, ()), h3⟩ := by
            dsimp only [pushEndAcc, Action.run]
            refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
            funext k; cases k <;> simp [h3, hd, hc, accNext, Function.update]
          exact runsWithin_congr_end (RunsWithin.act_le pushEndAcc _
            (by rw [hws_host]; simp [hd, hc, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)
            (by rw [hrun, hws_host]; simp [h3, accNext, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)) hrun
        have u6 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act chkIn)
            ⟨(none, none, false, ()), h3⟩ 1 0 B ⟨(none, none, (listBitEnc ea rest).head?.isSome, ()), h3⟩ :=
          RunsWithin.act_le chkIn _
            (by rw [hws_host]; simp [h3, accNext, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)
            (by dsimp only [chkIn, Action.run]; rw [hws_host]; simp [h3, accNext, doubleBits_length]; dsimp only [stepSpace] at hsp_ge; omega)
        exact (u1.seq (u2a.seq (u2b.seq (u3.seq (u4a.seq (u4b.seq (u5.seq u6))))))).mono
          (by omega) (by simp) (by simp)
      have rUnpack := liftFamProg_runsWithin subs (body := fun _ => prog) rUnpackHost
      have haccNext_len : accNext.length = acc.length + 2 * (eb y).length + 2 := by
        simp [accNext, doubleBits_length]; omega
      obtain ⟨stEnd, hstEnd_t, hstEnd_sp, rRest⟩ := ih st' accNext (by omega)
      refine ⟨stEnd, ?_, ?_, ?_⟩
      · change 2 * (es stEnd).length ≤ 2 * (es st).length +
            (2 * (es st').length + listScanTime step (fun q => 2 * (es (step q).1).length) st' rest)
        omega
      · omega
      · have rBody := rPrep.seq (rToSub.seq (rRunSub.seq (rFromSub.seq rUnpack)))
        have hstep_t : (2 * (es st).length + 6 * (ea x).length + 11) +
            (2 * (pairBitEnc es ea (st, x)).length + 2) + (2 * M_step.timeOf (st, x) + 2) +
            (2 * (pairBitEnc es eb (st', y)).length + 2) +
            (2 * (pairBitEnc es eb (st', y)).length + 8 * (es st').length + 2 * (eb y).length + 17) + 2 ≤
            stepTime0 (st, x) := by
          simp only [stepTime0, pairBitEnc_length, st', y, r]; omega
        refine runsWithin_congr_end ((RunsWithin.loop_true (f := fun v => v.1.2.2.1) rfl rBody rRest).mono
          (by change _ ≤ stepTime0 (st, x) + listScanTime step stepTime0 st' rest + 1; omega)
          (by simp only [max_self, le_rfl]) (by simp only [max_self, le_rfl])) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; rcases j with k | ⟨⟨⟩, k⟩
        · cases k <;> simp [combineFamStk, listScanMap, r, st', y, listBitEnc, accNext,
            List.reverse_append, List.reverse_cons, List.append_assoc]
        · rfl
  -- Initial pop + loop + final drain & output transfer
  let hInit0 : ScanK → List Bool := fun k =>
    if k = ScanK.kIn then pairBitEnc es (listBitEnc ea) (st0, xs) else []
  have hs0 : initStore (.inl ScanK.kIn) (((none, none, false, ()), none) : Famσ (Genσ Unit) subs)
      ((pairBitEnc es (listBitEnc ea) (st0, xs)).map (Equiv.refl Bool)) =
      ⟨((none, none, false, ()), none), combineFamStk subs hInit0 (emptyFamStk subs)⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [combineFamStk, hInit0]
    · simp [combineFamStk, emptyFamStk]
  rw [hs0]
  let hInit1 : ScanK → List Bool := fun k => match k with
    | .kIn => listBitEnc ea xs | .kSt => es st0 | _ => []
  have rInitHost : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) popInitSt
      ⟨(none, none, false, ()), hInit0⟩ (8 * (es st0).length + 10) 0 B
      ⟨(none, none, (listBitEnc ea xs).head?.isSome, ()), hInit1⟩ := by
    have i0 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act setT)
        ⟨(none, none, false, ()), hInit0⟩ 1 0 B ⟨(none, none, true, ()), hInit0⟩ :=
      RunsWithin.act_le setT _ (by rw [hws_host]; simp [hInit0])
        (by dsimp only [setT, Action.run]; rw [hws_host]; simp [hInit0])
    have i1 := popDelimLoop_spec ScanK.kIn ScanK.kOut ScanK.kIn ScanK.kTmp (by decide)
      (fun _ => popInitSt) () hInit0 (es st0) (listBitEnc ea xs) []
      (by simp [hInit0, pairBitEnc, List.append_assoc]) rfl B (by rw [hws_host]; simp [hInit0]; omega)
    simp only [List.append_nil] at i1
    let ha := Function.update (Function.update hInit0 ScanK.kIn (listBitEnc ea xs)) ScanK.kTmp (es st0).reverse
    have i2 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt)
        (transferMapStackProg ScanK.kTmp ScanK.kSt _root_.id genSl)
        ⟨(none, none, false, ()), ha⟩ (2 * (es st0).length + 2) 0 B ⟨(none, none, false, ()), hInit1⟩ := by
      have hr := transferMapStackProg_spec (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) (body := fun _ => popInitSt)
        ScanK.kTmp ScanK.kSt (by decide) _root_.id genSl (⟨(none, none, false, ()), ha⟩ : Store scanΓ (Genσ Unit))
      have hwsa : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, none, false, ()), ha⟩ : Store scanΓ (Genσ Unit)) ≤ B := by
        rw [hws_host]; simp [ha, hInit0]; omega
      refine runsWithin_congr_end (hr.mono (by simp [ha]) le_rfl (by simp [hwsa])) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [hInit1, ha, hInit0, Function.update]
    have i3 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act chkIn)
        ⟨(none, none, false, ()), hInit1⟩ 1 0 B ⟨(none, none, (listBitEnc ea xs).head?.isSome, ()), hInit1⟩ :=
      RunsWithin.act_le chkIn _ (by rw [hws_host]; simp [hInit1]; omega)
        (by dsimp only [chkIn, Action.run]; rw [hws_host]; simp [hInit1]; omega)
    exact (i0.seq (i1.seq (i2.seq i3))).mono (by omega) (by simp) (by simp)
  have rInit := liftFamProg_runsWithin subs (body := fun _ => prog) rInitHost
  obtain ⟨stEnd, hstEnd_t, hstEnd_sp, rMain⟩ := hloop xs st0 [] (by simp [B])
  have hscan_split : listScanTime step stepTime0 st0 xs +
      listScanTime step (fun q => 2 * (es (step q).1).length) st0 xs =
      listScanTime step stepTime st0 xs := by
    have hadd : ∀ (ys : List α) (st : S),
        listScanTime step stepTime0 st ys + listScanTime step (fun q => 2 * (es (step q).1).length) st ys =
        listScanTime step stepTime st ys := by
      intro ys; induction ys with
      | nil => intro _; simp [listScanTime]
      | cons z zs ih =>
        intro st
        have hih := ih (step (st, z)).1
        have hpt : stepTime0 (st, z) + 2 * (es (step (st, z)).1).length = stepTime (st, z) := by
          dsimp only [stepTime0, stepTime]; omega
        change (stepTime0 (st, z) + listScanTime step stepTime0 (step (st, z)).1 zs) +
          (2 * (es (step (st, z)).1).length + listScanTime step (fun q => 2 * (es (step q).1).length) (step (st, z)).1 zs) =
          stepTime (st, z) + listScanTime step stepTime (step (st, z)).1 zs
        omega
    exact hadd xs st0
  let hEnd0 : ScanK → List Bool := fun k => match k with
    | .kSt => es stEnd | .kAcc => (listBitEnc eb (listScanMap step st0 xs)).reverse | _ => []
  have rMain' : RunsWithin (.inl ScanK.kIn) (.inl ScanK.kOut) (fun _ => prog)
      (.loop (fun v => v.1.2.2.1) bodyStep)
      ⟨((none, none, (listBitEnc ea xs).head?.isSome, ()), none), combineFamStk subs hInit1 (emptyFamStk subs)⟩
      (listScanTime step stepTime0 st0 xs + 1) 0 B
      ⟨((none, none, false, ()), none), combineFamStk subs hEnd0 (emptyFamStk subs)⟩ := by
    have h1eq : (fun k : ScanK => match k with | .kIn => listBitEnc ea xs | .kSt => es st0 | .kAcc => ([] : List Bool) | _ => []) = hInit1 := by
      funext k; cases k <;> rfl
    rw [h1eq] at rMain
    refine runsWithin_congr_end rMain ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext j; rcases j with k | ⟨⟨⟩, k⟩
    · cases k <;> simp [combineFamStk, hEnd0]
    · rfl
  let hEnd1 : ScanK → List Bool := fun k =>
    if k = ScanK.kOut then listBitEnc eb (listScanMap step st0 xs) else []
  have rFinHost : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) finishHost
      ⟨(none, none, false, ()), hEnd0⟩
      (2 * (es stEnd).length + 2 * (listBitEnc eb (listScanMap step st0 xs)).length + 6) 0 B
      ⟨(none, none, false, ()), hEnd1⟩ := by
    have hwsE0 : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, none, false, ()), hEnd0⟩ : Store scanΓ (Genσ Unit)) ≤ B := by
      rw [hws_host]; simp [hEnd0]; simp only [List.length_nil, zero_add] at hstEnd_sp; omega
    have f0 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt) (.act setT)
        ⟨(none, none, false, ()), hEnd0⟩ 1 0 B ⟨(none, none, true, ()), hEnd0⟩ :=
      RunsWithin.act_le setT _ hwsE0 hwsE0
    have f1 := drainLoop_spec ScanK.kIn ScanK.kOut ScanK.kSt (fun _ => popInitSt) none () hEnd0 (es stEnd) rfl B hwsE0
    let ha := Function.update hEnd0 ScanK.kSt []
    have f2 : RunsWithin ScanK.kIn ScanK.kOut (fun _ => popInitSt)
        (transferMapStackProg ScanK.kAcc ScanK.kOut _root_.id genSl)
        ⟨(none, none, false, ()), ha⟩ (2 * (listBitEnc eb (listScanMap step st0 xs)).length + 2) 0 B
        ⟨(none, none, false, ()), hEnd1⟩ := by
      have hr := transferMapStackProg_spec (k₀ := ScanK.kIn) (k₁ := ScanK.kOut) (body := fun _ => popInitSt)
        ScanK.kAcc ScanK.kOut (by decide) _root_.id genSl (⟨(none, none, false, ()), ha⟩ : Store scanΓ (Genσ Unit))
      have hwsa : storeWorkSpace ScanK.kIn ScanK.kOut (⟨(none, none, false, ()), ha⟩ : Store scanΓ (Genσ Unit)) ≤ B := by
        rw [hws_host]; simp [ha, hEnd0]; omega
      refine runsWithin_congr_end (hr.mono (by simp [ha, hEnd0]) le_rfl (by simp [hwsa])) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
      funext k; cases k <;> simp [hEnd1, ha, hEnd0, Function.update]
    exact (f0.seq (f1.seq f2)).mono (by omega) (by simp) (by simp)
  have rFin := liftFamProg_runsWithin subs (body := fun _ => prog) rFinHost
  have rAll := rInit.seq (rMain'.seq rFin)
  refine runsWithin_congr_end (rAll.mono (by dsimp only; omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
  funext j; rcases j with k | ⟨⟨⟩, k⟩
  · cases k <;> simp [combineFamStk, hEnd1]
  · simp [combineFamStk, emptyFamStk]

lemma tmListScanMap_timeOf_le {S α β : Type}
    (es : S → List Bool) (ea : α → List Bool) (eb : β → List Bool)
    (step : S × α → S × β)
    (M_step : TM2Spec (pairBitEnc es ea) (pairBitEnc es eb) step)
    (p : S × List α) :
    (tmListScanMap es ea eb step M_step).timeOf p ≤
      10 * (es p.1).length +
      listScanTime step (fun q => 2 * M_step.timeOf q + 6 * (es q.1).length + 8 * (ea q.2).length +
        18 * (es (step q).1).length + 6 * (eb (step q).2).length + 52) p.1 p.2 +
      2 * (listBitEnc eb (listScanMap step p.1 p.2)).length + 30 := le_rfl

lemma tmListScanMap_spaceOf_le {S α β : Type}
    (es : S → List Bool) (ea : α → List Bool) (eb : β → List Bool)
    (step : S × α → S × β)
    (M_step : TM2Spec (pairBitEnc es ea) (pairBitEnc es eb) step)
    (p : S × List α) :
    (tmListScanMap es ea eb step M_step).spaceOf p ≤
      2 * (listBitEnc eb (listScanMap step p.1 p.2)).length +
      (pairBitEnc es (listBitEnc ea) p).length +
      2 * (es p.1).length +
      listScanSpace step (fun q => M_step.spaceOf q + 4 * (es q.1).length + 2 * (ea q.2).length +
        4 * (es (step q).1).length + 2 * (eb (step q).2).length + 12) p.1 p.2 + 5 := by
  change (listBitEnc eb (listScanMap step p.1 p.2)).length +
    max (2 * (es p.1).length + 2)
      (listScanSpace step (fun q => M_step.spaceOf q + 4 * (es q.1).length + 2 * (ea q.2).length +
        4 * (es (step q).1).length + 2 * (eb (step q).2).length + 12) p.1 p.2) + 2 + 0 + 1 +
    (pairBitEnc es (listBitEnc ea) p).length +
    (listBitEnc eb (listScanMap step p.1 p.2)).length ≤ _
  omega

/-- Trivial empty-list encoding of `Unit`. -/
def unitBitEnc : Unit → List Bool := fun _ => []

private inductive UnitK | kIn | kOut deriving DecidableEq
private instance : Fintype UnitK where
  elems := {.kIn, .kOut}
  complete x := by cases x <;> simp

/-- `tmConstUnit ea`: drains input `ea x` and outputs `unitBitEnc () = []` in `O(|ea x|)` time and `O(1)` working space. -/
noncomputable def tmConstUnit {α : Type} (ea : α → List Bool) :
    TM2Spec ea unitBitEnc (fun _ => ()) := by
  let setT : Action (fun _ : UnitK => Bool) (Genσ Unit) :=
    .load (fun v => (none, none, true, v.2.2.2)) .done
  let prog : Prog Unit (fun _ : UnitK => Bool) (Genσ Unit) :=
    .seq (.act setT) (.loop (fun v => v.2.2.1) (.act (drainStep UnitK.kIn)))
  refine TM2Spec.of_stackProg
    (K := UnitK) (Γ := fun _ => Bool) (σ := Genσ Unit) (P := Unit)
    ea unitBitEnc (fun _ => ()) .kIn .kOut (none, none, false, ())
    (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, setT, drainStep, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, setT, drainStep, Prog.noPop, Action.noPop])
    (fun x => 2 * (ea x).length + 4) 0 (fun _ => 0) (fun x => ?_)
  have hws : ∀ (v : Genσ Unit) (stk : UnitK → List Bool),
      storeWorkSpace UnitK.kIn UnitK.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ Unit)) = 0 := by
    intro v stk; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : UnitK => k ≠ UnitK.kIn ∧ k ≠ UnitK.kOut)) = ∅ := by
      ext k; cases k <;> simp
    rw [hf]; simp
  let stk0 : UnitK → List Bool := fun k => if k = UnitK.kIn then ea x else []
  have hs0 : initStore UnitK.kIn ((none, none, false, ()) : Genσ Unit) ((ea x).map (Equiv.refl Bool)) =
      ⟨(none, none, false, ()), stk0⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [stk0]
  rw [hs0]
  have r0 : RunsWithin UnitK.kIn UnitK.kOut (fun _ => prog) (.act setT)
      ⟨(none, none, false, ()), stk0⟩ 1 0 0 ⟨(none, none, true, ()), stk0⟩ :=
    RunsWithin.act_le setT _ (by rw [hws]) (by rw [hws])
  have r1 := drainLoop_spec UnitK.kIn UnitK.kOut UnitK.kIn (fun _ => prog) none () stk0 (ea x) rfl 0 (by rw [hws])
  refine runsWithin_congr_end ((r0.seq r1).mono (by omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
  funext k; cases k <;> simp [unitBitEnc, stk0, Function.update]

/-- Helper to rewrite the computed function of a `TM2Spec` along a pointwise equality without
changing `timeOf` or `spaceOf`. -/
noncomputable def tmSpecCongr {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (M : TM2Spec ea eb f) (h : ∀ a, f a = g a) : TM2Spec ea eb g :=
  { tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    timeOf := M.timeOf
    spaceOf := M.spaceOf
    runs := fun a => by rw [← h a]; exact M.runs a }

lemma tmSpecCongr_timeOf {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (M : TM2Spec ea eb f) (h : ∀ a, f a = g a) (a : α) :
    (tmSpecCongr M h).timeOf a = M.timeOf a := rfl

lemma tmSpecCongr_spaceOf {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited αΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → β}
    (M : TM2Spec ea eb f) (h : ∀ a, f a = g a) (a : α) :
    (tmSpecCongr M h).spaceOf a = M.spaceOf a := rfl

/-- **`tmListMap`:** Maps a `TM2Spec` function `M_f` across every element of a list in one pass
with exact space preservation. -/
noncomputable def tmListMap {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (M_f : TM2Spec ea eb f) :
    TM2Spec (listBitEnc ea) (listBitEnc eb) (List.map f) :=
  let stepM : TM2Spec (pairBitEnc unitBitEnc ea) (pairBitEnc unitBitEnc eb) (fun p => (p.1, f p.2)) :=
    TM2Spec.pair (TM2Spec.fst unitBitEnc ea) (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f)
  let raw := TM2Spec.comp
    (TM2Spec.pair (TM2Spec.const (listBitEnc ea) unitBitEnc ()) (TM2Spec.id (listBitEnc ea)))
    (tmListScanMap unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM)
  tmSpecCongr raw (fun xs => listScanMap_const (fun _ => f) () xs)

lemma tmListMap_timeOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (M_f : TM2Spec ea eb f) (xs : List α)
    (T : ℕ) (hT : ∀ x ∈ xs, M_f.timeOf x + (ea x).length + (eb (f x)).length ≤ T) :
    (tmListMap ea eb f M_f).timeOf xs ≤
      1100 * xs.length * (T + 1) + 80 * (listBitEnc ea xs).length + 40 * (listBitEnc eb (xs.map f)).length + 300 := by
  dsimp only [tmListMap, tmSpecCongr]
  have hmap : listScanMap (fun p : Unit × α => (p.1, f p.2)) () xs = xs.map f :=
    listScanMap_const (fun _ => f) () xs
  let stepM : TM2Spec (pairBitEnc unitBitEnc ea) (pairBitEnc unitBitEnc eb) (fun p => (p.1, f p.2)) :=
    TM2Spec.pair (TM2Spec.fst unitBitEnc ea) (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f)
  have hstepM_t : ∀ (u : Unit) (x : α), x ∈ xs →
      2 * stepM.timeOf (u, x) + 6 * (unitBitEnc u).length + 8 * (ea x).length +
        18 * (unitBitEnc u).length + 6 * (eb (f x)).length + 52 ≤ 500 * (T + 1) := by
    intro u x hx
    have hTx := hT x hx
    have hf : (TM2Spec.fst unitBitEnc ea).timeOf (u, x) ≤ 4 * (ea x).length + 20 := by
      rw [tm2Spec_fst_timeOf]; simp [unitBitEnc]; omega
    have hs : (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f).timeOf (u, x) ≤
        2 * M_f.timeOf x + 20 * (ea x).length + 12 * (eb (f x)).length + 60 := by
      apply comp_time_bound; dsimp only
      rw [tm2Spec_snd_timeOf]; simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega
    have hp : stepM.timeOf (u, x) ≤
        4 * M_f.timeOf x + 80 * (ea x).length + 40 * (eb (f x)).length + 220 := by
      dsimp only [stepM]
      apply pair_time_bound; dsimp only
      simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega
    simp only [unitBitEnc, List.length_nil]; omega
  have hscan : (tmListScanMap unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM).timeOf ((), xs) ≤
      xs.length * (500 * (T + 1)) + 2 * (listBitEnc eb (xs.map f)).length + 30 := by
    have h1 := tmListScanMap_timeOf_le unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM ((), xs)
    have h2 : listScanTime (fun p : Unit × α => (p.1, f p.2))
        (fun q => 2 * stepM.timeOf q + 6 * (unitBitEnc q.1).length + 8 * (ea q.2).length +
          18 * (unitBitEnc (q.1, f q.2).1).length + 6 * (eb (q.1, f q.2).2).length + 52) () xs ≤
        xs.length * (500 * (T + 1)) :=
      listScanTime_le_of_uniform _ _ (fun _ => True) (500 * (T + 1)) () xs trivial
        (fun u x _ hx => ⟨hstepM_t u x hx, trivial⟩)
    dsimp only at h1 h2; rw [hmap] at h1
    have hu : (unitBitEnc ()).length = 0 := rfl
    rw [hu] at h1
    omega
  have hpair : (TM2Spec.pair (TM2Spec.const (listBitEnc ea) unitBitEnc ()) (TM2Spec.id (listBitEnc ea))).timeOf xs ≤
      30 * (listBitEnc ea xs).length + 60 := by
    apply pair_time_bound
    rw [tm2Spec_const_timeOf, tm2Spec_id_timeOf]; simp only [unitBitEnc, List.length_nil]; omega
  apply comp_time_bound
  dsimp only
  rw [hmap]
  simp only [pairBitEnc_length, unitBitEnc, List.length_nil]
  have hmul : xs.length * (500 * (T + 1)) = 500 * (xs.length * (T + 1)) := by ring
  have hmul2 : 1100 * xs.length * (T + 1) = 1100 * (xs.length * (T + 1)) := by ring
  dsimp only [stepM] at hscan
  rw [hmul] at hscan
  omega

lemma tmListMap_spaceOf_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (M_f : TM2Spec ea eb f) (xs : List α)
    (S : ℕ) (hS : ∀ x ∈ xs, M_f.spaceOf x + (ea x).length + (eb (f x)).length ≤ S) :
    (tmListMap ea eb f M_f).spaceOf xs ≤
      16 * S + 16 * (listBitEnc ea xs).length + 16 * (listBitEnc eb (xs.map f)).length + 200 := by
  dsimp only [tmListMap, tmSpecCongr]
  have hmap : listScanMap (fun p : Unit × α => (p.1, f p.2)) () xs = xs.map f :=
    listScanMap_const (fun _ => f) () xs
  let stepM : TM2Spec (pairBitEnc unitBitEnc ea) (pairBitEnc unitBitEnc eb) (fun p => (p.1, f p.2)) :=
    TM2Spec.pair (TM2Spec.fst unitBitEnc ea) (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f)
  have hstepM_s : ∀ (u : Unit) (x : α), x ∈ xs →
      stepM.spaceOf (u, x) + 4 * (unitBitEnc u).length + 2 * (ea x).length +
        4 * (unitBitEnc u).length + 2 * (eb (f x)).length + 12 ≤ 16 * S + 80 := by
    intro u x hx
    have hSx := hS x hx
    have hf : (TM2Spec.fst unitBitEnc ea).spaceOf (u, x) ≤ 2 * (ea x).length + 8 := by
      rw [tm2Spec_fst_spaceOf]; simp [unitBitEnc]; omega
    have hs : (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f).spaceOf (u, x) ≤
        M_f.spaceOf x + 6 * (ea x).length + 4 * (eb (f x)).length + 16 := by
      apply comp_space_bound; dsimp only
      rw [tm2Spec_snd_spaceOf]; simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega
    have hp : stepM.spaceOf (u, x) ≤
        M_f.spaceOf x + 12 * (ea x).length + 8 * (eb (f x)).length + 40 := by
      dsimp only [stepM]
      apply pair_space_bound; dsimp only
      simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega
    simp only [unitBitEnc, List.length_nil]; omega
  have hscan : (tmListScanMap unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM).spaceOf ((), xs) ≤
      2 * (listBitEnc eb (xs.map f)).length + (listBitEnc ea xs).length + 16 * S + 100 := by
    have h1 := tmListScanMap_spaceOf_le unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM ((), xs)
    have h2 : listScanSpace (fun p : Unit × α => (p.1, f p.2))
        (fun q => stepM.spaceOf q + 4 * (unitBitEnc q.1).length + 2 * (ea q.2).length +
          4 * (unitBitEnc (q.1, f q.2).1).length + 2 * (eb (q.1, f q.2).2).length + 12) () xs ≤ 16 * S + 80 :=
      listScanSpace_le_of_uniform _ _ (fun _ => True) (16 * S + 80) () xs trivial
        (fun u x _ hx => ⟨hstepM_s u x hx, trivial⟩)
    dsimp only at h1 h2; rw [hmap] at h1
    have hpe : (pairBitEnc unitBitEnc (listBitEnc ea) ((), xs)).length = (listBitEnc ea xs).length + 2 := by
      simp [pairBitEnc_length, unitBitEnc]; omega
    have hu : (unitBitEnc ()).length = 0 := rfl
    rw [hpe, hu] at h1
    omega
  have hpair : (TM2Spec.pair (TM2Spec.const (listBitEnc ea) unitBitEnc ()) (TM2Spec.id (listBitEnc ea))).spaceOf xs ≤
      10 * (listBitEnc ea xs).length + 20 := by
    apply pair_space_bound
    rw [tm2Spec_const_spaceOf, tm2Spec_id_spaceOf]; simp only [unitBitEnc, List.length_nil]; omega
  apply comp_space_bound
  dsimp only
  dsimp only [stepM] at hscan
  rw [hmap]
  simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega

/-! ### Signed Integer Primitives & Signed Polynomial Multiplication (`tmPolyMulIntSigned`) -/

lemma natEnc_head?_isSome (m : ℕ) : (natEnc m).head?.isSome = decide (m ≠ 0) := by
  cases h : natEnc m with
  | nil =>
    have hlen : (natEnc m).length = 0 := by simp [h]
    rw [natEnc_length, Nat.size_eq_zero] at hlen
    subst hlen; rfl
  | cons b bs =>
    have hlen : (natEnc m).length = bs.length + 1 := by simp [h]
    rw [natEnc_length] at hlen
    have hm : m ≠ 0 := by intro hm; subst hm; simp at hlen
    simp [hm]

/-- Reconstruct a signed integer from `(isNeg, magnitude)` (canonicalizing `-0` to `0`). -/
def signMagToInt (p : Bool × ℕ) : ℤ :=
  if p.1 && decide (p.2 ≠ 0) then -(p.2 : ℤ) else (p.2 : ℤ)

lemma signMagToInt_natAbs (p : Bool × ℕ) : (signMagToInt p).natAbs = p.2 := by
  unfold signMagToInt; split_ifs <;> simp

lemma signMagToInt_neg (p : Bool × ℕ) :
    decide (signMagToInt p < 0) = (p.1 && decide (p.2 ≠ 0)) := by
  rcases p with ⟨b, m⟩
  unfold signMagToInt
  cases b <;> by_cases hm : m = 0 <;> simp [hm]; omega

lemma signMagToInt_intBitEnc (p : Bool × ℕ) :
    intBitEnc (signMagToInt p) = (p.1 && decide (p.2 ≠ 0)) :: natEnc p.2 := by
  simp only [intBitEnc, signMagToInt_neg, signMagToInt_natAbs]

private inductive SM3K | kIn | kTmp | kOut deriving DecidableEq
private instance : Fintype SM3K where
  elems := {.kIn, .kTmp, .kOut}
  complete x := by cases x <;> simp

/-- `tmIntToSignMag`: splits `z : ℤ` into `(decide (z < 0), z.natAbs)` in linear time & space. -/
noncomputable def tmIntToSignMag :
    TM2Spec intBitEnc (pairBitEnc boolBitEnc natEnc) (fun z => (decide (z < 0), z.natAbs)) := by
  let popSignPush : Action (fun _ : SM3K => Bool) (Genσ Unit) :=
    .pop SM3K.kIn (fun v o => (o, none, false, v.2.2.2))
      (.push SM3K.kTmp (fun _ => false)
        (.push SM3K.kTmp (fun v => v.1.getD false)
          (.push SM3K.kTmp (fun _ => true)
            (.push SM3K.kTmp (fun _ => false)
              (.load (fun v => (none, none, false, v.2.2.2)) .done)))))
  let prog : Prog Unit (fun _ : SM3K => Bool) (Genσ Unit) :=
    .seq (.act popSignPush)
    (.seq (transferMapStackProg SM3K.kIn SM3K.kTmp _root_.id genSl)
          (transferMapStackProg SM3K.kTmp SM3K.kOut _root_.id genSl))
  refine TM2Spec.of_stackProg
    (K := SM3K) (Γ := fun _ => Bool) (σ := Genσ Unit) (P := Unit)
    intBitEnc (pairBitEnc boolBitEnc natEnc) (fun z => (decide (z < 0), z.natAbs))
    .kIn .kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, popSignPush, transferMapStackProg, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, popSignPush, transferMapStackProg, Prog.noPop, Action.noPop])
    (fun z => 4 * (intBitEnc z).length + 14) 0 (fun z => (intBitEnc z).length + 4) (fun z => ?_)
  have hws : ∀ (v : Genσ Unit) (stk : SM3K → List Bool),
      storeWorkSpace SM3K.kIn SM3K.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ Unit)) = (stk SM3K.kTmp).length := by
    intro v stk; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : SM3K => k ≠ SM3K.kIn ∧ k ≠ SM3K.kOut)) = {.kTmp} := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_singleton]
  set B : ℕ := (intBitEnc z).length + 4
  let stk0 : SM3K → List Bool := fun k => if k = SM3K.kIn then intBitEnc z else []
  let stk1 : SM3K → List Bool := fun k => match k with
    | .kIn => natEnc z.natAbs | .kTmp => [false, true, decide (z < 0), false] | _ => []
  let stk2 : SM3K → List Bool := fun k => match k with
    | .kTmp => (natEnc z.natAbs).reverse ++ [false, true, decide (z < 0), false] | _ => []
  have hs0 : initStore SM3K.kIn ((none, none, false, ()) : Genσ Unit) ((intBitEnc z).map (Equiv.refl Bool)) =
      ⟨(none, none, false, ()), stk0⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [stk0]
  rw [hs0]
  have r1 : RunsWithin SM3K.kIn SM3K.kOut (fun _ => prog) (.act popSignPush)
      ⟨(none, none, false, ()), stk0⟩ 1 0 B ⟨(none, none, false, ()), stk1⟩ := by
    have hrun : popSignPush.run ⟨(none, none, false, ()), stk0⟩ = ⟨(none, none, false, ()), stk1⟩ := by
      dsimp only [popSignPush, Action.run]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [stk1, stk0, intBitEnc, Function.update]
    exact runsWithin_congr_end (RunsWithin.act_le popSignPush _
      (by rw [hws]; simp [stk0]) (by rw [hrun, hws]; simp [stk1, B])) hrun
  have r2 : RunsWithin SM3K.kIn SM3K.kOut (fun _ => prog)
      (transferMapStackProg SM3K.kIn SM3K.kTmp _root_.id genSl)
      ⟨(none, none, false, ()), stk1⟩ (2 * (natEnc z.natAbs).length + 2) 0 B ⟨(none, none, false, ()), stk2⟩ := by
    have hr := transferMapStackProg_spec (k₀ := SM3K.kIn) (k₁ := SM3K.kOut) (body := fun _ => prog)
      SM3K.kIn SM3K.kTmp (by decide) _root_.id genSl (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit))
    have hws1 : storeWorkSpace SM3K.kIn SM3K.kOut (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit)) +
        (stk1 SM3K.kIn).length ≤ B := by
      rw [hws]; simp [stk1, B, intBitEnc_length]; omega
    refine runsWithin_congr_end (hr.mono (by simp [stk1]) le_rfl (by simp; exact hws1)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk2, stk1, Function.update]
  have r3 : RunsWithin SM3K.kIn SM3K.kOut (fun _ => prog)
      (transferMapStackProg SM3K.kTmp SM3K.kOut _root_.id genSl)
      ⟨(none, none, false, ()), stk2⟩ (2 * ((natEnc z.natAbs).length + 4) + 2) 0 B
      ⟨(none, none, false, ()), fun k => if k = SM3K.kOut then pairBitEnc boolBitEnc natEnc (decide (z < 0), z.natAbs) else []⟩ := by
    have hr := transferMapStackProg_spec (k₀ := SM3K.kIn) (k₁ := SM3K.kOut) (body := fun _ => prog)
      SM3K.kTmp SM3K.kOut (by decide) _root_.id genSl (⟨(none, none, false, ()), stk2⟩ : Store (fun _ => Bool) (Genσ Unit))
    have hws2 : storeWorkSpace SM3K.kIn SM3K.kOut (⟨(none, none, false, ()), stk2⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
      rw [hws]; simp [stk2, B, intBitEnc_length]
    refine runsWithin_congr_end (hr.mono (by simp [stk2]) le_rfl (by simp; exact hws2)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk2, pairBitEnc, boolBitEnc, doubleBits, Function.update]
  refine runsWithin_congr_end ((r1.seq (r2.seq r3)).mono (by simp [intBitEnc_length]; omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp

lemma tmIntToSignMag_timeOf_le (z : ℤ) :
    tmIntToSignMag.timeOf z ≤ 4 * (intBitEnc z).length + 16 := le_rfl

lemma tmIntToSignMag_spaceOf_le (z : ℤ) :
    tmIntToSignMag.spaceOf z ≤ 4 * (intBitEnc z).length + 10 := by
  change (intBitEnc z).length + 4 + 0 + 1 + (intBitEnc z).length +
    (pairBitEnc boolBitEnc natEnc (decide (z < 0), z.natAbs)).length ≤ _
  simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length]; omega

/-- `tmSignMagToInt`: packs `(isNeg, mag)` into canonical `intBitEnc (signMagToInt (isNeg, mag))`
in linear time and space. -/
noncomputable def tmSignMagToInt :
    TM2Spec (pairBitEnc boolBitEnc natEnc) intBitEnc signMagToInt := by
  -- Input is `false :: neg :: true :: false :: natEnc m`
  let readSign : Action (fun _ : SM3K => Bool) (Genσ Unit) :=
    .pop SM3K.kIn (fun v _ => v)
      (.pop SM3K.kIn (fun v o => (none, none, o.getD false, v.2.2.2))
        (.pop SM3K.kIn (fun v _ => v)
          (.pop SM3K.kIn (fun v _ => v)
            (.peek SM3K.kIn (fun v o => (none, none, v.2.2.1 && o.isSome, v.2.2.2))
              (.push SM3K.kTmp (fun v => v.2.2.1)
                (.load (fun v => (none, none, false, v.2.2.2)) .done))))))
  let prog : Prog Unit (fun _ : SM3K => Bool) (Genσ Unit) :=
    .seq (.act readSign)
    (.seq (transferMapStackProg SM3K.kIn SM3K.kTmp _root_.id genSl)
          (transferMapStackProg SM3K.kTmp SM3K.kOut _root_.id genSl))
  refine TM2Spec.of_stackProg
    (K := SM3K) (Γ := fun _ => Bool) (σ := Genσ Unit) (P := Unit)
    (pairBitEnc boolBitEnc natEnc) intBitEnc signMagToInt
    .kIn .kOut (none, none, false, ()) (Equiv.refl Bool) (Equiv.refl Bool) (fun _ => prog) ()
    (fun _ => by simp [prog, readSign, transferMapStackProg, Prog.noPush, Action.noPush])
    (fun _ => by simp [prog, readSign, transferMapStackProg, Prog.noPop, Action.noPop])
    (fun p => 4 * (pairBitEnc boolBitEnc natEnc p).length + 10) 0
    (fun p => (pairBitEnc boolBitEnc natEnc p).length + 2) (fun p => ?_)
  rcases p with ⟨neg, m⟩
  have hws : ∀ (v : Genσ Unit) (stk : SM3K → List Bool),
      storeWorkSpace SM3K.kIn SM3K.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ Unit)) = (stk SM3K.kTmp).length := by
    intro v stk; unfold storeWorkSpace
    have hf : (Finset.univ.filter (fun k : SM3K => k ≠ SM3K.kIn ∧ k ≠ SM3K.kOut)) = {.kTmp} := by
      ext k; cases k <;> simp
    rw [hf, Finset.sum_singleton]
  set B : ℕ := (pairBitEnc boolBitEnc natEnc (neg, m)).length + 2
  have hB_eq : B = (natEnc m).length + 6 := by simp [B, pairBitEnc_length, boolBitEnc]; omega
  let stk0 : SM3K → List Bool := fun k => if k = SM3K.kIn then pairBitEnc boolBitEnc natEnc (neg, m) else []
  let sgn : Bool := neg && decide (m ≠ 0)
  let stk1 : SM3K → List Bool := fun k => match k with | .kIn => natEnc m | .kTmp => [sgn] | _ => []
  let stk2 : SM3K → List Bool := fun k => match k with | .kTmp => (natEnc m).reverse ++ [sgn] | _ => []
  have hs0 : initStore SM3K.kIn ((none, none, false, ()) : Genσ Unit)
      ((pairBitEnc boolBitEnc natEnc (neg, m)).map (Equiv.refl Bool)) = ⟨(none, none, false, ()), stk0⟩ := by
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [stk0]
  rw [hs0]
  have r1 : RunsWithin SM3K.kIn SM3K.kOut (fun _ => prog) (.act readSign)
      ⟨(none, none, false, ()), stk0⟩ 1 0 B ⟨(none, none, false, ()), stk1⟩ := by
    have hrun : readSign.run ⟨(none, none, false, ()), stk0⟩ = ⟨(none, none, false, ()), stk1⟩ := by
      dsimp only [readSign, Action.run]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [stk1, stk0, sgn, pairBitEnc, boolBitEnc, doubleBits, natEnc_head?_isSome, Function.update]
    exact runsWithin_congr_end (RunsWithin.act_le readSign _
      (by rw [hws]; simp [stk0]) (by rw [hrun, hws]; simp [stk1, hB_eq])) hrun
  have r2 : RunsWithin SM3K.kIn SM3K.kOut (fun _ => prog)
      (transferMapStackProg SM3K.kIn SM3K.kTmp _root_.id genSl)
      ⟨(none, none, false, ()), stk1⟩ (2 * (natEnc m).length + 2) 0 B ⟨(none, none, false, ()), stk2⟩ := by
    have hr := transferMapStackProg_spec (k₀ := SM3K.kIn) (k₁ := SM3K.kOut) (body := fun _ => prog)
      SM3K.kIn SM3K.kTmp (by decide) _root_.id genSl (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit))
    have hws1 : storeWorkSpace SM3K.kIn SM3K.kOut (⟨(none, none, false, ()), stk1⟩ : Store (fun _ => Bool) (Genσ Unit)) +
        (stk1 SM3K.kIn).length ≤ B := by
      rw [hws]; simp [stk1, hB_eq]; omega
    refine runsWithin_congr_end (hr.mono (by simp [stk1]) le_rfl (by simp; exact hws1)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk2, stk1, Function.update]
  have r3 : RunsWithin SM3K.kIn SM3K.kOut (fun _ => prog)
      (transferMapStackProg SM3K.kTmp SM3K.kOut _root_.id genSl)
      ⟨(none, none, false, ()), stk2⟩ (2 * ((natEnc m).length + 1) + 2) 0 B
      ⟨(none, none, false, ()), fun k => if k = SM3K.kOut then intBitEnc (signMagToInt (neg, m)) else []⟩ := by
    have hr := transferMapStackProg_spec (k₀ := SM3K.kIn) (k₁ := SM3K.kOut) (body := fun _ => prog)
      SM3K.kTmp SM3K.kOut (by decide) _root_.id genSl (⟨(none, none, false, ()), stk2⟩ : Store (fun _ => Bool) (Genσ Unit))
    have hws2 : storeWorkSpace SM3K.kIn SM3K.kOut (⟨(none, none, false, ()), stk2⟩ : Store (fun _ => Bool) (Genσ Unit)) ≤ B := by
      rw [hws]; simp [stk2, hB_eq]
    refine runsWithin_congr_end (hr.mono (by simp [stk2]) le_rfl (by simp; exact hws2)) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk2, sgn, signMagToInt_intBitEnc, Function.update]
  refine runsWithin_congr_end ((r1.seq (r2.seq r3)).mono
    (by simp [pairBitEnc_length, boolBitEnc]; omega) (by simp) (by simp)) ?_
  refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp

lemma tmSignMagToInt_timeOf_le (p : Bool × ℕ) :
    tmSignMagToInt.timeOf p ≤ 4 * (natEnc p.2).length + 28 := by
  change 4 * (pairBitEnc boolBitEnc natEnc p).length + 10 + 2 ≤ _
  simp only [pairBitEnc_length, boolBitEnc, List.length_singleton]; omega

lemma tmSignMagToInt_spaceOf_le (p : Bool × ℕ) :
    tmSignMagToInt.spaceOf p ≤ 3 * (natEnc p.2).length + 16 := by
  change (pairBitEnc boolBitEnc natEnc p).length + 2 + 0 + 1 +
    (pairBitEnc boolBitEnc natEnc p).length + (intBitEnc (signMagToInt p)).length ≤ _
  simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length, signMagToInt_natAbs]; omega

lemma posPart_le_natAbs (z : ℤ) : posPart z ≤ z.natAbs := by
  unfold posPart; split_ifs <;> omega

lemma negPart_le_natAbs (z : ℤ) : negPart z ≤ z.natAbs := by
  unfold negPart; split_ifs <;> omega

noncomputable def tmPosPart : TM2Spec intBitEnc natEnc posPart :=
  let raw := TM2Spec.cond
    (TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc))
    (TM2Spec.const intBitEnc natEnc 0)
    (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc))
  tmSpecCongr raw (fun z => by dsimp only; unfold posPart; by_cases h : z < 0 <;> simp [h, not_le.mpr, show ¬ z < 0 → 0 ≤ z by omega])

lemma tmPosPart_timeOf_le (z : ℤ) :
    tmPosPart.timeOf z ≤ 120 * (intBitEnc z).length + 500 := by
  dsimp only [tmPosPart, tmSpecCongr]
  have hp : (TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc)).timeOf z ≤ 24 * (intBitEnc z).length + 110 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have h1 := tmIntToSignMag_timeOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  have ht : (TM2Spec.const intBitEnc natEnc 0).timeOf z ≤ 4 * (intBitEnc z).length + 10 := by
    rw [tm2Spec_const_timeOf]; omega
  have hf : (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc)).timeOf z ≤ 28 * (intBitEnc z).length + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have h1 := tmIntToSignMag_timeOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  apply cond_time_bound
  have h0 : (natEnc 0).length = 0 := by simp [natEnc_zero]
  have hm : (natEnc z.natAbs).length ≤ (intBitEnc z).length := by rw [intBitEnc_length]; omega
  split_ifs <;> omega

lemma tmPosPart_spaceOf_le (z : ℤ) :
    tmPosPart.spaceOf z ≤ 30 * (intBitEnc z).length + 70 := by
  dsimp only [tmPosPart, tmSpecCongr]
  have hp : (TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc)).spaceOf z ≤ 10 * (intBitEnc z).length + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have h1 := tmIntToSignMag_spaceOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  have ht : (TM2Spec.const intBitEnc natEnc 0).spaceOf z ≤ (intBitEnc z).length + 4 := by
    rw [tm2Spec_const_spaceOf]; simp [natEnc_zero]
  have hf : (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc)).spaceOf z ≤ 12 * (intBitEnc z).length + 34 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have h1 := tmIntToSignMag_spaceOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  apply cond_space_bound
  have h0 : (natEnc 0).length = 0 := by simp [natEnc_zero]
  have hm : (natEnc z.natAbs).length ≤ (intBitEnc z).length := by rw [intBitEnc_length]; omega
  split_ifs <;> omega

noncomputable def tmNegPart : TM2Spec intBitEnc natEnc negPart :=
  let raw := TM2Spec.cond
    (TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc))
    (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc))
    (TM2Spec.const intBitEnc natEnc 0)
  tmSpecCongr raw (fun z => by dsimp only; unfold negPart; by_cases h : z < 0 <;> simp [h])

lemma tmNegPart_timeOf_le (z : ℤ) :
    tmNegPart.timeOf z ≤ 120 * (intBitEnc z).length + 500 := by
  dsimp only [tmNegPart, tmSpecCongr]
  have hp : (TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc)).timeOf z ≤ 24 * (intBitEnc z).length + 110 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have h1 := tmIntToSignMag_timeOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  have ht : (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc)).timeOf z ≤ 28 * (intBitEnc z).length + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have h1 := tmIntToSignMag_timeOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  have hf : (TM2Spec.const intBitEnc natEnc 0).timeOf z ≤ 4 * (intBitEnc z).length + 10 := by
    rw [tm2Spec_const_timeOf]; omega
  apply cond_time_bound
  have h0 : (natEnc 0).length = 0 := by simp [natEnc_zero]
  have hm : (natEnc z.natAbs).length ≤ (intBitEnc z).length := by rw [intBitEnc_length]; omega
  split_ifs <;> omega

lemma tmNegPart_spaceOf_le (z : ℤ) :
    tmNegPart.spaceOf z ≤ 30 * (intBitEnc z).length + 70 := by
  dsimp only [tmNegPart, tmSpecCongr]
  have hp : (TM2Spec.comp tmIntToSignMag (TM2Spec.fst boolBitEnc natEnc)).spaceOf z ≤ 10 * (intBitEnc z).length + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have h1 := tmIntToSignMag_spaceOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  have ht : (TM2Spec.comp tmIntToSignMag (TM2Spec.snd boolBitEnc natEnc)).spaceOf z ≤ 12 * (intBitEnc z).length + 34 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have h1 := tmIntToSignMag_spaceOf_le z
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, intBitEnc_length] at h1 ⊢; omega
  have hf : (TM2Spec.const intBitEnc natEnc 0).spaceOf z ≤ (intBitEnc z).length + 4 := by
    rw [tm2Spec_const_spaceOf]; simp [natEnc_zero]
  apply cond_space_bound
  have h0 : (natEnc 0).length = 0 := by simp [natEnc_zero]
  have hm : (natEnc z.natAbs).length ≤ (intBitEnc z).length := by rw [intBitEnc_length]; omega
  split_ifs <;> omega

/-- `tmNatSubToInt`: computes `(a, b) ↦ (a : ℤ) - (b : ℤ)` in linear time and space. -/
noncomputable def tmNatSubToInt : TM2Spec nat2Enc intBitEnc (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) :=
  let mSwap := TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)
  let mNeg := TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc true) (TM2Spec.comp mSwap tmNatSub)
  let mPos := TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) tmNatSub
  let raw := TM2Spec.comp (TM2Spec.cond tmNatLt mNeg mPos) tmSignMagToInt
  tmSpecCongr raw (fun p => by
    rcases p with ⟨a, b⟩
    dsimp only [signMagToInt]
    by_cases h : a < b
    · have hne : b - a ≠ 0 := by omega
      simp [h, hne]; omega
    · simp [h]; omega)

lemma tmNatSubToInt_timeOf_le (p : ℕ × ℕ) :
    tmNatSubToInt.timeOf p ≤ 1400 * ((natEnc p.1).length + (natEnc p.2).length) + 3200 := by
  rcases p with ⟨a, b⟩
  dsimp only [tmNatSubToInt, tmSpecCongr]
  have hlt : tmNatLt.timeOf (a, b) ≤ 10 * ((natEnc a).length + (natEnc b).length) + 30 := by
    have h := tmNatLt_timeOf_le (a, b); dsimp only at h; omega
  have hsub1 : tmNatSub.timeOf (a, b) ≤ 12 * ((natEnc a).length + (natEnc b).length) + 40 := by
    have h := tmNatSub_timeOf_le (a, b); dsimp only at h; omega
  have hsub2 : tmNatSub.timeOf (b, a) ≤ 12 * ((natEnc a).length + (natEnc b).length) + 40 := by
    have h := tmNatSub_timeOf_le (b, a); dsimp only at h; omega
  have hlen1 : (natEnc (a - b)).length ≤ (natEnc a).length := natEnc_length_sub_le a b
  have hlen2 : (natEnc (b - a)).length ≤ (natEnc b).length := natEnc_length_sub_le b a
  let mSwap := TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)
  have hsw : mSwap.timeOf (a, b) ≤ 34 * ((natEnc a).length + (natEnc b).length) + 80 := by
    dsimp only [mSwap]; apply pair_time_bound; dsimp only
    rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; simp only [pairBitEnc_length]; omega
  have hcompSub : (TM2Spec.comp mSwap tmNatSub).timeOf (a, b) ≤
      120 * ((natEnc a).length + (natEnc b).length) + 280 := by
    apply comp_time_bound; dsimp only; simp only [pairBitEnc_length]; omega
  have hmNeg : (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc true) (TM2Spec.comp mSwap tmNatSub)).timeOf (a, b) ≤
      260 * ((natEnc a).length + (natEnc b).length) + 620 := by
    apply pair_time_bound; dsimp only; rw [tm2Spec_const_timeOf]
    simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
  have hmPos : (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) tmNatSub).timeOf (a, b) ≤
      60 * ((natEnc a).length + (natEnc b).length) + 160 := by
    apply pair_time_bound; dsimp only; rw [tm2Spec_const_timeOf]
    simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
  have hnat2 : (nat2Enc (a, b)).length = 2 * (natEnc a).length + (natEnc b).length + 2 := by
    simp [nat2Enc, pairBitEnc_length]; omega
  have hcond : (TM2Spec.cond tmNatLt
      (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc true) (TM2Spec.comp mSwap tmNatSub))
      (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) tmNatSub)).timeOf (a, b) ≤
      600 * ((natEnc a).length + (natEnc b).length) + 1400 := by
    apply cond_time_bound; dsimp only
    rw [hnat2]
    split_ifs <;> simp only [pairBitEnc_length, boolBitEnc, List.length_singleton] <;> omega
  have hres_len : (natEnc (if decide (a < b) = true then (true, b - a) else (false, a - b)).2).length ≤
      (natEnc a).length + (natEnc b).length := by
    split_ifs <;> dsimp only <;> omega
  have hsm : tmSignMagToInt.timeOf (if decide (a < b) = true then (true, b - a) else (false, a - b)) ≤
      4 * ((natEnc a).length + (natEnc b).length) + 28 := by
    have h := tmSignMagToInt_timeOf_le (if decide (a < b) = true then (true, b - a) else (false, a - b)); omega
  apply comp_time_bound; dsimp only
  dsimp only [mSwap] at hcond
  have hplen : (pairBitEnc boolBitEnc natEnc (if decide (a < b) = true then (true, b - a) else (false, a - b))).length ≤
      (natEnc a).length + (natEnc b).length + 4 := by
    split_ifs <;> simp only [pairBitEnc_length, boolBitEnc, List.length_singleton] <;> omega
  have hout : (intBitEnc (signMagToInt (if decide (a < b) = true then (true, b - a) else (false, a - b)))).length ≤
      (natEnc a).length + (natEnc b).length + 1 := by
    rw [intBitEnc_length, signMagToInt_natAbs]; omega
  rw [hnat2]
  omega

lemma tmNatSubToInt_spaceOf_le (p : ℕ × ℕ) :
    tmNatSubToInt.spaceOf p ≤ 140 * ((natEnc p.1).length + (natEnc p.2).length) + 260 := by
  rcases p with ⟨a, b⟩
  dsimp only [tmNatSubToInt, tmSpecCongr]
  have hlt : tmNatLt.spaceOf (a, b) ≤ 4 * ((natEnc a).length + (natEnc b).length) + 10 := by
    have h := tmNatLt_spaceOf_le (a, b); dsimp only at h; omega
  have hsub1 : tmNatSub.spaceOf (a, b) ≤ 5 * ((natEnc a).length + (natEnc b).length) + 12 := by
    have h := tmNatSub_spaceOf_le (a, b); dsimp only at h; omega
  have hsub2 : tmNatSub.spaceOf (b, a) ≤ 5 * ((natEnc a).length + (natEnc b).length) + 12 := by
    have h := tmNatSub_spaceOf_le (b, a); dsimp only at h; omega
  have hlen1 : (natEnc (a - b)).length ≤ (natEnc a).length := natEnc_length_sub_le a b
  have hlen2 : (natEnc (b - a)).length ≤ (natEnc b).length := natEnc_length_sub_le b a
  have hnat2 : (nat2Enc (a, b)).length = 2 * (natEnc a).length + (natEnc b).length + 2 := by
    simp [nat2Enc, pairBitEnc_length]; omega
  let mSwap := TM2Spec.pair (TM2Spec.snd natEnc natEnc) (TM2Spec.fst natEnc natEnc)
  have hsw : mSwap.spaceOf (a, b) ≤ 18 * ((natEnc a).length + (natEnc b).length) + 30 := by
    dsimp only [mSwap]; apply pair_space_bound; dsimp only
    rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; simp only [pairBitEnc_length]; omega
  have hcompSub : (TM2Spec.comp mSwap tmNatSub).spaceOf (a, b) ≤
      36 * ((natEnc a).length + (natEnc b).length) + 60 := by
    apply comp_space_bound; dsimp only; simp only [pairBitEnc_length]; omega
  have hmNeg : (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc true) (TM2Spec.comp mSwap tmNatSub)).spaceOf (a, b) ≤
      52 * ((natEnc a).length + (natEnc b).length) + 90 := by
    apply pair_space_bound; dsimp only; rw [tm2Spec_const_spaceOf]
    simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
  have hmPos : (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) tmNatSub).spaceOf (a, b) ≤
      24 * ((natEnc a).length + (natEnc b).length) + 40 := by
    apply pair_space_bound; dsimp only; rw [tm2Spec_const_spaceOf]
    simp only [nat2Enc, pairBitEnc_length, boolBitEnc, List.length_singleton]; omega
  have hcond : (TM2Spec.cond tmNatLt
      (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc true) (TM2Spec.comp mSwap tmNatSub))
      (TM2Spec.pair (TM2Spec.const nat2Enc boolBitEnc false) tmNatSub)).spaceOf (a, b) ≤
      100 * ((natEnc a).length + (natEnc b).length) + 180 := by
    apply cond_space_bound; dsimp only
    rw [hnat2]
    split_ifs <;> simp only [pairBitEnc_length, boolBitEnc, List.length_singleton] <;> omega
  have hres_len : (natEnc (if decide (a < b) = true then (true, b - a) else (false, a - b)).2).length ≤
      (natEnc a).length + (natEnc b).length := by
    split_ifs <;> dsimp only <;> omega
  have hsm : tmSignMagToInt.spaceOf (if decide (a < b) = true then (true, b - a) else (false, a - b)) ≤
      3 * ((natEnc a).length + (natEnc b).length) + 16 := by
    have h := tmSignMagToInt_spaceOf_le (if decide (a < b) = true then (true, b - a) else (false, a - b)); omega
  apply comp_space_bound; dsimp only
  dsimp only [mSwap] at hcond
  have hplen : (pairBitEnc boolBitEnc natEnc (if decide (a < b) = true then (true, b - a) else (false, a - b))).length ≤
      (natEnc a).length + (natEnc b).length + 4 := by
    split_ifs <;> simp only [pairBitEnc_length, boolBitEnc, List.length_singleton] <;> omega
  have hout : (intBitEnc (signMagToInt (if decide (a < b) = true then (true, b - a) else (false, a - b)))).length ≤
      (natEnc a).length + (natEnc b).length + 1 := by
    rw [intBitEnc_length, signMagToInt_natAbs]; omega
  rw [hnat2]
  omega

/-- `tmIntNeg`: computes `z ↦ -z` in linear time and space via `(negPart z : ℤ) - (posPart z : ℤ)`. -/
noncomputable def tmIntNeg : TM2Spec intBitEnc intBitEnc (fun z : ℤ => -z) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair tmNegPart tmPosPart) tmNatSubToInt)
    (fun z => by dsimp only; have := posPart_sub_negPart z; omega)

lemma tmIntNeg_timeOf_le (z : ℤ) :
    tmIntNeg.timeOf z ≤ 8000 * (intBitEnc z).length + 16000 := by
  dsimp only [tmIntNeg, tmSpecCongr]
  have hp_len : (natEnc (posPart z)).length ≤ (intBitEnc z).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (posPart_le_natAbs z); omega
  have hn_len : (natEnc (negPart z)).length ≤ (intBitEnc z).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (negPart_le_natAbs z); omega
  have hpair : (TM2Spec.pair tmNegPart tmPosPart).timeOf z ≤ 520 * (intBitEnc z).length + 2100 := by
    apply pair_time_bound
    have h1 := tmNegPart_timeOf_le z; have h2 := tmPosPart_timeOf_le z; omega
  have hsub := tmNatSubToInt_timeOf_le (negPart z, posPart z); dsimp only at hsub
  have hout : (intBitEnc ((negPart z : ℤ) - (posPart z : ℤ))).length = (intBitEnc z).length := by
    have h : (negPart z : ℤ) - (posPart z : ℤ) = -z := by have := posPart_sub_negPart z; omega
    rw [h, intBitEnc_length, intBitEnc_length, Int.natAbs_neg]
  apply comp_time_bound; simp only [nat2Enc, pairBitEnc_length] at hsub ⊢; omega

lemma tmIntNeg_spaceOf_le (z : ℤ) :
    tmIntNeg.spaceOf z ≤ 420 * (intBitEnc z).length + 600 := by
  dsimp only [tmIntNeg, tmSpecCongr]
  have hp_len : (natEnc (posPart z)).length ≤ (intBitEnc z).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (posPart_le_natAbs z); omega
  have hn_len : (natEnc (negPart z)).length ≤ (intBitEnc z).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (negPart_le_natAbs z); omega
  have hpair : (TM2Spec.pair tmNegPart tmPosPart).spaceOf z ≤ 72 * (intBitEnc z).length + 160 := by
    apply pair_space_bound
    have h1 := tmNegPart_spaceOf_le z; have h2 := tmPosPart_spaceOf_le z; omega
  have hsub := tmNatSubToInt_spaceOf_le (negPart z, posPart z); dsimp only at hsub
  have hout : (intBitEnc ((negPart z : ℤ) - (posPart z : ℤ))).length = (intBitEnc z).length := by
    have h : (negPart z : ℤ) - (posPart z : ℤ) = -z := by have := posPart_sub_negPart z; omega
    rw [h, intBitEnc_length, intBitEnc_length, Int.natAbs_neg]
  apply comp_space_bound; simp only [nat2Enc, pairBitEnc_length] at hsub ⊢; omega

/-- `tmIntAdd`: computes `(x, y) ↦ x + y` via `(x⁺ + y⁺) - (x⁻ + y⁻)` in linear time & space. -/
noncomputable def tmIntAdd : TM2Spec (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun p : ℤ × ℤ => p.1 + p.2) :=
  let mXp := TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart
  let mXn := TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart
  let mYp := TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart
  let mYn := TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart
  let mPos := TM2Spec.comp (TM2Spec.pair mXp mYp) tmNatAdd
  let mNeg := TM2Spec.comp (TM2Spec.pair mXn mYn) tmNatAdd
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mPos mNeg) tmNatSubToInt)
    (fun p => by
      dsimp only; have h1 := posPart_sub_negPart p.1; have h2 := posPart_sub_negPart p.2; omega)

lemma tmIntAdd_timeOf_le (p : ℤ × ℤ) :
    tmIntAdd.timeOf p ≤ 30000 * ((intBitEnc p.1).length + (intBitEnc p.2).length) + 100000 := by
  rcases p with ⟨x, y⟩
  dsimp only [tmIntAdd, tmSpecCongr]
  set L := (intBitEnc x).length + (intBitEnc y).length
  have hxp_l : (natEnc (posPart x)).length ≤ (intBitEnc x).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (posPart_le_natAbs x); omega
  have hxn_l : (natEnc (negPart x)).length ≤ (intBitEnc x).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (negPart_le_natAbs x); omega
  have hyp_l : (natEnc (posPart y)).length ≤ (intBitEnc y).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (posPart_le_natAbs y); omega
  have hyn_l : (natEnc (negPart y)).length ≤ (intBitEnc y).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (negPart_le_natAbs y); omega
  have hps_l : (natEnc (posPart x + posPart y)).length ≤ L + 1 := by
    have := natEnc_length_add_le (posPart x) (posPart y); dsimp only [L]; omega
  have hns_l : (natEnc (negPart x + negPart y)).length ≤ L + 1 := by
    have := natEnc_length_add_le (negPart x) (negPart y); dsimp only [L]; omega
  have hout_l : (intBitEnc (((posPart x + posPart y : ℕ) : ℤ) - ((negPart x + negPart y : ℕ) : ℤ))).length ≤ L + 2 := by
    have h : ((posPart x + posPart y : ℕ) : ℤ) - ((negPart x + negPart y : ℕ) : ℤ) = x + y := by
      have h1 := posPart_sub_negPart x; have h2 := posPart_sub_negPart y; omega
    rw [h, intBitEnc_length]
    have hab : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
    have hs := Nat.size_le_size hab
    have ha := natEnc_length_add_le x.natAbs y.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length, L] at ⊢; omega
  have hXp : (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart).timeOf (x, y) ≤ 280 * L + 1200 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have := tmPosPart_timeOf_le x; simp only [pairBitEnc_length, L]; omega
  have hXn : (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart).timeOf (x, y) ≤ 280 * L + 1200 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have := tmNegPart_timeOf_le x; simp only [pairBitEnc_length, L]; omega
  have hYp : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart).timeOf (x, y) ≤ 280 * L + 1200 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have := tmPosPart_timeOf_le y; simp only [pairBitEnc_length, L]; omega
  have hYn : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart).timeOf (x, y) ≤ 280 * L + 1200 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have := tmNegPart_timeOf_le y; simp only [pairBitEnc_length, L]; omega
  have hPpos : (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart)).timeOf (x, y) ≤ 1200 * L + 5000 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hPneg : (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart)).timeOf (x, y) ≤ 1200 * L + 5000 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hMpos : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart)) tmNatAdd).timeOf (x, y) ≤ 2500 * L + 10500 := by
    apply comp_time_bound; dsimp only; have h := tmNatAdd_timeOf_le (posPart x, posPart y); dsimp only at h
    simp only [pairBitEnc_length, L]; omega
  have hMneg : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart)) tmNatAdd).timeOf (x, y) ≤ 2500 * L + 10500 := by
    apply comp_time_bound; dsimp only; have h := tmNatAdd_timeOf_le (negPart x, negPart y); dsimp only at h
    simp only [pairBitEnc_length, L]; omega
  have hBoth : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart)
        (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart)) tmNatAdd)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart)
        (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart)) tmNatAdd)).timeOf (x, y) ≤ 10200 * L + 43000 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hsub := tmNatSubToInt_timeOf_le (posPart x + posPart y, negPart x + negPart y); dsimp only at hsub
  apply comp_time_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length, L] at hsub ⊢; omega

lemma tmIntAdd_spaceOf_le (p : ℤ × ℤ) :
    tmIntAdd.spaceOf p ≤ 800 * ((intBitEnc p.1).length + (intBitEnc p.2).length) + 1200 := by
  rcases p with ⟨x, y⟩
  dsimp only [tmIntAdd, tmSpecCongr]
  set L := (intBitEnc x).length + (intBitEnc y).length
  have hxp_l : (natEnc (posPart x)).length ≤ (intBitEnc x).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (posPart_le_natAbs x); omega
  have hxn_l : (natEnc (negPart x)).length ≤ (intBitEnc x).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (negPart_le_natAbs x); omega
  have hyp_l : (natEnc (posPart y)).length ≤ (intBitEnc y).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (posPart_le_natAbs y); omega
  have hyn_l : (natEnc (negPart y)).length ≤ (intBitEnc y).length := by
    rw [intBitEnc_length, natEnc_length, natEnc_length]; have := Nat.size_le_size (negPart_le_natAbs y); omega
  have hps_l : (natEnc (posPart x + posPart y)).length ≤ L + 1 := by
    have := natEnc_length_add_le (posPart x) (posPart y); dsimp only [L]; omega
  have hns_l : (natEnc (negPart x + negPart y)).length ≤ L + 1 := by
    have := natEnc_length_add_le (negPart x) (negPart y); dsimp only [L]; omega
  have hout_l : (intBitEnc (((posPart x + posPart y : ℕ) : ℤ) - ((negPart x + negPart y : ℕ) : ℤ))).length ≤ L + 2 := by
    have h : ((posPart x + posPart y : ℕ) : ℤ) - ((negPart x + negPart y : ℕ) : ℤ) = x + y := by
      have h1 := posPart_sub_negPart x; have h2 := posPart_sub_negPart y; omega
    rw [h, intBitEnc_length]
    have hab : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
    have hs := Nat.size_le_size hab
    have ha := natEnc_length_add_le x.natAbs y.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length, L] at ⊢; omega
  have hXp : (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart).spaceOf (x, y) ≤ 44 * L + 80 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have := tmPosPart_spaceOf_le x; simp only [pairBitEnc_length, L]; omega
  have hXn : (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart).spaceOf (x, y) ≤ 44 * L + 80 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have := tmNegPart_spaceOf_le x; simp only [pairBitEnc_length, L]; omega
  have hYp : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart).spaceOf (x, y) ≤ 44 * L + 80 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have := tmPosPart_spaceOf_le y; simp only [pairBitEnc_length, L]; omega
  have hYn : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart).spaceOf (x, y) ≤ 44 * L + 80 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have := tmNegPart_spaceOf_le y; simp only [pairBitEnc_length, L]; omega
  have hPpos : (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart)).spaceOf (x, y) ≤ 110 * L + 180 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hPneg : (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart)).spaceOf (x, y) ≤ 110 * L + 180 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hMpos : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart)) tmNatAdd).spaceOf (x, y) ≤ 140 * L + 240 := by
    apply comp_space_bound; dsimp only; have h := tmNatAdd_spaceOf_le (posPart x, posPart y); dsimp only at h
    simp only [pairBitEnc_length, L]; omega
  have hMneg : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart)) tmNatAdd).spaceOf (x, y) ≤ 140 * L + 240 := by
    apply comp_space_bound; dsimp only; have h := tmNatAdd_spaceOf_le (negPart x, negPart y); dsimp only at h
    simp only [pairBitEnc_length, L]; omega
  have hBoth : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmPosPart)
        (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmPosPart)) tmNatAdd)
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmNegPart)
        (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmNegPart)) tmNatAdd)).spaceOf (x, y) ≤ 320 * L + 520 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hsub := tmNatSubToInt_spaceOf_le (posPart x + posPart y, negPart x + negPart y); dsimp only at hsub
  apply comp_space_bound; dsimp only; simp only [nat2Enc, pairBitEnc_length, L] at hsub ⊢; omega

/-- `tmIntSub`: computes `(x, y) ↦ x - y` via `x + (-y)` in linear time & space. -/
noncomputable def tmIntSub : TM2Spec (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun p : ℤ × ℤ => p.1 - p.2) :=
  let mNegY := TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst intBitEnc intBitEnc) mNegY) tmIntAdd)
    (fun p => by dsimp only; ring)

lemma tmIntSub_timeOf_le (p : ℤ × ℤ) :
    tmIntSub.timeOf p ≤ 140000 * ((intBitEnc p.1).length + (intBitEnc p.2).length) + 400000 := by
  rcases p with ⟨x, y⟩
  dsimp only [tmIntSub, tmSpecCongr]
  set L := (intBitEnc x).length + (intBitEnc y).length
  have hny : (intBitEnc (-y)).length = (intBitEnc y).length := by
    simp only [intBitEnc_length, Int.natAbs_neg]
  have hout : (intBitEnc (x + -y)).length ≤ L + 2 := by
    rw [intBitEnc_length]
    have hab : (x + -y).natAbs ≤ x.natAbs + y.natAbs := by
      have := Int.natAbs_add_le x (-y); simpa [Int.natAbs_neg] using this
    have hs := Nat.size_le_size hab
    have ha := natEnc_length_add_le x.natAbs y.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length, L] at ⊢; omega
  have h1 : (TM2Spec.fst intBitEnc intBitEnc).timeOf (x, y) ≤ 6 * L + 20 := by
    rw [tm2Spec_fst_timeOf]; dsimp only [L]; omega
  have h2 : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg).timeOf (x, y) ≤ 17000 * L + 34000 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have := tmIntNeg_timeOf_le y; simp only [pairBitEnc_length, hny, L]; omega
  have hp : (TM2Spec.pair (TM2Spec.fst intBitEnc intBitEnc)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg)).timeOf (x, y) ≤ 35000 * L + 70000 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, hny, L]; omega
  have hadd := tmIntAdd_timeOf_le (x, -y); dsimp only at hadd
  apply comp_time_bound; dsimp only; simp only [pairBitEnc_length, hny, L] at hadd ⊢; omega

lemma tmIntSub_spaceOf_le (p : ℤ × ℤ) :
    tmIntSub.spaceOf p ≤ 2200 * ((intBitEnc p.1).length + (intBitEnc p.2).length) + 3200 := by
  rcases p with ⟨x, y⟩
  dsimp only [tmIntSub, tmSpecCongr]
  set L := (intBitEnc x).length + (intBitEnc y).length
  have hny : (intBitEnc (-y)).length = (intBitEnc y).length := by
    simp only [intBitEnc_length, Int.natAbs_neg]
  have hout : (intBitEnc (x + -y)).length ≤ L + 2 := by
    rw [intBitEnc_length]
    have hab : (x + -y).natAbs ≤ x.natAbs + y.natAbs := by
      have := Int.natAbs_add_le x (-y); simpa [Int.natAbs_neg] using this
    have hs := Nat.size_le_size hab
    have ha := natEnc_length_add_le x.natAbs y.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length, L] at ⊢; omega
  have h1 : (TM2Spec.fst intBitEnc intBitEnc).spaceOf (x, y) ≤ 6 * L + 10 := by
    rw [tm2Spec_fst_spaceOf]; dsimp only [L]; omega
  have h2 : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg).spaceOf (x, y) ≤ 460 * L + 680 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have := tmIntNeg_spaceOf_le y; simp only [pairBitEnc_length, hny, L]; omega
  have hp : (TM2Spec.pair (TM2Spec.fst intBitEnc intBitEnc)
      (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg)).spaceOf (x, y) ≤ 520 * L + 760 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, hny, L]; omega
  have hadd := tmIntAdd_spaceOf_le (x, -y); dsimp only at hadd
  apply comp_space_bound; dsimp only; simp only [pairBitEnc_length, hny, L] at hadd ⊢; omega

/-- `tmBoolXor`: computes `(a, b) ↦ xor a b` in `O(1)` time and space. -/
noncomputable def tmBoolXor :
    TM2Spec (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc (fun p : Bool × Bool => xor p.1 p.2) :=
  let eBB := pairBitEnc boolBitEnc boolBitEnc
  let mNotB := TM2Spec.cond (TM2Spec.snd boolBitEnc boolBitEnc)
    (TM2Spec.const eBB boolBitEnc false) (TM2Spec.const eBB boolBitEnc true)
  tmSpecCongr (TM2Spec.cond (TM2Spec.fst boolBitEnc boolBitEnc) mNotB (TM2Spec.snd boolBitEnc boolBitEnc))
    (fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)

lemma tmBoolXor_timeOf_le (p : Bool × Bool) : tmBoolXor.timeOf p ≤ 450 := by
  rcases p with ⟨a, b⟩
  dsimp only [tmBoolXor, tmSpecCongr]
  have hf : (TM2Spec.fst boolBitEnc boolBitEnc).timeOf (a, b) ≤ 20 := by
    rw [tm2Spec_fst_timeOf]; simp [boolBitEnc]
  have hs : (TM2Spec.snd boolBitEnc boolBitEnc).timeOf (a, b) ≤ 20 := by
    rw [tm2Spec_snd_timeOf]; simp [boolBitEnc]
  have hm : (TM2Spec.cond (TM2Spec.snd boolBitEnc boolBitEnc)
      (TM2Spec.const (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc false)
      (TM2Spec.const (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc true)).timeOf (a, b) ≤ 160 := by
    apply cond_time_bound; dsimp only; rw [tm2Spec_const_timeOf, tm2Spec_const_timeOf]
    cases b <;> simp [pairBitEnc_length, boolBitEnc] <;> omega
  apply cond_time_bound; dsimp only
  cases a <;> cases b <;> simp [pairBitEnc_length, boolBitEnc] at hm hf hs ⊢ <;> omega

lemma tmBoolXor_spaceOf_le (p : Bool × Bool) : tmBoolXor.spaceOf p ≤ 140 := by
  rcases p with ⟨a, b⟩
  dsimp only [tmBoolXor, tmSpecCongr]
  have hf : (TM2Spec.fst boolBitEnc boolBitEnc).spaceOf (a, b) ≤ 10 := by
    rw [tm2Spec_fst_spaceOf]; simp [boolBitEnc]
  have hs : (TM2Spec.snd boolBitEnc boolBitEnc).spaceOf (a, b) ≤ 10 := by
    rw [tm2Spec_snd_spaceOf]; simp [boolBitEnc]
  have hm : (TM2Spec.cond (TM2Spec.snd boolBitEnc boolBitEnc)
      (TM2Spec.const (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc false)
      (TM2Spec.const (pairBitEnc boolBitEnc boolBitEnc) boolBitEnc true)).spaceOf (a, b) ≤ 60 := by
    apply cond_space_bound; dsimp only; rw [tm2Spec_const_spaceOf, tm2Spec_const_spaceOf]
    cases b <;> simp [pairBitEnc_length, boolBitEnc] <;> omega
  apply cond_space_bound; dsimp only
  cases a <;> cases b <;> simp [pairBitEnc_length, boolBitEnc] at hm hf hs ⊢ <;> omega

private lemma signMagToInt_mul (x y : ℤ) :
    signMagToInt (xor (decide (x < 0)) (decide (y < 0)), x.natAbs * y.natAbs) = x * y := by
  unfold signMagToInt
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · have hmul0 : x.natAbs * y.natAbs ≠ 0 := Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hx0) (Int.natAbs_ne_zero.mpr hy0)
      by_cases hx : x < 0 <;> by_cases hy : y < 0
      · have hx' : (x.natAbs : ℤ) = -x := by omega
        have hy' : (y.natAbs : ℤ) = -y := by omega
        simp [hx, hy, hmul0, hx', hy']
      · have hx' : (x.natAbs : ℤ) = -x := by omega
        have hy' : (y.natAbs : ℤ) = y := by omega
        simp [hx, hy, hmul0, hx', hy']
      · have hx' : (x.natAbs : ℤ) = x := by omega
        have hy' : (y.natAbs : ℤ) = -y := by omega
        simp [hx, hy, hmul0, hx', hy']
      · have hx' : (x.natAbs : ℤ) = x := by omega
        have hy' : (y.natAbs : ℤ) = y := by omega
        simp [hx, hy, hmul0, hx', hy']

/-- **`tmIntMul M`:** Signed integer multiplication `(x, y) ↦ x * y` using ONE call to `tmNatMul M`! -/
noncomputable def tmIntMul
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun p : ℤ × ℤ => p.1 * p.2) :=
  let mSMx := TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag
  let mSMy := TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag
  let mSx := TM2Spec.comp mSMx (TM2Spec.fst boolBitEnc natEnc)
  let mSy := TM2Spec.comp mSMy (TM2Spec.fst boolBitEnc natEnc)
  let mMx := TM2Spec.comp mSMx (TM2Spec.snd boolBitEnc natEnc)
  let mMy := TM2Spec.comp mSMy (TM2Spec.snd boolBitEnc natEnc)
  let mSgn := TM2Spec.comp (TM2Spec.pair mSx mSy) tmBoolXor
  let mMag := TM2Spec.comp (TM2Spec.pair mMx mMy) (tmNatMul M)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mSgn mMag) tmSignMagToInt)
    (fun p => signMagToInt_mul p.1 p.2)

lemma tmIntMul_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ℤ × ℤ) :
    (tmIntMul M).timeOf p ≤
      16 * mulTimeBound M ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length) +
        10000 * ((intBitEnc p.1).length + (intBitEnc p.2).length) + 30000 := by
  rcases p with ⟨x, y⟩
  dsimp only [tmIntMul, tmSpecCongr]
  set L := (intBitEnc x).length + (intBitEnc y).length
  set Tmul := mulTimeBound M ((natEnc x.natAbs).length + (natEnc y.natAbs).length)
  have hmul_b : M.time ((natEnc x.natAbs).length + (natEnc y.natAbs).length) ≤ Tmul := le_mulTimeBound M le_rfl
  have hmx_l : (natEnc x.natAbs).length ≤ (intBitEnc x).length := by rw [intBitEnc_length]; omega
  have hmy_l : (natEnc y.natAbs).length ≤ (intBitEnc y).length := by rw [intBitEnc_length]; omega
  have hprod_l : (natEnc (x.natAbs * y.natAbs)).length ≤ L := by
    have := natEnc_length_mul_le x.natAbs y.natAbs; dsimp only [L]; omega
  have hSMx : (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag).timeOf (x, y) ≤ 40 * L + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have := tmIntToSignMag_timeOf_le x; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSMy : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag).timeOf (x, y) ≤ 40 * L + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have := tmIntToSignMag_timeOf_le y; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSx : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.fst boolBitEnc natEnc)).timeOf (x, y) ≤ 100 * L + 320 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSy : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.fst boolBitEnc natEnc)).timeOf (x, y) ≤ 100 * L + 320 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hMx : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.snd boolBitEnc natEnc)).timeOf (x, y) ≤ 110 * L + 320 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hMy : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.snd boolBitEnc natEnc)).timeOf (x, y) ≤ 110 * L + 320 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hPsgn : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))).timeOf (x, y) ≤
      440 * L + 1400 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSgn : (TM2Spec.comp (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc)))
      tmBoolXor).timeOf (x, y) ≤ 920 * L + 3900 := by
    apply comp_time_bound; dsimp only; have := tmBoolXor_timeOf_le (decide (x < 0), decide (y < 0))
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hPmag : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))).timeOf (x, y) ≤
      480 * L + 1400 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hMag : (TM2Spec.comp (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc)))
      (tmNatMul M)).timeOf (x, y) ≤ 4 * Tmul + 1100 * L + 3100 := by
    apply comp_time_bound; dsimp only; have h := tmNatMul_timeOf_le M (x.natAbs, y.natAbs); dsimp only at h
    simp only [pairBitEnc_length, L]; omega
  have hBoth : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))) tmBoolXor)
      (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))) (tmNatMul M))).timeOf (x, y) ≤
      8 * Tmul + 4200 * L + 14500 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hsm := tmSignMagToInt_timeOf_le (xor (decide (x < 0)) (decide (y < 0)), x.natAbs * y.natAbs)
  dsimp only at hsm
  have hout : (intBitEnc (signMagToInt (xor (decide (x < 0)) (decide (y < 0)), x.natAbs * y.natAbs))).length ≤ L + 1 := by
    rw [intBitEnc_length, signMagToInt_natAbs]; dsimp only [L]; omega
  apply comp_time_bound; dsimp only
  simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L] at hsm ⊢
  omega

lemma tmIntMul_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) (p : ℤ × ℤ) :
    (tmIntMul M).spaceOf p ≤
      mulTimeBound M ((natEnc p.1.natAbs).length + (natEnc p.2.natAbs).length) * maxPushCount M.tm +
        400 * ((intBitEnc p.1).length + (intBitEnc p.2).length) + 800 := by
  rcases p with ⟨x, y⟩
  dsimp only [tmIntMul, tmSpecCongr]
  set L := (intBitEnc x).length + (intBitEnc y).length
  set Smul := mulTimeBound M ((natEnc x.natAbs).length + (natEnc y.natAbs).length) * maxPushCount M.tm
  have hmul_b : M.time ((natEnc x.natAbs).length + (natEnc y.natAbs).length) * maxPushCount M.tm ≤ Smul :=
    Nat.mul_le_mul_right _ (le_mulTimeBound M le_rfl)
  have hmx_l : (natEnc x.natAbs).length ≤ (intBitEnc x).length := by rw [intBitEnc_length]; omega
  have hmy_l : (natEnc y.natAbs).length ≤ (intBitEnc y).length := by rw [intBitEnc_length]; omega
  have hprod_l : (natEnc (x.natAbs * y.natAbs)).length ≤ L := by
    have := natEnc_length_mul_le x.natAbs y.natAbs; dsimp only [L]; omega
  have hSMx : (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag).spaceOf (x, y) ≤ 18 * L + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have := tmIntToSignMag_spaceOf_le x; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSMy : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag).spaceOf (x, y) ≤ 18 * L + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have := tmIntToSignMag_spaceOf_le y; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSx : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.fst boolBitEnc natEnc)).spaceOf (x, y) ≤ 28 * L + 55 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSy : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.fst boolBitEnc natEnc)).spaceOf (x, y) ≤ 28 * L + 55 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hMx : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.snd boolBitEnc natEnc)).spaceOf (x, y) ≤ 32 * L + 60 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hMy : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.snd boolBitEnc natEnc)).spaceOf (x, y) ≤ 32 * L + 60 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hPsgn : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))).spaceOf (x, y) ≤
      70 * L + 130 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hSgn : (TM2Spec.comp (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc)))
      tmBoolXor).spaceOf (x, y) ≤ 80 * L + 320 := by
    apply comp_space_bound; dsimp only; have := tmBoolXor_spaceOf_le (decide (x < 0), decide (y < 0))
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hPmag : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))).spaceOf (x, y) ≤
      85 * L + 150 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, L]; omega
  have hMag : (TM2Spec.comp (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc)))
      (tmNatMul M)).spaceOf (x, y) ≤ Smul + 120 * L + 200 := by
    apply comp_space_bound; dsimp only; have h := tmNatMul_spaceOf_le M (x.natAbs, y.natAbs); dsimp only at h
    simp only [pairBitEnc_length, L]; omega
  have hBoth : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))) tmBoolXor)
      (TM2Spec.comp (TM2Spec.pair
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntToSignMag) (TM2Spec.snd boolBitEnc natEnc))) (tmNatMul M))).spaceOf (x, y) ≤
      Smul + 220 * L + 560 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L]; omega
  have hsm := tmSignMagToInt_spaceOf_le (xor (decide (x < 0)) (decide (y < 0)), x.natAbs * y.natAbs)
  dsimp only at hsm
  have hout : (intBitEnc (signMagToInt (xor (decide (x < 0)) (decide (y < 0)), x.natAbs * y.natAbs))).length ≤ L + 1 := by
    rw [intBitEnc_length, signMagToInt_natAbs]; dsimp only [L]; omega
  apply comp_space_bound; dsimp only
  simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, L] at hsm ⊢
  omega

/-- `tmIntShiftR`: computes `(B, z) ↦ intDivPow2 B z` in `O(B + |B| + |z| + 1)` time and space. -/
noncomputable def tmIntShiftR :
    TM2Spec (pairBitEnc natEnc intBitEnc) intBitEnc (fun p : ℕ × ℤ => intDivPow2 p.1 p.2) :=
  let mB := TM2Spec.fst natEnc intBitEnc
  let mSM := TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag
  let mSgn := TM2Spec.comp mSM (TM2Spec.fst boolBitEnc natEnc)
  let mMag := TM2Spec.comp mSM (TM2Spec.snd boolBitEnc natEnc)
  let mSh := TM2Spec.comp (TM2Spec.pair mB mMag) tmNatShiftR
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair mSgn mSh) tmSignMagToInt)
    (fun p => by
      rcases p with ⟨B, z⟩
      dsimp only [signMagToInt, intDivPow2]
      by_cases h : z < 0
      · by_cases hd : z.natAbs / 2 ^ B = 0 <;> simp [h, hd]
      · simp [h])

lemma tmIntShiftR_timeOf_le (p : ℕ × ℤ) :
    tmIntShiftR.timeOf p ≤ 3400 * (p.1 + (natEnc p.1).length + (intBitEnc p.2).length) + 9000 := by
  rcases p with ⟨B, z⟩
  dsimp only [tmIntShiftR, tmSpecCongr]
  set S := B + (natEnc B).length + (intBitEnc z).length
  have hm_l : (natEnc z.natAbs).length ≤ (intBitEnc z).length := by rw [intBitEnc_length]; omega
  have hsh_l : (natEnc (z.natAbs / 2 ^ B)).length ≤ (intBitEnc z).length := by
    rw [natEnc_div_two_pow, List.length_drop]; omega
  have hB : (TM2Spec.fst natEnc intBitEnc).timeOf (B, z) ≤ 6 * S + 16 := by
    rw [tm2Spec_fst_timeOf]; dsimp only [S]; omega
  have hSM : (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag).timeOf (B, z) ≤ 40 * S + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have := tmIntToSignMag_timeOf_le z; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hSgn : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.fst boolBitEnc natEnc)).timeOf (B, z) ≤ 100 * S + 320 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hMag : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.snd boolBitEnc natEnc)).timeOf (B, z) ≤ 110 * S + 320 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hPsh : (TM2Spec.pair (TM2Spec.fst natEnc intBitEnc)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
        (TM2Spec.snd boolBitEnc natEnc))).timeOf (B, z) ≤ 260 * S + 760 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, S]; omega
  have hSh : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc intBitEnc)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
        (TM2Spec.snd boolBitEnc natEnc))) tmNatShiftR).timeOf (B, z) ≤ 650 * S + 1650 := by
    apply comp_time_bound; dsimp only; have h := tmNatShiftR_timeOf_le (B, z.natAbs); dsimp only at h
    simp only [pairBitEnc_length, S]; omega
  have hBoth : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc intBitEnc)
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
          (TM2Spec.snd boolBitEnc natEnc))) tmNatShiftR)).timeOf (B, z) ≤ 1550 * S + 4100 := by
    apply pair_time_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hsm := tmSignMagToInt_timeOf_le (decide (z < 0), z.natAbs / 2 ^ B)
  have hout : (intBitEnc (signMagToInt (decide (z < 0), z.natAbs / 2 ^ B))).length ≤ S + 1 := by
    rw [intBitEnc_length, signMagToInt_natAbs]; dsimp only [S]; omega
  apply comp_time_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S] at hsm ⊢
  omega

lemma tmIntShiftR_spaceOf_le (p : ℕ × ℤ) :
    tmIntShiftR.spaceOf p ≤ 300 * (p.1 + (natEnc p.1).length + (intBitEnc p.2).length) + 500 := by
  rcases p with ⟨B, z⟩
  dsimp only [tmIntShiftR, tmSpecCongr]
  set S := B + (natEnc B).length + (intBitEnc z).length
  have hm_l : (natEnc z.natAbs).length ≤ (intBitEnc z).length := by rw [intBitEnc_length]; omega
  have hsh_l : (natEnc (z.natAbs / 2 ^ B)).length ≤ (intBitEnc z).length := by
    rw [natEnc_div_two_pow, List.length_drop]; omega
  have hB : (TM2Spec.fst natEnc intBitEnc).spaceOf (B, z) ≤ 6 * S + 10 := by
    rw [tm2Spec_fst_spaceOf]; dsimp only [S]; omega
  have hSM : (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag).spaceOf (B, z) ≤ 18 * S + 30 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have := tmIntToSignMag_spaceOf_le z; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hSgn : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.fst boolBitEnc natEnc)).spaceOf (B, z) ≤ 28 * S + 55 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hMag : (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
      (TM2Spec.snd boolBitEnc natEnc)).spaceOf (B, z) ≤ 32 * S + 60 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hPsh : (TM2Spec.pair (TM2Spec.fst natEnc intBitEnc)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
        (TM2Spec.snd boolBitEnc natEnc))).spaceOf (B, z) ≤ 55 * S + 100 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, S]; omega
  have hSh : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc intBitEnc)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
        (TM2Spec.snd boolBitEnc natEnc))) tmNatShiftR).spaceOf (B, z) ≤ 90 * S + 150 := by
    apply comp_space_bound; dsimp only; have h := tmNatShiftR_spaceOf_le (B, z.natAbs); dsimp only at h
    simp only [pairBitEnc_length, S]; omega
  have hBoth : (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag) (TM2Spec.fst boolBitEnc natEnc))
      (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc intBitEnc)
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc intBitEnc) tmIntToSignMag)
          (TM2Spec.snd boolBitEnc natEnc))) tmNatShiftR)).spaceOf (B, z) ≤ 140 * S + 250 := by
    apply pair_space_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S]; omega
  have hsm := tmSignMagToInt_spaceOf_le (decide (z < 0), z.natAbs / 2 ^ B)
  have hout : (intBitEnc (signMagToInt (decide (z < 0), z.natAbs / 2 ^ B))).length ≤ S + 1 := by
    rw [intBitEnc_length, signMagToInt_natAbs]; dsimp only [S]; omega
  apply comp_space_bound; dsimp only; simp only [pairBitEnc_length, boolBitEnc, List.length_singleton, S] at hsm ⊢
  omega

/-- Linear-time helper for `tmListMap`: when `M_f` runs in linear time `A * |ea x| + C` and
output size is `≤ B * |ea x| + D`, `tmListMap` runs in **strictly linear time** in `|listBitEnc ea xs|`! -/
lemma listBitEnc_map_length_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (B D : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (eb (f x)).length ≤ B * (ea x).length + D) :
    (listBitEnc eb (xs.map f)).length ≤ (B + D + 1) * (listBitEnc ea xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, listBitEnc_length_cons]
    have hmul : (B + D + 1) * (2 * (ea x).length + 2 + (listBitEnc ea rest).length) =
        (B + D + 1) * (2 * (ea x).length + 2) + (B + D + 1) * (listBitEnc ea rest).length := Nat.mul_add ..
    have h1 : 2 * (eb (f x)).length + 2 ≤ (B + D + 1) * (2 * (ea x).length + 2) := by
      have h2 : 2 * (B * (ea x).length + D) + 2 = B * (2 * (ea x).length) + 2 * D + 2 := by ring
      have h3 : (B + D + 1) * (2 * (ea x).length + 2) =
          B * (2 * (ea x).length) + 2 * B + D * (2 * (ea x).length) + 2 * D + 2 * (ea x).length + 2 := by ring
      omega
    omega

lemma tmListMap_timeOf_le_linear {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (M_f : TM2Spec ea eb f) (A B C D : ℕ) (xs : List α)
    (hT : ∀ x ∈ xs, M_f.timeOf x ≤ A * (ea x).length + C)
    (hL : ∀ x ∈ xs, (eb (f x)).length ≤ B * (ea x).length + D) :
    (tmListMap ea eb f M_f).timeOf xs ≤
      (16 * A + 180 * B + 16 * C + 180 * D + 1200) * (listBitEnc ea xs).length +
        40 * (listBitEnc eb (xs.map f)).length + 300 := by
  dsimp only [tmListMap, tmSpecCongr]
  have hmap : listScanMap (fun p : Unit × α => (p.1, f p.2)) () xs = xs.map f :=
    listScanMap_const (fun _ => f) () xs
  let stepM : TM2Spec (pairBitEnc unitBitEnc ea) (pairBitEnc unitBitEnc eb) (fun p => (p.1, f p.2)) :=
    TM2Spec.pair (TM2Spec.fst unitBitEnc ea) (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f)
  have hstepM_lin : ∀ (u : Unit) (x : α), x ∈ xs →
      2 * stepM.timeOf (u, x) + 6 * (unitBitEnc u).length + 8 * (ea x).length +
        18 * (unitBitEnc (u, f x).1).length + 6 * (eb (u, f x).2).length + 52 ≤
      (8 * A + 90 * B + 8 * C + 90 * D + 550) * (2 * (ea x).length + 2) := by
    intro u x hx
    have hTx := hT x hx
    have hLx := hL x hx
    have hf : (TM2Spec.fst unitBitEnc ea).timeOf (u, x) ≤ 4 * (ea x).length + 20 := by
      rw [tm2Spec_fst_timeOf]; simp [unitBitEnc]; omega
    have hs : (TM2Spec.comp (TM2Spec.snd unitBitEnc ea) M_f).timeOf (u, x) ≤
        2 * M_f.timeOf x + 20 * (ea x).length + 12 * (eb (f x)).length + 60 := by
      apply comp_time_bound; dsimp only
      rw [tm2Spec_snd_timeOf]; simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega
    have hp : stepM.timeOf (u, x) ≤
        4 * M_f.timeOf x + 80 * (ea x).length + 40 * (eb (f x)).length + 220 := by
      dsimp only [stepM]; apply pair_time_bound; dsimp only
      simp only [pairBitEnc_length, unitBitEnc, List.length_nil]; omega
    have hcomb : 2 * stepM.timeOf (u, x) + 8 * (ea x).length + 6 * (eb (f x)).length + 52 ≤
        8 * (A * (ea x).length + C) + 86 * (B * (ea x).length + D) + 168 * (ea x).length + 500 := by omega
    have hexp : (8 * A + 90 * B + 8 * C + 90 * D + 550) * (2 * (ea x).length + 2) =
        16 * (A * (ea x).length) + 180 * (B * (ea x).length) + 16 * (C * (ea x).length) + 180 * (D * (ea x).length) +
        1100 * (ea x).length + 16 * A + 180 * B + 16 * C + 180 * D + 1100 := by ring
    have h0A : 0 ≤ A * (ea x).length := Nat.zero_le _
    have h0B : 0 ≤ B * (ea x).length := Nat.zero_le _
    have h0C : 0 ≤ C * (ea x).length := Nat.zero_le _
    have h0D : 0 ≤ D * (ea x).length := Nat.zero_le _
    have h0a : 0 ≤ A := Nat.zero_le _
    have h0b : 0 ≤ B := Nat.zero_le _
    have h0c : 0 ≤ C := Nat.zero_le _
    have h0d : 0 ≤ D := Nat.zero_le _
    have h0e : 0 ≤ (ea x).length := Nat.zero_le _
    simp only [unitBitEnc, List.length_nil]
    linarith only [hcomb, hexp, h0A, h0B, h0C, h0D, h0a, h0b, h0c, h0d, h0e]
  set K := 8 * A + 90 * B + 8 * C + 90 * D + 550
  have hscan_sum : ∀ (ys : List α), (∀ x ∈ ys, x ∈ xs) →
      listScanTime (fun p : Unit × α => (p.1, f p.2))
        (fun q => 2 * stepM.timeOf q + 6 * (unitBitEnc q.1).length + 8 * (ea q.2).length +
          18 * (unitBitEnc (q.1, f q.2).1).length + 6 * (eb (q.1, f q.2).2).length + 52) () ys ≤
      K * (listBitEnc ea ys).length := by
    intro ys hsub
    induction ys with
    | nil => simp [listScanTime, listBitEnc]
    | cons x rest ih =>
      have hx : 2 * stepM.timeOf ((), x) + 6 * (unitBitEnc ()).length + 8 * (ea x).length +
          18 * (unitBitEnc ((), f x).1).length + 6 * (eb ((), f x).2).length + 52 ≤
          K * (2 * (ea x).length + 2) := hstepM_lin () x (hsub x (by simp))
      have hrest := ih (fun y hy => hsub y (by simp [hy]))
      change (2 * stepM.timeOf ((), x) + 6 * (unitBitEnc ()).length + 8 * (ea x).length +
          18 * (unitBitEnc ((), f x).1).length + 6 * (eb ((), f x).2).length + 52) +
          listScanTime (fun p : Unit × α => (p.1, f p.2))
            (fun q => 2 * stepM.timeOf q + 6 * (unitBitEnc q.1).length + 8 * (ea q.2).length +
              18 * (unitBitEnc (q.1, f q.2).1).length + 6 * (eb (q.1, f q.2).2).length + 52) () rest ≤ _
      rw [listBitEnc_length_cons, Nat.mul_add]
      omega
  have hscan : (tmListScanMap unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM).timeOf ((), xs) ≤
      K * (listBitEnc ea xs).length + 2 * (listBitEnc eb (xs.map f)).length + 30 := by
    have h1 := tmListScanMap_timeOf_le unitBitEnc ea eb (fun p => (p.1, f p.2)) stepM ((), xs)
    have h2 := hscan_sum xs (fun _ hx => hx)
    dsimp only at h1 h2; rw [hmap] at h1
    have hu : (unitBitEnc ()).length = 0 := rfl
    rw [hu] at h1; omega
  have hpair : (TM2Spec.pair (TM2Spec.const (listBitEnc ea) unitBitEnc ()) (TM2Spec.id (listBitEnc ea))).timeOf xs ≤
      30 * (listBitEnc ea xs).length + 60 := by
    apply pair_time_bound
    rw [tm2Spec_const_timeOf, tm2Spec_id_timeOf]; simp only [unitBitEnc, List.length_nil]; omega
  apply comp_time_bound; dsimp only; dsimp only [stepM] at hscan; rw [hmap]
  simp only [pairBitEnc_length, unitBitEnc, List.length_nil]
  have h2K : 2 * K * (listBitEnc ea xs).length + 100 * (listBitEnc ea xs).length =
      (16 * A + 180 * B + 16 * C + 180 * D + 1200) * (listBitEnc ea xs).length := by
    dsimp only [K]; ring
  have hmul : 2 * (K * (listBitEnc ea xs).length) = 2 * K * (listBitEnc ea xs).length := by ring
  omega

/-- Element bit-length bound from list encoding length. -/
lemma elem_length_le_listBitEnc {α : Type} (ea : α → List Bool) {xs : List α} {x : α} (hx : x ∈ xs) :
    (ea x).length ≤ (listBitEnc ea xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listBitEnc_length_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Length bound for `listBitEnc (pairBitEnc ea eb) (xs.zip ys)`. -/
lemma listBitEnc_zip_length_le {α β : Type} (ea : α → List Bool) (eb : β → List Bool)
    (xs : List α) (ys : List β) :
    (listBitEnc (pairBitEnc ea eb) (xs.zip ys)).length ≤
      2 * (listBitEnc ea xs).length + (listBitEnc eb ys).length := by
  induction xs generalizing ys with
  | nil => simp [listBitEnc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listBitEnc]
    | cons y ys =>
      have := ih ys
      simp only [List.zip_cons_cons, listBitEnc_length_cons, pairBitEnc_length]
      omega

/-- Signed integer polynomial multiplication via 4 nonnegative Kronecker convolutions:
`(a⁺ - a⁻)(b⁺ - b⁻) = (a⁺b⁺ + a⁻b⁻) - (a⁺b⁻ + a⁻b⁺)`. -/
def polyMulIntSignedFn (p : ℕ × (List ℤ × List ℤ)) : List ℤ :=
  let B3 := p.1
  let a := p.2.1
  let b := p.2.2
  let ap := a.map posPart
  let an := a.map negPart
  let bp := b.map posPart
  let bn := b.map negPart
  let pp := kronUnpack B3 (ap.length + bp.length) (kronPack B3 ap * kronPack B3 bp)
  let nn := kronUnpack B3 (an.length + bn.length) (kronPack B3 an * kronPack B3 bn)
  let pn := kronUnpack B3 (ap.length + bn.length) (kronPack B3 ap * kronPack B3 bn)
  let np := kronUnpack B3 (an.length + bp.length) (kronPack B3 an * kronPack B3 bp)
  let posSum := (pp.zip nn).map (fun q => q.1 + q.2)
  let negSum := (pn.zip np).map (fun q => q.1 + q.2)
  (posSum.zip negSum).map (fun q => (q.1 : ℤ) - (q.2 : ℤ))

/-- **Exactness of `polyMulIntSignedFn`:**
whenever every entry of `a, b` has `|c| < 2^(B3 / 2)` and `a.length * (2^(B3 / 2))^2 < 2^B3`,
`polyMulIntSignedFn (B3, (a, b)) = polyMulInt a b` identically! -/
theorem tmPolyMulIntSigned_exact (B3 : ℕ) (a b : List ℤ)
    (ha : ∀ c ∈ a, c.natAbs < 2 ^ (B3 / 2)) (hb : ∀ c ∈ b, c.natAbs < 2 ^ (B3 / 2))
    (hB3 : a.length * (2 ^ (B3 / 2)) ^ 2 < 2 ^ B3) :
    polyMulIntSignedFn (B3, (a, b)) = polyMulInt a b := by
  have hap : ∀ c ∈ a.map posPart, c < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (posPart_le_natAbs z) (ha z hz)
  have han : ∀ c ∈ a.map negPart, c < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (negPart_le_natAbs z) (ha z hz)
  have hbp : ∀ c ∈ b.map posPart, c < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (posPart_le_natAbs z) (hb z hz)
  have hbn : ∀ c ∈ b.map negPart, c < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (negPart_le_natAbs z) (hb z hz)
  have hpp := tmPolyMulInt_exact B3 (a.map posPart) (b.map posPart) hap hbp (by simpa using hB3)
  have hnn := tmPolyMulInt_exact B3 (a.map negPart) (b.map negPart) han hbn (by simpa using hB3)
  have hpn := tmPolyMulInt_exact B3 (a.map posPart) (b.map negPart) hap hbn (by simpa using hB3)
  have hnp := tmPolyMulInt_exact B3 (a.map negPart) (b.map posPart) han hbp (by simpa using hB3)
  unfold polyMulIntSignedFn
  dsimp only
  rw [hpp, hnn, hpn, hnp]
  apply List.ext_getElem
  · simp [polyMulNat, polyMulInt]
  · intro k hk1 hk2
    have hk : k < a.length + b.length := by simpa [polyMulInt] using hk2
    simp only [List.getElem_map, List.getElem_zip, polyMulNat, polyMulInt, List.getElem_range]
    exact (polyMulIntCoeff_eq_split a b k).symm

/-- Encoding of `(B3, (a, b))` for signed integer polynomial multiplication. -/
def polyMulIntInEnc : ℕ × (List ℤ × List ℤ) → List Bool :=
  pairBitEnc natEnc (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc))

private noncomputable def pmsB3 : TM2Spec polyMulIntInEnc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc))

private noncomputable def pmsA : TM2Spec polyMulIntInEnc (listBitEnc intBitEnc) (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc _) (TM2Spec.fst (listBitEnc intBitEnc) (listBitEnc intBitEnc))

private noncomputable def pmsB : TM2Spec polyMulIntInEnc (listBitEnc intBitEnc) (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc _) (TM2Spec.snd (listBitEnc intBitEnc) (listBitEnc intBitEnc))

private noncomputable def pmsAP : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun p => p.2.1.map posPart) :=
  TM2Spec.comp pmsA (tmListMap intBitEnc natEnc posPart tmPosPart)

private noncomputable def pmsAN : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun p => p.2.1.map negPart) :=
  TM2Spec.comp pmsA (tmListMap intBitEnc natEnc negPart tmNegPart)

private noncomputable def pmsBP : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun p => p.2.2.map posPart) :=
  TM2Spec.comp pmsB (tmListMap intBitEnc natEnc posPart tmPosPart)

private noncomputable def pmsBN : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun p => p.2.2.map negPart) :=
  TM2Spec.comp pmsB (tmListMap intBitEnc natEnc negPart tmNegPart)

private noncomputable def pmsPosSum
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulIntInEnc (listBitEnc natEnc)
      (fun p =>
        let pp := kronUnpack p.1 ((p.2.1.map posPart).length + (p.2.2.map posPart).length)
          (kronPack p.1 (p.2.1.map posPart) * kronPack p.1 (p.2.2.map posPart))
        let nn := kronUnpack p.1 ((p.2.1.map negPart).length + (p.2.2.map negPart).length)
          (kronPack p.1 (p.2.1.map negPart) * kronPack p.1 (p.2.2.map negPart))
        (pp.zip nn).map (fun q => q.1 + q.2)) :=
  let mPP := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair pmsAP pmsBP)) (tmPolyMulInt M)
  let mNN := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair pmsAN pmsBN)) (tmPolyMulInt M)
  TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mPP mNN) (tmZipList natEnc natEnc))
    (tmListMap nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd)

private noncomputable def pmsNegSum
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulIntInEnc (listBitEnc natEnc)
      (fun p =>
        let pn := kronUnpack p.1 ((p.2.1.map posPart).length + (p.2.2.map negPart).length)
          (kronPack p.1 (p.2.1.map posPart) * kronPack p.1 (p.2.2.map negPart))
        let np := kronUnpack p.1 ((p.2.1.map negPart).length + (p.2.2.map posPart).length)
          (kronPack p.1 (p.2.1.map negPart) * kronPack p.1 (p.2.2.map posPart))
        (pn.zip np).map (fun q => q.1 + q.2)) :=
  let mPN := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair pmsAP pmsBN)) (tmPolyMulInt M)
  let mNP := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair pmsAN pmsBP)) (tmPolyMulInt M)
  TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mPN mNP) (tmZipList natEnc natEnc))
    (tmListMap nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd)

/-- **Fast Signed Integer Polynomial Multiplication (`tmPolyMulIntSigned M`):**
4 calls to `tmPolyMulInt M` combined with linear-scan `tmZipList` and `tmListMap`! -/
noncomputable def tmPolyMulIntSigned
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulIntInEnc (listBitEnc intBitEnc) polyMulIntSignedFn :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair (pmsPosSum M) (pmsNegSum M)) (tmZipList natEnc natEnc))
      (tmListMap nat2Enc intBitEnc (fun q : ℕ × ℕ => (q.1 : ℤ) - (q.2 : ℤ)) tmNatSubToInt))
    (fun _ => rfl)

lemma polyMulIntSignedFn_bitLen_le (B3 : ℕ) (a b : List ℤ) :
    (listBitEnc intBitEnc (polyMulIntSignedFn (B3, (a, b)))).length ≤
      2 * (a.length + b.length) * B3 + 6 * (a.length + b.length) := by
  unfold polyMulIntSignedFn
  dsimp only
  set L := a.length + b.length
  set pp := kronUnpack B3 ((a.map posPart).length + (b.map posPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))
  set nn := kronUnpack B3 ((a.map negPart).length + (b.map negPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart))
  set pn := kronUnpack B3 ((a.map posPart).length + (b.map negPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))
  set np := kronUnpack B3 ((a.map negPart).length + (b.map posPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart))
  have hpp_len : pp.length = L := by simp [pp, kronUnpack_length, L]
  have hnn_len : nn.length = L := by simp [nn, kronUnpack_length, L]
  have hpn_len : pn.length = L := by simp [pn, kronUnpack_length, L]
  have hnp_len : np.length = L := by simp [np, kronUnpack_length, L]
  have hmem_lt : ∀ (B3 n N c : ℕ), c ∈ kronUnpack B3 n N → c < 2 ^ B3 := by
    intro B3 n; induction n with
    | zero => intro N c hc; simp [kronUnpack] at hc
    | succ k ih =>
      intro N c hc; simp only [kronUnpack, List.mem_cons] at hc
      rcases hc with rfl | hrest
      · exact Nat.mod_lt _ (Nat.two_pow_pos B3)
      · exact ih _ c hrest
  have hbd : ∀ z ∈ (((pp.zip nn).map (fun q => q.1 + q.2)).zip ((pn.zip np).map (fun q => q.1 + q.2))).map
      (fun q => (q.1 : ℤ) - (q.2 : ℤ)), (intBitEnc z).length ≤ B3 + 2 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨⟨u, v⟩, huv, rfl⟩
    have hu_mem := List.of_mem_zip huv |>.1
    have hv_mem := List.of_mem_zip huv |>.2
    rcases List.mem_map.mp hu_mem with ⟨⟨u1, u2⟩, hu12, rfl⟩
    rcases List.mem_map.mp hv_mem with ⟨⟨v1, v2⟩, hv12, rfl⟩
    have hu1 : u1 < 2 ^ B3 := hmem_lt _ _ _ u1 (List.of_mem_zip hu12).1
    have hu2 : u2 < 2 ^ B3 := hmem_lt _ _ _ u2 (List.of_mem_zip hu12).2
    have hv1 : v1 < 2 ^ B3 := hmem_lt _ _ _ v1 (List.of_mem_zip hv12).1
    have hv2 : v2 < 2 ^ B3 := hmem_lt _ _ _ v2 (List.of_mem_zip hv12).2
    have habs : (((u1 + u2 : ℕ) : ℤ) - ((v1 + v2 : ℕ) : ℤ)).natAbs < 2 ^ (B3 + 1) := by
      have hle : (((u1 + u2 : ℕ) : ℤ) - ((v1 + v2 : ℕ) : ℤ)).natAbs ≤ max (u1 + u2) (v1 + v2) := by omega
      rw [pow_succ]; omega
    rw [intBitEnc_length, natEnc_length]
    exact Nat.add_le_add_right (Nat.size_le.mpr habs) 1
  have hlen_out : ((((pp.zip nn).map (fun q => q.1 + q.2)).zip ((pn.zip np).map (fun q => q.1 + q.2))).map
      (fun q => (q.1 : ℤ) - (q.2 : ℤ))).length = L := by
    simp [hpp_len, hnn_len, hpn_len, hnp_len]
  have hgen : ∀ (zs : List ℤ), (∀ z ∈ zs, (intBitEnc z).length ≤ B3 + 2) →
      (listBitEnc intBitEnc zs).length ≤ 2 * zs.length * B3 + 6 * zs.length := by
    intro zs hzs; induction zs with
    | nil => simp [listBitEnc]
    | cons z rest ih =>
      have hz := hzs z (by simp)
      have hrest := ih (fun w hw => hzs w (by simp [hw]))
      simp only [listBitEnc_length_cons, List.length_cons]
      have hmul : 2 * (rest.length + 1) * B3 = 2 * rest.length * B3 + 2 * B3 := by ring
      omega
  have := hgen _ hbd
  rw [hlen_out] at this; exact this

private lemma listBitEnc_map_nat_le_int (f : ℤ → ℕ) (hf : ∀ z, f z ≤ z.natAbs) (xs : List ℤ) :
    (listBitEnc natEnc (xs.map f)).length ≤ (listBitEnc intBitEnc xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons z zs ih =>
    simp only [List.map_cons, listBitEnc_length_cons, intBitEnc_length]
    have h1 : (natEnc (f z)).length ≤ (natEnc z.natAbs).length := by
      rw [natEnc_length, natEnc_length]; exact Nat.size_le_size (hf z)
    omega

private lemma pms_posNeg_time_space (p : ℕ × (List ℤ × List ℤ)) :
    let S := (p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) + p.1 +
      (natEnc p.1).length + (listBitEnc intBitEnc p.2.1).length + (listBitEnc intBitEnc p.2.2).length + 1
    pmsB3.timeOf p ≤ 10 * S + 20 ∧ pmsB3.spaceOf p ≤ 10 * S + 10 ∧
    pmsAP.timeOf p ≤ 200000 * S + 200000 ∧ pmsAP.spaceOf p ≤ 700 * S + 1600 ∧
    pmsAN.timeOf p ≤ 200000 * S + 200000 ∧ pmsAN.spaceOf p ≤ 700 * S + 1600 ∧
    pmsBP.timeOf p ≤ 200000 * S + 200000 ∧ pmsBP.spaceOf p ≤ 700 * S + 1600 ∧
    pmsBN.timeOf p ≤ 200000 * S + 200000 ∧ pmsBN.spaceOf p ≤ 700 * S + 1600 := by
  rcases p with ⟨B3, a, b⟩
  dsimp only
  set S := (a.length + b.length) * B3 + (a.length + b.length) + B3 +
    (natEnc B3).length + (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 1
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have ha_S : (listBitEnc intBitEnc a).length ≤ S := by dsimp only [S]; omega
  have hb_S : (listBitEnc intBitEnc b).length ≤ S := by dsimp only [S]; omega
  have h0_S : 0 ≤ S := Nat.zero_le S
  have hap_len := listBitEnc_map_nat_le_int posPart posPart_le_natAbs a
  have han_len := listBitEnc_map_nat_le_int negPart negPart_le_natAbs a
  have hbp_len := listBitEnc_map_nat_le_int posPart posPart_le_natAbs b
  have hbn_len := listBitEnc_map_nat_le_int negPart negPart_le_natAbs b
  have htB3 : pmsB3.timeOf (B3, (a, b)) ≤ 10 * S + 20 := by
    dsimp only [pmsB3]; rw [tm2Spec_fst_timeOf]; simp only [pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S, h0_S]
  have hsB3 : pmsB3.spaceOf (B3, (a, b)) ≤ 10 * S + 10 := by
    dsimp only [pmsB3]; rw [tm2Spec_fst_spaceOf]; simp only [pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S, h0_S]
  have htA : pmsA.timeOf (B3, (a, b)) ≤ 80 * S + 140 := by
    dsimp only [pmsA]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S, h0_S]
  have hsA : pmsA.spaceOf (B3, (a, b)) ≤ 40 * S + 40 := by
    dsimp only [pmsA]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S, h0_S]
  have htB : pmsB.timeOf (B3, (a, b)) ≤ 80 * S + 140 := by
    dsimp only [pmsB]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S, h0_S]
  have hsB : pmsB.spaceOf (B3, (a, b)) ≤ 40 * S + 40 := by
    dsimp only [pmsB]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hB3_S, ha_S, hb_S, h0_S]
  have hmp_t : ∀ xs : List ℤ, (tmListMap intBitEnc natEnc posPart tmPosPart).timeOf xs ≤
      12000 * (listBitEnc intBitEnc xs).length + 400 := by
    intro xs
    have hlin := tmListMap_timeOf_le_linear intBitEnc natEnc posPart tmPosPart 120 1 500 0 xs
      (fun z _ => tmPosPart_timeOf_le z)
      (fun z _ => by
        rw [intBitEnc_length, natEnc_length, natEnc_length]
        have := Nat.size_le_size (posPart_le_natAbs z); omega)
    have hml := listBitEnc_map_nat_le_int posPart posPart_le_natAbs xs
    omega
  have hmn_t : ∀ xs : List ℤ, (tmListMap intBitEnc natEnc negPart tmNegPart).timeOf xs ≤
      12000 * (listBitEnc intBitEnc xs).length + 400 := by
    intro xs
    have hlin := tmListMap_timeOf_le_linear intBitEnc natEnc negPart tmNegPart 120 1 500 0 xs
      (fun z _ => tmNegPart_timeOf_le z)
      (fun z _ => by
        rw [intBitEnc_length, natEnc_length, natEnc_length]
        have := Nat.size_le_size (negPart_le_natAbs z); omega)
    have hml := listBitEnc_map_nat_le_int negPart negPart_le_natAbs xs
    omega
  have hmp_s : ∀ xs : List ℤ, (tmListMap intBitEnc natEnc posPart tmPosPart).spaceOf xs ≤
      550 * (listBitEnc intBitEnc xs).length + 1400 := by
    intro xs
    have hs := tmListMap_spaceOf_le intBitEnc natEnc posPart tmPosPart xs (32 * (listBitEnc intBitEnc xs).length + 70)
      (fun z hz => by
        have h1 := tmPosPart_spaceOf_le z
        have h2 := elem_length_le_listBitEnc intBitEnc hz
        have h3 : (natEnc (posPart z)).length ≤ (intBitEnc z).length := by
          rw [intBitEnc_length, natEnc_length, natEnc_length]
          have := Nat.size_le_size (posPart_le_natAbs z); omega
        omega)
    have hml := listBitEnc_map_nat_le_int posPart posPart_le_natAbs xs
    omega
  have hmn_s : ∀ xs : List ℤ, (tmListMap intBitEnc natEnc negPart tmNegPart).spaceOf xs ≤
      550 * (listBitEnc intBitEnc xs).length + 1400 := by
    intro xs
    have hs := tmListMap_spaceOf_le intBitEnc natEnc negPart tmNegPart xs (32 * (listBitEnc intBitEnc xs).length + 70)
      (fun z hz => by
        have h1 := tmNegPart_spaceOf_le z
        have h2 := elem_length_le_listBitEnc intBitEnc hz
        have h3 : (natEnc (negPart z)).length ≤ (intBitEnc z).length := by
          rw [intBitEnc_length, natEnc_length, natEnc_length]
          have := Nat.size_le_size (negPart_le_natAbs z); omega
        omega)
    have hml := listBitEnc_map_nat_le_int negPart negPart_le_natAbs xs
    omega
  refine ⟨htB3, hsB3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pmsAP]; apply comp_time_bound; dsimp only; have := hmp_t a
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [htA, this, hap_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsAP]; apply comp_space_bound; dsimp only; have := hmp_s a
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hsA, this, hap_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsAN]; apply comp_time_bound; dsimp only; have := hmn_t a
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [htA, this, han_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsAN]; apply comp_space_bound; dsimp only; have := hmn_s a
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hsA, this, han_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsBP]; apply comp_time_bound; dsimp only; have := hmp_t b
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [htB, this, hbp_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsBP]; apply comp_space_bound; dsimp only; have := hmp_s b
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hsB, this, hbp_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsBN]; apply comp_time_bound; dsimp only; have := hmn_t b
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [htB, this, hbn_len, hB3_S, ha_S, hb_S, h0_S]
  · dsimp only [pmsBN]; apply comp_space_bound; dsimp only; have := hmn_s b
    simp only [polyMulIntInEnc, pairBitEnc_length]; linarith only [hsB, this, hbn_len, hB3_S, ha_S, hb_S, h0_S]

/-- Time bound for `tmPolyMulIntSigned M`:
`O(mulTimeBound M ((a.length + b.length) * B3) + (a.length + b.length) * (B3 + 1) + |B3| + |a| + |b| + 1)`. -/
theorem tmPolyMulIntSigned_timeOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (List ℤ × List ℤ)) :
    (tmPolyMulIntSigned M).timeOf p ≤
      16384 * mulTimeBound M ((p.2.1.length + p.2.2.length) * p.1) +
        1200000000 * ((p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) +
          p.1 + (natEnc p.1).length + (listBitEnc intBitEnc p.2.1).length +
          (listBitEnc intBitEnc p.2.2).length + 1) + 1200000000 := by
  rcases p with ⟨B3, a, b⟩
  dsimp only [tmPolyMulIntSigned, tmSpecCongr]
  set L := a.length + b.length
  set S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 1
  set Tmul := mulTimeBound M (L * B3)
  have hS_def : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 1 = S := rfl
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have ha_S : (listBitEnc intBitEnc a).length ≤ S := by dsimp only [S]; omega
  have hb_S : (listBitEnc intBitEnc b).length ≤ S := by dsimp only [S]; omega
  have hLB_S : L * B3 ≤ S := by dsimp only [S]; omega
  have hL_S : L ≤ S := by dsimp only [S]; omega
  have hB3v_S : B3 ≤ S := by dsimp only [S]; omega
  have h1_S : 1 ≤ S := by dsimp only [S]; omega
  have h0_S : 0 ≤ S := Nat.zero_le S
  have h0_Tmul : 0 ≤ Tmul := Nat.zero_le _
  obtain ⟨htB3, _, htAP, _, htAN, _, htBP, _, htBN, _⟩ := pms_posNeg_time_space (B3, (a, b))
  have htB3 : pmsB3.timeOf (B3, (a, b)) ≤ 10 * S + 20 := htB3
  have htAP : pmsAP.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 := htAP
  have htAN : pmsAN.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 := htAN
  have htBP : pmsBP.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 := htBP
  have htBN : pmsBN.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 := htBN
  have hin_l : (polyMulIntInEnc (B3, (a, b))).length =
      2 * (natEnc B3).length + 2 * (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 4 := by
    simp only [polyMulIntInEnc, pairBitEnc_length]; omega
  have hku_l : ∀ N : ℕ, (listBitEnc natEnc (kronUnpack B3 (a.length + b.length) N)).length ≤ 2 * (L * B3) + 2 * L := fun N => by
    have h := kronUnpack_bitLen_le B3 (a.length + b.length) N
    have h2L : 2 * (a.length + b.length) * B3 = 2 * ((a.length + b.length) * B3) := Nat.mul_assoc _ _ _
    change (listBitEnc natEnc (kronUnpack B3 (a.length + b.length) N)).length ≤
      2 * ((a.length + b.length) * B3) + 2 * (a.length + b.length)
    omega
  have hpm_step : ∀ (fa fb : ℤ → ℕ) (mA : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.1.map fa))
      (mB : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.2.map fb)),
      (∀ z, fa z ≤ z.natAbs) → (∀ z, fb z ≤ z.natAbs) →
      mA.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 →
      mB.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 →
      (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA mB)) (tmPolyMulInt M)).timeOf (B3, (a, b)) ≤
        64 * Tmul + 3500000 * S + 3600000 := by
    intro fa fb mA mB hfa hfb hmA hmB
    have hla := listBitEnc_map_nat_le_int fa hfa a
    have hlb := listBitEnc_map_nat_le_int fb hfb b
    have hPAB : (TM2Spec.pair mA mB).timeOf (B3, (a, b)) ≤ 800050 * S + 800050 := by
      apply pair_time_bound; dsimp only; rw [hin_l]
      linarith only [hmA, hmB, hla, hlb, hB3_S, ha_S, hb_S, h0_S]
    have hPall : (TM2Spec.pair pmsB3 (TM2Spec.pair mA mB)).timeOf (B3, (a, b)) ≤ 1600200 * S + 1600200 := by
      apply pair_time_bound; dsimp only; rw [hin_l, pairBitEnc_length]
      linarith only [htB3, hPAB, hla, hlb, hB3_S, ha_S, hb_S, h0_S]
    apply comp_time_bound; dsimp only
    have hpm := tmPolyMulInt_timeOf_le M (B3, (a.map fa, b.map fb))
    simp only [List.length_map] at hpm
    have hout := hku_l (kronPack B3 (a.map fa) * kronPack B3 (b.map fb))
    have hpm' : (tmPolyMulInt M).timeOf (B3, (a.map fa, b.map fb)) ≤
        32 * Tmul + 80000 * (L * B3 + L + B3 + (natEnc B3).length +
          (listBitEnc natEnc (a.map fa)).length + (listBitEnc natEnc (b.map fb)).length + 1) + 120000 := hpm
    rw [hin_l, pairBitEnc_length, pairBitEnc_length]; simp only [List.length_map]
    linarith only [hPall, hpm', hout, hla, hlb, hS_def, hB3_S, ha_S, hb_S, hLB_S, hL_S, hB3v_S, h1_S, h0_S, h0_Tmul]
  have hsum_step : ∀ (fa1 fb1 fa2 fb2 : ℤ → ℕ)
      (mA1 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.1.map fa1))
      (mB1 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.2.map fb1))
      (mA2 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.1.map fa2))
      (mB2 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.2.map fb2)),
      (∀ z, fa1 z ≤ z.natAbs) → (∀ z, fb1 z ≤ z.natAbs) → (∀ z, fa2 z ≤ z.natAbs) → (∀ z, fb2 z ≤ z.natAbs) →
      mA1.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 → mB1.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 →
      mA2.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 → mB2.timeOf (B3, (a, b)) ≤ 200000 * S + 200000 →
      let m1 := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA1 mB1)) (tmPolyMulInt M)
      let m2 := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA2 mB2)) (tmPolyMulInt M)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair m1 m2) (tmZipList natEnc natEnc))
        (tmListMap nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd)).timeOf (B3, (a, b)) ≤
        1024 * Tmul + 60000000 * S + 64000000 := by
    intro fa1 fb1 fa2 fb2 mA1 mB1 mA2 mB2 h1 h2 h3 h4 ht1 ht2 ht3 ht4
    dsimp only
    have hm1 := hpm_step fa1 fb1 mA1 mB1 h1 h2 ht1 ht2
    have hm2 := hpm_step fa2 fb2 mA2 mB2 h3 h4 ht3 ht4
    set u1 := kronUnpack B3 ((a.map fa1).length + (b.map fb1).length) (kronPack B3 (a.map fa1) * kronPack B3 (b.map fb1))
    set u2 := kronUnpack B3 ((a.map fa2).length + (b.map fb2).length) (kronPack B3 (a.map fa2) * kronPack B3 (b.map fb2))
    have hu1 : (listBitEnc natEnc u1).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [u1, List.length_map] using hku_l (kronPack B3 (a.map fa1) * kronPack B3 (b.map fb1))
    have hu2 : (listBitEnc natEnc u2).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [u2, List.length_map] using hku_l (kronPack B3 (a.map fa2) * kronPack B3 (b.map fb2))
    have hzip_l : (listBitEnc nat2Enc (u1.zip u2)).length ≤ 6 * (L * B3) + 6 * L := by
      have h : (listBitEnc nat2Enc (u1.zip u2)).length ≤ 2 * (listBitEnc natEnc u1).length + (listBitEnc natEnc u2).length :=
        listBitEnc_zip_length_le natEnc natEnc u1 u2
      omega
    have hsum_l : (listBitEnc natEnc ((u1.zip u2).map (fun q => q.1 + q.2))).length ≤ 18 * (L * B3) + 18 * L := by
      have h := listBitEnc_map_length_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) 1 1 (u1.zip u2) (fun q _ => by
        have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
      omega
    have hP12 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA1 mB1)) (tmPolyMulInt M))
        (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA2 mB2)) (tmPolyMulInt M))).timeOf (B3, (a, b)) ≤
        256 * Tmul + 14100000 * S + 14500000 := by
      apply pair_time_bound; dsimp only; rw [hin_l]
      linarith only [hm1, hm2, hu1, hu2, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Tmul]
    have hZip : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA1 mB1)) (tmPolyMulInt M))
        (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA2 mB2)) (tmPolyMulInt M))) (tmZipList natEnc natEnc)).timeOf (B3, (a, b)) ≤
        512 * Tmul + 28300000 * S + 29100000 := by
      apply comp_time_bound; dsimp only; have hzt := tmZipList_timeOf_le natEnc natEnc (u1, u2); dsimp only at hzt
      rw [hin_l, pairBitEnc_length]
      linarith only [hP12, hzt, hu1, hu2, hzip_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Tmul]
    have hMap : (tmListMap nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd).timeOf (u1.zip u2) ≤
        40000 * S + 500 := by
      have hlin := tmListMap_timeOf_le_linear nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd 10 1 34 1 (u1.zip u2)
        (fun q _ => by have := tmNatAdd_timeOf_le q; simp only [nat2Enc, pairBitEnc_length]; omega)
        (fun q _ => by have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
      linarith only [hlin, hzip_l, hsum_l, hLB_S, hL_S, h0_S]
    apply comp_time_bound; dsimp only; rw [hin_l]
    linarith only [hZip, hMap, hzip_l, hsum_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Tmul]
  have hPos : (pmsPosSum M).timeOf (B3, (a, b)) ≤ 1024 * Tmul + 60000000 * S + 64000000 :=
    hsum_step posPart posPart negPart negPart pmsAP pmsBP pmsAN pmsBN
      posPart_le_natAbs posPart_le_natAbs negPart_le_natAbs negPart_le_natAbs htAP htBP htAN htBN
  have hNeg : (pmsNegSum M).timeOf (B3, (a, b)) ≤ 1024 * Tmul + 60000000 * S + 64000000 :=
    hsum_step posPart negPart negPart posPart pmsAP pmsBN pmsAN pmsBP
      posPart_le_natAbs negPart_le_natAbs negPart_le_natAbs posPart_le_natAbs htAP htBN htAN htBP
  set posS := ((kronUnpack B3 ((a.map posPart).length + (b.map posPart).length)
      (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))).zip
    (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length)
      (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))).map (fun q => q.1 + q.2)
  set negS := ((kronUnpack B3 ((a.map posPart).length + (b.map negPart).length)
      (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))).zip
    (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length)
      (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))).map (fun q => q.1 + q.2)
  have hpos_l : (listBitEnc natEnc posS).length ≤ 18 * (L * B3) + 18 * L := by
    have h1 : (listBitEnc natEnc (kronUnpack B3 ((a.map posPart).length + (b.map posPart).length)
        (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))
    have h2 : (listBitEnc natEnc (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length)
        (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart))
    have hz := listBitEnc_zip_length_le natEnc natEnc
      (kronUnpack B3 ((a.map posPart).length + (b.map posPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart)))
      (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))
    have hm := listBitEnc_map_length_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) 1 1
      ((kronUnpack B3 ((a.map posPart).length + (b.map posPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))).zip
        (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart))))
      (fun q _ => by have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
    dsimp only [nat2Enc] at hm; dsimp only [posS]; omega
  have hneg_l : (listBitEnc natEnc negS).length ≤ 18 * (L * B3) + 18 * L := by
    have h1 : (listBitEnc natEnc (kronUnpack B3 ((a.map posPart).length + (b.map negPart).length)
        (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))
    have h2 : (listBitEnc natEnc (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length)
        (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart))
    have hz := listBitEnc_zip_length_le natEnc natEnc
      (kronUnpack B3 ((a.map posPart).length + (b.map negPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart)))
      (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))
    have hm := listBitEnc_map_length_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) 1 1
      ((kronUnpack B3 ((a.map posPart).length + (b.map negPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))).zip
        (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart))))
      (fun q _ => by have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
    dsimp only [nat2Enc] at hm; dsimp only [negS]; omega
  have hzip_l : (listBitEnc nat2Enc (posS.zip negS)).length ≤ 54 * (L * B3) + 54 * L := by
    have h : (listBitEnc nat2Enc (posS.zip negS)).length ≤ 2 * (listBitEnc natEnc posS).length + (listBitEnc natEnc negS).length :=
      listBitEnc_zip_length_le natEnc natEnc posS negS
    omega
  have hout_l : (listBitEnc intBitEnc ((posS.zip negS).map (fun q => (q.1 : ℤ) - (q.2 : ℤ)))).length ≤
      2 * (L * B3) + 6 * L := by
    have h := polyMulIntSignedFn_bitLen_le B3 a b
    have h2L : 2 * (a.length + b.length) * B3 = 2 * ((a.length + b.length) * B3) := Nat.mul_assoc _ _ _
    change (listBitEnc intBitEnc (polyMulIntSignedFn (B3, (a, b)))).length ≤
      2 * ((a.length + b.length) * B3) + 6 * (a.length + b.length)
    omega
  have hPair : (TM2Spec.pair (pmsPosSum M) (pmsNegSum M)).timeOf (B3, (a, b)) ≤
      4096 * Tmul + 240001000 * S + 256001000 := by
    apply pair_time_bound; dsimp only; rw [hin_l]
    linarith only [hPos, hNeg, hpos_l, hneg_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Tmul]
  have hZip : (TM2Spec.comp (TM2Spec.pair (pmsPosSum M) (pmsNegSum M)) (tmZipList natEnc natEnc)).timeOf (B3, (a, b)) ≤
      8192 * Tmul + 480010000 * S + 512005000 := by
    apply comp_time_bound; dsimp only; have hzt := tmZipList_timeOf_le natEnc natEnc (posS, negS); dsimp only at hzt
    rw [hin_l, pairBitEnc_length]
    linarith only [hPair, hzt, hpos_l, hneg_l, hzip_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Tmul]
  have hMap : (tmListMap nat2Enc intBitEnc (fun q : ℕ × ℕ => (q.1 : ℤ) - (q.2 : ℤ)) tmNatSubToInt).timeOf (posS.zip negS) ≤
      10000000 * S + 500 := by
    have hlin := tmListMap_timeOf_le_linear nat2Enc intBitEnc (fun q : ℕ × ℕ => (q.1 : ℤ) - (q.2 : ℤ))
      tmNatSubToInt 1400 1 3200 1 (posS.zip negS)
      (fun q _ => by have := tmNatSubToInt_timeOf_le q; simp only [nat2Enc, pairBitEnc_length]; omega)
      (fun q _ => by
        rw [intBitEnc_length]
        have hab : ((q.1 : ℤ) - (q.2 : ℤ)).natAbs ≤ q.1 + q.2 := by omega
        have hs := Nat.size_le_size hab
        have ha := natEnc_length_add_le q.1 q.2
        rw [natEnc_length] at ha ⊢; simp only [nat2Enc, pairBitEnc_length]; omega)
    linarith only [hlin, hzip_l, hout_l, hLB_S, hL_S, h0_S]
  apply comp_time_bound; dsimp only; rw [hin_l]
  linarith only [hZip, hMap, hzip_l, hout_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Tmul]

/-- Space bound for `tmPolyMulIntSigned M`:
`O(mulTimeBound M ((a.length + b.length) * B3) * maxPushCount M.tm + (a.length + b.length) * (B3 + 1) + |B3| + |a| + |b| + 1)`. -/
theorem tmPolyMulIntSigned_spaceOf_le
    (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (List ℤ × List ℤ)) :
    (tmPolyMulIntSigned M).spaceOf p ≤
      30 * mulTimeBound M ((p.2.1.length + p.2.2.length) * p.1) * maxPushCount M.tm +
        350000 * ((p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) +
          p.1 + (natEnc p.1).length + (listBitEnc intBitEnc p.2.1).length +
          (listBitEnc intBitEnc p.2.2).length + 1) + 100000 := by
  rcases p with ⟨B3, a, b⟩
  dsimp only [tmPolyMulIntSigned, tmSpecCongr]
  set L := a.length + b.length
  set S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 1
  set Smul := mulTimeBound M (L * B3) * maxPushCount M.tm
  have hS_def : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 1 = S := rfl
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have ha_S : (listBitEnc intBitEnc a).length ≤ S := by dsimp only [S]; omega
  have hb_S : (listBitEnc intBitEnc b).length ≤ S := by dsimp only [S]; omega
  have hLB_S : L * B3 ≤ S := by dsimp only [S]; omega
  have hL_S : L ≤ S := by dsimp only [S]; omega
  have hB3v_S : B3 ≤ S := by dsimp only [S]; omega
  have h1_S : 1 ≤ S := by dsimp only [S]; omega
  have h0_S : 0 ≤ S := Nat.zero_le S
  have h0_Smul : 0 ≤ Smul := Nat.zero_le _
  obtain ⟨_, hsB3, _, hsAP, _, hsAN, _, hsBP, _, hsBN⟩ := pms_posNeg_time_space (B3, (a, b))
  have hsB3 : pmsB3.spaceOf (B3, (a, b)) ≤ 10 * S + 10 := hsB3
  have hsAP : pmsAP.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 := hsAP
  have hsAN : pmsAN.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 := hsAN
  have hsBP : pmsBP.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 := hsBP
  have hsBN : pmsBN.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 := hsBN
  have hin_l : (polyMulIntInEnc (B3, (a, b))).length =
      2 * (natEnc B3).length + 2 * (listBitEnc intBitEnc a).length + (listBitEnc intBitEnc b).length + 4 := by
    simp only [polyMulIntInEnc, pairBitEnc_length]; omega
  have hku_l : ∀ N : ℕ, (listBitEnc natEnc (kronUnpack B3 (a.length + b.length) N)).length ≤ 2 * (L * B3) + 2 * L := fun N => by
    have h := kronUnpack_bitLen_le B3 (a.length + b.length) N
    have h2L : 2 * (a.length + b.length) * B3 = 2 * ((a.length + b.length) * B3) := Nat.mul_assoc _ _ _
    change (listBitEnc natEnc (kronUnpack B3 (a.length + b.length) N)).length ≤
      2 * ((a.length + b.length) * B3) + 2 * (a.length + b.length)
    omega
  have hpm_s : ∀ (fa fb : ℤ → ℕ) (mA : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.1.map fa))
      (mB : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.2.map fb)),
      (∀ z, fa z ≤ z.natAbs) → (∀ z, fb z ≤ z.natAbs) →
      mA.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 → mB.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 →
      (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA mB)) (tmPolyMulInt M)).spaceOf (B3, (a, b)) ≤
        6 * Smul + 2500 * S + 4400 := by
    intro fa fb mA mB hfa hfb hmA hmB
    have hla := listBitEnc_map_nat_le_int fa hfa a
    have hlb := listBitEnc_map_nat_le_int fb hfb b
    have hPAB : (TM2Spec.pair mA mB).spaceOf (B3, (a, b)) ≤ 1450 * S + 3300 := by
      apply pair_space_bound; dsimp only; rw [hin_l]
      linarith only [hmA, hmB, hla, hlb, hB3_S, ha_S, hb_S, h0_S]
    have hPall : (TM2Spec.pair pmsB3 (TM2Spec.pair mA mB)).spaceOf (B3, (a, b)) ≤ 1520 * S + 3400 := by
      apply pair_space_bound; dsimp only; rw [hin_l, pairBitEnc_length]
      linarith only [hsB3, hPAB, hla, hlb, hB3_S, ha_S, hb_S, h0_S]
    apply comp_space_bound; dsimp only
    have hpm := tmPolyMulInt_spaceOf_le M (B3, (a.map fa, b.map fb))
    simp only [List.length_map] at hpm
    have hout := hku_l (kronPack B3 (a.map fa) * kronPack B3 (b.map fb))
    have hpm' : (tmPolyMulInt M).spaceOf (B3, (a.map fa, b.map fb)) ≤
        Smul + 600 * (L * B3 + L + B3 + (natEnc B3).length +
          (listBitEnc natEnc (a.map fa)).length + (listBitEnc natEnc (b.map fb)).length + 1) + 600 := hpm
    rw [hin_l, pairBitEnc_length, pairBitEnc_length]; simp only [List.length_map]
    linarith only [hPall, hpm', hout, hla, hlb, hS_def, hB3_S, ha_S, hb_S, hLB_S, hL_S, hB3v_S, h1_S, h0_S, h0_Smul]
  have hsum_s : ∀ (fa1 fb1 fa2 fb2 : ℤ → ℕ)
      (mA1 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.1.map fa1))
      (mB1 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.2.map fb1))
      (mA2 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.1.map fa2))
      (mB2 : TM2Spec polyMulIntInEnc (listBitEnc natEnc) (fun q => q.2.2.map fb2)),
      (∀ z, fa1 z ≤ z.natAbs) → (∀ z, fb1 z ≤ z.natAbs) → (∀ z, fa2 z ≤ z.natAbs) → (∀ z, fb2 z ≤ z.natAbs) →
      mA1.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 → mB1.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 →
      mA2.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 → mB2.spaceOf (B3, (a, b)) ≤ 700 * S + 1600 →
      let m1 := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA1 mB1)) (tmPolyMulInt M)
      let m2 := TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA2 mB2)) (tmPolyMulInt M)
      (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair m1 m2) (tmZipList natEnc natEnc))
        (tmListMap nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd)).spaceOf (B3, (a, b)) ≤
        12 * Smul + 8000 * S + 11000 := by
    intro fa1 fb1 fa2 fb2 mA1 mB1 mA2 mB2 h1 h2 h3 h4 ht1 ht2 ht3 ht4
    dsimp only
    have hm1 := hpm_s fa1 fb1 mA1 mB1 h1 h2 ht1 ht2
    have hm2 := hpm_s fa2 fb2 mA2 mB2 h3 h4 ht3 ht4
    set u1 := kronUnpack B3 ((a.map fa1).length + (b.map fb1).length) (kronPack B3 (a.map fa1) * kronPack B3 (b.map fb1))
    set u2 := kronUnpack B3 ((a.map fa2).length + (b.map fb2).length) (kronPack B3 (a.map fa2) * kronPack B3 (b.map fb2))
    have hu1 : (listBitEnc natEnc u1).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [u1, List.length_map] using hku_l (kronPack B3 (a.map fa1) * kronPack B3 (b.map fb1))
    have hu2 : (listBitEnc natEnc u2).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [u2, List.length_map] using hku_l (kronPack B3 (a.map fa2) * kronPack B3 (b.map fb2))
    have hzip_l : (listBitEnc nat2Enc (u1.zip u2)).length ≤ 6 * (L * B3) + 6 * L := by
      have h : (listBitEnc nat2Enc (u1.zip u2)).length ≤ 2 * (listBitEnc natEnc u1).length + (listBitEnc natEnc u2).length :=
        listBitEnc_zip_length_le natEnc natEnc u1 u2
      omega
    have hsum_l : (listBitEnc natEnc ((u1.zip u2).map (fun q => q.1 + q.2))).length ≤ 18 * (L * B3) + 18 * L := by
      have h := listBitEnc_map_length_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) 1 1 (u1.zip u2) (fun q _ => by
        have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
      omega
    have hP12 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA1 mB1)) (tmPolyMulInt M))
        (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA2 mB2)) (tmPolyMulInt M))).spaceOf (B3, (a, b)) ≤
        12 * Smul + 5200 * S + 9000 := by
      apply pair_space_bound; dsimp only; rw [hin_l]
      linarith only [hm1, hm2, hu1, hu2, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Smul]
    have hZip : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA1 mB1)) (tmPolyMulInt M))
        (TM2Spec.comp (TM2Spec.pair pmsB3 (TM2Spec.pair mA2 mB2)) (tmPolyMulInt M))) (tmZipList natEnc natEnc)).spaceOf (B3, (a, b)) ≤
        12 * Smul + 5500 * S + 9200 := by
      apply comp_space_bound; dsimp only; have hzs := tmZipList_spaceOf_le natEnc natEnc (u1, u2); dsimp only at hzs
      rw [hin_l, pairBitEnc_length]
      linarith only [hP12, hzs, hu1, hu2, hzip_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Smul]
    have hMap : (tmListMap nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd).spaceOf (u1.zip u2) ≤
        2200 * S + 500 := by
      have hm := tmListMap_spaceOf_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) tmNatAdd (u1.zip u2)
        (6 * (listBitEnc nat2Enc (u1.zip u2)).length + 12) (fun q hq => by
          have h1 := tmNatAdd_spaceOf_le q
          have h2 := elem_length_le_listBitEnc nat2Enc hq
          have h3 := natEnc_length_add_le q.1 q.2
          simp only [nat2Enc, pairBitEnc_length] at h2 ⊢; omega)
      linarith only [hm, hzip_l, hsum_l, hLB_S, hL_S, h0_S]
    apply comp_space_bound; dsimp only; rw [hin_l]
    linarith only [hZip, hMap, hzip_l, hsum_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Smul]
  have hPos : (pmsPosSum M).spaceOf (B3, (a, b)) ≤ 12 * Smul + 8000 * S + 11000 :=
    hsum_s posPart posPart negPart negPart pmsAP pmsBP pmsAN pmsBN
      posPart_le_natAbs posPart_le_natAbs negPart_le_natAbs negPart_le_natAbs hsAP hsBP hsAN hsBN
  have hNeg : (pmsNegSum M).spaceOf (B3, (a, b)) ≤ 12 * Smul + 8000 * S + 11000 :=
    hsum_s posPart negPart negPart posPart pmsAP pmsBN pmsAN pmsBP
      posPart_le_natAbs negPart_le_natAbs negPart_le_natAbs posPart_le_natAbs hsAP hsBN hsAN hsBP
  set posS := ((kronUnpack B3 ((a.map posPart).length + (b.map posPart).length)
      (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))).zip
    (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length)
      (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))).map (fun q => q.1 + q.2)
  set negS := ((kronUnpack B3 ((a.map posPart).length + (b.map negPart).length)
      (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))).zip
    (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length)
      (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))).map (fun q => q.1 + q.2)
  have hpos_l : (listBitEnc natEnc posS).length ≤ 18 * (L * B3) + 18 * L := by
    have h1 : (listBitEnc natEnc (kronUnpack B3 ((a.map posPart).length + (b.map posPart).length)
        (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))
    have h2 : (listBitEnc natEnc (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length)
        (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart))
    have hz := listBitEnc_zip_length_le natEnc natEnc
      (kronUnpack B3 ((a.map posPart).length + (b.map posPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart)))
      (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))
    have hm := listBitEnc_map_length_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) 1 1
      ((kronUnpack B3 ((a.map posPart).length + (b.map posPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))).zip
        (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart))))
      (fun q _ => by have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
    dsimp only [nat2Enc] at hm; dsimp only [posS]; omega
  have hneg_l : (listBitEnc natEnc negS).length ≤ 18 * (L * B3) + 18 * L := by
    have h1 : (listBitEnc natEnc (kronUnpack B3 ((a.map posPart).length + (b.map negPart).length)
        (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))
    have h2 : (listBitEnc natEnc (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length)
        (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))).length ≤ 2 * (L * B3) + 2 * L := by
      simpa only [List.length_map] using hku_l (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart))
    have hz := listBitEnc_zip_length_le natEnc natEnc
      (kronUnpack B3 ((a.map posPart).length + (b.map negPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart)))
      (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))
    have hm := listBitEnc_map_length_le nat2Enc natEnc (fun q : ℕ × ℕ => q.1 + q.2) 1 1
      ((kronUnpack B3 ((a.map posPart).length + (b.map negPart).length) (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))).zip
        (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length) (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart))))
      (fun q _ => by have := natEnc_length_add_le q.1 q.2; simp only [nat2Enc, pairBitEnc_length]; omega)
    dsimp only [nat2Enc] at hm; dsimp only [negS]; omega
  have hzip_l : (listBitEnc nat2Enc (posS.zip negS)).length ≤ 54 * (L * B3) + 54 * L := by
    have h : (listBitEnc nat2Enc (posS.zip negS)).length ≤ 2 * (listBitEnc natEnc posS).length + (listBitEnc natEnc negS).length :=
      listBitEnc_zip_length_le natEnc natEnc posS negS
    omega
  have hout_l : (listBitEnc intBitEnc ((posS.zip negS).map (fun q => (q.1 : ℤ) - (q.2 : ℤ)))).length ≤
      2 * (L * B3) + 6 * L := by
    have h := polyMulIntSignedFn_bitLen_le B3 a b
    have h2L : 2 * (a.length + b.length) * B3 = 2 * ((a.length + b.length) * B3) := Nat.mul_assoc _ _ _
    change (listBitEnc intBitEnc (polyMulIntSignedFn (B3, (a, b)))).length ≤
      2 * ((a.length + b.length) * B3) + 6 * (a.length + b.length)
    omega
  have hPair : (TM2Spec.pair (pmsPosSum M) (pmsNegSum M)).spaceOf (B3, (a, b)) ≤
      24 * Smul + 16400 * S + 22400 := by
    apply pair_space_bound; dsimp only; rw [hin_l]
    linarith only [hPos, hNeg, hpos_l, hneg_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Smul]
  have hZip : (TM2Spec.comp (TM2Spec.pair (pmsPosSum M) (pmsNegSum M)) (tmZipList natEnc natEnc)).spaceOf (B3, (a, b)) ≤
      24 * Smul + 20000 * S + 24000 := by
    apply comp_space_bound; dsimp only; have hzs := tmZipList_spaceOf_le natEnc natEnc (posS, negS); dsimp only at hzs
    rw [hin_l, pairBitEnc_length]
    linarith only [hPair, hzs, hpos_l, hneg_l, hzip_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Smul]
  have hMap : (tmListMap nat2Enc intBitEnc (fun q : ℕ × ℕ => (q.1 : ℤ) - (q.2 : ℤ)) tmNatSubToInt).spaceOf (posS.zip negS) ≤
      280000 * S + 6000 := by
    have hm := tmListMap_spaceOf_le nat2Enc intBitEnc (fun q : ℕ × ℕ => (q.1 : ℤ) - (q.2 : ℤ))
      tmNatSubToInt (posS.zip negS) (150 * (listBitEnc nat2Enc (posS.zip negS)).length + 270) (fun q hq => by
        have h1 := tmNatSubToInt_spaceOf_le q
        have h2 := elem_length_le_listBitEnc nat2Enc hq
        have h3 : (intBitEnc ((q.1 : ℤ) - (q.2 : ℤ))).length ≤ (nat2Enc q).length + 2 := by
          rw [intBitEnc_length]
          have hab : ((q.1 : ℤ) - (q.2 : ℤ)).natAbs ≤ q.1 + q.2 := by omega
          have hs := Nat.size_le_size hab
          have ha := natEnc_length_add_le q.1 q.2
          rw [natEnc_length] at ha ⊢; simp only [nat2Enc, pairBitEnc_length]; omega
        simp only [nat2Enc, pairBitEnc_length] at h2 h3 ⊢; omega)
    linarith only [hm, hzip_l, hout_l, hLB_S, hL_S, h0_S]
  apply comp_space_bound; dsimp only; rw [hin_l]
  have h30Smul : 30 * mulTimeBound M ((a.length + b.length) * B3) * maxPushCount M.tm = 30 * Smul :=
    Nat.mul_assoc _ _ _
  rw [h30Smul]
  linarith only [hZip, hMap, hzip_l, hout_l, hB3_S, ha_S, hb_S, hLB_S, hL_S, h0_S, h0_Smul]

/-! ### Fixed-Point Complex Primitives, Chirp Scaling/Generation & Bluestein DFT/IDFT -/

lemma pairBitEnc_len {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (a : α) (b : β) :
    (pairBitEnc ea eb (a, b)).length = 2 * (ea a).length + (eb b).length + 2 := by
  rw [pairBitEnc_length]; dsimp only; omega

lemma fxComplexEnc_fst_le (z : FxComplex) : (intBitEnc z.1).length ≤ (fxComplexEnc z).length := by
  rw [fxComplexEnc_length, intBitEnc_length]; omega

lemma fxComplexEnc_snd_le (z : FxComplex) : (intBitEnc z.2).length ≤ (fxComplexEnc z).length := by
  rw [fxComplexEnc_length, intBitEnc_length]; omega

lemma fxComplexEnc_fxConj_length (z : FxComplex) :
    (fxComplexEnc (fxConj z)).length = (fxComplexEnc z).length := by
  simp only [fxComplexEnc_length, fxConj, Int.natAbs_neg]

lemma intBitEnc_intDivPow2_length_le (B : ℕ) (z : ℤ) :
    (intBitEnc (intDivPow2 B z)).length ≤ (intBitEnc z).length := by
  rw [intBitEnc_length, intBitEnc_length, natEnc_length, natEnc_length]
  have hab : (intDivPow2 B z).natAbs ≤ z.natAbs := by
    unfold intDivPow2
    split_ifs
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.div_le_self _ _
    · rw [Int.natAbs_natCast]; exact Nat.div_le_self _ _
  have := Nat.size_le_size hab; omega

lemma fxComplexEnc_shiftR_length_le (B : ℕ) (z : FxComplex) :
    (fxComplexEnc (intDivPow2 B z.1, intDivPow2 B z.2)).length ≤ (fxComplexEnc z).length := by
  have h1 := intBitEnc_intDivPow2_length_le B z.1
  have h2 := intBitEnc_intDivPow2_length_le B z.2
  simp only [fxComplexEnc, pairBitEnc_length]; omega

lemma fxComplexEnc_fxMul_length_le (B : ℕ) (z w : FxComplex) :
    (fxComplexEnc (fxMul B z w)).length ≤ 6 * ((fxComplexEnc z).length + (fxComplexEnc w).length) + 18 := by
  have hre : (intBitEnc (z.1 * w.1 - z.2 * w.2)).length ≤ (fxComplexEnc z).length + (fxComplexEnc w).length + 4 := by
    rw [intBitEnc_length]
    have hab : (z.1 * w.1 - z.2 * w.2).natAbs ≤ z.1.natAbs * w.1.natAbs + z.2.natAbs * w.2.natAbs := by
      have h1 := Int.natAbs_add_le (z.1 * w.1) (-(z.2 * w.2))
      simpa [sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_mul] using h1
    have hs := Nat.size_le_size hab
    have hadd := natEnc_length_add_le (z.1.natAbs * w.1.natAbs) (z.2.natAbs * w.2.natAbs)
    have hm1 := natEnc_length_mul_le z.1.natAbs w.1.natAbs
    have hm2 := natEnc_length_mul_le z.2.natAbs w.2.natAbs
    have hz1 := fxComplexEnc_fst_le z; have hz2 := fxComplexEnc_snd_le z
    have hw1 := fxComplexEnc_fst_le w; have hw2 := fxComplexEnc_snd_le w
    rw [intBitEnc_length, natEnc_length] at hz1 hz2 hw1 hw2
    simp only [natEnc_length] at hadd hm1 hm2 ⊢
    omega
  have him : (intBitEnc (z.1 * w.2 + z.2 * w.1)).length ≤ (fxComplexEnc z).length + (fxComplexEnc w).length + 4 := by
    rw [intBitEnc_length]
    have hab : (z.1 * w.2 + z.2 * w.1).natAbs ≤ z.1.natAbs * w.2.natAbs + z.2.natAbs * w.1.natAbs := by
      have h1 := Int.natAbs_add_le (z.1 * w.2) (z.2 * w.1)
      simpa [Int.natAbs_mul] using h1
    have hs := Nat.size_le_size hab
    have hadd := natEnc_length_add_le (z.1.natAbs * w.2.natAbs) (z.2.natAbs * w.1.natAbs)
    have hm1 := natEnc_length_mul_le z.1.natAbs w.2.natAbs
    have hm2 := natEnc_length_mul_le z.2.natAbs w.1.natAbs
    have hz1 := fxComplexEnc_fst_le z; have hz2 := fxComplexEnc_snd_le z
    have hw1 := fxComplexEnc_fst_le w; have hw2 := fxComplexEnc_snd_le w
    rw [intBitEnc_length, natEnc_length] at hz1 hz2 hw1 hw2
    simp only [natEnc_length] at hadd hm1 hm2 ⊢
    omega
  have h1 := intBitEnc_intDivPow2_length_le B (z.1 * w.1 - z.2 * w.2)
  have h2 := intBitEnc_intDivPow2_length_le B (z.1 * w.2 + z.2 * w.1)
  have hfx : (fxComplexEnc (fxMul B z w)).length =
      2 * (intBitEnc (intDivPow2 B (z.1 * w.1 - z.2 * w.2))).length +
      (intBitEnc (intDivPow2 B (z.1 * w.2 + z.2 * w.1))).length + 2 :=
    pairBitEnc_len intBitEnc intBitEnc _ _
  omega

lemma listBitEnc_length_le_of_uniform {α : Type} (ea : α → List Bool) (W : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (ea x).length ≤ W) :
    (listBitEnc ea xs).length ≤ xs.length * (2 * W + 2) := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    linarith only [hx, hr]

/-- `tmFxConj`: complex conjugation `(re, im) ↦ (re, -im)` in linear time and space. -/
noncomputable def tmFxConj : TM2Spec fxComplexEnc fxComplexEnc fxConj :=
  TM2Spec.pair (TM2Spec.fst intBitEnc intBitEnc)
    (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg)

lemma tmFxConj_timeOf_le (z : FxComplex) :
    tmFxConj.timeOf z ≤ 36000 * (fxComplexEnc z).length + 72000 := by
  dsimp only [tmFxConj]
  set L := (fxComplexEnc z).length
  have h1 : (TM2Spec.fst intBitEnc intBitEnc).timeOf z ≤ 6 * L + 20 := by
    rw [tm2Spec_fst_timeOf]; have := fxComplexEnc_fst_le z; have := fxComplexEnc_snd_le z; omega
  have h2 : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg).timeOf z ≤ 17000 * L + 34000 := by
    apply comp_time_bound; rw [tm2Spec_snd_timeOf]
    have hn := tmIntNeg_timeOf_le z.2
    have hre := fxComplexEnc_fst_le z; have him := fxComplexEnc_snd_le z
    have hneg : (intBitEnc (-z.2)).length = (intBitEnc z.2).length := by simp [intBitEnc_length, Int.natAbs_neg]
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = L := rfl
    rw [hL, hneg]; omega
  apply pair_time_bound
  have hre := fxComplexEnc_fst_le z; have him := fxComplexEnc_snd_le z
  have hneg : (intBitEnc (-z.2)).length = (intBitEnc z.2).length := by simp [intBitEnc_length, Int.natAbs_neg]
  have hL : (pairBitEnc intBitEnc intBitEnc z).length = L := rfl
  rw [hL, hneg]; omega

lemma tmFxConj_spaceOf_le (z : FxComplex) :
    tmFxConj.spaceOf z ≤ 500 * (fxComplexEnc z).length + 720 := by
  dsimp only [tmFxConj]
  set L := (fxComplexEnc z).length
  have h1 : (TM2Spec.fst intBitEnc intBitEnc).spaceOf z ≤ 6 * L + 10 := by
    rw [tm2Spec_fst_spaceOf]; have := fxComplexEnc_fst_le z; have := fxComplexEnc_snd_le z; omega
  have h2 : (TM2Spec.comp (TM2Spec.snd intBitEnc intBitEnc) tmIntNeg).spaceOf z ≤ 450 * L + 640 := by
    apply comp_space_bound; rw [tm2Spec_snd_spaceOf]
    have hn := tmIntNeg_spaceOf_le z.2
    have hre := fxComplexEnc_fst_le z; have him := fxComplexEnc_snd_le z
    have hneg : (intBitEnc (-z.2)).length = (intBitEnc z.2).length := by simp [intBitEnc_length, Int.natAbs_neg]
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = L := rfl
    rw [hL, hneg]; omega
  apply pair_space_bound
  have hre := fxComplexEnc_fst_le z; have him := fxComplexEnc_snd_le z
  have hneg : (intBitEnc (-z.2)).length = (intBitEnc z.2).length := by simp [intBitEnc_length, Int.natAbs_neg]
  have hL : (pairBitEnc intBitEnc intBitEnc z).length = L := rfl
  rw [hL, hneg]; omega

/-- `tmFxShiftR`: scales a fixed-point complex number right by `2^B` componentwise. -/
noncomputable def tmFxShiftR :
    TM2Spec (pairBitEnc natEnc fxComplexEnc) fxComplexEnc
      (fun p : ℕ × FxComplex => (intDivPow2 p.1 p.2.1, intDivPow2 p.1 p.2.2)) :=
  let mB := TM2Spec.fst natEnc fxComplexEnc
  let mRe := TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc)
  let mIm := TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc)
  TM2Spec.pair (TM2Spec.comp (TM2Spec.pair mB mRe) tmIntShiftR)
    (TM2Spec.comp (TM2Spec.pair mB mIm) tmIntShiftR)

lemma tmFxShiftR_timeOf_le (p : ℕ × FxComplex) :
    tmFxShiftR.timeOf p ≤ 32000 * (p.1 + (natEnc p.1).length + (fxComplexEnc p.2).length) + 80000 := by
  rcases p with ⟨B, z⟩
  dsimp only [tmFxShiftR]
  set S := B + (natEnc B).length + (fxComplexEnc z).length
  have hre := fxComplexEnc_fst_le z; have him := fxComplexEnc_snd_le z
  have hsh1 := intBitEnc_intDivPow2_length_le B z.1
  have hsh2 := intBitEnc_intDivPow2_length_le B z.2
  have hin : (pairBitEnc natEnc fxComplexEnc (B, z)).length ≤ 2 * S + 2 := by
    rw [pairBitEnc_len natEnc fxComplexEnc]; omega
  have hB : (TM2Spec.fst natEnc fxComplexEnc).timeOf (B, z) ≤ 10 * S + 20 := by
    rw [tm2Spec_fst_timeOf]; dsimp only [S]; omega
  have hRe : (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc)).timeOf (B, z) ≤ 50 * S + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; (try dsimp only)
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl
    rw [hL]; dsimp only [S] at hin ⊢; omega
  have hIm : (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc)).timeOf (B, z) ≤ 50 * S + 120 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; (try dsimp only)
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl
    rw [hL]; dsimp only [S] at hin ⊢; omega
  have hPRe : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc))).timeOf (B, z) ≤ 160 * S + 360 := by
    apply pair_time_bound; dsimp only; omega
  have hPIm : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc))).timeOf (B, z) ≤ 160 * S + 360 := by
    apply pair_time_bound; dsimp only; omega
  have hShRe : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc))) tmIntShiftR).timeOf (B, z) ≤
      7400 * S + 19000 := by
    apply comp_time_bound; dsimp only; have ht := tmIntShiftR_timeOf_le (B, z.1); dsimp only at ht
    have hpe : (pairBitEnc natEnc intBitEnc (B, z.1)).length = 2 * (natEnc B).length + (intBitEnc z.1).length + 2 :=
      pairBitEnc_len natEnc intBitEnc B z.1
    rw [hpe]; omega
  have hShIm : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc))) tmIntShiftR).timeOf (B, z) ≤
      7400 * S + 19000 := by
    apply comp_time_bound; dsimp only; have ht := tmIntShiftR_timeOf_le (B, z.2); dsimp only at ht
    have hpe : (pairBitEnc natEnc intBitEnc (B, z.2)).length = 2 * (natEnc B).length + (intBitEnc z.2).length + 2 :=
      pairBitEnc_len natEnc intBitEnc B z.2
    rw [hpe]; omega
  apply pair_time_bound; dsimp only; omega

lemma tmFxShiftR_spaceOf_le (p : ℕ × FxComplex) :
    tmFxShiftR.spaceOf p ≤ 900 * (p.1 + (natEnc p.1).length + (fxComplexEnc p.2).length) + 1600 := by
  rcases p with ⟨B, z⟩
  dsimp only [tmFxShiftR]
  set S := B + (natEnc B).length + (fxComplexEnc z).length
  have hre := fxComplexEnc_fst_le z; have him := fxComplexEnc_snd_le z
  have hsh1 := intBitEnc_intDivPow2_length_le B z.1
  have hsh2 := intBitEnc_intDivPow2_length_le B z.2
  have hin : (pairBitEnc natEnc fxComplexEnc (B, z)).length ≤ 2 * S + 2 := by
    rw [pairBitEnc_len natEnc fxComplexEnc]; omega
  have hB : (TM2Spec.fst natEnc fxComplexEnc).spaceOf (B, z) ≤ 8 * S + 16 := by
    rw [tm2Spec_fst_spaceOf]; dsimp only [S]; omega
  have hRe : (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc)).spaceOf (B, z) ≤ 24 * S + 44 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; (try dsimp only)
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl
    rw [hL]; dsimp only [S] at hin ⊢; omega
  have hIm : (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc)).spaceOf (B, z) ≤ 24 * S + 44 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; (try dsimp only)
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl
    rw [hL]; dsimp only [S] at hin ⊢; omega
  have hPRe : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc))).spaceOf (B, z) ≤ 50 * S + 90 := by
    apply pair_space_bound; dsimp only; omega
  have hPIm : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc))).spaceOf (B, z) ≤ 50 * S + 90 := by
    apply pair_space_bound; dsimp only; omega
  have hShRe : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.fst intBitEnc intBitEnc))) tmIntShiftR).spaceOf (B, z) ≤
      400 * S + 700 := by
    apply comp_space_bound; dsimp only; have hs := tmIntShiftR_spaceOf_le (B, z.1); dsimp only at hs
    have hpe : (pairBitEnc natEnc intBitEnc (B, z.1)).length = 2 * (natEnc B).length + (intBitEnc z.1).length + 2 :=
      pairBitEnc_len natEnc intBitEnc B z.1
    rw [hpe]; omega
  have hShIm : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
      (TM2Spec.comp (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.snd intBitEnc intBitEnc))) tmIntShiftR).spaceOf (B, z) ≤
      400 * S + 700 := by
    apply comp_space_bound; dsimp only; have hs := tmIntShiftR_spaceOf_le (B, z.2); dsimp only at hs
    have hpe : (pairBitEnc natEnc intBitEnc (B, z.2)).length = 2 * (natEnc B).length + (intBitEnc z.2).length + 2 :=
      pairBitEnc_len natEnc intBitEnc B z.2
    rw [hpe]; omega
  apply pair_space_bound; dsimp only; omega

private lemma listBitEnc_shiftRFx_length_le (B : ℕ) (xs : List FxComplex) :
    (listBitEnc fxComplexEnc (xs.map fun z => (intDivPow2 B z.1, intDivPow2 B z.2))).length ≤
      (listBitEnc fxComplexEnc xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have h1 := fxComplexEnc_shiftR_length_le B x
    simp only [List.map_cons, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    omega

private lemma listScanTime_const_linear {S α β : Type} (ea : α → List Bool)
    (f : S → α → β) (t : S × α → ℕ) (st : S) (A C : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, t (st, x) ≤ A * (ea x).length + C) :
    listScanTime (fun p : S × α => (p.1, f p.1 p.2)) t st xs ≤
      A * (listBitEnc ea xs).length + xs.length * C := by
  induction xs with
  | nil => simp [listScanTime]
  | cons x rest ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [listScanTime, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    have hmul : A * (ea x).length ≤ A * (2 * (ea x).length + 2) := Nat.mul_le_mul_left A (by omega)
    have hdist : A * (2 * (ea x).length + 2 + (listBitEnc ea rest).length) =
        A * (2 * (ea x).length + 2) + A * (listBitEnc ea rest).length := Nat.mul_add _ _ _
    have hcdist : (rest.length + 1) * C = rest.length * C + C := Nat.succ_mul _ _
    linarith only [hx, hr, hmul, hdist, hcdist]

/-- `tmListShiftRFx`: shifts every fixed-point complex entry of a list right by `2^B` in
linear time `O(J * (B + |B| + 1) + |xs|)` and space `O(B + |B| + |xs|)`! -/
noncomputable def tmListShiftRFx :
    TM2Spec (pairBitEnc natEnc (listBitEnc fxComplexEnc)) (listBitEnc fxComplexEnc)
      (fun p : ℕ × List FxComplex => p.2.map fun z => (intDivPow2 p.1 z.1, intDivPow2 p.1 z.2)) :=
  tmSpecCongr
    (tmListScanMap natEnc fxComplexEnc fxComplexEnc
      (fun q : ℕ × FxComplex => (q.1, (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2)))
      (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR))
    (fun p => listScanMap_const (fun B z => (intDivPow2 B z.1, intDivPow2 B z.2)) p.1 p.2)

lemma tmListShiftRFx_timeOf_le (p : ℕ × List FxComplex) :
    tmListShiftRFx.timeOf p ≤
      140000 * (p.2.length * (p.1 + (natEnc p.1).length + 3) +
        (listBitEnc fxComplexEnc p.2).length + (natEnc p.1).length + 1) := by
  rcases p with ⟨B, xs⟩
  dsimp only [tmListShiftRFx, tmSpecCongr]
  have hmap : listScanMap (fun q : ℕ × FxComplex => (q.1, (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2))) B xs =
      xs.map (fun z => (intDivPow2 B z.1, intDivPow2 B z.2)) :=
    listScanMap_const (fun B z => (intDivPow2 B z.1, intDivPow2 B z.2)) B xs
  have h1 := tmListScanMap_timeOf_le natEnc fxComplexEnc fxComplexEnc
    (fun q : ℕ × FxComplex => (q.1, (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2)))
    (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR) (B, xs)
  dsimp only at h1; rw [hmap] at h1
  have hstep : ∀ z ∈ xs,
      2 * (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR).timeOf (B, z) +
        6 * (natEnc B).length + 8 * (fxComplexEnc z).length + 18 * (natEnc B).length +
        6 * (fxComplexEnc (intDivPow2 B z.1, intDivPow2 B z.2)).length + 52 ≤
      135000 * (fxComplexEnc z).length + (135000 * (B + (natEnc B).length) + 330000) := by
    intro z _
    have hsh := fxComplexEnc_shiftR_length_le B z
    have hP : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR).timeOf (B, z) ≤
        65000 * (B + (natEnc B).length + (fxComplexEnc z).length) + 162000 := by
      apply pair_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only)
      have ht := tmFxShiftR_timeOf_le (B, z); dsimp only at ht
      have hpe : (pairBitEnc natEnc fxComplexEnc (B, z)).length = 2 * (natEnc B).length + (fxComplexEnc z).length + 2 :=
        pairBitEnc_len natEnc fxComplexEnc B z
      rw [hpe]; omega
    omega
  have hscan := listScanTime_const_linear fxComplexEnc
    (fun B z => (intDivPow2 B z.1, intDivPow2 B z.2))
    (fun q => 2 * (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR).timeOf q +
      6 * (natEnc q.1).length + 8 * (fxComplexEnc q.2).length + 18 * (natEnc q.1).length +
      6 * (fxComplexEnc (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2)).length + 52)
    B 135000 (135000 * (B + (natEnc B).length) + 330000) xs hstep
  have hout := listBitEnc_shiftRFx_length_le B xs
  have hmul : xs.length * (135000 * (B + (natEnc B).length) + 330000) ≤
      135000 * (xs.length * (B + (natEnc B).length + 3)) := by
    have hle : 135000 * (B + (natEnc B).length) + 330000 ≤ 135000 * (B + (natEnc B).length + 3) := by omega
    calc xs.length * (135000 * (B + (natEnc B).length) + 330000)
        ≤ xs.length * (135000 * (B + (natEnc B).length + 3)) := Nat.mul_le_mul_left _ hle
      _ = 135000 * (xs.length * (B + (natEnc B).length + 3)) := by ring
  omega

lemma tmListShiftRFx_spaceOf_le (p : ℕ × List FxComplex) :
    tmListShiftRFx.spaceOf p ≤
      1000 * (p.1 + (natEnc p.1).length + (listBitEnc fxComplexEnc p.2).length + 2) := by
  rcases p with ⟨B, xs⟩
  dsimp only [tmListShiftRFx, tmSpecCongr]
  have hmap : listScanMap (fun q : ℕ × FxComplex => (q.1, (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2))) B xs =
      xs.map (fun z => (intDivPow2 B z.1, intDivPow2 B z.2)) :=
    listScanMap_const (fun B z => (intDivPow2 B z.1, intDivPow2 B z.2)) B xs
  have h1 := tmListScanMap_spaceOf_le natEnc fxComplexEnc fxComplexEnc
    (fun q : ℕ × FxComplex => (q.1, (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2)))
    (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR) (B, xs)
  dsimp only at h1; rw [hmap] at h1
  have hscan : listScanSpace (fun q : ℕ × FxComplex => (q.1, (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2)))
      (fun q => (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR).spaceOf q +
        4 * (natEnc q.1).length + 2 * (fxComplexEnc q.2).length +
        4 * (natEnc q.1).length + 2 * (fxComplexEnc (intDivPow2 q.1 q.2.1, intDivPow2 q.1 q.2.2)).length + 12)
      B xs ≤ 950 * (B + (natEnc B).length + (listBitEnc fxComplexEnc xs).length) + 1700 := by
    refine listScanSpace_le_of_uniform _ _ (fun s => s = B) _ B xs rfl (fun s z hs hz => ?_)
    subst s
    refine ⟨?_, rfl⟩
    have hsh := fxComplexEnc_shiftR_length_le B z
    have hze := elem_length_le_listBitEnc fxComplexEnc hz
    have hP : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc) tmFxShiftR).spaceOf (B, z) ≤
        930 * (B + (natEnc B).length + (fxComplexEnc z).length) + 1650 := by
      apply pair_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only)
      have hs := tmFxShiftR_spaceOf_le (B, z); dsimp only at hs
      have hpe : (pairBitEnc natEnc fxComplexEnc (B, z)).length = 2 * (natEnc B).length + (fxComplexEnc z).length + 2 :=
        pairBitEnc_len natEnc fxComplexEnc B z
      rw [hpe]; omega
    dsimp only; omega
  have hout := listBitEnc_shiftRFx_length_le B xs
  have hpe : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (B, xs)).length =
      2 * (natEnc B).length + (listBitEnc fxComplexEnc xs).length + 2 :=
    pairBitEnc_len natEnc (listBitEnc fxComplexEnc) B xs
  rw [hpe] at h1; omega

/-- Encoding for `tmFxMul M` input `(B, (z, w))`. -/
abbrev fxMulInEnc : ℕ × (FxComplex × FxComplex) → List Bool :=
  pairBitEnc natEnc (pairBitEnc fxComplexEnc fxComplexEnc)

private noncomputable def fxmB : TM2Spec fxMulInEnc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc (pairBitEnc fxComplexEnc fxComplexEnc)
private noncomputable def fxmZ : TM2Spec fxMulInEnc fxComplexEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc fxComplexEnc)) (TM2Spec.fst fxComplexEnc fxComplexEnc)
private noncomputable def fxmW : TM2Spec fxMulInEnc fxComplexEnc (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc fxComplexEnc)) (TM2Spec.snd fxComplexEnc fxComplexEnc)
private noncomputable def fxmZ1 : TM2Spec fxMulInEnc intBitEnc (fun p => p.2.1.1) :=
  TM2Spec.comp fxmZ (TM2Spec.fst intBitEnc intBitEnc)
private noncomputable def fxmZ2 : TM2Spec fxMulInEnc intBitEnc (fun p => p.2.1.2) :=
  TM2Spec.comp fxmZ (TM2Spec.snd intBitEnc intBitEnc)
private noncomputable def fxmW1 : TM2Spec fxMulInEnc intBitEnc (fun p => p.2.2.1) :=
  TM2Spec.comp fxmW (TM2Spec.fst intBitEnc intBitEnc)
private noncomputable def fxmW2 : TM2Spec fxMulInEnc intBitEnc (fun p => p.2.2.2) :=
  TM2Spec.comp fxmW (TM2Spec.snd intBitEnc intBitEnc)

private noncomputable def fxmRe (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec fxMulInEnc intBitEnc (fun p => p.2.1.1 * p.2.2.1 - p.2.1.2 * p.2.2.2) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fxmZ1 fxmW1) (tmIntMul M))
      (TM2Spec.comp (TM2Spec.pair fxmZ2 fxmW2) (tmIntMul M)))
    tmIntSub

private noncomputable def fxmIm (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec fxMulInEnc intBitEnc (fun p => p.2.1.1 * p.2.2.2 + p.2.1.2 * p.2.2.1) :=
  TM2Spec.comp
    (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fxmZ1 fxmW2) (tmIntMul M))
      (TM2Spec.comp (TM2Spec.pair fxmZ2 fxmW1) (tmIntMul M)))
    tmIntAdd

/-- **`tmFxMul M`:** Fixed-point complex multiplication `(B, (z, w)) ↦ fxMul B z w` using 4 calls
to `tmIntMul M` and 1 call to `tmFxShiftR` — **ZERO `B^2` overhead!** -/
noncomputable def tmFxMul (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec fxMulInEnc fxComplexEnc (fun p => fxMul p.1 p.2.1 p.2.2) :=
  TM2Spec.comp (TM2Spec.pair fxmB (TM2Spec.pair (fxmRe M) (fxmIm M))) tmFxShiftR

private lemma fxm_proj_bounds (p : ℕ × (FxComplex × FxComplex)) :
    let S := p.1 + (natEnc p.1).length + (fxComplexEnc p.2.1).length + (fxComplexEnc p.2.2).length
    fxmB.timeOf p ≤ 14 * S + 30 ∧ fxmB.spaceOf p ≤ 10 * S + 20 ∧
    fxmZ1.timeOf p ≤ 160 * S + 340 ∧ fxmZ1.spaceOf p ≤ 40 * S + 70 ∧
    fxmZ2.timeOf p ≤ 160 * S + 340 ∧ fxmZ2.spaceOf p ≤ 40 * S + 70 ∧
    fxmW1.timeOf p ≤ 160 * S + 340 ∧ fxmW1.spaceOf p ≤ 40 * S + 70 ∧
    fxmW2.timeOf p ≤ 160 * S + 340 ∧ fxmW2.spaceOf p ≤ 40 * S + 70 := by
  rcases p with ⟨B, z, w⟩
  dsimp only
  set S := B + (natEnc B).length + (fxComplexEnc z).length + (fxComplexEnc w).length
  have hz1 := fxComplexEnc_fst_le z; have hz2 := fxComplexEnc_snd_le z
  have hw1 := fxComplexEnc_fst_le w; have hw2 := fxComplexEnc_snd_le w
  have hpe_zw : (pairBitEnc fxComplexEnc fxComplexEnc (z, w)).length =
      2 * (fxComplexEnc z).length + (fxComplexEnc w).length + 2 := pairBitEnc_len fxComplexEnc fxComplexEnc z w
  have hin : (fxMulInEnc (B, (z, w))).length ≤ 4 * S + 4 := by
    rw [fxMulInEnc, pairBitEnc_len natEnc _, hpe_zw]; omega
  have hB_t : fxmB.timeOf (B, (z, w)) ≤ 14 * S + 30 := by
    dsimp only [fxmB]; rw [tm2Spec_fst_timeOf, hpe_zw]; (try dsimp only); omega
  have hB_s : fxmB.spaceOf (B, (z, w)) ≤ 10 * S + 20 := by
    dsimp only [fxmB]; rw [tm2Spec_fst_spaceOf, hpe_zw]; (try dsimp only); omega
  have hZ_t : fxmZ.timeOf (B, (z, w)) ≤ 54 * S + 110 := by
    dsimp only [fxmZ]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, hpe_zw]; (try dsimp only); omega
  have hZ_s : fxmZ.spaceOf (B, (z, w)) ≤ 24 * S + 40 := by
    dsimp only [fxmZ]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, hpe_zw]; (try dsimp only); omega
  have hW_t : fxmW.timeOf (B, (z, w)) ≤ 54 * S + 110 := by
    dsimp only [fxmW]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf, hpe_zw]; (try dsimp only); omega
  have hW_s : fxmW.spaceOf (B, (z, w)) ≤ 24 * S + 40 := by
    dsimp only [fxmW]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf, hpe_zw]; (try dsimp only); omega
  have hZ1_t : fxmZ1.timeOf (B, (z, w)) ≤ 160 * S + 340 := by
    dsimp only [fxmZ1]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl; rw [hL]; omega
  have hZ1_s : fxmZ1.spaceOf (B, (z, w)) ≤ 40 * S + 70 := by
    dsimp only [fxmZ1]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl; rw [hL]; omega
  have hZ2_t : fxmZ2.timeOf (B, (z, w)) ≤ 160 * S + 340 := by
    dsimp only [fxmZ2]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl; rw [hL]; omega
  have hZ2_s : fxmZ2.spaceOf (B, (z, w)) ≤ 40 * S + 70 := by
    dsimp only [fxmZ2]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have hL : (pairBitEnc intBitEnc intBitEnc z).length = (fxComplexEnc z).length := rfl; rw [hL]; omega
  have hW1_t : fxmW1.timeOf (B, (z, w)) ≤ 160 * S + 340 := by
    dsimp only [fxmW1]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]
    have hL : (pairBitEnc intBitEnc intBitEnc w).length = (fxComplexEnc w).length := rfl; rw [hL]; omega
  have hW1_s : fxmW1.spaceOf (B, (z, w)) ≤ 40 * S + 70 := by
    dsimp only [fxmW1]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]
    have hL : (pairBitEnc intBitEnc intBitEnc w).length = (fxComplexEnc w).length := rfl; rw [hL]; omega
  have hW2_t : fxmW2.timeOf (B, (z, w)) ≤ 160 * S + 340 := by
    dsimp only [fxmW2]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]
    have hL : (pairBitEnc intBitEnc intBitEnc w).length = (fxComplexEnc w).length := rfl; rw [hL]; omega
  have hW2_s : fxmW2.spaceOf (B, (z, w)) ≤ 40 * S + 70 := by
    dsimp only [fxmW2]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]
    have hL : (pairBitEnc intBitEnc intBitEnc w).length = (fxComplexEnc w).length := rfl; rw [hL]; omega
  exact ⟨hB_t, hB_s, hZ1_t, hZ1_s, hZ2_t, hZ2_s, hW1_t, hW1_s, hW2_t, hW2_s⟩

lemma tmFxMul_timeOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (FxComplex × FxComplex)) :
    (tmFxMul M).timeOf p ≤
      4096 * mulTimeBound M ((fxComplexEnc p.2.1).length + (fxComplexEnc p.2.2).length) +
        14000000 * (p.1 + (natEnc p.1).length + (fxComplexEnc p.2.1).length + (fxComplexEnc p.2.2).length) +
        36000000 := by
  rcases p with ⟨B, z, w⟩
  dsimp only [tmFxMul]
  set L := (fxComplexEnc z).length + (fxComplexEnc w).length
  set S := B + (natEnc B).length + (fxComplexEnc z).length + (fxComplexEnc w).length
  set Tmul := mulTimeBound M L
  have h0_S : 0 ≤ S := Nat.zero_le S
  have h0_T : 0 ≤ Tmul := Nat.zero_le Tmul
  have hL_def : (fxComplexEnc z).length + (fxComplexEnc w).length = L := rfl
  have hL_S : L ≤ S := by dsimp only [L, S]; omega
  have hz1 := fxComplexEnc_fst_le z; have hz2 := fxComplexEnc_snd_le z
  have hw1 := fxComplexEnc_fst_le w; have hw2 := fxComplexEnc_snd_le w
  have hpe_zw : (pairBitEnc fxComplexEnc fxComplexEnc (z, w)).length =
      2 * (fxComplexEnc z).length + (fxComplexEnc w).length + 2 := pairBitEnc_len fxComplexEnc fxComplexEnc z w
  have hin : (fxMulInEnc (B, (z, w))).length ≤ 4 * S + 4 := by
    rw [fxMulInEnc, pairBitEnc_len natEnc _, hpe_zw]; omega
  obtain ⟨hB_t, _, hZ1_t, _, hZ2_t, _, hW1_t, _, hW2_t, _⟩ := fxm_proj_bounds (B, (z, w))
  have hprod_len : ∀ (u v : ℤ), (intBitEnc u).length ≤ (fxComplexEnc z).length →
      (intBitEnc v).length ≤ (fxComplexEnc w).length → (intBitEnc (u * v)).length ≤ L + 1 := by
    intro u v hu hv
    rw [intBitEnc_length, Int.natAbs_mul]
    have hm := natEnc_length_mul_le u.natAbs v.natAbs
    simp only [intBitEnc_length] at hu hv; dsimp only [L]; omega
  have hmul_step : ∀ (fu fv : ℕ × (FxComplex × FxComplex) → ℤ)
      (mU : TM2Spec fxMulInEnc intBitEnc fu) (mV : TM2Spec fxMulInEnc intBitEnc fv),
      (intBitEnc (fu (B, (z, w)))).length ≤ (fxComplexEnc z).length →
      (intBitEnc (fv (B, (z, w)))).length ≤ (fxComplexEnc w).length →
      mU.timeOf (B, (z, w)) ≤ 160 * S + 340 → mV.timeOf (B, (z, w)) ≤ 160 * S + 340 →
      (TM2Spec.comp (TM2Spec.pair mU mV) (tmIntMul M)).timeOf (B, (z, w)) ≤
        32 * Tmul + 22000 * S + 64000 := by
    intro fu fv mU mV hu hv htU htV
    have hP : (TM2Spec.pair mU mV).timeOf (B, (z, w)) ≤ 700 * S + 1500 := by
      apply pair_time_bound; omega
    have hmt := tmIntMul_timeOf_le M (fu (B, (z, w)), fv (B, (z, w))); dsimp only at hmt
    have hmono : mulTimeBound M ((natEnc (fu (B, (z, w))).natAbs).length +
        (natEnc (fv (B, (z, w))).natAbs).length) ≤ Tmul := by
      apply mulTimeBound_mono; simp only [intBitEnc_length] at hu hv; dsimp only [L]; omega
    have hpl := hprod_len _ _ hu hv
    have hpe : (pairBitEnc intBitEnc intBitEnc (fu (B, (z, w)), fv (B, (z, w)))).length =
        2 * (intBitEnc (fu (B, (z, w)))).length + (intBitEnc (fv (B, (z, w)))).length + 2 :=
      pairBitEnc_len intBitEnc intBitEnc _ _
    apply comp_time_bound; dsimp only; rw [hpe]
    linarith only [hP, hmt, hmono, hpl, hu, hv, hin, hL_def, hL_S, h0_S, h0_T]
  have h11 := hmul_step _ _ fxmZ1 fxmW1 hz1 hw1 hZ1_t hW1_t
  have h22 := hmul_step _ _ fxmZ2 fxmW2 hz2 hw2 hZ2_t hW2_t
  have h12 := hmul_step _ _ fxmZ1 fxmW2 hz1 hw2 hZ1_t hW2_t
  have h21 := hmul_step _ _ fxmZ2 fxmW1 hz2 hw1 hZ2_t hW1_t
  have hp11 := hprod_len z.1 w.1 hz1 hw1
  have hp22 := hprod_len z.2 w.2 hz2 hw2
  have hp12 := hprod_len z.1 w.2 hz1 hw2
  have hp21 := hprod_len z.2 w.1 hz2 hw1
  have hre_l : (intBitEnc (z.1 * w.1 - z.2 * w.2)).length ≤ 2 * L + 4 := by
    rw [intBitEnc_length]
    have hab : (z.1 * w.1 - z.2 * w.2).natAbs ≤ (z.1 * w.1).natAbs + (z.2 * w.2).natAbs := by
      have := Int.natAbs_add_le (z.1 * w.1) (-(z.2 * w.2)); simpa [sub_eq_add_neg, Int.natAbs_neg] using this
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le (z.1 * w.1).natAbs (z.2 * w.2).natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length] at hp11 hp22; omega
  have him_l : (intBitEnc (z.1 * w.2 + z.2 * w.1)).length ≤ 2 * L + 4 := by
    rw [intBitEnc_length]
    have hab : (z.1 * w.2 + z.2 * w.1).natAbs ≤ (z.1 * w.2).natAbs + (z.2 * w.1).natAbs :=
      Int.natAbs_add_le _ _
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le (z.1 * w.2).natAbs (z.2 * w.1).natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length] at hp12 hp21; omega
  have hRe : (fxmRe M).timeOf (B, (z, w)) ≤ 256 * Tmul + 760000 * S + 1950000 := by
    dsimp only [fxmRe]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fxmZ1 fxmW1) (tmIntMul M))
        (TM2Spec.comp (TM2Spec.pair fxmZ2 fxmW2) (tmIntMul M))).timeOf (B, (z, w)) ≤
        128 * Tmul + 89000 * S + 258000 := by
      apply pair_time_bound; dsimp only; linarith only [h11, h22, hp11, hp22, hin, hL_S, h0_S, h0_T]
    have hsub := tmIntSub_timeOf_le (z.1 * w.1, z.2 * w.2); dsimp only at hsub
    have hpe : (pairBitEnc intBitEnc intBitEnc (z.1 * w.1, z.2 * w.2)).length =
        2 * (intBitEnc (z.1 * w.1)).length + (intBitEnc (z.2 * w.2)).length + 2 := pairBitEnc_len intBitEnc intBitEnc _ _
    apply comp_time_bound; dsimp only; rw [hpe]
    linarith only [hP, hsub, hp11, hp22, hre_l, hin, hL_S, h0_S, h0_T]
  have hIm : (fxmIm M).timeOf (B, (z, w)) ≤ 256 * Tmul + 760000 * S + 1950000 := by
    dsimp only [fxmIm]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fxmZ1 fxmW2) (tmIntMul M))
        (TM2Spec.comp (TM2Spec.pair fxmZ2 fxmW1) (tmIntMul M))).timeOf (B, (z, w)) ≤
        128 * Tmul + 89000 * S + 258000 := by
      apply pair_time_bound; dsimp only; linarith only [h12, h21, hp12, hp21, hin, hL_S, h0_S, h0_T]
    have hadd := tmIntAdd_timeOf_le (z.1 * w.2, z.2 * w.1); dsimp only at hadd
    have hpe : (pairBitEnc intBitEnc intBitEnc (z.1 * w.2, z.2 * w.1)).length =
        2 * (intBitEnc (z.1 * w.2)).length + (intBitEnc (z.2 * w.1)).length + 2 := pairBitEnc_len intBitEnc intBitEnc _ _
    apply comp_time_bound; dsimp only; rw [hpe]
    linarith only [hP, hadd, hp12, hp21, him_l, hin, hL_S, h0_S, h0_T]
  have hBoth : (TM2Spec.pair (fxmRe M) (fxmIm M)).timeOf (B, (z, w)) ≤
      1024 * Tmul + 3050000 * S + 7820000 := by
    apply pair_time_bound; dsimp only; linarith only [hRe, hIm, hre_l, him_l, hin, hL_S, h0_S, h0_T]
  have hfx_l : (pairBitEnc intBitEnc intBitEnc (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)).length ≤ 6 * L + 14 := by
    rw [pairBitEnc_len intBitEnc intBitEnc]; omega
  have hAll : (TM2Spec.pair fxmB (TM2Spec.pair (fxmRe M) (fxmIm M))).timeOf (B, (z, w)) ≤
      2048 * Tmul + 6110000 * S + 15660000 := by
    apply pair_time_bound; dsimp only
    have hB_S : (natEnc B).length ≤ S := by dsimp only [S]; omega
    have hB_t' : fxmB.timeOf (B, (z, w)) ≤ 14 * S + 30 := hB_t
    linarith only [hB_t', hBoth, hin, hB_S, hfx_l, hL_S, h0_S, h0_T]
  have hsh := tmFxShiftR_timeOf_le (B, (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)); dsimp only at hsh
  have hout := fxComplexEnc_fxMul_length_le B z w
  change (fxComplexEnc (intDivPow2 B (z.1 * w.1 - z.2 * w.2), intDivPow2 B (z.1 * w.2 + z.2 * w.1))).length ≤ _ at hout
  have hB_S : B + (natEnc B).length ≤ S := by dsimp only [S]; omega
  apply comp_time_bound; dsimp only
  have hpe : (pairBitEnc natEnc (pairBitEnc intBitEnc intBitEnc)
      (B, (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1))).length =
      2 * (natEnc B).length + (pairBitEnc intBitEnc intBitEnc (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)).length + 2 :=
    pairBitEnc_len natEnc (pairBitEnc intBitEnc intBitEnc) _ _
  rw [hpe]
  have hfx_l' : (fxComplexEnc (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)).length ≤ 6 * L + 14 := hfx_l
  linarith only [hAll, hsh, hin, hB_S, hfx_l, hfx_l', hout, hL_def, hL_S, h0_S, h0_T]

lemma tmFxMul_spaceOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (FxComplex × FxComplex)) :
    (tmFxMul M).spaceOf p ≤
      4 * mulTimeBound M ((fxComplexEnc p.2.1).length + (fxComplexEnc p.2.2).length) * maxPushCount M.tm +
        20000 * (p.1 + (natEnc p.1).length + (fxComplexEnc p.2.1).length + (fxComplexEnc p.2.2).length) +
        40000 := by
  rcases p with ⟨B, z, w⟩
  dsimp only [tmFxMul]
  set L := (fxComplexEnc z).length + (fxComplexEnc w).length
  set S := B + (natEnc B).length + (fxComplexEnc z).length + (fxComplexEnc w).length
  set Smul := mulTimeBound M L * maxPushCount M.tm
  have h0_S : 0 ≤ S := Nat.zero_le S
  have h0_Sm : 0 ≤ Smul := Nat.zero_le Smul
  have hL_def : (fxComplexEnc z).length + (fxComplexEnc w).length = L := rfl
  have hL_S : L ≤ S := by dsimp only [L, S]; omega
  have hz1 := fxComplexEnc_fst_le z; have hz2 := fxComplexEnc_snd_le z
  have hw1 := fxComplexEnc_fst_le w; have hw2 := fxComplexEnc_snd_le w
  have hpe_zw : (pairBitEnc fxComplexEnc fxComplexEnc (z, w)).length =
      2 * (fxComplexEnc z).length + (fxComplexEnc w).length + 2 := pairBitEnc_len fxComplexEnc fxComplexEnc z w
  have hin : (fxMulInEnc (B, (z, w))).length ≤ 4 * S + 4 := by
    rw [fxMulInEnc, pairBitEnc_len natEnc _, hpe_zw]; omega
  obtain ⟨_, hB_s, _, hZ1_s, _, hZ2_s, _, hW1_s, _, hW2_s⟩ := fxm_proj_bounds (B, (z, w))
  have hprod_len : ∀ (u v : ℤ), (intBitEnc u).length ≤ (fxComplexEnc z).length →
      (intBitEnc v).length ≤ (fxComplexEnc w).length → (intBitEnc (u * v)).length ≤ L + 1 := by
    intro u v hu hv
    rw [intBitEnc_length, Int.natAbs_mul]
    have hm := natEnc_length_mul_le u.natAbs v.natAbs
    simp only [intBitEnc_length] at hu hv; dsimp only [L]; omega
  have hmul_step : ∀ (fu fv : ℕ × (FxComplex × FxComplex) → ℤ)
      (mU : TM2Spec fxMulInEnc intBitEnc fu) (mV : TM2Spec fxMulInEnc intBitEnc fv),
      (intBitEnc (fu (B, (z, w)))).length ≤ (fxComplexEnc z).length →
      (intBitEnc (fv (B, (z, w)))).length ≤ (fxComplexEnc w).length →
      mU.spaceOf (B, (z, w)) ≤ 40 * S + 70 → mV.spaceOf (B, (z, w)) ≤ 40 * S + 70 →
      (TM2Spec.comp (TM2Spec.pair mU mV) (tmIntMul M)).spaceOf (B, (z, w)) ≤
        Smul + 550 * S + 1050 := by
    intro fu fv mU mV hu hv hsU hsV
    have hP : (TM2Spec.pair mU mV).spaceOf (B, (z, w)) ≤ 100 * S + 170 := by
      apply pair_space_bound; omega
    have hms := tmIntMul_spaceOf_le M (fu (B, (z, w)), fv (B, (z, w))); dsimp only at hms
    have hmono : mulTimeBound M ((natEnc (fu (B, (z, w))).natAbs).length +
        (natEnc (fv (B, (z, w))).natAbs).length) * maxPushCount M.tm ≤ Smul :=
      Nat.mul_le_mul_right _ (mulTimeBound_mono M (by simp only [intBitEnc_length] at hu hv; dsimp only [L]; omega))
    have hpl := hprod_len _ _ hu hv
    have hpe : (pairBitEnc intBitEnc intBitEnc (fu (B, (z, w)), fv (B, (z, w)))).length =
        2 * (intBitEnc (fu (B, (z, w)))).length + (intBitEnc (fv (B, (z, w)))).length + 2 :=
      pairBitEnc_len intBitEnc intBitEnc _ _
    apply comp_space_bound; dsimp only; rw [hpe]
    linarith only [hP, hms, hmono, hpl, hu, hv, hin, hL_def, hL_S, h0_S, h0_Sm]
  have h11 := hmul_step _ _ fxmZ1 fxmW1 hz1 hw1 hZ1_s hW1_s
  have h22 := hmul_step _ _ fxmZ2 fxmW2 hz2 hw2 hZ2_s hW2_s
  have h12 := hmul_step _ _ fxmZ1 fxmW2 hz1 hw2 hZ1_s hW2_s
  have h21 := hmul_step _ _ fxmZ2 fxmW1 hz2 hw1 hZ2_s hW1_s
  have hp11 := hprod_len z.1 w.1 hz1 hw1
  have hp22 := hprod_len z.2 w.2 hz2 hw2
  have hp12 := hprod_len z.1 w.2 hz1 hw2
  have hp21 := hprod_len z.2 w.1 hz2 hw1
  have hre_l : (intBitEnc (z.1 * w.1 - z.2 * w.2)).length ≤ 2 * L + 4 := by
    rw [intBitEnc_length]
    have hab : (z.1 * w.1 - z.2 * w.2).natAbs ≤ (z.1 * w.1).natAbs + (z.2 * w.2).natAbs := by
      have := Int.natAbs_add_le (z.1 * w.1) (-(z.2 * w.2)); simpa [sub_eq_add_neg, Int.natAbs_neg] using this
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le (z.1 * w.1).natAbs (z.2 * w.2).natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length] at hp11 hp22; omega
  have him_l : (intBitEnc (z.1 * w.2 + z.2 * w.1)).length ≤ 2 * L + 4 := by
    rw [intBitEnc_length]
    have hab : (z.1 * w.2 + z.2 * w.1).natAbs ≤ (z.1 * w.2).natAbs + (z.2 * w.1).natAbs :=
      Int.natAbs_add_le _ _
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le (z.1 * w.2).natAbs (z.2 * w.1).natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length] at hp12 hp21; omega
  have hRe : (fxmRe M).spaceOf (B, (z, w)) ≤ 2 * Smul + 5700 * S + 10200 := by
    dsimp only [fxmRe]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fxmZ1 fxmW1) (tmIntMul M))
        (TM2Spec.comp (TM2Spec.pair fxmZ2 fxmW2) (tmIntMul M))).spaceOf (B, (z, w)) ≤
        2 * Smul + 1150 * S + 2150 := by
      apply pair_space_bound; dsimp only; linarith only [h11, h22, hp11, hp22, hin, hL_S, h0_S, h0_Sm]
    have hsub := tmIntSub_spaceOf_le (z.1 * w.1, z.2 * w.2); dsimp only at hsub
    have hpe : (pairBitEnc intBitEnc intBitEnc (z.1 * w.1, z.2 * w.2)).length =
        2 * (intBitEnc (z.1 * w.1)).length + (intBitEnc (z.2 * w.2)).length + 2 := pairBitEnc_len intBitEnc intBitEnc _ _
    apply comp_space_bound; dsimp only; rw [hpe]
    linarith only [hP, hsub, hp11, hp22, hre_l, hin, hL_S, h0_S, h0_Sm]
  have hIm : (fxmIm M).spaceOf (B, (z, w)) ≤ 2 * Smul + 5700 * S + 10200 := by
    dsimp only [fxmIm]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair fxmZ1 fxmW2) (tmIntMul M))
        (TM2Spec.comp (TM2Spec.pair fxmZ2 fxmW1) (tmIntMul M))).spaceOf (B, (z, w)) ≤
        2 * Smul + 1150 * S + 2150 := by
      apply pair_space_bound; dsimp only; linarith only [h12, h21, hp12, hp21, hin, hL_S, h0_S, h0_Sm]
    have hadd := tmIntAdd_spaceOf_le (z.1 * w.2, z.2 * w.1); dsimp only at hadd
    have hpe : (pairBitEnc intBitEnc intBitEnc (z.1 * w.2, z.2 * w.1)).length =
        2 * (intBitEnc (z.1 * w.2)).length + (intBitEnc (z.2 * w.1)).length + 2 := pairBitEnc_len intBitEnc intBitEnc _ _
    apply comp_space_bound; dsimp only; rw [hpe]
    linarith only [hP, hadd, hp12, hp21, him_l, hin, hL_S, h0_S, h0_Sm]
  have hBoth : (TM2Spec.pair (fxmRe M) (fxmIm M)).spaceOf (B, (z, w)) ≤
      4 * Smul + 11600 * S + 20600 := by
    apply pair_space_bound; dsimp only; linarith only [hRe, hIm, hre_l, him_l, hin, hL_S, h0_S, h0_Sm]
  have hfx_l : (pairBitEnc intBitEnc intBitEnc (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)).length ≤ 6 * L + 14 := by
    rw [pairBitEnc_len intBitEnc intBitEnc]; omega
  have hAll : (TM2Spec.pair fxmB (TM2Spec.pair (fxmRe M) (fxmIm M))).spaceOf (B, (z, w)) ≤
      4 * Smul + 11700 * S + 20800 := by
    apply pair_space_bound; dsimp only
    have hB_S : (natEnc B).length ≤ S := by dsimp only [S]; omega
    have hB_s' : fxmB.spaceOf (B, (z, w)) ≤ 10 * S + 20 := hB_s
    linarith only [hB_s', hBoth, hin, hB_S, hfx_l, hL_S, h0_S, h0_Sm]
  have hsh := tmFxShiftR_spaceOf_le (B, (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)); dsimp only at hsh
  have hout := fxComplexEnc_fxMul_length_le B z w
  change (fxComplexEnc (intDivPow2 B (z.1 * w.1 - z.2 * w.2), intDivPow2 B (z.1 * w.2 + z.2 * w.1))).length ≤ _ at hout
  have hB_S : B + (natEnc B).length ≤ S := by dsimp only [S]; omega
  apply comp_space_bound; dsimp only
  have hpe : (pairBitEnc natEnc (pairBitEnc intBitEnc intBitEnc)
      (B, (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1))).length =
      2 * (natEnc B).length + (pairBitEnc intBitEnc intBitEnc (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)).length + 2 :=
    pairBitEnc_len natEnc (pairBitEnc intBitEnc intBitEnc) _ _
  rw [hpe]
  have h4Sm : 4 * mulTimeBound M L * maxPushCount M.tm = 4 * Smul := Nat.mul_assoc _ _ _
  rw [h4Sm]
  have hfx_l' : (fxComplexEnc (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)).length ≤ 6 * L + 14 := hfx_l
  linarith only [hAll, hsh, hin, hB_S, hfx_l, hfx_l', hout, hL_def, hL_S, h0_S, h0_Sm]

/-- Streaming chirp state `(B, (ω, (p_j, c_j)))`. -/
abbrev ChirpSt := ℕ × (FxComplex × (FxComplex × FxComplex))
abbrev chirpStEnc : ChirpSt → List Bool :=
  pairBitEnc natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))
abbrev chirpInEnc : ℕ × (FxComplex × List FxComplex) → List Bool :=
  pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))

private def chirpStepFn (st : ChirpSt) : ChirpSt :=
  (st.1, (st.2.1, (fxMul st.1 st.2.2.1 st.2.1, fxMul st.1 st.2.2.2 st.2.2.1)))

private lemma chirpStepFn_eq (B : ℕ) (ω : FxComplex) (j : ℕ) :
    chirpStepFn (B, (ω, chirpState B ω j)) = (B, (ω, chirpState B ω (j + 1))) := rfl

private lemma chirpStEnc_length_le (B : ℕ) (ω p c : FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (hp : (fxComplexEnc p).length ≤ W) (hc : (fxComplexEnc c).length ≤ W) :
    (chirpStEnc (B, (ω, (p, c)))).length ≤ 14 * W + 10 := by
  rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]; omega

/-- Helper: builds `((2^B : ℕ) : ℤ, 0)` from `(B, ω)`. -/
private noncomputable def tmChirpOne :
    TM2Spec (pairBitEnc natEnc fxComplexEnc) fxComplexEnc
      (fun q : ℕ × FxComplex => (((2 ^ q.1 : ℕ) : ℤ), 0)) :=
  let mB := TM2Spec.fst natEnc fxComplexEnc
  let mPow := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL
  let mPowZ := TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) boolBitEnc false) mPow)
    tmSignMagToInt
  tmSpecCongr (TM2Spec.pair mPowZ (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) intBitEnc 0))
    (fun q => by simp [signMagToInt])

/-- Initialize chirp state `(B, ω) ↦ (B, (ω, chirpState B ω 0))`. -/
private noncomputable def tmChirpInit :
    TM2Spec (pairBitEnc natEnc fxComplexEnc) chirpStEnc
      (fun q : ℕ × FxComplex => (q.1, (q.2, chirpState q.1 q.2 0))) :=
  TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
    (TM2Spec.pair (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.pair tmChirpOne tmChirpOne))

private lemma tmChirpInit_bounds (q : ℕ × FxComplex) (W : ℕ)
    (hB : q.1 + (natEnc q.1).length + 1 ≤ W) (hω : (fxComplexEnc q.2).length ≤ W) :
    tmChirpInit.timeOf q ≤ 48000 * W + 100000 ∧ tmChirpInit.spaceOf q ≤ 460 * W + 860 := by
  rcases q with ⟨B, ω⟩
  dsimp only at hB hω
  have hin : (pairBitEnc natEnc fxComplexEnc (B, ω)).length ≤ 3 * W + 2 := by
    rw [pairBitEnc_len natEnc fxComplexEnc]; omega
  have hpow_l : (natEnc (1 * 2 ^ B)).length ≤ B + 2 := by
    rw [one_mul, natEnc_length]; have : (2 ^ B).size ≤ B + 1 := Nat.size_le.mpr (by
      have : 2 ^ B < 2 ^ (B + 1) := Nat.pow_lt_pow_right (by decide) (by omega); exact this); omega
  have hone_l : (fxComplexEnc (((2 ^ B : ℕ) : ℤ), 0)).length ≤ 2 * W + 10 := by
    rw [fxComplexEnc, pairBitEnc_len intBitEnc intBitEnc, intBitEnc_length, Int.natAbs_natCast, intBitEnc_zero, List.length_singleton]
    rw [one_mul] at hpow_l; omega
  have hB_t : (TM2Spec.fst natEnc fxComplexEnc).timeOf (B, ω) ≤ 10 * W + 20 := by
    rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
  have hB_s : (TM2Spec.fst natEnc fxComplexEnc).spaceOf (B, ω) ≤ 8 * W + 10 := by
    rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
  have hW_t : (TM2Spec.snd natEnc fxComplexEnc).timeOf (B, ω) ≤ 10 * W + 20 := by
    rw [tm2Spec_snd_timeOf]; (try dsimp only); omega
  have hW_s : (TM2Spec.snd natEnc fxComplexEnc).spaceOf (B, ω) ≤ 8 * W + 10 := by
    rw [tm2Spec_snd_spaceOf]; (try dsimp only); omega
  have h1len : (natEnc 1).length = 1 := by simp [natEnc_length]
  have hpe_b1 : (pairBitEnc natEnc natEnc (B, 1)).length = 2 * (natEnc B).length + 3 := by
    rw [pairBitEnc_len natEnc natEnc, h1len]
  have hpe_fb : (pairBitEnc boolBitEnc natEnc (false, 1 * 2 ^ B)).length = (natEnc (1 * 2 ^ B)).length + 4 := by
    rw [pairBitEnc_len boolBitEnc natEnc]; simp only [boolBitEnc, List.length_singleton]; omega
  have hOne_t : tmChirpOne.timeOf (B, ω) ≤ 2800 * W + 5600 := by
    dsimp only [tmChirpOne, tmSpecCongr]
    have hP1 : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
        (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)).timeOf (B, ω) ≤ 60 * W + 120 := by
      apply pair_time_bound; dsimp only; rw [tm2Spec_const_timeOf, h1len]; omega
    have hPow : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
        (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL).timeOf (B, ω) ≤ 250 * W + 450 := by
      apply comp_time_bound; dsimp only; have ht := tmNatShiftL_timeOf_le (B, 1); dsimp only at ht
      rw [h1len] at ht; have hpe' : (nat2Enc (B, 1)).length = 2 * (natEnc B).length + 3 := hpe_b1
      rw [hpe']; omega
    have hP2 : (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) boolBitEnc false)
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
          (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL)).timeOf (B, ω) ≤ 550 * W + 1000 := by
      apply pair_time_bound; dsimp only; rw [tm2Spec_const_timeOf]; simp only [boolBitEnc, List.length_singleton]; omega
    have hPowZ : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) boolBitEnc false)
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
          (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL)) tmSignMagToInt).timeOf (B, ω) ≤
        1300 * W + 2600 := by
      apply comp_time_bound; dsimp only; have ht := tmSignMagToInt_timeOf_le (false, 1 * 2 ^ B); dsimp only at ht
      rw [hpe_fb, intBitEnc_length, signMagToInt_natAbs]; dsimp only; omega
    apply pair_time_bound; dsimp only
    rw [tm2Spec_const_timeOf, intBitEnc_zero, List.length_singleton, intBitEnc_length, signMagToInt_natAbs]; dsimp only
    omega
  have hOne_s : tmChirpOne.spaceOf (B, ω) ≤ 150 * W + 280 := by
    dsimp only [tmChirpOne, tmSpecCongr]
    have hP1 : (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
        (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)).spaceOf (B, ω) ≤ 28 * W + 50 := by
      apply pair_space_bound; dsimp only; rw [tm2Spec_const_spaceOf, h1len]; omega
    have hPow : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
        (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL).spaceOf (B, ω) ≤ 50 * W + 90 := by
      apply comp_space_bound; dsimp only; have hs := tmNatShiftL_spaceOf_le (B, 1); dsimp only at hs
      rw [h1len] at hs; have hpe' : (nat2Enc (B, 1)).length = 2 * (natEnc B).length + 3 := hpe_b1
      rw [hpe']; omega
    have hP2 : (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) boolBitEnc false)
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
          (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL)).spaceOf (B, ω) ≤ 68 * W + 120 := by
      apply pair_space_bound; dsimp only; rw [tm2Spec_const_spaceOf]; simp only [boolBitEnc, List.length_singleton]; omega
    have hPowZ : (TM2Spec.comp (TM2Spec.pair (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) boolBitEnc false)
        (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc fxComplexEnc)
          (TM2Spec.const (pairBitEnc natEnc fxComplexEnc) natEnc 1)) tmNatShiftL)) tmSignMagToInt).spaceOf (B, ω) ≤
        110 * W + 200 := by
      apply comp_space_bound; dsimp only; have hs := tmSignMagToInt_spaceOf_le (false, 1 * 2 ^ B); dsimp only at hs
      rw [hpe_fb, intBitEnc_length, signMagToInt_natAbs]; dsimp only; omega
    apply pair_space_bound; dsimp only
    rw [tm2Spec_const_spaceOf, intBitEnc_zero, List.length_singleton, intBitEnc_length, signMagToInt_natAbs]; dsimp only
    omega
  have hpe1 : (pairBitEnc fxComplexEnc fxComplexEnc ((((2 ^ B : ℕ) : ℤ), 0), (((2 ^ B : ℕ) : ℤ), 0))).length ≤ 6 * W + 32 := by
    rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hpe2 : (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)
      (ω, ((((2 ^ B : ℕ) : ℤ), 0), (((2 ^ B : ℕ) : ℤ), 0)))).length ≤ 8 * W + 34 := by
    rw [pairBitEnc_len fxComplexEnc _]; omega
  constructor
  · dsimp only [tmChirpInit]
    have hP1 : (TM2Spec.pair tmChirpOne tmChirpOne).timeOf (B, ω) ≤ 11500 * W + 23000 := by
      apply pair_time_bound; dsimp only; omega
    have hP2 : (TM2Spec.pair (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.pair tmChirpOne tmChirpOne)).timeOf (B, ω) ≤
        23200 * W + 47000 := by
      apply pair_time_bound; dsimp only; omega
    apply pair_time_bound; dsimp only [chirpState]; omega
  · dsimp only [tmChirpInit]
    have hP1 : (TM2Spec.pair tmChirpOne tmChirpOne).spaceOf (B, ω) ≤ 340 * W + 640 := by
      apply pair_space_bound; dsimp only; omega
    have hP2 : (TM2Spec.pair (TM2Spec.snd natEnc fxComplexEnc) (TM2Spec.pair tmChirpOne tmChirpOne)).spaceOf (B, ω) ≤
        390 * W + 730 := by
      apply pair_space_bound; dsimp only; omega
    apply pair_space_bound; dsimp only [chirpState]; omega

private noncomputable def csB : TM2Spec chirpStEnc natEnc (fun st => st.1) :=
  TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))
private noncomputable def csW : TM2Spec chirpStEnc fxComplexEnc (fun st => st.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)))
    (TM2Spec.fst fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))
private noncomputable def csPC : TM2Spec chirpStEnc (pairBitEnc fxComplexEnc fxComplexEnc) (fun st => st.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)))
    (TM2Spec.snd fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))
private noncomputable def csP : TM2Spec chirpStEnc fxComplexEnc (fun st => st.2.2.1) :=
  TM2Spec.comp csPC (TM2Spec.fst fxComplexEnc fxComplexEnc)
private noncomputable def csC : TM2Spec chirpStEnc fxComplexEnc (fun st => st.2.2.2) :=
  TM2Spec.comp csPC (TM2Spec.snd fxComplexEnc fxComplexEnc)

/-- Advance chirp state `(B, (ω, (p, c))) ↦ (B, (ω, (fxMul B p ω, fxMul B c p)))` using 2 `tmFxMul M` calls. -/
private noncomputable def tmChirpAdv (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec chirpStEnc chirpStEnc chirpStepFn :=
  let mP' := TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csP csW)) (tmFxMul M)
  let mC' := TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csC csP)) (tmFxMul M)
  TM2Spec.pair csB (TM2Spec.pair csW (TM2Spec.pair mP' mC'))

private lemma tmChirpAdv_bounds (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (st : ChirpSt) (W : ℕ)
    (hB : st.1 + (natEnc st.1).length + 1 ≤ W) (hω : (fxComplexEnc st.2.1).length ≤ W)
    (hp : (fxComplexEnc st.2.2.1).length ≤ W) (hc : (fxComplexEnc st.2.2.2).length ≤ W) :
    (tmChirpAdv M).timeOf st ≤
      131072 * mulTimeBound M (2 * W) + 1500000000 * W + 3000000000 ∧
    (tmChirpAdv M).spaceOf st ≤
      16 * mulTimeBound M (2 * W) * maxPushCount M.tm + 220000 * W + 450000 := by
  rcases st with ⟨B, ω, p, c⟩
  dsimp only at hB hω hp hc
  set Tmul := mulTimeBound M (2 * W)
  set Smul := mulTimeBound M (2 * W) * maxPushCount M.tm
  have h0_W : 0 ≤ W := Nat.zero_le W
  have h0_T : 0 ≤ Tmul := Nat.zero_le Tmul
  have h0_S : 0 ≤ Smul := Nat.zero_le Smul
  have hpe_pc : (pairBitEnc fxComplexEnc fxComplexEnc (p, c)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hpe_wpc : (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc) (ω, (p, c))).length ≤ 5 * W + 4 := by
    rw [pairBitEnc_len fxComplexEnc _]; omega
  have hin : (chirpStEnc (B, (ω, (p, c)))).length ≤ 14 * W + 10 := chirpStEnc_length_le B ω p c W hB hω hp hc
  have hpw_l : (fxComplexEnc (fxMul B p ω)).length ≤ 12 * W + 18 := by
    have := fxComplexEnc_fxMul_length_le B p ω; omega
  have hcp_l : (fxComplexEnc (fxMul B c p)).length ≤ 12 * W + 18 := by
    have := fxComplexEnc_fxMul_length_le B c p; omega
  have hpe_out1 : (pairBitEnc fxComplexEnc fxComplexEnc (fxMul B p ω, fxMul B c p)).length ≤ 36 * W + 56 := by
    rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hpe_out2 : (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)
      (ω, (fxMul B p ω, fxMul B c p))).length ≤ 38 * W + 58 := by
    rw [pairBitEnc_len fxComplexEnc _]; omega
  have hB_t : csB.timeOf (B, (ω, (p, c))) ≤ 32 * W + 30 := by
    dsimp only [csB]; rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
  have hB_s : csB.spaceOf (B, (ω, (p, c))) ≤ 30 * W + 24 := by
    dsimp only [csB]; rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
  have hW_t : csW.timeOf (B, (ω, (p, c))) ≤ 160 * W + 140 := by
    dsimp only [csW]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; (try dsimp only); omega
  have hW_s : csW.spaceOf (B, (ω, (p, c))) ≤ 70 * W + 55 := by
    dsimp only [csW]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; (try dsimp only); omega
  have hPC_t : csPC.timeOf (B, (ω, (p, c))) ≤ 180 * W + 160 := by
    dsimp only [csPC]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; (try dsimp only); omega
  have hPC_s : csPC.spaceOf (B, (ω, (p, c))) ≤ 70 * W + 55 := by
    dsimp only [csPC]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; (try dsimp only); omega
  have hP_t : csP.timeOf (B, (ω, (p, c))) ≤ 480 * W + 420 := by
    dsimp only [csP]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
  have hP_s : csP.spaceOf (B, (ω, (p, c))) ≤ 120 * W + 100 := by
    dsimp only [csP]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
  have hC_t : csC.timeOf (B, (ω, (p, c))) ≤ 480 * W + 420 := by
    dsimp only [csC]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; (try dsimp only); omega
  have hC_s : csC.spaceOf (B, (ω, (p, c))) ≤ 120 * W + 100 := by
    dsimp only [csC]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; (try dsimp only); omega
  constructor
  · dsimp only [tmChirpAdv]
    have hstep_t : ∀ (fu fv : ChirpSt → FxComplex) (mU : TM2Spec chirpStEnc fxComplexEnc fu)
        (mV : TM2Spec chirpStEnc fxComplexEnc fv),
        (fxComplexEnc (fu (B, (ω, (p, c))))).length ≤ W → (fxComplexEnc (fv (B, (ω, (p, c))))).length ≤ W →
        mU.timeOf (B, (ω, (p, c))) ≤ 480 * W + 420 → mV.timeOf (B, (ω, (p, c))) ≤ 480 * W + 420 →
        (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair mU mV)) (tmFxMul M)).timeOf (B, (ω, (p, c))) ≤
          8192 * Tmul + 85000000 * W + 73000000 := by
      intro fu fv mU mV hu hv htU htV
      have hP1 : (TM2Spec.pair mU mV).timeOf (B, (ω, (p, c))) ≤ 2050 * W + 1800 := by
        apply pair_time_bound; omega
      have hpe_uv : (pairBitEnc fxComplexEnc fxComplexEnc (fu (B, (ω, (p, c))), fv (B, (ω, (p, c))))).length ≤ 3 * W + 2 := by
        rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
      have hP2 : (TM2Spec.pair csB (TM2Spec.pair mU mV)).timeOf (B, (ω, (p, c))) ≤ 4400 * W + 3800 := by
        apply pair_time_bound; dsimp only; omega
      have hmt := tmFxMul_timeOf_le M (B, (fu (B, (ω, (p, c))), fv (B, (ω, (p, c))))); dsimp only at hmt
      have hmono : mulTimeBound M ((fxComplexEnc (fu (B, (ω, (p, c))))).length +
          (fxComplexEnc (fv (B, (ω, (p, c))))).length) ≤ Tmul := mulTimeBound_mono M (by omega)
      have hout := fxComplexEnc_fxMul_length_le B (fu (B, (ω, (p, c)))) (fv (B, (ω, (p, c))))
      have hpe_in : (fxMulInEnc (B, (fu (B, (ω, (p, c))), fv (B, (ω, (p, c)))))).length ≤ 5 * W + 4 := by
        rw [fxMulInEnc, pairBitEnc_len natEnc _]; omega
      apply comp_time_bound; dsimp only
      linarith only [hP2, hmt, hmono, hout, hpe_in, hin, hB, hu, hv, h0_W, h0_T]
    have hP'_t := hstep_t _ _ csP csW hp hω hP_t (le_trans hW_t (by omega))
    have hC'_t := hstep_t _ _ csC csP hc hp hC_t hP_t
    have hPair1 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csP csW)) (tmFxMul M))
        (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csC csP)) (tmFxMul M))).timeOf (B, (ω, (p, c))) ≤
        32768 * Tmul + 340000400 * W + 292000400 := by
      apply pair_time_bound; dsimp only; linarith only [hP'_t, hC'_t, hin, hpw_l, hcp_l, h0_W, h0_T]
    have hPair2 : (TM2Spec.pair csW (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csP csW)) (tmFxMul M))
        (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csC csP)) (tmFxMul M)))).timeOf (B, (ω, (p, c))) ≤
        65536 * Tmul + 680002000 * W + 584002000 := by
      apply pair_time_bound; dsimp only
      linarith only [hW_t, hPair1, hin, hω, hpe_out1, h0_W, h0_T]
    apply pair_time_bound; dsimp only
    linarith only [hB_t, hPair2, hin, hB, hpe_out2, h0_W, h0_T]
  · dsimp only [tmChirpAdv]
    have hstep_s : ∀ (fu fv : ChirpSt → FxComplex) (mU : TM2Spec chirpStEnc fxComplexEnc fu)
        (mV : TM2Spec chirpStEnc fxComplexEnc fv),
        (fxComplexEnc (fu (B, (ω, (p, c))))).length ≤ W → (fxComplexEnc (fv (B, (ω, (p, c))))).length ≤ W →
        mU.spaceOf (B, (ω, (p, c))) ≤ 120 * W + 100 → mV.spaceOf (B, (ω, (p, c))) ≤ 120 * W + 100 →
        (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair mU mV)) (tmFxMul M)).spaceOf (B, (ω, (p, c))) ≤
          4 * Smul + 65000 * W + 45000 := by
      intro fu fv mU mV hu hv hsU hsV
      have hP1 : (TM2Spec.pair mU mV).spaceOf (B, (ω, (p, c))) ≤ 320 * W + 260 := by
        apply pair_space_bound; omega
      have hpe_uv : (pairBitEnc fxComplexEnc fxComplexEnc (fu (B, (ω, (p, c))), fv (B, (ω, (p, c))))).length ≤ 3 * W + 2 := by
        rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
      have hP2 : (TM2Spec.pair csB (TM2Spec.pair mU mV)).spaceOf (B, (ω, (p, c))) ≤ 420 * W + 340 := by
        apply pair_space_bound; dsimp only; omega
      have hms := tmFxMul_spaceOf_le M (B, (fu (B, (ω, (p, c))), fv (B, (ω, (p, c))))); dsimp only at hms
      have hmono : mulTimeBound M ((fxComplexEnc (fu (B, (ω, (p, c))))).length +
          (fxComplexEnc (fv (B, (ω, (p, c))))).length) * maxPushCount M.tm ≤ Smul :=
        Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
      have h4m : 4 * mulTimeBound M ((fxComplexEnc (fu (B, (ω, (p, c))))).length +
          (fxComplexEnc (fv (B, (ω, (p, c))))).length) * maxPushCount M.tm ≤ 4 * Smul := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hmono
      have hout := fxComplexEnc_fxMul_length_le B (fu (B, (ω, (p, c)))) (fv (B, (ω, (p, c))))
      have hpe_in : (fxMulInEnc (B, (fu (B, (ω, (p, c))), fv (B, (ω, (p, c)))))).length ≤ 5 * W + 4 := by
        rw [fxMulInEnc, pairBitEnc_len natEnc _]; omega
      apply comp_space_bound; dsimp only
      linarith only [hP2, hms, h4m, hout, hpe_in, hin, hB, hu, hv, h0_W, h0_S]
    have hP'_s := hstep_s _ _ csP csW hp hω hP_s (le_trans hW_s (by omega))
    have hC'_s := hstep_s _ _ csC csP hc hp hC_s hP_s
    have hPair1 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csP csW)) (tmFxMul M))
        (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csC csP)) (tmFxMul M))).spaceOf (B, (ω, (p, c))) ≤
        8 * Smul + 130150 * W + 90150 := by
      apply pair_space_bound; dsimp only; linarith only [hP'_s, hC'_s, hin, hpw_l, hcp_l, h0_W, h0_S]
    have hPair2 : (TM2Spec.pair csW (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csP csW)) (tmFxMul M))
        (TM2Spec.comp (TM2Spec.pair csB (TM2Spec.pair csC csP)) (tmFxMul M)))).spaceOf (B, (ω, (p, c))) ≤
        8 * Smul + 130400 * W + 90350 := by
      apply pair_space_bound; dsimp only
      linarith only [hW_s, hPair1, hin, hω, hpe_out1, h0_W, h0_S]
    apply pair_space_bound; dsimp only
    have h16S : 16 * mulTimeBound M (2 * W) * maxPushCount M.tm = 16 * Smul := Nat.mul_assoc _ _ _
    rw [h16S]
    linarith only [hB_s, hPair2, hin, hB, hpe_out2, h0_W, h0_S]

private def chirpScaleStepFn (q : ChirpSt × FxComplex) : ChirpSt × FxComplex :=
  (chirpStepFn q.1, fxMul q.1.1 q.2 (fxConj q.1.2.2.2))

private lemma chirpScale_listScanMap_eq (B : ℕ) (ω : FxComplex) (k : ℕ) (xs : List FxComplex) :
    listScanMap chirpScaleStepFn (B, (ω, chirpState B ω k)) xs =
      (List.range xs.length).map fun j => fxMul B (xs.getD j (0, 0)) (fxConj (chirpFixed B ω (k + j))) := by
  induction xs generalizing k with
  | nil => simp [listScanMap]
  | cons x rest ih =>
    simp only [listScanMap, chirpScaleStepFn, chirpStepFn_eq, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, Function.comp_def]
    congr 1
    · rw [ih (k + 1)]
      refine List.map_congr_left fun j _ => ?_
      have hidx : k + 1 + j = k + (j + 1) := by omega
      simp [hidx]

private noncomputable def tmChirpScaleStep (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc chirpStEnc fxComplexEnc) (pairBitEnc chirpStEnc fxComplexEnc) chirpScaleStepFn :=
  let mAdv := TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) (tmChirpAdv M)
  let mB := TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB
  let mX := TM2Spec.snd chirpStEnc fxComplexEnc
  let mConjC := TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj
  let mOut := TM2Spec.comp (TM2Spec.pair mB (TM2Spec.pair mX mConjC)) (tmFxMul M)
  TM2Spec.pair mAdv mOut

/-- **`tmChirpScale M`:** Pointwise conjugate-chirp scaling
`(B, (ω, xs)) ↦ [fxMul B xs[j] (fxConj (chirpFixed B ω j)) | j < xs.length]`
in **`O(J * (mulTimeBound M (2 * W) + W + 1))`** time (NO `J * B^2` term!) and
**`O(J * W + mulTimeBound M (2 * W) * maxPushCount M.tm)`** space! -/
noncomputable def tmChirpScale (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec chirpInEnc (listBitEnc fxComplexEnc)
      (fun p => (List.range p.2.2.length).map fun j =>
        fxMul p.1 (p.2.2.getD j (0, 0)) (fxConj (chirpFixed p.1 p.2.1 j))) :=
  let mBW := TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
    (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))
  let mXS := TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
    (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))
  let mInit := TM2Spec.comp mBW tmChirpInit
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair mInit mXS)
      (tmListScanMap chirpStEnc fxComplexEnc fxComplexEnc chirpScaleStepFn (tmChirpScaleStep M)))
    (fun p => by
      dsimp only
      simpa using chirpScale_listScanMap_eq p.1 p.2.1 0 p.2.2)

private lemma tmChirpScaleStep_bounds (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (st : ChirpSt) (x : FxComplex) (W : ℕ)
    (hB : st.1 + (natEnc st.1).length + 1 ≤ W) (hω : (fxComplexEnc st.2.1).length ≤ W)
    (hp : (fxComplexEnc st.2.2.1).length ≤ W) (hc : (fxComplexEnc st.2.2.2).length ≤ W)
    (hx : (fxComplexEnc x).length ≤ W) :
    (tmChirpScaleStep M).timeOf (st, x) ≤
      600000 * mulTimeBound M (2 * W) + 7000000000 * W + 14000000000 ∧
    (tmChirpScaleStep M).spaceOf (st, x) ≤
      24 * mulTimeBound M (2 * W) * maxPushCount M.tm + 350000 * W + 700000 := by
  rcases st with ⟨B, ω, p, c⟩
  dsimp only at hB hω hp hc
  set Tmul := mulTimeBound M (2 * W)
  set Smul := mulTimeBound M (2 * W) * maxPushCount M.tm
  have h0_W : 0 ≤ W := Nat.zero_le W; have h0_T : 0 ≤ Tmul := Nat.zero_le _; have h0_S : 0 ≤ Smul := Nat.zero_le _
  have hpe_pc : (pairBitEnc fxComplexEnc fxComplexEnc (p, c)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hpe_wpc : (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc) (ω, (p, c))).length ≤ 5 * W + 4 := by
    rw [pairBitEnc_len fxComplexEnc _]; omega
  have hst_l : (chirpStEnc (B, (ω, (p, c)))).length ≤ 14 * W + 10 := chirpStEnc_length_le B ω p c W hB hω hp hc
  have hin : (pairBitEnc chirpStEnc fxComplexEnc ((B, (ω, (p, c))), x)).length ≤ 29 * W + 22 := by
    rw [pairBitEnc_len chirpStEnc fxComplexEnc]; omega
  have hpw_l := fxComplexEnc_fxMul_length_le B p ω
  have hcp_l := fxComplexEnc_fxMul_length_le B c p
  have hadv_l : (chirpStEnc (chirpStepFn (B, (ω, (p, c))))).length ≤ 56 * W + 80 := by
    dsimp only [chirpStepFn]; rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hcc_l : (fxComplexEnc (fxConj c)).length = (fxComplexEnc c).length := fxComplexEnc_fxConj_length c
  have hout_l : (fxComplexEnc (fxMul B x (fxConj c))).length ≤ 12 * W + 18 := by
    have := fxComplexEnc_fxMul_length_le B x (fxConj c); omega
  have hpe_xc : (pairBitEnc fxComplexEnc fxComplexEnc (x, fxConj c)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hpe_bxc : (fxMulInEnc (B, (x, fxConj c))).length ≤ 5 * W + 4 := by rw [fxMulInEnc, pairBitEnc_len natEnc _]; omega
  obtain ⟨hAdv_t, hAdv_s⟩ := tmChirpAdv_bounds M (B, (ω, (p, c))) W hB hω hp hc
  have hst_l' : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)) (B, (ω, (p, c)))).length ≤ 14 * W + 10 := hst_l
  have hC_t : csC.timeOf (B, (ω, (p, c))) ≤ 480 * W + 420 := by
    dsimp only [csC, csPC]
    have hpc : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)))
        (TM2Spec.snd fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))).timeOf (B, (ω, (p, c))) ≤ 180 * W + 160 := by
      apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; (try dsimp only); omega
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; (try dsimp only); omega
  have hC_s : csC.spaceOf (B, (ω, (p, c))) ≤ 120 * W + 100 := by
    dsimp only [csC, csPC]
    have hpc : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)))
        (TM2Spec.snd fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))).spaceOf (B, (ω, (p, c))) ≤ 70 * W + 55 := by
      apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; (try dsimp only); omega
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; (try dsimp only); omega
  have hB_t : csB.timeOf (B, (ω, (p, c))) ≤ 32 * W + 30 := by
    dsimp only [csB]; rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
  have hB_s : csB.spaceOf (B, (ω, (p, c))) ≤ 30 * W + 24 := by
    dsimp only [csB]; rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
  have hmono : mulTimeBound M ((fxComplexEnc x).length + (fxComplexEnc (fxConj c)).length) ≤ Tmul :=
    mulTimeBound_mono M (by omega)
  constructor
  · dsimp only [tmChirpScaleStep]
    have hmAdv : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) (tmChirpAdv M)).timeOf ((B, (ω, (p, c))), x) ≤
        262144 * Tmul + 3000001000 * W + 6000001000 := by
      apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only)
      linarith only [hAdv_t, hin, hst_l, hadv_l, hx, h0_W, h0_T]
    have hmB : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB).timeOf ((B, (ω, (p, c))), x) ≤ 400 * W + 340 := by
      apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
    have hmX : (TM2Spec.snd chirpStEnc fxComplexEnc).timeOf ((B, (ω, (p, c))), x) ≤ 70 * W + 60 := by
      rw [tm2Spec_snd_timeOf]; (try dsimp only); omega
    have hmC : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC).timeOf ((B, (ω, (p, c))), x) ≤ 1300 * W + 1100 := by
      apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
    have hmConj : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj).timeOf
        ((B, (ω, (p, c))), x) ≤ 75000 * W + 148000 := by
      apply comp_time_bound; dsimp only; have hct := tmFxConj_timeOf_le c; omega
    have hP1 : (TM2Spec.pair (TM2Spec.snd chirpStEnc fxComplexEnc)
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj)).timeOf ((B, (ω, (p, c))), x) ≤
        151000 * W + 297000 := by
      apply pair_time_bound; dsimp only; omega
    have hP2 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB)
        (TM2Spec.pair (TM2Spec.snd chirpStEnc fxComplexEnc)
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj))).timeOf ((B, (ω, (p, c))), x) ≤
        304000 * W + 596000 := by
      apply pair_time_bound; dsimp only; omega
    have hmOut : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB)
        (TM2Spec.pair (TM2Spec.snd chirpStEnc fxComplexEnc)
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj))) (tmFxMul M)).timeOf
        ((B, (ω, (p, c))), x) ≤ 8192 * Tmul + 86000000 * W + 74000000 := by
      apply comp_time_bound; dsimp only; have hmt := tmFxMul_timeOf_le M (B, (x, fxConj c)); dsimp only at hmt
      linarith only [hP2, hmt, hmono, hout_l, hpe_bxc, hin, hB, hx, hc, hcc_l, h0_W, h0_T]
    apply pair_time_bound; dsimp only; linarith only [hmAdv, hmOut, hin, hadv_l, hout_l, h0_W, h0_T]
  · dsimp only [tmChirpScaleStep]
    have hmAdv : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) (tmChirpAdv M)).spaceOf ((B, (ω, (p, c))), x) ≤
        16 * Smul + 220400 * W + 450400 := by
      apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only)
      have h16S : 16 * mulTimeBound M (2 * W) * maxPushCount M.tm = 16 * Smul := Nat.mul_assoc _ _ _
      rw [h16S] at hAdv_s
      linarith only [hAdv_s, hin, hst_l, hadv_l, hx, h0_W, h0_S]
    have hmB : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB).spaceOf ((B, (ω, (p, c))), x) ≤ 180 * W + 150 := by
      apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
    have hmX : (TM2Spec.snd chirpStEnc fxComplexEnc).spaceOf ((B, (ω, (p, c))), x) ≤ 70 * W + 60 := by
      rw [tm2Spec_snd_spaceOf]; (try dsimp only); omega
    have hmC : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC).spaceOf ((B, (ω, (p, c))), x) ≤ 280 * W + 240 := by
      apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
    have hmConj : (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj).spaceOf
        ((B, (ω, (p, c))), x) ≤ 860 * W + 1020 := by
      apply comp_space_bound; dsimp only; have hcs := tmFxConj_spaceOf_le c; omega
    have hP1 : (TM2Spec.pair (TM2Spec.snd chirpStEnc fxComplexEnc)
        (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj)).spaceOf ((B, (ω, (p, c))), x) ≤
        1060 * W + 1220 := by
      apply pair_space_bound; dsimp only; omega
    have hP2 : (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB)
        (TM2Spec.pair (TM2Spec.snd chirpStEnc fxComplexEnc)
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj))).spaceOf ((B, (ω, (p, c))), x) ≤
        1360 * W + 1520 := by
      apply pair_space_bound; dsimp only; omega
    have hmOut : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csB)
        (TM2Spec.pair (TM2Spec.snd chirpStEnc fxComplexEnc)
          (TM2Spec.comp (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC) tmFxConj))) (tmFxMul M)).spaceOf
        ((B, (ω, (p, c))), x) ≤ 4 * Smul + 65000 * W + 45000 := by
      apply comp_space_bound; dsimp only; have hms := tmFxMul_spaceOf_le M (B, (x, fxConj c)); dsimp only at hms
      have h4m : 4 * mulTimeBound M ((fxComplexEnc x).length + (fxComplexEnc (fxConj c)).length) * maxPushCount M.tm ≤ 4 * Smul := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hmono)
      linarith only [hP2, hms, h4m, hout_l, hpe_bxc, hin, hB, hx, hc, hcc_l, h0_W, h0_S]
    apply pair_space_bound; dsimp only
    have h24S : 24 * mulTimeBound M (2 * W) * maxPushCount M.tm = 24 * Smul := Nat.mul_assoc _ _ _
    rw [h24S]
    linarith only [hmAdv, hmOut, hin, hadv_l, hout_l, h0_W, h0_S]

private lemma chirpScanTime_le (B : ℕ) (ω : FxComplex) (step : ChirpSt × FxComplex → ChirpSt × FxComplex)
    (hstep_fst : ∀ st x, (step (st, x)).1 = chirpStepFn st)
    (t : ChirpSt × FxComplex → ℕ) (T : ℕ) (N : ℕ) (k : ℕ) (xs : List FxComplex)
    (hkN : k + xs.length ≤ N)
    (ht : ∀ j < N, ∀ x ∈ xs, t ((B, (ω, chirpState B ω j)), x) ≤ T) :
    listScanTime step t (B, (ω, chirpState B ω k)) xs ≤ xs.length * T := by
  induction xs generalizing k with
  | nil => simp [listScanTime]
  | cons x rest ih =>
    simp only [listScanTime, hstep_fst, chirpStepFn_eq, List.length_cons]
    have h1 := ht k (by simp at hkN; omega) x (by simp)
    have h2 := ih (k + 1) (by simp at hkN; omega) (fun j hj y hy => ht j hj y (by simp [hy]))
    have hmul : (rest.length + 1) * T = rest.length * T + T := Nat.succ_mul _ _
    omega

private lemma chirpScanSpace_le (B : ℕ) (ω : FxComplex) (step : ChirpSt × FxComplex → ChirpSt × FxComplex)
    (hstep_fst : ∀ st x, (step (st, x)).1 = chirpStepFn st)
    (sp : ChirpSt × FxComplex → ℕ) (S : ℕ) (N : ℕ) (k : ℕ) (xs : List FxComplex)
    (hkN : k + xs.length ≤ N)
    (hs : ∀ j < N, ∀ x ∈ xs, sp ((B, (ω, chirpState B ω j)), x) ≤ S) :
    listScanSpace step sp (B, (ω, chirpState B ω k)) xs ≤ S := by
  induction xs generalizing k with
  | nil => simp [listScanSpace]
  | cons x rest ih =>
    simp only [listScanSpace, hstep_fst, chirpStepFn_eq]
    have h1 := hs k (by simp at hkN; omega) x (by simp)
    have h2 := ih (k + 1) (by simp at hkN; omega) (fun j hj y hy => hs j hj y (by simp [hy]))
    exact max_le h1 h2

lemma tmChirpScale_timeOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B : ℕ) (ω : FxComplex) (xs : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (hxs : ∀ x ∈ xs, (fxComplexEnc x).length ≤ W)
    (hch : ∀ j < xs.length, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ W) :
    (tmChirpScale M).timeOf (B, (ω, xs)) ≤
      xs.length * (2500000 * mulTimeBound M (2 * W) + 30000000000 * W + 60000000000) +
        420000 * W + 900000 := by
  dsimp only [tmChirpScale, tmSpecCongr]
  set Tmul := mulTimeBound M (2 * W)
  set Lxs := xs.length * (2 * W + 2)
  have h0_W : 0 ≤ W := Nat.zero_le W; have h0_T : 0 ≤ Tmul := Nat.zero_le _
  have hxs_l : (listBitEnc fxComplexEnc xs).length ≤ Lxs :=
    listBitEnc_length_le_of_uniform fxComplexEnc W xs hxs
  have h1_W : 1 ≤ W := by omega
  have hpe_wxs : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, xs)).length ≤
      Lxs + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
  have hpe_bw : (pairBitEnc natEnc fxComplexEnc (B, ω)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len natEnc fxComplexEnc]; omega
  have hin : (chirpInEnc (B, (ω, xs))).length ≤ Lxs + 4 * W + 6 := by
    rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
  have hin' : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (B, (ω, xs))).length ≤ Lxs + 4 * W + 6 := hin
  have hst0_l : (chirpStEnc (B, (ω, chirpState B ω 0))).length ≤ 14 * W + 40 := by
    have hone : (fxComplexEnc (((2 ^ B : ℕ) : ℤ), 0)).length ≤ 2 * W + 10 := by
      have hpow_l : (natEnc (2 ^ B)).length ≤ B + 2 := by
        rw [natEnc_length]; have : (2 ^ B).size ≤ B + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)); omega
      rw [fxComplexEnc, pairBitEnc_len intBitEnc intBitEnc, intBitEnc_length, Int.natAbs_natCast, intBitEnc_zero, List.length_singleton]; omega
    dsimp only [chirpState]; rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hmap := chirpScale_listScanMap_eq B ω 0 xs
  have hout_el : ∀ z ∈ listScanMap chirpScaleStepFn (B, (ω, chirpState B ω 0)) xs, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; rw [hmap] at hz
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    have hj_lt : j < xs.length := List.mem_range.mp hj
    have hxj : (fxComplexEnc (xs.getD j (0, 0))).length ≤ W := by
      have hmem : xs.getD j (0, 0) ∈ xs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; exact List.getElem_mem hj_lt
      exact hxs _ hmem
    have hcj : (fxComplexEnc (fxConj (chirpFixed B ω (0 + j)))).length ≤ W := by
      rw [fxComplexEnc_fxConj_length, zero_add]; exact (hch j hj_lt).2
    have := fxComplexEnc_fxMul_length_le B (xs.getD j (0, 0)) (fxConj (chirpFixed B ω (0 + j))); omega
  have hout_l : (listBitEnc fxComplexEnc (listScanMap chirpScaleStepFn (B, (ω, chirpState B ω 0)) xs)).length ≤
      xs.length * (24 * W + 38) := by
    have h := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) _ hout_el
    rw [listScanMap_length] at h
    simpa [show 2 * (12 * W + 18) + 2 = 24 * W + 38 by omega] using h
  obtain ⟨hInit_t, _⟩ := tmChirpInit_bounds (B, ω) W hB hω
  have hBW : (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))).timeOf (B, (ω, xs)) ≤
      60 * Lxs + 240 * W + 360 := by
    have hF : (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))).timeOf (B, (ω, xs)) ≤
        2 * Lxs + 18 * W + 24 := by rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
    have hS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc))).timeOf (B, (ω, xs)) ≤
        22 * Lxs + 70 * W + 100 := by
      apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; (try dsimp only); omega
    apply pair_time_bound; dsimp only; omega
  have hInitAll : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit).timeOf (B, (ω, xs)) ≤
      130 * Lxs + 98000 * W + 205000 := by
    apply comp_time_bound; dsimp only; omega
  have hXS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))).timeOf (B, (ω, xs)) ≤
      30 * Lxs + 70 * W + 100 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; (try dsimp only); omega
  have hPair : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit)
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc)))).timeOf (B, (ω, xs)) ≤
      350 * Lxs + 198000 * W + 414000 := by
    apply pair_time_bound; dsimp only; omega
  have hScan : (tmListScanMap chirpStEnc fxComplexEnc fxComplexEnc chirpScaleStepFn (tmChirpScaleStep M)).timeOf
      ((B, (ω, chirpState B ω 0)), xs) ≤
      xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) + 200 * W + 600 := by
    have h1 := tmListScanMap_timeOf_le chirpStEnc fxComplexEnc fxComplexEnc chirpScaleStepFn (tmChirpScaleStep M)
      ((B, (ω, chirpState B ω 0)), xs)
    dsimp only at h1
    have h2 := chirpScanTime_le B ω chirpScaleStepFn (fun _ _ => rfl)
      (fun q => 2 * (tmChirpScaleStep M).timeOf q + 6 * (chirpStEnc q.1).length + 8 * (fxComplexEnc q.2).length +
        18 * (chirpStEnc (chirpScaleStepFn q).1).length + 6 * (fxComplexEnc (chirpScaleStepFn q).2).length + 52)
      (1200000 * Tmul + 14000002000 * W + 28000002000) xs.length 0 xs (by omega)
      (fun j hj x hx => by
        obtain ⟨hst_t, _⟩ := tmChirpScaleStep_bounds M (B, (ω, chirpState B ω j)) x W hB hω (hch j hj).1 (hch j hj).2 (hxs x hx)
        have hsl := chirpStEnc_length_le B ω _ _ W hB hω (hch j hj).1 (hch j hj).2
        have hpw := fxComplexEnc_fxMul_length_le B (chirpState B ω j).1 ω
        have hcp := fxComplexEnc_fxMul_length_le B (chirpState B ω j).2 (chirpState B ω j).1
        have hadv : (chirpStEnc (chirpScaleStepFn ((B, (ω, chirpState B ω j)), x)).1).length ≤ 56 * W + 80 := by
          dsimp only [chirpScaleStepFn, chirpStepFn]
          rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]
          have := (hch j hj).1; have := (hch j hj).2; omega
        have hout_j : (fxComplexEnc (chirpScaleStepFn ((B, (ω, chirpState B ω j)), x)).2).length ≤ 12 * W + 18 := by
          dsimp only [chirpScaleStepFn]
          have := fxComplexEnc_fxMul_length_le B x (fxConj (chirpState B ω j).2)
          rw [fxComplexEnc_fxConj_length] at this
          have := hxs x hx; have := (hch j hj).2; omega
        have := hxs x hx
        linarith only [hst_t, hsl, hadv, hout_j, this, h0_W, h0_T])
    have h3 : xs.length * (1200000 * Tmul + 14000002000 * W + 28000002000) + 2 * (xs.length * (24 * W + 38)) ≤
        xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) := by
      have hle : 1200000 * Tmul + 14000002000 * W + 28000002000 + 2 * (24 * W + 38) ≤
          1200000 * Tmul + 14000020000 * W + 28000020000 := by omega
      calc xs.length * (1200000 * Tmul + 14000002000 * W + 28000002000) + 2 * (xs.length * (24 * W + 38))
          = xs.length * (1200000 * Tmul + 14000002000 * W + 28000002000 + 2 * (24 * W + 38)) := by ring
        _ ≤ xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) := Nat.mul_le_mul_left _ hle
    linarith only [h1, h2, h3, hout_l, hst0_l, h0_W, h0_T]
  apply comp_time_bound; dsimp only
  have hpe : (pairBitEnc chirpStEnc (listBitEnc fxComplexEnc) ((B, (ω, chirpState B ω 0)), xs)).length ≤
      Lxs + 28 * W + 84 := by
    rw [pairBitEnc_len chirpStEnc _]; omega
  have hcombine : 2 * (350 * Lxs + xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) +
      2 * Lxs + 2 * Lxs + 2 * (xs.length * (24 * W + 38))) ≤
      xs.length * (2500000 * Tmul + 30000000000 * W + 60000000000) := by
    have hle : 2 * (354 * (2 * W + 2) + (1200000 * Tmul + 14000020000 * W + 28000020000) +
        2 * (24 * W + 38)) ≤ 2500000 * Tmul + 30000000000 * W + 60000000000 := by omega
    calc 2 * (350 * Lxs + xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) +
          2 * Lxs + 2 * Lxs + 2 * (xs.length * (24 * W + 38)))
        = xs.length * (2 * (354 * (2 * W + 2) + (1200000 * Tmul + 14000020000 * W + 28000020000) +
          2 * (24 * W + 38))) := by dsimp only [Lxs]; ring
      _ ≤ xs.length * (2500000 * Tmul + 30000000000 * W + 60000000000) := Nat.mul_le_mul_left _ hle
  linarith only [hPair, hScan, hin, hin', hpe, hout_l, hcombine, h0_W, h0_T]

lemma tmChirpScale_spaceOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B : ℕ) (ω : FxComplex) (xs : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (hxs : ∀ x ∈ xs, (fxComplexEnc x).length ≤ W)
    (hch : ∀ j < xs.length, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ W) :
    (tmChirpScale M).spaceOf (B, (ω, xs)) ≤
      24 * mulTimeBound M (2 * W) * maxPushCount M.tm +
        xs.length * (220 * W + 360) + 400000 * W + 800000 := by
  dsimp only [tmChirpScale, tmSpecCongr]
  set Smul := mulTimeBound M (2 * W) * maxPushCount M.tm
  set Lxs := xs.length * (2 * W + 2)
  have h0_W : 0 ≤ W := Nat.zero_le W; have h0_S : 0 ≤ Smul := Nat.zero_le _
  have hxs_l : (listBitEnc fxComplexEnc xs).length ≤ Lxs :=
    listBitEnc_length_le_of_uniform fxComplexEnc W xs hxs
  have hpe_wxs : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, xs)).length ≤
      Lxs + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
  have hpe_bw : (pairBitEnc natEnc fxComplexEnc (B, ω)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len natEnc fxComplexEnc]; omega
  have hin : (chirpInEnc (B, (ω, xs))).length ≤ Lxs + 4 * W + 6 := by
    rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
  have hin' : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (B, (ω, xs))).length ≤ Lxs + 4 * W + 6 := hin
  have hst0_l : (chirpStEnc (B, (ω, chirpState B ω 0))).length ≤ 14 * W + 40 := by
    have hone : (fxComplexEnc (((2 ^ B : ℕ) : ℤ), 0)).length ≤ 2 * W + 10 := by
      have hpow_l : (natEnc (2 ^ B)).length ≤ B + 2 := by
        rw [natEnc_length]; have : (2 ^ B).size ≤ B + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)); omega
      rw [fxComplexEnc, pairBitEnc_len intBitEnc intBitEnc, intBitEnc_length, Int.natAbs_natCast, intBitEnc_zero, List.length_singleton]; omega
    dsimp only [chirpState]; rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hmap := chirpScale_listScanMap_eq B ω 0 xs
  have hout_el : ∀ z ∈ listScanMap chirpScaleStepFn (B, (ω, chirpState B ω 0)) xs, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; rw [hmap] at hz
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    have hj_lt : j < xs.length := List.mem_range.mp hj
    have hxj : (fxComplexEnc (xs.getD j (0, 0))).length ≤ W := by
      have hmem : xs.getD j (0, 0) ∈ xs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; exact List.getElem_mem hj_lt
      exact hxs _ hmem
    have hcj : (fxComplexEnc (fxConj (chirpFixed B ω (0 + j)))).length ≤ W := by
      rw [fxComplexEnc_fxConj_length, zero_add]; exact (hch j hj_lt).2
    have := fxComplexEnc_fxMul_length_le B (xs.getD j (0, 0)) (fxConj (chirpFixed B ω (0 + j))); omega
  have hout_l : (listBitEnc fxComplexEnc (listScanMap chirpScaleStepFn (B, (ω, chirpState B ω 0)) xs)).length ≤
      xs.length * (24 * W + 38) := by
    have h := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) _ hout_el
    rw [listScanMap_length] at h
    simpa [show 2 * (12 * W + 18) + 2 = 24 * W + 38 by omega] using h
  obtain ⟨_, hInit_s⟩ := tmChirpInit_bounds (B, ω) W hB hω
  have hBW : (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))).spaceOf (B, (ω, xs)) ≤
      18 * Lxs + 100 * W + 140 := by
    have hF : (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))).spaceOf (B, (ω, xs)) ≤
        2 * Lxs + 18 * W + 24 := by rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
    have hS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc))).spaceOf (B, (ω, xs)) ≤
        10 * Lxs + 45 * W + 60 := by
      apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; (try dsimp only); omega
    apply pair_space_bound; dsimp only; omega
  have hInitAll : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit).spaceOf (B, (ω, xs)) ≤
      24 * Lxs + 660 * W + 1250 := by
    apply comp_space_bound; dsimp only; omega
  have hXS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))).spaceOf (B, (ω, xs)) ≤
      14 * Lxs + 45 * W + 60 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; (try dsimp only); omega
  have hPair : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit)
      (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc)))).spaceOf (B, (ω, xs)) ≤
      48 * Lxs + 820 * W + 1500 := by
    apply pair_space_bound; dsimp only; omega
  have hpe : (pairBitEnc chirpStEnc (listBitEnc fxComplexEnc) ((B, (ω, chirpState B ω 0)), xs)).length ≤
      Lxs + 28 * W + 84 := by
    rw [pairBitEnc_len chirpStEnc _]; omega
  have hScan : (tmListScanMap chirpStEnc fxComplexEnc fxComplexEnc chirpScaleStepFn (tmChirpScaleStep M)).spaceOf
      ((B, (ω, chirpState B ω 0)), xs) ≤
      24 * Smul + xs.length * (52 * W + 80) + 351000 * W + 702000 := by
    have h1 := tmListScanMap_spaceOf_le chirpStEnc fxComplexEnc fxComplexEnc chirpScaleStepFn (tmChirpScaleStep M)
      ((B, (ω, chirpState B ω 0)), xs)
    dsimp only at h1
    have h2 := chirpScanSpace_le B ω chirpScaleStepFn (fun _ _ => rfl)
      (fun q => (tmChirpScaleStep M).spaceOf q + 4 * (chirpStEnc q.1).length + 2 * (fxComplexEnc q.2).length +
        4 * (chirpStEnc (chirpScaleStepFn q).1).length + 2 * (fxComplexEnc (chirpScaleStepFn q).2).length + 12)
      (24 * Smul + 350500 * W + 700500) xs.length 0 xs (by omega)
      (fun j hj x hx => by
        obtain ⟨_, hst_s⟩ := tmChirpScaleStep_bounds M (B, (ω, chirpState B ω j)) x W hB hω (hch j hj).1 (hch j hj).2 (hxs x hx)
        have h24S : 24 * mulTimeBound M (2 * W) * maxPushCount M.tm = 24 * Smul := Nat.mul_assoc _ _ _
        rw [h24S] at hst_s
        have hsl := chirpStEnc_length_le B ω _ _ W hB hω (hch j hj).1 (hch j hj).2
        have hpw := fxComplexEnc_fxMul_length_le B (chirpState B ω j).1 ω
        have hcp := fxComplexEnc_fxMul_length_le B (chirpState B ω j).2 (chirpState B ω j).1
        have hadv : (chirpStEnc (chirpScaleStepFn ((B, (ω, chirpState B ω j)), x)).1).length ≤ 56 * W + 80 := by
          dsimp only [chirpScaleStepFn, chirpStepFn]
          rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]
          have := (hch j hj).1; have := (hch j hj).2; omega
        have hout_j : (fxComplexEnc (chirpScaleStepFn ((B, (ω, chirpState B ω j)), x)).2).length ≤ 12 * W + 18 := by
          dsimp only [chirpScaleStepFn]
          have := fxComplexEnc_fxMul_length_le B x (fxConj (chirpState B ω j).2)
          rw [fxComplexEnc_fxConj_length] at this
          have := hxs x hx; have := (hch j hj).2; omega
        have := hxs x hx
        linarith only [hst_s, hsl, hadv, hout_j, this, h0_W, h0_S])
    have hcomb : 2 * (xs.length * (24 * W + 38)) + Lxs ≤ xs.length * (52 * W + 80) := by
      have hle : 2 * (24 * W + 38) + (2 * W + 2) ≤ 52 * W + 80 := by omega
      calc 2 * (xs.length * (24 * W + 38)) + Lxs
          = xs.length * (2 * (24 * W + 38) + (2 * W + 2)) := by dsimp only [Lxs]; ring
        _ ≤ xs.length * (52 * W + 80) := Nat.mul_le_mul_left _ hle
    linarith only [h1, h2, hpe, hout_l, hst0_l, hcomb, h0_W, h0_S]
  apply comp_space_bound; dsimp only
  have h24S : 24 * mulTimeBound M (2 * W) * maxPushCount M.tm = 24 * Smul := Nat.mul_assoc _ _ _
  rw [h24S]
  have hcomb : 48 * Lxs + xs.length * (52 * W + 80) + 2 * Lxs +
      Lxs + 2 * (xs.length * (24 * W + 38)) ≤ xs.length * (220 * W + 360) := by
    have hle : 51 * (2 * W + 2) + (52 * W + 80) + 2 * (24 * W + 38) ≤ 220 * W + 360 := by omega
    calc 48 * Lxs + xs.length * (52 * W + 80) + 2 * Lxs + Lxs + 2 * (xs.length * (24 * W + 38))
        = xs.length * (51 * (2 * W + 2) + (52 * W + 80) + 2 * (24 * W + 38)) := by dsimp only [Lxs]; ring
      _ ≤ xs.length * (220 * W + 360) := Nat.mul_le_mul_left _ hle
  linarith only [hPair, hScan, hin, hin', hpe, hout_l, hcomb, h0_W, h0_S]

private def chirpGenStepFn (q : ChirpSt × FxComplex) : ChirpSt × FxComplex :=
  (chirpStepFn q.1, q.1.2.2.2)

private lemma chirpGen_listScanMap_eq (B : ℕ) (ω : FxComplex) (k : ℕ) (xs : List FxComplex) :
    listScanMap chirpGenStepFn (B, (ω, chirpState B ω k)) xs =
      (List.range xs.length).map fun j => chirpFixed B ω (k + j) := by
  induction xs generalizing k with
  | nil => simp [listScanMap]
  | cons x rest ih =>
    simp only [listScanMap, chirpGenStepFn, chirpStepFn_eq, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, Function.comp_def]
    congr 1
    · rw [ih (k + 1)]
      refine List.map_congr_left fun j _ => ?_
      have hidx : k + 1 + j = k + (j + 1) := by omega
      simp [hidx]

private noncomputable def tmChirpGenStep (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc chirpStEnc fxComplexEnc) (pairBitEnc chirpStEnc fxComplexEnc) chirpGenStepFn :=
  tmSpecCongr
    (TM2Spec.pair
      (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) (tmChirpAdv M))
      (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC))
    (fun _ => rfl)

/-- **`tmChirpGen M`:** Generates the fixed-point chirp vector `[chirpFixed B ω j | j < xs.length]`
in **`O(xs.length * (mulTimeBound M (2 * W) + W + 1))`** time and
**`O(xs.length * W + mulTimeBound M (2 * W) * maxPushCount M.tm)`** space! -/
noncomputable def tmChirpGen (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec chirpInEnc (listBitEnc fxComplexEnc)
      (fun p => (List.range p.2.2.length).map fun j => chirpFixed p.1 p.2.1 j) :=
  let mBW := TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
    (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
      (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))
  let mXS := TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
    (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))
  let mInit := TM2Spec.comp mBW tmChirpInit
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair mInit mXS)
      (tmListScanMap chirpStEnc fxComplexEnc fxComplexEnc chirpGenStepFn (tmChirpGenStep M)))
    (fun p => by
      dsimp only
      simpa using chirpGen_listScanMap_eq p.1 p.2.1 0 p.2.2)

lemma tmChirpGen_bounds (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B : ℕ) (ω : FxComplex) (xs : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (hxs : ∀ x ∈ xs, (fxComplexEnc x).length ≤ W)
    (hch : ∀ j < xs.length, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ W) :
    (tmChirpGen M).timeOf (B, (ω, xs)) ≤
      xs.length * (2500000 * mulTimeBound M (2 * W) + 30000000000 * W + 60000000000) +
        420000 * W + 900000 ∧
    (tmChirpGen M).spaceOf (B, (ω, xs)) ≤
      24 * mulTimeBound M (2 * W) * maxPushCount M.tm +
        xs.length * (220 * W + 360) + 400000 * W + 800000 := by
  set Tmul := mulTimeBound M (2 * W)
  set Smul := mulTimeBound M (2 * W) * maxPushCount M.tm
  set Lxs := xs.length * (2 * W + 2)
  have h0_W : 0 ≤ W := Nat.zero_le W; have h0_T : 0 ≤ Tmul := Nat.zero_le _; have h0_S : 0 ≤ Smul := Nat.zero_le _
  have hxs_l : (listBitEnc fxComplexEnc xs).length ≤ Lxs :=
    listBitEnc_length_le_of_uniform fxComplexEnc W xs hxs
  have hpe_wxs : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, xs)).length ≤
      Lxs + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
  have hpe_bw : (pairBitEnc natEnc fxComplexEnc (B, ω)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len natEnc fxComplexEnc]; omega
  have hin : (chirpInEnc (B, (ω, xs))).length ≤ Lxs + 4 * W + 6 := by
    rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
  have hin' : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (B, (ω, xs))).length ≤ Lxs + 4 * W + 6 := hin
  have hst0_l : (chirpStEnc (B, (ω, chirpState B ω 0))).length ≤ 14 * W + 40 := by
    have hone : (fxComplexEnc (((2 ^ B : ℕ) : ℤ), 0)).length ≤ 2 * W + 10 := by
      have hpow_l : (natEnc (2 ^ B)).length ≤ B + 2 := by
        rw [natEnc_length]; have : (2 ^ B).size ≤ B + 1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)); omega
      rw [fxComplexEnc, pairBitEnc_len intBitEnc intBitEnc, intBitEnc_length, Int.natAbs_natCast, intBitEnc_zero, List.length_singleton]; omega
    dsimp only [chirpState]; rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
  have hmap := chirpGen_listScanMap_eq B ω 0 xs
  have hout_el : ∀ z ∈ listScanMap chirpGenStepFn (B, (ω, chirpState B ω 0)) xs, (fxComplexEnc z).length ≤ W := by
    intro z hz; rw [hmap] at hz
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    rw [zero_add]; exact (hch j (List.mem_range.mp hj)).2
  have hout_l : (listBitEnc fxComplexEnc (listScanMap chirpGenStepFn (B, (ω, chirpState B ω 0)) xs)).length ≤
      Lxs := by
    have h := listBitEnc_length_le_of_uniform fxComplexEnc W _ hout_el
    rw [listScanMap_length] at h; exact h
  have hstep_b : ∀ j < xs.length, ∀ x ∈ xs,
      (tmChirpGenStep M).timeOf ((B, (ω, chirpState B ω j)), x) ≤
        600000 * Tmul + 7000000000 * W + 14000000000 ∧
      (tmChirpGenStep M).spaceOf ((B, (ω, chirpState B ω j)), x) ≤
        24 * Smul + 350000 * W + 700000 := by
    intro j hj x hx
    set p := (chirpState B ω j).1; set c := (chirpState B ω j).2
    have hp : (fxComplexEnc p).length ≤ W := (hch j hj).1
    have hc : (fxComplexEnc c).length ≤ W := (hch j hj).2
    have hxl := hxs x hx
    have hpe_pc : (pairBitEnc fxComplexEnc fxComplexEnc (p, c)).length ≤ 3 * W + 2 := by rw [pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
    have hpe_wpc : (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc) (ω, (p, c))).length ≤ 5 * W + 4 := by
      rw [pairBitEnc_len fxComplexEnc _]; omega
    have hst_l : (chirpStEnc (B, (ω, (p, c)))).length ≤ 14 * W + 10 := chirpStEnc_length_le B ω p c W hB hω hp hc
    have hst_l' : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)) (B, (ω, (p, c)))).length ≤ 14 * W + 10 := hst_l
    have hin_s : (pairBitEnc chirpStEnc fxComplexEnc ((B, (ω, (p, c))), x)).length ≤ 29 * W + 22 := by
      rw [pairBitEnc_len chirpStEnc fxComplexEnc]; omega
    have hpw := fxComplexEnc_fxMul_length_le B p ω; have hcp := fxComplexEnc_fxMul_length_le B c p
    have hadv_l : (chirpStEnc (chirpStepFn (B, (ω, (p, c))))).length ≤ 56 * W + 80 := by
      dsimp only [chirpStepFn]; rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]; omega
    obtain ⟨hAdv_t, hAdv_s⟩ := tmChirpAdv_bounds M (B, (ω, (p, c))) W hB hω hp hc
    have hC_t : csC.timeOf (B, (ω, (p, c))) ≤ 480 * W + 420 := by
      dsimp only [csC, csPC]
      have hpc : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)))
          (TM2Spec.snd fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))).timeOf (B, (ω, (p, c))) ≤ 180 * W + 160 := by
        apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; (try dsimp only); omega
      apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; (try dsimp only); omega
    have hC_s : csC.spaceOf (B, (ω, (p, c))) ≤ 120 * W + 100 := by
      dsimp only [csC, csPC]
      have hpc : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc)))
          (TM2Spec.snd fxComplexEnc (pairBitEnc fxComplexEnc fxComplexEnc))).spaceOf (B, (ω, (p, c))) ≤ 70 * W + 55 := by
        apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; (try dsimp only); omega
      apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; (try dsimp only); omega
    constructor
    · dsimp only [tmChirpGenStep, tmSpecCongr]
      have hmAdv : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) (tmChirpAdv M)).timeOf ((B, (ω, (p, c))), x) ≤
          262144 * Tmul + 3000001000 * W + 6000001000 := by
        apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only); linarith only [hAdv_t, hin_s, hst_l, hadv_l, hxl, h0_W, h0_T]
      have hmC : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC).timeOf ((B, (ω, (p, c))), x) ≤ 1300 * W + 1100 := by
        apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
      apply pair_time_bound; dsimp only; linarith only [hmAdv, hmC, hin_s, hadv_l, hc, h0_W, h0_T]
    · dsimp only [tmChirpGenStep, tmSpecCongr]
      have h16S : 16 * mulTimeBound M (2 * W) * maxPushCount M.tm = 16 * Smul := Nat.mul_assoc _ _ _
      rw [h16S] at hAdv_s
      have hmAdv : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) (tmChirpAdv M)).spaceOf ((B, (ω, (p, c))), x) ≤
          16 * Smul + 220400 * W + 450400 := by
        apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only); linarith only [hAdv_s, hin_s, hst_l, hadv_l, hxl, h0_W, h0_S]
      have hmC : (TM2Spec.comp (TM2Spec.fst chirpStEnc fxComplexEnc) csC).spaceOf ((B, (ω, (p, c))), x) ≤ 280 * W + 240 := by
        apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
      apply pair_space_bound; dsimp only; linarith only [hmAdv, hmC, hin_s, hadv_l, hc, h0_W, h0_S]
  obtain ⟨hInit_t, hInit_s⟩ := tmChirpInit_bounds (B, ω) W hB hω
  have hpe : (pairBitEnc chirpStEnc (listBitEnc fxComplexEnc) ((B, (ω, chirpState B ω 0)), xs)).length ≤
      Lxs + 28 * W + 84 := by
    rw [pairBitEnc_len chirpStEnc _]; omega
  constructor
  · dsimp only [tmChirpGen, tmSpecCongr]
    have hBW : (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))).timeOf (B, (ω, xs)) ≤
        60 * Lxs + 240 * W + 360 := by
      have hF : (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))).timeOf (B, (ω, xs)) ≤
          2 * Lxs + 18 * W + 24 := by rw [tm2Spec_fst_timeOf]; (try dsimp only); omega
      have hS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc))).timeOf (B, (ω, xs)) ≤
          22 * Lxs + 70 * W + 100 := by
        apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; (try dsimp only); omega
      apply pair_time_bound; dsimp only; omega
    have hInitAll : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit).timeOf (B, (ω, xs)) ≤
        130 * Lxs + 98000 * W + 205000 := by
      apply comp_time_bound; dsimp only; omega
    have hXS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))).timeOf (B, (ω, xs)) ≤
        30 * Lxs + 70 * W + 100 := by
      apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; (try dsimp only); omega
    have hPair : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit)
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc)))).timeOf (B, (ω, xs)) ≤
        350 * Lxs + 198000 * W + 414000 := by
      apply pair_time_bound; dsimp only; omega
    have hScan : (tmListScanMap chirpStEnc fxComplexEnc fxComplexEnc chirpGenStepFn (tmChirpGenStep M)).timeOf
        ((B, (ω, chirpState B ω 0)), xs) ≤
        xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) + 200 * W + 600 := by
      have h1 := tmListScanMap_timeOf_le chirpStEnc fxComplexEnc fxComplexEnc chirpGenStepFn (tmChirpGenStep M)
        ((B, (ω, chirpState B ω 0)), xs)
      dsimp only at h1
      have h2 := chirpScanTime_le B ω chirpGenStepFn (fun _ _ => rfl)
        (fun q => 2 * (tmChirpGenStep M).timeOf q + 6 * (chirpStEnc q.1).length + 8 * (fxComplexEnc q.2).length +
          18 * (chirpStEnc (chirpGenStepFn q).1).length + 6 * (fxComplexEnc (chirpGenStepFn q).2).length + 52)
        (1200000 * Tmul + 14000002000 * W + 28000002000) xs.length 0 xs (by omega)
        (fun j hj x hx => by
          have hst_t := (hstep_b j hj x hx).1
          have hsl := chirpStEnc_length_le B ω _ _ W hB hω (hch j hj).1 (hch j hj).2
          have hpw := fxComplexEnc_fxMul_length_le B (chirpState B ω j).1 ω
          have hcp := fxComplexEnc_fxMul_length_le B (chirpState B ω j).2 (chirpState B ω j).1
          have hadv : (chirpStEnc (chirpGenStepFn ((B, (ω, chirpState B ω j)), x)).1).length ≤ 56 * W + 80 := by
            dsimp only [chirpGenStepFn, chirpStepFn]
            rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]
            have := (hch j hj).1; have := (hch j hj).2; omega
          have hout_j : (fxComplexEnc (chirpGenStepFn ((B, (ω, chirpState B ω j)), x)).2).length ≤ W := (hch j hj).2
          have := hxs x hx
          linarith only [hst_t, hsl, hadv, hout_j, this, h0_W, h0_T])
      have h3 : xs.length * (1200000 * Tmul + 14000002000 * W + 28000002000) + 2 * Lxs ≤
          xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) := by
        have hle : 1200000 * Tmul + 14000002000 * W + 28000002000 + 2 * (2 * W + 2) ≤
            1200000 * Tmul + 14000020000 * W + 28000020000 := by omega
        calc xs.length * (1200000 * Tmul + 14000002000 * W + 28000002000) + 2 * Lxs
            = xs.length * (1200000 * Tmul + 14000002000 * W + 28000002000 + 2 * (2 * W + 2)) := by dsimp only [Lxs]; ring
          _ ≤ xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) := Nat.mul_le_mul_left _ hle
      linarith only [h1, h2, h3, hout_l, hst0_l, h0_W, h0_T]
    apply comp_time_bound; dsimp only
    have hcomb : 2 * (350 * Lxs + xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) +
        2 * Lxs + 2 * Lxs + 2 * Lxs) ≤
        xs.length * (2500000 * Tmul + 30000000000 * W + 60000000000) := by
      have hle : 2 * (356 * (2 * W + 2) + (1200000 * Tmul + 14000020000 * W + 28000020000)) ≤
          2500000 * Tmul + 30000000000 * W + 60000000000 := by omega
      calc 2 * (350 * Lxs + xs.length * (1200000 * Tmul + 14000020000 * W + 28000020000) +
            2 * Lxs + 2 * Lxs + 2 * Lxs)
          = xs.length * (2 * (356 * (2 * W + 2) + (1200000 * Tmul + 14000020000 * W + 28000020000))) := by dsimp only [Lxs]; ring
        _ ≤ xs.length * (2500000 * Tmul + 30000000000 * W + 60000000000) := Nat.mul_le_mul_left _ hle
    linarith only [hPair, hScan, hin, hin', hpe, hout_l, hcomb, h0_W, h0_T]
  · dsimp only [tmChirpGen, tmSpecCongr]
    have hBW : (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))).spaceOf (B, (ω, xs)) ≤
        18 * Lxs + 100 * W + 140 := by
      have hF : (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))).spaceOf (B, (ω, xs)) ≤
          2 * Lxs + 18 * W + 24 := by rw [tm2Spec_fst_spaceOf]; (try dsimp only); omega
      have hS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc))).spaceOf (B, (ω, xs)) ≤
          10 * Lxs + 45 * W + 60 := by
        apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; (try dsimp only); omega
      apply pair_space_bound; dsimp only; omega
    have hInitAll : (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit).spaceOf (B, (ω, xs)) ≤
        24 * Lxs + 660 * W + 1250 := by
      apply comp_space_bound; dsimp only; omega
    have hXS : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))).spaceOf (B, (ω, xs)) ≤
        14 * Lxs + 45 * W + 60 := by
      apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; (try dsimp only); omega
    have hPair : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc)))) tmChirpInit)
        (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
          (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc)))).spaceOf (B, (ω, xs)) ≤
        48 * Lxs + 820 * W + 1500 := by
      apply pair_space_bound; dsimp only; omega
    have hScan : (tmListScanMap chirpStEnc fxComplexEnc fxComplexEnc chirpGenStepFn (tmChirpGenStep M)).spaceOf
        ((B, (ω, chirpState B ω 0)), xs) ≤
        24 * Smul + xs.length * (8 * W + 10) + 351000 * W + 702000 := by
      have h1 := tmListScanMap_spaceOf_le chirpStEnc fxComplexEnc fxComplexEnc chirpGenStepFn (tmChirpGenStep M)
        ((B, (ω, chirpState B ω 0)), xs)
      dsimp only at h1
      have h2 := chirpScanSpace_le B ω chirpGenStepFn (fun _ _ => rfl)
        (fun q => (tmChirpGenStep M).spaceOf q + 4 * (chirpStEnc q.1).length + 2 * (fxComplexEnc q.2).length +
          4 * (chirpStEnc (chirpGenStepFn q).1).length + 2 * (fxComplexEnc (chirpGenStepFn q).2).length + 12)
        (24 * Smul + 350500 * W + 700500) xs.length 0 xs (by omega)
        (fun j hj x hx => by
          have hst_s := (hstep_b j hj x hx).2
          have hsl := chirpStEnc_length_le B ω _ _ W hB hω (hch j hj).1 (hch j hj).2
          have hpw := fxComplexEnc_fxMul_length_le B (chirpState B ω j).1 ω
          have hcp := fxComplexEnc_fxMul_length_le B (chirpState B ω j).2 (chirpState B ω j).1
          have hadv : (chirpStEnc (chirpGenStepFn ((B, (ω, chirpState B ω j)), x)).1).length ≤ 56 * W + 80 := by
            dsimp only [chirpGenStepFn, chirpStepFn]
            rw [chirpStEnc, pairBitEnc_len natEnc _, pairBitEnc_len fxComplexEnc _, pairBitEnc_len fxComplexEnc fxComplexEnc]
            have := (hch j hj).1; have := (hch j hj).2; omega
          have hout_j : (fxComplexEnc (chirpGenStepFn ((B, (ω, chirpState B ω j)), x)).2).length ≤ W := (hch j hj).2
          have := hxs x hx
          linarith only [hst_s, hsl, hadv, hout_j, this, h0_W, h0_S])
      have hcomb : 2 * Lxs + Lxs ≤ xs.length * (8 * W + 10) := by
        have hle : 3 * (2 * W + 2) ≤ 8 * W + 10 := by omega
        calc 2 * Lxs + Lxs = xs.length * (3 * (2 * W + 2)) := by dsimp only [Lxs]; ring
          _ ≤ xs.length * (8 * W + 10) := Nat.mul_le_mul_left _ hle
      linarith only [h1, h2, hpe, hout_l, hst0_l, hcomb, h0_W, h0_S]
    apply comp_space_bound; dsimp only
    have h24S : 24 * mulTimeBound M (2 * W) * maxPushCount M.tm = 24 * Smul := Nat.mul_assoc _ _ _
    rw [h24S]
    have hcomb : 48 * Lxs + xs.length * (8 * W + 10) + 2 * Lxs +
        Lxs + 2 * Lxs ≤ xs.length * (220 * W + 360) := by
      have hle : 53 * (2 * W + 2) + (8 * W + 10) ≤ 220 * W + 360 := by omega
      calc 48 * Lxs + xs.length * (8 * W + 10) + 2 * Lxs + Lxs + 2 * Lxs
          = xs.length * (53 * (2 * W + 2) + (8 * W + 10)) := by dsimp only [Lxs]; ring
        _ ≤ xs.length * (220 * W + 360) := Nat.mul_le_mul_left _ hle
    linarith only [hPair, hScan, hin, hin', hpe, hout_l, hcomb, h0_W, h0_S]

/-! ### Complex Polynomial Multiplication (`tmPolyMulFx`) & Bluestein DFT/IDFT (`tmBluesteinDFT`, `tmBluesteinIDFT`) -/

/-- Pure specification of `tmPolyMulFx`: 4 signed polynomial multiplications via `polyMulIntSignedFn`. -/
def polyMulFxFn (p : ℕ × (List FxComplex × List FxComplex)) : List FxComplex :=
  let B3 := p.1; let u := p.2.1; let v := p.2.2
  let pRR := polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.fst))
  let pII := polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.snd))
  let pRI := polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.snd))
  let pIR := polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.fst))
  ((pRR.zip pII).map fun q => q.1 - q.2).zip ((pRI.zip pIR).map fun q => q.1 + q.2)

private lemma polyMulIntSignedFn_length (B3 : ℕ) (a b : List ℤ) :
    (polyMulIntSignedFn (B3, (a, b))).length = a.length + b.length := by
  simp [polyMulIntSignedFn, kronUnpack_length]

private lemma kronUnpack_elem_lt (B3 len N : ℕ) :
    ∀ x ∈ kronUnpack B3 len N, x < 2 ^ B3 := by
  induction len generalizing N with
  | zero => intro x hx; simp [kronUnpack] at hx
  | succ k ih =>
    intro x hx
    simp only [kronUnpack, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt N (by positivity)
    · exact ih (N / 2 ^ B3) x hx

private lemma polyMulIntSignedFn_elem_abs_lt (B3 : ℕ) (a b : List ℤ) :
    ∀ z ∈ polyMulIntSignedFn (B3, (a, b)), z.natAbs < 2 * 2 ^ B3 := by
  intro z hz
  dsimp only [polyMulIntSignedFn] at hz
  rcases List.mem_map.mp hz with ⟨⟨p, q⟩, hpq, rfl⟩
  have hp_mem : p ∈ ((kronUnpack B3 ((a.map posPart).length + (b.map posPart).length)
      (kronPack B3 (a.map posPart) * kronPack B3 (b.map posPart))).zip
    (kronUnpack B3 ((a.map negPart).length + (b.map negPart).length)
      (kronPack B3 (a.map negPart) * kronPack B3 (b.map negPart)))).map (fun r => r.1 + r.2) :=
    (List.of_mem_zip hpq).1
  have hq_mem : q ∈ ((kronUnpack B3 ((a.map posPart).length + (b.map negPart).length)
      (kronPack B3 (a.map posPart) * kronPack B3 (b.map negPart))).zip
    (kronUnpack B3 ((a.map negPart).length + (b.map posPart).length)
      (kronPack B3 (a.map negPart) * kronPack B3 (b.map posPart)))).map (fun r => r.1 + r.2) :=
    (List.of_mem_zip hpq).2
  have hlt : ∀ {N1 N2 L1 L2 x : ℕ}, x ∈ ((kronUnpack B3 L1 N1).zip (kronUnpack B3 L2 N2)).map (fun r => r.1 + r.2) →
      x < 2 * 2 ^ B3 := by
    intro N1 N2 L1 L2 x hx
    rcases List.mem_map.mp hx with ⟨⟨d1, d2⟩, hd, rfl⟩
    have h1 := kronUnpack_elem_lt B3 L1 N1 d1 (List.of_mem_zip hd).1
    have h2 := kronUnpack_elem_lt B3 L2 N2 d2 (List.of_mem_zip hd).2
    dsimp only; omega
  have hp_lt := hlt hp_mem; have hq_lt := hlt hq_mem
  dsimp only; omega

lemma polyMulFxFn_length (B3 : ℕ) (u v : List FxComplex) :
    (polyMulFxFn (B3, (u, v))).length = u.length + v.length := by
  simp [polyMulFxFn, polyMulIntSignedFn_length]

lemma polyMulFxFn_elem_bitLen_le (B3 : ℕ) (u v : List FxComplex) :
    ∀ z ∈ polyMulFxFn (B3, (u, v)), (fxComplexEnc z).length ≤ 3 * B3 + 14 := by
  intro z hz
  dsimp only [polyMulFxFn] at hz
  have h1 := (List.of_mem_zip hz).1
  have h2 := (List.of_mem_zip hz).2
  have hsub_lt : ∀ x ∈ ((polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.fst))).zip
      (polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.snd)))).map (fun q => q.1 - q.2),
      (intBitEnc x).length ≤ B3 + 3 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨r1, r2⟩, hr, rfl⟩
    have hr1 := polyMulIntSignedFn_elem_abs_lt B3 _ _ r1 (List.of_mem_zip hr).1
    have hr2 := polyMulIntSignedFn_elem_abs_lt B3 _ _ r2 (List.of_mem_zip hr).2
    dsimp only
    rw [intBitEnc_length, natEnc_length]
    have hab : (r1 - r2).natAbs < 2 ^ (B3 + 2) := by
      have : 2 ^ (B3 + 2) = 4 * 2 ^ B3 := by ring
      omega
    have hsz : (r1 - r2).natAbs.size ≤ B3 + 2 := Nat.size_le.mpr hab
    omega
  have hadd_lt : ∀ x ∈ ((polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.snd))).zip
      (polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.fst)))).map (fun q => q.1 + q.2),
      (intBitEnc x).length ≤ B3 + 3 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨r1, r2⟩, hr, rfl⟩
    have hr1 := polyMulIntSignedFn_elem_abs_lt B3 _ _ r1 (List.of_mem_zip hr).1
    have hr2 := polyMulIntSignedFn_elem_abs_lt B3 _ _ r2 (List.of_mem_zip hr).2
    dsimp only
    rw [intBitEnc_length, natEnc_length]
    have hab : (r1 + r2).natAbs < 2 ^ (B3 + 2) := by
      have : 2 ^ (B3 + 2) = 4 * 2 ^ B3 := by ring
      omega
    have hsz : (r1 + r2).natAbs.size ≤ B3 + 2 := Nat.size_le.mpr hab
    omega
  have hl1 := hsub_lt z.1 h1; have hl2 := hadd_lt z.2 h2
  rw [fxComplexEnc, pairBitEnc_len intBitEnc intBitEnc]; omega

/-- **Exactness of `tmPolyMulFx`:** under Kronecker non-overflow bounds on `B3`,
`polyMulFxFn (B3, (u, v))` equals exact complex polynomial multiplication `polyMulFxCoeff u v`. -/
theorem tmPolyMulFx_exact (B3 : ℕ) (u v : List FxComplex)
    (hu : ∀ z ∈ u, z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2))
    (hv : ∀ w ∈ v, w.1.natAbs < 2 ^ (B3 / 2) ∧ w.2.natAbs < 2 ^ (B3 / 2))
    (hB3 : u.length * (2 ^ (B3 / 2)) ^ 2 < 2 ^ B3) :
    polyMulFxFn (B3, (u, v)) = (List.range (u.length + v.length)).map (polyMulFxCoeff u v) := by
  dsimp only [polyMulFxFn]
  have hu1 : ∀ c ∈ u.map Prod.fst, c.natAbs < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩; exact (hu z hz).1
  have hu2 : ∀ c ∈ u.map Prod.snd, c.natAbs < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩; exact (hu z hz).2
  have hv1 : ∀ c ∈ v.map Prod.fst, c.natAbs < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩; exact (hv w hw).1
  have hv2 : ∀ c ∈ v.map Prod.snd, c.natAbs < 2 ^ (B3 / 2) := by
    intro c hc; rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩; exact (hv w hw).2
  have hRR := tmPolyMulIntSigned_exact B3 (u.map Prod.fst) (v.map Prod.fst) hu1 hv1 (by simpa using hB3)
  have hII := tmPolyMulIntSigned_exact B3 (u.map Prod.snd) (v.map Prod.snd) hu2 hv2 (by simpa using hB3)
  have hRI := tmPolyMulIntSigned_exact B3 (u.map Prod.fst) (v.map Prod.snd) hu1 hv2 (by simpa using hB3)
  have hIR := tmPolyMulIntSigned_exact B3 (u.map Prod.snd) (v.map Prod.fst) hu2 hv1 (by simpa using hB3)
  rw [hRR, hII, hRI, hIR]
  refine List.ext_getElem (by simp [polyMulInt]) fun k hk1 hk2 => ?_
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range, polyMulInt, List.length_map,
    polyMulFxCoeff]

abbrev polyMulFxInEnc : ℕ × (List FxComplex × List FxComplex) → List Bool :=
  pairBitEnc natEnc (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))

private noncomputable def pmfB3 : TM2Spec polyMulFxInEnc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
private noncomputable def pmfU : TM2Spec polyMulFxInEnc (listBitEnc fxComplexEnc) (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
    (TM2Spec.fst (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
private noncomputable def pmfV : TM2Spec polyMulFxInEnc (listBitEnc fxComplexEnc) (fun p => p.2.2) :=
  TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc)))
    (TM2Spec.snd (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc))
private noncomputable def pmfURe : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun p => p.2.1.map Prod.fst) :=
  TM2Spec.comp pmfU (tmListMap fxComplexEnc intBitEnc Prod.fst (TM2Spec.fst intBitEnc intBitEnc))
private noncomputable def pmfUIm : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun p => p.2.1.map Prod.snd) :=
  TM2Spec.comp pmfU (tmListMap fxComplexEnc intBitEnc Prod.snd (TM2Spec.snd intBitEnc intBitEnc))
private noncomputable def pmfVRe : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun p => p.2.2.map Prod.fst) :=
  TM2Spec.comp pmfV (tmListMap fxComplexEnc intBitEnc Prod.fst (TM2Spec.fst intBitEnc intBitEnc))
private noncomputable def pmfVIm : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun p => p.2.2.map Prod.snd) :=
  TM2Spec.comp pmfV (tmListMap fxComplexEnc intBitEnc Prod.snd (TM2Spec.snd intBitEnc intBitEnc))

private noncomputable def pmfRe (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulFxInEnc (listBitEnc intBitEnc)
      (fun p => ((polyMulIntSignedFn (p.1, (p.2.1.map Prod.fst, p.2.2.map Prod.fst))).zip
        (polyMulIntSignedFn (p.1, (p.2.1.map Prod.snd, p.2.2.map Prod.snd)))).map fun q => q.1 - q.2) :=
  let mRR := TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVRe)) (tmPolyMulIntSigned M)
  let mII := TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVIm)) (tmPolyMulIntSigned M)
  TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mRR mII) (tmZipList intBitEnc intBitEnc))
    (tmListMap (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) tmIntSub)

private noncomputable def pmfIm (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulFxInEnc (listBitEnc intBitEnc)
      (fun p => ((polyMulIntSignedFn (p.1, (p.2.1.map Prod.fst, p.2.2.map Prod.snd))).zip
        (polyMulIntSignedFn (p.1, (p.2.1.map Prod.snd, p.2.2.map Prod.fst)))).map fun q => q.1 + q.2) :=
  let mRI := TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVIm)) (tmPolyMulIntSigned M)
  let mIR := TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVRe)) (tmPolyMulIntSigned M)
  TM2Spec.comp (TM2Spec.comp (TM2Spec.pair mRI mIR) (tmZipList intBitEnc intBitEnc))
    (tmListMap (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) tmIntAdd)

/-- **`tmPolyMulFx M`:** Fast complex integer polynomial multiplication using 4 calls to
`tmPolyMulIntSigned M` (hence 16 calls to `TM2Spec.fastMulBit M` at width `(u.length + v.length) * B3`). -/
noncomputable def tmPolyMulFx (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec polyMulFxInEnc (listBitEnc fxComplexEnc) polyMulFxFn :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (pmfRe M) (pmfIm M)) (tmZipList intBitEnc intBitEnc)) (fun _ => rfl)

private lemma listBitEnc_map_proj_le (proj : FxComplex → ℤ)
    (hproj : ∀ z : FxComplex, (intBitEnc (proj z)).length ≤ (fxComplexEnc z).length)
    (xs : List FxComplex) :
    (listBitEnc intBitEnc (xs.map proj)).length ≤ (listBitEnc fxComplexEnc xs).length := by
  induction xs with
  | nil => simp [listBitEnc]
  | cons x rest ih =>
    have hx := hproj x
    simp only [List.map_cons, listBitEnc, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
    omega

private lemma pmf_proj_bounds (p : ℕ × (List FxComplex × List FxComplex)) :
    let L := p.2.1.length + p.2.2.length
    let S := L * p.1 + L + p.1 + (natEnc p.1).length +
      (listBitEnc fxComplexEnc p.2.1).length + (listBitEnc fxComplexEnc p.2.2).length + 1
    pmfB3.timeOf p ≤ 16 * S + 30 ∧ pmfB3.spaceOf p ≤ 10 * S + 20 ∧
    pmfURe.timeOf p ≤ 10000 * S + 10000 ∧ pmfURe.spaceOf p ≤ 300 * S + 500 ∧
    pmfUIm.timeOf p ≤ 10000 * S + 10000 ∧ pmfUIm.spaceOf p ≤ 300 * S + 500 ∧
    pmfVRe.timeOf p ≤ 10000 * S + 10000 ∧ pmfVRe.spaceOf p ≤ 300 * S + 500 ∧
    pmfVIm.timeOf p ≤ 10000 * S + 10000 ∧ pmfVIm.spaceOf p ≤ 300 * S + 500 := by
  rcases p with ⟨B3, u, v⟩
  dsimp only
  set L := u.length + v.length
  set S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 1
  have hpe_uv : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (u, v)).length =
      2 * (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 2 :=
    pairBitEnc_len _ _ u v
  have hin : (polyMulFxInEnc (B3, (u, v))).length ≤ 4 * S + 4 := by
    rw [polyMulFxInEnc, pairBitEnc_len natEnc _, hpe_uv]; omega
  have hB3_t : pmfB3.timeOf (B3, (u, v)) ≤ 16 * S + 30 := by
    dsimp only [pmfB3]; rw [tm2Spec_fst_timeOf, hpe_uv]; dsimp only; omega
  have hB3_s : pmfB3.spaceOf (B3, (u, v)) ≤ 10 * S + 20 := by
    dsimp only [pmfB3]; rw [tm2Spec_fst_spaceOf, hpe_uv]; dsimp only; omega
  have hU_t : pmfU.timeOf (B3, (u, v)) ≤ 54 * S + 110 := by
    dsimp only [pmfU]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf, hpe_uv]; dsimp only; omega
  have hU_s : pmfU.spaceOf (B3, (u, v)) ≤ 24 * S + 40 := by
    dsimp only [pmfU]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf, hpe_uv]; dsimp only; omega
  have hV_t : pmfV.timeOf (B3, (u, v)) ≤ 54 * S + 110 := by
    dsimp only [pmfV]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf, hpe_uv]; dsimp only; omega
  have hV_s : pmfV.spaceOf (B3, (u, v)) ≤ 24 * S + 40 := by
    dsimp only [pmfV]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf, hpe_uv]; dsimp only; omega
  have hmap_lin : ∀ (proj : FxComplex → ℤ) (mP : TM2Spec fxComplexEnc intBitEnc proj),
      (∀ z, (intBitEnc (proj z)).length ≤ (fxComplexEnc z).length) →
      (∀ z, mP.timeOf z ≤ 6 * (fxComplexEnc z).length + 12) →
      (∀ z, mP.spaceOf z ≤ 6 * (fxComplexEnc z).length + 12) →
      ∀ xs : List FxComplex, (listBitEnc fxComplexEnc xs).length ≤ S →
      (tmListMap fxComplexEnc intBitEnc proj mP).timeOf xs ≤ 4500 * S + 4500 ∧
      (tmListMap fxComplexEnc intBitEnc proj mP).spaceOf xs ≤ 200 * S + 400 := by
    intro proj mP hpl hpt hps xs hxs_S
    have hml := listBitEnc_map_proj_le proj hpl xs
    constructor
    · have ht := tmListMap_timeOf_le_linear fxComplexEnc intBitEnc proj mP 6 1 12 0 xs
        (fun z _ => hpt z) (fun z _ => by have := hpl z; omega)
      omega
    · have hs := tmListMap_spaceOf_le fxComplexEnc intBitEnc proj mP xs
        (8 * (listBitEnc fxComplexEnc xs).length + 12) (fun z hz => by
          have := hps z; have := hpl z; have := elem_length_le_listBitEnc fxComplexEnc hz; omega)
      omega
  have hfst_t : ∀ z : FxComplex, (TM2Spec.fst intBitEnc intBitEnc).timeOf z ≤ 6 * (fxComplexEnc z).length + 12 := fun z => by
    rw [tm2Spec_fst_timeOf]; have := fxComplexEnc_fst_le z; have := fxComplexEnc_snd_le z; omega
  have hfst_s : ∀ z : FxComplex, (TM2Spec.fst intBitEnc intBitEnc).spaceOf z ≤ 6 * (fxComplexEnc z).length + 12 := fun z => by
    rw [tm2Spec_fst_spaceOf]; have := fxComplexEnc_fst_le z; have := fxComplexEnc_snd_le z; omega
  have hsnd_t : ∀ z : FxComplex, (TM2Spec.snd intBitEnc intBitEnc).timeOf z ≤ 6 * (fxComplexEnc z).length + 12 := fun z => by
    rw [tm2Spec_snd_timeOf]; have := fxComplexEnc_fst_le z; have := fxComplexEnc_snd_le z; omega
  have hsnd_s : ∀ z : FxComplex, (TM2Spec.snd intBitEnc intBitEnc).spaceOf z ≤ 6 * (fxComplexEnc z).length + 12 := fun z => by
    rw [tm2Spec_snd_spaceOf]; have := fxComplexEnc_fst_le z; have := fxComplexEnc_snd_le z; omega
  obtain ⟨hURe_mt, hURe_ms⟩ := hmap_lin Prod.fst _ fxComplexEnc_fst_le hfst_t hfst_s u (by dsimp only [S]; omega)
  obtain ⟨hUIm_mt, hUIm_ms⟩ := hmap_lin Prod.snd _ fxComplexEnc_snd_le hsnd_t hsnd_s u (by dsimp only [S]; omega)
  obtain ⟨hVRe_mt, hVRe_ms⟩ := hmap_lin Prod.fst _ fxComplexEnc_fst_le hfst_t hfst_s v (by dsimp only [S]; omega)
  obtain ⟨hVIm_mt, hVIm_ms⟩ := hmap_lin Prod.snd _ fxComplexEnc_snd_le hsnd_t hsnd_s v (by dsimp only [S]; omega)
  have hlUR := listBitEnc_map_proj_le Prod.fst fxComplexEnc_fst_le u
  have hlUI := listBitEnc_map_proj_le Prod.snd fxComplexEnc_snd_le u
  have hlVR := listBitEnc_map_proj_le Prod.fst fxComplexEnc_fst_le v
  have hlVI := listBitEnc_map_proj_le Prod.snd fxComplexEnc_snd_le v
  refine ⟨hB3_t, hB3_s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pmfURe]; apply comp_time_bound; dsimp only; omega
  · dsimp only [pmfURe]; apply comp_space_bound; dsimp only; omega
  · dsimp only [pmfUIm]; apply comp_time_bound; dsimp only; omega
  · dsimp only [pmfUIm]; apply comp_space_bound; dsimp only; omega
  · dsimp only [pmfVRe]; apply comp_time_bound; dsimp only; omega
  · dsimp only [pmfVRe]; apply comp_space_bound; dsimp only; omega
  · dsimp only [pmfVIm]; apply comp_time_bound; dsimp only; omega
  · dsimp only [pmfVIm]; apply comp_space_bound; dsimp only; omega

theorem tmPolyMulFx_timeOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (List FxComplex × List FxComplex)) :
    (tmPolyMulFx M).timeOf p ≤
      4194304 * mulTimeBound M ((p.2.1.length + p.2.2.length) * p.1) +
        4 * 10 ^ 11 * ((p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) + p.1 +
          (natEnc p.1).length + (listBitEnc fxComplexEnc p.2.1).length +
          (listBitEnc fxComplexEnc p.2.2).length + 1) + 4 * 10 ^ 11 := by
  rcases p with ⟨B3, u, v⟩
  dsimp only [tmPolyMulFx, tmSpecCongr]
  set L := u.length + v.length
  set S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 1
  set Tmul := mulTimeBound M (L * B3)
  have hS_def : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 1 = S := rfl
  have h0_S : 0 ≤ S := Nat.zero_le S; have h0_T : 0 ≤ Tmul := Nat.zero_le _
  have hLB_S : L * B3 ≤ S := by dsimp only [S]; omega
  have hL_S : L ≤ S := by dsimp only [S]; omega
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have hu_S : (listBitEnc fxComplexEnc u).length ≤ S := by dsimp only [S]; omega
  have hv_S : (listBitEnc fxComplexEnc v).length ≤ S := by dsimp only [S]; omega
  have hpe_uv : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (u, v)).length =
      2 * (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 2 := pairBitEnc_len _ _ u v
  have hin : (polyMulFxInEnc (B3, (u, v))).length ≤ 4 * S + 4 := by
    rw [polyMulFxInEnc, pairBitEnc_len natEnc _, hpe_uv]; omega
  obtain ⟨htB3, _, htUR, _, htUI, _, htVR, _, htVI, _⟩ := pmf_proj_bounds (B3, (u, v))
  have hL_eq : u.length + v.length = L := rfl
  dsimp only at htB3 htUR htUI htVR htVI
  rw [hL_eq, hS_def] at htB3 htUR htUI htVR htVI
  have hpm_len : ∀ (pu pv : FxComplex → ℤ),
      (listBitEnc intBitEnc (polyMulIntSignedFn (B3, (u.map pu, v.map pv)))).length ≤ 2 * (L * B3) + 6 * L := by
    intro pu pv
    have h := polyMulIntSignedFn_bitLen_le B3 (u.map pu) (v.map pv)
    simp only [List.length_map, hL_eq] at h
    have h2L : 2 * L * B3 = 2 * (L * B3) := Nat.mul_assoc _ _ _
    omega
  have hpm_step : ∀ (pu pv : FxComplex → ℤ)
      (mU : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun q => q.2.1.map pu))
      (mV : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun q => q.2.2.map pv)),
      (∀ z, (intBitEnc (pu z)).length ≤ (fxComplexEnc z).length) →
      (∀ z, (intBitEnc (pv z)).length ≤ (fxComplexEnc z).length) →
      mU.timeOf (B3, (u, v)) ≤ 10000 * S + 10000 → mV.timeOf (B3, (u, v)) ≤ 10000 * S + 10000 →
      (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair mU mV)) (tmPolyMulIntSigned M)).timeOf (B3, (u, v)) ≤
        32768 * Tmul + 2500000000 * S + 2500000000 := by
    intro pu pv mU mV hpu hpv htU htV
    have hlu := listBitEnc_map_proj_le pu hpu u
    have hlv := listBitEnc_map_proj_le pv hpv v
    have hP1 : (TM2Spec.pair mU mV).timeOf (B3, (u, v)) ≤ 40100 * S + 40100 := by
      apply pair_time_bound; dsimp only; omega
    have hpe_m : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (u.map pu, v.map pv)).length ≤ 3 * S + 2 := by
      rw [pairBitEnc_len]; omega
    have hP2 : (TM2Spec.pair pmfB3 (TM2Spec.pair mU mV)).timeOf (B3, (u, v)) ≤ 80400 * S + 80400 := by
      apply pair_time_bound; dsimp only; omega
    have hpe_all : (pairBitEnc natEnc (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc)) (B3, (u.map pu, v.map pv))).length ≤ 5 * S + 4 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hmt := tmPolyMulIntSigned_timeOf_le M (B3, (u.map pu, v.map pv))
    simp only [List.length_map, hL_eq] at hmt
    have hmt' : (tmPolyMulIntSigned M).timeOf (B3, (u.map pu, v.map pv)) ≤
        16384 * Tmul + 1200000000 * S + 1200000000 := by
      have : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc intBitEnc (u.map pu)).length +
          (listBitEnc intBitEnc (v.map pv)).length + 1 ≤ S := by
        linarith only [hS_def, hlu, hlv]
      linarith only [hmt, this, h0_S, h0_T]
    have hout := hpm_len pu pv
    apply comp_time_bound; dsimp only
    linarith only [hP2, hmt', hpe_all, hin, hout, hLB_S, hL_S, h0_S, h0_T]
  have hsub_len : ∀ q : ℤ × ℤ, (intBitEnc (q.1 - q.2)).length ≤ (intBitEnc q.1).length + (intBitEnc q.2).length + 2 := fun q => by
    rw [intBitEnc_length]
    have hab : (q.1 - q.2).natAbs ≤ q.1.natAbs + q.2.natAbs := by
      have := Int.natAbs_add_le q.1 (-q.2); simpa [sub_eq_add_neg, Int.natAbs_neg] using this
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le q.1.natAbs q.2.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length]; omega
  have hadd_len : ∀ q : ℤ × ℤ, (intBitEnc (q.1 + q.2)).length ≤ (intBitEnc q.1).length + (intBitEnc q.2).length + 2 := fun q => by
    rw [intBitEnc_length]
    have hab : (q.1 + q.2).natAbs ≤ q.1.natAbs + q.2.natAbs := Int.natAbs_add_le _ _
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le q.1.natAbs q.2.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length]; omega
  have hmRR := hpm_step Prod.fst Prod.fst pmfURe pmfVRe fxComplexEnc_fst_le fxComplexEnc_fst_le htUR htVR
  have hmII := hpm_step Prod.snd Prod.snd pmfUIm pmfVIm fxComplexEnc_snd_le fxComplexEnc_snd_le htUI htVI
  have hmRI := hpm_step Prod.fst Prod.snd pmfURe pmfVIm fxComplexEnc_fst_le fxComplexEnc_snd_le htUR htVI
  have hmIR := hpm_step Prod.snd Prod.fst pmfUIm pmfVRe fxComplexEnc_snd_le fxComplexEnc_fst_le htUI htVR
  set rRR := polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.fst))
  set rII := polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.snd))
  set rRI := polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.snd))
  set rIR := polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.fst))
  have hrRR : (listBitEnc intBitEnc rRR).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.fst Prod.fst
  have hrII : (listBitEnc intBitEnc rII).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.snd Prod.snd
  have hrRI : (listBitEnc intBitEnc rRI).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.fst Prod.snd
  have hrIR : (listBitEnc intBitEnc rIR).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.snd Prod.fst
  set reL := (rRR.zip rII).map fun q => q.1 - q.2
  set imL := (rRI.zip rIR).map fun q => q.1 + q.2
  have hzipRe : (listBitEnc (pairBitEnc intBitEnc intBitEnc) (rRR.zip rII)).length ≤ 6 * (L * B3) + 18 * L := by
    have := listBitEnc_zip_length_le intBitEnc intBitEnc rRR rII; omega
  have hzipIm : (listBitEnc (pairBitEnc intBitEnc intBitEnc) (rRI.zip rIR)).length ≤ 6 * (L * B3) + 18 * L := by
    have := listBitEnc_zip_length_le intBitEnc intBitEnc rRI rIR; omega
  have hreL : (listBitEnc intBitEnc reL).length ≤ 24 * (L * B3) + 72 * L := by
    have hm := listBitEnc_map_length_le (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) 1 2 (rRR.zip rII)
      (fun q _ => by have := hsub_len q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
    dsimp only [reL]; omega
  have himL : (listBitEnc intBitEnc imL).length ≤ 24 * (L * B3) + 72 * L := by
    have hm := listBitEnc_map_length_le (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) 1 2 (rRI.zip rIR)
      (fun q _ => by have := hadd_len q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
    dsimp only [imL]; omega
  have hRe : (pmfRe M).timeOf (B3, (u, v)) ≤ 524288 * Tmul + 45000000000 * S + 45000000000 := by
    dsimp only [pmfRe]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVRe)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVIm)) (tmPolyMulIntSigned M))).timeOf (B3, (u, v)) ≤
        131072 * Tmul + 10000001000 * S + 10000001000 := by
      apply pair_time_bound; dsimp only; linarith only [hmRR, hmII, hrRR, hrII, hin, hLB_S, hL_S, h0_S, h0_T]
    have hpe_r : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (rRR, rII)).length ≤ 24 * S + 2 := by
      rw [pairBitEnc_len]; omega
    have hZ : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVRe)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVIm)) (tmPolyMulIntSigned M)))
        (tmZipList intBitEnc intBitEnc)).timeOf (B3, (u, v)) ≤
        262144 * Tmul + 20000010000 * S + 20000010000 := by
      apply comp_time_bound; dsimp only; have hzt := tmZipList_timeOf_le intBitEnc intBitEnc (rRR, rII); dsimp only at hzt
      linarith only [hP, hzt, hpe_r, hrRR, hrII, hzipRe, hin, hLB_S, hL_S, h0_S, h0_T]
    have hMap : (tmListMap (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) tmIntSub).timeOf (rRR.zip rII) ≤
        500000000 * S + 500000 := by
      have hlin := tmListMap_timeOf_le_linear (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) tmIntSub
        140000 1 400000 2 (rRR.zip rII)
        (fun q _ => by have := tmIntSub_timeOf_le q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
        (fun q _ => by have := hsub_len q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
      linarith only [hlin, hzipRe, hreL, hLB_S, hL_S, h0_S]
    apply comp_time_bound; dsimp only
    linarith only [hZ, hMap, hzipRe, hreL, hin, hLB_S, hL_S, h0_S, h0_T]
  have hIm : (pmfIm M).timeOf (B3, (u, v)) ≤ 524288 * Tmul + 45000000000 * S + 45000000000 := by
    dsimp only [pmfIm]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVIm)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVRe)) (tmPolyMulIntSigned M))).timeOf (B3, (u, v)) ≤
        131072 * Tmul + 10000001000 * S + 10000001000 := by
      apply pair_time_bound; dsimp only; linarith only [hmRI, hmIR, hrRI, hrIR, hin, hLB_S, hL_S, h0_S, h0_T]
    have hpe_r : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (rRI, rIR)).length ≤ 24 * S + 2 := by
      rw [pairBitEnc_len]; omega
    have hZ : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVIm)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVRe)) (tmPolyMulIntSigned M)))
        (tmZipList intBitEnc intBitEnc)).timeOf (B3, (u, v)) ≤
        262144 * Tmul + 20000010000 * S + 20000010000 := by
      apply comp_time_bound; dsimp only; have hzt := tmZipList_timeOf_le intBitEnc intBitEnc (rRI, rIR); dsimp only at hzt
      linarith only [hP, hzt, hpe_r, hrRI, hrIR, hzipIm, hin, hLB_S, hL_S, h0_S, h0_T]
    have hMap : (tmListMap (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) tmIntAdd).timeOf (rRI.zip rIR) ≤
        500000000 * S + 500000 := by
      have hlin := tmListMap_timeOf_le_linear (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) tmIntAdd
        140000 1 400000 2 (rRI.zip rIR)
        (fun q _ => by have := tmIntAdd_timeOf_le q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
        (fun q _ => by have := hadd_len q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
      linarith only [hlin, hzipIm, himL, hLB_S, hL_S, h0_S]
    apply comp_time_bound; dsimp only
    linarith only [hZ, hMap, hzipIm, himL, hin, hLB_S, hL_S, h0_S, h0_T]
  have hout_l : (listBitEnc fxComplexEnc (reL.zip imL)).length ≤ 72 * (L * B3) + 216 * L := by
    have := listBitEnc_zip_length_le intBitEnc intBitEnc reL imL; dsimp only [fxComplexEnc]; omega
  have hPair : (TM2Spec.pair (pmfRe M) (pmfIm M)).timeOf (B3, (u, v)) ≤
      2097152 * Tmul + 180000010000 * S + 180000010000 := by
    apply pair_time_bound; dsimp only; linarith only [hRe, hIm, hreL, himL, hin, hLB_S, hL_S, h0_S, h0_T]
  apply comp_time_bound; dsimp only; have hzt := tmZipList_timeOf_le intBitEnc intBitEnc (reL, imL); dsimp only at hzt
  have hpe_ri : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (reL, imL)).length ≤ 288 * S + 2 := by
    rw [pairBitEnc_len]; omega
  linarith only [hPair, hzt, hpe_ri, hreL, himL, hout_l, hin, hLB_S, hL_S, h0_S, h0_T]

theorem tmPolyMulFx_spaceOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (p : ℕ × (List FxComplex × List FxComplex)) :
    (tmPolyMulFx M).spaceOf p ≤
      160 * mulTimeBound M ((p.2.1.length + p.2.2.length) * p.1) * maxPushCount M.tm +
        2 * 10 ^ 7 * ((p.2.1.length + p.2.2.length) * p.1 + (p.2.1.length + p.2.2.length) + p.1 +
          (natEnc p.1).length + (listBitEnc fxComplexEnc p.2.1).length +
          (listBitEnc fxComplexEnc p.2.2).length + 1) + 2 * 10 ^ 7 := by
  rcases p with ⟨B3, u, v⟩
  dsimp only [tmPolyMulFx, tmSpecCongr]
  set L := u.length + v.length
  set S := L * B3 + L + B3 + (natEnc B3).length + (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 1
  set Smul := mulTimeBound M (L * B3) * maxPushCount M.tm
  have hS_def : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 1 = S := rfl
  have h0_S : 0 ≤ S := Nat.zero_le S; have h0_Sm : 0 ≤ Smul := Nat.zero_le _
  have hLB_S : L * B3 ≤ S := by dsimp only [S]; omega
  have hL_S : L ≤ S := by dsimp only [S]; omega
  have hB3_S : (natEnc B3).length ≤ S := by dsimp only [S]; omega
  have hu_S : (listBitEnc fxComplexEnc u).length ≤ S := by dsimp only [S]; omega
  have hv_S : (listBitEnc fxComplexEnc v).length ≤ S := by dsimp only [S]; omega
  have hpe_uv : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (u, v)).length =
      2 * (listBitEnc fxComplexEnc u).length + (listBitEnc fxComplexEnc v).length + 2 := pairBitEnc_len _ _ u v
  have hin : (polyMulFxInEnc (B3, (u, v))).length ≤ 4 * S + 4 := by
    rw [polyMulFxInEnc, pairBitEnc_len natEnc _, hpe_uv]; omega
  obtain ⟨_, hsB3, _, hsUR, _, hsUI, _, hsVR, _, hsVI⟩ := pmf_proj_bounds (B3, (u, v))
  have hL_eq : u.length + v.length = L := rfl
  dsimp only at hsB3 hsUR hsUI hsVR hsVI
  rw [hL_eq, hS_def] at hsB3 hsUR hsUI hsVR hsVI
  have hpm_len : ∀ (pu pv : FxComplex → ℤ),
      (listBitEnc intBitEnc (polyMulIntSignedFn (B3, (u.map pu, v.map pv)))).length ≤ 2 * (L * B3) + 6 * L := by
    intro pu pv
    have h := polyMulIntSignedFn_bitLen_le B3 (u.map pu) (v.map pv)
    simp only [List.length_map, hL_eq] at h
    have h2L : 2 * L * B3 = 2 * (L * B3) := Nat.mul_assoc _ _ _
    omega
  have hpm_step : ∀ (pu pv : FxComplex → ℤ)
      (mU : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun q => q.2.1.map pu))
      (mV : TM2Spec polyMulFxInEnc (listBitEnc intBitEnc) (fun q => q.2.2.map pv)),
      (∀ z, (intBitEnc (pu z)).length ≤ (fxComplexEnc z).length) →
      (∀ z, (intBitEnc (pv z)).length ≤ (fxComplexEnc z).length) →
      mU.spaceOf (B3, (u, v)) ≤ 300 * S + 500 → mV.spaceOf (B3, (u, v)) ≤ 300 * S + 500 →
      (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair mU mV)) (tmPolyMulIntSigned M)).spaceOf (B3, (u, v)) ≤
        30 * Smul + 4000000 * S + 4000000 := by
    intro pu pv mU mV hpu hpv hsU hsV
    have hlu := listBitEnc_map_proj_le pu hpu u
    have hlv := listBitEnc_map_proj_le pv hpv v
    have hP1 : (TM2Spec.pair mU mV).spaceOf (B3, (u, v)) ≤ 700 * S + 1100 := by
      apply pair_space_bound; dsimp only; omega
    have hpe_m : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (u.map pu, v.map pv)).length ≤ 3 * S + 2 := by
      rw [pairBitEnc_len]; omega
    have hP2 : (TM2Spec.pair pmfB3 (TM2Spec.pair mU mV)).spaceOf (B3, (u, v)) ≤ 800 * S + 1300 := by
      apply pair_space_bound; dsimp only; omega
    have hpe_all : (pairBitEnc natEnc (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc)) (B3, (u.map pu, v.map pv))).length ≤ 5 * S + 4 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hms := tmPolyMulIntSigned_spaceOf_le M (B3, (u.map pu, v.map pv))
    simp only [List.length_map, hL_eq] at hms
    have h30 : 30 * mulTimeBound M (L * B3) * maxPushCount M.tm = 30 * Smul := Nat.mul_assoc _ _ _
    rw [h30] at hms
    have hms' : (tmPolyMulIntSigned M).spaceOf (B3, (u.map pu, v.map pv)) ≤
        30 * Smul + 3500000 * S + 3500000 := by
      have : L * B3 + L + B3 + (natEnc B3).length + (listBitEnc intBitEnc (u.map pu)).length +
          (listBitEnc intBitEnc (v.map pv)).length + 1 ≤ S := by
        linarith only [hS_def, hlu, hlv]
      linarith only [hms, this, h0_S, h0_Sm]
    have hout := hpm_len pu pv
    apply comp_space_bound; dsimp only
    linarith only [hP2, hms', hpe_all, hin, hout, hLB_S, hL_S, h0_S, h0_Sm]
  have hsub_len : ∀ q : ℤ × ℤ, (intBitEnc (q.1 - q.2)).length ≤ (intBitEnc q.1).length + (intBitEnc q.2).length + 2 := fun q => by
    rw [intBitEnc_length]
    have hab : (q.1 - q.2).natAbs ≤ q.1.natAbs + q.2.natAbs := by
      have := Int.natAbs_add_le q.1 (-q.2); simpa [sub_eq_add_neg, Int.natAbs_neg] using this
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le q.1.natAbs q.2.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length]; omega
  have hadd_len : ∀ q : ℤ × ℤ, (intBitEnc (q.1 + q.2)).length ≤ (intBitEnc q.1).length + (intBitEnc q.2).length + 2 := fun q => by
    rw [intBitEnc_length]
    have hab : (q.1 + q.2).natAbs ≤ q.1.natAbs + q.2.natAbs := Int.natAbs_add_le _ _
    have hs := Nat.size_le_size hab; have ha := natEnc_length_add_le q.1.natAbs q.2.natAbs
    rw [natEnc_length] at ha ⊢; simp only [intBitEnc_length]; omega
  have hmRR := hpm_step Prod.fst Prod.fst pmfURe pmfVRe fxComplexEnc_fst_le fxComplexEnc_fst_le hsUR hsVR
  have hmII := hpm_step Prod.snd Prod.snd pmfUIm pmfVIm fxComplexEnc_snd_le fxComplexEnc_snd_le hsUI hsVI
  have hmRI := hpm_step Prod.fst Prod.snd pmfURe pmfVIm fxComplexEnc_fst_le fxComplexEnc_snd_le hsUR hsVI
  have hmIR := hpm_step Prod.snd Prod.fst pmfUIm pmfVRe fxComplexEnc_snd_le fxComplexEnc_fst_le hsUI hsVR
  set rRR := polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.fst))
  set rII := polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.snd))
  set rRI := polyMulIntSignedFn (B3, (u.map Prod.fst, v.map Prod.snd))
  set rIR := polyMulIntSignedFn (B3, (u.map Prod.snd, v.map Prod.fst))
  have hrRR : (listBitEnc intBitEnc rRR).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.fst Prod.fst
  have hrII : (listBitEnc intBitEnc rII).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.snd Prod.snd
  have hrRI : (listBitEnc intBitEnc rRI).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.fst Prod.snd
  have hrIR : (listBitEnc intBitEnc rIR).length ≤ 2 * (L * B3) + 6 * L := hpm_len Prod.snd Prod.fst
  set reL := (rRR.zip rII).map fun q => q.1 - q.2
  set imL := (rRI.zip rIR).map fun q => q.1 + q.2
  have hzipRe : (listBitEnc (pairBitEnc intBitEnc intBitEnc) (rRR.zip rII)).length ≤ 6 * (L * B3) + 18 * L := by
    have := listBitEnc_zip_length_le intBitEnc intBitEnc rRR rII; omega
  have hzipIm : (listBitEnc (pairBitEnc intBitEnc intBitEnc) (rRI.zip rIR)).length ≤ 6 * (L * B3) + 18 * L := by
    have := listBitEnc_zip_length_le intBitEnc intBitEnc rRI rIR; omega
  have hreL : (listBitEnc intBitEnc reL).length ≤ 24 * (L * B3) + 72 * L := by
    have hm := listBitEnc_map_length_le (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) 1 2 (rRR.zip rII)
      (fun q _ => by have := hsub_len q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
    dsimp only [reL]; omega
  have himL : (listBitEnc intBitEnc imL).length ≤ 24 * (L * B3) + 72 * L := by
    have hm := listBitEnc_map_length_le (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) 1 2 (rRI.zip rIR)
      (fun q _ => by have := hadd_len q; rw [pairBitEnc_len intBitEnc intBitEnc]; omega)
    dsimp only [imL]; omega
  have hRe : (pmfRe M).spaceOf (B3, (u, v)) ≤ 60 * Smul + 9000000 * S + 9000000 := by
    dsimp only [pmfRe]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVRe)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVIm)) (tmPolyMulIntSigned M))).spaceOf (B3, (u, v)) ≤
        60 * Smul + 8000500 * S + 8000500 := by
      apply pair_space_bound; dsimp only; linarith only [hmRR, hmII, hrRR, hrII, hin, hLB_S, hL_S, h0_S, h0_Sm]
    have hpe_r : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (rRR, rII)).length ≤ 24 * S + 2 := by
      rw [pairBitEnc_len]; omega
    have hZ : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVRe)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVIm)) (tmPolyMulIntSigned M)))
        (tmZipList intBitEnc intBitEnc)).spaceOf (B3, (u, v)) ≤
        60 * Smul + 8002000 * S + 8002000 := by
      apply comp_space_bound; dsimp only; have hzs := tmZipList_spaceOf_le intBitEnc intBitEnc (rRR, rII); dsimp only at hzs
      linarith only [hP, hzs, hpe_r, hrRR, hrII, hzipRe, hin, hLB_S, hL_S, h0_S, h0_Sm]
    have hMap : (tmListMap (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) tmIntSub).spaceOf (rRR.zip rII) ≤
        900000 * S + 100000 := by
      have hms := tmListMap_spaceOf_le (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 - q.2) tmIntSub (rRR.zip rII)
        (2300 * (listBitEnc (pairBitEnc intBitEnc intBitEnc) (rRR.zip rII)).length + 6000)
        (fun q hq => by
          have := tmIntSub_spaceOf_le q; have := hsub_len q
          have he := elem_length_le_listBitEnc (pairBitEnc intBitEnc intBitEnc) hq
          rw [pairBitEnc_len intBitEnc intBitEnc] at he ⊢; omega)
      linarith only [hms, hzipRe, hreL, hLB_S, hL_S, h0_S]
    apply comp_space_bound; dsimp only
    linarith only [hZ, hMap, hzipRe, hreL, hin, hLB_S, hL_S, h0_S, h0_Sm]
  have hIm : (pmfIm M).spaceOf (B3, (u, v)) ≤ 60 * Smul + 9000000 * S + 9000000 := by
    dsimp only [pmfIm]
    have hP : (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVIm)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVRe)) (tmPolyMulIntSigned M))).spaceOf (B3, (u, v)) ≤
        60 * Smul + 8000500 * S + 8000500 := by
      apply pair_space_bound; dsimp only; linarith only [hmRI, hmIR, hrRI, hrIR, hin, hLB_S, hL_S, h0_S, h0_Sm]
    have hpe_r : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (rRI, rIR)).length ≤ 24 * S + 2 := by
      rw [pairBitEnc_len]; omega
    have hZ : (TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfURe pmfVIm)) (tmPolyMulIntSigned M))
        (TM2Spec.comp (TM2Spec.pair pmfB3 (TM2Spec.pair pmfUIm pmfVRe)) (tmPolyMulIntSigned M)))
        (tmZipList intBitEnc intBitEnc)).spaceOf (B3, (u, v)) ≤
        60 * Smul + 8002000 * S + 8002000 := by
      apply comp_space_bound; dsimp only; have hzs := tmZipList_spaceOf_le intBitEnc intBitEnc (rRI, rIR); dsimp only at hzs
      linarith only [hP, hzs, hpe_r, hrRI, hrIR, hzipIm, hin, hLB_S, hL_S, h0_S, h0_Sm]
    have hMap : (tmListMap (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) tmIntAdd).spaceOf (rRI.zip rIR) ≤
        900000 * S + 100000 := by
      have hms := tmListMap_spaceOf_le (pairBitEnc intBitEnc intBitEnc) intBitEnc (fun q : ℤ × ℤ => q.1 + q.2) tmIntAdd (rRI.zip rIR)
        (2100 * (listBitEnc (pairBitEnc intBitEnc intBitEnc) (rRI.zip rIR)).length + 4020)
        (fun q hq => by
          have := tmIntAdd_spaceOf_le q; have := hadd_len q
          have he := elem_length_le_listBitEnc (pairBitEnc intBitEnc intBitEnc) hq
          rw [pairBitEnc_len intBitEnc intBitEnc] at he ⊢; omega)
      linarith only [hms, hzipIm, himL, hLB_S, hL_S, h0_S]
    apply comp_space_bound; dsimp only
    linarith only [hZ, hMap, hzipIm, himL, hin, hLB_S, hL_S, h0_S, h0_Sm]
  have hout_l : (listBitEnc fxComplexEnc (reL.zip imL)).length ≤ 72 * (L * B3) + 216 * L := by
    have := listBitEnc_zip_length_le intBitEnc intBitEnc reL imL; dsimp only [fxComplexEnc]; omega
  have hPair : (TM2Spec.pair (pmfRe M) (pmfIm M)).spaceOf (B3, (u, v)) ≤
      120 * Smul + 18001000 * S + 18001000 := by
    apply pair_space_bound; dsimp only; linarith only [hRe, hIm, hreL, himL, hin, hLB_S, hL_S, h0_S, h0_Sm]
  apply comp_space_bound; dsimp only; have hzs := tmZipList_spaceOf_le intBitEnc intBitEnc (reL, imL); dsimp only at hzs
  have hpe_ri : (pairBitEnc (listBitEnc intBitEnc) (listBitEnc intBitEnc) (reL, imL)).length ≤ 288 * S + 2 := by
    rw [pairBitEnc_len]; omega
  have h160 : 160 * mulTimeBound M (L * B3) * maxPushCount M.tm = 160 * Smul := Nat.mul_assoc _ _ _
  rw [h160]
  linarith only [hPair, hzs, hpe_ri, hreL, himL, hout_l, hin, hLB_S, hL_S, h0_S, h0_Sm]

private lemma listBitEnc_reverse_length {α : Type} (ea : α → List Bool) (xs : List α) :
    (listBitEnc ea xs.reverse).length = (listBitEnc ea xs).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.reverse_cons, listBitEnc_append, List.length_append, 
      listBitEnc, List.length_nil]
    omega

/-- Pure functional specification computed by `tmBluesteinDFT M` on `(B, (B3, (ω, a)))`. -/
def bluesteinDFTFn (p : ℕ × (ℕ × (FxComplex × List FxComplex))) : List FxComplex :=
  let B := p.1; let B3 := p.2.1; let ω := p.2.2.1; let a := p.2.2.2
  let J := a.length
  let u := (List.range J).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
  let v := (List.range (a ++ a).length).map fun r => chirpFixed B ω r
  let prod := polyMulFxFn (B3, (u.reverse, v))
  let conv := (prod.drop (J - 1)).take J
  let scaled := conv.map fun z => (intDivPow2 B z.1, intDivPow2 B z.2)
  (List.range scaled.length).map fun k => fxMul B (scaled.getD k (0, 0)) (fxConj (chirpFixed B ω k))

/-- **Exactness of `tmBluesteinDFT M`:** under Kronecker non-overflow bounds on `B3`,
`bluesteinDFTFn (B, (B3, (ω, a)))` equals `bluesteinDFTFixed B ω a` identically! -/
theorem tmBluesteinDFT_exact (B B3 : ℕ) (ω : FxComplex) (a : List FxComplex)
    (hu : ∀ j < a.length,
      let z := fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
      z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2))
    (hv : ∀ r < 2 * a.length,
      (chirpFixed B ω r).1.natAbs < 2 ^ (B3 / 2) ∧ (chirpFixed B ω r).2.natAbs < 2 ^ (B3 / 2))
    (hB3 : a.length * (2 ^ (B3 / 2)) ^ 2 < 2 ^ B3) :
    bluesteinDFTFn (B, (B3, (ω, a))) = bluesteinDFTFixed B ω a := by
  dsimp only [bluesteinDFTFn, bluesteinDFTFixed]
  have h2a : (a ++ a).length = 2 * a.length := by simp; omega
  rw [h2a]
  set u := (List.range a.length).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
  set v := (List.range (2 * a.length)).map fun r => chirpFixed B ω r
  have hu_mem : ∀ z ∈ u.reverse, z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2) := by
    intro z hz; rw [List.mem_reverse] at hz
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    exact hu j (List.mem_range.mp hj)
  have hv_mem : ∀ w ∈ v, w.1.natAbs < 2 ^ (B3 / 2) ∧ w.2.natAbs < 2 ^ (B3 / 2) := by
    intro w hw; rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
    exact hv r (List.mem_range.mp hr)
  have hprod : polyMulFxFn (B3, (u.reverse, v)) =
      (List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v) := by
    have h := tmPolyMulFx_exact B3 u.reverse v hu_mem hv_mem (by simp [u]; exact hB3)
    simpa [List.length_reverse] using h
  rw [hprod]
  set conv := (((List.range (u.length + v.length)).map (polyMulFxCoeff u.reverse v)).drop (a.length - 1)).take a.length
  have hconv_len : conv.length = a.length := by
    simp only [conv, List.length_take, List.length_drop, List.length_map, List.length_range, u, v]
    omega
  simp only [List.length_map, hconv_len]
  refine List.map_congr_left fun k hk => ?_
  have hk_lt : k < conv.length := by rw [hconv_len]; exact List.mem_range.mp hk
  have hget : (conv.map fun z => (intDivPow2 B z.1, intDivPow2 B z.2)).getD k (0, 0) =
      (intDivPow2 B (conv.getD k (0, 0)).1, intDivPow2 B (conv.getD k (0, 0)).2) := by
    simp [List.getD_eq_getElem?_getD, hk_lt]
  rw [hget]

abbrev bluesteinDFTInEnc : ℕ × (ℕ × (FxComplex × List FxComplex)) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))

private noncomputable def bdB : TM2Spec bluesteinDFTInEnc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc _
private noncomputable def bdB3 : TM2Spec bluesteinDFTInEnc natEnc (fun p => p.2.1) :=
  TM2Spec.comp (TM2Spec.snd natEnc _) (TM2Spec.fst natEnc _)
private noncomputable def bdW : TM2Spec bluesteinDFTInEnc fxComplexEnc (fun p => p.2.2.1) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc _) (TM2Spec.snd natEnc _)) (TM2Spec.fst fxComplexEnc _)
private noncomputable def bdA : TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc) (fun p => p.2.2.2) :=
  TM2Spec.comp (TM2Spec.comp (TM2Spec.snd natEnc _) (TM2Spec.snd natEnc _)) (TM2Spec.snd fxComplexEnc _)

private noncomputable def bdU (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc)
      (fun p => (List.range p.2.2.2.length).map fun j =>
        fxMul p.1 (p.2.2.2.getD j (0, 0)) (fxConj (chirpFixed p.1 p.2.2.1 j))) :=
  TM2Spec.comp (TM2Spec.pair bdB (TM2Spec.pair bdW bdA)) (tmChirpScale M)

private noncomputable def bdURev (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc)
      (fun p => ((List.range p.2.2.2.length).map fun j =>
        fxMul p.1 (p.2.2.2.getD j (0, 0)) (fxConj (chirpFixed p.1 p.2.2.1 j))).reverse) :=
  TM2Spec.comp (bdU M) (tmListRev fxComplexEnc)

private noncomputable def bdV (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc)
      (fun p => (List.range (p.2.2.2 ++ p.2.2.2).length).map fun r => chirpFixed p.1 p.2.2.1 r) :=
  TM2Spec.comp (TM2Spec.pair bdB (TM2Spec.pair bdW (TM2Spec.comp bdA (tmListDup fxComplexEnc)))) (tmChirpGen M)

private noncomputable def bdProd (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc)
      (fun p =>
        let u := (List.range p.2.2.2.length).map fun j =>
          fxMul p.1 (p.2.2.2.getD j (0, 0)) (fxConj (chirpFixed p.1 p.2.2.1 j))
        let v := (List.range (p.2.2.2 ++ p.2.2.2).length).map fun r => chirpFixed p.1 p.2.2.1 r
        polyMulFxFn (p.2.1, (u.reverse, v))) :=
  TM2Spec.comp (TM2Spec.pair bdB3 (TM2Spec.pair (bdURev M) (bdV M))) (tmPolyMulFx M)

private noncomputable def bdLen : TM2Spec bluesteinDFTInEnc natEnc (fun p => p.2.2.2.length) :=
  TM2Spec.comp bdA (tmListLen fxComplexEnc)

private noncomputable def bdStart : TM2Spec bluesteinDFTInEnc natEnc (fun p => p.2.2.2.length - 1) :=
  TM2Spec.comp (TM2Spec.pair bdLen (TM2Spec.const bluesteinDFTInEnc natEnc 1)) tmNatSub

private noncomputable def bdConv (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc)
      (fun p =>
        let u := (List.range p.2.2.2.length).map fun j =>
          fxMul p.1 (p.2.2.2.getD j (0, 0)) (fxConj (chirpFixed p.1 p.2.2.1 j))
        let v := (List.range (p.2.2.2 ++ p.2.2.2).length).map fun r => chirpFixed p.1 p.2.2.1 r
        ((polyMulFxFn (p.2.1, (u.reverse, v))).drop (p.2.2.2.length - 1)).take p.2.2.2.length) :=
  TM2Spec.comp (TM2Spec.pair bdStart (TM2Spec.pair bdLen (bdProd M))) (tmListSlice fxComplexEnc)

private noncomputable def bdScaled (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc)
      (fun p =>
        let u := (List.range p.2.2.2.length).map fun j =>
          fxMul p.1 (p.2.2.2.getD j (0, 0)) (fxConj (chirpFixed p.1 p.2.2.1 j))
        let v := (List.range (p.2.2.2 ++ p.2.2.2).length).map fun r => chirpFixed p.1 p.2.2.1 r
        (((polyMulFxFn (p.2.1, (u.reverse, v))).drop (p.2.2.2.length - 1)).take p.2.2.2.length).map
          fun z => (intDivPow2 p.1 z.1, intDivPow2 p.1 z.2)) :=
  TM2Spec.comp (TM2Spec.pair bdB (bdConv M)) tmListShiftRFx

/-- **`tmBluesteinDFT M` (Paper Lemma 7 / Eq. (4.3)):** Fixed-point complex Bluestein DFT on
`(B, (B3, (ω, a)))`, using streaming chirp scaling (`tmChirpScale M`, `tmChirpGen M`) and one
complex polynomial multiplication (`tmPolyMulFx M`, width `3 * a.length * B3`). -/
noncomputable def tmBluesteinDFT (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinDFTInEnc (listBitEnc fxComplexEnc) bluesteinDFTFn :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair bdB (TM2Spec.pair bdW (bdScaled M))) (tmChirpScale M)) (fun _ => rfl)

private lemma bd_proj_bounds (B B3 : ℕ) (ω : FxComplex) (a : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hB3 : B3 + (natEnc B3).length + 1 ≤ W)
    (hω : (fxComplexEnc ω).length ≤ W) (ha : ∀ x ∈ a, (fxComplexEnc x).length ≤ W) :
    let p := (B, (B3, (ω, a)))
    let LJ := a.length * (2 * W + 2)
    (bluesteinDFTInEnc p).length ≤ LJ + 6 * W + 6 ∧
    bdB.timeOf p ≤ 4 * LJ + 30 * W + 50 ∧ bdB.spaceOf p ≤ 2 * LJ + 20 * W + 30 ∧
    bdB3.timeOf p ≤ 20 * LJ + 120 * W + 160 ∧ bdB3.spaceOf p ≤ 10 * LJ + 60 * W + 80 ∧
    bdW.timeOf p ≤ 85 * LJ + 460 * W + 600 ∧ bdW.spaceOf p ≤ 30 * LJ + 180 * W + 220 ∧
    bdA.timeOf p ≤ 85 * LJ + 460 * W + 600 ∧ bdA.spaceOf p ≤ 30 * LJ + 180 * W + 220 := by
  dsimp only
  set LJ := a.length * (2 * W + 2)
  have ha_l : (listBitEnc fxComplexEnc a).length ≤ LJ := listBitEnc_length_le_of_uniform fxComplexEnc W a ha
  have hpe_wa : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, a)).length ≤ LJ + 2 * W + 2 := by
    rw [pairBitEnc_len fxComplexEnc _]; omega
  have hpe_b3wa : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (B3, (ω, a))).length ≤
      LJ + 4 * W + 4 := by
    rw [pairBitEnc_len natEnc _]; omega
  have hin : (bluesteinDFTInEnc (B, (B3, (ω, a)))).length ≤ LJ + 6 * W + 6 := by
    rw [bluesteinDFTInEnc, pairBitEnc_len natEnc _]; omega
  have hin' : (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))) (B, (B3, (ω, a)))).length ≤ LJ + 6 * W + 6 := hin
  have hB_t : bdB.timeOf (B, (B3, (ω, a))) ≤ 4 * LJ + 30 * W + 50 := by
    dsimp only [bdB]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hB_s : bdB.spaceOf (B, (B3, (ω, a))) ≤ 2 * LJ + 20 * W + 30 := by
    dsimp only [bdB]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hB3_t : bdB3.timeOf (B, (B3, (ω, a))) ≤ 20 * LJ + 120 * W + 160 := by
    dsimp only [bdB3]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_fst_timeOf]; dsimp only; omega
  have hB3_s : bdB3.spaceOf (B, (B3, (ω, a))) ≤ 10 * LJ + 60 * W + 80 := by
    dsimp only [bdB3]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_fst_spaceOf]; dsimp only; omega
  have hWA_t : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))
      (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))).timeOf (B, (B3, (ω, a))) ≤
      30 * LJ + 160 * W + 200 := by
    apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf, tm2Spec_snd_timeOf]; dsimp only; omega
  have hWA_s : (TM2Spec.comp (TM2Spec.snd natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))
      (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))).spaceOf (B, (B3, (ω, a))) ≤
      14 * LJ + 80 * W + 100 := by
    apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf, tm2Spec_snd_spaceOf]; dsimp only; omega
  have hW_t : bdW.timeOf (B, (B3, (ω, a))) ≤ 85 * LJ + 460 * W + 600 := by
    dsimp only [bdW]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hW_s : bdW.spaceOf (B, (B3, (ω, a))) ≤ 30 * LJ + 180 * W + 220 := by
    dsimp only [bdW]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hA_t : bdA.timeOf (B, (B3, (ω, a))) ≤ 85 * LJ + 460 * W + 600 := by
    dsimp only [bdA]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; dsimp only; omega
  have hA_s : bdA.spaceOf (B, (B3, (ω, a))) ≤ 30 * LJ + 180 * W + 220 := by
    dsimp only [bdA]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
  exact ⟨hin, hB_t, hB_s, hB3_t, hB3_s, hW_t, hW_s, hA_t, hA_s⟩

/-- **Time Bound for `tmBluesteinDFT M` (Paper Lemma 7 / Eq. (4.3)):**
`O(M.time (3 * J * B3) + J * (M.time (2 * W) + W + 1) + W + 1)`. -/
theorem tmBluesteinDFT_timeOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B B3 : ℕ) (ω : FxComplex) (a : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hB3 : B3 + (natEnc B3).length + 1 ≤ W)
    (hB3W : 3 * B3 + 14 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (ha : ∀ x ∈ a, (fxComplexEnc x).length ≤ W)
    (hch : ∀ j < 2 * a.length, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ W) :
    (tmBluesteinDFT M).timeOf (B, (B3, (ω, a))) ≤
      2 ^ 31 * mulTimeBound M (3 * a.length * B3) +
        a.length * (10 ^ 11 * mulTimeBound M (2 * W) + 2 * 10 ^ 16 * W + 2 * 10 ^ 16) +
        4 * 10 ^ 14 * W + 4 * 10 ^ 14 := by
  let p := (B, (B3, (ω, a)))
  set J := a.length
  set LJ := J * (2 * W + 2)
  set T2W := mulTimeBound M (2 * W)
  set Tpm := mulTimeBound M (3 * J * B3)
  have h0_W : 0 ≤ W := Nat.zero_le _; have h0_LJ : 0 ≤ LJ := Nat.zero_le _
  have h0_T2 : 0 ≤ T2W := Nat.zero_le _; have h0_Tp : 0 ≤ Tpm := Nat.zero_le _
  have hW14 : 14 ≤ W := by omega
  have hJ_LJ : J ≤ LJ := by
    have h1 : 1 ≤ 2 * W + 2 := by omega
    calc J = J * 1 := (Nat.mul_one J).symm
      _ ≤ J * (2 * W + 2) := Nat.mul_le_mul_left J h1
  have hJW_LJ : J * W ≤ LJ := Nat.mul_le_mul_left J (by omega)
  have hJB3_LJ : 3 * J * B3 ≤ 2 * LJ := by
    have h1 : 3 * B3 ≤ 2 * (2 * W + 2) := by omega
    calc 3 * J * B3 = J * (3 * B3) := by ring
      _ ≤ J * (2 * (2 * W + 2)) := Nat.mul_le_mul_left J h1
      _ = 2 * LJ := by dsimp only [LJ]; ring
  have ha_l : (listBitEnc fxComplexEnc a).length ≤ LJ := listBitEnc_length_le_of_uniform fxComplexEnc W a ha
  obtain ⟨hin, hB_t, _, hB3_t, _, hW_t, _, hA_t, _⟩ := bd_proj_bounds B B3 ω a W hB hB3 hω ha
  have hLJ_eq : a.length * (2 * W + 2) = LJ := rfl
  rw [hLJ_eq] at hin hB_t hB3_t hW_t hA_t
  set u := (List.range J).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
  set v := (List.range (a ++ a).length).map fun r => chirpFixed B ω r
  set prod := polyMulFxFn (B3, (u.reverse, v))
  set conv := (prod.drop (J - 1)).take J
  set scaled := conv.map fun z => (intDivPow2 B z.1, intDivPow2 B z.2)
  have hu_len : u.length = J := by simp [u]
  have hv_len : v.length = 2 * J := by simp [v]; omega
  have hu_el : ∀ z ∈ u, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    have hj_lt : j < a.length := List.mem_range.mp hj
    have hget : a.getD j (0, 0) = a[j] := by simp [List.getD_eq_getElem?_getD, hj_lt]
    rw [hget]
    have hx := ha a[j] (List.getElem_mem hj_lt)
    have hc := (hch j (by omega)).2
    have hmul := fxComplexEnc_fxMul_length_le B a[j] (fxConj (chirpFixed B ω j))
    rw [fxComplexEnc_fxConj_length] at hmul; dsimp only [chirpFixed] at hmul ⊢; omega
  have hu_l : (listBitEnc fxComplexEnc u).length ≤ 14 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) u hu_el
    rw [hu_len] at h1
    have hle : 2 * (12 * W + 18) + 2 ≤ 14 * (2 * W + 2) := by omega
    calc (listBitEnc fxComplexEnc u).length ≤ J * (2 * (12 * W + 18) + 2) := h1
      _ ≤ J * (14 * (2 * W + 2)) := Nat.mul_le_mul_left J hle
      _ = 14 * LJ := by dsimp only [LJ]; ring
  have huRev_l : (listBitEnc fxComplexEnc u.reverse).length ≤ 14 * LJ := by
    rw [listBitEnc_reverse_length]; exact hu_l
  have hv_el : ∀ z ∈ v, (fxComplexEnc z).length ≤ W := by
    intro z hz; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hr_lt : r < 2 * J := by have := List.mem_range.mp hr; simp at this; omega
    exact (hch r hr_lt).2
  have hv_l : (listBitEnc fxComplexEnc v).length ≤ 2 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W v hv_el
    rw [hv_len] at h1
    calc (listBitEnc fxComplexEnc v).length ≤ 2 * J * (2 * W + 2) := h1
      _ = 2 * LJ := by dsimp only [LJ]; ring
  have hprod_len : prod.length = 3 * J := by
    dsimp only [prod]; rw [polyMulFxFn_length, List.length_reverse, hu_len, hv_len]; omega
  have hprod_el : ∀ z ∈ prod, (fxComplexEnc z).length ≤ W := fun z hz =>
    le_trans (polyMulFxFn_elem_bitLen_le B3 u.reverse v z hz) hB3W
  have hprod_l : (listBitEnc fxComplexEnc prod).length ≤ 3 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W prod hprod_el
    rw [hprod_len] at h1
    calc (listBitEnc fxComplexEnc prod).length ≤ 3 * J * (2 * W + 2) := h1
      _ = 3 * LJ := by dsimp only [LJ]; ring
  have hconv_len : conv.length = J := by
    dsimp only [conv]; rw [List.length_take, List.length_drop, hprod_len]; omega
  have hconv_el : ∀ z ∈ conv, (fxComplexEnc z).length ≤ W := fun z hz =>
    hprod_el z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  have hconv_l : (listBitEnc fxComplexEnc conv).length ≤ LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W conv hconv_el
    rw [hconv_len] at h1; exact h1
  have hscaled_len : scaled.length = J := by simp [scaled, hconv_len]
  have hscaled_el : ∀ z ∈ scaled, (fxComplexEnc z).length ≤ W := by
    intro z hz; rcases List.mem_map.mp hz with ⟨c, hc, rfl⟩
    exact le_trans (fxComplexEnc_shiftR_length_le B c) (hconv_el c hc)
  have hscaled_l : (listBitEnc fxComplexEnc scaled).length ≤ LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W scaled hscaled_el
    rw [hscaled_len] at h1; exact h1
  have hout_el : ∀ z ∈ bluesteinDFTFn p, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; dsimp only [bluesteinDFTFn, p] at hz
    rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
    have hk_lt : k < scaled.length := List.mem_range.mp hk
    have hget : scaled.getD k (0, 0) = scaled[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
    rw [hget]
    have hx := hscaled_el scaled[k] (List.getElem_mem hk_lt)
    have hc := (hch k (by omega)).2
    have hmul := fxComplexEnc_fxMul_length_le B scaled[k] (fxConj (chirpFixed B ω k))
    rw [fxComplexEnc_fxConj_length] at hmul; dsimp only [chirpFixed] at hmul ⊢; omega
  have hout_l : (listBitEnc fxComplexEnc (bluesteinDFTFn p)).length ≤ 14 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) (bluesteinDFTFn p) hout_el
    have hlen : (bluesteinDFTFn p).length = J := by
      dsimp only [bluesteinDFTFn, p]; rw [List.length_map, List.length_range]; exact hscaled_len
    rw [hlen] at h1
    have hle : 2 * (12 * W + 18) + 2 ≤ 14 * (2 * W + 2) := by omega
    calc (listBitEnc fxComplexEnc (bluesteinDFTFn p)).length ≤ J * (2 * (12 * W + 18) + 2) := h1
      _ ≤ J * (14 * (2 * W + 2)) := Nat.mul_le_mul_left J hle
      _ = 14 * LJ := by dsimp only [LJ]; ring
  -- Step 1: `bdU M` and `bdURev M`
  have hJ_eq : a.length = J := rfl
  have hU_t : (bdU M).timeOf p ≤
      J * (5000000 * T2W + 61000000000 * W + 122000000000) + 900000 * W + 1900000 := by
    dsimp only [bdU]
    have hWA : (TM2Spec.pair bdW bdA).timeOf p ≤ 400 * LJ + 2200 * W + 2800 := by
      apply pair_time_bound; dsimp only [p]; omega
    have hpe_wa : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, a)).length ≤ LJ + 2 * W + 2 := by
      rw [pairBitEnc_len fxComplexEnc _]; omega
    have hBWA : (TM2Spec.pair bdB (TM2Spec.pair bdW bdA)).timeOf p ≤ 900 * LJ + 4800 * W + 6000 := by
      apply pair_time_bound; dsimp only [p] at hWA ⊢; omega
    have hpe_bwa : (chirpInEnc (B, (ω, a))).length ≤ LJ + 4 * W + 4 := by
      rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
    have hcs := tmChirpScale_timeOf_le M B ω a W hB hω ha (fun j hj => hch j (by omega))
    have hLJ_J : 2000 * LJ ≤ J * (5000 * W + 5000) := by
      have hle : 2000 * (2 * W + 2) ≤ 5000 * W + 5000 := by omega
      calc 2000 * LJ = J * (2000 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (5000 * W + 5000) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (2500000 * T2W + 30000000000 * W + 60000000000)) + J * (5000 * W + 5000) ≤
        J * (5000000 * T2W + 61000000000 * W + 122000000000) := by
      have hle : 2 * (2500000 * T2W + 30000000000 * W + 60000000000) + (5000 * W + 5000) ≤
          5000000 * T2W + 61000000000 * W + 122000000000 := by omega
      calc 2 * (J * (2500000 * T2W + 30000000000 * W + 60000000000)) + J * (5000 * W + 5000)
          = J * (2 * (2500000 * T2W + 30000000000 * W + 60000000000) + (5000 * W + 5000)) := by ring
        _ ≤ J * (5000000 * T2W + 61000000000 * W + 122000000000) := Nat.mul_le_mul_left J hle
    apply comp_time_bound; dsimp only [p]
    linarith only [hBWA, hcs, hpe_bwa, hin, hu_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2]
  have hURev_t : (bdURev M).timeOf p ≤
      J * (10000000 * T2W + 123000000000 * W + 246000000000) + 1900000 * W + 3900000 := by
    dsimp only [bdURev]
    have hrev := tmListRev_timeOf_le fxComplexEnc u
    have hLJ_J : 300 * LJ ≤ J * (1000 * W + 1000) := by
      have hle : 300 * (2 * W + 2) ≤ 1000 * W + 1000 := by omega
      calc 300 * LJ = J * (300 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (1000 * W + 1000) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (5000000 * T2W + 61000000000 * W + 122000000000)) + J * (1000 * W + 1000) ≤
        J * (10000000 * T2W + 123000000000 * W + 246000000000) := by
      have hle : 2 * (5000000 * T2W + 61000000000 * W + 122000000000) + (1000 * W + 1000) ≤
          10000000 * T2W + 123000000000 * W + 246000000000 := by omega
      calc 2 * (J * (5000000 * T2W + 61000000000 * W + 122000000000)) + J * (1000 * W + 1000)
          = J * (2 * (5000000 * T2W + 61000000000 * W + 122000000000) + (1000 * W + 1000)) := by ring
        _ ≤ J * (10000000 * T2W + 123000000000 * W + 246000000000) := Nat.mul_le_mul_left J hle
    apply comp_time_bound; dsimp only [p]
    linarith only [hU_t, hrev, hin, hu_l, huRev_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2]
  -- Step 2: `bdV M`
  have hV_t : (bdV M).timeOf p ≤
      J * (10000000 * T2W + 123000000000 * W + 246000000000) + 900000 * W + 1900000 := by
    dsimp only [bdV]
    have haa_l : (listBitEnc fxComplexEnc (a ++ a)).length ≤ 2 * LJ := by
      rw [listBitEnc_append, List.length_append]; omega
    have hDup : (TM2Spec.comp bdA (tmListDup fxComplexEnc)).timeOf p ≤ 220 * LJ + 1000 * W + 1300 := by
      apply comp_time_bound; dsimp only [p]; have hd := tmListDup_timeOf_le fxComplexEnc a; omega
    have hWAA : (TM2Spec.pair bdW (TM2Spec.comp bdA (tmListDup fxComplexEnc))).timeOf p ≤
        650 * LJ + 3000 * W + 3900 := by
      apply pair_time_bound; dsimp only [p] at hDup ⊢; omega
    have hpe_waa : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, a ++ a)).length ≤ 2 * LJ + 2 * W + 2 := by
      rw [pairBitEnc_len fxComplexEnc _]; omega
    have hBWAA : (TM2Spec.pair bdB (TM2Spec.pair bdW (TM2Spec.comp bdA (tmListDup fxComplexEnc)))).timeOf p ≤
        1400 * LJ + 6400 * W + 8300 := by
      apply pair_time_bound; dsimp only [p] at hWAA ⊢; omega
    have hpe_bwaa : (chirpInEnc (B, (ω, a ++ a))).length ≤ 2 * LJ + 4 * W + 4 := by
      rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
    have haa_el : ∀ x ∈ a ++ a, (fxComplexEnc x).length ≤ W := fun x hx => by
      rcases List.mem_append.mp hx with h | h <;> exact ha x h
    have hcg := (tmChirpGen_bounds M B ω (a ++ a) W hB hω haa_el (fun j hj => hch j (by simp at hj; omega))).1
    have h2a : (a ++ a).length = 2 * J := by simp [J]; omega
    rw [h2a] at hcg
    have hLJ_J : 3000 * LJ ≤ J * (8000 * W + 8000) := by
      have hle : 3000 * (2 * W + 2) ≤ 8000 * W + 8000 := by omega
      calc 3000 * LJ = J * (3000 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (8000 * W + 8000) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (2 * J * (2500000 * T2W + 30000000000 * W + 60000000000)) + J * (8000 * W + 8000) ≤
        J * (10000000 * T2W + 123000000000 * W + 246000000000) := by
      have hle : 4 * (2500000 * T2W + 30000000000 * W + 60000000000) + (8000 * W + 8000) ≤
          10000000 * T2W + 123000000000 * W + 246000000000 := by omega
      calc 2 * (2 * J * (2500000 * T2W + 30000000000 * W + 60000000000)) + J * (8000 * W + 8000)
          = J * (4 * (2500000 * T2W + 30000000000 * W + 60000000000) + (8000 * W + 8000)) := by ring
        _ ≤ J * (10000000 * T2W + 123000000000 * W + 246000000000) := Nat.mul_le_mul_left J hle
    apply comp_time_bound; dsimp only [p]
    linarith only [hBWAA, hcg, hpe_bwaa, hin, hv_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2]
  -- Step 3: `bdProd M`
  have hProd_t : (bdProd M).timeOf p ≤
      8388608 * Tpm + J * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13) + 10 ^ 12 * W + 10 ^ 12 := by
    dsimp only [bdProd]
    have hUV : (TM2Spec.pair (bdURev M) (bdV M)).timeOf p ≤
        J * (40000000 * T2W + 500000000000 * W + 1000000000000) + 6000000 * W + 12000000 := by
      have hLJ_J : 100 * LJ ≤ J * (300 * W + 300) := by
        have hle : 100 * (2 * W + 2) ≤ 300 * W + 300 := by omega
        calc 100 * LJ = J * (100 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (300 * W + 300) := Nat.mul_le_mul_left J hle
      have hcomb : 4 * (J * (10000000 * T2W + 123000000000 * W + 246000000000)) + J * (300 * W + 300) ≤
          J * (40000000 * T2W + 500000000000 * W + 1000000000000) := by
        have hle : 4 * (10000000 * T2W + 123000000000 * W + 246000000000) + (300 * W + 300) ≤
            40000000 * T2W + 500000000000 * W + 1000000000000 := by omega
        calc 4 * (J * (10000000 * T2W + 123000000000 * W + 246000000000)) + J * (300 * W + 300)
            = J * (4 * (10000000 * T2W + 123000000000 * W + 246000000000) + (300 * W + 300)) := by ring
          _ ≤ J * (40000000 * T2W + 500000000000 * W + 1000000000000) := Nat.mul_le_mul_left J hle
      apply pair_time_bound; dsimp only [p]
      linarith only [hURev_t, hV_t, hin, huRev_l, hv_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2]
    have hpe_uv : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (u.reverse, v)).length ≤ 30 * LJ + 2 := by
      rw [pairBitEnc_len]; omega
    have hB3UV : (TM2Spec.pair bdB3 (TM2Spec.pair (bdURev M) (bdV M))).timeOf p ≤
        J * (80000000 * T2W + 1010000000000 * W + 2020000000000) + 13000000 * W + 25000000 := by
      have hLJ_J : 200 * LJ ≤ J * (600 * W + 600) := by
        have hle : 200 * (2 * W + 2) ≤ 600 * W + 600 := by omega
        calc 200 * LJ = J * (200 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (600 * W + 600) := Nat.mul_le_mul_left J hle
      have hcomb : 2 * (J * (40000000 * T2W + 500000000000 * W + 1000000000000)) + J * (600 * W + 600) ≤
          J * (80000000 * T2W + 1010000000000 * W + 2020000000000) := by
        have hle : 2 * (40000000 * T2W + 500000000000 * W + 1000000000000) + (600 * W + 600) ≤
            80000000 * T2W + 1010000000000 * W + 2020000000000 := by omega
        calc 2 * (J * (40000000 * T2W + 500000000000 * W + 1000000000000)) + J * (600 * W + 600)
            = J * (2 * (40000000 * T2W + 500000000000 * W + 1000000000000) + (600 * W + 600)) := by ring
          _ ≤ J * (80000000 * T2W + 1010000000000 * W + 2020000000000) := Nat.mul_le_mul_left J hle
      apply pair_time_bound; dsimp only [p]
      linarith only [hB3_t, hUV, hin, hB3, hpe_uv, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2]
    have hpe_all : (polyMulFxInEnc (B3, (u.reverse, v))).length ≤ 30 * LJ + 2 * W + 4 := by
      rw [polyMulFxInEnc, pairBitEnc_len natEnc _]; omega
    have hpm := tmPolyMulFx_timeOf_le M (B3, (u.reverse, v))
    have hsum_len : u.reverse.length + v.length = 3 * J := by rw [List.length_reverse, hu_len, hv_len]; omega
    dsimp only at hpm; rw [hsum_len] at hpm
    have hSpm : 3 * J * B3 + 3 * J + B3 + (natEnc B3).length +
        (listBitEnc fxComplexEnc u.reverse).length + (listBitEnc fxComplexEnc v).length + 1 ≤ 21 * LJ + W := by
      omega
    have hpm' : (tmPolyMulFx M).timeOf (B3, (u.reverse, v)) ≤
        4194304 * Tpm + 8400000000000 * LJ + 400000000000 * W + 400000000000 := by
      linarith only [hpm, hSpm, h0_W, h0_LJ, h0_Tp]
    have hLJ_J : 16800000000200 * LJ ≤ J * (35000000000000 * W + 35000000000000) := by
      have hle : 16800000000200 * (2 * W + 2) ≤ 35000000000000 * W + 35000000000000 := by omega
      calc 16800000000200 * LJ = J * (16800000000200 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (35000000000000 * W + 35000000000000) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (80000000 * T2W + 1010000000000 * W + 2020000000000)) +
        J * (35000000000000 * W + 35000000000000) ≤
        J * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13) := by
      have hle : 2 * (80000000 * T2W + 1010000000000 * W + 2020000000000) +
          (35000000000000 * W + 35000000000000) ≤ 200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13 := by omega
      calc 2 * (J * (80000000 * T2W + 1010000000000 * W + 2020000000000)) +
            J * (35000000000000 * W + 35000000000000)
          = J * (2 * (80000000 * T2W + 1010000000000 * W + 2020000000000) +
              (35000000000000 * W + 35000000000000)) := by ring
        _ ≤ J * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13) := Nat.mul_le_mul_left J hle
    apply comp_time_bound; dsimp only [p]
    linarith only [hB3UV, hpm', hpe_all, hin, hprod_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
  -- Step 4: `bdLen`, `bdStart`, `bdConv M`, `bdScaled M`
  have hJ_el : (natEnc J).length ≤ LJ := le_trans (natEnc_length_le_self J) hJ_LJ
  have hJ1_el : (natEnc (J - 1)).length ≤ LJ := le_trans (natEnc_length_le_self (J - 1)) (by omega)
  have hLen_t : bdLen.timeOf p ≤ 300 * LJ + 1000 * W + 1400 := by
    dsimp only [bdLen]; apply comp_time_bound; dsimp only [p]; rw [hJ_eq]; have hl := tmListLen_timeOf_le fxComplexEnc a; omega
  have hStart_t : bdStart.timeOf p ≤ 1400 * LJ + 4500 * W + 6500 := by
    dsimp only [bdStart]
    have h1len : (natEnc 1).length = 1 := by simp [natEnc_length]
    have hP : (TM2Spec.pair bdLen (TM2Spec.const bluesteinDFTInEnc natEnc 1)).timeOf p ≤ 650 * LJ + 2100 * W + 3000 := by
      apply pair_time_bound; dsimp only [p] at hLen_t ⊢; rw [tm2Spec_const_timeOf, h1len, hJ_eq]; omega
    have hpe : (nat2Enc (J, 1)).length = 2 * (natEnc J).length + 3 := by rw [nat2Enc, pairBitEnc_len natEnc natEnc, h1len]
    have hs := tmNatSub_timeOf_le (J, 1); dsimp only at hs; rw [h1len] at hs
    apply comp_time_bound; dsimp only [p] at hP ⊢; rw [hJ_eq, hpe]; omega
  have hConv_t : (bdConv M).timeOf p ≤
      67108864 * Tpm + J * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13) + 9 * 10 ^ 12 * W + 9 * 10 ^ 12 := by
    dsimp only [bdConv]
    have hLP : (TM2Spec.pair bdLen (bdProd M)).timeOf p ≤
        16777216 * Tpm + J * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12) + 21 * 10 ^ 11 * W + 21 * 10 ^ 11 := by
      have hLJ_J : 1000 * LJ ≤ J * (3000 * W + 3000) := by
        have hle : 1000 * (2 * W + 2) ≤ 3000 * W + 3000 := by omega
        calc 1000 * LJ = J * (1000 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (3000 * W + 3000) := Nat.mul_le_mul_left J hle
      have hcomb : 2 * (J * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13)) + J * (3000 * W + 3000) ≤
          J * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12) := by
        have hle : 2 * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13) + (3000 * W + 3000) ≤
            400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12 := by omega
        calc 2 * (J * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13)) + J * (3000 * W + 3000)
            = J * (2 * (200000000 * T2W + 4 * 10 ^ 13 * W + 4 * 10 ^ 13) + (3000 * W + 3000)) := by ring
          _ ≤ J * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12) := Nat.mul_le_mul_left J hle
      apply pair_time_bound; dsimp only [p]; rw [hJ_eq]
      linarith only [hLen_t, hProd_t, hin, hJ_el, hprod_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
    have hpe_lp : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (J, prod)).length ≤ 5 * LJ + 2 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hSLP : (TM2Spec.pair bdStart (TM2Spec.pair bdLen (bdProd M))).timeOf p ≤
        33554432 * Tpm + J * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12) + 43 * 10 ^ 11 * W + 43 * 10 ^ 11 := by
      have hLJ_J : 3000 * LJ ≤ J * (9000 * W + 9000) := by
        have hle : 3000 * (2 * W + 2) ≤ 9000 * W + 9000 := by omega
        calc 3000 * LJ = J * (3000 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (9000 * W + 9000) := Nat.mul_le_mul_left J hle
      have hcomb : 2 * (J * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12)) + J * (9000 * W + 9000) ≤
          J * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12) := by
        have hle : 2 * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12) + (9000 * W + 9000) ≤
            800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12 := by omega
        calc 2 * (J * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12)) + J * (9000 * W + 9000)
            = J * (2 * (400000000 * T2W + 81 * 10 ^ 12 * W + 81 * 10 ^ 12) + (9000 * W + 9000)) := by ring
          _ ≤ J * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12) := Nat.mul_le_mul_left J hle
      apply pair_time_bound; dsimp only [p]; rw [hJ_eq]
      linarith only [hStart_t, hLP, hin, hJ1_el, hpe_lp, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
    have hpe_slp : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) (J - 1, (J, prod))).length ≤ 7 * LJ + 4 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hsl := tmListSlice_timeOf_le fxComplexEnc (J - 1, (J, prod)); dsimp only at hsl
    have hLJ_J : 1000 * LJ ≤ J * (3000 * W + 3000) := by
      have hle : 1000 * (2 * W + 2) ≤ 3000 * W + 3000 := by omega
      calc 1000 * LJ = J * (1000 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (3000 * W + 3000) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12)) + J * (3000 * W + 3000) ≤
        J * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13) := by
      have hle : 2 * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12) + (3000 * W + 3000) ≤
          1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13 := by omega
      calc 2 * (J * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12)) + J * (3000 * W + 3000)
          = J * (2 * (800000000 * T2W + 163 * 10 ^ 12 * W + 163 * 10 ^ 12) + (3000 * W + 3000)) := by ring
        _ ≤ J * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13) := Nat.mul_le_mul_left J hle
    apply comp_time_bound; dsimp only [p]; rw [hJ_eq]
    have hJ1_LJ : J - 1 ≤ LJ := by omega
    linarith only [hSLP, hsl, hpe_slp, hin, hconv_l, hJ1_LJ, hJ_LJ, hJ1_el, hJ_el, hprod_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
  have hScaled_t : (bdScaled M).timeOf p ≤
      268435456 * Tpm + J * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14) + 39 * 10 ^ 12 * W + 39 * 10 ^ 12 := by
    dsimp only [bdScaled]
    have hBC : (TM2Spec.pair bdB (bdConv M)).timeOf p ≤
        134217728 * Tpm + J * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13) + 19 * 10 ^ 12 * W + 19 * 10 ^ 12 := by
      have hLJ_J : 100 * LJ ≤ J * (300 * W + 300) := by
        have hle : 100 * (2 * W + 2) ≤ 300 * W + 300 := by omega
        calc 100 * LJ = J * (100 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (300 * W + 300) := Nat.mul_le_mul_left J hle
      have hcomb : 2 * (J * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13)) + J * (300 * W + 300) ≤
          J * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13) := by
        have hle : 2 * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13) + (300 * W + 300) ≤
            3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13 := by omega
        calc 2 * (J * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13)) + J * (300 * W + 300)
            = J * (2 * (1600000000 * T2W + 33 * 10 ^ 13 * W + 33 * 10 ^ 13) + (300 * W + 300)) := by ring
          _ ≤ J * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13) := Nat.mul_le_mul_left J hle
      apply pair_time_bound; dsimp only [p]; rw [hJ_eq]
      linarith only [hB_t, hConv_t, hin, hB, hconv_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
    have hpe_bc : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (B, conv)).length ≤ LJ + 2 * W + 2 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hsh := tmListShiftRFx_timeOf_le (B, conv); dsimp only at hsh; rw [hconv_len] at hsh
    have hsh' : tmListShiftRFx.timeOf (B, conv) ≤ 140000 * (3 * LJ + W + 1) := by
      have h1 : J * (B + (natEnc B).length + 3) ≤ 2 * LJ := by
        have hle : B + (natEnc B).length + 3 ≤ 2 * (2 * W + 2) := by omega
        calc J * (B + (natEnc B).length + 3) ≤ J * (2 * (2 * W + 2)) := Nat.mul_le_mul_left J hle
          _ = 2 * LJ := by dsimp only [LJ]; ring
      omega
    have hLJ_J : 1000000 * LJ ≤ J * (3000000 * W + 3000000) := by
      have hle : 1000000 * (2 * W + 2) ≤ 3000000 * W + 3000000 := by omega
      calc 1000000 * LJ = J * (1000000 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (3000000 * W + 3000000) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13)) + J * (3000000 * W + 3000000) ≤
        J * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14) := by
      have hle : 2 * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13) + (3000000 * W + 3000000) ≤
          6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14 := by omega
      calc 2 * (J * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13)) + J * (3000000 * W + 3000000)
          = J * (2 * (3200000000 * T2W + 67 * 10 ^ 13 * W + 67 * 10 ^ 13) + (3000000 * W + 3000000)) := by ring
        _ ≤ J * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14) := Nat.mul_le_mul_left J hle
    apply comp_time_bound; dsimp only [p]; rw [hJ_eq]
    linarith only [hBC, hsh', hpe_bc, hin, hscaled_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
  -- Step 5: final `tmChirpScale M` on `(B, (ω, scaled))`
  dsimp only [tmBluesteinDFT, tmSpecCongr]
  have hWS : (TM2Spec.pair bdW (bdScaled M)).timeOf p ≤
      536870912 * Tpm + J * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14) + 79 * 10 ^ 12 * W + 79 * 10 ^ 12 := by
    have hLJ_J : 200 * LJ ≤ J * (600 * W + 600) := by
      have hle : 200 * (2 * W + 2) ≤ 600 * W + 600 := by omega
      calc 200 * LJ = J * (200 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (600 * W + 600) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14)) + J * (600 * W + 600) ≤
        J * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14) := by
      have hle : 2 * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14) + (600 * W + 600) ≤
          13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14 := by omega
      calc 2 * (J * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14)) + J * (600 * W + 600)
          = J * (2 * (6400000000 * T2W + 14 * 10 ^ 14 * W + 14 * 10 ^ 14) + (600 * W + 600)) := by ring
        _ ≤ J * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14) := Nat.mul_le_mul_left J hle
    apply pair_time_bound; dsimp only [p]; rw [hJ_eq]
    linarith only [hW_t, hScaled_t, hin, hω, hscaled_l, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
  have hpe_ws : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, scaled)).length ≤ LJ + 2 * W + 2 := by
    rw [pairBitEnc_len fxComplexEnc _]; omega
  have hBWS : (TM2Spec.pair bdB (TM2Spec.pair bdW (bdScaled M))).timeOf p ≤
      1073741824 * Tpm + J * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14) + 159 * 10 ^ 12 * W + 159 * 10 ^ 12 := by
    have hLJ_J : 100 * LJ ≤ J * (300 * W + 300) := by
      have hle : 100 * (2 * W + 2) ≤ 300 * W + 300 := by omega
      calc 100 * LJ = J * (100 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (300 * W + 300) := Nat.mul_le_mul_left J hle
    have hcomb : 2 * (J * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14)) + J * (300 * W + 300) ≤
        J * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14) := by
      have hle : 2 * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14) + (300 * W + 300) ≤
          26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14 := by omega
      calc 2 * (J * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14)) + J * (300 * W + 300)
          = J * (2 * (13 * 10 ^ 9 * T2W + 29 * 10 ^ 14 * W + 29 * 10 ^ 14) + (300 * W + 300)) := by ring
        _ ≤ J * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14) := Nat.mul_le_mul_left J hle
    apply pair_time_bound; dsimp only [p]; rw [hJ_eq]
    linarith only [hB_t, hWS, hin, hB, hpe_ws, hLJ_J, hcomb, h0_W, h0_LJ, h0_T2, h0_Tp]
  have hpe_bws : (chirpInEnc (B, (ω, scaled))).length ≤ LJ + 4 * W + 4 := by
    rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
  have hcs2 := tmChirpScale_timeOf_le M B ω scaled W hB hω hscaled_el (fun j hj => hch j (by omega))
  rw [hscaled_len] at hcs2
  have hLJ_J : 100 * LJ ≤ J * (300 * W + 300) := by
    have hle : 100 * (2 * W + 2) ≤ 300 * W + 300 := by omega
    calc 100 * LJ = J * (100 * (2 * W + 2)) := by dsimp only [LJ]; ring
      _ ≤ J * (300 * W + 300) := Nat.mul_le_mul_left J hle
  have h2_31 : (2 : ℕ) ^ 31 = 2147483648 := by norm_num
  have hcomb : 2 * (J * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14)) +
      2 * (J * (2500000 * T2W + 30000000000 * W + 60000000000)) + J * (300 * W + 300) ≤
      J * (10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16) := by
    have hle : 2 * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14) +
        2 * (2500000 * T2W + 30000000000 * W + 60000000000) + (300 * W + 300) ≤
        10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16 := by omega
    calc 2 * (J * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14)) +
          2 * (J * (2500000 * T2W + 30000000000 * W + 60000000000)) + J * (300 * W + 300)
        = J * (2 * (26 * 10 ^ 9 * T2W + 59 * 10 ^ 14 * W + 59 * 10 ^ 14) +
            2 * (2500000 * T2W + 30000000000 * W + 60000000000) + (300 * W + 300)) := by ring
      _ ≤ J * (10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16) := Nat.mul_le_mul_left J hle
  apply comp_time_bound; dsimp only [p]; rw [hJ_eq]

  have hout_l' : (listBitEnc fxComplexEnc ((List.range scaled.length).map fun k =>
      fxMul B (scaled.getD k (0, 0)) (fxConj (chirpFixed B ω k)))).length ≤ 14 * LJ := hout_l
  linarith only [hBWS, hcs2, hpe_bws, hin, hout_l', hLJ_J, hcomb, h2_31, h0_W, h0_LJ, h0_T2, h0_Tp]

/-- **Space Bound for `tmBluesteinDFT M` (Paper Lemma 7):**
`O(M.time (3 * J * B3) * maxPushCount M.tm + M.time (2 * W) * maxPushCount M.tm + (J + 1) * (W + 1) + 1)`. -/
theorem tmBluesteinDFT_spaceOf_le (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B B3 : ℕ) (ω : FxComplex) (a : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hB3 : B3 + (natEnc B3).length + 1 ≤ W)
    (hB3W : 3 * B3 + 14 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (ha : ∀ x ∈ a, (fxComplexEnc x).length ≤ W)
    (hch : ∀ j < 2 * a.length, (fxComplexEnc (chirpState B ω j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B ω j).2).length ≤ W) :
    (tmBluesteinDFT M).spaceOf (B, (B3, (ω, a))) ≤
      160 * mulTimeBound M (3 * a.length * B3) * maxPushCount M.tm +
        72 * mulTimeBound M (2 * W) * maxPushCount M.tm +
        a.length * (10 ^ 9 * W + 10 ^ 9) + 10 ^ 8 * W + 10 ^ 8 := by
  let p := (B, (B3, (ω, a)))
  set J := a.length
  set LJ := J * (2 * W + 2)
  set S2W := mulTimeBound M (2 * W) * maxPushCount M.tm
  set Spm := mulTimeBound M (3 * J * B3) * maxPushCount M.tm
  have h0_W : 0 ≤ W := Nat.zero_le _; have h0_LJ : 0 ≤ LJ := Nat.zero_le _
  have h0_S2 : 0 ≤ S2W := Nat.zero_le _; have h0_Sp : 0 ≤ Spm := Nat.zero_le _
  have hW14 : 14 ≤ W := by omega
  have hJ_LJ : J ≤ LJ := by
    calc J = J * 1 := (Nat.mul_one J).symm
      _ ≤ J * (2 * W + 2) := Nat.mul_le_mul_left J (by omega)
  have hJB3_LJ : 3 * J * B3 ≤ 2 * LJ := by
    calc 3 * J * B3 = J * (3 * B3) := by ring
      _ ≤ J * (2 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
      _ = 2 * LJ := by dsimp only [LJ]; ring
  have ha_l : (listBitEnc fxComplexEnc a).length ≤ LJ := listBitEnc_length_le_of_uniform fxComplexEnc W a ha
  obtain ⟨hin, _, hB_s, _, hB3_s, _, hW_s, _, hA_s⟩ := bd_proj_bounds B B3 ω a W hB hB3 hω ha
  have hLJ_eq : a.length * (2 * W + 2) = LJ := rfl
  rw [hLJ_eq] at hin hB_s hB3_s hW_s hA_s
  set u := (List.range J).map fun j => fxMul B (a.getD j (0, 0)) (fxConj (chirpFixed B ω j))
  set v := (List.range (a ++ a).length).map fun r => chirpFixed B ω r
  set prod := polyMulFxFn (B3, (u.reverse, v))
  set conv := (prod.drop (J - 1)).take J
  set scaled := conv.map fun z => (intDivPow2 B z.1, intDivPow2 B z.2)
  have hu_len : u.length = J := by simp [u]
  have hv_len : v.length = 2 * J := by simp [v]; omega
  have hu_el : ∀ z ∈ u, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩
    have hj_lt : j < a.length := List.mem_range.mp hj
    have hget : a.getD j (0, 0) = a[j] := by simp [List.getD_eq_getElem?_getD, hj_lt]
    rw [hget]
    have hx := ha a[j] (List.getElem_mem hj_lt)
    have hc := (hch j (by omega)).2
    have hmul := fxComplexEnc_fxMul_length_le B a[j] (fxConj (chirpFixed B ω j))
    rw [fxComplexEnc_fxConj_length] at hmul; dsimp only [chirpFixed] at hmul ⊢; omega
  have hu_l : (listBitEnc fxComplexEnc u).length ≤ 14 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) u hu_el
    rw [hu_len] at h1
    calc (listBitEnc fxComplexEnc u).length ≤ J * (2 * (12 * W + 18) + 2) := h1
      _ ≤ J * (14 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
      _ = 14 * LJ := by dsimp only [LJ]; ring
  have huRev_l : (listBitEnc fxComplexEnc u.reverse).length ≤ 14 * LJ := by rw [listBitEnc_reverse_length]; exact hu_l
  have hv_el : ∀ z ∈ v, (fxComplexEnc z).length ≤ W := by
    intro z hz; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hr_lt : r < 2 * J := by have := List.mem_range.mp hr; simp at this; omega
    exact (hch r hr_lt).2
  have hv_l : (listBitEnc fxComplexEnc v).length ≤ 2 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W v hv_el
    rw [hv_len] at h1
    calc (listBitEnc fxComplexEnc v).length ≤ 2 * J * (2 * W + 2) := h1
      _ = 2 * LJ := by dsimp only [LJ]; ring
  have hprod_len : prod.length = 3 * J := by
    dsimp only [prod]; rw [polyMulFxFn_length, List.length_reverse, hu_len, hv_len]; omega
  have hprod_el : ∀ z ∈ prod, (fxComplexEnc z).length ≤ W := fun z hz =>
    le_trans (polyMulFxFn_elem_bitLen_le B3 u.reverse v z hz) hB3W
  have hprod_l : (listBitEnc fxComplexEnc prod).length ≤ 3 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W prod hprod_el
    rw [hprod_len] at h1
    calc (listBitEnc fxComplexEnc prod).length ≤ 3 * J * (2 * W + 2) := h1
      _ = 3 * LJ := by dsimp only [LJ]; ring
  have hconv_len : conv.length = J := by
    dsimp only [conv]; rw [List.length_take, List.length_drop, hprod_len]; omega
  have hconv_el : ∀ z ∈ conv, (fxComplexEnc z).length ≤ W := fun z hz =>
    hprod_el z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  have hconv_l : (listBitEnc fxComplexEnc conv).length ≤ LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W conv hconv_el
    rw [hconv_len] at h1; exact h1
  have hscaled_len : scaled.length = J := by simp [scaled, hconv_len]
  have hscaled_el : ∀ z ∈ scaled, (fxComplexEnc z).length ≤ W := by
    intro z hz; rcases List.mem_map.mp hz with ⟨c, hc, rfl⟩
    exact le_trans (fxComplexEnc_shiftR_length_le B c) (hconv_el c hc)
  have hscaled_l : (listBitEnc fxComplexEnc scaled).length ≤ LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc W scaled hscaled_el
    rw [hscaled_len] at h1; exact h1
  have hout_el : ∀ z ∈ bluesteinDFTFn p, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; dsimp only [bluesteinDFTFn, p] at hz
    rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
    have hk_lt : k < scaled.length := List.mem_range.mp hk
    have hget : scaled.getD k (0, 0) = scaled[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
    rw [hget]
    have hx := hscaled_el scaled[k] (List.getElem_mem hk_lt)
    have hc := (hch k (by omega)).2
    have hmul := fxComplexEnc_fxMul_length_le B scaled[k] (fxConj (chirpFixed B ω k))
    rw [fxComplexEnc_fxConj_length] at hmul; dsimp only [chirpFixed] at hmul ⊢; omega
  have hout_l : (listBitEnc fxComplexEnc (bluesteinDFTFn p)).length ≤ 14 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) (bluesteinDFTFn p) hout_el
    have hlen : (bluesteinDFTFn p).length = J := by
      dsimp only [bluesteinDFTFn, p]; rw [List.length_map, List.length_range]; exact hscaled_len
    rw [hlen] at h1
    calc (listBitEnc fxComplexEnc (bluesteinDFTFn p)).length ≤ J * (2 * (12 * W + 18) + 2) := h1
      _ ≤ J * (14 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
      _ = 14 * LJ := by dsimp only [LJ]; ring
  have hJ_eq : a.length = J := rfl
  have h24 : 24 * mulTimeBound M (2 * W) * maxPushCount M.tm = 24 * S2W := Nat.mul_assoc _ _ _
  have h160 : 160 * mulTimeBound M (3 * J * B3) * maxPushCount M.tm = 160 * Spm := Nat.mul_assoc _ _ _
  have hU_s : (bdU M).spaceOf p ≤ 24 * S2W + 280 * LJ + 402000 * W + 802000 := by
    dsimp only [bdU]
    have hWA : (TM2Spec.pair bdW bdA).spaceOf p ≤ 80 * LJ + 420 * W + 520 := by apply pair_space_bound; dsimp only [p]; omega
    have hpe_wa : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, a)).length ≤ LJ + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
    have hBWA : (TM2Spec.pair bdB (TM2Spec.pair bdW bdA)).spaceOf p ≤ 95 * LJ + 480 * W + 600 := by apply pair_space_bound; dsimp only [p] at hWA ⊢; omega
    have hpe_bwa : (chirpInEnc (B, (ω, a))).length ≤ LJ + 4 * W + 4 := by rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
    have hcs := tmChirpScale_spaceOf_le M B ω a W hB hω ha (fun j hj => hch j (by omega))
    rw [h24] at hcs
    have hJ_lin : J * (220 * W + 360) ≤ 140 * LJ := by
      calc J * (220 * W + 360) ≤ J * (140 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
        _ = 140 * LJ := by dsimp only [LJ]; ring
    apply comp_space_bound; dsimp only [p]
    linarith only [hBWA, hcs, hpe_bwa, hin, hu_l, hJ_lin, h0_W, h0_LJ, h0_S2]
  have hURev_s : (bdURev M).spaceOf p ≤ 24 * S2W + 380 * LJ + 403000 * W + 803000 := by
    dsimp only [bdURev]; have hr := tmListRev_spaceOf_le fxComplexEnc u
    apply comp_space_bound; dsimp only [p]; linarith only [hU_s, hr, hin, hu_l, huRev_l, h0_W, h0_LJ, h0_S2]
  have hV_s : (bdV M).spaceOf p ≤ 24 * S2W + 450 * LJ + 402000 * W + 802000 := by
    dsimp only [bdV]
    have haa_l : (listBitEnc fxComplexEnc (a ++ a)).length ≤ 2 * LJ := by rw [listBitEnc_append, List.length_append]; omega
    have hDup : (TM2Spec.comp bdA (tmListDup fxComplexEnc)).spaceOf p ≤ 50 * LJ + 200 * W + 260 := by
      apply comp_space_bound; dsimp only [p]; have hd := tmListDup_spaceOf_le fxComplexEnc a; omega
    have hWAA : (TM2Spec.pair bdW (TM2Spec.comp bdA (tmListDup fxComplexEnc))).spaceOf p ≤ 100 * LJ + 420 * W + 540 := by
      apply pair_space_bound; dsimp only [p] at hDup ⊢; omega
    have hpe_waa : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, a ++ a)).length ≤ 2 * LJ + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
    have hBWAA : (TM2Spec.pair bdB (TM2Spec.pair bdW (TM2Spec.comp bdA (tmListDup fxComplexEnc)))).spaceOf p ≤ 120 * LJ + 490 * W + 620 := by
      apply pair_space_bound; dsimp only [p] at hWAA ⊢; omega
    have hpe_bwaa : (chirpInEnc (B, (ω, a ++ a))).length ≤ 2 * LJ + 4 * W + 4 := by rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
    have haa_el : ∀ x ∈ a ++ a, (fxComplexEnc x).length ≤ W := fun x hx => by rcases List.mem_append.mp hx with h | h <;> exact ha x h
    have hcg := (tmChirpGen_bounds M B ω (a ++ a) W hB hω haa_el (fun j hj => hch j (by simp at hj; omega))).2
    have h2a : (a ++ a).length = 2 * J := by simp [J]; omega
    rw [h2a, h24] at hcg
    have hJ_lin : 2 * J * (220 * W + 360) ≤ 280 * LJ := by
      calc 2 * J * (220 * W + 360) = J * (440 * W + 720) := by ring
        _ ≤ J * (280 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
        _ = 280 * LJ := by dsimp only [LJ]; ring
    apply comp_space_bound; dsimp only [p]
    linarith only [hBWAA, hcg, hpe_bwaa, hin, hv_l, hJ_lin, h0_W, h0_LJ, h0_S2]
  have hProd_s : (bdProd M).spaceOf p ≤ 160 * Spm + 48 * S2W + 421000000 * LJ + 21000000 * W + 22000000 := by
    dsimp only [bdProd]
    have hUV : (TM2Spec.pair (bdURev M) (bdV M)).spaceOf p ≤ 48 * S2W + 950 * LJ + 810000 * W + 1610000 := by
      apply pair_space_bound; dsimp only [p]; linarith only [hURev_s, hV_s, hin, huRev_l, hv_l, h0_W, h0_LJ, h0_S2]
    have hpe_uv : (pairBitEnc (listBitEnc fxComplexEnc) (listBitEnc fxComplexEnc) (u.reverse, v)).length ≤ 30 * LJ + 2 := by rw [pairBitEnc_len]; omega
    have hB3UV : (TM2Spec.pair bdB3 (TM2Spec.pair (bdURev M) (bdV M))).spaceOf p ≤ 48 * S2W + 1050 * LJ + 815000 * W + 1615000 := by
      apply pair_space_bound; dsimp only [p]; linarith only [hB3_s, hUV, hin, hB3, hpe_uv, h0_W, h0_LJ, h0_S2]
    have hpe_all : (polyMulFxInEnc (B3, (u.reverse, v))).length ≤ 30 * LJ + 2 * W + 4 := by rw [polyMulFxInEnc, pairBitEnc_len natEnc _]; omega
    have hpm := tmPolyMulFx_spaceOf_le M (B3, (u.reverse, v))
    have hsum_len : u.reverse.length + v.length = 3 * J := by rw [List.length_reverse, hu_len, hv_len]; omega
    dsimp only at hpm; rw [hsum_len, h160] at hpm
    have hSpm : 3 * J * B3 + 3 * J + B3 + (natEnc B3).length +
        (listBitEnc fxComplexEnc u.reverse).length + (listBitEnc fxComplexEnc v).length + 1 ≤ 21 * LJ + W := by omega
    have hpm' : (tmPolyMulFx M).spaceOf (B3, (u.reverse, v)) ≤ 160 * Spm + 420000000 * LJ + 20000000 * W + 20000000 := by
      linarith only [hpm, hSpm, h0_W, h0_LJ, h0_Sp]
    apply comp_space_bound; dsimp only [p]
    linarith only [hB3UV, hpm', hpe_all, hin, hprod_l, h0_W, h0_LJ, h0_S2, h0_Sp]
  have hJ_el : (natEnc J).length ≤ LJ := le_trans (natEnc_length_le_self J) hJ_LJ
  have hJ1_el : (natEnc (J - 1)).length ≤ LJ := le_trans (natEnc_length_le_self (J - 1)) (by omega)
  have hLen_s : bdLen.spaceOf p ≤ 50 * LJ + 200 * W + 260 := by
    dsimp only [bdLen]; apply comp_space_bound; dsimp only [p]; rw [hJ_eq]; have hl := tmListLen_spaceOf_le fxComplexEnc a; omega
  have hStart_s : bdStart.spaceOf p ≤ 90 * LJ + 250 * W + 340 := by
    dsimp only [bdStart]
    have h1len : (natEnc 1).length = 1 := by simp [natEnc_length]
    have hP : (TM2Spec.pair bdLen (TM2Spec.const bluesteinDFTInEnc natEnc 1)).spaceOf p ≤ 70 * LJ + 230 * W + 300 := by
      apply pair_space_bound; dsimp only [p] at hLen_s ⊢; rw [tm2Spec_const_spaceOf, h1len, hJ_eq]; omega
    have hpe : (nat2Enc (J, 1)).length = 2 * (natEnc J).length + 3 := by rw [nat2Enc, pairBitEnc_len natEnc natEnc, h1len]
    have hs := tmNatSub_spaceOf_le (J, 1); dsimp only at hs; rw [h1len] at hs
    apply comp_space_bound; dsimp only [p] at hP ⊢; rw [hJ_eq, hpe]; omega
  have hConv_s : (bdConv M).spaceOf p ≤ 160 * Spm + 48 * S2W + 422000000 * LJ + 22000000 * W + 23000000 := by
    dsimp only [bdConv]
    have hLP : (TM2Spec.pair bdLen (bdProd M)).spaceOf p ≤ 160 * Spm + 48 * S2W + 421100000 * LJ + 21100000 * W + 22100000 := by
      apply pair_space_bound; dsimp only [p]; rw [hJ_eq]; linarith only [hLen_s, hProd_s, hin, hJ_el, hprod_l, h0_W, h0_LJ, h0_S2, h0_Sp]
    have hpe_lp : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (J, prod)).length ≤ 5 * LJ + 2 := by rw [pairBitEnc_len natEnc _]; omega
    have hSLP : (TM2Spec.pair bdStart (TM2Spec.pair bdLen (bdProd M))).spaceOf p ≤ 160 * Spm + 48 * S2W + 421200000 * LJ + 21200000 * W + 22200000 := by
      apply pair_space_bound; dsimp only [p]; rw [hJ_eq]; linarith only [hStart_s, hLP, hin, hJ1_el, hpe_lp, h0_W, h0_LJ, h0_S2, h0_Sp]
    have hpe_slp : (pairBitEnc natEnc (pairBitEnc natEnc (listBitEnc fxComplexEnc)) (J - 1, (J, prod))).length ≤ 7 * LJ + 4 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hsl := tmListSlice_spaceOf_le fxComplexEnc (J - 1, (J, prod)); dsimp only at hsl
    have hJ1_LJ : J - 1 ≤ LJ := by omega
    apply comp_space_bound; dsimp only [p]; rw [hJ_eq]
    linarith only [hSLP, hsl, hpe_slp, hin, hconv_l, hJ1_LJ, hJ_LJ, hJ1_el, hJ_el, hprod_l, h0_W, h0_LJ, h0_S2, h0_Sp]
  have hScaled_s : (bdScaled M).spaceOf p ≤ 160 * Spm + 48 * S2W + 423000000 * LJ + 23000000 * W + 24000000 := by
    dsimp only [bdScaled]
    have hBC : (TM2Spec.pair bdB (bdConv M)).spaceOf p ≤ 160 * Spm + 48 * S2W + 422100000 * LJ + 22100000 * W + 23100000 := by
      apply pair_space_bound; dsimp only [p]; rw [hJ_eq]; linarith only [hB_s, hConv_s, hin, hB, hconv_l, h0_W, h0_LJ, h0_S2, h0_Sp]
    have hpe_bc : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (B, conv)).length ≤ LJ + 2 * W + 2 := by rw [pairBitEnc_len natEnc _]; omega
    have hsh := tmListShiftRFx_spaceOf_le (B, conv); dsimp only at hsh
    apply comp_space_bound; dsimp only [p]; rw [hJ_eq]
    linarith only [hBC, hsh, hpe_bc, hin, hB, hconv_l, hscaled_l, h0_W, h0_LJ, h0_S2, h0_Sp]
  dsimp only [tmBluesteinDFT, tmSpecCongr]
  have hWS : (TM2Spec.pair bdW (bdScaled M)).spaceOf p ≤ 160 * Spm + 48 * S2W + 423100000 * LJ + 23100000 * W + 24100000 := by
    apply pair_space_bound; dsimp only [p]; rw [hJ_eq]; linarith only [hW_s, hScaled_s, hin, hω, hscaled_l, h0_W, h0_LJ, h0_S2, h0_Sp]
  have hpe_ws : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, scaled)).length ≤ LJ + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
  have hBWS : (TM2Spec.pair bdB (TM2Spec.pair bdW (bdScaled M))).spaceOf p ≤ 160 * Spm + 48 * S2W + 423200000 * LJ + 23200000 * W + 24200000 := by
    apply pair_space_bound; dsimp only [p]; rw [hJ_eq]; linarith only [hB_s, hWS, hin, hB, hpe_ws, h0_W, h0_LJ, h0_S2, h0_Sp]
  have hpe_bws : (chirpInEnc (B, (ω, scaled))).length ≤ LJ + 4 * W + 4 := by rw [chirpInEnc, pairBitEnc_len natEnc _]; omega
  have hcs2 := tmChirpScale_spaceOf_le M B ω scaled W hB hω hscaled_el (fun j hj => hch j (by omega))
  rw [hscaled_len, h24] at hcs2
  have hJ_lin : J * (220 * W + 360) ≤ 140 * LJ := by
    calc J * (220 * W + 360) ≤ J * (140 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
      _ = 140 * LJ := by dsimp only [LJ]; ring
  have hLJ_fin : 424000000 * LJ ≤ J * (10 ^ 9 * W + 10 ^ 9) := by
    calc 424000000 * LJ = J * (424000000 * (2 * W + 2)) := by dsimp only [LJ]; ring
      _ ≤ J * (10 ^ 9 * W + 10 ^ 9) := Nat.mul_le_mul_left J (by omega)
  apply comp_space_bound; dsimp only [p]; rw [hJ_eq]
  have h72 : 72 * mulTimeBound M (2 * W) * maxPushCount M.tm = 72 * S2W := Nat.mul_assoc _ _ _
  rw [h160, h72]
  have hout_l' : (listBitEnc fxComplexEnc ((List.range scaled.length).map fun k =>
      fxMul B (scaled.getD k (0, 0)) (fxConj (chirpFixed B ω k)))).length ≤ 14 * LJ := hout_l
  linarith only [hBWS, hcs2, hpe_bws, hin, hout_l', hJ_lin, hLJ_fin, h0_W, h0_LJ, h0_S2, h0_Sp]

/-- Pure functional specification computed by `tmBluesteinIDFT M` on `(B, (B3, (s, (ω, b))))`. -/
def bluesteinIDFTFn (p : ℕ × (ℕ × (ℕ × (FxComplex × List FxComplex)))) : List FxComplex :=
  (bluesteinDFTFn (p.1, (p.2.1, (fxConj p.2.2.2.1, p.2.2.2.2)))).map
    fun z => (intDivPow2 p.2.2.1 z.1, intDivPow2 p.2.2.1 z.2)

/-- **Exactness of `tmBluesteinIDFT M`:** under Kronecker non-overflow bounds on `B3`,
`bluesteinIDFTFn (B, (B3, (s, (ω, b))))` equals `bluesteinIDFTFixed B s ω b` identically! -/
theorem tmBluesteinIDFT_exact (B B3 s : ℕ) (ω : FxComplex) (b : List FxComplex)
    (hu : ∀ j < b.length,
      let z := fxMul B (b.getD j (0, 0)) (fxConj (chirpFixed B (fxConj ω) j))
      z.1.natAbs < 2 ^ (B3 / 2) ∧ z.2.natAbs < 2 ^ (B3 / 2))
    (hv : ∀ r < 2 * b.length,
      (chirpFixed B (fxConj ω) r).1.natAbs < 2 ^ (B3 / 2) ∧
      (chirpFixed B (fxConj ω) r).2.natAbs < 2 ^ (B3 / 2))
    (hB3 : b.length * (2 ^ (B3 / 2)) ^ 2 < 2 ^ B3) :
    bluesteinIDFTFn (B, (B3, (s, (ω, b)))) = bluesteinIDFTFixed B s ω b := by
  dsimp only [bluesteinIDFTFn, bluesteinIDFTFixed]
  rw [tmBluesteinDFT_exact B B3 (fxConj ω) b hu hv hB3]

abbrev bluesteinIDFTInEnc : ℕ × (ℕ × (ℕ × (FxComplex × List FxComplex))) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))

private noncomputable def idftB : TM2Spec bluesteinIDFTInEnc natEnc (fun p => p.1) :=
  TM2Spec.fst natEnc (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))
private noncomputable def idftT1 :
    TM2Spec bluesteinIDFTInEnc (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))) (fun p => p.2) :=
  TM2Spec.snd natEnc (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))
private noncomputable def idftB3 : TM2Spec bluesteinIDFTInEnc natEnc (fun p => p.2.1) :=
  TM2Spec.comp idftT1 (TM2Spec.fst natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))
private noncomputable def idftT2 :
    TM2Spec bluesteinIDFTInEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))) (fun p => p.2.2) :=
  TM2Spec.comp idftT1 (TM2Spec.snd natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))))
private noncomputable def idftS : TM2Spec bluesteinIDFTInEnc natEnc (fun p => p.2.2.1) :=
  TM2Spec.comp idftT2 (TM2Spec.fst natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
private noncomputable def idftT3 :
    TM2Spec bluesteinIDFTInEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (fun p => p.2.2.2) :=
  TM2Spec.comp idftT2 (TM2Spec.snd natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))
private noncomputable def idftW : TM2Spec bluesteinIDFTInEnc fxComplexEnc (fun p => p.2.2.2.1) :=
  TM2Spec.comp idftT3 (TM2Spec.fst fxComplexEnc (listBitEnc fxComplexEnc))
private noncomputable def idftWConj : TM2Spec bluesteinIDFTInEnc fxComplexEnc (fun p => fxConj p.2.2.2.1) :=
  TM2Spec.comp idftW tmFxConj
private noncomputable def idftList : TM2Spec bluesteinIDFTInEnc (listBitEnc fxComplexEnc) (fun p => p.2.2.2.2) :=
  TM2Spec.comp idftT3 (TM2Spec.snd fxComplexEnc (listBitEnc fxComplexEnc))

/-- **`tmBluesteinIDFT M`:** Fixed-point complex Bluestein IDFT on `(B, (B3, (s, (ω, b))))`:
conjugates `ω`, runs `tmBluesteinDFT M`, and shifts right by `s` (dividing by `2^s`). -/
noncomputable def tmBluesteinIDFT (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec bluesteinIDFTInEnc (listBitEnc fxComplexEnc) bluesteinIDFTFn :=
  let mDFT := TM2Spec.comp (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))) (tmBluesteinDFT M)
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair idftS mDFT) tmListShiftRFx) (fun _ => rfl)

private lemma idft_proj_bounds (B B3 s : ℕ) (ω : FxComplex) (b : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hB3 : B3 + (natEnc B3).length + 1 ≤ W)
    (hs : s + (natEnc s).length + 1 ≤ W) (hω : (fxComplexEnc ω).length ≤ W)
    (hb : ∀ x ∈ b, (fxComplexEnc x).length ≤ W) :
    let p := (B, (B3, (s, (ω, b))))
    let LJ := b.length * (2 * W + 2)
    (bluesteinIDFTInEnc p).length ≤ LJ + 8 * W + 8 ∧
    idftB.timeOf p ≤ 8 * LJ + 50 * W + 70 ∧ idftB.spaceOf p ≤ 4 * LJ + 30 * W + 40 ∧
    idftB3.timeOf p ≤ 40 * LJ + 220 * W + 280 ∧ idftB3.spaceOf p ≤ 16 * LJ + 100 * W + 130 ∧
    idftS.timeOf p ≤ 120 * LJ + 600 * W + 780 ∧ idftS.spaceOf p ≤ 35 * LJ + 200 * W + 260 ∧
    idftWConj.timeOf p ≤ 700 * LJ + 80000 * W + 160000 ∧ idftWConj.spaceOf p ≤ 80 * LJ + 1000 * W + 1400 ∧
    idftList.timeOf p ≤ 320 * LJ + 1600 * W + 2100 ∧ idftList.spaceOf p ≤ 65 * LJ + 360 * W + 460 := by
  dsimp only
  set LJ := b.length * (2 * W + 2)
  have hωc : (fxComplexEnc (fxConj ω)).length ≤ W := by rw [fxComplexEnc_fxConj_length]; exact hω
  have hb_l : (listBitEnc fxComplexEnc b).length ≤ LJ := listBitEnc_length_le_of_uniform fxComplexEnc W b hb
  have hpe_wb : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (ω, b)).length ≤ LJ + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
  have hpe_swb : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (s, (ω, b))).length ≤ LJ + 4 * W + 4 := by rw [pairBitEnc_len natEnc _]; omega
  have hpe_b3swb : (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc))) (B3, (s, (ω, b)))).length ≤ LJ + 6 * W + 6 := by rw [pairBitEnc_len natEnc _]; omega
  have hin : (bluesteinIDFTInEnc (B, (B3, (s, (ω, b))))).length ≤ LJ + 8 * W + 8 := by rw [bluesteinIDFTInEnc, pairBitEnc_len natEnc _]; omega
  have hin' : (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)))) (B, (B3, (s, (ω, b))))).length ≤ LJ + 8 * W + 8 := hin
  have hB_t : idftB.timeOf (B, (B3, (s, (ω, b)))) ≤ 8 * LJ + 50 * W + 70 := by dsimp only [idftB]; rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hB_s : idftB.spaceOf (B, (B3, (s, (ω, b)))) ≤ 4 * LJ + 30 * W + 40 := by dsimp only [idftB]; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hT1_t : idftT1.timeOf (B, (B3, (s, (ω, b)))) ≤ 8 * LJ + 50 * W + 70 := by dsimp only [idftT1]; rw [tm2Spec_snd_timeOf]; dsimp only; omega
  have hT1_s : idftT1.spaceOf (B, (B3, (s, (ω, b)))) ≤ 5 * LJ + 35 * W + 45 := by dsimp only [idftT1]; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
  have hB3_t : idftB3.timeOf (B, (B3, (s, (ω, b)))) ≤ 40 * LJ + 220 * W + 280 := by dsimp only [idftB3]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hB3_s : idftB3.spaceOf (B, (B3, (s, (ω, b)))) ≤ 16 * LJ + 100 * W + 130 := by dsimp only [idftB3]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hT2_t : idftT2.timeOf (B, (B3, (s, (ω, b)))) ≤ 40 * LJ + 220 * W + 280 := by dsimp only [idftT2]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; dsimp only; omega
  have hT2_s : idftT2.spaceOf (B, (B3, (s, (ω, b)))) ≤ 16 * LJ + 100 * W + 130 := by dsimp only [idftT2]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
  have hS_t : idftS.timeOf (B, (B3, (s, (ω, b)))) ≤ 120 * LJ + 600 * W + 780 := by dsimp only [idftS]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hS_s : idftS.spaceOf (B, (B3, (s, (ω, b)))) ≤ 35 * LJ + 200 * W + 260 := by dsimp only [idftS]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hT3_t : idftT3.timeOf (B, (B3, (s, (ω, b)))) ≤ 120 * LJ + 600 * W + 780 := by dsimp only [idftT3]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; dsimp only; omega
  have hT3_s : idftT3.spaceOf (B, (B3, (s, (ω, b)))) ≤ 35 * LJ + 200 * W + 260 := by dsimp only [idftT3]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
  have hW_t : idftW.timeOf (B, (B3, (s, (ω, b)))) ≤ 320 * LJ + 1600 * W + 2100 := by dsimp only [idftW]; apply comp_time_bound; dsimp only; rw [tm2Spec_fst_timeOf]; dsimp only; omega
  have hW_s : idftW.spaceOf (B, (B3, (s, (ω, b)))) ≤ 65 * LJ + 360 * W + 460 := by dsimp only [idftW]; apply comp_space_bound; dsimp only; rw [tm2Spec_fst_spaceOf]; dsimp only; omega
  have hWC_t : idftWConj.timeOf (B, (B3, (s, (ω, b)))) ≤ 700 * LJ + 80000 * W + 160000 := by
    dsimp only [idftWConj]; apply comp_time_bound; dsimp only; have hc := tmFxConj_timeOf_le ω; omega
  have hWC_s : idftWConj.spaceOf (B, (B3, (s, (ω, b)))) ≤ 80 * LJ + 1000 * W + 1400 := by
    dsimp only [idftWConj]; apply comp_space_bound; dsimp only; have hc := tmFxConj_spaceOf_le ω; omega
  have hL_t : idftList.timeOf (B, (B3, (s, (ω, b)))) ≤ 320 * LJ + 1600 * W + 2100 := by dsimp only [idftList]; apply comp_time_bound; dsimp only; rw [tm2Spec_snd_timeOf]; dsimp only; omega
  have hL_s : idftList.spaceOf (B, (B3, (s, (ω, b)))) ≤ 65 * LJ + 360 * W + 460 := by dsimp only [idftList]; apply comp_space_bound; dsimp only; rw [tm2Spec_snd_spaceOf]; dsimp only; omega
  exact ⟨hin, hB_t, hB_s, hB3_t, hB3_s, hS_t, hS_s, hWC_t, hWC_s, hL_t, hL_s⟩

/-- **Time & Space Bounds for `tmBluesteinIDFT M` (Paper Lemma 7 / Eq. (4.3)):**
exact same asymptotic complexity as `tmBluesteinDFT M`! -/
theorem tmBluesteinIDFT_bounds (M : TM2ComputableInTime pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2))
    (B B3 s : ℕ) (ω : FxComplex) (b : List FxComplex) (W : ℕ)
    (hB : B + (natEnc B).length + 1 ≤ W) (hB3 : B3 + (natEnc B3).length + 1 ≤ W)
    (hs : s + (natEnc s).length + 1 ≤ W) (hB3W : 3 * B3 + 14 ≤ W)
    (hω : (fxComplexEnc ω).length ≤ W)
    (hb : ∀ x ∈ b, (fxComplexEnc x).length ≤ W)
    (hch : ∀ j < 2 * b.length,
      (fxComplexEnc (chirpState B (fxConj ω) j).1).length ≤ W ∧
      (fxComplexEnc (chirpState B (fxConj ω) j).2).length ≤ W) :
    (tmBluesteinIDFT M).timeOf (B, (B3, (s, (ω, b)))) ≤
      2 ^ 34 * mulTimeBound M (3 * b.length * B3) +
        b.length * (10 ^ 12 * mulTimeBound M (2 * W) + 2 * 10 ^ 17 * W + 2 * 10 ^ 17) +
        10 ^ 16 * W + 10 ^ 16 ∧
    (tmBluesteinIDFT M).spaceOf (B, (B3, (s, (ω, b)))) ≤
      160 * mulTimeBound M (3 * b.length * B3) * maxPushCount M.tm +
        72 * mulTimeBound M (2 * W) * maxPushCount M.tm +
        b.length * (2 * 10 ^ 9 * W + 2 * 10 ^ 9) + 2 * 10 ^ 8 * W + 2 * 10 ^ 8 := by
  let p := (B, (B3, (s, (ω, b))))
  set J := b.length
  set LJ := J * (2 * W + 2)
  set T2W := mulTimeBound M (2 * W); set Tpm := mulTimeBound M (3 * J * B3)
  set S2W := T2W * maxPushCount M.tm; set Spm := Tpm * maxPushCount M.tm
  have h0_W : 0 ≤ W := Nat.zero_le _; have h0_LJ : 0 ≤ LJ := Nat.zero_le _
  have h0_T2 : 0 ≤ T2W := Nat.zero_le _; have h0_Tp : 0 ≤ Tpm := Nat.zero_le _
  have h0_S2 : 0 ≤ S2W := Nat.zero_le _; have h0_Sp : 0 ≤ Spm := Nat.zero_le _
  have hW14 : 14 ≤ W := by omega
  have hωc : (fxComplexEnc (fxConj ω)).length ≤ W := by rw [fxComplexEnc_fxConj_length]; exact hω
  have hb_l : (listBitEnc fxComplexEnc b).length ≤ LJ := listBitEnc_length_le_of_uniform fxComplexEnc W b hb
  have hpe_wcb : (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc) (fxConj ω, b)).length ≤ LJ + 2 * W + 2 := by rw [pairBitEnc_len fxComplexEnc _]; omega
  have hpe_b3wcb : (pairBitEnc natEnc (pairBitEnc fxComplexEnc (listBitEnc fxComplexEnc)) (B3, (fxConj ω, b))).length ≤ LJ + 4 * W + 4 := by rw [pairBitEnc_len natEnc _]; omega
  have hpe_dftin : (bluesteinDFTInEnc (B, (B3, (fxConj ω, b)))).length ≤ LJ + 6 * W + 6 := by rw [bluesteinDFTInEnc, pairBitEnc_len natEnc _]; omega
  obtain ⟨hin, hB_t, hB_s, hB3_t, hB3_s, hS_t, hS_s, hWC_t, hWC_s, hL_t, hL_s⟩ := idft_proj_bounds B B3 s ω b W hB hB3 hs hω hb
  have hLJ_eq : b.length * (2 * W + 2) = LJ := rfl
  rw [hLJ_eq] at hin hB_t hB_s hB3_t hB3_s hS_t hS_s hWC_t hWC_s hL_t hL_s
  set dftOut := bluesteinDFTFn (B, (B3, (fxConj ω, b)))
  have hdftOut_len : dftOut.length = J := by
    dsimp only [dftOut, bluesteinDFTFn]
    have hpl : (polyMulFxFn (B3, (((List.range b.length).map fun j =>
        fxMul B (b.getD j (0, 0)) (fxConj (chirpFixed B (fxConj ω) j))).reverse,
        (List.range (b ++ b).length).map fun r => chirpFixed B (fxConj ω) r))).length = 3 * b.length := by
      rw [polyMulFxFn_length]; simp; omega
    simp only [List.length_map, List.length_range, List.length_take, List.length_drop, hpl]; dsimp only [J]; omega
  have hdftOut_el : ∀ z ∈ dftOut, (fxComplexEnc z).length ≤ 12 * W + 18 := by
    intro z hz; dsimp only [dftOut, bluesteinDFTFn] at hz
    rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
    set prod := polyMulFxFn (B3, (((List.range b.length).map fun j =>
      fxMul B (b.getD j (0, 0)) (fxConj (chirpFixed B (fxConj ω) j))).reverse,
      (List.range (b ++ b).length).map fun r => chirpFixed B (fxConj ω) r))
    set conv := (prod.drop (b.length - 1)).take b.length
    set scaled := conv.map fun z => (intDivPow2 B z.1, intDivPow2 B z.2)
    have hpl : prod.length = 3 * b.length := by dsimp only [prod]; rw [polyMulFxFn_length]; simp; omega
    have hcl : conv.length = b.length := by dsimp only [conv]; rw [List.length_take, List.length_drop, hpl]; omega
    have hsl : scaled.length = b.length := by simp [scaled, hcl]
    have hk_lt : k < scaled.length := List.mem_range.mp hk
    have hget : scaled.getD k (0, 0) = scaled[k] := by simp [List.getD_eq_getElem?_getD, hk_lt]
    rw [hget]
    have hsc : (fxComplexEnc scaled[k]).length ≤ W := by
      have hm := List.getElem_mem hk_lt
      rcases List.mem_map.mp hm with ⟨c, hc, hce⟩
      rw [← hce]
      have hcp := polyMulFxFn_elem_bitLen_le B3 _ _ c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
      exact le_trans (fxComplexEnc_shiftR_length_le B c) (le_trans hcp hB3W)
    have hc := (hch k (by omega)).2
    have hmul := fxComplexEnc_fxMul_length_le B scaled[k] (fxConj (chirpFixed B (fxConj ω) k))
    rw [fxComplexEnc_fxConj_length] at hmul; dsimp only [chirpFixed] at hmul ⊢; omega
  have hdftOut_l : (listBitEnc fxComplexEnc dftOut).length ≤ 14 * LJ := by
    have h1 := listBitEnc_length_le_of_uniform fxComplexEnc (12 * W + 18) dftOut hdftOut_el
    rw [hdftOut_len] at h1
    calc (listBitEnc fxComplexEnc dftOut).length ≤ J * (2 * (12 * W + 18) + 2) := h1
      _ ≤ J * (14 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
      _ = 14 * LJ := by dsimp only [LJ]; ring
  have hout_l : (listBitEnc fxComplexEnc (bluesteinIDFTFn p)).length ≤ 14 * LJ :=
    le_trans (listBitEnc_shiftRFx_length_le s dftOut) hdftOut_l
  have hDFT_t := tmBluesteinDFT_timeOf_le M B B3 (fxConj ω) b W hB hB3 hB3W hωc hb hch
  have hDFT_s := tmBluesteinDFT_spaceOf_le M B B3 (fxConj ω) b W hB hB3 hB3W hωc hb hch
  dsimp only [tmBluesteinIDFT, tmSpecCongr]
  constructor
  · have hP1 : (TM2Spec.pair idftWConj idftList).timeOf p ≤ 2200 * LJ + 165000 * W + 330000 := by apply pair_time_bound; dsimp only [p]; omega
    have hP2 : (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList)).timeOf p ≤ 4600 * LJ + 335000 * W + 670000 := by apply pair_time_bound; dsimp only [p] at hP1 ⊢; omega
    have hP3 : (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))).timeOf p ≤ 9400 * LJ + 675000 * W + 1350000 := by apply pair_time_bound; dsimp only [p] at hP2 ⊢; omega
    have hMD : (TM2Spec.comp (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))) (tmBluesteinDFT M)).timeOf p ≤
        2 ^ 32 * Tpm + J * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15) + 9 * 10 ^ 14 * W + 9 * 10 ^ 14 := by
      have hLJ_J : 20000 * LJ ≤ J * (60000 * W + 60000) := by
        calc 20000 * LJ = J * (20000 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (60000 * W + 60000) := Nat.mul_le_mul_left J (by omega)
      have hcomb : 2 * (J * (10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16)) + J * (60000 * W + 60000) ≤
          J * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15) := by
        have hle : 2 * (10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16) + (60000 * W + 60000) ≤
            25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15 := by omega
        calc 2 * (J * (10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16)) + J * (60000 * W + 60000)
            = J * (2 * (10 ^ 11 * T2W + 2 * 10 ^ 16 * W + 2 * 10 ^ 16) + (60000 * W + 60000)) := by ring
          _ ≤ J * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15) := Nat.mul_le_mul_left J hle
      have h2_32 : (2 : ℕ) ^ 32 = 2 * 2 ^ 31 := by norm_num
      apply comp_time_bound; dsimp only [p]
      linarith only [hP3, hDFT_t, hpe_dftin, hin, hdftOut_l, hLJ_J, hcomb, h2_32, h0_W, h0_LJ, h0_T2, h0_Tp]
    have hPS : (TM2Spec.pair idftS (TM2Spec.comp (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))) (tmBluesteinDFT M))).timeOf p ≤
        2 ^ 33 * Tpm + J * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15) + 19 * 10 ^ 14 * W + 19 * 10 ^ 14 := by
      have hLJ_J : 400 * LJ ≤ J * (1200 * W + 1200) := by
        calc 400 * LJ = J * (400 * (2 * W + 2)) := by dsimp only [LJ]; ring
          _ ≤ J * (1200 * W + 1200) := Nat.mul_le_mul_left J (by omega)
      have hcomb : 2 * (J * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15)) + J * (1200 * W + 1200) ≤
          J * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15) := by
        have hle : 2 * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15) + (1200 * W + 1200) ≤
            5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15 := by omega
        calc 2 * (J * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15)) + J * (1200 * W + 1200)
            = J * (2 * (25 * 10 ^ 10 * T2W + 45 * 10 ^ 15 * W + 45 * 10 ^ 15) + (1200 * W + 1200)) := by ring
          _ ≤ J * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15) := Nat.mul_le_mul_left J hle
      have h2_33 : (2 : ℕ) ^ 33 = 2 * 2 ^ 32 := by norm_num
      apply pair_time_bound; dsimp only [p]
      linarith only [hS_t, hMD, hin, hs, hdftOut_l, hLJ_J, hcomb, h2_33, h0_W, h0_LJ, h0_T2, h0_Tp]
    have hpe_sd : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (s, dftOut)).length ≤ 14 * LJ + 2 * W + 2 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hsh := tmListShiftRFx_timeOf_le (s, dftOut); dsimp only at hsh; rw [hdftOut_len] at hsh
    have hsh' : tmListShiftRFx.timeOf (s, dftOut) ≤ 140000 * (16 * LJ + W + 1) := by
      have h1 : J * (s + (natEnc s).length + 3) ≤ 2 * LJ := by
        calc J * (s + (natEnc s).length + 3) ≤ J * (2 * (2 * W + 2)) := Nat.mul_le_mul_left J (by omega)
          _ = 2 * LJ := by dsimp only [LJ]; ring
      omega
    have hLJ_J : 5000000 * LJ ≤ J * (15000000 * W + 15000000) := by
      calc 5000000 * LJ = J * (5000000 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (15000000 * W + 15000000) := Nat.mul_le_mul_left J (by omega)
    have hcomb : 2 * (J * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15)) + J * (15000000 * W + 15000000) ≤
        J * (10 ^ 12 * T2W + 2 * 10 ^ 17 * W + 2 * 10 ^ 17) := by
      have hle : 2 * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15) + (15000000 * W + 15000000) ≤
          10 ^ 12 * T2W + 2 * 10 ^ 17 * W + 2 * 10 ^ 17 := by omega
      calc 2 * (J * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15)) + J * (15000000 * W + 15000000)
          = J * (2 * (5 * 10 ^ 11 * T2W + 91 * 10 ^ 15 * W + 91 * 10 ^ 15) + (15000000 * W + 15000000)) := by ring
        _ ≤ J * (10 ^ 12 * T2W + 2 * 10 ^ 17 * W + 2 * 10 ^ 17) := Nat.mul_le_mul_left J hle
    have h2_34 : (2 : ℕ) ^ 34 = 2 * 2 ^ 33 := by norm_num
    apply comp_time_bound; dsimp only [p]

    have hout_l' : (listBitEnc fxComplexEnc (dftOut.map fun z => (intDivPow2 s z.1, intDivPow2 s z.2))).length ≤ 14 * LJ := hout_l
    linarith only [hPS, hsh', hpe_sd, hin, hout_l', hLJ_J, hcomb, h2_34, h0_W, h0_LJ, h0_T2, h0_Tp]
  · have hP1 : (TM2Spec.pair idftWConj idftList).spaceOf p ≤ 170 * LJ + 1500 * W + 2000 := by apply pair_space_bound; dsimp only [p]; omega
    have hP2 : (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList)).spaceOf p ≤ 210 * LJ + 1700 * W + 2300 := by apply pair_space_bound; dsimp only [p] at hP1 ⊢; omega
    have hP3 : (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))).spaceOf p ≤ 240 * LJ + 1850 * W + 2500 := by apply pair_space_bound; dsimp only [p] at hP2 ⊢; omega
    have h160 : 160 * mulTimeBound M (3 * J * B3) * maxPushCount M.tm = 160 * Spm := Nat.mul_assoc _ _ _
    have h72 : 72 * mulTimeBound M (2 * W) * maxPushCount M.tm = 72 * S2W := Nat.mul_assoc _ _ _
    rw [h160, h72] at hDFT_s
    have hMD : (TM2Spec.comp (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))) (tmBluesteinDFT M)).spaceOf p ≤
        160 * Spm + 72 * S2W + J * (10 ^ 9 * W + 10 ^ 9) + 400 * LJ + 101000000 * W + 101000000 := by
      apply comp_space_bound; dsimp only [p]
      linarith only [hP3, hDFT_s, hpe_dftin, hin, hdftOut_l, h0_W, h0_LJ, h0_S2, h0_Sp]
    have hPS : (TM2Spec.pair idftS (TM2Spec.comp (TM2Spec.pair idftB (TM2Spec.pair idftB3 (TM2Spec.pair idftWConj idftList))) (tmBluesteinDFT M))).spaceOf p ≤
        160 * Spm + 72 * S2W + J * (10 ^ 9 * W + 10 ^ 9) + 500 * LJ + 102000000 * W + 102000000 := by
      apply pair_space_bound; dsimp only [p]
      linarith only [hS_s, hMD, hin, hs, hdftOut_l, h0_W, h0_LJ, h0_S2, h0_Sp]
    have hpe_sd : (pairBitEnc natEnc (listBitEnc fxComplexEnc) (s, dftOut)).length ≤ 14 * LJ + 2 * W + 2 := by
      rw [pairBitEnc_len natEnc _]; omega
    have hsh := tmListShiftRFx_spaceOf_le (s, dftOut); dsimp only at hsh
    have hLJ_fin : 20000 * LJ ≤ J * (10 ^ 9 * W + 10 ^ 9) := by
      calc 20000 * LJ = J * (20000 * (2 * W + 2)) := by dsimp only [LJ]; ring
        _ ≤ J * (10 ^ 9 * W + 10 ^ 9) := Nat.mul_le_mul_left J (by omega)
    have hcomb : J * (10 ^ 9 * W + 10 ^ 9) + J * (10 ^ 9 * W + 10 ^ 9) = J * (2 * 10 ^ 9 * W + 2 * 10 ^ 9) := by ring
    apply comp_space_bound; dsimp only [p]
    rw [h160, h72]
    have hout_l' : (listBitEnc fxComplexEnc (dftOut.map fun z => (intDivPow2 s z.1, intDivPow2 s z.2))).length ≤ 14 * LJ := hout_l
    linarith only [hPS, hsh, hpe_sd, hin, hs, hdftOut_l, hout_l', hLJ_fin, hcomb, h0_W, h0_LJ, h0_S2, h0_Sp]

/-! ## Section 5: Exact Base-`2^{R_4}` Companion-Sum Carry Detector (`tmCarryDetect`, Lemma 8) -/

/-- Pure carry-stop increment on an LSB-first bit list (stops at the first `false` or end). -/
private def incBits : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incBits t

private def incSteps : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: t => 1 + incSteps t

private def incPrefix : List Bool → List Bool
  | [] => [true]
  | false :: _ => [true]
  | true :: t => false :: incPrefix t

private def incSuffix : List Bool → List Bool
  | [] => []
  | false :: t => t
  | true :: t => incSuffix t

private lemma incPrefix_append_incSuffix (ks : List Bool) :
    incPrefix ks ++ incSuffix ks = incBits ks := by
  induction ks with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incPrefix, incSuffix, incBits, ih]

private lemma incPrefix_length (ks : List Bool) :
    (incPrefix ks).length = incSteps ks + 1 := by
  induction ks with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incPrefix, incSteps, ih]; omega

private lemma bitsToNat_incBits (ks : List Bool) :
    bitsToNat (incBits ks) = bitsToNat ks + 1 := by
  induction ks with
  | nil => rfl
  | cons b t ih => cases b <;> simp [incBits, bitsToNat_cons, ih] <;> omega

private lemma incBits_length_le (ks : List Bool) :
    (incBits ks).length ≤ ks.length + 1 := by
  induction ks with
  | nil => simp [incBits]
  | cons b t ih => cases b <;> simp [incBits]; omega

private lemma incSteps_add_count (ks : List Bool) :
    incSteps ks + (incBits ks).count true = ks.count true + 1 := by
  induction ks with
  | nil => simp [incSteps, incBits]
  | cons b t ih => cases b <;> simp [incSteps, incBits]; omega

/-- Pure `k`-bit ripple addition of `bs.take k` into `ks` with carry `c`:
returns `(low_k_bits, ks.drop k, carry_out)`. -/
private def addDigitLoop : ℕ → List Bool → List Bool → Bool → List Bool × List Bool × Bool
  | 0, _, ks, c => ([], ks, c)
  | k + 1, bs, ks, c =>
    let b := bs.head?.getD false
    let s := ks.head?.getD false
    let sumBit := xor s (xor b c)
    let c' := (s && b) || (c && (s || b))
    let res := addDigitLoop k bs.tail ks.tail c'
    (sumBit :: res.1, res.2.1, res.2.2)

private lemma addDigitLoop_length (k : ℕ) (bs ks : List Bool) (c : Bool) :
    (addDigitLoop k bs ks c).1.length = k ∧ (addDigitLoop k bs ks c).2.1 = ks.drop k := by
  induction k generalizing bs ks c with
  | zero => simp [addDigitLoop]
  | succ k ih =>
    have h := ih bs.tail ks.tail ((ks.head?.getD false && bs.head?.getD false) ||
      (c && (ks.head?.getD false || bs.head?.getD false)))
    exact ⟨by simp [addDigitLoop, h.1], by simp [addDigitLoop, h.2]⟩

private lemma fullAdd_arith (s b c : Bool) :
    (if xor s (xor b c) then 1 else 0) + 2 * (if (s && b) || (c && (s || b)) then 1 else 0) =
      (if s then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases s <;> cases b <;> cases c <;> rfl

private lemma bitsToNat_addDigitLoop (k : ℕ) (bs ks : List Bool) (c : Bool) :
    bitsToNat ((addDigitLoop k bs ks c).1 ++ (addDigitLoop k bs ks c).2.1) +
      2 ^ k * (if (addDigitLoop k bs ks c).2.2 then 1 else 0) =
    bitsToNat (bs.take k) + bitsToNat ks + (if c then 1 else 0) := by
  induction k generalizing bs ks c with
  | zero => cases c <;> simp [addDigitLoop]
  | succ k ih =>
    set b := bs.head?.getD false
    set s := ks.head?.getD false
    set c' := (s && b) || (c && (s || b))
    have hrec := ih bs.tail ks.tail c'
    have hbs : bitsToNat (bs.take (k + 1)) = (if b then 1 else 0) + 2 * bitsToNat (bs.tail.take k) := by
      cases bs with
      | nil => simp [b]
      | cons x xs => cases x <;> simp [b, bitsToNat_cons]
    have hks : bitsToNat ks = (if s then 1 else 0) + 2 * bitsToNat ks.tail := by
      cases ks with
      | nil => simp [s]
      | cons y ys => cases y <;> simp [s, bitsToNat_cons]
    have hstep := fullAdd_arith s b c
    have hpow : 2 ^ (k + 1) * (if (addDigitLoop k bs.tail ks.tail c').2.2 then 1 else 0) =
        2 * (2 ^ k * (if (addDigitLoop k bs.tail ks.tail c').2.2 then 1 else 0)) := by
      rw [pow_succ', mul_assoc]
    simp only [addDigitLoop, List.cons_append, bitsToNat_cons]
    change (if xor s (xor b c) then 1 else 0) +
        2 * bitsToNat ((addDigitLoop k bs.tail ks.tail c').1 ++ (addDigitLoop k bs.tail ks.tail c').2.1) +
        2 ^ (k + 1) * (if (addDigitLoop k bs.tail ks.tail c').2.2 then 1 else 0) = _
    rw [hpow]
    linarith only [hrec, hstep, hbs, hks]

private def addDigit (R4 : ℕ) (bs ks : List Bool) : List Bool :=
  let r := addDigitLoop R4 bs ks false
  r.1 ++ (if r.2.2 then incBits r.2.1 else r.2.1)

private def addDigitCarrySteps (R4 : ℕ) (bs ks : List Bool) : ℕ :=
  let r := addDigitLoop R4 bs ks false
  if r.2.2 then incSteps r.2.1 else 0

private lemma bitsToNat_addDigit (R4 : ℕ) (bs ks : List Bool) :
    bitsToNat (addDigit R4 bs ks) = bitsToNat (bs.take R4) + bitsToNat ks := by
  dsimp only [addDigit]
  have h1 := bitsToNat_addDigitLoop R4 bs ks false
  have hlen := (addDigitLoop_length R4 bs ks false).1
  cases hc : (addDigitLoop R4 bs ks false).2.2 with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at h1 ⊢
    exact h1
  | true =>
    simp only [hc, ↓reduceIte, mul_one, Bool.false_eq_true, add_zero] at h1 ⊢
    rw [bitsToNat_append, bitsToNat_incBits, hlen]
    rw [bitsToNat_append, hlen] at h1
    have : 2 ^ R4 * (bitsToNat (addDigitLoop R4 bs ks false).2.1 + 1) =
        2 ^ R4 * bitsToNat (addDigitLoop R4 bs ks false).2.1 + 2 ^ R4 := by ring
    omega

private lemma addDigit_length_le (R4 : ℕ) (bs ks : List Bool) :
    (addDigit R4 bs ks).length ≤ max ks.length R4 + 1 := by
  dsimp only [addDigit]
  have ⟨hl1, hl2⟩ := addDigitLoop_length R4 bs ks false
  rw [List.length_append, hl1]
  cases (addDigitLoop R4 bs ks false).2.2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hl2, List.length_drop]; omega
  | true =>
    simp only [↓reduceIte]
    have hi := incBits_length_le (addDigitLoop R4 bs ks false).2.1
    rw [hl2] at hi ⊢
    rw [List.length_drop] at hi; omega

private lemma list_count_drop_le {α : Type} [BEq α] (a : α) (k : ℕ) (l : List α) :
    (l.drop k).count a ≤ l.count a := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.drop_succ_cons, List.count_cons]
      have := ih xs; omega

private lemma addDigit_potential_le (R4 : ℕ) (bs ks : List Bool) :
    addDigitCarrySteps R4 bs ks + (addDigit R4 bs ks).count true ≤ ks.count true + R4 + 1 := by
  dsimp only [addDigitCarrySteps, addDigit]
  have ⟨hl1, hl2⟩ := addDigitLoop_length R4 bs ks false
  have hc1 : (addDigitLoop R4 bs ks false).1.count true ≤ R4 := by
    have h := List.count_le_length (a := true) (l := (addDigitLoop R4 bs ks false).1); omega
  have hc2 : (addDigitLoop R4 bs ks false).2.1.count true ≤ ks.count true := by
    rw [hl2]; exact list_count_drop_le true R4 ks
  rw [List.count_append]
  cases (addDigitLoop R4 bs ks false).2.2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    simp only [↓reduceIte]
    have hi := incSteps_add_count (addDigitLoop R4 bs ks false).2.1
    omega

/-- Input encoding `(R4, (L, (I, E)))` for Lemma 8 carry detection (`tmCarryDetect`). -/
abbrev carryDetectInEnc : ℕ × (ℕ × (ℕ × ℕ)) → List Bool :=
  pairBitEnc natEnc (pairBitEnc natEnc nat2Enc)

/-- Output encoding `(overflow, parities)` for Lemma 8 carry detection (`tmCarryDetect`). -/
abbrev carryDetectOutEnc : Bool × List Bool → List Bool :=
  pairBitEnc boolBitEnc _root_.id

/-- Stacks for the 1-pass streaming Lemma 8 carry detector (`tmCarryDetect`). -/
private inductive CDK
  | kIn | kR4 | kLen | kCnt | kSum | kSumTmp | kPar | kTmp | kOut
  deriving DecidableEq

private instance : Fintype CDK where
  elems := {.kIn, .kR4, .kLen, .kCnt, .kSum, .kSumTmp, .kPar, .kTmp, .kOut}
  complete x := by cases x <;> simp

private lemma cd_storeWorkSpace (v : Genσ (Bool × Bool)) (stk : CDK → List Bool) :
    storeWorkSpace CDK.kIn CDK.kOut (⟨v, stk⟩ : Store (fun _ => Bool) (Genσ (Bool × Bool))) =
      (stk CDK.kR4).length + (stk CDK.kLen).length + (stk CDK.kCnt).length +
      (stk CDK.kSum).length + (stk CDK.kSumTmp).length + (stk CDK.kPar).length + (stk CDK.kTmp).length := by
  have hf : (Finset.univ.filter (fun k : CDK => k ≠ CDK.kIn ∧ k ≠ CDK.kOut)) =
      {.kR4, .kLen, .kCnt, .kSum, .kSumTmp, .kPar, .kTmp} := by
    ext k; cases k <;> simp
  unfold storeWorkSpace; rw [hf]
  simp [Finset.sum_insert, Finset.sum_singleton]; omega

/-- Zero-working-space delimiter skipper on `kIn`: pops `doubleBits bs ++ [true, false]` and discards it. -/
private def skipDelimStep {K : Type} [DecidableEq K] {S : Type} (src : K) :
    Action (fun _ : K => Bool) (Genσ S) :=
  .pop src (fun v o => (o, none, false, v.2.2.2))
    (.pop src (fun v _ => (v.1, none, false, v.2.2.2))
      (.branch (fun v => v.1.getD true)
        (.load (fun v => (none, none, false, v.2.2.2)) .done)
        (.load (fun v => (none, none, true, v.2.2.2)) .done)))

private lemma skipDelimLoop_spec {K : Type} [DecidableEq K] [Fintype K] {S : Type}
    (k₀ k₁ src : K) (body : Unit → Prog Unit (fun _ : K => Bool) (Genσ S))
    (extra : S) (stk : K → List Bool) (bs tail : List Bool)
    (hsrc : stk src = doubleBits bs ++ true :: false :: tail)
    (B : ℕ) (hB : storeWorkSpace k₀ k₁ (⟨(none, none, true, extra), stk⟩ : Store (fun _ => Bool) (Genσ S)) ≤ B) :
    RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (skipDelimStep src)))
      ⟨(none, none, true, extra), stk⟩ (2 * bs.length + 3) 0 B
      ⟨(none, none, false, extra), Function.update stk src tail⟩ := by
  induction bs generalizing stk with
  | nil =>
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
    let stOut : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, false, extra), Function.update stk src tail⟩
    have hrun : (skipDelimStep src).run stIn = stOut := by
      dsimp only [skipDelimStep, Action.run, stIn, doubleBits]
      simp only [hsrc, doubleBits, List.nil_append, List.head?_cons, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some]
      rfl
    have hwsOut : storeWorkSpace k₀ k₁ stOut ≤ B := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk tail
      rw [hsrc] at h1
      have hle : storeWorkSpace k₀ k₁ stOut ≤ storeWorkSpace k₀ k₁ stIn := by
        change storeWorkSpace k₀ k₁ ⟨stOut.var, Function.update stk src tail⟩ ≤ storeWorkSpace k₀ k₁ ⟨stIn.var, stk⟩
        rw [storeWorkSpace_var k₀ k₁ stOut.var stIn.var]
        simp only [doubleBits, List.nil_append, List.length_cons] at h1
        split_ifs at h1 <;> omega
      dsimp only [stIn] at hle; omega
    have r1 : RunsWithin k₀ k₁ body (.act (skipDelimStep src)) stIn 1 0 B stOut :=
      runsWithin_congr_end (RunsWithin.act_le (skipDelimStep src) stIn hB (hrun ▸ hwsOut)) hrun
    have r2 : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (skipDelimStep src))) stOut 1 0 B stOut :=
      (RunsWithin.loop_false rfl).mono le_rfl le_rfl hwsOut
    have hr : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (skipDelimStep src))) stIn
        (2 * ([] : List Bool).length + 3) 0 B stOut :=
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by simp) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    exact hr
  | cons b rest ih =>
    let stk' := Function.update stk src (doubleBits rest ++ true :: false :: tail)
    let stIn : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk⟩
    let stNext : Store (fun _ => Bool) (Genσ S) := ⟨(none, none, true, extra), stk'⟩
    have hrun : (skipDelimStep src).run stIn = stNext := by
      dsimp only [skipDelimStep, Action.run, stIn]
      simp only [hsrc, doubleBits, List.cons_append, List.head?_cons, List.tail_cons, Function.update_self,
        Function.update_idem, Option.getD_some]
      rfl
    have hwsNext : storeWorkSpace k₀ k₁ stNext ≤ B := by
      have h1 := storeWorkSpace_update_eq k₀ k₁ src stIn.var stk (doubleBits rest ++ true :: false :: tail)
      rw [hsrc] at h1
      have hle : storeWorkSpace k₀ k₁ stNext ≤ storeWorkSpace k₀ k₁ stIn := by
        change storeWorkSpace k₀ k₁ ⟨stNext.var, Function.update stk src _⟩ ≤ storeWorkSpace k₀ k₁ ⟨stIn.var, stk⟩
        rw [storeWorkSpace_var k₀ k₁ stNext.var stIn.var]
        simp only [doubleBits, List.cons_append, List.length_cons] at h1
        split_ifs at h1 <;> omega
      dsimp only [stIn] at hle; omega
    have r1 : RunsWithin k₀ k₁ body (.act (skipDelimStep src)) stIn 1 0 B stNext :=
      runsWithin_congr_end (RunsWithin.act_le (skipDelimStep src) stIn hB (hrun ▸ hwsNext)) hrun
    have rRest := ih stk' (by simp [stk']) hwsNext
    have hr : RunsWithin k₀ k₁ body (.loop (fun v => v.2.2.1) (.act (skipDelimStep src))) stIn
        (2 * (b :: rest).length + 3) 0 B ⟨(none, none, false, extra), Function.update stk' src tail⟩ :=
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono
        (by simp only [List.length_cons]; omega) (by simp) (by simp)
    refine runsWithin_congr_end hr ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; by_cases hj : j = src <;> simp [stk', Function.update, hj]

/-- Remaining input tape invariant for `I` followed by `natEnc E`. -/
private def remIBits (doneI : Bool) (bs tail : List Bool) : List Bool :=
  if doneI then tail else doubleBits bs ++ true :: false :: tail

/-- Store type for `tmCarryDetect`. -/
private abbrev CDStore := Store (fun _ : CDK => Bool) (Genσ (Bool × Bool))

private lemma runsWithin_congr_start {K P : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {σ : Type}
    {k₀ k₁ : K} {body : P → Prog P Γ σ} {p : Prog P Γ σ} {s s' t : Store Γ σ} {n d sp : ℕ}
    (h : RunsWithin k₀ k₁ body p s n d sp t) (hs : s = s') :
    RunsWithin k₀ k₁ body p s' n d sp t := hs ▸ h

private lemma runsWithin_seq_same {K P : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {σ : Type}
    {k₀ k₁ : K} {body : P → Prog P Γ σ} {p q : Prog P Γ σ} {s t u : Store Γ σ} {T₁ T₂ D S : ℕ}
    (h1 : RunsWithin k₀ k₁ body p s T₁ D S t) (h2 : RunsWithin k₀ k₁ body q t T₂ D S u) :
    RunsWithin k₀ k₁ body (.seq p q) s (T₁ + T₂) D S u :=
  (h1.seq h2).mono le_rfl (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)

private def cdSetT : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .load (fun v => (none, none, true, v.2.2.2)) .done

private def cdChkLen : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .peek CDK.kLen (fun v o => (none, none, o.isSome, v.2.2.2)) .done

private def cdPopLenInit : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .pop CDK.kLen (fun v _ => (none, none, true, (v.2.2.2.1, false))) .done

private def cdDigitStep : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .pop CDK.kR4 (fun v o => (o, none, o.isSome, v.2.2.2))
    (.branch (fun v => v.2.2.1)
      (.peek CDK.kCnt (fun v o => (none, o, true, v.2.2.2))
        (.push CDK.kCnt (fun _ => false)
          (.branch (fun v => v.2.2.2.1)
            (.branch (fun v => v.2.1.isNone)
              (.push CDK.kPar (fun _ => false)
                (.pop CDK.kSum (fun v o => (o, none, true, v.2.2.2))
                  (.push CDK.kSumTmp (fun v => xor (v.1.getD false) v.2.2.2.2)
                    (.load (fun v => (none, none, true, (true, v.1.getD false && v.2.2.2.2))) .done))))
              (.pop CDK.kSum (fun v o => (o, none, true, v.2.2.2))
                (.push CDK.kSumTmp (fun v => xor (v.1.getD false) v.2.2.2.2)
                  (.load (fun v => (none, none, true, (true, v.1.getD false && v.2.2.2.2))) .done))))
            (.pop CDK.kIn (fun v o => (o, v.2.1, true, v.2.2.2))
              (.branch (fun v => v.1.getD true)
                (.pop CDK.kIn (fun v _ => (none, v.2.1, true, (true, v.2.2.2.2)))
                  (.branch (fun v => v.2.1.isNone)
                    (.push CDK.kPar (fun _ => false)
                      (.pop CDK.kSum (fun v o => (o, none, true, v.2.2.2))
                        (.push CDK.kSumTmp (fun v => xor (v.1.getD false) v.2.2.2.2)
                          (.load (fun v => (none, none, true, (true, v.1.getD false && v.2.2.2.2))) .done))))
                    (.pop CDK.kSum (fun v o => (o, none, true, v.2.2.2))
                      (.push CDK.kSumTmp (fun v => xor (v.1.getD false) v.2.2.2.2)
                        (.load (fun v => (none, none, true, (true, v.1.getD false && v.2.2.2.2))) .done)))))
                (.pop CDK.kIn (fun v o => (o, v.2.1, true, v.2.2.2))
                  (.branch (fun v => v.2.1.isNone)
                    (.push CDK.kPar (fun v => v.1.getD false)
                      (.pop CDK.kSum (fun v o => (v.1, o, true, v.2.2.2))
                        (.push CDK.kSumTmp (fun v => xor (v.2.1.getD false) (xor (v.1.getD false) v.2.2.2.2))
                          (.load (fun v =>
                            let b := v.1.getD false; let s := v.2.1.getD false; let c := v.2.2.2.2
                            (none, none, true, (false, (s && b) || (c && (s || b))))) .done))))
                    (.pop CDK.kSum (fun v o => (v.1, o, true, v.2.2.2))
                      (.push CDK.kSumTmp (fun v => xor (v.2.1.getD false) (xor (v.1.getD false) v.2.2.2.2))
                        (.load (fun v =>
                          let b := v.1.getD false; let s := v.2.1.getD false; let c := v.2.2.2.2
                          (none, none, true, (false, (s && b) || (c && (s || b))))) .done))))))))))
      (.load (fun v => (none, none, false, v.2.2.2)) .done))

private def cdFixZeroPar : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .peek CDK.kCnt (fun v o => (o, none, false, v.2.2.2))
    (.branch (fun v => v.1.isNone)
      (.push CDK.kPar (fun _ => false) (.load (fun v => (none, none, false, v.2.2.2)) .done))
      (.load (fun v => (none, none, false, v.2.2.2)) .done))

private def cdCarryStep : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .pop CDK.kSum (fun v o => (o, none, false, v.2.2.2))
    (.push CDK.kSumTmp (fun v => !(v.1.getD false))
      (.load (fun v => (none, none, false, (v.2.2.2.1, v.1.getD false))) .done))

private def cdOuterStep : Prog Unit (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .seq (.act cdPopLenInit)
  (.seq (.loop (fun v => v.2.2.1) (.act cdDigitStep))
  (.seq (.act cdFixZeroPar)
  (.seq (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
  (.seq (transferMapStackProg CDK.kSumTmp CDK.kSum _root_.id genSl)
  (.seq (transferMapStackProg CDK.kCnt CDK.kR4 _root_.id genSl)
        (.act cdChkLen))))))

private def cdCmpInit : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .load (fun v => (none, none, true, (v.2.2.2.1, false))) .done

private def cdCmpStep : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .pop CDK.kSum (fun v o => (o, none, false, v.2.2.2))
    (.pop CDK.kIn (fun v o => (v.1, o, false, v.2.2.2))
      (.branch (fun v => v.1.isSome || v.2.1.isSome)
        (.load (fun v => (none, none, true, (v.2.2.2.1, v.2.2.2.2 || decide (v.1 ≠ v.2.1)))) .done)
        (.load (fun v => (none, none, false, v.2.2.2)) .done)))

private def cdEmitHeader : Action (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .push CDK.kOut (fun _ => false)
    (.push CDK.kOut (fun _ => true)
      (.push CDK.kOut (fun v => v.2.2.2.2)
        (.push CDK.kOut (fun _ => false)
          (.load (fun _ => (none, none, false, (false, false))) .done))))

private def cdProg : Prog Unit (fun _ : CDK => Bool) (Genσ (Bool × Bool)) :=
  .seq (.act cdSetT)
  (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep CDK.kIn CDK.kTmp)))
  (.seq (b2uProg CDK.kTmp CDK.kR4 CDK.kCnt)
  (.seq (.act cdSetT)
  (.seq (.loop (fun v => v.2.2.1) (.act (popDelimStep CDK.kIn CDK.kTmp)))
  (.seq (b2uProg CDK.kTmp CDK.kLen CDK.kCnt)
  (.seq (.act cdChkLen)
  (.seq (.loop (fun v => v.2.2.1) cdOuterStep)
  (.seq (.cond (fun v => !v.2.2.2.1)
          (.seq (.act cdSetT) (.loop (fun v => v.2.2.1) (.act (skipDelimStep CDK.kIn))))
          (.act (.load (fun v => (none, none, false, v.2.2.2)) .done)))
  (.seq (.act cdSetT)
  (.seq (.loop (fun v => v.2.2.1) (.act (drainStep CDK.kR4)))
  (.seq (transferMapStackProg CDK.kSum CDK.kSumTmp _root_.id genSl)
  (.seq (.act cdSetT)
  (.seq (.loop (fun v => v.2.2.1) (.act (stripLeadStep CDK.kSumTmp)))
  (.seq (transferMapStackProg CDK.kSumTmp CDK.kSum _root_.id genSl)
  (.seq (.act cdCmpInit)
  (.seq (.loop (fun v => v.2.2.1) (.act cdCmpStep))
  (.seq (transferMapStackProg CDK.kPar CDK.kOut _root_.id genSl)
        (.act cdEmitHeader))))))))))))))))))

private lemma cdDigitLoop_spec (tailE : List Bool) (B : ℕ) :
    ∀ (k cnt : ℕ) (doneI c : Bool) (bs ks sumTmp par lenRest : List Bool),
      (doneI = true → bs = []) →
      2 * k + cnt + lenRest.length + ks.length + sumTmp.length + par.length + (if cnt = 0 then 1 else 0) ≤ B →
      let res := addDigitLoop k bs ks c
      let par' := if cnt = 0 ∧ 0 < k then (bs.head?.getD false) :: par else par
      let doneI' := doneI || decide (bs.length < k)
      RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdDigitStep))
        ⟨(none, none, true, (doneI, c)), fun j => match j with
          | .kIn => remIBits doneI bs tailE | .kR4 => List.replicate k false | .kLen => lenRest
          | .kCnt => List.replicate cnt false | .kSum => ks | .kSumTmp => sumTmp | .kPar => par | _ => []⟩
        (2 * k + 3) 0 B
        ⟨(none, none, false, (doneI', res.2.2)), fun j => match j with
          | .kIn => remIBits doneI' (bs.drop k) tailE | .kR4 => [] | .kLen => lenRest
          | .kCnt => List.replicate (cnt + k) false | .kSum => res.2.1
          | .kSumTmp => res.1.reverse ++ sumTmp | .kPar => par' | _ => []⟩ := by
  intro k
  induction k with
  | zero =>
    intro cnt doneI c bs ks sumTmp par lenRest _ hB
    let stk0 : CDK → List Bool := fun j => match j with
      | .kIn => remIBits doneI bs tailE | .kR4 => [] | .kLen => lenRest
      | .kCnt => List.replicate cnt false | .kSum => ks | .kSumTmp => sumTmp | .kPar => par | _ => []
    have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, c)), stk0⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, List.length_replicate, add_zero, zero_add]; omega
    have hrun : cdDigitStep.run ⟨(none, none, true, (doneI, c)), stk0⟩ = ⟨(none, none, false, (doneI, c)), stk0⟩ := by
      dsimp only [cdDigitStep, Action.run, stk0]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [Function.update]
    have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, c)), stk0⟩ : CDStore) ≤ B := by
      rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, true, (doneI, c))]; exact hws0
    have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdDigitStep)
        ⟨(none, none, true, (doneI, c)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, c)), stk0⟩ :=
      runsWithin_congr_end (RunsWithin.act_le cdDigitStep _ hws0 (hrun ▸ hws1)) hrun
    have r2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdDigitStep))
        ⟨(none, none, false, (doneI, c)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, c)), stk0⟩ :=
      (RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.1) rfl).mono le_rfl le_rfl hws1
    have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdDigitStep))
        ⟨(none, none, true, (doneI, c)), stk0⟩ (2 * 0 + 3) 0 B ⟨(none, none, false, (doneI, c)), stk0⟩ :=
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by omega) (by simp) (by simp)
    refine runsWithin_congr_end hr ?_
    refine (Store.mk.injEq ..).mpr ⟨by simp [addDigitLoop], ?_⟩
    funext j; cases j <;> simp [stk0, addDigitLoop]
  | succ k ih =>
    intro cnt doneI c bs ks sumTmp par lenRest hdone hB
    let b := bs.head?.getD false
    let s := ks.head?.getD false
    let sumBit := xor s (xor b c)
    let c' := (s && b) || (c && (s || b))
    let doneI1 := doneI || bs.isEmpty
    let par1 := if cnt = 0 then b :: par else par
    let stk0 : CDK → List Bool := fun j => match j with
      | .kIn => remIBits doneI bs tailE | .kR4 => List.replicate (k + 1) false | .kLen => lenRest
      | .kCnt => List.replicate cnt false | .kSum => ks | .kSumTmp => sumTmp | .kPar => par | _ => []
    let stk1 : CDK → List Bool := fun j => match j with
      | .kIn => remIBits doneI1 bs.tail tailE | .kR4 => List.replicate k false | .kLen => lenRest
      | .kCnt => List.replicate (cnt + 1) false | .kSum => ks.tail | .kSumTmp => sumBit :: sumTmp | .kPar => par1 | _ => []
    have hrun : cdDigitStep.run ⟨(none, none, true, (doneI, c)), stk0⟩ = ⟨(none, none, true, (doneI1, c')), stk1⟩ := by
      cases doneI with
      | true =>
        have hbs : bs = [] := hdone rfl
        subst hbs
        cases cnt with
        | zero =>
          dsimp only [cdDigitStep, Action.run, stk0]
          simp only [List.replicate_succ, List.replicate_zero, List.head?_cons, List.tail_cons,
            Option.isSome_some, Function.update_self]
          refine (Store.mk.injEq ..).mpr ⟨by simp [doneI1, c', b, s, Bool.and_comm], ?_⟩
          funext j; cases j <;> simp [stk1, Function.update, par1, sumBit, b, s, remIBits, doneI1, List.replicate_succ]
        | succ m =>
          dsimp only [cdDigitStep, Action.run, stk0]
          simp only [List.replicate_succ, List.head?_cons, List.tail_cons, Option.isSome_some,
            Function.update_self]
          refine (Store.mk.injEq ..).mpr ⟨by simp [doneI1, c', b, s, Bool.and_comm], ?_⟩
          funext j; cases j <;> simp [stk1, Function.update, par1, sumBit, b, s, remIBits, doneI1, List.replicate_succ]
      | false =>
        cases bs with
        | nil =>
          cases cnt with
          | zero =>
            dsimp only [cdDigitStep, Action.run, stk0]
            simp only [remIBits, doubleBits, List.nil_append, List.replicate_succ, List.replicate_zero,
              List.head?_cons, List.tail_cons, Option.isSome_some, 
              Function.update_self]
            refine (Store.mk.injEq ..).mpr ⟨by simp [doneI1, c', b, s, Bool.and_comm], ?_⟩
            funext j; cases j <;> simp [stk1, Function.update, par1, sumBit, b, s, remIBits, doneI1, List.replicate_succ]
          | succ m =>
            dsimp only [cdDigitStep, Action.run, stk0]
            simp only [remIBits, doubleBits, List.nil_append, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, 
              Function.update_self]
            refine (Store.mk.injEq ..).mpr ⟨by simp [doneI1, c', b, s, Bool.and_comm], ?_⟩
            funext j; cases j <;> simp [stk1, Function.update, par1, sumBit, b, s, remIBits, doneI1, List.replicate_succ]
        | cons b0 brest =>
          cases cnt with
          | zero =>
            dsimp only [cdDigitStep, Action.run, stk0]
            simp only [remIBits, doubleBits, List.cons_append, List.replicate_succ, List.replicate_zero,
              List.head?_cons, List.tail_cons, Option.isSome_some, 
              Function.update_self]
            refine (Store.mk.injEq ..).mpr ⟨by simp [doneI1, c', b, s, Bool.and_comm], ?_⟩
            funext j; cases j <;> simp [stk1, Function.update, par1, sumBit, b, s, remIBits, doneI1, List.replicate_succ]
          | succ m =>
            dsimp only [cdDigitStep, Action.run, stk0]
            simp only [remIBits, doubleBits, List.cons_append, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, 
              Function.update_self]
            refine (Store.mk.injEq ..).mpr ⟨by simp [doneI1, c', b, s, Bool.and_comm], ?_⟩
            funext j; cases j <;> simp [stk1, Function.update, par1, sumBit, b, s, remIBits, doneI1, List.replicate_succ]
    have htl : ks.tail.length ≤ ks.length := by cases ks <;> simp
    have hpl : par1.length = par.length + (if cnt = 0 then 1 else 0) := by
      dsimp only [par1]; split_ifs <;> simp
    have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, c)), stk0⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk0, List.length_replicate, List.length_nil, add_zero]; omega
    have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI1, c')), stk1⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk1, List.length_replicate, List.length_cons, List.length_nil, add_zero]; omega
    have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdDigitStep)
        ⟨(none, none, true, (doneI, c)), stk0⟩ 1 0 B ⟨(none, none, true, (doneI1, c')), stk1⟩ :=
      runsWithin_congr_end (RunsWithin.act_le cdDigitStep _ hws0 (hrun ▸ hws1)) hrun
    have hdone1 : doneI1 = true → bs.tail = [] := by
      intro h; cases doneI <;> cases bs <;> simp [doneI1] at h ⊢
      cases hdone rfl
    have hB1 : 2 * k + (cnt + 1) + lenRest.length + ks.tail.length + (sumBit :: sumTmp).length +
        par1.length + (if cnt + 1 = 0 then 1 else 0) ≤ B := by
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, add_zero]; omega
    have rRest := ih (cnt + 1) doneI1 c' bs.tail ks.tail (sumBit :: sumTmp) par1 lenRest hdone1 hB1
    have hdoneEq : (doneI1 || decide (bs.tail.length < k)) = (doneI || decide (bs.length < k + 1)) := by
      cases doneI with
      | true => simp [doneI1]
      | false =>
        cases bs with
        | nil => simp [doneI1]
        | cons _ _ =>
          simp only [doneI1, List.isEmpty_cons, Bool.false_or, List.tail_cons, List.length_cons]
          exact decide_eq_decide.mpr Nat.succ_lt_succ_iff.symm
    have hdropEq : bs.tail.drop k = bs.drop (k + 1) := by cases bs <;> simp
    have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdDigitStep))
        ⟨(none, none, true, (doneI, c)), stk0⟩ (2 * (k + 1) + 3) 0 B _ :=
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
    refine runsWithin_congr_end hr ?_
    refine (Store.mk.injEq ..).mpr ⟨by
      simp only [addDigitLoop, hdoneEq, c', b, s], ?_⟩
    funext j; cases j with
    | kIn => dsimp only; rw [hdoneEq, hdropEq]
    | kCnt => simp [show cnt + 1 + k = cnt + (k + 1) by omega]
    | kSum => simp [addDigitLoop, b, s, c']
    | kSumTmp => simp [addDigitLoop, List.reverse_cons, List.append_assoc, sumBit, b, s, c']
    | kPar => simp [par1, b]
    | _ => rfl

private lemma cdCarryLoop_spec (R4 B : ℕ) :
    ∀ (ks acc par lenRest : List Bool) (doneI : Bool) (inBits : List Bool),
      R4 + lenRest.length + ks.length + acc.length + par.length + 1 ≤ B →
      RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
        ⟨(none, none, false, (doneI, true)), fun j => match j with
          | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
          | .kSum => ks | .kSumTmp => acc | .kPar => par | _ => []⟩
        (2 * incSteps ks + 3) 0 B
        ⟨(none, none, false, (doneI, false)), fun j => match j with
          | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
          | .kSum => incSuffix ks | .kSumTmp => (incPrefix ks).reverse ++ acc | .kPar => par | _ => []⟩ := by
  intro ks
  induction ks with
  | nil =>
    intro acc par lenRest doneI inBits hB
    let stk0 : CDK → List Bool := fun j => match j with
      | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
      | .kSum => [] | .kSumTmp => acc | .kPar => par | _ => []
    let stk1 : CDK → List Bool := fun j => match j with
      | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
      | .kSum => [] | .kSumTmp => true :: acc | .kPar => par | _ => []
    have hrun : cdCarryStep.run ⟨(none, none, false, (doneI, true)), stk0⟩ = ⟨(none, none, false, (doneI, false)), stk1⟩ := by
      dsimp only [cdCarryStep, Action.run, stk0]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [stk1, Function.update]
    have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, true)), stk0⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, List.length_replicate, add_zero, zero_add]; omega
    have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, false)), stk1⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk1, List.length_nil, List.length_cons, List.length_replicate, add_zero, zero_add]; omega
    have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCarryStep)
        ⟨(none, none, false, (doneI, true)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, false)), stk1⟩ :=
      runsWithin_congr_end (RunsWithin.act_le cdCarryStep _ hws0 (hrun ▸ hws1)) hrun
    have r2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
        ⟨(none, none, false, (doneI, false)), stk1⟩ 1 0 B ⟨(none, none, false, (doneI, false)), stk1⟩ :=
      (RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.2.2) rfl).mono le_rfl le_rfl hws1
    have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
        ⟨(none, none, false, (doneI, true)), stk0⟩ (2 * incSteps [] + 3) 0 B ⟨(none, none, false, (doneI, false)), stk1⟩ :=
      (RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl r1 r2).mono (by simp only [incSteps]; omega) (by simp) (by simp)
    refine runsWithin_congr_end hr ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext j; cases j <;> simp [stk1, incSuffix, incPrefix]
  | cons b t ih =>
    intro acc par lenRest doneI inBits hB
    simp only [List.length_cons] at hB
    cases b with
    | false =>
      let stk0 : CDK → List Bool := fun j => match j with
        | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
        | .kSum => false :: t | .kSumTmp => acc | .kPar => par | _ => []
      let stk1 : CDK → List Bool := fun j => match j with
        | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
        | .kSum => t | .kSumTmp => true :: acc | .kPar => par | _ => []
      have hrun : cdCarryStep.run ⟨(none, none, false, (doneI, true)), stk0⟩ = ⟨(none, none, false, (doneI, false)), stk1⟩ := by
        dsimp only [cdCarryStep, Action.run, stk0]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [stk1, Function.update]
      have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, true)), stk0⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, List.length_cons, List.length_replicate, add_zero, zero_add]; omega
      have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, false)), stk1⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk1, List.length_nil, List.length_cons, List.length_replicate, add_zero, zero_add]; omega
      have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCarryStep)
          ⟨(none, none, false, (doneI, true)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, false)), stk1⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdCarryStep _ hws0 (hrun ▸ hws1)) hrun
      have r2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
          ⟨(none, none, false, (doneI, false)), stk1⟩ 1 0 B ⟨(none, none, false, (doneI, false)), stk1⟩ :=
        (RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.2.2) rfl).mono le_rfl le_rfl hws1
      have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
          ⟨(none, none, false, (doneI, true)), stk0⟩ (2 * incSteps (false :: t) + 3) 0 B ⟨(none, none, false, (doneI, false)), stk1⟩ :=
        (RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl r1 r2).mono (by simp only [incSteps]; omega) (by simp) (by simp)
      refine runsWithin_congr_end hr ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [stk1, incSuffix, incPrefix]
    | true =>
      let stk0 : CDK → List Bool := fun j => match j with
        | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
        | .kSum => true :: t | .kSumTmp => acc | .kPar => par | _ => []
      let stk1 : CDK → List Bool := fun j => match j with
        | .kIn => inBits | .kLen => lenRest | .kCnt => List.replicate R4 false
        | .kSum => t | .kSumTmp => false :: acc | .kPar => par | _ => []
      have hrun : cdCarryStep.run ⟨(none, none, false, (doneI, true)), stk0⟩ = ⟨(none, none, false, (doneI, true)), stk1⟩ := by
        dsimp only [cdCarryStep, Action.run, stk0]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext j; cases j <;> simp [stk1, Function.update]
      have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, true)), stk0⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, List.length_cons, List.length_replicate, add_zero, zero_add]; omega
      have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, true)), stk1⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk1, List.length_nil, List.length_cons, List.length_replicate, add_zero, zero_add]; omega
      have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCarryStep)
          ⟨(none, none, false, (doneI, true)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, true)), stk1⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdCarryStep _ hws0 (hrun ▸ hws1)) hrun
      have rRest := ih (false :: acc) par lenRest doneI inBits (by simp only [List.length_cons]; omega)
      have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
          ⟨(none, none, false, (doneI, true)), stk0⟩ (2 * incSteps (true :: t) + 3) 0 B _ :=
        (RunsWithin.loop_true (f := fun v => v.2.2.2.2) rfl r1 rRest).mono (by simp only [incSteps]; omega) (by simp) (by simp)
      refine runsWithin_congr_end hr ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext j; cases j <;> simp [incSuffix, incPrefix, List.reverse_cons, List.append_assoc]

private lemma cdCmpLoop_spec (B : ℕ) :
    ∀ (n : ℕ) (l1 l2 : List Bool) (d doneI : Bool) (par : List Bool),
      l1.length + l2.length ≤ n →
      l1.length + par.length ≤ B →
      RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
        ⟨(none, none, true, (doneI, d)), fun k => match k with
          | .kIn => l2 | .kSum => l1 | .kPar => par | _ => []⟩
        (2 * n + 3) 0 B
        ⟨(none, none, false, (doneI, d || decide (l1 ≠ l2))), fun k => match k with
          | .kPar => par | _ => []⟩ := by
  intro n
  induction n with
  | zero =>
    intro l1 l2 d doneI par hn hB
    have hl1 : l1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hl2 : l2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl1; subst hl2
    let stk0 : CDK → List Bool := fun k => match k with | .kPar => par | _ => []
    have hrun : cdCmpStep.run ⟨(none, none, true, (doneI, d)), stk0⟩ = ⟨(none, none, false, (doneI, d)), stk0⟩ := by
      dsimp only [cdCmpStep, Action.run, stk0]
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp [Function.update]
    have hws : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, d)), stk0⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, add_zero, zero_add]; simp only [List.length_nil, zero_add] at hB; exact hB
    have hws' : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, d)), stk0⟩ : CDStore) ≤ B := by
      rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, true, (doneI, d))]; exact hws
    have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCmpStep)
        ⟨(none, none, true, (doneI, d)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, d)), stk0⟩ :=
      runsWithin_congr_end (RunsWithin.act_le cdCmpStep _ hws (hrun ▸ hws')) hrun
    have r2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
        ⟨(none, none, false, (doneI, d)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, d)), stk0⟩ :=
      (RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.1) rfl).mono le_rfl le_rfl hws'
    have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
        ⟨(none, none, true, (doneI, d)), stk0⟩ (2 * 0 + 3) 0 B ⟨(none, none, false, (doneI, d)), stk0⟩ :=
      (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by omega) (by simp) (by simp)
    refine runsWithin_congr_end (runsWithin_congr_start hr ?_) ?_
    · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
    · refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩; funext k; cases k <;> rfl
  | succ n ih =>
    intro l1 l2 d doneI par hn hB
    let stk0 : CDK → List Bool := fun k => match k with
      | .kIn => l2 | .kSum => l1 | .kPar => par | _ => []
    have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, d)), stk0⟩ : CDStore) ≤ B := by
      rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, add_zero, zero_add]; exact hB
    by_cases hboth : l1 = [] ∧ l2 = []
    · rcases hboth with ⟨rfl, rfl⟩
      have hrun : cdCmpStep.run ⟨(none, none, true, (doneI, d)), stk0⟩ = ⟨(none, none, false, (doneI, d)), stk0⟩ := by
        dsimp only [cdCmpStep, Action.run, stk0]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [Function.update]
      have hws' : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, d)), stk0⟩ : CDStore) ≤ B := by
        rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, true, (doneI, d))]; exact hws0
      have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCmpStep)
          ⟨(none, none, true, (doneI, d)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, d)), stk0⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdCmpStep _ hws0 (hrun ▸ hws')) hrun
      have r2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
          ⟨(none, none, false, (doneI, d)), stk0⟩ 1 0 B ⟨(none, none, false, (doneI, d)), stk0⟩ :=
        (RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.1) rfl).mono le_rfl le_rfl hws'
      have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
          ⟨(none, none, true, (doneI, d)), stk0⟩ (2 * (n + 1) + 3) 0 B ⟨(none, none, false, (doneI, d)), stk0⟩ :=
        (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 r2).mono (by omega) (by simp) (by simp)
      refine runsWithin_congr_end hr ?_
      refine (Store.mk.injEq ..).mpr ⟨by simp, ?_⟩
      funext k; cases k <;> rfl
    · let d' := d || decide (l1.head? ≠ l2.head?)
      let stk1 : CDK → List Bool := fun k => match k with
        | .kIn => l2.tail | .kSum => l1.tail | .kPar => par | _ => []
      have hne : (l1.head?.isSome || l2.head?.isSome) = true := by
        cases l1 <;> cases l2 <;> first | exact absurd ⟨rfl, rfl⟩ hboth | simp
      have hrun : cdCmpStep.run ⟨(none, none, true, (doneI, d)), stk0⟩ = ⟨(none, none, true, (doneI, d')), stk1⟩ := by
        dsimp only [cdCmpStep, Action.run, stk0]
        simp only [Function.update_of_ne (by decide : CDK.kIn ≠ CDK.kSum), hne, ↓reduceIte]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [stk1, Function.update]
      have htl1 : l1.tail.length ≤ l1.length := by cases l1 <;> simp
      have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, d')), stk1⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk1, List.length_nil, add_zero, zero_add]; omega
      have r1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCmpStep)
          ⟨(none, none, true, (doneI, d)), stk0⟩ 1 0 B ⟨(none, none, true, (doneI, d')), stk1⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdCmpStep _ hws0 (hrun ▸ hws1)) hrun
      have hlen' : l1.tail.length + l2.tail.length ≤ n := by
        cases l1 with
        | nil =>
          cases l2 with
          | nil => exact absurd ⟨rfl, rfl⟩ hboth
          | cons _ _ => simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at hn ⊢; omega
        | cons _ _ =>
          cases l2 with
          | nil => simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at hn ⊢; omega
          | cons _ _ => simp only [List.tail_cons, List.length_cons] at hn ⊢; omega
      have rRest := ih l1.tail l2.tail d' doneI par hlen' (by omega)
      have hdEq : (d' || decide (l1.tail ≠ l2.tail)) = (d || decide (l1 ≠ l2)) := by
        dsimp only [d']
        cases l1 with
        | nil => cases l2 <;> simp
        | cons a as =>
          cases l2 with
          | nil => simp
          | cons b bs =>
            by_cases hab : a = b <;> by_cases htl : as = bs <;> simp [hab, htl]
      have hr : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
          ⟨(none, none, true, (doneI, d)), stk0⟩ (2 * (n + 1) + 3) 0 B _ :=
        (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl r1 rRest).mono (by omega) (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
      refine runsWithin_congr_end hr ?_
      refine (Store.mk.injEq ..).mpr ⟨by rw [hdEq], rfl⟩

private lemma cd_time_arith (R4 L nR nL nI nE : ℕ) :
    1 + ((2 * nR + 3) + ((24 * R4 + 14 * nR + 4) + (1 + ((2 * nL + 3) + ((24 * L + 14 * nL + 4) +
      (1 + ((30 * L * (R4 + 1) + 1) + ((2 * nI + 6) + (1 + ((2 * R4 + 3) + ((2 * (R4 + L) + 2) +
      (1 + ((2 * (R4 + L) + 3) + ((2 * (R4 + L) + 2) + (1 + ((2 * (R4 + L + nE) + 3) +
      ((2 * L + 2) + 1))))))))))))))))) ≤
    60 * L * (R4 + 1) + 40 * (R4 + L + nR + nL + nI + nE) + 120 := by
  have : 60 * L * (R4 + 1) = 30 * L * (R4 + 1) + 30 * L * (R4 + 1) := by ring
  omega

/-- **`tmCarryDetect` (Paper Lemma 8):** Exact base-`2^{R_4}` companion-sum carry detector as a
1-pass `StackProg` over `CDK`. Splits `I` into `L` digits of width `R4`, accumulates their sum via
amortized carry-stop ripple addition (`O(L * (R4 + 1))` total carry propagation!), emits the `L`-bit
parity stream `[d_0 % 2, ..., d_{L-1} % 2]`, and compares the accumulated sum against `E` in
`O(L * (R4 + 1) + |I| + |E| + |R4| + |L| + 1)` time and `O(L + R4 + |R4| + |L| + 1)` working space! -/
noncomputable def tmCarryDetect :
    TM2Spec carryDetectInEnc carryDetectOutEnc carryDetectFn := by
  refine TM2Spec.of_stackProg
    (K := CDK) (Γ := fun _ => Bool) (σ := Genσ (Bool × Bool)) (P := Unit)
    carryDetectInEnc carryDetectOutEnc carryDetectFn
    CDK.kIn CDK.kOut (none, none, false, (false, false)) (Equiv.refl Bool) (Equiv.refl Bool)
    (fun _ => cdProg) ()
    (fun _ => by
      simp [cdProg, cdOuterStep, cdSetT, cdChkLen, cdPopLenInit, cdDigitStep, cdFixZeroPar, cdCarryStep,
        cdCmpInit, cdCmpStep, cdEmitHeader, popDelimStep, skipDelimStep, drainStep, stripLeadStep,
        b2uProg, b2uDoubleStep, transferMapStackProg, Prog.noPush, Action.noPush])
    (fun _ => by
      simp [cdProg, cdOuterStep, cdSetT, cdChkLen, cdPopLenInit, cdDigitStep, cdFixZeroPar, cdCarryStep,
        cdCmpInit, cdCmpStep, cdEmitHeader, popDelimStep, skipDelimStep, drainStep, stripLeadStep,
        b2uProg, b2uDoubleStep, transferMapStackProg, Prog.noPop, Action.noPop])
    (fun p =>
      let R4 := p.1; let L := p.2.1; let I := p.2.2.1; let E := p.2.2.2
      60 * L * (R4 + 1) + 40 * (R4 + L + (natEnc R4).length + (natEnc L).length +
        (natEnc I).length + (natEnc E).length) + 120)
    0
    (fun p =>
      let R4 := p.1; let L := p.2.1
      4 * R4 + 4 * L + (natEnc R4).length + (natEnc L).length + 16)
    (fun p => ?_)
  rcases p with ⟨R4, L, I, E⟩
  set B := 4 * R4 + 4 * L + (natEnc R4).length + (natEnc L).length + 16
  set tailE := natEnc E
  -- Bridge lemmas connecting bit slices of `natEnc I` to `carryDigit` and `carryParities`
  have hdigitVal : ∀ j, bitsToNat (((natEnc I).drop (j * R4)).take R4) = carryDigit R4 I j := by
    intro j; rw [bitsToNat_take, bitsToNat_drop, bitsToNat_natEnc]
    unfold carryDigit; rw [← Nat.pow_mul, mul_comm R4 j]
  have hparVal : ∀ j, (if R4 = 0 then false else ((natEnc I).drop (j * R4)).head?.getD false) =
      decide (carryDigit R4 I j % 2 = 1) := by
    intro j
    by_cases hR : R4 = 0
    · simp [hR, carryDigit, Nat.mod_one]
    · simp only [hR, ↓reduceIte]
      set q := I / 2 ^ (j * R4)
      have hdrop : (natEnc I).drop (j * R4) = natEnc q := (natEnc_div_two_pow (j * R4) I).symm
      have hmod : carryDigit R4 I j % 2 = q % 2 := by
        unfold carryDigit; rw [← Nat.pow_mul, mul_comm R4 j]
        exact Nat.mod_mod_of_dvd q (dvd_pow_self 2 hR)
      rw [hdrop, hmod]
      have hq := bitsToNat_natEnc q
      cases hne : natEnc q with
      | nil => simp [hne] at hq; simp [← hq]
      | cons b t =>
        rw [hne, bitsToNat_cons] at hq
        cases b <;> simp [← hq]
  -- Amortized outer loop over `remL` remaining digits
  have houterLoop : ∀ (remL j : ℕ) (doneI : Bool) (ks : List Bool),
      j + remL = L →
      (doneI = true → (natEnc I).drop (j * R4) = []) →
      bitsToNat ks = carryDigitSum R4 j I →
      ks.length ≤ R4 + j →
      ∃ (doneEnd : Bool) (ksEnd : List Bool),
        bitsToNat ksEnd = carryDigitSum R4 L I ∧
        ksEnd.length ≤ R4 + L ∧
        RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) cdOuterStep)
          ⟨(none, none, decide (0 < remL), (doneI, false)), fun k => match k with
            | .kIn => remIBits doneI ((natEnc I).drop (j * R4)) tailE
            | .kR4 => List.replicate R4 false
            | .kLen => List.replicate remL false
            | .kSum => ks
            | .kPar => (carryParities R4 j I).reverse
            | _ => []⟩
          (30 * remL * (R4 + 1) + 6 * ks.count true + 1) 0 B
          ⟨(none, none, false, (doneEnd, false)), fun k => match k with
            | .kIn => remIBits doneEnd ((natEnc I).drop (L * R4)) tailE
            | .kR4 => List.replicate R4 false
            | .kSum => ksEnd
            | .kPar => (carryParities R4 L I).reverse
            | _ => []⟩ := by
    intro remL
    induction remL with
    | zero =>
      intro j doneI ks hjl _ hks hlen
      have hjL : j = L := by omega
      subst hjL
      refine ⟨doneI, ks, hks, hlen, ?_⟩
      have hws : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI, false)), fun k => match k with
          | .kIn => remIBits doneI ((natEnc I).drop (j * R4)) tailE
          | .kR4 => List.replicate R4 false
          | .kLen => List.replicate 0 false
          | .kSum => ks
          | .kPar => (carryParities R4 j I).reverse
          | _ => []⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [List.length_replicate, List.length_nil, List.length_reverse,
          carryParities, List.length_map, List.length_range, add_zero]; dsimp only [B]; omega
      refine runsWithin_congr_end
        ((RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.1) rfl).mono (by omega) le_rfl hws) ?_
      refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
      funext k; cases k <;> simp
    | succ m ih =>
      intro j doneI ks hjl hdone hks hlen
      set bs := (natEnc I).drop (j * R4)
      set par := (carryParities R4 j I).reverse
      have hparLen : par.length = j := by simp [par, carryParities]
      let stk0 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI bs tailE | .kR4 => List.replicate R4 false
        | .kLen => List.replicate (m + 1) false | .kSum => ks | .kPar => par | _ => []
      let stk1 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI bs tailE | .kR4 => List.replicate R4 false
        | .kLen => List.replicate m false | .kSum => ks | .kPar => par | _ => []
      have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, false)), stk0⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk0, List.length_replicate, List.length_nil, hparLen, add_zero]
        dsimp only [B]; omega
      have hws1 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (doneI, false)), stk1⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk1, List.length_replicate, List.length_nil, hparLen, add_zero]
        dsimp only [B]; omega
      have hpop : cdPopLenInit.run ⟨(none, none, true, (doneI, false)), stk0⟩ = ⟨(none, none, true, (doneI, false)), stk1⟩ := by
        dsimp only [cdPopLenInit, Action.run, stk0]
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [stk1, Function.update, List.replicate_succ]
      have rPop : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdPopLenInit)
          ⟨(none, none, true, (doneI, false)), stk0⟩ 1 0 B ⟨(none, none, true, (doneI, false)), stk1⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdPopLenInit _ hws0 (hpop ▸ hws1)) hpop
      -- Inner digitStep loop
      let res := addDigitLoop R4 bs ks false
      let doneI' := doneI || decide (bs.length < R4)
      let parAfterDigit := if 0 = 0 ∧ 0 < R4 then (bs.head?.getD false) :: par else par
      have hresLen : res.1.length = R4 ∧ res.2.1 = ks.drop R4 := addDigitLoop_length R4 bs ks false
      have rDig := cdDigitLoop_spec tailE B R4 0 doneI false bs ks [] par (List.replicate m false) hdone
        (by simp only [List.length_replicate, List.length_nil, hparLen, ↓reduceIte, add_zero]; dsimp only [B]; omega)
      -- fixZeroPar
      have hparNext : (if R4 = 0 then false else bs.head?.getD false) :: par = (carryParities R4 (j + 1) I).reverse := by
        rw [hparVal j]
        simp only [par, carryParities, List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      let stk2 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI' (bs.drop R4) tailE | .kR4 => []
        | .kLen => List.replicate m false | .kCnt => List.replicate R4 false
        | .kSum => res.2.1 | .kSumTmp => res.1.reverse | .kPar => parAfterDigit | _ => []
      let stk3 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI' (bs.drop R4) tailE | .kR4 => []
        | .kLen => List.replicate m false | .kCnt => List.replicate R4 false
        | .kSum => res.2.1 | .kSumTmp => res.1.reverse | .kPar => (carryParities R4 (j + 1) I).reverse | _ => []
      have hfixRun : cdFixZeroPar.run ⟨(none, none, false, (doneI', res.2.2)), stk2⟩ =
          ⟨(none, none, false, (doneI', res.2.2)), stk3⟩ := by
        cases hR : R4 with
        | zero =>
          dsimp only [cdFixZeroPar, Action.run, stk2]
          simp only [hR, List.replicate_zero, List.head?_nil, Option.isNone_none]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | kPar => dsimp only [stk3, parAfterDigit]; rw [← hparNext]; simp [Function.update, hR]
          | _ => simp [stk3, Function.update, hR]
        | succ r =>
          dsimp only [cdFixZeroPar, Action.run, stk2]
          simp only [hR, List.replicate_succ, List.head?_cons, Option.isNone_some]
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k with
          | kPar => dsimp only [stk3, parAfterDigit]; rw [← hparNext]; simp [hR]
          | kCnt => simp [stk3, hR, List.replicate_succ]
          | _ => simp [stk3, hR]
      have hws2 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI', res.2.2)), stk2⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk2, List.length_nil, List.length_replicate, List.length_reverse,
          hresLen.1, hresLen.2, List.length_drop, add_zero, zero_add]
        have hpa : parAfterDigit.length ≤ j + 1 := by dsimp only [parAfterDigit]; split_ifs <;> simp [hparLen]
        dsimp only [B]; omega
      have hws3 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI', res.2.2)), stk3⟩ : CDStore) ≤ B := by
        rw [cd_storeWorkSpace]; simp only [stk3, List.length_nil, List.length_replicate, List.length_reverse,
          hresLen.1, hresLen.2, List.length_drop, carryParities, List.length_map, List.length_range, add_zero, zero_add]
        dsimp only [B]; omega
      have rFix : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdFixZeroPar)
          ⟨(none, none, false, (doneI', res.2.2)), stk2⟩ 1 0 B ⟨(none, none, false, (doneI', res.2.2)), stk3⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdFixZeroPar _ hws2 (hfixRun ▸ hws3)) hfixRun
      -- Carry propagation loop + transfer kSumTmp -> kSum
      let ks' := addDigit R4 bs ks
      let cSteps := addDigitCarrySteps R4 bs ks
      let sumAfter := if res.2.2 then incSuffix res.2.1 else res.2.1
      let sumTmpAfter := if res.2.2 then (incPrefix res.2.1).reverse ++ res.1.reverse else res.1.reverse
      let stk4 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI' (bs.drop R4) tailE | .kR4 => []
        | .kLen => List.replicate m false | .kCnt => List.replicate R4 false
        | .kSum => sumAfter | .kSumTmp => sumTmpAfter | .kPar => (carryParities R4 (j + 1) I).reverse | _ => []
      have rCarry : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.2.2) (.act cdCarryStep))
          ⟨(none, none, false, (doneI', res.2.2)), stk3⟩ (2 * cSteps + 3) 0 B
          ⟨(none, none, false, (doneI', false)), stk4⟩ := by
        cases hc : res.2.2 with
        | false =>
          have hc0 : cSteps = 0 := by simp [cSteps, addDigitCarrySteps, res, hc]
          have hws3' : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI', false)), stk3⟩ : CDStore) ≤ B := by
            simpa [hc] using hws3
          refine runsWithin_congr_end
            ((RunsWithin.loop_false (f := fun v : Genσ (Bool × Bool) => v.2.2.2.2) rfl).mono (by omega) le_rfl hws3') ?_
          refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
          funext k; cases k <;> simp [stk3, stk4, sumAfter, sumTmpAfter, hc]
        | true =>
          have hcs : cSteps = incSteps res.2.1 := by simp [cSteps, addDigitCarrySteps, res, hc]
          have hBcarry : R4 + (List.replicate m false).length + res.2.1.length + res.1.reverse.length +
              (carryParities R4 (j + 1) I).reverse.length + 1 ≤ B := by
            simp only [List.length_replicate, List.length_reverse, hresLen.1, hresLen.2, List.length_drop,
              carryParities, List.length_map, List.length_range]
            dsimp only [B]; omega
          have rC := cdCarryLoop_spec R4 B res.2.1 res.1.reverse (carryParities R4 (j + 1) I).reverse
            (List.replicate m false) doneI' (remIBits doneI' (bs.drop R4) tailE) hBcarry
          refine runsWithin_congr_end (runsWithin_congr_start (rC.mono (by omega) le_rfl le_rfl) ?_) ?_
          · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
          · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [stk4, sumAfter, sumTmpAfter, hc]
      have hsumTmpLen : sumTmpAfter.length ≤ R4 + cSteps + 1 := by
        dsimp only [sumTmpAfter, cSteps, addDigitCarrySteps]
        change (if res.2.2 then (incPrefix res.2.1).reverse ++ res.1.reverse else res.1.reverse).length ≤
          R4 + (if res.2.2 then incSteps res.2.1 else 0) + 1
        cases res.2.2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse, hresLen.1]; omega
        | true => simp only [↓reduceIte, List.length_append, List.length_reverse, incPrefix_length, hresLen.1]; omega
      have hsumRec : sumTmpAfter.reverse ++ sumAfter = ks' := by
        dsimp only [sumTmpAfter, sumAfter, ks', addDigit]
        change (if res.2.2 then (incPrefix res.2.1).reverse ++ res.1.reverse else res.1.reverse).reverse ++
          (if res.2.2 then incSuffix res.2.1 else res.2.1) =
          res.1 ++ if res.2.2 then incBits res.2.1 else res.2.1
        cases res.2.2 with
        | false => simp
        | true => simp [List.append_assoc, incPrefix_append_incSuffix]
      let stk5 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI' (bs.drop R4) tailE | .kR4 => []
        | .kLen => List.replicate m false | .kCnt => List.replicate R4 false
        | .kSum => ks' | .kSumTmp => [] | .kPar => (carryParities R4 (j + 1) I).reverse | _ => []
      have rTrSum : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
          (transferMapStackProg CDK.kSumTmp CDK.kSum _root_.id genSl)
          ⟨(none, none, false, (doneI', false)), stk4⟩ (2 * R4 + 2 * cSteps + 4) 0 B
          ⟨(none, none, false, (doneI', false)), stk5⟩ := by
        have hr := transferMapStackProg_spec (k₀ := CDK.kIn) (k₁ := CDK.kOut) (body := fun _ => cdProg)
          CDK.kSumTmp CDK.kSum (by decide) _root_.id genSl ⟨(none, none, false, (doneI', false)), stk4⟩
        have hcond : (CDK.kSumTmp ≠ CDK.kIn ∧ CDK.kSumTmp ≠ CDK.kOut) ∨ CDK.kSum = CDK.kIn ∨ CDK.kSum = CDK.kOut :=
          .inl ⟨by decide, by decide⟩
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp only [stk4]; omega) le_rfl rCarry.end_le_space) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [stk4, stk5, Function.update, hsumRec]
      let stk6 : CDK → List Bool := fun k => match k with
        | .kIn => remIBits doneI' (bs.drop R4) tailE | .kR4 => List.replicate R4 false
        | .kLen => List.replicate m false | .kCnt => []
        | .kSum => ks' | .kSumTmp => [] | .kPar => (carryParities R4 (j + 1) I).reverse | _ => []
      have rTrR4 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
          (transferMapStackProg CDK.kCnt CDK.kR4 _root_.id genSl)
          ⟨(none, none, false, (doneI', false)), stk5⟩ (2 * R4 + 2) 0 B
          ⟨(none, none, false, (doneI', false)), stk6⟩ := by
        have hr := transferMapStackProg_spec (k₀ := CDK.kIn) (k₁ := CDK.kOut) (body := fun _ => cdProg)
          CDK.kCnt CDK.kR4 (by decide) _root_.id genSl ⟨(none, none, false, (doneI', false)), stk5⟩
        have hcond : (CDK.kCnt ≠ CDK.kIn ∧ CDK.kCnt ≠ CDK.kOut) ∨ CDK.kR4 = CDK.kIn ∨ CDK.kR4 = CDK.kOut :=
          .inl ⟨by decide, by decide⟩
        simp only [hcond, ↓reduceIte, add_zero] at hr
        refine runsWithin_congr_end (hr.mono (by simp only [stk5, List.length_replicate]; omega) le_rfl rTrSum.end_le_space) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [stk5, stk6, Function.update, List.reverse_replicate]
      have hchkRun : cdChkLen.run ⟨(none, none, false, (doneI', false)), stk6⟩ =
          ⟨(none, none, decide (0 < m), (doneI', false)), stk6⟩ := by
        dsimp only [cdChkLen, Action.run, stk6]
        cases m <;> rfl
      have hws6 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (doneI', false)), stk6⟩ : CDStore) ≤ B :=
        rTrR4.end_le_space
      have hws6' : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, decide (0 < m), (doneI', false)), stk6⟩ : CDStore) ≤ B := by
        rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (doneI', false))]; exact hws6
      have rChk : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdChkLen)
          ⟨(none, none, false, (doneI', false)), stk6⟩ 1 0 B
          ⟨(none, none, decide (0 < m), (doneI', false)), stk6⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdChkLen _ hws6 (hchkRun ▸ hws6')) hchkRun
      have rBody : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) cdOuterStep
          ⟨(none, none, true, (doneI, false)), stk0⟩ (6 * R4 + 4 * cSteps + 15) 0 B
          ⟨(none, none, decide (0 < m), (doneI', false)), stk6⟩ := by
        have rDig' : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdDigitStep))
            ⟨(none, none, true, (doneI, false)), stk1⟩ (2 * R4 + 3) 0 B
            ⟨(none, none, false, (doneI', res.2.2)), stk2⟩ := by
          refine runsWithin_congr_end (runsWithin_congr_start rDig ?_) ?_
          · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> rfl
          · refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩; funext k; cases k <;> simp [stk2, res, doneI', parAfterDigit]
        exact (runsWithin_seq_same rPop (runsWithin_seq_same rDig' (runsWithin_seq_same rFix
          (runsWithin_seq_same rCarry (runsWithin_seq_same rTrSum (runsWithin_seq_same rTrR4 rChk)))))).mono
          (by omega) le_rfl le_rfl
      -- Inductive call on `m` remaining digits
      have hdropNext : bs.drop R4 = (natEnc I).drop ((j + 1) * R4) := by
        simp only [bs, List.drop_drop, show j * R4 + R4 = (j + 1) * R4 by ring]
      have hdone' : doneI' = true → (natEnc I).drop ((j + 1) * R4) = [] := by
        intro h; rw [← hdropNext]
        simp only [doneI', Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h1 | h2
        · rw [hdone h1]; exact List.drop_nil
        · exact List.drop_eq_nil_of_le (Nat.le_of_lt h2)
      have hks' : bitsToNat ks' = carryDigitSum R4 (j + 1) I := by
        rw [bitsToNat_addDigit, hdigitVal j, hks]
        unfold carryDigitSum; rw [Finset.sum_range_succ, add_comm]
      have hlen' : ks'.length ≤ R4 + (j + 1) := by
        have : ks'.length ≤ max ks.length R4 + 1 := addDigit_length_le R4 bs ks; omega
      obtain ⟨doneEnd, ksEnd, hEndSum, hEndLen, rNext⟩ := ih (j + 1) doneI' ks' (by omega) hdone' hks' hlen'
      have rNext' : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) cdOuterStep)
          ⟨(none, none, decide (0 < m), (doneI', false)), stk6⟩ (30 * m * (R4 + 1) + 6 * ks'.count true + 1) 0 B
          ⟨(none, none, false, (doneEnd, false)), fun k => match k with
            | .kIn => remIBits doneEnd ((natEnc I).drop (L * R4)) tailE
            | .kR4 => List.replicate R4 false
            | .kSum => ksEnd
            | .kPar => (carryParities R4 L I).reverse
            | _ => []⟩ := by
        refine runsWithin_congr_start rNext ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [stk6, hdropNext]
      have hpot := addDigit_potential_le R4 bs ks
      have htime : 6 * R4 + 4 * cSteps + 15 + (30 * m * (R4 + 1) + 6 * ks'.count true + 1) + 1 ≤
          30 * (m + 1) * (R4 + 1) + 6 * ks.count true + 1 := by
        change cSteps + ks'.count true ≤ ks.count true + R4 + 1 at hpot
        have hstep : 30 * (m + 1) * (R4 + 1) = 30 * m * (R4 + 1) + 30 * R4 + 30 := by ring
        omega
      refine ⟨doneEnd, ksEnd, hEndSum, hEndLen, ?_⟩
      refine (RunsWithin.loop_true (f := fun v => v.2.2.1) rfl rBody rNext').mono htime (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)
  -- Now chain Stages 1–5 from initial store to final store!
  let tailI : List Bool := doubleBits (natEnc I) ++ true :: false :: tailE
  let tailL : List Bool := doubleBits (natEnc L) ++ [true, false] ++ tailI
  let initIn : List Bool := carryDetectInEnc (R4, (L, (I, E)))
  have hInitIn : initIn = doubleBits (natEnc R4) ++ [true, false] ++ tailL := by
    simp only [initIn, pairBitEnc, nat2Enc, tailL, tailI, tailE, List.append_assoc, List.cons_append, List.nil_append]
  -- Stage 1a: parse R4
  let stk0 : CDK → List Bool := fun k => match k with | .kIn => initIn | _ => []
  have hws0 : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (false, false)), stk0⟩ : CDStore) ≤ B := by
    rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, add_zero]; omega
  have rSet1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdSetT)
      ⟨(none, none, false, (false, false)), stk0⟩ 1 0 B ⟨(none, none, true, (false, false)), stk0⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdSetT _ hws0
      (by rw [cd_storeWorkSpace]; simp only [stk0, cdSetT, Action.run, List.length_nil, add_zero]; omega)) rfl
  let stk1a : CDK → List Bool := fun k => match k with | .kIn => tailL | .kTmp => (natEnc R4).reverse | _ => []
  have rPop1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act (popDelimStep CDK.kIn CDK.kTmp)))
      ⟨(none, none, true, (false, false)), stk0⟩ (2 * (natEnc R4).length + 3) 0 B
      ⟨(none, none, false, (false, false)), stk1a⟩ := by
    have hr := popDelimLoop_spec CDK.kIn CDK.kOut CDK.kIn CDK.kTmp (by decide) (fun _ => cdProg)
      (false, false) stk0 (natEnc R4) tailL [] hInitIn rfl B
      (by rw [cd_storeWorkSpace]; simp only [stk0, List.length_nil, add_zero]; dsimp only [B]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk0, stk1a, Function.update]
  let stk1b : CDK → List Bool := fun k => match k with | .kIn => tailL | .kR4 => List.replicate R4 false | _ => []
  have rB2u1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (b2uProg CDK.kTmp CDK.kR4 CDK.kCnt)
      ⟨(none, none, false, (false, false)), stk1a⟩ (24 * R4 + 14 * (natEnc R4).length + 4) 0 B
      ⟨(none, none, false, (false, false)), stk1b⟩ := by
    have hr := b2uProg_spec CDK.kIn CDK.kOut CDK.kTmp CDK.kR4 CDK.kCnt
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => cdProg) (false, false) stk1a (natEnc R4).reverse rfl rfl rfl B
      (by rw [cd_storeWorkSpace]; simp only [stk1a, List.length_nil, List.length_reverse, List.reverse_reverse,
            bitsToNat_natEnc, add_zero, zero_add]; dsimp only [B]; omega)
    simp only [List.reverse_reverse, bitsToNat_natEnc, List.length_reverse] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk1a, stk1b, Function.update]
  -- Stage 1b: parse L
  have rSet2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdSetT)
      ⟨(none, none, false, (false, false)), stk1b⟩ 1 0 B ⟨(none, none, true, (false, false)), stk1b⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdSetT _ rB2u1.end_le_space
      (by rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (false, false))]; exact rB2u1.end_le_space)) rfl
  let stk2a : CDK → List Bool := fun k => match k with
    | .kIn => tailI | .kR4 => List.replicate R4 false | .kTmp => (natEnc L).reverse | _ => []
  have rPop2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act (popDelimStep CDK.kIn CDK.kTmp)))
      ⟨(none, none, true, (false, false)), stk1b⟩ (2 * (natEnc L).length + 3) 0 B
      ⟨(none, none, false, (false, false)), stk2a⟩ := by
    have hr := popDelimLoop_spec CDK.kIn CDK.kOut CDK.kIn CDK.kTmp (by decide) (fun _ => cdProg)
      (false, false) stk1b (natEnc L) tailI [] rfl rfl B
      (by rw [cd_storeWorkSpace]; simp only [stk1b, List.length_replicate, List.length_nil, add_zero]; dsimp only [B]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk1b, stk2a, Function.update]
  let stk2b : CDK → List Bool := fun k => match k with
    | .kIn => remIBits false ((natEnc I).drop (0 * R4)) tailE | .kR4 => List.replicate R4 false
    | .kLen => List.replicate L false | _ => []
  have rB2u2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (b2uProg CDK.kTmp CDK.kLen CDK.kCnt)
      ⟨(none, none, false, (false, false)), stk2a⟩ (24 * L + 14 * (natEnc L).length + 4) 0 B
      ⟨(none, none, false, (false, false)), stk2b⟩ := by
    have hr := b2uProg_spec CDK.kIn CDK.kOut CDK.kTmp CDK.kLen CDK.kCnt
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => cdProg) (false, false) stk2a (natEnc L).reverse rfl rfl rfl B
      (by rw [cd_storeWorkSpace]; simp only [stk2a, List.length_replicate, List.length_nil, List.length_reverse,
            List.reverse_reverse, bitsToNat_natEnc, add_zero]; dsimp only [B]; omega)
    simp only [List.reverse_reverse, bitsToNat_natEnc, List.length_reverse] at hr
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk2a, stk2b, Function.update, remIBits, tailI]
  -- Stage 2: process L digits of width R4
  have hchk0 : cdChkLen.run ⟨(none, none, false, (false, false)), stk2b⟩ =
      ⟨(none, none, decide (0 < L), (false, false)), stk2b⟩ := by
    dsimp only [cdChkLen, Action.run, stk2b]; cases L <;> rfl
  have rChk0 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdChkLen)
      ⟨(none, none, false, (false, false)), stk2b⟩ 1 0 B
      ⟨(none, none, decide (0 < L), (false, false)), stk2b⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdChkLen _ rB2u2.end_le_space
      (by rw [hchk0, storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (false, false))]; exact rB2u2.end_le_space)) hchk0
  obtain ⟨doneEnd, ksEnd, hEndSum, hEndLen, rOuter⟩ := houterLoop L 0 false [] (by omega) (by intro h; cases h)
    (by simp [carryDigitSum]) (by simp)
  have rOuter' : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) cdOuterStep)
      ⟨(none, none, decide (0 < L), (false, false)), stk2b⟩ (30 * L * (R4 + 1) + 1) 0 B
      ⟨(none, none, false, (doneEnd, false)), fun k => match k with
        | .kIn => remIBits doneEnd ((natEnc I).drop (L * R4)) tailE
        | .kR4 => List.replicate R4 false
        | .kSum => ksEnd
        | .kPar => (carryParities R4 L I).reverse
        | _ => []⟩ := by
    refine runsWithin_congr_start (rOuter.mono (by simp only [List.count_nil, mul_zero, add_zero]; omega) le_rfl le_rfl) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk2b, carryParities]
  -- Stage 3: skip remaining I bits if needed, drain kR4
  let stk3a : CDK → List Bool := fun k => match k with
    | .kIn => remIBits doneEnd ((natEnc I).drop (L * R4)) tailE
    | .kR4 => List.replicate R4 false
    | .kSum => ksEnd
    | .kPar => (carryParities R4 L I).reverse
    | _ => []
  let stk3b : CDK → List Bool := fun k => match k with
    | .kIn => tailE | .kR4 => List.replicate R4 false
    | .kSum => ksEnd | .kPar => (carryParities R4 L I).reverse | _ => []
  have rSkip : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
      (.cond (fun v => !v.2.2.2.1)
        (.seq (.act cdSetT) (.loop (fun v => v.2.2.1) (.act (skipDelimStep CDK.kIn))))
        (.act (.load (fun v => (none, none, false, v.2.2.2)) .done)))
      ⟨(none, none, false, (doneEnd, false)), stk3a⟩ (2 * (natEnc I).length + 6) 0 B
      ⟨(none, none, false, (doneEnd, false)), stk3b⟩ := by
    cases hd : doneEnd with
    | true =>
      have hws : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (true, false)), stk3a⟩ : CDStore) ≤ B := by
        dsimp only [stk3a]; simpa [hd] using rOuter'.end_le_space
      have rId : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
          (.act (.load (fun v => (none, none, false, v.2.2.2)) .done))
          ⟨(none, none, false, (true, false)), stk3a⟩ 1 0 B ⟨(none, none, false, (true, false)), stk3b⟩ := by
        refine runsWithin_congr_end (RunsWithin.act_le _ _ hws hws) ?_
        refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
        funext k; cases k <;> simp [stk3a, stk3b, remIBits, hd]
      exact (RunsWithin.cond_false rfl rId).mono (by omega) le_rfl le_rfl
    | false =>
      have hws : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (false, false)), stk3a⟩ : CDStore) ≤ B := by
        dsimp only [stk3a]; simpa [hd] using rOuter'.end_le_space
      have hwsT : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, true, (false, false)), stk3a⟩ : CDStore) ≤ B := by
        rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (false, false))]; exact hws
      have rS : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdSetT)
          ⟨(none, none, false, (false, false)), stk3a⟩ 1 0 B ⟨(none, none, true, (false, false)), stk3a⟩ :=
        runsWithin_congr_end (RunsWithin.act_le cdSetT _ hws hwsT) rfl
      have rSk := skipDelimLoop_spec CDK.kIn CDK.kOut CDK.kIn (fun _ => cdProg) (false, false) stk3a
        ((natEnc I).drop (L * R4)) tailE (by simp [stk3a, remIBits, hd]) B hwsT
      have rSk' : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
          (.loop (fun v => v.2.2.1) (.act (skipDelimStep CDK.kIn)))
          ⟨(none, none, true, (false, false)), stk3a⟩ (2 * (natEnc I).length + 3) 0 B
          ⟨(none, none, false, (false, false)), stk3b⟩ := by
        refine runsWithin_congr_end (rSk.mono (by simp only [List.length_drop]; omega) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
        funext k; cases k <;> simp [stk3a, stk3b, Function.update]
      exact (RunsWithin.cond_true rfl (rS.seq rSk')).mono (by omega) (by simp) (by simp)
  have rSet3 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdSetT)
      ⟨(none, none, false, (doneEnd, false)), stk3b⟩ 1 0 B ⟨(none, none, true, (doneEnd, false)), stk3b⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdSetT _ rSkip.end_le_space
      (by rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (doneEnd, false))]; exact rSkip.end_le_space)) rfl
  let stk3c : CDK → List Bool := fun k => match k with
    | .kIn => tailE | .kSum => ksEnd | .kPar => (carryParities R4 L I).reverse | _ => []
  have rDrain : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act (drainStep CDK.kR4)))
      ⟨(none, none, true, (doneEnd, false)), stk3b⟩ (2 * R4 + 3) 0 B
      ⟨(none, none, false, (doneEnd, false)), stk3c⟩ := by
    have hr := drainLoop_spec CDK.kIn CDK.kOut CDK.kR4 (fun _ => cdProg) none (doneEnd, false) stk3b
      (List.replicate R4 false) rfl B rSet3.end_le_space
    refine runsWithin_congr_end (hr.mono (by simp only [List.length_replicate]; omega) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk3b, stk3c, Function.update]
  -- Stage 4: canonicalize kSum -> natEnc (carryDigitSum R4 L I) and compare with tailE = natEnc E
  let stk4a : CDK → List Bool := fun k => match k with
    | .kIn => tailE | .kSumTmp => ksEnd.reverse | .kPar => (carryParities R4 L I).reverse | _ => []
  have rTr1 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
      (transferMapStackProg CDK.kSum CDK.kSumTmp _root_.id genSl)
      ⟨(none, none, false, (doneEnd, false)), stk3c⟩ (2 * (R4 + L) + 2) 0 B
      ⟨(none, none, false, (doneEnd, false)), stk4a⟩ := by
    have hr := transferMapStackProg_spec (k₀ := CDK.kIn) (k₁ := CDK.kOut) (body := fun _ => cdProg)
      CDK.kSum CDK.kSumTmp (by decide) _root_.id genSl ⟨(none, none, false, (doneEnd, false)), stk3c⟩
    have hcond : (CDK.kSum ≠ CDK.kIn ∧ CDK.kSum ≠ CDK.kOut) ∨ CDK.kSumTmp = CDK.kIn ∨ CDK.kSumTmp = CDK.kOut :=
      .inl ⟨by decide, by decide⟩
    simp only [hcond, ↓reduceIte, add_zero] at hr
    refine runsWithin_congr_end (hr.mono (by simp only [stk3c]; omega) le_rfl rDrain.end_le_space) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk3c, stk4a, Function.update]
  have rSet4 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdSetT)
      ⟨(none, none, false, (doneEnd, false)), stk4a⟩ 1 0 B ⟨(none, none, true, (doneEnd, false)), stk4a⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdSetT _ rTr1.end_le_space
      (by rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (doneEnd, false))]; exact rTr1.end_le_space)) rfl
  let stk4b : CDK → List Bool := fun k => match k with
    | .kIn => tailE | .kSumTmp => stripLeadingFalse ksEnd.reverse | .kPar => (carryParities R4 L I).reverse | _ => []
  have rStrip : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act (stripLeadStep CDK.kSumTmp)))
      ⟨(none, none, true, (doneEnd, false)), stk4a⟩ (2 * (R4 + L) + 3) 0 B
      ⟨(none, none, false, (doneEnd, false)), stk4b⟩ := by
    have hr := stripLeadLoop_spec CDK.kIn CDK.kOut CDK.kSumTmp (fun _ => cdProg) (doneEnd, false) stk4a
      ksEnd.reverse rfl B rSet4.end_le_space
    refine runsWithin_congr_end (hr.mono (by simp only [List.length_reverse]; omega) le_rfl le_rfl) ((Store.mk.injEq ..).mpr ⟨rfl, ?_⟩)
    funext k; cases k <;> simp [stk4a, stk4b, Function.update]
  have hcanon : (stripLeadingFalse ksEnd.reverse).reverse = natEnc (carryDigitSum R4 L I) := by
    rw [stripLeadingFalse_reverse, ← natEnc_bitsToNat, hEndSum]
  let stk4c : CDK → List Bool := fun k => match k with
    | .kIn => tailE | .kSum => natEnc (carryDigitSum R4 L I) | .kPar => (carryParities R4 L I).reverse | _ => []
  have rTr2 : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
      (transferMapStackProg CDK.kSumTmp CDK.kSum _root_.id genSl)
      ⟨(none, none, false, (doneEnd, false)), stk4b⟩ (2 * (R4 + L) + 2) 0 B
      ⟨(none, none, false, (doneEnd, false)), stk4c⟩ := by
    have hr := transferMapStackProg_spec (k₀ := CDK.kIn) (k₁ := CDK.kOut) (body := fun _ => cdProg)
      CDK.kSumTmp CDK.kSum (by decide) _root_.id genSl ⟨(none, none, false, (doneEnd, false)), stk4b⟩
    have hcond : (CDK.kSumTmp ≠ CDK.kIn ∧ CDK.kSumTmp ≠ CDK.kOut) ∨ CDK.kSum = CDK.kIn ∨ CDK.kSum = CDK.kOut :=
      .inl ⟨by decide, by decide⟩
    simp only [hcond, ↓reduceIte, add_zero] at hr
    have hlenS : (stripLeadingFalse ksEnd.reverse).length ≤ R4 + L :=
      le_trans (stripLeadingFalse_length_le _) (by simpa using hEndLen)
    refine runsWithin_congr_end (hr.mono (by simp only [stk4b]; omega) le_rfl rStrip.end_le_space) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk4b, stk4c, Function.update, hcanon]
  have rCmpInit : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdCmpInit)
      ⟨(none, none, false, (doneEnd, false)), stk4c⟩ 1 0 B ⟨(none, none, true, (doneEnd, false)), stk4c⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdCmpInit _ rTr2.end_le_space
      (by rw [storeWorkSpace_var CDK.kIn CDK.kOut _ (none, none, false, (doneEnd, false))]; exact rTr2.end_le_space)) rfl
  have hsumEncLen : (natEnc (carryDigitSum R4 L I)).length ≤ R4 + L := by
    rw [← hcanon, List.length_reverse]
    exact le_trans (stripLeadingFalse_length_le _) (by simpa using hEndLen)
  have hcmpNe : decide (natEnc (carryDigitSum R4 L I) ≠ natEnc E) = decide (carryDigitSum R4 L I ≠ E) := by
    have hinj : natEnc (carryDigitSum R4 L I) = natEnc E ↔ carryDigitSum R4 L I = E :=
      ⟨fun h => by have := congrArg bitsToNat h; simpa [bitsToNat_natEnc] using this, congrArg natEnc⟩
    by_cases h : carryDigitSum R4 L I = E <;> simp [h, hinj]
  let overflow : Bool := decide (carryDigitSum R4 L I ≠ E)
  let stk4d : CDK → List Bool := fun k => match k with | .kPar => (carryParities R4 L I).reverse | _ => []
  have rCmp : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.loop (fun v => v.2.2.1) (.act cdCmpStep))
      ⟨(none, none, true, (doneEnd, false)), stk4c⟩ (2 * (R4 + L + (natEnc E).length) + 3) 0 B
      ⟨(none, none, false, (doneEnd, overflow)), stk4d⟩ := by
    have hr := cdCmpLoop_spec B (R4 + L + (natEnc E).length) (natEnc (carryDigitSum R4 L I)) tailE false doneEnd
      (carryParities R4 L I).reverse (by dsimp only [tailE]; omega)
      (by simp only [List.length_reverse, carryParities, List.length_map, List.length_range]; dsimp only [B]; omega)
    refine runsWithin_congr_end hr ((Store.mk.injEq ..).mpr ⟨by simp [overflow, tailE, hcmpNe], rfl⟩)
  -- Stage 5: transfer kPar -> kOut and emit header `[false, overflow, true, false]`
  let stk5a : CDK → List Bool := fun k => match k with | .kOut => carryParities R4 L I | _ => []
  have rTrPar : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg)
      (transferMapStackProg CDK.kPar CDK.kOut _root_.id genSl)
      ⟨(none, none, false, (doneEnd, overflow)), stk4d⟩ (2 * L + 2) 0 B
      ⟨(none, none, false, (doneEnd, overflow)), stk5a⟩ := by
    have hr := transferMapStackProg_spec (k₀ := CDK.kIn) (k₁ := CDK.kOut) (body := fun _ => cdProg)
      CDK.kPar CDK.kOut (by decide) _root_.id genSl ⟨(none, none, false, (doneEnd, overflow)), stk4d⟩
    refine runsWithin_congr_end (hr.mono (by simp only [stk4d, List.length_reverse, carryParities, List.length_map, List.length_range]; omega) le_rfl rCmp.end_le_space) ?_
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk4d, stk5a, Function.update]
  let stkFinal : CDK → List Bool := fun k => match k with
    | .kOut => carryDetectOutEnc (carryDetectFn (R4, (L, (I, E)))) | _ => []
  have hEmitRun : cdEmitHeader.run ⟨(none, none, false, (doneEnd, overflow)), stk5a⟩ =
      ⟨(none, none, false, (false, false)), stkFinal⟩ := by
    dsimp only [cdEmitHeader, Action.run, stk5a]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k with
    | kOut =>
      simp [stkFinal, carryDetectOutEnc, carryDetectFn, pairBitEnc, boolBitEnc, doubleBits, overflow, Function.update]
    | _ => simp [stkFinal, Function.update]
  have hwsFinal : storeWorkSpace CDK.kIn CDK.kOut (⟨(none, none, false, (false, false)), stkFinal⟩ : CDStore) ≤ B := by
    rw [cd_storeWorkSpace]; simp only [stkFinal, List.length_nil, add_zero]; omega
  have rEmit : RunsWithin CDK.kIn CDK.kOut (fun _ => cdProg) (.act cdEmitHeader)
      ⟨(none, none, false, (doneEnd, overflow)), stk5a⟩ 1 0 B
      ⟨(none, none, false, (false, false)), stkFinal⟩ :=
    runsWithin_congr_end (RunsWithin.act_le cdEmitHeader _ rTrPar.end_le_space (hEmitRun ▸ hwsFinal)) hEmitRun
  -- Combine all stages without nested `max` trees!
  have rAll := runsWithin_seq_same rSet1 (runsWithin_seq_same rPop1 (runsWithin_seq_same rB2u1
    (runsWithin_seq_same rSet2 (runsWithin_seq_same rPop2 (runsWithin_seq_same rB2u2
    (runsWithin_seq_same rChk0 (runsWithin_seq_same rOuter' (runsWithin_seq_same rSkip
    (runsWithin_seq_same rSet3 (runsWithin_seq_same rDrain (runsWithin_seq_same rTr1
    (runsWithin_seq_same rSet4 (runsWithin_seq_same rStrip (runsWithin_seq_same rTr2
    (runsWithin_seq_same rCmpInit (runsWithin_seq_same rCmp (runsWithin_seq_same rTrPar rEmit)))))))))))))))))
  have hFinalEq : (⟨(none, none, false, (false, false)), stkFinal⟩ : CDStore) =
      initStore CDK.kOut (none, none, false, (false, false))
        (List.map (Equiv.refl Bool) (carryDetectOutEnc (carryDetectFn (R4, (L, (I, E)))))) := by
    simp only [initStore]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stkFinal]
  have hStartEq : initStore CDK.kIn (none, none, false, (false, false))
        (List.map (Equiv.refl Bool) (carryDetectInEnc (R4, (L, (I, E))))) =
      (⟨(none, none, false, (false, false)), stk0⟩ : CDStore) := by
    simp only [initStore]
    refine (Store.mk.injEq ..).mpr ⟨rfl, ?_⟩
    funext k; cases k <;> simp [stk0, initIn]
  rw [hStartEq]
  refine runsWithin_congr_end
    (rAll.mono (cd_time_arith R4 L (natEnc R4).length (natEnc L).length (natEnc I).length (natEnc E).length)
      le_rfl le_rfl) hFinalEq

/-- **Time complexity of `tmCarryDetect` (Paper Lemma 8):**
Runs in `O(L * (R4 + 1) + R4 + L + |I| + |E| + 1)` time — linear in total input bit-length plus
`L * R4`, with amortized `O(1)` carry propagation per bit! -/
theorem tmCarryDetect_timeOf_le (R4 L I E : ℕ) :
    tmCarryDetect.timeOf (R4, (L, (I, E))) ≤
      60 * L * (R4 + 1) +
        40 * (R4 + L + (natEnc R4).length + (natEnc L).length + (natEnc I).length + (natEnc E).length) + 122 :=
  le_rfl

/-- **Space complexity of `tmCarryDetect` (Paper Lemma 8):**
Working space is `O(R4 + L + |R4| + |L| + 1)` (independent of `|I|` and `|E|`), and total space
(including input/output tape sizes) is `O(R4 + L + |R4| + |L| + |I| + |E| + 1)`. -/
theorem tmCarryDetect_spaceOf_le (R4 L I E : ℕ) :
    tmCarryDetect.spaceOf (R4, (L, (I, E))) ≤
      4 * R4 + 4 * L + (natEnc R4).length + (natEnc L).length + 17 +
        (carryDetectInEnc (R4, (L, (I, E)))).length +
        (carryDetectOutEnc (carryDetectFn (R4, (L, (I, E))))).length := by
  change (4 * R4 + 4 * L + (natEnc R4).length + (natEnc L).length + 16) + 0 + 1 +
    (carryDetectInEnc (R4, (L, (I, E)))).length +
    (carryDetectOutEnc (carryDetectFn (R4, (L, (I, E))))).length ≤ _
  omega

/-- **Exactness theorem for `tmCarryDetect` (Paper Lemma 8):**
Directly invokes `PrimeMTM.exact_base_carry_detection`: when `R4 ≥ 1`, `I = ∑_{j < L} C_j · (2^R4)^j`,
and `E = ∑_{j < L} C_j`, the overflow flag emitted by `tmCarryDetect` is `false` if and only if
every coefficient satisfies `C_j < 2^R4`, in which case bit `j` of the emitted parity stream equals
`C_j % 2` identically. -/
theorem tmCarryDetect_spec {R4 L : ℕ} (hR4 : 1 ≤ R4) (C : ℕ → ℕ) :
    let I := ∑ j ∈ Finset.range L, C j * (2 ^ R4) ^ j
    let E := ∑ j ∈ Finset.range L, C j
    let out := carryDetectFn (R4, (L, (I, E)))
    (out.1 = false ↔ ∀ j < L, C j < 2 ^ R4) ∧
    (out.1 = false → ∀ j < L, C j < 2 ^ R4 ∧ out.2[j]? = some (decide (C j % 2 = 1))) :=
  carryDetectFn_exact hR4 C

end PrimeFinTM2.TM2.CompressedConvolution
