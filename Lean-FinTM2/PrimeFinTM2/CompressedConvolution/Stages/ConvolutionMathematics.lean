import PrimeFinTM2.CompressedConvolution.Transform.FixedPointBluesteinTransformAndCarryDetection
import PrimeFinTM2.FiniteFields.BinaryExtensionFieldOperations
import PrimeFinTM2.TapeSubroutines.MatrixTransposition
import PrimeFinTM2.TapeSubroutines.MergeSort
import PrimeFinTM2.TapeSubroutines.SmallPrimeSieve
import PrimeFinTM2.NumberTheory.HarveyQuadraticFormIdentity
import PrimeFinTM2.NumberTheory.SelbergSievePrimeCrowding
import PrimeMTM.BlockConvolution
import PrimeMTM.CarryDetection
import PrimeMTM.DivisorMoments

/-!
# Pure Mathematical Foundations for Compressed Convolutions & Compressed `A`

Provides the complete pure-algebraic, analytic, and combinatorial theory underlying
the files of `SingleConvolution` (Lemma 9 & Remark 4 multi-pair accumulation) and `OddSquarePrimeIndicator.lean`
(Proposition 1 & Remark 4 evaluation of the odd square-prime indicator `A`):

1. **Channel Syndromes & Multi-Pair Discrete Convolutions**:
   - `channelPhi`, `syndromeBit`, `syndromeBlock`, `listConv`, `multiPairConv`, `xorBitLists`.
   - Exact column packing (`packWeightedCol`, `packUnweightedCol`) and block-coefficient
     decompositions (`multiPairBlockCoeff_weighted_sum_eq`,
     `multiPairBlockCoeff_unweighted_sum_eq`, `sum_multiPairBlockCoeff_eq_block_sum`).
2. **Fixed-Point Multi-Pair Horizontal-Compressed Bluestein Exact Recovery**:
   - `fxRoundNat` and `fxRoundNat_exact`.
   - `multiPair_bluestein_round_exact`: connects `bluesteinDFTFixed`, `PrimeMTM.horizontal_compressed_identity`,
     `bluesteinIDFTFixed`, and `fixedPoint_round_exact` to prove exact nonnegative integer recovery
     of `I_{r, t}(k)` and companion `E_r(k)` across arbitrary multi-pair Fourier accumulation.
3. **Stage 4 Carry Certification, Parity Folding & Overflow Witness Bounds**:
   - `stage4FlagsFromCompanion`, `stage4FoldChannel`.
   - Zero-false-negative correctness (`stage4_correct_on_unflagged`) and overflow witness count
     bound (`stage4_overflow_witness_bound`) via `PrimeMTM.exact_base_carry_detection`.
4. **Harvey Odd Square-Prime Decomposition, Interval Partitions, Higher-Power Triples & Markov Bound**:
   - `oddSquarePrimeIndicator`, `higherPowerCount`, `harvey_oddSquarePrime_mod2`.
   - `h12_interval_partition`, `h3_interval_partition`.
   - `tau_overflow_witness_card_le` via `PrimeMTM.sum_tau_sq_le` + Markov's inequality.
   - `sum_inv_prime_le` via `sum_inv_prime_gt_19_le` (`NumberTheory/SelbergSievePrimeCrowding.lean`).
-/

open Finset BigOperators Polynomial Complex Real
open PrimeMTM PrimeFinTM2.TM2.FiniteFields PrimeFinTM2.TM2.TapeSubroutines

namespace PrimeFinTM2.TM2.CompressedConvolution

/-! ## Section 1: Channel Syndromes, List Convolutions, and Column Packing -/

/-- Extended channel weight `φ_t(u)`: for `t < B1` uses table-free `evalChannelPhi`,
and for companion channel `t ≥ B1` returns `true` (`1`). -/
def channelPhi (B1 R2 P_f2 t u : ℕ) : Bool :=
  if t < B1 then evalChannelPhi ((u, t), (R2, P_f2)) else true

lemma channelPhi_companion {B1 R2 P_f2 u : ℕ} :
    channelPhi B1 R2 P_f2 B1 u = true := by
  simp [channelPhi]

/-- Channel-`t` syndrome parity bit of a `W1`-block indicator `v : ℕ → Bool`. -/
def syndromeBit (W1 R2 P_f2 t : ℕ) (v : ℕ → Bool) : Bool :=
  decide ((∑ u ∈ Finset.range W1,
    if v u && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0) % 2 = 1)

/-- Full `B1`-bit syndrome vector of a `W1`-block indicator `v : ℕ → Bool`. -/
def syndromeBlock (W1 B1 R2 P_f2 : ℕ) (v : ℕ → Bool) : List Bool :=
  (List.range B1).map (fun t => syndromeBit W1 R2 P_f2 t v)

lemma syndromeBlock_length (W1 B1 R2 P_f2 : ℕ) (v : ℕ → Bool) :
    (syndromeBlock W1 B1 R2 P_f2 v).length = B1 := by
  simp [syndromeBlock]

lemma syndromeBlock_getElem? {W1 B1 R2 P_f2 t : ℕ} (ht : t < B1) (v : ℕ → Bool) :
    (syndromeBlock W1 B1 R2 P_f2 v)[t]? = some (syndromeBit W1 R2 P_f2 t v) := by
  simp [syndromeBlock, ht]

/-- Pointwise XOR of two bit lists of equal length (generalized via `getD false`). -/
def xorBitLists (xs ys : List Bool) : List Bool :=
  (List.range (max xs.length ys.length)).map (fun i => xor (xs.getD i false) (ys.getD i false))

lemma xorBitLists_length (xs ys : List Bool) :
    (xorBitLists xs ys).length = max xs.length ys.length := by
  simp [xorBitLists]

lemma xorBitLists_getElem? (xs ys : List Bool) {i : ℕ} (hi : i < max xs.length ys.length) :
    (xorBitLists xs ys)[i]? = some (xor (xs.getD i false) (ys.getD i false)) := by
  simp [xorBitLists, hi]

lemma xor_decide_mod2 (a b : ℕ) :
    xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) = decide ((a + b) % 2 = 1) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, Nat.add_mod]

/-- Exact linearity of `syndromeBit` under mod-2 addition of integer multiplicity functions. -/
lemma syndromeBit_sum_mod2 (W1 R2 P_f2 t : ℕ) (f : ℕ → ℕ) :
    syndromeBit W1 R2 P_f2 t (fun u => decide (f u % 2 = 1)) =
      decide ((∑ u ∈ Finset.range W1,
        if evalChannelPhi ((u, t), (R2, P_f2)) then f u else 0) % 2 = 1) := by
  unfold syndromeBit
  congr 1
  have hmod : (∑ u ∈ Finset.range W1,
      if decide (f u % 2 = 1) && evalChannelPhi ((u, t), (R2, P_f2)) then (1 : ℕ) else 0) % 2 =
      (∑ u ∈ Finset.range W1, if evalChannelPhi ((u, t), (R2, P_f2)) then f u else 0) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hφ : evalChannelPhi ((u, t), (R2, P_f2))
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      have h : f u % 2 = 0 ∨ f u % 2 = 1 := by omega
      rcases h with h | h <;> simp [h]
  rw [hmod]

/-- Exact discrete convolution `(xs * ys)[r]` preserving multiplicities. -/
def listConv (xs ys : List ℕ) (r : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (r + 1), xs.count a * ys.count (r - a)

/-- Multi-pair discrete convolution count summed over a list of sparse index pairs. -/
def multiPairConv (pairs : List (List ℕ × List ℕ)) (r : ℕ) : ℕ :=
  (pairs.map (fun p => listConv p.1 p.2 r)).sum

lemma multiPairConv_nil (r : ℕ) : multiPairConv [] r = 0 := rfl

lemma multiPairConv_cons (p : List ℕ × List ℕ) (ps : List (List ℕ × List ℕ)) (r : ℕ) :
    multiPairConv (p :: ps) r = listConv p.1 p.2 r + multiPairConv ps r := rfl

lemma listConv_eq_sum_filter {xs ys : List ℕ} {M r : ℕ}
    (hxs : ∀ a ∈ xs, a < M) (hys : ∀ b ∈ ys, b < M) :
    listConv xs ys r =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        if a + b = r then xs.count a * ys.count b else 0 := by
  unfold listConv
  have hinner : ∀ a : ℕ,
      (∑ b ∈ Finset.range M, if a + b = r then xs.count a * ys.count b else 0) =
        if a ≤ r then xs.count a * ys.count (r - a) else 0 := by
    intro a
    by_cases har : a ≤ r
    · simp only [har, ↓reduceIte]
      by_cases hlt : r - a < M
      · rw [Finset.sum_eq_single (r - a)]
        · simp [Nat.add_sub_of_le har]
        · intro b _ hne; exact ite_eq_right_iff.mpr (fun h => absurd (by omega) hne)
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · rw [Finset.sum_eq_zero]
        · have hc0 : ys.count (r - a) = 0 := List.count_eq_zero.mpr (fun hm => hlt (hys _ hm))
          rw [hc0, mul_zero]
        · intro b hb
          have hb_lt : b < M := Finset.mem_range.mp hb
          exact ite_eq_right_iff.mpr (fun h => absurd (by omega) hlt)
    · simp only [har, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      exact ite_eq_right_iff.mpr (fun h => absurd (by omega) har)
  simp_rw [hinner]
  have hsplit : ∀ a : ℕ, (if a ≤ r then xs.count a * ys.count (r - a) else 0) =
      if a < r + 1 then xs.count a * ys.count (r - a) else 0 := by
    intro a; by_cases h : a ≤ r <;> simp [h]
  simp_rw [hsplit]
  symm
  calc ∑ a ∈ Finset.range M, (if a < r + 1 then xs.count a * ys.count (r - a) else 0)
      = ∑ a ∈ Finset.range (max M (r + 1)),
          (if a < r + 1 then xs.count a * ys.count (r - a) else 0) := by
        refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun a _ hnot => ?_
        have haM : M ≤ a := by simp only [Finset.mem_range] at hnot; omega
        have hc0 : xs.count a = 0 := List.count_eq_zero.mpr (fun hm => by have := hxs a hm; omega)
        simp [hc0]
    _ = ∑ a ∈ Finset.range (r + 1),
          (if a < r + 1 then xs.count a * ys.count (r - a) else 0) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun a _ hnot => ?_
        have har : ¬ (a < r + 1) := by simpa [Finset.mem_range] using hnot
        simp [har]
    _ = ∑ a ∈ Finset.range (r + 1), xs.count a * ys.count (r - a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp [Finset.mem_range.mp ha]

lemma listConv_eq_sum_pairs (xs ys : List ℕ) (r : ℕ) :
    listConv xs ys r =
      ((xs.flatMap fun a => ys.map fun b => if a + b = r then 1 else 0)).sum := by
  have hys_sum : ∀ (x : ℕ) (zs : List ℕ),
      (zs.map fun b => if x + b = r then 1 else 0).sum =
        if x ≤ r then zs.count (r - x) else 0 := by
    intro x zs
    induction zs with
    | nil => simp
    | cons y zs ihz =>
      simp only [List.map_cons, List.sum_cons, ihz, List.count_cons]
      by_cases hxr : x ≤ r
      · simp only [hxr, ↓reduceIte]
        by_cases hxy : x + y = r
        · have hbeq : (y == r - x) = true := by simp; omega
          simp [hxy, hbeq]; omega
        · have hbeq : (y == r - x) = false := by simp; omega
          simp [hxy, hbeq]
      · simp only [hxr, ↓reduceIte]
        have hxy : ¬ (x + y = r) := by omega
        simp [hxy]
  induction xs with
  | nil => simp [listConv]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, ← ih]
    have hcount : ∀ a, (x :: xs).count a = (if x = a then 1 else 0) + xs.count a := by
      intro a; rw [List.count_cons]
      by_cases h : x = a
      · subst h; simp; omega
      · simp [h]
    unfold listConv
    simp_rw [hcount, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [hys_sum x ys]
    by_cases hxr : x ≤ r
    · rw [Finset.sum_eq_single x]
      · simp [hxr]
      · intro a _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hxr]
      · intro a ha
        have ha' : a < r + 1 := Finset.mem_range.mp ha
        have hne : x ≠ a := by omega
        simp [hne]

/-- Weighted base-`2^{R4}` column packing coefficient (Eq. (4.5) of `Paper/main.tex`). -/
def packWeightedCoeff (B2 W3 R4 : ℕ) (xs : List ℕ) (u k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j

/-- Unweighted companion column packing coefficient (replacing `2^{R4 j}` by `1`). -/
def packUnweightedCoeff (B2 W3 : ℕ) (xs : List ℕ) (u k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u)

/-- Length-`P` weighted packed polynomial coefficients for residue column `u`. -/
def packWeightedCol (B2 W3 R4 P : ℕ) (xs : List ℕ) (u : ℕ) : List ℕ :=
  (List.range P).map (packWeightedCoeff B2 W3 R4 xs u)

/-- Length-`P` unweighted companion packed polynomial coefficients for residue column `u`. -/
def packUnweightedCol (B2 W3 P : ℕ) (xs : List ℕ) (u : ℕ) : List ℕ :=
  (List.range P).map (packUnweightedCoeff B2 W3 xs u)

lemma packWeightedCol_length (B2 W3 R4 P : ℕ) (xs : List ℕ) (u : ℕ) :
    (packWeightedCol B2 W3 R4 P xs u).length = P := by
  simp [packWeightedCol]

lemma packUnweightedCol_length (B2 W3 P : ℕ) (xs : List ℕ) (u : ℕ) :
    (packUnweightedCol B2 W3 P xs u).length = P := by
  simp [packUnweightedCol]

lemma packWeightedCol_getD {B2 W3 R4 P : ℕ} (xs : List ℕ) (u k : ℕ) (hk : k < P) :
    (packWeightedCol B2 W3 R4 P xs u).getD k 0 = packWeightedCoeff B2 W3 R4 xs u k := by
  simp [packWeightedCol, List.getD_eq_getElem?_getD, hk]

lemma packUnweightedCol_getD {B2 W3 P : ℕ} (xs : List ℕ) (u k : ℕ) (hk : k < P) :
    (packUnweightedCol B2 W3 P xs u).getD k 0 = packUnweightedCoeff B2 W3 xs u k := by
  simp [packUnweightedCol, List.getD_eq_getElem?_getD, hk]

lemma nodup_count_le_one {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) :
    l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.count_cons]
    by_cases hxa : a = x
    · subst hxa
      have h0 : l.count a = 0 := List.count_eq_zero.mpr h.1
      simp [h0]
    · simp only [beq_iff_eq, hxa, ↓reduceIte, add_zero]
      exact ih h.2

lemma packWeightedCoeff_le_of_nodup {B2 W3 R4 : ℕ} (hR4 : 1 ≤ R4)
    {xs : List ℕ} (hnd : xs.Nodup) (u k : ℕ) :
    packWeightedCoeff B2 W3 R4 xs u k < (2 ^ R4) ^ B2 := by
  unfold packWeightedCoeff
  have hcount : ∀ j, xs.count ((k * B2 + j) * W3 + u) ≤ 1 := fun j =>
    nodup_count_le_one hnd _
  have hbase : 2 ≤ 2 ^ R4 := by
    have : 2 ^ 1 ≤ 2 ^ R4 := Nat.pow_le_pow_right (by decide) hR4
    simpa using this
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 ^ R4) ^ j < (2 ^ R4) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have h2 : 2 * (2 ^ R4) ^ m ≤ 2 ^ R4 * (2 ^ R4) ^ m := Nat.mul_le_mul_right _ hbase
      linarith only [ih, h2]
  calc ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u) * (2 ^ R4) ^ j
      ≤ ∑ j ∈ Finset.range B2, (2 ^ R4) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa using Nat.mul_le_mul_right ((2 ^ R4) ^ j) (hcount j)
    _ < (2 ^ R4) ^ B2 := hgeom B2

lemma packUnweightedCoeff_le_of_nodup {B2 W3 : ℕ}
    {xs : List ℕ} (hnd : xs.Nodup) (u k : ℕ) :
    packUnweightedCoeff B2 W3 xs u k ≤ B2 := by
  unfold packUnweightedCoeff
  calc ∑ j ∈ Finset.range B2, xs.count ((k * B2 + j) * W3 + u)
      ≤ ∑ _j ∈ Finset.range B2, 1 := Finset.sum_le_sum fun j _ => nodup_count_le_one hnd _
    _ = B2 := by simp

/-- Exact per-pair block coefficient `C_{r, t}(k, j)` for `Y`-degree `k`, inner `B2`-shift `j`,
`W1`-subblock quotient `r < 2 Q`, and channel `t ≤ B1`. -/
def pairBlockCoeff (W1 Q B1 B2 R2 P_f2 P : ℕ) (xs ys : List ℕ) (r t k j : ℕ) : ℕ :=
  ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
    if k1 + k2 = k then
      ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
        if j1 + j2 = j then
          ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
            if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                ys.count ((k2 * B2 + j2) * (Q * W1) + v)
            else 0
        else 0
    else 0

/-- Multi-pair sum `C_{r, t}(k, j) = ∑_q C^(q)_{r, t}(k, j)`. -/
def multiPairBlockCoeff (W1 Q B1 B2 R2 P_f2 P : ℕ) (pairs : List (List ℕ × List ℕ))
    (r t k j : ℕ) : ℕ :=
  (pairs.map fun p => pairBlockCoeff W1 Q B1 B2 R2 P_f2 P p.1 p.2 r t k j).sum

lemma pairBlockCoeff_le_companion (W1 Q B1 B2 R2 P_f2 P : ℕ) (xs ys : List ℕ)
    (r t k j : ℕ) :
    pairBlockCoeff W1 Q B1 B2 R2 P_f2 P xs ys r t k j ≤
      pairBlockCoeff W1 Q B1 B2 R2 P_f2 P xs ys r B1 k j := by
  unfold pairBlockCoeff
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
  split_ifs
  · refine Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => ?_
    split_ifs
    · refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      simp only [channelPhi_companion, and_true]
      split_ifs <;> omega
    · exact le_rfl
  · exact le_rfl

lemma multiPairBlockCoeff_le_companion (W1 Q B1 B2 R2 P_f2 P : ℕ)
    (pairs : List (List ℕ × List ℕ)) (r t k j : ℕ) :
    multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j ≤
      multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j := by
  unfold multiPairBlockCoeff
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (pairBlockCoeff_le_companion ..) ih

/-- Exact algebraic expansion of the weighted packed integer `I_{r, t}(k)` in base `2^{R4}`. -/
theorem pairBlockCoeff_weighted_sum_eq (W1 Q B1 B2 R2 P_f2 R4 P : ℕ) (xs ys : List ℕ)
    (r t k : ℕ) :
    ∑ j ∈ Finset.range (2 * B2),
      pairBlockCoeff W1 Q B1 B2 R2 P_f2 P xs ys r t k j * (2 ^ R4) ^ j =
    ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
      if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
        polyMulNatCoeff (packWeightedCol B2 (Q * W1) R4 P xs u)
          (packWeightedCol B2 (Q * W1) R4 P ys v) k
      else 0 := by
  have hinner : ∀ k1 k2 : ℕ,
      (∑ j ∈ Finset.range (2 * B2),
        (∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
          if j1 + j2 = j then
            ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
              if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                  ys.count ((k2 * B2 + j2) * (Q * W1) + v)
              else 0
          else 0) * (2 ^ R4) ^ j) =
      ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
        if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
          packWeightedCoeff B2 (Q * W1) R4 xs u k1 *
            packWeightedCoeff B2 (Q * W1) R4 ys v k2
        else 0 := by
    intro k1 k2
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep1 : ∀ j1 ∈ Finset.range B2,
        (∑ j ∈ Finset.range (2 * B2), ∑ j2 ∈ Finset.range B2,
          (if j1 + j2 = j then
            ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
              if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                  ys.count ((k2 * B2 + j2) * (Q * W1) + v)
              else 0
          else 0) * (2 ^ R4) ^ j) =
        ∑ j2 ∈ Finset.range B2,
          (∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
            if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                ys.count ((k2 * B2 + j2) * (Q * W1) + v)
            else 0) * (2 ^ R4) ^ (j1 + j2) := by
      intro j1 hj1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j2 hj2 => ?_
      have hj1' : j1 < B2 := Finset.mem_range.mp hj1
      have hj2' : j2 < B2 := Finset.mem_range.mp hj2
      rw [Finset.sum_eq_single (j1 + j2)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [Finset.sum_congr rfl hstep1]
    simp_rw [Finset.sum_mul]
    conv_lhs => arg 2; ext j1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_lhs => arg 2; ext j1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hcond : (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
    · simp only [hcond, and_self, ite_true, packWeightedCoeff]
      symm
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
      rw [pow_add]; ring
    · simp [hcond]
  unfold pairBlockCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have houter : ∀ k1 ∈ Finset.range P,
      (∑ j ∈ Finset.range (2 * B2), ∑ k2 ∈ Finset.range P,
        (if k1 + k2 = k then
          ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
            if j1 + j2 = j then
              ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                  xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                    ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                else 0
            else 0
        else 0) * (2 ^ R4) ^ j) =
      ∑ k2 ∈ Finset.range P,
        if k1 + k2 = k then
          ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
            if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              packWeightedCoeff B2 (Q * W1) R4 xs u k1 *
                packWeightedCoeff B2 (Q * W1) R4 ys v k2
            else 0
        else 0 := by
    intro k1 _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    by_cases hk : k1 + k2 = k
    · simp only [hk, ↓reduceIte]; exact hinner k1 k2
    · simp [hk]
  rw [Finset.sum_congr rfl houter]
  -- Swap `(k1, k2)` inside `(u, v)`
  have hpush : ∀ k1 ∈ Finset.range P, ∀ k2 ∈ Finset.range P,
      (if k1 + k2 = k then
        ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
          if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
            packWeightedCoeff B2 (Q * W1) R4 xs u k1 *
              packWeightedCoeff B2 (Q * W1) R4 ys v k2
          else 0
      else 0) =
      ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
        if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
          if k1 + k2 = k then
            packWeightedCoeff B2 (Q * W1) R4 xs u k1 *
              packWeightedCoeff B2 (Q * W1) R4 ys v k2
          else 0
        else 0 := by
    intro k1 _ k2 _
    by_cases hk : k1 + k2 = k <;> simp [hk]
  rw [Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => hpush k1 hk1 k2 hk2]
  conv_lhs => arg 2; ext k1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_lhs => arg 2; ext k1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hcond : (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
  · simp only [hcond, and_self, ite_true, polyMulNatCoeff, packWeightedCol_length]
    refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => ?_
    by_cases hk : k1 + k2 = k
    · simp only [hk, ↓reduceIte]
      rw [packWeightedCol_getD xs u k1 (Finset.mem_range.mp hk1),
          packWeightedCol_getD ys v k2 (Finset.mem_range.mp hk2)]
    · simp [hk]
  · simp only [hcond, ↓reduceIte, Finset.sum_const_zero]

/-- Exact algebraic expansion of the unweighted companion sum `E_r(k)`. -/
theorem pairBlockCoeff_unweighted_sum_eq (W1 Q B1 B2 R2 P_f2 P : ℕ) (xs ys : List ℕ)
    (r k : ℕ) :
    ∑ j ∈ Finset.range (2 * B2),
      pairBlockCoeff W1 Q B1 B2 R2 P_f2 P xs ys r B1 k j =
    ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
      if (u + v) / W1 = r then
        polyMulNatCoeff (packUnweightedCol B2 (Q * W1) P xs u)
          (packUnweightedCol B2 (Q * W1) P ys v) k
      else 0 := by
  have h0 := pairBlockCoeff_weighted_sum_eq W1 Q B1 B2 R2 P_f2 0 P xs ys r B1 k
  have h1 : ∀ u, packWeightedCol B2 (Q * W1) 0 P xs u = packUnweightedCol B2 (Q * W1) P xs u := by
    intro u; simp [packWeightedCol, packUnweightedCol, packWeightedCoeff, packUnweightedCoeff]
  have h2 : ∀ v, packWeightedCol B2 (Q * W1) 0 P ys v = packUnweightedCol B2 (Q * W1) P ys v := by
    intro v; simp [packWeightedCol, packUnweightedCol, packWeightedCoeff, packUnweightedCoeff]
  simpa [h1, h2, channelPhi_companion] using h0

/-- Multi-pair version of `pairBlockCoeff_weighted_sum_eq`. -/
theorem multiPairBlockCoeff_weighted_sum_eq (W1 Q B1 B2 R2 P_f2 R4 P : ℕ)
    (pairs : List (List ℕ × List ℕ)) (r t k : ℕ) :
    ∑ j ∈ Finset.range (2 * B2),
      multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j * (2 ^ R4) ^ j =
    (pairs.map fun p =>
      ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
        if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
          polyMulNatCoeff (packWeightedCol B2 (Q * W1) R4 P p.1 u)
            (packWeightedCol B2 (Q * W1) R4 P p.2 v) k
        else 0).sum := by
  induction pairs with
  | nil => simp [multiPairBlockCoeff]
  | cons p ps ih =>
    simp only [multiPairBlockCoeff, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [pairBlockCoeff_weighted_sum_eq, ← ih]
    rfl

/-- Multi-pair version of `pairBlockCoeff_unweighted_sum_eq`. -/
theorem multiPairBlockCoeff_unweighted_sum_eq (W1 Q B1 B2 R2 P_f2 P : ℕ)
    (pairs : List (List ℕ × List ℕ)) (r k : ℕ) :
    ∑ j ∈ Finset.range (2 * B2),
      multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j =
    (pairs.map fun p =>
      ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
        if (u + v) / W1 = r then
          polyMulNatCoeff (packUnweightedCol B2 (Q * W1) P p.1 u)
            (packUnweightedCol B2 (Q * W1) P p.2 v) k
        else 0).sum := by
  induction pairs with
  | nil => simp [multiPairBlockCoeff]
  | cons p ps ih =>
    simp only [multiPairBlockCoeff, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [pairBlockCoeff_unweighted_sum_eq, ← ih]
    rfl

/-- Bijection lemma: splitting `[0, P * B2 * (Q * W1))` into `(k, j, u)` triples. -/
private lemma sum_range_triple_split {P B2 W3 : ℕ} (hB2 : 0 < B2) (hW3 : 0 < W3) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range P, ∑ j ∈ Finset.range B2, ∑ u ∈ Finset.range W3,
      f ((k * B2 + j) * W3 + u) =
    ∑ a ∈ Finset.range (P * B2 * W3), f a := by
  have h1 : ∀ q : ℕ, ∑ u ∈ Finset.range W3, f (q * W3 + u) =
      ∑ a ∈ Finset.Ico (q * W3) ((q + 1) * W3), f a := by
    intro q
    refine Finset.sum_bij (fun u _ => q * W3 + u) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Ico]; constructor <;> nlinarith
    · intro u1 _ u2 _ h; omega
    · intro a ha; rw [Finset.mem_Ico] at ha
      have hmul : (q + 1) * W3 = q * W3 + W3 := by ring
      refine ⟨a - q * W3, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hstep : ∀ N : ℕ, ∑ q ∈ Finset.range N, ∑ u ∈ Finset.range W3, f (q * W3 + u) =
      ∑ a ∈ Finset.range (N * W3), f a := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, h1, Nat.succ_mul]
      have hdisj : Disjoint (Finset.range (N * W3)) (Finset.Ico (N * W3) (N * W3 + W3)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [← Finset.sum_union hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hstep2 : ∑ k ∈ Finset.range P, ∑ j ∈ Finset.range B2,
      (∑ u ∈ Finset.range W3, f ((k * B2 + j) * W3 + u)) =
      ∑ q ∈ Finset.range (P * B2), ∑ u ∈ Finset.range W3, f (q * W3 + u) := by
    -- apply same trick to `(k, j)`
    have hkj : ∀ k : ℕ, ∑ j ∈ Finset.range B2,
        (∑ u ∈ Finset.range W3, f ((k * B2 + j) * W3 + u)) =
        ∑ q ∈ Finset.Ico (k * B2) ((k + 1) * B2), ∑ u ∈ Finset.range W3, f (q * W3 + u) := by
      intro k
      refine Finset.sum_bij (fun j _ => k * B2 + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; constructor <;> nlinarith
      · intro j1 _ j2 _ h; omega
      · intro q hq; rw [Finset.mem_Ico] at hq
        have hmul : (k + 1) * B2 = k * B2 + B2 := by ring
        refine ⟨q - k * B2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    induction P with
    | zero => simp
    | succ P ih =>
      rw [Finset.sum_range_succ, ih, hkj, Nat.succ_mul]
      have hdisj : Disjoint (Finset.range (P * B2)) (Finset.Ico (P * B2) (P * B2 + B2)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [← Finset.sum_union hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hstep2, hstep]

/-- **Exact Partition Identity for Stage 4 Folding:**
For any `W1`-block `blk = blk3 * Q + r'` (`r' < Q`), summing `pairBlockCoeff` over all `(r, k, j)`
whose target `W1`-block `(k * B2 + j + r / Q) * Q + r % Q` equals `blk` exactly recovers
`∑ u' < W1, if φ_t(u') then listConv xs ys (blk * W1 + u') else 0`! -/
theorem sum_pairBlockCoeff_eq_block_sum {W1 Q B1 B2 R2 P_f2 P : ℕ}
    (hW1 : 0 < W1) (hQ : 0 < Q) (hB2 : 0 < B2)
    {xs ys : List ℕ} (hxs : ∀ a ∈ xs, a < P * B2 * (Q * W1))
    (hys : ∀ b ∈ ys, b < P * B2 * (Q * W1))
    (t blk3 r' : ℕ) (hr' : r' < Q) :
    ∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range (2 * P), ∑ j ∈ Finset.range (2 * B2),
      (if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
        pairBlockCoeff W1 Q B1 B2 R2 P_f2 P xs ys r t k j
      else 0) =
    ∑ u' ∈ Finset.range W1,
      if channelPhi B1 R2 P_f2 t u' = true then
        listConv xs ys ((blk3 * Q + r') * W1 + u')
      else 0 := by
  have hW3 : 0 < Q * W1 := Nat.mul_pos hQ hW1
  -- Rewrite RHS via `listConv_eq_sum_filter` and `sum_range_triple_split`.
  have hRHS : (∑ u' ∈ Finset.range W1,
      if channelPhi B1 R2 P_f2 t u' = true then
        listConv xs ys ((blk3 * Q + r') * W1 + u')
      else 0) =
      ∑ a ∈ Finset.range (P * B2 * (Q * W1)), ∑ b ∈ Finset.range (P * B2 * (Q * W1)),
        if (a + b) / W1 = blk3 * Q + r' ∧ channelPhi B1 R2 P_f2 t ((a + b) % W1) = true then
          xs.count a * ys.count b
        else 0 := by
    have h1 : ∀ u' ∈ Finset.range W1,
        (if channelPhi B1 R2 P_f2 t u' = true then
          listConv xs ys ((blk3 * Q + r') * W1 + u')
        else 0) =
        ∑ a ∈ Finset.range (P * B2 * (Q * W1)), ∑ b ∈ Finset.range (P * B2 * (Q * W1)),
          if a + b = (blk3 * Q + r') * W1 + u' ∧ channelPhi B1 R2 P_f2 t u' = true then
            xs.count a * ys.count b
          else 0 := by
      intro u' _
      rw [listConv_eq_sum_filter hxs hys]
      by_cases hφ : channelPhi B1 R2 P_f2 t u' = true <;> simp [hφ]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hdiv : (a + b) / W1 = blk3 * Q + r'
    · rw [Finset.sum_eq_single ((a + b) % W1)]
      · have hdm : (blk3 * Q + r') * W1 + (a + b) % W1 = a + b := by
          rw [← hdiv, mul_comm]; exact Nat.div_add_mod (a + b) W1
        simp [hdiv, hdm]
      · intro u' hu' hne
        have hu'_lt : u' < W1 := Finset.mem_range.mp hu'
        have hne' : a + b ≠ (blk3 * Q + r') * W1 + u' := by
          intro heq
          have hmod := congrArg (· % W1) heq
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu'_lt] at hmod
          exact hne hmod.symm
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt (a + b) hW1)) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hdiv]
      · intro u' hu'
        have hu'_lt : u' < W1 := Finset.mem_range.mp hu'
        have hne' : a + b ≠ (blk3 * Q + r') * W1 + u' := by
          intro heq
          have hq := congrArg (· / W1) heq
          rw [add_comm ((blk3 * Q + r') * W1) u', Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hu'_lt, zero_add] at hq
          exact hdiv hq
        simp [hne']
  rw [hRHS]
  rw [← sum_range_triple_split hB2 hW3]
  simp_rw [← sum_range_triple_split hB2 hW3]
  -- Now both sides sum over `(k1, j1, u, k2, j2, v)`!
  -- Collapse `(r, k, j)` on LHS into single values `r = (u + v) / W1`, `k = k1 + k2`, `j = j1 + j2`!
  unfold pairBlockCoeff
  have hlhs_collapse :
      (∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range (2 * P), ∑ j ∈ Finset.range (2 * B2),
        if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
          ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
            if k1 + k2 = k then
              ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
                if j1 + j2 = j then
                  ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                    if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                      xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                        ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                    else 0
                else 0
            else 0
        else 0) =
      ∑ k1 ∈ Finset.range P, ∑ j1 ∈ Finset.range B2, ∑ u ∈ Finset.range (Q * W1),
        ∑ k2 ∈ Finset.range P, ∑ j2 ∈ Finset.range B2, ∑ v ∈ Finset.range (Q * W1),
          if ((u + v) / W1) % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + ((u + v) / W1) / Q = blk3 ∧
              channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
            xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
              ys.count ((k2 * B2 + j2) * (Q * W1) + v)
          else 0 := by
    -- Use `Finset.sum_bij` or push `r, k, j` inside! Let's push `r, k, j` inside cleanly.
    -- First collapse `j` with `j1 + j2`:
    have hj_step : ∀ r k : ℕ,
        (∑ j ∈ Finset.range (2 * B2),
          if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
            ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
              if k1 + k2 = k then
                ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
                  if j1 + j2 = j then
                    ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                      if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                        xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                          ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                      else 0
                  else 0
              else 0
          else 0) =
        ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
          if k1 + k2 = k then
            ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
              if r % Q = r' ∧ k * B2 + (j1 + j2) + r / Q = blk3 then
                ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                  if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                    xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                      ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                  else 0
              else 0
          else 0 := by
      intro r k
      have hpush1 : ∀ j,
          (if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
            ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
              if k1 + k2 = k then
                ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
                  if j1 + j2 = j then
                    ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                      if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                        xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                          ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                      else 0
                  else 0
              else 0
          else 0) =
          ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
            if k1 + k2 = k then
              ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
                if j1 + j2 = j ∧ r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
                  ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                    if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                      xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                        ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                    else 0
                else 0
            else 0 := by
        intro j; by_cases hc : r % Q = r' ∧ k * B2 + j + r / Q = blk3 <;> simp [hc]
      simp_rw [hpush1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      by_cases hk : k1 + k2 = k
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 hj1 => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j2 hj2 => ?_
        have hj1' : j1 < B2 := Finset.mem_range.mp hj1
        have hj2' : j2 < B2 := Finset.mem_range.mp hj2
        rw [Finset.sum_eq_single (j1 + j2)]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp [hk]
    simp_rw [hj_step]
    -- Next collapse `k` with `k1 + k2`:
    have hk_step : ∀ r : ℕ,
        (∑ k ∈ Finset.range (2 * P),
          ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
            if k1 + k2 = k then
              ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
                if r % Q = r' ∧ k * B2 + (j1 + j2) + r / Q = blk3 then
                  ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                    if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                      xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                        ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                    else 0
                else 0
            else 0) =
        ∑ k1 ∈ Finset.range P, ∑ k2 ∈ Finset.range P,
          ∑ j1 ∈ Finset.range B2, ∑ j2 ∈ Finset.range B2,
            if r % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + r / Q = blk3 then
              ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
                if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                  xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                    ys.count ((k2 * B2 + j2) * (Q * W1) + v)
                else 0
            else 0 := by
      intro r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 hk1 => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 hk2 => ?_
      have hk1' : k1 < P := Finset.mem_range.mp hk1
      have hk2' : k2 < P := Finset.mem_range.mp hk2
      rw [Finset.sum_eq_single (k1 + k2)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    simp_rw [hk_step]
    -- Finally collapse `r` with `(u + v) / W1`:
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    -- Commute `(r, k2, j2, u, v)` to `(u, k2, j2, v)`!
    have hcomm_u :
        (∑ r ∈ Finset.range (2 * Q), ∑ k2 ∈ Finset.range P, ∑ j2 ∈ Finset.range B2,
          if r % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + r / Q = blk3 then
            ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
              if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                  ys.count ((k2 * B2 + j2) * (Q * W1) + v)
              else 0
          else 0) =
        ∑ k2 ∈ Finset.range P, ∑ j2 ∈ Finset.range B2,
          ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
            if ((u + v) / W1) % Q = r' ∧
                (k1 + k2) * B2 + (j1 + j2) + ((u + v) / W1) / Q = blk3 ∧
                channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                ys.count ((k2 * B2 + j2) * (Q * W1) + v)
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      have hpush_r : ∀ r,
          (if r % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + r / Q = blk3 then
            ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
              if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
                xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                  ys.count ((k2 * B2 + j2) * (Q * W1) + v)
              else 0
          else 0) =
          ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
            if (u + v) / W1 = r ∧ r % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + r / Q = blk3 ∧
                channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              xs.count ((k1 * B2 + j1) * (Q * W1) + u) *
                ys.count ((k2 * B2 + j2) * (Q * W1) + v)
            else 0 := by
        intro r; by_cases hc : r % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + r / Q = blk3
        · simp only [hc, ↓reduceIte, true_and]
        · simp only [hc, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          have hfalse : ¬ ((u + v) / W1 = r ∧ r % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + r / Q = blk3 ∧
              channelPhi B1 R2 P_f2 t ((u + v) % W1) = true) := fun h => hc ⟨h.2.1, h.2.2.1⟩
          simp [hfalse]
      simp_rw [hpush_r]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hu' : u < Q * W1 := Finset.mem_range.mp hu
      have hv' : v < Q * W1 := Finset.mem_range.mp hv
      have hdiv_lt : (u + v) / W1 < 2 * Q := Nat.div_lt_of_lt_mul (by nlinarith)
      rw [Finset.sum_eq_single ((u + v) / W1)]
      · simp
      · intro r _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hdiv_lt) hnot
    rw [hcomm_u]
    -- Now move `u` outside `(k2, j2)`!
    conv_lhs => arg 2; ext k2; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hlhs_collapse]
  -- Match the exact arithmetic conditions on both sides!
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun j1 _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k2 _ =>
    Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun v _ => ?_
  have hsum_eq : ((k1 * B2 + j1) * (Q * W1) + u) + ((k2 * B2 + j2) * (Q * W1) + v) =
      ((k1 + k2) * B2 + (j1 + j2)) * Q * W1 + (u + v) := by ring
  have hdivW1 : (((k1 * B2 + j1) * (Q * W1) + u) + ((k2 * B2 + j2) * (Q * W1) + v)) / W1 =
      ((k1 + k2) * B2 + (j1 + j2)) * Q + (u + v) / W1 := by
    rw [hsum_eq, add_comm, Nat.add_mul_div_right _ _ hW1, add_comm]
  have hmodW1 : (((k1 * B2 + j1) * (Q * W1) + u) + ((k2 * B2 + j2) * (Q * W1) + v)) % W1 =
      (u + v) % W1 := by
    rw [hsum_eq, add_comm, Nat.add_mul_mod_self_right]
  rw [hdivW1, hmodW1]
  have hiff :
      (((u + v) / W1) % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + ((u + v) / W1) / Q = blk3) ↔
      ((k1 + k2) * B2 + (j1 + j2)) * Q + (u + v) / W1 = blk3 * Q + r' := by
    have hdm : ((u + v) / W1) / Q * Q + ((u + v) / W1) % Q = (u + v) / W1 := by
      rw [mul_comm]; exact Nat.div_add_mod ((u + v) / W1) Q
    have hmlt : ((u + v) / W1) % Q < Q := Nat.mod_lt _ hQ
    constructor
    · rintro ⟨h1, h2⟩
      calc ((k1 + k2) * B2 + (j1 + j2)) * Q + (u + v) / W1
          = ((k1 + k2) * B2 + (j1 + j2)) * Q + (((u + v) / W1) / Q * Q + ((u + v) / W1) % Q) := by rw [hdm]
        _ = ((k1 + k2) * B2 + (j1 + j2) + ((u + v) / W1) / Q) * Q + ((u + v) / W1) % Q := by ring
        _ = blk3 * Q + r' := by rw [h1, h2]
    · intro heq
      have hrew : ((k1 + k2) * B2 + (j1 + j2) + ((u + v) / W1) / Q) * Q + ((u + v) / W1) % Q =
          blk3 * Q + r' := by
        calc _ = ((k1 + k2) * B2 + (j1 + j2)) * Q + (((u + v) / W1) / Q * Q + ((u + v) / W1) % Q) := by ring
          _ = ((k1 + k2) * B2 + (j1 + j2)) * Q + (u + v) / W1 := by rw [hdm]
          _ = blk3 * Q + r' := heq
      have hmod := congrArg (· % Q) hrew
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt hr'] at hmod
      have hdiv := congrArg (· / Q) hrew
      rw [add_comm _ (((u + v) / W1) % Q), Nat.add_mul_div_right _ _ hQ,
          Nat.div_eq_of_lt hmlt, zero_add,
          add_comm _ r', Nat.add_mul_div_right _ _ hQ,
          Nat.div_eq_of_lt hr', zero_add] at hdiv
      exact ⟨hmod, hdiv⟩
  by_cases hφ : channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
  · simp only [hφ, and_true]
    by_cases hc : ((u + v) / W1) % Q = r' ∧ (k1 + k2) * B2 + (j1 + j2) + ((u + v) / W1) / Q = blk3
    · simp [hc, hiff.mp hc]
    · have hc' : ¬ (((k1 + k2) * B2 + (j1 + j2)) * Q + (u + v) / W1 = blk3 * Q + r') :=
        fun h => hc (hiff.mpr h)
      simp [hc, hc']
  · simp [hφ]

/-- Multi-pair version of `sum_pairBlockCoeff_eq_block_sum`. -/
theorem sum_multiPairBlockCoeff_eq_block_sum {W1 Q B1 B2 R2 P_f2 P : ℕ}
    (hW1 : 0 < W1) (hQ : 0 < Q) (hB2 : 0 < B2)
    {pairs : List (List ℕ × List ℕ)}
    (hpairs : ∀ p ∈ pairs, (∀ a ∈ p.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ p.2, b < P * B2 * (Q * W1)))
    (t blk3 r' : ℕ) (hr' : r' < Q) :
    ∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range (2 * P), ∑ j ∈ Finset.range (2 * B2),
      (if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
        multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j
      else 0) =
    ∑ u' ∈ Finset.range W1,
      if channelPhi B1 R2 P_f2 t u' = true then
        multiPairConv pairs ((blk3 * Q + r') * W1 + u')
      else 0 := by
  induction pairs with
  | nil => simp [multiPairBlockCoeff, multiPairConv]
  | cons p ps ih =>
    have hp := hpairs p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, (∀ a ∈ q.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ q.2, b < P * B2 * (Q * W1)) :=
      fun q hq => hpairs q (List.mem_cons_of_mem p hq)
    have hsplit : ∀ r k j,
        (if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P (p :: ps) r t k j
        else 0) =
        (if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
          pairBlockCoeff W1 Q B1 B2 R2 P_f2 P p.1 p.2 r t k j
        else 0) +
        (if r % Q = r' ∧ k * B2 + j + r / Q = blk3 then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P ps r t k j
        else 0) := by
      intro r k j; by_cases h : r % Q = r' ∧ k * B2 + j + r / Q = blk3 <;>
        simp [h, multiPairBlockCoeff]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_pairBlockCoeff_eq_block_sum hW1 hQ hB2 hp.1 hp.2 t blk3 r' hr', ih hps,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ => ?_
    by_cases hφ : channelPhi B1 R2 P_f2 t u' = true <;> simp [hφ, multiPairConv_cons]

/-- Companion block coefficient `C_{r, B1}(k, j)` is bounded by the `W1`-block sum of `multiPairConv`. -/
theorem multiPairBlockCoeff_companion_le_block_sum {W1 Q B1 B2 R2 P_f2 P : ℕ}
    (hW1 : 0 < W1) (hQ : 0 < Q) (hB2 : 0 < B2)
    {pairs : List (List ℕ × List ℕ)}
    (hpairs : ∀ p ∈ pairs, (∀ a ∈ p.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ p.2, b < P * B2 * (Q * W1)))
    {r k j : ℕ} (hr : r < 2 * Q) (hk : k < 2 * P) (hj : j < 2 * B2) :
    multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j ≤
      ∑ u' ∈ Finset.range W1,
        multiPairConv pairs (((k * B2 + j + r / Q) * Q + r % Q) * W1 + u') := by
  have hsum := sum_multiPairBlockCoeff_eq_block_sum (B1 := B1) (R2 := R2) (P_f2 := P_f2)
    hW1 hQ hB2 hpairs B1 (k * B2 + j + r / Q) (r % Q) (Nat.mod_lt r hQ)
  simp only [channelPhi_companion, ↓reduceIte] at hsum
  rw [← hsum]
  have h1 : multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j ≤
      ∑ j' ∈ Finset.range (2 * B2),
        if r % Q = r % Q ∧ k * B2 + j' + r / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j'
        else 0 := by
    have hmem : j ∈ Finset.range (2 * B2) := Finset.mem_range.mpr hj
    calc multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j
        = (fun j' => if r % Q = r % Q ∧ k * B2 + j' + r / Q = k * B2 + j + r / Q then
            multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j'
          else 0) j := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun j' =>
            if r % Q = r % Q ∧ k * B2 + j' + r / Q = k * B2 + j + r / Q then
              multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j'
            else 0) (fun _ _ => Nat.zero_le _) hmem
  have h2 : (∑ j' ∈ Finset.range (2 * B2),
        if r % Q = r % Q ∧ k * B2 + j' + r / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j'
        else 0) ≤
      ∑ k' ∈ Finset.range (2 * P), ∑ j' ∈ Finset.range (2 * B2),
        if r % Q = r % Q ∧ k' * B2 + j' + r / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k' j'
        else 0 :=
    Finset.single_le_sum (f := fun k' => ∑ j' ∈ Finset.range (2 * B2),
        if r % Q = r % Q ∧ k' * B2 + j' + r / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k' j'
        else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have h3 : (∑ k' ∈ Finset.range (2 * P), ∑ j' ∈ Finset.range (2 * B2),
        if r % Q = r % Q ∧ k' * B2 + j' + r / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k' j'
        else 0) ≤
      ∑ r' ∈ Finset.range (2 * Q), ∑ k' ∈ Finset.range (2 * P), ∑ j' ∈ Finset.range (2 * B2),
        if r' % Q = r % Q ∧ k' * B2 + j' + r' / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r' B1 k' j'
        else 0 :=
    Finset.single_le_sum (f := fun r' => ∑ k' ∈ Finset.range (2 * P), ∑ j' ∈ Finset.range (2 * B2),
        if r' % Q = r % Q ∧ k' * B2 + j' + r' / Q = k * B2 + j + r / Q then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r' B1 k' j'
        else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  exact le_trans h1 (le_trans h2 h3)

/-- Pigeonhole witness lemma: if `C_{r, B1}(k, j) ≥ T`, then some `u' < W1` in that `W1`-block
satisfies `W1 * multiPairConv pairs (blk * W1 + u') ≥ T`. -/
theorem exists_witness_of_companion_ge {W1 Q B1 B2 R2 P_f2 P T : ℕ}
    (hW1 : 0 < W1) (hQ : 0 < Q) (hB2 : 0 < B2)
    {pairs : List (List ℕ × List ℕ)}
    (hpairs : ∀ p ∈ pairs, (∀ a ∈ p.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ p.2, b < P * B2 * (Q * W1)))
    {r k j : ℕ} (hr : r < 2 * Q) (hk : k < 2 * P) (hj : j < 2 * B2)
    (hge : T ≤ multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j) :
    ∃ u' < W1,
      T ≤ W1 * multiPairConv pairs (((k * B2 + j + r / Q) * Q + r % Q) * W1 + u') := by
  have hsum := le_trans hge (multiPairBlockCoeff_companion_le_block_sum hW1 hQ hB2 hpairs hr hk hj)
  by_contra hno
  push Not at hno
  have hlt : ∑ u' ∈ Finset.range W1,
      W1 * multiPairConv pairs (((k * B2 + j + r / Q) * Q + r % Q) * W1 + u') < W1 * T := by
    calc ∑ u' ∈ Finset.range W1,
            W1 * multiPairConv pairs (((k * B2 + j + r / Q) * Q + r % Q) * W1 + u')
        < ∑ _u' ∈ Finset.range W1, T :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
            fun u' hu' => hno u' (Finset.mem_range.mp hu')
      _ = W1 * T := by simp
  rw [← Finset.mul_sum] at hlt
  have : W1 * T ≤ W1 * ∑ u' ∈ Finset.range W1,
      multiPairConv pairs (((k * B2 + j + r / Q) * Q + r % Q) * W1 + u') :=
    Nat.mul_le_mul_left W1 hsum
  omega

/-! ## Section 2: Fixed-Point Multi-Pair Horizontal-Compressed Bluestein Exact Recovery -/

/-- Exact nearest-nonnegative-integer rounding of `z : FxComplex` at fixed-point scale `2^B`:
`if z.1 < 0 then 0 else (z.1.natAbs + 2^(B - 1)) / 2^B`. -/
def fxRoundNat (B : ℕ) (z : FxComplex) : ℕ :=
  if z.1 < 0 then 0 else (z.1.natAbs + 2 ^ (B - 1)) / 2 ^ B

lemma fxRoundNat_exact {B : ℕ} (hB : 1 ≤ B) {z : FxComplex} {m : ℕ}
    (h : ‖toComplex B z - (m : ℂ)‖ < 1 / 2) :
    fxRoundNat B z = m := by
  have hre : |(z.1 : ℝ) / (2 : ℝ) ^ B - (m : ℝ)| < 1 / 2 := by
    have habs : |(toComplex B z - (m : ℂ)).re| ≤ ‖toComplex B z - (m : ℂ)‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re, toComplex_re, Complex.natCast_re] at habs
    linarith only [habs, h]
  have hlt := abs_lt.mp hre
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hpow_eq : (2 : ℕ) ^ B = 2 * 2 ^ (B - 1) := by
    have hB1 : B = (B - 1) + 1 := by omega
    conv_lhs => rw [hB1, pow_succ']
  unfold fxRoundNat
  split_ifs with hneg
  · have hz_neg : (z.1 : ℝ) < 0 := by exact_mod_cast hneg
    have hdiv_neg : (z.1 : ℝ) / (2 : ℝ) ^ B < 0 := div_neg_of_neg_of_pos hz_neg hpow_pos
    have hm_lt1 : (m : ℝ) < 1 := by linarith only [hlt.1, hdiv_neg]
    have hm0 : m < 1 := by exact_mod_cast hm_lt1
    omega
  · have hz_nn : 0 ≤ z.1 := by omega
    have hz_abs : ((z.1.natAbs : ℕ) : ℤ) = z.1 := Int.natAbs_of_nonneg hz_nn
    have hz_r : (z.1 : ℝ) = (z.1.natAbs : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hz_abs
      simpa using this.symm
    rw [hz_r] at hlt
    have hmul1 : ((m : ℝ) - 1 / 2) * (2 : ℝ) ^ B < (z.1.natAbs : ℝ) :=
      (lt_div_iff₀ hpow_pos).mp (by linarith only [hlt.1])
    have hmul2 : (z.1.natAbs : ℝ) < ((m : ℝ) + 1 / 2) * (2 : ℝ) ^ B :=
      (div_lt_iff₀ hpow_pos).mp (by linarith only [hlt.2])
    have hhalf_r : (1 / 2 : ℝ) * (2 : ℝ) ^ B = ((2 ^ (B - 1) : ℕ) : ℝ) := by
      have : ((2 ^ B : ℕ) : ℝ) = 2 * ((2 ^ (B - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_eq
      push_cast at this ⊢; linarith
    have hlo_r : ((m * 2 ^ B : ℕ) : ℝ) < ((z.1.natAbs + 2 ^ (B - 1) : ℕ) : ℝ) := by
      push_cast at hhalf_r ⊢; nlinarith only [hmul1, hhalf_r]
    have hhi_r : ((z.1.natAbs + 2 ^ (B - 1) : ℕ) : ℝ) < (((m + 1) * 2 ^ B : ℕ) : ℝ) := by
      push_cast at hhalf_r ⊢; nlinarith only [hmul2, hhalf_r]
    have hlo_n : m * 2 ^ B < z.1.natAbs + 2 ^ (B - 1) := by exact_mod_cast hlo_r
    have hhi_n : z.1.natAbs + 2 ^ (B - 1) < (m + 1) * 2 ^ B := by exact_mod_cast hhi_r
    have hpos_n : 0 < 2 ^ B := by positivity
    have hq_ge : m ≤ (z.1.natAbs + 2 ^ (B - 1)) / 2 ^ B :=
      (Nat.le_div_iff_mul_le hpos_n).mpr (by omega)
    have hq_lt : (z.1.natAbs + 2 ^ (B - 1)) / 2 ^ B < m + 1 :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hhi_n)
    omega

/-- Addition of two `FxComplex` values at the same fixed-point scale `2^B`. -/
def fxAdd (z w : FxComplex) : FxComplex := (z.1 + w.1, z.2 + w.2)

instance : Std.Commutative fxAdd := ⟨fun x y => by unfold fxAdd; ext <;> ring⟩
instance : Std.Associative fxAdd := ⟨fun x y z => by unfold fxAdd; ext <;> ring⟩
instance : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
instance : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩

lemma toComplex_fxAdd (B : ℕ) (z w : FxComplex) :
    toComplex B (fxAdd z w) = toComplex B z + toComplex B w := by
  unfold fxAdd toComplex
  push_cast
  ring

/-- Right shift of `FxComplex` by `B` bits (scaling from `2^{2B}` back to `2^B`). -/
def fxShiftR (B : ℕ) (z : FxComplex) : FxComplex :=
  (intDivPow2 B z.1, intDivPow2 B z.2)

lemma norm_toComplex_fxShiftR_sub_le (B : ℕ) (z : FxComplex) :
    ‖toComplex B (fxShiftR B z) -
      ((((z.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) -
      ((((z.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I‖ ≤ 2 / (2 : ℝ) ^ B := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h1 := abs_intDivPow2_sub_le B z.1
  have h2 := abs_intDivPow2_sub_le B z.2
  have hrew : toComplex B (fxShiftR B z) -
      ((((z.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) -
      ((((z.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I =
      Complex.ofReal (((intDivPow2 B z.1 : ℝ) - (z.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) +
      Complex.ofReal (((intDivPow2 B z.2 : ℝ) - (z.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) * Complex.I := by
    unfold fxShiftR toComplex; push_cast; ring
  rw [hrew]
  calc ‖Complex.ofReal (((intDivPow2 B z.1 : ℝ) - (z.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) +
        Complex.ofReal (((intDivPow2 B z.2 : ℝ) - (z.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) * Complex.I‖
      ≤ ‖Complex.ofReal (((intDivPow2 B z.1 : ℝ) - (z.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B)‖ +
        ‖Complex.ofReal (((intDivPow2 B z.2 : ℝ) - (z.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) * Complex.I‖ :=
        norm_add_le _ _
    _ = |((intDivPow2 B z.1 : ℝ) - (z.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B| +
        |((intDivPow2 B z.2 : ℝ) - (z.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]; rfl
    _ = |(intDivPow2 B z.1 : ℝ) - (z.1 : ℝ) / (2 : ℝ) ^ B| / (2 : ℝ) ^ B +
        |(intDivPow2 B z.2 : ℝ) - (z.2 : ℝ) / (2 : ℝ) ^ B| / (2 : ℝ) ^ B := by
        rw [abs_div, abs_div, abs_of_pos hpow]
    _ ≤ 1 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ B := add_le_add (div_le_div_of_nonneg_right h1 hpow.le)
        (div_le_div_of_nonneg_right h2 hpow.le)
    _ = 2 / (2 : ℝ) ^ B := by ring

/-- Exact complex interpretation of `polyMulFxCoeff u v r` divided by `2^{2 B}`. -/
lemma toComplex_polyMulFxCoeff (B : ℕ) (u v : List FxComplex) (r : ℕ) :
    ((((polyMulFxCoeff u v r).1 : ℝ) / (2 : ℝ) ^ B / (2 : ℝ) ^ B : ℝ) : ℂ) +
    ((((polyMulFxCoeff u v r).2 : ℝ) / (2 : ℝ) ^ B / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I =
    ∑ i ∈ Finset.range u.length, ∑ j ∈ Finset.range v.length,
      if i + j = r then toComplex B (u.getD i (0, 0)) * toComplex B (v.getD j (0, 0)) else 0 := by
  have hget : ∀ (xs : List FxComplex) (proj : FxComplex → ℤ) (i : ℕ), i < xs.length →
      (xs.map proj).getD i 0 = proj (xs.getD i (0, 0)) := by
    intro xs proj i hi
    simp [List.getD_eq_getElem?_getD, hi]
  have hre : ((((polyMulFxCoeff u v r).1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) =
      ∑ i ∈ Finset.range u.length, ∑ j ∈ Finset.range v.length,
        (if i + j = r then (toComplex B (u.getD i (0, 0)) * toComplex B (v.getD j (0, 0))).re else 0) := by
    unfold polyMulFxCoeff polyMulIntCoeff
    simp only [List.length_map, Int.cast_sub, Int.cast_sum]
    rw [sub_div, sub_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i < u.length := Finset.mem_range.mp hi
    have hj' : j < v.length := Finset.mem_range.mp hj
    rw [hget u Prod.fst i hi', hget u Prod.snd i hi', hget v Prod.fst j hj', hget v Prod.snd j hj']
    by_cases h : i + j = r
    · simp only [h, ↓reduceIte, Int.cast_mul, Complex.mul_re, toComplex_re, toComplex_im]; ring
    · simp [h]
  have him : ((((polyMulFxCoeff u v r).2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B) =
      ∑ i ∈ Finset.range u.length, ∑ j ∈ Finset.range v.length,
        (if i + j = r then (toComplex B (u.getD i (0, 0)) * toComplex B (v.getD j (0, 0))).im else 0) := by
    unfold polyMulFxCoeff polyMulIntCoeff
    simp only [List.length_map, Int.cast_add, Int.cast_sum]
    rw [add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi' : i < u.length := Finset.mem_range.mp hi
    have hj' : j < v.length := Finset.mem_range.mp hj
    rw [hget u Prod.fst i hi', hget u Prod.snd i hi', hget v Prod.fst j hj', hget v Prod.snd j hj']
    by_cases h : i + j = r
    · simp only [h, ↓reduceIte, Int.cast_mul, Complex.mul_im, toComplex_re, toComplex_im]; ring
    · simp [h]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.re_sum]
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i + j = r <;> simp [h]
  · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero, Complex.im_sum]
    rw [him]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i + j = r <;> simp [h]

/-- Scaled complex polynomial product `X^η * u(X) * v(X)` at fixed-point scale `2^B`, truncated to
length `2 * Q`: entry `r < 2 * Q` is `fxShiftR B (polyMulFxCoeff u v (r - η))` (or `(0, 0)` if `r < η`). -/
def polyMulFxScaledShift (B Q η : ℕ) (u v : List FxComplex) : List FxComplex :=
  (List.range (2 * Q)).map fun r =>
    if r < η then (0, 0) else fxShiftR B (polyMulFxCoeff u v (r - η))

/-- Fixed-point Stage-2 polynomial accumulation at node `k` for channel `t` across all pairs:
given per-pair DFT evaluation tables `Fhat, Ghat : ℕ → ℕ → FxComplex` (`u ↦ k ↦ val`),
forms `U_α(X)` and `V_{α, t, η}(X)` and accumulates `Z_{t, k}(X) = ∑_q ∑_α ∑_{η < 2} X^η U_α V_{α, t, η}`. -/
def stage2BuildU (W1 Q : ℕ) (F_k : ℕ → FxComplex) (α : ℕ) : List FxComplex :=
  (List.range Q).map fun i => F_k (i * W1 + α)

def stage2BuildV (W1 Q B1 R2 P_f2 t : ℕ) (G_k : ℕ → FxComplex) (α η : ℕ) : List FxComplex :=
  (List.range Q).map fun j =>
    (Finset.range W1).fold fxAdd (0, 0) fun β =>
      if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
        G_k (j * W1 + β)
      else (0, 0)

/-- Sum of a finite list of `FxComplex` values via `fxAdd`. -/
def fxSumList (xs : List FxComplex) : FxComplex :=
  xs.foldl fxAdd (0, 0)

lemma toComplex_fxSumList (B : ℕ) (xs : List FxComplex) :
    toComplex B (fxSumList xs) = (xs.map (toComplex B)).sum := by
  have hgen : ∀ (acc : FxComplex) (ys : List FxComplex),
      toComplex B (ys.foldl fxAdd acc) = toComplex B acc + (ys.map (toComplex B)).sum := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toComplex_fxAdd]
      ring
  unfold fxSumList
  rw [hgen]
  have hz : toComplex B (0, 0) = 0 := by simp [toComplex]
  rw [hz, zero_add]

/-- Stage-2 fixed-point output `Z_{t, k}[r]` accumulated over `K` pairs of node-`k` residue tables. -/
def stage2AccumCoeff (B W1 Q B1 R2 P_f2 t : ℕ)
    (pairEvals : List ((ℕ → FxComplex) × (ℕ → FxComplex))) (r : ℕ) : FxComplex :=
  fxSumList (pairEvals.flatMap fun p =>
    (List.range W1).flatMap fun α =>
      (List.range 2).map fun η =>
        (polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
          (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0))

private lemma toComplex_fold_fxAdd (B : ℕ) (s : Finset ℕ) (f : ℕ → FxComplex) :
    toComplex B (s.fold fxAdd (0, 0) f) = ∑ x ∈ s, toComplex B (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toComplex]
  | insert a s ha ih =>
    have hcomm : Std.Commutative fxAdd := ⟨fun x y => by unfold fxAdd; ext <;> ring⟩
    have hassoc : Std.Associative fxAdd := ⟨fun x y z => by unfold fxAdd; ext <;> ring⟩
    rw [Finset.fold_insert ha, toComplex_fxAdd, ih, Finset.sum_insert ha]

private lemma norm_sum_range_le {α : Type*} [NormedAddCommGroup α] (n : ℕ) (f : ℕ → α)
    {M : ℝ} (h : ∀ i < n, ‖f i‖ ≤ M) :
    ‖∑ i ∈ Finset.range n, f i‖ ≤ (n : ℝ) * M := by
  calc ‖∑ i ∈ Finset.range n, f i‖
      ≤ ∑ i ∈ Finset.range n, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, M := Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = (n : ℝ) * M := by simp

/-- **Perturbation Bound for `stage2AccumCoeff` vs. Exact `horizontal_compressed_identity`:**
Given approximate fixed-point DFT evaluations `F_k, G_k` within `E_dft` of exact `FStar_k, GStar_k`
(with `‖FStar_k u‖, ‖GStar_k v‖ ≤ M`), `toComplex B (stage2AccumCoeff ... r)` approximates the exact
horizontal-compressed convolution sum within `4 * K * W3 * W1 * (M + 1) * (E_dft + 1 / 2^B)`! -/
theorem stage2AccumCoeff_error_le {B W1 Q B1 R2 P_f2 t : ℕ}
    (hW1 : 0 < W1) (hQ : 0 < Q)
    (pairEvals : List ((ℕ → FxComplex) × (ℕ → FxComplex)))
    (pairExact : List ((ℕ → ℂ) × (ℕ → ℂ)))
    (hlen : pairEvals.length = pairExact.length)
    {M E_dft : ℝ} (hM_nn : 0 ≤ M) (hE_nn : 0 ≤ E_dft) (hE_le : E_dft ≤ M + 1)
    (happrox : ∀ q < pairEvals.length, ∀ u < Q * W1,
      ‖toComplex B ((pairEvals.getD q (fun _ => (0, 0), fun _ => (0, 0))).1 u) -
        (pairExact.getD q (fun _ => 0, fun _ => 0)).1 u‖ ≤ E_dft ∧
      ‖toComplex B ((pairEvals.getD q (fun _ => (0, 0), fun _ => (0, 0))).2 u) -
        (pairExact.getD q (fun _ => 0, fun _ => 0)).2 u‖ ≤ E_dft ∧
      ‖(pairExact.getD q (fun _ => 0, fun _ => 0)).1 u‖ ≤ M ∧
      ‖(pairExact.getD q (fun _ => 0, fun _ => 0)).2 u‖ ≤ M)
    {r : ℕ} (hr : r < 2 * Q) :
    let exactSum : ℂ :=
      ∑ q ∈ Finset.range pairExact.length,
        let p := pairExact.getD q (fun _ => 0, fun _ => 0)
        ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
          if (u + v) / W1 = r then
            p.1 u * p.2 v * (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
          else 0
    ‖toComplex B (stage2AccumCoeff B W1 Q B1 R2 P_f2 t pairEvals r) - exactSum‖ ≤
      (pairExact.length : ℝ) * (8 * (Q * W1 : ℝ) * (W1 : ℝ) * (M + 1) * E_dft +
        4 * (W1 : ℝ) / (2 : ℝ) ^ B) := by
  intro exactSum
  have hpow : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  -- First prove the single-pair error bound!
  have hpair_err : ∀ (F_k G_k : ℕ → FxComplex) (Fs Gs : ℕ → ℂ),
      (∀ u < Q * W1, ‖toComplex B (F_k u) - Fs u‖ ≤ E_dft ∧
        ‖toComplex B (G_k u) - Gs u‖ ≤ E_dft ∧ ‖Fs u‖ ≤ M ∧ ‖Gs u‖ ≤ M) →
      ‖(∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2,
          toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
            (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0))) -
        (∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
          if (u + v) / W1 = r then
            Fs u * Gs v * (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
          else 0)‖ ≤
        8 * (Q * W1 : ℝ) * (W1 : ℝ) * (M + 1) * E_dft + 4 * (W1 : ℝ) / (2 : ℝ) ^ B := by
    intro F_k G_k Fs Gs hap
    let φC : ℕ → ℂ := fun w => if channelPhi B1 R2 P_f2 t w = true then 1 else 0
    -- Rewrite the exact RHS via `PrimeMTM.horizontal_compressed_identity`!
    have hhid := PrimeMTM.horizontal_compressed_identity (K := ℂ) W1 Q hW1 Fs Gs φC r
    dsimp only at hhid
    rw [← hhid]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.finsetSum_coeff]
    rw [← Finset.sum_sub_distrib]
    have hterm_le : ∀ α ∈ Finset.range W1, ∀ η ∈ Finset.range 2,
        ‖toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
            (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0)) -
          (Polynomial.X ^ η *
            (∑ i ∈ Finset.range Q, Polynomial.C (Fs (i * W1 + α)) * Polynomial.X ^ i) *
            (∑ j ∈ Finset.range Q,
              Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
                Gs (j * W1 + β) * φC ((α + β) % W1)) * Polynomial.X ^ j)).coeff r‖ ≤
          4 * (Q : ℝ) * (W1 : ℝ) * (M + 1) * E_dft + 2 / (2 : ℝ) ^ B := by
      intro α hα η hη
      have hα' : α < W1 := Finset.mem_range.mp hα
      set U_fx := stage2BuildU W1 Q F_k α
      set V_fx := stage2BuildV W1 Q B1 R2 P_f2 t G_k α η
      have hUlen : U_fx.length = Q := by simp [U_fx, stage2BuildU]
      have hVlen : V_fx.length = Q := by simp [V_fx, stage2BuildV]
      -- Compute exact polynomial coefficient at `r`:
      let Us : ℕ → ℂ := fun i => Fs (i * W1 + α)
      let Vs : ℕ → ℂ := fun j =>
        ∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
          Gs (j * W1 + β) * φC ((α + β) % W1)
      have hpoly_coeff :
          (Polynomial.X ^ η *
            (∑ i ∈ Finset.range Q, Polynomial.C (Us i) * Polynomial.X ^ i) *
            (∑ j ∈ Finset.range Q, Polynomial.C (Vs j) * Polynomial.X ^ j)).coeff r =
          if r < η then 0 else
            ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
              if i + j = r - η then Us i * Vs j else 0 := by
        rw [mul_assoc, Polynomial.coeff_X_pow_mul']
        by_cases hrη : η ≤ r
        · simp only [hrη, ↓reduceIte, show ¬ (r < η) by omega]
          have hmul : (∑ i ∈ Finset.range Q, Polynomial.C (Us i) * Polynomial.X ^ i) *
              (∑ j ∈ Finset.range Q, Polynomial.C (Vs j) * Polynomial.X ^ j) =
              ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
                Polynomial.C (Us i * Vs j) * Polynomial.X ^ (i + j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [map_mul]; ring
          rw [hmul, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          by_cases h : i + j = r - η <;> [simp [h]; simp [h, Ne.symm h]]
        · have hlt : r < η := by omega
          simp [hrη, hlt]
      rw [hpoly_coeff]
      have hget_shift : (polyMulFxScaledShift B Q η U_fx V_fx).getD r (0, 0) =
          if r < η then (0, 0) else fxShiftR B (polyMulFxCoeff U_fx V_fx (r - η)) := by
        simp [polyMulFxScaledShift, List.getD_eq_getElem?_getD, hr]
      rw [hget_shift]
      by_cases hrη : r < η
      · simp only [hrη, ↓reduceIte]
        have hz : toComplex B (0, 0) = 0 := by simp [toComplex]
        rw [hz, sub_self, norm_zero]
        have h1 : 0 ≤ 4 * (Q : ℝ) * (W1 : ℝ) * (M + 1) * E_dft := by positivity
        have h2 : 0 ≤ 2 / (2 : ℝ) ^ B := by positivity
        linarith only [h1, h2]
      · simp only [hrη, ↓reduceIte]
        set raw := polyMulFxCoeff U_fx V_fx (r - η)
        have hshift_err := norm_toComplex_fxShiftR_sub_le B raw
        have hraw_eq := toComplex_polyMulFxCoeff B U_fx V_fx (r - η)
        rw [hUlen, hVlen] at hraw_eq
        -- Bound `‖U_fx[i] - Us i‖ ≤ E_dft`, `‖V_fx[j] - Vs j‖ ≤ W1 * E_dft`, `‖Vs j‖ ≤ W1 * M`
        have hU_err : ∀ i < Q, ‖toComplex B (U_fx.getD i (0, 0)) - Us i‖ ≤ E_dft ∧ ‖Us i‖ ≤ M := by
          intro i hi
          have hidx : i * W1 + α < Q * W1 := by nlinarith
          have hgetU : U_fx.getD i (0, 0) = F_k (i * W1 + α) := by
            simp [U_fx, stage2BuildU, List.getD_eq_getElem?_getD, hi]
          rw [hgetU]
          exact ⟨(hap _ hidx).1, (hap _ hidx).2.2.1⟩
        have hV_err : ∀ j < Q, ‖toComplex B (V_fx.getD j (0, 0)) - Vs j‖ ≤ (W1 : ℝ) * E_dft ∧
            ‖Vs j‖ ≤ (W1 : ℝ) * M := by
          intro j hj
          have hgetV : V_fx.getD j (0, 0) =
              (Finset.range W1).fold fxAdd (0, 0) (fun β =>
                if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
                  G_k (j * W1 + β)
                else (0, 0)) := by
            simp [V_fx, stage2BuildV, List.getD_eq_getElem?_getD, hj]
          rw [hgetV, toComplex_fold_fxAdd]
          have hVs_rew : Vs j = ∑ β ∈ Finset.range W1,
              if (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true then
                Gs (j * W1 + β)
              else 0 := by
            dsimp only [Vs, φC]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun β _ => ?_
            by_cases h1 : (α + β) / W1 = η <;>
              by_cases h2 : channelPhi B1 R2 P_f2 t ((α + β) % W1) = true <;> simp [h1, h2]
          rw [hVs_rew, ← Finset.sum_sub_distrib]
          constructor
          · refine norm_sum_range_le W1 _ fun β hβ => ?_
            by_cases hc : (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true
            · simp only [hc]
              exact (hap _ (by nlinarith)).2.1
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h hc)]
              have hz : toComplex B (0, 0) = 0 := by simp [toComplex]
              rw [hz, sub_self, norm_zero]; exact hE_nn
          · refine norm_sum_range_le W1 _ fun β hβ => ?_
            by_cases hc : (α + β) / W1 = η ∧ channelPhi B1 R2 P_f2 t ((α + β) % W1) = true
            · simp only [hc]
              exact (hap _ (by nlinarith)).2.2.2
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hc), norm_zero]; exact hM_nn
        -- Bound sum error over `i < Q` (at most one `j = r - η - i` per `i`!)
        have hsum_err : ‖(∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
              if i + j = r - η then toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j (0, 0)) else 0) -
            (∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
              if i + j = r - η then Us i * Vs j else 0)‖ ≤
            4 * (Q : ℝ) * (W1 : ℝ) * (M + 1) * E_dft := by
          rw [← Finset.sum_sub_distrib]
          have hstepQ : ‖∑ i ∈ Finset.range Q, ((∑ j ∈ Finset.range Q,
              if i + j = r - η then toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j (0, 0)) else 0) -
              (∑ j ∈ Finset.range Q, if i + j = r - η then Us i * Vs j else 0))‖ ≤
              (Q : ℝ) * (4 * (W1 : ℝ) * (M + 1) * E_dft) := by
            refine norm_sum_range_le Q _ fun i hi => ?_
            rw [← Finset.sum_sub_distrib]
            by_cases hji : i ≤ r - η ∧ r - η - i < Q
            · set j := r - η - i
              have hsingle : (∑ j' ∈ Finset.range Q,
                  ((if i + j' = r - η then toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j' (0, 0)) else 0) -
                   (if i + j' = r - η then Us i * Vs j' else 0))) =
                  toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j (0, 0)) - Us i * Vs j := by
                rw [Finset.sum_eq_single j]
                · simp [j, Nat.add_sub_of_le hji.1]
                · intro j' _ hne
                  have hne' : ¬ (i + j' = r - η) := fun h => hne (by omega)
                  simp [hne']
                · intro hnot; exact absurd (Finset.mem_range.mpr hji.2) hnot
              rw [hsingle]
              have hdec : toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j (0, 0)) - Us i * Vs j =
                  (toComplex B (U_fx.getD i (0, 0)) - Us i) * (toComplex B (V_fx.getD j (0, 0)) - Vs j) +
                  (toComplex B (U_fx.getD i (0, 0)) - Us i) * Vs j +
                  Us i * (toComplex B (V_fx.getD j (0, 0)) - Vs j) := by ring
              rw [hdec]
              have hu := hU_err i hi
              have hv := hV_err j hji.2
              have hW1_nn : (0 : ℝ) ≤ (W1 : ℝ) := Nat.cast_nonneg W1
              have t1 : ‖(toComplex B (U_fx.getD i (0, 0)) - Us i) * (toComplex B (V_fx.getD j (0, 0)) - Vs j)‖ ≤
                  (W1 : ℝ) * (M + 1) * E_dft := by
                rw [norm_mul]
                calc ‖toComplex B (U_fx.getD i (0, 0)) - Us i‖ * ‖toComplex B (V_fx.getD j (0, 0)) - Vs j‖
                    ≤ E_dft * ((W1 : ℝ) * E_dft) := mul_le_mul hu.1 hv.1 (norm_nonneg _) hE_nn
                  _ ≤ (M + 1) * ((W1 : ℝ) * E_dft) := mul_le_mul_of_nonneg_right hE_le (by positivity)
                  _ = (W1 : ℝ) * (M + 1) * E_dft := by ring
              have t2 : ‖(toComplex B (U_fx.getD i (0, 0)) - Us i) * Vs j‖ ≤
                  (W1 : ℝ) * (M + 1) * E_dft := by
                rw [norm_mul]
                calc ‖toComplex B (U_fx.getD i (0, 0)) - Us i‖ * ‖Vs j‖
                    ≤ E_dft * ((W1 : ℝ) * M) := mul_le_mul hu.1 hv.2 (norm_nonneg _) hE_nn
                  _ ≤ E_dft * ((W1 : ℝ) * (M + 1)) := by
                      refine mul_le_mul_of_nonneg_left ?_ hE_nn; nlinarith only [hW1_nn]
                  _ = (W1 : ℝ) * (M + 1) * E_dft := by ring
              have t3 : ‖Us i * (toComplex B (V_fx.getD j (0, 0)) - Vs j)‖ ≤
                  (W1 : ℝ) * (M + 1) * E_dft := by
                rw [norm_mul]
                calc ‖Us i‖ * ‖toComplex B (V_fx.getD j (0, 0)) - Vs j‖
                    ≤ M * ((W1 : ℝ) * E_dft) := mul_le_mul hu.2 hv.1 (norm_nonneg _) hM_nn
                  _ ≤ (M + 1) * ((W1 : ℝ) * E_dft) :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  _ = (W1 : ℝ) * (M + 1) * E_dft := by ring
              have htri : ‖(toComplex B (U_fx.getD i (0, 0)) - Us i) * (toComplex B (V_fx.getD j (0, 0)) - Vs j) +
                  (toComplex B (U_fx.getD i (0, 0)) - Us i) * Vs j +
                  Us i * (toComplex B (V_fx.getD j (0, 0)) - Vs j)‖ ≤
                  ‖(toComplex B (U_fx.getD i (0, 0)) - Us i) * (toComplex B (V_fx.getD j (0, 0)) - Vs j)‖ +
                  ‖(toComplex B (U_fx.getD i (0, 0)) - Us i) * Vs j‖ +
                  ‖Us i * (toComplex B (V_fx.getD j (0, 0)) - Vs j)‖ :=
                le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
              have hnn : 0 ≤ (W1 : ℝ) * (M + 1) * E_dft := by positivity
              linarith only [htri, t1, t2, t3, hnn]
            · have hzero : (∑ j' ∈ Finset.range Q,
                  ((if i + j' = r - η then toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j' (0, 0)) else 0) -
                   (if i + j' = r - η then Us i * Vs j' else 0))) = 0 := by
                refine Finset.sum_eq_zero fun j' hj' => ?_
                have hj'_lt : j' < Q := Finset.mem_range.mp hj'
                have hne' : ¬ (i + j' = r - η) := by omega
                simp [hne']
              rw [hzero, norm_zero]
              have hnn : 0 ≤ 4 * (W1 : ℝ) * (M + 1) * E_dft := by positivity
              exact hnn
          linarith only [hstepQ]
        have hraw_eq' : ((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) +
            ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I =
            ∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q,
              if i + j = r - η then toComplex B (U_fx.getD i (0, 0)) * toComplex B (V_fx.getD j (0, 0)) else 0 :=
          hraw_eq
        have htri : ‖toComplex B (fxShiftR B raw) -
            (∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q, if i + j = r - η then Us i * Vs j else 0)‖ ≤
            ‖toComplex B (fxShiftR B raw) -
              ((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) -
              ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I‖ +
            ‖((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) +
              ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I -
              (∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q, if i + j = r - η then Us i * Vs j else 0)‖ := by
          have hsub : toComplex B (fxShiftR B raw) -
              (∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q, if i + j = r - η then Us i * Vs j else 0) =
              (toComplex B (fxShiftR B raw) -
                ((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) -
                ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I) +
              (((((raw.1 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) +
                ((((raw.2 : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ B : ℝ) : ℂ) * Complex.I -
                (∑ i ∈ Finset.range Q, ∑ j ∈ Finset.range Q, if i + j = r - η then Us i * Vs j else 0)) := by ring
          rw [hsub]; exact norm_add_le _ _
        rw [hraw_eq'] at htri
        linarith only [htri, hshift_err, hsum_err]
    calc ‖∑ α ∈ Finset.range W1,
            ((∑ η ∈ Finset.range 2,
                toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
                  (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0))) -
             (∑ η ∈ Finset.range 2,
                (Polynomial.X ^ η *
                  (∑ i ∈ Finset.range Q, Polynomial.C (Fs (i * W1 + α)) * Polynomial.X ^ i) *
                  (∑ j ∈ Finset.range Q,
                    Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
                      Gs (j * W1 + β) * φC ((α + β) % W1)) * Polynomial.X ^ j)).coeff r))‖
        ≤ ∑ α ∈ Finset.range W1,
            ∑ η ∈ Finset.range 2,
              ‖toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q F_k α)
                  (stage2BuildV W1 Q B1 R2 P_f2 t G_k α η)).getD r (0, 0)) -
                (Polynomial.X ^ η *
                  (∑ i ∈ Finset.range Q, Polynomial.C (Fs (i * W1 + α)) * Polynomial.X ^ i) *
                  (∑ j ∈ Finset.range Q,
                    Polynomial.C (∑ β ∈ (Finset.range W1).filter (fun β => (α + β) / W1 = η),
                      Gs (j * W1 + β) * φC ((α + β) % W1)) * Polynomial.X ^ j)).coeff r‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
          rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _
      _ ≤ ∑ _α ∈ Finset.range W1, ∑ _η ∈ Finset.range 2,
            (4 * (Q : ℝ) * (W1 : ℝ) * (M + 1) * E_dft + 2 / (2 : ℝ) ^ B) :=
          Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun η hη => hterm_le α hα η hη
      _ = 8 * (Q * W1 : ℝ) * (W1 : ℝ) * (M + 1) * E_dft + 4 * (W1 : ℝ) / (2 : ℝ) ^ B := by
          simp; ring
  -- Now sum `hpair_err` across `q ∈ Finset.range pairExact.length`!
  have hsum_list :
      toComplex B (stage2AccumCoeff B W1 Q B1 R2 P_f2 t pairEvals r) =
      ∑ q ∈ Finset.range pairEvals.length,
        let p := pairEvals.getD q (fun _ => (0, 0), fun _ => (0, 0))
        ∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2,
          toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
            (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0)) := by
    unfold stage2AccumCoeff
    rw [toComplex_fxSumList]
    have hflatMap : ∀ {α β : Type} (xs : List α) (f : α → List β) (g : β → ℂ),
        ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
      intro α β xs f g; induction xs with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    have hrange_sum : ∀ (n : ℕ) (f : ℕ → ℂ),
        ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    have hlist_sum : ∀ {α : Type} [Inhabited α] (xs : List α) (f : α → ℂ),
        (xs.map f).sum = ∑ q ∈ Finset.range xs.length, f (xs.getD q default) := by
      intro α _ xs f
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
          List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
    rw [hflatMap pairEvals]
    have hmap1 : ∀ p : (ℕ → FxComplex) × (ℕ → FxComplex),
        (((List.range W1).flatMap fun α =>
            (List.range 2).map fun η =>
              (polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
                (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0)).map (toComplex B)).sum =
        ∑ α ∈ Finset.range W1, ∑ η ∈ Finset.range 2,
          toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
            (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0)) := by
      intro p
      have hfm := hflatMap (List.range W1) (fun α =>
          (List.range 2).map fun η =>
            (polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
              (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0)) (toComplex B)
      rw [hfm]
      have hinner : ∀ α, (((List.range 2).map fun η =>
          (polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
            (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0)).map (toComplex B)).sum =
          ∑ η ∈ Finset.range 2, toComplex B ((polyMulFxScaledShift B Q η (stage2BuildU W1 Q p.1 α)
            (stage2BuildV W1 Q B1 R2 P_f2 t p.2 α η)).getD r (0, 0)) := by
        intro α; rw [List.map_map]; exact hrange_sum 2 _
      simp_rw [hinner]
      exact hrange_sum W1 _
    simp_rw [hmap1]
    exact hlist_sum (α := (ℕ → FxComplex) × (ℕ → FxComplex)) pairEvals _
  rw [hsum_list, hlen]
  dsimp only [exactSum]
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_range_le pairExact.length _ fun q hq => ?_
  exact hpair_err _ _ _ _ (happrox q (hlen ▸ hq))

private lemma multiPair_precision_lt_half {K W3 W1 J A S : ℝ}
    (hK_nn : 0 ≤ K) (hW1_ge1 : 1 ≤ W1) (hW3_ge1 : 1 ≤ W3) (hJ_ge4 : 4 ≤ J) (hA_nn : 0 ≤ A)
    (hS_pos : 0 < S)
    (hPrec_r : 33554432 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 ≤ S) :
    let E_ch := 1000 * J ^ 2 / S
    let E_dft := 10 * J * (A + 1) * E_ch
    let M_dft := J * A
    let E_z := K * (8 * W3 * W1 * (M_dft + 1) * E_dft + 4 * W1 / S)
    let X_Z := K * W3 ^ 2 * M_dft ^ 2 + E_z
    2 / S + 10 * (X_Z + 1) * E_ch + E_z < 1 / 2 := by
  intro E_ch E_dft M_dft E_z X_Z
  have hEnn : 0 ≤ E_ch := by positivity
  have hsmall2 : E_ch ≤ 1 / 1000 := by
    dsimp only [E_ch]
    rw [div_le_iff₀ hS_pos]
    have h1 : (1 : ℝ) ≤ (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)))
            (by linarith))
          (one_le_pow₀ (by linarith)))
        (one_le_pow₀ (by linarith))
    have h2 : 1000000 * J ^ 2 ≤ 33554432 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1000000 * J ^ 2)
      nlinarith only [this, hJ_ge4]
    linarith only [h2, hPrec_r]
  set U : ℝ := (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2
  have hU_ge1 : (1 : ℝ) ≤ U :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)))
          (by linarith))
        (one_le_pow₀ (by linarith)))
      (one_le_pow₀ (by linarith))
  have hEz_le : E_z ≤ 100 * U * E_ch := by
    dsimp only [E_z, E_dft, M_dft]
    have h1 : J * A + 1 ≤ J * (A + 1) := by nlinarith only [hJ_ge4, hA_nn]
    have h2 : 8 * W3 * W1 * (J * A + 1) * (10 * J * (A + 1) * E_ch) ≤
        80 * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 * E_ch := by
      have hmul : W3 * W1 * (J * A + 1) * (J * (A + 1)) ≤
          (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 := by
        have hw3 : W3 ≤ (W3 + 1) ^ 2 := by nlinarith only [hW3_ge1]
        have hw1 : W1 ≤ W1 + 1 := by linarith
        have ha1 : W3 * W1 ≤ (W3 + 1) ^ 2 * (W1 + 1) :=
          mul_le_mul hw3 hw1 (by linarith) (by positivity)
        have ha2 : (J * A + 1) * (J * (A + 1)) ≤ J ^ 2 * (A + 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ J * (A + 1))
          linarith only [this]
        have := mul_le_mul ha1 ha2 (by positivity) (by positivity)
        linarith only [this]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 80)) hEnn
      linarith only [this]
    have h3 : 4 * W1 / S ≤ 4 * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 * E_ch := by
      dsimp only [E_ch]
      have h1_le : (1 : ℝ) ≤ (W3 + 1) ^ 2 * J ^ 4 * (A + 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))
          (one_le_pow₀ (by linarith))
      have hnum : 4 * W1 ≤ 4000 * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by
        have hw : W1 ≤ W1 + 1 := by linarith
        have := mul_le_mul hw h1_le (by norm_num) (by positivity)
        nlinarith only [this, hW1_ge1]
      have hdiv := div_le_div_of_nonneg_right hnum hS_pos.le
      have hrew : 4000 * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 / S =
          4 * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 * (1000 * J ^ 2 / S) := by ring
      linarith only [hdiv, hrew]
    have hsum : 8 * W3 * W1 * (J * A + 1) * (10 * J * (A + 1) * E_ch) + 4 * W1 / S ≤
        100 * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 * E_ch := by
      have hnn : 0 ≤ (W3 + 1) ^ 2 * (W1 + 1) * J ^ 2 * (A + 1) ^ 2 * E_ch := by positivity
      linarith only [h2, h3, hnn]
    have hK_le : K ≤ K + 1 := by linarith
    have hmul := mul_le_mul hK_le hsum (by positivity) (by linarith)
    dsimp only [U]; linarith only [hmul]
  have hXZ_le : X_Z + 1 ≤ 3 * U := by
    dsimp only [X_Z, M_dft]
    have hmain : K * W3 ^ 2 * (J * A) ^ 2 ≤ U := by
      dsimp only [U]
      have hK1 : K ≤ K + 1 := by linarith
      have hW3' : W3 ^ 2 ≤ (W3 + 1) ^ 2 := by nlinarith only [hW3_ge1]
      have hA' : A ^ 2 ≤ (A + 1) ^ 2 := by nlinarith only [hA_nn]
      have h1 : K * W3 ^ 2 ≤ (K + 1) * (W3 + 1) ^ 2 :=
        mul_le_mul hK1 hW3' (by positivity) (by positivity)
      have h2 : K * W3 ^ 2 ≤ (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) :=
        le_trans h1 (le_mul_of_one_le_right (by positivity) (by linarith))
      have h3 : (J * A) ^ 2 ≤ J ^ 2 * (A + 1) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hA' (sq_nonneg _)
      have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
      linarith only [h4]
    have hEz1 : E_z ≤ U := by
      have : 100 * E_ch ≤ 1 := by linarith only [hsmall2]
      have h1 := mul_le_mul_of_nonneg_left this (by linarith only [hU_ge1] : (0 : ℝ) ≤ U)
      linarith only [hEz_le, h1]
    linarith only [hmain, hEz1, hU_ge1]
  have h2S : 2 / S ≤ U * E_ch := by
    dsimp only [E_ch]
    have hnum : (2 : ℝ) ≤ U * (1000 * J ^ 2) := by
      have hJ2 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ (by linarith only [hJ_ge4])
      nlinarith only [hU_ge1, hJ2]
    have hdiv := div_le_div_of_nonneg_right hnum hS_pos.le
    have hrew : U * (1000 * J ^ 2) / S = U * (1000 * J ^ 2 / S) := by ring
    linarith only [hdiv, hrew]
  have hsum_le : 2 / S + 10 * (X_Z + 1) * E_ch + E_z ≤ 131 * U * E_ch := by
    have h10 : 10 * (X_Z + 1) * E_ch ≤ 30 * U * E_ch := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXZ_le (by norm_num : (0 : ℝ) ≤ 10)) hEnn
      linarith only [this]
    linarith only [h2S, h10, hEz_le]
  have h131 : 131 * U * E_ch < 1 / 2 := by
    dsimp only [E_ch]
    have hrew : 131 * U * (1000 * J ^ 2 / S) = (131000 * (U * J ^ 2)) / S := by ring
    rw [hrew, div_lt_iff₀ hS_pos]
    have hUJ2 : U * J ^ 2 = (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 := by
      dsimp only [U]; ring
    have hpos : (0 : ℝ) < U * J ^ 2 := by positivity
    rw [hUJ2] at hpos ⊢
    nlinarith only [hPrec_r, hpos]
  linarith only [hsum_le, h131]

/-- **Master Fixed-Point Multi-Pair Horizontal-Compressed Bluestein Exact Recovery Theorem:**
For any list of `K` pairs of sparse sequences `pairs` (supported on `[0, P * B2 * W3)`),
with transform length `J = 2^s ≥ 2 * P` (`s ≥ 2`), precision `B ≥ 4` satisfying
`2 ^ 25 * (K + 1) * (Q * W1 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 ≤ 2 ^ B`,
and all packed entries `≤ A`, the Stage 1 → Stage 2 → Stage 3 fixed-point Bluestein pipeline
recovers the EXACT nonnegative integer `I_{r, t}(m)` (weighted) and `E_r(m)` (unweighted)
for every channel `t ≤ B1`, `r < 2 * Q`, and `m < J`! -/
theorem multiPair_bluestein_round_exact
    {B s P W1 Q B1 R2 P_f2 A : ℕ}
    (hB : 4 ≤ B) (hs : 2 ≤ s) (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (h2P : 2 * P ≤ 2 ^ s)
    (cols : List ((ℕ → List ℕ) × (ℕ → List ℕ)))
    (hPrec : 2 ^ 25 * (cols.length + 1) * (Q * W1 + 1) ^ 2 * (W1 + 1) * (2 ^ s) ^ 4 * (A + 1) ^ 2 ≤ 2 ^ B)
    (hlen_col : ∀ q < cols.length, ∀ u < Q * W1,
      ((cols.getD q (fun _ => [], fun _ => [])).1 u).length ≤ P ∧
      ((cols.getD q (fun _ => [], fun _ => [])).2 u).length ≤ P)
    (hval_col : ∀ q < cols.length, ∀ u < Q * W1, ∀ j < P,
      ((cols.getD q (fun _ => [], fun _ => [])).1 u).getD j 0 ≤ A ∧
      ((cols.getD q (fun _ => [], fun _ => [])).2 u).getD j 0 ≤ A)
    (t : ℕ) :
    let J := 2 ^ s
    let p_om := halfAngleFixed (2 ^ B) s
    let ω_fx : FxComplex := ((p_om.1 : ℤ), (p_om.2 : ℤ))
    let pairDFTs : List ((ℕ → List FxComplex) × (ℕ → List FxComplex)) :=
      cols.map fun c =>
        (fun u => bluesteinDFTFixed B ω_fx (natListToFx B J (c.1 u)),
         fun v => bluesteinDFTFixed B ω_fx (natListToFx B J (c.2 v)))
    let Z : ℕ → ℕ → FxComplex := fun r k =>
      stage2AccumCoeff B W1 Q B1 R2 P_f2 t
        (pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))) r
    ∀ r < 2 * Q, ∀ m < J,
      fxRoundNat B ((bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0)) =
        (cols.map fun c =>
          ∑ u ∈ Finset.range (Q * W1), ∑ v ∈ Finset.range (Q * W1),
            if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
              polyMulNatCoeff (c.1 u) (c.2 v) m
            else 0).sum := by
  intro J p_om ω_fx pairDFTs Z r hr m hm
  have hJ_pos : 0 < J := by positivity
  have hJ_ge4 : (4 : ℝ) ≤ (J : ℝ) := by
    have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    exact_mod_cast this
  set S : ℝ := (2 : ℝ) ^ B
  have hS_pos : 0 < S := by positivity
  set K : ℕ := cols.length
  set W3 : ℕ := Q * W1
  have hPrec_r : (33554432 : ℝ) * ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
      (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 ≤ S := by
    have hnat : ((2 ^ 25 * (K + 1) * (W3 + 1) ^ 2 * (W1 + 1) * J ^ 4 * (A + 1) ^ 2 : ℕ) : ℝ) ≤
        ((2 ^ B : ℕ) : ℝ) := by exact_mod_cast hPrec
    push_cast at hnat
    simpa [K, W3, J, S] using hnat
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
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hW1_ge1 : (1 : ℝ) ≤ (W1 : ℝ) := by exact_mod_cast hW1
  have hW3_ge1 : (1 : ℝ) ≤ (W3 : ℝ) := by
    have : 1 ≤ Q * W1 := Nat.mul_pos hQ hW1
    exact_mod_cast this
  have hsmall2 : E_ch ≤ 1 / 1000 := by
    rw [hE_eq, div_le_iff₀ hS_pos]
    have h1a : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
    have h1b : (1 : ℝ) ≤ ((W3 : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h1c : (1 : ℝ) ≤ (W1 : ℝ) + 1 := by linarith
    have h1d : (1 : ℝ) ≤ (J : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have h1e : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    have hfac : (1 : ℝ) ≤ ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
        (J : ℝ) ^ 2 * ((A : ℝ) + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1a h1b) h1c) h1d) h1e
    have h1 : (J : ℝ) ^ 2 ≤ ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
        (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hfac (sq_nonneg (J : ℝ))
      linarith only [hmul]
    have hJ2_nn : (0 : ℝ) ≤ (J : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hPrec_r, h1, hJ2_nn]
  have hsmall2_1 : E_ch ≤ 1 := by linarith only [hsmall2]
  -- Exact complex sequences for each pair `q` and column `u`:
  let aC : ℕ → ℕ → ℕ → ℂ := fun q u j =>
    let xs := (cols.getD q (fun _ => [], fun _ => [])).1 u
    if j < xs.length then ((xs.getD j 0 : ℕ) : ℂ) else 0
  let bC : ℕ → ℕ → ℕ → ℂ := fun q v j =>
    let ys := (cols.getD q (fun _ => [], fun _ => [])).2 v
    if j < ys.length then ((ys.getD j 0 : ℕ) : ℂ) else 0
  let exactColDFT : ℕ → ℕ → ℕ → ℂ := fun q u k => dft J (aC q u) k
  let exactColDFTb : ℕ → ℕ → ℕ → ℂ := fun q v k => dft J (bC q v) k
  -- Step 1: Forward Bluestein DFT error bound per `(q, u, k)`:
  set E_dft : ℝ := 10 * (J : ℝ) * ((A : ℝ) + 1) * E_ch
  set M_dft : ℝ := (J : ℝ) * (A : ℝ)
  have hEdft_nn : 0 ≤ E_dft := by positivity
  have hMdft_nn : 0 ≤ M_dft := by positivity
  have hEdft_le : E_dft ≤ M_dft + 1 := by
    dsimp only [E_dft, M_dft]
    have h1 : 10 * (J : ℝ) * E_ch ≤ 1 := by
      rw [hE_eq]
      have hrew : 10 * (J : ℝ) * (1000 * (J : ℝ) ^ 2 / S) = 10000 * (J : ℝ) ^ 3 / S := by ring
      rw [hrew, div_le_one hS_pos]
      have h1a : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
      have h1b : (1 : ℝ) ≤ ((W3 : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have h1c : (1 : ℝ) ≤ (W1 : ℝ) + 1 := by linarith
      have h1d : (1 : ℝ) ≤ (J : ℝ) := by linarith
      have h1e : (1 : ℝ) ≤ ((A : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hfac : (1 : ℝ) ≤ ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
          (J : ℝ) * ((A : ℝ) + 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1a h1b) h1c) h1d) h1e
      have hJ3_nn : (0 : ℝ) ≤ (J : ℝ) ^ 3 := by positivity
      have hJ3 : (J : ℝ) ^ 3 ≤ ((K : ℝ) + 1) * ((W3 : ℝ) + 1) ^ 2 * ((W1 : ℝ) + 1) *
          (J : ℝ) ^ 4 * ((A : ℝ) + 1) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hfac hJ3_nn
        linarith only [hmul]
      nlinarith only [hPrec_r, hJ3, hJ3_nn]
    have hA1 : 0 ≤ (A : ℝ) + 1 := by linarith
    have hJA : (A : ℝ) + 1 ≤ (J : ℝ) * (A : ℝ) + 1 := by nlinarith only [hJ_ge4, hA_nn]
    have hmul : 10 * (J : ℝ) * E_ch * ((A : ℝ) + 1) ≤ 1 * ((A : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h1 hA1
    linarith only [hmul, hJA]
  have hdft_approx : ∀ k < J, ∀ q < K, ∀ u < W3,
      ‖toComplex B (((pairDFTs.getD q (fun _ => [], fun _ => [])).1 u).getD k (0, 0)) -
        exactColDFT q u k‖ ≤ E_dft ∧
      ‖toComplex B (((pairDFTs.getD q (fun _ => [], fun _ => [])).2 u).getD k (0, 0)) -
        exactColDFTb q u k‖ ≤ E_dft ∧
      ‖exactColDFT q u k‖ ≤ M_dft ∧
      ‖exactColDFTb q u k‖ ≤ M_dft := by
    intro k hk q hq u hu
    have hq_cols : q < cols.length := hq
    have hget_pd : pairDFTs.getD q (fun _ => [], fun _ => []) =
        (fun u => bluesteinDFTFixed B ω_fx (natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).1 u)),
         fun v => bluesteinDFTFixed B ω_fx (natListToFx B J ((cols.getD q (fun _ => [], fun _ => [])).2 v))) := by
      simp [pairDFTs, List.getD_eq_getElem?_getD, hq_cols]
    rw [hget_pd]
    set xs := (cols.getD q (fun _ => [], fun _ => [])).1 u
    set ys := (cols.getD q (fun _ => [], fun _ => [])).2 u
    have hxs_len : xs.length ≤ P := (hlen_col q hq u hu).1
    have hys_len : ys.length ≤ P := (hlen_col q hq u hu).2
    have hnorm_xs : ∀ j < J, ‖toComplex B ((natListToFx B J xs).getD j (0, 0))‖ ≤ (A : ℝ) := by
      intro j hj
      rw [toComplex_natListToFx B J xs hj, Complex.norm_natCast]
      by_cases hjx : j < xs.length
      · exact_mod_cast (hval_col q hq u hu j (by omega)).1
      · have hzero : xs.getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hzero]; simp [hA_nn]
    have hnorm_ys : ∀ j < J, ‖toComplex B ((natListToFx B J ys).getD j (0, 0))‖ ≤ (A : ℝ) := by
      intro j hj
      rw [toComplex_natListToFx B J ys hj, Complex.norm_natCast]
      by_cases hjy : j < ys.length
      · exact_mod_cast (hval_col q hq u hu j (by omega)).2
      · have hzero : ys.getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hzero]; simp [hA_nn]
    have hEq_a : ∀ j < J, toComplex B ((natListToFx B J xs).getD j (0, 0)) = aC q u j := by
      intro j hj
      rw [toComplex_natListToFx B J xs hj]
      change ((xs.getD j 0 : ℕ) : ℂ) = if j < xs.length then ((xs.getD j 0 : ℕ) : ℂ) else 0
      by_cases hjx : j < xs.length
      · simp [hjx]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjx)]
        have hzero : xs.getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hzero]; simp
    have hEq_b : ∀ j < J, toComplex B ((natListToFx B J ys).getD j (0, 0)) = bC q u j := by
      intro j hj
      rw [toComplex_natListToFx B J ys hj]
      change ((ys.getD j 0 : ℕ) : ℂ) = if j < ys.length then ((ys.getD j 0 : ℕ) : ℂ) else 0
      by_cases hjy : j < ys.length
      · simp [hjy]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjy)]
        have hzero : ys.getD j 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hzero]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have herr := bluesteinDFTFixed_error_le hJ_pos (norm_omega J) (omega_ne_zero J) hε_nn hω_err
        hsmall2_1 (natListToFx B J xs) (by simp [natListToFx]) hA_nn hnorm_xs hk
      have hsum_eq : (∑ j ∈ Finset.range J, toComplex B ((natListToFx B J xs).getD j (0, 0)) * (omega J) ^ (j * k)) =
          exactColDFT q u k := by
        unfold exactColDFT dft
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hEq_a j (Finset.mem_range.mp hj)]
      rw [hsum_eq] at herr
      exact herr
    · have herr := bluesteinDFTFixed_error_le hJ_pos (norm_omega J) (omega_ne_zero J) hε_nn hω_err
        hsmall2_1 (natListToFx B J ys) (by simp [natListToFx]) hA_nn hnorm_ys hk
      have hsum_eq : (∑ j ∈ Finset.range J, toComplex B ((natListToFx B J ys).getD j (0, 0)) * (omega J) ^ (j * k)) =
          exactColDFTb q u k := by
        unfold exactColDFTb dft
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hEq_b j (Finset.mem_range.mp hj)]
      rw [hsum_eq] at herr
      exact herr
    · unfold exactColDFT dft
      refine norm_sum_range_le J _ fun j hj => ?_
      rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one, ← hEq_a j hj]
      exact hnorm_xs j hj
    · unfold exactColDFTb dft
      refine norm_sum_range_le J _ fun j hj => ?_
      rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one, ← hEq_b j hj]
      exact hnorm_ys j hj
  -- Step 2: Stage 2 exact complex value `ZStar k` and its error bound:
  let ZStar : ℕ → ℂ := fun k =>
    ∑ q ∈ Finset.range K,
      ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
        if (u + v) / W1 = r then
          exactColDFT q u k * exactColDFTb q v k *
            (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
        else 0
  set E_z : ℝ := (K : ℝ) * (8 * (W3 : ℝ) * (W1 : ℝ) * (M_dft + 1) * E_dft + 4 * (W1 : ℝ) / S)
  have hZ_err : ∀ k < J, ‖toComplex B (Z r k) - ZStar k‖ ≤ E_z := by
    intro k hk
    let pEvals := pairDFTs.map fun pd => (fun u => (pd.1 u).getD k (0, 0), fun v => (pd.2 v).getD k (0, 0))
    let pExact := (List.range K).map fun q => (fun u => exactColDFT q u k, fun v => exactColDFTb q v k)
    have hlen_pe : pEvals.length = pExact.length := by simp [pEvals, pExact, pairDFTs, K]
    have hstep := stage2AccumCoeff_error_le (B := B) (W1 := W1) (Q := Q) (B1 := B1) (R2 := R2)
      (P_f2 := P_f2) (t := t) (by omega) (by omega) pEvals pExact hlen_pe hMdft_nn hEdft_nn hEdft_le
      (fun q hq u hu => by
        have hqK : q < cols.length := by simpa [pEvals, pairDFTs] using hq
        have h1 : (pEvals.getD q (fun _ => (0, 0), fun _ => (0, 0))) =
            (fun u => ((pairDFTs.getD q (fun _ => [], fun _ => [])).1 u).getD k (0, 0),
             fun v => ((pairDFTs.getD q (fun _ => [], fun _ => [])).2 v).getD k (0, 0)) := by
          have hqpd : q < pairDFTs.length := by simpa [pairDFTs] using hqK
          simp [pEvals, List.getD_eq_getElem?_getD, hqpd]
        have h2 : (pExact.getD q (fun _ => 0, fun _ => 0)) =
            (fun u => exactColDFT q u k, fun v => exactColDFTb q v k) := by
          have hqK' : q < K := hqK
          simp [pExact, List.getD_eq_getElem?_getD, hqK']
        rw [h1, h2]
        exact hdft_approx k hk q hqK u hu)
      hr
    have hZStar_eq : (∑ q ∈ Finset.range pExact.length,
        let p := pExact.getD q (fun _ => 0, fun _ => 0)
        ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
          if (u + v) / W1 = r then
            p.1 u * p.2 v * (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
          else 0) = ZStar k := by
      have hpL : pExact.length = K := by simp [pExact]
      rw [hpL]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqK : q < K := Finset.mem_range.mp hq
      have h2 : (pExact.getD q (fun _ => 0, fun _ => 0)) =
          (fun u => exactColDFT q u k, fun v => exactColDFTb q v k) := by
        simp [pExact, List.getD_eq_getElem?_getD, hqK]
      rw [h2]
    dsimp only [Z, E_z, W3, S] at hstep ⊢
    have hpL : pExact.length = K := by simp [pExact]
    rw [hZStar_eq, hpL] at hstep
    simpa only [Nat.cast_mul, pEvals] using hstep
  -- Step 3: Exact IDFT of `ZStar` equals the target nonnegative integer!
  set targetNat : ℕ :=
    (cols.map fun c =>
      ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
        if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
          polyMulNatCoeff (c.1 u) (c.2 v) m
        else 0).sum
  have hidft_exact : idft J ZStar m = (targetNat : ℂ) := by
    unfold idft
    dsimp only [ZStar]
    conv_lhs => arg 2; arg 2; ext k; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    have hq_term : ∀ q ∈ Finset.range K,
        ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
          (∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
            if (u + v) / W1 = r then
              exactColDFT q u k * exactColDFTb q v k *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0) * ((omega J)⁻¹) ^ (m * k)) =
        (((∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
          if (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then
            polyMulNatCoeff ((cols.getD q (fun _ => [], fun _ => [])).1 u)
              ((cols.getD q (fun _ => [], fun _ => [])).2 v) m
          else 0 : ℕ) : ℂ)) := by
      intro q hq
      have hqK : q < K := Finset.mem_range.mp hq
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hu' : u < W3 := Finset.mem_range.mp hu
      have hv' : v < W3 := Finset.mem_range.mp hv
      by_cases hc : (u + v) / W1 = r ∧ channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
      · simp only [hc.1, hc.2, ↓reduceIte, mul_one, and_self]
        have hconv := idft_dft_mul_eq_conv hJ_pos h2P (aC q u) (bC q v)
          (fun j hj => by
            have hl := (hlen_col q hqK u hu').1
            have hnot : ¬ (j < ((cols.getD q (fun _ => [], fun _ => [])).1 u).length) := by omega
            dsimp only [aC]; rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)])
          (fun j hj => by
            have hl := (hlen_col q hqK v hv').2
            have hnot : ¬ (j < ((cols.getD q (fun _ => [], fun _ => [])).2 v).length) := by omega
            dsimp only [bC]; rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)])
          hm
        change idft J (fun k => dft J (aC q u) k * dft J (bC q v) k) m = _
        rw [hconv]
        unfold polyMulNatCoeff
        set xs := (cols.getD q (fun _ => [], fun _ => [])).1 u
        set ys := (cols.getD q (fun _ => [], fun _ => [])).2 v
        have hxs_le : xs.length ≤ P := (hlen_col q hqK u hu').1
        have hys_le : ys.length ≤ P := (hlen_col q hqK v hv').2
        push_cast
        have hsub1 : (∑ j1 ∈ Finset.range P, ∑ j2 ∈ Finset.range P,
            if j1 + j2 = m then aC q u j1 * bC q v j2 else 0) =
            ∑ j1 ∈ Finset.range xs.length, ∑ j2 ∈ Finset.range ys.length,
              if j1 + j2 = m then ((xs.getD j1 0 : ℕ) : ℂ) * ((ys.getD j2 0 : ℕ) : ℂ) else 0 := by
          have hs1 : (∑ j1 ∈ Finset.range xs.length, ∑ j2 ∈ Finset.range P,
              if j1 + j2 = m then aC q u j1 * bC q v j2 else 0) =
              ∑ j1 ∈ Finset.range P, ∑ j2 ∈ Finset.range P,
                if j1 + j2 = m then aC q u j1 * bC q v j2 else 0 := by
            refine Finset.sum_subset (Finset.range_mono hxs_le) fun j1 _ hnot => ?_
            have hj1 : ¬ (j1 < xs.length) := by simpa [Finset.mem_range] using hnot
            refine Finset.sum_eq_zero fun j2 _ => ?_
            have ha0 : aC q u j1 = 0 := by
              change (if j1 < xs.length then ((xs.getD j1 0 : ℕ) : ℂ) else 0) = 0
              exact ite_eq_right_iff.mpr (fun h => absurd h hj1)
            simp [ha0]
          rw [← hs1]
          refine Finset.sum_congr rfl fun j1 hj1 => ?_
          have hj1' : j1 < xs.length := Finset.mem_range.mp hj1
          have ha1 : aC q u j1 = ((xs.getD j1 0 : ℕ) : ℂ) := by
            change (if j1 < xs.length then ((xs.getD j1 0 : ℕ) : ℂ) else 0) = _
            exact ite_eq_left_iff.mpr (fun h => absurd hj1' h)
          have hs2 : (∑ j2 ∈ Finset.range ys.length,
              if j1 + j2 = m then aC q u j1 * bC q v j2 else 0) =
              ∑ j2 ∈ Finset.range P, if j1 + j2 = m then aC q u j1 * bC q v j2 else 0 := by
            refine Finset.sum_subset (Finset.range_mono hys_le) fun j2 _ hnot => ?_
            have hj2 : ¬ (j2 < ys.length) := by simpa [Finset.mem_range] using hnot
            have hb0 : bC q v j2 = 0 := by
              change (if j2 < ys.length then ((ys.getD j2 0 : ℕ) : ℂ) else 0) = 0
              exact ite_eq_right_iff.mpr (fun h => absurd h hj2)
            simp [hb0]
          rw [← hs2]
          refine Finset.sum_congr rfl fun j2 hj2 => ?_
          have hj2' : j2 < ys.length := Finset.mem_range.mp hj2
          have hb1 : bC q v j2 = ((ys.getD j2 0 : ℕ) : ℂ) := by
            change (if j2 < ys.length then ((ys.getD j2 0 : ℕ) : ℂ) else 0) = _
            exact ite_eq_left_iff.mpr (fun h => absurd hj2' h)
          rw [ha1, hb1]
        rw [hsub1]
      · have hzero : ∀ k, (if (u + v) / W1 = r then
            exactColDFT q u k * exactColDFTb q v k *
              (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
          else 0) = 0 := by
          intro k
          by_cases h1 : (u + v) / W1 = r
          · have h2 : channelPhi B1 R2 P_f2 t ((u + v) % W1) ≠ true := fun h => hc ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp_rw [hzero, zero_mul, Finset.sum_const_zero, mul_zero]
        simp [hc]
    rw [Finset.sum_congr rfl hq_term]
    dsimp only [targetNat]
    have hsum_cast : ∀ {α : Type} [Inhabited α] (xs : List α) (f : α → ℕ),
        ((xs.map f).sum : ℂ) = ∑ q ∈ Finset.range xs.length, (f (xs.getD q default) : ℂ) := by
      intro α _ xs f
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons,
          Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]
    rw [hsum_cast (α := (ℕ → List ℕ) × (ℕ → List ℕ)) cols]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : q < cols.length := Finset.mem_range.mp hq
    simp [List.getD_eq_getElem?_getD, hq']
  -- Step 4: Bound `‖toComplex B (bluesteinIDFTFixed ...) - (targetNat : ℂ)‖ < 1 / 2`!
  have hZStar_norm : ∀ k < J, ‖ZStar k‖ ≤ (K : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 := by
    intro k hk
    dsimp only [ZStar]
    calc ‖∑ q ∈ Finset.range K, ∑ u ∈ Finset.range W3, ∑ v ∈ Finset.range W3,
            if (u + v) / W1 = r then
              exactColDFT q u k * exactColDFTb q v k *
                (if channelPhi B1 R2 P_f2 t ((u + v) % W1) = true then (1 : ℂ) else 0)
            else 0‖
        ≤ (K : ℝ) * ((W3 : ℝ) * ((W3 : ℝ) * M_dft ^ 2)) := by
          refine norm_sum_range_le K _ fun q hq => ?_
          refine norm_sum_range_le W3 _ fun u hu => ?_
          refine norm_sum_range_le W3 _ fun v hv => ?_
          by_cases h1 : (u + v) / W1 = r
          · simp only [h1, ↓reduceIte]
            by_cases h2 : channelPhi B1 R2 P_f2 t ((u + v) % W1) = true
            · simp only [h2, ↓reduceIte, mul_one, norm_mul]
              have hu' := (hdft_approx k hk q hq u hu).2.2.1
              have hv' := (hdft_approx k hk q hq v hv).2.2.2
              calc ‖exactColDFT q u k‖ * ‖exactColDFTb q v k‖ ≤ M_dft * M_dft :=
                    mul_le_mul hu' hv' (norm_nonneg _) hMdft_nn
                _ = M_dft ^ 2 := (sq M_dft).symm
            · simp [h2]; exact sq_nonneg M_dft
          · simp [h1]; exact sq_nonneg M_dft
      _ = (K : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 := by ring
  set X_Z : ℝ := (K : ℝ) * (W3 : ℝ) ^ 2 * M_dft ^ 2 + E_z
  have hXZ_nn : 0 ≤ X_Z := by positivity
  have hZ_norm : ∀ k < J, ‖toComplex B (((List.range J).map (Z r)).getD k (0, 0))‖ ≤ X_Z := by
    intro k hk
    have hget : ((List.range J).map (Z r)).getD k (0, 0) = Z r k := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hget]
    have h1 := norm_sub_norm_le (toComplex B (Z r k)) (ZStar k)
    have h2 := hZ_err k hk
    have h3 := hZStar_norm k hk
    linarith only [h1, h2, h3]
  -- Apply `bluesteinDFTFixed_error_le` to conjugate DFT inside `bluesteinIDFTFixed`:
  set dftConj := bluesteinDFTFixed B (fxConj ω_fx) ((List.range J).map (Z r))
  have hconj_err := bluesteinDFTFixed_error_le hJ_pos (by rw [norm_inv, norm_omega, inv_one])
    (inv_ne_zero (omega_ne_zero J)) hε_nn hω_conj_err hsmall2_1 ((List.range J).map (Z r))
    (by simp) hXZ_nn hZ_norm hm
  have hget_idft : (bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0) =
      (intDivPow2 s (dftConj.getD m (0, 0)).1, intDivPow2 s (dftConj.getD m (0, 0)).2) := by
    unfold bluesteinIDFTFixed
    have hlen_c : dftConj.length = J := by
      dsimp only [dftConj, bluesteinDFTFixed]; simp
    simp [dftConj, List.getD_eq_getElem?_getD, hlen_c, hm]
  have hshift_s_err : ‖toComplex B ((bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0)) -
      ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0))‖ ≤ 2 / S := by
    rw [hget_idft]
    set z0 := dftConj.getD m (0, 0)
    have h1 := abs_intDivPow2_sub_le s z0.1
    have h2 := abs_intDivPow2_sub_le s z0.2
    have hrew : toComplex B (intDivPow2 s z0.1, intDivPow2 s z0.2) - ((J : ℂ)⁻¹) * toComplex B z0 =
        Complex.ofReal (((intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)) / S) +
        Complex.ofReal (((intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)) / S) * Complex.I := by
      unfold toComplex
      have hS_ne : (2 : ℂ) ^ B ≠ 0 := pow_ne_zero B (by norm_num)
      have hJ_ne : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      push_cast [J, S]
      field_simp [hS_ne, hJ_ne]
      ring
    rw [hrew]
    calc ‖Complex.ofReal (((intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)) / S) +
          Complex.ofReal (((intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)) / S) * Complex.I‖
        ≤ ‖Complex.ofReal (((intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)) / S)‖ +
          ‖Complex.ofReal (((intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)) / S) * Complex.I‖ :=
          norm_add_le _ _
      _ = |((intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)) / S| +
          |((intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)) / S| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]; rfl
      _ = |(intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)| / S +
          |(intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)| / S := by
          rw [abs_div, abs_div, abs_of_pos hS_pos]
      _ ≤ 1 / S + 1 / S := by
          have h1' : |(intDivPow2 s z0.1 : ℝ) - (z0.1 : ℝ) / (J : ℝ)| ≤ 1 := by simpa [J] using h1
          have h2' : |(intDivPow2 s z0.2 : ℝ) - (z0.2 : ℝ) / (J : ℝ)| ≤ 1 := by simpa [J] using h2
          exact add_le_add (div_le_div_of_nonneg_right h1' hS_pos.le) (div_le_div_of_nonneg_right h2' hS_pos.le)
      _ = 2 / S := by ring
  have hidft_diff : ‖((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
        toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
      idft J ZStar m‖ ≤ E_z := by
    unfold idft
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ k ∈ Finset.range J,
        (toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m) -
         ZStar k * ((omega J)⁻¹) ^ (m * k))‖ ≤ (J : ℝ) * E_z := by
      refine norm_sum_range_le J _ fun k hk => ?_
      rw [mul_comm k m, ← sub_mul, norm_mul, norm_pow, norm_inv, norm_omega, inv_one, one_pow, mul_one]
      have hget : ((List.range J).map (Z r)).getD k (0, 0) = Z r k := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [hget]
      exact hZ_err k hk
    have hJpos_r : (0 : ℝ) < (J : ℝ) := by positivity
    calc (J : ℝ)⁻¹ * ‖∑ k ∈ Finset.range J, _‖ ≤ (J : ℝ)⁻¹ * ((J : ℝ) * E_z) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hJpos_r.le)
      _ = E_z := by field_simp [ne_of_gt hJpos_r]
  have hscaled_conj : ‖((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
      ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
        toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))‖ ≤
      10 * (X_Z + 1) * E_ch := by
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    have hJpos_r : (0 : ℝ) < (J : ℝ) := by positivity
    calc (J : ℝ)⁻¹ * ‖toComplex B (dftConj.getD m (0, 0)) - _‖
        ≤ (J : ℝ)⁻¹ * (10 * (J : ℝ) * (X_Z + 1) * E_ch) :=
          mul_le_mul_of_nonneg_left hconj_err (inv_nonneg.mpr hJpos_r.le)
      _ = 10 * (X_Z + 1) * E_ch := by field_simp [ne_of_gt hJpos_r]
  -- Combine all 3 error terms and show `< 1 / 2`!
  have htotal_err : ‖toComplex B ((bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0)) -
      (targetNat : ℂ)‖ ≤ 2 / S + 10 * (X_Z + 1) * E_ch + E_z := by
    rw [← hidft_exact]
    have hdecomp : toComplex B ((bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0)) - idft J ZStar m =
        (toComplex B ((bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0)) -
          ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0))) +
        (((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
          ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
            toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))) +
        (((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
            toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
          idft J ZStar m) := by ring
    rw [hdecomp]
    have htri := le_trans (norm_add_le
        ((toComplex B ((bluesteinIDFTFixed B s ω_fx ((List.range J).map (Z r))).getD m (0, 0)) -
            ((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0))) +
          (((J : ℂ)⁻¹) * toComplex B (dftConj.getD m (0, 0)) -
            ((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
              toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m))))
        (((J : ℂ)⁻¹) * (∑ k ∈ Finset.range J,
            toComplex B (((List.range J).map (Z r)).getD k (0, 0)) * ((omega J)⁻¹) ^ (k * m)) -
          idft J ZStar m))
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, hshift_s_err, hscaled_conj, hidft_diff]
  -- Bound `2 / S + 10 * (X_Z + 1) * E_ch + E_z < 1 / 2` via `multiPair_precision_lt_half`:
  have hlt_half : 2 / S + 10 * (X_Z + 1) * E_ch + E_z < 1 / 2 := by
    have h := multiPair_precision_lt_half hK_nn hW1_ge1 hW3_ge1 hJ_ge4 hA_nn hS_pos hPrec_r
    dsimp only [X_Z, E_z, E_dft, M_dft] at h ⊢
    rw [hE_eq]
    exact h
  exact fxRoundNat_exact (by omega) (lt_of_le_of_lt htotal_err hlt_half)

/-! ## Section 3: Stage 4 Carry Detection, Parity Folding & Overflow Witness Bounds -/

/-- Raw `W2`-block flag emission from companion channel `(I_vals, E_vals)` of length `2 * Q * J`
(indexed in row-major `(r, k)` order, `r < 2 Q, k < J`) on interval `[X, X + L)`. -/
def stage4FlagsFromCompanion (W1 W2 Q B2 R4 J X L x0 : ℕ)
    (I_vals E_vals : List ℕ) : List ℕ :=
  let W3 := Q * W1
  (List.range (2 * Q)).flatMap fun r =>
    (List.range J).flatMap fun k =>
      let idx := r * J + k
      let res := carryDetectFn (R4, (2 * B2, (I_vals.getD idx 0, E_vals.getD idx 0)))
      if res.1 then
        (List.range (2 * B2)).filterMap fun j =>
          let pos := x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1
          if X ≤ pos ∧ pos < X + L then some (pos / W2) else none
      else []

/-- Exact Stage-4 parity extraction + `(B2 - 1)`-overlap + `r ≥ Q` carry folding for channel `t < B1`
from recovered integer matrix `I_vals` (length `2 * Q * J`), returning a length-`(L / W1)` bit list
of XOR updates for `[X, X + L)`. -/
def stage4FoldChannel (W1 Q B2 R4 J X L x0 : ℕ) (I_vals : List ℕ) : List Bool :=
  let W3 := Q * W1
  let numW1 := L / W1
  (List.range numW1).map fun i =>
    let blk := X / W1 + i
    let blk3 := blk / Q
    let r' := blk % Q
    let xorBit := (Finset.range (2 * Q)).fold xor false fun r =>
      if r % Q = r' then
        (Finset.range J).fold xor false fun k =>
          let I := I_vals.getD (r * J + k) 0
          let par := (carryDetectFn (R4, (2 * B2, (I, 0)))).2
          (Finset.range (2 * B2)).fold xor false fun j =>
            if x0 / W3 + k * B2 + j + r / Q = blk3 then
              par.getD j false
            else false
      else false
    xorBit

private lemma fold_xor_decide_sum (s : Finset ℕ) (f : ℕ → ℕ) :
    s.fold xor false (fun x => decide (f x % 2 = 1)) = decide ((∑ x ∈ s, f x) % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcomm : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
    have hassoc : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩
    rw [Finset.fold_insert ha, ih, Finset.sum_insert ha, xor_decide_mod2]

/-- **Stage 4 Exactness on Unflagged `W2`-Blocks (Zero False Negatives):**
Assume `I_vals` and `E_vals` are the exact recovered weighted/unweighted integer matrices for
channel `t < B1` and companion `t = B1`. If a `W2`-block `j_w2` inside `[X, X + L)` is NOT emitted
in `stage4FlagsFromCompanion`, then for EVERY `W1`-subblock `i` inside `B_{j_w2}`, the folded parity
bit emitted by `stage4FoldChannel` equals the exact channel-`t` syndrome bit of
`r ↦ multiPairConv pairs (r - x0) % 2`! -/
theorem stage4_correct_on_unflagged
    {W1 W2 Q B1 B2 R2 P_f2 R4 P J X L x0 : ℕ}
    (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (hB2 : 1 ≤ B2) (hR4 : 1 ≤ R4)
    (_hW1W2 : W1 ∣ W2) (hW2W3 : W2 ∣ Q * W1)
    (hW3X : Q * W1 ∣ X) (hW3L : Q * W1 ∣ L) (hW3x0 : Q * W1 ∣ x0)
    (hx0X : x0 ≤ X) (h2PJ : 2 * P ≤ J)
    (pairs : List (List ℕ × List ℕ))
    (hpairs : ∀ p ∈ pairs, (∀ a ∈ p.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ p.2, b < P * B2 * (Q * W1)))
    (t : ℕ) (ht : t < B1)
    (I_t I_comp E_comp : List ℕ)
    (hIt : ∀ r < 2 * Q, ∀ k < J,
      I_t.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j * (2 ^ R4) ^ j)
    (hIcomp : ∀ r < 2 * Q, ∀ k < J,
      I_comp.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j * (2 ^ R4) ^ j)
    (hEcomp : ∀ r < 2 * Q, ∀ k < J,
      E_comp.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j)
    (i : ℕ) (hi : i < L / W1)
    (hunflagged : (X + i * W1) / W2 ∉ stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I_comp E_comp) :
    (stage4FoldChannel W1 Q B2 R4 J X L x0 I_t).getD i false =
      syndromeBit W1 R2 P_f2 t (fun u => decide (multiPairConv pairs (X + i * W1 + u - x0) % 2 = 1)) := by
  have hW3_pos : 0 < Q * W1 := Nat.mul_pos hQ hW1
  have hW2_pos : 0 < W2 := Nat.pos_of_dvd_of_pos hW2W3 hW3_pos
  have hW1X : W1 ∣ X := dvd_trans (dvd_mul_left W1 Q) hW3X
  have hget : (stage4FoldChannel W1 Q B2 R4 J X L x0 I_t).getD i false =
      let blk := X / W1 + i
      let blk3 := blk / Q
      let r' := blk % Q
      (Finset.range (2 * Q)).fold xor false fun r =>
        if r % Q = r' then
          (Finset.range J).fold xor false fun k =>
            let I := I_t.getD (r * J + k) 0
            let par := (carryDetectFn (R4, (2 * B2, (I, 0)))).2
            (Finset.range (2 * B2)).fold xor false fun j =>
              if x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
                par.getD j false
              else false
        else false := by
    simp [stage4FoldChannel, List.getD_eq_getElem?_getD, hi]
  rw [hget]
  set blk := X / W1 + i
  set blk3 := blk / Q
  set r' := blk % Q
  have hr' : r' < Q := Nat.mod_lt blk hQ
  have hXpos : X + i * W1 = (blk3 * Q + r') * W1 := by
    have h1 : blk3 * Q + r' = blk := by rw [mul_comm]; exact Nat.div_add_mod blk Q
    rw [h1]
    rcases hW1X with ⟨kx, rfl⟩
    have hdiv : W1 * kx / W1 = kx := Nat.mul_div_cancel_left kx hW1
    dsimp only [blk]; rw [hdiv]; ring
  have hpos_lt : X + i * W1 < X + L := by
    rcases hW3L with ⟨kl, rfl⟩
    have hLdiv : Q * W1 * kl / W1 = Q * kl := by
      have : Q * W1 * kl = W1 * (Q * kl) := by ring
      rw [this, Nat.mul_div_cancel_left _ hW1]
    rw [hLdiv] at hi
    have : i * W1 < (Q * kl) * W1 := Nat.mul_lt_mul_of_pos_right hi hW1
    have hmul : (Q * kl) * W1 = Q * W1 * kl := by ring
    omega
  -- Key step: for every `(r, k, j)` hitting `(blk3, r')`, the carry detector on `I_comp, E_comp`
  -- returned `false`, so `C_{r, t}(k, j) < 2^R4`, hence `par[j] = C_{r, t}(k, j) % 2`!
  have hpar_exact : ∀ r < 2 * Q, ∀ k < J, ∀ j < 2 * B2,
      r % Q = r' → x0 / (Q * W1) + k * B2 + j + r / Q = blk3 →
      ((carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0, 0)))).2).getD j false =
        decide (multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j % 2 = 1) := by
    intro r hr k hk j hj hrm hblk
    have hpos_eq : x0 + (k * B2 + j + r / Q) * (Q * W1) + (r % Q) * W1 = X + i * W1 := by
      rcases hW3x0 with ⟨kx0, rfl⟩
      have hdiv0 : Q * W1 * kx0 / (Q * W1) = kx0 := Nat.mul_div_cancel_left kx0 hW3_pos
      rw [hdiv0] at hblk
      rw [hXpos, hrm, ← hblk]; ring
    have hflag_false : (carryDetectFn (R4, (2 * B2, (I_comp.getD (r * J + k) 0, E_comp.getD (r * J + k) 0)))).1 = false := by
      by_contra htrue
      have ht1 : (carryDetectFn (R4, (2 * B2, (I_comp.getD (r * J + k) 0, E_comp.getD (r * J + k) 0)))).1 = true := by
        cases h : (carryDetectFn (R4, (2 * B2, (I_comp.getD (r * J + k) 0, E_comp.getD (r * J + k) 0)))).1 <;> simp_all
      apply hunflagged
      unfold stage4FlagsFromCompanion
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨r, hr, k, hk, ?_⟩
      simp only [ht1, ↓reduceIte, List.mem_filterMap, List.mem_range]
      refine ⟨j, hj, ?_⟩
      rw [hpos_eq]
      simp [hpos_lt]
    -- Apply `tmCarryDetect_spec` on `I_comp, E_comp`!
    have hspec := tmCarryDetect_spec (R4 := R4) (L := 2 * B2) hR4
      (fun j' => multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j')
    rw [← hIcomp r hr k hk, ← hEcomp r hr k hk] at hspec
    have hcomp_lt : ∀ j' < 2 * B2, multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j' < 2 ^ R4 :=
      hspec.1.mp hflag_false
    have ht_lt : ∀ j' < 2 * B2, multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j' < 2 ^ R4 :=
      fun j' hj' => lt_of_le_of_lt (multiPairBlockCoeff_le_companion ..) (hcomp_lt j' hj')
    -- Apply `tmCarryDetect_spec` on `I_t` (with its true `E_t`, noting `.2` depends ONLY on `I_t`!)
    have hspec_t := tmCarryDetect_spec (R4 := R4) (L := 2 * B2) hR4
      (fun j' => multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j')
    rw [← hIt r hr k hk] at hspec_t
    have ht_flag_false : (carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0,
        ∑ j' ∈ Finset.range (2 * B2), multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j')))).1 = false :=
      hspec_t.1.mpr ht_lt
    have hpar_j := (hspec_t.2 ht_flag_false j hj).2
    -- Note `(carryDetectFn (R4, (L, (I, E)))).2 = carryParities R4 L I` is independent of `E`!
    have hindep : (carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0, 0)))).2 =
        (carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0,
          ∑ j' ∈ Finset.range (2 * B2), multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j')))).2 := rfl
    rw [hindep, List.getD_eq_getElem?_getD, hpar_j, Option.getD_some]
  -- Collapse the 3 nested XOR folds into `(∑ r, ∑ k, ∑ j, ...) % 2`!
  have hinner_j : ∀ r ∈ Finset.range (2 * Q), ∀ k ∈ Finset.range J, r % Q = r' →
      ((Finset.range (2 * B2)).fold xor false fun j =>
        if x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
          ((carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0, 0)))).2).getD j false
        else false) =
      decide ((∑ j ∈ Finset.range (2 * B2),
        if r % Q = r' ∧ x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j
        else 0) % 2 = 1) := by
    intro r hr k hk hrm
    rw [← fold_xor_decide_sum]
    have hcongr : ∀ j ∈ Finset.range (2 * B2),
        (if x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
          ((carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0, 0)))).2).getD j false
        else false) =
        decide ((if r % Q = r' ∧ x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j
        else 0) % 2 = 1) := by
      intro j hj
      by_cases hblk : x0 / (Q * W1) + k * B2 + j + r / Q = blk3
      · simp only [hrm, hblk, and_self, ↓reduceIte]
        exact hpar_exact r (Finset.mem_range.mp hr) k (Finset.mem_range.mp hk)
          j (Finset.mem_range.mp hj) hrm hblk
      · simp [hblk]
    -- Apply `Finset.fold_congr`? Use `Finset.fold_congr` isn't standard name; prove via induction or `congr`:
    have hfc : ∀ (s : Finset ℕ) (f g : ℕ → Bool), (∀ x ∈ s, f x = g x) →
        s.fold xor false f = s.fold xor false g := by
      intro s f g hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hcomm : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
        have hassoc : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩
        rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self a s),
            ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
    exact hfc _ _ _ hcongr
  have hfc : ∀ (s : Finset ℕ) (f g : ℕ → Bool), (∀ x ∈ s, f x = g x) →
      s.fold xor false f = s.fold xor false g := by
    intro s f g hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hcomm : Std.Commutative xor := ⟨fun x y => by cases x <;> cases y <;> rfl⟩
      have hassoc : Std.Associative xor := ⟨fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩
      rw [Finset.fold_insert ha, Finset.fold_insert ha, hfg a (Finset.mem_insert_self a s),
          ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx))]
  have hfold_all :
      ((Finset.range (2 * Q)).fold xor false fun r =>
        if r % Q = r' then
          (Finset.range J).fold xor false fun k =>
            (Finset.range (2 * B2)).fold xor false fun j =>
              if x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
                ((carryDetectFn (R4, (2 * B2, (I_t.getD (r * J + k) 0, 0)))).2).getD j false
              else false
        else false) =
      decide ((∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range J, ∑ j ∈ Finset.range (2 * B2),
        if r % Q = r' ∧ x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j
        else 0) % 2 = 1) := by
    rw [← fold_xor_decide_sum]
    refine hfc _ _ _ fun r hr => ?_
    by_cases hrm : r % Q = r'
    · simp only [hrm, ↓reduceIte, true_and]
      rw [← fold_xor_decide_sum]
      refine hfc _ _ _ fun k hk => ?_
      simpa only [hrm, true_and] using hinner_j r hr k hk hrm
    · simp only [hrm, ↓reduceIte, false_and, Finset.sum_const_zero, Nat.zero_mod, zero_ne_one, decide_false]
  rw [hfold_all]
  -- Drop `k ≥ 2 * P` (where `multiPairBlockCoeff = 0`) and apply `sum_multiPairBlockCoeff_eq_block_sum`!
  have hdropJ : (∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range J, ∑ j ∈ Finset.range (2 * B2),
      if r % Q = r' ∧ x0 / (Q * W1) + k * B2 + j + r / Q = blk3 then
        multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j
      else 0) =
      ∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range (2 * P), ∑ j ∈ Finset.range (2 * B2),
        if r % Q = r' ∧ k * B2 + j + r / Q = blk3 - x0 / (Q * W1) then
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j
        else 0 := by
    have hx0_le_blk3 : x0 / (Q * W1) ≤ blk3 := by
      rcases hW3x0 with ⟨kx0, hx0⟩
      rcases hW3X with ⟨kX, hX⟩
      have hkx : kx0 ≤ kX := by nlinarith
      have hdiv0 : x0 / (Q * W1) = kx0 := by rw [hx0, Nat.mul_div_cancel_left kx0 hW3_pos]
      have hX_div : X / W1 = Q * kX := by
        have : X = W1 * (Q * kX) := by rw [hX]; ring
        rw [this, Nat.mul_div_cancel_left _ hW1]
      have hblk3_ge : kX ≤ blk3 := by
        dsimp only [blk3, blk]; rw [hX_div]
        have : Q * kX ≤ Q * kX + i := Nat.le_add_right _ _
        calc kX = Q * kX / Q := (Nat.mul_div_cancel_left kX hQ).symm
          _ ≤ (Q * kX + i) / Q := Nat.div_le_div_right this
      omega
    refine Finset.sum_congr rfl fun r _ => ?_
    symm
    refine Finset.sum_subset (Finset.range_mono h2PJ) ?_ |>.trans ?_
    · intro k _ hnot
      have hk_ge : 2 * P ≤ k := by simp only [Finset.mem_range] at hnot; omega
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r t k j = 0 := by
        have hpair0 : ∀ p : List ℕ × List ℕ, pairBlockCoeff W1 Q B1 B2 R2 P_f2 P p.1 p.2 r t k j = 0 := by
          intro p; unfold pairBlockCoeff
          refine Finset.sum_eq_zero fun k1 hk1 => Finset.sum_eq_zero fun k2 hk2 => ?_
          have h1 : k1 < P := Finset.mem_range.mp hk1
          have h2 : k2 < P := Finset.mem_range.mp hk2
          simp [show ¬ (k1 + k2 = k) by omega]
        unfold multiPairBlockCoeff
        induction pairs with
        | nil => simp
        | cons p ps _ => simp [hpair0]
      simp [h0]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      have hiff : (r % Q = r' ∧ k * B2 + j + r / Q = blk3 - x0 / (Q * W1)) ↔
          (r % Q = r' ∧ x0 / (Q * W1) + k * B2 + j + r / Q = blk3) := by omega
      by_cases hc : r % Q = r' ∧ k * B2 + j + r / Q = blk3 - x0 / (Q * W1)
      · simp [hc, hiff.mp hc]
      · have hc' : ¬ (r % Q = r' ∧ x0 / (Q * W1) + k * B2 + j + r / Q = blk3) := fun h => hc (hiff.mpr h)
        simp [hc, hc']
  rw [hdropJ, sum_multiPairBlockCoeff_eq_block_sum hW1 hQ hB2 hpairs t (blk3 - x0 / (Q * W1)) r' hr']
  rw [syndromeBit_sum_mod2]
  have hsum_eq : (∑ u' ∈ Finset.range W1,
      if channelPhi B1 R2 P_f2 t u' = true then
        multiPairConv pairs (((blk3 - x0 / (Q * W1)) * Q + r') * W1 + u')
      else 0) =
      ∑ u' ∈ Finset.range W1,
        if evalChannelPhi ((u', t), (R2, P_f2)) = true then
          multiPairConv pairs (X + i * W1 + u' - x0)
        else 0 := by
    refine Finset.sum_congr rfl fun u' _ => ?_
    have hphi : channelPhi B1 R2 P_f2 t u' = evalChannelPhi ((u', t), (R2, P_f2)) := by
      simp [channelPhi, ht]
    rw [hphi]
    have harg : ((blk3 - x0 / (Q * W1)) * Q + r') * W1 + u' = X + i * W1 + u' - x0 := by
      rcases hW3x0 with ⟨kx0, hx0⟩
      rcases hW3X with ⟨kX, hX⟩
      have hkx : kx0 ≤ kX := by nlinarith
      have hdiv0 : x0 / (Q * W1) = kx0 := by rw [hx0, Nat.mul_div_cancel_left kx0 hW3_pos]
      have hX_div : X / W1 = Q * kX := by
        have : X = W1 * (Q * kX) := by rw [hX]; ring
        rw [this, Nat.mul_div_cancel_left _ hW1]
      have hblk3_ge : kx0 ≤ blk3 := by
        dsimp only [blk3, blk]; rw [hX_div]
        have : Q * kX ≤ Q * kX + i := Nat.le_add_right _ _
        have : kX ≤ (Q * kX + i) / Q := by
          calc kX = Q * kX / Q := (Nat.mul_div_cancel_left kX hQ).symm
            _ ≤ (Q * kX + i) / Q := Nat.div_le_div_right this
        omega
      rw [hdiv0, hXpos]
      have hsub : (blk3 - kx0) * Q * W1 + kx0 * (Q * W1) = blk3 * Q * W1 := by
        calc (blk3 - kx0) * Q * W1 + kx0 * (Q * W1)
            = ((blk3 - kx0) + kx0) * (Q * W1) := by ring
          _ = blk3 * (Q * W1) := by rw [Nat.sub_add_cancel hblk3_ge]
          _ = blk3 * Q * W1 := by ring
      rw [hx0]
      have : Q * W1 * kx0 = kx0 * (Q * W1) := by ring
      have hmul1 : ((blk3 - kx0) * Q + r') * W1 = (blk3 - kx0) * Q * W1 + r' * W1 := by ring
      have hmul2 : (blk3 * Q + r') * W1 = blk3 * Q * W1 + r' * W1 := by ring
      omega
    rw [harg]
  rw [hsum_eq]

/-- **Stage 4 Overflow Witness Count Bound (Lemma 9(b)):**
Every raw flag emitted by `stage4FlagsFromCompanion` comes from a pair `(r, k)` witnessing at least
one `m0 ∈ [x0, x0 + 2 * P * B2 * W3)` with `2 ^ R4 ≤ W1 * multiPairConv pairs (m0 - x0)`,
and the total number of emitted raw flags is at most
`4 * (2 * B2) * #{m0 ∈ [0, 2 * P * B2 * W3) : 2 ^ R4 ≤ W1 * multiPairConv pairs m0}`! -/
theorem stage4_overflow_witness_bound
    {W1 W2 Q B1 B2 R2 P_f2 R4 P J X L x0 : ℕ}
    (hW1 : 1 ≤ W1) (hQ : 1 ≤ Q) (hB2 : 1 ≤ B2) (hR4 : 1 ≤ R4)
    (pairs : List (List ℕ × List ℕ))
    (hpairs : ∀ p ∈ pairs, (∀ a ∈ p.1, a < P * B2 * (Q * W1)) ∧ (∀ b ∈ p.2, b < P * B2 * (Q * W1)))
    (I_comp E_comp : List ℕ)
    (hIcomp : ∀ r < 2 * Q, ∀ k < J,
      I_comp.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j * (2 ^ R4) ^ j)
    (hEcomp : ∀ r < 2 * Q, ∀ k < J,
      E_comp.getD (r * J + k) 0 =
        ∑ j ∈ Finset.range (2 * B2),
          multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j) :
    let W3 := Q * W1
    let witnesses := (Finset.range (2 * P * B2 * W3)).filter
      (fun d => 2 ^ R4 ≤ W1 * multiPairConv pairs d)
    (stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I_comp E_comp).length ≤
      8 * B2 * witnesses.card := by
  intro W3 witnesses
  -- Define bad `(r, k)` pairs where `carryDetectFn` returns `true`
  set badPred : ℕ → ℕ → Bool := fun r k =>
    (carryDetectFn (R4, (2 * B2, (I_comp.getD (r * J + k) 0,
      E_comp.getD (r * J + k) 0)))).1 with hbadPred_def
  set badRK := (Finset.range (2 * Q) ×ˢ Finset.range J).filter fun rk => badPred rk.1 rk.2 = true
  -- Step 1: Total emitted flags ≤ 2 * B2 * badRK.card
  have hlen_le : (stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I_comp E_comp).length ≤
      2 * B2 * badRK.card := by
    unfold stage4FlagsFromCompanion
    rw [List.length_flatMap]
    have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    rw [hsum_range]
    have hinner : ∀ r ∈ Finset.range (2 * Q),
        ((List.range J).flatMap fun k =>
          if (carryDetectFn (R4, (2 * B2, (I_comp.getD (r * J + k) 0, E_comp.getD (r * J + k) 0)))).1 then
            (List.range (2 * B2)).filterMap fun j =>
              let pos := x0 + (k * B2 + j + r / Q) * W3 + (r % Q) * W1
              if X ≤ pos ∧ pos < X + L then some (pos / W2) else none
          else []).length ≤
        ∑ k ∈ Finset.range J, if badPred r k = true then 2 * B2 else 0 := by
      intro r _
      rw [List.length_flatMap, hsum_range]
      refine Finset.sum_le_sum fun k _ => ?_
      change (if badPred r k then _ else []).length ≤ _
      cases hb : badPred r k
      · simp
      · simp only [↓reduceIte]
        calc ((List.range (2 * B2)).filterMap _).length ≤ (List.range (2 * B2)).length :=
              List.length_filterMap_le _ _
          _ = 2 * B2 := List.length_range
    have hprod_sum : ∀ (A B : Finset ℕ) (p : ℕ → ℕ → Bool) (c : ℕ),
        (∑ r ∈ A, ∑ k ∈ B, if p r k = true then c else 0) =
        c * ((A ×ˢ B).filter fun rk => p rk.1 rk.2 = true).card := by
      intro A B p c
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter (p := fun rk : ℕ × ℕ => p rk.1 rk.2 = true) (f := fun _ => c)]
      simp [mul_comm]
    calc ∑ r ∈ Finset.range (2 * Q), _
        ≤ ∑ r ∈ Finset.range (2 * Q), ∑ k ∈ Finset.range J,
            if badPred r k = true then 2 * B2 else 0 := Finset.sum_le_sum hinner
      _ = 2 * B2 * badRK.card := hprod_sum _ _ badPred (2 * B2)
  -- Step 2: `badRK.card ≤ 4 * witnesses.card`!
  -- Every `(r, k) ∈ badRK` has `k < 2 * P`, and by `tmCarryDetect_spec` + `exists_witness_of_companion_ge`,
  -- there exists `j < 2 * B2` and `u' < W1` such that `d := ((k * B2 + j + r / Q) * Q + r % Q) * W1 + u' ∈ witnesses`.
  -- Conversely, each `d ∈ witnesses` fixes `r % Q = (d / W1) % Q` (at most 2 values of `r < 2 * Q`:
  -- `r % Q` and `r % Q + Q`) and `k * B2 + j + r / Q = d / W3` (since `j < 2 * B2`, `k * B2 ≤ d / W3 - r / Q < (k + 2) * B2`,
  -- so `k ∈ {(d / W3 - r / Q) / B2, (d / W3 - r / Q) / B2 - 1}` — at most 2 values of `k`!).
  -- Hence each `d ∈ witnesses` hits at most `2 * 2 = 4` pairs `(r, k)`!
  have hbad_le : badRK.card ≤ 4 * witnesses.card := by
    let coverSet : Finset (ℕ × ℕ) :=
      witnesses.biUnion fun d =>
        let r0 := (d / W1) % Q
        let b3 := d / W3
        let k0 := b3 / B2
        let k1 := (b3 - 1) / B2
        {(r0, k0), (r0, k0 - 1), (r0 + Q, k1), (r0 + Q, k1 - 1)}
    have hsub : badRK ⊆ coverSet := by
      intro ⟨r, k⟩ hrk
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hrk
      rcases hrk with ⟨⟨hr, hk⟩, hflag⟩
      have hspec := tmCarryDetect_spec (R4 := R4) (L := 2 * B2) hR4
        (fun j' => multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j')
      rw [← hIcomp r hr k hk, ← hEcomp r hr k hk] at hspec
      have hex_j : ∃ j < 2 * B2, 2 ^ R4 ≤ multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j := by
        by_contra hno
        push Not at hno
        have hf := hspec.1.mpr hno
        dsimp only [badPred] at hflag
        rw [hf] at hflag; cases hflag
      rcases hex_j with ⟨j, hj, hge⟩
      -- Note `k < 2 * P` because `2^R4 ≥ 2 > 0`, whereas `multiPairBlockCoeff = 0` for `k ≥ 2 * P`!
      have hk2P : k < 2 * P := by
        by_contra hgeP
        have h0 : multiPairBlockCoeff W1 Q B1 B2 R2 P_f2 P pairs r B1 k j = 0 := by
          have hp0 : ∀ p : List ℕ × List ℕ, pairBlockCoeff W1 Q B1 B2 R2 P_f2 P p.1 p.2 r B1 k j = 0 := by
            intro p; unfold pairBlockCoeff
            refine Finset.sum_eq_zero fun k1 hk1 => Finset.sum_eq_zero fun k2 hk2 => ?_
            have h1 := Finset.mem_range.mp hk1
            have h2 := Finset.mem_range.mp hk2
            simp [show ¬ (k1 + k2 = k) by omega]
          unfold multiPairBlockCoeff
          induction pairs with
          | nil => simp
          | cons p ps _ => simp [hp0]
        rw [h0] at hge
        have : 1 ≤ 2 ^ R4 := Nat.one_le_pow R4 2 (by decide)
        omega
      obtain ⟨u', hu', hwit⟩ := exists_witness_of_companion_ge hW1 hQ hB2 hpairs hr hk2P hj hge
      set d := ((k * B2 + j + r / Q) * Q + r % Q) * W1 + u'
      have hd_lt : d < 2 * P * B2 * W3 := by
        have hpos : 0 < multiPairConv pairs d := by
          by_contra h0
          have heq0 : multiPairConv pairs d = 0 := by omega
          rw [heq0, mul_zero] at hwit
          have : 1 ≤ 2 ^ R4 := Nat.one_le_pow R4 2 (by decide)
          omega
        -- Any `d` with `multiPairConv pairs d > 0` satisfies `d < 2 * P * B2 * W3`!
        have hbound : ∀ ps : List (List ℕ × List ℕ),
            (∀ p ∈ ps, (∀ a ∈ p.1, a < P * B2 * W3) ∧ (∀ b ∈ p.2, b < P * B2 * W3)) →
            0 < multiPairConv ps d → d < 2 * P * B2 * W3 := by
          intro ps hps hpos'
          induction ps with
          | nil => simp [multiPairConv] at hpos'
          | cons p ps' ih =>
            rw [multiPairConv_cons] at hpos'
            by_cases h1 : 0 < listConv p.1 p.2 d
            · have hp1 := hps p (List.mem_cons_self ..)
              rw [listConv_eq_sum_filter hp1.1 hp1.2] at h1
              by_contra hge_d
              have h2M : 2 * P * B2 * W3 = P * B2 * W3 + P * B2 * W3 := by ring
              have hzero : (∑ a ∈ Finset.range (P * B2 * W3), ∑ b ∈ Finset.range (P * B2 * W3),
                  if a + b = d then p.1.count a * p.2.count b else 0) = 0 := by
                refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
                have ha' := Finset.mem_range.mp ha
                have hb' := Finset.mem_range.mp hb
                simp [show ¬ (a + b = d) by omega]
              omega
            · exact ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) (by omega)
        exact hbound pairs hpairs hpos
      have hd_mem : d ∈ witnesses := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, hwit⟩
      rw [Finset.mem_biUnion]
      refine ⟨d, hd_mem, ?_⟩
      -- Show `(r, k)` is one of the 4 pairs for `d`!
      have hd_divW1 : d / W1 = (k * B2 + j + r / Q) * Q + r % Q := by
        dsimp only [d]; rw [add_comm, Nat.add_mul_div_right _ _ hW1, Nat.div_eq_of_lt hu', zero_add]
      have hd_r0 : (d / W1) % Q = r % Q := by
        rw [hd_divW1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt r hQ)]
      have hd_b3 : d / W3 = k * B2 + j + r / Q := by
        have hW3' : W3 = Q * W1 := rfl
        rw [hW3', mul_comm Q W1, ← Nat.div_div_eq_div_mul, hd_divW1,
            add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt (Nat.mod_lt r hQ), zero_add]
      have hr_div_lt : r / Q = 0 ∨ r / Q = 1 := by
        have hlt : r / Q < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
        match hq : r / Q, hlt with
        | 0, _ => left; rfl
        | 1, _ => right; rfl
      have hk_range : ∀ t : ℕ, t = k * B2 + j → k = t / B2 ∨ k = t / B2 - 1 := by
        intro t ht
        have hdiv : t / B2 = k + j / B2 := by
          rw [ht, add_comm, Nat.add_mul_div_right _ _ hB2, add_comm]
        have hjdiv : j / B2 = 0 ∨ j / B2 = 1 := by
          have hlt : j / B2 < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
          match hq : j / B2, hlt with
          | 0, _ => left; rfl
          | 1, _ => right; rfl
        rcases hjdiv with h0 | h1 <;> [left; right] <;> omega
      rcases hr_div_lt with h0 | h1
      · have hr_eq : r = r % Q := by
          have := Nat.div_add_mod r Q; rw [h0, mul_zero, zero_add] at this; exact this.symm
        have hb3 : d / W3 = k * B2 + j := by rw [hd_b3, h0, add_zero]
        rcases hk_range (d / W3) hb3 with hk0 | hk1
        · simp [hd_r0, ← hr_eq, ← hk0]
        · simp [hd_r0, ← hr_eq, ← hk1]
      · have hr_eq : r = r % Q + Q := by
          have := Nat.div_add_mod r Q; rw [h1, mul_one] at this; omega
        have hb3 : d / W3 - 1 = k * B2 + j := by rw [hd_b3, h1]; omega
        rcases hk_range (d / W3 - 1) hb3 with hk0 | hk1
        · simp [hd_r0, ← hr_eq, ← hk0]
        · simp [hd_r0, ← hr_eq, ← hk1]
    calc badRK.card ≤ coverSet.card := Finset.card_le_card hsub
      _ ≤ ∑ _d ∈ witnesses, 4 := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun d _ => ?_)
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
      _ = 4 * witnesses.card := by simp [mul_comm]
  calc (stage4FlagsFromCompanion W1 W2 Q B2 R4 J X L x0 I_comp E_comp).length
      ≤ 2 * B2 * badRK.card := hlen_le
    _ ≤ 2 * B2 * (4 * witnesses.card) := Nat.mul_le_mul_left _ hbad_le
    _ = 8 * B2 * witnesses.card := by ring

/-! ## Section 4: Harvey Odd Square-Prime Decomposition, Interval Partitions & Markov Bound -/

/-- Exact indicator of odd square-primes `m = a^2 * p` (`a ≥ 1` odd, `p ≥ 3` odd prime). -/
noncomputable def oddSquarePrimeIndicator (m : ℕ) : Bool :=
  @decide (∃ a p : ℕ, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p) (Classical.propDecidable _)

lemma oddSquarePrimeIndicator_eq_true_iff (m : ℕ) :
    oddSquarePrimeIndicator m = true ↔ ∃ a p : ℕ, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ m = a ^ 2 * p := by
  unfold oddSquarePrimeIndicator
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Clean uniqueness of `m = a^2 * p` for odd `a1, a2` and primes `p1, p2`. -/
theorem oddSquarePrime_unique_of_odd {a1 p1 a2 p2 : ℕ}
    (ha1 : Odd a1) (ha2 : Odd a2) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (heq : a1 ^ 2 * p1 = a2 ^ 2 * p2) :
    a1 = a2 ∧ p1 = p2 := by
  have ha1_ne : a1 ≠ 0 := by rcases ha1 with ⟨k, rfl⟩; omega
  have ha2_ne : a2 ≠ 0 := by rcases ha2 with ⟨k, rfl⟩; omega
  have hfac := congrArg (fun n => n.factorization p1) heq
  rw [Nat.factorization_mul (pow_ne_zero 2 ha1_ne) hp1.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 ha2_ne) hp2.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      hp1.factorization_self] at hfac
  have hp_eq : p1 = p2 := by
    by_contra hne
    have h0 : p2.factorization p1 = 0 := by
      rw [Nat.Prime.factorization hp2, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hne)]
    rw [h0, add_zero] at hfac
    omega
  subst hp_eq
  have hsq : a1 ^ 2 = a2 ^ 2 := Nat.eq_of_mul_eq_mul_right hp1.pos heq
  have ha_eq : a1 = a2 := by nlinarith
  exact ⟨ha_eq, rfl⟩

/-- Number of higher-power triples `(m, p, ν)` with `m ≥ 1` odd, `p ≥ 3` prime, `ν ≥ 2`, `m^2 * p^ν = x`. -/
def higherPowerCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x ×ˢ (Finset.Icc 3 x ×ˢ Finset.Icc 2 x)).filter
    (fun t => Odd t.1 ∧ t.2.1.Prime ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = x)).card

/-- For even `x`, `rH1 x = rH2 x = rH3 x = higherPowerCount x = 0` and `oddSquarePrimeIndicator x = false`. -/
lemma harvey_even_zero {x : ℕ} (heven : Even x) :
    PrimeMTM.rH1 x = 0 ∧ PrimeMTM.rH2 x = 0 ∧ PrimeMTM.rH3 x = 0 ∧
    higherPowerCount x = 0 ∧ oddSquarePrimeIndicator x = false := by
  rcases heven with ⟨k, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold PrimeMTM.rH1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨⟨m, hm⟩, heq⟩
    dsimp only at hm heq; subst hm
    have : (2 * m + 1) ^ 2 + 4 * b ^ 2 = 2 * (2 * m ^ 2 + 2 * m + 2 * b ^ 2) + 1 := by ring
    omega
  · unfold PrimeMTM.rH2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨⟨m, hm⟩, heq⟩
    dsimp only at hm heq; subst hm
    have : (2 * m + 1) ^ 2 + 2 * b ^ 2 = 2 * (2 * m ^ 2 + 2 * m + b ^ 2) + 1 := by ring
    omega
  · unfold PrimeMTM.rH3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨⟨m, hm⟩, hle, heq⟩
    dsimp only at hm hle heq; subst hm
    have hsq : 2 * b ^ 2 ≤ (2 * m + 1) ^ 2 := by nlinarith
    have : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
    omega
  · unfold higherPowerCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨m, p, e⟩ hmem ⟨hm, hp, heq⟩
    dsimp only at hm hp heq
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1).1
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hprod_odd : Odd (m ^ 2 * p ^ e) := (hm.pow).mul (hp_odd.pow)
    rw [heq] at hprod_odd
    rcases hprod_odd with ⟨r, hr⟩; omega
  · rw [Bool.eq_false_iff, ne_eq, oddSquarePrimeIndicator_eq_true_iff]
    rintro ⟨a, p, ha, hp, hp2, heq⟩
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hprod_odd : Odd (a ^ 2 * p) := (ha.pow).mul hp_odd
    rw [← heq] at hprod_odd
    rcases hprod_odd with ⟨r, hr⟩; omega

/-- **Exact Harvey Mod-2 Identity for the Odd Square-Prime Indicator `A`:**
For EVERY `x : ℕ` (odd or even!),
`(rH1 x + rH2 x + rH3 x + higherPowerCount x) % 2 = if oddSquarePrimeIndicator x then 1 else 0`! -/
theorem harvey_oddSquarePrime_mod2 (x : ℕ) :
    (PrimeMTM.rH1 x + PrimeMTM.rH2 x + PrimeMTM.rH3 x + higherPowerCount x) % 2 =
      if oddSquarePrimeIndicator x then 1 else 0 := by
  by_cases hodd : Odd x
  · have hid := PrimeMTM.harvey_total_identity hodd
    -- Split `rPow x` into `e = 1` and `e ≥ 2`:
    let S_all := (Finset.Icc 1 x ×ˢ (Finset.Icc 3 x ×ˢ Finset.Icc 1 x)).filter
      (fun t => Odd t.1 ∧ t.2.1.Prime ∧ t.1 ^ 2 * t.2.1 ^ t.2.2 = x)
    let S_1 := S_all.filter (fun t => t.2.2 = 1)
    let S_hi := S_all.filter (fun t => 2 ≤ t.2.2)
    have hrPow_eq : PrimeMTM.rPow x = S_all.card := by
      unfold PrimeMTM.rPow PrimeMTM.rPowPred S_all
      congr 1; ext t; simp only [Finset.mem_filter]; tauto
    have hShi_eq : higherPowerCount x = S_hi.card := by
      unfold higherPowerCount S_hi S_all
      congr 1; ext ⟨m, p, e⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm, hp, he⟩, hrest⟩; exact ⟨⟨⟨hm, hp, by omega, he.2⟩, hrest⟩, he.1⟩
      · rintro ⟨⟨⟨hm, hp, he⟩, hrest⟩, he2⟩; exact ⟨⟨hm, hp, he2, he.2⟩, hrest⟩
    have hdisj : Disjoint S_1 S_hi := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : S_all = S_1 ∪ S_hi := by
      ext t; simp only [Finset.mem_union, S_1, S_hi, Finset.mem_filter]
      constructor
      · intro ht
        have he1 : 1 ≤ t.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp ht).1).2).2).1
        by_cases h1 : t.2.2 = 1 <;> [left; right] <;> exact ⟨ht, by omega⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hcard_split : PrimeMTM.rPow x = S_1.card + higherPowerCount x := by
      rw [hrPow_eq, hShi_eq, hunion, Finset.card_union_of_disjoint hdisj]
    have hS1_card : S_1.card = if oddSquarePrimeIndicator x then 1 else 0 := by
      by_cases hex : ∃ a p : ℕ, Odd a ∧ p.Prime ∧ p ≠ 2 ∧ x = a ^ 2 * p
      · have htrue : oddSquarePrimeIndicator x = true :=
          (oddSquarePrimeIndicator_eq_true_iff x).mpr hex
        simp only [htrue, ↓reduceIte]
        rcases hex with ⟨a, p, ha, hp, hp2, hx_eq⟩
        have hsing : S_1 = {(a, p, 1)} := by
          ext ⟨m, q, e⟩
          simp only [S_1, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hm, hq, hmq⟩, rfl⟩
            simp only [pow_one] at hmq
            have hu := oddSquarePrime_unique_of_odd hm ha hq hp (hmq.trans hx_eq)
            exact ⟨hu.1, hu.2, rfl⟩
          · rintro ⟨hm_eq, hq_eq, he_eq⟩
            subst hm_eq; subst hq_eq; subst he_eq
            have ha1 : 1 ≤ m := by rcases ha with ⟨k, rfl⟩; omega
            have hp3 : 3 ≤ q := by have := hp.two_le; omega
            have hx1 : 1 ≤ x := by rcases hodd with ⟨k, rfl⟩; omega
            have ha_le : m ≤ x := by rw [hx_eq]; nlinarith only [ha1, hp3]
            have hp_le : q ≤ x := by rw [hx_eq]; exact Nat.le_mul_of_pos_left q (by nlinarith only [ha1])
            exact ⟨⟨⟨⟨ha1, ha_le⟩, ⟨hp3, hp_le⟩, ⟨le_rfl, hx1⟩⟩, ha, hp, by rw [pow_one, hx_eq]⟩, rfl⟩
        rw [hsing, Finset.card_singleton]
      · have hfalse : oddSquarePrimeIndicator x = false := by
          rw [Bool.eq_false_iff, ne_eq, oddSquarePrimeIndicator_eq_true_iff]; exact hex
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨m, q, e⟩ hmem
        simp only [S_1, S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
        rcases hmem with ⟨⟨⟨_, ⟨hq3, _⟩, _⟩, hm, hq, hmq⟩, rfl⟩
        simp only [pow_one] at hmq
        exact hex ⟨m, q, hm, hq, by omega, hmq.symm⟩
    have hmod1 : (PrimeMTM.rH1 x + PrimeMTM.rH2 x + PrimeMTM.rH3 x + higherPowerCount x) % 2 =
        (PrimeMTM.rPow x + higherPowerCount x) % 2 := by omega
    rw [hmod1, hcard_split, hS1_card]
    have h2h : (if oddSquarePrimeIndicator x = true then 1 else 0) + higherPowerCount x + higherPowerCount x =
        (if oddSquarePrimeIndicator x = true then 1 else 0) + 2 * higherPowerCount x := by ring
    rw [h2h, Nat.add_mul_mod_self_left]
    cases oddSquarePrimeIndicator x <;> simp
  · have heven : Even x := Nat.not_odd_iff_even.mp hodd
    rcases harvey_even_zero heven with ⟨h1, h2, h3, h4, h5⟩
    simp [h1, h2, h3, h4, h5]

/-- **Markov Overflow Witness Bound (Eq. (4.17) of `Paper/main.tex`):**
For any `X ≥ 1` and `T ≥ 1`, the number of integers `m ∈ [1, X]` with `τ(m) ≥ T` is at most
`X * (log X + 1)^3 / T^2`! -/
theorem tau_overflow_witness_card_le {X T : ℕ} (hX : 1 ≤ X) (hT : 1 ≤ T) :
    (((Finset.Icc 1 X).filter (fun m => T ≤ PrimeMTM.tau m)).card : ℝ) ≤
      (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 / (T : ℝ) ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
  rw [le_div_iff₀ hT2_pos]
  set S := (Finset.Icc 1 X).filter (fun m => T ≤ PrimeMTM.tau m)
  calc (S.card : ℝ) * (T : ℝ) ^ 2
      = ∑ _m ∈ S, (T : ℝ) ^ 2 := by simp
    _ ≤ ∑ m ∈ S, (PrimeMTM.tau m : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle : (T : ℝ) ≤ (PrimeMTM.tau m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2
        nlinarith only [hle, hT_pos]
    _ ≤ ∑ m ∈ Finset.Icc 1 X, (PrimeMTM.tau m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := PrimeMTM.sum_tau_sq_le hX

/-- Uniform prime-reciprocal sum bound `∑_{p ≤ N} 1/p ≤ log(log(max N 19)) + 3` for all `N : ℕ`
(directly wrapping `sum_inv_prime_gt_19_le`). -/
theorem sum_inv_prime_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (max N 19 : ℕ)) + 3 := by
  have h19 : ∑ p ∈ Nat.primesLE 19, (1 : ℝ) / (p : ℝ) ≤ 2 := by
    rw [PrimeMTM.primesLE_19_eq]
    norm_num
  have hlog19 : 1 ≤ Real.log (Real.log 19) := by
    have h1 : (2.91 : ℝ) < Real.log 19 := PrimeMTM.log_19_bounds.1
    have h2 : Real.exp 1 < 2.91 := by
      have := Real.exp_one_lt_d9
      linarith
    have h3 : (1 : ℝ) < Real.log (Real.log 19) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    linarith
  by_cases hN : 19 ≤ N
  · have hmax : max N 19 = N := max_eq_left hN
    rw [hmax]
    have hsub : Nat.primesLE 19 ⊆ Nat.primesLE N := by
      intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨le_trans hp.1 hN, hp.2⟩
    have hsplit : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE N \ Nat.primesLE 19, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ Nat.primesLE 19, (1 : ℝ) / (p : ℝ)) :=
      (Finset.sum_sdiff hsub).symm
    rw [hsplit]
    have hgt := PrimeMTM.sum_inv_prime_gt_19_le hN
    have hlog19_pos : 0 < Real.log 19 := by linarith [PrimeMTM.log_19_bounds.1]
    have hdiv_pos : 0 < 1.43 / Real.log 19 := div_pos (by norm_num) hlog19_pos
    linarith only [h19, hgt, hlog19, hdiv_pos]
  · have hmax : max N 19 = 19 := max_eq_right (by omega)
    rw [hmax]
    have hsub : Nat.primesLE N ⊆ Nat.primesLE 19 := by
      intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
    have hle : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Nat.primesLE 19, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith only [hle, h19, hlog19]

/-! ## Section 5: Pure Functional Generators & Interval Partition Identities for `H₁, H₂, H₃` -/

/-- Odd squares `a^2` in `[lo, hi)` shifted by `-lo` (ascending, strictly duplicate-free). -/
def oddSquaresShifted (lo hi : ℕ) : List ℕ :=
  let aStart := Nat.sqrt lo
  let aEnd := Nat.sqrt hi + 1
  ((List.range (aEnd - aStart + 1)).map (fun d => aStart + d)).filterMap fun a =>
    if a % 2 = 1 ∧ lo ≤ a ^ 2 ∧ a ^ 2 < hi then some (a ^ 2 - lo) else none

/-- Scaled squares `c * b^2` (`b ≥ 1`) in `[lo, hi)` shifted by `-lo` (for `H₁`: `c = 4`, `H₂`: `c = 2`). -/
def scaledSquaresShifted (c lo hi : ℕ) : List ℕ :=
  let bStart := max 1 (Nat.sqrt (lo / max 1 c))
  let bEnd := Nat.sqrt hi + 1
  ((List.range (bEnd - bStart + 1)).map (fun d => bStart + d)).filterMap fun b =>
    if 1 ≤ b ∧ lo ≤ c * b ^ 2 ∧ c * b ^ 2 < hi then some (c * b ^ 2 - lo) else none

/-- Reversed `2 b^2` values for `H₃`: `b ≥ 1` with `lo ≤ 4 b^2 < hi`, mapped to `topHalf - 2 b^2`
(where `topHalf = hi / 2`, assuming `2 ∣ hi`). -/
def h3ReversedSquares (lo hi : ℕ) : List ℕ :=
  let bStart := max 1 (Nat.sqrt (lo / 4))
  let bEnd := Nat.sqrt (hi / 4) + 1
  ((List.range (bEnd - bStart + 1)).map (fun d => bStart + d)).filterMap fun b =>
    if 1 ≤ b ∧ lo ≤ 4 * b ^ 2 ∧ 4 * b ^ 2 < hi then some (hi / 2 - 2 * b ^ 2) else none

lemma nodup_count_eq_ite {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) :
    l.count x = if x ∈ l then 1 else 0 := by
  by_cases hmem : x ∈ l
  · simp only [hmem, ↓reduceIte]
    have h1 := nodup_count_le_one h x
    have h2 := List.count_pos_iff.mpr hmem
    omega
  · simp only [hmem, ↓reduceIte]
    exact List.count_eq_zero.mpr hmem

private lemma filterMap_nodup_of_inj {α β : Type*} (f : α → Option β)
    (hinj : ∀ a1 a2 v, f a1 = some v → f a2 = some v → a1 = a2) :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup := by
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih hl.2
    | some v =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨a', ha', hfa'⟩
      exact hl.1 ((hinj a a' v hfa hfa') ▸ ha')

lemma oddSquaresShifted_nodup (lo hi : ℕ) : (oddSquaresShifted lo hi).Nodup := by
  unfold oddSquaresShifted
  refine filterMap_nodup_of_inj _ (fun a1 a2 v h1 h2 => ?_)
    (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have hv1 : a1 ^ 2 - lo = v := Option.some.inj h1
  have hv2 : a2 ^ 2 - lo = v := Option.some.inj h2
  have hsq : a1 ^ 2 = a2 ^ 2 := by omega
  nlinarith only [hsq]

lemma oddSquaresShifted_mem_iff (lo hi x : ℕ) :
    x ∈ oddSquaresShifted lo hi ↔ ∃ a : ℕ, Odd a ∧ lo ≤ a ^ 2 ∧ a ^ 2 < hi ∧ a ^ 2 - lo = x := by
  unfold oddSquaresShifted
  set aStart := Nat.sqrt lo
  set aEnd := Nat.sqrt hi + 1
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, _, hfa⟩
    split_ifs at hfa with hc
    exact ⟨a, ⟨a / 2, by omega⟩, hc.2.1, hc.2.2, Option.some.inj hfa⟩
  · rintro ⟨a, ⟨k, rfl⟩, hlo, hhi, hx⟩
    have hge : aStart ≤ 2 * k + 1 := (Nat.sqrt_le_sqrt hlo).trans_eq (by rw [sq, Nat.sqrt_eq])
    have hle : 2 * k + 1 ≤ aEnd := by
      have h1 : 2 * k + 1 ≤ Nat.sqrt hi := Nat.le_sqrt.mpr (by nlinarith only [hhi])
      omega
    refine ⟨2 * k + 1, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨(2 * k + 1) - aStart, List.mem_range.mpr (by omega), by omega⟩
    · simp [hlo, hhi, hx]

lemma scaledSquaresShifted_nodup {c : ℕ} (hc : 1 ≤ c) (lo hi : ℕ) :
    (scaledSquaresShifted c lo hi).Nodup := by
  unfold scaledSquaresShifted
  refine filterMap_nodup_of_inj _ (fun b1 b2 v h1 h2 => ?_)
    (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have hv1 : c * b1 ^ 2 - lo = v := Option.some.inj h1
  have hv2 : c * b2 ^ 2 - lo = v := Option.some.inj h2
  have hmul : c * b1 ^ 2 = c * b2 ^ 2 := by omega
  have hsq : b1 ^ 2 = b2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
  nlinarith only [hsq]

lemma scaledSquaresShifted_mem_iff {c : ℕ} (hc : 1 ≤ c) (lo hi x : ℕ) :
    x ∈ scaledSquaresShifted c lo hi ↔
      ∃ b : ℕ, 1 ≤ b ∧ lo ≤ c * b ^ 2 ∧ c * b ^ 2 < hi ∧ c * b ^ 2 - lo = x := by
  unfold scaledSquaresShifted
  set bStart := max 1 (Nat.sqrt (lo / max 1 c))
  set bEnd := Nat.sqrt hi + 1
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b, _, hfb⟩
    split_ifs at hfb with hcond
    exact ⟨b, hcond.1, hcond.2.1, hcond.2.2, Option.some.inj hfb⟩
  · rintro ⟨b, hb1, hlo, hhi, hx⟩
    have hge_sq : Nat.sqrt (lo / max 1 c) ≤ b := by
      rw [max_eq_right hc]
      have hdiv : lo / c ≤ b ^ 2 := Nat.div_le_of_le_mul (by nlinarith only [hlo])
      exact (Nat.sqrt_le_sqrt hdiv).trans_eq (by rw [sq, Nat.sqrt_eq])
    have hge : bStart ≤ b := max_le hb1 hge_sq
    have hle : b ≤ bEnd := by
      have h1 : b ≤ Nat.sqrt hi := Nat.le_sqrt.mpr (by nlinarith only [hc, hhi])
      omega
    refine ⟨b, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨b - bStart, List.mem_range.mpr (by omega), by omega⟩
    · simp [hb1, hlo, hhi, hx]

lemma h3ReversedSquares_nodup {lo hi : ℕ} (hhi : 2 ∣ hi) :
    (h3ReversedSquares lo hi).Nodup := by
  unfold h3ReversedSquares
  refine filterMap_nodup_of_inj _ (fun b1 b2 v h1 h2 => ?_)
    (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  have hv1 : hi / 2 - 2 * b1 ^ 2 = v := Option.some.inj h1
  have hv2 : hi / 2 - 2 * b2 ^ 2 = v := Option.some.inj h2
  have hle1 : 2 * b1 ^ 2 ≤ hi / 2 := by omega
  have hle2 : 2 * b2 ^ 2 ≤ hi / 2 := by omega
  have hsq : b1 ^ 2 = b2 ^ 2 := by omega
  nlinarith only [hsq]

lemma h3ReversedSquares_mem_iff {lo hi : ℕ} (hhi : 2 ∣ hi) (x : ℕ) :
    x ∈ h3ReversedSquares lo hi ↔
      ∃ b : ℕ, 1 ≤ b ∧ lo ≤ 4 * b ^ 2 ∧ 4 * b ^ 2 < hi ∧ hi / 2 - 2 * b ^ 2 = x := by
  unfold h3ReversedSquares
  set bStart := max 1 (Nat.sqrt (lo / 4))
  set bEnd := Nat.sqrt (hi / 4) + 1
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b, _, hfb⟩
    split_ifs at hfb with hcond
    exact ⟨b, hcond.1, hcond.2.1, hcond.2.2, Option.some.inj hfb⟩
  · rintro ⟨b, hb1, hlo, hhi', hx⟩
    have hge_sq : Nat.sqrt (lo / 4) ≤ b :=
      (Nat.sqrt_le_sqrt (Nat.div_le_of_le_mul (by omega))).trans_eq (by rw [sq, Nat.sqrt_eq])
    have hge : bStart ≤ b := max_le hb1 hge_sq
    have hle : b ≤ bEnd := by
      have hsq_le : b * b ≤ hi / 4 := by rw [← sq]; omega
      have h1 : b ≤ Nat.sqrt (hi / 4) := Nat.le_sqrt.mpr hsq_le
      omega
    refine ⟨b, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨b - bStart, List.mem_range.mpr (by omega), by omega⟩
    · simp [hb1, hlo, hhi', hx]

/-- **Exact `H₁` & `H₂` Block-Partition Identity (Remark 4 & Proposition 1):**
For `c ∈ {2, 4}` (specifically any `c ≥ 1`), any `L ≥ 1`, and any `X`, partitioning `[0, X + L)`
into `r + 1` blocks `[i * L, (i + 1) * L)` (`i ≤ (X + L - 1) / L`):
- Interior blocks `i` with `(i + 1) * L ≤ X` pair `a^2 ∈ [i * L, (i + 1) * L)` with
  `c * b^2 ∈ [X - (i + 1) * L, X + L - i * L)` (length `2 * L`), all sharing the IDENTICAL
  shift `x0 = X - L`!
- Boundary blocks `i` with `X < (i + 1) * L` and `i * L < X + L` (at most 2 blocks!) pair
  `a^2 ∈ [i * L, min ((i + 1) * L) (X + L))` with `c * b^2 ∈ [0, X + L - i * L)` with shift `i * L`!
The sum of `listConv` over all interior and boundary pairs equals the exact representation count
`#{(a, b) : a odd, b ≥ 1, a^2 + c * b^2 = m}` for EVERY `m ∈ [X, X + L)`! -/
theorem h12_interval_partition {c L X m : ℕ} (hc : 1 ≤ c) (hL : 1 ≤ L)
    (hm_lo : X ≤ m) (hm_hi : m < X + L) :
    let numBlocks := (X + L - 1) / L + 1
    let interiorPairs : List (List ℕ × List ℕ) :=
      ((List.range numBlocks).filter (fun i => (i + 1) * L ≤ X)).map fun i =>
        (oddSquaresShifted (i * L) ((i + 1) * L),
         scaledSquaresShifted c (X - (i + 1) * L) (X + L - i * L))
    let boundaryPairs : List (ℕ × (List ℕ × List ℕ)) :=
      ((List.range numBlocks).filter (fun i => X < (i + 1) * L ∧ i * L < X + L)).map fun i =>
        (i * L,
         (oddSquaresShifted (i * L) (min ((i + 1) * L) (X + L)),
          scaledSquaresShifted c 0 (X + L - i * L)))
    multiPairConv interiorPairs (m - (X - L)) +
      (boundaryPairs.map fun p => if p.1 ≤ m then listConv p.2.1 p.2.2 (m - p.1) else 0).sum =
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
      (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)).card := by
  intro numBlocks interiorPairs boundaryPairs
  set S_all := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)
  have hsingle_pair : ∀ (loA hiA loB hiB shift : ℕ),
      loA + loB = shift → shift ≤ m →
      (∀ a b, Odd a → 1 ≤ b → loA ≤ a ^ 2 → a ^ 2 < hiA → a ^ 2 + c * b ^ 2 = m →
        loB ≤ c * b ^ 2 ∧ c * b ^ 2 < hiB) →
      listConv (oddSquaresShifted loA hiA) (scaledSquaresShifted c loB hiB) (m - shift) =
      (S_all.filter (fun p => loA ≤ p.1 ^ 2 ∧ p.1 ^ 2 < hiA)).card := by
    intro loA hiA loB hiB shift hsh hshm hcov
    set M := hiA + hiB + 1
    have hxsM : ∀ x ∈ oddSquaresShifted loA hiA, x < M := by
      intro x hx
      rcases (oddSquaresShifted_mem_iff loA hiA x).mp hx with ⟨a, _, _, hhi, rfl⟩
      omega
    have hysM : ∀ y ∈ scaledSquaresShifted c loB hiB, y < M := by
      intro y hy
      rcases (scaledSquaresShifted_mem_iff hc loB hiB y).mp hy with ⟨b, _, _, hhi, rfl⟩
      omega
    rw [listConv_eq_sum_filter hxsM hysM]
    set T := (Finset.range M ×ˢ Finset.range M).filter fun xy =>
      xy.1 + xy.2 = m - shift ∧ xy.1 ∈ oddSquaresShifted loA hiA ∧ xy.2 ∈ scaledSquaresShifted c loB hiB
    have hsum_eq_T : (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
        if x + y = m - shift then (oddSquaresShifted loA hiA).count x *
          (scaledSquaresShifted c loB hiB).count y else 0) = T.card := by
      rw [← Finset.sum_product', Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [nodup_count_eq_ite (oddSquaresShifted_nodup loA hiA) xy.1,
          nodup_count_eq_ite (scaledSquaresShifted_nodup hc loB hiB) xy.2]
      by_cases h1 : xy.1 + xy.2 = m - shift <;>
        by_cases h2 : xy.1 ∈ oddSquaresShifted loA hiA <;>
        by_cases h3 : xy.2 ∈ scaledSquaresShifted c loB hiB <;>
        simp [h1, h2, h3]
    rw [hsum_eq_T]
    symm
    refine Finset.card_bij (fun p _ => (p.1 ^ 2 - loA, c * p.2 ^ 2 - loB)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpS, hloA, hhiA⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpS
      rcases hpS with ⟨⟨⟨_, _⟩, ⟨hb1, _⟩⟩, ha_odd, hsum⟩
      have hB := hcov p.1 p.2 ha_odd hb1 hloA hhiA hsum
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega,
        (oddSquaresShifted_mem_iff loA hiA _).mpr ⟨p.1, ha_odd, hloA, hhiA, rfl⟩,
        (scaledSquaresShifted_mem_iff hc loB hiB _).mpr ⟨p.2, hb1, hB.1, hB.2, rfl⟩⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter] at hp1 hp2
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hsq1 : p1.1 ^ 2 = p2.1 ^ 2 := by omega
      have ha : p1.1 = p2.1 := by nlinarith only [hsq1]
      have hsum1 := (Finset.mem_filter.mp hp1.1).2.2
      have hsum2 := (Finset.mem_filter.mp hp2.1).2.2
      have hmul : c * p1.2 ^ 2 = c * p2.2 ^ 2 := by rw [ha] at hsum1; omega
      have hsq2 : p1.2 ^ 2 = p2.2 ^ 2 :=
        Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hb : p1.2 = p2.2 := by nlinarith only [hsq2]
      exact Prod.ext ha hb
    · intro xy hxy
      rw [Finset.mem_filter] at hxy
      rcases hxy with ⟨_, hsum_xy, hmem1, hmem2⟩
      rcases (oddSquaresShifted_mem_iff loA hiA xy.1).mp hmem1 with ⟨a, ha_odd, hloA, hhiA, hax⟩
      rcases (scaledSquaresShifted_mem_iff hc loB hiB xy.2).mp hmem2 with ⟨b, hb1, hloB, hhiB, hby⟩
      have hsum : a ^ 2 + c * b ^ 2 = m := by omega
      have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
      have ha_le : a ≤ m := by nlinarith only [ha1, hsum]
      have hb_le : b ≤ m := by nlinarith only [hc, hb1, hsum]
      refine ⟨(a, b), ?_, Prod.ext hax hby⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩, ha_odd, hsum⟩, hloA, hhiA⟩
  -- Rewrite LHS as sum over `i ∈ Finset.range numBlocks` of `(S_all.filter (i*L ≤ a^2 < (i+1)*L)).card`!
  have hsum_range : ∀ (l : List ℕ) (f : ℕ → ℕ),
      l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    intro l f hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      have hnot : a ∉ l.toFinset := by simpa using hl.1
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hl.2]
  have hL1 : multiPairConv interiorPairs (m - (X - L)) =
      ∑ i ∈ (Finset.range numBlocks).filter (fun i => (i + 1) * L ≤ X),
        (S_all.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L)).card := by
    dsimp only [multiPairConv, interiorPairs]
    rw [List.map_map, hsum_range _ _ (List.Nodup.filter _ List.nodup_range)]
    have htf : ((List.range numBlocks).filter (fun i => (i + 1) * L ≤ X)).toFinset =
        (Finset.range numBlocks).filter (fun i => (i + 1) * L ≤ X) := by
      ext i; simp
    rw [htf]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiX : (i + 1) * L ≤ X := (Finset.mem_filter.mp hi).2
    have hshift : i * L + (X - (i + 1) * L) = X - L := by
      have : (i + 1) * L = i * L + L := by ring
      omega
    exact hsingle_pair (i * L) ((i + 1) * L) (X - (i + 1) * L) (X + L - i * L) (X - L)
      hshift (by omega) (fun a b _ _ hlo hhi hsum => by omega)
  have hL2 : (boundaryPairs.map fun p => if p.1 ≤ m then listConv p.2.1 p.2.2 (m - p.1) else 0).sum =
      ∑ i ∈ (Finset.range numBlocks).filter (fun i => X < (i + 1) * L ∧ i * L < X + L),
        (S_all.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L)).card := by
    dsimp only [boundaryPairs]
    rw [List.map_map, hsum_range _ _ (List.Nodup.filter _ List.nodup_range)]
    have htf : ((List.range numBlocks).filter (fun i => X < (i + 1) * L ∧ i * L < X + L)).toFinset =
        (Finset.range numBlocks).filter (fun i => X < (i + 1) * L ∧ i * L < X + L) := by
      ext i; simp
    rw [htf]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [Function.comp_apply]
    by_cases him : i * L ≤ m
    · simp only [him, ↓reduceIte]
      rw [hsingle_pair (i * L) (min ((i + 1) * L) (X + L)) 0 (X + L - i * L) (i * L)
        (add_zero _) him (fun a b _ _ hlo hhi hsum => by omega)]
      congr 1; ext p
      simp only [Finset.mem_filter, lt_min_iff]
      constructor
      · rintro ⟨hpS, hlo, h1, _⟩; exact ⟨hpS, hlo, h1⟩
      · rintro ⟨hpS, hlo, h1⟩
        have hsum := (Finset.mem_filter.mp hpS).2.2
        exact ⟨hpS, hlo, h1, by omega⟩
    · simp only [him, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hpS ⟨hlo, _⟩
      have hsum := (Finset.mem_filter.mp hpS).2.2
      omega
  rw [hL1, hL2]
  -- Disjoint union of interior + boundary covers every `i < numBlocks`!
  have hdisj : Disjoint
      ((Finset.range numBlocks).filter (fun i => (i + 1) * L ≤ X))
      ((Finset.range numBlocks).filter (fun i => X < (i + 1) * L ∧ i * L < X + L)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [← Finset.sum_union hdisj]
  have hunion : ((Finset.range numBlocks).filter (fun i => (i + 1) * L ≤ X)) ∪
      ((Finset.range numBlocks).filter (fun i => X < (i + 1) * L ∧ i * L < X + L)) =
      Finset.range numBlocks := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      by_cases h1 : (i + 1) * L ≤ X
      · left; exact ⟨hi, h1⟩
      · right
        have hlt : i * L < X + L := by
          have hi_le : i ≤ (X + L - 1) / L := by dsimp only [numBlocks] at hi; omega
          have hmul : i * L ≤ ((X + L - 1) / L) * L := Nat.mul_le_mul_right L hi_le
          have hdiv := Nat.div_mul_le_self (X + L - 1) L
          omega
        exact ⟨hi, by omega, hlt⟩
  rw [hunion]
  -- Partition `S_all` by `p.1 ^ 2 / L ∈ Finset.range numBlocks`!
  have hpart : (∑ i ∈ Finset.range numBlocks,
      (S_all.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L)).card) =
      (S_all.biUnion (fun p => {p})).card := by
    have hbij : ∑ i ∈ Finset.range numBlocks,
        (S_all.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L)).card =
        ((Finset.range numBlocks).biUnion (fun i =>
          S_all.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L))).card := by
      rw [Finset.card_biUnion]
      intro i1 _ i2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i1 + 1) * L ≤ i2 * L := Nat.mul_le_mul_right L hlt
        omega
      · have : (i2 + 1) * L ≤ i1 * L := Nat.mul_le_mul_right L hgt
        omega
    rw [hbij]
    congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hpS, _, _⟩; exact ⟨p, hpS, rfl⟩
    · rintro ⟨q, hqS, rfl⟩
      have hsum := (Finset.mem_filter.mp hqS).2.2
      have ha_lt : p.1 ^ 2 < X + L := by omega
      have hi_lt : p.1 ^ 2 / L < numBlocks := by
        dsimp only [numBlocks]
        have : p.1 ^ 2 ≤ X + L - 1 := by omega
        have := Nat.div_le_div_right (c := L) this
        omega
      have hlo : (p.1 ^ 2 / L) * L ≤ p.1 ^ 2 := Nat.div_mul_le_self (p.1 ^ 2) L
      have hhi : p.1 ^ 2 < (p.1 ^ 2 / L + 1) * L := by
        have hdm := Nat.div_add_mod (p.1 ^ 2) L
        have hml := Nat.mod_lt (p.1 ^ 2) hL
        have hcomm : L * (p.1 ^ 2 / L) = p.1 ^ 2 / L * L := mul_comm _ _
        have hmul : (p.1 ^ 2 / L + 1) * L = p.1 ^ 2 / L * L + L := by ring
        omega
      exact ⟨p.1 ^ 2 / L, hi_lt, hqS, hlo, hhi⟩
  rw [hpart]
  have : S_all.biUnion (fun p => {p}) = S_all := by ext p; simp
  rw [this]

private lemma h3_pair_card {m loA hiA loB hiB shift : ℕ}
    (hhiB_ev : 2 ∣ hiB) (hsep : hiB ≤ loA) (hsh : shift + hiB / 2 = loA) (hshm : shift ≤ m) :
    let S_all := (Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 m).filter
      (fun p => Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = m)
    listConv (oddSquaresShifted loA hiA) (h3ReversedSquares loB hiB) (m - shift) =
      (S_all.filter (fun p => loA ≤ p.1 ^ 2 ∧ p.1 ^ 2 < hiA ∧ loB ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < hiB)).card := by
  intro S_all
  set M := hiA + hiB + 1
  have hxsM : ∀ x ∈ oddSquaresShifted loA hiA, x < M := by
    intro x hx
    rcases (oddSquaresShifted_mem_iff loA hiA x).mp hx with ⟨a, _, _, hhi, rfl⟩
    omega
  have hysM : ∀ y ∈ h3ReversedSquares loB hiB, y < M := by
    intro y hy
    rcases (h3ReversedSquares_mem_iff hhiB_ev y).mp hy with ⟨b, _, _, hhi, rfl⟩
    omega
  rw [listConv_eq_sum_filter hxsM hysM]
  set T := (Finset.range M ×ˢ Finset.range M).filter fun xy =>
    xy.1 + xy.2 = m - shift ∧ xy.1 ∈ oddSquaresShifted loA hiA ∧ xy.2 ∈ h3ReversedSquares loB hiB
  have hsum_eq_T : (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
      if x + y = m - shift then (oddSquaresShifted loA hiA).count x *
        (h3ReversedSquares loB hiB).count y else 0) = T.card := by
    rw [← Finset.sum_product', Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [nodup_count_eq_ite (oddSquaresShifted_nodup loA hiA) xy.1,
        nodup_count_eq_ite (h3ReversedSquares_nodup hhiB_ev) xy.2]
    by_cases h1 : xy.1 + xy.2 = m - shift <;>
      by_cases h2 : xy.1 ∈ oddSquaresShifted loA hiA <;>
      by_cases h3 : xy.2 ∈ h3ReversedSquares loB hiB <;>
      simp [h1, h2, h3]
  rw [hsum_eq_T]
  symm
  refine Finset.card_bij (fun p _ => (p.1 ^ 2 - loA, hiB / 2 - 2 * p.2 ^ 2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpS, hloA, hhiA, hloB, hhiB⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpS
    rcases hpS with ⟨⟨⟨_, _⟩, ⟨hb1, _⟩⟩, ha_odd, h2ba, hsub⟩
    have h4b : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [h2ba]
    have hsum : p.1 ^ 2 = m + 2 * p.2 ^ 2 := by omega
    have h2b_le : 2 * p.2 ^ 2 ≤ hiB / 2 := by omega
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega,
      (oddSquaresShifted_mem_iff loA hiA _).mpr ⟨p.1, ha_odd, hloA, hhiA, rfl⟩,
      (h3ReversedSquares_mem_iff hhiB_ev _).mpr ⟨p.2, hb1, hloB, hhiB, rfl⟩⟩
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
  · intro xy hxy
    rw [Finset.mem_filter] at hxy
    rcases hxy with ⟨_, hsum_xy, hmem1, hmem2⟩
    rcases (oddSquaresShifted_mem_iff loA hiA xy.1).mp hmem1 with ⟨a, ha_odd, hloA, hhiA, hax⟩
    rcases (h3ReversedSquares_mem_iff hhiB_ev xy.2).mp hmem2 with ⟨b, hb1, hloB, hhiB, hby⟩
    have h2b_le : 2 * b ^ 2 ≤ hiB / 2 := by omega
    have hsub : a ^ 2 - 2 * b ^ 2 = m := by omega
    have h4b_lt : 4 * b ^ 2 < a ^ 2 := by omega
    have h2ba : 2 * b ≤ a := by nlinarith only [h4b_lt]
    have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
    have hm1 : 1 ≤ m := by omega
    have ha_sq_le : a ^ 2 ≤ 2 * m := by omega
    have ha_le : a ≤ 2 * m := by nlinarith only [ha1, ha_sq_le]
    have hb_sq_le : b ^ 2 ≤ m := by omega
    have hb_le : b ≤ m := by nlinarith only [hb1, hb_sq_le]
    refine ⟨(a, b), ?_, Prod.ext hax hby⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩,
      Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩, ha_odd, h2ba, hsub⟩, hloA, hhiA, hloB, hhiB⟩

/-- **Exact `H₃` Interval Decomposition Identity (Remark 4 & Proposition 1):**
For any even `L ≥ 2`, `X`, and `m ∈ [X, X + L)`:
Set `jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0` and `yI := jLimit * L`.
Partitioning `4 b^2 < 2 (X + L)` at the exact `L`-aligned boundary `yI` gives:
1. Off-diagonal blocks `j < jLimit` (`4 b^2 ∈ [j L, (j + 1) L)` and
   `a^2 ∈ [X + j (L / 2), X + (j + 3) (L / 2))`), all sharing the common shift `x0 = X - L / 2`,
   with `a > 2 b` holding automatically;
2. Near-diagonal region `[yI, 2 X + 2 L)` (of length `< 4 L`, containing both `a^2` and `4 b^2`),
   split into `h` blocks of length `L2` (`2 ∣ L2`, `yI + h * L2 ≥ 2 X + 2 L`):
   - off-diagonal block pairs `0 ≤ σ' < σ < h` with `w = 2 σ - σ' - 1`,
   - diagonal block pairs `σ' = σ` (`a^2, 4 b^2 ∈ [yI + σ L2, yI + (σ + 1) L2)` with `a ≥ 2 b`).
The combined sum of representations equals `PrimeMTM.rH3 m` EXACTLY for every `m ∈ [X, X + L)`! -/
theorem h3_interval_partition {L X h L2 m : ℕ}
    (hL : 2 ≤ L) (hL_even : 2 ∣ L) (hL2_pos : 1 ≤ L2) (hL2_even : 2 ∣ L2)
    (hm_lo : X ≤ m) (hm_hi : m < X + L)
    (hcover : (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) * L + h * L2 ≥ 2 * X + 2 * L) :
    let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
    let yI := jLimit * L
    let offDiagPairs : List (List ℕ × List ℕ) :=
      (List.range jLimit).map fun j =>
        (oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2)),
         h3ReversedSquares (j * L) ((j + 1) * L))
    let nearOffDiagCount : ℕ :=
      ∑ w ∈ Finset.range (2 * h),
        ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
          if σ' < σ ∧ 2 * σ - σ' - 1 = w ∧ (yI + w * L2) / 2 ≤ m then
            listConv
              (oddSquaresShifted (yI + σ * L2) (min (yI + (σ + 1) * L2) (2 * X + 2 * L)))
              (h3ReversedSquares (yI + σ' * L2) (yI + (σ' + 1) * L2))
              (m - (yI + w * L2) / 2)
          else 0
    let nearDiagCount : ℕ :=
      ∑ σ ∈ Finset.range h,
        ((Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 m).filter fun p =>
          Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = m ∧
          yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
          yI + σ * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ + 1) * L2).card
    (if 2 * L ≤ 2 * X then multiPairConv offDiagPairs (m - (X - L / 2)) else 0) +
      nearOffDiagCount + nearDiagCount = PrimeMTM.rH3 m := by
  intro jLimit yI offDiagPairs nearOffDiagCount nearDiagCount
  set S_all := (Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 m).filter
    (fun p => Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = m)
  change _ = S_all.card
  rcases hL_even with ⟨Lhalf, hLhalf⟩
  have hLdiv2 : L / 2 = Lhalf := by omega
  have hS_bounds : ∀ p ∈ S_all, 4 * p.2 ^ 2 < 2 * X + 2 * L ∧ p.1 ^ 2 < 2 * X + 2 * L ∧
      p.1 ^ 2 = m + 2 * p.2 ^ 2 := by
    intro ⟨a, b⟩ hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, _, h2ba, hsub⟩
    dsimp only at h2ba hsub ⊢
    have h4b : 4 * b ^ 2 ≤ a ^ 2 := by nlinarith only [h2ba]
    have hsum : a ^ 2 = m + 2 * b ^ 2 := by omega
    exact ⟨by omega, by omega, hsum⟩
  have hpair_h3 : ∀ (loA hiA loB hiB shift : ℕ),
      2 ∣ hiB → hiB ≤ loA → shift + hiB / 2 = loA → shift ≤ m →
      listConv (oddSquaresShifted loA hiA) (h3ReversedSquares loB hiB) (m - shift) =
      (S_all.filter (fun p => loA ≤ p.1 ^ 2 ∧ p.1 ^ 2 < hiA ∧ loB ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < hiB)).card :=
    fun _ _ _ _ _ h1 h2 h3 h4 => h3_pair_card h1 h2 h3 h4
  have hsum_range_list : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  -- Step 1: Off-diagonal sum equals `(S_all.filter (fun p => 4 * p.2 ^ 2 < yI)).card`!
  have hpart1 : (if 2 * L ≤ 2 * X then multiPairConv offDiagPairs (m - (X - L / 2)) else 0) =
      (S_all.filter (fun p => 4 * p.2 ^ 2 < yI)).card := by
    by_cases h2LX : 2 * L ≤ 2 * X
    · simp only [h2LX, ↓reduceIte]
      have hjL_eq : jLimit = (2 * X) / L - 1 := by simp [jLimit, h2LX]
      dsimp only [multiPairConv, offDiagPairs]
      rw [List.map_map, hsum_range_list]
      have hterm : ∀ j ∈ Finset.range jLimit,
          listConv (oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2)))
            (h3ReversedSquares (j * L) ((j + 1) * L)) (m - (X - L / 2)) =
          (S_all.filter (fun p => j * L ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < (j + 1) * L)).card := by
        intro j hj
        have hj_lt : j < jLimit := Finset.mem_range.mp hj
        have hj2L : (j + 2) * L ≤ 2 * X := by
          have h1 : j + 2 ≤ (2 * X) / L := by omega
          calc (j + 2) * L ≤ ((2 * X) / L) * L := Nat.mul_le_mul_right L h1
            _ ≤ 2 * X := Nat.div_mul_le_self (2 * X) L
        have hhiB_ev : 2 ∣ (j + 1) * L := ⟨(j + 1) * Lhalf, by rw [hLhalf]; ring⟩
        have hhiB_div : ((j + 1) * L) / 2 = (j + 1) * Lhalf := by
          have : (j + 1) * L = 2 * ((j + 1) * Lhalf) := by rw [hLhalf]; ring
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
        have hsep : (j + 1) * L ≤ X + j * (L / 2) := by
          rw [hLdiv2]; nlinarith
        have hsh : (X - L / 2) + ((j + 1) * L) / 2 = X + j * (L / 2) := by
          have hLhalf_le : Lhalf ≤ X := by omega
          have hmul : (j + 1) * Lhalf = j * Lhalf + Lhalf := by ring
          rw [hLdiv2, hhiB_div]; omega
        rw [hpair_h3 _ _ _ _ _ hhiB_ev hsep hsh (by omega)]
        congr 1; ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpS, _, _, hloB, hhiB⟩; exact ⟨hpS, hloB, hhiB⟩
        · rintro ⟨hpS, hloB, hhiB⟩
          have hsb := hS_bounds p hpS
          have hloA : X + j * (L / 2) ≤ p.1 ^ 2 := by rw [hLdiv2]; nlinarith
          have hhiA : p.1 ^ 2 < X + (j + 3) * (L / 2) := by rw [hLdiv2]; nlinarith
          exact ⟨hpS, hloA, hhiA, hloB, hhiB⟩
      dsimp only [Function.comp_apply]
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨j, hj, hpS, _, hhi⟩
          have : (j + 1) * L ≤ jLimit * L := Nat.mul_le_mul_right L hj
          exact ⟨hpS, by dsimp only [yI]; omega⟩
        · rintro ⟨hpS, hlt⟩
          refine ⟨4 * p.2 ^ 2 / L, Nat.div_lt_of_lt_mul (by dsimp only [yI] at hlt; linarith), hpS,
            Nat.div_mul_le_self _ L, ?_⟩
          have := Nat.div_add_mod (4 * p.2 ^ 2) L
          have := Nat.mod_lt (4 * p.2 ^ 2) (by omega : 0 < L)
          nlinarith
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j1 + 1) * L ≤ j2 * L := Nat.mul_le_mul_right L hlt; omega
        · have : (j2 + 1) * L ≤ j1 * L := Nat.mul_le_mul_right L hgt; omega
    · simp only [h2LX, ↓reduceIte]
      have hyI0 : yI = 0 := by simp [yI, jLimit, h2LX]
      simp [hyI0]
  -- Step 2: Every `(a, b) ∈ S_all` with `yI ≤ 4 * b^2` also satisfies `yI ≤ a^2 < 2 * X + 2 * L`!
  have hyI_ev : 2 ∣ yI := ⟨jLimit * Lhalf, by dsimp only [yI]; rw [hLhalf]; ring⟩
  have hyI_le_2X : yI ≤ 2 * X := by
    dsimp only [yI, jLimit]
    split_ifs with h2LX
    · calc ((2 * X) / L - 1) * L ≤ ((2 * X) / L) * L := Nat.mul_le_mul_right L (Nat.sub_le _ 1)
        _ ≤ 2 * X := Nat.div_mul_le_self (2 * X) L
    · omega
  -- Step 3: Evaluate `nearOffDiagCount` = cardinality of `S_all` with `yI ≤ 4 b^2`, `yI ≤ a^2`, and `(4 b^2 - yI)/L2 < (a^2 - yI)/L2`!
  have hpart2 : nearOffDiagCount =
      ∑ σ ∈ Finset.range h, ∑ σ' ∈ Finset.range h,
        if σ' < σ then
          (S_all.filter fun p =>
            yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
            yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card
        else 0 := by
    dsimp only [nearOffDiagCount]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ' hσ' => ?_
    have hσ_lt : σ < h := Finset.mem_range.mp hσ
    have hσ'_lt : σ' < h := Finset.mem_range.mp hσ'
    by_cases hlt : σ' < σ
    · simp only [hlt, ↓reduceIte]
      have hw_lt : 2 * σ - σ' - 1 < 2 * h := by omega
      rw [Finset.sum_eq_single (2 * σ - σ' - 1)]
      · simp only [true_and]
        rcases hyI_ev with ⟨yH, hyH⟩
        rcases hL2_even with ⟨L2H, hL2H⟩
        have hhiB_ev : 2 ∣ yI + (σ' + 1) * L2 := ⟨yH + (σ' + 1) * L2H, by rw [hyH, hL2H]; ring⟩
        have hhiB_div : (yI + (σ' + 1) * L2) / 2 = yH + (σ' + 1) * L2H := by
          have : yI + (σ' + 1) * L2 = 2 * (yH + (σ' + 1) * L2H) := by rw [hyH, hL2H]; ring
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
        have hw_div : (yI + (2 * σ - σ' - 1) * L2) / 2 = yH + (2 * σ - σ' - 1) * L2H := by
          have : yI + (2 * σ - σ' - 1) * L2 = 2 * (yH + (2 * σ - σ' - 1) * L2H) := by rw [hyH, hL2H]; ring
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
        have hsep : yI + (σ' + 1) * L2 ≤ yI + σ * L2 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right L2 hlt) yI
        have hsh : (yI + (2 * σ - σ' - 1) * L2) / 2 + (yI + (σ' + 1) * L2) / 2 = yI + σ * L2 := by
          rw [hw_div, hhiB_div, hyH, hL2H]
          have hw_nat : (2 * σ - σ' - 1) + (σ' + 1) = 2 * σ := by omega
          calc yH + (2 * σ - σ' - 1) * L2H + (yH + (σ' + 1) * L2H)
              = 2 * yH + ((2 * σ - σ' - 1) + (σ' + 1)) * L2H := by ring
            _ = 2 * yH + (2 * σ) * L2H := by rw [hw_nat]
            _ = 2 * yH + σ * (2 * L2H) := by ring
        by_cases hshm : (yI + (2 * σ - σ' - 1) * L2) / 2 ≤ m
        · simp only [hshm, ↓reduceIte]
          exact hpair_h3 _ _ _ _ _ hhiB_ev hsep hsh hshm
        · simp only [hshm, ↓reduceIte]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hpS ⟨hloA, _, _, hhiB⟩
          have hsb := hS_bounds p hpS
          -- `p.1^2 ≥ yI + σ * L2`, `4 p.2^2 < yI + (σ' + 1) * L2` ⇒ `m = p.1^2 - 2 p.2^2 ≥ (yI + (2σ - σ' - 1) L2)/2`!
          have h2b_lt : 2 * p.2 ^ 2 ≤ (yI + (σ' + 1) * L2) / 2 := by omega
          omega
      · intro w _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hw_lt) hnot
    · simp only [hlt, ↓reduceIte, false_and, Finset.sum_const_zero]
  -- Step 4: Combine `nearOffDiagCount + nearDiagCount` = `(S_all.filter (fun p => yI ≤ 4 * p.2 ^ 2)).card`!
  have hpart23 : nearOffDiagCount + nearDiagCount =
      (S_all.filter (fun p => yI ≤ 4 * p.2 ^ 2)).card := by
    rw [hpart2]
    have hdiag_rew : nearDiagCount =
        ∑ σ ∈ Finset.range h,
          (S_all.filter fun p =>
            yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
            yI + σ * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ + 1) * L2).card := by
      dsimp only [nearDiagCount]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1; ext p
      simp only [S_all, Finset.mem_filter]; tauto
    rw [hdiag_rew, ← Finset.sum_add_distrib]
    have hcomb : ∀ σ ∈ Finset.range h,
        (∑ σ' ∈ Finset.range h,
          if σ' < σ then
            (S_all.filter fun p =>
              yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
              yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card
          else 0) +
        (S_all.filter fun p =>
          yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
          yI + σ * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ + 1) * L2).card =
        ∑ σ' ∈ Finset.range h,
          (S_all.filter fun p =>
            yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
            yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card := by
      intro σ hσ
      have hσ_lt : σ < h := Finset.mem_range.mp hσ
      -- For `σ < σ'`, the filter is empty because `4 * p.2^2 ≤ p.1^2` for `p ∈ S_all`!
      have hempty_gt : ∀ σ' ∈ Finset.range h, σ < σ' →
          (S_all.filter fun p =>
            yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
            yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card = 0 := by
        intro σ' _ hgt
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hpS ⟨_, hhiA, hloB, _⟩
        have h2ba := (Finset.mem_filter.mp hpS).2.2.1
        have h4b : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith
        have hstep : (σ + 1) * L2 ≤ σ' * L2 := Nat.mul_le_mul_right L2 hgt
        have hhiA' : p.1 ^ 2 < yI + (σ + 1) * L2 := (lt_min_iff.mp hhiA).1
        omega
      have hsplit_sum : ∑ σ' ∈ Finset.range h,
          (S_all.filter fun p =>
            yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
            yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card =
          (∑ σ' ∈ Finset.range h,
            if σ' < σ then
              (S_all.filter fun p =>
                yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
                yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card
            else 0) +
          (∑ σ' ∈ Finset.range h,
            if σ' = σ then
              (S_all.filter fun p =>
                yI + σ * L2 ≤ p.1 ^ 2 ∧ p.1 ^ 2 < min (yI + (σ + 1) * L2) (2 * X + 2 * L) ∧
                yI + σ' * L2 ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < yI + (σ' + 1) * L2).card
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ' hσ' => ?_
        rcases lt_trichotomy σ' σ with hlt | heq | hgt
        · simp [hlt, ne_of_lt hlt]
        · simp [heq]
        · simp only [not_lt_of_gt hgt, ne_of_gt hgt, ↓reduceIte, add_zero]
          exact hempty_gt σ' hσ' hgt
      rw [hsplit_sum]
      congr 1
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd hσ h)]
    rw [Finset.sum_congr rfl hcomb, ← Finset.sum_product']
    clear hcomb hdiag_rew hpart2 hpart1 offDiagPairs nearOffDiagCount nearDiagCount
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨⟨σ, σ'⟩, _, hpS, _, _, hloB, _⟩
        exact ⟨hpS, le_trans (Nat.le_add_right yI (σ' * L2)) hloB⟩
      · rintro ⟨hpS, hyI_le⟩
        have hsb := hS_bounds p hpS
        have h2ba := (Finset.mem_filter.mp hpS).2.2.1
        have h4b : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [h2ba]
        have hyI_a : yI ≤ p.1 ^ 2 := le_trans hyI_le h4b
        set σ := (p.1 ^ 2 - yI) / L2
        set σ' := (4 * p.2 ^ 2 - yI) / L2
        have hcov : 2 * X + 2 * L ≤ yI + h * L2 := hcover
        have hlt1 : p.1 ^ 2 - yI < h * L2 :=
          Nat.sub_lt_left_of_lt_add hyI_a (lt_of_lt_of_le hsb.2.1 hcov)
        have hlt2 : 4 * p.2 ^ 2 - yI < h * L2 :=
          Nat.sub_lt_left_of_lt_add hyI_le (lt_of_lt_of_le hsb.1 hcov)
        have hσ_lt : σ < h := Nat.div_lt_of_lt_mul (by rw [mul_comm L2 h]; exact hlt1)
        have hσ'_lt : σ' < h := Nat.div_lt_of_lt_mul (by rw [mul_comm L2 h]; exact hlt2)
        refine ⟨(σ, σ'), ⟨hσ_lt, hσ'_lt⟩, hpS, ?_, ?_, ?_, ?_⟩
        · calc yI + σ * L2 ≤ yI + (p.1 ^ 2 - yI) := Nat.add_le_add_left (Nat.div_mul_le_self _ L2) yI
            _ = p.1 ^ 2 := Nat.add_sub_of_le hyI_a
        · rw [lt_min_iff]; refine ⟨?_, hsb.2.1⟩
          have hdm := Nat.div_add_mod (p.1 ^ 2 - yI) L2
          have hml := Nat.mod_lt (p.1 ^ 2 - yI) hL2_pos
          calc p.1 ^ 2 = yI + (p.1 ^ 2 - yI) := (Nat.add_sub_of_le hyI_a).symm
            _ = yI + (L2 * σ + (p.1 ^ 2 - yI) % L2) := by rw [hdm]
            _ < yI + (L2 * σ + L2) := Nat.add_lt_add_left (Nat.add_lt_add_left hml _) yI
            _ = yI + (σ + 1) * L2 := by ring
        · calc yI + σ' * L2 ≤ yI + (4 * p.2 ^ 2 - yI) := Nat.add_le_add_left (Nat.div_mul_le_self _ L2) yI
            _ = 4 * p.2 ^ 2 := Nat.add_sub_of_le hyI_le
        · have hdm := Nat.div_add_mod (4 * p.2 ^ 2 - yI) L2
          have hml := Nat.mod_lt (4 * p.2 ^ 2 - yI) hL2_pos
          calc 4 * p.2 ^ 2 = yI + (4 * p.2 ^ 2 - yI) := (Nat.add_sub_of_le hyI_le).symm
            _ = yI + (L2 * σ' + (4 * p.2 ^ 2 - yI) % L2) := by rw [hdm]
            _ < yI + (L2 * σ' + L2) := Nat.add_lt_add_left (Nat.add_lt_add_left hml _) yI
            _ = yI + (σ' + 1) * L2 := by ring
    · intro ⟨σ1, σ1'⟩ _ ⟨σ2, σ2'⟩ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      dsimp only at h1' h2'
      have h1a : p.1 ^ 2 < yI + (σ1 + 1) * L2 := (lt_min_iff.mp h1'.2.1).1
      have h2a : p.1 ^ 2 < yI + (σ2 + 1) * L2 := (lt_min_iff.mp h2'.2.1).1
      have hσ_eq : σ1 = σ2 := by
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have : (σ1 + 1) * L2 ≤ σ2 * L2 := Nat.mul_le_mul_right L2 hlt; omega
        · have : (σ2 + 1) * L2 ≤ σ1 * L2 := Nat.mul_le_mul_right L2 hgt; omega
      have hσ'_eq : σ1' = σ2' := by
        by_contra hne2
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · have : (σ1' + 1) * L2 ≤ σ2' * L2 := Nat.mul_le_mul_right L2 hlt; omega
        · have : (σ2' + 1) * L2 ≤ σ1' * L2 := Nat.mul_le_mul_right L2 hgt; omega
      exact hne (Prod.ext hσ_eq hσ'_eq)
  -- Step 5: `part1 + part23 = S_all.card`!
  rw [hpart1, add_assoc, hpart23]
  have hdisj : Disjoint (S_all.filter (fun p => 4 * p.2 ^ 2 < yI))
      (S_all.filter (fun p => yI ≤ 4 * p.2 ^ 2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hp; by_cases h : 4 * p.2 ^ 2 < yI <;> [left; right] <;> exact ⟨hp, by omega⟩

end PrimeFinTM2.TM2.CompressedConvolution
