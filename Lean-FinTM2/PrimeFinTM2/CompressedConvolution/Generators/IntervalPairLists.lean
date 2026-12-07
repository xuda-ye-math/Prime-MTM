import PrimeFinTM2.CompressedConvolution.Generators.PointListSyndromeXor

/-!
# Interval Pair-List Generators, Partition Identities & Zero-Tape Builder

Provides verified `FinTM2` generators and pure algebraic identities for **Proposition 1** and
**Remark 4** of `Paper/main.tex` Section 4.3:

1. **`h12InteriorPairs` / `h12BoundaryPair` & `tmGenH12InteriorPairs` / `tmGenH12BoundaryPair`**:
   - Collapses ALL boundary `H₁` (`c = 4`) / `H₂` (`c = 2`) blocks (`X < (i + 1) L ∧ i L < X + L`)
     into a SINGLE pair `(oddSquaresShifted ((X / L) * L) (X + L), scaledSquaresShiftedTight c 0 (X + L - (X / L) * L))`
     with shift `(X / L) * L ≤ X` and all entries `< 2 L`.
   - Uses tight upper bound `bEnd = Nat.sqrt (hi / max 1 c) + 1` (`scaledSquaresShiftedTight`),
     which equals `scaledSquaresShifted c lo hi` identically for all `c ≥ 1` while making the
     per-block work telescope to `O((√(X + L) + X / L + 1) · (M(8 W) + W) + (X / L + 1) W²)`.
2. **`h3OffDiagPairs` & `tmGenH3OffDiagPairs`**:
   - Generates all `H₃` off-diagonal pairs `j < jLimit` with common shift `x₀ = X - L / 2` in
     telescoping time `O((√(2 X + 2 L) + 2 X / L + 1) · (M(4 W) + W) + (2 X / L + 1) W²)`.
3. **Disjoint-support overflow bounds** (`h12InteriorPairs_conv_le`, `h12BoundaryPair_conv_le`,
   `h3OffDiagPairs_conv_le`), used with the `Nodup` packing bounds `packWeightedCoeff_le_of_nodup`,
   `packUnweightedCoeff_le_of_nodup` of `ConvolutionMathematics.lean`.
4. **`tmZeroTape`**: builds `List.replicate (numW1 * B1) false` in `O((numW1 + 1)(B1 + W))` time & space.
-/

open Turing
open PrimeMTM
open PrimeFinTM2.TM2.TapeSubroutines
open PrimeFinTM2.TM2.PrimeCounting

namespace PrimeFinTM2.TM2.CompressedConvolution

attribute [local irreducible] tmNatMul tmNatShiftR1 tmNatISqrt tmNatDiv tmNatMod tmNatAdd tmNatSub
  tmNatEq tmNatLe tmNatLt tmNatMod2 tmRange tmListScanMap tmListFlatten tmReplicate

/-! ## Section 1: Pure Tight Scaled-Squares, Pair Lists, Partitions & Disjoint-Support Bounds -/

/-- Representation count `#{(a, b) ∈ [1, m]^2 : a odd, a^2 + c * b^2 = m}`. -/
def rH12 (c m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)).card

lemma rH12_four (m : ℕ) : rH12 4 m = PrimeMTM.rH1 m := rfl
lemma rH12_two (m : ℕ) : rH12 2 m = PrimeMTM.rH2 m := rfl

/-- Tight scaled-square generator using `bEnd := Nat.sqrt (hi / max 1 c) + 1`. -/
def scaledSquaresShiftedTight (c lo hi : ℕ) : List ℕ :=
  let bStart := max 1 (Nat.sqrt (lo / max 1 c))
  let bEnd := Nat.sqrt (hi / max 1 c) + 1
  ((List.range (bEnd - bStart + 1)).map (fun d => bStart + d)).filterMap fun b =>
    if 1 ≤ b ∧ lo ≤ c * b ^ 2 ∧ c * b ^ 2 < hi then some (c * b ^ 2 - lo) else none

lemma scaledSquaresShiftedTight_eq {c : ℕ} (hc : 1 ≤ c) (lo hi : ℕ) :
    scaledSquaresShiftedTight c lo hi = scaledSquaresShifted c lo hi := by
  unfold scaledSquaresShiftedTight scaledSquaresShifted
  set bStart := max 1 (Nat.sqrt (lo / max 1 c))
  set bEnd1 := Nat.sqrt (hi / max 1 c) + 1
  set bEnd2 := Nat.sqrt hi + 1
  have hle : bEnd1 ≤ bEnd2 := by
    dsimp only [bEnd1, bEnd2]
    have := Nat.sqrt_le_sqrt (Nat.div_le_self hi (max 1 c))
    omega
  set n1 := bEnd1 - bStart + 1
  set n2 := bEnd2 - bStart + 1
  have hn : n1 ≤ n2 := by dsimp only [n1, n2]; omega
  have hsplit : List.range n2 = List.range n1 ++ (List.range (n2 - n1)).map (fun k => n1 + k) := by
    have : n2 = n1 + (n2 - n1) := by omega
    conv_lhs => rw [this, List.range_add]
  dsimp only
  rw [show bEnd2 - bStart + 1 = n2 from rfl, show bEnd1 - bStart + 1 = n1 from rfl,
    hsplit, List.map_append, List.filterMap_append]
  suffices hnil : (((List.range (n2 - n1)).map (fun k => n1 + k)).map (fun d => bStart + d)).filterMap
      (fun b => if 1 ≤ b ∧ lo ≤ c * b ^ 2 ∧ c * b ^ 2 < hi then some (c * b ^ 2 - lo) else none) = [] by
    rw [hnil, List.append_nil]
  rw [List.filterMap_eq_nil_iff]
  intro b hb
  rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
  rcases List.mem_map.mp hd with ⟨k, _, rfl⟩
  have hb_gt : Nat.sqrt (hi / c) < bStart + (n1 + k) := by
    have hmc : max 1 c = c := max_eq_right hc
    dsimp only [n1, bEnd1] at *; rw [hmc] at *; omega
  have hsq_gt : hi / c < (bStart + (n1 + k)) ^ 2 := by
    have := Nat.lt_succ_sqrt (hi / c)
    have h1 : Nat.sqrt (hi / c) + 1 ≤ bStart + (n1 + k) := hb_gt
    nlinarith only [this, h1]
  have hcb_ge : hi ≤ c * (bStart + (n1 + k)) ^ 2 := by
    have hdm := Nat.div_add_mod hi c
    have hml := Nat.mod_lt hi (by omega : 0 < c)
    have h1 : hi / c + 1 ≤ (bStart + (n1 + k)) ^ 2 := hsq_gt
    have h2 : c * (hi / c + 1) ≤ c * (bStart + (n1 + k)) ^ 2 := Nat.mul_le_mul_left c h1
    nlinarith only [hdm, hml, h2]
  simp [show ¬ (c * (bStart + (n1 + k)) ^ 2 < hi) from by omega]

lemma scaledSquaresShiftedTight_length_le (c lo hi : ℕ) :
    (scaledSquaresShiftedTight c lo hi).length ≤ Nat.sqrt (hi / max 1 c) - Nat.sqrt (lo / max 1 c) + 2 := by
  unfold scaledSquaresShiftedTight
  refine le_trans (filterMap_length_le _ _) ?_
  simp only [List.length_map, List.length_range]
  omega

/-- Interior `H₁`/`H₂` pair list sharing common shift `x0 = X - L` (empty when `X < L`). -/
def h12InteriorPairs (c X L : ℕ) : List (List ℕ × List ℕ) :=
  (List.range (X / L)).map fun i =>
    (oddSquaresShifted (i * L) ((i + 1) * L),
     scaledSquaresShiftedTight c (X - (i + 1) * L) (X + L - i * L))

/-- Single collapsed boundary `H₁`/`H₂` pair with shift `(X / L) * L ≤ X`. -/
def h12BoundaryPair (c X L : ℕ) : List (List ℕ × List ℕ) :=
  [(oddSquaresShifted ((X / L) * L) (X + L),
    scaledSquaresShiftedTight c 0 (X + L - (X / L) * L))]

/-- Off-diagonal `H₃` pair list sharing common shift `x0 = X - L / 2`. -/
def h3OffDiagPairs (X L : ℕ) : List (List ℕ × List ℕ) :=
  let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  (List.range jLimit).map fun j =>
    (oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2)),
     h3ReversedSquares (j * L) ((j + 1) * L))

/-- General upper bound for a single `H₁`/`H₂` pair `(oddSquaresShifted loA hiA, scaledSquaresShifted c loB hiB)`
at ANY shift `loA + loB = shift` and ANY `d : ℕ` (not just `m ∈ [X, X + L)`!): counts pairs `(a, b)` with
`a^2 + c b^2 = shift + d`, `loA ≤ a^2 < hiA`, `loB ≤ c b^2 < hiB`. -/
private lemma h12_pair_card_any {c loA hiA loB hiB shift d : ℕ}
    (hc : 1 ≤ c) (hsh : loA + loB = shift) :
    let m := shift + d
    let S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)
    listConv (oddSquaresShifted loA hiA) (scaledSquaresShifted c loB hiB) d =
      (S.filter (fun p => loA ≤ p.1 ^ 2 ∧ p.1 ^ 2 < hiA ∧ loB ≤ c * p.2 ^ 2 ∧ c * p.2 ^ 2 < hiB)).card := by
  intro m S
  set M := hiA + hiB + 1
  have hxsM : ∀ x ∈ oddSquaresShifted loA hiA, x < M := fun x hx => by
    rcases (oddSquaresShifted_mem_iff loA hiA x).mp hx with ⟨_, _, _, hhi, rfl⟩; omega
  have hysM : ∀ y ∈ scaledSquaresShifted c loB hiB, y < M := fun y hy => by
    rcases (scaledSquaresShifted_mem_iff hc loB hiB y).mp hy with ⟨_, _, _, hhi, rfl⟩; omega
  rw [listConv_eq_sum_filter hxsM hysM]
  set T := (Finset.range M ×ˢ Finset.range M).filter fun xy =>
    xy.1 + xy.2 = d ∧ xy.1 ∈ oddSquaresShifted loA hiA ∧ xy.2 ∈ scaledSquaresShifted c loB hiB
  have hsum_T : (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
      if x + y = d then (oddSquaresShifted loA hiA).count x * (scaledSquaresShifted c loB hiB).count y else 0) = T.card := by
    rw [← Finset.sum_product', Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [nodup_count_eq_ite (oddSquaresShifted_nodup loA hiA) xy.1,
        nodup_count_eq_ite (scaledSquaresShifted_nodup hc loB hiB) xy.2]
    by_cases h1 : xy.1 + xy.2 = d <;> by_cases h2 : xy.1 ∈ oddSquaresShifted loA hiA <;>
      by_cases h3 : xy.2 ∈ scaledSquaresShifted c loB hiB <;> simp [h1, h2, h3]
  rw [hsum_T]; symm
  refine Finset.card_bij (fun p _ => (p.1 ^ 2 - loA, c * p.2 ^ 2 - loB)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hloA, hhiA, hloB, hhiB⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpI, ha_odd, hsum⟩
    have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpI).2).1
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega,
      (oddSquaresShifted_mem_iff loA hiA _).mpr ⟨p.1, ha_odd, hloA, hhiA, rfl⟩,
      (scaledSquaresShifted_mem_iff hc loB hiB _).mpr ⟨p.2, hb1, hloB, hhiB, rfl⟩⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_filter.mp hp1 with ⟨_, hloA1, _, hloB1, _⟩
    rcases Finset.mem_filter.mp hp2 with ⟨_, hloA2, _, hloB2, _⟩
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    have hsq1 : p1.1 ^ 2 = p2.1 ^ 2 := by omega
    have ha : p1.1 = p2.1 := by nlinarith only [hsq1]
    have hmul : c * p1.2 ^ 2 = c * p2.2 ^ 2 := by omega
    have hsq2 : p1.2 ^ 2 = p2.2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hb : p1.2 = p2.2 := by nlinarith only [hsq2]
    exact Prod.ext ha hb
  · intro xy hxy
    rcases Finset.mem_filter.mp hxy with ⟨_, hsum_xy, hmem1, hmem2⟩
    rcases (oddSquaresShifted_mem_iff loA hiA xy.1).mp hmem1 with ⟨a, ha_odd, hloA, hhiA, hax⟩
    rcases (scaledSquaresShifted_mem_iff hc loB hiB xy.2).mp hmem2 with ⟨b, hb1, hloB, hhiB, hby⟩
    have hsum : a ^ 2 + c * b ^ 2 = m := by omega
    have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
    have ha_le : a ≤ m := by nlinarith only [ha1, hsum]
    have hb_le : b ≤ m := by nlinarith only [hc, hb1, hsum]
    refine ⟨(a, b), ?_, Prod.ext hax hby⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩,
      Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩, ha_odd, hsum⟩, hloA, hhiA, hloB, hhiB⟩

/-- **Exact Single-Boundary `H₁`/`H₂` Partition Identity:**
For any `c ≥ 1`, `L ≥ 1`, `X`, and `m ∈ [X, X + L)`, the interior multi-pair sum (`i < X / L`,
shift `X - L`) plus the SINGLE boundary pair (`i = X / L`, shift `(X / L) * L`) equals `rH12 c m`! -/
theorem h12_single_boundary_partition {c L X m : ℕ} (hc : 1 ≤ c) (hL : 1 ≤ L)
    (hm_lo : X ≤ m) (hm_hi : m < X + L) :
    (if L ≤ X then multiPairConv (h12InteriorPairs c X L) (m - (X - L)) else 0) +
      multiPairConv (h12BoundaryPair c X L) (m - (X / L) * L) = rH12 c m := by
  set k := X / L
  have hkL_le : k * L ≤ X := Nat.div_mul_le_self X L
  have hX_lt : X < (k + 1) * L := by
    have h1 := Nat.div_add_mod X L; have h2 := Nat.mod_lt X hL
    have h3 : (k + 1) * L = L * (X / L) + L := by dsimp only [k]; ring
    omega
  set S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)
  change _ = S.card
  -- Part 1: interior pairs sum to `(S.filter (fun p => p.1 ^ 2 < k * L)).card`!
  have hpart1 : (if L ≤ X then multiPairConv (h12InteriorPairs c X L) (m - (X - L)) else 0) =
      (S.filter (fun p => p.1 ^ 2 < k * L)).card := by
    by_cases hLX : L ≤ X
    · simp only [hLX, ↓reduceIte]
      have hsh_add : (X - L) + (m - (X - L)) = m := by omega
      unfold multiPairConv h12InteriorPairs
      rw [List.map_map]
      have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
        intro n f; induction n with
        | zero => simp
        | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      rw [hsum_rng]
      have hterm : ∀ i ∈ Finset.range k,
          listConv (oddSquaresShifted (i * L) ((i + 1) * L))
            (scaledSquaresShiftedTight c (X - (i + 1) * L) (X + L - i * L)) (m - (X - L)) =
          (S.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L)).card := by
        intro i hi
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hi1L : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi_lt) hkL_le
        have hsh : i * L + (X - (i + 1) * L) = X - L := by
          have : (i + 1) * L = i * L + L := by ring
          omega
        rw [scaledSquaresShiftedTight_eq hc, h12_pair_card_any hc hsh]
        simp only [hsh_add]
        congr 1; ext p; simp only [Finset.mem_filter, S]
        constructor
        · rintro ⟨⟨hpI, ho, hsum⟩, h1, h2, _, _⟩; exact ⟨⟨hpI, ho, hsum⟩, h1, h2⟩
        · rintro ⟨⟨hpI, ho, hsum⟩, h1, h2⟩; exact ⟨⟨hpI, ho, hsum⟩, h1, h2, by omega, by omega⟩
      dsimp only [Function.comp_apply]
      rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨i, hi, hpS, _, h2⟩
          have : (i + 1) * L ≤ k * L := Nat.mul_le_mul_right L hi
          exact ⟨hpS, by omega⟩
        · rintro ⟨hpS, hlt⟩
          refine ⟨p.1 ^ 2 / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt), hpS, Nat.div_mul_le_self _ L, ?_⟩
          have h1 := Nat.div_add_mod (p.1 ^ 2) L; have h2 := Nat.mod_lt (p.1 ^ 2) hL
          have h3 : (p.1 ^ 2 / L + 1) * L = L * (p.1 ^ 2 / L) + L := by ring
          omega
      · intro i1 _ i2 _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i1 + 1) * L ≤ i2 * L := Nat.mul_le_mul_right L hlt; omega
        · have : (i2 + 1) * L ≤ i1 * L := Nat.mul_le_mul_right L hgt; omega
    · simp only [hLX, ↓reduceIte]
      have hk0 : k = 0 := Nat.div_eq_of_lt (by omega)
      simp [hk0]
  -- Part 2: single boundary pair equals `(S.filter (fun p => k * L ≤ p.1 ^ 2)).card`!
  have hpart2 : multiPairConv (h12BoundaryPair c X L) (m - k * L) =
      (S.filter (fun p => k * L ≤ p.1 ^ 2)).card := by
    unfold multiPairConv h12BoundaryPair
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [scaledSquaresShiftedTight_eq hc, h12_pair_card_any hc (add_zero (k * L))]
    have hsh_add : k * L + (m - k * L) = m := by omega
    simp only [hsh_add]
    congr 1; ext p; simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨⟨hpI, ho, hsum⟩, h1, _, _, _⟩; exact ⟨⟨hpI, ho, hsum⟩, h1⟩
    · rintro ⟨⟨hpI, ho, hsum⟩, h1⟩
      exact ⟨⟨hpI, ho, hsum⟩, h1, by omega, Nat.zero_le _, by dsimp only [k] at h1 ⊢; omega⟩
  rw [hpart1, hpart2]
  have hdisj : Disjoint (S.filter (fun p => p.1 ^ 2 < k * L)) (S.filter (fun p => k * L ≤ p.1 ^ 2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hlt : p.1 ^ 2 < k * L <;> [left; right] <;> exact ⟨h, by omega⟩

/-- Disjoint-support upper bound for `h12InteriorPairs` at ANY `d : ℕ`. -/
theorem h12InteriorPairs_conv_le {c X L d : ℕ} (hc : 1 ≤ c) (_hL : 1 ≤ L) (hLX : L ≤ X) :
    multiPairConv (h12InteriorPairs c X L) d ≤ rH12 c ((X - L) + d) ∧
    (1 ≤ multiPairConv (h12InteriorPairs c X L) d → 1 ≤ (X - L) + d ∧ (X - L) + d < 2 * (X + L)) := by
  set k := X / L
  have hkL_le : k * L ≤ X := Nat.div_mul_le_self X L
  set m := (X - L) + d
  set S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)
  have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  have hconv_eq : multiPairConv (h12InteriorPairs c X L) d =
      ∑ i ∈ Finset.range k,
        (S.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L ∧
          X - (i + 1) * L ≤ c * p.2 ^ 2 ∧ c * p.2 ^ 2 < X + L - i * L)).card := by
    unfold multiPairConv h12InteriorPairs
    rw [List.map_map, hsum_rng]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hi1L : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi_lt) hkL_le
    have hsh : i * L + (X - (i + 1) * L) = X - L := by
      have : (i + 1) * L = i * L + L := by ring
      omega
    dsimp only [Function.comp_apply]
    rw [scaledSquaresShiftedTight_eq hc, h12_pair_card_any hc hsh]
  refine ⟨?_, ?_⟩
  · rw [hconv_eq, ← Finset.card_biUnion]
    · exact Finset.card_le_card (by intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1)
    · intro i1 _ i2 _ hne; change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i1 + 1) * L ≤ i2 * L := Nat.mul_le_mul_right L hlt; omega
      · have : (i2 + 1) * L ≤ i1 * L := Nat.mul_le_mul_right L hgt; omega
  · intro hpos
    rw [hconv_eq] at hpos
    have hex : ∃ i ∈ Finset.range k, 0 < (S.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L ∧
        X - (i + 1) * L ≤ c * p.2 ^ 2 ∧ c * p.2 ^ 2 < X + L - i * L)).card := by
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ Finset.range k, (S.filter (fun p => i * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < (i + 1) * L ∧
          X - (i + 1) * L ≤ c * p.2 ^ 2 ∧ c * p.2 ^ 2 < X + L - i * L)).card = 0 :=
        Finset.sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (hall i hi))
      omega
    rcases hex with ⟨i, hi, hcard⟩
    rcases Finset.card_pos.mp hcard with ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, _, hhiA, _, hhiB⟩
    rcases Finset.mem_filter.mp hpS with ⟨_, ha_odd, hsum⟩
    have ha1 : 1 ≤ p.1 := by rcases ha_odd with ⟨t, ht⟩; omega
    have ha_sq : 1 ≤ p.1 ^ 2 := by nlinarith only [ha1]
    have hi1L : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L (Finset.mem_range.mp hi)) hkL_le
    have hmul : (i + 1) * L = i * L + L := by ring
    omega

/-- Disjoint-support upper bound for `h12BoundaryPair` at ANY `d : ℕ`. -/
theorem h12BoundaryPair_conv_le {c X L d : ℕ} (hc : 1 ≤ c) (hL : 1 ≤ L) :
    multiPairConv (h12BoundaryPair c X L) d ≤ rH12 c ((X / L) * L + d) ∧
    (1 ≤ multiPairConv (h12BoundaryPair c X L) d → 1 ≤ (X / L) * L + d ∧ (X / L) * L + d < 2 * (X + L)) := by
  set k := X / L
  have hkL_le : k * L ≤ X := Nat.div_mul_le_self X L
  set m := k * L + d
  set S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Odd p.1 ∧ p.1 ^ 2 + c * p.2 ^ 2 = m)
  have hconv_eq : multiPairConv (h12BoundaryPair c X L) d =
      (S.filter (fun p => k * L ≤ p.1 ^ 2 ∧ p.1 ^ 2 < X + L ∧ 0 ≤ c * p.2 ^ 2 ∧ c * p.2 ^ 2 < X + L - k * L)).card := by
    unfold multiPairConv h12BoundaryPair
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [scaledSquaresShiftedTight_eq hc, h12_pair_card_any hc (add_zero (k * L))]
  refine ⟨?_, ?_⟩
  · rw [hconv_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  · intro hpos
    rw [hconv_eq] at hpos
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, _, hhiA, _, hhiB⟩
    rcases Finset.mem_filter.mp hpS with ⟨_, ha_odd, hsum⟩
    have ha1 : 1 ≤ p.1 := by rcases ha_odd with ⟨t, ht⟩; omega
    have ha_sq : 1 ≤ p.1 ^ 2 := by nlinarith only [ha1]
    omega

/-- Disjoint-support upper bound for `h3OffDiagPairs` at ANY `d : ℕ`. -/
theorem h3OffDiagPairs_conv_le {X L d : ℕ} (hL : 2 ≤ L) (hL_ev : 2 ∣ L) (h2LX : 2 * L ≤ 2 * X) :
    multiPairConv (h3OffDiagPairs X L) d ≤ PrimeMTM.rH3 ((X - L / 2) + d) ∧
    (1 ≤ multiPairConv (h3OffDiagPairs X L) d → 1 ≤ (X - L / 2) + d ∧ (X - L / 2) + d < 2 * (X + L)) := by
  rcases hL_ev with ⟨Lhalf, hLhalf⟩
  have hLdiv2 : L / 2 = Lhalf := by omega
  set jLimit := (2 * X) / L - 1
  set m := (X - L / 2) + d
  set S := (Finset.Icc 1 (2 * m) ×ˢ Finset.Icc 1 m).filter
    (fun p => Odd p.1 ∧ 2 * p.2 ≤ p.1 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = m)
  have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  -- Exact cardinality of a single `H₃` pair `(loA, hiA, loB, hiB)` at ANY `d`:
  have hpair_card : ∀ (loA hiA loB hiB : ℕ),
      2 ∣ hiB → hiB ≤ loA → (X - L / 2) + hiB / 2 = loA →
      listConv (oddSquaresShifted loA hiA) (h3ReversedSquares loB hiB) d =
      (S.filter (fun p => loA ≤ p.1 ^ 2 ∧ p.1 ^ 2 < hiA ∧ loB ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < hiB)).card := by
    intro loA hiA loB hiB hhiB_ev hsep hsh
    set M := hiA + hiB + 1
    have hxsM : ∀ x ∈ oddSquaresShifted loA hiA, x < M := fun x hx => by
      rcases (oddSquaresShifted_mem_iff loA hiA x).mp hx with ⟨_, _, _, hhi, rfl⟩; omega
    have hysM : ∀ y ∈ h3ReversedSquares loB hiB, y < M := fun y hy => by
      rcases (h3ReversedSquares_mem_iff hhiB_ev y).mp hy with ⟨_, _, _, hhi, rfl⟩; omega
    rw [listConv_eq_sum_filter hxsM hysM]
    set T := (Finset.range M ×ˢ Finset.range M).filter fun xy =>
      xy.1 + xy.2 = d ∧ xy.1 ∈ oddSquaresShifted loA hiA ∧ xy.2 ∈ h3ReversedSquares loB hiB
    have hsum_T : (∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
        if x + y = d then (oddSquaresShifted loA hiA).count x * (h3ReversedSquares loB hiB).count y else 0) = T.card := by
      rw [← Finset.sum_product', Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [nodup_count_eq_ite (oddSquaresShifted_nodup loA hiA) xy.1,
          nodup_count_eq_ite (h3ReversedSquares_nodup hhiB_ev) xy.2]
      by_cases h1 : xy.1 + xy.2 = d <;> by_cases h2 : xy.1 ∈ oddSquaresShifted loA hiA <;>
        by_cases h3 : xy.2 ∈ h3ReversedSquares loB hiB <;> simp [h1, h2, h3]
    rw [hsum_T]; symm
    refine Finset.card_bij (fun p _ => (p.1 ^ 2 - loA, hiB / 2 - 2 * p.2 ^ 2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hloA, hhiA, hloB, hhiB⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpI, ha_odd, h2ba, hsub⟩
      have hb1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpI).2).1
      have h4b : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [h2ba]
      have hsum : p.1 ^ 2 = m + 2 * p.2 ^ 2 := by omega
      have h2b_le : 2 * p.2 ^ 2 ≤ hiB / 2 := by omega
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega,
        (oddSquaresShifted_mem_iff loA hiA _).mpr ⟨p.1, ha_odd, hloA, hhiA, rfl⟩,
        (h3ReversedSquares_mem_iff hhiB_ev _).mpr ⟨p.2, hb1, hloB, hhiB, rfl⟩⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨_, hloA1, _, _, hhiB1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, hloA2, _, _, hhiB2⟩
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      have hsq1 : p1.1 ^ 2 = p2.1 ^ 2 := by omega
      have ha : p1.1 = p2.1 := by nlinarith only [hsq1]
      have h2b1 : 2 * p1.2 ^ 2 ≤ hiB / 2 := by omega
      have h2b2 : 2 * p2.2 ^ 2 ≤ hiB / 2 := by omega
      have hsq2 : p1.2 ^ 2 = p2.2 ^ 2 := by omega
      have hb : p1.2 = p2.2 := by nlinarith only [hsq2]
      exact Prod.ext ha hb
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨_, hsum_xy, hmem1, hmem2⟩
      rcases (oddSquaresShifted_mem_iff loA hiA xy.1).mp hmem1 with ⟨a, ha_odd, hloA, hhiA, hax⟩
      rcases (h3ReversedSquares_mem_iff hhiB_ev xy.2).mp hmem2 with ⟨b, hb1, hloB, hhiB, hby⟩
      have h2b_le : 2 * b ^ 2 ≤ hiB / 2 := by omega
      have hsub : a ^ 2 - 2 * b ^ 2 = m := by omega
      have h4b_lt : 4 * b ^ 2 < a ^ 2 := by omega
      have h2ba : 2 * b ≤ a := by nlinarith only [h4b_lt]
      have ha1 : 1 ≤ a := by rcases ha_odd with ⟨k, rfl⟩; omega
      have ha_sq_le : a ^ 2 ≤ 2 * m := by omega
      have ha_le : a ≤ 2 * m := by nlinarith only [ha1, ha_sq_le]
      have hb_sq_le : b ^ 2 ≤ m := by omega
      have hb_le : b ≤ m := by nlinarith only [hb1, hb_sq_le]
      refine ⟨(a, b), ?_, Prod.ext hax hby⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_le⟩,
        Finset.mem_Icc.mpr ⟨hb1, hb_le⟩⟩, ha_odd, h2ba, hsub⟩, hloA, hhiA, hloB, hhiB⟩
  have hconv_eq : multiPairConv (h3OffDiagPairs X L) d =
      ∑ j ∈ Finset.range jLimit,
        (S.filter (fun p => X + j * (L / 2) ≤ p.1 ^ 2 ∧ p.1 ^ 2 < X + (j + 3) * (L / 2) ∧
          j * L ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < (j + 1) * L)).card := by
    unfold multiPairConv h3OffDiagPairs
    simp only [h2LX, ↓reduceIte, List.map_map]
    rw [hsum_rng]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < jLimit := Finset.mem_range.mp hj
    have hj2L : (j + 2) * L ≤ 2 * X := by
      have h1 : j + 2 ≤ (2 * X) / L := by dsimp only [jLimit] at hj_lt; omega
      exact le_trans (Nat.mul_le_mul_right L h1) (Nat.div_mul_le_self (2 * X) L)
    have hhiB_ev : 2 ∣ (j + 1) * L := ⟨(j + 1) * Lhalf, by rw [hLhalf]; ring⟩
    have hhiB_div : ((j + 1) * L) / 2 = (j + 1) * Lhalf := by
      have : (j + 1) * L = 2 * ((j + 1) * Lhalf) := by rw [hLhalf]; ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    have hsep : (j + 1) * L ≤ X + j * (L / 2) := by rw [hLdiv2]; nlinarith
    have hsh : (X - L / 2) + ((j + 1) * L) / 2 = X + j * (L / 2) := by
      have hLhalf_le : Lhalf ≤ X := by omega
      have hmul : (j + 1) * Lhalf = j * Lhalf + Lhalf := by ring
      rw [hLdiv2, hhiB_div]; omega
    exact hpair_card _ _ _ _ hhiB_ev hsep hsh
  refine ⟨?_, ?_⟩
  · change multiPairConv (h3OffDiagPairs X L) d ≤ S.card
    rw [hconv_eq, ← Finset.card_biUnion]
    · exact Finset.card_le_card (by intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h⟩; exact (Finset.mem_filter.mp h).1)
    · intro j1 _ j2 _ hne; change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j1 + 1) * L ≤ j2 * L := Nat.mul_le_mul_right L hlt; omega
      · have : (j2 + 1) * L ≤ j1 * L := Nat.mul_le_mul_right L hgt; omega
  · intro hpos
    rw [hconv_eq] at hpos
    have hex : ∃ j ∈ Finset.range jLimit, 0 < (S.filter (fun p => X + j * (L / 2) ≤ p.1 ^ 2 ∧
        p.1 ^ 2 < X + (j + 3) * (L / 2) ∧ j * L ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < (j + 1) * L)).card := by
      by_contra hall; push Not at hall
      have h0 : ∑ j ∈ Finset.range jLimit, (S.filter (fun p => X + j * (L / 2) ≤ p.1 ^ 2 ∧
          p.1 ^ 2 < X + (j + 3) * (L / 2) ∧ j * L ≤ 4 * p.2 ^ 2 ∧ 4 * p.2 ^ 2 < (j + 1) * L)).card = 0 :=
        Finset.sum_eq_zero (fun j hj => Nat.eq_zero_of_le_zero (hall j hj))
      omega
    rcases hex with ⟨j, hj, hcard⟩
    rcases Finset.card_pos.mp hcard with ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, _, hhiA, hloB, _⟩
    rcases Finset.mem_filter.mp hpS with ⟨_, ha_odd, h2ba, hsub⟩
    have hj_lt : j < jLimit := Finset.mem_range.mp hj
    have hj2L : (j + 2) * L ≤ 2 * X := by
      have h1 : j + 2 ≤ (2 * X) / L := by dsimp only [jLimit] at hj_lt; omega
      exact le_trans (Nat.mul_le_mul_right L h1) (Nat.div_mul_le_self (2 * X) L)
    have h4b : 4 * p.2 ^ 2 ≤ p.1 ^ 2 := by nlinarith only [h2ba]
    have ha1 : 1 ≤ p.1 := by rcases ha_odd with ⟨t, ht⟩; omega
    have hpos_m : 1 ≤ m := by
      have hodd_a : Odd (p.1 ^ 2) := ha_odd.pow
      rcases hodd_a with ⟨t, ht⟩
      omega
    have hhiA' : p.1 ^ 2 < 2 * X + 2 * L := by
      have : (j + 3) * Lhalf ≤ X + Lhalf := by nlinarith
      rw [hLdiv2] at hhiA; omega
    omega

/-! ### Telescoping, Element-Range, `Nodup`, and Packing Coefficient Lemmas -/

/-- General monotone telescoping bound: `∑_{i < k} (f (i + d) - f i) ≤ d * f (k + d)`. -/
lemma sum_sub_mono_stride_le (f : ℕ → ℕ) (hf : Monotone f) (d k : ℕ) :
    ∑ i ∈ Finset.range k, (f (i + d) - f i) ≤ d * f (k + d) := by
  have hadd : (∑ i ∈ Finset.range k, (f (i + d) - f i)) + (∑ i ∈ Finset.range k, f i) =
      ∑ i ∈ Finset.range k, f (i + d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hf (Nat.le_add_right i d))
  have hshift : ∑ i ∈ Finset.range k, f (i + d) = ∑ j ∈ Finset.Ico d (k + d), f j := by
    refine Finset.sum_bij (fun i _ => i + d) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hi; omega
    · intro _ _ _ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hsub : Finset.Ico d (k + d) ⊆ Finset.range k ∪ Finset.Ico k (k + d) := by
    intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k (k + d)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hle : ∑ j ∈ Finset.Ico d (k + d), f j ≤
      (∑ i ∈ Finset.range k, f i) + ∑ j ∈ Finset.Ico k (k + d), f j := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have htail : ∑ j ∈ Finset.Ico k (k + d), f j ≤ d * f (k + d) := by
    calc ∑ j ∈ Finset.Ico k (k + d), f j
        ≤ ∑ _j ∈ Finset.Ico k (k + d), f (k + d) :=
          Finset.sum_le_sum fun j hj => hf (le_of_lt (Finset.mem_Ico.mp hj).2)
      _ = d * f (k + d) := by simp
  omega

/-- Reversed monotone telescoping bound for `i < k`: `∑_{i < k} (f (k + d - 1 - i) - f (k - 1 - i)) ≤ d * f (k + d)`. -/
lemma sum_sub_rev_mono_stride_le (f : ℕ → ℕ) (hf : Monotone f) (d k : ℕ) :
    ∑ i ∈ Finset.range k, (f (k - 1 - i + d) - f (k - 1 - i)) ≤ d * f (k + d) := by
  have hbij : ∑ i ∈ Finset.range k, (f (k - 1 - i + d) - f (k - 1 - i)) =
      ∑ j ∈ Finset.range k, (f (j + d) - f j) := by
    refine Finset.sum_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hbij]; exact sum_sub_mono_stride_le f hf d k

lemma h12InteriorPairs_elem_lt {c X L : ℕ} (hc : 1 ≤ c) :
    ∀ p ∈ h12InteriorPairs c X L,
      (∀ x ∈ p.1, x < L ∧ x < 2 * L) ∧ (∀ y ∈ p.2, y < 2 * L) ∧ p.1.Nodup ∧ p.2.Nodup := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_, oddSquaresShifted_nodup _ _, ?_⟩
  · rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨a, _, hlo, hhi, rfl⟩
    have : (i + 1) * L = i * L + L := by ring
    omega
  · rw [scaledSquaresShiftedTight_eq hc] at hy
    rcases (scaledSquaresShifted_mem_iff hc _ _ y).mp hy with ⟨b, _, hlo, hhi, rfl⟩
    have : (i + 1) * L = i * L + L := by ring
    omega
  · rw [scaledSquaresShiftedTight_eq hc]; exact scaledSquaresShifted_nodup hc _ _

lemma h12BoundaryPair_elem_lt {c X L : ℕ} (hc : 1 ≤ c) (hL : 1 ≤ L) :
    ∀ p ∈ h12BoundaryPair c X L,
      (∀ x ∈ p.1, x < 2 * L) ∧ (∀ y ∈ p.2, y < 2 * L) ∧ p.1.Nodup ∧ p.2.Nodup := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  have hX_lt : X < (X / L + 1) * L := by
    have h1 := Nat.div_add_mod X L; have h2 := Nat.mod_lt X hL
    have h3 : (X / L + 1) * L = L * (X / L) + L := by ring
    omega
  have hmul : (X / L + 1) * L = (X / L) * L + L := by ring
  refine ⟨fun x hx => ?_, fun y hy => ?_, oddSquaresShifted_nodup _ _, ?_⟩
  · rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨a, _, hlo, hhi, rfl⟩; omega
  · rw [scaledSquaresShiftedTight_eq hc] at hy
    rcases (scaledSquaresShifted_mem_iff hc _ _ y).mp hy with ⟨b, _, hlo, hhi, rfl⟩; omega
  · rw [scaledSquaresShiftedTight_eq hc]; exact scaledSquaresShifted_nodup hc _ _

lemma h3OffDiagPairs_elem_lt {X L : ℕ} (hL_ev : 2 ∣ L) :
    ∀ p ∈ h3OffDiagPairs X L,
      (∀ x ∈ p.1, x < 2 * L) ∧ (∀ y ∈ p.2, y < 2 * L) ∧ p.1.Nodup ∧ p.2.Nodup := by
  rcases hL_ev with ⟨Lhalf, hLhalf⟩
  have hLdiv2 : L / 2 = Lhalf := by omega
  intro p hp
  rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
  have hhi_ev : 2 ∣ (j + 1) * L := ⟨(j + 1) * Lhalf, by rw [hLhalf]; ring⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_, oddSquaresShifted_nodup _ _, h3ReversedSquares_nodup hhi_ev⟩
  · rcases (oddSquaresShifted_mem_iff _ _ x).mp hx with ⟨a, _, hlo, hhi, rfl⟩
    have : (j + 3) * (L / 2) = j * (L / 2) + 3 * (L / 2) := by ring
    omega
  · rcases (h3ReversedSquares_mem_iff hhi_ev y).mp hy with ⟨b, _, hlo, hhi, rfl⟩
    have : (j + 1) * L = j * L + L := by ring
    omega

/-- Exact telescoping bound without `k + d` overshoot: cap `f t := min (g t) M`. -/
private lemma sum_sub_rev_mono_stride_cap {f : ℕ → ℕ} (hf : Monotone f) (d k M : ℕ)
    (hM : ∀ i < k, f (k - 1 - i + d) ≤ M) :
    ∑ i ∈ Finset.range k, (f (k - 1 - i + d) - f (k - 1 - i)) ≤ d * M := by
  let fc : ℕ → ℕ := fun t => min (f t) M
  have hfc : Monotone fc := fun a b hab => min_le_min_right M (hf hab)
  have heq : ∑ i ∈ Finset.range k, (f (k - 1 - i + d) - f (k - 1 - i)) =
      ∑ i ∈ Finset.range k, (fc (k - 1 - i + d) - fc (k - 1 - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := hM i (Finset.mem_range.mp hi)
    have h2 : f (k - 1 - i) ≤ M := le_trans (hf (Nat.le_add_right _ d)) h1
    simp only [fc, min_eq_left h1, min_eq_left h2]
  rw [heq]
  exact le_trans (sum_sub_rev_mono_stride_le fc hfc d k) (Nat.mul_le_mul_left d (min_le_right _ _))

/-- Exact monotone telescoping bound capped at `M`. -/
private lemma sum_sub_mono_stride_cap {f : ℕ → ℕ} (hf : Monotone f) (d k M : ℕ)
    (hM : ∀ i < k, f (i + d) ≤ M) :
    ∑ i ∈ Finset.range k, (f (i + d) - f i) ≤ d * M := by
  let fc : ℕ → ℕ := fun t => min (f t) M
  have hfc : Monotone fc := fun a b hab => min_le_min_right M (hf hab)
  have heq : ∑ i ∈ Finset.range k, (f (i + d) - f i) =
      ∑ i ∈ Finset.range k, (fc (i + d) - fc i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := hM i (Finset.mem_range.mp hi)
    have h2 : f i ≤ M := le_trans (hf (Nat.le_add_right i d)) h1
    simp only [fc, min_eq_left h1, min_eq_left h2]
  rw [heq]
  exact le_trans (sum_sub_mono_stride_le fc hfc d k) (Nat.mul_le_mul_left d (min_le_right _ _))

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]

/-- Telescoping element-count bound for `h12InteriorPairs c X L` (`c ≥ 1`). -/
theorem h12InteriorPairs_Ntot_le {c X L : ℕ} (_hc : 1 ≤ c) :
    let pairs := h12InteriorPairs c X L
    ((List.range (X / L)).map fun i =>
      (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
      (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum ≤
      3 * Nat.sqrt (X + L) + 4 * (X / L) ∧
    (pairs.map fun pr => pr.1.length + pr.2.length).sum ≤ 3 * Nat.sqrt (X + L) + 4 * (X / L) := by
  set k := X / L
  have hkL_le : k * L ≤ X := Nat.div_mul_le_self X L
  have h1 : (∑ i ∈ Finset.range k, (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2)) ≤ Nat.sqrt (X + L) + 2 * k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htele := sum_sub_mono_stride_cap (f := fun t => Nat.sqrt (t * L))
      (fun a b hab => Nat.sqrt_le_sqrt (Nat.mul_le_mul_right L hab)) 1 k (Nat.sqrt (X + L)) (fun i hi => by
        exact Nat.sqrt_le_sqrt (le_trans (Nat.mul_le_mul_right L hi) (by omega)))
    omega
  have h2 : (∑ i ∈ Finset.range k,
      (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)) ≤
      2 * Nat.sqrt (X + L) + 2 * k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    set rem := X - k * L
    have hle_sum : ∑ i ∈ Finset.range k,
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c)) =
        ∑ i ∈ Finset.range k,
          (Nat.sqrt ((rem + (k - 1 - i + 2) * L) / max 1 c) - Nat.sqrt ((rem + (k - 1 - i) * L) / max 1 c)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hA : X + L - i * L = rem + (k - 1 - i + 2) * L := by
        have hk_eq : k = (k - 1 - i) + i + 1 := by omega
        have hmul : k * L = (k - 1 - i) * L + i * L + L := by
          calc k * L = ((k - 1 - i) + i + 1) * L := by rw [← hk_eq]
            _ = (k - 1 - i) * L + i * L + L := by ring
        have hmul2 : (k - 1 - i + 2) * L = (k - 1 - i) * L + L + L := by ring
        omega
      have hB : X - (i + 1) * L = rem + (k - 1 - i) * L := by
        have hk_eq : k = (k - 1 - i) + (i + 1) := by omega
        have hmul : k * L = (k - 1 - i) * L + (i + 1) * L := by
          calc k * L = ((k - 1 - i) + (i + 1)) * L := by rw [← hk_eq]
            _ = (k - 1 - i) * L + (i + 1) * L := by ring
        omega
      rw [hA, hB]
    have htele := sum_sub_rev_mono_stride_cap (f := fun t => Nat.sqrt ((rem + t * L) / max 1 c))
      (fun a b hab => Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right L hab) rem)))
      2 k (Nat.sqrt (X + L)) (fun i hi => by
        have h1' : k - 1 - i + 2 ≤ k + 1 := by omega
        have h2' : rem + (k - 1 - i + 2) * L ≤ rem + (k + 1) * L :=
          Nat.add_le_add_left (Nat.mul_le_mul_right L h1') rem
        have h3' : rem + (k + 1) * L = X + L := by
          have : (k + 1) * L = k * L + L := by ring
          omega
        exact Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self _ _) (by omega)))
    rw [hle_sum]; omega
  have hcnt : ((List.range k).map fun i =>
      (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
      (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum ≤
      3 * Nat.sqrt (X + L) + 4 * k := by
    rw [list_sum_map_range, Finset.sum_add_distrib]; omega
  refine ⟨hcnt, ?_⟩
  dsimp only [h12InteriorPairs]
  rw [List.map_map, list_sum_map_range]
  have hle : ∑ i ∈ Finset.range k,
      ((oddSquaresShifted (i * L) ((i + 1) * L)).length +
       (scaledSquaresShiftedTight c (X - (i + 1) * L) (X + L - i * L)).length) ≤
      ∑ i ∈ Finset.range k,
        ((Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
         (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)) :=
    Finset.sum_le_sum fun i _ => Nat.add_le_add (oddSquaresShifted_length_le _ _) (scaledSquaresShiftedTight_length_le _ _ _)
  rw [← list_sum_map_range] at hle
  exact le_trans hle hcnt

lemma h12BoundaryPair_Ntot_le {c X L : ℕ} :
    let pairs := h12BoundaryPair c X L
    (Nat.sqrt (X + L) - Nat.sqrt ((X / L) * L) + 2) +
      (Nat.sqrt ((X + L - (X / L) * L) / max 1 c) - Nat.sqrt (0 / max 1 c) + 2) ≤
      2 * Nat.sqrt (X + L) + 4 ∧
    (pairs.map fun pr => pr.1.length + pr.2.length).sum ≤ 2 * Nat.sqrt (X + L) + 4 := by
  have h1 : Nat.sqrt ((X + L - (X / L) * L) / max 1 c) ≤ Nat.sqrt (X + L) :=
    Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
  have hcnt : (Nat.sqrt (X + L) - Nat.sqrt ((X / L) * L) + 2) +
      (Nat.sqrt ((X + L - (X / L) * L) / max 1 c) - Nat.sqrt (0 / max 1 c) + 2) ≤
      2 * Nat.sqrt (X + L) + 4 := by omega
  refine ⟨hcnt, ?_⟩
  dsimp only [h12BoundaryPair]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have ha := oddSquaresShifted_length_le ((X / L) * L) (X + L)
  have hb := scaledSquaresShiftedTight_length_le c 0 (X + L - (X / L) * L)
  omega

/-- Telescoping element-count bound for `h3OffDiagPairs X L`. -/
theorem h3OffDiagPairs_Ntot_le {X L : ℕ} (hL_ev : 2 ∣ L) :
    let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
    let pairs := h3OffDiagPairs X L
    ((List.range jLimit).map fun j =>
      (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
      (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum ≤
      4 * Nat.sqrt (2 * X + 2 * L) + 4 * jLimit ∧
    (pairs.map fun pr => pr.1.length + pr.2.length).sum ≤ 4 * Nat.sqrt (2 * X + 2 * L) + 4 * jLimit := by
  rcases hL_ev with ⟨Lhalf, hLhalf⟩
  have hLdiv2 : L / 2 = Lhalf := by omega
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  have hj_bound : ∀ j < jLimit, (j + 2) * L ≤ 2 * X := fun j hj => by
    dsimp only [jLimit] at hj
    split_ifs at hj with h2LX
    · exact le_trans (Nat.mul_le_mul_right L (by omega : j + 2 ≤ (2 * X) / L)) (Nat.div_mul_le_self (2 * X) L)
    · omega
  have h1 : (∑ j ∈ Finset.range jLimit,
      (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2)) ≤
      3 * Nat.sqrt (2 * X + 2 * L) + 2 * jLimit := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htele := sum_sub_mono_stride_cap (f := fun t => Nat.sqrt (X + t * (L / 2)))
      (fun a b hab => Nat.sqrt_le_sqrt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) X))
      3 jLimit (Nat.sqrt (2 * X + 2 * L)) (fun j hj => by
        have h2 := hj_bound j hj
        have h3 : X + (j + 3) * (L / 2) ≤ 2 * X + 2 * L := by rw [hLdiv2]; nlinarith
        exact Nat.sqrt_le_sqrt h3)
    omega
  have h2 : (∑ j ∈ Finset.range jLimit,
      (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)) ≤
      Nat.sqrt (2 * X + 2 * L) + 2 * jLimit := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htele := sum_sub_mono_stride_cap (f := fun t => Nat.sqrt ((t * L) / 4))
      (fun a b hab => Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.mul_le_mul_right L hab)))
      1 jLimit (Nat.sqrt (2 * X + 2 * L)) (fun j hj => by
        have h2 := hj_bound j hj
        have h3 : (j + 1) * L ≤ 2 * X := le_trans (Nat.mul_le_mul_right L (by omega : j + 1 ≤ j + 2)) h2
        exact Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self _ 4) (by omega)))
    omega
  have hcnt : ((List.range jLimit).map fun j =>
      (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
      (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum ≤
      4 * Nat.sqrt (2 * X + 2 * L) + 4 * jLimit := by
    rw [list_sum_map_range, Finset.sum_add_distrib]; omega
  refine ⟨hcnt, ?_⟩
  dsimp only [h3OffDiagPairs]
  rw [List.map_map, list_sum_map_range]
  have hle : ∑ j ∈ Finset.range jLimit,
      ((oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2))).length +
       (h3ReversedSquares (j * L) ((j + 1) * L)).length) ≤
      ∑ j ∈ Finset.range jLimit,
        ((Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
         (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)) :=
    Finset.sum_le_sum fun j _ => Nat.add_le_add (oddSquaresShifted_length_le _ _) (h3ReversedSquares_length_le _ _)
  rw [← list_sum_map_range] at hle
  exact le_trans hle hcnt

lemma weighted_list_sum_le_of_lt {B2 W3 R4 : ℕ} (hB2 : 1 ≤ B2) {l : List ℕ} :
    (l.map fun x => 2 ^ (R4 * ((x / W3) % B2))).sum ≤ l.length * 2 ^ (B2 * R4) := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hpow : 2 ^ (R4 * ((x / W3) % B2)) ≤ 2 ^ (B2 * R4) := by
      have hlt : (x / W3) % B2 < B2 := Nat.mod_lt _ (by omega)
      have hmul : R4 * ((x / W3) % B2) ≤ B2 * R4 := by rw [mul_comm B2 R4]; exact Nat.mul_le_mul_left R4 (le_of_lt hlt)
      exact Nat.pow_le_pow_right (by decide) hmul
    have h1 : (rest.length + 1) * 2 ^ (B2 * R4) = 2 ^ (B2 * R4) + rest.length * 2 ^ (B2 * R4) := by ring
    omega

/-! ## Section 2: `tmZeroTape` & `tmScaledSquaresShiftedTight` -/

/-- Module-level sub-machines of `tmZeroTape` (`(numW1, B1) ↦ List.replicate (numW1 * B1) false`). -/
noncomputable def zt_mN := TM2Spec.fst natEnc natEnc
noncomputable def zt_mB1 := TM2Spec.snd natEnc natEnc
noncomputable def zt_mBlk := TM2Spec.comp zt_mB1 tmReplicateFalse

/-- `TM2Spec` producing the zero-initialized flat syndrome tape `List.replicate (numW1 * B1) false`
in strictly `O((numW1 + 1) * (B1 + 1) + W)` time and space (ZERO extra `W` factor on `numW1`!). -/
noncomputable def tmZeroTape :
    TM2Spec nat2Enc flatSyndromeTapeEnc (fun p : ℕ × ℕ => List.replicate (p.1 * p.2) false) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair zt_mN zt_mBlk) tmReplicateBoolsLinear) (fun p => by
    dsimp only [zt_mBlk, zt_mB1, zt_mN]
    induction p.1 with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add])

theorem tmZeroTape_bounds :
    ∃ C : ℕ, ∀ (numW1 B1 W : ℕ), 1 ≤ W → (natEnc numW1).length ≤ W → (natEnc B1).length ≤ W →
      let K := (numW1 + 1) * (B1 + 1) + W
      tmZeroTape.timeOf (numW1, B1) ≤ C * K ∧
      tmZeroTape.spaceOf (numW1, B1) ≤ C * K ∧
      (flatSyndromeTapeEnc (List.replicate (numW1 * B1) false)).length ≤ 4 * K := by
  obtain ⟨Cr1, hCr1⟩ := hasTSO_tmReplicateFalse
  obtain ⟨Cr2, hCr2⟩ := tmReplicateBoolsLinear_bounds
  set C0 := Cr1 + Cr2 + 1
  refine ⟨10 ^ 6 * C0, fun numW1 B1 W hW hN hB1 => ?_⟩
  set K := (numW1 + 1) * (B1 + 1) + W
  have h1_C0 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hNB_K : (numW1 + 1) * (B1 + 1) ≤ K := by dsimp only [K]; omega
  have hB1_K : B1 + 1 ≤ K := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos numW1)) hNB_K
  have hW_K : W ≤ K := by dsimp only [K]; omega
  have h1_K : 1 ≤ K := le_trans hW hW_K
  have hK_C : K ≤ C0 * K := Nat.le_mul_of_pos_left K h1_C0
  have hInL : (nat2Enc (numW1, B1)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hBlkL : (listBitEnc boolBitEnc (List.replicate B1 false)).length ≤ 4 * B1 := by
    rw [listBitEnc_boolBitEnc_length, List.length_replicate]
  have hOutL : (flatSyndromeTapeEnc (List.replicate (numW1 * B1) false)).length ≤ 4 * K := by
    dsimp only [flatSyndromeTapeEnc]; rw [listBitEnc_boolBitEnc_length, List.length_replicate]
    have h1 : numW1 * B1 ≤ (numW1 + 1) * (B1 + 1) := Nat.mul_le_mul (Nat.le_succ numW1) (Nat.le_succ B1)
    dsimp only [K]; omega
  have hOutL' : (listBitEnc boolBitEnc (List.replicate numW1 (List.replicate B1 false)).flatten).length ≤ 4 * K := by
    have heq : ∀ n, (List.replicate n (List.replicate B1 false)).flatten = List.replicate (n * B1) false := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]
    rw [heq numW1]; exact hOutL
  have ⟨hN_t, hN_s⟩ := tm_fst_ts natEnc natEnc (numW1, B1) hN hB1
  have ⟨hB_t, hB_s⟩ := tm_snd_ts natEnc natEnc (numW1, B1) hN hB1
  have hr1 := hCr1 B1 trivial; dsimp only at hr1
  have hr1_t : tmReplicateFalse.timeOf B1 ≤ C0 * K :=
    le_trans hr1.1 (Nat.mul_le_mul (show Cr1 ≤ C0 by dsimp only [C0]; omega) hB1_K)
  have hr1_s : tmReplicateFalse.spaceOf B1 ≤ C0 * K :=
    le_trans hr1.2.1 (Nat.mul_le_mul (show Cr1 ≤ C0 by dsimp only [C0]; omega) hB1_K)
  have ⟨hBlk_t0, hBlk_s0⟩ := tm_comp_ts zt_mB1 tmReplicateFalse (numW1, B1) hB_t hB_s hr1_t hr1_s hInL hB1 hBlkL
  have hBlk_t : zt_mBlk.timeOf (numW1, B1) ≤ 1000 * (C0 * K) := by
    dsimp only [zt_mBlk]; linarith only [hBlk_t0, hB1_K, hW_K, hK_C, h1_K]
  have hBlk_s : zt_mBlk.spaceOf (numW1, B1) ≤ 1000 * (C0 * K) := by
    dsimp only [zt_mBlk]; linarith only [hBlk_s0, hB1_K, hW_K, hK_C, h1_K]
  have ⟨hRp_t, hRp_s, hRp_o⟩ := tm_pair_ts zt_mN zt_mBlk (numW1, B1) hN_t hN_s hBlk_t hBlk_s hInL hN hBlkL
  have hr2 := hCr2 numW1 (List.replicate B1 false); rw [List.length_replicate] at hr2
  have hr2_sz : numW1 * (B1 + 1) + B1 + 1 ≤ K := by
    have : numW1 * (B1 + 1) + B1 + 1 = (numW1 + 1) * (B1 + 1) := by ring
    omega
  have hr2_t : tmReplicateBoolsLinear.timeOf (numW1, List.replicate B1 false) ≤ C0 * K :=
    le_trans hr2.1 (Nat.mul_le_mul (show Cr2 ≤ C0 by dsimp only [C0]; omega) hr2_sz)
  have hr2_s : tmReplicateBoolsLinear.spaceOf (numW1, List.replicate B1 false) ≤ C0 * K :=
    le_trans hr2.2.1 (Nat.mul_le_mul (show Cr2 ≤ C0 by dsimp only [C0]; omega) hr2_sz)
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (TM2Spec.pair zt_mN zt_mBlk) tmReplicateBoolsLinear (numW1, B1)
    hRp_t hRp_s hr2_t hr2_s hInL hRp_o hOutL'
  have hEqT : tmZeroTape.timeOf (numW1, B1) = (TM2Spec.comp (TM2Spec.pair zt_mN zt_mBlk) tmReplicateBoolsLinear).timeOf (numW1, B1) := by
    unfold tmZeroTape; exact tmSpecCongr_timeOf _ _ (numW1, B1)
  have hEqS : tmZeroTape.spaceOf (numW1, B1) = (TM2Spec.comp (TM2Spec.pair zt_mN zt_mBlk) tmReplicateBoolsLinear).spaceOf (numW1, B1) := by
    unfold tmZeroTape; exact tmSpecCongr_spaceOf _ _ (numW1, B1)
  have hdist : 10 ^ 6 * C0 * K = 10 ^ 6 * (C0 * K) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · rw [hEqT]; linarith only [hAll_t, hdist, hB1_K, hW_K, hK_C, h1_K]
  · rw [hEqS]; linarith only [hAll_s, hdist, hB1_K, hW_K, hK_C, h1_K]

attribute [irreducible] tmZeroTape

/-! ### `tmScaledSquaresShiftedTight M` (telescoping `cnt = √(hi/c) - √(lo/c) + 2`) -/

private abbrev cap4R := ℕ × (ℕ × (ℕ × ℕ))
private abbrev cap4REnc : cap4R → List Bool := pairBitEnc natEnc nat3Enc

private def capScaledSqStepFn (ctx : cap4R) (d : ℕ) : List ℕ :=
  let c := ctx.1; let lo := ctx.2.1; let hi := ctx.2.2.1; let bSt := ctx.2.2.2
  let b := bSt + d
  let cb2 := c * (b * b)
  if decide (1 ≤ b) then
    if decide (lo ≤ cb2) then
      if decide (cb2 < hi) then [cb2 - lo] else []
    else []
  else []

private lemma scaledSquaresShiftedTight_eq_flatten (c lo hi : ℕ) :
    scaledSquaresShiftedTight c lo hi =
      (listScanMap (fun p : cap4R × ℕ => (p.1, capScaledSqStepFn p.1 p.2))
        (c, (lo, (hi, max 1 (Nat.sqrt (lo / max 1 c)))))
        (List.range (Nat.sqrt (hi / max 1 c) + 1 - max 1 (Nat.sqrt (lo / max 1 c)) + 1))).flatten := by
  rw [listScanMap_constState_eq]
  unfold scaledSquaresShiftedTight
  rw [List.filterMap_map]; dsimp only [Function.comp_def]; rw [filterMap_ite_eq_map_flatten]
  congr 1; apply List.map_congr_left; intro d _
  unfold capScaledSqStepFn; dsimp only
  have hsq : (max 1 (Nat.sqrt (lo / max 1 c)) + d) ^ 2 =
      (max 1 (Nat.sqrt (lo / max 1 c)) + d) * (max 1 (Nat.sqrt (lo / max 1 c)) + d) := sq _
  rw [hsq]
  by_cases h1 : 1 ≤ max 1 (Nat.sqrt (lo / max 1 c)) + d <;>
    by_cases h2 : lo ≤ c * ((max 1 (Nat.sqrt (lo / max 1 c)) + d) * (max 1 (Nat.sqrt (lo / max 1 c)) + d)) <;>
    by_cases h3 : c * ((max 1 (Nat.sqrt (lo / max 1 c)) + d) * (max 1 (Nat.sqrt (lo / max 1 c)) + d)) < hi <;>
    simp [h1, h2, h3]

private noncomputable def tmCapScaledSqStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc cap4REnc natEnc) (pairBitEnc cap4REnc (listBitEnc natEnc))
      (fun p => (p.1, capScaledSqStepFn p.1 p.2)) :=
  let eIn := pairBitEnc cap4REnc natEnc
  let mCtx := TM2Spec.fst cap4REnc natEnc
  let mD := TM2Spec.snd cap4REnc natEnc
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

/-- Module-level sub-machines of `tmScaledSquaresShiftedTight`. -/
noncomputable def sst_mC := TM2Spec.fst natEnc nat2Enc
noncomputable def sst_mLH := TM2Spec.snd natEnc nat2Enc
noncomputable def sst_mLo := TM2Spec.comp sst_mLH (TM2Spec.fst natEnc natEnc)
noncomputable def sst_mHi := TM2Spec.comp sst_mLH (TM2Spec.snd natEnc natEnc)
noncomputable def sst_m1 := TM2Spec.const nat3Enc natEnc 1
noncomputable def sst_mC1 := TM2Spec.comp (TM2Spec.pair sst_m1 sst_mC) tmMaxNat
noncomputable def sst_mBSt := TM2Spec.comp (TM2Spec.pair sst_m1
  (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair sst_mLo sst_mC1) tmNatDiv) tmNatISqrt)) tmMaxNat
noncomputable def sst_mBEnd := TM2Spec.comp (TM2Spec.pair
  (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair sst_mHi sst_mC1) tmNatDiv) tmNatISqrt) sst_m1) tmNatAdd
noncomputable def sst_mCnt := TM2Spec.comp (TM2Spec.pair (TM2Spec.comp (TM2Spec.pair sst_mBEnd sst_mBSt) tmNatSub) sst_m1) tmNatAdd
noncomputable def sst_mRng := TM2Spec.comp sst_mCnt tmRange
noncomputable def sst_mCtx := TM2Spec.pair sst_mC (TM2Spec.pair sst_mLo (TM2Spec.pair sst_mHi sst_mBSt))
noncomputable def sst_mScan (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair sst_mCtx sst_mRng)
    (tmListScanMap cap4REnc natEnc (listBitEnc natEnc) _ (tmCapScaledSqStep M))

/-- `TM2Spec` for `scaledSquaresShiftedTight` with tight telescoping count `√(hi/c) - √(lo/c) + 2`. -/
noncomputable def tmScaledSquaresShiftedTight
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc (listBitEnc natEnc) (fun p : ℕ × (ℕ × ℕ) => scaledSquaresShiftedTight p.1 p.2.1 p.2.2) :=
  tmSpecCongr (TM2Spec.comp (sst_mScan M) (tmListFlatten natEnc))
    (fun p => (scaledSquaresShiftedTight_eq_flatten p.1 p.2.1 p.2.2).symm)

private lemma tmCapScaledSqStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c lo hi bSt d W : ℕ), 1 ≤ W →
      (natEnc c).length ≤ W → (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      (natEnc bSt).length ≤ W → (natEnc d).length ≤ 2 * W →
      (natEnc (bSt + d)).length ≤ 2 * W →
      (tmCapScaledSqStep M).timeOf ((c, (lo, (hi, bSt))), d) ≤ C * (mulTimeBound M (8 * W) + W) ∧
      (tmCapScaledSqStep M).spaceOf ((c, (lo, (hi, bSt))), d) ≤ C * (mulTimeBound M (8 * W) * maxPushCount M.tm + W) ∧
      (listBitEnc natEnc (capScaledSqStepFn (c, (lo, (hi, bSt))) d)).length ≤ 14 * W := by
  obtain ⟨Cs, hCs⟩ := isLinM_tmListSingleton natEnc
  set C0 := Cs + 1
  refine ⟨10 ^ 10 * C0, fun c lo hi bSt d W hW hc hlo hhi hst hd hbL => ?_⟩
  set ctx : cap4R := (c, (lo, (hi, bSt))); set q := (ctx, d)
  set b := bSt + d; set b2 := b * b; set cb2 := c * b2
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  have hb2L : (natEnc b2).length ≤ 4 * W := by dsimp only [b2]; have := natEnc_len_sq_le b; omega
  have hcb2L : (natEnc cb2).length ≤ 5 * W := by dsimp only [cb2]; have := natEnc_len_mul_le c b2; omega
  have hvalL : (natEnc (cb2 - lo)).length ≤ 5 * W := le_trans (natEnc_length_sub_le cb2 lo) hcb2L
  have hhiStL : (nat2Enc (hi, bSt)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hrestL : (nat3Enc (lo, (hi, bSt))).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc (lo, (hi, bSt))
    dsimp only [nat3Enc] at h1 ⊢; omega
  have hctxL : (cap4REnc ctx).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc ctx
    dsimp only [cap4REnc, ctx] at h1 ⊢; omega
  have hInL : (pairBitEnc cap4REnc natEnc q).length ≤ 30 * W := by
    rw [pairBitEnc_length]; dsimp only [q]; omega
  have hOutL : (listBitEnc natEnc (capScaledSqStepFn ctx d)).length ≤ 14 * W := by
    unfold capScaledSqStepFn; dsimp only [ctx]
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
    have hle : mulTimeBound M (2 * (2 * W)) ≤ Tm := mulTimeBound_mono M (by omega)
    linarith only [hmul1.1, hle]
  have hmul1_s : (tmNatMul M).spaceOf (b, b) ≤ 400 * (Sm + W) := by
    have hle : mulTimeBound M (2 * (2 * W)) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
    linarith only [hmul1.2, hle]
  have hmul2 := tmNatMul_bounds_simple M c b2 (4 * W) (by omega) (by omega) hb2L
  have hmul2_t : (tmNatMul M).timeOf (c, b2) ≤ 800 * (Tm + W) := by
    have h8 : 2 * (4 * W) = 8 * W := by ring
    rw [h8] at hmul2; linarith only [hmul2.1]
  have hmul2_s : (tmNatMul M).spaceOf (c, b2) ≤ 800 * (Sm + W) := by
    have h8 : 2 * (4 * W) = 8 * W := by ring
    rw [h8] at hmul2; dsimp only [Sm, Tm]; omega
  have hle1_t : tmNatLe.timeOf (1, b) ≤ 80 * W := by have h := tmNatLe_timeOf_le (1, b); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle1_s : tmNatLe.spaceOf (1, b) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (1, b); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hle2_t : tmNatLe.timeOf (lo, cb2) ≤ 140 * W := by have h := tmNatLe_timeOf_le (lo, cb2); dsimp only at h; omega
  have hle2_s : tmNatLe.spaceOf (lo, cb2) ≤ 140 * W := by have h := tmNatLe_spaceOf_le (lo, cb2); dsimp only at h; omega
  have hlt_t : tmNatLt.timeOf (cb2, hi) ≤ 140 * W := by have h := tmNatLt_timeOf_le (cb2, hi); dsimp only at h; omega
  have hlt_s : tmNatLt.spaceOf (cb2, hi) ≤ 140 * W := by have h := tmNatLt_spaceOf_le (cb2, hi); dsimp only at h; omega
  have hsub_t : tmNatSub.timeOf (cb2, lo) ≤ 140 * W := by have h := tmNatSub_timeOf_le (cb2, lo); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (cb2, lo) ≤ 140 * W := by have h := tmNatSub_spaceOf_le (cb2, lo); dsimp only at h; omega
  have hsg := hCs (cb2 - lo) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natEnc).timeOf (cb2 - lo) ≤ 6 * (C0 * (Tm + W)) := by
    have h1 : Cs * ((natEnc (cb2 - lo)).length + 1) ≤ C0 * (6 * W) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    linarith only [hsg.1, h1, h2, hC0W_T]
  have hsg_s : (tmListSingleton natEnc).spaceOf (cb2 - lo) ≤ 6 * (C0 * (Sm + W)) := by
    have h1 : Cs * ((natEnc (cb2 - lo)).length + 1) ≤ C0 * (6 * W) := Nat.mul_le_mul (by dsimp only [C0]; omega) (by omega)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    linarith only [hsg.2.1, h1, h2, hC0W_S]
  let eIn := pairBitEnc cap4REnc natEnc
  let mCtx := TM2Spec.fst cap4REnc natEnc
  let mD := TM2Spec.snd cap4REnc natEnc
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
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts cap4REnc natEnc q hctxL hd
  have ⟨hD_t, hD_s⟩ := tm_snd_ts cap4REnc natEnc q hctxL hd
  have ⟨hCf_t, hCf_s⟩ := tm_fst_ts natEnc nat3Enc ctx hc hrestL
  have ⟨hRf_t, hRf_s⟩ := tm_snd_ts natEnc nat3Enc ctx hc hrestL
  have ⟨hC_t, hC_s⟩ := tm_comp_ts mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hCf_t hCf_s hInL hctxL hc
  have ⟨hR_t, hR_s⟩ := tm_comp_ts mCtx (TM2Spec.snd _ _) q hCtx_t hCtx_s hRf_t hRf_s hInL hctxL hrestL
  have ⟨hLf_t, hLf_s⟩ := tm_fst_ts natEnc nat2Enc (lo, (hi, bSt)) hlo hhiStL
  have ⟨hHSf_t, hHSf_s⟩ := tm_snd_ts natEnc nat2Enc (lo, (hi, bSt)) hlo hhiStL
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts mRest (TM2Spec.fst _ _) q hR_t hR_s hLf_t hLf_s hInL hrestL hlo
  have ⟨hHS_t, hHS_s⟩ := tm_comp_ts mRest (TM2Spec.snd _ _) q hR_t hR_s hHSf_t hHSf_s hInL hrestL hhiStL
  have ⟨hHf_t, hHf_s⟩ := tm_fst_ts natEnc natEnc (hi, bSt) hhi hst
  have ⟨hSf_t, hSf_s⟩ := tm_snd_ts natEnc natEnc (hi, bSt) hhi hst
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts mHiSt (TM2Spec.fst _ _) q hHS_t hHS_s hHf_t hHf_s hInL hhiStL hhi
  have ⟨hSt_t, hSt_s⟩ := tm_comp_ts mHiSt (TM2Spec.snd _ _) q hHS_t hHS_s hSf_t hSf_s hInL hhiStL hst
  have ⟨hBp_t, hBp_s, hBp_o⟩ := tm_pair_ts mSt mD q hSt_t hSt_s hD_t hD_s hInL hst hd
  have ⟨hB_t, hB_s⟩ := tm_comp_ts _ tmNatAdd q hBp_t hBp_s hadd_t hadd_s hInL hBp_o hbL
  have ⟨hB2p_t, hB2p_s, hB2p_o⟩ := tm_pair_ts mB mB q hB_t hB_s hB_t hB_s hInL hbL hbL
  have ⟨hB2_t0, hB2_s0⟩ := tm_comp_ts _ (tmNatMul M) q hB2p_t hB2p_s hmul1_t hmul1_s hInL hB2p_o hb2L
  have hB2_t : mB2.timeOf q ≤ 2 * 10 ^ 5 * (C0 * (Tm + W)) := by linarith only [hB2_t0, hW_C0T, hTm_C0T, hW]
  have hB2_s : mB2.spaceOf q ≤ 2 * 10 ^ 5 * (C0 * (Sm + W)) := by linarith only [hB2_s0, hW_C0S, hSm_C0S, hW]
  have ⟨hCBp_t, hCBp_s, hCBp_o⟩ := tm_pair_ts mC mB2 q hC_t hC_s hB2_t hB2_s hInL hc hb2L
  have ⟨hCB_t0, hCB_s0⟩ := tm_comp_ts _ (tmNatMul M) q hCBp_t hCBp_s hmul2_t hmul2_s hInL hCBp_o hcb2L
  have hCB_t : mCB2.timeOf q ≤ 10 ^ 6 * (C0 * (Tm + W)) := by linarith only [hCB_t0, hW_C0T, hTm_C0T, hW]
  have hCB_s : mCB2.spaceOf q ≤ 10 ^ 6 * (C0 * (Sm + W)) := by linarith only [hCB_s0, hW_C0S, hSm_C0S, hW]
  have ⟨h1_t, h1_s⟩ := tm_const_ts eIn natEnc 1 q hInL h1L
  have ⟨hG1p_t, hG1p_s, hG1p_o⟩ := tm_pair_ts (TM2Spec.const eIn natEnc 1) mB q h1_t h1_s hB_t hB_s hInL h1L hbL
  have ⟨hG1_t0, hG1_s0⟩ := tm_comp_ts _ tmNatLe q hG1p_t hG1p_s hle1_t hle1_s hInL hG1p_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hG1_t : mGe1.timeOf q ≤ 2 * 10 ^ 5 * (C0 * (Tm + W)) := by linarith only [hG1_t0, hW_C0T, hW]
  have hG1_s : mGe1.spaceOf q ≤ 2 * 10 ^ 5 * (C0 * (Sm + W)) := by linarith only [hG1_s0, hW_C0S, hW]
  have ⟨hL2p_t, hL2p_s, hL2p_o⟩ := tm_pair_ts mLo mCB2 q hLo_t hLo_s hCB_t hCB_s hInL hlo hcb2L
  have ⟨hL2_t0, hL2_s0⟩ := tm_comp_ts _ tmNatLe q hL2p_t hL2p_s hle2_t hle2_s hInL hL2p_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hL2_t : mLoLe.timeOf q ≤ 5 * 10 ^ 6 * (C0 * (Tm + W)) := by linarith only [hL2_t0, hW_C0T, hW]
  have hL2_s : mLoLe.spaceOf q ≤ 5 * 10 ^ 6 * (C0 * (Sm + W)) := by linarith only [hL2_s0, hW_C0S, hW]
  have ⟨hLtp_t, hLtp_s, hLtp_o⟩ := tm_pair_ts mCB2 mHi q hCB_t hCB_s hHi_t hHi_s hInL hcb2L hhi
  have ⟨hLt_t0, hLt_s0⟩ := tm_comp_ts _ tmNatLt q hLtp_t hLtp_s hlt_t hlt_s hInL hLtp_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hLt_t : mLtHi.timeOf q ≤ 5 * 10 ^ 6 * (C0 * (Tm + W)) := by linarith only [hLt_t0, hW_C0T, hW]
  have hLt_s : mLtHi.spaceOf q ≤ 5 * 10 ^ 6 * (C0 * (Sm + W)) := by linarith only [hLt_s0, hW_C0S, hW]
  have ⟨hVp_t, hVp_s, hVp_o⟩ := tm_pair_ts mCB2 mLo q hCB_t hCB_s hLo_t hLo_s hInL hcb2L hlo
  have ⟨hVs_t0, hVs_s0⟩ := tm_comp_ts _ tmNatSub q hVp_t hVp_s hsub_t hsub_s hInL hVp_o hvalL
  have hVs_t : (TM2Spec.comp (TM2Spec.pair mCB2 mLo) tmNatSub).timeOf q ≤ 5 * 10 ^ 6 * (C0 * (Tm + W)) := by linarith only [hVs_t0, hW_C0T, hW]
  have hVs_s : (TM2Spec.comp (TM2Spec.pair mCB2 mLo) tmNatSub).spaceOf q ≤ 5 * 10 ^ 6 * (C0 * (Sm + W)) := by linarith only [hVs_s0, hW_C0S, hW]
  have ⟨hVal_t0, hVal_s0⟩ := tm_comp_ts _ (tmListSingleton natEnc) q hVs_t hVs_s hsg_t hsg_s hInL hvalL hResOut
  have hVal_t : mVal.timeOf q ≤ 2 * 10 ^ 7 * (C0 * (Tm + W)) := by linarith only [hVal_t0, hW_C0T, hW]
  have hVal_s : mVal.spaceOf q ≤ 2 * 10 ^ 7 * (C0 * (Sm + W)) := by linarith only [hVal_s0, hW_C0S, hW]
  have ⟨hNil_t, hNil_s⟩ := tm_const_ts eIn (listBitEnc natEnc) [] q hInL hNilL
  have hNil_out : (listBitEnc natEnc ([] : List ℕ)).length ≤ 14 * W := by simp [listBitEnc]
  have hC3 := tm_cond_ts3 mLtHi mVal mNil q hLt_t hLt_s hVal_t hVal_s hNil_t hNil_s hInL hResOut hNil_out
  have hC2 := tm_cond_ts3 mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil q hL2_t hL2_s hC3.1 hC3.2.1 hNil_t hNil_s hInL hC3.2.2 hNil_out
  have hC1 := tm_cond_ts3 mGe1 (TM2Spec.cond mLoLe (TM2Spec.cond mLtHi mVal mNil) mNil) mNil q hG1_t hG1_s hC2.1 hC2.2.1 hNil_t hNil_s hInL hC2.2.2 hNil_out
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts mCtx mRes q hCtx_t hCtx_s hC1.1 hC1.2.1 hInL hctxL hC1.2.2
  have hEqT : (tmCapScaledSqStep M).timeOf q = (TM2Spec.pair mCtx mRes).timeOf q := by
    unfold tmCapScaledSqStep; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmCapScaledSqStep M).spaceOf q = (TM2Spec.pair mCtx mRes).spaceOf q := by
    unfold tmCapScaledSqStep; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 10 * C0 * (Tm + W) = 10 ^ 10 * (C0 * (Tm + W)) := by ring
  have hmS : 10 ^ 10 * C0 * (Sm + W) = 10 ^ 10 * (C0 * (Sm + W)) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · rw [hEqT]; linarith only [hAll_t, hW_C0T, hW, hmT]
  · rw [hEqS]; linarith only [hAll_s, hW_C0S, hW, hmS]

attribute [local irreducible] tmCapScaledSqStep

/-- Tight telescoping complexity bounds for `tmScaledSquaresShiftedTight M`. -/
theorem tmScaledSquaresShiftedTight_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c lo hi W : ℕ), 1 ≤ c → 1 ≤ W →
      (natEnc c).length ≤ W → (natEnc lo).length ≤ W → (natEnc hi).length ≤ W →
      let cnt := Nat.sqrt (hi / max 1 c) - Nat.sqrt (lo / max 1 c) + 2
      (tmScaledSquaresShiftedTight M).timeOf (c, (lo, hi)) ≤ C * (cnt * (mulTimeBound M (8 * W) + W) + W ^ 2) ∧
      (tmScaledSquaresShiftedTight M).spaceOf (c, (lo, hi)) ≤ C * (cnt * W + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (listBitEnc natEnc (scaledSquaresShiftedTight c lo hi)).length ≤ 4 * (cnt * W) := by
  obtain ⟨Cst, hCst⟩ := tmCapScaledSqStep_bounds M
  obtain ⟨Cmx, hCmx⟩ := isLinM_tmMaxNat
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  obtain ⟨Cfl, hCfl⟩ := hasTSO_tmListFlatten natEnc
  set C0 := Cst + Cmx + Cdiv + Crng + Cfl + 1
  refine ⟨10 ^ 15 * C0, fun c lo hi W hc1 hW hc hlo hhi => ?_⟩
  set q : ℕ × (ℕ × ℕ) := (c, (lo, hi))
  set bSt := max 1 (Nat.sqrt (lo / max 1 c))
  set bEnd := Nat.sqrt (hi / max 1 c) + 1
  set count := bEnd - bSt + 1
  set cnt := Nat.sqrt (hi / max 1 c) - Nat.sqrt (lo / max 1 c) + 2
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
  have hc1L : (natEnc (max 1 c)).length ≤ W := by rw [max_eq_right hc1]; exact hc
  have hloDivL : (natEnc (lo / max 1 c)).length ≤ W := le_trans (natEnc_length_div_le lo _) hlo
  have hhiDivL : (natEnc (hi / max 1 c)).length ≤ W := le_trans (natEnc_length_div_le hi _) hhi
  have hsqLoL : (natEnc (Nat.sqrt (lo / max 1 c))).length ≤ W := le_trans (natEnc_len_sqrt_le _) hloDivL
  have hsqHiL : (natEnc (Nat.sqrt (hi / max 1 c))).length ≤ W := le_trans (natEnc_len_sqrt_le _) hhiDivL
  have hbStL : (natEnc bSt).length ≤ W := by
    dsimp only [bSt]; by_cases h : 1 ≤ Nat.sqrt (lo / max 1 c)
    · rw [max_eq_right h]; exact hsqLoL
    · rw [max_eq_left (by omega), natEnc_length_one]; omega
  have hbEndL : (natEnc bEnd).length ≤ 2 * W := by
    dsimp only [bEnd]; have := natEnc_length_add_le (Nat.sqrt (hi / max 1 c)) 1; rw [natEnc_length_one] at this; omega
  have hsubL : (natEnc (bEnd - bSt)).length ≤ 2 * W := le_trans (natEnc_length_sub_le _ _) hbEndL
  have hcntL : (natEnc count).length ≤ 3 * W := by
    dsimp only [count]; have := natEnc_length_add_le (bEnd - bSt) 1; rw [natEnc_length_one] at this; omega
  have hLH_L : (nat2Enc (lo, hi)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (nat3Enc q).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc q; dsimp only [nat3Enc, q] at h1 ⊢; omega
  have hOutL : (listBitEnc natEnc (scaledSquaresShiftedTight c lo hi)).length ≤ 4 * (cnt * W) := by
    have hmem : ∀ x ∈ scaledSquaresShiftedTight c lo hi, (natEnc x).length ≤ W := fun x hx => by
      rw [scaledSquaresShiftedTight_eq hc1] at hx
      rcases (scaledSquaresShifted_mem_iff hc1 lo hi x).mp hx with ⟨_, _, _, hlt, rfl⟩
      exact le_trans (natEnc_length_mono (by omega)) hhi
    have h1 := listBitEnc_natEnc_length_le hW hmem
    have h2 : (scaledSquaresShiftedTight c lo hi).length * W ≤ cnt * W :=
      Nat.mul_le_mul_right W (scaledSquaresShiftedTight_length_le c lo hi)
    linarith only [h1, h2]
  set ctx : cap4R := (c, (lo, (hi, bSt)))
  have hctxL : (cap4REnc ctx).length ≤ 13 * W := by
    have h1 := pairBitEnc_length natEnc nat3Enc ctx
    have h2 := pairBitEnc_length natEnc nat2Enc (lo, (hi, bSt))
    have h3 := pairBitEnc_length natEnc natEnc (hi, bSt)
    dsimp only [cap4REnc, nat3Enc, nat2Enc, ctx] at h1 h2 h3 ⊢; omega
  have hStep : ∀ d ∈ List.range count,
      (natEnc d).length ≤ 2 * W ∧
      (tmCapScaledSqStep M).timeOf (ctx, d) ≤ Cst * (Tm + W) ∧
      (tmCapScaledSqStep M).spaceOf (ctx, d) ≤ Cst * (Sm + W) ∧
      (listBitEnc natEnc (capScaledSqStepFn ctx d)).length ≤ 14 * W := by
    intro d hd
    have hd_lt : d < count := List.mem_range.mp hd
    have hd_le : bSt + d ≤ bEnd ∨ bEnd < bSt := by dsimp only [count, bEnd, bSt] at hd_lt ⊢; omega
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
    have h3 := Nat.mul_le_mul (by omega : count + 1 ≤ 2 * cnt) (by omega : (natEnc count).length + 1 ≤ 4 * W)
    have h4 : (2 * cnt) * (4 * W) = 8 * (cnt * W) := by ring
    omega
  have hRng_t : tmRange.timeOf count ≤ 8 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (show (count + 1) * ((natEnc count).length + 1) ≤ 8 * BT by linarith only [hRngSz, hcntW_BT])
    have h2 : C0 * (8 * BT) = 8 * (C0 * BT) := by ring
    exact le_trans hRng.1 (h2 ▸ h1)
  have hRng_s : tmRange.spaceOf count ≤ 8 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (show (count + 1) * ((natEnc count).length + 1) ≤ 8 * BS by linarith only [hRngSz, hcntW_BS])
    have h2 : C0 * (8 * BS) = 8 * (C0 * BS) := by ring
    exact le_trans hRng.2.1 (h2 ▸ h1)
  have hRngL : (listBitEnc natEnc (List.range count)).length ≤ 8 * (cnt * W) := by
    have h1 := listBitEnc_natEnc_length_le (by omega : 1 ≤ 2 * W) (fun d hd => (hStep d hd).1)
    rw [List.length_range] at h1
    have h2 := Nat.mul_le_mul_right (2 * W) hcnt_le
    have h3 : 4 * (cnt * (2 * W)) = 8 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM := tmListScanMap_const_bounds (tmCapScaledSqStep M) ctx (List.range count)
    (13 * W) (2 * W) (Cst * (Tm + W)) (Cst * (Sm + W)) (14 * W) hctxL hStep
  dsimp only at hSM
  set rows := listScanMap (fun p : cap4R × ℕ => (p.1, capScaledSqStepFn p.1 p.2)) ctx (List.range count)
  have hRowsL : (listBitEnc (listBitEnc natEnc) rows).length ≤ 30 * (cnt * W) := by
    have h1 := hSM.2.2.2; rw [List.length_range] at h1
    have h2 := Nat.mul_le_mul hcnt_le (by omega : 2 * (14 * W) + 2 ≤ 30 * W)
    have h3 : cnt * (30 * W) = 30 * (cnt * W) := by ring
    linarith only [h1, h2, h3]
  have hSM_t : (tmListScanMap cap4REnc natEnc (listBitEnc natEnc) _ (tmCapScaledSqStep M)).timeOf (ctx, List.range count) ≤
      1200 * (C0 * BT) := by
    have h1 := hSM.1; rw [List.length_range] at h1
    have h2 : count * (2 * (Cst * (Tm + W)) + 24 * (13 * W) + 10 * (2 * W) + 8 * (14 * W) + 60) ≤
        600 * (C0 * (cnt * (Tm + W))) := by
      have ha : 2 * (Cst * (Tm + W)) + 24 * (13 * W) + 10 * (2 * W) + 8 * (14 * W) + 60 ≤ 600 * (C0 * (Tm + W)) := by
        have h_cst : Cst * (Tm + W) ≤ C0 * (Tm + W) := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
        have h_w : W ≤ C0 * (Tm + W) := le_trans (Nat.le_add_left W Tm) (Nat.le_mul_of_pos_left _ hC1)
        linarith only [h_cst, h_w, hW]
      have hb := Nat.mul_le_mul hcnt_le ha
      have hc' : cnt * (600 * (C0 * (Tm + W))) = 600 * (C0 * (cnt * (Tm + W))) := by ring
      omega
    have h3 : C0 * (cnt * (Tm + W)) ≤ C0 * BT := Nat.mul_le_mul_left C0 (by dsimp only [BT]; omega)
    linarith only [h1, h2, h3, hRngL, hRowsL, hW_BT, hcntW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap cap4REnc natEnc (listBitEnc natEnc) _ (tmCapScaledSqStep M)).spaceOf (ctx, List.range count) ≤
      800 * (C0 * BS) := by
    have h1 := hSM.2.1
    have h2 : Cst * (Sm + W) ≤ 2 * (C0 * BS) := by
      have ha := Nat.mul_le_mul (show Cst ≤ C0 by dsimp only [C0]; omega) (by linarith only [hSm_BS, hW_BS] : Sm + W ≤ 2 * BS)
      have hb : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
      omega
    linarith only [h1, h2, hRngL, hRowsL, hW_BS, hcntW_BS, hBS_C, h1_BS]
  have hFl := hCfl rows trivial; dsimp only at hFl
  have hFl_t : (tmListFlatten natEnc).timeOf rows ≤ 31 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega) (by linarith only [hRowsL, hcntW_BT, h1_BT] : (listBitEnc (listBitEnc natEnc) rows).length + 1 ≤ 31 * BT)
    have h2 : C0 * (31 * BT) = 31 * (C0 * BT) := by ring
    exact le_trans hFl.1 (h2 ▸ h1)
  have hFl_s : (tmListFlatten natEnc).spaceOf rows ≤ 31 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cfl ≤ C0 by dsimp only [C0]; omega) (by linarith only [hRowsL, hcntW_BS, h1_BS] : (listBitEnc (listBitEnc natEnc) rows).length + 1 ≤ 31 * BS)
    have h2 : C0 * (31 * BS) = 31 * (C0 * BS) := by ring
    exact le_trans hFl.2.1 (h2 ▸ h1)
  have hmx1 := hCmx (1, c) trivial; dsimp only at hmx1
  have hmx1_t : tmMaxNat.timeOf (1, c) ≤ 6 * (C0 * W) := by
    have h1 := Nat.mul_le_mul (show Cmx ≤ C0 by dsimp only [C0]; omega) (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega : (nat2Enc (1, c)).length + 1 ≤ 6 * W)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx1.1 (h2 ▸ h1)
  have hmx1_s : tmMaxNat.spaceOf (1, c) ≤ 6 * (C0 * W) := by
    have h1 := Nat.mul_le_mul (show Cmx ≤ C0 by dsimp only [C0]; omega) (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega : (nat2Enc (1, c)).length + 1 ≤ 6 * W)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx1.2.1 (h2 ▸ h1)
  have hdiv1 := hCdiv (lo, max 1 c) trivial; dsimp only at hdiv1
  have hdiv1_t : tmNatDiv.timeOf (lo, max 1 c) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc lo).length + (natEnc (max 1 c)).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc lo).length + (natEnc (max 1 c)).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv1.1 (h4 ▸ h3)
  have hdiv1_s : tmNatDiv.spaceOf (lo, max 1 c) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [hlo, hc1L, hW_BS, hW] : (natEnc lo).length + (natEnc (max 1 c)).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv1.2.1 (h2 ▸ h1)
  have hdiv2 := hCdiv (hi, max 1 c) trivial; dsimp only at hdiv2
  have hdiv2_t : tmNatDiv.timeOf (hi, max 1 c) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc hi).length + (natEnc (max 1 c)).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc hi).length + (natEnc (max 1 c)).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv2.1 (h4 ▸ h3)
  have hdiv2_s : tmNatDiv.spaceOf (hi, max 1 c) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [hhi, hc1L, hW_BS, hW] : (natEnc hi).length + (natEnc (max 1 c)).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv2.2.1 (h2 ▸ h1)
  have hsq1_t : tmNatISqrt.timeOf (lo / max 1 c) ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le (lo / max 1 c)
    have h1 : ((natEnc (lo / max 1 c)).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq1_s : tmNatISqrt.spaceOf (lo / max 1 c) ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le (lo / max 1 c); omega
  have hsq2_t : tmNatISqrt.timeOf (hi / max 1 c) ≤ 10 ^ 9 * W ^ 2 := by
    have h := tmNatISqrt_timeOf_le (hi / max 1 c)
    have h1 : ((natEnc (hi / max 1 c)).length + 1) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * W) ^ 2 = 4 * W ^ 2 := by ring
    nlinarith only [h, h1, h2, hW_sq, hW]
  have hsq2_s : tmNatISqrt.spaceOf (hi / max 1 c) ≤ 40000 * W := by have := tmNatISqrt_spaceOf_le (hi / max 1 c); omega
  have hmx2 := hCmx (1, Nat.sqrt (lo / max 1 c)) trivial; dsimp only at hmx2
  have hmx2_t : tmMaxNat.timeOf (1, Nat.sqrt (lo / max 1 c)) ≤ 6 * (C0 * W) := by
    have h1 := Nat.mul_le_mul (show Cmx ≤ C0 by dsimp only [C0]; omega) (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega : (nat2Enc (1, Nat.sqrt (lo / max 1 c))).length + 1 ≤ 6 * W)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx2.1 (h2 ▸ h1)
  have hmx2_s : tmMaxNat.spaceOf (1, Nat.sqrt (lo / max 1 c)) ≤ 6 * (C0 * W) := by
    have h1 := Nat.mul_le_mul (show Cmx ≤ C0 by dsimp only [C0]; omega) (by rw [pairBitEnc_length, natEnc_length_one]; dsimp only; omega : (nat2Enc (1, Nat.sqrt (lo / max 1 c))).length + 1 ≤ 6 * W)
    have h2 : C0 * (6 * W) = 6 * (C0 * W) := by ring
    exact le_trans hmx2.2.1 (h2 ▸ h1)
  have hadd1_t : tmNatAdd.timeOf (Nat.sqrt (hi / max 1 c), 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (Nat.sqrt (hi / max 1 c), 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd1_s : tmNatAdd.spaceOf (Nat.sqrt (hi / max 1 c), 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (Nat.sqrt (hi / max 1 c), 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hsub_t : tmNatSub.timeOf (bEnd, bSt) ≤ 120 * W := by have h := tmNatSub_timeOf_le (bEnd, bSt); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (bEnd, bSt) ≤ 120 * W := by have h := tmNatSub_spaceOf_le (bEnd, bSt); dsimp only at h; omega
  have hadd2_t : tmNatAdd.timeOf (bEnd - bSt, 1) ≤ 120 * W := by have h := tmNatAdd_timeOf_le (bEnd - bSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd2_s : tmNatAdd.spaceOf (bEnd - bSt, 1) ≤ 120 * W := by have h := tmNatAdd_spaceOf_le (bEnd - bSt, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hW_CT : C0 * W ≤ C0 * BT := Nat.mul_le_mul_left C0 hW_BT
  have hW_CS : C0 * W ≤ C0 * BS := Nat.mul_le_mul_left C0 hW_BS
  have ⟨hC_t, hC_s⟩ := tm_fst_ts natEnc nat2Enc q hc hLH_L
  have ⟨hLH_t, hLH_s⟩ := tm_snd_ts natEnc nat2Enc q hc hLH_L
  have ⟨hLf_t, hLf_s⟩ := tm_fst_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hHf_t, hHf_s⟩ := tm_snd_ts natEnc natEnc (lo, hi) hlo hhi
  have ⟨hLo_t, hLo_s⟩ := tm_comp_ts sst_mLH (TM2Spec.fst _ _) q hLH_t hLH_s hLf_t hLf_s hInL hLH_L hlo
  have ⟨hHi_t, hHi_s⟩ := tm_comp_ts sst_mLH (TM2Spec.snd _ _) q hLH_t hLH_s hHf_t hHf_s hInL hLH_L hhi
  have ⟨h1_t, h1_s⟩ := tm_const_ts nat3Enc natEnc 1 q hInL h1L
  have ⟨hC1p_t, hC1p_s, hC1p_o⟩ := tm_pair_ts sst_m1 sst_mC q h1_t h1_s hC_t hC_s hInL h1L hc
  have ⟨hC1_t0, hC1_s0⟩ := tm_comp_ts _ tmMaxNat q hC1p_t hC1p_s hmx1_t hmx1_s hInL hC1p_o hc1L
  have hC1_t : sst_mC1.timeOf q ≤ 10 ^ 4 * (C0 * BT) := by dsimp only [sst_mC1]; linarith only [hC1_t0, hW_CT, hW_BT, hBT_C, h1_BT]
  have hC1_s : sst_mC1.spaceOf q ≤ 10 ^ 4 * (C0 * BS) := by dsimp only [sst_mC1]; linarith only [hC1_s0, hW_CS, hW_BS, hBS_C, h1_BS]
  have ⟨hD1p_t, hD1p_s, hD1p_o⟩ := tm_pair_ts sst_mLo sst_mC1 q hLo_t hLo_s hC1_t hC1_s hInL hlo hc1L
  have ⟨hD1_t0, hD1_s0⟩ := tm_comp_ts _ tmNatDiv q hD1p_t hD1p_s hdiv1_t hdiv1_s hInL hD1p_o hloDivL
  have hD1_t : (TM2Spec.comp (TM2Spec.pair sst_mLo sst_mC1) tmNatDiv).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by linarith only [hD1_t0, hW_BT, hBT_C, h1_BT]
  have hD1_s : (TM2Spec.comp (TM2Spec.pair sst_mLo sst_mC1) tmNatDiv).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by linarith only [hD1_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hS1_t0, hS1_s0⟩ := tm_comp_ts _ tmNatISqrt q hD1_t hD1_s hsq1_t hsq1_s hInL hloDivL hsqLoL
  have hS1_t : (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair sst_mLo sst_mC1) tmNatDiv) tmNatISqrt).timeOf q ≤ 10 ^ 10 * (C0 * BT) := by
    linarith only [hS1_t0, hW2_BT, hW_BT, hBT_C, h1_BT]
  have hS1_s : (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair sst_mLo sst_mC1) tmNatDiv) tmNatISqrt).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by
    linarith only [hS1_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hBSp_t, hBSp_s, hBSp_o⟩ := tm_pair_ts sst_m1 _ q h1_t h1_s hS1_t hS1_s hInL h1L hsqLoL
  have ⟨hBSt_t0, hBSt_s0⟩ := tm_comp_ts _ tmMaxNat q hBSp_t hBSp_s hmx2_t hmx2_s hInL hBSp_o hbStL
  have hBSt_t : sst_mBSt.timeOf q ≤ 10 ^ 11 * (C0 * BT) := by dsimp only [sst_mBSt]; linarith only [hBSt_t0, hW_CT, hW_BT, hBT_C, h1_BT]
  have hBSt_s : sst_mBSt.spaceOf q ≤ 10 ^ 7 * (C0 * BS) := by dsimp only [sst_mBSt]; linarith only [hBSt_s0, hW_CS, hW_BS, hBS_C, h1_BS]
  have ⟨hD2p_t, hD2p_s, hD2p_o⟩ := tm_pair_ts sst_mHi sst_mC1 q hHi_t hHi_s hC1_t hC1_s hInL hhi hc1L
  have ⟨hD2_t0, hD2_s0⟩ := tm_comp_ts _ tmNatDiv q hD2p_t hD2p_s hdiv2_t hdiv2_s hInL hD2p_o hhiDivL
  have hD2_t : (TM2Spec.comp (TM2Spec.pair sst_mHi sst_mC1) tmNatDiv).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by linarith only [hD2_t0, hW_BT, hBT_C, h1_BT]
  have hD2_s : (TM2Spec.comp (TM2Spec.pair sst_mHi sst_mC1) tmNatDiv).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by linarith only [hD2_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hS2_t0, hS2_s0⟩ := tm_comp_ts _ tmNatISqrt q hD2_t hD2_s hsq2_t hsq2_s hInL hhiDivL hsqHiL
  have hS2_t : (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair sst_mHi sst_mC1) tmNatDiv) tmNatISqrt).timeOf q ≤ 10 ^ 10 * (C0 * BT) := by
    linarith only [hS2_t0, hW2_BT, hW_BT, hBT_C, h1_BT]
  have hS2_s : (TM2Spec.comp (TM2Spec.comp (TM2Spec.pair sst_mHi sst_mC1) tmNatDiv) tmNatISqrt).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by
    linarith only [hS2_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hBEp_t, hBEp_s, hBEp_o⟩ := tm_pair_ts _ sst_m1 q hS2_t hS2_s h1_t h1_s hInL hsqHiL h1L
  have ⟨hBEnd_t0, hBEnd_s0⟩ := tm_comp_ts _ tmNatAdd q hBEp_t hBEp_s hadd1_t hadd1_s hInL hBEp_o hbEndL
  have hBEnd_t : sst_mBEnd.timeOf q ≤ 10 ^ 11 * (C0 * BT) := by dsimp only [sst_mBEnd]; linarith only [hBEnd_t0, hW_BT, hBT_C, h1_BT]
  have hBEnd_s : sst_mBEnd.spaceOf q ≤ 10 ^ 7 * (C0 * BS) := by dsimp only [sst_mBEnd]; linarith only [hBEnd_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hSubp_t, hSubp_s, hSubp_o⟩ := tm_pair_ts sst_mBEnd sst_mBSt q hBEnd_t hBEnd_s hBSt_t hBSt_s hInL hbEndL hbStL
  have ⟨hSub_t0, hSub_s0⟩ := tm_comp_ts _ tmNatSub q hSubp_t hSubp_s hsub_t hsub_s hInL hSubp_o hsubL
  have hSub_t : (TM2Spec.comp (TM2Spec.pair sst_mBEnd sst_mBSt) tmNatSub).timeOf q ≤ 10 ^ 12 * (C0 * BT) := by linarith only [hSub_t0, hW_BT, hBT_C, h1_BT]
  have hSub_s : (TM2Spec.comp (TM2Spec.pair sst_mBEnd sst_mBSt) tmNatSub).spaceOf q ≤ 10 ^ 8 * (C0 * BS) := by linarith only [hSub_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hCntp_t, hCntp_s, hCntp_o⟩ := tm_pair_ts _ sst_m1 q hSub_t hSub_s h1_t h1_s hInL hsubL h1L
  have ⟨hCnt_t0, hCnt_s0⟩ := tm_comp_ts _ tmNatAdd q hCntp_t hCntp_s hadd2_t hadd2_s hInL hCntp_o hcntL
  have hCnt_t : sst_mCnt.timeOf q ≤ 5 * 10 ^ 12 * (C0 * BT) := by dsimp only [sst_mCnt]; linarith only [hCnt_t0, hW_BT, hBT_C, h1_BT]
  have hCnt_s : sst_mCnt.spaceOf q ≤ 5 * 10 ^ 8 * (C0 * BS) := by dsimp only [sst_mCnt]; linarith only [hCnt_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hRg_t0, hRg_s0⟩ := tm_comp_ts sst_mCnt tmRange q hCnt_t hCnt_s hRng_t hRng_s hInL hcntL hRngL
  have hRg_t : sst_mRng.timeOf q ≤ 2 * 10 ^ 13 * (C0 * BT) := by dsimp only [sst_mRng]; linarith only [hRg_t0, hcntW_BT, hW_BT, hBT_C, h1_BT]
  have hRg_s : sst_mRng.spaceOf q ≤ 2 * 10 ^ 9 * (C0 * BS) := by dsimp only [sst_mRng]; linarith only [hRg_s0, hcntW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hP1_t, hP1_s, hP1_o⟩ := tm_pair_ts sst_mHi sst_mBSt q hHi_t hHi_s hBSt_t hBSt_s hInL hhi hbStL
  have ⟨hP2_t, hP2_s, hP2_o⟩ := tm_pair_ts sst_mLo _ q hLo_t hLo_s hP1_t hP1_s hInL hlo hP1_o
  have ⟨hCx_t0, hCx_s0, _⟩ := tm_pair_ts sst_mC _ q hC_t hC_s hP2_t hP2_s hInL hc hP2_o
  have hCx_t : sst_mCtx.timeOf q ≤ 10 ^ 12 * (C0 * BT) := by dsimp only [sst_mCtx]; linarith only [hCx_t0, hW_BT, hBT_C, h1_BT]
  have hCx_s : sst_mCtx.spaceOf q ≤ 10 ^ 8 * (C0 * BS) := by dsimp only [sst_mCtx]; linarith only [hCx_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hScp_t, hScp_s, hScp_o⟩ := tm_pair_ts sst_mCtx sst_mRng q hCx_t hCx_s hRg_t hRg_s hInL hctxL hRngL
  have ⟨hSc_t0, hSc_s0⟩ := tm_comp_ts _ (tmListScanMap _ _ _ _ (tmCapScaledSqStep M)) q hScp_t hScp_s hSM_t hSM_s hInL hScp_o hRowsL
  have hSc_t : (sst_mScan M).timeOf q ≤ 10 ^ 14 * (C0 * BT) := by dsimp only [sst_mScan]; linarith only [hSc_t0, hcntW_BT, hW_BT, hBT_C, h1_BT]
  have hSc_s : (sst_mScan M).spaceOf q ≤ 10 ^ 10 * (C0 * BS) := by dsimp only [sst_mScan]; linarith only [hSc_s0, hcntW_BS, hW_BS, hBS_C, h1_BS]
  have hOutL' : (listBitEnc natEnc rows.flatten).length ≤ 4 * (cnt * W) := by
    rw [← scaledSquaresShiftedTight_eq_flatten]; exact hOutL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts (sst_mScan M) (tmListFlatten natEnc) q hSc_t hSc_s hFl_t hFl_s hInL hRowsL hOutL'
  have hEqT : (tmScaledSquaresShiftedTight M).timeOf q = (TM2Spec.comp (sst_mScan M) (tmListFlatten natEnc)).timeOf q := by
    unfold tmScaledSquaresShiftedTight; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmScaledSquaresShiftedTight M).spaceOf q = (TM2Spec.comp (sst_mScan M) (tmListFlatten natEnc)).spaceOf q := by
    unfold tmScaledSquaresShiftedTight; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 15 * C0 * BT = 10 ^ 15 * (C0 * BT) := by ring
  have hmS : 10 ^ 15 * C0 * BS = 10 ^ 15 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (tmScaledSquaresShiftedTight M).timeOf q ≤ 10 ^ 15 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hcntW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmScaledSquaresShiftedTight M).spaceOf q ≤ 10 ^ 15 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hcntW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmScaledSquaresShiftedTight

/-! ## Section 3: Pair-List Generators `tmGenH12InteriorPairs`, `tmGenH12BoundaryPair`, `tmGenH3OffDiagPairs` -/

private lemma capListScanMap_sum_bounds {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool)
    (g : α → β → γ)
    (Mstep : TM2Spec (pairBitEnc ea eb) (pairBitEnc ea ec) (fun p => (p.1, g p.1 p.2)))
    (ctx : α) (xs : List β) (Sctx Sxs Sout Sstep : ℕ)
    (hctx : (ea ctx).length ≤ Sctx)
    (hxs : (listBitEnc eb xs).length ≤ Sxs)
    (hout : (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx xs)).length ≤ Sout)
    (hstep_s : ∀ x ∈ xs, Mstep.spaceOf (ctx, x) ≤ Sstep) :
    (tmListScanMap ea eb ec (fun p => (p.1, g p.1 p.2)) Mstep).timeOf (ctx, xs) ≤
      2 * (xs.map fun x => Mstep.timeOf (ctx, x)).sum +
        24 * (xs.length * Sctx) + 10 * Sctx + 8 * Sxs + 8 * Sout + 60 * xs.length + 50 ∧
    (tmListScanMap ea eb ec (fun p => (p.1, g p.1 p.2)) Mstep).spaceOf (ctx, xs) ≤
      Sstep + 14 * Sctx + 5 * Sxs + 4 * Sout + 40 := by
  have haux : ∀ (ls : List β), (∀ x ∈ ls, x ∈ xs) →
      listScanTime (fun p => (p.1, g p.1 p.2))
        (fun p => 2 * Mstep.timeOf p + 6 * (ea p.1).length + 8 * (eb p.2).length +
          18 * (ea p.1).length + 6 * (ec (g p.1 p.2)).length + 52) ctx ls ≤
        2 * (ls.map fun x => Mstep.timeOf (ctx, x)).sum + 24 * (ls.length * Sctx) +
          4 * (listBitEnc eb ls).length + 3 * (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx ls)).length +
          52 * ls.length ∧
      listScanSpace (fun p => (p.1, g p.1 p.2))
        (fun p => Mstep.spaceOf p + 4 * (ea p.1).length + 2 * (eb p.2).length +
          4 * (ea p.1).length + 2 * (ec (g p.1 p.2)).length + 12) ctx ls ≤
        Sstep + 8 * Sctx + (listBitEnc eb ls).length +
          (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx ls)).length + 12 := by
    intro ls; induction ls with
    | nil => intro _; simp [listScanTime, listScanSpace, listScanMap, listBitEnc]
    | cons x rest ih =>
      intro hls
      have hr := ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
      have hsp := hstep_s x (hls x List.mem_cons_self)
      have hx_len : (listBitEnc eb (x :: rest)).length = 2 * (eb x).length + 2 + (listBitEnc eb rest).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      have ho_len : (listBitEnc ec (g ctx x :: listScanMap (fun p => (p.1, g p.1 p.2)) ctx rest)).length =
          2 * (ec (g ctx x)).length + 2 + (listBitEnc ec (listScanMap (fun p => (p.1, g p.1 p.2)) ctx rest)).length := by
        simp only [listBitEnc_length, List.map_cons, List.sum_cons]
      simp only [listScanTime, listScanSpace, listScanMap, List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨?_, max_le ?_ ?_⟩
      · have hmul : (rest.length + 1) * Sctx = rest.length * Sctx + Sctx := by ring
        rw [hx_len, ho_len, hmul]; linarith only [hctx, hr.1]
      · rw [hx_len, ho_len]; linarith only [hctx, hsp]
      · rw [hx_len, ho_len]; linarith only [hr.2]
  have hS := haux xs (fun _ h => h)
  have ht := tmListScanMap_timeOf_le ea eb ec _ Mstep (ctx, xs)
  have hs := tmListScanMap_spaceOf_le ea eb ec _ Mstep (ctx, xs)
  dsimp only at ht hs
  have hpin : (pairBitEnc ea (listBitEnc eb) (ctx, xs)).length = 2 * (ea ctx).length + 2 + (listBitEnc eb xs).length :=
    pairBitEnc_length _ _ _
  exact ⟨by linarith only [ht, hS.1, hpin, hctx, hxs, hout],
         by linarith only [hs, hS.2, hpin, hctx, hxs, hout]⟩

private abbrev natListPairEnc := pairBitEnc (listBitEnc natEnc) (listBitEnc natEnc)

/-- Step function for `h12InteriorPairs`: given `ctx = (c, (X, L))` and `i`, builds
`(oddSquaresShifted (i * L) ((i + 1) * L), scaledSquaresShiftedTight c (X - (i + 1) * L) (X + L - i * L))`. -/
def h12IntStepFn (ctx : ℕ × (ℕ × ℕ)) (i : ℕ) : List ℕ × List ℕ :=
  let c := ctx.1; let X := ctx.2.1; let L := ctx.2.2
  (oddSquaresShifted (i * L) ((i + 1) * L),
   scaledSquaresShiftedTight c (X - (i + 1) * L) (X + L - i * L))

noncomputable def h12iS_mCtx := TM2Spec.fst nat3Enc natEnc
noncomputable def h12iS_mI := TM2Spec.snd nat3Enc natEnc
noncomputable def h12iS_mC := TM2Spec.comp h12iS_mCtx (TM2Spec.fst natEnc nat2Enc)
noncomputable def h12iS_mXL := TM2Spec.comp h12iS_mCtx (TM2Spec.snd natEnc nat2Enc)
noncomputable def h12iS_mX := TM2Spec.comp h12iS_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def h12iS_mL := TM2Spec.comp h12iS_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def h12iS_m1 := TM2Spec.const (pairBitEnc nat3Enc natEnc) natEnc 1
noncomputable def h12iS_mIp1 := TM2Spec.comp (TM2Spec.pair h12iS_mI h12iS_m1) tmNatAdd
noncomputable def h12iS_mLoA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12iS_mI h12iS_mL) (tmNatMul M)
noncomputable def h12iS_mHiA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12iS_mIp1 h12iS_mL) (tmNatMul M)
noncomputable def h12iS_mXLp := TM2Spec.comp (TM2Spec.pair h12iS_mX h12iS_mL) tmNatAdd
noncomputable def h12iS_mLoB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12iS_mX (h12iS_mHiA M)) tmNatSub
noncomputable def h12iS_mHiB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12iS_mXLp (h12iS_mLoA M)) tmNatSub
noncomputable def h12iS_mA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h12iS_mLoA M) (h12iS_mHiA M)) (tmOddSquaresShifted M)
noncomputable def h12iS_mB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12iS_mC (TM2Spec.pair (h12iS_mLoB M) (h12iS_mHiB M))) (tmScaledSquaresShiftedTight M)

noncomputable def tmH12IntStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat3Enc natEnc) (pairBitEnc nat3Enc natListPairEnc)
      (fun q => (q.1, h12IntStepFn q.1 q.2)) :=
  tmSpecCongr (TM2Spec.pair h12iS_mCtx (TM2Spec.pair (h12iS_mA M) (h12iS_mB M))) (fun _ => rfl)

noncomputable def h12i_mXL := TM2Spec.snd natEnc nat2Enc
noncomputable def h12i_mX := TM2Spec.comp h12i_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def h12i_mL := TM2Spec.comp h12i_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def h12i_mK := TM2Spec.comp (TM2Spec.pair h12i_mX h12i_mL) tmNatDiv
noncomputable def h12i_mRng := TM2Spec.comp h12i_mK tmRange

/-- `TM2Spec` generating `h12InteriorPairs c X L` in telescoping time & space! -/
noncomputable def tmGenH12InteriorPairs
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc pairListEnc (fun q : ℕ × (ℕ × ℕ) => h12InteriorPairs q.1 q.2.1 q.2.2) :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat3Enc) h12i_mRng)
      (tmListScanMap nat3Enc natEnc natListPairEnc _ (tmH12IntStep M)))
    (fun q => by
      dsimp only [h12InteriorPairs, h12i_mRng, h12i_mK, h12i_mL, h12i_mX, h12i_mXL]
      rw [listScanMap_constState_eq (g := h12IntStepFn)]
      rfl)

private lemma tmH12IntStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c X L i W : ℕ), 1 ≤ c → 1 ≤ L → 1 ≤ W → i < X / L →
      (natEnc c).length ≤ W → (natEnc (X + L)).length ≤ W →
      let cnt := (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)
      (tmH12IntStep M).timeOf ((c, (X, L)), i) ≤ C * (cnt * (mulTimeBound M (8 * W) + W) + W ^ 2) ∧
      (tmH12IntStep M).spaceOf ((c, (X, L)), i) ≤ C * (cnt * W + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (natListPairEnc (h12IntStepFn (c, (X, L)) i)).length ≤ 14 * (cnt * W) := by
  obtain ⟨Co, hCo⟩ := tmOddSquaresShifted_bounds M
  obtain ⟨Cs, hCs⟩ := tmScaledSquaresShiftedTight_bounds M
  set C0 := Co + Cs + 1
  refine ⟨10 ^ 8 * C0, fun c X L i W hc hL hW hi hcl hXLL => ?_⟩
  set ctx : ℕ × (ℕ × ℕ) := (c, (X, L)); set q := (ctx, i)
  set cntA := Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2
  set cntB := Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2
  set cnt := cntA + cntB
  have hcnt1 : 4 ≤ cnt := by dsimp only [cnt, cntA, cntB]; omega
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  set BT := cnt * (Tm + W) + W ^ 2; set BS := cnt * W + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hTm_BT : Tm ≤ BT := le_trans (Nat.le_add_right Tm W) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ cnt)) (by dsimp only [BT]; omega))
  have hcntW_BT : cnt * W ≤ BT := le_trans (Nat.mul_le_mul_left cnt (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega : 1 ≤ cnt)) (by dsimp only [BS]; omega)
  have hcntW_BS : cnt * W ≤ BS := by dsimp only [BS]; omega
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hkL : (X / L) * L ≤ X := Nat.div_mul_le_self X L
  have hi1L : (i + 1) * L ≤ X := le_trans (Nat.mul_le_mul_right L hi) hkL
  have hiL : i * L ≤ X := le_trans (Nat.mul_le_mul_right L (Nat.le_succ i)) hi1L
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLL
  have hi1_le : i + 1 ≤ X := le_trans (Nat.le_mul_of_pos_right (i + 1) hL) hi1L
  have hiL_enc : (natEnc i).length ≤ W := le_trans (natEnc_length_mono (by omega : i ≤ X)) hXL
  have hip1_enc : (natEnc (i + 1)).length ≤ W := le_trans (natEnc_length_mono hi1_le) hXL
  have hLoAL : (natEnc (i * L)).length ≤ W := le_trans (natEnc_length_mono hiL) hXL
  have hHiAL : (natEnc ((i + 1) * L)).length ≤ W := le_trans (natEnc_length_mono hi1L) hXL
  have hLoBL : (natEnc (X - (i + 1) * L)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hXL
  have hHiBL : (natEnc (X + L - i * L)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hXLL
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hctxL : (nat3Enc ctx).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc ctx; dsimp only [nat3Enc, ctx] at h1 ⊢; omega
  have hInL : (pairBitEnc nat3Enc natEnc q).length ≤ 22 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hA := hCo (i * L) ((i + 1) * L) W hW hLoAL hHiAL; dsimp only at hA
  have hB := hCs c (X - (i + 1) * L) (X + L - i * L) W hc hW hcl hLoBL hHiBL; dsimp only at hB
  have hA_t : (tmOddSquaresShifted M).timeOf (i * L, (i + 1) * L) ≤ C0 * BT := by
    have hTm4 : mulTimeBound M (4 * W) ≤ Tm := mulTimeBound_mono M (by omega)
    have h1 : cntA * (mulTimeBound M (4 * W) + W) + W ^ 2 ≤ BT := by
      have ha := Nat.mul_le_mul (by dsimp only [cnt]; omega : cntA ≤ cnt) (by omega : mulTimeBound M (4 * W) + W ≤ Tm + W)
      dsimp only [BT]; omega
    exact le_trans hA.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h1)
  have hA_s : (tmOddSquaresShifted M).spaceOf (i * L, (i + 1) * L) ≤ C0 * BS := by
    have hSm4 : mulTimeBound M (4 * W) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
    have h1 : cntA * W + mulTimeBound M (4 * W) * maxPushCount M.tm ≤ BS := by
      have ha := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega : cntA ≤ cnt)
      dsimp only [BS]; omega
    exact le_trans hA.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h1)
  have hB_t : (tmScaledSquaresShiftedTight M).timeOf (c, (X - (i + 1) * L, X + L - i * L)) ≤ C0 * BT := by
    have h1 : cntB * (Tm + W) + W ^ 2 ≤ BT := by
      have ha := Nat.mul_le_mul_right (Tm + W) (by dsimp only [cnt]; omega : cntB ≤ cnt)
      dsimp only [BT]; omega
    exact le_trans hB.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h1)
  have hB_s : (tmScaledSquaresShiftedTight M).spaceOf (c, (X - (i + 1) * L, X + L - i * L)) ≤ C0 * BS := by
    have h1 : cntB * W + Sm ≤ BS := by
      have ha := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega : cntB ≤ cnt)
      dsimp only [BS]; omega
    exact le_trans hB.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) h1)
  have hAL : (listBitEnc natEnc (oddSquaresShifted (i * L) ((i + 1) * L))).length ≤ 4 * (cnt * W) := by
    have h1 : cntA * W ≤ cnt * W := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega)
    dsimp only [cntA] at h1; linarith only [hA.2.2, h1]
  have hBL : (listBitEnc natEnc (scaledSquaresShiftedTight c (X - (i + 1) * L) (X + L - i * L))).length ≤ 4 * (cnt * W) := by
    have h1 : cntB * W ≤ cnt * W := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega)
    dsimp only [cntB] at h1; linarith only [hB.2.2, h1]
  have hOutL : (natListPairEnc (h12IntStepFn ctx i)).length ≤ 14 * (cnt * W) := by
    dsimp only [natListPairEnc, h12IntStepFn, ctx]; rw [pairBitEnc_length]; dsimp only
    have h2 : 2 ≤ cnt * W := by nlinarith only [hcnt1, hW]
    linarith only [hAL, hBL, h2]
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts nat3Enc natEnc q hctxL hiL_enc
  have ⟨hI_t, hI_s⟩ := tm_snd_ts nat3Enc natEnc q hctxL hiL_enc
  have ⟨hCf_t, hCf_s⟩ := tm_fst_ts natEnc nat2Enc ctx hcl hXLL2
  have ⟨hXLf_t, hXLf_s⟩ := tm_snd_ts natEnc nat2Enc ctx hcl hXLL2
  have ⟨hC_t, hC_s⟩ := tm_comp_ts h12iS_mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hCf_t hCf_s hInL hctxL hcl
  have ⟨hXL_t, hXL_s⟩ := tm_comp_ts h12iS_mCtx (TM2Spec.snd _ _) q hCtx_t hCtx_s hXLf_t hXLf_s hInL hctxL hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts h12iS_mXL (TM2Spec.fst _ _) q hXL_t hXL_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts h12iS_mXL (TM2Spec.snd _ _) q hXL_t hXL_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨h1_t, h1_s⟩ := tm_const_ts (pairBitEnc nat3Enc natEnc) natEnc 1 q hInL h1L
  have ⟨hIp1p_t, hIp1p_s, hIp1p_o⟩ := tm_pair_ts h12iS_mI h12iS_m1 q hI_t hI_s h1_t h1_s hInL hiL_enc h1L
  have hadd1_t : tmNatAdd.timeOf (i, 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (i, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd1_s : tmNatAdd.spaceOf (i, 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (i, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have ⟨hIp1_t, hIp1_s⟩ := tm_comp_ts _ tmNatAdd q hIp1p_t hIp1p_s hadd1_t hadd1_s hInL hIp1p_o hip1_enc
  have hm1 := tmNatMul_bounds_simple M i L W hW hiL_enc hLL
  have hm1_t : (tmNatMul M).timeOf (i, L) ≤ 200 * (Tm + W) := by
    have := mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W); dsimp only [Tm]; linarith only [hm1.1, this]
  have hm1_s : (tmNatMul M).spaceOf (i, L) ≤ 200 * (Sm + W) := by
    have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W))
    dsimp only [Sm, Tm]; linarith only [hm1.2, this]
  have hm2 := tmNatMul_bounds_simple M (i + 1) L W hW hip1_enc hLL
  have hm2_t : (tmNatMul M).timeOf (i + 1, L) ≤ 200 * (Tm + W) := by
    have := mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W); dsimp only [Tm]; linarith only [hm2.1, this]
  have hm2_s : (tmNatMul M).spaceOf (i + 1, L) ≤ 200 * (Sm + W) := by
    have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W))
    dsimp only [Sm, Tm]; linarith only [hm2.2, this]
  have ⟨hLoAp_t, hLoAp_s, hLoAp_o⟩ := tm_pair_ts h12iS_mI h12iS_mL q hI_t hI_s hL_t hL_s hInL hiL_enc hLL
  have ⟨hLoA_t0, hLoA_s0⟩ := tm_comp_ts _ (tmNatMul M) q hLoAp_t hLoAp_s hm1_t hm1_s hInL hLoAp_o hLoAL
  have hLoA_t : (h12iS_mLoA M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [h12iS_mLoA]; linarith only [hLoA_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hLoA_s : (h12iS_mLoA M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [h12iS_mLoA]; linarith only [hLoA_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hHiAp_t, hHiAp_s, hHiAp_o⟩ := tm_pair_ts h12iS_mIp1 h12iS_mL q hIp1_t hIp1_s hL_t hL_s hInL hip1_enc hLL
  have ⟨hHiA_t0, hHiA_s0⟩ := tm_comp_ts _ (tmNatMul M) q hHiAp_t hHiAp_s hm2_t hm2_s hInL hHiAp_o hHiAL
  have hHiA_t : (h12iS_mHiA M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [h12iS_mHiA]; linarith only [hHiA_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hHiA_s : (h12iS_mHiA M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [h12iS_mHiA]; linarith only [hHiA_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hXLpp_t, hXLpp_s, hXLpp_o⟩ := tm_pair_ts h12iS_mX h12iS_mL q hX_t hX_s hL_t hL_s hInL hXL hLL
  have haddXL_t : tmNatAdd.timeOf (X, L) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, L); dsimp only at h; omega
  have haddXL_s : tmNatAdd.spaceOf (X, L) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, L); dsimp only at h; omega
  have ⟨hXLp_t0, hXLp_s0⟩ := tm_comp_ts _ tmNatAdd q hXLpp_t hXLpp_s haddXL_t haddXL_s hInL hXLpp_o hXLL
  have hXLp_t : h12iS_mXLp.timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [h12iS_mXLp]; linarith only [hXLp_t0, hW_BT, hBT_C, h1_BT]
  have hXLp_s : h12iS_mXLp.spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [h12iS_mXLp]; linarith only [hXLp_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hLoBp_t, hLoBp_s, hLoBp_o⟩ := tm_pair_ts h12iS_mX (h12iS_mHiA M) q hX_t hX_s hHiA_t hHiA_s hInL hXL hHiAL
  have hsub1_t : tmNatSub.timeOf (X, (i + 1) * L) ≤ 80 * W := by have h := tmNatSub_timeOf_le (X, (i + 1) * L); dsimp only at h; omega
  have hsub1_s : tmNatSub.spaceOf (X, (i + 1) * L) ≤ 80 * W := by have h := tmNatSub_spaceOf_le (X, (i + 1) * L); dsimp only at h; omega
  have ⟨hLoB_t0, hLoB_s0⟩ := tm_comp_ts _ tmNatSub q hLoBp_t hLoBp_s hsub1_t hsub1_s hInL hLoBp_o hLoBL
  have hLoB_t : (h12iS_mLoB M).timeOf q ≤ 10 ^ 6 * (C0 * BT) := by dsimp only [h12iS_mLoB]; linarith only [hLoB_t0, hW_BT, hBT_C, h1_BT]
  have hLoB_s : (h12iS_mLoB M).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by dsimp only [h12iS_mLoB]; linarith only [hLoB_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hHiBp_t, hHiBp_s, hHiBp_o⟩ := tm_pair_ts h12iS_mXLp (h12iS_mLoA M) q hXLp_t hXLp_s hLoA_t hLoA_s hInL hXLL hLoAL
  have hsub2_t : tmNatSub.timeOf (X + L, i * L) ≤ 80 * W := by have h := tmNatSub_timeOf_le (X + L, i * L); dsimp only at h; omega
  have hsub2_s : tmNatSub.spaceOf (X + L, i * L) ≤ 80 * W := by have h := tmNatSub_spaceOf_le (X + L, i * L); dsimp only at h; omega
  have ⟨hHiB_t0, hHiB_s0⟩ := tm_comp_ts _ tmNatSub q hHiBp_t hHiBp_s hsub2_t hsub2_s hInL hHiBp_o hHiBL
  have hHiB_t : (h12iS_mHiB M).timeOf q ≤ 10 ^ 6 * (C0 * BT) := by dsimp only [h12iS_mHiB]; linarith only [hHiB_t0, hW_BT, hBT_C, h1_BT]
  have hHiB_s : (h12iS_mHiB M).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by dsimp only [h12iS_mHiB]; linarith only [hHiB_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hAp_t, hAp_s, hAp_o⟩ := tm_pair_ts (h12iS_mLoA M) (h12iS_mHiA M) q hLoA_t hLoA_s hHiA_t hHiA_s hInL hLoAL hHiAL
  have ⟨hAm_t0, hAm_s0⟩ := tm_comp_ts _ (tmOddSquaresShifted M) q hAp_t hAp_s hA_t hA_s hInL hAp_o hAL
  have hAm_t : (h12iS_mA M).timeOf q ≤ 2 * 10 ^ 6 * (C0 * BT) := by dsimp only [h12iS_mA]; linarith only [hAm_t0, hcntW_BT, hW_BT, hBT_C, h1_BT]
  have hAm_s : (h12iS_mA M).spaceOf q ≤ 2 * 10 ^ 6 * (C0 * BS) := by dsimp only [h12iS_mA]; linarith only [hAm_s0, hcntW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hBp1_t, hBp1_s, hBp1_o⟩ := tm_pair_ts (h12iS_mLoB M) (h12iS_mHiB M) q hLoB_t hLoB_s hHiB_t hHiB_s hInL hLoBL hHiBL
  have ⟨hBp2_t, hBp2_s, hBp2_o⟩ := tm_pair_ts h12iS_mC _ q hC_t hC_s hBp1_t hBp1_s hInL hcl hBp1_o
  have ⟨hBm_t0, hBm_s0⟩ := tm_comp_ts _ (tmScaledSquaresShiftedTight M) q hBp2_t hBp2_s hB_t hB_s hInL hBp2_o hBL
  have hBm_t : (h12iS_mB M).timeOf q ≤ 2 * 10 ^ 7 * (C0 * BT) := by dsimp only [h12iS_mB]; linarith only [hBm_t0, hcntW_BT, hW_BT, hBT_C, h1_BT]
  have hBm_s : (h12iS_mB M).spaceOf q ≤ 2 * 10 ^ 7 * (C0 * BS) := by dsimp only [h12iS_mB]; linarith only [hBm_s0, hcntW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hAB_t, hAB_s, _⟩ := tm_pair_ts (h12iS_mA M) (h12iS_mB M) q hAm_t hAm_s hBm_t hBm_s hInL hAL hBL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts h12iS_mCtx (TM2Spec.pair (h12iS_mA M) (h12iS_mB M)) q hCtx_t hCtx_s hAB_t hAB_s hInL hctxL hOutL
  have hEqT : (tmH12IntStep M).timeOf q = (TM2Spec.pair h12iS_mCtx (TM2Spec.pair (h12iS_mA M) (h12iS_mB M))).timeOf q := by
    unfold tmH12IntStep; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH12IntStep M).spaceOf q = (TM2Spec.pair h12iS_mCtx (TM2Spec.pair (h12iS_mA M) (h12iS_mB M))).spaceOf q := by
    unfold tmH12IntStep; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (tmH12IntStep M).timeOf q ≤ 10 ^ 8 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hcntW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmH12IntStep M).spaceOf q ≤ 10 ^ 8 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hcntW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [local irreducible] tmH12IntStep

/-- Telescoping time & working-space bounds for `tmGenH12InteriorPairs M`. -/
theorem tmGenH12InteriorPairs_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c X L W : ℕ), 1 ≤ c → 1 ≤ L → 1 ≤ W →
      (natEnc c).length ≤ W → (natEnc (X + L)).length ≤ W →
      let S := Nat.sqrt (X + L) + X / L + 1
      (tmGenH12InteriorPairs M).timeOf (c, (X, L)) ≤ C * (S * (mulTimeBound M (8 * W) + W) + (X / L + 1) * W ^ 2) ∧
      (tmGenH12InteriorPairs M).spaceOf (c, (X, L)) ≤ C * (S * W + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (pairListEnc (h12InteriorPairs c X L)).length ≤ 140 * (S * W) := by
  obtain ⟨Cst, hCst⟩ := tmH12IntStep_bounds M
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  set C0 := Cst + Cdiv + Crng + 1
  refine ⟨10 ^ 6 * C0, fun c X L W hc hL hW hcl hXLL => ?_⟩
  set q : ℕ × (ℕ × ℕ) := (c, (X, L))
  set k := X / L; set S := Nat.sqrt (X + L) + k + 1
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  set BT := S * (Tm + W) + (k + 1) * W ^ 2; set BS := S * W + Sm
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hSW_BT : S * W ≤ BT := le_trans (Nat.mul_le_mul_left S (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BT
  have hW2_BT : W ^ 2 ≤ BT := le_trans (Nat.le_mul_of_pos_left (W ^ 2) (Nat.zero_lt_succ k)) (Nat.le_add_left _ _)
  have hSW_BS : S * W ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BS
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLL
  have hkL : (natEnc k).length ≤ W := le_trans (natEnc_length_div_le X L) hXL
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (nat3Enc q).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc q; dsimp only [nat3Enc, q] at h1 ⊢; omega
  have hRngL : (listBitEnc natEnc (List.range k)).length ≤ 4 * (S * W) := by
    have h1 := listBitEnc_natEnc_length_le hW (fun i hi => le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hi))) hkL)
    rw [List.length_range] at h1
    have h2 : k * W ≤ S * W := Nat.mul_le_mul_right W (by dsimp only [S]; omega)
    linarith only [h1, h2]
  have htele := (h12InteriorPairs_Ntot_le (c := c) (X := X) (L := L) hc).1
  have hOutL : (pairListEnc (h12InteriorPairs c X L)).length ≤ 140 * (S * W) := by
    dsimp only [pairListEnc, h12InteriorPairs]
    have hsum_step : ∀ (ls : List ℕ), (∀ i ∈ ls, i < k) →
        (listBitEnc natListPairEnc (ls.map (h12IntStepFn q))).length ≤
          30 * ((ls.map fun i => (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
            (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum * W) := by
      intro ls; induction ls with
      | nil => intro _; simp [listBitEnc]
      | cons i rest ih =>
        intro hls
        have hi := hls i List.mem_cons_self
        have hst := hCst c X L i W hc hL hW hi hcl hXLL; dsimp only at hst
        have hr := ih (fun j hj => hls j (List.mem_cons_of_mem i hj))
        set cntI := (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
          (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)
        have hcntI : 4 ≤ cntI := by dsimp only [cntI]; omega
        have hcons : (listBitEnc natListPairEnc (h12IntStepFn q i :: rest.map (h12IntStepFn q))).length =
            2 * (natListPairEnc (h12IntStepFn q i)).length + 2 + (listBitEnc natListPairEnc (rest.map (h12IntStepFn q))).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        simp only [List.map_cons, List.sum_cons]
        rw [hcons]
        have h2 : 2 ≤ 2 * (cntI * W) := by nlinarith only [hcntI, hW]
        have hdist : 30 * ((cntI + (rest.map fun i => (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
            (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum) * W) =
            30 * (cntI * W) + 30 * ((rest.map fun i => (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
            (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum * W) := by ring
        have hstL : (natListPairEnc (h12IntStepFn q i)).length ≤ 14 * (cntI * W) := hst.2.2
        change _ ≤ 30 * ((cntI + (rest.map fun i => (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
            (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum) * W)
        rw [hdist]
        linarith only [hstL, hr, h2]
    have h1 := hsum_step (List.range k) (fun i hi => List.mem_range.mp hi)
    have h2 : ((List.range k).map fun i => (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)).sum * W ≤ 4 * (S * W) := by
      have ha : 3 * Nat.sqrt (X + L) + 4 * k ≤ 4 * S := by dsimp only [S]; omega
      have hb := Nat.mul_le_mul_right W (le_trans htele ha)
      have hc' : 4 * S * W = 4 * (S * W) := by ring
      dsimp only [k] at hb ⊢; omega
    change (listBitEnc natListPairEnc ((List.range k).map (h12IntStepFn q))).length ≤ 140 * (S * W)
    linarith only [h1, h2]
  have hStep_s : ∀ i ∈ List.range k, (tmH12IntStep M).spaceOf (q, i) ≤ 5 * (C0 * BS) := fun i hi => by
    have hst := hCst c X L i W hc hL hW (List.mem_range.mp hi) hcl hXLL
    have hci : (Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2) ≤ 5 * S := by
      have h1 : Nat.sqrt ((i + 1) * L) ≤ Nat.sqrt (X + L) := by
        have hkL := Nat.div_mul_le_self X L
        have hi1 : i + 1 ≤ k := by have := List.mem_range.mp hi; omega
        have := Nat.mul_le_mul_right L hi1
        exact Nat.sqrt_le_sqrt (by dsimp only [k] at this; omega)
      have h2 : Nat.sqrt ((X + L - i * L) / max 1 c) ≤ Nat.sqrt (X + L) :=
        Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
      dsimp only [S]; omega
    have h1 : ((Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)) * W + Sm ≤ 5 * BS := by
      have hmul := Nat.mul_le_mul_right W hci
      have h5 : 5 * S * W = 5 * (S * W) := by ring
      dsimp only [BS]; omega
    have h2 := Nat.mul_le_mul (show Cst ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (5 * BS) = 5 * (C0 * BS) := by ring
    exact le_trans hst.2.1 (h3 ▸ h2)
  have hOutL_scan : (listBitEnc natListPairEnc (listScanMap (fun p : (ℕ × (ℕ × ℕ)) × ℕ => (p.1, h12IntStepFn p.1 p.2)) q (List.range k))).length ≤ 140 * (S * W) := by
    rw [listScanMap_constState_eq (g := h12IntStepFn)]; exact hOutL
  have hSM := capListScanMap_sum_bounds nat3Enc natEnc natListPairEnc h12IntStepFn (tmH12IntStep M)
    q (List.range k) (9 * W) (4 * (S * W)) (140 * (S * W)) (5 * (C0 * BS)) hInL hRngL hOutL_scan hStep_s
  have hSum_t : ((List.range k).map fun i => (tmH12IntStep M).timeOf (q, i)).sum ≤ 4 * (C0 * BT) := by
    have hle : ((List.range k).map fun i => (tmH12IntStep M).timeOf (q, i)).sum ≤
        ((List.range k).map fun i => C0 * (((Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
          (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)) * (Tm + W) + W ^ 2)).sum := by
      rw [list_sum_map_range, list_sum_map_range]
      refine Finset.sum_le_sum fun i hi => ?_
      have hst := hCst c X L i W hc hL hW (Finset.mem_range.mp hi) hcl hXLL
      exact le_trans hst.1 (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))
    rw [list_sum_map_range (n := k) (f := fun i => C0 * (((Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
          (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)) * (Tm + W) + W ^ 2)),
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, smul_eq_mul] at hle
    have hsum_cnt : ∑ i ∈ Finset.range k, ((Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2)) ≤ 4 * S := by
      rw [← list_sum_map_range]; dsimp only [S, k] at htele ⊢; omega
    have h1 : (∑ i ∈ Finset.range k, ((Nat.sqrt ((i + 1) * L) - Nat.sqrt (i * L) + 2) +
        (Nat.sqrt ((X + L - i * L) / max 1 c) - Nat.sqrt ((X - (i + 1) * L) / max 1 c) + 2))) * (Tm + W) + k * W ^ 2 ≤ 4 * BT := by
      have ha := Nat.mul_le_mul_right (Tm + W) hsum_cnt
      have hb : 4 * S * (Tm + W) = 4 * (S * (Tm + W)) := by ring
      have hc' : k * W ^ 2 ≤ (k + 1) * W ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ k)
      dsimp only [BT]; omega
    have h2 := Nat.mul_le_mul_left C0 h1
    have h3 : C0 * (4 * BT) = 4 * (C0 * BT) := by ring
    omega
  have hSM_t : (tmListScanMap nat3Enc natEnc natListPairEnc _ (tmH12IntStep M)).timeOf (q, List.range k) ≤ 2000 * (C0 * BT) := by
    have hkW : k * (9 * W) ≤ 9 * (S * W) := by
      have := Nat.mul_le_mul_right (9 * W) (by dsimp only [S]; omega : k ≤ S); linarith
    have hk1 : k ≤ S * W := le_trans (by dsimp only [S]; omega : k ≤ S) (Nat.le_mul_of_pos_right S hW)
    have h1 := hSM.1; rw [List.length_range] at h1
    linarith only [h1, hSum_t, hkW, hk1, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat3Enc natEnc natListPairEnc _ (tmH12IntStep M)).spaceOf (q, List.range k) ≤ 1000 * (C0 * BS) := by
    linarith only [hSM.2, hSW_BS, hW_BS, hBS_C, h1_BS]
  have hdiv := hCdiv (X, L) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (X, L) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc X).length + (natEnc L).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc X).length + (natEnc L).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (h4 ▸ h3)
  have hdiv_s : tmNatDiv.spaceOf (X, L) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [hXL, hLL, hW_BS, hW] : (natEnc X).length + (natEnc L).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (h2 ▸ h1)
  have hrng := hCrng k trivial; dsimp only at hrng
  have hrng_sz : (k + 1) * ((natEnc k).length + 1) ≤ 2 * (S * W) := by
    have ha := Nat.mul_le_mul (by dsimp only [S]; omega : k + 1 ≤ S) (by omega : (natEnc k).length + 1 ≤ 2 * W)
    have hb : S * (2 * W) = 2 * (S * W) := by ring
    omega
  have hrng_t : tmRange.timeOf k ≤ 2 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (by linarith only [hrng_sz, hSW_BT] : (k + 1) * ((natEnc k).length + 1) ≤ 2 * BT)
    have h2 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hrng.1 (h2 ▸ h1)
  have hrng_s : tmRange.spaceOf k ≤ 2 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (by linarith only [hrng_sz, hSW_BS] : (k + 1) * ((natEnc k).length + 1) ≤ 2 * BS)
    have h2 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hrng.2.1 (h2 ▸ h1)
  have ⟨hId_t, hId_s⟩ := tm_id_ts nat3Enc q hInL
  have ⟨hXLm_t, hXLm_s⟩ := tm_snd_ts natEnc nat2Enc q hcl hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hXm_t, hXm_s⟩ := tm_comp_ts h12i_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hLm_t, hLm_s⟩ := tm_comp_ts h12i_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨hKp_t, hKp_s, hKp_o⟩ := tm_pair_ts h12i_mX h12i_mL q hXm_t hXm_s hLm_t hLm_s hInL hXL hLL
  have ⟨hKm_t0, hKm_s0⟩ := tm_comp_ts _ tmNatDiv q hKp_t hKp_s hdiv_t hdiv_s hInL hKp_o hkL
  have hKm_t : h12i_mK.timeOf q ≤ 4000 * (C0 * BT) := by dsimp only [h12i_mK]; linarith only [hKm_t0, hW_BT, hBT_C, h1_BT]
  have hKm_s : h12i_mK.spaceOf q ≤ 4000 * (C0 * BS) := by dsimp only [h12i_mK]; linarith only [hKm_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hRm_t0, hRm_s0⟩ := tm_comp_ts h12i_mK tmRange q hKm_t hKm_s hrng_t hrng_s hInL hkL hRngL
  have hRm_t : h12i_mRng.timeOf q ≤ 2 * 10 ^ 4 * (C0 * BT) := by dsimp only [h12i_mRng]; linarith only [hRm_t0, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hRm_s : h12i_mRng.spaceOf q ≤ 2 * 10 ^ 4 * (C0 * BS) := by dsimp only [h12i_mRng]; linarith only [hRm_s0, hSW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts (TM2Spec.id nat3Enc) h12i_mRng q hId_t hId_s hRm_t hRm_s hInL hInL hRngL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListScanMap nat3Enc natEnc natListPairEnc _ (tmH12IntStep M)) q hSp_t hSp_s hSM_t hSM_s hInL hSp_o hOutL_scan
  have hEqT : (tmGenH12InteriorPairs M).timeOf q = (TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat3Enc) h12i_mRng) (tmListScanMap nat3Enc natEnc natListPairEnc _ (tmH12IntStep M))).timeOf q := by
    unfold tmGenH12InteriorPairs; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmGenH12InteriorPairs M).spaceOf q = (TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat3Enc) h12i_mRng) (tmListScanMap nat3Enc natEnc natListPairEnc _ (tmH12IntStep M))).spaceOf q := by
    unfold tmGenH12InteriorPairs; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 6 * C0 * BT = 10 ^ 6 * (C0 * BT) := by ring
  have hmS : 10 ^ 6 * C0 * BS = 10 ^ 6 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (tmGenH12InteriorPairs M).timeOf q ≤ 10 ^ 6 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hSW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmGenH12InteriorPairs M).spaceOf q ≤ 10 ^ 6 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hSW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmGenH12InteriorPairs

/-! ### `tmGenH12BoundaryPair M` -/

noncomputable def h12b_mC := TM2Spec.fst natEnc nat2Enc
noncomputable def h12b_mXL := TM2Spec.snd natEnc nat2Enc
noncomputable def h12b_mX := TM2Spec.comp h12b_mXL (TM2Spec.fst natEnc natEnc)
noncomputable def h12b_mL := TM2Spec.comp h12b_mXL (TM2Spec.snd natEnc natEnc)
noncomputable def h12b_mK := TM2Spec.comp (TM2Spec.pair h12b_mX h12b_mL) tmNatDiv
noncomputable def h12b_mKL (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12b_mK h12b_mL) (tmNatMul M)
noncomputable def h12b_mXhi := TM2Spec.comp (TM2Spec.pair h12b_mX h12b_mL) tmNatAdd
noncomputable def h12b_m0 := TM2Spec.const nat3Enc natEnc 0
noncomputable def h12b_mHiB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12b_mXhi (h12b_mKL M)) tmNatSub
noncomputable def h12b_mA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h12b_mKL M) h12b_mXhi) (tmOddSquaresShifted M)
noncomputable def h12b_mB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h12b_mC (TM2Spec.pair h12b_m0 (h12b_mHiB M))) (tmScaledSquaresShiftedTight M)

/-- `TM2Spec` generating the single collapsed `H₁`/`H₂` boundary pair `h12BoundaryPair c X L`. -/
noncomputable def tmGenH12BoundaryPair
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat3Enc pairListEnc (fun q : ℕ × (ℕ × ℕ) => h12BoundaryPair q.1 q.2.1 q.2.2) :=
  tmSpecCongr (TM2Spec.comp (TM2Spec.pair (h12b_mA M) (h12b_mB M)) (tmListSingleton natListPairEnc))
    (fun _ => rfl)

theorem tmGenH12BoundaryPair_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (c X L W : ℕ), 1 ≤ c → 1 ≤ L → 1 ≤ W →
      (natEnc c).length ≤ W → (natEnc (X + L)).length ≤ W →
      let S := Nat.sqrt (X + L) + 2
      (tmGenH12BoundaryPair M).timeOf (c, (X, L)) ≤ C * (S * (mulTimeBound M (8 * W) + W) + W ^ 2) ∧
      (tmGenH12BoundaryPair M).spaceOf (c, (X, L)) ≤ C * (S * W + mulTimeBound M (8 * W) * maxPushCount M.tm) ∧
      (pairListEnc (h12BoundaryPair c X L)).length ≤ 40 * (S * W) := by
  obtain ⟨Co, hCo⟩ := tmOddSquaresShifted_bounds M
  obtain ⟨Cs, hCs⟩ := tmScaledSquaresShiftedTight_bounds M
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Csg, hCsg⟩ := isLinM_tmListSingleton natListPairEnc
  set C0 := Co + Cs + Cdiv + Csg + 1
  refine ⟨10 ^ 7 * C0, fun c X L W hc hL hW hcl hXLL => ?_⟩
  set q : ℕ × (ℕ × ℕ) := (c, (X, L))
  set k := X / L; set S := Nat.sqrt (X + L) + 2
  set Tm := mulTimeBound M (8 * W); set Sm := Tm * maxPushCount M.tm
  set BT := S * (Tm + W) + W ^ 2; set BS := S * W + Sm
  have hS1 : 2 ≤ S := by omega
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hSW_BT : S * W ≤ BT := le_trans (Nat.mul_le_mul_left S (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W (by omega : 1 ≤ S)) hSW_BT
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hTm_BT : Tm ≤ BT := le_trans (Nat.le_add_right Tm W) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ S)) (by dsimp only [BT]; omega))
  have hSW_BS : S * W ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega : 1 ≤ S)) hSW_BS
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_right X L)) hXLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (Nat.le_add_left L X)) hXLL
  have hkL : (natEnc k).length ≤ W := le_trans (natEnc_length_div_le X L) hXL
  have hkLL : (natEnc (k * L)).length ≤ W := le_trans (natEnc_length_mono (Nat.div_mul_le_self X L)) hXL
  have hHiBL : (natEnc (X + L - k * L)).length ≤ W := le_trans (natEnc_length_sub_le _ _) hXLL
  have h0L : (natEnc 0).length ≤ W := by simp [natEnc_zero]
  have hXLL2 : (nat2Enc (X, L)).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only; omega
  have hInL : (nat3Enc q).length ≤ 9 * W := by
    have h1 := pairBitEnc_length natEnc nat2Enc q; dsimp only [nat3Enc, q] at h1 ⊢; omega
  have hA := hCo (k * L) (X + L) W hW hkLL hXLL; dsimp only at hA
  have hB := hCs c 0 (X + L - k * L) W hc hW hcl h0L hHiBL; dsimp only at hB
  have hcntA : Nat.sqrt (X + L) - Nat.sqrt (k * L) + 2 ≤ S := by dsimp only [S]; omega
  have hcntB : Nat.sqrt ((X + L - k * L) / max 1 c) - Nat.sqrt (0 / max 1 c) + 2 ≤ S := by
    have := Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self (X + L - k * L) (max 1 c)) (Nat.sub_le (X + L) (k * L)))
    dsimp only [S]; omega
  have hA_t : (tmOddSquaresShifted M).timeOf (k * L, X + L) ≤ C0 * BT := by
    have hTm4 : mulTimeBound M (4 * W) ≤ Tm := mulTimeBound_mono M (by omega)
    have h1 := Nat.mul_le_mul hcntA (by omega : mulTimeBound M (4 * W) + W ≤ Tm + W)
    exact le_trans hA.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT]; omega))
  have hA_s : (tmOddSquaresShifted M).spaceOf (k * L, X + L) ≤ C0 * BS := by
    have hSm4 : mulTimeBound M (4 * W) * maxPushCount M.tm ≤ Sm := Nat.mul_le_mul_right _ (mulTimeBound_mono M (by omega))
    have h1 := Nat.mul_le_mul_right W hcntA
    exact le_trans hA.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS]; omega))
  have hB_t : (tmScaledSquaresShiftedTight M).timeOf (c, (0, X + L - k * L)) ≤ C0 * BT := by
    have h1 := Nat.mul_le_mul_right (Tm + W) hcntB
    exact le_trans hB.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, Tm] at h1 ⊢; omega))
  have hB_s : (tmScaledSquaresShiftedTight M).spaceOf (c, (0, X + L - k * L)) ≤ C0 * BS := by
    have h1 := Nat.mul_le_mul_right W hcntB
    exact le_trans hB.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, Sm, Tm] at h1 ⊢; omega))
  have hAL : (listBitEnc natEnc (oddSquaresShifted (k * L) (X + L))).length ≤ 4 * (S * W) := by
    have := Nat.mul_le_mul_right W hcntA; linarith only [hA.2.2, this]
  have hBL : (listBitEnc natEnc (scaledSquaresShiftedTight c 0 (X + L - k * L))).length ≤ 4 * (S * W) := by
    have := Nat.mul_le_mul_right W hcntB; linarith only [hB.2.2, this]
  have hPrL : (natListPairEnc (oddSquaresShifted (k * L) (X + L), scaledSquaresShiftedTight c 0 (X + L - k * L))).length ≤ 14 * (S * W) := by
    dsimp only [natListPairEnc]; rw [pairBitEnc_length]; dsimp only
    have h2 : 2 ≤ S * W := by nlinarith only [hS1, hW]
    linarith only [hAL, hBL, h2]
  have hOutL : (pairListEnc (h12BoundaryPair c X L)).length ≤ 40 * (S * W) := by
    dsimp only [pairListEnc, h12BoundaryPair]
    simp only [listBitEnc_length, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h2 : 2 ≤ S * W := by nlinarith only [hS1, hW]
    linarith only [hPrL, h2]
  have hdiv := hCdiv (X, L) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (X, L) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc X).length + (natEnc L).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc X).length + (natEnc L).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (h4 ▸ h3)
  have hdiv_s : tmNatDiv.spaceOf (X, L) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [hXL, hLL, hW_BS, hW] : (natEnc X).length + (natEnc L).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (h2 ▸ h1)
  have hmul := tmNatMul_bounds_simple M k L W hW hkL hLL
  have hmul_t : (tmNatMul M).timeOf (k, L) ≤ 200 * (Tm + W) := by
    have := mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W); linarith only [hmul.1, this]
  have hmul_s : (tmNatMul M).spaceOf (k, L) ≤ 200 * (Sm + W) := by
    have := Nat.mul_le_mul_right (maxPushCount M.tm) (mulTimeBound_mono M (by omega : 2 * W ≤ 8 * W))
    dsimp only [Sm, Tm]; linarith only [hmul.2, this]
  have hsg := hCsg (oddSquaresShifted (k * L) (X + L), scaledSquaresShiftedTight c 0 (X + L - k * L)) trivial; dsimp only at hsg
  have hsg_t : (tmListSingleton natListPairEnc).timeOf (oddSquaresShifted (k * L) (X + L), scaledSquaresShiftedTight c 0 (X + L - k * L)) ≤ 15 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Csg ≤ C0 by dsimp only [C0]; omega) (by linarith only [hPrL, hSW_BT, h1_BT] : (natListPairEnc _).length + 1 ≤ 15 * BT)
    have h2 : C0 * (15 * BT) = 15 * (C0 * BT) := by ring
    exact le_trans hsg.1 (h2 ▸ h1)
  have hsg_s : (tmListSingleton natListPairEnc).spaceOf (oddSquaresShifted (k * L) (X + L), scaledSquaresShiftedTight c 0 (X + L - k * L)) ≤ 15 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Csg ≤ C0 by dsimp only [C0]; omega) (by linarith only [hPrL, hSW_BS, h1_BS] : (natListPairEnc _).length + 1 ≤ 15 * BS)
    have h2 : C0 * (15 * BS) = 15 * (C0 * BS) := by ring
    exact le_trans hsg.2.1 (h2 ▸ h1)
  have ⟨hC_t, hC_s⟩ := tm_fst_ts natEnc nat2Enc q hcl hXLL2
  have ⟨hXLm_t, hXLm_s⟩ := tm_snd_ts natEnc nat2Enc q hcl hXLL2
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc (X, L) hXL hLL
  have ⟨hXm_t, hXm_s⟩ := tm_comp_ts h12b_mXL (TM2Spec.fst _ _) q hXLm_t hXLm_s hXf_t hXf_s hInL hXLL2 hXL
  have ⟨hLm_t, hLm_s⟩ := tm_comp_ts h12b_mXL (TM2Spec.snd _ _) q hXLm_t hXLm_s hLf_t hLf_s hInL hXLL2 hLL
  have ⟨hKp_t, hKp_s, hKp_o⟩ := tm_pair_ts h12b_mX h12b_mL q hXm_t hXm_s hLm_t hLm_s hInL hXL hLL
  have ⟨hKm_t0, hKm_s0⟩ := tm_comp_ts _ tmNatDiv q hKp_t hKp_s hdiv_t hdiv_s hInL hKp_o hkL
  have hKm_t : h12b_mK.timeOf q ≤ 4000 * (C0 * BT) := by dsimp only [h12b_mK]; linarith only [hKm_t0, hW_BT, hBT_C, h1_BT]
  have hKm_s : h12b_mK.spaceOf q ≤ 4000 * (C0 * BS) := by dsimp only [h12b_mK]; linarith only [hKm_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hKLp_t, hKLp_s, hKLp_o⟩ := tm_pair_ts h12b_mK h12b_mL q hKm_t hKm_s hLm_t hLm_s hInL hkL hLL
  have ⟨hKL_t0, hKL_s0⟩ := tm_comp_ts _ (tmNatMul M) q hKLp_t hKLp_s hmul_t hmul_s hInL hKLp_o hkLL
  have hKL_t : (h12b_mKL M).timeOf q ≤ 2 * 10 ^ 4 * (C0 * BT) := by dsimp only [h12b_mKL]; linarith only [hKL_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hKL_s : (h12b_mKL M).spaceOf q ≤ 2 * 10 ^ 4 * (C0 * BS) := by dsimp only [h12b_mKL]; linarith only [hKL_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have hadd_t : tmNatAdd.timeOf (X, L) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, L); dsimp only at h; omega
  have hadd_s : tmNatAdd.spaceOf (X, L) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, L); dsimp only at h; omega
  have ⟨hXhi_t0, hXhi_s0⟩ := tm_comp_ts (TM2Spec.pair h12b_mX h12b_mL) tmNatAdd q hKp_t hKp_s hadd_t hadd_s hInL hKp_o hXLL
  have hXhi_t : h12b_mXhi.timeOf q ≤ 4000 * (C0 * BT) := by dsimp only [h12b_mXhi]; linarith only [hXhi_t0, hW_BT, hBT_C, h1_BT]
  have hXhi_s : h12b_mXhi.spaceOf q ≤ 4000 * (C0 * BS) := by dsimp only [h12b_mXhi]; linarith only [hXhi_s0, hW_BS, hBS_C, h1_BS]
  have ⟨h0_t, h0_s⟩ := tm_const_ts nat3Enc natEnc 0 q hInL h0L
  have ⟨hHBp_t, hHBp_s, hHBp_o⟩ := tm_pair_ts h12b_mXhi (h12b_mKL M) q hXhi_t hXhi_s hKL_t hKL_s hInL hXLL hkLL
  have hsub_t : tmNatSub.timeOf (X + L, k * L) ≤ 80 * W := by have h := tmNatSub_timeOf_le (X + L, k * L); dsimp only at h; omega
  have hsub_s : tmNatSub.spaceOf (X + L, k * L) ≤ 80 * W := by have h := tmNatSub_spaceOf_le (X + L, k * L); dsimp only at h; omega
  have ⟨hHB_t0, hHB_s0⟩ := tm_comp_ts _ tmNatSub q hHBp_t hHBp_s hsub_t hsub_s hInL hHBp_o hHiBL
  have hHB_t : (h12b_mHiB M).timeOf q ≤ 2 * 10 ^ 5 * (C0 * BT) := by dsimp only [h12b_mHiB]; linarith only [hHB_t0, hW_BT, hBT_C, h1_BT]
  have hHB_s : (h12b_mHiB M).spaceOf q ≤ 2 * 10 ^ 5 * (C0 * BS) := by dsimp only [h12b_mHiB]; linarith only [hHB_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hAp_t, hAp_s, hAp_o⟩ := tm_pair_ts (h12b_mKL M) h12b_mXhi q hKL_t hKL_s hXhi_t hXhi_s hInL hkLL hXLL
  have ⟨hAm_t0, hAm_s0⟩ := tm_comp_ts _ (tmOddSquaresShifted M) q hAp_t hAp_s hA_t hA_s hInL hAp_o hAL
  have hAm_t : (h12b_mA M).timeOf q ≤ 2 * 10 ^ 5 * (C0 * BT) := by dsimp only [h12b_mA]; linarith only [hAm_t0, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hAm_s : (h12b_mA M).spaceOf q ≤ 2 * 10 ^ 5 * (C0 * BS) := by dsimp only [h12b_mA]; linarith only [hAm_s0, hSW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hBp1_t, hBp1_s, hBp1_o⟩ := tm_pair_ts h12b_m0 (h12b_mHiB M) q h0_t h0_s hHB_t hHB_s hInL h0L hHiBL
  have ⟨hBp2_t, hBp2_s, hBp2_o⟩ := tm_pair_ts h12b_mC _ q hC_t hC_s hBp1_t hBp1_s hInL hcl hBp1_o
  have ⟨hBm_t0, hBm_s0⟩ := tm_comp_ts _ (tmScaledSquaresShiftedTight M) q hBp2_t hBp2_s hB_t hB_s hInL hBp2_o hBL
  have hBm_t : (h12b_mB M).timeOf q ≤ 2 * 10 ^ 6 * (C0 * BT) := by dsimp only [h12b_mB]; linarith only [hBm_t0, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hBm_s : (h12b_mB M).spaceOf q ≤ 2 * 10 ^ 6 * (C0 * BS) := by dsimp only [h12b_mB]; linarith only [hBm_s0, hSW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hAB_t, hAB_s, hAB_o⟩ := tm_pair_ts (h12b_mA M) (h12b_mB M) q hAm_t hAm_s hBm_t hBm_s hInL hAL hBL
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListSingleton natListPairEnc) q hAB_t hAB_s hsg_t hsg_s hInL hAB_o hOutL
  have hEqT : (tmGenH12BoundaryPair M).timeOf q = (TM2Spec.comp (TM2Spec.pair (h12b_mA M) (h12b_mB M)) (tmListSingleton natListPairEnc)).timeOf q := by
    unfold tmGenH12BoundaryPair; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmGenH12BoundaryPair M).spaceOf q = (TM2Spec.comp (TM2Spec.pair (h12b_mA M) (h12b_mB M)) (tmListSingleton natListPairEnc)).spaceOf q := by
    unfold tmGenH12BoundaryPair; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 7 * C0 * BT = 10 ^ 7 * (C0 * BT) := by ring
  have hmS : 10 ^ 7 * C0 * BS = 10 ^ 7 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (tmGenH12BoundaryPair M).timeOf q ≤ 10 ^ 7 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hSW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmGenH12BoundaryPair M).spaceOf q ≤ 10 ^ 7 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hSW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmGenH12BoundaryPair

/-! ### `tmGenH3OffDiagPairs M` -/

/-- Step function for `h3OffDiagPairs`: given `ctx = (X, L)` and `j`, builds
`(oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2)), h3ReversedSquares (j * L) ((j + 1) * L))`. -/
def h3OffStepFn (ctx : ℕ × ℕ) (j : ℕ) : List ℕ × List ℕ :=
  let X := ctx.1; let L := ctx.2
  (oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2)),
   h3ReversedSquares (j * L) ((j + 1) * L))

noncomputable def h3oS_mCtx := TM2Spec.fst nat2Enc natEnc
noncomputable def h3oS_mJ := TM2Spec.snd nat2Enc natEnc
noncomputable def h3oS_mX := TM2Spec.comp h3oS_mCtx (TM2Spec.fst natEnc natEnc)
noncomputable def h3oS_mL := TM2Spec.comp h3oS_mCtx (TM2Spec.snd natEnc natEnc)
noncomputable def h3oS_mL2 := TM2Spec.comp h3oS_mL tmNatShiftR1
noncomputable def h3oS_m1 := TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 1
noncomputable def h3oS_m3 := TM2Spec.const (pairBitEnc nat2Enc natEnc) natEnc 3
noncomputable def h3oS_mJp1 := TM2Spec.comp (TM2Spec.pair h3oS_mJ h3oS_m1) tmNatAdd
noncomputable def h3oS_mJp3 := TM2Spec.comp (TM2Spec.pair h3oS_mJ h3oS_m3) tmNatAdd
noncomputable def h3oS_mLoA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3oS_mX (TM2Spec.comp (TM2Spec.pair h3oS_mJ h3oS_mL2) (tmNatMul M))) tmNatAdd
noncomputable def h3oS_mHiA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3oS_mX (TM2Spec.comp (TM2Spec.pair h3oS_mJp3 h3oS_mL2) (tmNatMul M))) tmNatAdd
noncomputable def h3oS_mLoB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3oS_mJ h3oS_mL) (tmNatMul M)
noncomputable def h3oS_mHiB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair h3oS_mJp1 h3oS_mL) (tmNatMul M)
noncomputable def h3oS_mA (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h3oS_mLoA M) (h3oS_mHiA M)) (tmOddSquaresShifted M)
noncomputable def h3oS_mB (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :=
  TM2Spec.comp (TM2Spec.pair (h3oS_mLoB M) (h3oS_mHiB M)) (tmH3ReversedSquares M)

noncomputable def tmH3OffStep
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec (pairBitEnc nat2Enc natEnc) (pairBitEnc nat2Enc natListPairEnc)
      (fun q => (q.1, h3OffStepFn q.1 q.2)) :=
  tmSpecCongr (TM2Spec.pair h3oS_mCtx (TM2Spec.pair (h3oS_mA M) (h3oS_mB M))) (fun _ => rfl)

noncomputable def h3o_mX := TM2Spec.fst natEnc natEnc
noncomputable def h3o_mL := TM2Spec.snd natEnc natEnc
noncomputable def h3o_m2X := TM2Spec.comp (TM2Spec.pair h3o_mX h3o_mX) tmNatAdd
noncomputable def h3o_m2L := TM2Spec.comp (TM2Spec.pair h3o_mL h3o_mL) tmNatAdd
noncomputable def h3o_mCond := TM2Spec.comp (TM2Spec.pair h3o_m2L h3o_m2X) tmNatLe
noncomputable def h3o_m1 := TM2Spec.const nat2Enc natEnc 1
noncomputable def h3o_m0 := TM2Spec.const nat2Enc natEnc 0
noncomputable def h3o_mDiv := TM2Spec.comp (TM2Spec.pair h3o_m2X h3o_mL) tmNatDiv
noncomputable def h3o_mSub := TM2Spec.comp (TM2Spec.pair h3o_mDiv h3o_m1) tmNatSub
noncomputable def h3o_mJLim := TM2Spec.cond h3o_mCond h3o_mSub h3o_m0
noncomputable def h3o_mRng := TM2Spec.comp h3o_mJLim tmRange

/-- `TM2Spec` generating `h3OffDiagPairs X L` in telescoping time & space! -/
noncomputable def tmGenH3OffDiagPairs
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    TM2Spec nat2Enc pairListEnc (fun q : ℕ × ℕ => h3OffDiagPairs q.1 q.2) :=
  tmSpecCongr
    (TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat2Enc) h3o_mRng)
      (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M)))
    (fun q => by
      dsimp only [h3OffDiagPairs, h3o_mRng, h3o_mJLim, h3o_mSub, h3o_mDiv, h3o_m0, h3o_m1,
        h3o_mCond, h3o_m2L, h3o_m2X, h3o_mL, h3o_mX]
      rw [show q.1 + q.1 = 2 * q.1 by omega, show q.2 + q.2 = 2 * q.2 by omega,
        listScanMap_constState_eq (g := h3OffStepFn)]
      by_cases h : 2 * q.2 ≤ 2 * q.1 <;> simp [h, h3OffStepFn])

private lemma tmH3OffStep_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (X L j W : ℕ), 2 ≤ L → 2 ∣ L → 1 ≤ W →
      j < (if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0) →
      (natEnc (2 * X + 2 * L)).length ≤ W →
      let cnt := (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
        (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)
      (tmH3OffStep M).timeOf ((X, L), j) ≤ C * (cnt * (mulTimeBound M (4 * W) + W) + W ^ 2) ∧
      (tmH3OffStep M).spaceOf ((X, L), j) ≤ C * (cnt * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (natListPairEnc (h3OffStepFn (X, L) j)).length ≤ 14 * (cnt * W) := by
  obtain ⟨Co, hCo⟩ := tmOddSquaresShifted_bounds M
  obtain ⟨Cr, hCr⟩ := tmH3ReversedSquares_bounds M
  set C0 := Co + Cr + 1
  refine ⟨10 ^ 8 * C0, fun X L j W hL hL_ev hW hj h2XLL => ?_⟩
  rcases hL_ev with ⟨Lhalf, hLhalf⟩
  have hLdiv2 : L / 2 = Lhalf := by omega
  have h2LX : 2 * L ≤ 2 * X := by by_contra h; simp [h] at hj
  have hj2L : (j + 2) * L ≤ 2 * X := by
    simp only [h2LX, ↓reduceIte] at hj
    exact le_trans (Nat.mul_le_mul_right L (by omega : j + 2 ≤ (2 * X) / L)) (Nat.div_mul_le_self (2 * X) L)
  set ctx : ℕ × ℕ := (X, L); set q := (ctx, j)
  set cntA := Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2
  set cntB := Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2
  set cnt := cntA + cntB
  have hcnt1 : 4 ≤ cnt := by dsimp only [cnt, cntA, cntB]; omega
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  set BT := cnt * (Tm + W) + W ^ 2; set BS := cnt * W + Sm
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hW_BT : W ≤ BT := by dsimp only [BT]; omega
  have hW2_BT : W ^ 2 ≤ BT := by dsimp only [BT]; omega
  have hTm_BT : Tm ≤ BT := le_trans (Nat.le_add_right Tm W) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ cnt)) (by dsimp only [BT]; omega))
  have hcntW_BT : cnt * W ≤ BT := le_trans (Nat.mul_le_mul_left cnt (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W (by omega : 1 ≤ cnt)) (by dsimp only [BS]; omega)
  have hcntW_BS : cnt * W ≤ BS := by dsimp only [BS]; omega
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (by omega : X ≤ 2 * X + 2 * L)) h2XLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (by omega : L ≤ 2 * X + 2 * L)) h2XLL
  have hL2L : (natEnc (L / 2)).length ≤ W := le_trans (natEnc_length_div_le L 2) hLL
  have hj3_le : j + 3 ≤ 2 * X + 2 * L := by
    have : j + 2 ≤ (j + 2) * L := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hjL : (natEnc j).length ≤ W := le_trans (natEnc_length_mono (by omega : j ≤ 2 * X + 2 * L)) h2XLL
  have hjp1L : (natEnc (j + 1)).length ≤ W := le_trans (natEnc_length_mono (by omega : j + 1 ≤ 2 * X + 2 * L)) h2XLL
  have hjp3L : (natEnc (j + 3)).length ≤ W := le_trans (natEnc_length_mono hj3_le) h2XLL
  have hHiA_le : X + (j + 3) * (L / 2) ≤ 2 * X + 2 * L := by rw [hLdiv2]; nlinarith
  have hLoA_le : X + j * (L / 2) ≤ 2 * X + 2 * L := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) X) hHiA_le
  have hHiB_le : (j + 1) * L ≤ 2 * X + 2 * L := le_trans (Nat.mul_le_mul_right L (by omega : j + 1 ≤ j + 2)) (by omega)
  have hLoB_le : j * L ≤ 2 * X + 2 * L := le_trans (Nat.mul_le_mul_right L (by omega : j ≤ j + 1)) hHiB_le
  have hJL2L : (natEnc (j * (L / 2))).length ≤ W := le_trans (natEnc_length_mono (by omega : j * (L / 2) ≤ 2 * X + 2 * L)) h2XLL
  have hJ3L2L : (natEnc ((j + 3) * (L / 2))).length ≤ W := le_trans (natEnc_length_mono (by omega : (j + 3) * (L / 2) ≤ 2 * X + 2 * L)) h2XLL
  have hLoAL : (natEnc (X + j * (L / 2))).length ≤ W := le_trans (natEnc_length_mono hLoA_le) h2XLL
  have hHiAL : (natEnc (X + (j + 3) * (L / 2))).length ≤ W := le_trans (natEnc_length_mono hHiA_le) h2XLL
  have hLoBL : (natEnc (j * L)).length ≤ W := le_trans (natEnc_length_mono hLoB_le) h2XLL
  have hHiBL : (natEnc ((j + 1) * L)).length ≤ W := le_trans (natEnc_length_mono hHiB_le) h2XLL
  have hctxL : (nat2Enc ctx).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only [ctx]; omega
  have hInL : (pairBitEnc nat2Enc natEnc q).length ≤ 14 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hA := hCo (X + j * (L / 2)) (X + (j + 3) * (L / 2)) W hW hLoAL hHiAL; dsimp only at hA
  have hB := hCr (j * L) ((j + 1) * L) W hW hLoBL hHiBL; dsimp only at hB
  have hA_t : (tmOddSquaresShifted M).timeOf (X + j * (L / 2), X + (j + 3) * (L / 2)) ≤ C0 * BT := by
    have := Nat.mul_le_mul_right (Tm + W) (by dsimp only [cnt]; omega : cntA ≤ cnt)
    exact le_trans hA.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, Tm, cntA] at this ⊢; omega))
  have hA_s : (tmOddSquaresShifted M).spaceOf (X + j * (L / 2), X + (j + 3) * (L / 2)) ≤ C0 * BS := by
    have := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega : cntA ≤ cnt)
    exact le_trans hA.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, Sm, Tm, cntA] at this ⊢; omega))
  have hB_t : (tmH3ReversedSquares M).timeOf (j * L, (j + 1) * L) ≤ C0 * BT := by
    have := Nat.mul_le_mul_right (Tm + W) (by dsimp only [cnt]; omega : cntB ≤ cnt)
    exact le_trans hB.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BT, Tm, cntB] at this ⊢; omega))
  have hB_s : (tmH3ReversedSquares M).spaceOf (j * L, (j + 1) * L) ≤ C0 * BS := by
    have := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega : cntB ≤ cnt)
    exact le_trans hB.2.1 (Nat.mul_le_mul (by dsimp only [C0]; omega) (by dsimp only [BS, Sm, Tm, cntB] at this ⊢; omega))
  have hAL : (listBitEnc natEnc (oddSquaresShifted (X + j * (L / 2)) (X + (j + 3) * (L / 2)))).length ≤ 4 * (cnt * W) := by
    have := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega : cntA ≤ cnt)
    dsimp only [cntA] at this; linarith only [hA.2.2, this]
  have hBL : (listBitEnc natEnc (h3ReversedSquares (j * L) ((j + 1) * L))).length ≤ 4 * (cnt * W) := by
    have := Nat.mul_le_mul_right W (by dsimp only [cnt]; omega : cntB ≤ cnt)
    dsimp only [cntB] at this; linarith only [hB.2.2, this]
  have hOutL : (natListPairEnc (h3OffStepFn ctx j)).length ≤ 14 * (cnt * W) := by
    dsimp only [natListPairEnc, h3OffStepFn, ctx]; rw [pairBitEnc_length]; dsimp only
    have h2 : 2 ≤ cnt * W := by nlinarith only [hcnt1, hW]
    linarith only [hAL, hBL, h2]
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have h3L : (natEnc 3).length ≤ 2 := by rw [natEnc_length]; decide
  have ⟨hCtx_t, hCtx_s⟩ := tm_fst_ts nat2Enc natEnc q hctxL hjL
  have ⟨hJ_t, hJ_s⟩ := tm_snd_ts nat2Enc natEnc q hctxL hjL
  have ⟨hXf_t, hXf_s⟩ := tm_fst_ts natEnc natEnc ctx hXL hLL
  have ⟨hLf_t, hLf_s⟩ := tm_snd_ts natEnc natEnc ctx hXL hLL
  have ⟨hX_t, hX_s⟩ := tm_comp_ts h3oS_mCtx (TM2Spec.fst _ _) q hCtx_t hCtx_s hXf_t hXf_s hInL hctxL hXL
  have ⟨hL_t, hL_s⟩ := tm_comp_ts h3oS_mCtx (TM2Spec.snd _ _) q hCtx_t hCtx_s hLf_t hLf_s hInL hctxL hLL
  have hsh_t : tmNatShiftR1.timeOf L ≤ 20 * W := by have := tmNatShiftR1_timeOf_le L; omega
  have hsh_s : tmNatShiftR1.spaceOf L ≤ 20 * W := by have := tmNatShiftR1_spaceOf_le L; omega
  have ⟨hL2_t, hL2_s⟩ := tm_comp_ts h3oS_mL tmNatShiftR1 q hL_t hL_s hsh_t hsh_s hInL hLL hL2L
  have ⟨h1_t, h1_s⟩ := tm_const_ts (pairBitEnc nat2Enc natEnc) natEnc 1 q hInL h1L
  have ⟨h3_t, h3_s⟩ := tm_const_ts (pairBitEnc nat2Enc natEnc) natEnc 3 q hInL h3L
  have ⟨hJp1p_t, hJp1p_s, hJp1p_o⟩ := tm_pair_ts h3oS_mJ h3oS_m1 q hJ_t hJ_s h1_t h1_s hInL hjL h1L
  have hadd1_t : tmNatAdd.timeOf (j, 1) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (j, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hadd1_s : tmNatAdd.spaceOf (j, 1) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (j, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have ⟨hJp1_t, hJp1_s⟩ := tm_comp_ts _ tmNatAdd q hJp1p_t hJp1p_s hadd1_t hadd1_s hInL hJp1p_o hjp1L
  have ⟨hJp3p_t, hJp3p_s, hJp3p_o⟩ := tm_pair_ts h3oS_mJ h3oS_m3 q hJ_t hJ_s h3_t h3_s hInL hjL h3L
  have hadd3_t : tmNatAdd.timeOf (j, 3) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (j, 3); dsimp only at h; omega
  have hadd3_s : tmNatAdd.spaceOf (j, 3) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (j, 3); dsimp only at h; omega
  have ⟨hJp3_t, hJp3_s⟩ := tm_comp_ts _ tmNatAdd q hJp3p_t hJp3p_s hadd3_t hadd3_s hInL hJp3p_o hjp3L
  have hmul_le : ∀ a b, (natEnc a).length ≤ W → (natEnc b).length ≤ W →
      (tmNatMul M).timeOf (a, b) ≤ 200 * (Tm + W) ∧ (tmNatMul M).spaceOf (a, b) ≤ 200 * (Sm + W) := fun a b ha hb => by
    have hm := tmNatMul_bounds_simple M a b W hW ha hb
    have htm := mulTimeBound_mono M (by omega : 2 * W ≤ 4 * W)
    have hsm := Nat.mul_le_mul_right (maxPushCount M.tm) htm
    exact ⟨by dsimp only [Tm]; linarith only [hm.1, htm], by dsimp only [Sm, Tm]; linarith only [hm.2, hsm]⟩
  have ⟨hM1p_t, hM1p_s, hM1p_o⟩ := tm_pair_ts h3oS_mJ h3oS_mL2 q hJ_t hJ_s hL2_t hL2_s hInL hjL hL2L
  have ⟨hM1_t0, hM1_s0⟩ := tm_comp_ts _ (tmNatMul M) q hM1p_t hM1p_s (hmul_le _ _ hjL hL2L).1 (hmul_le _ _ hjL hL2L).2 hInL hM1p_o hJL2L
  have hM1_t : (TM2Spec.comp (TM2Spec.pair h3oS_mJ h3oS_mL2) (tmNatMul M)).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by linarith only [hM1_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hM1_s : (TM2Spec.comp (TM2Spec.pair h3oS_mJ h3oS_mL2) (tmNatMul M)).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by linarith only [hM1_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hLoAp_t, hLoAp_s, hLoAp_o⟩ := tm_pair_ts h3oS_mX _ q hX_t hX_s hM1_t hM1_s hInL hXL hJL2L
  have ha1_t : tmNatAdd.timeOf (X, j * (L / 2)) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, j * (L / 2)); dsimp only at h; omega
  have ha1_s : tmNatAdd.spaceOf (X, j * (L / 2)) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, j * (L / 2)); dsimp only at h; omega
  have ⟨hLoA_t0, hLoA_s0⟩ := tm_comp_ts _ tmNatAdd q hLoAp_t hLoAp_s ha1_t ha1_s hInL hLoAp_o hLoAL
  have hLoA_t : (h3oS_mLoA M).timeOf q ≤ 10 ^ 6 * (C0 * BT) := by dsimp only [h3oS_mLoA]; linarith only [hLoA_t0, hW_BT, hBT_C, h1_BT]
  have hLoA_s : (h3oS_mLoA M).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by dsimp only [h3oS_mLoA]; linarith only [hLoA_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hM2p_t, hM2p_s, hM2p_o⟩ := tm_pair_ts h3oS_mJp3 h3oS_mL2 q hJp3_t hJp3_s hL2_t hL2_s hInL hjp3L hL2L
  have ⟨hM2_t0, hM2_s0⟩ := tm_comp_ts _ (tmNatMul M) q hM2p_t hM2p_s (hmul_le _ _ hjp3L hL2L).1 (hmul_le _ _ hjp3L hL2L).2 hInL hM2p_o hJ3L2L
  have hM2_t : (TM2Spec.comp (TM2Spec.pair h3oS_mJp3 h3oS_mL2) (tmNatMul M)).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by linarith only [hM2_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hM2_s : (TM2Spec.comp (TM2Spec.pair h3oS_mJp3 h3oS_mL2) (tmNatMul M)).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by linarith only [hM2_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hHiAp_t, hHiAp_s, hHiAp_o⟩ := tm_pair_ts h3oS_mX _ q hX_t hX_s hM2_t hM2_s hInL hXL hJ3L2L
  have ha2_t : tmNatAdd.timeOf (X, (j + 3) * (L / 2)) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, (j + 3) * (L / 2)); dsimp only at h; omega
  have ha2_s : tmNatAdd.spaceOf (X, (j + 3) * (L / 2)) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, (j + 3) * (L / 2)); dsimp only at h; omega
  have ⟨hHiA_t0, hHiA_s0⟩ := tm_comp_ts _ tmNatAdd q hHiAp_t hHiAp_s ha2_t ha2_s hInL hHiAp_o hHiAL
  have hHiA_t : (h3oS_mHiA M).timeOf q ≤ 10 ^ 6 * (C0 * BT) := by dsimp only [h3oS_mHiA]; linarith only [hHiA_t0, hW_BT, hBT_C, h1_BT]
  have hHiA_s : (h3oS_mHiA M).spaceOf q ≤ 10 ^ 6 * (C0 * BS) := by dsimp only [h3oS_mHiA]; linarith only [hHiA_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hLoBp_t, hLoBp_s, hLoBp_o⟩ := tm_pair_ts h3oS_mJ h3oS_mL q hJ_t hJ_s hL_t hL_s hInL hjL hLL
  have ⟨hLoB_t0, hLoB_s0⟩ := tm_comp_ts _ (tmNatMul M) q hLoBp_t hLoBp_s (hmul_le _ _ hjL hLL).1 (hmul_le _ _ hjL hLL).2 hInL hLoBp_o hLoBL
  have hLoB_t : (h3oS_mLoB M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [h3oS_mLoB]; linarith only [hLoB_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hLoB_s : (h3oS_mLoB M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [h3oS_mLoB]; linarith only [hLoB_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hHiBp_t, hHiBp_s, hHiBp_o⟩ := tm_pair_ts h3oS_mJp1 h3oS_mL q hJp1_t hJp1_s hL_t hL_s hInL hjp1L hLL
  have ⟨hHiB_t0, hHiB_s0⟩ := tm_comp_ts _ (tmNatMul M) q hHiBp_t hHiBp_s (hmul_le _ _ hjp1L hLL).1 (hmul_le _ _ hjp1L hLL).2 hInL hHiBp_o hHiBL
  have hHiB_t : (h3oS_mHiB M).timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [h3oS_mHiB]; linarith only [hHiB_t0, hTm_BT, hW_BT, hBT_C, h1_BT]
  have hHiB_s : (h3oS_mHiB M).spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [h3oS_mHiB]; linarith only [hHiB_s0, hSm_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hAp_t, hAp_s, hAp_o⟩ := tm_pair_ts (h3oS_mLoA M) (h3oS_mHiA M) q hLoA_t hLoA_s hHiA_t hHiA_s hInL hLoAL hHiAL
  have ⟨hAm_t0, hAm_s0⟩ := tm_comp_ts _ (tmOddSquaresShifted M) q hAp_t hAp_s hA_t hA_s hInL hAp_o hAL
  have hAm_t : (h3oS_mA M).timeOf q ≤ 10 ^ 7 * (C0 * BT) := by dsimp only [h3oS_mA]; linarith only [hAm_t0, hcntW_BT, hW_BT, hBT_C, h1_BT]
  have hAm_s : (h3oS_mA M).spaceOf q ≤ 10 ^ 7 * (C0 * BS) := by dsimp only [h3oS_mA]; linarith only [hAm_s0, hcntW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hBp_t, hBp_s, hBp_o⟩ := tm_pair_ts (h3oS_mLoB M) (h3oS_mHiB M) q hLoB_t hLoB_s hHiB_t hHiB_s hInL hLoBL hHiBL
  have ⟨hBm_t0, hBm_s0⟩ := tm_comp_ts _ (tmH3ReversedSquares M) q hBp_t hBp_s hB_t hB_s hInL hBp_o hBL
  have hBm_t : (h3oS_mB M).timeOf q ≤ 2 * 10 ^ 6 * (C0 * BT) := by dsimp only [h3oS_mB]; linarith only [hBm_t0, hcntW_BT, hW_BT, hBT_C, h1_BT]
  have hBm_s : (h3oS_mB M).spaceOf q ≤ 2 * 10 ^ 6 * (C0 * BS) := by dsimp only [h3oS_mB]; linarith only [hBm_s0, hcntW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hAB_t, hAB_s, _⟩ := tm_pair_ts (h3oS_mA M) (h3oS_mB M) q hAm_t hAm_s hBm_t hBm_s hInL hAL hBL
  have ⟨hAll_t, hAll_s, _⟩ := tm_pair_ts h3oS_mCtx (TM2Spec.pair (h3oS_mA M) (h3oS_mB M)) q hCtx_t hCtx_s hAB_t hAB_s hInL hctxL hOutL
  have hEqT : (tmH3OffStep M).timeOf q = (TM2Spec.pair h3oS_mCtx (TM2Spec.pair (h3oS_mA M) (h3oS_mB M))).timeOf q := by
    unfold tmH3OffStep; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmH3OffStep M).spaceOf q = (TM2Spec.pair h3oS_mCtx (TM2Spec.pair (h3oS_mA M) (h3oS_mB M))).spaceOf q := by
    unfold tmH3OffStep; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 8 * C0 * BT = 10 ^ 8 * (C0 * BT) := by ring
  have hmS : 10 ^ 8 * C0 * BS = 10 ^ 8 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (tmH3OffStep M).timeOf q ≤ 10 ^ 8 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hcntW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmH3OffStep M).spaceOf q ≤ 10 ^ 8 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hcntW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [local irreducible] tmH3OffStep

/-- Telescoping time & working-space bounds for `tmGenH3OffDiagPairs M`. -/
theorem tmGenH3OffDiagPairs_bounds
    (M : TM2ComputableInTime Model.pairEnc natEnc (fun p : ℕ × ℕ => p.1 * p.2)) :
    ∃ C : ℕ, ∀ (X L W : ℕ), 2 ≤ L → 2 ∣ L → 1 ≤ W →
      (natEnc (2 * X + 2 * L)).length ≤ W →
      let jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
      let S := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
      (tmGenH3OffDiagPairs M).timeOf (X, L) ≤ C * (S * (mulTimeBound M (4 * W) + W) + (jLimit + 1) * W ^ 2) ∧
      (tmGenH3OffDiagPairs M).spaceOf (X, L) ≤ C * (S * W + mulTimeBound M (4 * W) * maxPushCount M.tm) ∧
      (pairListEnc (h3OffDiagPairs X L)).length ≤ 140 * (S * W) := by
  obtain ⟨Cst, hCst⟩ := tmH3OffStep_bounds M
  obtain ⟨Cdiv, hCdiv⟩ := hasTSO_tmNatDiv_sc
  obtain ⟨Crng, hCrng⟩ := hasTSO_tmRange
  set C0 := Cst + Cdiv + Crng + 1
  refine ⟨10 ^ 7 * C0, fun X L W hL hL_ev hW h2XLL => ?_⟩
  set q : ℕ × ℕ := (X, L)
  set jLimit := if 2 * L ≤ 2 * X then (2 * X) / L - 1 else 0
  set S := Nat.sqrt (2 * X + 2 * L) + jLimit + 1
  set Tm := mulTimeBound M (4 * W); set Sm := Tm * maxPushCount M.tm
  set BT := S * (Tm + W) + (jLimit + 1) * W ^ 2; set BS := S * W + Sm
  have hS1 : 1 ≤ S := Nat.succ_pos _
  have hW_sq : W ≤ W ^ 2 := by nlinarith only [hW]
  have hSW_BT : S * W ≤ BT := le_trans (Nat.mul_le_mul_left S (Nat.le_add_left W Tm)) (by dsimp only [BT]; omega)
  have hW_BT : W ≤ BT := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BT
  have hW2_BT : W ^ 2 ≤ BT := le_trans (Nat.le_mul_of_pos_left (W ^ 2) (by omega : 0 < jLimit + 1)) (by dsimp only [BT]; omega)
  have hSW_BS : S * W ≤ BS := by dsimp only [BS]; omega
  have hW_BS : W ≤ BS := le_trans (Nat.le_mul_of_pos_left W hS1) hSW_BS
  have hSm_BS : Sm ≤ BS := by dsimp only [BS]; omega
  have h1_BT : 1 ≤ BT := le_trans hW hW_BT
  have h1_BS : 1 ≤ BS := le_trans hW hW_BS
  have hC1 : 1 ≤ C0 := by dsimp only [C0]; omega
  have hBT_C : BT ≤ C0 * BT := Nat.le_mul_of_pos_left BT hC1
  have hBS_C : BS ≤ C0 * BS := Nat.le_mul_of_pos_left BS hC1
  have hXL : (natEnc X).length ≤ W := le_trans (natEnc_length_mono (by omega : X ≤ 2 * X + 2 * L)) h2XLL
  have hLL : (natEnc L).length ≤ W := le_trans (natEnc_length_mono (by omega : L ≤ 2 * X + 2 * L)) h2XLL
  have h2XL : (natEnc (X + X)).length ≤ W := le_trans (natEnc_length_mono (by omega : X + X ≤ 2 * X + 2 * L)) h2XLL
  have h2LL : (natEnc (L + L)).length ≤ W := le_trans (natEnc_length_mono (by omega : L + L ≤ 2 * X + 2 * L)) h2XLL
  have hDivL : (natEnc ((X + X) / L)).length ≤ W := le_trans (natEnc_length_div_le (X + X) L) h2XL
  have hSubL : (natEnc ((X + X) / L - 1)).length ≤ W := le_trans (natEnc_length_sub_le _ 1) hDivL
  have h0L : (natEnc 0).length ≤ W := by simp [natEnc_zero]
  have h1L : (natEnc 1).length ≤ 1 := by rw [natEnc_length_one]
  have hjLimL : (natEnc jLimit).length ≤ W := by
    dsimp only [jLimit]; split_ifs
    · have : 2 * X = X + X := by omega
      rw [this]; exact hSubL
    · exact h0L
  have hInL : (nat2Enc q).length ≤ 5 * W := by rw [pairBitEnc_length]; dsimp only [q]; omega
  have hRngL : (listBitEnc natEnc (List.range jLimit)).length ≤ 4 * (S * W) := by
    have h1 := listBitEnc_natEnc_length_le hW (fun j hj => le_trans (natEnc_length_mono (le_of_lt (List.mem_range.mp hj))) hjLimL)
    rw [List.length_range] at h1
    have h2 : jLimit * W ≤ S * W := Nat.mul_le_mul_right W (by dsimp only [S]; omega)
    linarith only [h1, h2]
  have htele := (h3OffDiagPairs_Ntot_le (X := X) (L := L) hL_ev).1
  have hOutL : (pairListEnc (h3OffDiagPairs X L)).length ≤ 140 * (S * W) := by
    dsimp only [pairListEnc, h3OffDiagPairs]
    have hsum_step : ∀ (ls : List ℕ), (∀ j ∈ ls, j < jLimit) →
        (listBitEnc natListPairEnc (ls.map (h3OffStepFn q))).length ≤
          30 * ((ls.map fun j => (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
            (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum * W) := by
      intro ls; induction ls with
      | nil => intro _; simp [listBitEnc]
      | cons j rest ih =>
        intro hls
        have hj := hls j List.mem_cons_self
        have hst := hCst X L j W hL hL_ev hW hj h2XLL; dsimp only at hst
        have hr := ih (fun j' hj' => hls j' (List.mem_cons_of_mem j hj'))
        set cntJ := (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
          (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)
        have hcntJ : 4 ≤ cntJ := by dsimp only [cntJ]; omega
        have hcons : (listBitEnc natListPairEnc (h3OffStepFn q j :: rest.map (h3OffStepFn q))).length =
            2 * (natListPairEnc (h3OffStepFn q j)).length + 2 + (listBitEnc natListPairEnc (rest.map (h3OffStepFn q))).length := by
          simp only [listBitEnc_length, List.map_cons, List.sum_cons]
        simp only [List.map_cons, List.sum_cons]
        rw [hcons]
        have h2 : 2 ≤ 2 * (cntJ * W) := by nlinarith only [hcntJ, hW]
        have hdist : 30 * ((cntJ + (rest.map fun j => (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
            (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum) * W) =
            30 * (cntJ * W) + 30 * ((rest.map fun j => (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
            (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum * W) := by ring
        have hstL : (natListPairEnc (h3OffStepFn q j)).length ≤ 14 * (cntJ * W) := hst.2.2
        change _ ≤ 30 * ((cntJ + (rest.map fun j => (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
            (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum) * W)
        rw [hdist]
        linarith only [hstL, hr, h2]
    have h1 := hsum_step (List.range jLimit) (fun j hj => List.mem_range.mp hj)
    have h2 : ((List.range jLimit).map fun j => (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
        (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)).sum * W ≤ 4 * (S * W) := by
      have ha : 4 * Nat.sqrt (2 * X + 2 * L) + 4 * jLimit ≤ 4 * S := by dsimp only [S]; omega
      have hb := Nat.mul_le_mul_right W (le_trans htele ha)
      have hc' : 4 * S * W = 4 * (S * W) := by ring
      dsimp only [jLimit] at hb ⊢; omega
    change (listBitEnc natListPairEnc ((List.range jLimit).map (h3OffStepFn q))).length ≤ 140 * (S * W)
    linarith only [h1, h2]
  have hStep_s : ∀ j ∈ List.range jLimit, (tmH3OffStep M).spaceOf (q, j) ≤ 5 * (C0 * BS) := fun j hj => by
    have hj' := List.mem_range.mp hj
    have hst := hCst X L j W hL hL_ev hW hj' h2XLL
    rcases hL_ev with ⟨Lhalf, hLhalf⟩
    have hLdiv2 : L / 2 = Lhalf := by omega
    have h2LX : 2 * L ≤ 2 * X := by by_contra h; simp [jLimit, h] at hj'
    have hj2L : (j + 2) * L ≤ 2 * X := by
      simp only [jLimit, h2LX, ↓reduceIte] at hj'
      exact le_trans (Nat.mul_le_mul_right L (by omega : j + 2 ≤ (2 * X) / L)) (Nat.div_mul_le_self (2 * X) L)
    have hci : (Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
        (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2) ≤ 5 * S := by
      have h1 : Nat.sqrt (X + (j + 3) * (L / 2)) ≤ Nat.sqrt (2 * X + 2 * L) := by
        have hlt1 : (j + 3) * Lhalf ≤ X + L := by
          have ha : 2 * ((j + 3) * Lhalf) = (j + 2) * L + L := by rw [hLhalf]; ring
          omega
        exact Nat.sqrt_le_sqrt (by rw [hLdiv2]; omega)
      have h2 : Nat.sqrt (((j + 1) * L) / 4) ≤ Nat.sqrt (2 * X + 2 * L) := by
        have hlt2 : (j + 1) * L ≤ 2 * X := le_trans (Nat.mul_le_mul_right L (by omega : j + 1 ≤ j + 2)) hj2L
        exact Nat.sqrt_le_sqrt (le_trans (Nat.div_le_self _ 4) (by omega))
      dsimp only [S]; omega
    have h1 : ((Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
        (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)) * W + Sm ≤ 5 * BS := by
      have hmul := Nat.mul_le_mul_right W hci
      have h5 : 5 * S * W = 5 * (S * W) := by ring
      dsimp only [BS]; omega
    have h2 := Nat.mul_le_mul (show Cst ≤ C0 by dsimp only [C0]; omega) h1
    have h3 : C0 * (5 * BS) = 5 * (C0 * BS) := by ring
    exact le_trans hst.2.1 (h3 ▸ h2)
  have hOutL_scan : (listBitEnc natListPairEnc (listScanMap (fun p : (ℕ × ℕ) × ℕ => (p.1, h3OffStepFn p.1 p.2)) q (List.range jLimit))).length ≤ 140 * (S * W) := by
    rw [listScanMap_constState_eq (g := h3OffStepFn)]; exact hOutL
  have hSM := capListScanMap_sum_bounds nat2Enc natEnc natListPairEnc h3OffStepFn (tmH3OffStep M)
    q (List.range jLimit) (5 * W) (4 * (S * W)) (140 * (S * W)) (5 * (C0 * BS)) hInL hRngL hOutL_scan hStep_s
  have hSum_t : ((List.range jLimit).map fun j => (tmH3OffStep M).timeOf (q, j)).sum ≤ 4 * (C0 * BT) := by
    have hle : ((List.range jLimit).map fun j => (tmH3OffStep M).timeOf (q, j)).sum ≤
        ((List.range jLimit).map fun j => C0 * (((Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
          (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)) * (Tm + W) + W ^ 2)).sum := by
      rw [list_sum_map_range, list_sum_map_range]
      refine Finset.sum_le_sum fun j hj => ?_
      have hst := hCst X L j W hL hL_ev hW (Finset.mem_range.mp hj) h2XLL
      exact le_trans hst.1 (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))
    rw [list_sum_map_range (n := jLimit) (f := fun j => C0 * (((Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
          (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)) * (Tm + W) + W ^ 2)),
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, smul_eq_mul] at hle
    have hsum_cnt : ∑ j ∈ Finset.range jLimit, ((Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
        (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2)) ≤ 4 * S := by
      rw [← list_sum_map_range]; dsimp only [S, jLimit] at htele ⊢; omega
    have h1 : (∑ j ∈ Finset.range jLimit, ((Nat.sqrt (X + (j + 3) * (L / 2)) - Nat.sqrt (X + j * (L / 2)) + 2) +
        (Nat.sqrt (((j + 1) * L) / 4) - Nat.sqrt ((j * L) / 4) + 2))) * (Tm + W) + jLimit * W ^ 2 ≤ 4 * BT := by
      have ha := Nat.mul_le_mul_right (Tm + W) hsum_cnt
      have hb : 4 * S * (Tm + W) = 4 * (S * (Tm + W)) := by ring
      have hc' : jLimit * W ^ 2 ≤ (jLimit + 1) * W ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ jLimit)
      dsimp only [BT]; omega
    have h2 := Nat.mul_le_mul_left C0 h1
    have h3 : C0 * (4 * BT) = 4 * (C0 * BT) := by ring
    omega
  have hSM_t : (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M)).timeOf (q, List.range jLimit) ≤ 2000 * (C0 * BT) := by
    have hjW : jLimit * (5 * W) ≤ 5 * (S * W) := by
      have := Nat.mul_le_mul_right (5 * W) (by dsimp only [S]; omega : jLimit ≤ S); linarith
    have hj1 : jLimit ≤ S * W := le_trans (by dsimp only [S]; omega : jLimit ≤ S) (Nat.le_mul_of_pos_right S hW)
    have h1 := hSM.1; rw [List.length_range] at h1
    linarith only [h1, hSum_t, hjW, hj1, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hSM_s : (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M)).spaceOf (q, List.range jLimit) ≤ 1000 * (C0 * BS) := by
    linarith only [hSM.2, hSW_BS, hW_BS, hBS_C, h1_BS]
  have hdiv := hCdiv (X + X, L) trivial; dsimp only at hdiv
  have hdiv_t : tmNatDiv.timeOf (X + X, L) ≤ 9 * (C0 * BT) := by
    have h1 : ((natEnc (X + X)).length + (natEnc L).length + 1) ^ 2 ≤ (3 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (3 * W) ^ 2 = 9 * W ^ 2 := by ring
    have h3 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h1, h2, hW2_BT] : ((natEnc (X + X)).length + (natEnc L).length + 1) ^ 2 ≤ 9 * BT)
    have h4 : C0 * (9 * BT) = 9 * (C0 * BT) := by ring
    exact le_trans hdiv.1 (h4 ▸ h3)
  have hdiv_s : tmNatDiv.spaceOf (X + X, L) ≤ 3 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Cdiv ≤ C0 by dsimp only [C0]; omega) (by linarith only [h2XL, hLL, hW_BS, hW] : (natEnc (X + X)).length + (natEnc L).length + 1 ≤ 3 * BS)
    have h2 : C0 * (3 * BS) = 3 * (C0 * BS) := by ring
    exact le_trans hdiv.2.1 (h2 ▸ h1)
  have hrng := hCrng jLimit trivial; dsimp only at hrng
  have hrng_sz : (jLimit + 1) * ((natEnc jLimit).length + 1) ≤ 2 * (S * W) := by
    have ha := Nat.mul_le_mul (by dsimp only [S]; omega : jLimit + 1 ≤ S) (by omega : (natEnc jLimit).length + 1 ≤ 2 * W)
    have hb : S * (2 * W) = 2 * (S * W) := by ring
    omega
  have hrng_t : tmRange.timeOf jLimit ≤ 2 * (C0 * BT) := by
    have h1 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (by linarith only [hrng_sz, hSW_BT] : (jLimit + 1) * ((natEnc jLimit).length + 1) ≤ 2 * BT)
    have h2 : C0 * (2 * BT) = 2 * (C0 * BT) := by ring
    exact le_trans hrng.1 (h2 ▸ h1)
  have hrng_s : tmRange.spaceOf jLimit ≤ 2 * (C0 * BS) := by
    have h1 := Nat.mul_le_mul (show Crng ≤ C0 by dsimp only [C0]; omega) (by linarith only [hrng_sz, hSW_BS] : (jLimit + 1) * ((natEnc jLimit).length + 1) ≤ 2 * BS)
    have h2 : C0 * (2 * BS) = 2 * (C0 * BS) := by ring
    exact le_trans hrng.2.1 (h2 ▸ h1)
  have ⟨hId_t, hId_s⟩ := tm_id_ts nat2Enc q hInL
  have ⟨hX_t, hX_s⟩ := tm_fst_ts natEnc natEnc q hXL hLL
  have ⟨hL_t, hL_s⟩ := tm_snd_ts natEnc natEnc q hXL hLL
  have ⟨h2Xp_t, h2Xp_s, h2Xp_o⟩ := tm_pair_ts h3o_mX h3o_mX q hX_t hX_s hX_t hX_s hInL hXL hXL
  have haX_t : tmNatAdd.timeOf (X, X) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (X, X); dsimp only at h; omega
  have haX_s : tmNatAdd.spaceOf (X, X) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (X, X); dsimp only at h; omega
  have ⟨h2X_t, h2X_s⟩ := tm_comp_ts _ tmNatAdd q h2Xp_t h2Xp_s haX_t haX_s hInL h2Xp_o h2XL
  have ⟨h2Lp_t, h2Lp_s, h2Lp_o⟩ := tm_pair_ts h3o_mL h3o_mL q hL_t hL_s hL_t hL_s hInL hLL hLL
  have haL_t : tmNatAdd.timeOf (L, L) ≤ 80 * W := by have h := tmNatAdd_timeOf_le (L, L); dsimp only at h; omega
  have haL_s : tmNatAdd.spaceOf (L, L) ≤ 80 * W := by have h := tmNatAdd_spaceOf_le (L, L); dsimp only at h; omega
  have ⟨h2L_t, h2L_s⟩ := tm_comp_ts _ tmNatAdd q h2Lp_t h2Lp_s haL_t haL_s hInL h2Lp_o h2LL
  have ⟨hCp_t, hCp_s, hCp_o⟩ := tm_pair_ts h3o_m2L h3o_m2X q h2L_t h2L_s h2X_t h2X_s hInL h2LL h2XL
  have hle_t : tmNatLe.timeOf (L + L, X + X) ≤ 80 * W := by have h := tmNatLe_timeOf_le (L + L, X + X); dsimp only at h; omega
  have hle_s : tmNatLe.spaceOf (L + L, X + X) ≤ 80 * W := by have h := tmNatLe_spaceOf_le (L + L, X + X); dsimp only at h; omega
  have ⟨hCond_t0, hCond_s0⟩ := tm_comp_ts _ tmNatLe q hCp_t hCp_s hle_t hle_s hInL hCp_o (by simp [boolBitEnc] : (boolBitEnc _).length ≤ 1)
  have hCond_t : h3o_mCond.timeOf q ≤ 10 ^ 4 * (C0 * BT) := by dsimp only [h3o_mCond]; linarith only [hCond_t0, hW_BT, hBT_C, h1_BT]
  have hCond_s : h3o_mCond.spaceOf q ≤ 10 ^ 4 * (C0 * BS) := by dsimp only [h3o_mCond]; linarith only [hCond_s0, hW_BS, hBS_C, h1_BS]
  have ⟨h1_t, h1_s⟩ := tm_const_ts nat2Enc natEnc 1 q hInL h1L
  have ⟨h0_t, h0_s⟩ := tm_const_ts nat2Enc natEnc 0 q hInL h0L
  have ⟨hDp_t, hDp_s, hDp_o⟩ := tm_pair_ts h3o_m2X h3o_mL q h2X_t h2X_s hL_t hL_s hInL h2XL hLL
  have ⟨hD_t0, hD_s0⟩ := tm_comp_ts _ tmNatDiv q hDp_t hDp_s hdiv_t hdiv_s hInL hDp_o hDivL
  have hD_t : h3o_mDiv.timeOf q ≤ 4000 * (C0 * BT) := by dsimp only [h3o_mDiv]; linarith only [hD_t0, hW_BT, hBT_C, h1_BT]
  have hD_s : h3o_mDiv.spaceOf q ≤ 4000 * (C0 * BS) := by dsimp only [h3o_mDiv]; linarith only [hD_s0, hW_BS, hBS_C, h1_BS]
  have ⟨hSubp_t, hSubp_s, hSubp_o⟩ := tm_pair_ts h3o_mDiv h3o_m1 q hD_t hD_s h1_t h1_s hInL hDivL h1L
  have hsub_t : tmNatSub.timeOf ((X + X) / L, 1) ≤ 80 * W := by have h := tmNatSub_timeOf_le ((X + X) / L, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have hsub_s : tmNatSub.spaceOf ((X + X) / L, 1) ≤ 80 * W := by have h := tmNatSub_spaceOf_le ((X + X) / L, 1); dsimp only at h; rw [natEnc_length_one] at h; omega
  have ⟨hSub_t0, hSub_s0⟩ := tm_comp_ts _ tmNatSub q hSubp_t hSubp_s hsub_t hsub_s hInL hSubp_o hSubL
  have hSub_t : h3o_mSub.timeOf q ≤ 2 * 10 ^ 4 * (C0 * BT) := by dsimp only [h3o_mSub]; linarith only [hSub_t0, hW_BT, hBT_C, h1_BT]
  have hSub_s : h3o_mSub.spaceOf q ≤ 2 * 10 ^ 4 * (C0 * BS) := by dsimp only [h3o_mSub]; linarith only [hSub_s0, hW_BS, hBS_C, h1_BS]
  have hJL_ts := tm_cond_ts3 h3o_mCond h3o_mSub h3o_m0 q hCond_t hCond_s hSub_t hSub_s h0_t h0_s hInL hSubL h0L
  have hJL_t : h3o_mJLim.timeOf q ≤ 10 ^ 5 * (C0 * BT) := by dsimp only [h3o_mJLim]; linarith only [hJL_ts.1, hW_BT, hBT_C, h1_BT]
  have hJL_s : h3o_mJLim.spaceOf q ≤ 10 ^ 5 * (C0 * BS) := by dsimp only [h3o_mJLim]; linarith only [hJL_ts.2.1, hW_BS, hBS_C, h1_BS]
  have hJLim_eq : (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) = jLimit := by
    dsimp only [jLimit]; rw [show L + L = 2 * L by omega, show X + X = 2 * X by omega]
    by_cases h : 2 * L ≤ 2 * X <;> simp [h]
  have hrng_t' : tmRange.timeOf (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) ≤ 2 * (C0 * BT) := by rw [hJLim_eq]; exact hrng_t
  have hrng_s' : tmRange.spaceOf (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0) ≤ 2 * (C0 * BS) := by rw [hJLim_eq]; exact hrng_s
  have hRngL' : (listBitEnc natEnc (List.range (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0))).length ≤ 4 * (S * W) := by rw [hJLim_eq]; exact hRngL
  have hjLimL' : (natEnc (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0)).length ≤ W := by rw [hJLim_eq]; exact hjLimL
  have ⟨hRm_t0, hRm_s0⟩ := tm_comp_ts h3o_mJLim tmRange q hJL_t hJL_s hrng_t' hrng_s' hInL hjLimL' hRngL'
  have hRm_t : h3o_mRng.timeOf q ≤ 3 * 10 ^ 5 * (C0 * BT) := by dsimp only [h3o_mRng]; linarith only [hRm_t0, hSW_BT, hW_BT, hBT_C, h1_BT]
  have hRm_s : h3o_mRng.spaceOf q ≤ 3 * 10 ^ 5 * (C0 * BS) := by dsimp only [h3o_mRng]; linarith only [hRm_s0, hSW_BS, hW_BS, hBS_C, h1_BS]
  have ⟨hSp_t, hSp_s, hSp_o⟩ := tm_pair_ts (TM2Spec.id nat2Enc) h3o_mRng q hId_t hId_s hRm_t hRm_s hInL hInL hRngL'
  have hSM_t' : (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M)).timeOf (q, List.range (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0)) ≤ 2000 * (C0 * BT) := by rw [hJLim_eq]; exact hSM_t
  have hSM_s' : (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M)).spaceOf (q, List.range (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0)) ≤ 1000 * (C0 * BS) := by rw [hJLim_eq]; exact hSM_s
  have hOutL_scan' : (listBitEnc natListPairEnc (listScanMap (fun p : (ℕ × ℕ) × ℕ => (p.1, h3OffStepFn p.1 p.2)) q (List.range (if decide (L + L ≤ X + X) then (X + X) / L - 1 else 0)))).length ≤ 140 * (S * W) := by rw [hJLim_eq]; exact hOutL_scan
  have ⟨hAll_t, hAll_s⟩ := tm_comp_ts _ (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M)) q hSp_t hSp_s hSM_t' hSM_s' hInL hSp_o hOutL_scan'
  have hEqT : (tmGenH3OffDiagPairs M).timeOf q = (TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat2Enc) h3o_mRng) (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M))).timeOf q := by
    unfold tmGenH3OffDiagPairs; exact tmSpecCongr_timeOf _ _ q
  have hEqS : (tmGenH3OffDiagPairs M).spaceOf q = (TM2Spec.comp (TM2Spec.pair (TM2Spec.id nat2Enc) h3o_mRng) (tmListScanMap nat2Enc natEnc natListPairEnc _ (tmH3OffStep M))).spaceOf q := by
    unfold tmGenH3OffDiagPairs; exact tmSpecCongr_spaceOf _ _ q
  have hmT : 10 ^ 7 * C0 * BT = 10 ^ 7 * (C0 * BT) := by ring
  have hmS : 10 ^ 7 * C0 * BS = 10 ^ 7 * (C0 * BS) := by ring
  refine ⟨?_, ?_, hOutL⟩
  · change (tmGenH3OffDiagPairs M).timeOf q ≤ 10 ^ 7 * C0 * BT
    rw [hEqT]; linarith only [hAll_t, hSW_BT, hW_BT, hBT_C, h1_BT, hmT]
  · change (tmGenH3OffDiagPairs M).spaceOf q ≤ 10 ^ 7 * C0 * BS
    rw [hEqS]; linarith only [hAll_s, hSW_BS, hW_BS, hBS_C, h1_BS, hmS]

attribute [irreducible] tmGenH3OffDiagPairs

end PrimeFinTM2.TM2.CompressedConvolution



